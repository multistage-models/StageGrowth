import StageGrowth.PerronBounds
import StageGrowth.PerronSimplicity
import StageGrowth.StageCycle

open Matrix MeasureTheory
open scoped Matrix

namespace StageGrowth.Paper

/-- Proposition 3. Shift the cyclic generator by the maximum stage rate,
apply Perron–Frobenius, and shift back. The separate positive-lineage
argument gives positivity of the actual mean at every positive time. -/
theorem dominant_mean {n : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i) :
    DominantMean r hr := by
  classical
  -- Part (i). Shift by the largest transition rate and find the two Perron vectors.
  obtain ⟨k,_,maximum⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  let c := r k
  let B := shiftedCycle r c
  let A := generator (fun i => (r i : ℂ))
  have hc (i) : r i ≤ c := maximum i (Finset.mem_univ _)
  have nn := shiftedCycle_nonneg r hr c hc
  obtain ⟨m,positive⟩ := shiftedCycle_positive_power r hr c hc
  let P := (1+B)^m
  have comm : B*P = P*B := (((Commute.one_right B).add_right (Commute.refl B)).pow_right m).eq
  obtain ⟨d,ξ,_,hξ,right⟩ := perron_exists_of_positive_commuting B P nn positive comm
  have trans : B.transpose*P.transpose = P.transpose*B.transpose := by
    simpa only [transpose_mul] using congrArg Matrix.transpose comm.symm
  obtain ⟨d',u,_,hu,left'⟩ := perron_exists_of_positive_commuting B.transpose P.transpose
    (fun i j => nn j i) (fun i j => positive j i) trans
  have left : u ᵥ* B = d' • u := by simpa only [mulVec_transpose] using left'
  have pairing : 0 < u ⬝ᵥ ξ := Finset.sum_pos (fun i _ => mul_pos (hu i) (hξ i))
    Finset.univ_nonempty
  have same := dotProduct_mulVec u B ξ
  rw [right,left,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul] at same
  obtain rfl : d = d' := mul_right_cancel₀ pairing.ne' same
  let ρ := d-c
  let U := fun i => (u i : ℂ)
  let X := fun i => (ξ i : ℂ)
  have shifted : B.map Complex.ofReal = A + (c:ℂ) • 1 := shiftedCycle_complex ..
  have lc : U ᵥ* B.map Complex.ofReal = (d:ℂ) • U := by
    ext i
    exact (Complex.ofRealHom.map_vecMul B u i).symm.trans (by rw [left]; simp [U])
  have rc : B.map Complex.ofReal *ᵥ X = (d:ℂ) • X := by
    ext i
    exact (Complex.ofRealHom.map_mulVec B ξ i).symm.trans (by rw [right]; simp [X])
  have la : U ᵥ* A = (ρ:ℂ) • U := by
    rw [shifted,vecMul_add,vecMul_smul,vecMul_one] at lc
    rw [← add_sub_cancel_right (U ᵥ* A) ((c:ℂ) • U),lc,← sub_smul]
    simp [ρ]
  have ra : A *ᵥ X = (ρ:ℂ) • X := by
    rw [shifted,add_mulVec,smul_mulVec,one_mulVec] at rc
    rw [← add_sub_cancel_right (A *ᵥ X) ((c:ℂ) • X),rc,← sub_smul]
    simp [ρ]
  have pcomplex : U ⬝ᵥ X ≠ 0 := by
    have eq : U ⬝ᵥ X = ((u ⬝ᵥ ξ : ℝ):ℂ) := by simp [U,X,dotProduct]
    rw [eq]; exact_mod_cast pairing.ne'
  have firstEntry : X 0 ≠ 0 := by
    dsimp [X]
    exact_mod_cast (hξ 0).ne'
  have simple := stage_perron_simple r hr firstEntry pcomplex la ra

  -- Part (ii). The row sums give positivity. The shifted modulus bound gives the gap.
  have ratePos := perron_rate_positive r u hr hu la
  refine ⟨ρ, u, ξ, fun i => ⟨hu i, hξ i⟩, simple, la, ra, ratePos, ?_, ?_⟩
  · intro z hz hne
    obtain ⟨v,hv,he⟩ := hz
    have shiftedEig : B.map Complex.ofReal *ᵥ v = (z+c) • v := by
      rw [shifted,add_mulVec,smul_mulVec,one_mulVec,show A *ᵥ v = _ from he,add_smul]
    have bound := perron_modulus_bound B nn ξ hξ d right _ v hv shiftedEig
    exact real_part_gap (r := ρ) (c := c) (by simpa [ρ] using bound) hne
  · -- Part (iii). Transport the eigenvectors to the positive mean matrix at time t.
    intro t ht
    let M := expectedMatrix r hr t
    let R : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j => (M i j).re
    let growthFactor := Real.exp (t*ρ)
    have mreal : R.map Complex.ofReal = M := by
      ext i j
      change (((expectedMatrix r hr t i j).re : ℝ) : ℂ) = expectedMatrix r hr t i j
      rw [expectedMatrix,integral_complex_ofReal,Complex.ofReal_re]
    have leftM := (expected_eigenvectors r hr ht.le ρ U).2 la
    have rightM := (expected_eigenvectors r hr ht.le ρ X).1 ra
    have exp_eq : Complex.exp ((t:ℂ)*ρ) = (growthFactor:ℂ) := by simp [growthFactor]
    rw [exp_eq] at leftM rightM
    have rreal : R *ᵥ ξ = growthFactor • ξ := by
      ext i
      apply Complex.ofReal_injective
      change Complex.ofRealHom ((R *ᵥ ξ) i) = _
      rw [Complex.ofRealHom.map_mulVec]
      change (R.map Complex.ofReal *ᵥ X) i = _
      rw [mreal,rightM]
      simp [X]
    have hpos (i j) : 0 < R i j := expectedMatrix_entry_pos r hr ht i j
    refine ⟨hpos,leftM,rightM,?_⟩
    rintro z ⟨v,hv,he⟩ hne
    have h := positive_perron_dominates R hpos u ξ hu hξ growthFactor
      (by rw [mreal]; exact leftM) rreal z v hv (by rw [mreal]; exact he) hne
    simpa only [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le] using h

end StageGrowth.Paper
