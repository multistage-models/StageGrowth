import StageGrowth.MeanSemigroup
import StageGrowth.Projection
import StageGrowth.PositiveMean

open Matrix MeasureTheory
open scoped Matrix

namespace StageGrowth

/-- The Perron modulus bound for a nonnegative real matrix with a
strictly positive right eigenvector. The argument also covers matrices
with several eigenvalues on the spectral circle. -/
theorem perron_modulus_bound {ι : Type*} [Fintype ι] [Nonempty ι] (B : Matrix ι ι ℝ)
    (nonneg : ∀ i j, 0 ≤ B i j) (ξ : ι → ℝ) (pos : ∀ i, 0 < ξ i) (d : ℝ)
    (right : B *ᵥ ξ = d • ξ) (z : ℂ) (v : ι → ℂ) (nonzero : v ≠ 0)
    (eig : (B.map Complex.ofReal) *ᵥ v = z • v) : ‖z‖ ≤ d := by
  classical
  obtain ⟨k,_,maximal⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖/ξ j)
    Finset.univ_nonempty
  let c := ‖v k‖/ξ k
  have bound (j) : ‖v j‖ ≤ c*ξ j := (div_le_iff₀ (pos j)).mp (maximal j (Finset.mem_univ _))
  have vk : 0 < ‖v k‖ := by
    by_contra! h
    have hz : ‖v k‖ = 0 := le_antisymm h (norm_nonneg _)
    apply nonzero
    ext j
    have b := bound j
    simp [c,hz] at b
    simpa using b
  have normeq : ‖z‖ * ‖v k‖ = ‖((B.map Complex.ofReal) *ᵥ v) k‖ := by rw [eig]; simp
  have row : ∑ j, B k j * ξ j = d*ξ k := congrFun right k
  have est : ‖z‖ * ‖v k‖ ≤ d*‖v k‖ := calc
    _ = _ := normeq
    _ ≤ ∑ j, ‖(B k j : ℂ) * v j‖ := norm_sum_le _ _
    _ ≤ ∑ j, B k j * (c*ξ j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (nonneg k j)]
      exact mul_le_mul_of_nonneg_left (bound j) (nonneg k j)
    _ = d*‖v k‖ := by
      simp_rw [mul_left_comm (B k _) c]
      rw [← Finset.mul_sum,row]
      dsimp [c]
      field_simp [(pos k).ne']
  exact le_of_mul_le_mul_right est vk

/-- Strict Perron modulus domination for a positive matrix, as used in
Proposition 3(iii). Subtract a small positive multiple of ξuᵀ. Its action
on a nondominant eigenvector vanishes by biorthogonality, while its action
on ξ reduces the Perron eigenvalue strictly. -/
theorem positive_perron_dominates {ι : Type*} [Fintype ι] [Nonempty ι]
    (B : Matrix ι ι ℝ) (hB : ∀ i j, 0 < B i j) (u ξ : ι → ℝ)
    (hu : ∀ i, 0 < u i) (hξ : ∀ i, 0 < ξ i) (d : ℝ)
    (left : (fun i => (u i : ℂ)) ᵥ* B.map Complex.ofReal = (d:ℂ) • (fun i => (u i : ℂ)))
    (right : B *ᵥ ξ = d • ξ) (z : ℂ) (v : ι → ℂ) (nz : v ≠ 0)
    (eig : (B.map Complex.ofReal) *ᵥ v = z • v) (hne : z ≠ (d:ℂ)) : ‖z‖ < d := by
  classical
  obtain ⟨p,_,minimum⟩ := Finset.exists_min_image Finset.univ
    (fun p : ι × ι => B p.1 p.2/(ξ p.1*u p.2)) Finset.univ_nonempty
  let ε := B p.1 p.2/(ξ p.1*u p.2)
  have he : 0 < ε := div_pos (hB ..) (mul_pos (hξ _) (hu _))
  let C := B - ε • vecMulVec ξ u
  have hC (i j) : 0 ≤ C i j := by
    change 0 ≤ B i j - ε*(ξ i*u j)
    exact sub_nonneg.mpr ((le_div_iff₀ (mul_pos (hξ _) (hu _))).mp
      (minimum (i,j) (Finset.mem_univ _)))
  let δ := ε*(u ⬝ᵥ ξ)
  have hδ : 0 < δ := mul_pos he (Finset.sum_pos (fun i _ => mul_pos (hu i) (hξ i))
    Finset.univ_nonempty)
  have cr : C *ᵥ ξ = (d-δ) • ξ := by
    rw [sub_mulVec,smul_mulVec,vecMulVec_mulVec,right]
    ext i
    simp [δ]
    ring
  have ortho := dot_eq_zero_of_distinct_eigenvalues left eig hne.symm
  have ce : (C.map Complex.ofReal) *ᵥ v = z • v := by
    have mapC : C.map Complex.ofReal = B.map Complex.ofReal -
        (ε:ℂ) • vecMulVec (fun i => (ξ i:ℂ)) (fun j => (u j:ℂ)) := by
      ext i j
      simp [C,Matrix.map_apply,vecMulVec]
    rw [mapC,sub_mulVec,smul_mulVec,vecMulVec_mulVec,ortho]
    simp [eig]
  exact (perron_modulus_bound C hC ξ hξ _ cr z v nz ce).trans_lt (sub_lt_self _ hδ)

end StageGrowth
