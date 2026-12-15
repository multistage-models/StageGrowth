import StageGrowth.Projection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Matrix
open scoped Matrix

namespace StageGrowth

/-- Among the nondominant eigenvalues, mode one (the paper's mode two)
has the largest real part, possibly tied with its complex conjugate. -/
theorem nondominant_real_part_order {n : ℕ} (r : ℝ) (hr : 0 < r)
    (k : Fin (n+2)) (hk : k ≠ 0) :
    ((r:ℂ)*(stageRoot (n+2) k-1)).re ≤ ((r:ℂ)*(stageRoot (n+2) 1-1)).re := by
  let m := n+2
  let θ := 2*Real.pi/(m:ℝ)
  have mp : 0 < (m:ℝ) := by dsimp [m]; positivity
  have pos : 0 < θ := div_pos (by positivity) mp
  have period : θ * (m:ℝ) = 2*Real.pi := div_mul_cancel₀ _ mp.ne'
  have angle (j : Fin (n+2)) :
      (stageRoot (n+2) j).re = divisionRoot (n+2)*Real.cos (θ*j.val) := by
    have e : (j.val:ℂ)*(2*Real.pi*Complex.I/(m:ℂ)) = ((θ*(j.val:ℝ) : ℝ):ℂ)*Complex.I := by
      dsimp [θ]; push_cast; ring
    change ((divisionRoot m : ℂ)*Complex.exp (2*Real.pi*Complex.I/(m:ℂ))^j.val).re = _
    rw [← Complex.exp_nat_mul,e]
    simp [Complex.mul_re,Complex.exp_re,Complex.mul_im,m]
  have low : (1:ℝ) ≤ k.val := by exact_mod_cast (show 1 ≤ k.val by exact Nat.one_le_iff_ne_zero.mpr (fun e => hk (Fin.ext e)))
  have high : (k.val:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast k.isLt
  have hmin : θ ≤ θ*k.val := by nlinarith [mul_nonneg pos.le (sub_nonneg.mpr low)]
  have href : θ ≤ 2*Real.pi - θ*k.val := by nlinarith [mul_nonneg pos.le (sub_nonneg.mpr high)]
  have cos : Real.cos (θ*k.val) ≤ Real.cos θ := by
    by_cases h : θ*k.val ≤ Real.pi
    · exact Real.cos_le_cos_of_nonneg_of_le_pi pos.le h hmin
    · rw [← Real.cos_two_pi_sub (θ*k.val)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi pos.le (by linarith) href
  have one : ((1 : Fin (n+2)).val : ℝ) = 1 := by simp
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re,
    Complex.one_re,angle,one,mul_one]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (mul_le_mul_of_nonneg_left cos
    (Real.rpow_nonneg (by norm_num) _)) _) hr.le

/-- The residual after subtracting the total times the normalized Perron
vector has a fixed linear expansion in the nondominant eigenvector coordinates.
The coefficients in each row include the left/right eigenvector pairing. -/
theorem centered_modal_expansion {n : ℕ} (r : ℝ) (hr : 0 < r) (u : Fin (n+2) → ℝ)
    (perron : Paper.PerronLeft (fun _ => r) (growthRate (n+2) r) u) :
    ∃ B : Matrix (Fin (n+1)) (Fin (n+2)) ℂ, ∀ (x : Fin (n+2) → ℂ) j,
      x j - (∑ i, x i)*(u j : ℂ) =
        ∑ k : Fin (n+1), (∑ i, x i * stageRoot (n+2) k.succ ^ i.val)*B k j := by
  let A := generator (n := n+1) (fun _ => (r:ℂ))
  let z (k : Fin (n+2)) := (r:ℂ)*(stageRoot (n+2) k-1)
  let V : Matrix (Fin (n+2)) (Fin (n+2)) ℂ := fun i k => stageRoot (n+2) k ^ i.val
  let endA : Module.End ℂ (Fin (n+2) → ℂ) := A.mulVecLin
  have eig (k) : endA.HasEigenvector (z k) (V.col k) := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr (geometric_eigenvectors (r:ℂ) k).1,?_⟩
    intro h
    have e := congrFun h 0
    simp [V,Matrix.col] at e
  have inj := spectrum_injective (n := n+1) (by exact_mod_cast hr.ne' : (r:ℂ) ≠ 0)
  obtain ⟨P,hP⟩ := Matrix.linearIndependent_cols_iff_isUnit.mp
    (endA.eigenvectors_linearIndependent' z inj V.col eig)
  let R : Matrix (Fin (n+2)) (Fin (n+2)) ℂ := ↑(P⁻¹)
  have expand (x : Fin (n+2) → ℂ) : (x ᵥ* V) ᵥ* R = x := by
    rw [vecMul_vecMul,← hP]; simp [R]
  let U := fun i => (u i : ℂ)
  have sumU : ∑ i, U i = 1 := by unfold U; exact_mod_cast perron.sum_eq_one
  have off (k : Fin (n+1)) : (U ᵥ* V) k.succ = 0 := by
    have z0 : z 0 = (growthRate (n+2) r : ℂ) := by simp [z,growthRate,stageRoot]
    apply dot_eq_zero_of_distinct_eigenvalues (A := A) perron.left_eigenvector
      (Module.End.mem_eigenspace_iff.mp (eig k.succ).1)
    rw [← z0]
    exact fun h => Fin.succ_ne_zero k (inj h).symm
  have rowU (j) : (U ᵥ* V) 0 * R 0 j = U j := by
    have e := congrFun (expand U) j
    change (∑ k, (U ᵥ* V) k * R k j) = U j at e
    rw [Fin.sum_univ_succ] at e
    simpa only [off,zero_mul,Finset.sum_const_zero,add_zero] using e
  let center (x : Fin (n+2) → ℂ) (j : Fin (n+2)) := x j - (∑ i, x i)*U j
  have zero (j) : center (R 0) j = 0 := by
    have su : (U ᵥ* V) 0 * (∑ i, R 0 i) = 1 := by rw [Finset.mul_sum]; simpa only [rowU] using sumU
    have nz : (U ᵥ* V) 0 ≠ 0 := by intro h; simp [h] at su
    apply (mul_left_cancel₀ nz)
    simp only [center,mul_sub,mul_zero,← mul_assoc,su,rowU,one_mul,sub_self]
  refine ⟨fun k => center (R k.succ),fun x j => ?_⟩
  have decomp (j) : x j = ∑ k, (x ᵥ* V) k * R k j := (congrFun (expand x) j).symm
  have eq : center x j = ∑ k, (x ᵥ* V) k * center (R k) j := by
    unfold center
    conv_lhs => rw [decomp j,Finset.sum_congr rfl (fun i _ => decomp i),Finset.sum_comm]
    simp only [Finset.mul_sum,Finset.sum_mul,mul_sub,Finset.sum_sub_distrib,mul_assoc]
  rw [Fin.sum_univ_succ,zero,mul_zero,zero_add] at eq
  exact eq

end StageGrowth
