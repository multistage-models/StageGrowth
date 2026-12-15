import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace StageGrowth

/-- The positive real nth root of two at a positive stage count. -/
noncomputable def divisionRoot (n : ℕ) : ℝ := (2 : ℝ) ^ (1 / (n : ℝ))

theorem divisionRoot_pow {n : ℕ} (hn : 0 < n) : divisionRoot n ^ n = 2 := by
  rw [divisionRoot, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [one_div, inv_mul_cancel₀ hn', Real.rpow_one]

theorem divisionRoot_double (n : ℕ) :
    divisionRoot n = divisionRoot (2*n) ^ 2 := by
  rw [divisionRoot, divisionRoot, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  push_cast
  congr 1
  by_cases hn : (n : ℝ) = 0
  · simp [hn]
  · field_simp

noncomputable def growthRate (n : ℕ) (rate : ℝ) := rate * (divisionRoot n - 1)

/-- The rate chosen in Theorem 10 preserves the explicit growth exponent. -/
theorem paired_growth_rate (n : ℕ) (rate : ℝ) :
    growthRate n (rate / (1 + divisionRoot (2*n))) = growthRate (2*n) rate := by
  have hp : 0 < divisionRoot (2*n) := Real.rpow_pos_of_pos (by norm_num) _
  unfold growthRate
  rw [divisionRoot_double n]
  field_simp
  ring

/-- The normalized geometric stage weights, indexed from zero. -/
noncomputable def stageWeight (n : ℕ) (q : ℝ) (j : ℕ) :=
  q^j / ∑ k ∈ Finset.range n, q^k

theorem pair_weight_sum (q : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (2*n), q^k = (1+q) * ∑ k ∈ Finset.range n, (q^2)^k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    rw [pow_succ q (2*n), ← pow_mul q 2 n]
    ring

theorem paired_stage_weights (q : ℝ) (hq : 0 < q) (n j : ℕ) :
    stageWeight (2*n) q (2*j) + stageWeight (2*n) q (2*j+1) =
      stageWeight n (q^2) j := by
  unfold stageWeight
  rw [pair_weight_sum, pow_succ q (2*j), ← pow_mul q 2 j, ← add_div, ← mul_one_add]
  rw [mul_comm (1+q), mul_div_mul_right _ _ (by positivity : 1+q ≠ 0)]

/-- Both deterministic identities in Theorem 10 for the paper's specific stage weights. -/
theorem reduction_formulas (n j : ℕ) (rate : ℝ) :
    growthRate n (rate / (1 + divisionRoot (2*n))) = growthRate (2*n) rate ∧
    stageWeight (2*n) (divisionRoot (2*n))⁻¹ (2*j) +
      stageWeight (2*n) (divisionRoot (2*n))⁻¹ (2*j+1) =
      stageWeight n (divisionRoot n)⁻¹ j := by
  refine ⟨paired_growth_rate n rate, ?_⟩
  rw [divisionRoot_double n, ← inv_pow]
  exact paired_stage_weights _ (inv_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)) n j

end StageGrowth
