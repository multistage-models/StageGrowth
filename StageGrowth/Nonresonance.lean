import StageGrowth.Reduction
import Mathlib.NumberTheory.Niven
import Mathlib.Tactic

open scoped ComplexConjugate

namespace StageGrowth

private theorem half_not_integral : ¬ IsIntegral ℤ ((2 : ℂ)⁻¹) := by
  intro h
  have hq : IsIntegral ℤ (((1/2 : ℚ) : ℂ)) := by push_cast; simpa using h
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (IsIntegral.ratCast_iff.mp hq)
  change (z : ℚ) = 1/2 at hz
  have hz' : (z : ℚ) * 2 = 1 := by linarith
  have : z * 2 = 1 := by exact_mod_cast hz'
  omega

/-- The nonresonance step of Lemma 12. A real nth root of two must have
normalized value +1 or -1. The sum of the two conjugate roots of unity
minus this integer would then equal the reciprocal of the positive root. -/
theorem spectrum_nonresonant {n : ℕ} (hn : 0 < n) {x z : ℂ}
    (hx : x^n = 2) (hz : z^n = 2) {rate : ℝ} (hr : 0 < rate) :
    (2 * ((rate : ℂ) * (x-1)).re : ℂ) ≠ rate * (z-1) := by
  intro he
  let r := divisionRoot n
  have hrp : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hrn : (r : ℂ)^n = 2 := by exact_mod_cast divisionRoot_pow hn
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hrp.ne'
  have him := congrArg Complex.im he
  simp at him
  have hzi : z.im = 0 := by rcases him with h | h <;> linarith
  have hzr : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hzi]
  have hunit (w : ℂ) (hw : w^n = 2) : (w/r)^n = 1 := by rw [div_pow, hw, hrn]; norm_num
  have hzu := hunit z hz
  rw [hzr, ← Complex.ofReal_div, ← Complex.ofReal_pow] at hzu
  have hreal : (z.re/r)^n = 1 := by exact_mod_cast hzu
  have habs : |z.re/r| = 1 := (abs_pow_eq_one _ hn.ne').mp (by rw [hreal, abs_one])
  have hsign : z/r = 1 ∨ z/r = -1 := by
    rw [hzr, ← Complex.ofReal_div]
    rcases le_total 0 (z.re/r) with h | h
    · left; rw [abs_of_nonneg h] at habs; exact_mod_cast habs
    · right; rw [abs_of_nonpos h] at habs; exact_mod_cast (show z.re/r = -1 by linarith)
  have hzInt : IsIntegral ℤ (z/r) := by
    rcases hsign with h | h <;> rw [h]
    · exact isIntegral_one
    · exact IsIntegral.neg isIntegral_one
  have hxInt : IsIntegral ℤ (x/r) := IsIntegral.of_pow hn ((hunit x hx) ▸ isIntegral_one)
  have hconj : (conj x)^n = 2 := by rw [← map_pow, hx, map_ofNat]
  have hcInt : IsIntegral ℤ (conj x/r) :=
    IsIntegral.of_pow hn ((hunit (conj x) hconj) ▸ isIntegral_one)
  have hi := (hxInt.add hcInt).sub hzInt
  have hre : ((rate : ℂ) * (x-1)).re = rate * (x.re - 1) := by simp
  rw [hre] at he
  push_cast at he
  have hadd := Complex.add_conj x
  push_cast at hadd
  have he' : (rate : ℂ) * (2*((x.re : ℂ)-1)) = rate * (z-1) := by linear_combination he
  have hr' : (rate : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have heq := mul_left_cancel₀ hr' he'
  have hid : x + conj x - z = 1 := by linear_combination hadd + heq
  rw [← add_div, ← sub_div, hid, one_div] at hi
  have hp := hi.pow n
  rw [inv_pow, hrn] at hp
  exact half_not_integral hp

end StageGrowth
