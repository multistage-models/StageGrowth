import StageGrowth.Model
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Matrix
open Matrix

namespace StageGrowth

/-- Proposition 3(ii). The Perron bound on the shifted eigenvalues gives a
strict real-part gap even when another eigenvalue has the same modulus. -/
theorem real_part_gap {z : ℂ} {c r : ℝ} (h : ‖z+c‖ ≤ r+c) (hne : z ≠ (r : ℂ)) :
    z.re < r := by
  by_contra! hle
  have hre := Complex.re_le_norm (z+c)
  have heq : z.re = r := by simp at hre; linarith
  have him : (z+c).im = 0 := by
    by_contra hIm
    have hab := (Complex.abs_re_lt_norm.mpr hIm)
    have hle' := le_abs_self (z+c).re
    simp at hle'
    simp [heq] at hab hle'
    linarith
  apply hne
  apply Complex.ext <;> simp_all

/-- The expected-total comparison in Theorem 9. x is the first row of M(t),
w is the right Perron vector, and lo and hi bound its entries. -/
theorem row_sum_comparison {ι : Type*} [Fintype ι] (x w : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) {lo hi : ℝ} (bounds : ∀ i, lo ≤ w i ∧ w i ≤ hi) :
    lo*(∑ i, x i) ≤ ∑ i, x i*w i ∧ ∑ i, x i*w i ≤ hi*(∑ i, x i) := by
  simpa only [← Finset.sum_mul, mul_comm lo, mul_comm hi] using
    And.intro (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => mul_le_mul_of_nonneg_left (bounds i).1 (hx i)))
      (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => mul_le_mul_of_nonneg_left (bounds i).2 (hx i)))

/-- The pointwise Cauchy–Schwarz step in Theorem 9(ii) before taking expectations.
The vectors can be in complex Euclidean space, as in the paper. -/
theorem squared_error_bound {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (coeff : ι → ℂ) (v : ι → E) :
    ‖∑ i, coeff i • v i‖^2 ≤ (∑ i, ‖coeff i‖^2)*(∑ i, ‖v i‖^2) := by
  calc
    ‖∑ i, coeff i • v i‖^2 ≤ (∑ i, ‖coeff i • v i‖)^2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ = (∑ i, ‖coeff i‖*‖v i‖)^2 := by simp only [norm_smul]
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Proposition 3(ii), the row-sum step of the English proof. -/
theorem perron_rate_positive {n : ℕ} (r u : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    (hu : ∀ i, 0 < u i) {ρ : ℝ}
    (eig : (fun i => (u i : ℂ)) ᵥ* generator (fun i => (r i : ℂ)) =
      (ρ : ℂ) • (fun i => (u i : ℂ))) : 0 < ρ := by
  have eq := dotProduct_mulVec (fun i => (u i : ℂ)) (generator (fun i => (r i : ℂ)))
    (fun _ => (1:ℂ))
  rw [generator_row_sums, dotProduct_single, eig] at eq
  simp [dotProduct, ← Finset.mul_sum] at eq
  have h : u (Fin.last n)*r (Fin.last n) = ρ * ∑ i, u i := by exact_mod_cast eq
  have hsum : 0 < ∑ i, u i := Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty
  have hprod := mul_pos (hu (Fin.last n)) (hr (Fin.last n))
  rw [h] at hprod
  exact (mul_pos_iff_of_pos_right hsum).mp hprod

end StageGrowth
