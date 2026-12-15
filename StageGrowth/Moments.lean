import Mathlib.Probability.Martingale.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic

open scoped NNReal
open MeasureTheory Filter Topology Asymptotics

namespace StageGrowth

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Lemma 7 starting at the application of Athreya's martingale proposition.
X is the unscaled complex coordinate. The real time index is used only at t ≥ 0. -/
theorem first_moment_of_martingale (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 mΩ) (X : ℝ → Ω → ℂ) (initial ρ : ℂ) (r : ℝ)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = initial)
    (hm : Martingale (fun (t : ℝ≥0) ω => Complex.exp (-ρ*(t:ℝ)) * X t ω) F μ)
    (gap : ρ.re < r) :
    let mean := fun t : ℝ => ∫ ω, Complex.exp (-(r:ℂ)*t) * X t ω ∂μ
    (∀ t ≥ 0, mean t = Complex.exp ((ρ-r)*t) * initial) ∧
    mean =O[atTop] (fun t => Real.exp ((ρ.re-r)*t)) ∧ Tendsto mean atTop (𝓝 0) := by
  dsimp only
  have he (t : ℝ) (ht : 0 ≤ t) := hm.setIntegral_eq (s := Set.univ) (i := (0 : ℝ≥0)) (j := ⟨t,ht⟩) (by exact ht) MeasurableSet.univ
  have exactMean (t : ℝ) (ht : 0 ≤ t) :
      (∫ ω, Complex.exp (-(r:ℂ)*t)*X t ω ∂μ) = Complex.exp ((ρ-r)*t)*initial := by
    have hc : (∫ ω, Complex.exp (-ρ*t)*X t ω ∂μ) = initial := by
      have hh := he t ht
      simp only [Measure.restrict_univ, NNReal.coe_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        one_mul] at hh
      change (∫ ω, X 0 ω ∂μ) = (∫ ω, Complex.exp (-ρ*t)*X t ω ∂μ) at hh
      rw [← hh, integral_congr_ae h0, integral_const, probReal_univ, one_smul]
    rw [← hc, ← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun ω => by dsimp only; rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
  have bound : (fun t : ℝ => ∫ ω, Complex.exp (-(r:ℂ)*t)*X t ω ∂μ)
      =O[atTop] (fun t => Real.exp ((ρ.re-r)*t)) := by
    apply IsBigO.of_bound ‖initial‖
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [exactMean t ht, norm_mul, Complex.norm_exp]
    simp [mul_comm]
  exact ⟨exactMean, bound, bound.trans_tendsto
    (Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (sub_neg.mpr gap)).mpr tendsto_id))⟩

/-- Lemma 8 after Athreya's second-moment identity and Lemma 11. The
coefficients and the initial coordinate are independent of t. -/
theorem second_moment_of_integral_bounds {ι : Type*} [Fintype ι]
    (moment : ℝ → ℝ) (J : ι → ℝ → ℝ) (c : ι → ℝ) (initial a r : ℝ)
    (hr : 0 < r) (ha : a < r)
    (identity : ∀ t ≥ 0, moment t = Real.exp (2*a*t)*initial + ∑ j, c j*J j t)
    (estimate : ∀ j, J j =O[atTop] (fun t => Real.exp (r*t)+Real.exp (2*a*t))) :
    let scaled := fun t => moment t / Real.exp (2*r*t)
    scaled =O[atTop] (fun t => Real.exp (2*(a-r)*t)+Real.exp (-r*t)) ∧
    Tendsto scaled atTop (𝓝 0) := by
  let B := fun t : ℝ => Real.exp (r*t)+Real.exp (2*a*t)
  have first : (fun t => Real.exp (2*a*t)) =O[atTop] B := by
    apply IsBigO.of_bound'
    exact .of_forall fun t => by simp [B, Real.norm_eq_abs, abs_of_pos, Real.exp_pos,
      add_pos, Real.exp_nonneg]
  have sumBound := IsBigO.sum (s := Finset.univ) (fun j _ => (estimate j).const_mul_left (c j))
  have raw : moment =O[atTop] B := ((first.const_mul_left initial).add sumBound).congr'
    (by filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht; rw [identity t ht, mul_comm initial])
    (.of_forall fun _ => rfl)
  let scale := fun t : ℝ => (Real.exp (2*r*t))⁻¹
  have bound := raw.mul (isBigO_refl scale atTop)
  have normBound : (fun t => moment t / Real.exp (2*r*t)) =O[atTop]
      (fun t => Real.exp (2*(a-r)*t)+Real.exp (-r*t)) := by
    apply bound.congr (fun t => (div_eq_mul_inv ..).symm)
    intro t
    change (Real.exp _ + Real.exp _) * (Real.exp _)⁻¹ = _
    rw [add_mul, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, add_comm]
    congr 2 <;> ring
  have decay (b : ℝ) (hb : b < 0) : Tendsto (fun t => Real.exp (b*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg hb).mpr tendsto_id)
  exact ⟨normBound, normBound.trans_tendsto (by
    simpa using (decay (2*(a-r)) (by linarith)).add (decay (-r) (by linarith)))⟩

end StageGrowth
