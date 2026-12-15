import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

open Filter MeasureTheory Topology

namespace StageGrowth

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- Expected proportions in Theorem 5 are expectations of ratios of counts. -/
noncomputable def proportion (s : ι → ℕ) (i : ι) : ℝ :=
  (s i : ℝ) / ∑ j, (s j : ℝ)

private theorem norm_proportion_le (s : ι → ℕ) (i : ι) : ‖proportion s i‖ ≤ 1 := by
  unfold proportion
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (Finset.single_le_sum (f := fun j => (s j : ℝ))
    (fun j _ => Nat.cast_nonneg _) (Finset.mem_univ i)) (by positivity)

/-- Theorem 5 from the scaled population limit of Theorem 4, on one common event. -/
theorem limiting_proportions_of_growth {μ : Measure Ω} [IsProbabilityMeasure μ]
    (S : ℝ → Ω → ι → ℕ) (meas : ∀ t i, Measurable (fun ω => S t ω i))
    (ρ : ℝ) (W : Ω → ℝ) (u : ι → ℝ) (hu : ∑ i, u i = 1)
    (growth : ∀ᵐ ω ∂μ, 0 < W ω ∧ ∀ i, Tendsto
      (fun t => Real.exp (-ρ*t) * (S t ω i : ℝ)) atTop (𝓝 (W ω * u i))) :
    (∀ᵐ ω ∂μ, ∀ i, Tendsto (fun t => proportion (S t ω) i) atTop (𝓝 (u i))) ∧
    ∀ i, Tendsto (fun t => ∫ ω, proportion (S t ω) i ∂μ) atTop (𝓝 (u i)) := by
  have limits : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun t => proportion (S t ω) i) atTop (𝓝 (u i)) := by
    filter_upwards [growth] with ω h
    obtain ⟨hw, h⟩ := h
    have total := tendsto_finsetSum Finset.univ (fun j _ => h j)
    simp only [← Finset.mul_sum, hu, mul_one] at total
    intro i
    have ratio := (h i).div total hw.ne'
    simpa only [Pi.div_def, proportion, mul_div_mul_left _ _ (Real.exp_ne_zero _),
      mul_div_cancel_left₀ _ hw.ne'] using ratio
  refine ⟨limits, fun i => ?_⟩
  have hm (t : ℝ) : Measurable (fun ω => proportion (S t ω) i) :=
    ((measurable_of_countable (f := fun m : ℕ => (m : ℝ))).comp (meas t i)).div (Finset.measurable_sum _ (fun j _ => ((measurable_of_countable (f := fun m : ℕ => (m : ℝ))).comp (meas t j))))
  have hi := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (F := fun t ω => proportion (S t ω) i) (f := fun _ => u i) (fun _ => (1 : ℝ))
    (.of_forall fun t => (hm t).aestronglyMeasurable)
    (.of_forall fun t => .of_forall fun ω => norm_proportion_le _ i) (integrable_const 1)
    (limits.mono fun ω h => h i)
  simpa using hi

end StageGrowth

namespace StageGrowth

/-- Last step of Theorem 4 on a surviving path: take the logarithm of the
scaled total, divide by t, and use that its limit W is positive. -/
theorem log_growth_of_scaled_limit (N : ℝ → ℝ) {ρ W : ℝ} (hw : 0 < W)
    (h : Tendsto (fun t => Real.exp (-ρ*t)*N t) atTop (𝓝 W)) :
    Tendsto (fun t => Real.log (N t) / t) atTop (𝓝 ρ) := by
  have hpos : ∀ᶠ t in atTop, 0 < Real.exp (-ρ*t)*N t := h.eventually (lt_mem_nhds hw)
  have he : Tendsto (fun t => Real.log (Real.exp (-ρ*t)*N t) * t⁻¹ + ρ) atTop (𝓝 (0+ρ)) := by
    simpa using (((Real.continuousAt_log hw.ne').tendsto.comp h).mul
      (tendsto_inv_atTop_zero (𝕜 := ℝ))).add_const ρ
  apply (by simpa using he : Tendsto _ _ (𝓝 ρ)).congr'
  filter_upwards [hpos, eventually_gt_atTop (0:ℝ)] with t hp ht
  have hpN : N t ≠ 0 := (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hp |>.ne'
  rw [Real.log_mul (Real.exp_ne_zero _) hpN, Real.log_exp]
  field_simp
  ring

end StageGrowth
