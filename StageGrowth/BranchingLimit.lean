import StageGrowth.GeorgiiBaake2003

open MeasureTheory Filter Topology

namespace StageGrowth

/-- The continuous-time multitype Kesten–Stigum conclusion used by the
paper, specialized to a single founder of any stage in this clock model. -/
theorem one_founder_vector_limit {n : ℕ} (a : Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (d : ℝ) (u : Fin (n+1) → ℝ) (perron : Paper.PerronLeft r d u) :
    ∃ W : Clocks (n+1) 1 → ℝ, Measurable W ∧ ∀ᵐ ω ∂clockLaw 1 r hr,
      0 < W ω ∧ ∀ j, Tendsto (fun t => Real.exp (-d*t)*(stageCount (fun _ => a) t ω j : ℝ))
        atTop (𝓝 (W ω*u j)) := by
  obtain ⟨w, hw, pair, right⟩ := normalized_right_perron r hr u d perron
  have positiveMean := expectedMatrix_entry_pos r hr zero_lt_one
  have supercritical : 0 < d := perron.rate_pos
  have moment := GeorgiiBaake2003.offspring_lLogL n
  have survival := survives_ae (fun _ : Fin 1 => a) r hr
  obtain ⟨W, limit⟩ := GeorgiiBaake2003.theorem2_1b r hr positiveMean d supercritical u w
    perron.entry_pos hw pair perron.left_eigenvector right
  have positiveOnSurvival := limit.positive_iff_survival (limit.nontrivial_iff.mpr moment) a
  refine ⟨W a, limit.measurable a, ?_⟩
  filter_upwards [survival, positiveOnSurvival, limit.vectorLimit a] with ω hs hp hv
  exact ⟨hp.mpr hs, hv⟩

end StageGrowth

namespace StageGrowth.Paper

/-- Theorem 4. Apply the one-founder vector limit, then add the
descendant populations and take the logarithm of the total as in the paper. -/
theorem population_growth : PopulationGrowthStatement := by
  intro n f model start d u perron
  exact populationGrowth_of_one_founder start model.rate model.positive d u perron.sum_eq_one
    (fun a => one_founder_vector_limit a model.rate model.positive d u perron)

/-- Theorem 5. Divide by the almost surely positive total limit and use
coordinatewise dominated convergence for the expectations. -/
theorem limiting_proportions {n f : ℕ} (model : StageModel n) (start : Fin (f+1) → Fin (n+1))
    (d : ℝ) (u : Fin (n+1) → ℝ) (perron : PerronLeft model.rate d u) :
    LimitingProportions start model.rate model.positive u :=
  limitingProportions_of_theorem4 population_growth model start d u perron

end StageGrowth.Paper
