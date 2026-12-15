import StageGrowth.BranchingLimit
import StageGrowth.HomogeneousLimits

namespace StageGrowth.Paper

/-- Theorem 10. Apply the homogeneous growth and proportion limits to
both models and then use the rate identity and the sum of each pair.
The original individual fractions and their pair sums are both recorded. -/
theorem stage_reduction {n f : ℕ} (start : Fin (f+1) → Fin (2*(n+1)))
    (r : ℝ) (hr : 0 < r) : HomogeneousLimits start r hr ∧ StageReduction start r hr := by
  have original := homogeneousLimits_of_theorem4 population_growth start r hr
  refine ⟨original,?_⟩
  apply stage_reduction_of_limits start r hr
  · exact original
  · exact homogeneousLimits_of_theorem4 population_growth _ _ _

end StageGrowth.Paper
