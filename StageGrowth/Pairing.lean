import StageGrowth.Paper

open MeasureTheory Filter Topology

namespace StageGrowth.Paper

/-- Conclusions of Theorems 4 and 5 after substituting the dominant eigenpair of
Proposition 6. Each model lives on its own probability space. -/
def HomogeneousLimits {n f : ℕ} (start : Fin (f+1) → Fin (n+1)) (r : ℝ) (hr : 0 < r) : Prop :=
  ∀ᵐ ω ∂clockLaw (f+1) (fun _ : Fin (n+1) => r) (fun _ => hr),
    Tendsto (fun t => Real.log (total (stageCount start t ω))/t)
      atTop (𝓝 (growthRate (n+1) r)) ∧
    ∀ j, Tendsto (fun t => proportion (stageCount start t ω) j)
      atTop (𝓝 (stageWeight (n+1) (divisionRoot (n+1))⁻¹ j.val))

private def firstInPair {n : ℕ} (j : Fin (n+1)) : Fin (2*(n+1)) := ⟨2*j.val, by omega⟩
private def secondInPair {n : ℕ} (j : Fin (n+1)) : Fin (2*(n+1)) := ⟨2*j.val+1, by omega⟩

/-- The two conclusions of Theorem 10 with the reduced rates and the
initial state obtained by pairing adjacent stages. -/
def StageReduction {n f : ℕ}
    (start : Fin (f+1) → Fin (2*(n+1))) (r : ℝ) (hr : 0 < r) : Prop :=
    let m := n+1
    let reduced : Fin (f+1) → Fin (n+1) := fun i => ⟨(start i).val / 2, by omega⟩
    let r' := r/(1+divisionRoot (2*m))
    have hr' : 0 < r' := div_pos hr (by
      have := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (1/((2*m:ℕ):ℝ))
      unfold divisionRoot; linarith)
    (∀ᵐ ω ∂clockLaw (f+1) (fun _ : Fin (2*m) => r) (fun _ => hr),
      Tendsto (fun t => Real.log (total (stageCount start t ω))/t)
        atTop (𝓝 (growthRate m r')) ∧
      ∀ j, Tendsto (fun t => proportion (stageCount start t ω) (firstInPair j) +
        proportion (stageCount start t ω) (secondInPair j)) atTop
        (𝓝 (stageWeight m (divisionRoot m)⁻¹ j.val))) ∧
    HomogeneousLimits reduced r' hr'

/-- Theorem 10 from the individual models' limits. Both populations have the
same deterministic growth exponent. For every pair, both observed fractions
converge almost surely to the same deterministic number. The reduced initial
state groups each founder's original stage with its neighbour. -/
theorem stage_reduction_of_limits {n f : ℕ}
    (start : Fin (f+1) → Fin (2*(n+1))) (r : ℝ) (hr : 0 < r) :
    let m := n+1
    let reduced : Fin (f+1) → Fin (n+1) := fun i => ⟨(start i).val / 2, by omega⟩
    let r' := r/(1+divisionRoot (2*m))
    have hr' : 0 < r' := div_pos hr (by
      have := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (1/((2*m:ℕ):ℝ))
      unfold divisionRoot; linarith)
    HomogeneousLimits start r hr → HomogeneousLimits reduced r' hr' →
    StageReduction start r hr := by
  dsimp only
  intro original reduced
  refine ⟨?_,reduced⟩
  filter_upwards [original] with ω h
  refine ⟨?_,fun j => ?_⟩
  · rw [paired_growth_rate]; exact h.1
  · have pair := (h.2 (firstInPair j)).add (h.2 (secondInPair j))
    rw [← (reduction_formulas (n+1) j.val r).2]
    exact pair

end StageGrowth.Paper
