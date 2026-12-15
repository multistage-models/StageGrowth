import StageGrowth.Athreya1968
import StageGrowth.HomogeneousLimits

open MeasureTheory Matrix
open scoped NNReal Matrix

namespace StageGrowth.Paper

/-- The strict real-part gap for the mode specified in Lemmas 7 and 8. -/
theorem nondominant_real_part_lt {m : ℕ} {r : ℝ} (hr : 0 < r) {k : Fin (m+2)}
    {ξ : Fin (m+2) → ℂ} (mode : NondominantMode r k ξ) :
    ((r:ℂ)*(stageRoot (m+2) k-1)).re < growthRate (m+2) r := by
  let ρ := (r : ℂ)*(stageRoot (m+2) k-1)
  let d := growthRate (m+2) r
  obtain ⟨nonzeroMode, nonzeroVector, eigenvector⟩ := mode
  have ez : IsEigenvalue (generator (fun _ : Fin (m+2) => (r:ℂ))) ρ := ⟨ξ, nonzeroVector, eigenvector⟩
  have zeroMode : (r:ℂ)*(stageRoot (m+2) 0-1) = (d:ℂ) := by simp [d,stageRoot,growthRate]
  have different : ρ ≠ d := by
    intro same
    have distinctModes := spectrum_injective (n := m+1) (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0)
    exact nonzeroMode (distinctModes (same.trans zeroMode.symm))
  exact (geometric_perron_left (m+1) hr).real_part_lt ρ ez different

/-- Lemma 7. The eigenvector martingale has constant expectation. Changing
the exponential normalization gives the first moment and its decay rate. -/
theorem first_moment : FirstMomentStatement := by
  intro m r hr k ξ mode
  let st := fun _ : Fin 1 => (0 : Fin (m+2))
  let rates := fun _ : Fin (m+2) => r
  let ρ := (r : ℂ)*(stageRoot (m+2) k-1)
  let d := growthRate (m+2) r
  let μ := clockLaw 1 rates (fun _ => hr)
  let X (t : ℝ) (ω : Clocks (m+2) 1) := ∑ i, ξ i * (stageCount st t ω i : ℂ)
  have init : ∀ᵐ ω ∂μ, X 0 ω = ξ 0 := by
    filter_upwards [stageCount_zero st rates (fun _ => hr)] with ω hw
    unfold X
    rw [Finset.sum_eq_single 0]
    · have h := hw 0
      have univ : {i : Fin 1 | st i = 0} = Set.univ := by ext; simp [st]
      rw [univ] at h
      simp [h]
    · intro i _ ne
      have h := hw i
      have empty : {j : Fin 1 | st j = i} = ∅ := by ext; simp [st,Ne.symm ne]
      simp [empty] at h
      simp [h]
    · simp
  have gap := nondominant_real_part_lt hr mode
  obtain ⟨_, _, eigenvector⟩ := mode
  have martingale := Athreya1968.proposition2 0 rates (fun _ => hr) ξ ρ eigenvector
  obtain ⟨_, decayRate, convergence⟩ :=
    first_moment_of_martingale μ (countFiltration st) X (ξ 0) ρ d init martingale gap
  exact ⟨convergence, decayRate⟩

end StageGrowth.Paper
