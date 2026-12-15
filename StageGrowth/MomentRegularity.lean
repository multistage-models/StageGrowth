import StageGrowth.ClockRenewal
import StageGrowth.MeanSemigroup

open MeasureTheory Matrix Set
open scoped Matrix

namespace StageGrowth

/-- On bounded time intervals every stage count is bounded by the number of
cells born by the last time. That number has a finite second moment. -/
theorem coordinateSecond_intervalIntegrable {n : ℕ} (a : Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (ξ : Fin (n+1) → ℂ) (l h : ℝ) :
    IntervalIntegrable (coordinateSecond a r hr ξ) volume l h := by
  let st := fun _ : Fin 1 => a
  let μ := clockLaw 1 r hr
  let T := max l h
  let born (ω : Clocks (n+1) 1) := {c : Cell 1 | birthTime st ω c.1 c.2 ≤ T}
  let Z (ω : Clocks (n+1) 1) := ((born ω).ncard : ℝ)
  let K := ∑ i, ‖ξ i‖
  have mz : Measurable (fun ω => (born ω).ncard) := by
    apply measurable_ncard.comp
    apply measurable_set_iff.mpr
    intro c
    apply measurable_to_prop
    simpa only [preimage,mem_singleton_iff,eq_iff_iff,iff_true] using
      measurableSet_le (birth_measurable st c) (measurable_const (a := T))
  have iz := born_subset_square_integrable st r hr T born mz (fun _ _ _ h => h)
  let B (ω : Clocks (n+1) 1) := K^2 * Z ω^2
  have ib : Integrable B μ := iz.const_mul _
  have mx := (countCoordinate_joint st ξ).norm.pow_const 2
  have meas : StronglyMeasurable (coordinateSecond a r hr ξ) :=
    mx.stronglyMeasurable.integral_prod_right' (ν := μ)
  rw [intervalIntegrable_iff]
  letI : IsFiniteMeasure (volume.restrict (uIoc l h)) := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  apply Integrable.of_bound meas.aestronglyMeasurable (∫ ω, B ω ∂μ)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_uIoc] with t ht
  change ‖∫ ω, ‖countCoordinate st ξ t ω‖^2 ∂μ‖ ≤ _
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  have ix := coordinate_memLp_two st r hr ξ t
  apply integral_mono_ae ((memLp_two_iff_integrable_sq_norm ix.1).mp ix) ib
  filter_upwards [locallyFinite_ae st r hr,clocks_positive (f := 1) r hr] with ω hf hw
  have le (i) : (stageCount st t ω i : ℝ) ≤ Z ω := by
    change ((cellsInStage st ω t i).ncard : ℝ) ≤ ((born ω).ncard : ℝ)
    exact_mod_cast Set.ncard_le_ncard (t := born ω)
      (fun c hc => (occupied_sub_born st hw t i c hc).trans ht.2) (hf T)
  have bound : ‖countCoordinate st ξ t ω‖ ≤ K*Z ω := by
    apply (norm_sum_le ..).trans
    rw [show K*Z ω = ∑ i, ‖ξ i‖ * Z ω from Finset.sum_mul ..]
    apply Finset.sum_le_sum
    intro i _
    simp only [norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (le i) (norm_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans_eq (mul_pow ..)

/-- The unscaled mean for one initial cell, evaluated in the right
eigenvector. This is the first moment needed for the daughter cross term. -/
theorem coordinate_mean_exact {n : ℕ} (a : Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (ξ : Fin (n+1) → ℂ) (ρ : ℂ)
    (eig : generator (fun i => (r i : ℂ)) *ᵥ ξ = ρ • ξ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, countCoordinate (fun _ : Fin 1 => a) ξ t ω ∂clockLaw 1 r hr) = Complex.exp (t*ρ)*ξ a := by
  let st := fun _ : Fin 1 => a
  have it (i) := (stageCount_integrable st r hr t i).ofReal.const_mul (ξ i)
  unfold countCoordinate
  rw [integral_finsetSum _ (fun i _ => by simpa only [Complex.ofReal_natCast] using it i)]
  apply Eq.trans _ (congrFun ((expected_eigenvectors r hr ht ρ ξ).1 eig) a)
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul,mul_comm]
  congr 1

end StageGrowth
