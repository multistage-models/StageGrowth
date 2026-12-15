import StageGrowth.DaughterMoments
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory Set

namespace StageGrowth

/-- The founder's contribution after division, integrated over its actual
lifetime. Conditional on division at u, observe two independent daughters
at t-u. The bound by the original squared coordinate justifies Fubini. -/
theorem post_division_second_moment {n : ℕ} (a : Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (ξ : Fin (n+1) → ℂ) (t : ℝ) :
    let μ := clockLaw 1 r hr
    let T := founderLifetime a
    let X := countCoordinate (fun _ : Fin 1 => 0) ξ
    (∫ ω in {ω | T ω ≤ t}, ‖countCoordinate (fun _ : Fin 1 => a) ξ t ω‖^2 ∂μ) =
      ∫ u in Iic t, 2 * (∫ ω, ‖X (t-u) ω‖^2 ∂μ) + 2 * ‖∫ ω, X (t-u) ω ∂μ‖^2 ∂μ.map T := by
  let μ := clockLaw 1 r hr
  let ν := clockLaw 2 r hr
  let T := founderLifetime a
  let D := @daughterClocks (n+1)
  let pair (ω : Clocks (n+1) 1) := (T ω,D ω)
  let A := countCoordinate (fun _ : Fin 1 => a) ξ t
  let Y := countCoordinate (fun _ : Fin 2 => 0) ξ
  let H (p : ℝ × Clocks (n+1) 2) := if p.1 ≤ t then ‖Y (t-p.1) p.2‖^2 else 0
  have mt : Measurable T := elapsed_measurable _ _ _
  have md : Measurable D := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have mp : Measurable pair := mt.prodMk md
  have law : μ.map pair = (μ.map T).prod ν := by
    have ind := lifetime_daughters_independent a r hr
    have e := (indepFun_iff_map_prod_eq_prod_map_map mt.aemeasurable md.aemeasurable).mp ind
    rw [daughterClocks_law] at e
    exact e
  have mh : Measurable H := by
    apply Measurable.ite (measurableSet_le measurable_fst measurable_const) _ measurable_const
    exact ((countCoordinate_joint _ ξ).comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd)).norm.pow_const 2
  have obs : MeasurableSet {ω | T ω ≤ t} := measurableSet_le mt measurable_const
  have eq : H ∘ pair =ᵐ[μ] {ω | T ω ≤ t}.indicator (fun ω => ‖A ω‖^2) := by
    filter_upwards [clocks_positive (f := 1) r hr] with ω hw
    by_cases h : T ω ≤ t
    · have counts := stageCount_after_division a ω hw t h
      rw [indicator_of_mem (show ω ∈ _ from h)]
      simp only [Function.comp_apply,H,pair,if_pos h]
      simp only [A,Y,countCoordinate,counts,T,D]
    · rw [indicator_of_notMem (show ω ∉ _ from h)]
      simp [H,pair,h]
  have hA := (memLp_two_iff_integrable_sq_norm (coordinate_memLp_two (fun _ : Fin 1 => a) r hr ξ t).1).mp
    (coordinate_memLp_two (fun _ : Fin 1 => a) r hr ξ t)
  have ih : Integrable H ((μ.map T).prod ν) := by
    rw [← law,integrable_map_measure mh.aestronglyMeasurable mp.aemeasurable]
    exact (hA.indicator obs).congr eq.symm
  dsimp only
  rw [← integral_indicator obs]
  change (∫ ω, {ω | T ω ≤ t}.indicator (fun ω => ‖A ω‖^2) ω ∂μ) = _
  rw [integral_congr_ae eq.symm]
  change (∫ ω, H (pair ω) ∂μ) = _
  rw [← integral_map mp.aemeasurable mh.aestronglyMeasurable,law,integral_prod H ih,
    ← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  apply ae_of_all
  intro u
  by_cases hu : u ≤ t
  · rw [indicator_of_mem (show u ∈ Iic t from hu)]
    simp only [H,if_pos hu]
    exact daughter_second_moment r hr ξ (t-u)
  · rw [indicator_of_notMem (show u ∉ Iic t from hu)]
    simp [H,hu]

end StageGrowth
