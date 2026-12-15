import StageGrowth.FirstTransition
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory Set

namespace StageGrowth

noncomputable def coordinateSecond {n : ℕ} (a : Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (ξ : Fin (n+1) → ℂ) (t : ℝ) :=
  ∫ ω, ‖countCoordinate (fun _ : Fin 1 => a) ξ t ω‖^2 ∂clockLaw 1 r hr

/-- Condition an integrable observation on the founder's first clock.
When the clock has rung, the independent remaining clocks determine its
continuation. The survival term includes a founder still in its first stage. -/
private theorem split_clock {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    [Nonempty Γ] {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → ℝ} {D : Ω → Γ}
    (mU : Measurable U) (mD : Measurable D) (ind : IndepFun U D μ)
    {r t q : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (law : μ.map U = expMeasure r)
    (X : Ω → ℝ) (int : Integrable X μ) (H : ℝ → Γ → ℝ)
    (mH : Measurable (fun p : ℝ × Γ => H p.1 p.2))
    (eq : ∀ᵐ ω ∂μ, X ω = if U ω ≤ t then H (t-U ω) (D ω) else q) :
    (∫ ω, X ω ∂μ) = Real.exp (-(r*t))*q +
      ∫ u in Iic t, ∫ z, H (t-u) z ∂μ.map D ∂expMeasure r := by
  letI := isProbabilityMeasure_expMeasure hr
  let ν := μ.map D
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map mD.aemeasurable
  let f (p : ℝ × Γ) := if p.1 ≤ t then H (t-p.1) p.2 else q
  let pair (ω : Ω) := (U ω,D ω)
  have mp : Measurable pair := mU.prodMk mD
  have joint : μ.map pair = (expMeasure r).prod ν := by
    have e := (indepFun_iff_map_prod_eq_prod_map_map mU.aemeasurable mD.aemeasurable).mp ind
    rwa [law] at e
  have mf : Measurable f := Measurable.ite (measurableSet_le measurable_fst measurable_const)
    (mH.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)) measurable_const
  have fi : Integrable f ((expMeasure r).prod ν) := by
    rw [← joint,integrable_map_measure mf.aestronglyMeasurable mp.aemeasurable]
    exact int.congr eq
  have h := integral_congr_ae eq
  change _ = ∫ ω, f (pair ω) ∂μ at h
  rw [h,← integral_map mp.aemeasurable mf.aestronglyMeasurable,joint,integral_prod f fi]
  let g (u : ℝ) := ∫ z, f (u,z) ∂ν
  have gi : Integrable g (expMeasure r) := fi.integral_prod_left
  rw [← integral_add_compl (s := Iic t) measurableSet_Iic gi,add_comm]
  congr 1
  · have eqc : EqOn g (fun _ => q) (Iic t)ᶜ := by
      intro u hu
      simp [g,f,show ¬u ≤ t from hu]
    rw [setIntegral_congr_fun measurableSet_Iic.compl eqc,setIntegral_const,
      measureReal_compl measurableSet_Iic,probReal_univ,← cdf_eq_real,cdf_expMeasure_eq hr,if_pos ht]
    simp
  · apply setIntegral_congr_fun measurableSet_Iic
    intro u hu
    simp [g,f,show u ≤ t from hu,ν]

private theorem coordinate_after_advance {n : ℕ} (a : Fin n) (ξ : Fin (n+1) → ℂ)
    (ω η : Clocks (n+1) 1) (h : ∀ k, k ≠ (rootCell,a.castSucc) → η k = ω k)
    (v : ℝ) (hv : ω (rootCell,a.castSucc) ≤ v) :
    countCoordinate (fun _ => a.castSucc) ξ v ω =
      countCoordinate (fun _ => a.succ) ξ (v-ω (rootCell,a.castSucc)) η := by
  apply Finset.sum_congr rfl
  intro i _
  rw [counts_after_advance a ω η h hv i]

private theorem coordinate_skip_spent {n : ℕ} (a : Fin n) (ξ : Fin (n+1) → ℂ)
    (ω η : Clocks (n+1) 1) (h : ∀ k, k ≠ (rootCell,a.castSucc) → η k = ω k)
    {v : ℝ} (hv : 0 ≤ v) :
    countCoordinate (fun _ => a.succ) ξ v η = countCoordinate (fun _ => a.succ) ξ v ω := by
  let x := ω (rootCell,a.castSucc)
  have he : x ≤ v+x := le_add_of_nonneg_left hv
  have eq := (coordinate_after_advance a ξ ω η h (v+x) he).symm.trans
    (coordinate_after_advance a ξ ω ω (fun _ _ => rfl) (v+x) he)
  simpa only [show v+x-ω (rootCell,a.castSucc) = v from add_sub_cancel_right ..] using eq

/-- First-transition equation in a nonfinal stage. The first clock is
removed before using independence of its value and the continuation. -/
private theorem second_after_advance_frozen {n : ℕ} (a : Fin n) (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    (ξ : Fin (n+1) → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    coordinateSecond a.castSucc r hr ξ t = Real.exp (-(r a.castSucc*t))*‖ξ a.castSucc‖^2 +
      ∫ u in Iic t, ∫ z, ‖countCoordinate (fun _ : Fin 1 => a.succ) ξ (t-u) z‖^2
        ∂(clockLaw 1 r hr).map (fun ω => Function.update ω (rootCell,a.castSucc) 0) ∂expMeasure (r a.castSucc) := by
  let μ := clockLaw 1 r hr
  let p := (rootCell,a.castSucc)
  let U (ω : Clocks (n+1) 1) := ω p
  let D (ω : Clocks (n+1) 1) := Function.update ω p 0
  let H (v : ℝ) (ω : Clocks (n+1) 1) := ‖countCoordinate (fun _ : Fin 1 => a.succ) ξ v ω‖^2
  have same (ω : Clocks (n+1) 1) (k) (hk : k ≠ p) : D ω k = ω k := Function.update_of_ne hk ..
  have mD : Measurable D := measurable_update_left
  have hm : Measurable (fun v : ℝ × Clocks (n+1) 1 => H v.1 v.2) := (countCoordinate_joint _ ξ).norm.pow_const 2
  have int := (memLp_two_iff_integrable_sq_norm (coordinate_memLp_two (fun _ : Fin 1 => a.castSucc) r hr ξ t).1).mp
    (coordinate_memLp_two (fun _ : Fin 1 => a.castSucc) r hr ξ t)
  have eq := split_clock (μ := μ) (U := U) (measurable_pi_apply p) mD
    (updated_clocks_independent r hr p 0).symm (hr _) ht (clock_marginal r hr p)
    (fun ω => ‖countCoordinate (fun _ => a.castSucc) ξ t ω‖^2) int H hm
    (q := ‖ξ a.castSucc‖^2) (by
      filter_upwards [clocks_positive (f := 1) r hr] with ω hw
      by_cases h : U ω ≤ t
      · rw [if_pos h,coordinate_after_advance a ξ ω (D ω) (same ω) t h]
      · rw [if_neg h,coordinate_before_first _ ω hw ξ ht (lt_of_not_ge h)])
  exact eq

/-- First-transition equation in a nonfinal stage. The first clock is
removed before using independence of its value and the continuation. -/
theorem second_after_advance {n : ℕ} (a : Fin n) (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    (ξ : Fin (n+1) → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    coordinateSecond a.castSucc r hr ξ t = Real.exp (-(r a.castSucc*t))*‖ξ a.castSucc‖^2 +
      ∫ u in Iic t, coordinateSecond a.succ r hr ξ (t-u) ∂expMeasure (r a.castSucc) := by
  let μ := clockLaw 1 r hr
  let p := (rootCell,a.castSucc)
  let U (ω : Clocks (n+1) 1) := ω p
  let D (ω : Clocks (n+1) 1) := Function.update ω p 0
  let H (v : ℝ) (ω : Clocks (n+1) 1) := ‖countCoordinate (fun _ : Fin 1 => a.succ) ξ v ω‖^2
  have same (ω : Clocks (n+1) 1) (k) (hk : k ≠ p) : D ω k = ω k := Function.update_of_ne hk ..
  have mD : Measurable D := measurable_update_left
  have eq := second_after_advance_frozen a r hr ξ ht
  apply eq.trans
  congr 1
  apply setIntegral_congr_fun measurableSet_Iic
  intro u hu
  have mh : Measurable (H (t-u)) := (countCoordinate_measurable _ ξ (t-u)).norm.pow_const 2
  change (∫ z, H (t-u) z ∂μ.map D) = ∫ ω, H (t-u) ω ∂μ
  rw [integral_map (μ := μ) mD.aemeasurable mh.aestronglyMeasurable]
  apply integral_congr_ae
  apply ae_of_all
  intro ω
  exact congrArg (fun z : ℂ => ‖z‖^2) (coordinate_skip_spent a ξ ω (D ω) (same ω) (sub_nonneg.mpr hu))

/-- At the last stage the first clock is the entire residual lifetime.
Its two independent daughters contribute the cross term in Lemma 8. -/
theorem second_after_division {n : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    (ξ : Fin (n+1) → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    let a := Fin.last n
    coordinateSecond a r hr ξ t = Real.exp (-(r a*t))*‖ξ a‖^2 +
      ∫ u in Iic t, 2 * coordinateSecond 0 r hr ξ (t-u) +
        2 * ‖∫ ω, countCoordinate (fun _ : Fin 1 => 0) ξ (t-u) ω ∂clockLaw 1 r hr‖^2 ∂expMeasure (r a) := by
  let a := Fin.last n
  let μ := clockLaw 1 r hr
  let U := founderLifetime a
  let D := @daughterClocks (n+1)
  have life (ω : Clocks (n+1) 1) : U ω = ω (rootCell,a) := root_first_exit a ω
  have mU : Measurable U := elapsed_measurable _ _ _
  have mD : Measurable D := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have law : μ.map U = expMeasure (r a) := (congrArg (Measure.map · μ) (funext life)).trans (clock_marginal r hr _)
  let H (v : ℝ) (ω : Clocks (n+1) 2) := ‖countCoordinate (fun _ : Fin 2 => 0) ξ v ω‖^2
  have hm : Measurable (fun p : ℝ × Clocks (n+1) 2 => H p.1 p.2) := (countCoordinate_joint _ ξ).norm.pow_const 2
  have int := (memLp_two_iff_integrable_sq_norm (coordinate_memLp_two (fun _ : Fin 1 => a) r hr ξ t).1).mp
    (coordinate_memLp_two (fun _ : Fin 1 => a) r hr ξ t)
  have eq := split_clock mU mD (lifetime_daughters_independent a r hr) (hr _) ht law
    (fun ω => ‖countCoordinate (fun _ => a) ξ t ω‖^2) int H hm (q := ‖ξ a‖^2) (by
      filter_upwards [clocks_positive (f := 1) r hr] with ω hw
      by_cases h : U ω ≤ t
      · rw [if_pos h]
        simp only [H,countCoordinate,stageCount_after_division a ω hw t h,U,D]
      · rw [if_neg h,coordinate_before_first _ ω hw ξ ht (by simpa only [← life ω] using lt_of_not_ge h)])
  apply eq.trans
  congr 1
  apply setIntegral_congr_fun measurableSet_Iic
  intro u _
  change (∫ ω, H (t-u) ω ∂(clockLaw 1 r hr).map daughterClocks) = _
  rw [daughterClocks_law]
  exact daughter_second_moment r hr ξ _

end StageGrowth
