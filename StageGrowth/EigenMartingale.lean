import StageGrowth.ConditionalMean
import StageGrowth.Moments

open MeasureTheory Matrix Set Filter Topology
open scoped NNReal Matrix

namespace StageGrowth

private theorem coordinate_on_event {n : ℕ} (a : Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (ξ : Fin (n+1) → ℂ) (ρ : ℂ)
    (eig : generator (fun i => (r i : ℂ)) *ᵥ ξ = ρ • ξ)
    (s t : ℝ≥0) (hst : s ≤ t) {E : Set (Clocks (n+1) 1)}
    (obs : MeasurableSet[countFiltration (fun _ => a) s] E) :
    let m (v : ℝ) (i : Fin (n+1)) := ∫ ω in E, (stageCount (fun _ => a) v ω i : ℝ) ∂clockLaw 1 r hr
    let h (v : ℝ) := Complex.exp (-ρ*v) * ((fun i => (m v i : ℂ)) ⬝ᵥ ξ)
    h s = h t := by
  let st := fun _ : Fin 1 => a
  let A := generator (fun i => (r i : ℂ))
  let m (v : ℝ) (i : Fin (n+1)) := ∫ ω in E, (stageCount st v ω i : ℝ) ∂clockLaw 1 r hr
  let f (v : ℝ) := fun i => (m v i : ℂ)
  let L : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun z => z ⬝ᵥ ξ
      map_add' := fun _ _ => add_dotProduct ..
      map_smul' := fun _ _ => smul_dotProduct .. }
  let g (v : ℝ) := L (f v)
  let e (v : ℝ) := Complex.exp (-ρ*v)
  let h (v : ℝ) := e v * g v
  have ode := event_mean_ode a r hr s obs
  have fc : ContinuousOn f (Ici (s:ℝ)) := continuousOn_pi.mpr fun i =>
    Complex.continuous_ofReal.comp_continuousOn (ode.1 i)
  have hc : ContinuousOn h (Ici (s:ℝ)) :=
    (show Continuous e by dsimp [e]; fun_prop).continuousOn.mul
      (L.toContinuousLinearMap.continuous.comp_continuousOn fc)
  have hd (v : ℝ) (hv : (s:ℝ) ≤ v) : HasDerivWithinAt h 0 (Ici v) v := by
    have fd : HasDerivWithinAt f (f v ᵥ* A) (Ici v) v := by
      apply hasDerivWithinAt_pi.mpr
      intro i
      apply (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt v (ode.2 v hv i)).congr_deriv
      change ((_ : ℝ) : ℂ) = (f v ᵥ* generator _) i
      rw [row_generator]
      induction i using Fin.cases <;> simp [incoming,f,mul_comm,m,st]
    have gd : HasDerivWithinAt g (ρ * g v) (Ici v) v := by
      have d := (L.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt v fd
      apply d.congr_deriv
      change (f v ᵥ* A) ⬝ᵥ ξ = _
      rw [← dotProduct_mulVec,show A *ᵥ ξ = _ from eig,dotProduct_smul]
      rfl
    have ed : HasDerivAt e (e v * (-ρ)) v := by
      have d := (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul (-ρ)
      simpa [e] using d.cexp
    apply (ed.hasDerivWithinAt.mul gd).congr_deriv
    ring
  have eq := ODE_solution_unique_of_mem_Icc_right (a := (s:ℝ)) (b := (t:ℝ))
    (v := fun (_ : ℝ) (_ : ℂ) => (0:ℂ)) (s := fun _ => univ)
    (fun _ _ => (LipschitzWith.const 0).lipschitzOnWith)
    (hc.mono Icc_subset_Ici_self) (fun v hv => hd v hv.1) (fun _ _ => mem_univ _)
    (g := fun _ : ℝ => h s) continuousOn_const (fun v _ => (hasDerivAt_const v _).hasDerivWithinAt)
    (fun _ _ => mem_univ _) rfl
  exact (eq ⟨hst,le_rfl⟩).symm

/-- Athreya's eigenvector martingale, for a single founder in any stage.
The conditional-mean ODE gives zero drift for its exponentially scaled
coordinate on every event observed by the earlier time. -/
theorem eigenCoordinate_martingale {n : ℕ} (a : Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (ξ : Fin (n+1) → ℂ) (ρ : ℂ)
    (eig : generator (fun i => (r i : ℂ)) *ᵥ ξ = ρ • ξ) :
    let st := fun _ : Fin 1 => a
    Martingale (fun (t : ℝ≥0) ω => Complex.exp (-ρ*(t:ℝ)) *
      ∑ i, ξ i * (stageCount st t ω i : ℂ)) (countFiltration st) (clockLaw 1 r hr) := by
  let st := fun _ : Fin 1 => a
  let μ := clockLaw 1 r hr
  let F := countFiltration st
  let X (t : ℝ≥0) (ω : Clocks (n+1) 1) := Complex.exp (-ρ*(t:ℝ)) *
    ∑ i, ξ i * (stageCount st t ω i : ℂ)
  have ad : StronglyAdapted F X := by
    intro t
    have v := (counts_adapted st t).measurable
    apply Measurable.stronglyMeasurable
    exact measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
      measurable_const.mul ((measurable_of_countable (f := fun z : ℕ => (z:ℂ))).comp ((measurable_pi_apply i).comp v)))
  have termInt (v : ℝ≥0) (i) :
      Integrable (fun ω => ξ i * (stageCount st v ω i : ℂ)) μ := by
    simpa only [Complex.ofReal_natCast] using (stageCount_integrable st r hr v i).ofReal.const_mul (ξ i)
  have int (v : ℝ≥0) : Integrable (X v) μ :=
    (integrable_finsetSum _ (fun i _ => termInt v i)).const_mul _
  refine ⟨ad,fun s t hst => ?_⟩
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (int t)
    (fun _ _ _ => (int s).integrableOn) _ (ad s).aestronglyMeasurable
  intro E obs _
  let m (v : ℝ) (i : Fin (n+1)) := ∫ ω in E, (stageCount st v ω i : ℝ) ∂μ
  have integral (v : ℝ≥0) : (∫ ω in E, X v ω ∂μ) =
      Complex.exp (-ρ*(v:ℝ)) * ((fun i => (m v i : ℂ)) ⬝ᵥ ξ) := by
    unfold X
    rw [integral_const_mul,integral_finsetSum _ (fun i _ => (termInt v i).integrableOn)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul]
    change ξ i * _ = (m v i : ℂ) * ξ i
    rw [mul_comm]
    congr 1
    simpa only [Complex.ofReal_natCast] using
      (integral_complex_ofReal (μ := μ.restrict E) (f := fun ω => (stageCount st v ω i : ℝ)))
  exact (integral s).trans ((coordinate_on_event a r hr ξ ρ eig s t hst obs).trans (integral t).symm)

end StageGrowth
