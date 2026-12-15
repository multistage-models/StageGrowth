import StageGrowth.ActiveClocks
import StageGrowth.ExponentialResidual

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace StageGrowth

private theorem frozen_independent {n f : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    (A : Finset (StageClock n f)) (s : ℝ≥0) :
    IndepFun (freezeActive A s) (fun ω : Clocks (n+1) f => fun p : A => ω p) (clockLaw f r hr) := by
  let m (j : StageClock n f) := MeasurableSpace.comap (fun ω : Clocks (n+1) f => ω j) inferInstance
  let S : Set (StageClock n f) := A
  have ind : iIndep m (clockLaw f r hr) := clocks_independent r hr
  have sep := indep_iSup_of_disjoint (fun p => (measurable_pi_apply p).comap_le) ind
    (disjoint_compl_left (a := S))
  apply indep_of_indep_of_le_left (indep_of_indep_of_le_right sep ?_)
  · apply Measurable.comap_le
    refine @measurable_pi_lambda _ _ _ (⨆ p ∈ Sᶜ, m p) _ _ ?_
    intro p
    by_cases h : p ∈ A
    · simp [freezeActive,h]
    · simp only [freezeActive,if_neg h]
      exact measurable_iff_comap_le.mpr (le_iSup_of_le p (le_iSup_of_le (show p ∈ Sᶜ from h) le_rfl))
  · apply Measurable.comap_le
    refine @measurable_pi_lambda _ _ _ (⨆ p ∈ S, m p) _ _ ?_
    intro p
    exact measurable_iff_comap_le.mpr (le_iSup_of_le p.val (le_iSup_of_le p.property le_rfl))

noncomputable def residualTime {n f : ℕ} (start : Fin f → Fin (n+1)) (s : ℝ≥0)
    (p : StageClock n f) (ω : Clocks (n+1) f) := ω p - ((s:ℝ)-entryTime start ω p)

theorem measurable_residualTime {n f : ℕ} (start : Fin f → Fin (n+1)) (s : ℝ≥0) (p : StageClock n f) :
    Measurable (residualTime start s p) :=
  (measurable_pi_apply p).sub (measurable_const.sub ((birth_measurable start p.1).add (elapsed_measurable start p.1 _)))

/-- Given any event in the count history through s and the labels of the
active stages, their residual durations have the independent exponential
law with the corresponding stage rates. This also covers zero-mass events. -/
theorem active_residual_law {n f : ℕ} (start : Fin f → Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (s : ℝ≥0) (A : Finset (StageClock n f))
    {E : Set (Clocks (n+1) f)} (obs : MeasurableSet[countFiltration start s] E) :
    let μ := clockLaw f r hr
    let D := E ∩ {ω | activeClocks start s ω = A}
    (μ.restrict D).map (fun ω p => residualTime start s (p : A) ω) =
      μ D • Measure.pi (fun p : A => expMeasure (r p.val.2)) := by
  let μ := clockLaw f r hr
  let D := E ∩ {ω | activeClocks start s ω = A}
  let η := freezeActive A s
  let X (ω : Clocks (n+1) f) (p : A) := ω p
  let rate (p : A) := r p.val.2
  let ν := Measure.pi fun p : A => expMeasure (rate p)
  letI (p : A) := isProbabilityMeasure_expMeasure (hr p.val.2)
  let ρ := μ.map η
  let age (z : Clocks (n+1) f) (p : A) := (s:ℝ)-entryTime start z p
  have mD : MeasurableSet D := ((countFiltration start).le s _ obs).inter (measurable_active_configuration ..)
  have mη := measurable_freezeActive A s
  have mX : Measurable X := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have law : μ.map X = ν := by
    letI (p : StageClock n f) := isProbabilityMeasure_expMeasure (hr p.2)
    exact Measure.infinitePi_map_restrict _
  have joint : μ.map (fun ω => (η ω,X ω)) = ρ.prod ν :=
    ((frozen_independent r hr A s).map_prod_eq_prod_map_map mη.aemeasurable mX.aemeasurable).trans (by rw [law])
  have mage (p : A) : Measurable (fun z => age z p) :=
    measurable_const.sub ((birth_measurable start p.val.1).add (elapsed_measurable start p.val.1 _))
  let alive (z) := univ.pi (fun p : A => Ioi (age z p))
  let C := ∫⁻ z, D.indicator (fun z => ν (alive z)) z ∂ρ
  let R (ω) (p : A) := residualTime start s p ω
  have mR : Measurable R := measurable_pi_lambda _ fun p => measurable_residualTime ..
  have calcMass (B : Set (A → ℝ)) (mB : MeasurableSet B) :
      μ (R ⁻¹' B ∩ D) = C * ν B := by
    let H : Set (Clocks (n+1) f × (A → ℝ)) := {q | q.1 ∈ D ∧
      (∀ p, age q.1 p < q.2 p) ∧ (fun p => q.2 p - age q.1 p) ∈ B}
    have mH : MeasurableSet H := by
      apply (mD.preimage measurable_fst).inter
      apply MeasurableSet.inter _ (mB.preimage (measurable_pi_lambda _ (fun p =>
        ((measurable_pi_apply p).comp measurable_snd).sub ((mage p).comp measurable_fst))))
      change MeasurableSet {q : Clocks (n+1) f × (A → ℝ) | ∀ p : A, age q.1 p < q.2 p}
      rw [setOf_forall]
      exact MeasurableSet.iInter fun p => measurableSet_lt ((mage p).comp measurable_fst) ((measurable_pi_apply p).comp measurable_snd)
    have event : (R ⁻¹' B ∩ D : Set (Clocks (n+1) f)) =ᵐ[μ] (fun ω => (η ω,X ω)) ⁻¹' H := by
      filter_upwards [clocks_positive (f := f) r hr] with ω hw
      have frozen := freeze_history start s A obs ω hw
      have eq : ω ∈ D ↔ η ω ∈ D ∧ ∀ p : A, age (η ω) p < X ω p := by
        simpa only [D,Set.mem_inter_iff,Set.mem_setOf_eq,Subtype.forall,age,X,η] using frozen
      by_cases good : ω ∈ D
      · have val : R ω = fun p => X ω p - age (η ω) p := funext fun p =>
          congrArg (fun x => ω p - ((s:ℝ)-x)) (active_entry_frozen start s A ω hw good.2 p)
        apply propext
        change (R ω ∈ B ∧ ω ∈ D) ↔ η ω ∈ D ∧ (∀ p : A, age (η ω) p < X ω p) ∧ (fun p => X ω p - age (η ω) p) ∈ B
        rw [val]
        tauto
      · exact propext (by
          change (_ ∧ ω ∈ D) ↔ (η ω ∈ D ∧ (∀ p : A, age (η ω) p < X ω p) ∧ _)
          tauto)
    rw [measure_congr event,← Measure.map_apply (mη.prodMk mX) mH,joint,Measure.prod_apply mH]
    have sectionLaw (z) : ν (Prod.mk z ⁻¹' H) = D.indicator (fun z => ν (alive z)) z * ν B := by
      by_cases good : z ∈ D
      · rw [indicator_of_mem good]
        have positive (p : A) : 0 ≤ age z p := by
          have occ : (p : StageClock n f) ∈ activeClocks start s z := by rw [good.2]; exact p.property
          exact sub_nonneg.mpr occ.2.1
        have h := product_exponential_residual rate (age z) (fun p => hr p.val.2) positive
        have val := congrArg (fun m : Measure (A → ℝ) => m B) h
        change ((ν.restrict (alive z)).map (fun x i => x i-age z i)) B = (ν (alive z) • ν) B at val
        rw [Measure.map_apply (measurable_pi_lambda _ fun i => (measurable_pi_apply i).sub_const _) mB,
          Measure.restrict_apply (mB.preimage (measurable_pi_lambda _ fun i => (measurable_pi_apply i).sub_const _)),
          Measure.smul_apply,smul_eq_mul] at val
        convert val using 2
        ext x
        simp [H,good,alive,and_comm]
      · have empty : Prod.mk z ⁻¹' H = ∅ := by ext; simp [H,good]
        simp [empty,good]
    simp_rw [sectionLaw]
    exact lintegral_mul_const' (ν B) _ (measure_ne_top _ _)
  have mass := calcMass univ MeasurableSet.univ
  simp only [preimage_univ,univ_inter,measure_univ,mul_one] at mass
  apply Measure.ext
  intro B mB
  change ((μ.restrict D).map R) B = (μ D • ν) B
  rw [Measure.map_apply mR mB,Measure.restrict_apply (mB.preimage mR),Measure.smul_apply,smul_eq_mul,mass]
  exact calcMass B mB

end StageGrowth
