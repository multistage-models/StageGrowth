import StageGrowth.History

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace StageGrowth

/-- After replacing one coordinate by a fixed value, the entire resulting
array is independent of the original value of that clock. -/
theorem updated_clocks_independent {n f : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    (p : Cell f × Fin (n+1)) (x : ℝ) :
    IndepFun (fun ω : Clocks (n+1) f => Function.update ω p x)
      (fun ω => ω p) (clockLaw f r hr) := by
  classical
  let m (j : Cell f × Fin (n+1)) := MeasurableSpace.comap (fun ω : Clocks (n+1) f => ω j) inferInstance
  let S := {j | j ≠ p}
  have ind : iIndep m (clockLaw f r hr) := clocks_independent r hr
  have hd : Disjoint S {p} := by simp [S, Set.disjoint_singleton_right]
  have sep := indep_iSup_of_disjoint (fun j => (measurable_pi_apply j).comap_le) ind hd
  simp only [Set.mem_singleton_iff,iSup_iSup_eq_left] at sep
  apply indep_of_indep_of_le_left sep
  apply Measurable.comap_le
  refine @measurable_pi_lambda _ _ _ (⨆ j ∈ S, m j) _ _ ?_
  intro j
  by_cases h : j = p
  · subst j
    simp
  · simp only [Function.update_of_ne h]
    apply measurable_iff_comap_le.mpr
    exact le_iSup_of_le j (le_iSup_of_le (show j ∈ S from h) le_rfl)

/-- Conditional single-cell flux in the history of the stage counts.
On a history event observed at s we count completions in (s,t] and occupancy
over the same interval. Replacing the clock by a value beyond s freezes the
history whenever the cell can still contribute to either side. -/
theorem cell_exit_on_history {n f : ℕ} (start : Fin f → Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (c : Cell f) (i : Fin (n+1)) (s t : ℝ≥0) (hst : s ≤ t)
    {E : Set (Clocks (n+1) f)} (obs : MeasurableSet[countFiltration start s] E) :
    let μ := clockLaw f r hr
    μ.real {ω | ω ∈ E ∧ c ∈ cellsExited start ω t i ∧ c ∉ cellsExited start ω s i} =
      r i * ∫ v in (s:ℝ)..(t:ℝ), μ.real {ω | ω ∈ E ∧ c ∈ cellsInStage start ω v i} := by
  classical
  let μ := clockLaw f r hr
  let η (ω : Clocks (n+1) f) := Function.update ω (c,i) ((s:ℝ)+1)
  let entry (ω : Clocks (n+1) f) := birthTime start ω c.1 c.2 + elapsed start ω c i.val
  let X (ω : Clocks (n+1) f) := ω (c,i)
  let stop (ω : Clocks (n+1) f) := if ω ∈ E then entry ω else (t:ℝ)+1
  let B := stop ∘ η
  have valid : initialStage start c ≤ i ∨ ¬initialStage start c ≤ i := em _
  rcases valid with valid | skip
  swap
  · simp [cellsExited,cellsInStage,skip]
  have mE := (countFiltration start).le s _ obs
  have mX : Measurable X := measurable_pi_apply _
  have mη : Measurable η := measurable_update_left
  have me : Measurable entry := (birth_measurable start c).add (elapsed_measurable start c _)
  have mstop : Measurable stop := me.ite mE measurable_const
  have mB : Measurable B := mstop.comp mη
  have ind : IndepFun B X μ := (updated_clocks_independent r hr (c,i) ((s:ℝ)+1)).comp
    mstop measurable_id
  have same (ω : Clocks (n+1) f) (p) (hp : p ≠ (c,i)) : ω p = η ω p :=
    (Function.update_of_ne hp _ _).symm
  have entry_eq (ω) : entry ω = entry (η ω) := stage_entry_eq_of_eq_except start c i (same ω)
  have enon (ω : Clocks (n+1) f) (hw : ∀ p, 0 < ω p) : 0 ≤ entry ω :=
    add_nonneg (birth_nonneg start hw ..) (elapsed_nonneg start hw ..)
  have future (ω) (hw : ∀ p, 0 < ω p) (h : (s:ℝ) < entry ω + X ω) :
      ω ∈ E ↔ η ω ∈ E := by
    have pos (p) : 0 < η ω p := by
      by_cases hp : p = (c,i)
      · subst p; simp [η]; positivity
      · rw [← same _ _ hp]; exact hw _
    apply history_event_congr start obs
    intro v hv
    apply counts_agree_before_exit start hw pos c i valid (same ω) s _ _ v hv
    · simpa only [elapsed_succ start ω c i valid,← add_assoc] using h
    · rw [elapsed_succ start (η ω) c i valid,← add_assoc]
      change (s:ℝ) < entry (η ω) + η ω (c,i)
      rw [← entry_eq]
      simp only [η,Function.update_self]
      linarith [enon ω hw]
  have Bpos : ∀ᵐ ω ∂μ, 0 ≤ B ω := by
    filter_upwards [clocks_positive (f := f) r hr] with ω hw
    dsimp [B,stop]
    split_ifs
    · rw [← entry_eq]; exact enon ω hw
    · positivity
  have flux (u : ℝ≥0) := exponential_stage_flux mB mX Bpos ind (hr i)
    (clock_marginal r hr (c,i)) u.coe_nonneg
  let p (v : ℝ) := μ.real {ω | B ω ≤ v ∧ v < B ω + X ω}
  have pm : Measurable p := (measurable_measure_prodMk_left (ν := μ) (s :=
    {q : ℝ × Clocks (n+1) f | B q.2 ≤ q.1 ∧ q.1 < B q.2 + X q.2})
    ((measurableSet_le (mB.comp measurable_snd) measurable_fst).inter
      (measurableSet_lt measurable_fst ((mB.add mX).comp measurable_snd)))).ennreal_toReal
  have pint (a b : ℝ) : IntervalIntegrable p volume a b := by
    rw [intervalIntegrable_iff]
    letI : IsFiniteMeasure (volume.restrict (uIoc a b)) := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    apply Integrable.of_bound pm.aestronglyMeasurable 1
    exact .of_forall fun _ => (Real.norm_of_nonneg measureReal_nonneg).trans_le measureReal_le_one
  have measurable_ex (v : ℝ) : MeasurableSet {ω | B ω + X ω ≤ v} :=
    measurableSet_le (mB.add mX) measurable_const
  have expast : {ω | B ω + X ω ≤ (s:ℝ)} ⊆ {ω | B ω + X ω ≤ (t:ℝ)} := fun ω (h : B ω+X ω ≤ (s:ℝ)) => h.trans (show (s:ℝ) ≤ t from hst)
  have event_eq : {ω | ω ∈ E ∧ c ∈ cellsExited start ω t i ∧ c ∉ cellsExited start ω s i} =ᵐ[μ]
      ({ω | B ω + X ω ≤ (t:ℝ)} \ {ω | B ω + X ω ≤ (s:ℝ)}) := by
    filter_upwards [clocks_positive (f := f) r hr] with ω hw
    have hx : 0 < X ω := hw _
    change (ω ∈ E ∧ (initialStage start c ≤ i ∧ _ ≤ (t:ℝ)) ∧
        ¬(initialStage start c ≤ i ∧ _ ≤ (s:ℝ))) =
      (B ω + X ω ≤ (t:ℝ) ∧ ¬B ω + X ω ≤ (s:ℝ))
    simp only [valid,true_and,elapsed_succ start ω c i valid,← add_assoc]
    change (ω ∈ E ∧ entry ω + X ω ≤ (t:ℝ) ∧ ¬entry ω + X ω ≤ (s:ℝ)) = _
    simp only [B,Function.comp_apply,stop,← entry_eq ω]
    have late : ¬ (t:ℝ)+1+X ω ≤ t := by linarith [show 0 < X ω from hw _]
    by_cases h : (s:ℝ) < entry ω+X ω
    · have eq := future ω hw h
      by_cases he : η ω ∈ E <;> simp [he,eq,h.not_ge,late]
    · push Not at h
      by_cases he : η ω ∈ E <;> simp [he,h,late]
  have occ (v : ℝ) (hv : v ∈ Icc (s:ℝ) t) :
      μ.real {ω | ω ∈ E ∧ c ∈ cellsInStage start ω v i} = p v := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [clocks_positive (f := f) r hr] with ω hw
    change (ω ∈ E ∧ c ∈ cellsInStage start ω v i) = (B ω ≤ v ∧ v < B ω + X ω)
    simp only [cellsInStage,mem_setOf_eq,valid,true_and,elapsed_succ start ω c i valid,← add_assoc]
    change (ω ∈ E ∧ entry ω ≤ v ∧ v < entry ω+X ω) = _
    simp only [B,Function.comp_apply,stop,← entry_eq ω]
    have late : ¬ (t:ℝ)+1+X ω ≤ t := by linarith [show 0 < X ω from hw _]
    have tooLate : ¬ (t:ℝ)+1 ≤ v := by linarith [hv.2]
    by_cases h : (s:ℝ) < entry ω+X ω
    · have eq := future ω hw h
      by_cases he : η ω ∈ E <;> simp [he,eq,tooLate]
    · have le : entry ω + X ω ≤ v := (not_lt.mp h).trans hv.1
      by_cases he : η ω ∈ E <;> simp [he,le.not_gt,tooLate]
  calc
    _ = μ.real ({ω | B ω + X ω ≤ (t:ℝ)} \ {ω | B ω + X ω ≤ (s:ℝ)}) :=
      congrArg ENNReal.toReal (measure_congr event_eq)
    _ = μ.real {ω | B ω+X ω ≤ (t:ℝ)} - μ.real {ω | B ω+X ω ≤ (s:ℝ)} :=
      measureReal_diff expast (measurable_ex _) (measure_ne_top μ _)
    _ = r i * ((∫ v in 0..(t:ℝ), p v) - ∫ v in 0..(s:ℝ), p v) := by
      rw [flux t,flux s,mul_sub]
    _ = r i * ∫ v in (s:ℝ)..(t:ℝ), p v := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (pint 0 s) (pint s t),add_sub_cancel_left]
    _ = _ := congrArg (r i * ·) (intervalIntegral.integral_congr
      (fun v hv => (occ v (by rwa [uIcc_of_le (show (s:ℝ) ≤ t from hst)] at hv)).symm))

end StageGrowth
