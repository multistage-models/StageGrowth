import StageGrowth.StageFlux

open MeasureTheory Set

namespace StageGrowth

theorem expected_card {Ω C : Type*} [MeasurableSpace Ω] [Countable C]
    {μ : Measure Ω} [IsFiniteMeasure μ] (S : Ω → Set C)
    (meas : ∀ c, MeasurableSet {ω | c ∈ S ω}) (finite : ∀ᵐ ω ∂μ, (S ω).Finite)
    (summable : Summable (fun c => μ.real {ω | c ∈ S ω})) :
    (∫ ω, ((S ω).ncard : ℝ) ∂μ) = ∑' c, μ.real {ω | c ∈ S ω} := by
  classical
  let I (c : C) := {ω | c ∈ S ω}.indicator (1 : Ω → ℝ)
  have int (c) : Integrable (I c) μ := (integrable_const 1).indicator (meas c)
  have prob (c) : ∫ ω, I c ω ∂μ = μ.real {ω | c ∈ S ω} := integral_indicator_one (meas c)
  have sum : Summable fun c => ∫ ω, ‖I c ω‖ ∂μ := by
    have H (c) (ω) : ‖I c ω‖ = I c ω := by
      by_cases h : c ∈ S ω <;> simp [I,h]
    simpa only [H, prob] using summable
  simp_rw [← prob]
  rw [integral_tsum_of_summable_integral_norm int sum]
  apply integral_congr_ae
  filter_upwards [finite] with ω hs
  rw [Set.ncard_eq_toFinset_card _ hs,tsum_eq_sum (s := hs.toFinset)]
  · symm
    calc
      _ = ∑ _c ∈ hs.toFinset, (1:ℝ) := Finset.sum_congr rfl fun c hc =>
        indicator_of_mem (show ω ∈ {ω | c ∈ S ω} from hs.mem_toFinset.mp hc) _
      _ = _ := by simp
  · intro c hc
    exact indicator_of_notMem (show ω ∉ {ω | c ∈ S ω} from fun h => hc (hs.mem_toFinset.mpr h)) _

private theorem stage_mass_summable {n f : ℕ} (start : Fin f → Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (T : ℝ) (S : Clocks (n+1) f → Set (Cell f))
    (sub : ∀ᵐ ω ∂clockLaw f r hr, ∀ c ∈ S ω, birthTime start ω c.1 c.2 ≤ T) :
    Summable (fun c => (clockLaw f r hr).real {ω | c ∈ S ω}) := by
  apply Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) _
    (ENNReal.summable_toReal (sum_birth_probabilities_lt_top start r hr T).ne)
  intro c
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  exact measure_mono_ae (sub.mono (fun _ h => h c))

theorem exit_sub_born {n f : ℕ} (start : Fin f → Fin (n+1)) {ω : Clocks (n+1) f}
    (hw : ∀ p, 0 < ω p) (t : ℝ) (i : Fin (n+1)) (c : Cell f) (h : c ∈ cellsExited start ω t i) :
    birthTime start ω c.1 c.2 ≤ t := le_trans
      (le_add_of_nonneg_right (elapsed_nonneg start hw c _)) h.2

theorem occupied_sub_born {n f : ℕ} (start : Fin f → Fin (n+1)) {ω : Clocks (n+1) f}
    (hw : ∀ p, 0 < ω p) (t : ℝ) (i : Fin (n+1)) (c : Cell f) (h : c ∈ cellsInStage start ω t i) :
    birthTime start ω c.1 c.2 ≤ t := le_trans
      (le_add_of_nonneg_right (elapsed_nonneg start hw c _)) h.2.1

theorem cell_occupied_meas {n f : ℕ} (start : Fin f → Fin (n+1)) (i : Fin (n+1)) (c : Cell f) :
    MeasurableSet {p : ℝ × Clocks (n+1) f | c ∈ cellsInStage start p.2 p.1 i} := by
  by_cases h : initialStage start c ≤ i
  · simp only [cellsInStage,mem_setOf_eq,h,true_and]
    exact (measurableSet_le (((birth_measurable start c).add
      (elapsed_measurable start c _)).comp measurable_snd) measurable_fst).inter
      (measurableSet_lt measurable_fst (((birth_measurable start c).add
      (elapsed_measurable start c _)).comp measurable_snd))
  · simp [cellsInStage,h]

/-- At each time the expected count in a stage is the sum of the individual
cell occupation probabilities. Absolute summability follows from nonexplosion's
finite bound on the expected number of births. -/
theorem expected_stage_sum {n f : ℕ} (start : Fin f → Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (t : ℝ) (i : Fin (n+1)) :
    (∫ ω, (stageCount start t ω i : ℝ) ∂clockLaw f r hr) =
      ∑' c, (clockLaw f r hr).real {ω | c ∈ cellsInStage start ω t i} := by
  have sub := (clocks_positive (f := f) r hr).mono (fun ω hw => occupied_sub_born start hw t i)
  apply expected_card (fun ω => cellsInStage start ω t i)
    (fun c => (cell_occupied_meas start i c).preimage measurable_prodMk_left) _
    (stage_mass_summable start r hr t _ sub)
  filter_upwards [locallyFinite_ae start r hr,sub] with ω hf hs
  exact (hf t).subset fun c hc => hs c hc

theorem cell_exited_meas {n f : ℕ} (start : Fin f → Fin (n+1)) (i : Fin (n+1)) (c : Cell f)
    (t : ℝ) : MeasurableSet {ω | c ∈ cellsExited start ω t i} := by
  by_cases h : initialStage start c ≤ i
  · simp only [cellsExited,mem_setOf_eq,h,true_and]
    exact measurableSet_le ((birth_measurable start c).add (elapsed_measurable start c _)) measurable_const
  · simp [cellsExited,h]

/-- Summing the single-cell exit identity over the entire population gives
the integrated expected flux through stage i. -/
theorem expected_exits {n f : ℕ} (start : Fin f → Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) {t : ℝ} (ht : 0 ≤ t) (i : Fin (n+1)) :
    (∫ ω, ((cellsExited start ω t i).ncard : ℝ) ∂clockLaw f r hr) =
      r i * ∫ s in 0..t, ∫ ω, (stageCount start s ω i : ℝ) ∂clockLaw f r hr := by
  let μ := clockLaw f r hr
  let τ := volume.restrict (Ioc 0 t)
  letI : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let p (c : Cell f) (s : ℝ) := μ.real {ω | c ∈ cellsInStage start ω s i}
  let q (c : Cell f) := μ.real {ω | birthTime start ω c.1 c.2 ≤ t}
  have sub := (clocks_positive (f := f) r hr).mono (fun ω hw => exit_sub_born start hw t i)
  have finite : ∀ᵐ ω ∂μ, (cellsExited start ω t i).Finite := by
    filter_upwards [locallyFinite_ae start r hr,sub] with ω hf hs
    exact (hf t).subset fun c hc => hs c hc
  rw [expected_card _ (fun c => cell_exited_meas start i c t) finite
    (stage_mass_summable start r hr t _ sub)]
  change (∑' c, (clockLaw f r hr).real {ω | c ∈ cellsExited start ω t i}) = _
  simp_rw [cell_exit_probability start r hr _ i ht, expected_stage_sum start r hr _ i,
    intervalIntegral.integral_of_le ht]
  rw [tsum_mul_left]
  congr 1
  have int (c) : Integrable (p c) τ := by
    have hm : Measurable (p c) := (measurable_measure_prodMk_left (ν := μ)
      (cell_occupied_meas start i c)).ennreal_toReal
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    exact .of_forall fun s => (Real.norm_of_nonneg measureReal_nonneg).trans_le measureReal_le_one
  apply integral_tsum_of_summable_integral_norm (F := p) int
  have hsum : Summable q := ENNReal.summable_toReal (sum_birth_probabilities_lt_top start r hr t).ne
  apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    _ (hsum.mul_left (τ.real univ))
  intro c
  rw [← smul_eq_mul,← integral_const]
  apply integral_mono_ae (int c).norm (integrable_const _)
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 t) measurableSet_Ioc] with s hs
  rw [Real.norm_of_nonneg (show 0 ≤ p c s from measureReal_nonneg)]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [clocks_positive (f := f) r hr] with ω hw
  exact fun hc => (occupied_sub_born start hw s i c hc).trans hs.2

/-- Finite expected cumulative exits, needed when taking expectations in the
pathwise balance equations. -/
theorem exit_count_integrable {n f : ℕ} (start : Fin f → Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (t : ℝ) (i : Fin (n+1)) :
    Integrable (fun ω => ((cellsExited start ω t i).ncard : ℝ)) (clockLaw f r hr) := by
  apply born_subset_integrable start r hr t
    (fun ω => cellsExited start ω t i) _ (fun ω hw c h => exit_sub_born start hw t i c h)
  apply measurable_ncard.comp
  apply measurable_set_iff.mpr
  intro c
  apply measurable_to_prop
  simpa only [Set.preimage,Set.mem_singleton_iff,eq_iff_iff,iff_true] using cell_exited_meas start i c t

/-- The expected stage count is locally integrable in time. On a bounded
interval it is bounded by the expected number of births by its right endpoint. -/
theorem expected_stage_intervalIntegrable {n f : ℕ} (start : Fin f → Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (i : Fin (n+1)) (a b : ℝ) :
    IntervalIntegrable (fun s => ∫ ω, (stageCount start s ω i : ℝ) ∂clockLaw f r hr) volume a b := by
  let μ := clockLaw f r hr
  let p (c : Cell f) (s : ℝ) := μ.real {ω | c ∈ cellsInStage start ω s i}
  let q (c : Cell f) := μ.real {ω | birthTime start ω c.1 c.2 ≤ max a b}
  have qs : Summable q := ENNReal.summable_toReal (sum_birth_probabilities_lt_top start r hr _).ne
  have pm (c) : Measurable (p c) := (measurable_measure_prodMk_left (ν := μ)
    (cell_occupied_meas start i c)).ennreal_toReal
  simp_rw [expected_stage_sum start r hr _ i]
  rw [intervalIntegrable_iff]
  letI : IsFiniteMeasure (volume.restrict (uIoc a b)) := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  apply Integrable.of_bound (C := ∑' c, q c) (by exact (Measurable.tsum pm).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := volume) (s := uIoc a b) measurableSet_uIoc] with s hs
  have nn (c) : 0 ≤ p c s := measureReal_nonneg
  rw [Real.norm_of_nonneg (tsum_nonneg nn)]
  have bound (c) : p c s ≤ q c := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [clocks_positive (f := f) r hr] with ω hw
    exact fun hc => (occupied_sub_born start hw s i c hc).trans hs.2
  exact (Summable.of_nonneg_of_le nn bound qs).tsum_le_tsum bound qs

end StageGrowth
