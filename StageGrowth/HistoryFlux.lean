import StageGrowth.CensoredClock
import StageGrowth.MeanCounts

open MeasureTheory Set
open scoped NNReal

namespace StageGrowth

private theorem restricted_card {n f : ℕ} (start : Fin f → Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (T : ℝ) (E : Set (Clocks (n+1) f)) (S : Clocks (n+1) f → Set (Cell f))
    (meas : ∀ c, MeasurableSet {ω | c ∈ S ω})
    (sub : ∀ ω, (∀ p, 0 < ω p) → ∀ c ∈ S ω, birthTime start ω c.1 c.2 ≤ T) :
    let μ := clockLaw f r hr
    (∫ ω in E, ((S ω).ncard : ℝ) ∂μ) = ∑' c, μ.real {ω | ω ∈ E ∧ c ∈ S ω} := by
  let μ := clockLaw f r hr
  have restrict_prob (c : Cell f) :
      (μ.restrict E).real {ω | c ∈ S ω} = μ.real {ω | ω ∈ E ∧ c ∈ S ω} := by
    rw [measureReal_restrict_apply (meas c),inter_comm]; rfl
  change _ = ∑' c, μ.real _
  simp_rw [← restrict_prob]
  apply expected_card S meas
  · apply ae_restrict_of_ae
    filter_upwards [locallyFinite_ae start r hr,clocks_positive (f := f) r hr] with ω hf hw
    exact (hf T).subset (sub ω hw)
  · apply Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) _
      (ENNReal.summable_toReal (sum_birth_probabilities_lt_top start r hr T).ne)
    intro c
    rw [restrict_prob]
    apply ENNReal.toReal_mono (measure_ne_top μ _)
    apply measure_mono_ae
    filter_upwards [clocks_positive (f := f) r hr] with ω hw
    exact fun h => sub ω hw c h.2

private theorem restricted_stage {n f : ℕ} (start : Fin f → Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (E : Set (Clocks (n+1) f)) (v : ℝ) (i : Fin (n+1)) :
    let μ := clockLaw f r hr
    (∫ ω in E, (stageCount start v ω i : ℝ) ∂μ) =
      ∑' c, μ.real {ω | ω ∈ E ∧ c ∈ cellsInStage start ω v i} :=
  restricted_card start r hr v E _ (fun c =>
    (cell_occupied_meas start i c).preimage measurable_prodMk_left)
    (fun _ hw => occupied_sub_born start hw v i)

/-- The expected stage count restricted to an observable event is locally
integrable in time. It is bounded by the unrestricted expected count. -/
theorem event_stage_intervalIntegrable {n f : ℕ} (start : Fin f → Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) {E : Set (Clocks (n+1) f)} (me : MeasurableSet E)
    (i : Fin (n+1)) (a b : ℝ) :
    IntervalIntegrable (fun v => ∫ ω in E, (stageCount start v ω i : ℝ) ∂clockLaw f r hr) volume a b := by
  let μ := clockLaw f r hr
  have pm (c : Cell f) : Measurable (fun v : ℝ => μ.real {ω | ω ∈ E ∧ c ∈ cellsInStage start ω v i}) :=
    (measurable_measure_prodMk_left (ν := μ)
      ((me.preimage measurable_snd).inter (cell_occupied_meas start i c))).ennreal_toReal
  have meas : Measurable (fun v : ℝ => ∫ ω in E, (stageCount start v ω i : ℝ) ∂μ) := by
    change Measurable (fun v : ℝ => ∫ ω in E, (stageCount start v ω i : ℝ) ∂clockLaw f r hr)
    simp_rw [restricted_stage start r hr E _ i]
    exact Measurable.tsum pm
  rw [intervalIntegrable_iff]
  apply (intervalIntegrable_iff.mp (expected_stage_intervalIntegrable start r hr i a b)).mono'
    meas.aestronglyMeasurable
  exact .of_forall fun v => (Real.norm_of_nonneg (integral_nonneg (fun _ => Nat.cast_nonneg _))).trans_le
    (setIntegral_le_integral (stageCount_integrable start r hr v i) (.of_forall fun _ => Nat.cast_nonneg _))

/-- Given observations through s, the expected number of exits from a
stage in (s,t] is its rate times its expected occupation over that interval.
Both sides are integrated over the same event in the count history. -/
theorem stage_exits_on_history {n f : ℕ} (start : Fin f → Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (i : Fin (n+1)) (s t : ℝ≥0) (hst : s ≤ t)
    {E : Set (Clocks (n+1) f)} (obs : MeasurableSet[countFiltration start s] E) :
    let μ := clockLaw f r hr
    (∫ ω in E, (((cellsExited start ω t i).ncard : ℝ) - (cellsExited start ω s i).ncard) ∂μ) =
      r i * ∫ v in (s:ℝ)..(t:ℝ), ∫ ω in E, (stageCount start v ω i : ℝ) ∂μ := by
  let μ := clockLaw f r hr
  let D (ω : Clocks (n+1) f) := cellsExited start ω t i \ cellsExited start ω s i
  let τ := volume.restrict (Ioc (s:ℝ) (t:ℝ))
  letI : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let p (c : Cell f) (v : ℝ) := μ.real {ω | ω ∈ E ∧ c ∈ cellsInStage start ω v i}
  have me := (countFiltration start).le s _ obs
  have hd : ∀ᵐ ω ∂μ.restrict E,
      (((cellsExited start ω t i).ncard : ℝ) - (cellsExited start ω s i).ncard) = (D ω).ncard := by
    apply ae_restrict_of_ae
    filter_upwards [locallyFinite_ae start r hr,clocks_positive (f := f) r hr] with ω hf hw
    have sub : cellsExited start ω s i ⊆ cellsExited start ω t i :=
      fun c h => ⟨h.1,h.2.trans (show (s:ℝ) ≤ t from hst)⟩
    have fin := (hf t).subset (exit_sub_born start hw t i)
    have h := Set.ncard_diff_add_ncard_of_subset sub fin
    exact sub_eq_of_eq_add (by exact_mod_cast h.symm)
  dsimp only
  rw [integral_congr_ae hd,restricted_card start r hr t E D (fun c =>
    (cell_exited_meas start i c t).diff (cell_exited_meas start i c s))
    (fun ω hw c h => exit_sub_born start hw t i c h.1)]
  change (∑' c, μ.real {ω | ω ∈ E ∧ c ∈ cellsExited start ω t i ∧ c ∉ cellsExited start ω s i}) = _
  have flux (c : Cell f) : μ.real {ω | ω ∈ E ∧ c ∈ cellsExited start ω t i ∧ c ∉ cellsExited start ω s i} = r i * ∫ v in (s:ℝ)..(t:ℝ), p c v := cell_exit_on_history start r hr c i s t hst obs
  simp_rw [flux, restricted_stage start r hr E _ i,
    intervalIntegral.integral_of_le (show (s:ℝ) ≤ t from hst)]
  rw [tsum_mul_left]
  congr 1
  have pint (c) : Integrable (p c) τ := by
    have hm : Measurable (p c) := (measurable_measure_prodMk_left (ν := μ)
      ((me.preimage measurable_snd).inter (cell_occupied_meas start i c))).ennreal_toReal
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    exact .of_forall fun _ => (Real.norm_of_nonneg measureReal_nonneg).trans_le measureReal_le_one
  apply integral_tsum_of_summable_integral_norm (F := p) pint
  have hs := ENNReal.summable_toReal (sum_birth_probabilities_lt_top start r hr t).ne
  apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    _ (hs.mul_left (τ.real univ))
  intro c
  rw [← smul_eq_mul,← integral_const]
  apply integral_mono_ae (pint c).norm (integrable_const _)
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (s:ℝ) (t:ℝ)) measurableSet_Ioc] with v hv
  rw [Real.norm_of_nonneg (show 0 ≤ p c v from measureReal_nonneg)]
  apply ENNReal.toReal_mono (measure_ne_top μ _)
  apply measure_mono_ae
  filter_upwards [clocks_positive (f := f) r hr] with ω hw
  exact fun h => (occupied_sub_born start hw v i c h.2).trans hv.2

end StageGrowth
