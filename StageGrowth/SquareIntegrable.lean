import StageGrowth.MeanCounts
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace StageGrowth

/-- The expected number of ordered pairs of cells born by a fixed time is
finite. Two cells may share ancestors: the bound uses the longer lineage
and does not require the two birth events to be independent. -/
theorem sum_pair_birth_probabilities_lt_top {n f : ℕ} (start : Fin f → Fin (n+1))
    (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i) (T : ℝ) :
    (∑' p : Cell f × Cell f, clockLaw f r hr {ω |
      birthTime start ω p.1.1 p.1.2 ≤ T ∧ birthTime start ω p.2.1 p.2.2 ≤ T}) < ∞ := by
  let μ := clockLaw f r hr
  let born (c : Cell f) := {ω | birthTime start ω c.1 c.2 ≤ T}
  obtain ⟨a,ha⟩ := exists_discount _ (hr (Fin.last n)) (by norm_num : (0:ℝ) < 1/16)
  let q := ∫ x, Real.exp (-(a:ℝ)*max x 0) ∂expMeasure (r (Fin.last n))
  let C := Real.exp (a*T)
  let w (c : Cell f) := (1/4:ℝ)^c.2.length
  have nn (c) : 0 ≤ w c := pow_nonneg (by norm_num) _
  have summ : Summable w := by
    apply (summable_prod_of_nonneg (fun c => nn c)).mpr
    exact ⟨fun _ => summable_words (by norm_num) (by norm_num), (hasSum_fintype _).summable⟩
  have bound (c d : Cell f) (h : d.2.length ≤ c.2.length) :
      μ.real (born c) ≤ C * (w c * w d) := by
    have leq : q ≤ (1/4:ℝ)^2 := by norm_num; linarith [ha]
    apply (birth_probability start r hr a T c.1 c.2).trans
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    calc
      q^c.2.length ≤ ((1/4:ℝ)^2)^c.2.length :=
        pow_le_pow_left₀ (integral_nonneg (fun _ => (Real.exp_pos _).le)) leq _
      _ = w c * w c := by rw [pow_two,mul_pow]
      _ ≤ w c * w d := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) (nn c)
  have both (c d : Cell f) : μ.real (born c ∩ born d) ≤ C * (w c * w d) := by
    rcases le_total d.2.length c.2.length with h|h
    · exact (measureReal_mono inter_subset_left).trans (bound c d h)
    · rw [mul_comm (w c)]
      exact (measureReal_mono inter_subset_right).trans (bound d c h)
  have prod : Summable (fun p : Cell f × Cell f => C * (w p.1 * w p.2)) :=
    (summ.mul_of_nonneg summ nn nn).mul_left C
  have sum := Summable.of_nonneg_of_le (fun p : Cell f × Cell f => measureReal_nonneg
    (μ := μ) (s := born p.1 ∩ born p.2)) (fun p => both p.1 p.2) prod
  have e := ENNReal.ofReal_tsum_of_nonneg (fun p : Cell f × Cell f => measureReal_nonneg
    (μ := μ) (s := born p.1 ∩ born p.2)) sum
  simp only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at e
  exact e ▸ ENNReal.ofReal_lt_top

/-- Any measurable count of cells born by a fixed horizon has a finite
second moment, including the stage counts and cumulative exits. -/
theorem born_subset_square_integrable {n f : ℕ} (start : Fin f → Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (t : ℝ) (S : Clocks (n+1) f → Set (Cell f))
    (measCount : Measurable (fun ω => (S ω).ncard))
    (born : ∀ ω, (∀ p, 0 < ω p) → ∀ ⦃c⦄, c ∈ S ω → birthTime start ω c.1 c.2 ≤ t) :
    Integrable (fun ω => ((S ω).ncard : ℝ)^2) (clockLaw f r hr) := by
  classical
  let μ := clockLaw f r hr
  let E (p : Cell f × Cell f) := {ω | birthTime start ω p.1.1 p.1.2 ≤ t ∧ birthTime start ω p.2.1 p.2.2 ≤ t}
  have me (p) : MeasurableSet (E p) := (measurableSet_le (birth_measurable start p.1)
    measurable_const).inter (measurableSet_le (birth_measurable start p.2) measurable_const)
  let I (p : Cell f × Cell f) := (E p).indicator (1 : Clocks (n+1) f → ℝ≥0∞)
  have int : (∫⁻ ω, ∑' p, I p ω ∂μ) < ∞ := by
    rw [lintegral_tsum (f := I) (fun p => (measurable_const.indicator (me p)).aemeasurable)]
    simp only [I,lintegral_indicator_one (me _)]
    exact sum_pair_birth_probabilities_lt_top start r hr t
  refine ⟨(((measurable_of_countable (f := fun z : ℕ => (z:ℝ))).comp measCount).pow_const 2).aestronglyMeasurable,
    lt_of_le_of_lt (lintegral_mono_ae ?_) int⟩
  filter_upwards [locallyFinite_ae start r hr,clocks_positive (f := f) r hr] with ω hf hw
  have fin := (hf t).subset (born ω hw)
  let pairs := (S ω) ×ˢ (S ω)
  have finite : pairs.Finite := fin.prod fin
  calc
    ‖((S ω).ncard : ℝ)^2‖ₑ = (finite.toFinset.card : ℝ≥0∞) := by
      rw [← Set.ncard_eq_toFinset_card pairs finite]
      simp [pairs,ncard_prod,pow_two]
    _ = ∑ p ∈ finite.toFinset, I p ω := by
      symm
      trans ∑ _p ∈ finite.toFinset, (1:ℝ≥0∞)
      · apply Finset.sum_congr rfl
        intro p hp
        have h := finite.mem_toFinset.mp hp
        exact indicator_of_mem (show ω ∈ E p from ⟨born ω hw h.1,born ω hw h.2⟩) _
      · simp
    _ ≤ _ := ENNReal.sum_le_tsum _

/-- Every complex linear combination of the stage counts is square integrable. -/
theorem coordinate_memLp_two {n f : ℕ} (start : Fin f → Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (ξ : Fin (n+1) → ℂ) (t : ℝ) :
    MemLp (fun ω => ∑ i, ξ i * (stageCount start t ω i : ℂ)) 2 (clockLaw f r hr) := by
  apply memLp_finsetSum
  intro i _
  have sq := born_subset_square_integrable start r hr t (fun ω => cellsInStage start ω t i)
    (stageCount_measurable start t i) (fun ω hw c h => occupied_sub_born start hw t i c h)
  have realLp := (memLp_two_iff_integrable_sq (stageCount_integrable start r hr t i).1).2 sq
  simpa only [Complex.ofReal_natCast] using realLp.ofReal.const_mul (ξ i)

end StageGrowth
