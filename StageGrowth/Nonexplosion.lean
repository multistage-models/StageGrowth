import StageGrowth.InitialState
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace StageGrowth

private def ancestor {n f : ℕ} (k : Fin f) (l : List Bool) (i : Fin l.length) :
    Cell f × Fin (n+1) := ((k, l.drop (i.val+1)), Fin.last n)

private theorem ancestor_injective {n f : ℕ} (k : Fin f) (l : List Bool) :
    Function.Injective (ancestor (n := n) k l) := by
  intro i j h
  have eq := congrArg (fun p : Cell f × Fin (n+1) => p.1.2.length) h
  simp [ancestor] at eq
  exact Fin.ext (by omega)

/-- Each ancestor must finish its final stage before the given cell is born;
the clocks on the right are indexed by distinct ancestors. -/
private theorem birth_lower_bound {n f : ℕ} (start : Fin f → Fin (n+1)) (k : Fin f)
    (l : List Bool) {ω : Clocks (n+1) f} (hw : ∀ p, 0 < ω p) :
    (∑ i : Fin l.length, ω (ancestor k l i)) ≤ birthTime start ω k l := by
  induction l with
  | nil => simp [birthTime]
  | cons b l ih =>
    change (∑ i : Fin (l.length+1), ω (ancestor k (b::l) i)) ≤ _
    rw [Fin.sum_univ_succ]
    have last : ω ((k,l),Fin.last n) ≤ elapsed start ω (k,l) (n+1) := by
      unfold elapsed
      apply le_trans _ (Finset.single_le_sum (a := Fin.last n) (fun i _ => ?_) (Finset.mem_univ _))
      · simp [Fin.le_last]
      · split_ifs
        · exact (hw _).le
        · exact le_rfl
    change ω ((k,l),Fin.last n) + (∑ i : Fin l.length, ω (ancestor k l i)) ≤
      birthTime start ω k l + elapsed start ω (k,l) (n+1)
    linarith

theorem exists_discount (r : ℝ) (hr : 0 < r) {q : ℝ} (hq : 0 < q) :
    ∃ a : ℕ, (∫ x, Real.exp (-(a:ℝ) * max x 0) ∂expMeasure r) < q := by
  letI := isProbabilityMeasure_expMeasure hr
  have pos : ∀ᵐ x ∂expMeasure r, 0 < x := by
    rw [ae_iff]
    have h := cdf_expMeasure_eq hr 0
    rw [cdf_eq_real] at h
    simp at h
    simpa only [not_lt] using (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h
  have hlim := tendsto_integral_of_dominated_convergence (μ := expMeasure r)
    (F := fun (a : ℕ) (x : ℝ) => Real.exp (-(a:ℝ)*max x 0)) (f := fun _ => 0)
    (fun _ => (1:ℝ)) (fun _ => by fun_prop)
    (integrable_const 1) (fun a => .of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (le_max_right ..))
    (pos.mono fun x hx => by
      simp only [max_eq_left hx.le, neg_mul, ← mul_neg]
      exact Real.tendsto_exp_atBot.comp (((tendsto_mul_const_atBot_of_neg (neg_neg_of_pos hx)).mpr
        tendsto_natCast_atTop_atTop)))
  have hz : (∫ _ : ℝ, (0:ℝ) ∂expMeasure r) < q := by simpa using hq
  exact (hlim.eventually (gt_mem_nhds hz)).exists

theorem birth_probability {n f : ℕ} (start : Fin f → Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (a : ℕ) (t : ℝ) (k : Fin f) (l : List Bool) :
    (clockLaw f r hr).real {ω | birthTime start ω k l ≤ t} ≤
      Real.exp (a*t)*(∫ x, Real.exp (-(a:ℝ)*max x 0) ∂expMeasure (r (Fin.last n)))^l.length := by
  let μ := clockLaw f r hr
  let w (x : ℝ) := Real.exp (-(a:ℝ)*max x 0)
  let X (i : Fin l.length) (ω : Clocks (n+1) f) := ω (ancestor k l i)
  have independent : iIndepFun X μ := (clocks_independent r hr).precomp (ancestor_injective k l)
  have factor := independent.integral_fun_prod_comp (f := fun _ => w)
    (fun i => (measurable_pi_apply _).aemeasurable) (fun _ => by dsimp [w]; fun_prop)
  have single (i) : (∫ ω, w (X i ω) ∂μ) = ∫ x, w x ∂expMeasure (r (Fin.last n)) := by
    rw [← integral_map (φ := X i) (measurable_pi_apply _).aemeasurable (by dsimp [w]; fun_prop)]
    rw [show μ.map (X i) = _ from clock_marginal r hr (ancestor k l i)]
    rfl
  simp_rw [single] at factor
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at factor
  have meas : MeasurableSet {ω | birthTime start ω k l ≤ t} :=
    measurableSet_le (birth_measurable start (k,l)) measurable_const
  have integrable : Integrable (fun ω => ∏ i, w (X i ω)) μ := by
    have hm : Measurable (fun ω => ∏ i, w (X i ω)) := by
      apply Finset.measurable_prod
      intro i _
      exact (show Measurable w by dsimp [w]; fun_prop).comp (measurable_pi_apply _)
    apply Integrable.of_bound (C := 1) hm.aestronglyMeasurable
    apply ae_of_all
    intro ω
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)]
    apply Finset.prod_le_one (fun _ _ => (Real.exp_pos _).le)
    intro i _
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Nat.cast_nonneg _)) (le_max_right ..))
  rw [← factor, ← integral_const_mul, ← integral_indicator_one meas]
  apply integral_mono_ae ((integrable_const _).indicator meas) (integrable.const_mul _)
  filter_upwards [clocks_positive (f := f) r hr] with ω hw
  by_cases hb : birthTime start ω k l ≤ t
  · rw [Set.indicator_of_mem (show ω ∈ _ from hb)]
    change 1 ≤ Real.exp _ * ∏ i, Real.exp (-(a:ℝ)*max (X i ω) 0)
    have pos (i) : max (X i ω) 0 = X i ω := max_eq_left (hw _).le
    simp_rw [pos]
    rw [← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_add, Real.one_le_exp_iff]
    have hle := (birth_lower_bound start k l hw).trans hb
    change 0 ≤ a*t + -(a:ℝ)*(∑ i, ω (ancestor k l i))
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (sub_nonneg.mpr hle)]
  · rw [Set.indicator_of_notMem (show ω ∉ _ from hb)]
    exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)

theorem summable_words {q : ℝ} (h0 : 0 ≤ q) (hq : q < 1/2) :
    Summable (fun l : List Bool => q^l.length) := by
  let e : (Σ d, List.Vector Bool d) ≃ List Bool := Equiv.sigmaFiberEquiv List.length
  apply e.summable_iff.mp
  have eq : ((fun l : List Bool => q^l.length) ∘ e) = fun p => q^p.1 := by
    funext p
    exact congrArg (q ^ ·) p.2.property
  rw [eq]
  apply (summable_sigma_of_nonneg fun p => pow_nonneg h0 p.1).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  simpa [tsum_fintype, ← mul_pow] using
    (summable_geometric_of_lt_one (show 0 ≤ 2*q by positivity) (show 2*q < 1 by linarith))

/-- The expected number of cells born by any fixed horizon is finite.
At depth d there are 2^d descendants of each founder. Exponential discounting
of d distinct ancestral clocks bounds each birth probability by C q^d,
where q can be chosen strictly smaller than 1/2. -/
theorem sum_birth_probabilities_lt_top {n f : ℕ} (start : Fin f → Fin (n+1))
    (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i) (t : ℝ) :
    (∑' c : Cell f, clockLaw f r hr {ω | birthTime start ω c.1 c.2 ≤ t}) < ∞ := by
  let μ := clockLaw f r hr
  let E (c : Cell f) := {ω | birthTime start ω c.1 c.2 ≤ t}
  obtain ⟨a,ha⟩ := exists_discount _ (hr (Fin.last n)) (by norm_num : (0:ℝ) < 1/2)
  let q := ∫ x, Real.exp (-(a:ℝ)*max x 0) ∂expMeasure (r (Fin.last n))
  have hq : 0 ≤ q := integral_nonneg fun _ => (Real.exp_pos _).le
  have maj : Summable (fun c : Cell f => Real.exp (a*t)*q^c.2.length) := by
    apply (summable_prod_of_nonneg (fun _ => mul_nonneg (Real.exp_pos _).le (pow_nonneg hq _))).mpr
    exact ⟨fun _ => (summable_words hq ha).mul_left _, (hasSum_fintype _).summable⟩
  have sum : Summable (fun c => μ.real (E c)) := Summable.of_nonneg_of_le
    (fun _ => measureReal_nonneg) (fun c => birth_probability start r hr a t c.1 c.2) maj
  have eq := ENNReal.ofReal_tsum_of_nonneg (fun c => measureReal_nonneg (μ := μ) (s := E c)) sum
  simp only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at eq
  exact eq ▸ ENNReal.ofReal_lt_top

/-- On one probability-one event, only finitely many cells are born by
each real time, for any finite collection of founders and positive rates. -/
theorem locallyFinite_ae {n f : ℕ} (start : Fin f → Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) : ∀ᵐ ω ∂clockLaw f r hr, locallyFinite start ω := by
  have all := ae_all_iff.mpr (fun k : ℕ => ae_finite_setOf_mem
    (sum_birth_probabilities_lt_top start r hr (k:ℝ)).ne)
  filter_upwards [all] with ω hw
  intro t
  obtain ⟨k,hk⟩ := exists_nat_ge t
  exact (hw k).subset (fun _ h => le_trans h hk)

/-- A measurable count of cells born by a fixed horizon is integrable. -/
theorem born_subset_integrable {n f : ℕ} (start : Fin f → Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (t : ℝ) (S : Clocks (n+1) f → Set (Cell f))
    (measCount : Measurable (fun ω => (S ω).ncard))
    (born : ∀ ω, (∀ p, 0 < ω p) → ∀ ⦃c⦄, c ∈ S ω → birthTime start ω c.1 c.2 ≤ t) :
    Integrable (fun ω => ((S ω).ncard : ℝ)) (clockLaw f r hr) := by
  classical
  let μ := clockLaw f r hr
  let E (c : Cell f) := {ω | birthTime start ω c.1 c.2 ≤ t}
  have meas (c) : MeasurableSet (E c) := measurableSet_le (birth_measurable start c) measurable_const
  have int : (∫⁻ ω, ∑' c, (E c).indicator (1 : Clocks (n+1) f → ℝ≥0∞) ω ∂μ) < ∞ := by
    rw [lintegral_tsum (f := fun c => (E c).indicator (1 : Clocks (n+1) f → ℝ≥0∞)) (fun c => (measurable_const.indicator (meas c)).aemeasurable)]
    simp_rw [lintegral_indicator_one (meas _)]
    exact sum_birth_probabilities_lt_top start r hr t
  refine ⟨((measurable_of_countable (f := fun m : ℕ => (m : ℝ))).comp measCount).aestronglyMeasurable,
    lt_of_le_of_lt (lintegral_mono_ae ?_) int⟩
  filter_upwards [locallyFinite_ae start r hr, clocks_positive (f := f) r hr] with ω hf hw
  have sub : S ω ⊆ {c : Cell f | ω ∈ E c} := born ω hw
  have finite := (hf t).subset sub
  calc
    ‖((S ω).ncard : ℝ)‖ₑ = (finite.toFinset.card : ℝ≥0∞) := by
      simp [Set.ncard_eq_toFinset_card _ finite]
    _ = ∑ c ∈ finite.toFinset, (E c).indicator (1 : Clocks (n+1) f → ℝ≥0∞) ω := by
      symm
      trans ∑ _c ∈ finite.toFinset, (1 : ℝ≥0∞)
      · exact Finset.sum_congr rfl fun c hc => Set.indicator_of_mem (show ω ∈ E c from sub (finite.mem_toFinset.mp hc)) _
      · simp
    _ ≤ _ := ENNReal.sum_le_tsum _

/-- Finite expectations of the stage counts used in Section 2, starting from
any finite initial population. Each occupied cell has been born by time t. -/
theorem stageCount_integrable {n f : ℕ} (start : Fin f → Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (t : ℝ) (i : Fin (n+1)) :
    Integrable (fun ω => (stageCount start t ω i : ℝ)) (clockLaw f r hr) := by
  apply born_subset_integrable start r hr t _ (stageCount_measurable start t i)
  intro ω hw c hc
  exact le_trans (le_add_of_nonneg_right (elapsed_nonneg start hw c _)) hc.2.1

end StageGrowth
