import StageGrowth.StageEntry
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace StageGrowth

private theorem product_sections {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s : Set (α × β)) (hs : MeasurableSet s) :
    (μ.prod ν).real s = ∫ a, ν.real (Prod.mk a ⁻¹' s) ∂μ := by
  rw [← integral_indicator_one hs, integral_prod (s.indicator (1 : α × β → ℝ)) ((integrable_const (1:ℝ)).indicator hs)]
  apply integral_congr_ae
  apply ae_of_all
  intro a
  change (∫ b, (Prod.mk a ⁻¹' s).indicator 1 b ∂ν) = ν.real (Prod.mk a ⁻¹' s)
  exact (integral_indicator_one (μ := ν) (hs.preimage measurable_prodMk_left))

private noncomputable def aliveKernel (r b t : ℝ) : ℝ := if b ≤ t then Real.exp (-r*(t-b)) else 0

private theorem kernel_primitive {r b t : ℝ} (hr : 0 < r) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    r*(∫ s in 0..t, aliveKernel r b s) =
      if b ≤ t then 1-Real.exp (-r*(t-b)) else 0 := by
  by_cases h : b ≤ t
  · rw [if_pos h, intervalIntegral.integral_of_le ht]
    have eq (s : ℝ) : aliveKernel r b s =
        (Ici b).indicator (fun s => Real.exp (-r*(s-b))) s := by simp [aliveKernel,indicator]
    simp_rw [eq]
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
    have setEq : (Ici b ∩ Ioc 0 t : Set ℝ) =ᵐ[volume] (Ioc b t : Set ℝ) := by
      filter_upwards [volume.ae_ne b] with s hne
      change (b ≤ s ∧ 0 < s ∧ s ≤ t) = (b < s ∧ s ≤ t)
      apply propext
      grind
    rw [Measure.restrict_congr_set setEq, ← intervalIntegral.integral_of_le h]
    let F (s : ℝ) := -Real.exp (-r*(s-b))/r
    have dF (s : ℝ) : HasDerivAt F (Real.exp (-r*(s-b))) s := by
      convert (((((hasDerivAt_id s).sub_const b).const_mul (-r)).exp).neg.div_const r) using 1
      field_simp
      rfl
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => dF s)
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable ..)]
    dsimp [F]
    simp only [sub_self, mul_zero, Real.exp_zero]
    field_simp
    ring
  · rw [if_neg h,intervalIntegral.integral_of_le ht]
    have hz : ∀ᵐ s ∂volume.restrict (Ioc 0 t), aliveKernel r b s = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact if_neg (by linarith [hs.2])
    rw [integral_congr_ae hz,integral_zero,mul_zero]

/-- Expected exits by time t equal the exponential rate times the integrated
probability of occupying the stage. Entry time B may have atoms, including
the founding particle's deterministic entry time zero. -/
theorem exponential_stage_flux {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B X : Ω → ℝ} (mB : Measurable B) (mX : Measurable X)
    (nonneg : ∀ᵐ ω ∂μ, 0 ≤ B ω) (ind : IndepFun B X μ) {r t : ℝ} (hr : 0 < r)
    (law : μ.map X = expMeasure r) (ht : 0 ≤ t) :
    μ.real {ω | B ω + X ω ≤ t} =
      r*(∫ s in 0..t, μ.real {ω | B ω ≤ s ∧ s < B ω + X ω}) := by
  let ν := μ.map B
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map mB.aemeasurable
  letI := isProbabilityMeasure_expMeasure hr
  have joint := ind.map_prod_eq_prod_map_map mB.aemeasurable mX.aemeasurable
  rw [law] at joint
  have sections (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
      μ.real ((fun ω => (B ω,X ω)) ⁻¹' S) =
      ∫ b, (expMeasure r).real (Prod.mk b ⁻¹' S) ∂ν := by
    rw [← map_measureReal_apply (mB.prodMk mX) hS,joint]
    exact product_sections _ _ _ hS
  have exit := sections {p | p.1 + p.2 ≤ t} (measurableSet_le
    (measurable_fst.add measurable_snd) measurable_const)
  have ex (b : ℝ) : (expMeasure r).real (Prod.mk b ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ≤ t}) =
      if b ≤ t then 1-Real.exp (-r*(t-b)) else 0 := by
    rw [show Prod.mk b ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ≤ t} = Iic (t-b) by
      ext x; change b+x ≤ t ↔ x ≤ t-b; constructor <;> intro H <;> linarith]
    rw [← cdf_eq_real,cdf_expMeasure_eq hr]
    simp only [sub_nonneg,neg_mul]
  have occ (s : ℝ) : μ.real {ω | B ω ≤ s ∧ s < B ω + X ω} =
      ∫ b, aliveKernel r b s ∂ν := by
    have eq := sections {p | p.1 ≤ s ∧ s < p.1 + p.2}
      ((measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)))
    apply eq.trans
    apply integral_congr_ae
    apply ae_of_all
    intro b
    dsimp only
    by_cases h : b ≤ s
    · have E : Prod.mk b ⁻¹' {p : ℝ × ℝ | p.1 ≤ s ∧ s < p.1 + p.2} = Ioi (s-b) := by
        ext x
        change (b ≤ s ∧ s < b+x) ↔ s-b < x
        grind
      rw [E,← compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ,← cdf_eq_real,
        cdf_expMeasure_eq hr,if_pos (sub_nonneg.mpr h)]
      simp [aliveKernel,h,neg_mul]
    · have E : Prod.mk b ⁻¹' {p : ℝ × ℝ | p.1 ≤ s ∧ s < p.1 + p.2} = ∅ := by
        ext x; simp [h]
      simp [E,aliveKernel,h]
  let τ := volume.restrict (Ioc 0 t)
  letI : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let K (p : ℝ × ℝ) := aliveKernel r p.1 p.2
  have Kint : Integrable K (ν.prod τ) := by
    have mK : Measurable K := by
      apply Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      · fun_prop
      · exact measurable_const
    apply Integrable.of_bound mK.aestronglyMeasurable 1
    apply ae_of_all
    rintro ⟨b,s⟩
    by_cases h : b ≤ s
    · simp [K,aliveKernel,h,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff,
        mul_nonneg hr.le (sub_nonneg.mpr h)]
    · simp [K,aliveKernel,h]
  have pos : ∀ᵐ b ∂ν, 0 ≤ b := (ae_map_iff mB.aemeasurable measurableSet_Ici).mpr nonneg
  simp_rw [ex] at exit
  rw [show μ.real {ω | B ω + X ω ≤ t} = _ from exit]
  simp_rw [occ]
  rw [intervalIntegral.integral_of_le ht,← integral_integral_swap (μ := ν) (ν := τ) (f := aliveKernel r) Kint,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [pos] with b hb
  simpa only [intervalIntegral.integral_of_le ht] using (kernel_primitive hr hb ht).symm

/-- Cumulative stage completions on a realized genealogy. -/
def cellsExited {n f : ℕ} (start : Fin f → Fin (n+1)) (ω : Clocks (n+1) f)
    (t : ℝ) (i : Fin (n+1)) : Set (Cell f) :=
  {c | initialStage start c ≤ i ∧ birthTime start ω c.1 c.2 + elapsed start ω c (i.val+1) ≤ t}

theorem elapsed_succ {n f : ℕ} (start : Fin f → Fin (n+1)) (ω : Clocks (n+1) f)
    (c : Cell f) (i : Fin (n+1)) (h : initialStage start c ≤ i) :
    elapsed start ω c (i.val+1) = elapsed start ω c i.val + ω (c,i) := by
  classical
  have split (j : Fin (n+1)) :
      (if initialStage start c ≤ j ∧ j.val < i.val+1 then ω (c,j) else 0) =
      (if initialStage start c ≤ j ∧ j.val < i.val then ω (c,j) else 0) +
      (if i = j then ω (c,i) else 0) := by
    by_cases e : i = j
    · subst j; simp [h]
    · have hne : i.val ≠ j.val := fun eq => e (Fin.ext eq)
      split_ifs <;> first | rfl | omega | simp_all
  simp only [elapsed, split, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Expected exits of a specified cell equal rate times its expected occupation
time in the given stage. A founder skips every stage below its initial type. -/
theorem cell_exit_probability {n f : ℕ} (start : Fin f → Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (c : Cell f) (i : Fin (n+1)) {t : ℝ} (ht : 0 ≤ t) :
    (clockLaw f r hr).real {ω | c ∈ cellsExited start ω t i} =
      r i*(∫ s in 0..t, (clockLaw f r hr).real {ω | c ∈ cellsInStage start ω s i}) := by
  by_cases h : initialStage start c ≤ i
  · have hb := (birth_measurable start c).add (elapsed_measurable start c i.val)
    have nonneg : ∀ᵐ ω ∂clockLaw f r hr, 0 ≤ birthTime start ω c.1 c.2 + elapsed start ω c i.val :=
      (clocks_positive r hr).mono fun ω hw => add_nonneg (birth_nonneg start hw ..) (elapsed_nonneg start hw ..)
    have identity := exponential_stage_flux hb (measurable_pi_apply (c,i)) nonneg
      (stage_entry_independent start r hr c i) (hr i) (clock_marginal r hr (c,i)) ht
    simpa only [cellsExited,cellsInStage,mem_setOf_eq,h,true_and,elapsed_succ start _ c i h,
      add_assoc] using identity
  · simp [cellsExited,cellsInStage,h]

end StageGrowth
