import StageGrowth.ExponentialKernel
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace StageGrowth

theorem exponential_tail {r : ℝ} (hr : 0 < r) {a : ℝ} (ha : 0 ≤ a) :
    (expMeasure r).real (Ioi a) = Real.exp (-(r*a)) := by
  letI := isProbabilityMeasure_expMeasure hr
  rw [← compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ,← cdf_eq_real,cdf_expMeasure_eq hr,if_pos ha]
  ring

/-- After survival to age a, subtracting a from an exponential clock
gives its original law. The survival mass is retained on both sides. -/
theorem exponential_residual {r : ℝ} (hr : 0 < r) {a : ℝ} (ha : 0 ≤ a) :
    ((expMeasure r).restrict (Ioi a)).map (fun x => x-a) =
      (expMeasure r) (Ioi a) • expMeasure r := by
  let ν := expMeasure r
  letI := isProbabilityMeasure_expMeasure hr
  change (ν.restrict (Ioi a)).map (fun x => x-a) = ν (Ioi a) • ν
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic,Measure.restrict_apply (measurableSet_Iic.preimage (by fun_prop)),
    Measure.smul_apply,smul_eq_mul]
  have pre : (fun x : ℝ => x-a) ⁻¹' Iic t ∩ Ioi a = Ioc a (a+t) := by
    ext x; change (x-a ≤ t ∧ a < x) ↔ a < x ∧ x ≤ a+t; constructor <;> grind
  rw [pre]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul]
  change ν.real (Ioc a (a+t)) = ν.real (Ioi a) * ν.real (Iic t)
  rw [exponential_tail hr ha,← cdf_eq_real,cdf_expMeasure_eq hr]
  split_ifs with ht
  · rw [← Iic_diff_Iic,measureReal_diff (Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic (measure_ne_top _ _),
      ← cdf_eq_real,← cdf_eq_real,cdf_expMeasure_eq hr,cdf_expMeasure_eq hr,if_pos (add_nonneg ha ht),if_pos ha]
    rw [mul_add,neg_add,Real.exp_add]; ring
  · simp [Ioc_eq_empty (by linarith : ¬ a < a+t)]

/-- The residual durations of finitely many independent exponential clocks,
all observed to be running at specified ages. -/
theorem product_exponential_residual {ι : Type*} [Fintype ι] (r a : ι → ℝ)
    (hr : ∀ i, 0 < r i) (ha : ∀ i, 0 ≤ a i) :
    let ν := Measure.pi fun i => expMeasure (r i)
    let alive := univ.pi (fun i => Ioi (a i))
    (ν.restrict alive).map (fun x i => x i-a i) = ν alive • ν := by
  letI (i : ι) := isProbabilityMeasure_expMeasure (hr i)
  dsimp only
  rw [Measure.restrict_pi_pi,Measure.pi_map_pi (fun i => (by fun_prop : Measurable (fun x : ℝ => x-a i)).aemeasurable)]
  apply Measure.pi_eq
  intro B _
  rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi,Measure.pi_pi]
  simp_rw [exponential_residual (hr _) (ha _),Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]

end StageGrowth
