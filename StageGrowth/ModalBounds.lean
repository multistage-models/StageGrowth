import StageGrowth.Moments
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Asymptotics Filter Topology

namespace StageGrowth

/-- Finite-mode estimate used in the two parts of Theorem 9. Taking
expectations preserves cancellation in the first part. In the second part
Cauchy–Schwarz bounds the squared error by the sum of the modal powers. -/
theorem modal_error_bounds {ι Ω E : Type*} [Fintype ι] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D : ℝ → Ω → E) (Z : ι → ℝ → Ω → ℂ)
    (L : ι → ℂ →L[ℝ] E) (s : ℝ → ℝ) (g h : ℝ → ℝ)
    (expand : ∀ t ≥ 0, ∀ ω, D t ω = s t • ∑ k, L k (Z k t ω))
    (scale : ∀ t ≥ 0, ‖s t‖ ≤ 2)
    (lp : ∀ k t, MemLp (Z k t) 2 μ)
    (first : ∀ k, (fun t => ∫ ω, Z k t ω ∂μ) =O[atTop] g)
    (second : ∀ k, (fun t => ∫ ω, ‖Z k t ω‖^2 ∂μ) =O[atTop] h) :
    ((fun t => ∫ ω, D t ω ∂μ) =O[atTop] g) ∧
    ((fun t => ∫ ω, ‖D t ω‖^2 ∂μ) =O[atTop] h) := by
  let m (k : ι) (t : ℝ) := ∫ ω, Z k t ω ∂μ
  let p (k : ι) (t : ℝ) := ∫ ω, ‖Z k t ω‖^2 ∂μ
  let K := ∑ k, ‖L k‖^2
  have powInt (k t) := (memLp_two_iff_integrable_sq_norm (lp k t).1).mp (lp k t)
  constructor
  · have mapped (k) : (fun t => L k (m k t)) =O[atTop] m k :=
      IsBigO.of_bound ‖L k‖ (.of_forall fun t => (L k).le_opNorm _)
    have sum := IsBigO.sum (s := Finset.univ) (fun k _ => (mapped k).trans (first k))
    apply IsBigO.trans (g := fun t => ∑ k, L k (m k t)) _ sum
    apply IsBigO.of_bound 2
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have iz (k) := (lp k t).integrable (by norm_num)
    simp_rw [expand t ht,integral_smul,integral_finsetSum _ (fun k _ => (L k).integrable_comp (iz k)),
      ContinuousLinearMap.integral_comp_comm _ (iz _)]
    exact (norm_smul_le ..).trans (mul_le_mul_of_nonneg_right (scale t ht) (norm_nonneg _))
  · have sum := IsBigO.sum (s := Finset.univ) (fun k _ => second k)
    apply IsBigO.trans (g := fun t => ∑ k, p k t) _ sum
    apply IsBigO.of_bound (4*K)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have bound (ω) : ‖D t ω‖^2 ≤ (4*K) * ∑ k, ‖Z k t ω‖^2 := by
      rw [expand t ht ω]
      have norm : ‖s t • ∑ k, L k (Z k t ω)‖ ≤ 2 * ∑ k, ‖L k‖*‖Z k t ω‖ := by
        apply (norm_smul_le ..).trans
        apply mul_le_mul (scale t ht) _ (norm_nonneg _) (by norm_num)
        exact (norm_sum_le ..).trans (Finset.sum_le_sum fun k _ => (L k).le_opNorm _)
      calc
        _ ≤ (2 * ∑ k, ‖L k‖*‖Z k t ω‖)^2 := pow_le_pow_left₀ (norm_nonneg _) norm 2
        _ = 4 * (∑ k, ‖L k‖*‖Z k t ω‖)^2 := by ring
        _ ≤ 4 * (K * ∑ k, ‖Z k t ω‖^2) := mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq ..) (by norm_num)
        _ = _ := (mul_assoc ..).symm
    have maj := (integrable_finsetSum Finset.univ (fun k _ => powInt k t)).const_mul (4*K)
    have meas : AEStronglyMeasurable (D t) μ := by
      rw [funext (expand t ht)]
      exact (Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
        (L k).continuous.comp_aestronglyMeasurable (lp k t).1).const_smul _
    have int : Integrable (fun ω => ‖D t ω‖^2) μ := maj.mono' (meas.norm.pow 2)
      (.of_forall fun ω => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (bound ω))
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _)),
      Real.norm_of_nonneg (Finset.sum_nonneg (fun k _ => integral_nonneg (fun _ => sq_nonneg _)))]
    have e := integral_mono int maj bound
    rw [integral_const_mul,integral_finsetSum _ (fun k _ => powInt k t)] at e
    exact e

end StageGrowth
