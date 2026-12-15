import StageGrowth.Mean
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open NormedSpace MeasureTheory Matrix
open scoped Matrix.Norms.Operator

namespace StageGrowth

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mean_derivative (A : Matrix ι ι ℂ) (s : ℝ) :
    HasDerivAt (meanMatrix A) (A * meanMatrix A s) s := by
  have eqM (t : ℝ) : meanMatrix A t = exp (t • A) := by
    unfold meanMatrix
    rw [← algebraMap_smul ℂ t A]
    rfl
  simpa only [funext eqM, eqM] using hasDerivAt_exp_smul_const' A s

/-- The derivative on the right, used by the unweighted case of Lemma 11. -/
theorem mean_derivative_right (A : Matrix ι ι ℂ) (s : ℝ) :
    HasDerivAt (meanMatrix A) (meanMatrix A s * A) s := by
  let M (t : ℝ) := exp (t • A)
  have eqM (t : ℝ) : meanMatrix A t = M t := by
    unfold meanMatrix M
    rw [← algebraMap_smul ℂ t A]
    rfl
  simpa only [funext eqM, eqM, M] using hasDerivAt_exp_smul_const A s

/-- Lemma 11, a = 0. Integrating M' = M A gives the boundary term on
the left of the inverse, as in the manuscript. -/
theorem unweighted_integral_eq (A : Matrix ι ι ℂ) (unit : IsUnit A) (t : ℝ) :
    (∫ s in 0..t, meanMatrix A s) = (meanMatrix A t - 1) * (↑(unit.unit⁻¹) : Matrix ι ι ℂ) := by
  have cont : Continuous (meanMatrix A) := continuous_iff_continuousAt.mpr fun s => (mean_derivative A s).continuousAt
  have fundamental := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => mean_derivative_right A s) ((cont.mul continuous_const).intervalIntegrable 0 t)
  let L := (ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ)).flip A
  have pull := L.intervalIntegral_comp_comm (μ := volume) (cont.intervalIntegrable 0 t)
  change (∫ s in 0..t, meanMatrix A s * A) = (∫ s in 0..t, meanMatrix A s) * A at pull
  rw [pull,show meanMatrix A 0 = 1 by simp [meanMatrix]] at fundamental
  have cancel : A * (↑(unit.unit⁻¹) : Matrix ι ι ℂ) = 1 := unit.unit.mul_inv
  rw [← fundamental,mul_assoc,cancel,mul_one]

/-- Integration by parts with scalar factor exp(-b s) and matrix M(s).
Taking b = 2a gives the boundary and integral terms in the paper. -/
private theorem integration_by_parts (A : Matrix ι ι ℂ) (b t : ℝ) :
    let J := ∫ s in 0..t, Real.exp (-b*s) • meanMatrix A s
    A * J = Real.exp (-b*t) • meanMatrix A t - 1 + b • J := by
  let w (s : ℝ) := Real.exp (-b*s)
  have dw (s : ℝ) : HasDerivAt w (-b*w s) s := by
    simpa [w,mul_comm] using (((hasDerivAt_id s).const_mul (-b)).exp)
  have cm : Continuous (meanMatrix A) := continuous_iff_continuousAt.mpr fun s => (mean_derivative A s).continuousAt
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun s => (dw s).continuousAt
  have parts := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    (a := 0) (b := t) cw.continuousOn cm.continuousOn
    (fun s _ => dw s) (fun s _ => mean_derivative A s)
    ((continuous_const.mul cw).intervalIntegrable 0 t) ((continuous_const.mul cm).intervalIntegrable 0 t)
  let L := ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ) A
  have pull := L.intervalIntegral_comp_comm (μ := volume) ((cw.smul cm).intervalIntegrable 0 t)
  change (∫ s in 0..t, A * (w s • meanMatrix A s)) = A * (∫ s in 0..t, w s • meanMatrix A s) at pull
  simp_rw [mul_smul_comm] at pull
  rw [pull] at parts
  simp_rw [mul_smul,intervalIntegral.integral_smul] at parts
  simpa [w,meanMatrix,sub_neg_eq_add] using parts

/-- The displayed equation for J(t) in the nonzero case of Lemma 11. -/
theorem stage_integral_by_parts (A : Matrix ι ι ℂ) {b : ℝ} (hb : b ≠ 0) (t : ℝ) :
    let J := ∫ s in 0..t, Real.exp (-b*s) • meanMatrix A s
    J = (-b)⁻¹ • (Real.exp (-b*t) • meanMatrix A t - 1) + b⁻¹ • (A * J) := by
  dsimp only
  rw [integration_by_parts A b t,smul_add,smul_smul,inv_mul_cancel₀ hb,one_smul,inv_neg,neg_smul]
  abel

private theorem factor_weight (A : Matrix ι ι ℂ) (b t : ℝ) :
    (∫ s in 0..t, Real.exp (b*(t-s)) • meanMatrix A s) =
      Real.exp (b*t) • (∫ s in 0..t, Real.exp (-b*s) • meanMatrix A s) := by
  rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [smul_smul,← Real.exp_add,show b*t + -b*s = b*(t-s) by ring]

/-- Collect the J terms, then multiply by exp(b t). -/
private theorem collect_weighted_integral (A : Matrix ι ι ℂ) {b : ℝ} (hb : b ≠ 0) (t : ℝ) :
    (1 - b⁻¹ • A) * (∫ s in 0..t, Real.exp (b*(t-s)) • meanMatrix A s) =
      b⁻¹ • (Real.exp (b*t) • 1 - meanMatrix A t) := by
  let J := ∫ s in 0..t, Real.exp (-b*s) • meanMatrix A s
  have parts := stage_integral_by_parts A hb t
  change J = _ + b⁻¹ • (A*J) at parts
  have collected : (1 - b⁻¹ • A) * J = (-b)⁻¹ • (Real.exp (-b*t) • meanMatrix A t - 1) := by
    rw [sub_mul,one_mul,smul_mul_assoc]
    exact sub_eq_iff_eq_add.mpr parts
  rw [factor_weight,mul_smul_comm,collected,smul_comm,inv_neg,neg_smul,smul_sub,smul_smul,
    ← Real.exp_add,show b*t + -b*t = 0 by ring,Real.exp_zero,one_smul,← smul_neg,neg_sub]

/-- Lemma 11, a ≠ 0. Lemma 12 supplies the inverse of I - A/(2a). -/
theorem weighted_integral_eq (A : Matrix ι ι ℂ) {b : ℝ} (hb : b ≠ 0)
    (unit : IsUnit (1 - b⁻¹ • A)) (t : ℝ) :
    (∫ s in 0..t, Real.exp (b*(t-s)) • meanMatrix A s) =
      (↑(unit.unit⁻¹) : Matrix ι ι ℂ) * (b⁻¹ • (Real.exp (b*t) • 1 - meanMatrix A t)) := by
  have cancel : (↑(unit.unit⁻¹) : Matrix ι ι ℂ) * (1 - b⁻¹ • A) = 1 := unit.unit.inv_mul
  rw [← collect_weighted_integral A hb t,← mul_assoc,cancel,one_mul]

/-- The integrated identity, also valid for singular A - b I. -/
theorem weighted_integral_identity (A : Matrix ι ι ℂ) (b t : ℝ) :
    (A - b • 1) * (∫ s in 0..t, Real.exp (b*(t-s)) • meanMatrix A s) =
      meanMatrix A t - Real.exp (b*t) • 1 := by
  rw [factor_weight,mul_smul_comm,sub_mul,smul_mul_assoc,one_mul,integration_by_parts A b t,
    add_sub_cancel_right,smul_sub,smul_smul,← Real.exp_add,show b*t + -b*t = 0 by ring,Real.exp_zero,one_smul]

end StageGrowth
