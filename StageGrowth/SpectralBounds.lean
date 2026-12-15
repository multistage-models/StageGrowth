import StageGrowth.Resolvent
import StageGrowth.Integral
import Mathlib.Analysis.Asymptotics.Lemmas

open Matrix MeasureTheory Filter Asymptotics Topology
open scoped Matrix Matrix.Norms.Operator

namespace StageGrowth

/-- All modal factors have the same modulus before subtracting one. -/
theorem norm_stageRoot {n : ℕ} (k : Fin (n+1)) :
    ‖stageRoot (n+1) k‖ = divisionRoot (n+1) := by
  have hr : 0 < divisionRoot (n+1) := Real.rpow_pos_of_pos (by norm_num) _
  rw [stageRoot, norm_mul, Complex.norm_of_nonneg hr.le, norm_pow, Complex.norm_exp]
  simp [Complex.div_re]

/-- The two boundary terms of the matrix integral inherit the growth bound on M. -/
theorem integral_boundary_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) (b r : ℝ)
    (growth : meanMatrix A =O[atTop] (fun t => Real.exp (r*t))) :
    (fun t => meanMatrix A t - Real.exp (b*t) • 1) =O[atTop]
      (fun t => Real.exp (r*t) + Real.exp (b*t)) := by
  obtain ⟨C,hC,estimate⟩ := isBigO_iff'.mp growth
  apply IsBigO.of_bound (C+1)
  filter_upwards [estimate] with t ht
  simp only [Real.norm_of_nonneg (Real.exp_pos _).le] at ht
  rw [Real.norm_of_nonneg (add_pos (Real.exp_pos _) (Real.exp_pos _)).le]
  apply (norm_sub_le ..).trans
  rw [norm_smul,norm_one,mul_one,Real.norm_of_nonneg (Real.exp_pos _).le]
  nlinarith [Real.exp_pos (r*t),mul_pos hC (Real.exp_pos (b*t))]

/-- General bound when A - b I is invertible. -/
theorem weighted_integral_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) (b r : ℝ) (invertible : IsUnit (A - b • 1))
    (growth : meanMatrix A =O[atTop] (fun t => Real.exp (r*t))) :
    (fun t => ∫ s in 0..t, Real.exp (b*(t-s)) • meanMatrix A s) =O[atTop]
      (fun t => Real.exp (r*t) + Real.exp (b*t)) := by
  let L := ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ) (↑(invertible.unit⁻¹) : Matrix ι ι ℂ)
  have bound := (L.isBigO_comp (fun t => meanMatrix A t - Real.exp (b*t) • 1) atTop).trans
    (integral_boundary_bound A b r growth)
  apply bound.congr_left
  intro t
  change _ * (meanMatrix A t - Real.exp (b*t) • 1) = _
  rw [← weighted_integral_identity A b t,← mul_assoc,show (↑(invertible.unit⁻¹) : Matrix ι ι ℂ) * (A-b • 1) = 1 from invertible.unit.inv_mul,one_mul]

end StageGrowth
