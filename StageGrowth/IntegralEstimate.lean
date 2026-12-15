import StageGrowth.Paper
import StageGrowth.Projection
import StageGrowth.MeanSemigroup
import Mathlib.Analysis.Normed.Operator.Asymptotics

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped Matrix Matrix.Norms.Operator

namespace StageGrowth.Paper

/-- Lemma 11, applied to the stochastic means using the mean-semigroup
identity from Section 2. -/
theorem integral_estimate_of_meanSemigroup {n : ℕ} (r : ℝ) (hr : 0 < r)
    (semigroup : MeanSemigroup (fun _ : Fin (n+2) => r) (fun _ => hr)) (k j : Fin (n+2)) :
    SecondMomentIntegral r hr k j := by
  let A := generator (n := n+1) (fun _ => (r:ℂ))
  let ρ := (r:ℂ)*(stageRoot (n+2) k-1)
  let b := 2*ρ.re
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have eig : IsEigenvalue A ρ := (spectrum_list hr').mpr ⟨k,rfl⟩
  have growth := mean_growth_bound (n := n+1) hr
  have bound : (fun t => ∫ s in 0..t, Real.exp (b*(t-s)) • meanMatrix A s) =O[atTop]
      (fun t => Real.exp (growthRate (n+2) r*t) + Real.exp (b*t)) := by
    by_cases hz : ρ.re = 0
    · -- For a = 0 the integral is (M(t) - I) A⁻¹.
      have hzero : b = 0 := by simp [b,hz]
      have unit : IsUnit A := by
        rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
        intro hsing
        obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hsing
        obtain ⟨l,hl⟩ := (spectrum_list hr').mp ⟨v,hv,(by simpa using h : A *ᵥ v = (0:ℂ) • v)⟩
        have root := (root_list (Nat.succ_pos (n+1)) (stageRoot (n+2) l)).mpr ⟨l,rfl⟩
        have h1 : stageRoot (n+2) l = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hl.symm).resolve_left hr')
        simp [h1] at root
      let R := (ContinuousLinearMap.mul ℝ (Matrix (Fin (n+2)) (Fin (n+2)) ℂ)).flip
        (↑(unit.unit⁻¹) : Matrix _ _ ℂ)
      have rate_pos := (geometric_perron_left (n := n+1) hr).rate_pos
      have one_bound : (fun _ : ℝ => (1 : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)) =O[atTop]
          (fun t => Real.exp (growthRate (n+2) r*t)) := by
        apply IsBigO.of_bound 1
        filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
        simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using Real.one_le_exp (mul_nonneg rate_pos.le ht)
      have unweighted : (fun t => ∫ s in 0..t, meanMatrix A s) =O[atTop]
          (fun t => Real.exp (growthRate (n+2) r*t)) := by
        apply ((R.isBigO_comp _ atTop).trans (growth.sub one_bound)).congr_left
        intro t
        exact (unweighted_integral_eq A unit t).symm
      simp only [hzero,zero_mul,Real.exp_zero,one_smul]
      apply unweighted.trans (IsBigO.of_bound 1 ?_)
      exact .of_forall fun t => by
        simp only [Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.norm_of_nonneg (add_nonneg (Real.exp_pos _).le zero_le_one),one_mul]
        linarith
    · -- For a ≠ 0, Lemma 12 makes the matrix multiplying J(t) invertible.
      have hb : b ≠ 0 := mul_ne_zero (by norm_num) hz
      have unit : IsUnit (1 - b⁻¹ • A) := by
        rw [← algebraMap_smul ℂ b⁻¹ A]
        simpa [b,A] using shifted_generator_isUnit hr eig hz
      let L := (-b⁻¹) • (ContinuousLinearMap.mul ℝ (Matrix (Fin (n+2)) (Fin (n+2)) ℂ) (↑(unit.unit⁻¹) : Matrix _ _ ℂ))
      apply ((L.isBigO_comp _ atTop).trans (integral_boundary_bound A b _ growth)).congr_left
      intro t
      rw [weighted_integral_eq A hb unit t]
      change (-b⁻¹) • (_ * (meanMatrix A t - Real.exp (b*t) • 1)) = _
      rw [neg_smul,mul_smul_comm,← smul_neg,← mul_neg,neg_sub]
  let L : Matrix (Fin (n+2)) (Fin (n+2)) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun X => (X 0 j).re
      map_add' := fun _ _ => rfl
      map_smul' := fun a X => by simp [Matrix.smul_apply] }
  let E := L.toContinuousLinearMap
  have finalBound := (E.isBigO_comp _ atTop).trans bound
  intro _
  apply finalBound.congr' _ (.of_forall fun _ => rfl)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have contM : Continuous (meanMatrix A) :=
    continuous_iff_continuousAt.mpr fun s => (mean_derivative A s).continuousAt
  have cont : Continuous (fun s : ℝ => Real.exp (b*(t-s)) • meanMatrix A s) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).smul contM
  rw [← E.intervalIntegral_comp_comm (cont.intervalIntegrable (μ := volume) 0 t)]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le ht] at hs
  dsimp only
  rw [semigroup s hs.1]
  change (Real.exp (b*(t-s)) • (meanMatrix A s 0 j)).re = _
  exact Complex.reCLM.map_smul (Real.exp (b*(t-s))) (meanMatrix A s 0 j)

/-- Lemma 11 for the actual stochastic stage counts. -/
theorem second_moment_integral {n : ℕ} (r : ℝ) (hr : 0 < r) (k j : Fin (n+2)) :
    SecondMomentIntegral r hr k j :=
  integral_estimate_of_meanSemigroup r hr (stochastic_mean_semigroup _ _) k j

end StageGrowth.Paper
