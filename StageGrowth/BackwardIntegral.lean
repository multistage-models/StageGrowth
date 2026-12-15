import StageGrowth.Integral
import Mathlib.Analysis.Complex.RealDeriv

open MeasureTheory Matrix Set Filter Topology
open scoped Matrix Matrix.Norms.Operator

namespace StageGrowth

/-- Variation of constants for a variance vector with initial value zero.
Differentiating a row of M(T-v) against the variance cancels the two
generator terms. The remaining integrand is the one in Athreya's identity. -/
theorem variance_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (c : ι → ℂ) (b : ℝ) (V : ℝ → ι → ℂ)
    (cont : ∀ i, ContinuousOn (fun t => V t i) (Ici 0))
    (zero : V 0 = 0)
    (ode : ∀ v ≥ 0, ∀ i, HasDerivWithinAt (fun t => V t i)
      ((A *ᵥ V v) i + (Real.exp (b*v) : ℂ)*c i) (Ici v) v) (i : ι) {T : ℝ} (hT : 0 ≤ T) :
    V T i = ∑ j, (∫ s in 0..T, (Real.exp (b*(T-s)) : ℂ) * meanMatrix A s i j) * c j := by
  let M := meanMatrix A
  let H (v : ℝ) := M (T-v) i ⬝ᵥ V v
  let D (v : ℝ) := ∑ j, ((Real.exp (b*v) : ℂ) * M (T-v) i j)*c j
  have md (v : ℝ) (j : ι) : HasDerivAt (fun u : ℝ => M (T-u) i j)
      (-((M (T-v) * A) i j)) v := by
    let L : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun X => X i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have d := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (T-v) (mean_derivative_right A (T-v))
    simpa [Function.comp_def,L,M] using d.scomp v ((hasDerivAt_const v T).sub (hasDerivAt_id v))
  have mc (j) : Continuous (fun v : ℝ => M (T-v) i j) :=
    continuous_iff_continuousAt.mpr fun v => (md v j).continuousAt
  have hc : ContinuousOn H (Icc 0 T) := by
    apply continuousOn_finsetSum
    intro j _
    exact (mc j).continuousOn.mul ((cont j).mono Icc_subset_Ici_self)
  have terms (j) : Continuous (fun v : ℝ => ((Real.exp (b*v) : ℂ)*M (T-v) i j)*c j) :=
    (((by fun_prop : Continuous (fun v : ℝ => (Real.exp (b*v) : ℂ)))).mul (mc j)).mul continuous_const
  have dc : Continuous D := continuous_finsetSum _ (fun j _ => terms j)
  have hd (v : ℝ) (hv : v ∈ Ioo 0 T) : HasDerivWithinAt H (D v) (Ioi v) v := by
    have d := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun j _ =>
      ((md v j).hasDerivWithinAt (s := Ici v)).mul (ode v hv.1.le j))
    apply (d.mono Ioi_subset_Ici_self).congr_deriv
    have cancel : (M (T-v)*A) i ⬝ᵥ V v = M (T-v) i ⬝ᵥ (A *ᵥ V v) := by
      rw [dotProduct_mulVec]
      rfl
    change (∑ j, (-(M (T-v)*A) i j * V v j + M (T-v) i j *
      ((A *ᵥ V v) j + (Real.exp (b*v) : ℂ)*c j))) = D v
    simp only [D,mul_add,Finset.sum_add_distrib,neg_mul,Finset.sum_neg_distrib]
    change -( (M (T-v)*A) i ⬝ᵥ V v) + (M (T-v) i ⬝ᵥ (A *ᵥ V v) + _) = _
    rw [cancel,neg_add_cancel_left]
    exact Finset.sum_congr rfl fun j _ => by ring
  have ft := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT hc hd (dc.intervalIntegrable ..)
  have start : H 0 = 0 := by simp [H,zero]
  have finish : H T = V T i := by simp [H,M,meanMatrix,Matrix.one_apply,dotProduct,ite_mul]
  rw [start,finish,sub_zero] at ft
  rw [← ft,show (∫ v in 0..T, D v) = ∑ j, ∫ v in 0..T, ((Real.exp (b*v) : ℂ)*M (T-v) i j)*c j from
    intervalIntegral.integral_finsetSum (fun j _ => (terms j).intervalIntegrable ..)]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_mul_const]
  congr 1
  let f (s : ℝ) := (Real.exp (b*(T-s)) : ℂ) * M s i j
  have swap := intervalIntegral.integral_comp_sub_left (a := 0) (b := T) f T
  simpa [f,M] using swap

end StageGrowth
