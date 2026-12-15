import StageGrowth.StageFlux

open MeasureTheory ProbabilityTheory Set

namespace StageGrowth

/-- Integrating a continuation over the first exponential clock, with the
substitution v=t-u which exposes the usual integrating factor. -/
theorem exponential_continuation {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (g : ℝ → ℝ) :
    (∫ u in Iic t, g (t-u) ∂expMeasure r) =
      Real.exp (-(r*t)) * ∫ v in 0..t, r * Real.exp (r*v) * g v := by
  change (∫ u in Iic t, g (t-u) ∂volume.withDensity (gammaPDF 1 r)) = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (μ := volume) (s := Iic t) (f := gammaPDF 1 r)
    ((measurable_gammaPDFReal 1 r).ennreal_ofReal) (.of_forall fun _ => ENNReal.ofReal_lt_top)
    (fun u => g (t-u)) measurableSet_Iic]
  have eq (u : ℝ) : (gammaPDF 1 r u).toReal • g (t-u) =
      (Ici 0).indicator (fun u => r*Real.exp (-(r*u))*g (t-u)) u := by
    by_cases h : 0 ≤ u
    · simp [gammaPDF,gammaPDFReal,h,smul_eq_mul,ENNReal.toReal_ofReal (mul_nonneg hr.le (Real.exp_pos _).le)]
    · simp [gammaPDF,gammaPDFReal,h]
  simp_rw [eq]
  rw [integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici]
  rw [show (Ici 0 ∩ Iic t : Set ℝ) = Icc 0 t by rfl,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht,← intervalIntegral.integral_const_mul]
  let f (v : ℝ) := r * Real.exp (-(r*(t-v))) * g v
  have swap := intervalIntegral.integral_comp_sub_left (a := 0) (b := t) f t
  simp only [sub_self,sub_zero] at swap
  calc
    _ = ∫ u in 0..t, f (t-u) := intervalIntegral.integral_congr (fun u _ => by simp [f])
    _ = ∫ v in 0..t, f v := swap
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro v _
      dsimp [f]
      rw [show -(r*(t-v)) = -(r*t)+r*v by ring,Real.exp_add]
      ring

end StageGrowth
