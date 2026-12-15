import StageGrowth.CovarianceIdentity

open MeasureTheory Matrix Set
open scoped Matrix

namespace StageGrowth

/-- Each type contributes a nonnegative summand to the expected Perron coordinate. -/
theorem perron_mean_entry_bound {n : ℕ} (a j : Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (w : Fin (n+1) → ℝ) (hw : ∀ i, 0 < w i) (d : ℝ)
    (eig : generator (fun i => (r i : ℂ)) *ᵥ (fun i => (w i : ℂ)) =
      (d:ℂ) • (fun i => (w i : ℂ))) {t : ℝ} (ht : 0 ≤ t) :
    (expectedMatrix r hr t a j).re ≤ Real.exp (d*t) * (w a / w j) := by
  let m (i : Fin (n+1)) := ∫ ω, (stageCount (fun _ : Fin 1 => a) t ω i : ℝ) ∂clockLaw 1 r hr
  have row : expectedMatrix r hr t a = fun i => (m i : ℂ) := by
    funext i
    simp only [expectedMatrix,integral_complex_ofReal,m]
  have e := congrFun ((expected_eigenvectors r hr ht (d:ℂ) (fun i => (w i : ℂ))).1 eig) a
  change (expectedMatrix r hr t a) ⬝ᵥ _ = Complex.exp (t*(d:ℂ))*(w a : ℂ) at e
  rw [row] at e ⊢
  simp only [← Complex.ofReal_mul,← Complex.ofReal_exp,dotProduct,
    ← Complex.ofReal_sum,Complex.ofReal_inj] at e
  have hj : m j*w j ≤ ∑ i, m i*w i := Finset.single_le_sum (f := fun i => m i*w i)
    (fun i _ => mul_nonneg (integral_nonneg (fun _ => Nat.cast_nonneg _)) (hw i).le) (Finset.mem_univ j)
  rw [e,mul_comm t d] at hj
  simpa only [← mul_div_assoc,Complex.ofReal_re] using (le_div_iff₀ (hw j)).mpr hj

private theorem exp_decay_integral {d t : ℝ} (hd : 0 < d) :
    (∫ s in 0..t, Real.exp (-d*s)) ≤ 1/d := by
  have der (s : ℝ) : HasDerivAt (fun x => Real.exp (-d*x)/(-d)) (Real.exp (-d*s)) s := by
    convert (((hasDerivAt_id s).const_mul (-d)).exp.div_const (-d)) using 1; simp [hd.ne']
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => der s)
    ((by fun_prop : Continuous (fun s : ℝ => Real.exp (-d*s))).intervalIntegrable ..)
  rw [eq]
  simp only [mul_zero,Real.exp_zero,div_neg]
  linarith [div_nonneg (Real.exp_pos (-d*t)).le hd.le]

/-- Uniform second-moment bound for the exponentially normalized Perron
coordinate of a single founder. The bound is valid for unequal stage rates. -/
theorem perron_second_moment_bound {n : ℕ} (a : Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (w : Fin (n+1) → ℝ) (hw : ∀ i, 0 < w i) (d : ℝ) (hd : 0 < d)
    (eig : generator (fun i => (r i : ℂ)) *ᵥ (fun i => (w i : ℂ)) =
      (d:ℂ) • (fun i => (w i : ℂ))) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-2*d*t) * coordinateSecond a r hr (fun i => (w i : ℂ)) t ≤
      ‖(w a : ℂ)‖^2 + ∑ j, jumpVariance r (fun i => (w i : ℂ)) j * ((w a / w j) / d) := by
  let ξ (i : Fin (n+1)) := (w i : ℂ)
  let m (s : ℝ) (j : Fin (n+1)) := (expectedMatrix r hr s a j).re
  let c := jumpVariance r ξ
  have bound (j) : (∫ s in 0..t, Real.exp (-2*d*s)*m s j) ≤ (w a / w j) / d := by
    have mi : IntervalIntegrable (fun s => m s j) volume 0 t := by
      simpa only [m,expectedMatrix,integral_complex_ofReal,Complex.ofReal_re] using
        expected_stage_intervalIntegrable (fun _ : Fin 1 => a) r hr j 0 t
    have cont : Continuous (fun s : ℝ => Real.exp (-2*d*s)) := by fun_prop
    have maj : Continuous (fun s : ℝ => Real.exp (-d*s)*(w a/w j)) := by fun_prop
    apply (intervalIntegral.integral_mono_on ht (mi.continuousOn_mul cont.continuousOn)
      (maj.intervalIntegrable ..) _).trans
    · rw [intervalIntegral.integral_mul_const,div_eq_mul_inv (w a/w j),mul_comm (w a/w j) d⁻¹]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [one_div] using exp_decay_integral (t := t) hd) (div_nonneg (hw a).le (hw j).le)
    · intro s hs
      calc
        _ ≤ Real.exp (-2*d*s)*(Real.exp (d*s)*(w a/w j)) :=
          mul_le_mul_of_nonneg_left (perron_mean_entry_bound a j r hr w hw d eig hs.1) (Real.exp_pos _).le
        _ = _ := by rw [← mul_assoc,← Real.exp_add]; ring_nf
  have eq := stochastic_second_moment_identity r hr ξ (d:ℂ) eig a ht
  simp only [Complex.ofReal_re] at eq
  rw [eq,mul_add,← mul_assoc,← Real.exp_add,show -2*d*t+2*d*t=0 by ring,Real.exp_zero,one_mul,
    Finset.mul_sum]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro j _
  rw [mul_left_comm,← intervalIntegral.integral_const_mul]
  have combine (s : ℝ) : Real.exp (-2*d*t) * (Real.exp (2*d*(t-s))*m s j) =
      Real.exp (-2*d*s)*m s j := by rw [← mul_assoc,← Real.exp_add]; ring_nf
  change c j * (∫ s in 0..t, Real.exp (-2*d*t) * (Real.exp (2*d*(t-s))*m s j)) ≤ _
  simp_rw [combine]
  exact mul_le_mul_of_nonneg_left (bound j) (mul_nonneg (hr j).le (sq_nonneg _))

end StageGrowth
