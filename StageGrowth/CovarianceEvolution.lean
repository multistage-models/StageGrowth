import StageGrowth.SecondMomentODE
import StageGrowth.BackwardIntegral

open MeasureTheory Matrix Set Filter Topology
open scoped Matrix

namespace StageGrowth

/-- Variance of the complex coordinate, using its exact first moment for
an initial particle of type i. -/
noncomputable def coordinateVariance {n : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    (ξ : Fin (n+1) → ℂ) (ρ : ℂ) (t : ℝ) (i : Fin (n+1)) : ℝ :=
  coordinateSecond i r hr ξ t - Real.exp (2*ρ.re*t)*‖ξ i‖^2

private theorem variance_zero {n : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    (ξ : Fin (n+1) → ℂ) (ρ : ℂ) (i : Fin (n+1)) : coordinateVariance r hr ξ ρ 0 i = 0 := by
  have eq : ∀ᵐ ω ∂clockLaw 1 r hr, countCoordinate (fun _ : Fin 1 => i) ξ 0 ω = ξ i :=
    (clocks_positive (f := 1) r hr).mono (fun ω hw => coordinate_before_first i ω hw ξ le_rfl (hw _))
  simp only [coordinateVariance,coordinateSecond, mul_zero,Real.exp_zero,one_mul]
  rw [integral_congr_ae (eq.mono fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h)]
  simp

/-- The covariance equation in the eigenvector direction. Its forcing
term is the stage rate times the squared change at the replacement event. -/
theorem coordinateVariance_ode {n : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    (ξ : Fin (n+1) → ℂ) (ρ : ℂ) (eig : generator (fun i => (r i : ℂ)) *ᵥ ξ = ρ • ξ) :
    let V (t : ℝ) (i : Fin (n+1)) := (coordinateVariance r hr ξ ρ t i : ℂ)
    let A := generator (fun i => (r i : ℂ))
    (∀ i, ContinuousOn (fun t => V t i) (Ici 0)) ∧ ∀ t ≥ 0, ∀ i,
      HasDerivWithinAt (fun v => V v i)
        ((A *ᵥ V t) i + (Real.exp (2*ρ.re*t) : ℂ)*(jumpVariance r ξ i : ℂ)) (Ici t) t := by
  let F (v : ℝ) (i : Fin (n+1)) := coordinateSecond i r hr ξ v
  let q (j : Fin (n+1)) := ‖ξ j‖^2
  let b := 2*ρ.re
  let e (v : ℝ) := Real.exp (b*v)
  have ode := coordinateSecond_ode r hr ξ ρ eig
  have ec : Continuous e := by dsimp [e]; fun_prop
  refine ⟨fun i => Complex.continuous_ofReal.comp_continuousOn
    ((ode.1 i).sub (ec.continuousOn.mul (g := fun _ => q i) continuousOn_const)),?_⟩
  intro t ht i
  have ed : HasDerivAt e (e t * b) t := by
    simpa [e] using ((hasDerivAt_id t).const_mul b).exp
  have fd := (ode.2 t ht i).sub ((ed.mul_const (q i)).hasDerivWithinAt (s := Ici t))
  apply (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t fd).congr_deriv
  have jv := jumpVariance_identity r ξ ρ eig i
  change _ = (generator (fun i => (r i : ℂ)) *ᵥ (fun j => (coordinateVariance r hr ξ ρ t j : ℂ))) i +
    (e t : ℂ)*(jumpVariance r ξ i : ℂ)
  rw [← jv,generator_action,generator_action]
  induction i using Fin.lastCases with
  | last =>
    simp [successorMoment,mulVec,offspring,offspringMatrix,single_dotProduct,coordinateVariance,
      q,e,b,Complex.mul_re]
    simp only [← Complex.ofReal_pow,Complex.ofReal_re]
    push_cast
    ring
  | cast j =>
    simp [successorMoment,mulVec,offspring,offspringMatrix,single_dotProduct,coordinateVariance,
      q,e,b,Complex.mul_re]
    simp only [← Complex.ofReal_pow,Complex.ofReal_re]
    push_cast
    ring

/-- Athreya's coefficient is the right derivative at zero of the variance
in the eigenvector direction. This equals the rate times the squared jump. -/
theorem variance_derivative_zero {n : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    (ξ : Fin (n+1) → ℂ) (ρ : ℂ) (eig : generator (fun i => (r i : ℂ)) *ᵥ ξ = ρ • ξ)
    (i : Fin (n+1)) :
    HasDerivWithinAt (fun t => (coordinateVariance r hr ξ ρ t i : ℂ))
      (jumpVariance r ξ i : ℂ) (Ici 0) 0 := by
  have h := (coordinateVariance_ode r hr ξ ρ eig).2 0 le_rfl i
  simpa only [variance_zero,Complex.ofReal_zero,← Pi.zero_def,Matrix.mulVec_zero,Pi.zero_apply,
    mul_zero,Real.exp_zero,Complex.ofReal_one,one_mul,zero_add] using h

/-- The second-moment identity for every starting type and every right
eigenvector. The real entries of M are the means of the actual stage counts. -/
theorem stochastic_second_moment_identity {n : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    (ξ : Fin (n+1) → ℂ) (ρ : ℂ) (eig : generator (fun i => (r i : ℂ)) *ᵥ ξ = ρ • ξ)
    (i : Fin (n+1)) {t : ℝ} (ht : 0 ≤ t) :
    coordinateSecond i r hr ξ t = Real.exp (2*ρ.re*t)*‖ξ i‖^2 +
      ∑ j, jumpVariance r ξ j * ∫ s in 0..t, Real.exp (2*ρ.re*(t-s))*(expectedMatrix r hr s i j).re := by
  let A := generator (fun i => (r i : ℂ))
  let V (v : ℝ) (j : Fin (n+1)) := (coordinateVariance r hr ξ ρ v j : ℂ)
  let c (j : Fin (n+1)) := jumpVariance r ξ j
  let b := 2*ρ.re
  have ode := coordinateVariance_ode r hr ξ ρ eig
  have z : V 0 = 0 := funext fun j => by simp [V,variance_zero]
  have eq := variance_integral A (fun j => (c j : ℂ)) b V ode.1 z ode.2 i ht
  have entry (j) : (∫ s in 0..t, (Real.exp (b*(t-s)) : ℂ)*meanMatrix A s i j) =
      ((∫ s in 0..t, Real.exp (b*(t-s))*(expectedMatrix r hr s i j).re : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    intro s hs
    dsimp only [A]
    rw [← stochastic_mean_semigroup r hr s hs.1]
    simp only [expectedMatrix,integral_complex_ofReal,Complex.ofReal_re,Complex.ofReal_mul]
  simp_rw [entry] at eq
  have ve : coordinateVariance r hr ξ ρ t i =
      ∑ j, c j * ∫ s in 0..t, Real.exp (b*(t-s))*(expectedMatrix r hr s i j).re := by
    have castEq := eq.trans (Finset.sum_congr rfl fun j _ => mul_comm _ (c j : ℂ))
    dsimp only [V] at castEq
    exact_mod_cast castEq
  unfold coordinateVariance at ve
  linarith

end StageGrowth
