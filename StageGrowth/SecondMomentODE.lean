import StageGrowth.MomentRegularity
import StageGrowth.ExponentialKernel
import StageGrowth.JumpVariance

open MeasureTheory Matrix Set Filter Topology
open scoped Matrix

namespace StageGrowth

/-- Continuation at a transition: one successor at an internal stage,
two independent successors at division. B is the squared mean of a daughter. -/
noncomputable def successorMoment {n : ℕ} (f : Fin (n+1) → ℝ) (B : ℝ) (a : Fin (n+1)) : ℝ :=
  Fin.lastCases (2*f 0 + 2*B) (fun k => f k.succ) a

/-- The derivative of the unscaled moment. Conditioning on the first
exponential clock gives an integral with a continuous primitive; its
derivative is the transition rate times the change in expected moment. -/
theorem coordinateSecond_ode_of_mean {n : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    (ξ : Fin (n+1) → ℂ) (B : ℝ → ℝ) (contB : Continuous B)
    (mean : ∀ t ≥ 0, ‖∫ ω, countCoordinate (fun _ : Fin 1 => 0) ξ t ω ∂clockLaw 1 r hr‖^2 = B t) :
    let F (t : ℝ) (j : Fin (n+1)) := coordinateSecond j r hr ξ t
    (∀ i, ContinuousOn (fun v => F v i) (Ici 0)) ∧ ∀ t ≥ 0, ∀ i,
      HasDerivWithinAt (fun v => F v i) (r i*(successorMoment (F t) (B t) i - F t i)) (Ici t) t := by
  let F (v : ℝ) (i : Fin (n+1)) := coordinateSecond i r hr ξ v
  let g (i : Fin (n+1)) (v : ℝ) := successorMoment (F v) (B v) i
  let w (i : Fin (n+1)) (v : ℝ) := r i * Real.exp (r i*v)
  have contw (i) : Continuous (w i) := by dsimp [w]; fun_prop
  have int (i) (x y : ℝ) : IntervalIntegrable (fun v => w i v * g i v) volume x y := by
    apply IntervalIntegrable.continuousOn_mul _ (contw i).continuousOn
    induction i using Fin.lastCases with
    | last =>
      simp only [g,successorMoment,Fin.lastCases_last]
      exact ((coordinateSecond_intervalIntegrable 0 r hr ξ x y).const_mul 2).add
        ((contB.intervalIntegrable x y).const_mul 2)
    | cast j => simpa only [g,successorMoment,Fin.lastCases_castSucc] using coordinateSecond_intervalIntegrable j.succ r hr ξ x y
  let P (i : Fin (n+1)) (t : ℝ) := ‖ξ i‖^2 + ∫ v in 0..t, w i v * g i v
  let G (i : Fin (n+1)) (t : ℝ) := Real.exp (-(r i*t)) * P i t
  have eq (i) (t : ℝ) (ht : 0 ≤ t) : F t i = G i t := by
    have e : F t i = Real.exp (-(r i*t))*‖ξ i‖^2 + ∫ u in Iic t, g i (t-u) ∂ProbabilityTheory.expMeasure (r i) := by
      induction i using Fin.lastCases with
      | cast j => simpa only [g,F,successorMoment,Fin.lastCases_castSucc] using second_after_advance j r hr ξ ht
      | last =>
        apply (second_after_division r hr ξ ht).trans
        congr 1
        apply setIntegral_congr_fun measurableSet_Iic
        intro u hu
        simp only [g,successorMoment,Fin.lastCases_last]
        rw [mean (t-u) (sub_nonneg.mpr hu)]
    rw [e,exponential_continuation (hr i) ht]
    exact (mul_add ..).symm
  have pc (i) : Continuous (P i) := continuous_const.add (intervalIntegral.continuous_primitive (int i) 0)
  have gc (i) : Continuous (G i) := (by dsimp [G]; fun_prop (disch := assumption))
  have fc (i) : ContinuousOn (fun v => F v i) (Ici 0) := (gc i).continuousOn.congr (fun t ht => eq i t ht)
  let extg (i : Fin (n+1)) (t : ℝ) := successorMoment (fun j => G j t) (B t) i
  have extc (i) : Continuous (extg i) := by
    induction i using Fin.lastCases with
    | last =>
      simp only [extg,successorMoment,Fin.lastCases_last]
      exact (continuous_const.mul (gc 0)).add (continuous_const.mul contB)
    | cast j => simpa only [extg,successorMoment,Fin.lastCases_castSucc] using gc j.succ
  have agree (i) (t : ℝ) (ht : 0 ≤ t) : g i t = extg i t :=
    congrArg (fun v => successorMoment v (B t) i) (funext fun j => eq j t ht)
  refine ⟨fc,?_⟩
  intro t ht i
  have c := (contw i).mul (extc i)
  have dp := (intervalIntegral.integral_hasDerivAt_right (a := 0) (c.intervalIntegrable 0 t)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).const_add (‖ξ i‖^2)
  have pd : HasDerivWithinAt (P i) (w i t * g i t) (Ici t) t := by
    rw [agree i t ht]
    apply dp.hasDerivWithinAt.congr_of_mem _ (le_refl t)
    intro x hx
    apply congrArg (_ + ·)
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (ht.trans hx)]
    exact fun v hv => congrArg (_ * ·) (agree i v hv.1)
  have ed := (((hasDerivAt_id t).const_mul (r i)).neg.exp).hasDerivWithinAt (s := Ici t)
  apply (ed.mul pd).congr_of_mem (fun x hx => eq i x (ht.trans hx)) (le_refl t) |>.congr_deriv
  change _ = r i * (g i t - F t i)
  rw [eq i t ht]
  dsimp [G,w]
  have cancel := Real.exp_neg (r i*t)
  rw [cancel]
  field_simp
  ring

/-- For an eigenvector, the daughter mean is the eigenvalue exponential
times the newborn weight. -/
theorem coordinateSecond_ode {n : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    (ξ : Fin (n+1) → ℂ) (ρ : ℂ) (eig : generator (fun i => (r i : ℂ)) *ᵥ ξ = ρ • ξ) :
    let F (t : ℝ) (j : Fin (n+1)) := coordinateSecond j r hr ξ t
    let B (t : ℝ) := Real.exp (2*ρ.re*t)*‖ξ 0‖^2
    (∀ i, ContinuousOn (fun v => F v i) (Ici 0)) ∧ ∀ t ≥ 0, ∀ i,
      HasDerivWithinAt (fun v => F v i) (r i*(successorMoment (F t) (B t) i - F t i)) (Ici t) t := by
  apply coordinateSecond_ode_of_mean r hr ξ _ (by fun_prop)
  intro t ht
  rw [coordinate_mean_exact 0 r hr ξ ρ eig ht,norm_mul,mul_pow,Complex.norm_exp,← Real.exp_nat_mul]
  simp [Complex.mul_re]
  ring_nf
  simp

end StageGrowth
