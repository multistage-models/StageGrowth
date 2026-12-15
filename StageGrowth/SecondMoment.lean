import StageGrowth.FirstMoment
import StageGrowth.IntegralEstimate
import StageGrowth.SquareIntegrable
import StageGrowth.JumpVariance

open MeasureTheory Asymptotics Filter Topology

namespace StageGrowth.Paper

/-- Equation for the unscaled moment used in Lemma 8 (Athreya, Eq. 44).
The coefficients are real and independent of the observation time. -/
def SecondMomentIdentity {n : ℕ} (r : ℝ) (hr : 0 < r) (ρ : ℂ) (ξ : Fin (n+2) → ℂ)
    (c : Fin (n+2) → ℝ) : Prop :=
  let rates := fun _ : Fin (n+2) => r
  let μ := clockLaw 1 rates (fun _ => hr)
  let M := expectedMatrix rates (fun _ => hr)
  ∀ t ≥ 0, (∫ ω, ‖∑ j, ξ j * (stageCount (fun _ : Fin 1 => 0) t ω j : ℂ)‖^2 ∂μ) =
    Real.exp (2*ρ.re*t)*‖ξ 0‖^2 + ∑ j, c j * ∫ v in 0..t, Real.exp (2*ρ.re*(t-v)) * (M v 0 j).re

/-- All of Lemma 8 after the cited identity: apply the verified Lemma 11
to every integral, normalize, and use both strict negative exponents. -/
theorem second_moment_of_identity {n : ℕ} (r : ℝ) (hr : 0 < r) (k : Fin (n+2)) (ξ : Fin (n+2) → ℂ)
    (mode : NondominantMode r k ξ) (c : Fin (n+2) → ℝ)
    (identity : SecondMomentIdentity r hr ((r:ℂ)*(stageRoot (n+2) k-1)) ξ c) :
    SecondMoment r hr ((r:ℂ)*(stageRoot (n+2) k-1)) ξ := by
  let rates := fun _ : Fin (n+2) => r
  let μ := clockLaw 1 rates (fun _ => hr)
  let ρ := (r:ℂ)*(stageRoot (n+2) k-1)
  let d := growthRate (n+2) r
  let X (t : ℝ) (ω : Clocks (n+2) 1) := ∑ i, ξ i * (stageCount (fun _ : Fin 1 => 0) t ω i : ℂ)
  let raw (t : ℝ) := ∫ ω, ‖X t ω‖^2 ∂μ
  let J (j : Fin (n+2)) (t : ℝ) := ∫ v in 0..t,
    Real.exp (2*ρ.re*(t-v)) * (expectedMatrix rates (fun _ => hr) v 0 j).re
  have bound := second_moment_of_integral_bounds raw J c (‖ξ 0‖^2) ρ.re d
    (geometric_perron_left (n+1) hr).rate_pos (nondominant_real_part_lt hr mode) identity
    (fun j => second_moment_integral r hr k j mode.1)
  have eq (t : ℝ) : (∫ ω, ‖scaledCoordinate ξ d t ω‖^2 ∂μ) = raw t / Real.exp (2*d*t) := by
    change (∫ ω, ‖Complex.exp (-(d:ℂ)*t) * X t ω‖^2 ∂μ) = _
    simp_rw [norm_mul,mul_pow,integral_const_mul,Complex.norm_exp]
    have e : (Real.exp ((-(d:ℂ)*t).re))^2 = (Real.exp (2*d*t))⁻¹ := by
      rw [← Real.exp_neg,← Real.exp_nat_mul]
      congr 1
      simp
      ring
    rw [e,div_eq_inv_mul]
  let normed := fun t => ∫ ω, ‖scaledCoordinate ξ d t ω‖^2 ∂μ
  have curves : normed = fun t => raw t / Real.exp (2*d*t) := funext eq
  change Tendsto normed atTop (𝓝 0) ∧ normed =O[atTop] _
  rw [curves]
  exact ⟨bound.2,bound.1⟩

end StageGrowth.Paper
