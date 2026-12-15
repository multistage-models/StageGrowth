import StageGrowth.Generator
import Mathlib.Analysis.Complex.Basic

open Matrix
open scoped Matrix ComplexConjugate

namespace StageGrowth

/-- The squared jump in the eigenvector coordinate at replacement of one
type-j particle, multiplied by its rate. -/
noncomputable def jumpVariance {n : ℕ} (r : Fin (n+1) → ℝ) (ξ : Fin (n+1) → ℂ) (j : Fin (n+1)) : ℝ :=
  r j * ‖(offspring n *ᵥ ξ) j - ξ j‖^2

/-- The forcing coefficient in the second-moment equation. The extra term
at division is the cross term of the two daughters. Subtracting twice the
real eigenvalue part leaves the squared jump times the transition rate. -/
theorem jumpVariance_identity {n : ℕ} (r : Fin (n+1) → ℝ) (ξ : Fin (n+1) → ℂ) (ρ : ℂ)
    (eig : generator (fun i => (r i : ℂ)) *ᵥ ξ = ρ • ξ) (j : Fin (n+1)) :
    let q := fun i => (‖ξ i‖^2 : ℝ)
    ((generator (fun i => (r i : ℂ)) *ᵥ (fun i => (q i : ℂ))) j).re +
      (if j = Fin.last n then 2 * r j * q 0 else 0) - 2*ρ.re*q j = jumpVariance r ξ j := by
  let y := (offspring n *ᵥ ξ) j
  let q := fun i => (‖ξ i‖^2 : ℝ)
  have he := congrFun eig j
  rw [generator_action] at he
  change (r j : ℂ) * (y - ξ j) = ρ * ξ j at he
  have mixed : r j * ((y * conj (ξ j)).re - q j) = ρ.re * q j := by
    have e := congrArg (fun z : ℂ => (z * conj (ξ j)).re) he
    simp only [mul_assoc,sub_mul,Complex.mul_conj,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.sub_re,Complex.normSq_eq_norm_sq,zero_mul,mul_zero,sub_zero] at e
    exact e
  have children : ((offspring n *ᵥ (fun i => (q i : ℂ))) j).re +
      (if j = Fin.last n then 2*q 0 else 0) = ‖y‖^2 := by
    dsimp [y]
    induction j using Fin.lastCases with
    | last =>
      simp [mulVec,offspring,offspringMatrix,single_dotProduct]
      dsimp [q]
      ring
    | cast k =>
      simp [mulVec,offspring,offspringMatrix,single_dotProduct]
      rfl
  dsimp only
  rw [generator_action]
  change ((r j : ℂ) * ((offspring n *ᵥ (fun i => (q i : ℂ))) j - (q j : ℂ))).re +
    (if j = Fin.last n then 2*r j*q 0 else 0) - 2*ρ.re*q j = r j * ‖y-ξ j‖^2
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re]
  change _ = r j * (‖y‖^2 + q j - 2 * (y * conj (ξ j)).re)
  split_ifs at children ⊢ <;> nlinarith [congrArg (r j * ·) children]

end StageGrowth
