import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

open Matrix
open scoped Matrix

namespace StageGrowth

/-- With n+1 stages, a nonfinal particle moves to the next stage. A final
particle produces two particles in stage zero. The definition includes n=0. -/
def offspringMatrix (R : Type*) [Semiring R] (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  fun i => Fin.lastCases (Pi.single 0 2) (fun j => Pi.single j.succ 1) i

abbrev offspring := offspringMatrix ℂ

/-- Row i is the mean net offspring vector times its lifetime rate. -/
noncomputable def generator {n : ℕ} (rate : Fin (n+1) → ℂ) :=
  Matrix.diagonal rate * (offspring n - 1)

private theorem next (v : Fin (n+1) → ℂ) (i : Fin n) :
    (offspring n *ᵥ v) i.castSucc = v i.succ := by
  simp [mulVec, offspring, offspringMatrix, single_dotProduct]

private theorem divide (v : Fin (n+1) → ℂ) :
    (offspring n *ᵥ v) (Fin.last n) = 2 * v 0 := by
  simp [mulVec, offspring, offspringMatrix, single_dotProduct]

theorem generator_action {n : ℕ} (rate v : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    (generator rate *ᵥ v) i = rate i * ((offspring n *ᵥ v) i - v i) := by
  simp [generator, ← mulVec_mulVec, sub_mulVec, mulVec_diagonal]

/-- Every right eigenvector of the offspring matrix is determined by its first entry. -/
theorem right_coordinates {n : ℕ} {a : ℂ} {v : Fin (n+1) → ℂ}
    (h : offspring n *ᵥ v = a • v) (i : Fin (n+1)) : v i = a^i.val * v 0 := by
  induction i using Fin.induction with
  | zero => simp
  | succ j ih =>
    have step := congrFun h j.castSucc
    rw [next] at step
    simp only [Pi.smul_apply, smul_eq_mul] at step
    rw [step, ih]
    simp [pow_succ', mul_assoc]

theorem right_geometric {n : ℕ} {a : ℂ} (ha : a^(n+1) = 2) :
    offspring n *ᵥ (fun i => a^i.val) = a • (fun i => a^i.val) := by
  funext i
  induction i using Fin.lastCases with
  | last => simpa [divide, ← pow_succ'] using ha.symm
  | cast j => simp [next, pow_succ']

/-- The row sums of A are zero except at the dividing stage. -/
theorem generator_row_sums {n : ℕ} (rate : Fin (n+1) → ℂ) :
    generator rate *ᵥ (fun _ => 1) = Pi.single (Fin.last n) (rate (Fin.last n)) := by
  funext i
  induction i using Fin.lastCases with
  | last => norm_num [generator_action, divide]
  | cast j => simp [generator_action, next, Fin.castSucc_ne_last]

end StageGrowth
