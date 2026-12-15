import StageGrowth.Model
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

open Matrix Module
open scoped Matrix

namespace StageGrowth

/-- Two eigenvectors of the stage generator for the same eigenvalue are
proportional if one has nonzero first entry. The cycle recurrence determines
each successive coordinate from its predecessor. -/
private theorem eigenspace_line {n : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    {d : ℂ} {ξ v : Fin (n+1) → ℂ} (nz : ξ 0 ≠ 0)
    (right : generator (fun i => (r i : ℂ)) *ᵥ ξ = d • ξ)
    (eig : generator (fun i => (r i : ℂ)) *ᵥ v = d • v) :
    ∃ c : ℂ, c • ξ = v := by
  let c := v 0 / ξ 0
  use c
  ext i
  induction i using Fin.induction with
  | zero => simp [c,div_mul_cancel₀ _ nz]
  | succ k ih =>
    have step (x : Fin (n+1) → ℂ) (hx : generator (fun i => (r i : ℂ)) *ᵥ x = d • x) :
        (r k.castSucc : ℂ)*x k.succ = (d+r k.castSucc)*x k.castSucc := by
      have h := congrFun hx k.castSucc
      rw [generator_action] at h
      simp only [offspring,offspringMatrix,Fin.lastCases_castSucc,mulVec,single_dotProduct,one_mul,
        Pi.smul_apply,smul_eq_mul] at h
      linear_combination h
    change c*ξ k.castSucc = v k.castSucc at ih
    change c*ξ k.succ = v k.succ
    apply mul_left_cancel₀ (by exact_mod_cast (hr k.castSucc).ne' : (r k.castSucc : ℂ) ≠ 0)
    rw [mul_left_comm,step ξ right,step v eig,← ih]
    ring

/-- Algebraic simplicity for the stage cycle: its eigenspace is a line,
and a generalized eigenvector of rank two would map to a vector on this
line orthogonal to the left eigenvector. The positive pairing excludes it. -/
theorem stage_perron_simple {n : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    {d : ℂ} {u ξ : Fin (n+1) → ℂ} (nz : ξ 0 ≠ 0) (pair : u ⬝ᵥ ξ ≠ 0)
    (left : u ᵥ* generator (fun i => (r i : ℂ)) = d • u)
    (right : generator (fun i => (r i : ℂ)) *ᵥ ξ = d • ξ) :
    (generator (fun i => (r i : ℂ))).charpoly.rootMultiplicity d = 1 := by
  let A := generator (fun i => (r i : ℂ))
  let F : Module.End ℂ (Fin (n+1) → ℂ) := A.mulVecLin
  let H : Module.End ℂ (Fin (n+1) → ℂ) := F - d • 1
  have act (x) : H x = A *ᵥ x - d • x := rfl
  have orth (x) : u ⬝ᵥ H x = 0 := by
    rw [act,dotProduct_sub,dotProduct_mulVec,left,dotProduct_smul,smul_dotProduct,sub_self]
  have line {x} (hx : H x = 0) : ∃ c : ℂ, c • ξ = x :=
    eigenspace_line r hr nz right (sub_eq_zero.mp hx)
  have collapse (k : ℕ) (x) (hx : (H^k) x = 0) : H x = 0 := by
    induction k generalizing x with
    | zero => simpa using congrArg H hx
    | succ k ih =>
      rw [pow_succ,Module.End.mul_apply] at hx
      obtain ⟨c,hc⟩ := line (ih (H x) hx)
      have h := orth x
      rw [← hc,dotProduct_smul,smul_eq_mul] at h
      have zero := (mul_eq_zero.mp h).resolve_right pair
      simpa [zero] using hc.symm
  have eq : F.maxGenEigenspace d = Submodule.span ℂ {ξ} := by
    apply le_antisymm
    · intro v hv
      obtain ⟨k,hk⟩ := (F.mem_maxGenEigenspace d v).mp hv
      exact Submodule.mem_span_singleton.mpr (line (collapse k v hk))
    · apply (Submodule.span_singleton_le_iff_mem ..).mpr
      exact Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr right)
  have hn : ξ ≠ 0 := fun h => nz (congrFun h 0)
  rw [← Matrix.charpoly_mulVecLin,← LinearMap.finrank_maxGenEigenspace_eq]
  change finrank ℂ (F.maxGenEigenspace d) = 1
  rw [eq,finrank_span_singleton hn]

end StageGrowth
