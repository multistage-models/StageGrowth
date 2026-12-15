import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

open scoped Matrix Matrix.Norms.Operator
open Matrix NormedSpace

namespace StageGrowth

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The paper's mean semigroup, acting on column observables. -/
noncomputable def meanMatrix (A : Matrix ι ι ℂ) (t : ℝ) :=
  NormedSpace.exp ((t : ℂ) • A)

private theorem exp_mulVec_of_eigen {A : Matrix ι ι ℂ} {v : ι → ℂ} {z : ℂ}
    (h : A *ᵥ v = z • v) : exp A *ᵥ v = Complex.exp z • v := by
  have hp (k : ℕ) : (A ^ k) *ᵥ v = z ^ k • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']
  let E : Matrix ι ι ℂ →+ (ι → ℂ) :=
    { toFun := fun B => B *ᵥ v
      map_zero' := zero_mulVec v
      map_add' := fun B C => add_mulVec B C v }
  have hc : Continuous E := continuous_id.matrix_mulVec continuous_const
  have hm := (exp_series_hasSum_exp' (𝕂 := ℂ) A).map E hc
  change HasSum (fun k : ℕ => (((k.factorial : ℂ)⁻¹ • A ^ k) *ᵥ v)) _ at hm
  simp_rw [smul_mulVec, hp, smul_smul] at hm
  have hs := (exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const v
  rw [Complex.exp_eq_exp_ℂ]
  exact hm.unique hs

/-- Lemma 1. The identities also hold at time zero. -/
theorem mean_eigenvectors (A : Matrix ι ι ℂ) (t : ℝ) (ρ : ℂ) (v : ι → ℂ) :
    (A *ᵥ v = ρ • v → meanMatrix A t *ᵥ v = Complex.exp (t * ρ) • v) ∧
    (v ᵥ* A = ρ • v → v ᵥ* meanMatrix A t = Complex.exp (t * ρ) • v) := by
  constructor
  · intro h
    apply exp_mulVec_of_eigen
    rw [smul_mulVec, h, smul_smul]
  · intro h
    rw [← mulVec_transpose, meanMatrix, ← exp_transpose]
    apply exp_mulVec_of_eigen
    rw [transpose_smul, smul_mulVec, mulVec_transpose, h, smul_smul]

/-- Lemma 2. A single invertible change of basis diagonalizes all mean matrices. -/
theorem mean_diagonalizable (A : Matrix ι ι ℂ) (P : (Matrix ι ι ℂ)ˣ)
    (d : ι → ℂ) (h : A = (P : Matrix ι ι ℂ) * diagonal d * (↑(P⁻¹) : Matrix ι ι ℂ)) (t : ℝ) :
    ∃ e : ι → ℂ, meanMatrix A t = (P : Matrix ι ι ℂ) * diagonal e * (↑(P⁻¹) : Matrix ι ι ℂ) := by
  subst A
  unfold meanMatrix
  rw [← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul, Matrix.exp_units_conj,
    Matrix.exp_diagonal]
  exact ⟨_, rfl⟩

end StageGrowth
