import StageGrowth.PositiveSemigroup
import StageGrowth.DominantMean

open Matrix MeasureTheory
open scoped Matrix Matrix.Norms.Operator

namespace StageGrowth

noncomputable def realMean {n : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i) (t : ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j =>
  ∫ ω, (stageCount (fun _ : Fin 1 => i) t ω j : ℝ) ∂clockLaw 1 r hr

theorem realMean_complex {n : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i) (t : ℝ) :
    (realMean r hr t).map Complex.ofReal = expectedMatrix r hr t := by
  ext i j : 2
  simp only [Matrix.map_apply,realMean,expectedMatrix,integral_complex_ofReal]

/-- Every mean coordinate orthogonal to the left Perron vector grows at
a strictly smaller exponential rate. The positivity at time one covers
unequal stage rates and does not require the generator to be diagonalizable. -/
theorem stochastic_centered_mean_decay {n : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    (w u : Fin (n+1) → ℝ) (hw : ∀ i, 0 < w i) (hu : ∀ i, 0 < u i) (pair : u ⬝ᵥ w = 1) (d : ℝ)
    (rwgt : generator (fun i => (r i : ℂ)) *ᵥ (fun i => (w i : ℂ)) = (d:ℂ) • (fun i => (w i : ℂ)))
    (lwgt : (fun i => (u i : ℂ)) ᵥ* generator (fun i => (r i : ℂ)) = (d:ℂ) • (fun i => (u i : ℂ)))
    (v : Fin (n+1) → ℝ) (center : u ⬝ᵥ v = 0)
    (positiveMean : ∀ i j, 0 < (expectedMatrix r hr 1 i j).re :=
      expectedMatrix_entry_pos r hr zero_lt_one) :
    ∃ ε > 0, ∃ K > 0, ∀ t ≥ 0, ∀ i, |(realMean r hr t *ᵥ v) i| ≤ K*w i*Real.exp ((d-ε)*t) := by
  let A := generator (fun i => (r i : ℂ))
  apply centered_mean_decay (realMean r hr) w u hw hu pair d _ _ _ _ _ v center
  · intro t _ i j
    exact integral_nonneg (fun _ => Nat.cast_nonneg _)
  · intro i j
    simpa only [← realMean_complex,Matrix.map_apply,Complex.ofReal_re] using
      positiveMean i j
  · intro t ht
    funext j
    have e := congrFun ((expected_eigenvectors r hr ht (d:ℂ) _).1 rwgt) j
    simpa only [← realMean_complex,mulVec,dotProduct,Matrix.map_apply,Pi.smul_apply,smul_eq_mul,
      ← Complex.ofReal_mul,← Complex.ofReal_sum,← Complex.ofReal_exp,Complex.ofReal_inj,mul_comm t d] using e
  · intro t ht
    funext j
    have e := congrFun ((expected_eigenvectors r hr ht (d:ℂ) _).2 lwgt) j
    simpa only [← realMean_complex,vecMul,dotProduct,Matrix.map_apply,Pi.smul_apply,smul_eq_mul,
      ← Complex.ofReal_mul,← Complex.ofReal_sum,← Complex.ofReal_exp,Complex.ofReal_inj,mul_comm t d] using e
  · intro t ht
    have add : meanMatrix A (1+t) = meanMatrix A 1 * meanMatrix A t := by
      simp only [meanMatrix,Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul]
      exact Matrix.exp_add_of_commute _ _ ((Commute.refl A).smul_right _)
    rw [← stochastic_mean_semigroup r hr _ (by positivity),← stochastic_mean_semigroup r hr 1 zero_le_one,
      ← stochastic_mean_semigroup r hr t ht,← realMean_complex,← realMean_complex,← realMean_complex] at add
    ext i j
    have e := congrFun (congrFun add i) j
    simpa only [Matrix.map_apply,Matrix.mul_apply,← Complex.ofReal_mul,← Complex.ofReal_sum,
      Complex.ofReal_inj] using e

/-- Choose the positive right eigenvector on the scale uᵀw = 1 for the
left eigenvector and rate in the statement of Theorem 4. -/
theorem normalized_right_perron {n : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    (u : Fin (n+1) → ℝ) (d : ℝ) (perron : Paper.PerronLeft r d u) :
    ∃ w : Fin (n+1) → ℝ, (∀ i, 0 < w i) ∧ u ⬝ᵥ w = 1 ∧
      generator (fun i => (r i : ℂ)) *ᵥ (fun i => (w i : ℂ)) = (d:ℂ) • (fun i => (w i : ℂ)) := by
  obtain ⟨e,_,v,pos,_,_,eig,_,_,_⟩ := Paper.dominant_mean r hr
  let b := u ⬝ᵥ v
  have bp : 0 < b := Finset.sum_pos (fun i _ => mul_pos (perron.entry_pos i) (pos i).2) Finset.univ_nonempty
  have pair : (fun i => (u i : ℂ)) ⬝ᵥ (fun i => (v i : ℂ)) = (b:ℂ) := by
    simp only [b,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul]
  have eq := dotProduct_mulVec (fun i => (u i : ℂ)) (generator (fun i => (r i : ℂ))) (fun i => (v i : ℂ))
  rw [eig,perron.left_eigenvector,dotProduct_smul,smul_dotProduct,pair,smul_eq_mul,smul_eq_mul] at eq
  have de : e = d := by exact_mod_cast mul_right_cancel₀ (by exact_mod_cast bp.ne') eq
  subst e
  refine ⟨fun i => b⁻¹*v i,fun i => mul_pos (inv_pos.mpr bp) (pos i).2,?_,?_⟩
  · change u ⬝ᵥ (b⁻¹ • v) = 1
    rw [dotProduct_smul]
    exact inv_mul_cancel₀ bp.ne'
  · simp only [Complex.ofReal_mul,Complex.ofReal_inv]
    change _ *ᵥ ((b:ℂ)⁻¹ • (fun i => (v i : ℂ))) = (d:ℂ) • ((b:ℂ)⁻¹ • (fun i => (v i : ℂ)))
    rw [mulVec_smul,eig,smul_comm]

end StageGrowth
