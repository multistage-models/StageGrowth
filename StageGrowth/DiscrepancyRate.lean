import StageGrowth.ModalBounds
import StageGrowth.ModalExpansion
import StageGrowth.ExpectedTotal
import StageGrowth.CovarianceIdentity

open MeasureTheory Matrix Asymptotics Filter Topology
open scoped Matrix

namespace StageGrowth.Paper

/-- Turn each complex modal coefficient into its real contribution to the
Euclidean vector of stage-count errors. -/
private noncomputable def realMode {m : ℕ} (v : Fin m → ℂ) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (fun j => (z*v j).re)
      map_add' := by intro x y; ext j; simp [add_mul]
      map_smul' := by intro r x; ext j; simp; ring }

/-- Normalize the centered counts by the expected total. The exponential in
the prefactor cancels the inverse exponential in each modal coordinate. -/
private theorem normalize_modal_expansion {n m : ℕ} (S : Fin (n+1) → ℕ)
    (u : Fin (n+1) → ℝ) (denominator exponent : ℝ)
    (coordinate : Fin m → ℂ) (B : Matrix (Fin m) (Fin (n+1)) ℂ)
    (expand : ∀ j, (S j : ℂ) - (total S : ℂ) * (u j : ℂ) = ∑ k, coordinate k * B k j) :
    WithLp.toLp 2 (fun j => ((S j : ℝ) - total S * u j) / denominator) =
      (Real.exp exponent / denominator) •
        ∑ k, realMode (B k) ((Real.exp (-exponent) : ℂ) * coordinate k) := by
  ext j
  have centeredCounts := congrArg Complex.re (expand j)
  simp only [Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.natCast_re,
    Complex.re_sum] at centeredCounts
  let term (k : Fin m) := realMode (B k) ((Real.exp (-exponent) : ℂ) * coordinate k)
  have component (k) : term k j = Real.exp (-exponent) * (coordinate k * B k j).re := by
    change (((Real.exp (-exponent) : ℂ) * coordinate k) * B k j).re = _
    rw [mul_assoc, Complex.re_ofReal_mul]
  have sumComponent := map_sum (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin (n+1) => ℝ) j)
    term Finset.univ
  change (∑ k, term k) j = ∑ k, term k j at sumComponent
  change ((S j : ℝ) - total S * u j) / denominator =
    (Real.exp exponent / denominator) * (∑ k, term k) j
  simp only [sumComponent, component, ← Finset.mul_sum, centeredCounts, Real.exp_neg, div_eq_mul_inv]
  field_simp

/-- Theorem 9. Bound the normalization, expand the centered counts, then
apply Lemmas 7 and 8 to the first and second moments of the modal coordinates. -/
theorem discrepancy_rate : DiscrepancyStatement := by
  intro n r hr u perron
  let start := fun _ : Fin 1 => (0 : Fin (n+2))
  let rates := fun _ : Fin (n+2) => r
  let μ := clockLaw 1 rates (fun _ => hr)
  let ρ₁ := growthRate (n+2) r
  let ρ (k : Fin (n+2)) := (r : ℂ) * (stageRoot (n+2) k - 1)
  let δ := ρ₁ - (ρ 1).re
  let meanRate (t : ℝ) := Real.exp (-δ*t)
  let meanSquareRate (t : ℝ) := Real.exp (-2*δ*t) + Real.exp (-ρ₁*t)

  -- The expected total is within a constant factor of the Perron exponential.
  let N := expectedTotal rates (fun _ => hr)
  let c (t : ℝ) := Real.exp (ρ₁*t) / N t
  have normalizationBound (t) (ht : 0 ≤ t) : ‖c t‖ ≤ 2 := by
    have comparison := (expected_total_comparison (n+1) hr ht).2
    change Real.exp (ρ₁*t) ≤ 2 * N t at comparison
    have totalPos : 0 < N t := by linarith [Real.exp_pos (ρ₁*t)]
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le totalPos.le)]
    exact (div_le_iff₀ totalPos).mpr comparison

  -- Centering removes the dominant mode. k.succ ranges over the remaining modes.
  let ξ (k : Fin (n+1)) (j : Fin (n+2)) := stageRoot (n+2) k.succ ^ j.val
  let Z (k : Fin (n+1)) := scaledCoordinate (ξ k) ρ₁
  obtain ⟨B, centeredCounts⟩ := centered_modal_expansion r hr u perron
  let contribution (k : Fin (n+1)) := realMode (B k)
  have expansion (t) (_ht : 0 ≤ t) (ω) :
      discrepancy r hr u t ω = c t • ∑ k, contribution k (Z k t ω) := by
    let S := stageCount start t ω
    let coordinate (k : Fin (n+1)) := ∑ i, ξ k i * (S i : ℂ)
    have centered j : (S j : ℂ) - (total S : ℂ) * (u j : ℂ) = ∑ k, coordinate k * B k j := by
      simpa only [total, Complex.ofReal_sum, Complex.ofReal_natCast, coordinate, ξ,
        mul_comm (stageRoot _ _ ^ _) _] using centeredCounts (fun i => (S i : ℂ)) j
    have scaled (k) : Z k t ω = (Real.exp (-(ρ₁*t)) : ℂ) * coordinate k := by
      simp [Z, scaledCoordinate, coordinate, S, start, Complex.ofReal_exp, neg_mul]
    simp_rw [scaled]
    exact normalize_modal_expansion S u (N t) (ρ₁*t) coordinate B centered

  have mode (k : Fin (n+1)) : NondominantMode r k.succ (ξ k) := by
    refine ⟨k.succ_ne_zero, ?_, (geometric_eigenvectors (r : ℂ) k.succ).1⟩
    intro zeroVector
    have firstEntry := congrFun zeroVector 0
    simp [ξ] at firstEntry
  have squareIntegrable (k t) : MemLp (Z k t) 2 μ :=
    (coordinate_memLp_two start rates (fun _ => hr) (ξ k) t).const_mul _
  have realPartBound (k : Fin (n+1)) : (ρ k.succ).re ≤ (ρ 1).re :=
    nondominant_real_part_order r hr k.succ k.succ_ne_zero

  -- Part (i). Lemma 7 bounds each mean, and the second mode sets the slowest decay.
  have meanBound (k) : (fun t => ∫ ω, Z k t ω ∂μ) =O[atTop] meanRate := by
    apply (first_moment n r hr k.succ (ξ k) (mode k)).2.trans
    apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    dsimp [meanRate, δ]
    simp only [abs_of_pos (Real.exp_pos _), one_mul, Real.exp_le_exp]
    have order := realPartBound k
    exact mul_le_mul_of_nonneg_right (by dsimp [ρ₁, ρ] at order ⊢; linarith) ht

  -- Part (ii). Lemma 8 contributes both exponential terms of the mean-square bound.
  have secondMomentBound (k) : (fun t => ∫ ω, ‖Z k t ω‖^2 ∂μ) =O[atTop] meanSquareRate := by
    apply (second_moment n r hr k.succ (ξ k) (mode k)).2.trans
    apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    dsimp [meanSquareRate, δ]
    simp only [abs_of_pos (add_pos (Real.exp_pos _) (Real.exp_pos _)), one_mul]
    apply add_le_add_left
    apply Real.exp_le_exp.mpr
    have order := realPartBound k
    exact mul_le_mul_of_nonneg_right (by dsimp [ρ₁, ρ] at order ⊢; linarith) ht

  -- Sum the mean contributions and use Cauchy–Schwarz for the squared norm.
  exact modal_error_bounds μ _ Z contribution c meanRate meanSquareRate
    expansion normalizationBound squareIntegrable meanBound secondMomentBound

end StageGrowth.Paper
