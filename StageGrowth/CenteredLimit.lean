import StageGrowth.CenteredPower
import StageGrowth.PerronLimit
import Mathlib.Analysis.PSeries

open Matrix MeasureTheory Filter Topology
open scoped ENNReal

namespace StageGrowth

private theorem summable_sqrt_decay {c : ℝ} (hc : 0 < c) :
    Summable fun k : ℕ => Real.exp (-c*Real.sqrt k) := by
  apply summable_of_isBigO_nat (Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ) < -1))
  have small := (isLittleO_exp_neg_mul_rpow_atTop hc (-4)).isBigO.comp_tendsto
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply small.congr' .rfl
  filter_upwards with k
  change Real.sqrt (k:ℝ) ^ (-4:ℝ) = (k:ℝ)^(-2:ℝ)
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

/-- Summable second moments on the grid imply almost-sure convergence
there. Tonelli gives finiteness of the sum of squared errors on one event. -/
private theorem ae_zero_of_summable_squares {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (hi : ∀ k, Integrable (fun ω => (X k ω)^2) μ)
    (hs : Summable fun k => ∫ ω, (X k ω)^2 ∂μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 0) := by
  let f (k : ℕ) (ω : Ω) := (X k ω)^2
  have me (k) : AEMeasurable (fun ω => ‖f k ω‖ₑ) μ := (hi k).1.enorm
  have eq (k) : ∫⁻ ω, ‖f k ω‖ₑ ∂μ = ENNReal.ofReal (∫ ω, f k ω ∂μ) := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hi k)]
    simp [f]
  have finite : (∫⁻ ω, ∑' k, ‖f k ω‖ₑ ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum me]
    simpa only [eq] using hs.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum me) finite] with ω h
  have summ : Summable (fun k => (‖f k ω‖₊:ℝ)) :=
    ENNReal.tsum_coe_ne_top_iff_summable_coe.mp h.ne
  have sq : Tendsto (fun k => (X k ω)^2) atTop (𝓝 0) := by simpa [f] using summ.tendsto_atTop_zero
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using sq.sqrt

/-- The exponentially normalized count in any centered direction vanishes
almost surely along the grid √k. -/
theorem centered_grid_limit {n : ℕ} (a : Fin (n+1)) (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    (w u : Fin (n+1) → ℝ) (hw : ∀ i, 0 < w i) (hu : ∀ i, 0 < u i) (pair : u ⬝ᵥ w = 1)
    (d : ℝ) (hd : 0 < d)
    (right : generator (fun i => (r i : ℂ)) *ᵥ (fun i => (w i : ℂ)) = (d:ℂ) • (fun i => (w i : ℂ)))
    (left : (fun i => (u i : ℂ)) ᵥ* generator (fun i => (r i : ℂ)) = (d:ℂ) • (fun i => (u i : ℂ)))
    (v : Fin (n+1) → ℝ) (center : u ⬝ᵥ v = 0)
    (positiveMean : ∀ i j, 0 < (expectedMatrix r hr 1 i j).re :=
      expectedMatrix_entry_pos r hr zero_lt_one) :
    ∀ᵐ ω ∂clockLaw 1 r hr, Tendsto (fun k : ℕ => normalizedWeightedCount a v d (Real.sqrt k) ω) atTop (𝓝 0) := by
  obtain ⟨b,bd,C,cp,estimate⟩ := centered_second_bound a r hr w u hw hu pair d hd right left v center positiveMean
  let μ := clockLaw 1 r hr
  let t (k : ℕ) := Real.sqrt k
  let X (k : ℕ) := normalizedWeightedCount a v d (t k)
  let ξ (i : Fin (n+1)) := (v i : ℂ)
  let Z (k : ℕ) := countCoordinate (fun _ : Fin 1 => a) ξ (t k)
  have sq (k) : (fun ω => (X k ω)^2) = fun ω => Real.exp (-2*d*t k)*‖Z k ω‖^2 := by
    funext ω
    have e : Z k ω = ((∑ i, v i*(stageCount (fun _ : Fin 1 => a) (t k) ω i : ℝ) : ℝ):ℂ) := by
      simp only [Z,ξ,countCoordinate,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast]
    rw [e]
    simp only [X,normalizedWeightedCount,mul_pow,← Real.exp_nat_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    congr 2
    push_cast
    ring
  apply ae_zero_of_summable_squares μ X
  · intro k
    rw [sq]
    have lp := coordinate_memLp_two (fun _ : Fin 1 => a) r hr ξ (t k)
    exact ((memLp_two_iff_integrable_sq_norm lp.1).mp lp).const_mul _
  · apply Summable.of_nonneg_of_le (fun k => integral_nonneg (fun _ => sq_nonneg _)) _
      ((summable_sqrt_decay (sub_pos.mpr bd)).mul_left C)
    intro k
    rw [sq,integral_const_mul]
    change Real.exp (-2*d*t k)*coordinateSecond a r hr ξ (t k) ≤ _
    apply (mul_le_mul_of_nonneg_left (estimate (t k) (Real.sqrt_nonneg _)) (Real.exp_pos _).le).trans_eq
    rw [mul_left_comm,← Real.exp_add]
    dsimp [t]
    congr 2
    ring

end StageGrowth
