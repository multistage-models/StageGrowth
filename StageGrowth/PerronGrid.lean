import StageGrowth.PerronMoment
import StageGrowth.EigenMartingale
import Mathlib.Probability.Martingale.Convergence

open MeasureTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace StageGrowth

/-- A second-moment bound controls the L¹ tail above C by the second
moment divided by C. This gives uniform integrability on every time grid. -/
private theorem uniformIntegrable_of_second_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : ℕ → Ω → ℝ)
    (hi : ∀ k, Integrable (X k) μ) (hs : ∀ k, Integrable (fun ω => (X k ω)^2) μ)
    (B : ℝ) (hb : ∀ k, (∫ ω, (X k ω)^2 ∂μ) ≤ B) :
    UniformIntegrable X 1 μ := by
  apply uniformIntegrable_of le_rfl ENNReal.one_ne_top (fun k => (hi k).1)
  intro ε hε
  let C := (max B 0 + 1)/ε
  have hc : 0 < C := div_pos (by linarith [le_max_right B 0]) hε
  refine ⟨⟨C,hc.le⟩,fun k => ?_⟩
  let E := {ω | (⟨C,hc.le⟩ : ℝ≥0) ≤ ‖X k ω‖₊}
  have em : NullMeasurableSet E μ :=
    nullMeasurableSet_le aemeasurable_const (hi k).1.aemeasurable.nnnorm
  have ind := (hi k).indicator₀ em
  change eLpNorm (E.indicator (X k)) 1 μ ≤ _
  rw [eLpNorm_one_eq_lintegral_enorm,← ofReal_integral_norm_eq_lintegral_enorm ind]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∫ ω, (X k ω)^2/C ∂μ := by
      apply integral_mono ind.norm ((hs k).div_const C)
      intro ω
      change ‖E.indicator (X k) ω‖ ≤ (X k ω)^2/C
      by_cases he : ω ∈ E
      · rw [Set.indicator_of_mem he,le_div_iff₀ hc]
        have h : C ≤ ‖X k ω‖ := he
        simpa [Real.norm_eq_abs,sq_abs,← sq] using mul_le_mul_of_nonneg_left h (norm_nonneg (X k ω))
      · rw [Set.indicator_of_notMem he,norm_zero]
        exact div_nonneg (sq_nonneg _) hc.le
    _ ≤ ε := by
      rw [integral_div,div_le_iff₀ hc]
      have e : ε*C = max B 0 + 1 := by dsimp [C]; field_simp
      linarith [hb k,le_max_left B 0]

/-- The real weighted sum of the stage counts after exponential normalization.
The right Perron vector gives the Perron martingale. -/
noncomputable def normalizedWeightedCount {n : ℕ} (a : Fin (n+1)) (w : Fin (n+1) → ℝ)
    (d t : ℝ) (ω : Clocks (n+1) 1) : ℝ :=
  Real.exp (-d*t) * ∑ i, w i * (stageCount (fun _ : Fin 1 => a) t ω i : ℝ)

/-- On every deterministic increasing time grid, the normalized Perron
coordinate converges almost surely to a nonnegative integrable limit with
expectation equal to the initial particle's weight. -/
theorem perron_grid_limit {n : ℕ} (a : Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (w : Fin (n+1) → ℝ) (hw : ∀ i, 0 < w i) (d : ℝ) (hd : 0 < d)
    (eig : generator (fun i => (r i : ℂ)) *ᵥ (fun i => (w i : ℂ)) =
      (d:ℂ) • (fun i => (w i : ℂ))) (grid : ℕ →o ℝ≥0) :
    let μ := clockLaw 1 r hr
    ∃ W : Clocks (n+1) 1 → ℝ, Measurable W ∧ Integrable W μ ∧ (∫ ω, W ω ∂μ) = w a ∧
      ∀ᵐ ω ∂μ, 0 ≤ W ω ∧ Tendsto (fun k => normalizedWeightedCount a w d (grid k) ω) atTop (𝓝 (W ω)) := by
  let μ := clockLaw 1 r hr
  let st := fun _ : Fin 1 => a
  let ξ := fun i => (w i : ℂ)
  let F := countFiltration st
  let Γ : Filtration ℕ _ := ⟨fun k => F (grid k),fun _ _ h => F.mono (grid.monotone h),fun k => F.le _⟩
  let X (k : ℕ) := normalizedWeightedCount a w d (grid k)
  let Y (t : ℝ≥0) (ω : Clocks (n+1) 1) := Complex.exp (-(d:ℂ)*(t:ℝ)) * countCoordinate st ξ t ω
  have mart : Martingale Y F μ := eigenCoordinate_martingale a r hr ξ (d:ℂ) eig
  have rep (t : ℝ≥0) (ω) : Y t ω = (normalizedWeightedCount a w d t ω : ℂ) := by
    simp only [Y,normalizedWeightedCount,countCoordinate,ξ,st,Complex.ofReal_mul,Complex.ofReal_exp,
      Complex.ofReal_neg,Complex.ofReal_sum,Complex.ofReal_natCast]
  have proj (k) : X k = Complex.reCLM ∘ Y (grid k) := by
    funext ω
    simp [X,rep]
  have sample : Martingale X Γ μ := by
    constructor
    · intro k
      rw [proj]
      exact Complex.reCLM.continuous.comp_stronglyMeasurable (mart.1 (grid k))
    · intro k l h
      rw [proj k,proj l]
      apply (Complex.reCLM.comp_condExp_comm (m := F (grid k)) (mart.integrable (grid l))).symm.trans
      exact (mart.2 _ _ (grid.monotone h)).mono fun ω he => congrArg Complex.re he
  have power (k) : (fun ω => (X k ω)^2) =
      fun ω => Real.exp (-2*d*(grid k:ℝ))*‖countCoordinate st ξ (grid k) ω‖^2 := by
    funext ω
    rw [show (X k ω)^2 = ‖Y (grid k) ω‖^2 by simp [rep,X]]
    rw [show Y (grid k) ω = _ from rfl,norm_mul,mul_pow,Complex.norm_exp,← Real.exp_nat_mul]
    congr 2
    simp
    ring
  have sqInt (k) : Integrable (fun ω => (X k ω)^2) μ := by
    rw [power]
    have lp := coordinate_memLp_two st r hr ξ (grid k)
    exact ((memLp_two_iff_integrable_sq_norm lp.1).mp lp).const_mul _
  have bound (k) := perron_second_moment_bound a r hr w hw d hd eig (grid k).coe_nonneg
  have ui := uniformIntegrable_of_second_bound μ X sample.integrable sqInt _ (fun k => by
    rw [power,integral_const_mul]
    exact bound k)
  let W := Γ.limitProcess X μ
  have conv := sample.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable ui
  have eq := integral_congr_ae (sample.ae_eq_condExp_limitProcess ui 0)
  rw [integral_condExp (Γ.le 0)] at eq
  have expect : ∫ ω, X 0 ω ∂μ = w a := by
    rw [proj]
    simp only [Function.comp_apply]
    rw [Complex.reCLM.integral_comp_comm (mart.integrable _)]
    have mean : (∫ ω, countCoordinate st ξ (grid 0) ω ∂μ) = Complex.exp ((grid 0:ℝ)*(d:ℂ))*ξ a :=
      coordinate_mean_exact a r hr ξ (d:ℂ) eig (grid 0).coe_nonneg
    simp only [Y,integral_const_mul,mean,← mul_assoc,← Complex.exp_add]
    rw [show -(d:ℂ)*((grid 0:ℝ):ℂ) + ((grid 0:ℝ):ℂ)*d = 0 by ring]
    simp [ξ]
  obtain ⟨_,boundOne⟩ := ui.2.2
  refine ⟨W,Filtration.stronglyMeasurable_limit_process'.measurable,
    (Filtration.memLp_limitProcess_of_eLpNorm_bdd ui.1 boundOne).integrable le_rfl,eq.symm.trans expect,?_⟩
  filter_upwards [conv] with ω h
  exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds h (fun k =>
    mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _))),h⟩

end StageGrowth
