import StageGrowth.PerronLimit

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology

namespace StageGrowth

/-- At the founder's division the limit splits into the sum of two
independent copies of the newborn's limit, with the same positive discount.
Thus its probability of vanishing is the square of the newborn probability. -/
private theorem zero_limit_probability {n : ℕ} (a : Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (w : Fin (n+1) → ℝ) (d : ℝ)
    (U V : Clocks (n+1) 1 → ℝ) (mv : Measurable V)
    (ua : ∀ᵐ ω ∂clockLaw 1 r hr, Tendsto (fun t => normalizedWeightedCount a w d t ω) atTop (𝓝 (U ω)))
    (vb : ∀ᵐ ω ∂clockLaw 1 r hr, 0 ≤ V ω ∧
      Tendsto (fun t => normalizedWeightedCount 0 w d t ω) atTop (𝓝 (V ω))) :
    let μ := clockLaw 1 r hr
    μ {ω | U ω = 0} = μ {ω | V ω = 0} * μ {ω | V ω = 0} := by
  let μ := clockLaw 1 r hr
  let ν := clockLaw 2 r hr
  let D := @daughterClocks (n+1)
  have pd : MeasurePreserving D μ ν :=
    ⟨measurable_pi_lambda _ fun _ => measurable_pi_apply _,daughterClocks_law r hr⟩
  let F (k : Fin 2) := @founderClocks (n+1) 2 k
  have pf (k) : MeasurePreserving (F k) ν μ := ⟨founder_measurable _,founder_law ..⟩
  let E := {ω | V ω = 0}
  have me : MeasurableSet E := measurableSet_eq_fun mv measurable_const
  let B := F 0 ⁻¹' E ∩ F 1 ⁻¹' E
  have mb : MeasurableSet B := ((pf 0).measurable me).inter ((pf 1).measurable me)
  have law : ν B = μ E * μ E := by
    have ind := (founderClocks_independent (f := 2) r hr).indepFun (by decide : (0 : Fin 2) ≠ 1)
    exact (ind.measure_inter_preimage_eq_mul E E me me).trans (congrArg₂ (· * ·)
      ((pf 0).measure_preimage me.nullMeasurableSet) ((pf 1).measure_preimage me.nullMeasurableSet))
  have event : {ω | U ω = 0} =ᵐ[μ] D ⁻¹' B := by
    have vb' (k : Fin 2) := pd.quasiMeasurePreserving.ae ((pf k).quasiMeasurePreserving.ae vb)
    have counts := pd.quasiMeasurePreserving.ae (stageCount_founder_sum (fun _ : Fin 2 => (0 : Fin (n+1))) r hr)
    filter_upwards [ua,vb' 0,vb' 1,counts,clocks_positive (f := 1) r hr] with ω u v₀ v₁ sum pos
    let L := founderLifetime a ω
    let T (t : ℝ) := t-L
    let daughter (k : Fin 2) := F k (D ω)
    have shift : Tendsto T atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
    have val := ((v₀.2.comp shift).add (v₁.2.comp shift)).const_mul (Real.exp (-d*L))
    have same : (fun t => Real.exp (-d*L)*(normalizedWeightedCount 0 w d (T t) (daughter 0) +
        normalizedWeightedCount 0 w d (T t) (daughter 1))) =ᶠ[atTop] fun t => normalizedWeightedCount a w d t ω := by
      filter_upwards [eventually_ge_atTop L] with t ht
      unfold normalizedWeightedCount
      simp_rw [stageCount_after_division a ω pos t ht,show daughterClocks ω = D ω from rfl,sum,
        Fin.sum_univ_two,Nat.cast_add,mul_add,Finset.sum_add_distrib]
      dsimp only [T,daughter,F,D,L]
      have discount : Real.exp (-d*t) = Real.exp (-d*founderLifetime a ω) *
          Real.exp (-d*(t-founderLifetime a ω)) := by rw [← Real.exp_add]; congr 1; ring
      rw [discount]
      ring
    have splitEq : U ω = Real.exp (-d*L)*(V (daughter 0)+V (daughter 1)) := tendsto_nhds_unique u (val.congr' same)
    apply propext
    change U ω = 0 ↔ V (daughter 0) = 0 ∧ V (daughter 1) = 0
    rw [splitEq,mul_eq_zero]
    simp only [(Real.exp_pos _).ne',false_or]
    constructor
    · intro h
      exact ⟨le_antisymm (by linarith [v₁.1]) v₀.1, le_antisymm (by linarith [v₀.1]) v₁.1⟩
    · rintro ⟨h₀,h₁⟩
      rw [h₀,h₁,add_zero]
  exact (measure_congr event).trans ((pd.measure_preimage mb.nullMeasurableSet).trans law)

/-- A nonnegative limit with positive expectation is positive with positive probability. -/
theorem positive_probability_of_positive_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℝ} (nonneg : ∀ᵐ ω ∂μ, 0 ≤ W ω) (mean : 0 < ∫ ω, W ω ∂μ) :
    0 < μ {ω | 0 < W ω} := by
  by_contra! h
  have null := le_antisymm h bot_le
  have nonpos : ∀ᵐ ω ∂μ, ¬ 0 < W ω := ae_iff.mpr (by simpa only [not_not] using null)
  have zero : W =ᵐ[μ] 0 := nonneg.mp (nonpos.mono fun ω h hn => le_antisymm (le_of_not_gt h) hn)
  simp [integral_congr_ae zero] at mean

/-- A positive probability of a nonzero newborn limit rules out the root one
of the extinction fixed-point equation. This yields positivity for every founder. -/
theorem perron_limit_positive_of_nontrivial {n : ℕ} (a : Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (w : Fin (n+1) → ℝ) (d : ℝ)
    (W V : Clocks (n+1) 1 → ℝ) (mv : Measurable V)
    (cw : ∀ᵐ ω ∂clockLaw 1 r hr, 0 ≤ W ω ∧
      Tendsto (fun t => normalizedWeightedCount a w d t ω) atTop (𝓝 (W ω)))
    (cv : ∀ᵐ ω ∂clockLaw 1 r hr, 0 ≤ V ω ∧
      Tendsto (fun t => normalizedWeightedCount 0 w d t ω) atTop (𝓝 (V ω)))
    (nontrivial : 0 < clockLaw 1 r hr {ω | 0 < V ω}) :
    ∀ᵐ ω ∂clockLaw 1 r hr, 0 < W ω := by
  let μ := clockLaw 1 r hr
  let E := {ω | V ω = 0}
  have fixed : μ E = μ E * μ E :=
    zero_limit_probability 0 r hr w d V V mv (cv.mono fun _ h => h.2) cv
  have p := congrArg ENNReal.toReal fixed
  rw [ENNReal.toReal_mul] at p
  have root : (μ E).toReal = 0 ∨ (μ E).toReal = 1 := by
    rcases mul_eq_zero.mp (show (μ E).toReal*((μ E).toReal-1) = 0 by nlinarith) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have zero : μ E = 0 := by
    rcases root with hz | ho
    · exact (ENNReal.toReal_eq_zero_iff _).mp hz |>.resolve_right (measure_ne_top μ E)
    · have full : μ E = 1 := by rw [← ENNReal.ofReal_toReal (measure_ne_top μ E),ho,ENNReal.ofReal_one]
      have ae : V =ᵐ[μ] 0 := (mem_ae_iff_prob_eq_one (measurableSet_eq_fun mv measurable_const)).mpr full
      have noPos : ∀ᵐ ω ∂μ, ¬ 0 < V ω := ae.mono fun ω h => by simp [h]
      exact False.elim (nontrivial.ne' (by simpa only [not_not] using ae_iff.mp noPos))
  have pW := zero_limit_probability a r hr w d W V mv (cw.mono fun _ h => h.2) cv
  change μ {ω | W ω = 0} = μ E * μ E at pW
  rw [zero,zero_mul] at pW
  have nz : ∀ᵐ ω ∂μ, W ω ≠ 0 := by simpa [ae_iff] using pW
  filter_upwards [cw,nz] with ω h hn
  exact lt_of_le_of_ne h.1 hn.symm

/-- The normalized Perron coordinate has an almost surely strictly
positive continuous-time limit for every initial stage. -/
theorem perron_positive_limit {n : ℕ} (a : Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (w : Fin (n+1) → ℝ) (hw : ∀ i, 0 < w i) (d : ℝ) (hd : 0 < d)
    (eig : generator (fun i => (r i : ℂ)) *ᵥ (fun i => (w i : ℂ)) =
      (d:ℂ) • (fun i => (w i : ℂ))) :
    let μ := clockLaw 1 r hr
    ∃ W : Clocks (n+1) 1 → ℝ, Measurable W ∧ Integrable W μ ∧ (∫ ω, W ω ∂μ) = w a ∧
      ∀ᵐ ω ∂μ, 0 < W ω ∧ Tendsto (fun t => normalizedWeightedCount a w d t ω) atTop (𝓝 (W ω)) := by
  let μ := clockLaw 1 r hr
  obtain ⟨V,mv,_,ev,cv⟩ := perron_coordinate_limit 0 r hr w hw d hd eig
  obtain ⟨W,mw,iw,ew,cw⟩ := perron_coordinate_limit a r hr w hw d hd eig
  have nontrivial := positive_probability_of_positive_mean (cv.mono fun _ h => h.1)
    (ev.symm ▸ hw 0)
  have pos := perron_limit_positive_of_nontrivial a r hr w d W V mv cw cv nontrivial
  exact ⟨W,mw,iw,ew,pos.and (cw.mono fun _ h => h.2)⟩

end StageGrowth
