import StageGrowth.WeightedBalance

open MeasureTheory Matrix Filter Set Topology
open scoped NNReal

namespace StageGrowth

/-- On the grid √k the gaps vanish. Monotonicity of the unscaled counts
then squeezes the normalized count between its adjacent grid values. -/
theorem continuous_limit_of_sqrt_grid {S : ℝ → ℝ} (mono : MonotoneOn S (Ici 0))
    (d W : ℝ) (conv : Tendsto (fun k : ℕ => Real.exp (-d*Real.sqrt k)*S (Real.sqrt k))
      atTop (𝓝 W)) : Tendsto (fun t => Real.exp (-d*t)*S t) atTop (𝓝 W) := by
  let k (t : ℝ) := ⌊t^2⌋₊
  let l (t : ℝ) := Real.sqrt (k t)
  let h (t : ℝ) := Real.sqrt (k t + 1)
  have kt : Tendsto k atTop atTop := tendsto_nat_floor_atTop.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have gap (t : ℝ) (ht : 0 < t) :
      l t ≤ t ∧ t ≤ h t ∧ t-l t ≤ t⁻¹ ∧ h t-t ≤ t⁻¹ := by
    have low : (k t:ℝ) ≤ t^2 := Nat.floor_le (sq_nonneg t)
    have high : t^2 < (k t:ℝ)+1 := Nat.lt_floor_add_one _
    have ls : l t ^ 2 = k t := Real.sq_sqrt (Nat.cast_nonneg _)
    have hs : h t ^ 2 = (k t:ℝ)+1 := Real.sq_sqrt (by positivity)
    have lp : 0 ≤ l t := Real.sqrt_nonneg _
    have hp : 0 ≤ h t := Real.sqrt_nonneg _
    have lt : l t ≤ t := by nlinarith
    have th : t ≤ h t := by nlinarith
    refine ⟨lt,th,?_,?_⟩ <;> rw [← one_div,le_div_iff₀ ht]
    · nlinarith [mul_nonneg (sub_nonneg.mpr lt) lp]
    · nlinarith [mul_nonneg (sub_nonneg.mpr th) hp]
  have lo : Tendsto (fun t => t-l t) atTop (𝓝 0) := squeeze_zero'
    ((eventually_gt_atTop (0:ℝ)).mono fun t ht => sub_nonneg.mpr (gap t ht).1)
    ((eventually_gt_atTop (0:ℝ)).mono fun t ht => (gap t ht).2.2.1) tendsto_inv_atTop_zero
  have hi : Tendsto (fun t => h t-t) atTop (𝓝 0) := squeeze_zero'
    ((eventually_gt_atTop (0:ℝ)).mono fun t ht => sub_nonneg.mpr (gap t ht).2.1)
    ((eventually_gt_atTop (0:ℝ)).mono fun t ht => (gap t ht).2.2.2) tendsto_inv_atTop_zero
  have left := ((lo.const_mul (-d)).rexp).mul (conv.comp kt)
  have right := ((hi.const_mul d).rexp).mul (conv.comp (tendsto_add_atTop_nat 1 |>.comp kt))
  simp only [mul_zero,Real.exp_zero,one_mul] at left right
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' left right
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    change Real.exp (-d*(t-l t))*(Real.exp (-d*l t)*S (l t)) ≤ _
    rw [← mul_assoc,← Real.exp_add,show -d*(t-l t)+ -d*l t = -d*t by ring]
    exact mul_le_mul_of_nonneg_left (mono (Real.sqrt_nonneg _) ht.le (gap t ht).1) (Real.exp_pos _).le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one]
    change _ ≤ Real.exp (d*(h t-t))*(Real.exp (-d*h t)*S (h t))
    rw [← mul_assoc,← Real.exp_add,show d*(h t-t)+ -d*h t = -d*t by ring]
    exact mul_le_mul_of_nonneg_left (mono ht.le (Real.sqrt_nonneg _) (gap t ht).2.1) (Real.exp_pos _).le

/-- For one founder and arbitrary positive rates, the normalized Perron
coordinate converges in continuous time. Its nonnegative limit has
expectation equal to the initial particle's Perron weight. -/
theorem perron_coordinate_limit {n : ℕ} (a : Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (w : Fin (n+1) → ℝ) (hw : ∀ i, 0 < w i) (d : ℝ) (hd : 0 < d)
    (eig : generator (fun i => (r i : ℂ)) *ᵥ (fun i => (w i : ℂ)) =
      (d:ℂ) • (fun i => (w i : ℂ))) :
    let μ := clockLaw 1 r hr
    ∃ W : Clocks (n+1) 1 → ℝ, Measurable W ∧ Integrable W μ ∧ (∫ ω, W ω ∂μ) = w a ∧
      ∀ᵐ ω ∂μ, 0 ≤ W ω ∧ Tendsto (fun t => normalizedWeightedCount a w d t ω) atTop (𝓝 (W ω)) := by
  let g : ℕ →o ℝ≥0 := ⟨fun k => ⟨Real.sqrt k,Real.sqrt_nonneg _⟩,
    fun _ _ h => Real.sqrt_le_sqrt (Nat.cast_le.mpr h)⟩
  obtain ⟨W,meas,int,mean,lim⟩ := perron_grid_limit a r hr w hw d hd eig g
  refine ⟨W,meas,int,mean,?_⟩
  filter_upwards [perron_weight_monotone a r hr w hw d hd eig,lim] with ω mono limit
  exact ⟨limit.1,continuous_limit_of_sqrt_grid mono d (W ω) limit.2⟩

end StageGrowth
