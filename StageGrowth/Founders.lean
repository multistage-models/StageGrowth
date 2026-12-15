import StageGrowth.Nonexplosion
import StageGrowth.Paper

open MeasureTheory ProbabilityTheory Filter Topology

namespace StageGrowth

private def founderIndex {m f : ℕ} (k : Fin f) (p : Cell 1 × Fin m) : Cell f × Fin m :=
  ((k,p.1.2),p.2)

private theorem founderIndex_injective {m f : ℕ} (k : Fin f) :
    Function.Injective (founderIndex (m := m) k) := by
  rintro ⟨⟨a,l⟩,i⟩ ⟨⟨b,w⟩,j⟩ eq
  simpa [founderIndex, Subsingleton.elim a b] using eq

/-- All the clocks of a single founder and its descendants. -/
def founderClocks {m f : ℕ} (k : Fin f) (ω : Clocks m f) : Clocks m 1 :=
  fun p => ω (founderIndex k p)

theorem founder_measurable {m f : ℕ} (k : Fin f) :
    Measurable (founderClocks (m := m) k) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

/-- The founder subtrees have the joint distribution of independent copies
of the one-founder clock construction. -/
theorem founderClocks_law {m f : ℕ} (r : Fin m → ℝ) (hr : ∀ i, 0 < r i) :
    (clockLaw f r hr).map (fun ω k => founderClocks k ω) =
      Measure.pi (fun _ : Fin f => clockLaw 1 r hr) := by
  let e (p : Fin f × (Cell 1 × Fin m)) := founderIndex p.1 p.2
  have inj : Function.Injective e := by
    rintro ⟨a,p⟩ ⟨b,q⟩ h
    obtain rfl : a = b := congrArg (fun x : Cell f × Fin m => x.1.1) h
    exact congrArg (Prod.mk a) (founderIndex_injective a h)
  letI (p : Cell f × Fin m) : IsProbabilityMeasure (expMeasure (r p.2)) :=
    isProbabilityMeasure_expMeasure (hr _)
  let probs (k : Fin f) (p : Cell 1 × Fin m) : IsProbabilityMeasure (expMeasure (r p.2)) :=
    isProbabilityMeasure_expMeasure (hr _)
  let F (ω : Clocks m f) := fun p => ω (e p)
  have hF : Measurable F := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  change (clockLaw f r hr).map ((MeasurableEquiv.curry (Fin f) (Cell 1 × Fin m) ℝ) ∘ F) = _
  rw [← Measure.map_map (MeasurableEquiv.measurable _) hF]
  rw [show (clockLaw f r hr).map F = _ from Measure.map_infinitePi_infinitePi_of_inj
    (P := fun p : Cell f × Fin m => expMeasure (r p.2)) inj]
  exact (Measure.infinitePi_map_curry (hμ := probs)
    (fun (_ : Fin f) (p : Cell 1 × Fin m) => expMeasure (r p.2))).trans
    (Measure.infinitePi_eq_pi (fun _ : Fin f => clockLaw 1 r hr))

theorem founder_law {m f : ℕ} (k : Fin f) (r : Fin m → ℝ) (hr : ∀ i, 0 < r i) :
    (clockLaw f r hr).map (founderClocks k) = clockLaw 1 r hr := by
  letI (p : Cell f × Fin m) : IsProbabilityMeasure (expMeasure (r p.2)) :=
    isProbabilityMeasure_expMeasure (hr _)
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun p : Cell f × Fin m => expMeasure (r p.2))
    (founderIndex_injective k)

/-- The different founders use independent clock arrays. -/
theorem founderClocks_independent {m f : ℕ} (r : Fin m → ℝ) (hr : ∀ i, 0 < r i) :
    iIndepFun (fun k : Fin f => founderClocks (m := m) k) (clockLaw f r hr) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun k => (founder_measurable k).aemeasurable),
    founderClocks_law]
  simp_rw [founder_law]

private theorem mem_founder_stage {n f : ℕ} (start : Fin f → Fin (n+1)) (k : Fin f)
    (ω : Clocks (n+1) f) (t : ℝ) (i : Fin (n+1)) (l : List Bool) :
    (k,l) ∈ cellsInStage start ω t i ↔ (0,l) ∈
      cellsInStage (fun _ : Fin 1 => start k) (founderClocks k ω) t i := by
  have he (l : List Bool) (j : ℕ) : elapsed start ω (k,l) j =
      elapsed (fun _ : Fin 1 => start k) (founderClocks k ω) (0,l) j := rfl
  have hb (l : List Bool) : birthTime start ω k l =
      birthTime (fun _ : Fin 1 => start k) (founderClocks k ω) 0 l := by
    induction l with
    | nil => rfl
    | cons b w ih => simp only [birthTime, ih, he]
  simp only [cellsInStage, Set.mem_setOf_eq, hb, he]
  rfl

/-- Stage counts are the sums of counts in the individual founder subtrees,
simultaneously for all times and stages. -/
theorem stageCount_founder_sum {n f : ℕ} (start : Fin f → Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) : ∀ᵐ ω ∂clockLaw f r hr, ∀ t i,
    stageCount start t ω i = ∑ k, stageCount (fun _ : Fin 1 => start k) t (founderClocks k ω) i := by
  classical
  filter_upwards [locallyFinite_ae start r hr, clocks_positive (f := f) r hr] with ω hf hw
  intro t i
  let s := cellsInStage start ω t i
  have hs : s.Finite := (hf t).subset fun c hc =>
    le_trans (le_add_of_nonneg_right (elapsed_nonneg start hw c _)) hc.2.1
  change s.ncard = _
  rw [Set.ncard_eq_toFinset_card _ hs, Finset.card_eq_sum_card_fiberwise
    (f := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro k _
  let sub := cellsInStage (fun _ : Fin 1 => start k) (founderClocks k ω) t i
  let embed (c : Cell 1) : Cell f := (k,c.2)
  have inj : Function.Injective embed := by
    rintro ⟨a,l⟩ ⟨b,w⟩ eq
    simpa [embed, Subsingleton.elim a b] using eq
  have eq : ((hs.toFinset.filter (fun c => c.1 = k) : Finset _) : Set _) = embed '' sub := by
    ext ⟨a,l⟩
    simp only [Finset.mem_coe, Finset.mem_filter, hs.mem_toFinset, Set.mem_image]
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨(0,l),(mem_founder_stage start a ω t i l).mp h,rfl⟩
    · rintro ⟨⟨b,w⟩,h,eq⟩
      obtain rfl : k = a := congrArg Prod.fst eq
      obtain rfl : w = l := congrArg Prod.snd eq
      exact ⟨(mem_founder_stage start k ω t i w).mpr (Subsingleton.elim b 0 ▸ h),rfl⟩
  rw [← Set.ncard_coe_finset,eq,Set.ncard_image_of_injective _ inj]
  rfl

end StageGrowth

namespace StageGrowth.Paper

/-- Finite-founder step in the English proof of Theorem 4. The only stochastic
limit assumed here is the one-founder vector limit for each starting type. -/
theorem populationGrowth_of_one_founder {n f : ℕ} (start : Fin (f+1) → Fin (n+1))
    (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i) (ρ : ℝ) (u : Fin (n+1) → ℝ)
    (hu : ∑ i, u i = 1)
    (single : ∀ a : Fin (n+1), ∃ W : Clocks (n+1) 1 → ℝ, Measurable W ∧
      ∀ᵐ ω ∂clockLaw 1 r hr, 0 < W ω ∧ ∀ i, Tendsto
        (fun t => Real.exp (-ρ*t)*(stageCount (fun _ : Fin 1 => a) t ω i : ℝ))
        atTop (𝓝 (W ω*u i))) :
    Paper.PopulationGrowth start r hr ρ u := by
  classical
  choose W hm hlim using single
  let V (k : Fin (f+1)) (ω : Clocks (n+1) (f+1)) := W (start k) (founderClocks k ω)
  refine ⟨fun ω => ∑ k, V k ω, Finset.measurable_sum _ fun k _ =>
    (hm _).comp (founder_measurable k), ?_⟩
  have limits (k : Fin (f+1)) := ae_of_ae_map (founder_measurable (m := n+1) k).aemeasurable
    (μ := clockLaw (f+1) r hr) (p := fun ω => 0 < W (start k) ω ∧ ∀ i, Tendsto
      (fun t => Real.exp (-ρ*t)*(stageCount (fun _ : Fin 1 => start k) t ω i : ℝ))
      atTop (𝓝 (W (start k) ω*u i))) (by rw [founder_law]; exact hlim _)
  filter_upwards [ae_all_iff.mpr limits, stageCount_founder_sum start r hr] with ω h hsum
  have positive : 0 < ∑ k, V k ω := Finset.sum_pos (fun k _ => (h k).1) Finset.univ_nonempty
  have vec (i) : Tendsto (fun t => Real.exp (-ρ*t)*(stageCount start t ω i : ℝ)) atTop
      (𝓝 ((∑ k, V k ω)*u i)) := by
    have lim := tendsto_finsetSum Finset.univ (fun k _ => (h k).2 i)
    simp only [← Finset.sum_mul, ← Finset.mul_sum] at lim
    simpa only [V, hsum, Nat.cast_sum] using lim
  refine ⟨positive,vec,log_growth_of_scaled_limit _ positive ?_⟩
  simpa only [← Finset.mul_sum, hu, mul_one, Paper.total] using
    tendsto_finsetSum Finset.univ (fun i _ => vec i)

end StageGrowth.Paper
