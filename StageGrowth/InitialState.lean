import StageGrowth.Model

open MeasureTheory ProbabilityTheory

namespace StageGrowth

theorem clocks_positive {n f : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i) :
    ∀ᵐ ω ∂clockLaw f r hr, ∀ p, 0 < ω p := by
  apply ae_all_iff.mpr
  intro p
  apply ae_of_ae_map (μ := clockLaw f r hr) (f := fun ω : Clocks (n+1) f => ω p)
    (p := fun x : ℝ => 0 < x) (measurable_pi_apply p).aemeasurable
  rw [clock_marginal, ae_iff]
  letI := isProbabilityMeasure_expMeasure (hr p.2)
  have hc := cdf_expMeasure_eq (hr p.2) 0
  rw [cdf_eq_real] at hc
  simp at hc
  simpa only [not_lt] using (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hc

theorem elapsed_nonneg {n f : ℕ} (start : Fin f → Fin (n+1)) {ω : Clocks (n+1) f}
    (hw : ∀ p, 0 < ω p) (c : Cell f) (j : ℕ) : 0 ≤ elapsed start ω c j := by
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact (hw _).le
  · exact le_rfl

private theorem elapsed_pos {n f : ℕ} (start : Fin f → Fin (n+1)) {ω : Clocks (n+1) f}
    (hw : ∀ p, 0 < ω p) (c : Cell f) {j : ℕ} (h : (initialStage start c).val < j) :
    0 < elapsed start ω c j := by
  unfold elapsed
  apply Finset.sum_pos'
  · intro i _
    split_ifs
    · exact (hw _).le
    · exact le_rfl
  · exact ⟨initialStage start c, Finset.mem_univ _, by simp [h, hw]⟩

theorem birth_nonneg {n f : ℕ} (start : Fin f → Fin (n+1)) {ω : Clocks (n+1) f}
    (hw : ∀ p, 0 < ω p) (k : Fin f) (l : List Bool) : 0 ≤ birthTime start ω k l := by
  induction l with
  | nil => exact le_rfl
  | cons _ l ih => exact add_nonneg ih (elapsed_nonneg start hw _ _)

/-- The initial count in stage i is exactly the number of founders assigned to i. -/
theorem stageCount_zero {n f : ℕ} (start : Fin f → Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) : ∀ᵐ ω ∂clockLaw f r hr, ∀ i,
    stageCount start 0 ω i = {k | start k = i}.ncard := by
  filter_upwards [clocks_positive (f := f) r hr] with ω hw
  intro i
  have cells : cellsInStage start ω 0 i =
      (fun k : Fin f => (k, ([] : List Bool))) '' {k | start k = i} := by
    ext ⟨k,l⟩
    cases l with
    | nil =>
      simp only [cellsInStage, Set.mem_setOf_eq, birthTime, zero_add, Set.mem_image,
        Prod.mk.injEq, and_true, exists_eq_right]
      have hinit : initialStage start (k,[]) = start k := by simp [initialStage]
      rw [hinit]
      constructor
      · rintro ⟨h,hh,-⟩
        apply le_antisymm h
        by_contra! hlt
        exact (elapsed_pos start hw (k,[]) (hinit ▸ hlt)).not_ge hh
      · intro h
        refine ⟨h.le, ?_, elapsed_pos start hw _ (by rw [hinit,h]; omega)⟩
        unfold elapsed
        simp only [hinit,h]
        exact le_of_eq (Finset.sum_eq_zero (fun j _ => if_neg (by omega)))
    | cons b l =>
      have born : 0 < birthTime start ω k (b::l) :=
        add_pos_of_nonneg_of_pos (birth_nonneg start hw k l)
          (elapsed_pos start hw (k,l) (Fin.isLt _))
      have enter := elapsed_nonneg start hw (k,b::l) i.val
      simp only [Set.mem_image, Set.mem_setOf_eq, Prod.mk.injEq,
        reduceCtorEq, and_false, exists_false, iff_false, cellsInStage, not_and]
      intro _ h
      linarith
  unfold stageCount
  rw [cells, Set.ncard_image_of_injective]
  exact fun _ _ h => congrArg Prod.fst h

end StageGrowth
