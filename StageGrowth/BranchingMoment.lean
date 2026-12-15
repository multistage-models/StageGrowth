import StageGrowth.DivisionMoment

open MeasureTheory Set

namespace StageGrowth

private theorem elapsed_mono {n f : ℕ} (st : Fin f → Fin (n+1)) (ω : Clocks (n+1) f)
    (pos : ∀ p, 0 < ω p) (c : Cell f) {i j : ℕ} (le : i ≤ j) :
    elapsed st ω c i ≤ elapsed st ω c j := by
  apply Finset.sum_le_sum
  intro k _
  split_ifs <;> first | exact le_rfl | exact (pos _).le | omega

theorem founder_only_before_division {n : ℕ} (a : Fin (n+1)) (ω : Clocks (n+1) 1)
    (pos : ∀ p, 0 < ω p) (t : ℝ) (before : t < founderLifetime a ω) (j : Fin (n+1)) :
    cellsInStage (fun _ => a) ω t j ⊆ {(0,[])} := by
  let st := fun _ : Fin 1 => a
  have bound (b : Bool) (l : List Bool) : founderLifetime a ω ≤ birthTime st ω 0 (b::l) := by
    induction l generalizing b with
    | nil => simp [birthTime,founderLifetime,st]
    | cons h l ih =>
      exact (ih h).trans (le_add_of_nonneg_right (elapsed_nonneg st pos ..))
  rintro ⟨k,l⟩ hc
  obtain rfl : k = 0 := Subsingleton.elim _ _
  cases l with
  | nil => rfl
  | cons h l =>
    exact False.elim (before.not_ge ((bound h l).trans (occupied_sub_born st pos t j _ hc)))

/-- First-division equation for the unscaled second moment. Before division
only the founder contributes. After division the two daughter contributions
are integrated over the distribution of the founder's lifetime. -/
theorem first_division_second_moment {n : ℕ} (a : Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (ξ : Fin (n+1) → ℂ) (t : ℝ) :
    let μ := clockLaw 1 r hr
    let st := fun _ : Fin 1 => a
    let T := founderLifetime a
    let X := countCoordinate (fun _ : Fin 1 => 0) ξ
    (∫ ω, ‖countCoordinate st ξ t ω‖^2 ∂μ) =
      (∑ j, μ.real {ω | (0,[]) ∈ cellsInStage st ω t j} * ‖ξ j‖^2) +
      ∫ u in Iic t, 2 * (∫ ω, ‖X (t-u) ω‖^2 ∂μ) + 2 * ‖∫ ω, X (t-u) ω ∂μ‖^2 ∂μ.map T := by
  classical
  let μ := clockLaw 1 r hr
  let st := fun _ : Fin 1 => a
  let T := founderLifetime a
  let X := countCoordinate st ξ t
  let E := {ω | T ω ≤ t}
  let R (j : Fin (n+1)) := {ω | (0,[]) ∈ cellsInStage st ω t j}
  let term (j : Fin (n+1)) := (R j).indicator (fun _ => ‖ξ j‖^2)
  have me : MeasurableSet E := measurableSet_le (elapsed_measurable st (0,[]) _) measurable_const
  have mr (j) : MeasurableSet (R j) := (cell_occupied_meas st j (0,[])).preimage measurable_prodMk_left
  have hi := (memLp_two_iff_integrable_sq_norm (coordinate_memLp_two st r hr ξ t).1).mp
    (coordinate_memLp_two st r hr ξ t)
  have pre : Eᶜ.indicator (fun ω => ‖X ω‖^2) =ᵐ[μ] fun ω => ∑ j, term j ω := by
    filter_upwards [clocks_positive (f := 1) r hr] with ω hw
    have root (j : Fin (n+1)) (h : ω ∈ R j) : t < T ω := by
      have ex : t < elapsed st ω (0,[]) (j.val+1) := by simpa [birthTime] using h.2.2
      exact ex.trans_le (elapsed_mono st ω hw (0,[]) (show j.val+1 ≤ n+1 by omega))
    by_cases h : ω ∈ E
    · have nils (j) : ω ∉ R j := fun hj => (root j hj).not_ge h
      simp [h,term,nils]
    · have early : t < T ω := lt_of_not_ge h
      have count (j) : stageCount st t ω j = if ω ∈ R j then 1 else 0 := by
        have sub := founder_only_before_division a ω hw t early j
        by_cases present : ω ∈ R j
        · have e := Set.Subset.antisymm sub (singleton_subset_iff.mpr present)
          simp [stageCount,st,e,present] at *
        · have e : cellsInStage st ω t j = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            intro c hc
            obtain rfl := Set.mem_singleton_iff.mp (sub hc)
            exact present hc
          simp [stageCount,e,present]
      have disj {i j} (hi : ω ∈ R i) (hj : ω ∈ R j) : i = j := by
        wlog lt : i ≤ j generalizing i j
        · exact (this hj hi (le_of_not_ge lt)).symm
        by_contra ne
        have v := elapsed_mono st ω hw (0,[]) (i := i.val+1) (j := j.val) (by omega)
        exact (not_lt_of_ge (v.trans (by simpa [birthTime] using hj.2.1)))
          (by simpa [birthTime] using hi.2.2)
      rw [indicator_of_mem (show ω ∈ Eᶜ from h)]
      by_cases existsStage : ∃ j, ω ∈ R j
      · obtain ⟨j,hj⟩ := existsStage
        have other (k) (ne : k ≠ j) : ω ∉ R k := fun hk => ne (disj hk hj)
        have eq : X ω = ξ j := by
          unfold X countCoordinate
          rw [Finset.sum_eq_single j]
          · simp [count,hj]
          · intro k _ ne; simp [count,other k ne]
          · simp
        rw [eq,Finset.sum_eq_single j]
        · simp [term,hj]
        · intro k _ ne; simp [term,other k ne]
        · simp
      · push Not at existsStage
        simp [X,countCoordinate,count,existsStage,term]
  have preIntegral : (∫ ω in Eᶜ, ‖X ω‖^2 ∂μ) = ∑ j, μ.real (R j) * ‖ξ j‖^2 := by
    rw [← integral_indicator me.compl,integral_congr_ae pre,integral_finsetSum _
      (fun j _ => (integrable_const _).indicator (mr j))]
    exact Finset.sum_congr rfl fun j _ => integral_indicator_const _ (mr j)
  dsimp only
  change (∫ ω, ‖X ω‖^2 ∂μ) = _
  rw [← integral_add_compl (f := fun ω => ‖X ω‖^2) me hi,preIntegral,add_comm]
  exact congrArg (_ + ·) (post_division_second_moment a r hr ξ t)

end StageGrowth
