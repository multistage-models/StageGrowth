import StageGrowth.Nonexplosion

open MeasureTheory

namespace StageGrowth

/-- The offspring bound in the application of Kesten–Stigum in Theorem 4.
Each offspring count is deterministic, so this bounds its expectation as well. -/
theorem offspring_log_bound (n : ℕ) (i j : Fin (n+1)) :
    let k : ℝ := offspringMatrix ℕ n i j
    k * Real.log k ≤ 2 * Real.log 2 := by
  have pos : 0 ≤ 2 * Real.log 2 := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  induction i using Fin.lastCases with
  | last => by_cases h : j = 0 <;> simp [offspringMatrix, h, pos]
  | cast i => by_cases h : j = i.succ <;> simp [offspringMatrix, h, pos]

/-- Every nonempty initial population survives at all times on one event of
probability one. Among the finitely many cells born by t, choose one of
greatest depth. Its daughters are still unborn, so it occupies a stage. -/
theorem survives_ae {n f : ℕ} (start : Fin (f+1) → Fin (n+1))
    (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i) :
    ∀ᵐ ω ∂clockLaw (f+1) r hr, ∀ t : ℝ, 0 ≤ t → ∃ i, 0 < stageCount start t ω i := by
  classical
  filter_upwards [locallyFinite_ae start r hr, clocks_positive (f := f+1) r hr] with ω hf hw
  intro t ht
  let born := {c : Cell (f+1) | birthTime start ω c.1 c.2 ≤ t}
  have root : (0, []) ∈ born := ht
  obtain ⟨c,hc,hmax⟩ := Set.Finite.exists_maximalFor (fun c : Cell (f+1) => c.2.length) born
    (hf t) ⟨_,root⟩
  let b := birthTime start ω c.1 c.2
  have future : t < b + elapsed start ω c (n+1) := by
    by_contra! h
    have daughter : (c.1,false::c.2) ∈ born := h
    have bad := hmax daughter (by simp)
    simp at bad
  let P (j : ℕ) := t < b + elapsed start ω c (j+1)
  have ex : ∃ j, P j := ⟨n,future⟩
  let j := Nat.find ex
  have enter : b + elapsed start ω c j ≤ t := by
    cases hj : j with
    | zero => simpa [elapsed] using (show b ≤ t from hc)
    | succ k =>
      have lt : k < Nat.find ex := by change k < j; omega
      exact le_of_not_gt (Nat.find_min ex lt)
  have idx : j ≤ n := Nat.find_min' ex future
  let i : Fin (n+1) := ⟨j, by omega⟩
  have init : initialStage start c ≤ i := by
    by_contra! hh
    have early : elapsed start ω c (j+1) = 0 := by
      unfold elapsed
      apply Finset.sum_eq_zero
      intro k _
      exact if_neg (by change ¬ (initialStage start c ≤ k ∧ k.val < i.val+1); omega)
    have h : t < b + elapsed start ω c (j+1) := Nat.find_spec ex
    rw [early,add_zero] at h
    exact h.not_ge hc
  have sub : cellsInStage start ω t i ⊆ born := fun d hd =>
    le_trans (le_add_of_nonneg_right (elapsed_nonneg start hw d _)) hd.2.1
  exact ⟨i,(Set.ncard_pos ((hf t).subset sub)).mpr ⟨c,init,enter,Nat.find_spec ex⟩⟩

end StageGrowth
