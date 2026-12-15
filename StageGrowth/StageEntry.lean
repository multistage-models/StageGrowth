import StageGrowth.Nonexplosion

open MeasureTheory ProbabilityTheory

namespace StageGrowth

private def stageClocks {n f : ℕ} (start : Fin f → Fin (n+1)) (c : Cell f) (j : ℕ) :
    Finset (Cell f × Fin (n+1)) :=
  (Finset.univ.filter (fun i : Fin (n+1) => initialStage start c ≤ i ∧ i.val < j)).map
    ⟨fun i => (c,i), fun _ _ h => congrArg Prod.snd h⟩

private theorem sum_stageClocks {n f : ℕ} (start : Fin f → Fin (n+1)) (ω : Clocks (n+1) f)
    (c : Cell f) (j : ℕ) :
    ∑ p ∈ stageClocks start c j, ω p = elapsed start ω c j := by
  simp [stageClocks,elapsed,Finset.sum_filter]

private theorem stageClocks_cell {n f : ℕ} (start : Fin f → Fin (n+1)) (c : Cell f)
    (j : ℕ) (p : Cell f × Fin (n+1)) :
    p ∈ stageClocks start c j ↔ p.1 = c ∧ initialStage start c ≤ p.2 ∧ p.2.val < j := by
  rcases p with ⟨d,k⟩
  simp [stageClocks, and_comm, eq_comm, and_left_comm]

private def ancestralClocks {n f : ℕ} (start : Fin f → Fin (n+1)) (k : Fin f) :
    List Bool → Finset (Cell f × Fin (n+1))
  | [] => ∅
  | _ :: l => ancestralClocks start k l ∪ stageClocks start (k,l) (n+1)

private theorem ancestral_depth {n f : ℕ} (start : Fin f → Fin (n+1)) (k : Fin f) (l : List Bool)
    {p : Cell f × Fin (n+1)} (h : p ∈ ancestralClocks start k l) : p.1.2.length < l.length := by
  induction l with
  | nil => simp [ancestralClocks] at h
  | cons b l ih =>
    obtain h | h := Finset.mem_union.mp h
    · exact lt_trans (ih h) (by simp)
    · rw [(stageClocks_cell ..).mp h |>.1]
      simp

private theorem sum_ancestralClocks {n f : ℕ} (start : Fin f → Fin (n+1)) (ω : Clocks (n+1) f)
    (k : Fin f) (l : List Bool) :
    ∑ p ∈ ancestralClocks start k l, ω p = birthTime start ω k l := by
  induction l with
  | nil => simp [ancestralClocks,birthTime]
  | cons b l ih =>
    rw [ancestralClocks,Finset.sum_union,ih,sum_stageClocks,birthTime]
    apply Finset.disjoint_left.mpr
    intro p hp h
    have d := ancestral_depth start k l hp
    rw [((stageClocks_cell ..).mp h).1] at d
    exact (lt_irrefl _ d)

/-- A cell's time of entry into a stage uses only ancestral clocks and its
own earlier stages. The waiting time in that stage is independent of entry. -/
theorem stage_entry_independent {n f : ℕ} (start : Fin f → Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (c : Cell f) (j : Fin (n+1)) :
    IndepFun (fun ω => birthTime start ω c.1 c.2 + elapsed start ω c j.val)
      (fun ω => ω (c,j)) (clockLaw f r hr) := by
  let S := ancestralClocks start c.1 c.2 ∪ stageClocks start c j.val
  have disj : Disjoint (ancestralClocks start c.1 c.2) (stageClocks start c j.val) := by
    apply Finset.disjoint_left.mpr
    intro p hp h
    have d := ancestral_depth start c.1 c.2 hp
    rw [((stageClocks_cell ..).mp h).1] at d
    exact (lt_irrefl _ d)
  have excl : (c,j) ∉ S := by
    intro h
    obtain h | h := Finset.mem_union.mp h
    · exact lt_irrefl _ (ancestral_depth start c.1 c.2 h)
    · exact lt_irrefl _ (((stageClocks_cell ..).mp h).2.2)
  have h := (clocks_independent (f := f) r hr).indepFun_finsetSum_of_notMem
    (fun p => measurable_pi_apply p) excl
  convert h using 1
  funext ω
  simp [S, Finset.sum_apply, Finset.sum_union disj, sum_ancestralClocks, sum_stageClocks]

/-- Changing the duration of a given stage cannot change its own entry time. -/
theorem stage_entry_eq_of_eq_except {n f : ℕ} (start : Fin f → Fin (n+1)) (c : Cell f)
    (j : Fin (n+1)) {ω η : Clocks (n+1) f} (h : ∀ p, p ≠ (c,j) → ω p = η p) :
    birthTime start ω c.1 c.2 + elapsed start ω c j.val =
      birthTime start η c.1 c.2 + elapsed start η c j.val := by
  simp only [← sum_ancestralClocks,← sum_stageClocks]
  apply congrArg₂ (·+·) <;> apply Finset.sum_congr rfl <;> intro p hp <;> apply h <;> rintro rfl
  · exact lt_irrefl _ (ancestral_depth start c.1 c.2 hp)
  · exact lt_irrefl _ (((stageClocks_cell ..).mp hp).2.2)

end StageGrowth
