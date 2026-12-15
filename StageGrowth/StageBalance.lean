import StageGrowth.StageFlux

open Set MeasureTheory

namespace StageGrowth

private def entered {n : ℕ} (a : Fin (n+1)) (ω : Clocks (n+1) 1) (t : ℝ)
    (j : Fin (n+1)) : Set (Cell 1) :=
  {c | initialStage (fun _ => a) c ≤ j ∧
     birthTime (fun _ => a) ω c.1 c.2 + elapsed (fun _ => a) ω c j.val ≤ t}

private def initialCell {n : ℕ} (a j : Fin (n+1)) : Set (Cell 1) :=
  if a = j then {(0, [])} else ∅

private theorem initial_card {n : ℕ} (a j : Fin (n+1)) :
    (initialCell a j).ncard = if a = j then 1 else 0 := by
  by_cases h : a = j <;> simp [initialCell,h]

private theorem entered_card {n : ℕ} (a j : Fin (n+1)) (ω : Clocks (n+1) 1)
    (hf : locallyFinite (fun _ => a) ω) (hw : ∀ p, 0 < ω p) (t : ℝ) :
    (entered a ω t j).ncard = stageCount (fun _ => a) t ω j +
      (cellsExited (fun _ => a) ω t j).ncard := by
  let st := fun _ : Fin 1 => a
  let A := cellsInStage st ω t j
  let B := cellsExited st ω t j
  have ha : A.Finite := (hf t).subset fun c hc =>
    le_trans (le_add_of_nonneg_right (elapsed_nonneg st hw c _)) hc.2.1
  have hb : B.Finite := (hf t).subset fun c hc =>
    le_trans (le_add_of_nonneg_right (elapsed_nonneg st hw c _)) hc.2
  have disj : Disjoint A B := Set.disjoint_left.mpr fun _ h h' => h.2.2.not_ge h'.2
  have eq : entered a ω t j = A ∪ B := by
    ext c
    constructor
    · rintro ⟨h,hentry⟩
      by_cases done : birthTime st ω c.1 c.2 + elapsed st ω c (j.val+1) ≤ t
      · exact Or.inr ⟨h,done⟩
      · exact Or.inl ⟨h,hentry,lt_of_not_ge done⟩
    · rintro (h|h)
      · exact ⟨h.1,h.2.1⟩
      · refine ⟨h.1,?_⟩
        have d := h.2
        rw [elapsed_succ st ω c j h.1] at d
        change birthTime st ω c.1 c.2 + elapsed st ω c j.val ≤ t
        linarith [hw (c,j)]
  rw [eq,Set.ncard_union_eq disj ha hb]
  rfl

private theorem initial_elapsed {n : ℕ} (a : Fin (n+1)) (ω : Clocks (n+1) 1) :
    elapsed (fun _ => a) ω (0,[]) a.val = 0 := by
  unfold elapsed
  exact Finset.sum_eq_zero fun j _ => if_neg (by simp [initialStage])

private theorem next_entries {n : ℕ} (a : Fin (n+1)) (j : Fin n) (ω : Clocks (n+1) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    entered a ω t j.succ = initialCell a j.succ ∪ cellsExited (fun _ => a) ω t j.castSucc := by
  ext ⟨k,l⟩
  obtain rfl : k = 0 := Subsingleton.elim _ _
  cases l with
  | nil =>
    by_cases h : a = j.succ
    · subst a
      simp [entered,initialCell,initialStage,birthTime]
      exact (initial_elapsed j.succ ω).trans_le ht
    · simp [entered,initialCell,cellsExited,initialStage,birthTime,h]
      have h' : a.val ≠ j.val+1 := fun e => h (Fin.ext e)
      intro _
      change a.val ≤ j.val+1 ↔ a.val ≤ j.val
      omega
  | cons b l => simp [entered,initialCell,cellsExited,initialStage,apply_ite]

private def daughter (b : Bool) (c : Cell 1) : Cell 1 := (c.1,b :: c.2)

private theorem daughters_disjoint (s : Set (Cell 1)) :
    Disjoint (daughter false '' s) (daughter true '' s) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,_,rfl⟩ ⟨y,_,eq⟩
  simp [daughter] at eq

private theorem first_entries {n : ℕ} (a : Fin (n+1)) (ω : Clocks (n+1) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    let D := cellsExited (fun _ => a) ω t (Fin.last n)
    entered a ω t 0 = initialCell a 0 ∪ (daughter false '' D ∪ daughter true '' D) := by
  dsimp only
  ext ⟨k,l⟩
  obtain rfl : k = 0 := Subsingleton.elim _ _
  cases l with
  | nil =>
    by_cases h : a = 0 <;> simp [entered,initialCell,cellsExited,initialStage,birthTime,
      elapsed,daughter,h,ht]
  | cons b l =>
    cases b <;> simp [entered,initialCell,cellsExited,initialStage,birthTime,elapsed,daughter,
      apply_ite,Fin.le_last] <;> rfl

private theorem disjoint_initial_next {n : ℕ} (a : Fin (n+1)) (j : Fin n) (ω : Clocks (n+1) 1)
    (t : ℝ) : Disjoint (initialCell a j.succ) (cellsExited (fun _ => a) ω t j.castSucc) := by
  by_cases h : a = j.succ
  · subst a
    simp [initialCell,cellsExited,initialStage]
  · simp [initialCell,h]

/-- Pathwise balance for a noninitial stage. Each entry is either the
initial founder or a completion of the preceding stage. -/
theorem stage_balance_next {n : ℕ} (a : Fin (n+1)) (j : Fin n) (ω : Clocks (n+1) 1)
    (hf : locallyFinite (fun _ => a) ω) (hw : ∀ p, 0 < ω p) {t : ℝ} (ht : 0 ≤ t) :
    stageCount (fun _ => a) t ω j.succ + (cellsExited (fun _ => a) ω t j.succ).ncard =
      (if a = j.succ then 1 else 0) + (cellsExited (fun _ => a) ω t j.castSucc).ncard := by
  have fi : (initialCell a j.succ).Finite := by by_cases h : a = j.succ <;> simp [initialCell,h]
  have fe : (cellsExited (fun _ => a) ω t j.castSucc).Finite := (hf t).subset fun c hc =>
    le_trans (le_add_of_nonneg_right (elapsed_nonneg _ hw c _)) hc.2
  rw [← entered_card a _ ω hf hw, next_entries _ _ _ ht,
    Set.ncard_union_eq (disjoint_initial_next ..) fi fe,initial_card]

/-- Each completion of the last stage produces two distinct daughters in
stage zero, including when a single stage describes the entire life cycle. -/
theorem stage_balance_first {n : ℕ} (a : Fin (n+1)) (ω : Clocks (n+1) 1)
    (hf : locallyFinite (fun _ => a) ω) (hw : ∀ p, 0 < ω p) {t : ℝ} (ht : 0 ≤ t) :
    stageCount (fun _ => a) t ω 0 + (cellsExited (fun _ => a) ω t 0).ncard =
      (if a = 0 then 1 else 0) + 2*(cellsExited (fun _ => a) ω t (Fin.last n)).ncard := by
  let D := cellsExited (fun _ => a) ω t (Fin.last n)
  have fin : D.Finite := (hf t).subset fun c hc =>
    le_trans (le_add_of_nonneg_right (elapsed_nonneg _ hw c _)) hc.2
  have fi : (initialCell a 0).Finite := by by_cases h : a = 0 <;> simp [initialCell,h]
  have disj : Disjoint (initialCell a 0) (daughter false '' D ∪ daughter true '' D) := by
    by_cases h : a = 0 <;> simp [initialCell,h,daughter]
  have inj (b : Bool) : Function.Injective (daughter b) := by
    rintro ⟨k,l⟩ ⟨k',l'⟩ h
    simpa [daughter] using h
  rw [← entered_card a _ ω hf hw,first_entries _ _ ht,Set.ncard_union_eq disj fi
    ((fin.image _).union (fin.image _)),Set.ncard_union_eq (daughters_disjoint D) (fin.image _) (fin.image _),
    Set.ncard_image_of_injective _ (inj false),Set.ncard_image_of_injective _ (inj true),initial_card,two_mul]

end StageGrowth
