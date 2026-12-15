import StageGrowth.ResidualLaw

open Set
open scoped NNReal

namespace StageGrowth

private def valid {n f : ℕ} (st : Fin f → Fin (n+1)) (p : StageClock n f) : Prop :=
  initialStage st p.1 ≤ p.2

private noncomputable def exitTime {n f : ℕ} (st : Fin f → Fin (n+1)) (ω : Clocks (n+1) f)
    (p : StageClock n f) := entryTime st ω p + ω p

private theorem active_iff {n f : ℕ} (st : Fin f → Fin (n+1)) (ω : Clocks (n+1) f)
    (t : ℝ) (p : StageClock n f) :
    p ∈ activeClocks st t ω ↔ valid st p ∧ entryTime st ω p ≤ t ∧ t < exitTime st ω p := by
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  apply and_congr_right; intro v
  rw [elapsed_succ st ω p.1 p.2 v]
  simp [exitTime,entryTime,add_assoc]

private def children {n f : ℕ} (p : StageClock n f) : Finset (StageClock n f) :=
  Fin.lastCases {((p.1.1,false :: p.1.2),0),((p.1.1,true :: p.1.2),0)}
    (fun j => {(p.1,j.succ)}) p.2

private theorem child_times {n f : ℕ} (st : Fin f → Fin (n+1)) (ω : Clocks (n+1) f)
    {p q : StageClock n f} (v : valid st p) (h : q ∈ children p) :
    valid st q ∧ entryTime st ω q = exitTime st ω p := by
  obtain ⟨c,i⟩ := p
  induction i using Fin.lastCases with
  | last =>
    simp [children] at h
    rcases h with rfl | rfl <;> constructor
    all_goals first | simp [valid,initialStage] |
      simp [entryTime,exitTime,birthTime,
        show ∀ (c' : Cell f), elapsed st ω c' 0 = 0 by intro c'; simp [elapsed],add_assoc]; exact elapsed_succ st ω c (Fin.last n) v
  | cast j =>
    simp [children] at h
    subst q
    exact ⟨le_trans v (Fin.castSucc_le_succ j),by simp [entryTime,exitTime,add_assoc]; exact elapsed_succ st ω c j.castSucc v⟩

private theorem predecessor {n f : ℕ} (st : Fin f → Fin (n+1)) (ω : Clocks (n+1) f)
    (q : StageClock n f) (vq : valid st q) :
    entryTime st ω q = 0 ∨ ∃ p, valid st p ∧ q ∈ children p := by
  classical
  obtain ⟨⟨k,l⟩,j⟩ := q
  by_cases first : initialStage st (k,l) = j
  · subst j
    cases l with
    | nil =>
      left
      simp only [entryTime,birthTime,zero_add,elapsed]
      exact Finset.sum_eq_zero fun j _ => if_neg (by omega)
    | cons b l =>
      right
      refine ⟨((k,l),Fin.last n),Fin.le_last _,?_⟩
      cases b <;> simp [children,initialStage]
  · have lt : initialStage st (k,l) < j := lt_of_le_of_ne vq first
    induction j using Fin.cases with
    | zero => exact False.elim ((not_lt_of_ge (Fin.zero_le _)) lt)
    | succ i =>
      right
      exact ⟨((k,l),i.castSucc),by change _ ≤ i.castSucc; exact Fin.le_castSucc_iff.mpr lt,by simp [children]⟩

/-- An occupied stage has positive duration. Following immediate predecessors
of an entry after s reaches a stage that was already active at s. -/
private theorem ancestor_active {n f : ℕ} (st : Fin f → Fin (n+1)) (ω : Clocks (n+1) f)
    (pos : ∀ p, 0 < ω p) (s : ℝ≥0) (q : StageClock n f) (vq : valid st q) (later : s < entryTime st ω q) :
    ∃ p ∈ activeClocks st s ω, exitTime st ω p ≤ entryTime st ω q := by
  obtain h | ⟨p,vp,hp⟩ := predecessor st ω q vq
  · linarith [s.coe_nonneg]
  have e := (child_times st ω vp hp).2
  by_cases early : entryTime st ω p ≤ s
  · exact ⟨p,(active_iff ..).2 ⟨vp,early,e ▸ later⟩,e.ge⟩
  · obtain ⟨a,ha,le⟩ := ancestor_active st ω pos s p vp (lt_of_not_ge early)
    exact ⟨a,ha,le.trans (by rw [e]; exact le_add_of_nonneg_right (pos p).le)⟩
termination_by q.1.2.length * (n+1) + q.2.val
decreasing_by
  obtain ⟨⟨k,l⟩,j⟩ := p
  induction j using Fin.lastCases with
  | last =>
    simp [children] at hp
    rcases hp with rfl | rfl <;> simp [Nat.succ_mul]
  | cast i =>
    simp [children] at hp
    subst q
    simp

/-- Up to and including the first expiration, a stage is occupied
exactly while its old clock runs, or from the instant its predecessor expires. -/
private theorem active_until {n f : ℕ} (st : Fin f → Fin (n+1)) (ω : Clocks (n+1) f)
    (pos : ∀ p, 0 < ω p) (s : ℝ≥0) (p : StageClock n f) (hp : p ∈ activeClocks st s ω)
    (win : ∀ a ∈ activeClocks st s ω, a ≠ p → exitTime st ω p < exitTime st ω a)
    {t : ℝ} (hs : s ≤ t) (ht : t ≤ exitTime st ω p) (q : StageClock n f) :
    q ∈ activeClocks st t ω ↔
      (q ∈ activeClocks st s ω ∧ (q ≠ p ∨ t < exitTime st ω p)) ∨
      (t = exitTime st ω p ∧ q ∈ children p) := by
  have minExit (a) (ha : a ∈ activeClocks st s ω) : exitTime st ω p ≤ exitTime st ω a := by
    by_cases h : a = p
    · simp [h]
    · exact (win a ha h).le
  have noEarly (a) (va : valid st a) (lt : s < entryTime st ω a) :
      exitTime st ω p ≤ entryTime st ω a := by
    obtain ⟨b,hb,le⟩ := ancestor_active st ω pos s a va lt
    exact (minExit b hb).trans le
  have pv := ((active_iff ..).mp hp).1
  constructor
  · intro h
    obtain ⟨v,e,l⟩ := (active_iff ..).mp h
    by_cases early : entryTime st ω q ≤ s
    · left
      exact ⟨(active_iff ..).mpr ⟨v,early,hs.trans_lt l⟩,or_iff_not_imp_left.mpr fun eq => by
        have eq' : q = p := not_ne_iff.mp eq
        rwa [eq'] at l⟩
    · right
      have late := lt_of_not_ge early
      have eq := le_antisymm (e.trans ht) (noEarly q v late)
      obtain zero | ⟨a,va,child⟩ := predecessor st ω q v
      · linarith [s.coe_nonneg]
      have ea := (child_times st ω va child).2
      have was : entryTime st ω a ≤ s := by
        by_contra! h
        have le := noEarly a va h
        have strict : entryTime st ω a < exitTime st ω a := lt_add_of_pos_right _ (pos a)
        linarith
      have ha := (active_iff ..).mpr ⟨va,was,ea ▸ late⟩
      have same : a = p := by
        by_contra h
        linarith [win a ha h]
      exact ⟨ht.antisymm (eq ▸ e),same ▸ child⟩
  · rintro (⟨old,diff⟩ | ⟨rfl,child⟩)
    · obtain ⟨v,e,_⟩ := (active_iff ..).mp old
      refine (active_iff ..).mpr ⟨v,e.trans hs,?_⟩
      rcases diff with ne | lt
      · exact ht.trans_lt (win q old ne)
      · exact lt.trans_le (minExit q old)
    · obtain ⟨v,e⟩ := child_times st ω pv child
      exact (active_iff ..).mpr ⟨v,e.le,by rw [← e]; exact lt_add_of_pos_right _ (pos q)⟩

private def childCells {n f : ℕ} (p : StageClock n f) (j : Fin (n+1)) : Finset (Cell f) :=
  Fin.lastCases (if j = 0 then {(p.1.1,false :: p.1.2),(p.1.1,true :: p.1.2)} else ∅)
    (fun i => if j = i.succ then {p.1} else ∅) p.2

private theorem mem_childCells {n f : ℕ} (p : StageClock n f) (j : Fin (n+1)) (c : Cell f) :
    c ∈ childCells p j ↔ (c,j) ∈ children p := by
  obtain ⟨a,i⟩ := p
  induction i using Fin.lastCases with
  | last => by_cases h : j = 0 <;> simp [childCells,children,h,Prod.ext_iff]
  | cast i => by_cases h : j = i.succ <;> simp [childCells,children,h,Prod.ext_iff]

private theorem childCells_card {n f : ℕ} (p : StageClock n f) (j : Fin (n+1)) :
    (childCells p j).card = offspringMatrix ℕ n p.2 j := by
  obtain ⟨a,i⟩ := p
  induction i using Fin.lastCases with
  | last => by_cases h : j = 0 <;> simp [childCells,offspringMatrix,h,eq_comm]
  | cast i => by_cases h : j = i.succ <;> simp [childCells,offspringMatrix,h]

theorem afterReaction_ne {n : ℕ} (x : Counts n) (i : Fin (n+1)) :
    afterReaction x i ≠ x := by
  intro eq
  induction i using Fin.lastCases with
  | last =>
    have h := congrFun eq 0
    simp only [afterReaction,offspringMatrix,Fin.lastCases_last,Pi.add_apply,Pi.sub_apply,
      Pi.single_eq_same] at h
    by_cases hz : (Fin.last n) = 0
    · rw [hz,Pi.single_eq_same] at h; omega
    · rw [Pi.single_eq_of_ne (Ne.symm hz)] at h; omega
  | cast j =>
    have h := congrFun eq j.succ
    have ne : j.succ ≠ j.castSucc := by intro he; have := congrArg Fin.val he; simp at this
    simp [afterReaction,offspringMatrix,Pi.single_eq_of_ne ne] at h

/-- At the first expiration the stage counts make exactly the CRN transition.
They remain constant throughout the preceding half-open interval. -/
theorem counts_at_next_reaction {n f : ℕ} (st : Fin f → Fin (n+1)) (s : ℝ≥0)
    (ω : Clocks (n+1) f) (pos : ∀ p, 0 < ω p) (finite : locallyFinite st ω)
    (p : StageClock n f) (hp : p ∈ activeClocks st s ω)
    (first : ∀ a ∈ activeClocks st s ω, a ≠ p → residualTime st s p ω < residualTime st s a ω) :
    let T := (s:ℝ) + residualTime st s p ω
    (∀ t ∈ Ico (s:ℝ) T, stageCount st t ω = stageCount st s ω) ∧
      stageCount st T ω = afterReaction (stageCount st s ω) p.2 := by
  classical
  have T : (s:ℝ) + residualTime st s p ω = exitTime st ω p := by unfold residualTime exitTime; ring
  dsimp only
  rw [T]
  have win (a) (ha : a ∈ activeClocks st s ω) (ne : a ≠ p) : exitTime st ω p < exitTime st ω a := by
    have := first a ha ne; unfold residualTime at this; unfold exitTime; linarith
  have later := ((active_iff ..).mp hp).2.2
  constructor
  · intro t h
    funext j
    apply congrArg Set.ncard
    ext c
    simpa [h.2,h.2.ne] using active_until st ω pos s p hp win h.1 h.2.le (c,j)
  · funext j
    let C := cellsInStage st ω s j
    let D : Set (Cell f) := if j = p.2 then C \ {p.1} else C
    let K := childCells p j
    have fin : C.Finite := (finite s).subset fun c hc =>
      le_trans (le_add_of_nonneg_right (elapsed_nonneg st pos c _)) hc.2.1
    have md (c : Cell f) : c ∈ D ↔ (c,j) ∈ activeClocks st s ω ∧ (c,j) ≠ p := by
      obtain ⟨a,i⟩ := p
      by_cases h : j = i <;> simp [D,C,h,activeClocks,Prod.ext_iff]
    have eq : cellsInStage st ω (exitTime st ω p) j = D ∪ (K : Set (Cell f)) := by
      ext c
      simpa only [Set.mem_union,md,K,Finset.mem_coe,mem_childCells,lt_self_iff_false,or_false,
        true_and,eq_self] using active_until st ω pos s p hp win later.le le_rfl (c,j)
    have disj : Disjoint D (K : Set (Cell f)) := by
      apply Set.disjoint_left.mpr
      intro c hd hk
      have e := (child_times st ω ((active_iff ..).mp hp).1 ((mem_childCells ..).mp hk)).2
      have le := ((active_iff ..).mp ((md c).mp hd).1).2.1
      linarith
    have dfin : D.Finite := by dsimp [D]; split <;> first | exact fin.diff | exact fin
    change (cellsInStage st ω _ j).ncard = (C.ncard - (Pi.single p.2 1 : Counts n) j) + _
    rw [eq,Set.ncard_union_eq disj dfin K.finite_toSet,Set.ncard_coe_finset,childCells_card]
    congr 1
    by_cases same : j = p.2
    · subst j
      simp only [D,if_pos rfl,Pi.single_eq_same]
      exact Set.ncard_diff_singleton_of_mem hp
    · simp [D,same]

end StageGrowth
