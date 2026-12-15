import StageGrowth.BranchingMoment
import StageGrowth.CensoredClock

open Set

namespace StageGrowth

abbrev rootCell : Cell 1 := (0,[])

private theorem elapsed_mono' {n : ℕ} (a : Fin (n+1)) (ω : Clocks (n+1) 1)
    (pos : ∀ p, 0 < ω p) (j k : ℕ) (h : j ≤ k) :
    elapsed (fun _ => a) ω rootCell j ≤ elapsed (fun _ => a) ω rootCell k := by
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> first | exact le_rfl | exact (pos _).le | omega

private theorem root_elapsed_at {n : ℕ} (a : Fin (n+1)) (ω : Clocks (n+1) 1) :
    elapsed (fun _ => a) ω rootCell a.val = 0 := by
  unfold elapsed
  exact Finset.sum_eq_zero fun j _ => if_neg (by simp [initialStage])

theorem root_first_exit {n : ℕ} (a : Fin (n+1)) (ω : Clocks (n+1) 1) :
    elapsed (fun _ => a) ω rootCell (a.val+1) = ω (rootCell,a) := by
  rw [elapsed_succ _ _ _ a (by simp [initialStage]),root_elapsed_at,zero_add]

/-- Before the founder's first transition its coordinate is its initial weight. -/
theorem coordinate_before_first {n : ℕ} (a : Fin (n+1)) (ω : Clocks (n+1) 1)
    (pos : ∀ p, 0 < ω p) (ξ : Fin (n+1) → ℂ) {t : ℝ} (ht : 0 ≤ t) (h : t < ω (rootCell,a)) :
    countCoordinate (fun _ => a) ξ t ω = ξ a := by
  let st := fun _ : Fin 1 => a
  have early : t < founderLifetime a ω := by
    rw [← root_first_exit a ω] at h
    exact h.trans_le (elapsed_mono' a ω pos _ _ (by omega))
  have counts (j) : cellsInStage st ω t j = if j = a then {rootCell} else ∅ := by
    have sub := founder_only_before_division a ω pos t early j
    by_cases hj : j = a
    · subst j
      rw [if_pos rfl]
      apply Set.Subset.antisymm sub (singleton_subset_iff.mpr ?_)
      change a ≤ a ∧ 0 + elapsed st ω rootCell a.val ≤ t ∧ t < 0 + elapsed st ω rootCell (a.val+1)
      simpa only [st,root_elapsed_at,root_first_exit,zero_add,le_refl,true_and] using And.intro ht h
    · rw [if_neg hj]
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro c hc
      obtain rfl := Set.mem_singleton_iff.mp (sub hc)
      have aj : a ≤ j := hc.1
      have late := elapsed_mono' a ω pos (a.val+1) j.val (by omega)
      rw [root_first_exit] at late
      exact h.not_ge (late.trans (by simpa only [birthTime,zero_add] using hc.2.1))
  unfold countCoordinate
  change (∑ j, ξ j * ((cellsInStage st ω t j).ncard : ℂ)) = _
  rw [Finset.sum_eq_single a]
  · simp [counts]
  · intro j _ hj; simp [counts,hj]
  · simp

/-- A nondividing transition starts the next stage with the original
descendant clocks. Changing the spent clock has no effect after restart. -/
theorem counts_after_advance {n : ℕ} (a : Fin n) (ω η : Clocks (n+1) 1)
    (same : ∀ p, p ≠ (rootCell,a.castSucc) → η p = ω p)
    {t : ℝ} (ht : ω (rootCell,a.castSucc) ≤ t) (i : Fin (n+1)) :
    stageCount (fun _ => a.castSucc) t ω i =
      stageCount (fun _ => a.succ) (t-ω (rootCell,a.castSucc)) η i := by
  classical
  let st := fun _ : Fin 1 => a.castSucc
  let next := fun _ : Fin 1 => a.succ
  let x := ω (rootCell,a.castSucc)
  have root (j : ℕ) (hj : a.val < j) : elapsed st ω rootCell j = x + elapsed next η rootCell j := by
    have term (k : Fin (n+1)) : (if a.castSucc ≤ k ∧ k.val < j then ω (rootCell,k) else 0) =
        (if a.castSucc = k then x else 0) + (if a.succ ≤ k ∧ k.val < j then η (rootCell,k) else 0) := by
      by_cases eq : a.castSucc = k
      · subst k; simp [hj,x]
      · have hk := same (rootCell,k) (by simpa using Ne.symm eq)
        rw [hk]
        have hv : a.val ≠ k.val := fun e => eq (Fin.ext e)
        have succ : a.succ.val = a.val+1 := rfl
        have cast : a.castSucc.val = a.val := rfl
        have iff : a.castSucc ≤ k ↔ a.succ ≤ k := by omega
        simp only [eq,if_false,zero_add,iff]
    simpa [elapsed,st,next,initialStage,rootCell,Finset.sum_add_distrib] using
      Finset.sum_congr (rfl : (Finset.univ : Finset (Fin (n+1))) = _) (fun k _ => term k)
  have desc (b : Bool) (l : List Bool) (j : ℕ) :
      elapsed st ω (0,b::l) j = elapsed next η (0,b::l) j := by
    apply Finset.sum_congr rfl
    intro k _
    simp [initialStage,same ((0,b::l),k) (by simp [rootCell])]
  have born (b : Bool) (l : List Bool) : birthTime st ω 0 (b::l) = x + birthTime next η 0 (b::l) := by
    induction l generalizing b with
    | nil => simpa [birthTime,rootCell] using root (n+1) (by omega)
    | cons h l ih =>
      change birthTime st ω 0 (h::l) + elapsed st ω (0,h::l) _ = x + (birthTime next η 0 (h::l) + _)
      rw [ih h,desc,add_assoc]
  apply congrArg Set.ncard
  ext ⟨k,l⟩
  obtain rfl : k = 0 := Subsingleton.elim _ _
  have va : a.succ.val = a.val+1 := rfl
  have vc : a.castSucc.val = a.val := rfl
  cases l with
  | nil =>
    by_cases le : a.succ ≤ i
    · have h : a.val < i.val := by omega
      change (a.castSucc ≤ i ∧ 0 + elapsed st ω rootCell i.val ≤ t ∧ t < 0 + elapsed st ω rootCell (i.val+1)) ↔
        (a.succ ≤ i ∧ 0 + elapsed next η rootCell i.val ≤ t-x ∧ t-x < 0 + elapsed next η rootCell (i.val+1))
      rw [root _ h,root _ (by omega)]
      simp only [show a.castSucc ≤ i by omega,le,true_and,zero_add]
      constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
    · change (a.castSucc ≤ i ∧ _ ∧ _) ↔ (a.succ ≤ i ∧ _)
      simp only [le,false_and,iff_false]
      rintro ⟨lo,_,up⟩
      obtain rfl : i = a.castSucc := Fin.ext (by omega)
      exact ht.not_gt (by simpa only [birthTime,zero_add,root_first_exit] using up)
  | cons b l =>
    change (0 ≤ i ∧ birthTime st ω 0 (b::l) + elapsed st ω (0,b::l) i.val ≤ t ∧ t < birthTime st ω 0 (b::l) + elapsed st ω (0,b::l) (i.val+1)) ↔
      (0 ≤ i ∧ birthTime next η 0 (b::l) + elapsed next η (0,b::l) i.val ≤ t-x ∧ t-x < birthTime next η 0 (b::l) + elapsed next η (0,b::l) (i.val+1))
    simp only [Fin.zero_le,true_and,born,desc]
    constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith

end StageGrowth
