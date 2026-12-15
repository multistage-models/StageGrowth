import StageGrowth.Founders

open MeasureTheory ProbabilityTheory Set

namespace StageGrowth

/-- Identify a cell in one of the two daughters' trees with its label in
the original tree. The oldest daughter choice is at the end of the list. -/
def daughterCell (c : Cell 2) : Cell 1 := (0,c.2 ++ [finTwoEquiv c.1])

private theorem daughter_injective : Function.Injective daughterCell := by
  rintro ⟨k,l⟩ ⟨j,w⟩ h
  have eq := congrArg (fun c : Cell 1 => c.2.reverse) h
  simp [daughterCell] at eq
  exact Prod.ext eq.1 eq.2

def daughterClocks {m : ℕ} (ω : Clocks m 1) : Clocks m 2 :=
  fun p => ω (daughterCell p.1,p.2)

/-- After the founder divides, its two daughters have the joint clock law
of two new founders. In particular their descendant trees are independent. -/
theorem daughterClocks_law {m : ℕ} (r : Fin m → ℝ) (hr : ∀ i, 0 < r i) :
    (clockLaw 1 r hr).map daughterClocks = clockLaw 2 r hr := by
  letI (p : Cell 1 × Fin m) : IsProbabilityMeasure (expMeasure (r p.2)) :=
    isProbabilityMeasure_expMeasure (hr _)
  apply Measure.map_infinitePi_infinitePi_of_inj (P := fun p : Cell 1 × Fin m => expMeasure (r p.2))
    (f := fun p : Cell 2 × Fin m => (daughterCell p.1,p.2))
  rintro ⟨c,i⟩ ⟨d,j⟩ h
  exact Prod.ext (daughter_injective (congrArg Prod.fst h)) (congrArg (fun p : Cell 1 × Fin m => p.2) h)

/-- The founder's entire vector of waiting times is independent of every
clock used by either daughter or her descendants. -/
theorem founder_daughters_independent {m : ℕ} (r : Fin m → ℝ) (hr : ∀ i, 0 < r i) :
    IndepFun (fun ω : Clocks m 1 => fun i : Fin m => ω ((0,[]),i))
      daughterClocks (clockLaw 1 r hr) := by
  let M (p : Cell 1 × Fin m) := MeasurableSpace.comap (fun ω : Clocks m 1 => ω p) inferInstance
  let S := {p : Cell 1 × Fin m | p.1.2 = []}
  have ind : iIndep M (clockLaw 1 r hr) := clocks_independent r hr
  have sep := indep_iSup_of_disjoint (fun p => (measurable_pi_apply p).comap_le) ind
    (disjoint_compl_right (α := Set (Cell 1 × Fin m)) (a := S))
  apply indep_of_indep_of_le_left (indep_of_indep_of_le_right sep ?_)
  · apply Measurable.comap_le
    refine @measurable_pi_lambda _ _ _ (⨆ p ∈ S, M p) _ _ ?_
    intro i
    exact measurable_iff_comap_le.mpr (le_iSup_of_le ((0,[]),i)
      (le_iSup_of_le (show ((0,[]),i) ∈ S from rfl) le_rfl))
  · apply Measurable.comap_le
    refine @measurable_pi_lambda _ _ _ (⨆ p ∈ Sᶜ, M p) _ _ ?_
    intro p
    have mem : (daughterCell p.1,p.2) ∈ Sᶜ := by simp [S,daughterCell]
    exact measurable_iff_comap_le.mpr (le_iSup_of_le (daughterCell p.1,p.2)
      (le_iSup_of_le mem le_rfl))

/-- The founder's residence time from its initial stage until division. -/
noncomputable def founderLifetime {n : ℕ} (a : Fin (n+1)) (ω : Clocks (n+1) 1) :=
  elapsed (fun _ => a) ω (0,[]) (n+1)

theorem lifetime_daughters_independent {n : ℕ} (a : Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) :
    IndepFun (founderLifetime a) daughterClocks (clockLaw 1 r hr) := by
  let F (z : Fin (n+1) → ℝ) := ∑ i, if a ≤ i then z i else 0
  have me : Measurable F := by
    apply Finset.measurable_fun_sum
    intro i _
    by_cases h : a ≤ i <;> simp [h,measurable_pi_apply]
  have eq : founderLifetime a = F ∘ (fun ω : Clocks (n+1) 1 => fun i => ω ((0,[]),i)) := by
    funext ω
    simp [F,founderLifetime,elapsed,initialStage,Fin.is_le]
  rw [eq]
  exact (founder_daughters_independent r hr).comp me measurable_id

private theorem daughter_elapsed {n : ℕ} (a : Fin (n+1)) (ω : Clocks (n+1) 1)
    (c : Cell 2) (j : ℕ) : elapsed (fun _ => a) ω (daughterCell c) j =
      elapsed (fun _ => 0) (daughterClocks ω) c j := by
  simp [elapsed,initialStage,daughterCell,daughterClocks]

private theorem daughter_birth {n : ℕ} (a : Fin (n+1)) (ω : Clocks (n+1) 1)
    (k : Fin 2) (l : List Bool) :
    birthTime (fun _ => a) ω 0 (l ++ [finTwoEquiv k]) = founderLifetime a ω +
      birthTime (fun _ => 0) (daughterClocks ω) k l := by
  induction l with
  | nil => simp [birthTime,founderLifetime]
  | cons b l ih =>
    change birthTime (fun _ => a) ω 0 (l ++ [finTwoEquiv k]) +
      elapsed (fun _ => a) ω (daughterCell (k,l)) (n+1) = _
    rw [ih,daughter_elapsed]
    simp [birthTime,add_assoc]

/-- At division and at every later time, the founder's counts are exactly
those of the two daughter trees run for the time elapsed since division. -/
theorem stageCount_after_division {n : ℕ} (a : Fin (n+1)) (ω : Clocks (n+1) 1)
    (pos : ∀ p, 0 < ω p) (t : ℝ) (ht : founderLifetime a ω ≤ t) (i : Fin (n+1)) :
    stageCount (fun _ => a) t ω i =
      stageCount (fun _ => 0) (t - founderLifetime a ω) (daughterClocks ω) i := by
  change (cellsInStage (fun _ => a) ω t i).ncard = _
  let sub := cellsInStage (fun _ => 0) (daughterClocks ω) (t-founderLifetime a ω) i
  have mem (c : Cell 2) : daughterCell c ∈ cellsInStage (fun _ => a) ω t i ↔ c ∈ sub := by
    rcases c with ⟨k,l⟩
    simp only [sub,cellsInStage,mem_setOf_eq,daughter_elapsed]
    change (_ ∧ birthTime (fun _ => a) ω 0 (l ++ [finTwoEquiv k]) + _ ≤ t ∧
      t < birthTime (fun _ => a) ω 0 (l ++ [finTwoEquiv k]) + _) ↔ _
    rw [daughter_birth]
    simp [initialStage,daughterCell]
    constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
  have eq : cellsInStage (fun _ => a) ω t i = daughterCell '' sub := by
    ext c
    constructor
    · intro hc
      obtain ⟨k,l⟩ := c
      obtain rfl : k = 0 := Subsingleton.elim _ _
      induction l using List.reverseRecOn with
      | nil =>
        have le : elapsed (fun _ => a) ω (0,[]) (i.val+1) ≤ founderLifetime a ω := by
          apply Finset.sum_le_sum
          intro j _
          by_cases h : initialStage (fun _ : Fin 1 => a) (0,[]) ≤ j ∧ j.val < i.val+1
          · simp [h, Fin.is_le]
          · simp only [if_neg h]
            split_ifs <;> first | exact (pos _).le | rfl
        exact False.elim ((not_lt_of_ge (le.trans ht)) (by simpa [birthTime] using hc.2.2))
      | append_singleton l b _ =>
        let d : Cell 2 := (finTwoEquiv.symm b,l)
        have h : daughterCell d = (0,l ++ [b]) := by simp [d,daughterCell]
        exact ⟨d,(mem d).mp (h ▸ hc),h⟩
    · rintro ⟨d,hd,rfl⟩
      exact (mem d).mpr hd
  rw [eq,Set.ncard_image_of_injective _ daughter_injective]
  rfl

end StageGrowth
