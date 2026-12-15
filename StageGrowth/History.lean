import StageGrowth.StageFlux
import Mathlib.Probability.Process.Adapted

open MeasureTheory Set
open scoped NNReal

namespace StageGrowth

private theorem counts_stronglyMeasurable {n f : ℕ} (start : Fin f → Fin (n+1)) (t : ℝ≥0) :
    StronglyMeasurable (stageCount start (t:ℝ)) :=
  (measurable_pi_lambda _ fun i => stageCount_measurable start t i).stronglyMeasurable

/-- Natural filtration of the full vector of stage counts. At time s it
contains observations of these counts up to and including s. -/
noncomputable def countFiltration {n f : ℕ} (start : Fin f → Fin (n+1)) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Clocks (n+1) f)) :=
  Filtration.natural (fun (t : ℝ≥0) => stageCount start (t:ℝ)) (counts_stronglyMeasurable start)

theorem counts_adapted {n f : ℕ} (start : Fin f → Fin (n+1)) :
    StronglyAdapted (countFiltration start) (fun (t : ℝ≥0) => stageCount start (t:ℝ)) :=
  Filtration.stronglyAdapted_natural (counts_stronglyMeasurable start)

private theorem elapsed_agrees {n f : ℕ} (start : Fin f → Fin (n+1))
    (ω η : Clocks (n+1) f) (c : Cell f) (j : ℕ)
    (h : ∀ i : Fin (n+1), initialStage start c ≤ i → i.val < j → ω (c,i) = η (c,i)) :
    elapsed start ω c j = elapsed start η c j := by
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hc <;> first | exact h i hc.1 hc.2 | rfl

/-- Changing only a stage clock whose completion occurs after s under both
assignments cannot change observations made by time s. This uses the
half-open stage intervals also at exact division times. -/
theorem active_agree_before_exit {n f : ℕ} (start : Fin f → Fin (n+1))
    {ω η : Clocks (n+1) f} (hw : ∀ p, 0 < ω p) (hη : ∀ p, 0 < η p)
    (c : Cell f) (i : Fin (n+1)) (valid : initialStage start c ≤ i)
    (same : ∀ p, p ≠ (c,i) → ω p = η p) (s : ℝ)
    (futureW : s < birthTime start ω c.1 c.2 + elapsed start ω c (i.val+1))
    (futureH : s < birthTime start η c.1 c.2 + elapsed start η c (i.val+1)) :
    ∀ t ≤ s, ∀ j d,
      (d ∈ cellsInStage start ω t j ↔ d ∈ cellsInStage start η t j) ∧
        (d ∈ cellsInStage start ω t j →
          birthTime start ω d.1 d.2 + elapsed start ω d j.val =
          birthTime start η d.1 d.2 + elapsed start η d j.val) := by
  have other (d : Cell f) (hd : d ≠ c) (k) : elapsed start ω d k = elapsed start η d k :=
    elapsed_agrees start ω η d k (fun j _ _ => same _ (fun h => hd (congrArg Prod.fst h)))
  have early (k : ℕ) (hk : k ≤ i.val) : elapsed start ω c k = elapsed start η c k :=
    elapsed_agrees start ω η c k (fun j _ hj => same _ (fun h => by
      have eq : j.val = i.val := congrArg Fin.val (congrArg Prod.snd h)
      omega))
  have mono {w : Clocks (n+1) f} (positive : ∀ p, 0 < w p) (d : Cell f) {j k : ℕ}
      (hjk : j ≤ k) : elapsed start w d j ≤ elapsed start w d k := by
    apply Finset.sum_le_sum
    intro l _
    split_ifs <;> first | exact le_rfl | exact (positive _).le | omega
  have birth (k : Fin f) (l : List Bool) :
      birthTime start ω k l = birthTime start η k l ∨
      s < birthTime start ω k l ∧ s < birthTime start η k l := by
    induction l with
    | nil => exact Or.inl rfl
    | cons b l ih =>
      change _ = _ ∨ s < birthTime start ω k l + elapsed start ω (k,l) (n+1) ∧
        s < birthTime start η k l + elapsed start η (k,l) (n+1)
      by_cases hp : (k,l) = c
      · obtain rfl := hp
        exact Or.inr ⟨futureW.trans_le (add_le_add_right (mono hw (k,l) (j := i.val+1) (k := n+1) (by omega)) _),
          futureH.trans_le (add_le_add_right (mono hη (k,l) (j := i.val+1) (k := n+1) (by omega)) _)⟩
      · rcases ih with eq | ⟨w,h⟩
        · exact Or.inl (congrArg₂ (·+·) eq (other _ hp _))
        · exact Or.inr ⟨lt_add_of_lt_of_nonneg w (elapsed_nonneg start hw ..),
            lt_add_of_lt_of_nonneg h (elapsed_nonneg start hη ..)⟩
  intro t ht j d
  simp only [cellsInStage,Set.mem_setOf_eq]
  rcases birth d.1 d.2 with eq | ⟨w,h⟩
  · by_cases hd : d = c
    · subst d
      rcases lt_trichotomy j i with before | rfl | after
      · simp only [eq,early j.val (by omega),early (j.val+1) (by omega),iff_self,implies_true,and_self]
      · simp only [ht.trans_lt futureW,ht.trans_lt futureH,and_true]
        simp [early j.val le_rfl,eq]
      · have failW := ht.trans_lt (futureW.trans_le (add_le_add_right (mono hw c (j := i.val+1)
            (k := j.val) (by omega)) _))
        have failH := ht.trans_lt (futureH.trans_le (add_le_add_right (mono hη c (j := i.val+1)
            (k := j.val) (by omega)) _))
        simp [not_le.mpr failW,not_le.mpr failH]
    · simp [eq,other d hd j.val,other d hd (j.val+1)]
  · have fw := ht.trans_lt (lt_add_of_lt_of_nonneg w (elapsed_nonneg start hw d j.val))
    have fh := ht.trans_lt (lt_add_of_lt_of_nonneg h (elapsed_nonneg start hη d j.val))
    simp [not_le.mpr fw,not_le.mpr fh]

/-- Delaying a clock still running at s preserves all observed counts through s. -/
theorem counts_agree_before_exit {n f : ℕ} (start : Fin f → Fin (n+1))
    {ω η : Clocks (n+1) f} (hw : ∀ p, 0 < ω p) (hη : ∀ p, 0 < η p)
    (c : Cell f) (i : Fin (n+1)) (valid : initialStage start c ≤ i)
    (same : ∀ p, p ≠ (c,i) → ω p = η p) (s : ℝ)
    (futureW : s < birthTime start ω c.1 c.2 + elapsed start ω c (i.val+1))
    (futureH : s < birthTime start η c.1 c.2 + elapsed start η c (i.val+1)) :
    ∀ t ≤ s, stageCount start t ω = stageCount start t η := by
  intro t ht
  funext j
  apply congrArg Set.ncard
  exact Set.ext fun d => (active_agree_before_exit start hw hη c i valid same s futureW futureH t ht j d).1

/-- Every event observable at time s has the same truth value on two
sample paths with the same stage-count history through s. -/
theorem history_event_congr {n f : ℕ} (start : Fin f → Fin (n+1)) {s : ℝ≥0}
    {E : Set (Clocks (n+1) f)} (meas : MeasurableSet[countFiltration start s] E)
    {ω η : Clocks (n+1) f} (same : ∀ t : ℝ≥0, t ≤ s → stageCount start t ω = stageCount start t η) :
    ω ∈ E ↔ η ∈ E := by
  rw [countFiltration,Filtration.natural_eq_comap] at meas
  obtain ⟨U,_,rfl⟩ := meas
  have e : (fun t : Iic s => stageCount start (t.val:ℝ) ω) =
      fun t : Iic s => stageCount start (t.val:ℝ) η := funext fun t => same t t.property
  exact iff_of_eq (congrArg (· ∈ U) e)

end StageGrowth
