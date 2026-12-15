import StageGrowth.CensoredClock
import StageGrowth.MeanCounts

open MeasureTheory Set ProbabilityTheory
open scoped NNReal

namespace StageGrowth

abbrev StageClock (n f : ℕ) := Cell f × Fin (n+1)

noncomputable def entryTime {n f : ℕ} (start : Fin f → Fin (n+1)) (ω : Clocks (n+1) f)
    (p : StageClock n f) : ℝ := birthTime start ω p.1.1 p.1.2 + elapsed start ω p.1 p.2.val

def activeClocks {n f : ℕ} (start : Fin f → Fin (n+1)) (t : ℝ) (ω : Clocks (n+1) f) :
    Set (StageClock n f) := {p | p.1 ∈ cellsInStage start ω t p.2}

/-- Agreement of occupied cell labels, stages and their entry times through s. -/
private def SamePast {n f : ℕ} (start : Fin f → Fin (n+1)) (s : ℝ) (ω η : Clocks (n+1) f) :=
  ∀ t ≤ s, ∀ p, (p ∈ activeClocks start t ω ↔ p ∈ activeClocks start t η) ∧
    (p ∈ activeClocks start t ω → entryTime start ω p = entryTime start η p)

private theorem replace_active {n f : ℕ} (start : Fin f → Fin (n+1)) (s : ℝ)
    (I : Finset (StageClock n f)) {ω η : Clocks (n+1) f}
    (hw : ∀ p, 0 < ω p) (hη : ∀ p, 0 < η p)
    (same : ∀ p ∉ I, ω p = η p) (active : ∀ p ∈ I, p ∈ activeClocks start s ω)
    (late : ∀ p ∈ I, s < entryTime start ω p + η p) : SamePast start s ω η := by
  classical
  induction I using Finset.induction_on generalizing ω η with
  | empty =>
    have eq : ω = η := funext fun p => same p (by simp)
    subst η
    exact fun _ _ _ => ⟨Iff.rfl,fun _ => rfl⟩
  | @insert p I fresh ih =>
    let θ := Function.update ω p (η p)
    have other (q) (ne : q ≠ p) : ω q = θ q := (Function.update_of_ne ne ..).symm
    have pos (q) : 0 < θ q := by
      by_cases h : q = p
      · simpa [θ,h] using hη p
      · rw [← other q h]; exact hw q
    have ap := active p (Finset.mem_insert_self ..)
    have val : initialStage start p.1 ≤ p.2 := ap.1
    have entry : entryTime start ω p = entryTime start θ p :=
      stage_entry_eq_of_eq_except start p.1 p.2 other
    have before : SamePast start s ω θ := by
      intro t ht q
      apply active_agree_before_exit start hw pos p.1 p.2 val other s ap.2.2 _ t ht q.2 q.1
      rw [elapsed_succ start θ p.1 p.2 val,← add_assoc]
      change s < entryTime start θ p + θ p
      rw [← entry,show θ p = η p from Function.update_self ..]
      exact late p (Finset.mem_insert_self ..)
    have after : SamePast start s θ η := by
      apply ih pos hη
      · intro q hq
        by_cases eq : q = p
        · simp [eq,θ]
        · exact (other q eq).symm.trans (same q (by simp [eq,hq]))
      · exact fun q hq => (before s le_rfl q).1.mp (active q (Finset.mem_insert_of_mem hq))
      · intro q hq
        rw [← (before s le_rfl q).2 (active q (Finset.mem_insert_of_mem hq))]
        exact late q (Finset.mem_insert_of_mem hq)
    exact fun t ht q => ⟨(before t ht q).1.trans (after t ht q).1,fun occ =>
      ((before t ht q).2 occ).trans ((after t ht q).2 ((before t ht q).1.mp occ))⟩

noncomputable def freezeActive {n f : ℕ} (A : Finset (StageClock n f)) (s : ℝ≥0)
    (ω : Clocks (n+1) f) : Clocks (n+1) f := fun p => if p ∈ A then (s:ℝ)+1 else ω p

theorem measurable_freezeActive {n f : ℕ} (A : Finset (StageClock n f)) (s : ℝ≥0) :
    Measurable (freezeActive A s) := by
  apply measurable_pi_lambda
  intro p
  by_cases hp : p ∈ A <;> simp [freezeActive,hp,measurable_pi_apply]

private theorem past_event {n f : ℕ} (start : Fin f → Fin (n+1)) (s : ℝ≥0)
    {E : Set (Clocks (n+1) f)} (obs : MeasurableSet[countFiltration start s] E)
    {ω η : Clocks (n+1) f} (h : SamePast start s ω η) : ω ∈ E ↔ η ∈ E := by
  apply history_event_congr start obs
  intro t ht
  funext i
  exact congrArg Set.ncard (Set.ext fun c => (h t ht (c,i)).1)

theorem measurable_active_configuration {n f : ℕ} (start : Fin f → Fin (n+1)) (s : ℝ)
    (A : Finset (StageClock n f)) : MeasurableSet {ω | activeClocks start s ω = A} := by
  have occ (p : StageClock n f) : MeasurableSet {ω | p ∈ activeClocks start s ω} :=
    (cell_occupied_meas start p.2 p.1).preimage measurable_prodMk_left
  have single (p : StageClock n f) : MeasurableSet {ω | p ∈ activeClocks start s ω ↔ p ∈ A} := by
    by_cases h : p ∈ A
    · simpa only [h,iff_true] using occ p
    · simpa only [h,iff_false] using (occ p).compl
  simp only [Set.ext_iff,Finset.mem_coe,Set.setOf_forall]
  exact MeasurableSet.iInter single

/-- On a fixed active configuration, freeze the active durations beyond s.
A history event is recovered exactly by requiring each original clock to
exceed its age. Its residual time is that original duration minus this age. -/
theorem freeze_history {n f : ℕ} (start : Fin f → Fin (n+1)) (s : ℝ≥0)
    (A : Finset (StageClock n f)) {E : Set (Clocks (n+1) f)} (obs : MeasurableSet[countFiltration start s] E)
    (ω : Clocks (n+1) f) (hw : ∀ p, 0 < ω p) :
    let η := freezeActive A s ω
    (ω ∈ E ∧ activeClocks start s ω = A) ↔
      (η ∈ E ∧ activeClocks start s η = A) ∧
      ∀ p ∈ A, (s:ℝ) - entryTime start η p < ω p := by
  let η := freezeActive A s ω
  have same (p) (hp : p ∉ A) : ω p = η p := by simp [η,freezeActive,hp]
  have pos (p) : 0 < η p := by
    by_cases hp : p ∈ A
    · simp [η,freezeActive,hp]; positivity
    · rw [← same p hp]; exact hw _
  have cfg {x y : Clocks (n+1) f} (h : SamePast start s x y) :
      activeClocks start s x = activeClocks start s y := Set.ext fun p => (h s le_rfl p).1
  constructor
  · rintro ⟨he,ha⟩
    have occ (p) (hp : p ∈ A) : p ∈ activeClocks start s ω := by rwa [ha]
    have h : SamePast start s ω η := by
      apply replace_active start s A hw pos same occ
      intro p hp
      have en : 0 ≤ entryTime start ω p := add_nonneg (birth_nonneg start hw ..) (elapsed_nonneg start hw ..)
      simp only [η,freezeActive,if_pos hp]
      linarith
    refine ⟨⟨(past_event start s obs h).mp he,(cfg h).symm.trans ha⟩,?_⟩
    intro p hp
    rw [← (h s le_rfl p).2 (occ p hp)]
    have exit := (occ p hp).2.2
    rw [elapsed_succ start ω p.1 p.2 (occ p hp).1,← add_assoc] at exit
    exact sub_lt_iff_lt_add'.mpr exit
  · rintro ⟨⟨he,ha⟩,late⟩
    have h := replace_active start s A pos hw (fun p hp => (same p hp).symm)
      (fun p hp => by rwa [ha]) (fun p hp => sub_lt_iff_lt_add'.mp (late p hp))
    exact ⟨(past_event start s obs h).mp he,(cfg h).symm.trans ha⟩

theorem active_entry_frozen {n f : ℕ} (start : Fin f → Fin (n+1)) (s : ℝ≥0)
    (A : Finset (StageClock n f)) (ω : Clocks (n+1) f) (hw : ∀ p, 0 < ω p)
    (ha : activeClocks start s ω = A) (p : A) :
    entryTime start ω p = entryTime start (freezeActive A s ω) p := by
  have occ (q) (hq : q ∈ A) : q ∈ activeClocks start s ω := by rwa [ha]
  have pos (q) : 0 < freezeActive A s ω q := by
    by_cases h : q ∈ A
    · simp only [freezeActive,if_pos h]; positivity
    · simpa [freezeActive,h] using hw q
  apply (replace_active start s A hw pos (fun q h => by simp [freezeActive,h]) occ _ s le_rfl p).2 (occ _ p.property)
  intro q h
  simp only [freezeActive,if_pos h]
  have en : 0 ≤ entryTime start ω q := add_nonneg (birth_nonneg start hw ..) (elapsed_nonneg start hw ..)
  linarith

end StageGrowth
