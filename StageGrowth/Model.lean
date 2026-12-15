import StageGrowth.Generator
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Tactic

/-! # The multistage cell-division model (Section 2)

Read the count transitions first, then the branching-process construction.
With n+1 stages, Fin (n+1) represents the paper's indices 1 through n+1.
Index 0 is the first stage. A population is a vector of natural counts.
The matrix generator acts on column observables and has parent types in rows.
-/

open MeasureTheory ProbabilityTheory

namespace StageGrowth

/-- Section 2 parameters. An index of 0 for n gives the one-stage model. -/
structure StageModel (n : ℕ) where
  rate : Fin (n+1) → ℝ
  positive : ∀ i, 0 < rate i

def homogeneous (n : ℕ) (rate : ℝ) (positive : 0 < rate) : StageModel n :=
  ⟨fun _ => rate, fun _ => positive⟩

abbrev Counts (n : ℕ) := Fin (n+1) → ℕ

/-- State following replacement of one particle in stage i. A reaction fires
only if s i > 0, as required by the transition relation below. -/
def afterReaction {n : ℕ} (s : Counts n) (i : Fin (n+1)) : Counts n :=
  s - Pi.single i 1 + offspringMatrix ℕ n i

/-- Stochastic mass-action transitions s → s' at total rate q. -/
def Fires {n : ℕ} (model : StageModel n) (s : Counts n) (q : ℝ) (s' : Counts n) : Prop :=
  ∃ i, 0 < s i ∧ q = model.rate i * (s i : ℝ) ∧ s' = afterReaction s i

theorem advance {n : ℕ} (model : StageModel n) (s : Counts n) (i : Fin n)
    (occupied : 0 < s i.castSucc) :
    Fires model s (model.rate i.castSucc * s i.castSucc)
      (s - Pi.single i.castSucc 1 + Pi.single i.succ 1) := by
  exact ⟨i.castSucc, occupied, rfl, by simp [afterReaction, offspringMatrix]⟩

theorem division {n : ℕ} (model : StageModel n) (s : Counts n)
    (occupied : 0 < s (Fin.last n)) :
    Fires model s (model.rate (Fin.last n) * s (Fin.last n))
      (s - Pi.single (Fin.last n) 1 + Pi.single 0 2) := by
  exact ⟨Fin.last n, occupied, rfl, by simp [afterReaction, offspringMatrix]⟩

/-- h_i evaluated at a deterministic test vector. The offspring counts here
are deterministic, so their probability generating function is this product. -/
noncomputable def offspringPGF {n : ℕ} (i : Fin (n+1)) (z : Fin (n+1) → ℝ) : ℝ :=
  ∏ j, z j ^ (offspringMatrix ℕ n i j)

theorem pgf_advance {n : ℕ} (i : Fin n) (z : Fin (n+1) → ℝ) :
    offspringPGF i.castSucc z = z i.succ := by
  simp [offspringPGF, offspringMatrix, Pi.single_apply, apply_ite]

theorem pgf_division {n : ℕ} (z : Fin (n+1) → ℝ) :
    offspringPGF (Fin.last n) z = z 0 ^ 2 := by
  simp [offspringPGF, offspringMatrix, Pi.single_apply, apply_ite]

/-- A founder and the succession of daughter choices leading to a cell.
The newest choice is at the head of the list. -/
abbrev Cell (founders : ℕ) := Fin founders × List Bool

/-- One coordinate of the sample space for each potential cell and stage. -/
abbrev Clocks (m founders : ℕ) := Cell founders × Fin m → ℝ

noncomputable def clockLaw {m : ℕ} (founders : ℕ) (rate : Fin m → ℝ)
    (positive : ∀ i, 0 < rate i) : Measure (Clocks m founders) :=
  letI (p : Cell founders × Fin m) : IsProbabilityMeasure (expMeasure (rate p.2)) :=
    isProbabilityMeasure_expMeasure (positive p.2)
  Measure.infinitePi (fun p : Cell founders × Fin m => expMeasure (rate p.2))

instance clockLaw_probability {m f : ℕ} (r : Fin m → ℝ) (hr : ∀ i, 0 < r i) :
    IsProbabilityMeasure (clockLaw f r hr) := by
  letI (p : Cell f × Fin m) : IsProbabilityMeasure (expMeasure (r p.2)) :=
    isProbabilityMeasure_expMeasure (hr p.2)
  unfold clockLaw
  infer_instance

theorem clock_marginal {m f : ℕ} (r : Fin m → ℝ) (hr : ∀ i, 0 < r i)
    (p : Cell f × Fin m) :
    (clockLaw f r hr).map (fun ω => ω p) = expMeasure (r p.2) := by
  letI (p : Cell f × Fin m) : IsProbabilityMeasure (expMeasure (r p.2)) :=
    isProbabilityMeasure_expMeasure (hr p.2)
  exact Measure.infinitePi_map_eval _ _

theorem clocks_independent {m f : ℕ} (r : Fin m → ℝ) (hr : ∀ i, 0 < r i) :
    iIndepFun (fun (p : Cell f × Fin m) (ω : Clocks m f) => ω p) (clockLaw f r hr) := by
  letI (p : Cell f × Fin m) : IsProbabilityMeasure (expMeasure (r p.2)) :=
    isProbabilityMeasure_expMeasure (hr p.2)
  exact iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)

/-- Founders may start in any stage. Every daughter starts in stage zero. -/
def initialStage {n f : ℕ} (start : Fin f → Fin (n+1)) (c : Cell f) : Fin (n+1) :=
  if c.2.isEmpty then start c.1 else 0

/-- Elapsed time until entry into stage j, skipping stages preceding a founder's
initial stage. At j=n+1 this is the time until division. -/
noncomputable def elapsed {n f : ℕ} (start : Fin f → Fin (n+1)) (ω : Clocks (n+1) f)
    (c : Cell f) (j : ℕ) : ℝ :=
  ∑ i : Fin (n+1), if initialStage start c ≤ i ∧ i.val < j then ω (c,i) else 0

noncomputable def birthTime {n f : ℕ} (start : Fin f → Fin (n+1)) (ω : Clocks (n+1) f)
    (founder : Fin f) : List Bool → ℝ
  | [] => 0
  | _ :: parent => birthTime start ω founder parent + elapsed start ω (founder,parent) (n+1)

/-- The half-open interval assigns a division instant to the daughters. -/
def cellsInStage {n f : ℕ} (start : Fin f → Fin (n+1)) (ω : Clocks (n+1) f)
    (t : ℝ) (i : Fin (n+1)) : Set (Cell f) :=
  {c | initialStage start c ≤ i ∧
       birthTime start ω c.1 c.2 + elapsed start ω c i.val ≤ t ∧
       t < birthTime start ω c.1 c.2 + elapsed start ω c (i.val+1)}

noncomputable def stageCount {n f : ℕ} (start : Fin f → Fin (n+1))
    (t : ℝ) (ω : Clocks (n+1) f) (i : Fin (n+1)) : ℕ :=
  (cellsInStage start ω t i).ncard

/-- Separate obligation for using natural-valued counts. Local finiteness of
births rules out explosion and implies finiteness of every occupied stage. -/
def locallyFinite {n f : ℕ} (start : Fin f → Fin (n+1)) (ω : Clocks (n+1) f) : Prop :=
  ∀ t : ℝ, {c : Cell f | birthTime start ω c.1 c.2 ≤ t}.Finite

theorem elapsed_measurable {n f : ℕ} (start : Fin f → Fin (n+1))
    (c : Cell f) (j : ℕ) : Measurable (fun ω => elapsed start ω c j) := by
  apply Finset.measurable_sum
  intro i _
  by_cases h : initialStage start c ≤ i ∧ i.val < j
  · simpa only [if_pos h] using (measurable_pi_apply (c,i) : Measurable (fun ω : Clocks (n+1) f => ω (c,i)))
  · simp [h]

theorem birth_measurable {n f : ℕ} (start : Fin f → Fin (n+1)) (c : Cell f) :
    Measurable (fun ω => birthTime start ω c.1 c.2) := by
  obtain ⟨k,l⟩ := c
  induction l with
  | nil => exact measurable_const
  | cons _ l ih => exact ih.add (elapsed_measurable start (k,l) _)

theorem stageCount_measurable {n f : ℕ} (start : Fin f → Fin (n+1)) (t : ℝ) (i : Fin (n+1)) :
    Measurable (fun ω => stageCount start t ω i) := by
  apply measurable_ncard.comp
  apply measurable_set_iff.mpr
  intro c
  apply measurable_to_prop
  simp only [Set.preimage, Set.mem_singleton_iff, eq_iff_iff, iff_true]
  change MeasurableSet {ω : Clocks (n+1) f | initialStage start c ≤ i ∧
    birthTime start ω c.1 c.2 + elapsed start ω c i.val ≤ t ∧
    t < birthTime start ω c.1 c.2 + elapsed start ω c (i.val+1)}
  by_cases h : initialStage start c ≤ i
  · simp only [h, true_and]
    exact (measurableSet_le ((birth_measurable start c).add (elapsed_measurable start c _))
      measurable_const).inter (measurableSet_lt measurable_const
        ((birth_measurable start c).add (elapsed_measurable start c _)))
  · simp [h]

/-- Row i conditions on starting with a single cell in stage i. -/
noncomputable def expectedMatrix {n : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i) (t : ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ := fun i j =>
  ((∫ ω, (stageCount (fun _ : Fin 1 => i) t ω j : ℝ) ∂clockLaw 1 r hr) : ℂ)

end StageGrowth
