import StageGrowth.Moments
import StageGrowth.Model
import StageGrowth.Mean
import StageGrowth.Population
import StageGrowth.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Statements on the population in the paper
A definition valued in Prop specifies an obligation. Only a theorem (or a
lemma) supplies evidence for it. Indices of cells, stages and modes start at 0.
-/
open MeasureTheory Filter Topology Matrix Asymptotics
open scoped Matrix

namespace StageGrowth.Paper

variable {n f : ℕ}

/-- Identity used before Lemma 1. This connects the genealogy and the matrix exponential. -/
def MeanSemigroup (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i) : Prop :=
  ∀ t ≥ 0, expectedMatrix r hr t = meanMatrix (generator fun i => (r i : ℂ)) t

def IsEigenvalue (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (z : ℂ) : Prop :=
  ∃ v, v ≠ 0 ∧ A *ᵥ v = z • v

/-- All three conclusions of Proposition 3. Simplicity is algebraic multiplicity one. -/
def DominantMean (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i) : Prop :=
  let A := generator (fun i => (r i : ℂ))
  ∃ (ρ : ℝ) (u ξ : Fin (n+1) → ℝ),
    (∀ i, 0 < u i ∧ 0 < ξ i) ∧ A.charpoly.rootMultiplicity (ρ : ℂ) = 1 ∧
    ((fun i => (u i : ℂ)) ᵥ* A = (ρ : ℂ) • (fun i => (u i : ℂ))) ∧
    (A *ᵥ (fun i => (ξ i : ℂ)) = (ρ : ℂ) • (fun i => (ξ i : ℂ))) ∧
    0 < ρ ∧ (∀ z, IsEigenvalue A z → z ≠ ρ → z.re < ρ) ∧
    ∀ t > 0, let M := expectedMatrix r hr t
             let d := (Real.exp (t*ρ) : ℂ)
             (∀ i j, 0 < (M i j).re) ∧
               ((fun i => (u i : ℂ)) ᵥ* M = d • (fun i => (u i : ℂ))) ∧
               (M *ᵥ (fun i => (ξ i : ℂ)) = d • (fun i => (ξ i : ℂ))) ∧
               (∀ z, IsEigenvalue M z → z ≠ d → ‖z‖ < ‖d‖)

noncomputable def total (s : Fin (n+1) → ℕ) : ℝ := ∑ i, (s i : ℝ)

/-- The random-vector and log-total conclusions of Theorem 4, for f+1 founders.
The parameters ρ and u are to be instantiated with the Perron data of Proposition 3. -/
def PopulationGrowth (start : Fin (f+1) → Fin (n+1))
    (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i) (ρ : ℝ) (u : Fin (n+1) → ℝ) : Prop :=
  ∃ W : Clocks (n+1) (f+1) → ℝ, Measurable W ∧ ∀ᵐ ω ∂clockLaw (f+1) r hr,
    0 < W ω ∧ (∀ i, Tendsto (fun t => Real.exp (-ρ*t)*(stageCount start t ω i : ℝ))
      atTop (𝓝 (W ω*u i))) ∧
    Tendsto (fun t => Real.log (total (stageCount start t ω))/t) atTop (𝓝 ρ)

/-- Theorem 5. Both assertions use the actual stage counts on the clock sample space. -/
def LimitingProportions (start : Fin (f+1) → Fin (n+1))
    (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i) (u : Fin (n+1) → ℝ) : Prop :=
  (∀ᵐ ω ∂clockLaw (f+1) r hr, ∀ i, Tendsto (fun t => proportion (stageCount start t ω) i)
    atTop (𝓝 (u i))) ∧
  ∀ i, Tendsto (fun t => ∫ ω, proportion (stageCount start t ω) i ∂clockLaw (f+1) r hr)
    atTop (𝓝 (u i))

theorem limitingProportions_of_populationGrowth (start : Fin (f+1) → Fin (n+1))
    (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i) (ρ : ℝ) (u : Fin (n+1) → ℝ)
    (hu : ∑ i, u i = 1) (growth : PopulationGrowth start r hr ρ u) :
    LimitingProportions start r hr u := by
  obtain ⟨W, _, hw⟩ := growth
  exact limiting_proportions_of_growth _ (stageCount_measurable start) ρ W u hu
    (hw.mono fun _ h => ⟨h.1,h.2.1⟩)

/-- Theorem 9's D(t), with the deterministic expected total in the denominator
and the Euclidean norm on the stage coordinates. -/
noncomputable def discrepancy (r : ℝ) (hr : 0 < r) (u : Fin (n+1) → ℝ) (t : ℝ)
    (ω : Clocks (n+1) 1) : EuclideanSpace ℝ (Fin (n+1)) :=
  let S := stageCount (fun _ : Fin 1 => (0 : Fin (n+1))) t
  let expected := ∫ w, total (S w) ∂clockLaw 1 (fun _ => r) (fun _ => hr)
  WithLp.toLp 2 (fun i => ((S ω i : ℝ) - total (S ω) * u i)/expected)

/-- Both bounds of Theorem 9. There are n+2 stages so the second mode exists. -/
def DiscrepancyRates (n : ℕ) (r : ℝ) (hr : 0 < r) (u : Fin (n+2) → ℝ) : Prop :=
  let μ := clockLaw 1 (fun _ : Fin (n+2) => r) (fun _ => hr)
  let ρ := growthRate (n+2) r
  let δ := ρ - ((r : ℂ)*(stageRoot (n+2) 1 - 1)).re
  let D := discrepancy r hr u
  ((fun t => ∫ ω, D t ω ∂μ) =O[atTop] (fun t => Real.exp (-δ*t))) ∧
  ((fun t => ∫ ω, ‖D t ω‖^2 ∂μ) =O[atTop] (fun t => Real.exp (-2*δ*t)+Real.exp (-ρ*t)))

/-- The eigenvector coordinate in Lemmas 7 and 8. This is the ordinary
transpose pairing; conjugation only enters when taking its squared norm. -/
noncomputable def scaledCoordinate (ξ : Fin (n+1) → ℂ) (r : ℝ)
    (t : ℝ) (ω : Clocks (n+1) 1) : ℂ :=
  Complex.exp (-(r:ℂ)*t) * ∑ j, ξ j * (stageCount (fun _ : Fin 1 => 0) t ω j : ℂ)

def FirstMoment (r : ℝ) (hr : 0 < r) (ρ : ℂ) (ξ : Fin (n+1) → ℂ) : Prop :=
  let d := growthRate (n+1) r
  let μ := clockLaw 1 (fun _ : Fin (n+1) => r) (fun _ => hr)
  let m := fun t => ∫ ω, scaledCoordinate ξ d t ω ∂μ
  Tendsto m atTop (𝓝 0) ∧ m =O[atTop] (fun t => Real.exp ((ρ.re-d)*t))

def SecondMoment (r : ℝ) (hr : 0 < r) (ρ : ℂ) (ξ : Fin (n+1) → ℂ) : Prop :=
  let d := growthRate (n+1) r
  let μ := clockLaw 1 (fun _ : Fin (n+1) => r) (fun _ => hr)
  let m := fun t => ∫ ω, ‖scaledCoordinate ξ d t ω‖^2 ∂μ
  Tendsto m atTop (𝓝 0) ∧ m =O[atTop] (fun t => Real.exp (2*(ρ.re-d)*t)+Real.exp (-d*t))

/-- The integral in Lemma 11, for a nondominant mode and a process started in stage zero. -/
def SecondMomentIntegral (r : ℝ) (hr : 0 < r) (k j : Fin (n+2)) : Prop :=
  let a := ((r : ℂ)*(stageRoot (n+2) k-1)).re
  let ρ := growthRate (n+2) r
  let M := expectedMatrix (fun _ : Fin (n+2) => r) (fun _ => hr)
  k ≠ 0 → (fun t => ∫ s in 0..t, Real.exp (2*a*(t-s)) * (M s 0 j).re)
    =O[atTop] (fun t => Real.exp (ρ*t) + Real.exp (2*a*t))

/-- Parameters attached to “the dominant eigenvalue and its normalized
positive left eigenvector” in Theorems 4, 5 and 9. -/
def PerronLeft (r : Fin (n+1) → ℝ) (ρ : ℝ) (u : Fin (n+1) → ℝ) : Prop :=
  let A := generator (fun i => (r i : ℂ))
  0 < ρ ∧ (∀ i, 0 < u i) ∧ (∑ i, u i) = 1 ∧
  ((fun i => (u i : ℂ)) ᵥ* A = (ρ : ℂ) • (fun i => (u i : ℂ))) ∧
  ∀ z, IsEigenvalue A z → z ≠ ρ → z.re < ρ

end StageGrowth.Paper

namespace StageGrowth.Paper.PerronLeft

variable {n : ℕ} {r : Fin (n+1) → ℝ} {ρ : ℝ} {u : Fin (n+1) → ℝ}

/-- The process is supercritical. -/
theorem rate_pos (h : PerronLeft r ρ u) : 0 < ρ := h.1

/-- Each stage has a positive entry in the left Perron vector. -/
theorem entry_pos (h : PerronLeft r ρ u) (i : Fin (n+1)) : 0 < u i := h.2.1 i

/-- The left Perron vector is normalized to give stage proportions. -/
theorem sum_eq_one (h : PerronLeft r ρ u) : ∑ i, u i = 1 := h.2.2.1

/-- The row-vector eigenvalue equation for the mean generator. -/
theorem left_eigenvector (h : PerronLeft r ρ u) :
    (fun i => (u i : ℂ)) ᵥ* generator (fun i => (r i : ℂ)) = (ρ : ℂ) • (fun i => (u i : ℂ)) :=
  h.2.2.2.1

/-- Every other eigenvalue has strictly smaller real part. -/
theorem real_part_lt (h : PerronLeft r ρ u) (z : ℂ)
    (eig : IsEigenvalue (generator fun i => (r i : ℂ)) z) (other : z ≠ ρ) : z.re < ρ :=
  h.2.2.2.2 z eig other

end StageGrowth.Paper.PerronLeft

namespace StageGrowth.Paper

variable {n f : ℕ}

/-- Theorem 4, including every parameter and hypothesis. -/
def PopulationGrowthStatement : Prop :=
  ∀ (n f : ℕ) (model : StageModel n) (start : Fin (f+1) → Fin (n+1))
    (ρ : ℝ) (u : Fin (n+1) → ℝ), PerronLeft model.rate ρ u →
    PopulationGrowth start model.rate model.positive ρ u

/-- Theorem 5 as a consequence of the population growth theorem. -/
theorem limitingProportions_of_theorem4 (growth : PopulationGrowthStatement)
    (model : StageModel n) (start : Fin (f+1) → Fin (n+1)) (ρ : ℝ) (u : Fin (n+1) → ℝ)
    (perron : PerronLeft model.rate ρ u) : LimitingProportions start model.rate model.positive u :=
  limitingProportions_of_populationGrowth _ _ _ _ _ perron.sum_eq_one (growth _ _ _ _ _ _ perron)

/-- Common hypotheses of Lemmas 7 and 8: a nondominant mode k and a
nonzero right eigenvector of the homogeneous generator for this mode. -/
def NondominantMode {m : ℕ} (r : ℝ) (k : Fin (m+2)) (ξ : Fin (m+2) → ℂ) : Prop :=
  k ≠ 0 ∧ ξ ≠ 0 ∧ generator (fun _ => (r : ℂ)) *ᵥ ξ = ((r : ℂ)*(stageRoot (m+2) k-1)) • ξ

def FirstMomentStatement : Prop :=
  ∀ (m : ℕ) (r : ℝ) (hr : 0 < r) (k : Fin (m+2)) (ξ : Fin (m+2) → ℂ),
    NondominantMode r k ξ → FirstMoment r hr ((r : ℂ)*(stageRoot (m+2) k-1)) ξ

def SecondMomentStatement : Prop :=
  ∀ (m : ℕ) (r : ℝ) (hr : 0 < r) (k : Fin (m+2)) (ξ : Fin (m+2) → ℂ),
    NondominantMode r k ξ → SecondMoment r hr ((r : ℂ)*(stageRoot (m+2) k-1)) ξ

def DiscrepancyStatement : Prop :=
  ∀ (m : ℕ) (r : ℝ) (hr : 0 < r) (u : Fin (m+2) → ℝ),
    PerronLeft (fun _ => r) (growthRate (m+2) r) u → DiscrepancyRates m r hr u

end StageGrowth.Paper
