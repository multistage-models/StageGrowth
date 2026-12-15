import StageGrowth.MeanCounts
import StageGrowth.StageBalance
import StageGrowth.Paper
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Complex.RealDeriv

open MeasureTheory Matrix Set Filter Topology
open scoped Matrix Matrix.Norms.Operator

namespace StageGrowth

private noncomputable def stageMean {n : ℕ} (a : Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (t : ℝ) (j : Fin (n+1)) : ℝ :=
  ∫ ω, (stageCount (fun _ : Fin 1 => a) t ω j : ℝ) ∂clockLaw 1 r hr

/-- Incoming flux is twice the division flux in the first stage and
the flux from the preceding stage at every other stage. -/
def incoming {R : Type*} [Semiring R] {n : ℕ} (v : Fin (n+1) → R) :
    Fin (n+1) → R := Fin.cases (2*v (Fin.last n)) (fun k => v k.castSucc)

theorem row_generator {n : ℕ} (v r : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    (v ᵥ* generator r) i = incoming (fun j => v j * r j) i - v i*r i := by
  let w := fun j => v j * r j
  have hw : v ᵥ* diagonal r = w := by ext j; simp [w,vecMul_diagonal]
  rw [generator, ← vecMul_vecMul, hw, vecMul_sub, vecMul_one, Pi.sub_apply]
  congr 1
  change (∑ j, w j * offspringMatrix ℂ n j i) = _
  rw [Fin.sum_univ_castSucc]
  induction i using Fin.cases with
  | zero => simp [offspringMatrix,incoming,w,mul_comm]
  | succ i =>
    simp [offspringMatrix,Pi.single_apply,incoming,w, mul_ite, Fin.succ_inj]

private theorem mean_balance {n : ℕ} (a : Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) {t : ℝ} (ht : 0 ≤ t) (j : Fin (n+1)) :
    let F (i : Fin (n+1)) := r i * ∫ s in 0..t, stageMean a r hr s i
    stageMean a r hr t j = (if a = j then 1 else 0) + incoming F j - F j := by
  let st := fun _ : Fin 1 => a
  let μ := clockLaw 1 r hr
  let N (j : Fin (n+1)) (ω : Clocks (n+1) 1) : ℝ := stageCount st t ω j
  let D (j : Fin (n+1)) (ω : Clocks (n+1) 1) : ℝ := (cellsExited st ω t j).ncard
  have hN (i) : Integrable (N i) μ := stageCount_integrable st r hr t i
  have hD (i) : Integrable (D i) μ := exit_count_integrable st r hr t i
  have flux (i) : ∫ ω, D i ω ∂μ = r i * ∫ s in 0..t, stageMean a r hr s i :=
    expected_exits st r hr ht i
  let c (i : Fin (n+1)) : ℝ := if a = i then 1 else 0
  have eq : ∀ᵐ ω ∂μ, ∀ i, N i ω + D i ω = c i + incoming (fun k => D k ω) i := by
    filter_upwards [locallyFinite_ae st r hr, clocks_positive (f := 1) r hr] with ω hf hw
    intro i
    induction i using Fin.cases with
    | zero =>
      have h := stage_balance_first a ω hf hw ht
      by_cases ha : a = 0 <;> simp [ha] at h <;> simp [N,D,c,incoming,ha,st] <;> exact_mod_cast h
    | succ i =>
      have h := stage_balance_next a i ω hf hw ht
      by_cases ha : a = i.succ <;> simp [ha] at h <;> simp [N,D,c,incoming,ha,st] <;> exact_mod_cast h
  have integrate := integral_congr_ae (eq.mono fun ω h => h j)
  rw [integral_add (hN j) (hD j),flux] at integrate
  induction j using Fin.cases with
  | zero =>
    change _ = ∫ ω, c 0 + 2 * D (Fin.last n) ω ∂μ at integrate
    rw [integral_add (integrable_const _) ((hD _).const_mul 2),integral_const_mul,flux,
      integral_const,probReal_univ,one_smul] at integrate
    exact eq_sub_of_add_eq integrate
  | succ i =>
    change _ = ∫ ω, c i.succ + D i.castSucc ω ∂μ at integrate
    rw [integral_add (integrable_const _) (hD _),flux,integral_const,probReal_univ,one_smul] at integrate
    exact eq_sub_of_add_eq integrate

/-- A stage-balance integral equation, started at any observation time,
has the continuous right derivatives in the mean ODE. -/
theorem stageBalance_ode {n : ℕ} (r : Fin (n+1) → ℝ) (s : ℝ)
    (m : ℝ → Fin (n+1) → ℝ) (c : Fin (n+1) → ℝ)
    (int : ∀ i x y, IntervalIntegrable (fun t => m t i) volume x y)
    (balance : ∀ i t, s ≤ t →
      let F (k : Fin (n+1)) := r k * ∫ v in s..t, m v k
      m t i = c i + incoming F i - F i) :
    (∀ i, ContinuousOn (fun t => m t i) (Ici s)) ∧ ∀ t ≥ s, ∀ i,
      HasDerivWithinAt (fun v => m v i)
        (incoming (fun k => r k*m t k) i - r i*m t i) (Ici t) t := by
  let F (i : Fin (n+1)) (t : ℝ) := r i * ∫ v in s..t, m v i
  let G (i : Fin (n+1)) (t : ℝ) := c i + incoming (fun k => F k t) i - F i t
  have eq (i) : EqOn (fun t => m t i) (G i) (Ici s) := fun t h => balance i t h
  have fc (i) : Continuous (F i) := continuous_const.mul (intervalIntegral.continuous_primitive (int i) s)
  have gc (i) : Continuous (G i) := by
    induction i using Fin.cases with
    | zero => exact (continuous_const.add (continuous_const.mul (fc _))).sub (fc _)
    | succ i => exact (continuous_const.add (fc _)).sub (fc _)
  have mc (i) : ContinuousOn (fun s => m s i) (Ici s) := (gc i).continuousOn.congr (eq i)
  refine ⟨mc,?_⟩
  intro t ht i
  have fd (k) : HasDerivWithinAt (F k) (r k*m t k) (Ici t) t := by
    have d := intervalIntegral.integral_hasDerivAt_right (a := s) ((gc k).intervalIntegrable s t)
      (gc k).stronglyMeasurable.stronglyMeasurableAtFilter (gc k).continuousAt
    have d' := (d.const_mul (r k)).hasDerivWithinAt (s := Ici t)
    rw [← eq k ht] at d'
    apply d'.congr_of_mem _ (le_refl t)
    intro x hx
    apply congrArg ((r k)* ·)
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (ht.trans hx)]
    exact fun s hs => eq k hs.1
  apply HasDerivWithinAt.congr_of_mem (f := G i) _ (fun x hx => eq i (ht.trans hx)) (le_refl t)
  induction i using Fin.cases with
  | zero =>
    simpa only [zero_add] using (((fd (Fin.last n)).const_mul 2).const_add
      (c 0)).sub (fd 0)
  | succ i => exact ((fd i.castSucc).const_add (c i.succ)).sub (fd i.succ)

private theorem stageMean_ode {n : ℕ} (a : Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) :
    let m := stageMean a r hr
    (∀ i, ContinuousOn (fun s => m s i) (Ici 0)) ∧ ∀ t ≥ 0, ∀ i,
      HasDerivWithinAt (fun s => m s i)
        (incoming (fun k => r k*m t k) i - r i*m t i) (Ici t) t :=
  stageBalance_ode r 0 _ _ (fun i x y => expected_stage_intervalIntegrable _ _ _ i x y)
    (fun i _ ht => mean_balance a r hr ht i)

/-- Section 2. The actual stochastic mean matrix solves the linear stage-count
ODE with identity initial condition, hence equals the matrix exponential. -/
theorem stochastic_mean_semigroup {n : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i) :
    Paper.MeanSemigroup r hr := by
  intro T hT
  let A := generator (fun i => (r i : ℂ))
  ext a j
  let m := stageMean a r hr
  let f (t : ℝ) := fun i => (m t i : ℂ)
  let g (t : ℝ) := meanMatrix A t a
  let L : (Fin (n+1) → ℂ) →ₗ[ℂ] (Fin (n+1) → ℂ) :=
    { toFun := fun v => v ᵥ* A
      map_add' := fun _ _ => add_vecMul ..
      map_smul' := fun _ _ => smul_vecMul .. }
  let V := L.toContinuousLinearMap
  have ode := stageMean_ode a r hr
  have fc : ContinuousOn f (Ici 0) := continuousOn_pi.mpr fun i =>
    Complex.continuous_ofReal.comp_continuousOn (ode.1 i)
  have fd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt f (V (f t)) (Ici t) t := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t (ode.2 t ht i)
    apply h.congr_deriv
    change ((_ : ℝ) : ℂ) = (f t ᵥ* A) i
    rw [row_generator]
    induction i using Fin.cases <;> simp [incoming,f,mul_comm,m]
  have gd (t : ℝ) : HasDerivAt g (V (g t)) t := by
    let row : Matrix (Fin (n+1)) (Fin (n+1)) ℂ →ₗ[ℝ] (Fin (n+1) → ℂ) :=
      { toFun := fun X => X a
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have d := hasDerivAt_exp_smul_const A t
    have d' := row.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t d
    have exp_eq (s : ℝ) : meanMatrix A s = NormedSpace.exp (s • A) := by
      unfold meanMatrix
      rw [← algebraMap_smul ℂ s A]
      rfl
    simpa only [g, exp_eq, Function.comp_def] using d'
  have atZero : f 0 = g 0 := by
    ext i
    have h := mean_balance a r hr (le_refl (0:ℝ)) i
    induction i using Fin.cases <;> simp [f,g,m,meanMatrix,incoming,Matrix.one_apply] at h ⊢ <;>
      simp [h, apply_ite]
  have heq := ODE_solution_unique_of_mem_Icc_right (a := 0) (b := T)
    (v := fun (_ : ℝ) v => V v) (s := fun _ => univ)
    (fun _ _ => V.lipschitz.lipschitzOnWith)
    (fc.mono (Icc_subset_Ici_self)) (fun t ht => fd t ht.1) (fun _ _ => mem_univ _)
    ((continuous_iff_continuousAt.mpr fun t => (gd t).continuousAt).continuousOn)
    (fun t _ => (gd t).hasDerivWithinAt) (fun _ _ => mem_univ _) atZero
  rw [expectedMatrix,integral_complex_ofReal]
  exact congrFun (heq ⟨hT,le_refl T⟩) j

/-- Lemma 1 for the stochastic mean matrix, including time zero. -/
theorem expected_eigenvectors {n : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    {t : ℝ} (ht : 0 ≤ t) (ρ : ℂ) (v : Fin (n+1) → ℂ) :
    let A := generator (fun i => (r i : ℂ))
    let M := expectedMatrix r hr t
    (A *ᵥ v = ρ • v → M *ᵥ v = Complex.exp (t*ρ) • v) ∧
    (v ᵥ* A = ρ • v → v ᵥ* M = Complex.exp (t*ρ) • v) := by
  dsimp only
  rw [stochastic_mean_semigroup r hr t ht]
  exact mean_eigenvectors _ _ _ _

/-- Lemma 2. A basis diagonalizing the generator also diagonalizes the
stochastic mean at every nonnegative time. -/
theorem expected_diagonalizable {n : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    (P : (Matrix (Fin (n+1)) (Fin (n+1)) ℂ)ˣ) (d : Fin (n+1) → ℂ)
    (h : generator (fun i => (r i : ℂ)) = (P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) * diagonal d * (↑(P⁻¹) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ))
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ e : Fin (n+1) → ℂ, expectedMatrix r hr t = (P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) * diagonal e * (↑(P⁻¹) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) := by
  rw [stochastic_mean_semigroup r hr t ht]
  exact mean_diagonalizable _ _ _ h t

end StageGrowth
