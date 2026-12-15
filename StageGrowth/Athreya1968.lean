import StageGrowth.CovarianceEvolution
import StageGrowth.EigenMartingale
import Mathlib.Probability.Moments.Covariance

/-! # Athreya (1968), results used for the multistage model

Proposition 2 (p. 350) and equations (37), (39), (43) and (44) (p. 354)
of *Some Results on Multitype Continuous Time Markov Branching Processes*.
The process here is the paper's stage genealogy, started by one cell of
arbitrary type. Rates may differ between stages. In Athreya's notation
the initial type is r, the eigenvector is ξ and a is the real part of its
eigenvalue. We use i for the initial type and r for the vector of rates.
-/

open Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix Matrix.Norms.Operator ComplexConjugate NNReal

namespace StageGrowth.Athreya1968

variable {n : ℕ}

/-- Proposition 2, including complex eigenvectors. -/
theorem proposition2 (i : Fin (n+1)) (r : Fin (n+1) → ℝ) (hr : ∀ j, 0 < r j)
    (ξ : Fin (n+1) → ℂ) (ρ : ℂ) (eig : generator (fun j => (r j : ℂ)) *ᵥ ξ = ρ • ξ) :
    let start := fun _ : Fin 1 => i
    Martingale (fun (t : ℝ≥0) ω => Complex.exp (-ρ*(t:ℝ)) * countCoordinate start ξ t ω)
      (countFiltration start) (clockLaw 1 r hr) :=
  eigenCoordinate_martingale i r hr ξ ρ eig

private noncomputable def X (i : Fin (n+1)) (t : ℝ) (j : Fin (n+1)) (ω : Clocks (n+1) 1) : ℝ :=
  stageCount (fun _ => i) t ω j

private theorem count_memLp (i : Fin (n+1)) (r : Fin (n+1) → ℝ) (hr : ∀ j, 0 < r j)
    (t : ℝ) (j : Fin (n+1)) : MemLp (X i t j) 2 (clockLaw 1 r hr) := by
  let st := fun _ : Fin 1 => i
  exact (memLp_two_iff_integrable_sq (stageCount_integrable st r hr t j).1).mpr
    (born_subset_square_integrable st r hr t (fun ω => cellsInStage st ω t j)
      (stageCount_measurable st t j) (fun ω hw _ hc => occupied_sub_born st hw t j _ hc))

/-- Equation (37), C for initial type i. Each entry is an actual covariance. -/
noncomputable def covarianceMatrix (i : Fin (n+1)) (r : Fin (n+1) → ℝ) (hr : ∀ j, 0 < r j)
    (t : ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun j k => covariance (X i t j) (X i t k) (clockLaw 1 r hr)

/-- Equation (39), the uncentered second-moment matrix D for initial type i. -/
noncomputable def secondMomentMatrix (i : Fin (n+1)) (r : Fin (n+1) → ℝ) (hr : ∀ j, 0 < r j)
    (t : ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun j k => ∫ ω, X i t j ω * X i t k ω ∂clockLaw 1 r hr

/-- The Hermitian quadratic form ξᴴ M ξ of a real matrix. -/
noncomputable def quadraticForm (ξ : Fin (n+1) → ℂ) (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) : ℂ :=
  ∑ j, ∑ k, conj (ξ j) * ξ k * (M j k : ℂ)

theorem quadraticForm_eq_matrix_product (ξ : Fin (n+1) → ℂ) (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :
    quadraticForm ξ M = (fun j => conj (ξ j)) ⬝ᵥ (M.map Complex.ofReal *ᵥ ξ) := by
  simp only [quadraticForm,mulVec,dotProduct,Matrix.map_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem outer_form (ξ : Fin (n+1) → ℂ) (x : Fin (n+1) → ℝ) :
    quadraticForm ξ (fun j k => x j*x k) = ((‖∑ j, ξ j * (x j : ℂ)‖^2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  simp only [quadraticForm,map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul,Finset.mul_sum,Complex.ofReal_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Equation (43): E[|ξᵀ S(t)|²] is the quadratic form of D. -/
theorem equation43 (i : Fin (n+1)) (r : Fin (n+1) → ℝ) (hr : ∀ j, 0 < r j)
    (ξ : Fin (n+1) → ℂ) (t : ℝ) :
    (coordinateSecond i r hr ξ t : ℂ) = quadraticForm ξ (secondMomentMatrix i r hr t) := by
  let μ := clockLaw 1 r hr
  let g (j k : Fin (n+1)) (ω : Clocks (n+1) 1) := conj (ξ j)*ξ k*((X i t j ω*X i t k ω : ℝ):ℂ)
  have int (j k) : Integrable (g j k) μ := ((count_memLp i r hr t j).integrable_mul
    (count_memLp i r hr t k)).ofReal.const_mul _
  have pt (ω : Clocks (n+1) 1) : ((‖countCoordinate (fun _ : Fin 1 => i) ξ t ω‖^2 : ℝ) : ℂ) =
      ∑ j, ∑ k, g j k ω := (outer_form ξ (fun j => X i t j ω)).symm
  unfold coordinateSecond
  rw [← integral_complex_ofReal,integral_congr_ae (Filter.Eventually.of_forall pt),
      integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => int j k))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun k _ => int j k)]
  apply Finset.sum_congr rfl
  intro k _
  simp only [g,integral_const_mul,integral_complex_ofReal,secondMomentMatrix,μ]

private theorem row_mean (i : Fin (n+1)) (r : Fin (n+1) → ℝ) (hr : ∀ j, 0 < r j)
    (ξ : Fin (n+1) → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, countCoordinate (fun _ : Fin 1 => i) ξ t ω ∂clockLaw 1 r hr) =
      (meanMatrix (generator fun j => (r j : ℂ)) t *ᵥ ξ) i := by
  rw [← stochastic_mean_semigroup r hr t ht]
  unfold countCoordinate
  have int (j) := (stageCount_integrable (fun _ : Fin 1 => i) r hr t j).ofReal.const_mul (ξ j)
  rw [integral_finsetSum _ (fun j _ => by simpa only [Complex.ofReal_natCast] using int j)]
  apply Finset.sum_congr rfl
  intro j _
  simp [integral_const_mul,expectedMatrix,mul_comm]

private theorem second_differentiable (i : Fin (n+1)) (r : Fin (n+1) → ℝ) (hr : ∀ j, 0 < r j)
    (ξ : Fin (n+1) → ℂ) :
    DifferentiableWithinAt ℝ (coordinateSecond i r hr ξ) (Ici 0) 0 := by
  let A := generator (fun j => (r j : ℂ))
  let B (t : ℝ) := ‖(meanMatrix A t *ᵥ ξ) 0‖^2
  have mc : Continuous (meanMatrix A) := continuous_iff_continuousAt.mpr fun t => (mean_derivative A t).continuousAt
  have bc : Continuous B := (((continuous_apply 0).comp (mc.matrix_mulVec (continuous_const (y := ξ)))).norm).pow 2
  exact ((coordinateSecond_ode_of_mean r hr ξ B bc (fun t ht => by rw [row_mean 0 r hr ξ ht])).2
    0 le_rfl i).differentiableWithinAt

private theorem mean_differentiable (i : Fin (n+1)) (r : Fin (n+1) → ℝ) (hr : ∀ j, 0 < r j)
    (j : Fin (n+1)) :
    DifferentiableWithinAt ℝ (fun t => ∫ ω, X i t j ω ∂clockLaw 1 r hr) (Ici 0) 0 := by
  let A := generator (fun j => (r j : ℂ))
  have dm : DifferentiableAt ℝ (meanMatrix A) 0 := (mean_derivative A 0).differentiableAt
  have val : DifferentiableAt ℝ (fun t => meanMatrix A t i j) 0 := by fun_prop
  have h := Complex.reCLM.differentiableAt.comp 0 val
  have eq (t : ℝ) (ht : 0 ≤ t) : (∫ ω, X i t j ω ∂clockLaw 1 r hr) = (meanMatrix A t i j).re := by
    rw [← stochastic_mean_semigroup r hr t ht]
    simp only [expectedMatrix,integral_complex_ofReal,Complex.ofReal_re,X]
  exact h.differentiableWithinAt.congr eq (eq 0 le_rfl)

private theorem raw_entry_differentiable (i : Fin (n+1)) (r : Fin (n+1) → ℝ) (hr : ∀ j, 0 < r j)
    (j k : Fin (n+1)) :
    DifferentiableWithinAt ℝ (fun t => secondMomentMatrix i r hr t j k) (Ici 0) 0 := by
  let u := (Pi.single j 1 : Fin (n+1) → ℂ)
  let v := (Pi.single k 1 : Fin (n+1) → ℂ)
  let F := fun ξ => coordinateSecond i r hr ξ
  have pol (t : ℝ) : secondMomentMatrix i r hr t j k = (F (u+v) t - F u t - F v t)/2 := by
    let st := fun _ : Fin 1 => i
    let μ := clockLaw 1 r hr
    let Y (ξ) (ω) := ‖countCoordinate st ξ t ω‖^2
    have int (ξ) : Integrable (Y ξ) μ := (memLp_two_iff_integrable_sq_norm
      (coordinate_memLp_two st r hr ξ t).1).mp (coordinate_memLp_two st r hr ξ t)
    change _ = ((∫ ω, Y (u+v) ω ∂μ) - (∫ ω, Y u ω ∂μ) - (∫ ω, Y v ω ∂μ))/2
    have diff : Integrable (fun ω => Y (u+v) ω - Y u ω) μ := (int (u+v)).sub (int u)
    rw [← integral_sub (int (u+v)) (int u),← integral_sub diff (int v),← integral_div]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro ω
    have single (l : Fin (n+1)) : countCoordinate st (Pi.single l 1) t ω = (X i t l ω : ℂ) := by
      change ((Pi.single l 1 : Fin (n+1) → ℂ) ⬝ᵥ _) = _
      simp [single_dotProduct,X,st]
    have add : countCoordinate st (u+v) t ω = ((X i t j ω + X i t k ω : ℝ) : ℂ) := by
      change ((u+v) ⬝ᵥ _) = _
      rw [add_dotProduct,Complex.ofReal_add]
      exact congrArg₂ (·+·) (single j) (single k)
    change X i t j ω * X i t k ω = (Y (u+v) ω - Y u ω - Y v ω)/2
    simp only [Y,add,u,v,single,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    ring
  rw [funext pol]
  exact (((second_differentiable i r hr (u+v)).sub (second_differentiable i r hr u)).sub
    (second_differentiable i r hr v)).div_const 2

private theorem covariance_entry (i : Fin (n+1)) (r : Fin (n+1) → ℝ) (hr : ∀ j, 0 < r j)
    (t : ℝ) (j k : Fin (n+1)) :
    covarianceMatrix i r hr t j k = secondMomentMatrix i r hr t j k -
      (∫ ω, X i t j ω ∂clockLaw 1 r hr) * (∫ ω, X i t k ω ∂clockLaw 1 r hr) :=
  covariance_eq_sub (count_memLp i r hr t j) (count_memLp i r hr t k)

/-- All entries of Athreya's covariance matrix have right derivatives at zero. -/
theorem covariance_differentiable (i : Fin (n+1)) (r : Fin (n+1) → ℝ) (hr : ∀ j, 0 < r j) :
    ∀ j k, DifferentiableWithinAt ℝ (fun t => covarianceMatrix i r hr t j k) (Ici 0) 0 := by
  intro j k
  simp_rw [covariance_entry]
  exact (raw_entry_differentiable i r hr j k).sub ((mean_differentiable i r hr j).mul (mean_differentiable i r hr k))

/-- C′ᵢ(0), with right derivatives since time starts at zero. -/
noncomputable def covarianceDerivative (i : Fin (n+1)) (r : Fin (n+1) → ℝ) (hr : ∀ j, 0 < r j) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun j k => derivWithin (fun t => covarianceMatrix i r hr t j k) (Ici 0) 0

private theorem projected_covariance (i : Fin (n+1)) (r : Fin (n+1) → ℝ) (hr : ∀ j, 0 < r j)
    (ξ : Fin (n+1) → ℂ) (ρ : ℂ) (eig : generator (fun j => (r j : ℂ)) *ᵥ ξ = ρ • ξ)
    {t : ℝ} (ht : 0 ≤ t) :
    quadraticForm ξ (covarianceMatrix i r hr t) = (coordinateVariance r hr ξ ρ t i : ℂ) := by
  let m (j) := ∫ ω, X i t j ω ∂clockLaw 1 r hr
  have split : quadraticForm ξ (covarianceMatrix i r hr t) =
      quadraticForm ξ (secondMomentMatrix i r hr t) - quadraticForm ξ (fun j k => m j*m k) := by
    simp only [quadraticForm,covariance_entry,Complex.ofReal_sub,mul_sub,Finset.sum_sub_distrib,m]
  have mean : (∑ j, ξ j * (m j : ℂ)) = Complex.exp (t*ρ)*ξ i := by
    have e := congrFun ((expected_eigenvectors r hr ht ρ ξ).1 eig) i
    simpa only [mulVec,dotProduct,expectedMatrix,integral_complex_ofReal,m,X,Pi.smul_apply,smul_eq_mul,mul_comm (ξ _) _] using e
  have scale : ‖Complex.exp ((t:ℂ)*ρ)‖^2 = Real.exp (2*ρ.re*t) := by
    rw [Complex.norm_exp,← Real.exp_nat_mul]
    simp [Complex.mul_re]
    ring_nf
  rw [split,← equation43,outer_form,mean,norm_mul,mul_pow,scale]
  simp [coordinateVariance]

/-- Athreya's coefficient is real. This equality identifies the full complex
quadratic form of the covariance derivative with the squared-jump coefficient. -/
theorem covarianceDerivative_form (i : Fin (n+1)) (r : Fin (n+1) → ℝ) (hr : ∀ j, 0 < r j)
    (ξ : Fin (n+1) → ℂ) (ρ : ℂ) (eig : generator (fun j => (r j : ℂ)) *ᵥ ξ = ρ • ξ) :
    quadraticForm ξ (covarianceDerivative i r hr) = (jumpVariance r ξ i : ℂ) := by
  have entry (j k) := (covariance_differentiable i r hr j k).hasDerivWithinAt
  have projected : HasDerivWithinAt (fun t => quadraticForm ξ (covarianceMatrix i r hr t))
      (quadraticForm ξ (covarianceDerivative i r hr)) (Ici 0) 0 :=
    HasDerivWithinAt.fun_sum fun j _ => HasDerivWithinAt.fun_sum fun k _ =>
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt 0 (entry j k)).const_mul _
  have var := (variance_derivative_zero r hr ξ ρ eig i).congr_of_mem
    (fun t (ht : t ∈ Ici (0:ℝ)) => projected_covariance i r hr ξ ρ eig ht) self_mem_Ici
  exact (projected.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans (var.derivWithin (uniqueDiffWithinAt_Ici 0))

/-- The real coefficient cᵢ = ξᴴ C′ᵢ(0) ξ in (44). -/
noncomputable def covarianceCoefficient (r : Fin (n+1) → ℝ) (hr : ∀ j, 0 < r j)
    (ξ : Fin (n+1) → ℂ) (i : Fin (n+1)) : ℝ :=
  (quadraticForm ξ (covarianceDerivative i r hr)).re

/-- Equation (44), with coefficients defined by covariance derivatives.
The squared modulus of the initial coordinate follows from (43) at zero;
the printed (44) writes its square. -/
theorem equation44 (r : Fin (n+1) → ℝ) (hr : ∀ j, 0 < r j)
    (ξ : Fin (n+1) → ℂ) (ρ : ℂ) (eig : generator (fun j => (r j : ℂ)) *ᵥ ξ = ρ • ξ)
    (i : Fin (n+1)) {t : ℝ} (ht : 0 ≤ t) :
    coordinateSecond i r hr ξ t = Real.exp (2*ρ.re*t)*‖ξ i‖^2 +
      ∑ j, covarianceCoefficient r hr ξ j *
        ∫ s in 0..t, Real.exp (2*ρ.re*(t-s))*(expectedMatrix r hr s i j).re := by
  simpa only [covarianceCoefficient,covarianceDerivative_form _ r hr ξ ρ eig,Complex.ofReal_re] using
    stochastic_second_moment_identity r hr ξ ρ eig i ht

end StageGrowth.Athreya1968
