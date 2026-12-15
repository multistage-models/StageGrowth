import StageGrowth.HomogeneousLimits

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped Matrix Matrix.Norms.Operator

namespace StageGrowth

/-- Biorthogonality of left and right eigenvectors at distinct eigenvalues.
The paper uses the bilinear transpose pairing. -/
theorem dot_eq_zero_of_distinct_eigenvalues {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} {u v : ι → ℂ} {a b : ℂ}
    (hu : u ᵥ* A = a • u) (hv : A *ᵥ v = b • v) (hne : a ≠ b) : u ⬝ᵥ v = 0 := by
  have eq := dotProduct_mulVec u A v
  rw [hu, hv, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at eq
  exact (mul_eq_zero.mp (show (a-b)*(u ⬝ᵥ v) = 0 by linear_combination -eq)).resolve_left
    (sub_ne_zero.mpr hne)

/-- Rank-one limit in the proof of Lemma 11. The dominant left and right
eigenvectors may use any normalization satisfying their paper pairing. -/
theorem homogeneous_projection {n : ℕ} {r : ℝ} (hr : 0 < r)
    (u ξ : Fin (n+1) → ℂ)
    (left : u ᵥ* generator (fun _ => (r:ℂ)) = (growthRate (n+1) r : ℂ) • u)
    (right : generator (fun _ => (r:ℂ)) *ᵥ ξ = (growthRate (n+1) r : ℂ) • ξ)
    (normalization : u ⬝ᵥ ξ = 1) :
    Tendsto (fun t : ℝ => (Real.exp (-growthRate (n+1) r*t) : ℂ) •
      meanMatrix (generator (fun _ : Fin (n+1) => (r:ℂ))) t) atTop (𝓝 (vecMulVec ξ u)) := by
  let A := generator (n := n) (fun _ => (r:ℂ))
  let g := growthRate (n+1) r
  let z (k : Fin (n+1)) := (r:ℂ)*(stageRoot (n+1) k-1)
  have z0 : z 0 = (g:ℂ) := by simp [z,g,growthRate,stageRoot]
  let V : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := fun i k =>
    if k = 0 then ξ i else stageRoot (n+1) k ^ i.val
  have col0 : V.col 0 = ξ := by ext; simp [V, Matrix.col]
  have colk {k} (hk : k ≠ 0) : V.col k = fun i => stageRoot (n+1) k ^ i.val := by
    ext; simp [V, Matrix.col, hk]
  let endA : Module.End ℂ (Fin (n+1) → ℂ) := A.mulVecLin
  have eig (k) : endA.HasEigenvector (z k) (V.col k) := by
    by_cases hk : k = 0
    · subst k
      rw [col0,z0]
      refine ⟨Module.End.mem_eigenspace_iff.mpr right, ?_⟩
      intro hz
      simp [hz] at normalization
    · rw [colk hk]
      refine ⟨Module.End.mem_eigenspace_iff.mpr (geometric_eigenvectors (r:ℂ) k).1, ?_⟩
      intro hz
      have h := congrFun hz 0
      simp at h
  have inj := spectrum_injective (n := n) (by exact_mod_cast hr.ne' : (r:ℂ) ≠ 0)
  obtain ⟨P,hP⟩ := Matrix.linearIndependent_cols_iff_isUnit.mp
    (endA.eigenvectors_linearIndependent' z inj V.col eig)
  let N := fun t : ℝ => (Real.exp (-g*t) : ℂ) • meanMatrix A t
  let Q := vecMulVec ξ u
  have product_limit : Tendsto (fun t => N t * V) atTop (𝓝 (Q*V)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro k
    have eigen := Module.End.mem_eigenspace_iff.mp (eig k).1
    have column (t : ℝ) : (N t * V) i k = Complex.exp ((z k - g)*t) * V i k := by
      change ((Real.exp (-g*t) : ℂ) • meanMatrix A t * V) i k = _
      rw [smul_mul_assoc]
      have m := congrFun ((mean_eigenvectors A t (z k) (V.col k)).1 eigen) i
      change (meanMatrix A t * V) i k = Complex.exp (t*z k)*V i k at m
      simp only [Matrix.smul_apply, smul_eq_mul, m, ← mul_assoc]
      push_cast
      rw [← Complex.exp_add]
      congr 2
      ring
    have projected : (Q*V) i k = ξ i * (u ⬝ᵥ V.col k) := by rw [vecMulVec_mul]; rfl
    simp_rw [column,projected]
    by_cases hk : k = 0
    · subst k
      simp [z0,col0,normalization,V]
    · have hne : z k ≠ (g:ℂ) := by rw [← z0]; exact fun h => hk (inj h)
      have p := Paper.geometric_perron_left n hr
      have gap := p.2.2.2.2 (z k) ⟨V.col k,(eig k).2,eigen⟩ hne
      have zero := dot_eq_zero_of_distinct_eigenvalues left eigen hne.symm
      rw [zero,mul_zero]
      have decay : Tendsto (fun t : ℝ => Complex.exp ((z k-g)*t)) atTop (𝓝 0) := by
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        simp [Complex.norm_exp]
        exact (tendsto_const_mul_atBot_of_neg (sub_neg.mpr gap)).mpr tendsto_id
      simpa using decay.mul_const (V i k)
  rw [← hP] at product_limit
  simpa only [mul_assoc, Units.mul_inv, mul_one] using
    product_limit.mul_const (↑(P⁻¹) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)

/-- The expected stage counts from one founder are the first row in the
projection limit, interpreted with the mean-semigroup identity of Section 2. -/
theorem expected_counts_projection {n : ℕ} {r : ℝ} (hr : 0 < r)
    (semigroup : Paper.MeanSemigroup (fun _ : Fin (n+1) => r) (fun _ => hr))
    (u ξ : Fin (n+1) → ℂ)
    (left : u ᵥ* generator (fun _ => (r:ℂ)) = (growthRate (n+1) r : ℂ) • u)
    (right : generator (fun _ => (r:ℂ)) *ᵥ ξ = (growthRate (n+1) r : ℂ) • ξ)
    (normalization : u ⬝ᵥ ξ = 1) (founder : Fin (n+1)) :
    Tendsto (fun t : ℝ => (Real.exp (-growthRate (n+1) r*t) : ℂ) •
      expectedMatrix (fun _ => r) (fun _ => hr) t founder) atTop (𝓝 (ξ founder • u)) := by
  have limit := tendsto_pi_nhds.mp (homogeneous_projection hr u ξ left right normalization) founder
  apply limit.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [semigroup t ht]
  rfl

/-- The uniform growth bound in Lemma 11 follows from the rank-one limit. -/
theorem mean_growth_bound {n : ℕ} {r : ℝ} (hr : 0 < r) :
    (fun t => meanMatrix (generator (n := n) (fun _ => (r:ℂ))) t) =O[atTop]
      (fun t => Real.exp (growthRate (n+1) r*t)) := by
  let z := stageRoot (n+1) 0
  let u := fun i : Fin (n+1) => (z⁻¹)^i.val
  let ξ := fun i : Fin (n+1) => z^i.val
  have eig := geometric_eigenvectors (r:ℂ) (0 : Fin (n+1))
  have g : (r:ℂ)*(z-1) = (growthRate (n+1) r : ℂ) := by simp [z,growthRate,stageRoot]
  change generator (fun _ => (r:ℂ)) *ᵥ ξ = ((r:ℂ)*(z-1)) • ξ ∧
    u ᵥ* generator (fun _ => (r:ℂ)) = ((r:ℂ)*(z-1)) • u at eig
  rw [g] at eig
  have hz : z ≠ 0 := by
    have root := (root_list (Nat.succ_pos n) z).mpr ⟨0,rfl⟩
    rintro h
    simp [h] at root
  let d : ℂ := n+1
  have hd : d ≠ 0 := by dsimp [d]; exact_mod_cast (Nat.succ_ne_zero n)
  have dots : u ⬝ᵥ ξ = d := by
    simp [u, ξ, dotProduct, hz, d]
  have pairing : (d⁻¹ • u) ⬝ᵥ ξ = 1 := by rw [smul_dotProduct,dots,smul_eq_mul,inv_mul_cancel₀ hd]
  have left : (d⁻¹ • u) ᵥ* generator (fun _ => (r:ℂ)) =
      (growthRate (n+1) r : ℂ) • (d⁻¹ • u) := by
    rw [smul_vecMul, show u ᵥ* generator (fun _ => (r:ℂ)) = _ from eig.2, smul_comm]
  have bound := (homogeneous_projection hr _ ξ left eig.1 pairing).isBigO_one (F := ℝ)
  obtain ⟨C,hC,est⟩ := isBigO_iff'.mp bound
  apply IsBigO.of_bound C
  filter_upwards [est] with t ht
  simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    norm_one, mul_one] at ht
  rw [neg_mul,Real.exp_neg,← div_eq_inv_mul] at ht
  simpa only [Real.norm_of_nonneg (Real.exp_pos _).le] using
    (div_le_iff₀ (Real.exp_pos _)).mp ht

end StageGrowth
