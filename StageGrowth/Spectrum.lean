import StageGrowth.Generator
import StageGrowth.Reduction
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Matrix
open scoped Matrix

namespace StageGrowth

private theorem left_first {n : ℕ} (u : Fin (n+1) → ℂ) :
    (u ᵥ* offspring n) 0 = 2*u (Fin.last n) := by
  simp [vecMul, dotProduct, Fin.sum_univ_castSucc, offspring, offspringMatrix, mul_comm]

private theorem left_next {n : ℕ} (u : Fin (n+1) → ℂ) (j : Fin n) :
    (u ᵥ* offspring n) j.succ = u j.castSucc := by
  simp [vecMul, dotProduct, Fin.sum_univ_castSucc, offspring, offspringMatrix, Pi.single_apply]

theorem left_geometric {n : ℕ} {a : ℂ} (ha : a^(n+1) = 2) :
    (fun i : Fin (n+1) => a⁻¹^i.val) ᵥ* offspring n = a • (fun i => a⁻¹^i.val) := by
  have ha0 : a ≠ 0 := by intro hz; simp [hz] at ha
  funext i
  induction i using Fin.cases with
  | zero =>
    simp only [left_first, Fin.val_last, Pi.smul_apply, smul_eq_mul, Fin.val_zero, pow_zero, mul_one]
    rw [← ha, pow_succ', mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ ha0), mul_one]
  | succ j =>
    simp only [left_next, Fin.val_castSucc, Pi.smul_apply, smul_eq_mul, Fin.val_succ, pow_succ']
    field_simp

noncomputable def stageRoot (m : ℕ) (k : Fin m) : ℂ :=
  (divisionRoot m : ℂ) * Complex.exp (2 * Real.pi * Complex.I / m) ^ k.val

theorem root_list {m : ℕ} (hm : 0 < m) (a : ℂ) :
    a^m = 2 ↔ ∃ k : Fin m, a = stageRoot m k := by
  letI : NeZero m := ⟨hm.ne'⟩
  have hp := Complex.isPrimitiveRoot_exp m hm.ne'
  have hr : (divisionRoot m : ℂ)^m = 2 := by exact_mod_cast divisionRoot_pow hm
  have hr0 : (divisionRoot m : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (1/(m:ℝ))).ne'
  constructor
  · intro h
    obtain ⟨k,hk,hpow⟩ := hp.eq_pow_of_pow_eq_one (ξ := a/divisionRoot m)
      (by rw [div_pow, h, hr]; norm_num)
    refine ⟨⟨k,hk⟩, ?_⟩
    simp only [stageRoot, hpow]
    field_simp
  · rintro ⟨k,rfl⟩
    rw [stageRoot, mul_pow, hr, ← pow_mul, Nat.mul_comm, pow_mul, hp.pow_eq_one, one_pow, mul_one]

/-- Both displayed eigenvectors of Proposition 6. Their first coordinate is one. -/
theorem geometric_eigenvectors {n : ℕ} (rate : ℂ) (k : Fin (n+1)) :
    let a := stageRoot (n+1) k
    let A := generator (n := n) (fun _ => rate)
    (A *ᵥ (fun i => a^i.val) = (rate*(a-1)) • (fun i => a^i.val)) ∧
    ((fun i => a⁻¹^i.val) ᵥ* A = (rate*(a-1)) • (fun i => a⁻¹^i.val)) := by
  dsimp only
  let a := stageRoot (n+1) k
  have ha : a^(n+1) = 2 := (root_list (Nat.succ_pos n) a).mpr ⟨k,rfl⟩
  constructor
  · funext i
    rw [generator_action, right_geometric ha]
    simp [a]
    ring
  · let u : Fin (n+1) → ℂ := fun i => a⁻¹^i.val
    change u ᵥ* (diagonal (fun _ => rate) * (offspring n - 1)) = _ • u
    have hu : u ᵥ* diagonal (fun _ => rate) = rate • u := by
      ext i
      simp [vecMul_diagonal, mul_comm]
    rw [← vecMul_vecMul, hu, smul_vecMul, vecMul_sub, vecMul_one, left_geometric ha]
    ext i
    simp [u, a]
    ring

/-- Distinct indices give distinct eigenvalues, as used in the last sentence
of the paper's proof. -/
theorem spectrum_injective {n : ℕ} {rate : ℂ} (hr : rate ≠ 0) :
    Function.Injective (fun k : Fin (n+1) => rate*(stageRoot (n+1) k-1)) := by
  intro i j h
  have ha := sub_left_inj.mp (mul_left_cancel₀ hr h)
  have hr0 : (divisionRoot (n+1) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _).ne'
  exact Fin.ext ((Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero n)).pow_inj i.isLt j.isLt
    (mul_left_cancel₀ hr0 ha))

/-- The indexed spectrum is exhaustive: an additional eigenvalue would give
n+2 linearly independent vectors in a space of dimension n+1. -/
theorem spectrum_list {n : ℕ} {rate ρ : ℂ} (hr : rate ≠ 0) :
    (∃ v : Fin (n+1) → ℂ, v ≠ 0 ∧ generator (fun _ => rate) *ᵥ v = ρ • v) ↔
    ∃ k : Fin (n+1), ρ = rate * (stageRoot (n+1) k - 1) := by
  let f : Module.End ℂ (Fin (n+1) → ℂ) := (generator (n := n) (fun _ => rate)).mulVecLin
  let value := fun k : Fin (n+1) => rate * (stageRoot (n+1) k - 1)
  let vector := fun (k i : Fin (n+1)) => stageRoot (n+1) k ^ i.val
  have eig (k) : f.HasEigenvector (value k) (vector k) := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr (geometric_eigenvectors rate k).1, ?_⟩
    intro hz
    have := congrFun hz 0
    simp [vector] at this
  constructor
  · rintro ⟨v,hv,he⟩
    by_contra absent
    push Not at absent
    let vals : Option (Fin (n+1)) → ℂ := Option.elim' ρ value
    let vecs : Option (Fin (n+1)) → Fin (n+1) → ℂ := Option.elim' v vector
    have inj : Function.Injective vals := by
      intro i j h
      cases i <;> cases j with
      | none => first | rfl | exact False.elim (absent _ h.symm)
      | some j => first | exact False.elim (absent j h) | exact congrArg some (spectrum_injective hr h)
    have allEig (i) : f.HasEigenvector (vals i) (vecs i) := by
      cases i with
      | none => exact ⟨Module.End.mem_eigenspace_iff.mpr he,hv⟩
      | some k => exact eig k
    have bound := (f.eigenvectors_linearIndependent' vals inj vecs allEig).fintype_card_le_finrank
    simp at bound
  · rintro ⟨k,rfl⟩
    exact ⟨vector k,(eig k).2,(geometric_eigenvectors rate k).1⟩

/-- The “up to nonzero scalar multiples” clause. The scalar is the
first component; hence a nonzero eigenvector has nonzero first component. -/
theorem geometric_coordinates {n : ℕ} {rate : ℂ} (hr : rate ≠ 0) (k : Fin (n+1))
    (v : Fin (n+1) → ℂ) :
    let a := stageRoot (n+1) k
    let A := generator (n := n) (fun _ => rate)
    (A *ᵥ v = (rate*(a-1)) • v → ∀ i, v i = a^i.val * v 0) ∧
    (v ᵥ* A = (rate*(a-1)) • v → ∀ i, v i = a⁻¹^i.val * v 0) := by
  dsimp only
  let a := stageRoot (n+1) k
  have ha : a^(n+1) = 2 := (root_list (Nat.succ_pos n) a).mpr ⟨k,rfl⟩
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  constructor
  · intro h
    apply right_coordinates
    funext i
    have eq := congrFun h i
    rw [generator_action] at eq
    change rate * (_ - _) = (rate*(a-1))*v i at eq
    change _ = a*v i
    apply mul_left_cancel₀ hr
    linear_combination eq
  · intro h
    have diag : v ᵥ* diagonal (fun _ => rate) = rate • v := by
      ext i
      simp [vecMul_diagonal, mul_comm]
    unfold generator at h
    rw [← vecMul_vecMul, diag, smul_vecMul, vecMul_sub, vecMul_one] at h
    intro i
    induction i using Fin.induction with
    | zero => simp
    | succ j ih =>
      have eq := congrFun h j.succ
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, left_next] at eq
      change rate*(v j.castSucc-v j.succ) = rate*(a-1)*v j.succ at eq
      have step : v j.castSucc = a * v j.succ := by
        apply mul_left_cancel₀ hr
        linear_combination eq
      change v j.succ = a⁻¹ ^ (j.val+1) * v 0
      change v j.castSucc = a⁻¹ ^ j.val * v 0 at ih
      rw [pow_succ', mul_assoc, ← ih, step, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul]

end StageGrowth
