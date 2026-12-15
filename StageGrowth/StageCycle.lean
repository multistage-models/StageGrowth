import StageGrowth.PerronExistence
import StageGrowth.Model

open Matrix
open scoped Matrix

namespace StageGrowth

/-- Adding the maximal rate to the diagonal gives this nonnegative matrix.
We use its real entries in the Perron–Frobenius argument. -/
noncomputable def shiftedCycle {n : ℕ} (r : Fin (n+1) → ℝ) (c : ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  diagonal r * offspringMatrix ℝ n + diagonal (fun i => c-r i)

theorem shiftedCycle_complex {n : ℕ} (r : Fin (n+1) → ℝ) (c : ℝ) :
    (shiftedCycle r c).map Complex.ofReal =
      generator (fun i => (r i : ℂ)) + (c:ℂ) • 1 := by
  have cast (i j : Fin (n+1)) : (offspringMatrix ℝ n i j : ℂ) = offspring n i j := by
    induction i using Fin.lastCases with
    | last => by_cases h : j = 0 <;> simp [offspring,offspringMatrix,h]
    | cast k => by_cases h : j = k.succ <;> simp [offspring,offspringMatrix,h]
  ext i j
  simp only [shiftedCycle,generator,mul_sub,mul_one,Matrix.map_apply,Matrix.add_apply,
    Matrix.sub_apply,Matrix.diagonal_mul,Complex.ofReal_add,Complex.ofReal_mul,cast,
    Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Matrix.diagonal_apply]
  by_cases h : i = j <;> simp [h]
  ring

theorem shiftedCycle_nonneg {n : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i) (c : ℝ)
    (hc : ∀ i, r i ≤ c) (i j : Fin (n+1)) : 0 ≤ shiftedCycle r c i j := by
  apply add_nonneg
  · rw [Matrix.diagonal_mul]
    apply mul_nonneg (hr _).le
    induction i using Fin.lastCases <;> simp [offspringMatrix,Pi.single_apply] <;> split_ifs <;> norm_num
  · simp only [Matrix.diagonal_apply]; split_ifs <;> first | exact sub_nonneg.mpr (hc _) | exact le_rfl

/-- Irreducibility of the stage cycle used in Proposition 3(i). Every stage can
advance to stage zero through division and from there reach any target.
The identity lets shorter paths wait until all have the same length. -/
theorem shiftedCycle_positive_power {n : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    (c : ℝ) (hc : ∀ i, r i ≤ c) :
    let B := shiftedCycle r c
    ∃ k : ℕ, ∀ i j, 0 < ((1+B)^k) i j := by
  let B := shiftedCycle r c
  let Q : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := 1+B
  have bn := shiftedCycle_nonneg r hr c hc
  have nn (i j) : 0 ≤ Q i j := add_nonneg (by simp [Matrix.one_apply]; split_ifs <;> norm_num) (bn i j)
  have diag (i) : 0 < Q i i := add_pos_of_pos_of_nonneg (by simp) (bn i i)
  have edge (i : Fin n) : 0 < Q i.castSucc i.succ := by
    have ne : i.castSucc ≠ i.succ := Fin.ne_of_lt i.castSucc_lt_succ
    simp [Q,B,shiftedCycle,Matrix.diagonal_mul,ne,
      offspringMatrix,hr]
  have div : 0 < Q (Fin.last n) 0 := by
    have h : 0 < (diagonal r * offspringMatrix ℝ n) (Fin.last n) 0 := by
      simp [Matrix.diagonal_mul,offspringMatrix,hr]
    change 0 < (1 : Matrix _ _ ℝ) _ _ + (_ + diagonal _ _ _)
    apply add_pos_of_nonneg_of_pos (by simp [Matrix.one_apply]; split_ifs <;> norm_num)
    apply add_pos_of_pos_of_nonneg h
    simp only [Matrix.diagonal_apply]; split_ifs <;> first | exact sub_nonneg.mpr (hc _) | exact le_rfl
  have powers (k : ℕ) (i j) : 0 ≤ (Q^k) i j := by
    induction k generalizing i j with
    | zero => simp [Matrix.one_apply]; split_ifs <;> norm_num
    | succ k ih =>
      rw [pow_succ,Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (nn l j)
  have join (a b : ℕ) (i l j : Fin (n+1)) (h : 0 < (Q^a) i l) (h' : 0 < (Q^b) l j) :
      0 < (Q^(a+b)) i j := by
    rw [pow_add,Matrix.mul_apply]
    exact Finset.sum_pos' (fun k _ => mul_nonneg (powers a i k) (powers b k j))
      ⟨l,Finset.mem_univ _,mul_pos h h'⟩
  have stay (k : ℕ) (i) : 0 < (Q^k) i i := by
    induction k with
    | zero => simp
    | succ k ih => exact join k 1 i i i ih (by simpa using diag i)
  have pad {a b : ℕ} (h : a ≤ b) {i j} (q : 0 < (Q^a) i j) : 0 < (Q^b) i j := by
    simpa [Nat.add_sub_of_le h] using join a (b-a) i j j q (stay _ j)
  have from0 (j : Fin (n+1)) : 0 < (Q^j.val) 0 j := by
    induction j using Fin.induction with
    | zero => simp
    | succ i ih => exact join _ 1 0 _ _ ih (by simpa using edge i)
  have toLast (i : Fin (n+1)) : 0 < (Q^(n-i.val)) i (Fin.last n) := by
    induction i using Fin.reverseInduction with
    | last => simp
    | cast i ih =>
      have step := join 1 (n-i.succ.val) i.castSucc i.succ (Fin.last n) (by simpa using edge i) ih
      convert step using 2
      simp
      omega
  refine ⟨(n+1)+n,fun i j => join (n+1) n i 0 j ?_ (pad (by omega) (from0 j))⟩
  exact pad (by omega) (join (n-i.val) 1 i _ 0 (toLast i) (by simpa using div))

end StageGrowth
