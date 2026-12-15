import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic

open Set Matrix
open scoped Matrix

namespace StageGrowth

/-- Existence step in Perron–Frobenius. A positive matrix P commuting with
B sends any nonzero nonnegative vector to a positive one. For the stage
cycle, a power of I+B supplies such a P for the shifted generator. Maximize λ under Bx ≥ λx on the simplex. If a coordinate is
strict, applying P makes every coordinate strict and λ can be increased. -/
theorem perron_exists_of_positive_commuting {ι : Type*} [Fintype ι] [Nonempty ι]
    (B P : Matrix ι ι ℝ) (nn : ∀ i j, 0 ≤ B i j) (pos : ∀ i j, 0 < P i j)
    (comm : B*P = P*B) :
    ∃ (d : ℝ) (v : ι → ℝ), 0 ≤ d ∧ (∀ i, 0 < v i) ∧ B *ᵥ v = d • v := by
  classical
  let C := ∑ i, ∑ j, B i j
  let S := (Icc 0 C ×ˢ stdSimplex ℝ ι) ∩ {p : ℝ × (ι → ℝ) | ∀ i, p.1*p.2 i ≤ (B *ᵥ p.2) i}
  have compact : IsCompact S := by
    apply (isCompact_Icc.prod (isCompact_stdSimplex ℝ ι)).inter_right
    have closed (i : ι) : IsClosed {p : ℝ × (ι → ℝ) | p.1*p.2 i ≤ (B *ᵥ p.2) i} := by
      apply isClosed_le
      · fun_prop
      · simp only [mulVec,dotProduct]; fun_prop
    simpa only [Set.setOf_forall] using isClosed_iInter closed
  have improve (t : ℝ) (y : ι → ℝ) (ht : 0 ≤ t) (hy : ∀ i, 0 ≤ y i)
      (hs : 0 < ∑ i, y i) (bound : ∀ i, t*y i ≤ (B *ᵥ y) i) :
      ∃ x, (t,x) ∈ S := by
    let x := fun i => y i/(∑ j, y j)
    have simplex : x ∈ stdSimplex ℝ ι := ⟨fun i => div_nonneg (hy i) hs.le,by
      simp only [x,← Finset.sum_div,div_self hs.ne']⟩
    have feas (i) : t*x i ≤ (B *ᵥ x) i := by
      change t*(y i/_) ≤ ∑ j, B i j*(y j/_)
      simp_rw [mul_div_assoc',← Finset.sum_div]
      exact div_le_div_of_nonneg_right (bound i) hs.le
    have upper : t ≤ C := calc
      t = ∑ i, t*x i := by rw [← Finset.mul_sum,simplex.2,mul_one]
      _ ≤ ∑ i, (B *ᵥ x) i := Finset.sum_le_sum fun i _ => feas i
      _ ≤ C := by
        apply Finset.sum_le_sum
        intro i _
        exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (nn i j)
          (mem_Icc_of_mem_stdSimplex simplex j).2
    exact ⟨x,⟨⟨⟨ht,upper⟩,simplex⟩,feas⟩⟩
  have nonempty : S.Nonempty := by
    obtain ⟨x,hx⟩ := improve 0 (fun _ => 1) le_rfl (fun _ => zero_le_one)
      (by simpa using Fintype.card_pos (α := ι)) (fun i => by
        simpa [mulVec,dotProduct] using (Finset.sum_nonneg (s := Finset.univ)
          (fun j _ => nn i j)))
    exact ⟨_,hx⟩
  obtain ⟨⟨d,x⟩,h,maximal⟩ := compact.exists_isMaxOn nonempty continuous_fst.continuousOn
  have hd : 0 ≤ d := h.1.1.1
  have hx : x ∈ stdSimplex ℝ ι := h.1.2
  have feas : ∀ i, d*x i ≤ (B *ᵥ x) i := h.2
  have some_pos : ∃ k, 0 < x k := by
    by_contra! h
    have Z (i) : x i = 0 := le_antisymm (h i) (hx.1 i)
    have := hx.2
    simp [Z] at this
  let y := P *ᵥ x
  have hy (i) : 0 < y i := by
    obtain ⟨k,hk⟩ := some_pos
    exact Finset.sum_pos' (fun j _ => mul_nonneg (pos i j).le (hx.1 j))
      ⟨k,Finset.mem_univ _,mul_pos (pos i k) hk⟩
  have row (i) : (B *ᵥ y) i = ∑ j, P i j*(B *ᵥ x) j := by
    dsimp only [y]
    rw [mulVec_mulVec,comm,← mulVec_mulVec]
    rfl
  by_cases eq : ∀ i, d*x i = (B *ᵥ x) i
  · refine ⟨d,y,hd,hy,?_⟩
    ext i
    rw [row]
    simp_rw [← eq, mul_left_comm (P i _) d,← Finset.mul_sum]
    rfl
  · push Not at eq
    obtain ⟨k,hk⟩ := eq
    have strict (i) : d*y i < (B *ᵥ y) i := calc
      _ = ∑ j, P i j*(d*x j) := by
        simp_rw [mul_left_comm (P i _) d, ← Finset.mul_sum]; rfl
      _ < _ := by
        rw [row]
        apply Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (feas j) (pos i j).le)
        exact ⟨k,Finset.mem_univ _,mul_lt_mul_of_pos_left ((feas k).lt_of_ne hk) (pos i k)⟩
    obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (fun i => (B *ᵥ y) i/y i)
      Finset.univ_nonempty
    have grow := (lt_div_iff₀ (hy j)).mpr (strict j)
    obtain ⟨z,hz⟩ := improve _ y (hd.trans grow.le) (fun i => (hy i).le)
      (Finset.sum_pos (fun i _ => hy i) Finset.univ_nonempty) (fun i =>
        (le_div_iff₀ (hy i)).mp (hj i (Finset.mem_univ _)))
    exact (grow.not_ge (maximal hz)).elim

end StageGrowth
