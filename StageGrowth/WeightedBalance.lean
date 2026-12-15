import StageGrowth.PerronGrid

open MeasureTheory Matrix Set

namespace StageGrowth

/-- On each genealogy, weighted cell counts equal the founder's weight
plus the cumulative stage exits, each multiplied by the change in weight
at that stage. -/
theorem weighted_stage_balance {n : ℕ} (a : Fin (n+1)) (ω : Clocks (n+1) 1)
    (hf : locallyFinite (fun _ => a) ω) (hw : ∀ p, 0 < ω p) (w : Fin (n+1) → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑ i, w i * (stageCount (fun _ => a) t ω i : ℝ)) = w a +
      ∑ i, ((cellsExited (fun _ => a) ω t i).ncard:ℝ) * ((offspringMatrix ℝ n *ᵥ w) i - w i) := by
  let st := fun _ : Fin 1 => a
  let N (i) := (stageCount st t ω i : ℝ)
  let D (i) := ((cellsExited st ω t i).ncard : ℝ)
  let init (i : Fin (n+1)) : ℝ := if a = i then 1 else 0
  let O := offspringMatrix ℝ n
  have bal : N + D = init + D ᵥ* O := by
    funext j
    induction j using Fin.cases with
    | zero =>
      have e := stage_balance_first a ω hf hw ht
      have row : (D ᵥ* O) 0 = 2*D (Fin.last n) := by
        simp [O,vecMul,dotProduct,Fin.sum_univ_castSucc,offspringMatrix,mul_comm]
      simp only [Pi.add_apply, row,init]
      dsimp only [N,D,st]
      exact_mod_cast e
    | succ j =>
      have e := stage_balance_next a j ω hf hw ht
      have row : (D ᵥ* O) j.succ = D j.castSucc := by
        simp [O,vecMul,dotProduct,Fin.sum_univ_castSucc,offspringMatrix,Pi.single_apply]
      simp only [Pi.add_apply,row,init]
      dsimp only [N,D,st]
      exact_mod_cast e
  have e := congrArg (fun x : Fin (n+1) → ℝ => x ⬝ᵥ w) bal
  simp only [add_dotProduct,← dotProduct_mulVec] at e
  have iw : init ⬝ᵥ w = w a := by simp [init,dotProduct,ite_mul]
  rw [iw] at e
  rw [show (∑ i, w i * (stageCount st t ω i : ℝ)) = N ⬝ᵥ w from
    Finset.sum_congr rfl fun i _ => mul_comm ..]
  change _ = w a + D ⬝ᵥ (O *ᵥ w - w)
  rw [dotProduct_sub]
  linarith

/-- A nonnegative change at each replacement makes the weighted count
nondecreasing in real time. -/
theorem weighted_count_monotone {n : ℕ} (a : Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (w : Fin (n+1) → ℝ)
    (jump : ∀ i, 0 ≤ (offspringMatrix ℝ n *ᵥ w) i - w i) :
    ∀ᵐ ω ∂clockLaw 1 r hr, MonotoneOn (fun t => ∑ i, w i*(stageCount (fun _ => a) t ω i : ℝ)) (Ici 0) := by
  let st := fun _ : Fin 1 => a
  filter_upwards [locallyFinite_ae st r hr,clocks_positive (f := 1) r hr] with ω hf hc
  intro s hs t ht hst
  dsimp only
  rw [weighted_stage_balance a ω hf hc w hs,weighted_stage_balance a ω hf hc w ht]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro i _
  have sub : cellsExited st ω s i ⊆ cellsExited st ω t i := fun _ h => ⟨h.1,h.2.trans hst⟩
  have fin : (cellsExited st ω t i).Finite := (hf t).subset fun c h =>
    (le_add_of_nonneg_right (elapsed_nonneg st hc c _)).trans h.2
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard sub fin)) (jump i)

theorem perron_weight_jump {n : ℕ} (r w : Fin (n+1) → ℝ) (d : ℝ)
    (eig : generator (fun i => (r i : ℂ)) *ᵥ (fun i => (w i : ℂ)) =
      (d:ℂ) • (fun i => (w i : ℂ))) (i : Fin (n+1)) :
    r i*((offspringMatrix ℝ n *ᵥ w) i - w i) = d*w i := by
  have eq := congrFun eig i
  rw [generator_action] at eq
  induction i using Fin.lastCases with
  | last => simpa [mulVec,offspring,offspringMatrix,single_dotProduct] using congrArg Complex.re eq
  | cast j => simpa [mulVec,offspring,offspringMatrix,single_dotProduct] using congrArg Complex.re eq

/-- The unscaled Perron-weighted population increases at every replacement.
For stage i the weight increment is d wᵢ / rᵢ, by the eigenvector equation. -/
theorem perron_weight_monotone {n : ℕ} (a : Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (w : Fin (n+1) → ℝ) (hw : ∀ i, 0 < w i) (d : ℝ) (hd : 0 < d)
    (eig : generator (fun i => (r i : ℂ)) *ᵥ (fun i => (w i : ℂ)) =
      (d:ℂ) • (fun i => (w i : ℂ))) :
    ∀ᵐ ω ∂clockLaw 1 r hr, MonotoneOn (fun t => ∑ i, w i*(stageCount (fun _ => a) t ω i : ℝ)) (Ici 0) := by
  apply weighted_count_monotone a r hr
  intro i
  exact nonneg_of_mul_nonneg_right ((perron_weight_jump r w d eig i).symm ▸ (mul_pos hd (hw i)).le) (hr i)

end StageGrowth
