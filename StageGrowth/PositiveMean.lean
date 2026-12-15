import StageGrowth.Nonexplosion

open MeasureTheory ProbabilityTheory

namespace StageGrowth

private theorem exp_interval_masses {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    0 < expMeasure r (Set.Iic x) ∧ 0 < expMeasure r (Set.Ioi x) := by
  letI := isProbabilityMeasure_expMeasure hr
  have hc := cdf_expMeasure_eq hr x
  rw [cdf_eq_real, if_pos hx.le] at hc
  have a : 0 < (expMeasure r).real (Set.Iic x) := by
    rw [hc,sub_pos,Real.exp_lt_one_iff]
    exact neg_neg_of_pos (mul_pos hr hx)
  have b : 0 < (expMeasure r).real (Set.Ioi x) := by
    rw [← Set.compl_Iic,measureReal_compl measurableSet_Iic, hc, probReal_univ]
    linarith [Real.exp_pos (-(r*x))]
  exact ⟨(ENNReal.toReal_pos_iff.mp a).1,(ENNReal.toReal_pos_iff.mp b).1⟩

/-- The positive-regularity argument of Proposition 3(iii). If the target
stage precedes the founder's starting stage, follow one daughter after the
first division. Otherwise follow the founder. Short preceding waiting times
and one target waiting time longer than t have positive joint probability. -/
theorem expectedMatrix_entry_pos {n : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    {t : ℝ} (ht : 0 < t) (i j : Fin (n+1)) : 0 < (expectedMatrix r hr t i j).re := by
  classical
  let start := fun _ : Fin 1 => i
  let root : Cell 1 := (0,[])
  let child : Cell 1 := (0,[false])
  let c := if i ≤ j then root else child
  let x := t / (2*(n+1 : ℕ))
  have hx : 0 < x := by dsimp [x]; positivity
  have time : (n+1:ℕ)*x + (n+1:ℕ)*x = t := by dsimp [x]; push_cast; field_simp; ring
  let μ := clockLaw 1 r hr
  let S : Finset (Cell 1 × Fin (n+1)) := {root,child} ×ˢ Finset.univ
  let I (p : Cell 1 × Fin (n+1)) := if p = (c,j) then Set.Ioi t else Set.Iic x
  let E := Set.pi (↑S : Set _) I
  have ci : c = root ∨ c = child := by by_cases h : i ≤ j <;> simp [c,h]
  have memS (d : Cell 1) (hd : d = root ∨ d = child) (k : Fin (n+1)) : (d,k) ∈ S := by
    simpa [S] using hd
  have prob : 0 < μ E := by
    letI (p : Cell 1 × Fin (n+1)) : IsProbabilityMeasure (expMeasure (r p.2)) :=
      isProbabilityMeasure_expMeasure (hr _)
    change 0 < Measure.infinitePi (fun p : Cell 1 × Fin (n+1) => expMeasure (r p.2)) (Set.pi S I)
    rw [Measure.infinitePi_pi _ (fun p _ => by dsimp [I]; split <;> measurability)]
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro p _
    dsimp [I]
    split
    · exact (exp_interval_masses (hr _) ht).2.ne'
    · exact (exp_interval_masses (hr _) hx).1.ne'
  rw [expectedMatrix, integral_complex_ofReal, Complex.ofReal_re]
  change 0 < ∫ ω, (stageCount start t ω j : ℝ) ∂μ
  apply (integral_pos_iff_support_of_nonneg (μ := μ) (f := fun ω => (stageCount start t ω j : ℝ))
    (fun _ => Nat.cast_nonneg _) (stageCount_integrable start r hr t j)).mpr
  apply prob.trans_le
  apply measure_mono_ae
  filter_upwards [locallyFinite_ae start r hr, clocks_positive (f := 1) r hr] with ω hf hw
  intro event
  have small (d : Cell 1) (hd : d = root ∨ d = child) (k : Fin (n+1)) (h : (d,k) ≠ (c,j)) :
      ω (d,k) ≤ x := by simpa [I,h] using event (d,k) (memS d hd k)
  have large : t < ω (c,j) := by simpa [I] using event (c,j) (memS c ci j)
  have upper (d : Cell 1) (N : ℕ) (hd : d = root ∨ d = child)
      (skip : ∀ k : Fin (n+1), k.val < N → (d,k) ≠ (c,j)) :
      elapsed start ω d N ≤ (n+1:ℕ)*x := by
    unfold elapsed
    calc
      _ ≤ ∑ _k : Fin (n+1), x := by
        apply Finset.sum_le_sum
        intro k _
        split_ifs with h
        · exact small d hd k (skip k h.2)
        · exact hx.le
      _ = _ := by simp
  have born : birthTime start ω c.1 c.2 ≤ (n+1:ℕ)*x := by
    by_cases h : i ≤ j
    · simp [c,h,root,birthTime]; positivity
    · have hne : root ≠ c := by simp [c,h,root,child]
      simpa [c,h,root,child,birthTime] using upper root (n+1) (Or.inl rfl)
        (fun k _ eq => hne (congrArg Prod.fst eq))
  have entry := upper c j.val ci (fun k hk eq => (ne_of_lt hk) (congrArg Fin.val (congrArg Prod.snd eq)))
  have init : initialStage start c ≤ j := by by_cases h : i ≤ j <;> simp [c,root,child,h,initialStage,start]
  have duration : ω (c,j) ≤ elapsed start ω c (j.val+1) := by
    unfold elapsed
    apply le_trans _ (Finset.single_le_sum (a := j) (fun k _ => ?_) (Finset.mem_univ _))
    · simp [init]
    · split_ifs
      · exact (hw _).le
      · exact le_rfl
  have occupied : c ∈ cellsInStage start ω t j :=
    ⟨init, by linarith, by linarith [birth_nonneg start hw c.1 c.2]⟩
  have fin : (cellsInStage start ω t j).Finite := (hf t).subset fun d hd =>
    le_trans (le_add_of_nonneg_right (elapsed_nonneg start hw d _)) hd.2.1
  have positive : 0 < stageCount start t ω j := (Set.ncard_pos fin).mpr ⟨_,occupied⟩
  change (stageCount start t ω j : ℝ) ≠ 0
  exact_mod_cast positive.ne'

end StageGrowth
