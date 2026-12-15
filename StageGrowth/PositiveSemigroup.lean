import StageGrowth.PerronMoment

open Matrix Set

namespace StageGrowth

/-- A positive one-step mean matrix contracts observables of stationary
mean zero. Subtracting a positive multiple of w uᵀ preserves its action
on those observables and reduces every weighted row sum. -/
theorem centered_mean_decay {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (M : ℝ → Matrix ι ι ℝ) (w u : ι → ℝ) (hw : ∀ i, 0 < w i) (hu : ∀ i, 0 < u i)
    (pair : u ⬝ᵥ w = 1) (d : ℝ)
    (nn : ∀ t ≥ 0, ∀ i j, 0 ≤ M t i j) (pos : ∀ i j, 0 < M 1 i j)
    (right : ∀ t ≥ 0, M t *ᵥ w = Real.exp (d*t) • w)
    (left : ∀ t ≥ 0, u ᵥ* M t = Real.exp (d*t) • u)
    (step : ∀ t ≥ 0, M (1+t) = M 1 * M t)
    (v : ι → ℝ) (center : u ⬝ᵥ v = 0) :
    ∃ ε > 0, ∃ K > 0, ∀ t ≥ 0, ∀ i, |(M t *ᵥ v) i| ≤ K*w i*Real.exp ((d-ε)*t) := by
  classical
  let ratios (p : ι × ι) := M 1 p.1 p.2 / (Real.exp d*w p.1*u p.2)
  obtain ⟨p,_,hmin⟩ := Finset.exists_min_image Finset.univ ratios Finset.univ_nonempty
  let η := min (ratios p) (1/2)
  have eta : 0 < η := lt_min (div_pos (pos ..) (mul_pos (mul_pos (Real.exp_pos _) (hw _)) (hu _))) (by norm_num)
  let q := 1-η
  have qp : 0 < q := by dsimp [q,η]; linarith [min_le_right (ratios p) (1/2:ℝ)]
  have qlt : q < 1 := by dsimp [q]; linarith
  let B (i j : ι) := M 1 i j - (η*Real.exp d*w i)*u j
  have bn (i j) : 0 ≤ B i j := by
    have h := (le_div_iff₀ (mul_pos (mul_pos (Real.exp_pos d) (hw i)) (hu j))).mp
      ((min_le_left (ratios p) (1/2:ℝ)).trans (hmin (i,j) (Finset.mem_univ _)))
    dsimp [B]
    linarith only [show η*Real.exp d*w i*u j ≤ M 1 i j by convert h using 1; ring]
  have pairing (x : ι → ℝ) (i) : (∑ j, B i j*x j) =
      (M 1 *ᵥ x) i - (η*Real.exp d*w i)*(u ⬝ᵥ x) := by
    simp only [B,sub_mul,mul_assoc,Finset.sum_sub_distrib,mulVec,dotProduct,Finset.mul_sum]
  have row (i) : (∑ j, B i j*w j) = Real.exp d*q*w i := by
    rw [pairing,right 1 (by norm_num),pair]
    simp [q]; ring
  let R (t : ℝ) := M t *ᵥ v
  have rc (t : ℝ) (ht : 0 ≤ t) : u ⬝ᵥ R t = 0 := by
    rw [show R t = M t *ᵥ v from rfl,dotProduct_mulVec,left t ht,smul_dotProduct,center,smul_zero]
  have contract (t : ℝ) (ht : 0 ≤ t) (C : ℝ) (hb : ∀ j, |R t j| ≤ C*w j) (i) :
      |R (1+t) i| ≤ (C*Real.exp d*q)*w i := by
    have eq := pairing (R t) i
    rw [rc t ht,mul_zero,sub_zero] at eq
    change |(M (1+t) *ᵥ v) i| ≤ _
    rw [step t ht,← mulVec_mulVec,← eq]
    calc
      _ ≤ ∑ j, |B i j * R t j| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ j, C*(B i j*w j) := Finset.sum_le_sum fun j _ => by
        rw [abs_mul,abs_of_nonneg (bn i j)]
        convert mul_le_mul_of_nonneg_left (hb j) (bn i j) using 1; ring
      _ = _ := by rw [← Finset.mul_sum,row]; ring
  let K := 1 + ∑ j, |v j| / w j
  have kp : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (hw j).le)
  have base (t) (ht : 0 ≤ t) (i) : |R t i| ≤ K*Real.exp (d*t)*w i := by
    change |∑ j, M t i j*v j| ≤ _
    calc
      _ ≤ ∑ j, |M t i j*v j| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ j, K*(M t i j*w j) := Finset.sum_le_sum fun j _ => by
        have h := Finset.single_le_sum (f := fun j => |v j|/w j)
          (fun j _ => div_nonneg (abs_nonneg _) (hw j).le) (Finset.mem_univ j)
        have h' : |v j| ≤ K*w j := (div_le_iff₀ (hw j)).mp (by dsimp [K]; linarith)
        rw [abs_mul,abs_of_nonneg (nn t ht i j)]
        convert mul_le_mul_of_nonneg_left h' (nn t ht i j) using 1; ring
      _ = _ := by
        rw [← Finset.mul_sum,show (∑ j, M t i j*w j) = (M t *ᵥ w) i from rfl,right t ht]
        simp [mul_assoc]
  have iter (k : ℕ) (s : ℝ) (hs : 0 ≤ s) (i) :
      |R (k+s) i| ≤ K*Real.exp (d*(k+s))*q^k*w i := by
    induction k generalizing i with
    | zero => simpa using base s hs i
    | succ k ih =>
      rw [Nat.cast_succ,show (k:ℝ)+1+s=1+(k+s) by ring]
      apply (contract _ (by positivity) _ ih i).trans_eq
      rw [show d*(1+(k+s)) = d*(k+s)+d by ring,Real.exp_add,pow_succ]
      ring
  let ε := -Real.log q
  have ep : 0 < ε := neg_pos.mpr (Real.log_neg qp qlt)
  refine ⟨ε,ep,K*Real.exp ε,mul_pos kp (Real.exp_pos _),?_⟩
  intro t ht i
  let k := ⌊t⌋₊
  have kl : (k:ℝ) ≤ t := Nat.floor_le ht
  have kh : t < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have estimate := iter k (t-k) (sub_nonneg.mpr kl) i
  rw [add_sub_cancel,← Real.exp_log qp,← Real.exp_nat_mul] at estimate
  apply estimate.trans
  rw [show Real.log q = -ε by simp [ε],mul_assoc K,← Real.exp_add]
  have h : d*t+(k:ℝ)* -ε ≤ ε+(d-ε)*t := by nlinarith [mul_nonneg ep.le (sub_nonneg.mpr kh.le)]
  calc
    _ ≤ K*Real.exp (ε+(d-ε)*t)*w i :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) kp.le) (hw i).le
    _ = _ := by rw [Real.exp_add]; ring

end StageGrowth
