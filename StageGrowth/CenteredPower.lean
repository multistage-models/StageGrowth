import StageGrowth.MeanContraction

open Matrix MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator

namespace StageGrowth

private theorem mean_observable {n : ℕ} (a : Fin (n+1)) (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    (v : Fin (n+1) → ℝ) (t : ℝ) :
    (∫ ω, countCoordinate (fun _ : Fin 1 => a) (fun i => (v i : ℂ)) t ω ∂clockLaw 1 r hr) =
      ((realMean r hr t *ᵥ v) a : ℂ) := by
  let st := fun _ : Fin 1 => a
  unfold countCoordinate
  have int (i) := (stageCount_integrable st r hr t i).ofReal.const_mul (v i : ℂ)
  rw [integral_finsetSum _ (fun i _ => by simpa only [Complex.ofReal_natCast] using int i)]
  simp only [realMean,mulVec,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,integral_const_mul,
    ← integral_complex_ofReal,Complex.ofReal_natCast]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

/-- Averaging the second-moment ODE over founder types with the left
Perron weights gives Y' = dY + 2 u_last r_last |m₀|². Only division
contributes a cross term. -/
private theorem aggregate_second_ode {n : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    (v u : Fin (n+1) → ℝ) (d : ℝ)
    (left : (fun i => (u i : ℂ)) ᵥ* generator (fun i => (r i : ℂ)) = (d:ℂ) • (fun i => (u i : ℂ))) :
    let F (t : ℝ) (j : Fin (n+1)) := coordinateSecond j r hr (fun i => (v i : ℂ)) t
    let Y (t : ℝ) := u ⬝ᵥ F t
    let J := Fin.last n
    ContinuousOn Y (Ici 0) ∧ ∀ t ≥ 0, HasDerivWithinAt Y
      (d*Y t + (2*u J*r J)*((realMean r hr t *ᵥ v) 0)^2) (Ici t) t := by
  let A := generator (fun i => (r i : ℂ))
  let ξ := fun i => (v i : ℂ)
  let F (t : ℝ) (j : Fin (n+1)) := coordinateSecond j r hr ξ t
  let B (t : ℝ) := ‖(meanMatrix A t *ᵥ ξ) 0‖^2
  have matrixCont : Continuous (meanMatrix A) := continuous_iff_continuousAt.mpr fun t =>
    (mean_derivative A t).continuousAt
  have cb : Continuous B := (((continuous_apply 0).comp
    (matrixCont.matrix_mulVec (continuous_const (y := ξ)))).norm).pow 2
  have eq (t : ℝ) (ht : 0 ≤ t) : (meanMatrix A t *ᵥ ξ) 0 = ((realMean r hr t *ᵥ v) 0 : ℂ) := by
    rw [← stochastic_mean_semigroup r hr t ht,← realMean_complex]
    simp only [ξ,mulVec,dotProduct,Matrix.map_apply,Complex.ofReal_sum,Complex.ofReal_mul]
  have ode := coordinateSecond_ode_of_mean r hr ξ B cb (fun t ht => by rw [mean_observable]; dsimp only [B]; rw [eq t ht])
  refine ⟨continuousOn_finsetSum _ (fun j _ => continuousOn_const.mul (ode.1 j)),?_⟩
  intro t ht
  have deriv := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => (ode.2 t ht i).const_mul (u i))
  apply deriv.congr_deriv
  let J := Fin.last n
  let G (i : Fin (n+1)) := r i*((offspringMatrix ℝ n *ᵥ F t) i - F t i)
  have gen (i : Fin (n+1)) : (A *ᵥ (fun j => (F t j : ℂ))) i = (G i : ℂ) := by
    rw [generator_action]
    induction i using Fin.lastCases <;> simp [G,offspring,offspringMatrix,mulVec,single_dotProduct]
  have weighted : u ⬝ᵥ G = d*(u ⬝ᵥ F t) := by
    have e := dotProduct_mulVec (fun i => (u i : ℂ)) A (fun i => (F t i : ℂ))
    rw [left,smul_dotProduct,smul_eq_mul] at e
    simpa only [dotProduct,gen,← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.ofReal_inj] using e
  have split (i : Fin (n+1)) : u i*(r i*(successorMoment (F t) (B t) i - F t i)) =
      u i*G i + (if i = J then (2*u J*r J)*B t else 0) := by
    induction i using Fin.lastCases with
    | last => simp [J,successorMoment,G,offspringMatrix,mulVec,single_dotProduct]; ring
    | cast j => simp [J,successorMoment,G,offspringMatrix,mulVec,single_dotProduct,Fin.castSucc_ne_last]
  change (∑ i, u i*(r i*(successorMoment (F t) (B t) i - F t i))) = _
  simp_rw [split]
  rw [Finset.sum_add_distrib,show ∑ i, u i*G i = _ from weighted]
  simp [B,eq t ht,J,F,ξ]

/-- Every centered real observable has a second moment of strictly smaller
exponential order than twice the Perron rate. -/
theorem centered_second_bound {n : ℕ} (a : Fin (n+1)) (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    (w u : Fin (n+1) → ℝ) (hw : ∀ i, 0 < w i) (hu : ∀ i, 0 < u i) (pair : u ⬝ᵥ w = 1)
    (d : ℝ) (hd : 0 < d)
    (right : generator (fun i => (r i : ℂ)) *ᵥ (fun i => (w i : ℂ)) = (d:ℂ) • (fun i => (w i : ℂ)))
    (left : (fun i => (u i : ℂ)) ᵥ* generator (fun i => (r i : ℂ)) = (d:ℂ) • (fun i => (u i : ℂ)))
    (v : Fin (n+1) → ℝ) (center : u ⬝ᵥ v = 0)
    (positiveMean : ∀ i j, 0 < (expectedMatrix r hr 1 i j).re :=
      expectedMatrix_entry_pos r hr zero_lt_one) :
    ∃ b < 2*d, ∃ C > 0, ∀ t ≥ 0, coordinateSecond a r hr (fun i => (v i : ℂ)) t ≤ C*Real.exp (b*t) := by
  obtain ⟨ε,ep,K,kp,mean⟩ := stochastic_centered_mean_decay r hr w u hw hu pair d right left v center positiveMean
  let F (t : ℝ) (j : Fin (n+1)) := coordinateSecond j r hr (fun i => (v i : ℂ)) t
  let Y (t : ℝ) := u ⬝ᵥ F t
  let J := Fin.last n
  let c := 2*u J*r J
  have cp : 0 ≤ c := mul_nonneg (mul_nonneg (by norm_num) (hu _).le) (hr _).le
  let b := max (d+d/2) (2*(d-ε))
  have db : d < b := (by linarith : d < d+d/2).trans_le (le_max_left ..)
  have bd : b < 2*d := max_lt (by linarith) (by linarith)
  let C := c*(K*w 0)^2
  have Cn : 0 ≤ C := mul_nonneg cp (sq_nonneg _)
  let H := 1 + max (Y 0) 0 + C/(b-d)
  have base : Y 0 < H := by dsimp [H]; linarith [le_max_left (Y 0) 0,div_nonneg Cn (sub_pos.mpr db).le]
  have mult : C < (b-d)*H := by
    have e : (b-d)*(C/(b-d)) = C := by field_simp [sub_ne_zero.mpr db.ne']
    dsimp [H]
    nlinarith [mul_nonneg (sub_pos.mpr db).le (le_max_right (Y 0) 0)]
  have hp : 0 < H := pos_of_mul_pos_right (Cn.trans_lt mult) (sub_pos.mpr db).le
  have forcing (t : ℝ) (ht : 0 ≤ t) : c*((realMean r hr t *ᵥ v) 0)^2 ≤ C*Real.exp (b*t) := by
    have m := pow_le_pow_left₀ (abs_nonneg _) (mean t ht 0) 2
    rw [sq_abs,mul_pow,← Real.exp_nat_mul] at m
    have le : (2:ℕ)*((d-ε)*t) ≤ b*t := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right (le_max_right (d+d/2) (2*(d-ε))) ht]
    exact (mul_le_mul_of_nonneg_left m cp).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr le) Cn)
  have ode := aggregate_second_ode r hr v u d left
  refine ⟨b,bd,H/u a,div_pos hp (hu a),fun t ht => ?_⟩
  have fence (x) : HasDerivAt (fun s => H*Real.exp (b*s)) (H*(Real.exp (b*x)*b)) x := by
    simpa only [id_eq,mul_one] using ((((hasDerivAt_id x).const_mul b).exp).const_mul H)
  have bound : Y t ≤ H*Real.exp (b*t) := image_le_of_deriv_right_lt_deriv_boundary
    (ode.1.mono Icc_subset_Ici_self) (fun x hx => ode.2 x hx.1)
    (by simpa using base.le) fence (fun x hx e => by
      change d*Y x + c*_ < _
      change Y x = _ at e
      rw [e]
      nlinarith [forcing x hx.1,mul_lt_mul_of_pos_right mult (Real.exp_pos (b*x))]) ⟨ht,le_rfl⟩
  have term : u a*F t a ≤ Y t := Finset.single_le_sum (f := fun i => u i*F t i)
    (fun i _ => mul_nonneg (hu i).le (integral_nonneg (fun _ => sq_nonneg _))) (Finset.mem_univ _)
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (hu a)).mpr ((mul_comm ..).trans_le (term.trans bound))

end StageGrowth
