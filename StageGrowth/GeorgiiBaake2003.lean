import StageGrowth.PerronSurvival
import StageGrowth.CenteredLimit
import StageGrowth.Survival

/-!
# Georgii and Baake (2003), Theorem 2.1(b)

The continuous-time multitype Kesten–Stigum theorem specialized to the stage process.
A particle of type i has deterministic offspring vector given by row i of the offspring
matrix. The bounded second moments of this model give the single-founder limit and its
expectation. At the first division the two daughter families are independent.
See https://doi.org/10.1239/aap/1067436336.
-/

open MeasureTheory Matrix Filter Set Topology

namespace StageGrowth.GeorgiiBaake2003

/-- Equation (2.4). The integral is against the offspring law of the parent type. -/
def OffspringLLogL (n : ℕ) : Prop :=
  ∀ i j : Fin (n+1), (∫⁻ K : Fin (n+1) → ℕ, ENNReal.ofReal ((K j : ℝ) * Real.log (K j))
    ∂Measure.dirac (offspringMatrix ℕ n i)) < ⊤

/-- The offspring bound in Theorem 4 implies the cited moment condition. -/
theorem offspring_lLogL (n : ℕ) : OffspringLLogL n := by
  intro i j
  rw [lintegral_dirac]
  exact (ENNReal.ofReal_le_ofReal (offspring_log_bound n i j)).trans_lt ENNReal.ofReal_lt_top

/-- At every nonnegative time at least one stage is occupied. -/
def Survives {n : ℕ} (a : Fin (n+1)) (ω : Clocks (n+1) 1) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∃ j, 0 < stageCount (fun _ => a) t ω j

/-- Adding K times the Perron weight to the indicator of stage j makes
its count nondecreasing. Only transitions out of stage j can decrease
the indicator, by at most one, and K times the Perron increment there is one. -/
private theorem compensated_stage_monotone {n : ℕ} (a j : Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (w : Fin (n+1) → ℝ) (hw : ∀ i, 0 < w i) (d : ℝ) (hd : 0 < d)
    (eig : generator (fun i => (r i : ℂ)) *ᵥ (fun i => (w i : ℂ)) = (d:ℂ) • (fun i => (w i : ℂ))) :
    let K := r j/(d*w j)
    let g := Pi.single j (1:ℝ) + K • w
    ∀ᵐ ω ∂clockLaw 1 r hr, MonotoneOn (fun t => ∑ i, g i*(stageCount (fun _ => a) t ω i : ℝ)) (Ici 0) := by
  let K := r j/(d*w j)
  let e : Fin (n+1) → ℝ := Pi.single j (1:ℝ)
  let O := offspringMatrix ℝ n
  apply weighted_count_monotone
  intro i
  have pos : 0 ≤ (O *ᵥ e) i := by
    induction i using Fin.lastCases with
    | last => simp [O,mulVec,offspringMatrix,e,Pi.single_apply]; split_ifs <;> norm_num
    | cast k => simp [O,mulVec,offspringMatrix,e,Pi.single_apply]; split_ifs <;> norm_num
  have jump := perron_weight_jump r w d eig i
  have inc : (O *ᵥ w) i - w i = d*w i / r i := (eq_div_iff (hr i).ne').mpr ((mul_comm ..).trans jump)
  change 0 ≤ (O *ᵥ (e + K • w)) i - (e + K • w) i
  rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  have kpos : 0 ≤ K := (div_pos (hr j) (mul_pos hd (hw j))).le
  by_cases same : i = j
  · subst i
    have one : K*((O *ᵥ w) j - w j) = 1 := by rw [inc]; dsimp [K]; field_simp [(hw j).ne',(hr j).ne',hd.ne']
    simp only [e,Pi.single_eq_same] at *
    linarith only [pos,show K*(O *ᵥ w) j-K*w j = 1 by linarith only [one, mul_sub K ((O *ᵥ w) j) (w j)]]
  · have zero : e i = 0 := Pi.single_eq_of_ne same _
    rw [zero,zero_add]
    have up := mul_nonneg kpos (show 0 ≤ (O *ᵥ w) i-w i by rw [inc]; exact div_nonneg (mul_pos hd (hw i)).le (hr i).le)
    linarith only [pos,up,mul_sub K ((O *ᵥ w) i) (w i)]

/-- Pass from convergence of the Perron coordinate to all stage coordinates
on the same event, using the centered second-moment bound. -/
private theorem stage_vector_limit {n : ℕ} (a : Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (positiveMean : ∀ i j, 0 < (expectedMatrix r hr 1 i j).re)
    (d : ℝ) (hd : 0 < d) (u w : Fin (n+1) → ℝ) (hu : ∀ i, 0 < u i)
    (hw : ∀ i, 0 < w i) (pair : u ⬝ᵥ w = 1)
    (left : (fun i => (u i : ℂ)) ᵥ* generator (fun i => (r i : ℂ)) = (d:ℂ) • (fun i => (u i : ℂ)))
    (eig : generator (fun i => (r i : ℂ)) *ᵥ (fun i => (w i : ℂ)) = (d:ℂ) • (fun i => (w i : ℂ)))
    (W : Clocks (n+1) 1 → ℝ) (lim : ∀ᵐ ω ∂clockLaw 1 r hr,
      Tendsto (fun t => normalizedWeightedCount a w d t ω) atTop (𝓝 (W ω))) :
    ∀ᵐ ω ∂clockLaw 1 r hr, ∀ j, Tendsto
      (fun t => Real.exp (-d*t)*(stageCount (fun _ => a) t ω j : ℝ)) atTop (𝓝 (W ω*u j)) := by
  let e (j : Fin (n+1)) : Fin (n+1) → ℝ := Pi.single j (1:ℝ)
  let v (j) := e j - u j • w
  let K (j) := r j/(d*w j)
  let g (j) := e j + K j • w
  have centered (j) : u ⬝ᵥ v j = 0 := by simp [v,e,dotProduct_sub,dotProduct_smul,pair,dotProduct_single]
  have grid (j) := centered_grid_limit a r hr w u hw hu pair d hd eig left (v j) (centered j) positiveMean
  have mono (j) := compensated_stage_monotone a j r hr w hw d hd eig
  filter_upwards [lim,ae_all_iff.mpr grid,ae_all_iff.mpr mono] with ω hW hz increasing
  intro j
  let S (t : ℝ) (i : Fin (n+1)) := (stageCount (fun _ : Fin 1 => a) t ω i : ℝ)
  let X (z : Fin (n+1) → ℝ) (t : ℝ) := normalizedWeightedCount a z d t ω
  let y (t : ℝ) := Real.exp (-d*t)*S t j
  have vEq (t : ℝ) : X (v j) t = y t - u j * X w t := by
    change Real.exp _ * ((e j - u j • w) ⬝ᵥ S t) = _ - _ * (Real.exp _ * (w ⬝ᵥ S t))
    simp only [e,sub_dotProduct,single_dotProduct,one_mul,smul_dotProduct,smul_eq_mul,y]
    ring
  have gEq (t : ℝ) : X (g j) t = y t + K j * X w t := by
    change Real.exp _ * ((e j + K j • w) ⬝ᵥ S t) = _ + _ * (Real.exp _ * (w ⬝ᵥ S t))
    simp only [e,add_dotProduct,single_dotProduct,one_mul,smul_dotProduct,smul_eq_mul,y]
    ring
  have along : Tendsto (fun k : ℕ => Real.sqrt k) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have wlim : Tendsto (X w) atTop (𝓝 (W ω)) := hW
  have sampled := wlim.comp along
  have ylim : Tendsto (fun k : ℕ => y (Real.sqrt k)) atTop (𝓝 (u j * W ω)) := by
    have z := (hz j).add (sampled.const_mul (u j))
    simp only [zero_add] at z
    apply z.congr'
    exact .of_forall fun k => by
      change X (v j) (Real.sqrt k) + u j*X w (Real.sqrt k) = y (Real.sqrt k)
      rw [vEq,sub_add_cancel]
  have glim : Tendsto (X (g j)) atTop (𝓝 (u j*W ω + K j*W ω)) := by
    apply continuous_limit_of_sqrt_grid (increasing j)
    exact (ylim.add (sampled.const_mul (K j))).congr' (.of_forall fun k => (gEq _).symm)
  have finish := glim.sub (wlim.const_mul (K j))
  rw [add_sub_cancel_right,mul_comm (u j)] at finish
  exact finish.congr' (.of_forall fun t => by change X (g j) t-K j*X w t = y t; rw [gEq,add_sub_cancel_right])

/-- Conclusions of Theorem 2.1(b) for a family of limits indexed by founder type.
Here u is the left Perron vector and w the right vector with uᵀw = 1. -/
structure SingleFounderLimits {n : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    (d : ℝ) (u w : Fin (n+1) → ℝ) (W : Fin (n+1) → Clocks (n+1) 1 → ℝ) : Prop where
  measurable : ∀ a, Measurable (W a)
  integrable : ∀ a, Integrable (W a) (clockLaw 1 r hr)
  mean : ∀ a, (∫ ω, W a ω ∂clockLaw 1 r hr) = w a
  nonnegative : ∀ a, ∀ᵐ ω ∂clockLaw 1 r hr, 0 ≤ W a ω
  vectorLimit : ∀ a, ∀ᵐ ω ∂clockLaw 1 r hr, ∀ j, Tendsto
    (fun t => Real.exp (-d*t)*(stageCount (fun _ => a) t ω j : ℝ)) atTop (𝓝 (W a ω*u j))
  nontrivial_iff : (∀ a, 0 < clockLaw 1 r hr {ω | 0 < W a ω}) ↔ OffspringLLogL n
  positive_iff_survival : (∀ a, 0 < clockLaw 1 r hr {ω | 0 < W a ω}) →
    ∀ a, ∀ᵐ ω ∂clockLaw 1 r hr, 0 < W a ω ↔ Survives a ω

/-- Theorem 2.1(b) for exponential stage clocks with arbitrary positive rates.
Positivity of the mean matrix at time one supplies irreducibility in this instance. -/
theorem theorem2_1b {n : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    (positiveMean : ∀ i j, 0 < (expectedMatrix r hr 1 i j).re)
    (d : ℝ) (supercritical : 0 < d) (u w : Fin (n+1) → ℝ) (hu : ∀ i, 0 < u i)
    (hw : ∀ i, 0 < w i) (pair : u ⬝ᵥ w = 1)
    (left : (fun i => (u i : ℂ)) ᵥ* generator (fun i => (r i : ℂ)) = (d:ℂ) • (fun i => (u i : ℂ)))
    (right : generator (fun i => (r i : ℂ)) *ᵥ (fun i => (w i : ℂ)) = (d:ℂ) • (fun i => (w i : ℂ))) :
    ∃ W, SingleFounderLimits r hr d u w W := by
  choose W measurable integrable mean scalar using
    fun a => perron_coordinate_limit a r hr w hw d supercritical right
  have nonneg a := (scalar a).mono fun _ h => h.1
  refine ⟨W, measurable, integrable, mean, nonneg, ?_, ?_, ?_⟩
  · intro a
    exact stage_vector_limit a r hr positiveMean d supercritical u w hu hw pair left right
      (W a) ((scalar a).mono fun _ h => h.2)
  · -- Both sides hold here: offspring are bounded and the limit retains its positive mean.
    exact ⟨fun _ => offspring_lLogL n, fun _ a =>
      positive_probability_of_positive_mean (nonneg a) ((mean a).symm ▸ hw a)⟩
  · intro nontrivial a
    have pos := perron_limit_positive_of_nontrivial a r hr w d (W a) (W 0) (measurable 0)
      (scalar a) (scalar 0) (nontrivial 0)
    filter_upwards [pos, survives_ae (fun _ : Fin 1 => a) r hr] with ω positive surviving
    exact ⟨fun _ => surviving, fun _ => positive⟩

end StageGrowth.GeorgiiBaake2003
