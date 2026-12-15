import StageGrowth.MomentRegularity
import StageGrowth.Bounds
import StageGrowth.Spectrum

open MeasureTheory Matrix
open scoped Matrix

namespace StageGrowth.Paper

/-- Expected population size used in the denominator of D(t). -/
noncomputable def expectedTotal {n : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i) (t : ℝ) :=
  ∫ ω, total (stageCount (fun _ : Fin 1 => 0) t ω) ∂clockLaw 1 r hr

/-- The expected total is the sum of the first row of the mean matrix.
The entries of the geometric right Perron vector lie between one and two. -/
theorem expected_total_comparison (n : ℕ) {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    let N := expectedTotal (fun _ : Fin (n+1) => r) (fun _ => hr) t
    N ≤ Real.exp (growthRate (n+1) r*t) ∧ Real.exp (growthRate (n+1) r*t) ≤ 2*N := by
  let rates := fun _ : Fin (n+1) => r
  let st := fun _ : Fin 1 => (0 : Fin (n+1))
  let μ := clockLaw 1 rates (fun _ => hr)
  let m (i : Fin (n+1)) := ∫ ω, (stageCount st t ω i : ℝ) ∂μ
  let R := divisionRoot (n+1)
  let w (i : Fin (n+1)) := R^i.val
  let d := growthRate (n+1) r
  have one : 1 ≤ R := (Real.one_lt_rpow (by norm_num) (by positivity : 0 < 1 / ((n+1:ℕ):ℝ))).le
  have bounds (i) : 1 ≤ w i ∧ w i ≤ 2 :=
    ⟨one_le_pow₀ one, (pow_le_pow_right₀ one (show i.val ≤ n+1 from i.isLt.le)).trans_eq (divisionRoot_pow (Nat.succ_pos n))⟩
  have pos (i) : 0 ≤ m i := integral_nonneg (fun _ => Nat.cast_nonneg _)
  have he := (geometric_eigenvectors (r:ℂ) (0 : Fin (n+1))).1
  have eig : generator (fun _ : Fin (n+1) => (r:ℂ)) *ᵥ (fun i => (w i : ℂ)) =
      (d:ℂ) • (fun i => (w i : ℂ)) := by simpa [w,d,R,growthRate,stageRoot] using he
  have e := congrFun ((expected_eigenvectors rates (fun _ => hr) ht (d:ℂ) (fun i => (w i : ℂ))).1 eig) 0
  have e0 : ((expectedMatrix rates (fun _ => hr) t) 0) = fun j => (m j : ℂ) := by
    funext j
    simp only [expectedMatrix,integral_complex_ofReal,m,μ,st]
  change ((expectedMatrix rates (fun _ => hr) t) 0) ⬝ᵥ (fun i => (w i : ℂ)) = Complex.exp (t*(d:ℂ))*(w 0 : ℂ) at e
  rw [e0,show w 0 = 1 from pow_zero R] at e
  simp only [Complex.ofReal_one,mul_one,← Complex.ofReal_mul,← Complex.ofReal_exp,dotProduct,
    ← Complex.ofReal_sum,Complex.ofReal_inj] at e
  rw [mul_comm t d] at e
  have row := row_sum_comparison m w pos bounds
  dsimp only
  change expectedTotal rates _ t ≤ _ ∧ _ ≤ 2*expectedTotal rates _ t
  have tot : expectedTotal rates (fun _ => hr) t = ∑ i, m i :=
    integral_finsetSum _ (fun i _ => stageCount_integrable st rates (fun _ => hr) t i)
  simpa only [tot,one_mul,e] using row

end StageGrowth.Paper
