import StageGrowth.Daughters
import StageGrowth.SquareIntegrable

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate

namespace StageGrowth

/-- The unscaled eigenvector coordinate, for any vector of weights and any
finite founder population. The transpose pairing is bilinear. -/
noncomputable def countCoordinate {n f : ℕ} (start : Fin f → Fin (n+1)) (ξ : Fin (n+1) → ℂ)
    (t : ℝ) (ω : Clocks (n+1) f) := ∑ i, ξ i * (stageCount start t ω i : ℂ)

theorem countCoordinate_measurable {n f : ℕ} (start : Fin f → Fin (n+1)) (ξ : Fin (n+1) → ℂ)
    (t : ℝ) : Measurable (countCoordinate start ξ t) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_const.mul
    ((measurable_of_countable (f := fun z : ℕ => (z:ℂ))).comp (stageCount_measurable start t i))

/-- Joint measurability permits observing the daughters at a random time
determined by their mother's division. -/
theorem countCoordinate_joint {n f : ℕ} (start : Fin f → Fin (n+1)) (ξ : Fin (n+1) → ℂ) :
    Measurable (fun p : ℝ × Clocks (n+1) f => countCoordinate start ξ p.1 p.2) := by
  apply Finset.measurable_fun_sum
  intro i _
  apply measurable_const.mul
  apply (measurable_of_countable (f := fun z : ℕ => (z:ℂ))).comp
  apply measurable_ncard.comp
  apply measurable_set_iff.mpr
  intro c
  apply measurable_to_prop
  simpa only [Set.preimage,Set.mem_singleton_iff,eq_iff_iff,iff_true] using cell_occupied_meas start i c

private theorem independent_square_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℂ} (ind : IndepFun X Y μ) (mx : Measurable X)
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    (∫ ω, ‖X ω + Y ω‖^2 ∂μ) = (∫ ω, ‖X ω‖^2 ∂μ) + (∫ ω, ‖Y ω‖^2 ∂μ) +
      2 * ((∫ ω, X ω ∂μ) * conj (∫ ω, Y ω ∂μ)).re := by
  let Z (ω) := conj (Y ω)
  have iz : IndepFun X Z μ := ind.comp measurable_id Complex.continuous_conj.measurable
  have iy : Integrable Y μ := hy.integrable (by norm_num)
  have izInt : Integrable Z μ := (RCLike.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.integrable_comp iy
  have ip : Integrable (fun ω => X ω * Z ω) μ := iz.integrable_mul (hx.integrable (by norm_num)) izInt
  have split (ω) : ‖X ω + Y ω‖^2 = ‖X ω‖^2 + ‖Y ω‖^2 + 2 * (X ω * Z ω).re := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_add,Z]
  have ix2 := (memLp_two_iff_integrable_sq_norm hx.1).mp hx
  have iy2 := (memLp_two_iff_integrable_sq_norm hy.1).mp hy
  simp_rw [split]
  rw [integral_add (f := fun ω => ‖X ω‖^2 + ‖Y ω‖^2) (g := fun ω => 2 * (X ω * Z ω).re) (ix2.add iy2) (ip.re.const_mul 2),
    integral_add ix2 iy2,integral_const_mul]
  have re := integral_re ip
  change (∫ ω, (X ω * Z ω).re ∂μ) = (∫ ω, X ω * Z ω ∂μ).re at re
  rw [re,iz.integral_fun_mul_eq_mul_integral mx.aestronglyMeasurable izInt.1]
  simp [Z,integral_conj]

/-- At fixed time after division, the two daughters' coordinates add.
Their second moments add together with twice the squared norm of their
common first moment. This accounts for the cross term at branching. -/
theorem daughter_second_moment {n : ℕ} (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    (ξ : Fin (n+1) → ℂ) (t : ℝ) :
    let X := countCoordinate (fun _ : Fin 1 => 0) ξ t
    let Y := countCoordinate (fun _ : Fin 2 => 0) ξ t
    let μ := clockLaw 1 r hr
    (∫ ω, ‖Y ω‖^2 ∂clockLaw 2 r hr) = 2 * (∫ ω, ‖X ω‖^2 ∂μ) + 2 * ‖∫ ω, X ω ∂μ‖^2 := by
  let μ := clockLaw 1 r hr
  let ν := clockLaw 2 r hr
  let X := countCoordinate (fun _ : Fin 1 => 0) ξ t
  let Y := countCoordinate (fun _ : Fin 2 => 0) ξ t
  let Z (k : Fin 2) := X ∘ founderClocks k
  have mx : Measurable X := countCoordinate_measurable _ _ _
  have law (k : Fin 2) : MeasurePreserving (founderClocks k) ν μ := ⟨founder_measurable _,founder_law ..⟩
  have mz (k) : Measurable (Z k) := mx.comp (law k).measurable
  have lp (k) : MemLp (Z k) 2 ν := (coordinate_memLp_two _ r hr ξ t).comp_measurePreserving (law k)
  have ind : IndepFun (Z 0) (Z 1) ν :=
    ((founderClocks_independent (f := 2) r hr).indepFun (by decide : (0 : Fin 2) ≠ 1)).comp mx mx
  have sum : ∀ᵐ ω ∂ν, Y ω = Z 0 ω + Z 1 ω := by
    filter_upwards [stageCount_founder_sum (fun _ : Fin 2 => (0 : Fin (n+1))) r hr] with ω h
    change (∑ i, ξ i * (stageCount _ t ω i : ℂ)) = _
    simp_rw [h t,Fin.sum_univ_two,Nat.cast_add,mul_add,Finset.sum_add_distrib]
    rfl
  have ix (k) : (∫ ω, Z k ω ∂ν) = ∫ ω, X ω ∂μ := by
    rw [← (law k).map_eq,integral_map (law k).measurable.aemeasurable mx.aestronglyMeasurable]
    rfl
  have ixx (k) : (∫ ω, ‖Z k ω‖^2 ∂ν) = ∫ ω, ‖X ω‖^2 ∂μ := by
    rw [← (law k).map_eq,integral_map (law k).measurable.aemeasurable (mx.norm.pow_const 2).aestronglyMeasurable]
    rfl
  change (∫ ω, ‖Y ω‖^2 ∂ν) = _
  rw [integral_congr_ae (sum.mono (fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h)),
    independent_square_sum ind (mz 0) (lp 0) (lp 1),ixx,ixx,ix,ix,
    Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  ring

end StageGrowth
