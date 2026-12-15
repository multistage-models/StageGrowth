import StageGrowth.Pairing
import StageGrowth.SpectralBounds
import StageGrowth.Bounds

open Matrix MeasureTheory
open scoped Matrix

namespace StageGrowth.Paper

/-- The normalized positive left eigenvector in the homogeneous model. -/
theorem geometric_perron_left (n : ℕ) {r : ℝ} (hr : 0 < r) :
    PerronLeft (fun _ : Fin (n+1) => r) (growthRate (n+1) r)
      (fun i => stageWeight (n+1) (divisionRoot (n+1))⁻¹ i.val) := by
  let R := divisionRoot (n+1)
  have hR : 1 < R := Real.one_lt_rpow (by norm_num) (by positivity)
  have hq : 0 < R⁻¹ := inv_pos.mpr (by linarith)
  let Z := ∑ k ∈ Finset.range (n+1), (R⁻¹)^k
  have hZ : 0 < Z := Finset.sum_pos (fun i _ => pow_pos hq i) (by simp)
  have root0 : stageRoot (n+1) 0 = (R : ℂ) := by simp [stageRoot, R]
  have g : (growthRate (n+1) r : ℂ) = (r : ℂ)*((R:ℂ)-1) := by simp [growthRate,R]
  refine ⟨mul_pos hr (sub_pos.mpr hR),fun i => div_pos (pow_pos hq _) hZ, ?_, ?_, ?_⟩
  · change (∑ i : Fin (n+1), (R⁻¹)^i.val / Z) = 1
    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range, div_self hZ.ne']
  · have eq := (geometric_eigenvectors (r:ℂ) (0 : Fin (n+1))).2
    rw [root0] at eq
    let v := fun i : Fin (n+1) => ((R:ℂ)⁻¹)^i.val
    have normed : (fun i : Fin (n+1) => (stageWeight (n+1) R⁻¹ i.val : ℂ)) = (Z:ℂ)⁻¹ • v := by
      ext i
      change ((R⁻¹^i.val / Z : ℝ) : ℂ) = _
      simp [v, div_eq_mul_inv, mul_comm]
    rw [normed, smul_vecMul, show v ᵥ* generator (fun _ => (r:ℂ)) = _ from eq, g]
    exact smul_comm _ _ _
  · intro z hz hne
    obtain ⟨k,hk⟩ := (spectrum_list (by exact_mod_cast hr.ne' : (r:ℂ) ≠ 0)).mp hz
    have distinct : stageRoot (n+1) k ≠ (R:ℂ) := by
      intro h
      exact hne (hk.trans (by rw [h,g]))
    have gap := real_part_gap (z := stageRoot (n+1) k) (c := 0) (r := R)
      (by simp [R,norm_stageRoot]) distinct
    rw [hk]
    simpa [growthRate,R] using mul_lt_mul_of_pos_left (sub_lt_sub_right gap 1) hr

/-- Theorem 4 suffices for the homogeneous limits used in the reduction.
The proof invokes Theorem 5 for the proportions and Proposition 6 for the eigenpair. -/
theorem homogeneousLimits_of_theorem4 (growth : PopulationGrowthStatement)
    {n f : ℕ} (start : Fin (f+1) → Fin (n+1)) (r : ℝ) (hr : 0 < r) :
    HomogeneousLimits start r hr := by
  have p := geometric_perron_left n hr
  let model := homogeneous n r hr
  have H := growth n f model start _ _ p
  have fractions := (limitingProportions_of_theorem4 growth model start _ _ p).1
  obtain ⟨_,_,path⟩ := H
  filter_upwards [path,fractions] with ω h h'
  exact ⟨h.2.2,h'⟩

end StageGrowth.Paper
