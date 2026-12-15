import StageGrowth.Spectrum
import StageGrowth.Nonresonance

open Matrix
open scoped Matrix

namespace StageGrowth

/-- Lemma 12. The shifted generator is an invertible complex matrix. -/
theorem shifted_generator_isUnit {n : ℕ} {rate : ℝ} (hr : 0 < rate)
    {ρ : ℂ} (he : ∃ v : Fin (n+1) → ℂ, v ≠ 0 ∧
      generator (fun _ => (rate : ℂ)) *ᵥ v = ρ • v) (ha : ρ.re ≠ 0) :
    IsUnit (1 - (2*(ρ.re : ℂ))⁻¹ • generator (n := n) (fun _ => (rate : ℂ))) := by
  let A := generator (n := n) (fun _ => (rate : ℂ))
  let b := 2*(ρ.re : ℂ)
  have hb : b ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast ha)
  have hr' : (rate : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  change IsUnit (1 - b⁻¹ • A)
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hs
  obtain ⟨v,hv,heq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
  rw [sub_mulVec, one_mulVec, smul_mulVec, sub_eq_zero] at heq
  have hbEig : A *ᵥ v = b • v := by
    conv_rhs => rw [heq, smul_smul, mul_inv_cancel₀ hb, one_smul]
  obtain ⟨i,hi⟩ := (spectrum_list hr').mp he
  obtain ⟨j,hj⟩ := (spectrum_list hr').mp ⟨v,hv,hbEig⟩
  have root (k : Fin (n+1)) := (root_list (Nat.succ_pos n) (stageRoot _ k)).mpr ⟨k,rfl⟩
  have hne := spectrum_nonresonant (Nat.succ_pos n) (root i) (root j) hr
  rw [← hi, ← hj] at hne
  exact hne rfl

end StageGrowth
