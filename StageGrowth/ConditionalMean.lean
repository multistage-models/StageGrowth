import StageGrowth.HistoryFlux
import StageGrowth.MeanSemigroup

open MeasureTheory Matrix Set Filter Topology
open scoped NNReal Matrix

namespace StageGrowth

/-- Integrating the random counts over an event observed by time s gives
a row vector which follows the same mean ODE from s onward. -/
theorem event_mean_ode {n : ℕ} (a : Fin (n+1)) (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    (s : ℝ≥0) {E : Set (Clocks (n+1) 1)} (obs : MeasurableSet[countFiltration (fun _ => a) s] E) :
    let m (v : ℝ) (i : Fin (n+1)) := ∫ ω in E, (stageCount (fun _ => a) v ω i : ℝ) ∂clockLaw 1 r hr
    (∀ i, ContinuousOn (fun v => m v i) (Ici (s:ℝ))) ∧ ∀ t ≥ (s:ℝ), ∀ i,
      HasDerivWithinAt (fun v => m v i)
        (incoming (fun k => r k*m t k) i - r i*m t i) (Ici t) t := by
  let st := fun _ : Fin 1 => a
  let μ := clockLaw 1 r hr
  let N (v : ℝ) (i : Fin (n+1)) (ω : Clocks (n+1) 1) : ℝ := stageCount st v ω i
  let m (v : ℝ) (i : Fin (n+1)) := ∫ ω in E, N v i ω ∂μ
  apply stageBalance_ode r s m (m s) (event_stage_intervalIntegrable st r hr ((countFiltration st).le s _ obs))
  intro i t ht
  let D (v : ℝ) (i : Fin (n+1)) (ω : Clocks (n+1) 1) : ℝ := (cellsExited st ω v i).ncard
  let diff (i : Fin (n+1)) (ω : Clocks (n+1) 1) := D t i ω - D s i ω
  let F (i : Fin (n+1)) := r i * ∫ v in (s:ℝ)..t, m v i
  have flux (i) : ∫ ω in E, diff i ω ∂μ = F i :=
    stage_exits_on_history st r hr i s ⟨t,s.coe_nonneg.trans ht⟩ ht obs
  have di (i) : IntegrableOn (diff i) E μ :=
    ((exit_count_integrable st r hr t i).sub (exit_count_integrable st r hr s i)).integrableOn
  have ni (v) (i) : IntegrableOn (N v i) E μ := (stageCount_integrable st r hr v i).integrableOn
  have eq : ∀ᵐ ω ∂μ.restrict E, N t i ω =
      N s i ω + incoming (fun j => diff j ω) i - diff i ω := by
    apply ae_restrict_of_ae
    filter_upwards [locallyFinite_ae st r hr,clocks_positive (f := 1) r hr] with ω hf hw
    induction i using Fin.cases with
    | zero =>
      have bal (v : ℝ) (hv : 0 ≤ v) : N v 0 ω + D v 0 ω =
          ((if a = 0 then 1 else 0 : ℕ) : ℝ) + 2 * D v (Fin.last n) ω := by
        dsimp only [N,D,st]
        exact_mod_cast stage_balance_first a ω hf hw hv
      change N t 0 ω = N s 0 ω + 2 * (D t _ ω - D s _ ω) - (D t 0 ω - D s 0 ω)
      linarith [bal s s.coe_nonneg,bal t (s.coe_nonneg.trans ht)]
    | succ j =>
      have bal (v : ℝ) (hv : 0 ≤ v) : N v j.succ ω + D v j.succ ω =
          ((if a = j.succ then 1 else 0 : ℕ) : ℝ) + D v j.castSucc ω := by
        dsimp only [N,D,st]
        exact_mod_cast stage_balance_next a j ω hf hw hv
      change N t j.succ ω = N s j.succ ω + (D t _ ω - D s _ ω) - (D t j.succ ω - D s j.succ ω)
      linarith [bal s s.coe_nonneg,bal t (s.coe_nonneg.trans ht)]
  have he := integral_congr_ae eq
  induction i using Fin.cases with
  | zero =>
    change _ = ∫ ω in E, (N s 0 ω + 2*diff (Fin.last n) ω - diff 0 ω) ∂μ at he
    rw [integral_sub (f := fun ω => N s 0 ω + 2 * diff (Fin.last n) ω) ((ni s 0).add ((di (Fin.last n)).const_mul 2)) (di 0),
      integral_add (ni s 0) ((di (Fin.last n)).const_mul 2),integral_const_mul,flux,flux] at he
    exact he
  | succ j =>
    change _ = ∫ ω in E, (N s j.succ ω + diff j.castSucc ω - diff j.succ ω) ∂μ at he
    rw [integral_sub (f := fun ω => N s j.succ ω + diff j.castSucc ω) ((ni s j.succ).add (di j.castSucc)) (di j.succ),integral_add (ni s j.succ) (di j.castSucc),flux,flux] at he
    exact he

end StageGrowth
