import StageGrowth.ResidualLaw

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace StageGrowth

/-- A specified clock is the unique first clock and expires in B. -/
def firstClock {ι : Type*} (i : ι) (B : Set ℝ) : Set (ι → ℝ) :=
  {x | x i ∈ B ∧ ∀ j, j ≠ i → x i < x j}

theorem measurableSet_firstClock {ι : Type*} [Countable ι] (i : ι) {B : Set ℝ} (mB : MeasurableSet B) :
    MeasurableSet (firstClock i B) := by
  apply (mB.preimage (measurable_pi_apply i)).inter
  change MeasurableSet {x : ι → ℝ | ∀ j, ∀ _ : j ≠ i, x i < x j}
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

private theorem split_clock {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℝ) (hr : ∀ i, 0 < r i) (i : ι) :
    let J := Finset.univ.erase i
    let ν := Measure.pi fun j => expMeasure (r j)
    ν.map (fun x => (x i,fun j : J => x j)) =
      (expMeasure (r i)).prod (Measure.pi (fun j : J => expMeasure (r j))) := by
  let J := Finset.univ.erase i
  let ν := Measure.pi fun j => expMeasure (r j)
  letI (j : ι) := isProbabilityMeasure_expMeasure (hr j)
  have iid : iIndepFun (fun (j : ι) (x : ι → ℝ) => x j) ν :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have sep := iid.indepFun_finset {i} J (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i _))
    (fun j => measurable_pi_apply j)
  have independent : IndepFun (fun x : ι → ℝ => x i) (fun x => fun j : J => x j) ν :=
    sep.comp (measurable_pi_apply (⟨i,by simp⟩ : ({i} : Finset ι))) measurable_id
  have rest : ν.map (fun x => fun j : J => x j) = Measure.pi (fun j : J => expMeasure (r j)) := by
    refine ((iid.restrict J).map_fun_eq_pi_map (fun j => (measurable_pi_apply j.val).aemeasurable)).trans ?_
    exact congrArg Measure.pi (funext fun j => (measurePreserving_eval _ j.val).map_eq)
  exact (independent.map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_lambda _ fun j : J => measurable_pi_apply j.val).aemeasurable).trans
    (congrArg₂ Measure.prod (measurePreserving_eval _ i).map_eq rest)

theorem exponential_race {ι : Type*} [Fintype ι] (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (i : ι) {B : Set ℝ} (mB : MeasurableSet B) :
    (Measure.pi fun j => expMeasure (r j)) (firstClock i B) =
      ENNReal.ofReal (r i / ∑ j, r j) * expMeasure (∑ j, r j) B := by
  classical
  let J := Finset.univ.erase i
  let Q := ∑ j, r j
  let T := ∑ j : J, r j
  let k (t : ℝ) := ENNReal.ofReal (Real.exp (-(T * max t 0)))
  have mk : Measurable k := by dsimp [k]; fun_prop
  have sumRate : T + r i = Q := by
    change (∑ j : J, r j.val) + r i = _; rw [Finset.sum_coe_sort]; exact Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have qpos : 0 < Q := Finset.sum_pos' (fun j _ => (hr j).le) ⟨i,Finset.mem_univ i,hr i⟩
  letI (j : ι) := isProbabilityMeasure_expMeasure (hr j)
  letI (j : J) := isProbabilityMeasure_expMeasure (hr j.val)
  let H : Set (ℝ × (J → ℝ)) := {p | p.1 ∈ B ∧ ∀ j, p.1 < p.2 j}
  have mH : MeasurableSet H := by
    apply (mB.preimage measurable_fst).inter
    change MeasurableSet {p : ℝ × (J → ℝ) | ∀ j, p.1 < p.2 j}
    rw [setOf_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt measurable_fst ((measurable_pi_apply j).comp measurable_snd)
  have event : firstClock i B = (fun x : ι → ℝ => (x i,fun j : J => x j)) ⁻¹' H := by
    ext x; change (_ ∧ _) ↔ (_ ∧ _)
    apply and_congr_right; intro _
    exact ⟨fun h j => h j (Finset.ne_of_mem_erase j.property),fun h j ne => h ⟨j,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩⟩⟩
  have sectionMass (t : ℝ) : (Measure.pi fun j : J => expMeasure (r j)) (Prod.mk t ⁻¹' H) = B.indicator k t := by
    by_cases inB : t ∈ B
    · rw [indicator_of_mem inB,show Prod.mk t ⁻¹' H = univ.pi (fun _ : J => Ioi t) by ext; simp [H,inB],Measure.pi_pi]
      have tail (j : J) : expMeasure (r j) (Ioi t) = ENNReal.ofReal (Real.exp (-(r j * max t 0))) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        apply congrArg ENNReal.ofReal
        change (expMeasure (r j)).real (Ioi t) = _
        by_cases ht : 0 ≤ t
        · simpa [max_eq_left ht] using exponential_tail (hr j) ht
        · rw [max_eq_right (le_of_not_ge ht),← compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ,
            ← cdf_eq_real,cdf_expMeasure_eq (hr j),if_neg ht]; simp
      simp_rw [tail]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),← Real.exp_sum]
      simp [k,T,Finset.sum_neg_distrib,Finset.sum_mul]
    · simp [show Prod.mk t ⁻¹' H = ∅ by ext; simp [H,inB],inB]
  rw [event,← Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_lambda _ fun j : J => measurable_pi_apply j.val)) mH,
    split_clock r hr i,Measure.prod_apply mH]
  change (∫⁻ t, (Measure.pi fun j : J => expMeasure (r j)) (Prod.mk t ⁻¹' H) ∂expMeasure (r i)) = _
  rw [lintegral_congr sectionMass]
  rw [lintegral_indicator mB]
  change (∫⁻ t in B, k t ∂volume.withDensity (gammaPDF 1 (r i))) =
    ENNReal.ofReal (r i/Q) * (volume.withDensity (gammaPDF 1 Q)) B
  rw [setLIntegral_withDensity_eq_setLIntegral_mul volume (f := gammaPDF 1 (r i)) (measurable_gammaPDFReal 1 (r i)).ennreal_ofReal mk mB,
    withDensity_apply _ mB,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  by_cases ht : 0 ≤ t
  · simp only [Pi.mul_apply,gammaPDF,gammaPDFReal,if_pos ht,Real.rpow_one,Real.Gamma_one,div_one,
      sub_self,Real.rpow_zero,mul_one,k,max_eq_left ht]
    rw [← ENNReal.ofReal_mul (mul_nonneg (hr i).le (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul (div_nonneg (hr i).le qpos.le)]
    apply congrArg ENNReal.ofReal
    rw [mul_assoc,← Real.exp_add,show -(r i*t) + -(T*t) = -(Q*t) by rw [← sumRate]; ring]
    field_simp
  · simp [gammaPDF,gammaPDFReal,ht]

end StageGrowth
