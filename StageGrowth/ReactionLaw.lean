import StageGrowth.NextReaction
import StageGrowth.ExponentialRace

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace StageGrowth

/-- At time s the next active clock to expire belongs to stage i, and the
waiting time until its expiration belongs to B. -/
def nextStage {n f : ℕ} (st : Fin f → Fin (n+1)) (s : ℝ≥0) (i : Fin (n+1)) (B : Set ℝ) :
    Set (Clocks (n+1) f) := {ω | ∃ p ∈ activeClocks st s ω, p.2 = i ∧ residualTime st s p ω ∈ B ∧
      ∀ a ∈ activeClocks st s ω, a ≠ p → residualTime st s p ω < residualTime st s a ω}

private theorem measurable_nextStage {n f : ℕ} (st : Fin f → Fin (n+1)) (s : ℝ≥0)
    (i : Fin (n+1)) {B : Set ℝ} (mB : MeasurableSet B) : MeasurableSet (nextStage st s i B) := by
  classical
  have occ (p : StageClock n f) : MeasurableSet {ω | p ∈ activeClocks st s ω} :=
    (cell_occupied_meas st p.2 p.1).preimage measurable_prodMk_left
  unfold nextStage
  rw [setOf_exists]
  apply MeasurableSet.iUnion
  intro p
  apply (occ p).inter
  apply (MeasurableSet.const _).inter
  apply (mB.preimage (measurable_residualTime ..)).inter
  change MeasurableSet {ω | ∀ a, a ∈ activeClocks st s ω → a ≠ p → residualTime st s p ω < residualTime st s a ω}
  rw [setOf_forall]
  apply MeasurableSet.iInter
  intro a
  by_cases ne : a = p
  · simp [ne]
  · have eq : {ω | a ∈ activeClocks st s ω → a ≠ p → residualTime st s p ω < residualTime st s a ω} =
          {ω | a ∈ activeClocks st s ω}ᶜ ∪ {ω | residualTime st s p ω < residualTime st s a ω} := by
        ext ω; change (_ → _ → _) ↔ (¬ _ ∨ _); tauto
    rw [eq]
    exact (occ a).compl.union (measurableSet_lt (measurable_residualTime ..) (measurable_residualTime ..))

private theorem sum_configurations {n f : ℕ} (st : Fin f → Fin (n+1)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (s : ℝ≥0) {E : Set (Clocks (n+1) f)} (mE : MeasurableSet E) :
    clockLaw f r hr E = ∑' A : Finset (StageClock n f), clockLaw f r hr (E ∩ {ω | activeClocks st s ω = A}) := by
  classical
  let D (A : Finset (StageClock n f)) := E ∩ {ω | activeClocks st s ω = A}
  have eq : E =ᵐ[clockLaw f r hr] ⋃ A, D A := by
    filter_upwards [locallyFinite_ae st r hr,clocks_positive (f := f) r hr] with ω hf hw
    have fin : (activeClocks st s ω).Finite := ((hf s).prod (finite_univ : (univ : Set (Fin (n+1))).Finite)).subset
      fun p hp => ⟨le_trans (le_add_of_nonneg_right (elapsed_nonneg st hw p.1 _)) hp.2.1,mem_univ _⟩
    apply propext
    change ω ∈ E ↔ ω ∈ ⋃ A, D A
    simp only [mem_iUnion,D,mem_inter_iff,mem_setOf_eq]
    exact ⟨fun h => ⟨fin.toFinset,h,fin.coe_toFinset.symm⟩,fun ⟨_,h,_⟩ => h⟩
  rw [measure_congr eq,measure_iUnion]
  · intro A C ne
    exact disjoint_left.mpr fun ω h k => ne (Finset.coe_injective (h.2.symm.trans k.2))
  · exact fun A => mE.inter (measurable_active_configuration ..)

private def stageFiber {n f : ℕ} (A : Finset (StageClock n f)) (i : Fin (n+1)) : Finset A :=
  Finset.univ.filter fun p => p.val.2 = i

private theorem stageFiber_card {n f : ℕ} (st : Fin f → Fin (n+1)) (s : ℝ≥0) (ω : Clocks (n+1) f)
    (A : Finset (StageClock n f)) (eq : activeClocks st s ω = A) (i : Fin (n+1)) :
    (stageFiber A i).card = stageCount st s ω i := by
  classical
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun p _ => p.val.1)
  · intro p pf
    have hi : p.val.2 = i := (Finset.mem_filter.mp pf).2
    have hp : p.val ∈ activeClocks st s ω := eq ▸ p.property
    exact hi ▸ hp
  · intro p q hp hq same
    exact Subtype.ext (Prod.ext same ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm))
  · intro c hc
    have h : (c,i) ∈ (A : Set _) := eq ▸ hc
    exact ⟨⟨(c,i),h⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩

private theorem first_stage_mass {n f : ℕ} (A : Finset (StageClock n f)) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (i : Fin (n+1)) {B : Set ℝ} (mB : MeasurableSet B) :
    let Q := ∑ p : A, r p.val.2
    (Measure.pi fun p : A => expMeasure (r p.val.2)) (⋃ p ∈ stageFiber A i, firstClock p B) =
      ENNReal.ofReal (r i * ((stageFiber A i).card : ℝ) / Q) * expMeasure Q B := by
  classical
  let Q := ∑ p : A, r p.val.2
  dsimp only
  rw [measure_biUnion_finset]
  · simp_rw [exponential_race _ (fun p : A => hr p.val.2) _ mB]
    rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun p _ => div_nonneg (hr p.val.2).le (Finset.sum_nonneg fun q _ => (hr q.val.2).le))]
    congr 2
    simp only [← Finset.sum_div]
    rw [Finset.sum_congr rfl (fun p (hp : p ∈ stageFiber A i) => congrArg r (Finset.mem_filter.mp hp).2)]
    simp [mul_comm]
  · intro p _ q _ ne
    exact disjoint_left.mpr fun x hp hq => (hp.2 q ne.symm).not_gt (hq.2 p ne)
  · exact fun p _ => measurableSet_firstClock p mB

/-- The CRN next-jump law in the natural filtration of the population counts.
Q is the total propensity. The formula is written as an equality of masses
so that it also applies to observed histories of probability zero. -/
theorem count_next_reaction_law {n f : ℕ} (st : Fin f → Fin (n+1)) (model : StageModel n)
    (s : ℝ≥0) (x : Counts n) (i : Fin (n+1)) {B : Set ℝ} (mB : MeasurableSet B)
    {E : Set (Clocks (n+1) f)} (obs : MeasurableSet[countFiltration st s] E) :
    let μ := clockLaw f model.rate model.positive
    let D := E ∩ {ω | stageCount st s ω = x}
    let Q := ∑ j, model.rate j * (x j : ℝ)
    μ (D ∩ nextStage st s i B) =
      μ D * (ENNReal.ofReal (model.rate i * (x i : ℝ) / Q) * expMeasure Q B) := by
  classical
  let r := model.rate
  let hr := model.positive
  let μ := clockLaw f r hr
  let D := E ∩ {ω | stageCount st s ω = x}
  let Q := ∑ j, r j * (x j : ℝ)
  let N := nextStage st s i B
  have observed : MeasurableSet[countFiltration st s] D := obs.inter (measurableSet_singleton x |>.preimage ((counts_adapted st s).measurable))
  have mD := (countFiltration st).le s _ observed
  have mN : MeasurableSet N := measurable_nextStage st s i mB
  let C (A : Finset (StageClock n f)) := {ω | activeClocks st s ω = A}
  change μ (D ∩ N) = μ D * _
  rw [sum_configurations st r hr s (mD.inter mN),sum_configurations st r hr s mD,← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro A
  change μ ((D ∩ N) ∩ C A) = μ (D ∩ C A) * (ENNReal.ofReal (r i * (x i : ℝ) / Q) * expMeasure Q B)
  by_cases h : (D ∩ C A).Nonempty
  · obtain ⟨ω,hD,hA⟩ := h
    have card (j) : (stageFiber A j).card = x j := (stageFiber_card st s ω A hA j).trans (congrFun hD.2 j)
    have sum : (∑ p : A, r p.val.2) = Q := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : A => p.val.2) (t := Finset.univ) (fun _ _ => Finset.mem_univ _) (fun p : A => r p.val.2)]
      apply Finset.sum_congr rfl
      intro j _
      change (∑ p ∈ stageFiber A j, r p.val.2) = _
      rw [Finset.sum_congr rfl (fun p (hp : p ∈ stageFiber A j) => congrArg r (Finset.mem_filter.mp hp).2)]
      simp [card,mul_comm]
    let R (ω) (p : A) := residualTime st s p ω
    let W := ⋃ p ∈ stageFiber A i, firstClock p B
    have mW : MeasurableSet W := MeasurableSet.biUnion (stageFiber A i).countable_toSet (fun p _ => measurableSet_firstClock p mB)
    have mR : Measurable R := measurable_pi_lambda _ fun _ => measurable_residualTime ..
    have eq : (D ∩ N) ∩ C A = R ⁻¹' W ∩ (D ∩ C A) := by
      ext z
      constructor
      · rintro ⟨⟨d,p,pa,pi,pb,min⟩,ca⟩
        have ca' : ∀ a, a ∈ activeClocks st s z ↔ a ∈ A := fun a => Set.ext_iff.mp ca a
        have pa' : p ∈ A := (ca' p).mp pa
        refine ⟨mem_iUnion₂.mpr ⟨⟨p,pa'⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,pi⟩,pb,?_⟩,d,ca⟩
        intro a ne
        exact min a ((ca' a).mpr a.property) (fun e => ne (Subtype.ext e))
      · rintro ⟨w,d,ca⟩
        obtain ⟨p,pf,pb,min⟩ := mem_iUnion₂.mp w
        have ca' : ∀ a, a ∈ activeClocks st s z ↔ a ∈ A := fun a => Set.ext_iff.mp ca a
        refine ⟨⟨d,p.val,(ca' p).mpr p.property,(Finset.mem_filter.mp pf).2,pb,?_⟩,ca⟩
        intro a ha ne
        exact min ⟨a,(ca' a).mp ha⟩ (fun e => ne (congrArg Subtype.val e))
    rw [eq,← Measure.restrict_apply (mW.preimage mR),← Measure.map_apply mR mW,
      active_residual_law st r hr s A observed,Measure.smul_apply,smul_eq_mul,first_stage_mass A r hr i mB,card,sum]
  · have empty := Set.not_nonempty_iff_eq_empty.mp h
    have empty' : (D ∩ N) ∩ C A = ∅ := subset_empty_iff.mp (by rw [← empty]; exact fun z hz => ⟨hz.1.1,hz.2⟩)
    simp [empty,empty']

/-- Summing over the possible firing stages gives the exponential holding
time. For a populated state the total propensity is strictly positive. -/
theorem count_next_wait_law {n f : ℕ} (st : Fin f → Fin (n+1)) (model : StageModel n)
    (s : ℝ≥0) (x : Counts n) (occupied : ∃ i, 0 < x i) {B : Set ℝ} (mB : MeasurableSet B)
    {E : Set (Clocks (n+1) f)} (obs : MeasurableSet[countFiltration st s] E) :
    let μ := clockLaw f model.rate model.positive
    let D := E ∩ {ω | stageCount st s ω = x}
    μ (D ∩ ⋃ i, nextStage st s i B) = μ D * expMeasure (∑ i, model.rate i * (x i : ℝ)) B := by
  classical
  let a (i) := model.rate i * (x i : ℝ)
  let Q := ∑ i, a i
  have nonneg (i) : 0 ≤ a i := mul_nonneg (model.positive i).le (Nat.cast_nonneg _)
  obtain ⟨j,hj⟩ := occupied
  have qpos : 0 < Q := Finset.sum_pos' (fun i _ => nonneg i)
    ⟨j,Finset.mem_univ _,mul_pos (model.positive j) (Nat.cast_pos.mpr hj)⟩
  let D := E ∩ {ω | stageCount st s ω = x}
  have mD : MeasurableSet D := ((countFiltration st).le s _ obs).inter
    ((measurableSet_singleton x).preimage (counts_adapted st s |>.measurable.mono ((countFiltration st).le s) le_rfl))
  dsimp only
  rw [inter_iUnion,measure_iUnion]
  · rw [tsum_fintype]
    simp_rw [count_next_reaction_law st model s x _ mB obs]
    rw [← Finset.mul_sum,← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (nonneg i) qpos.le),
      ← Finset.sum_div,div_self qpos.ne',ENNReal.ofReal_one,one_mul]
  · intro i j ne
    apply disjoint_left.mpr
    rintro ω ⟨_,p,hp,pi,_,wp⟩ ⟨_,q,hq,qj,_,wq⟩
    by_cases same : p = q
    · exact ne (pi.symm.trans ((congrArg Prod.snd same).trans qj))
    · exact (wp q hq (Ne.symm same)).not_gt (wq p hp same)
  · exact fun i => mD.inter (measurable_nextStage st s i mB)

/-- The stage and duration in the joint law describe the actual next jump
of the count sample path. In particular its destination satisfies Fires. -/
theorem nextStage_fires {n f : ℕ} (st : Fin f → Fin (n+1)) (model : StageModel n)
    (s : ℝ≥0) (i : Fin (n+1)) (B : Set ℝ) :
    ∀ᵐ ω ∂clockLaw f model.rate model.positive, ω ∈ nextStage st s i B →
      ∃ d ∈ B, 0 < d ∧ (∀ t ∈ Ico (s:ℝ) (s+d), stageCount st t ω = stageCount st s ω) ∧
        stageCount st (s+d) ω = afterReaction (stageCount st s ω) i ∧
        stageCount st (s+d) ω ≠ stageCount st s ω ∧
        Fires model (stageCount st s ω) (model.rate i * (stageCount st s ω i : ℝ)) (stageCount st (s+d) ω) := by
  filter_upwards [locallyFinite_ae st model.rate model.positive,clocks_positive (f := f) model.rate model.positive] with ω finite pos
  rintro ⟨p,hp,rfl,hB,first⟩
  have path := counts_at_next_reaction st s ω pos finite p hp first
  have exit := hp.2.2
  rw [elapsed_succ st ω p.1 p.2 hp.1] at exit
  have dpos : 0 < residualTime st s p ω := by unfold residualTime entryTime; linarith
  have fin : (cellsInStage st ω s p.2).Finite := (finite s).subset fun c hc =>
    le_trans (le_add_of_nonneg_right (elapsed_nonneg st pos c _)) hc.2.1
  exact ⟨_,hB,dpos,path.1,path.2,path.2 ▸ afterReaction_ne _ _,p.2,(ncard_pos fin).mpr ⟨p.1,hp⟩,rfl,path.2⟩

end StageGrowth
