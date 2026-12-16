module

public import Filtration.Partition.EntropyInputs
public import Filtration.Geometry.CatZeroSpaces
public import Filtration.Valued.SlopeMeasures
public import Filtration.Valued.ConvolutionMetric
public import Filtration.Valued.OppositePairings
public import Ultraproduct.TightFiltrations
public import Filtration.Valued.MeasuredCells
public import RankedSubspace.ConstraintRealization
public import RankedSubspace.GradedSubquotients
public import Ultraproduct.RankedSystems

/-! Develops support-independent quantile inner products, norm-preserving replication, and matrix presentations of filtered subspaces. -/

section
@[expose] public section

noncomputable section
universe u
open Filter Topology
open scoped NNReal ENNReal BigOperators
namespace Shukta.QuantileInnerProd
open Set IndexedPartitionFiltration
variable {N : Type} [AlphabetFamily N] [DecidableEq N] {I I' : Finset N} {x x' : IndexedPartitionFiltration N} {Y Y' : ConstraintTerm N} {r : ℝ}

theorem coord_inf_complCoord_eq_bot : coordPartition I ⊓ complCoordPartition I = ⊥ := PartitionSupport.coord_inf_complCoord_eq_bot

theorem truncateToFinset_supported (x : IndexedPartitionFiltration N) (I : Finset N) (t : ℝ) : (x.truncateToFinset I t).IsFinitelySupportedSubspace I := le_sup_right

theorem truncateToFinset_mono (h : x.IsSupportedFiltration I) : Monotone (x.truncateToFinset I) := (PartitionSupport.isSupportedChain_truncate h).mono

theorem truncate_eq_self_of_pos (h : x.IsSupportedFiltration I) {t : ℝ} (ht : 0 < t) : x.truncateToFinset I t = x t := sup_eq_left.2 (h.pos t ht)

theorem truncate_lift_eq_sub (ϱ t : ℝ) : (x.lift ϱ I).truncateToFinset I t = x.truncateToFinset I (t - ϱ) :=
  congrFun (PartitionSupport.truncate_chainToFiltration_eq fun _ => truncateToFinset_supported _ _ _) t

theorem truncate_stepFiltration (h : Y.IsFinitelySupportedSubspace I) (t : ℝ) : (F Y).truncateToFinset I t = if t ≤ 0 then coordPartition I else if t ≤ 1 then Y else ⊤ := by
  simp only [truncateToFinset, F]
  split_ifs <;> simp [sup_eq_left.2 h]

theorem truncate_move_eq {g : Equiv.Perm (ConfigSpace N)} (hg : Renaming g I) (t : ℝ) :
    (x.move g).truncateToFinset I t = (x.truncateToFinset I t).move g := by
  simp only [truncateToFinset, move]
  rw [ConstraintTerm.partition_move_sup, hg.renaming_fixes_coord_and_compl.1]

set_option linter.unusedSectionVars false

/-- Antitone real function recording the entropy of a filtration truncated to a finite index set. -/
def filtrationEntropyProfile (I : Finset N) (x : IndexedPartitionFiltration N) (t : ℝ) : ℝ := partitionEntropy I (x.truncateToFinset I t)

theorem quantile_eq_profileQuantile (x : IndexedPartitionFiltration N) (I : Finset N) : x.exists_level_extension_gadget I = profileQuantile (filtrationEntropyProfile I x) := rfl

/-- Builds an entropy-profile witness for a supported partition filtration. -/
theorem supportedEntropyProfile (h : x.IsSupportedFiltration I) : IsEntropyProfile (partitionEntropy I (coordPartition I)) (filtrationEntropyProfile I x) where
  anti _ _ hst := partitionEntropy_anti I (truncateToFinset_mono h hst)
  left := ((PartitionSupport.isSupportedChain_truncate h).prefixAggregate.map₂ (hf := .const I) partitionEntropy).exists_left_const_interval
  low := h.low.imp fun _ ha t ht => by simp [filtrationEntropyProfile, truncateToFinset, le_bot_iff.1 ((h.mono ht).trans ha.le)]
  high := h.high.imp fun _ hb t ht => by simp [filtrationEntropyProfile, truncateToFinset, top_le_iff.1 (hb.ge.trans (h.mono ht)), partitionEntropy_top_eq_zero]

theorem intervalIntegral_congr_entropy_Ioc {u v : ℝ → ℝ} (h : ∀ r ∈ Ioc 0 (partitionEntropy I (coordPartition I)), u r = v r) :
    ∫ r in (0 : ℝ)..partitionEntropy I (coordPartition I), u r = ∫ r in (0 : ℝ)..partitionEntropy I (coordPartition I), v r := by
  simp only [intervalIntegral.integral_of_le (partitionEntropy_nonneg _ _)]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h

theorem quantile_scale_eq_mul (x : IndexedPartitionFiltration N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) : (x.scaleFiltration ξ).exists_level_extension_gadget I r = ξ * x.exists_level_extension_gadget I r :=
  open Pointwise in by
  rw [exists_level_extension_gadget, exists_level_extension_gadget, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1; ext t
  simp [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne', truncateToFinset, scaleFiltration, div_eq_inv_mul]

theorem quantile_lift_eq_add (h : x.IsSupportedFiltration I) (ϱ : ℝ) (hr : r ∈ Ioc 0 (partitionEntropy I (coordPartition I))) :
    (x.lift ϱ I).exists_level_extension_gadget I r = ϱ + x.exists_level_extension_gadget I r := by
  rw [quantile_eq_profileQuantile]
  refine profileQuantile_eq_of_iff_le fun t => ?_
  rw [filtrationEntropyProfile, truncate_lift_eq_sub]
  exact ((supportedEntropyProfile h).le_profileQuantile_iff hr (t - ϱ)).symm.trans sub_le_iff_le_add'

theorem quantile_stepFiltration (h : Y.IsFinitelySupportedSubspace I) (hr : r ∈ Ioc 0 (partitionEntropy I (coordPartition I))) :
    (F Y).exists_level_extension_gadget I r = if r ≤ partitionEntropy I Y then 1 else 0 := by
  rw [quantile_eq_profileQuantile]
  refine profileQuantile_eq_of_iff_le fun t => ?_
  simp only [filtrationEntropyProfile, truncate_stepFiltration h]
  split_ifs <;> (try rw [partitionEntropy_top_eq_zero]) <;> constructor <;> intro <;> linarith [hr.1, hr.2]


theorem filtrationInnerProd_zero_right (x : IndexedPartitionFiltration N) : filtrationInnerProd I x inducedConstruction = 0 := by
  rw [filtrationInnerProd, intervalIntegral_congr_entropy_Ioc fun r hr => by rw [inducedConstruction, quantile_stepFiltration le_top hr, partitionEntropy_top_eq_zero, if_neg (not_le.2 hr.1), mul_zero]]
  simp

/-- Squared L2 norm of a disjoint sum of supported filtrations equals the sum of their squared norms. -/
theorem filtrationInnerProd_add_self_disjoint (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I') (hd : Disjoint I I') :
    filtrationInnerProd (I ∪ I') (x.add x') (x.add x') = filtrationInnerProd I x x + filtrationInnerProd I' x' x' :=
  (supportedEntropyProfile h).normSq_eq_add_of_profile_add (supportedEntropyProfile h') (supportedEntropyProfile (h.add h' hd)) fun t => by
    rw [filtrationEntropyProfile, PartitionSupport.add_eq_chainToFiltration_disjoint h h' hd, PartitionSupport.truncate_chainToFiltration_eq fun _ => PartitionSupport.isSupported_partition_inf_union (truncateToFinset_supported _ _ _) (truncateToFinset_supported _ _ _)]
    exact partitionEntropy_inf_disjoint_eq_add hd (truncateToFinset_supported _ _ _) (truncateToFinset_supported _ _ _)


/-- The quantile self inner product is invariant under enlarging the support finset. -/
theorem filtrationInnerProd_eq_of_subset (h : x.IsSupportedFiltration I) (le : I ⊆ I') : filtrationInnerProd I' x x = filtrationInnerProd I x x := by
  have := filtrationInnerProd_add_self_disjoint h (isSupported_zeroFiltration (I := I' \ I)) Finset.disjoint_sdiff
  rwa [add_zeroFiltration_right, filtrationInnerProd_zero_right, add_zero, Finset.union_sdiff_of_subset le] at this

theorem isChainCompatible_refl (h : x.IsSupportedFiltration I) : IsChainCompatible I x x := ⟨h, h, fun s t => (le_total s t).imp (truncateToFinset_mono h ·) (truncateToFinset_mono h ·)⟩

end Shukta.QuantileInnerProd
namespace Shukta
open Finset intervalIntegral Real
variable {N : Type} [AlphabetFamily N] [DecidableEq N]

namespace IndexedPartitionFiltration
open QuantileInnerProd
variable {I I' : Finset N} {x x' : IndexedPartitionFiltration N}

theorem IsChainCompatible.symm (h : IsChainCompatible I x x') : IsChainCompatible I x' x := ⟨h.2.1, h.1, fun s t => (h.2.2 t s).symm⟩

theorem IsSupportedFiltration.isChainCompatible_scale_pair (h : x.IsSupportedFiltration I) {ξ scaleFactorAlt : ℝ} (hξ : 0 < ξ) (hRatePos : 0 < scaleFactorAlt) :
    IsChainCompatible I (x.scaleFiltration ξ) (x.scaleFiltration scaleFactorAlt) :=
  ⟨h.scaleFiltration hξ, h.scaleFiltration hRatePos, fun _ _ => (isChainCompatible_refl h).2.2 _ _⟩

theorem IsSupportedFiltration.isChainCompatible_zeroFiltration (h : x.IsSupportedFiltration I) : IsChainCompatible I x inducedConstruction :=
  ⟨h, isSupported_zeroFiltration, fun s t => by rw [inducedConstruction, truncate_stepFiltration le_top]; split_ifs <;> first | exact .inr le_sup_right | exact .inl le_top⟩

theorem IsSupportedFiltration.chainCompatible_lift_and_steps (h : x.IsSupportedFiltration I) {ϱ shiftLevelAlt : ℝ} (hShiftNonneg : 0 ≤ ϱ) (hShiftNonnegAlt : 0 ≤ shiftLevelAlt) :
    IsChainCompatible I (x.lift ϱ I) (x.lift shiftLevelAlt I) ∧ IsChainCompatible I (x.lift ϱ I) (F (coordPartition I)) ∧
      IsChainCompatible I x (negUnitStepFiltration ⊤ I) :=
  ⟨⟨h.lift hShiftNonneg, h.lift hShiftNonnegAlt, fun _ _ => by simp only [truncate_lift_eq_sub]; exact (isChainCompatible_refl h).2.2 _ _⟩,
    ⟨h.lift hShiftNonneg, isSupported_stepFiltration le_rfl, fun s t => by rw [truncate_stepFiltration le_rfl]; split_ifs <;> first | exact .inr le_sup_right | exact .inl le_top⟩,
    ⟨h, isSupported_negUnitStep le_top, fun s t => by
      simp only [truncateToFinset, negUnitStepFiltration]
      split_ifs <;> first | exact .inl (le_top.trans (PartitionSupport.inf_complCoord_sup_coord_eq le_top).ge) | simp⟩⟩

theorem IsChainCompatible.lift (h : IsChainCompatible I x x') {ϱ : ℝ} (hShiftNonneg : 0 ≤ ϱ) :
    IsChainCompatible I (x.lift ϱ I) (x'.lift ϱ I) ∧ filtrationL2Dist I (x.lift ϱ I) (x'.lift ϱ I) = filtrationL2Dist I x x' :=
  ⟨⟨h.1.lift hShiftNonneg, h.2.1.lift hShiftNonneg, fun _ _ => by simp only [truncate_lift_eq_sub]; exact h.2.2 _ _⟩, by
    unfold filtrationL2Dist
    rw [intervalIntegral_congr_entropy_Ioc fun r hr => by rw [quantile_lift_eq_add h.1 ϱ hr, quantile_lift_eq_add h.2.1 ϱ hr, add_sub_add_left_eq_sub]]⟩

theorem chainCompatible_and_innerProd_step {Y Y' : ConstraintTerm N} (h : Y.IsFinitelySupportedSubspace I) (le : Y ≤ Y') :
    IsChainCompatible I (F Y) (F Y') ∧ filtrationInnerProd I (F Y) (F Y') = partitionEntropy I Y' := by
  have h' := le_trans h le
  refine ⟨⟨isSupported_stepFiltration h, isSupported_stepFiltration h', fun s t => ?_⟩, ?_⟩
  · rw [truncate_stepFiltration h, truncate_stepFiltration h']
    split_ifs <;> simp_all [ConstraintTerm.IsFinitelySupportedSubspace]
  have hc := partitionEntropy_anti I le
  rw [filtrationInnerProd, intervalIntegral_congr_entropy_Ioc (v := (Set.Iic (partitionEntropy I Y')).indicator 1) fun r hr => by
    rw [quantile_stepFiltration h hr, quantile_stepFiltration h' hr, Set.indicator_apply]
    split_ifs <;> simp_all <;> linarith, intervalIntegral.integral_of_le (partitionEntropy_nonneg _ _),
    MeasureTheory.integral_indicator_one measurableSet_Iic,
    MeasureTheory.measureReal_restrict_apply measurableSet_Iic, Set.Iic_inter_Ioc_of_le (hc.trans (partitionEntropy_anti I h)),
    Real.volume_real_Ioc_of_le (partitionEntropy_nonneg _ _), sub_zero]

theorem filtrationInnerProd_symm (I : Finset N) (x x' : IndexedPartitionFiltration N) : filtrationInnerProd I x x' = filtrationInnerProd I x' x := by
  simp only [filtrationInnerProd, mul_comm]

theorem l2Dist_sq_eq_innerProd_expand (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I) :
    filtrationL2Dist I x x' ^ 2 = filtrationInnerProd I x x + filtrationInnerProd I x' x' - 2 * filtrationInnerProd I x x' := by
  rw [filtrationL2Dist, sq_sqrt (integral_nonneg (partitionEntropy_nonneg _ _) fun _ _ => sq_nonneg _)]
  simpa only [filtrationInnerProd, quantile_eq_profileQuantile, one_mul, one_pow, mul_one] using (supportedEntropyProfile h).quantile_linear_comb_normSq (supportedEntropyProfile h') 1

theorem filtrationInnerProd_cauchy_schwarz (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I) :
    filtrationInnerProd I x x' ^ 2 ≤ filtrationInnerProd I x x * filtrationInnerProd I x' x' :=
  (supportedEntropyProfile h).profileQuantile_cauchy_schwarz (supportedEntropyProfile h')

theorem filtrationInnerProd_lift_left (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I) {ϱ : ℝ} (hShiftNonneg : 0 ≤ ϱ) :
    filtrationInnerProd I (x.lift ϱ I) x' = ϱ * filtrationInnerProd I (F (coordPartition I)) x' + filtrationInnerProd I x x' := by
  unfold filtrationInnerProd
  rw [← integral_const_mul, ← integral_add]
  exacts [intervalIntegral_congr_entropy_Ioc fun r hr => by rw [quantile_lift_eq_add h ϱ hr, quantile_stepFiltration le_rfl hr]; simp [hr.2, add_mul],
    ((supportedEntropyProfile (isSupported_stepFiltration le_rfl)).profileQuantile_mul_intervalIntegrable (supportedEntropyProfile h')).const_mul ϱ,
    (supportedEntropyProfile h).profileQuantile_mul_intervalIntegrable (supportedEntropyProfile h')]

theorem innerProd_negUnitStep_top (h : x.IsSupportedFiltration I) : filtrationInnerProd I (negUnitStepFiltration ⊤ I) x = -filtrationInnerProd I (F (coordPartition I)) x := by
  have := filtrationInnerProd_lift_left (isSupported_negUnitStep le_top) h zero_le_one
  rw [negUnitStep_top_lift_one, filtrationInnerProd_symm, filtrationInnerProd_zero_right] at this
  linarith

open Classical in
def norm (x : IndexedPartitionFiltration N) : ℝ := if h : x.HasFiniteFiltrationSupport then √(filtrationInnerProd h.choose x x) else 0

theorem filtration_norm_nonneg (x : IndexedPartitionFiltration N) : 0 ≤ x.norm := by
  unfold norm; split_ifs <;> positivity

theorem IsSupportedFiltration.norm_sq_eq_innerProd (h : x.IsSupportedFiltration I) : x.norm ^ 2 = filtrationInnerProd I x x := by
  have hp : x.HasFiniteFiltrationSupport := ⟨I, h⟩
  simp only [norm, hp, ↓reduceDIte]
  have hx := hp.choose_spec.geodesic_convex_inter h
  rw [Real.sq_sqrt]
  exacts [(filtrationInnerProd_eq_of_subset hx Finset.inter_subset_left).trans (filtrationInnerProd_eq_of_subset hx Finset.inter_subset_right).symm, integral_nonneg (partitionEntropy_nonneg _ _) fun _ _ => mul_self_nonneg _]

theorem norm_zeroFiltration_eq_zero : (inducedConstruction : IndexedPartitionFiltration N).norm = 0 := by
  simp [norm, filtrationInnerProd_zero_right]

theorem HasFiniteFiltrationSupport.norm_eq_zero_iff_eq_zeroFiltration (h : x.HasFiniteFiltrationSupport) : x.norm = 0 ↔ x = inducedConstruction :=
  h.elim fun I hI => ⟨fun h0 => by
      obtain ⟨hp, hn⟩ := (supportedEntropyProfile hI).entropyProfile_eq_step_of_norm_zero (hI.norm_sq_eq_innerProd.symm.trans (by simp [h0]))
      funext t
      by_cases ht : t ≤ 0
      · rw [hI.neg t ht, ← eq_of_le_of_partitionEntropy_le le_rfl (truncateToFinset_supported x I t) (hn t ht).ge, coord_inf_complCoord_eq_bot]
        simp [inducedConstruction, F, ht]
      · rw [← truncate_eq_self_of_pos hI (not_le.1 ht), eq_of_le_of_partitionEntropy_le (truncateToFinset_supported x I t) le_top (by rw [partitionEntropy_top_eq_zero]; exact (hp t (not_le.1 ht)).le)]
        simp [inducedConstruction, F, ht],
    (· ▸ norm_zeroFiltration_eq_zero)⟩

theorem HasFiniteFiltrationSupport.norm_scale_eq_mul (h : x.HasFiniteFiltrationSupport) {ξ : ℝ} (hξ : 0 < ξ) : (x.scaleFiltration ξ).norm = ξ * x.norm := by
  obtain ⟨I, hI⟩ := h
  rw [← sq_eq_sq₀ (filtration_norm_nonneg _) (mul_nonneg hξ.le (filtration_norm_nonneg _)), (hI.scaleFiltration hξ).norm_sq_eq_innerProd, mul_pow, hI.norm_sq_eq_innerProd]
  simp only [filtrationInnerProd, quantile_scale_eq_mul _ hξ, ← integral_const_mul]
  congr 1; ext; ring

theorem HasFiniteFiltrationSupport.norm_move_eq (h : x.HasFiniteFiltrationSupport) {g : Equiv.Perm (ConfigSpace N)} (hg : IsFiniteRenaming g) : (x.move g).norm = x.norm := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, hJ⟩ := hg
  have hK := hJ.mono (subset_union_right (s₁ := I))
  have hx := hI.isSupported_subset_mono (subset_union_left (s₂ := J))
  rw [← sq_eq_sq₀ (filtration_norm_nonneg _) (filtration_norm_nonneg _), (hK.renaming_fixes_coord_and_compl.elim hx.move).norm_sq_eq_innerProd, hx.norm_sq_eq_innerProd]
  simp only [filtrationInnerProd, exists_level_extension_gadget, truncate_move_eq hK, (hK.partitionEntropy_move_eq (truncateToFinset_supported x _ _)).2]

/-- Pythagorean identity for the norm of a disjoint sum of supported partition filtrations. -/
theorem norm_sq_add_disjoint (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I') (hd : Disjoint I I') :
    (x.add x').norm ^ 2 = x.norm ^ 2 + x'.norm ^ 2 := by
  rw [(h.add h' hd).norm_sq_eq_innerProd, filtrationInnerProd_add_self_disjoint h h' hd, h.norm_sq_eq_innerProd, h'.norm_sq_eq_innerProd]

theorem IsSupportedFiltration.l2Dist_scale_pair_eq_abs_sub_mul (h : x.IsSupportedFiltration I) {ξ scaleFactorAlt : ℝ} (hξ : 0 < ξ) (hRatePos : 0 < scaleFactorAlt) :
    filtrationL2Dist I (x.scaleFiltration ξ) (x.scaleFiltration scaleFactorAlt) = |ξ - scaleFactorAlt| * x.norm := by
  rw [← sqrt_sq (filtration_norm_nonneg x), ← sqrt_sq_eq_abs, ← sqrt_mul (sq_nonneg _), h.norm_sq_eq_innerProd]
  simp only [filtrationL2Dist, filtrationInnerProd, quantile_scale_eq_mul _ hξ, quantile_scale_eq_mul _ hRatePos, ← integral_const_mul]
  congr 2; ext; ring

theorem IsSupportedFiltration.l2Dist_zeroFiltration_eq_norm (h : x.IsSupportedFiltration I) : filtrationL2Dist I x inducedConstruction = x.norm :=
  (sq_eq_sq₀ (by exact sqrt_nonneg _) (filtration_norm_nonneg _)).1 <| by
    simp [h.norm_sq_eq_innerProd, l2Dist_sq_eq_innerProd_expand h isSupported_zeroFiltration, filtrationInnerProd_zero_right]

/-- Squared norm of a pairwise disjoint finite sum of filtrations equals the sum of their squared norms. -/
theorem norm_sq_joinVal_disjoint {J : Type} (s : Finset J) (x : J → IndexedPartitionFiltration N) (A : J → Finset N)
    (h : ∀ j ∈ s, (x j).IsSupportedFiltration (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (joinVal s x).norm ^ 2 = ∑ j ∈ s, (x j).norm ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [joinVal_empty_eq_zero, norm_zeroFiltration_eq_zero]
  | insert j s hj ih =>
    simp only [forall_mem_insert, coe_insert, Set.pairwiseDisjoint_insert] at *
    rw [joinVal_insert_eq_add, norm_sq_add_disjoint h.1 (isSupported_joinVal_disjoint s x A h.2 hd.1)
      ((disjoint_biUnion_right ..).2 fun i hi => hd.2 i hi (hj <| · ▸ hi)), ih h.2 hd.1, sum_insert hj]
end IndexedPartitionFiltration

open IndexedPartitionFiltration in
/-- Norm of a replication-scheme average equals the norm of the unaveraged block sum. -/
theorem ReplicationScheme.replication_pow_norm_eq {m : ℕ} (c : ReplicationScheme m) {x : Fin m → IndexedPartitionFiltration RichIndex}
    (h : ∀ j, (x j).IsSupportedFiltration (c.I j)) :
    (c.pow x).norm = (IndexedPartitionFiltration.listAddFiltration (List.ofFn x)).norm := by
  have hm j k := (h j).move (c.move_coordPartition_eq j k) (c.move_complCoord_eq j k)
  have hB j := isSupported_joinVal_disjoint univ _ _ (fun k _ => hm j k) ((c.disjoint_copies.comp_of_injective sigma_mk_injective).set_pairwise _)
  have hq j := one_div_pos.2 (sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))
  rw [← sq_eq_sq₀ (filtration_norm_nonneg _) (filtration_norm_nonneg _)]
  simp only [ReplicationScheme.pow, listAdd_ofFn_eq_joinVal]
  rw [norm_sq_joinVal_disjoint _ _ _ (fun j _ => (hB j).scaleFiltration (hq j)) fun j _ j' _ hj => by
      simp [disjoint_biUnion_left, disjoint_biUnion_right]; exact fun k k' => c.disjoint_copies fun e => hj (Sigma.mk.inj_iff.1 e).1,
    norm_sq_joinVal_disjoint _ _ _ (fun j _ => h j) (c.disjoint_base_supports.set_pairwise _)]
  congr 1; ext j
  rw [HasFiniteFiltrationSupport.norm_scale_eq_mul ⟨_, hB j⟩ (hq j), mul_pow, norm_sq_joinVal_disjoint _ _ _ (fun k _ => hm j k) ((c.disjoint_copies.comp_of_injective sigma_mk_injective).set_pairwise _)]
  simp [HasFiniteFiltrationSupport.norm_move_eq ⟨_, h j⟩ (c.g _ _).2, (c.pos j).ne']

open IndexedPartitionFiltration in
/-- Applying a unit-l2 weighted copy scheme preserves the filtration norm. -/
theorem WeightedCopyScheme.weightedCopies_norm_eq (W : WeightedCopyScheme) {x : IndexedPartitionFiltration RichIndex} (h : x.HasFiniteFiltrationSupport) : (W.applyWeightedCopies x).norm = x.norm := by
  obtain ⟨I, hI⟩ := h
  rw [← sq_eq_sq₀ (filtration_norm_nonneg _) (filtration_norm_nonneg _), WeightedCopyScheme.applyWeightedCopies, norm_sq_joinVal_disjoint _ _ _ (fun c hc => (hI.embedCopyFiltration c).scaleFiltration (W.pos c hc))
    fun c _ c' _ hcc => disjoint_iff_ne.2 (forall_mem_image.2 fun _ _ => forall_mem_image.2 fun _ _ e => hcc (RichIndex.pairCopyEmbed_injective e).1),
    ← one_mul (x.norm ^ 2), ← W.sq, sum_mul]
  refine sum_congr rfl fun c hc => ?_
  obtain ⟨g, -, -, hg⟩ := exists_renaming_copy_embed c I
  rw [HasFiniteFiltrationSupport.norm_scale_eq_mul ⟨_, hI.embedCopyFiltration c⟩ (W.pos c hc), mul_pow, hg x hI, HasFiniteFiltrationSupport.norm_move_eq ⟨I, hI⟩ g.2]
end Shukta
namespace Shukta.SubspacePresentation
open Matrix
open SubspaceSystem SubspaceSystem.Sub

structure FilteredMatrixPresentation (R A ι : Type) : Type 1 where
  {ν μ : Type}
  [generatorIndexFintype : Fintype ν]
  [relationIndexFintype : Fintype μ]
  a : ν → A
  k : Matrix μ ν R
  p : Matrix ι ν R
attribute [instance] FilteredMatrixPresentation.generatorIndexFintype FilteredMatrixPresentation.relationIndexFintype

namespace FilteredMatrixPresentation
variable {R : Type} [CommRing R] {A ι κ : Type} [Fintype ι] [Fintype κ] {M : SubspaceSystem.{u} R}

def eval (d : FilteredMatrixPresentation R A ι) (U : A → M.Sub Unit) : M.Sub ι :=
  ((Sub.indexedSubspaceProduct fun j => U (d.a j)).pullbackTensorValuation (reindexMatrix R Prod.snd) ⊓ pullbackTensorValuation d.k ⊥).map d.p

/-- Predicate asserting right-invertibility of a matrix or joint surjectivity of a subspace presentation. -/
def IsSplitSurjective (d : FilteredMatrixPresentation R A ι) : Prop := ∀ y z, ∃ x, generated_subspace_action R d.k x = y ∧ generated_subspace_action R d.p x = z

open Classical in
def pow (a : A) (ι : Type) [Fintype ι] : FilteredMatrixPresentation R A ι := ⟨fun _ : ι => a, (0 : Matrix Empty ι R), 1⟩
def map (t : Matrix κ ι R) (d : FilteredMatrixPresentation R A ι) : FilteredMatrixPresentation R A κ := ⟨d.a, d.k, t * d.p⟩
def degree_direct_sum_of_generated (d : FilteredMatrixPresentation R A ι) (d' : FilteredMatrixPresentation R A κ) : FilteredMatrixPresentation R A (ι ⊕ κ) :=
  ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromBlocks d.p 0 0 d'.p⟩
/-- Constructs a presentation or term representing the meet of one subspace with the matrix preimage of another. -/
def infComapTerm (t : Matrix κ ι R) (d : FilteredMatrixPresentation R A ι) (d' : FilteredMatrixPresentation R A κ) : FilteredMatrixPresentation R A ι :=
  ⟨Sum.elim d.a d'.a, fromRows (fromBlocks d.k 0 0 d'.k) (fromCols (t * d.p) (-d'.p)), fromCols d.p 0⟩

section Eval
private theorem sum_elim_eq_zero_iff {α β : Type} {f : α → M.W} {g : β → M.W} : Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by
  rw [← Sum.elim_zero_zero, Sum.elim_eq_iff]

variable (U : A → M.Sub Unit)

theorem mem_presentation_eval_iff {d : FilteredMatrixPresentation R A ι} {y} : y ∈ (d.eval U).1 ↔
    ∃ x, (∀ j, (fun _ => x j) ∈ (U (d.a j)).1) ∧ generated_subspace_action M.W d.k x = 0 ∧ generated_subspace_action M.W d.p x = y := by
  simp only [eval, Sub.mem_subspace_map, Sub.mem_subspace_inf_iff, reindex_matrix_action_apply, Sub.mem_indexed_subspace_product, Sub.mem_subspace_pullback, Sub.mem_subspace_bot_iff, Function.comp_apply, and_assoc]

theorem presentation_eval_pow (a : A) : (pow a ι).eval U = (U a).pow ι := Sub.ext fun y => by
  classical simp [mem_presentation_eval_iff, Sub.mem_subspace_coordinate_power, pow]

theorem presentation_eval_map (t : Matrix κ ι R) (d : FilteredMatrixPresentation R A ι) : (d.map t).eval U = (d.eval U).map t := (Sub.subspace_map_map_eq_mul t d.p _).symm

theorem presentation_eval_directSum (d : FilteredMatrixPresentation R A ι) (d' : FilteredMatrixPresentation R A κ) : (d.degree_direct_sum_of_generated d').eval U = (d.eval U).degree_direct_sum_of_generated (d'.eval U) := Sub.ext fun y => by
  simp only [mem_presentation_eval_iff, Sub.mem_subspace_direct_sum, FilteredMatrixPresentation.degree_direct_sum_of_generated, generated_action_fromBlocks_apply, generated_subspace_action_zero_apply, add_zero, zero_add, sum_elim_eq_zero_iff]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk.1, rfl⟩, ⟨_, fun j => hx (.inr j), hk.2, rfl⟩⟩
  · rintro ⟨⟨x, hx, hk, e⟩, ⟨x', hx', hk', e'⟩⟩
    refine ⟨Sum.elim x x', Sum.rec hx hx', ⟨hk, hk'⟩, funext fun i => ?_⟩
    cases i
    exacts [congrFun e _, congrFun e' _]

theorem presentation_eval_infComapTerm (t : Matrix κ ι R) (d : FilteredMatrixPresentation R A ι) (d' : FilteredMatrixPresentation R A κ) :
    (d.infComapTerm t d').eval U = d.eval U ⊓ (d'.eval U).pullbackTensorValuation t := Sub.ext fun y => by
  simp only [Sub.mem_subspace_inf_iff, Sub.mem_subspace_pullback, mem_presentation_eval_iff, FilteredMatrixPresentation.infComapTerm, generated_action_fromRows_apply, generated_action_fromBlocks_apply, generated_action_fromCols_apply,
    generated_subspace_action_zero_apply, add_zero, zero_add, sum_elim_eq_zero_iff, generated_subspace_action_neg_apply, generated_subspace_action_mul, ← sub_eq_add_neg, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, ⟨⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, ⟨_, fun j => hx (.inr j), hk', e.symm⟩⟩
  · rintro ⟨⟨x, hx, hk, rfl⟩, ⟨x', hx', hk', e⟩⟩
    exact ⟨Sum.elim x x', Sum.rec hx hx', ⟨⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Eval

section IsSplitSurjective
private theorem isSplitSurjective_pow (a : A) : (pow a ι : FilteredMatrixPresentation R A ι).IsSplitSurjective := fun _ z => ⟨z, funext nofun, by classical exact generated_subspace_action_one_apply z⟩

omit [Fintype κ] in
theorem IsSplitSurjective.map {t : Matrix κ ι R} (ht : Function.Surjective (generated_subspace_action R t)) {d : FilteredMatrixPresentation R A ι} (h : d.IsSplitSurjective) :
    (d.map t).IsSplitSurjective := fun y z =>
  let ⟨w, hw⟩ := ht z
  let ⟨x, hx, e⟩ := h y w
  ⟨x, hx, (generated_subspace_action_mul t d.p x).trans (e ▸ hw)⟩

omit [Fintype ι] [Fintype κ] in
theorem IsSplitSurjective.degree_direct_sum_of_generated {d : FilteredMatrixPresentation R A ι} {d' : FilteredMatrixPresentation R A κ} (h : d.IsSplitSurjective) (h' : d'.IsSplitSurjective) : (d.degree_direct_sum_of_generated d').IsSplitSurjective := by
  unfold FilteredMatrixPresentation.IsSplitSurjective FilteredMatrixPresentation.degree_direct_sum_of_generated
  intro y z
  obtain ⟨⟨x, hx, e⟩, x', hx', e'⟩ := And.intro (h (y ∘ .inl) (z ∘ .inl)) (h' (y ∘ .inr) (z ∘ .inr))
  refine ⟨Sum.elim x x', ?_, ?_⟩ <;> ext (i | i) <;> simp [generated_action_fromBlocks_apply, hx, hx', e, e']

theorem IsSplitSurjective.infComapTerm (t : Matrix κ ι R) {d : FilteredMatrixPresentation R A ι} {d' : FilteredMatrixPresentation R A κ} (h : d.IsSplitSurjective) (h' : d'.IsSplitSurjective) :
    (d.infComapTerm t d').IsSplitSurjective := by
  unfold FilteredMatrixPresentation.IsSplitSurjective FilteredMatrixPresentation.infComapTerm
  intro y z
  obtain ⟨⟨x, hx, e⟩, x', hx', e'⟩ := And.intro (h (y ∘ .inl ∘ .inl) z) (h' (y ∘ .inl ∘ .inr) (generated_subspace_action R t z - y ∘ .inr))
  refine ⟨Sum.elim x x', ?_, ?_⟩ <;> [ext ((i | i) | i); skip] <;> simp [generated_action_fromRows_apply, generated_action_fromBlocks_apply, generated_action_fromCols_apply, generated_subspace_action_neg_apply, generated_subspace_action_mul, hx, hx', e, e']
end IsSplitSurjective

/-- Every formal subspace presentation can be reindexed to Fin-based normal form preserving surjectivity. -/
theorem exists_normal_form_presentation (d : FilteredMatrixPresentation R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (d.IsSplitSurjective → Function.Surjective (generated_subspace_action R (fromRows k p))) ∧ ∀ (M : SubspaceSystem.{u} R) (U : A → M.Sub Unit),
        d.eval U = (Sub.indexedSubspaceProduct (fun j => U (a j)) ⊓ pullbackTensorValuation k ⊥).map p := by
  let e := Fintype.equivFin d.ν
  let f := Fintype.equivFin d.μ
  let E : Unit × Fin _ ≃ d.ν := (Equiv.punitProd _).trans e.symm
  refine ⟨_, _, d.a ∘ e.symm, d.k.submatrix f.symm E, d.p.submatrix id E, fun h w => ?_, fun M U => ?_⟩
  · obtain ⟨x, hx, hx'⟩ := h (w ∘ .inl ∘ f) (w ∘ .inr)
    exact ⟨x ∘ E, by ext (i | i) <;> simp [generated_action_fromRows_apply, generated_action_submatrix_apply, Function.comp_def, hx, hx']⟩
  · refine Sub.ext fun y => ?_
    simp only [mem_presentation_eval_iff, Sub.mem_subspace_map, Sub.mem_subspace_inf_iff, Sub.mem_indexed_subspace_product, Sub.mem_subspace_pullback, Sub.mem_subspace_bot_iff, generated_action_submatrix_apply]
    exact ⟨fun ⟨x, hx, hk, h⟩ => ⟨x ∘ E, ⟨fun j => hx _, by simp [Function.comp_def, hk]; rfl⟩, by simpa [Function.comp_def] using h⟩,
      fun ⟨x, ⟨hx, hk⟩, h⟩ => ⟨x ∘ E.symm, fun j => by simpa [E] using hx (e j), funext fun i => by simpa using congrFun hk (f i), h⟩⟩
end FilteredMatrixPresentation

/-- Degree defect of a kernel-projected subspace equals the stacked-row image defect minus the kernel-matrix image defect. -/
theorem defect_ker_map_eq_sub_fromRows {R : Type} [CommRing R] (N : ShiftedLatticeSystem.{u} R) {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : N.toSubspaceSystem.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) (h : S.map (fromRows k p) ∈ N.L (κ ⊕ ι)) :
    N.integerMatrixDegreeDefect ((S ⊓ pullbackTensorValuation k ⊥).map p) = N.integerMatrixDegreeDefect (S.map (fromRows k p)) - N.integerMatrixDegreeDefect (S.map k) := by
  classical
  have key := N.defect_eq_comap_add_map_split (fromRows (0 : Matrix κ ι R) 1) (fromCols (1 : Matrix κ κ R) 0) (fromCols (0 : Matrix ι κ R) 1) (fromRows 1 0) ?_ ?_ (by rw [fromRows_mul_fromCols, fromRows_mul_fromCols, fromBlocks_add]; simp [fromBlocks_one]) ?_ h
  · rw [show (S.map (fromRows k p)).pullbackTensorValuation (fromRows (0 : Matrix κ ι R) 1) = (S ⊓ pullbackTensorValuation k ⊥).map p from Sub.ext fun y => by
      simp [Sub.mem_subspace_pullback, Sub.mem_subspace_map, Sub.mem_subspace_bot_iff, generated_action_fromRows_apply, Sum.elim_eq_iff, and_assoc],
      Sub.subspace_map_map_eq_mul, fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero] at key
    linarith
  all_goals simp [fromCols_mul_fromRows]

theorem rank_kernel_image_eq_rank_sub {R : Type} [CommRing R] {M : RankedSubspaceSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : M.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) :
    RankedSubspaceSystem.subspaceRank ((S ⊓ pullbackTensorValuation k ⊥).map p : M.Sub ι) =
      RankedSubspaceSystem.subspaceRank (S.map (fromRows k p) : M.Sub _) - RankedSubspaceSystem.subspaceRank (S.map k : M.Sub κ) := by
  have := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel p (S ⊓ pullbackTensorValuation k ⊥)
  rw [show S ⊓ pullbackTensorValuation k ⊥ ⊓ pullbackTensorValuation p ⊥ = S ⊓ pullbackTensorValuation (fromRows k p) ⊥ from Sub.ext fun x => by
    simp only [Sub.mem_subspace_inf_iff, Sub.mem_subspace_pullback, Sub.mem_subspace_bot_iff, generated_action_fromRows_apply, FilteredMatrixPresentation.sum_elim_eq_zero_iff, and_assoc]] at this
  linarith [RankedSubspaceSystem.rank_eq_matrix_image_add_kernel k S, RankedSubspaceSystem.rank_eq_matrix_image_add_kernel (fromRows k p) S]

end Shukta.SubspacePresentation
namespace Shukta
open MeasureTheory
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false

/-- Casts an integer matrix entrywise into a commutative ring. -/
abbrev castIntMatrix (R : Type) [CommRing R] {ι κ : Type} (t : Matrix κ ι ℤ) : Matrix κ ι R := t.map (↑)

def IsSplitSurjective {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] (v : Matrix ρ κ R) : Prop :=
  ∃ s : Matrix κ ρ R, ∀ j j', (v * s) j j' = open Classical in if j = j' then 1 else 0

private theorem isSplitSurjective_iff_exists_right_inv {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] [DecidableEq ρ]
    {v : Matrix ρ κ R} : IsSplitSurjective v ↔ ∃ s : Matrix κ ρ R, v * s = 1 := by
  refine exists_congr fun s => ⟨fun h => Matrix.ext fun j j' => ?_, fun h j j' => ?_⟩ <;>
    simp only [h, Matrix.one_apply] <;> split_ifs <;> rfl

private theorem isSplitSurjective_iff_surjective_action {R : Type} [CommRing R] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ R} : IsSplitSurjective v ↔ Function.Surjective (generated_subspace_action R v) := by
  classical exact isSplitSurjective_iff_exists_right_inv.trans Matrix.mulVec_surjective_iff_exists_right_inverse.symm

private theorem IsSplitSurjective.componentwiseSubmodule {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] {t : Matrix ρ (Unit × κ) R}
    (h : IsSplitSurjective t) : IsSplitSurjective (Matrix.of fun r j => t r ((), j)) :=
  let ⟨s, hs⟩ := h
  ⟨Matrix.of fun j r => s ((), j) r, fun j j' => (Fintype.sum_equiv (Equiv.punitProd κ) _ _ fun _ => rfl).symm.trans (hs j j')⟩

private theorem IsSplitSurjective.isSplitSurjective_fromRows_left {R : Type} [CommRing R] {ρ ρ' κ : Type} [Fintype κ]
    {k : Matrix ρ κ R} {p : Matrix ρ' κ R} (h : IsSplitSurjective (Matrix.fromRows k p)) : IsSplitSurjective k :=
  let ⟨s, hs⟩ := h
  ⟨Matrix.of fun i j => s i (.inl j), fun j j' => (hs (.inl j) (.inl j')).trans (by by_cases h : j = j' <;> simp [h])⟩

namespace SubspaceSystem
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R}

/-- Finite join of box-defect subspaces generated by the columns of an R-matrix applied to unit subspaces. -/
def Sub.matrixSupSubspace {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : M.Sub ρ :=
  Finset.univ.sup fun i => Sub.localFiltrationBoxDefect (fun j => v j i) (U i)

theorem Sub.subspace_restrict_le {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    Sub.matrixSupSubspace v U = (Sub.indexedSubspaceProduct U).map fun j (p : Unit × κ) => v j p.2 := Subtype.ext <| by
  rw [Sub.matrixSupSubspace, Sub.coe_subspace_finset_sup, Finset.sup_univ_eq_iSup]
  exact RelativeRankTheory.iSup_column_images_eq_product_map v U
theorem Sub.matrixSupSubspace_map {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ R)
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : (Sub.matrixSupSubspace v U).map p = Sub.matrixSupSubspace (p * v) U := by
  rw [subspace_restrict_le, subspace_restrict_le]
  exact subspace_map_map_eq_mul p _ _

private theorem Sub.indexed_prod_map_eq_matrixSup {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ (Unit × κ) R)
    (U : κ → M.Sub Unit) : (Sub.indexedSubspaceProduct U).map t = Sub.matrixSupSubspace (Matrix.of fun r j => t r ((), j)) U := by
  rw [subspace_restrict_le]; rfl
end SubspaceSystem

theorem RankedSubspaceSystem.matrixSupSubspace_eq_iSup {R : Type} [CommRing R] {M : RankedSubspaceSystem.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    (SubspaceSystem.Sub.matrixSupSubspace v U : M.Sub ρ) = ⨆ i, SubspaceSystem.Sub.localFiltrationBoxDefect (fun j => v j i) (U i) := by
  rw [SubspaceSystem.Sub.subspace_restrict_le]
  exact (RankedSubspaceSystem.iSup_column_images_eq_product_map v U).symm

/-- Inductive syntax tree of subspaces built from generators using bottom, meet, join, matrix image, and matrix preimage. -/
inductive SubspaceTerm (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : SubspaceTerm R A Unit
  | bot (ι : Type) [Fintype ι] : SubspaceTerm R A ι
  | inf {ι : Type} [Fintype ι] (w w' : SubspaceTerm R A ι) : SubspaceTerm R A ι
  | sup {ι : Type} [Fintype ι] (w w' : SubspaceTerm R A ι) : SubspaceTerm R A ι
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : SubspaceTerm R A ι) : SubspaceTerm R A κ
  | comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : SubspaceTerm R A κ) : SubspaceTerm R A ι

/-- Inductive syntax tree of subspaces built using generators, direct sums, split-surjective images, and meet-preimages. -/
inductive PositiveSubspaceTerm (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : PositiveSubspaceTerm R A Unit
  | degree_direct_sum_of_generated {ι κ : Type} [Fintype ι] [Fintype κ] (e : PositiveSubspaceTerm R A ι) (e' : PositiveSubspaceTerm R A κ) : PositiveSubspaceTerm R A (ι ⊕ κ)
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (h : IsSplitSurjective t) (e : PositiveSubspaceTerm R A ι) : PositiveSubspaceTerm R A κ
  | infComapTerm {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (e : PositiveSubspaceTerm R A ι) (e' : PositiveSubspaceTerm R A κ) :
      PositiveSubspaceTerm R A ι

variable {R : Type} [CommRing R] {A : Type}

def SubspaceTerm.eval {M : SubspaceSystem.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], SubspaceTerm R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @SubspaceTerm.bot _ _ _ _ _ => ⊥
  | _, _, @SubspaceTerm.inf _ _ _ _ _ w w' => w.eval U ⊓ w'.eval U
  | _, _, @SubspaceTerm.sup _ _ _ _ _ w w' => w.eval U ⊔ w'.eval U
  | _, _, @SubspaceTerm.map _ _ _ _ _ _ _ t w => (w.eval U).map t
  | _, _, @SubspaceTerm.comap _ _ _ _ _ _ _ t w => (w.eval U).pullbackTensorValuation t

def PositiveSubspaceTerm.eval {M : SubspaceSystem.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], PositiveSubspaceTerm R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @PositiveSubspaceTerm.degree_direct_sum_of_generated _ _ _ _ _ _ _ e e' => (e.eval U).degree_direct_sum_of_generated (e'.eval U)
  | _, _, @PositiveSubspaceTerm.map _ _ _ _ _ _ _ t _ e => (e.eval U).map t
  | _, _, @PositiveSubspaceTerm.infComapTerm _ _ _ _ _ _ _ t e e' => e.eval U ⊓ (e'.eval U).pullbackTensorValuation t

/-- A subspace is generated by a family if and only if it is the evaluation of some subspace term. -/
theorem SubspaceSystem.isGeneratedSubspace_iff_exists_term {M : SubspaceSystem.{u} R} (U : A → M.Sub Unit) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    SubspaceSystem.IsGeneratedSubspace (Set.range U) ι S ↔ ∃ w : SubspaceTerm R A ι, w.eval U = S := by
  refine ⟨fun h => ?_, ?_⟩
  · induction h with
    | gen hU => obtain ⟨a, rfl⟩ := hU; exact ⟨.gen a, rfl⟩
    | bot ι => exact ⟨.bot ι, rfl⟩
    | inf _ _ h h' => obtain ⟨⟨w, rfl⟩, w', rfl⟩ := And.intro h h'; exact ⟨.inf w w', rfl⟩
    | sup _ _ h h' => obtain ⟨⟨w, rfl⟩, w', rfl⟩ := And.intro h h'; exact ⟨.sup w w', rfl⟩
    | map t _ h => obtain ⟨w, rfl⟩ := h; exact ⟨.map t w, rfl⟩
    | comap t _ h => obtain ⟨w, rfl⟩ := h; exact ⟨.comap t w, rfl⟩
  · rintro ⟨w, rfl⟩
    induction w <;> first | exact .gen ⟨_, rfl⟩ | constructor <;> assumption

open SubspacePresentation.FilteredMatrixPresentation in
attribute [local simp] presentation_eval_pow presentation_eval_map presentation_eval_directSum presentation_eval_infComapTerm SubspaceSystem.Sub.subspace_pow_unit_eq

open SubspacePresentation in
private theorem SubspaceTerm.exists_presentation_eq_eval {ι : Type} [Fintype ι] (w : SubspaceTerm R A ι) : ∃ d : FilteredMatrixPresentation R (Option A) ι,
    ∀ (M : SubspaceSystem.{u} R) (U : A → M.Sub Unit), w.eval U = d.eval fun o => o.elim ⊤ U := by
  classical
  induction w with
  | gen a => exact ⟨.pow (some a) Unit, by simp [SubspaceTerm.eval]⟩
  | bot ι => exact ⟨.map 0 (.pow none Unit), by simp [SubspaceTerm.eval]⟩
  | inf _ _ h h' =>
    obtain ⟨⟨d, hd⟩, d', hd'⟩ := And.intro h h'
    exact ⟨d.infComapTerm 1 d', by simp [SubspaceTerm.eval, hd, hd']⟩
  | sup _ _ h h' =>
    obtain ⟨⟨d, hd⟩, d', hd'⟩ := And.intro h h'
    exact ⟨.map (Matrix.fromCols 1 1) (d.degree_direct_sum_of_generated d'), by simp [SubspaceTerm.eval, SubspaceSystem.Sub.matrix_map_direct_sum_fromCols, hd, hd']⟩
  | map t _ h =>
    obtain ⟨d, hd⟩ := h
    exact ⟨d.map t, by simp [SubspaceTerm.eval, hd]⟩
  | comap t _ h =>
    obtain ⟨d, hd⟩ := h
    exact ⟨(FilteredMatrixPresentation.pow none _).infComapTerm t d, by simp [SubspaceTerm.eval, hd]⟩

open SubspacePresentation in
private theorem PositiveSubspaceTerm.exists_presentation_eq_eval {ι : Type} [Fintype ι] (e : PositiveSubspaceTerm R A ι) : ∃ d : FilteredMatrixPresentation R A ι, d.IsSplitSurjective ∧
    ∀ (M : SubspaceSystem.{u} R) (U : A → M.Sub Unit), e.eval U = d.eval U := by
  induction e with
  | gen a => exact ⟨.pow a Unit, FilteredMatrixPresentation.isSplitSurjective_pow a, by simp [PositiveSubspaceTerm.eval]⟩
  | degree_direct_sum_of_generated _ _ h h' =>
    obtain ⟨⟨d, o, hd⟩, d', o', hd'⟩ := And.intro h h'
    exact ⟨d.degree_direct_sum_of_generated d', o.degree_direct_sum_of_generated o', by simp [PositiveSubspaceTerm.eval, hd, hd']⟩
  | map t ht _ h =>
    obtain ⟨d, o, hd⟩ := h
    exact ⟨d.map t, o.map (isSplitSurjective_iff_surjective_action.1 ht), by simp [PositiveSubspaceTerm.eval, hd]⟩
  | infComapTerm t _ _ h h' =>
    obtain ⟨⟨d, o, hd⟩, d', o', hd'⟩ := And.intro h h'
    exact ⟨d.infComapTerm t d', o.infComapTerm t o', by simp [PositiveSubspaceTerm.eval, hd, hd']⟩

theorem SubspaceTerm.exists_fin_subspace_presentation {ι : Type} [Fintype ι] (w : SubspaceTerm R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      ∀ (M : SubspaceSystem.{u} R) (U : A → M.Sub Unit),
        w.eval U = (SubspaceSystem.Sub.indexedSubspaceProduct (fun j => (a j).elim ⊤ U) ⊓ SubspaceSystem.Sub.pullbackTensorValuation k ⊥).map p := by
  obtain ⟨d, hd⟩ := SubspaceTerm.exists_presentation_eq_eval.{u} w
  obtain ⟨n, m, a, k, p, -, h⟩ := SubspacePresentation.FilteredMatrixPresentation.exists_normal_form_presentation.{u} d
  exact ⟨n, m, a, k, p, fun M U => (hd M U).trans (h M _)⟩
theorem PositiveSubspaceTerm.exists_fin_subspace_presentation {ι : Type} [Fintype ι] (e : PositiveSubspaceTerm R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      IsSplitSurjective (Matrix.fromRows k p) ∧ ∀ (M : SubspaceSystem.{u} R) (U : A → M.Sub Unit),
        e.eval U = (SubspaceSystem.Sub.indexedSubspaceProduct (fun j => U (a j)) ⊓ SubspaceSystem.Sub.pullbackTensorValuation k ⊥).map p := by
  obtain ⟨d, hd, he⟩ := PositiveSubspaceTerm.exists_presentation_eq_eval.{u} e
  obtain ⟨n, m, a, k, p, ho, h⟩ := SubspacePresentation.FilteredMatrixPresentation.exists_normal_form_presentation.{u} d
  exact ⟨n, m, a, k, p, isSplitSurjective_iff_surjective_action.2 (ho hd), fun M U => (he M U).trans (h M U)⟩

/-- Pointwise convergence of matrix-span ranks implies convergence of ranks of all subspace terms. -/
theorem SubspaceTerm.tendsto_subspaceTerm_rank {I : Type*} (l : Filter I) (M : I → RankedSubspaceSystem.{u} R) (U : ∀ i, A → (M i).Sub Unit)
    (N : RankedSubspaceSystem.{u} R) (V : A → N.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → Option A),
      Tendsto (fun i => RankedSubspaceSystem.subspaceRank (M := M i) (SubspaceSystem.Sub.matrixSupSubspace v fun j => (a j).elim ⊤ (U i))) l
        (𝓝 (RankedSubspaceSystem.subspaceRank (M := N) (SubspaceSystem.Sub.matrixSupSubspace v fun j => (a j).elim ⊤ V))))
    {ι : Type} [Fintype ι] (w : SubspaceTerm R A ι) :
    Tendsto (fun i => RankedSubspaceSystem.subspaceRank (M := M i) (w.eval (U i))) l (𝓝 (RankedSubspaceSystem.subspaceRank (M := N) (w.eval V))) := by
  obtain ⟨n, m, a, k, p, e⟩ := SubspaceTerm.exists_fin_subspace_presentation.{u} w
  simp only [e, SubspacePresentation.rank_kernel_image_eq_rank_sub, SubspaceSystem.Sub.indexed_prod_map_eq_matrixSup]
  exact (h _ a).sub (h _ a)


/-- Any rational matrix can be cleared of denominators without changing its matrix-span subspace. -/
theorem exists_int_matrix_same_span {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) :
    ∃ v' : Matrix ρ κ ℤ, ∀ (M : SubspaceSystem.{u} ℚ) (U : κ → M.Sub Unit), SubspaceSystem.Sub.matrixSupSubspace v U = SubspaceSystem.Sub.matrixSupSubspace (castIntMatrix ℚ v') U := by
  have hz : ∀ j i, ∃ z : ℤ, (z : ℚ) = (∏ j', ((v j' i).den : ℚ)) * v j i := fun j i => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j' => (v j' i).den) (Finset.mem_univ j)
    refine ⟨c * (v j i).num, ?_⟩
    rw [← Nat.cast_prod, hc]
    push_cast
    linear_combination (-(c : ℚ)) * Rat.mul_den_eq_num (v j i)
  choose z hz using hz
  refine ⟨Matrix.of z, fun M U => Finset.sup_congr rfl fun i _ => ?_⟩
  rw [SubspaceSystem.Sub.localFiltrationBoxDefect, SubspaceSystem.Sub.localFiltrationBoxDefect, ← SubspaceSystem.Sub.matrix_map_unit_smul (isUnit_iff_ne_zero.2 (by positivity : ∏ j', ((v j' i).den : ℚ) ≠ 0))]
  congr 1; ext j u; simp [hz]

namespace ShiftedLatticeSystem
variable (N : ShiftedLatticeSystem.{u} R)
private theorem map_mem_lattice_of_splitSurjective {ι κ : Type} [Fintype ι] [Fintype κ] {t : Matrix κ ι R} (h : IsSplitSurjective t)
    {S : N.toSubspaceSystem.Sub ι} (hS : S ∈ N.L ι) : S.map t ∈ N.L κ := by
  classical exact (N.map_mem' t _ (isSplitSurjective_iff_exists_right_inv.1 h).choose_spec).1 S hS
/-- Evaluation of any positive subspace term on lattice elements stays in the distinguished sublattice. -/
theorem positiveTerm_eval_mem_lattice {U : A → N.toSubspaceSystem.Sub Unit} (hU : ∀ a, U a ∈ N.L Unit) {ι : Type} [Fintype ι]
    (e : PositiveSubspaceTerm R A ι) : e.eval U ∈ N.L ι := by
  induction e with
  | gen a => exact hU a
  | degree_direct_sum_of_generated _ _ h h' => exact N.directSum_mem_lattice _ h _ h'
  | map t ht _ h => exact map_mem_lattice_of_splitSurjective N ht h
  | infComapTerm t _ _ h h' => exact N.inf_comap_mem_lattice t _ h _ h'
/-- A split-surjective matrix span of lattice elements belongs to the distinguished sublattice. -/
theorem matrixSupSubspace_mem_lattice {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ R} (statusFlagWeight : IsSplitSurjective v)
    {U : κ → N.toSubspaceSystem.Sub Unit} (hU : ∀ i, U i ∈ N.L Unit) : SubspaceSystem.Sub.matrixSupSubspace v U ∈ N.L ρ := by
  rw [SubspaceSystem.Sub.subspace_restrict_le]
  obtain ⟨s, hs⟩ := statusFlagWeight
  exact map_mem_lattice_of_splitSurjective N ⟨fun p j => s p.2 j, fun j j' => (Fintype.sum_equiv (Equiv.punitProd κ) _ _ fun _ => rfl).trans (hs j j')⟩ (indexed_product_mem_subspace_system hU)
def DigitFiltrationRelations (U : A → N.toSubspaceSystem.Sub Unit) : Prop :=
  (∀ a, U a ∈ N.L Unit) ∧ ∀ (ι : Type) [Fintype ι], ∀ S ∈ N.L ι, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ e : PositiveSubspaceTerm R A ι, N.rel S (e.eval U) + N.rel (e.eval U) S < ε
end ShiftedLatticeSystem

/-- Scaling of split-surjective matrix-span defects extends to all positive subspace terms and their relative ranks. -/
theorem PositiveSubspaceTerm.positiveTerm_defect_and_rel_scale (N N' : ShiftedLatticeSystem.{u} R) (U : A → N.toSubspaceSystem.Sub Unit) (U' : A → N'.toSubspaceSystem.Sub Unit)
    (hU : ∀ a, U a ∈ N.L Unit) (hU' : ∀ a, U' a ∈ N'.L Unit) (c : ℝ≥0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → A), IsSplitSurjective v →
      N'.integerMatrixDegreeDefect (SubspaceSystem.Sub.matrixSupSubspace v fun j => U' (a j)) = c * N.integerMatrixDegreeDefect (SubspaceSystem.Sub.matrixSupSubspace v fun j => U (a j)))
    {ι : Type} [Fintype ι] (e e' : PositiveSubspaceTerm R A ι) : N'.integerMatrixDegreeDefect (e.eval U') = c * N.integerMatrixDegreeDefect (e.eval U) ∧
      N'.rel (e.eval U') (e'.eval U') = c * N.rel (e.eval U) (e'.eval U) := by
  classical
  have key : ∀ f : PositiveSubspaceTerm R A ι, N'.integerMatrixDegreeDefect (f.eval U') = c * N.integerMatrixDegreeDefect (f.eval U) := fun f => by
    obtain ⟨n, m, a, k, p, ho, hf⟩ := PositiveSubspaceTerm.exists_fin_subspace_presentation.{u} f
    have H := fun (N : ShiftedLatticeSystem.{u} R) (U : A → N.toSubspaceSystem.Sub Unit) (hU : ∀ a, U a ∈ N.L Unit) => (congrArg N.integerMatrixDegreeDefect (hf _ U)).trans
      (SubspacePresentation.defect_ker_map_eq_sub_fromRows N _ k p (by rw [SubspaceSystem.Sub.indexed_prod_map_eq_matrixSup]; exact N.matrixSupSubspace_mem_lattice ho.componentwiseSubmodule fun j => hU (a j)))
    simp only [H N U hU, H N' U' hU', SubspaceSystem.Sub.indexed_prod_map_eq_matrixSup, h _ a ho.componentwiseSubmodule, h _ a ho.isSplitSurjective_fromRows_left.componentwiseSubmodule, mul_sub]
  refine ⟨key e, ?_⟩
  have := key (.infComapTerm 1 e e')
  simp only [PositiveSubspaceTerm.eval, SubspaceSystem.Sub.subspace_pullback_one] at this
  rw [ShiftedLatticeSystem.rel_eq_ofReal_lattice_rel ⟨_, N'.positiveTerm_eval_mem_lattice hU' e⟩ ⟨_, N'.positiveTerm_eval_mem_lattice hU' e'⟩,
    ShiftedLatticeSystem.rel_eq_ofReal_lattice_rel ⟨_, N.positiveTerm_eval_mem_lattice hU e⟩ ⟨_, N.positiveTerm_eval_mem_lattice hU e'⟩,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.coe_nonneg]
  exact congrArg ENNReal.ofReal ((congrArg₂ (· - ·) (key e) this).trans (mul_sub _ _ _).symm)

end Shukta
namespace Shukta
open MeasureTheory
open scoped NNReal
open MetricCone

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{u} K} {ρ κ : Type}
section
variable [Fintype ρ] [Fintype κ]

/-- Predicate asserting that every standard basis vector appears as some column of an integer matrix. -/
def HasStdBasisCols [DecidableEq ρ] (v : Matrix ρ κ ℤ) : Prop := ∀ j, ∃ i, ∀ j', v j' i = if j' = j then 1 else 0

/-- Centered rank function of a shifted matrix-span filtration at a real level. -/
def matrixFiltrationIntegrand (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) : ℝ :=
  RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun i => (y i).step (b - β i)) - if b < 0 then (Fintype.card ρ : ℝ) else 0
/-- Integral over real levels of the centered rank of a matrix-span filtration. -/
def matrixFiltrationDegree (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : ℝ := ∫ b, matrixFiltrationIntegrand v y β b

theorem matrixSpanSubspace_eq_matrixSup (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) : matrixSpanSubspace v U = SubspaceSystem.Sub.matrixSupSubspace (castIntMatrix K v) U :=
  (Finset.sup_univ_eq_iSup _).symm

/-- Upper-tail probability of a centered Gaussian with given scale above a real threshold. -/
def gaussianTailProb (d b : ℝ) : ℝ := (ProbabilityTheory.gaussianReal 0 1).real {z | b ≤ d * z}

/-- Uncurried family of unit subspaces given by evaluating filtration steps at indexed pairs. -/
def filtrationStepFamily {A : Type} (y : A → M.F) (p : A × ℝ) : M.Sub Unit := (y p.1).step p.2
end
namespace MatrixFiltration
open SubspaceSystem.Sub RankedSubspaceSystem
variable {ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

theorem subspace_rank_mono {A B : M.Sub ρ} (h : A ≤ B) : subspaceRank A ≤ subspaceRank B := ContinuousValuedLattice.val_le_val_of_le h

theorem rank_map_eq_of_left_inv [DecidableEq ρ] {t : Matrix ρ' ρ K} {s : Matrix ρ ρ' K} (h : s * t = 1) (A : M.Sub ρ) :
    subspaceRank (M := M) (A.map t) = subspaceRank A := by
  simp [rank_eq_matrix_image_add_kernel t A, matrix_comap_bot_of_left_inverse h, subspace_rank_bot]

section
omit [Fintype κ] [Fintype κ']
theorem boxDefect_le_matrixSpanSubspace (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) (i : κ) :
    localFiltrationBoxDefect (fun j => (v j i : K)) (U i) ≤ matrixSpanSubspace v U :=
  le_iSup_of_le i le_rfl

theorem matrixSpanSubspace_le_of_forall {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit} {S : M.Sub ρ}
    (h : ∀ i, localFiltrationBoxDefect (fun j => (v j i : K)) (U i) ≤ S) : matrixSpanSubspace v U ≤ S := iSup_le h

theorem matrixSpanSubspace_mono (v : Matrix ρ κ ℤ) : Monotone (matrixSpanSubspace (M := M) v) := fun _ _ h =>
  iSup_mono fun i => subspace_map_mono _ (h i)

theorem matrixSpanSubspace_bot (v : Matrix ρ κ ℤ) : matrixSpanSubspace (M := M) v ⊥ = ⊥ := by
  simp [matrixSpanSubspace, localFiltrationBoxDefect]

theorem matrixSpanSubspace_eq_top_of_cols [DecidableEq ρ] {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit}
    (h : ∀ j, ∃ i, U i = ⊤ ∧ ∀ j', v j' i = if j' = j then 1 else 0) : matrixSpanSubspace v U = ⊤ := by
  choose f hf using h
  refine top_unique (le_trans (fun x _ => ?_) (iSup_le fun j => boxDefect_le_matrixSpanSubspace v U (f j)))
  rw [coe_subspace_iSup_of_finite, show x = ∑ j, fun j' => (v j' (f j) : K) • x j by funext j'; simp [Finset.sum_apply, hf]]
  exact Submodule.sum_mem_iSup fun j => mem_subspace_vector_image.2 ⟨x j, (hf j).1 ▸ mem_subspace_top _, rfl⟩

theorem matrixSpanSubspace_top_of_stdCols [DecidableEq ρ] {v : Matrix ρ κ ℤ} (statusFlagWeight : HasStdBasisCols v) : matrixSpanSubspace (M := M) v ⊤ = ⊤ :=
  matrixSpanSubspace_eq_top_of_cols fun j => (statusFlagWeight j).imp fun _ hi => ⟨rfl, hi⟩

theorem matrixSpanSubspace_map_cast (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    (matrixSpanSubspace v U).map (castIntMatrix K p) = matrixSpanSubspace (p * v) U := by
  simp only [matrixSpanSubspace, matrix_map_iSup, subspace_vector_image_map]
  congr! with i j
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

theorem matrixSpanSubspace_fromCols (v : Matrix ρ κ ℤ) (v' : Matrix ρ κ' ℤ) (U : κ ⊕ κ' → M.Sub Unit) :
    matrixSpanSubspace (Matrix.fromCols v v') U = matrixSpanSubspace v (fun i => U (.inl i)) ⊔ matrixSpanSubspace v' fun i => U (.inr i) := by
  simp [matrixSpanSubspace, iSup_sum]

theorem matrixSpanSubspace_zero (U : κ → M.Sub Unit) : matrixSpanSubspace (0 : Matrix ρ κ ℤ) U = ⊥ := by
  simp [matrixSpanSubspace, localFiltrationBoxDefect]
  exact fun i => subspace_map_zero (U i)

theorem boxDefect_scale_eq_of_ne_zero {q : K} (hq : q ≠ 0) (w : ρ → K) (U : M.Sub Unit) : localFiltrationBoxDefect (fun j => q * w j) U = localFiltrationBoxDefect w U :=
  matrix_map_unit_smul (IsUnit.mk0 q hq) _ U
end

private theorem matrixSpanSubspace_eq_prod_map (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    matrixSpanSubspace v U = (indexedSubspaceProduct U).map (Matrix.of fun k p => (v k p.2 : K)) :=
  iSup_column_images_eq_product_map (castIntMatrix K v) U

theorem rank_matrixSpan_sub_le_sum_rel (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    subspaceRank (matrixSpanSubspace v U) - subspaceRank (matrixSpanSubspace v V) ≤ ∑ i, ContinuousValuedLattice.rel (U i) (V i) := by
  have e : ContinuousValuedLattice.rel (matrixSpanSubspace v U) (matrixSpanSubspace v V) ≤ ∑ i, ContinuousValuedLattice.rel (U i) (V i) := by
    simp only [matrixSpanSubspace_eq_prod_map, ← rel_toReal_eq_lattice_rel]
    refine (ENNReal.toReal_mono (relative_rank_ne_top _ _) (M.rel_image_le_of_val_control _ _ _)).trans ?_
    rw [M.rel_product_eq_sum, ENNReal.toReal_sum fun _ _ => relative_rank_ne_top _ _]
  exact (sub_le_sub_left (subspace_rank_mono inf_le_right) _).trans e

theorem rank_matrixSpan_sub_le_of_le (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) (h : V ≤ U) :
    subspaceRank (matrixSpanSubspace v U) - subspaceRank (matrixSpanSubspace v V) ≤ ∑ i, (subspaceRank (U i) - subspaceRank (V i)) :=
  (rank_matrixSpan_sub_le_sum_rel v U V).trans_eq <| Finset.sum_congr rfl fun i _ => by
    rw [ContinuousValuedLattice.rel, inf_eq_right.2 (h i)]; rfl

theorem rank_matrixSpan_one_eq_sum [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    subspaceRank (matrixSpanSubspace (1 : Matrix ρ ρ ℤ) U) = ∑ j, subspaceRank (U j) := by
  rw [matrixSpanSubspace_eq_prod_map, rank_map_eq_of_left_inv (s := Matrix.of fun (p : Unit × ρ) k => (1 : Matrix ρ ρ K) k p.2),
    subspace_rank_product_eq_sum]
  ext ⟨⟨⟩, j⟩ ⟨⟨⟩, j'⟩
  simp [Matrix.mul_apply, Matrix.one_apply, @eq_comm _ j']

omit [Fintype κ'] in
theorem matrixSpanSubspace_mul_le (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ) {U : κ → M.Sub Unit} {U' : κ' → M.Sub Unit}
    (h : ∀ i i', q i i' ≠ 0 → U' i' ≤ U i) : matrixSpanSubspace (v * q) U' ≤ matrixSpanSubspace v U :=
  iSup_le fun i' x hx => by
    obtain ⟨y, hy, hxy⟩ := mem_subspace_vector_image.1 hx
    have e : x = ∑ i, fun j => (v j i : K) • ((q i i' : K) • y) := by
      rw [hxy]
      funext j
      simp [Matrix.mul_apply, Finset.sum_apply, Finset.sum_smul, mul_smul]
    rw [e]
    refine (matrixSpanSubspace v U).1.sum_mem fun i _ => ?_
    by_cases hq : q i i' = 0
    · simp [hq]; exact zero_mem _
    · exact boxDefect_le_matrixSpanSubspace v U i (mem_subspace_vector_image.2 ⟨_, h i i' hq ((U' i').1.smul_mem (q i i' : K) hy), rfl⟩)

section Blocks
omit [Fintype κ] [Fintype κ']
variable [DecidableEq ρ] [DecidableEq ρ'] (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
  (U : κ ⊕ κ' → M.Sub Unit)

/-- Rank of a block upper-triangular integer matrix span is at least the sum of the diagonal block ranks. -/
theorem rank_matrixSpan_fromBlocks_upper_ge : subspaceRank (matrixSpanSubspace v fun i => U (.inl i)) + subspaceRank (matrixSpanSubspace v' fun i => U (.inr i)) ≤
    subspaceRank (matrixSpanSubspace (Matrix.fromBlocks v w 0 v') U) := by
  have := rank_eq_matrix_image_add_kernel (castIntMatrix K (Matrix.fromCols (0 : Matrix ρ' ρ ℤ) 1)) (matrixSpanSubspace (Matrix.fromBlocks v w 0 v') U)
  rw [matrixSpanSubspace_map_cast] at this
  simp [← Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.mul_fromCols, Matrix.fromCols_mul_fromRows, matrixSpanSubspace_fromCols, matrixSpanSubspace_zero] at this ⊢
  rw [this, add_comm]
  refine add_le_add le_rfl (le_trans ?_ (subspace_rank_mono (le_inf le_sup_left (subspace_map_le_iff_le_pullback.1 ?_))))
  · simpa [matrixSpanSubspace_map_cast, Matrix.fromCols_mul_fromRows] using subspace_rank_matrix_map_le (castIntMatrix K (Matrix.fromCols 1 (0 : Matrix ρ ρ' ℤ))) (matrixSpanSubspace (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) fun i => U (.inl i))
  · simp [matrixSpanSubspace_map_cast, Matrix.fromCols_mul_fromRows, matrixSpanSubspace_zero]

/-- Rank of a block-diagonal integer matrix span equals the sum of the block span ranks. -/
theorem rank_matrixSpan_fromBlocks_diag : subspaceRank (matrixSpanSubspace (Matrix.fromBlocks v 0 0 v') U) =
    subspaceRank (matrixSpanSubspace v fun i => U (.inl i)) + subspaceRank (matrixSpanSubspace v' fun i => U (.inr i)) := by
  refine le_antisymm ((subspace_rank_mono (iSup_le fun i x hx => ?_)).trans (subspace_rank_direct_sum _ _).le) (rank_matrixSpan_fromBlocks_upper_ge v 0 v' U)
  obtain ⟨y, hy, rfl⟩ := mem_subspace_vector_image.1 hx
  refine mem_subspace_direct_sum.2 ⟨?_, ?_⟩ <;> rcases i with i | i
  · exact boxDefect_le_matrixSpanSubspace v _ i (mem_subspace_vector_image.2 ⟨y, hy, by funext j; simp⟩)
  · simp; exact zero_mem _
  · simp; exact zero_mem _
  · exact boxDefect_le_matrixSpanSubspace v' _ i (mem_subspace_vector_image.2 ⟨y, hy, by funext j; simp⟩)
end Blocks

end MatrixFiltration
open MatrixFiltration
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ}

theorem is_filtration_finset_threshold_sup (statusFlagWeight : HasStdBasisCols v) (y : κ → M.F) (β : κ → ℝ) :
    IsValuedFiltration fun b => matrixSpanSubspace v fun i => (y i).step (b - β i) := by
  simpa only [ValuedFiltration.step_translate_levels] using
    ValuedFiltration.is_filtration_of_finite_product_map (matrixSpanSubspace_mono v) (matrixSpanSubspace_top_of_stdCols statusFlagWeight) (matrixSpanSubspace_bot v)
    (rank_matrixSpan_sub_le_of_le v) fun i => (y i).translateLevels (β i)

/-- Filtration object in the subspace lattice associated to a matrix with standard basis columns and shifted unit filtrations. -/
def matrixFiltrationObj (statusFlagWeight : HasStdBasisCols v) (y : κ → M.F) (β : κ → ℝ) : ValuedFiltration (M.Sub ρ) :=
  ValuedFiltration.ofSubspaceFamily (fun b => matrixSpanSubspace v fun i => (y i).step (b - β i)) (is_filtration_finset_threshold_sup statusFlagWeight y β)

theorem matrixFiltrationObj_step (statusFlagWeight : HasStdBasisCols v) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (matrixFiltrationObj statusFlagWeight y β).step b = matrixSpanSubspace v fun i => (y i).step (b - β i) := rfl

omit [DecidableEq ρ] in
theorem subspace_lattice_rank_eq_card_mul (hm : M.totalValuation = 1) : totalValuation (M.Sub ρ) = Fintype.card ρ := by
  rw [RankedSubspaceSystem.subspace_lattice_rank_eq_card_mul, hm, mul_one]

theorem matrixFiltrationIntegrand_eq_val_sub (hm : M.totalValuation = 1) (statusFlagWeight : HasStdBasisCols v) (y : κ → M.F) (β : κ → ℝ) :
    matrixFiltrationIntegrand v y β = fun b => val ((matrixFiltrationObj statusFlagWeight y β).step b) - if b < 0 then totalValuation (M.Sub ρ) else 0 := by
  rw [subspace_lattice_rank_eq_card_mul hm]
  rfl

/-- The matrix-filtration degree equals the mean of the associated subspace filtration object. -/
theorem matrixFiltrationDegree_eq_mean (hm : M.totalValuation = 1) (statusFlagWeight : HasStdBasisCols v) (y : κ → M.F) (β : κ → ℝ) :
    matrixFiltrationDegree v y β = (matrixFiltrationObj statusFlagWeight y β).slopeMoment := by
  rw [matrixFiltrationDegree, ValuedFiltration.slope_moment_eq_integral_strict_center, matrixFiltrationIntegrand_eq_val_sub hm statusFlagWeight]

theorem matrixFiltrationObj_shift_const (statusFlagWeight : HasStdBasisCols v) (y : κ → M.F) (β : κ → ℝ) (c : ℝ) :
    matrixFiltrationObj statusFlagWeight y (fun i => β i + c) = (matrixFiltrationObj statusFlagWeight y β).translateLevels c :=
  ValuedFiltration.ext (funext fun b => by simp only [ValuedFiltration.step_translate_levels, matrixFiltrationObj_step, sub_add_eq_sub_sub, sub_right_comm])

theorem matrixFiltrationObj_smul (statusFlagWeight : HasStdBasisCols v) (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    matrixFiltrationObj statusFlagWeight (fun i => ξ • y i) (fun i => ξ * β i) = ξ • matrixFiltrationObj statusFlagWeight y β := by
  refine ValuedFiltration.ext (funext fun b => ?_)
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [zero_smul_cone_point, matrixFiltrationObj_step, ValuedFiltration.zero_filtration_step]
    split_ifs
    exacts [matrixSpanSubspace_top_of_stdCols statusFlagWeight, matrixSpanSubspace_bot v]
  · simp [ValuedFiltration.smul_filtration_step hξ, matrixFiltrationObj_step, sub_div, hξ]

/-- Convex combinations of shifts are dominated pointwise by the lattice convolution of the matrix filtrations. -/
theorem matrixFiltrationObj_step_convex_le (statusFlagWeight : HasStdBasisCols v) (y : κ → M.F) (β β' : κ → ℝ) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (hst : (s : ℝ) + t = 1) (c : ℝ) : (matrixFiltrationObj statusFlagWeight y fun i => s * β i + t * β' i).step c ≤
      (s • matrixFiltrationObj statusFlagWeight y β ⊞₂ t • matrixFiltrationObj statusFlagWeight y β').step c := by
  rw [ValuedFiltration.filtration_box_step]
  refine le_iInf₂ fun c' hc' =>
    ((matrixFiltrationObj statusFlagWeight y _).anti hc'.le).trans (iSup_le fun i => ?_)
  set w := c' - (s * β i + t * β' i) with hw
  have e : c' - s * (w + β i) = t * (w + β' i) := by linear_combination -hw - w * hst
  refine le_iSup_of_le (s * (w + β i)) (le_inf ?_ ?_)
  · simpa [w, matrixFiltrationObj_step, ValuedFiltration.smul_filtration_step hs, hs] using boxDefect_le_matrixSpanSubspace v (fun k => (y k).step (w + β i - β k)) i
  · rw [ValuedFiltration.smul_filtration_step ht, e]
    simpa [w, matrixFiltrationObj_step, ht] using boxDefect_le_matrixSpanSubspace v (fun k => (y k).step (w + β' i - β' k)) i

end Shukta
namespace Shukta.MatrixFiltration
open MeasureTheory Set

/-- Convergence of interval integrals of antitone functions implies pointwise convergence at continuity points of the limit. -/
theorem tendsto_zero_of_intervalIntegral_anti {I : Type*} {l : Filter I} {g : I → ℝ → ℝ} {G : ℝ → ℝ} (hg : ∀ i, Antitone (g i))
    (hG : Antitone G) (cont : ContinuousAt G 0)
    (h : ∀ a b, a ≤ b → Tendsto (fun i => ∫ t in a..b, g i t) l (𝓝 (∫ t in a..b, G t))) :
    Tendsto (fun i => g i 0) l (𝓝 (G 0)) := by
  refine tendsto_order.2 ⟨fun w hw => ?_, fun u hu => ?_⟩
  · obtain ⟨δ, hδ, hGδ⟩ := (cont.eventually (lt_mem_nhds hw)).exists_gt
    filter_upwards [(h 0 δ hδ.le).eventually (lt_mem_nhds ((mul_lt_mul_of_pos_left hGδ hδ).trans_le (by simpa using intervalIntegral.integral_mono_on (μ := volume) hδ.le intervalIntegrable_const hG.intervalIntegrable fun t ht => hG ht.2)))] with i hi
    exact lt_of_mul_lt_mul_left (hi.trans_le (by simpa using intervalIntegral.integral_mono_on (μ := volume) hδ.le (hg i).intervalIntegrable intervalIntegrable_const fun t ht => hg i ht.1)) hδ.le
  · obtain ⟨δ, hδ, hGδ⟩ := (cont.eventually (gt_mem_nhds hu)).exists_lt
    filter_upwards [(h δ 0 hδ.le).eventually (gt_mem_nhds ((by simpa using intervalIntegral.integral_mono_on (μ := volume) hδ.le hG.intervalIntegrable intervalIntegrable_const fun t ht => hG ht.1 : _ ≤ -δ * G δ).trans_lt
      (mul_lt_mul_of_pos_left hGδ (neg_pos.2 hδ))))] with i hi
    exact lt_of_mul_lt_mul_left ((by simpa using intervalIntegral.integral_mono_on (μ := volume) hδ.le intervalIntegrable_const (hg i).intervalIntegrable fun t ht => hg i ht.2 : -δ * g i 0 ≤ _).trans_lt hi) (neg_pos.2 hδ).le

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] {A : Type}

/-- Rank of the matrix-span subspace at a given real level for shifted unit filtrations. -/
def matrixFiltrationRank (v : Matrix ρ κ ℤ) (a : κ → Option A) (w : A → M.F) (β : κ → ℝ) (b : ℝ) : ℝ :=
  RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun i => ((a i).elim 0 w).step (b - β i))

theorem matrixFiltrationRank_antitone (v : Matrix ρ κ ℤ) (a : κ → Option A) (w : A → M.F) (β : κ → ℝ) : Antitone (matrixFiltrationRank v a w β) := fun _ _ h =>
  subspace_rank_mono (matrixSpanSubspace_mono v fun i => ((a i).elim 0 w).anti (sub_le_sub_right h _))

theorem matrixFiltrationRank_continuousAt (v : Matrix ρ κ ℤ) (a : κ → Option A) (w : A → M.F) (β : κ → ℝ) {b : ℝ}
    (h : ∀ i, ContinuousAt (fun c => val (((a i).elim 0 w).step c)) (b - β i)) : ContinuousAt (matrixFiltrationRank v a w β) b := by
  have key : ∀ c d, c ≤ d → matrixFiltrationRank v a w β c - matrixFiltrationRank v a w β d ≤ ∑ i, val (((a i).elim 0 w).step (c - β i)) - ∑ i, val (((a i).elim 0 w).step (d - β i)) := fun c d hc =>
    (rank_matrixSpan_sub_le_of_le v _ _ fun i => ((a i).elim 0 w).anti (sub_le_sub_right hc _)).trans_eq (Finset.sum_sub_distrib _ _)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun c => ?_) (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_finsetSum Finset.univ fun i _ => (h i).tendsto.comp ((continuous_sub_right (β i)).tendsto b))))
  simp only [Real.norm_eq_abs, Function.comp_apply]
  rcases le_total c b with hc | hc
  · exact abs_le_abs_of_nonneg (sub_nonneg.2 (matrixFiltrationRank_antitone v a w β hc)) (key c b hc)
  · exact (abs_sub_comm _ _).trans_le ((abs_le_abs_of_nonneg (sub_nonneg.2 (matrixFiltrationRank_antitone v a w β hc)) (key b c hc)).trans_eq (abs_sub_comm _ _))

variable [DecidableEq ρ]

theorem hasStdBasisCols_fromCols_one (v : Matrix ρ κ ℤ) : HasStdBasisCols (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) := fun j =>
  ⟨.inr j, fun j' => by simp [Matrix.one_apply]⟩

/-- Expresses the interval integral of the matrix-filtration rank via a difference of augmented matrix-filtration degrees. -/
theorem intervalIntegral_matrixFiltrationRank (hm : M.totalValuation = 1) {s t : ℝ} (hab : s ≤ t) (v : Matrix ρ κ ℤ) (a : κ → Option A) (w : A → M.F) (β : κ → ℝ) :
    ∫ r in s..t, matrixFiltrationRank v a w β r = (t - s) * Fintype.card ρ -
      (matrixFiltrationDegree (Matrix.fromCols v 1) (fun k => (Sum.elim a (fun _ : ρ => none) k).elim 0 w) (Sum.elim β fun _ => t) -
        matrixFiltrationDegree (Matrix.fromCols v 1) (fun k => (Sum.elim a (fun _ : ρ => none) k).elim 0 w) (Sum.elim β fun _ => s)) := by
  have hr : ∀ φ r, matrixFiltrationRank (Matrix.fromCols v 1) (Sum.elim a fun _ : ρ => none) w (Sum.elim β fun _ => φ) r =
      if r ≤ φ then (Fintype.card ρ : ℝ) else matrixFiltrationRank v a w β r := fun φ r => by
    simp only [matrixFiltrationRank, matrixSpanSubspace_fromCols, Sum.elim_inl, Sum.elim_inr, Option.elim_none, ValuedFiltration.zero_filtration_step, sub_nonpos]
    split_ifs
    · rw [matrixSpanSubspace_eq_top_of_cols (U := fun _ => ⊤) fun j => ⟨j, rfl, fun j' => Matrix.one_apply⟩, sup_top_eq,
        RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, hm, mul_one]
    · rw [show matrixSpanSubspace (M := M) (1 : Matrix ρ ρ ℤ) (fun _ => ⊥) = ⊥ from matrixSpanSubspace_bot _, sup_bot_eq]
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', ← smul_eq_mul, ← intervalIntegral.integral_const, ← intervalIntegral.integral_sub intervalIntegrable_const
    (matrixFiltrationRank_antitone _ _ _ _).intervalIntegrable, matrixFiltrationDegree, matrixFiltrationDegree, ← integral_sub, intervalIntegral.integral_of_le hab,
    ← integral_indicator measurableSet_Ioc]
  · congr 1; funext r
    show matrixFiltrationRank _ _ w _ r - _ - (matrixFiltrationRank _ _ w _ r - _) = _
    simp only [hr, indicator_apply, mem_Ioc]
    grind
  all_goals rw [matrixFiltrationIntegrand_eq_val_sub hm (hasStdBasisCols_fromCols_one v)]; exact ValuedFiltration.integrable_val_step_sub_strict_baseline _

end Shukta.MatrixFiltration
namespace Shukta
open MeasureTheory
open MetricCone CompleteCAT0Space MatrixFiltration
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem integralDegreeFunctional_eq_degree {N : Type} [AlphabetFamily N] [DecidableEq N] (F : IndexedPartitionFiltration N → M.F) (s : FiltrationMatrixInput N ρ κ) :
    integralDegreeFunctional F s = matrixFiltrationDegree s.v (fun i => F (s.x i)) s.β := by
  rw [integralDegreeFunctional, dif_pos (Finite.of_fintype ρ), Subsingleton.elim (Fintype.ofFinite ρ) ‹_›]
  rfl

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.totalValuation = 1) (statusFlagWeight : HasStdBasisCols v)
include hm statusFlagWeight
theorem matrixFiltrationIntegrand_integrable (y : κ → M.F) (β : κ → ℝ) : Integrable (matrixFiltrationIntegrand v y β) := by
  rw [matrixFiltrationIntegrand_eq_val_sub hm statusFlagWeight]; exact ValuedFiltration.integrable_val_step_sub_strict_baseline _
theorem matrixFiltrationDegree_eq_shifted_zero (y : κ → M.F) (β : κ → ℝ) : matrixFiltrationDegree v y β = matrixFiltrationDegree v (fun i => (y i).translateLevels (β i)) 0 := by
  simp only [matrixFiltrationDegree, matrixFiltrationIntegrand, ValuedFiltration.step_translate_levels, Pi.zero_apply, sub_zero]
/-- Lipschitz bound for the matrix-filtration degree in terms of the sum of filtration distances. -/
theorem abs_sub_matrixFiltrationDegree_le (y y' : κ → M.F) (β : κ → ℝ) : |matrixFiltrationDegree v y β - matrixFiltrationDegree v y' β| ≤ ∑ i, dist (y i) (y' i) := by
  have key : ∀ z z' : κ → M.F, matrixFiltrationDegree v z 0 - matrixFiltrationDegree v z' 0 ≤ ∑ i, dist (z i) (z' i) := fun z z' => by
    have int := fun i (_ : i ∈ Finset.univ) => ValuedFiltration.integrable_rel_steps (z i) (z' i)
    have I := matrixFiltrationIntegrand_integrable hm statusFlagWeight
    rw [matrixFiltrationDegree, matrixFiltrationDegree, ← integral_sub (I z 0) (I z' 0)]
    exact (integral_mono ((I z 0).sub (I z' 0)) (integrable_finsetSum _ int) fun b => by
      simpa [matrixFiltrationIntegrand] using rank_matrixSpan_sub_le_sum_rel v (fun i => (z i).step b) fun i => (z' i).step b).trans
      ((integral_finsetSum _ int).trans_le (Finset.sum_le_sum fun i _ =>
        ValuedFiltration.integral_rel_le_dist_of_val_one (RankedSubspaceSystem.total_valuation_eq_total_mass.trans hm) (z i) (z' i)))
  have h := fun y y' : κ → M.F => key (fun i => (y i).translateLevels (β i)) fun i => (y' i).translateLevels (β i)
  simp only [ValuedFiltration.dist_translate_translate_eq, ← matrixFiltrationDegree_eq_shifted_zero hm statusFlagWeight] at h
  exact abs_sub_le_iff.2 ⟨h y y', by simpa only [dist_comm] using h y' y⟩
theorem matrixFiltrationDegree_smul (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    matrixFiltrationDegree v (fun i => ξ • y i) (fun i => ξ * β i) = ξ * matrixFiltrationDegree v y β := by
  rw [matrixFiltrationDegree_eq_mean hm statusFlagWeight, matrixFiltrationDegree_eq_mean hm statusFlagWeight, matrixFiltrationObj_smul, ValuedFiltration.slope_moment_smul]
/-- The matrix-filtration degree is a convex function of the shift vector. -/
theorem matrixFiltrationDegree_convexOn (y : κ → M.F) : ConvexOn ℝ Set.univ (matrixFiltrationDegree v y) := by
  refine ⟨convex_univ, fun β _ β' _ s t hs ht hst => ?_⟩
  rcases hs.eq_or_lt with rfl | hs
  · simp_all
  rcases ht.eq_or_lt with rfl | ht
  · simp_all
  lift s to ℝ≥0 using hs.le
  lift t to ℝ≥0 using ht.le
  have := ValuedFiltration.slope_moment_le_of_step_le (matrixFiltrationObj_step_convex_le statusFlagWeight y β β' (by exact_mod_cast hs.ne') (by exact_mod_cast ht.ne') hst)
  simp only [ValuedFiltration.slope_moment_box_add, ValuedFiltration.slope_moment_smul, ← matrixFiltrationDegree_eq_mean hm statusFlagWeight] at this
  exact this
end

/-- Two-column matrix-filtration degree equals the expectation of the shifted maximum under the joint filtration measure. -/
theorem matrixFiltrationDegree_pair_eq_max (hm : M.totalValuation = 1) (y y' : M.F) (ϑ : ℝ) :
    matrixFiltrationDegree (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ∫ p, max p.1 (p.2 + ϑ) ∂ValuedFiltration.jointSlopeMeasure y y' := by
  have statusFlagWeight : HasStdBasisCols (ρ := Unit) (κ := Bool) fun _ _ => 1 := fun _ => ⟨true, fun _ => by simp⟩
  set J := matrixFiltrationObj statusFlagWeight (fun b => if b then y' else y) fun b => if b then ϑ else 0
  have hw : ∀ b, J.step b = y.step b ⊔ y'.step (b - ϑ) := fun b => by
    refine (matrixFiltrationObj_step statusFlagWeight _ _ b).trans ?_
    simp [matrixSpanSubspace, iSup_bool_eq, SubspaceSystem.Sub.localFiltrationBoxDefect, show (Matrix.of fun _ _ => (1 : K) : Matrix Unit Unit K) = 1 from Matrix.ext fun _ _ => rfl, sup_comm]
  have hmax : Measurable fun p : ℝ × ℝ => max p.1 (p.2 + ϑ) := by fun_prop
  have hl : J.slopeMeasure = (ValuedFiltration.jointSlopeMeasure y y').map fun p => max p.1 (p.2 + ϑ) := ValuedFiltration.slope_measure_eq_of_real_Ici J fun a => by
    have e : (fun p : ℝ × ℝ => max p.1 (p.2 + ϑ)) ⁻¹' Set.Ici a =
        Set.Ici a ×ˢ Set.univ ∪ Set.univ ×ˢ Set.Ici (a - ϑ) := by
      ext p; simp [le_max_iff]
    have u := measureReal_union_add_inter (μ := ValuedFiltration.jointSlopeMeasure y y') (s := Set.Ici a ×ˢ Set.univ)
      (t := Set.univ ×ˢ Set.Ici (a - ϑ)) (MeasurableSet.univ.prod measurableSet_Ici)
    rw [Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, ValuedFiltration.joint_slope_real_Ici_prod_Ici, ValuedFiltration.joint_slope_real_Ici_prod_univ,
      ValuedFiltration.joint_slope_real_univ_prod_Ici] at u
    rw [map_measureReal_apply hmax measurableSet_Ici, e, hw]
    linarith [ContinuousValuedLattice.val_sup_add_val_inf (y.step a) (y'.step (a - ϑ))]
  rw [matrixFiltrationDegree_eq_mean hm statusFlagWeight, ValuedFiltration.slopeMoment, hl]
  exact integral_map hmax.aemeasurable measurable_id.aestronglyMeasurable
theorem matrixFiltrationDegree_one_eq_sum [DecidableEq ρ] (hm : M.totalValuation = 1) (y : ρ → M.F) (β : ρ → ℝ) :
    matrixFiltrationDegree (1 : Matrix ρ ρ ℤ) y β = ∑ j, ((y j).slopeMoment + β j) := by
  have e : ∀ j, (y j).slopeMoment + β j = ∫ b, (val (((y j).translateLevels (β j)).step b) -
      if b < 0 then totalValuation (M.Sub Unit) else 0) := fun j => by
    rw [← ValuedFiltration.slope_moment_eq_integral_strict_center, ValuedFiltration.slope_moment_translate, RankedSubspaceSystem.total_valuation_eq_total_mass, hm, mul_one]
  simp only [e, matrixFiltrationDegree]
  rw [← integral_finsetSum _ fun j _ => ValuedFiltration.integrable_val_step_sub_strict_baseline _]
  congr 1; funext b
  simp only [matrixFiltrationIntegrand, rank_matrixSpan_one_eq_sum, ValuedFiltration.step_translate_levels, RankedSubspaceSystem.lattice_val_eq_subspace_rank, RankedSubspaceSystem.total_valuation_eq_total_mass, hm,
    Finset.sum_sub_distrib]
  split_ifs <;> simp

/-- Convergence of matrix-filtration degrees implies convergence of all step-intersection matrix-span ranks for atomless limits. -/
theorem tendsto_matrixSpan_rank_of_degree {I : Type*} (l : Filter I) {A : Type} (M : I → RankedSubspaceSystem.{u} K) (hM : ∀ i, (M i).totalValuation = 1)
    (y : ∀ i, A → (M i).F) (N : RankedSubspaceSystem.{u} K) (hN : N.totalValuation = 1) (z : A → N.F) (hAtomlessLaw : ∀ a b, (z a).slopeMeasure {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → Option A) (β : κ → ℝ),
      HasStdBasisCols v → Tendsto (fun i => matrixFiltrationDegree v (fun k => (a k).elim 0 (y i)) β) l
        (𝓝 (matrixFiltrationDegree v (fun k => (a k).elim 0 z) β)))
    (v : Matrix ρ κ ℤ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun k => (a k).elim ⊤ (filtrationStepFamily (y i)))) l
      (𝓝 (RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun k => (a k).elim ⊤ (filtrationStepFamily z)))) := by
  classical
  let a' : κ → Option A := fun k => (a k).map Prod.fst
  let β : κ → ℝ := fun k => (a k).elim 1 fun p => -p.2
  have e0 : ∀ {L : RankedSubspaceSystem.{u} K} (w : A → L.F),
      RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun k => (a k).elim ⊤ (filtrationStepFamily w)) = matrixFiltrationRank v a' w β 0 := fun w => by
    unfold matrixFiltrationRank
    congr 2
    funext k
    simp only [a', β]
    cases a k <;> simp [filtrationStepFamily, ValuedFiltration.zero_filtration_step]
  simp only [e0]
  refine tendsto_zero_of_intervalIntegral_anti (fun i => matrixFiltrationRank_antitone _ _ _ _) (matrixFiltrationRank_antitone _ _ _ _)
    (matrixFiltrationRank_continuousAt _ _ _ _ fun k => ?_) fun s t hst => ?_
  · simp only [a', β]
    cases a k with
    | none =>
      refine ContinuousAt.congr (f := fun _ => val (⊤ : N.Sub Unit)) continuousAt_const ?_
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) - 1 < 0 by norm_num)] with c hc
      simp [ValuedFiltration.zero_filtration_step, hc.out.le]
    | some p => simpa using ValuedFiltration.continuousAt_val_step_of_no_atom (z p.1) (hAtomlessLaw p.1 p.2)
  · simp only [intervalIntegral_matrixFiltrationRank (hM _) hst, intervalIntegral_matrixFiltrationRank hN hst]
    exact ((h _ _ _ (hasStdBasisCols_fromCols_one v)).sub (h _ _ _ (hasStdBasisCols_fromCols_one v))).const_sub _

section Laws
variable {N : Type} [AlphabetFamily N] [DecidableEq N] {M : RankedSubspaceSystem.{u} ℚ} (hm : M.totalValuation = 1) (Q : IndexedPartitionFiltration N → Prop)
  (F : IndexedPartitionFiltration N → M.F)
include hm

/-- The integral degree functional is additive on block-diagonal joins of admissible inputs. -/
theorem integralDegree_joinVal_eq_add {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : FiltrationMatrixInput N ρ κ)
    (s' : FiltrationMatrixInput N ρ' κ') (h : s.IsAdmissibleInput Q) (h' : s'.IsAdmissibleInput Q) :
    integralDegreeFunctional F (s.joinVal s') = integralDegreeFunctional F s + integralDegreeFunctional F s' := by
  simp only [integralDegreeFunctional_eq_degree, FiltrationMatrixInput.joinVal, FiltrationMatrixInput.initialIndicatorProfile, matrixFiltrationDegree]
  rw [← integral_add (matrixFiltrationIntegrand_integrable hm h.2 _ _) (matrixFiltrationIntegrand_integrable hm h'.2 _ _)]
  congr 1; funext b
  simp only [matrixFiltrationIntegrand, rank_matrixSpan_fromBlocks_diag, Fintype.card_sum, Nat.cast_add, Sum.elim_inl, Sum.elim_inr]
  split_ifs <;> ring
/-- Monotonicity of the integral degree functional under unimodular left equivalence and right matrix factorization. -/
theorem integralDegree_mono_of_factor {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : FiltrationMatrixInput N ρ κ)
    (s' : FiltrationMatrixInput N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ) (q : Matrix κ κ' ℤ) (h : s.IsAdmissibleInput Q)
    (h' : s'.IsAdmissibleInput Q) (e : p * p' = 1) (e' : p' * p = 1) (statusFlagWeight : s'.v = p * s.v * q)
    (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) : integralDegreeFunctional F s' ≤ integralDegreeFunctional F s := by
  have hp : castIntMatrix ℚ p' * castIntMatrix ℚ p = 1 := (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans
    (by rw [e']; exact Matrix.map_one _ (map_zero _) (map_one _))
  rw [integralDegreeFunctional_eq_degree, integralDegreeFunctional_eq_degree]
  refine integral_mono (matrixFiltrationIntegrand_integrable hm h'.2 _ _) (matrixFiltrationIntegrand_integrable hm h.2 _ _) fun b => ?_
  simp only [matrixFiltrationIntegrand, Matrix.square_of_invertible p p' e e']
  refine sub_le_sub_right ?_ _
  rw [statusFlagWeight, Matrix.mul_assoc, ← matrixSpanSubspace_map_cast, rank_map_eq_of_left_inv hp]
  refine subspace_rank_mono (matrixSpanSubspace_mul_le _ _ fun i i' hi => ?_)
  obtain ⟨hx, hβ⟩ := hq i i' hi
  rw [hx]; exact (F _).anti (sub_le_sub_left hβ _)
/-- The integral degree functional increases when adding an off-diagonal upper block. -/
theorem integralDegree_upper_block_ge {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : FiltrationMatrixInput N ρ κ)
    (w : Matrix ρ κ' ℤ) (s' : FiltrationMatrixInput N ρ' κ') (h : s.IsAdmissibleInput Q) (h' : s'.IsAdmissibleInput Q) (h'' : (s.initialIndicatorProfile w s').IsAdmissibleInput Q) :
    integralDegreeFunctional F (s.joinVal s') ≤ integralDegreeFunctional F (s.initialIndicatorProfile w s') := by
  rw [integralDegree_joinVal_eq_add hm Q F s s' h h']
  simp only [integralDegreeFunctional_eq_degree, FiltrationMatrixInput.initialIndicatorProfile, matrixFiltrationDegree]
  rw [← integral_add (matrixFiltrationIntegrand_integrable hm h.2 _ _) (matrixFiltrationIntegrand_integrable hm h'.2 _ _)]
  refine integral_mono ((matrixFiltrationIntegrand_integrable hm h.2 _ _).add (matrixFiltrationIntegrand_integrable hm h'.2 _ _))
    (matrixFiltrationIntegrand_integrable hm h''.2 _ _) fun b => ?_
  have := rank_matrixSpan_fromBlocks_upper_ge s.v w s'.v fun i =>
    (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)
  simp only [matrixFiltrationIntegrand, Fintype.card_sum, Nat.cast_add, Sum.elim_inl, Sum.elim_inr] at this ⊢
  split_ifs <;> linarith
theorem integralDegree_shift_const [DecidableEq ρ] (s : FiltrationMatrixInput N ρ κ) (c : ℝ) (h : s.IsAdmissibleInput Q) :
    integralDegreeFunctional F (s.withShifts fun i => s.β i + c) = integralDegreeFunctional F s + Fintype.card ρ * c := by
  have statusFlagWeight : HasStdBasisCols s.v := h.2
  rw [integralDegreeFunctional_eq_degree, integralDegreeFunctional_eq_degree]
  simp only [FiltrationMatrixInput.withShifts]
  rw [matrixFiltrationDegree_eq_mean hm statusFlagWeight, matrixFiltrationDegree_eq_mean hm statusFlagWeight, matrixFiltrationObj_shift_const, ValuedFiltration.slope_moment_translate, RankedSubspaceSystem.subspace_lattice_rank_eq_card_mul, hm]
  ring
theorem integralDegree_scaleCol_zero_shift [DecidableEq κ] (s : FiltrationMatrixInput N ρ κ) (i : κ) (q : ℤ) (hq : q ≠ 0) :
    integralDegreeFunctional F (s.scaleColAndShift i q 0) = integralDegreeFunctional F s := by
  have e : ∀ U : κ → M.Sub Unit, matrixSpanSubspace (s.scaleColAndShift i q 0).v U = matrixSpanSubspace s.v U := fun U =>
    iSup_congr fun k => by by_cases hk : k = i <;> simp [FiltrationMatrixInput.scaleColAndShift, hk, boxDefect_scale_eq_of_ne_zero (M := M) (Int.cast_ne_zero.2 hq)]
  simp only [integralDegreeFunctional_eq_degree, matrixFiltrationDegree, matrixFiltrationIntegrand, e]
  simp [FiltrationMatrixInput.scaleColAndShift]
end Laws

end Shukta
end
end
end
