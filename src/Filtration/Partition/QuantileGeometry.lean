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
namespace Shukta.QuantileInnerProd
open HasSpliceSupportBounds IndexedPartitionFiltration
variable {N : Type} [AlphabetFamily N] [DecidableEq N] {I I' D : Finset N} {x x' : IndexedPartitionFiltration N} {Y Y' Z : ConstraintTerm N}

private def spliceConfig (I : Finset N) (a b : ConfigSpace N) : ConfigSpace N := fun n => if n ∈ I then b n else a n
private theorem coordPartition_spliceConfig (a b : ConfigSpace N) : coordPartition I (spliceConfig I a b) b := coordPartition_iff.2 fun n hn => by simp [spliceConfig, hn]
private theorem complCoord_spliceConfig (a b : ConfigSpace N) : complCoordPartition I a (spliceConfig I a b) := complCoordPartition_iff.2 fun n hn => by simp [spliceConfig, hn]
private theorem partition_rel_of_coordPartition (h : Y.IsFinitelySupportedSubspace I) {a b : ConfigSpace N} (e : coordPartition I a b) : Y a b := h e
private theorem partition_sup_trans_step {r s : ConstraintTerm N} {a c b : ConfigSpace N} (h₁ : r a c) (h₂ : s c b) : (r ⊔ s) a b :=
  Setoid.trans' _ (le_sup_left (b := s) h₁) (le_sup_right (a := r) h₂)

theorem complCoord_le_coord_of_disjoint (hd : Disjoint I D) : complCoordPartition I ≤ coordPartition D :=
  fun _ _ e => coordPartition_iff.2 fun n hn => complCoordPartition_iff.1 e n (Finset.disjoint_right.1 hd hn)

theorem coord_inf_complCoord_eq_bot : coordPartition I ⊓ complCoordPartition I = ⊥ :=
  le_bot_iff.1 fun _ _ e => funext fun n => by
    by_cases hn : n ∈ I
    exacts [coordPartition_iff.1 e.1 n hn, complCoordPartition_iff.1 e.2 n hn]

theorem inf_complCoord_sup_coord_eq (h : Y.IsFinitelySupportedSubspace I) : Y ⊓ complCoordPartition I ⊔ coordPartition I = Y :=
  le_antisymm (sup_le inf_le_left h) fun a b e =>
    partition_sup_trans_step ⟨Setoid.trans' Y e (Setoid.symm' Y (partition_rel_of_coordPartition h (coordPartition_spliceConfig a b))),
        complCoord_spliceConfig a b⟩ (coordPartition_spliceConfig a b)

theorem le_of_inf_disjoint_coord_le (hY : Y.IsFinitelySupportedSubspace I) (integerNodeProjectiveConv : Z.IsFinitelySupportedSubspace I) (hd : Disjoint I D) (h : Y ⊓ coordPartition D ≤ Z) : Y ≤ Z := fun a b e => by
  have hc : (Y ⊓ coordPartition D) a (spliceConfig I a b) :=
    ⟨Setoid.trans' Y e (Setoid.symm' Y (partition_rel_of_coordPartition hY (coordPartition_spliceConfig a b))), complCoord_le_coord_of_disjoint hd (complCoord_spliceConfig a b)⟩
  exact Setoid.trans' Z (h hc) (partition_rel_of_coordPartition integerNodeProjectiveConv (coordPartition_spliceConfig a b))

theorem truncateToFinset_supported (x : IndexedPartitionFiltration N) (I : Finset N) (t : ℝ) : (x.truncateToFinset I t).IsFinitelySupportedSubspace I := le_sup_right

theorem truncateToFinset_mono (h : x.IsSupportedFiltration I) : Monotone (x.truncateToFinset I) := fun _ _ hst => sup_le_sup_right (h.mono hst) _

theorem truncate_eq_self_of_pos (h : x.IsSupportedFiltration I) {t : ℝ} (ht : 0 < t) : x.truncateToFinset I t = x t := sup_eq_left.2 (h.pos t ht)

theorem truncate_lift_eq_sub (ϱ t : ℝ) : (x.lift ϱ I).truncateToFinset I t = x.truncateToFinset I (t - ϱ) := by
  simp only [IndexedPartitionFiltration.truncateToFinset, IndexedPartitionFiltration.lift]
  split_ifs
  · exact inf_complCoord_sup_coord_eq (truncateToFinset_supported x I _)
  · exact sup_eq_left.2 (truncateToFinset_supported x I _)

theorem truncate_stepFiltration (h : Y.IsFinitelySupportedSubspace I) (t : ℝ) : (F Y).truncateToFinset I t = if t ≤ 0 then coordPartition I else if t ≤ 1 then Y else ⊤ := by
  simp only [IndexedPartitionFiltration.truncateToFinset, IndexedPartitionFiltration.F]
  split_ifs
  · simp
  · exact sup_eq_left.2 h
  · simp

theorem truncate_zeroFiltration (t : ℝ) : (inducedConstruction : IndexedPartitionFiltration N).truncateToFinset I t = if t ≤ 0 then coordPartition I else ⊤ := by
  simp only [IndexedPartitionFiltration.truncateToFinset, IndexedPartitionFiltration.inducedConstruction, IndexedPartitionFiltration.F]
  split_ifs <;> first | linarith | simp

theorem truncate_stepFiltration_coord (t : ℝ) : (F (coordPartition I)).truncateToFinset I t = if t ≤ 1 then coordPartition I else ⊤ := by
  simp only [IndexedPartitionFiltration.truncateToFinset, IndexedPartitionFiltration.F]
  split_ifs <;> first | linarith | simp

theorem truncate_negUnitStep_top (t : ℝ) : (negUnitStepFiltration ⊤ I).truncateToFinset I t = if t ≤ -1 then coordPartition I else ⊤ := by
  simp only [IndexedPartitionFiltration.truncateToFinset, IndexedPartitionFiltration.negUnitStepFiltration]
  split_ifs
  · simp
  · exact inf_complCoord_sup_coord_eq le_top
  · simp

theorem truncate_move_eq {g : Equiv.Perm (ConfigSpace N)} (hg : Renaming g I) (t : ℝ) :
    (x.move g).truncateToFinset I t = (x.truncateToFinset I t).move g := by
  simp only [IndexedPartitionFiltration.truncateToFinset, IndexedPartitionFiltration.move]
  rw [ConstraintTerm.partition_move_sup, hg.renaming_fixes_coord_and_compl.1]

theorem truncate_add_disjoint (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I') (hd : Disjoint I I') (t : ℝ) :
    (x.add x').truncateToFinset (I ∪ I') t = x.truncateToFinset I t ⊓ x'.truncateToFinset I' t := by
  simp only [IndexedPartitionFiltration.truncateToFinset, IndexedPartitionFiltration.add]
  split_ifs with ht
  · apply le_antisymm
    · have hx : x t ≤ complCoordPartition I := (h.neg t ht).le.trans inf_le_right
      have hx' : x' t ≤ complCoordPartition I' := (h'.neg t ht).le.trans inf_le_right
      refine sup_le (sup_le (le_inf le_sup_left ?_) (le_inf ?_ le_sup_left)) (le_inf ?_ ?_)
      · exact hx.trans ((complCoord_le_coord_of_disjoint hd).trans le_sup_right)
      · exact hx'.trans ((complCoord_le_coord_of_disjoint hd.symm).trans le_sup_right)
      · exact (coordPartition_anti Finset.subset_union_left).trans le_sup_right
      · exact (coordPartition_anti Finset.subset_union_right).trans le_sup_right
    · intro a b e
      have hac : x t a (spliceConfig I a b) := by
        rw [h.neg t ht]
        exact ⟨Setoid.trans' _ e.1 (Setoid.symm' _ (partition_rel_of_coordPartition (truncateToFinset_supported x I t) (coordPartition_spliceConfig a b))),
            complCoord_spliceConfig a b⟩
      have hcd : x' t (spliceConfig I a b) (spliceConfig I' (spliceConfig I a b) b) := by
        rw [h'.neg t ht]
        refine ⟨?_, complCoord_spliceConfig _ b⟩
        have hca := Setoid.symm' _ (partition_rel_of_coordPartition (truncateToFinset_supported x' I' t) (complCoord_le_coord_of_disjoint hd (complCoord_spliceConfig a b)))
        exact Setoid.trans' _ hca (Setoid.trans' _ e.2
          (Setoid.symm' _ (partition_rel_of_coordPartition (truncateToFinset_supported x' I' t) (coordPartition_spliceConfig _ b))))
      refine partition_sup_trans_step (partition_sup_trans_step hac hcd) (coordPartition_iff.2 fun n hn => ?_)
      by_cases h1 : n ∈ I'
      · simp [spliceConfig, h1]
      · simp [spliceConfig, h1, (Finset.mem_union.1 hn).resolve_right h1]
  · have ht' : 0 < t := not_le.1 ht
    rw [sup_eq_left.2 (h.pos t ht'), sup_eq_left.2 (h'.pos t ht')]
    exact sup_eq_left.2 (le_inf ((coordPartition_anti Finset.subset_union_left).trans (h.pos t ht'))
      ((coordPartition_anti Finset.subset_union_right).trans (h'.pos t ht')))

theorem truncate_union_disjoint_eq_inf (h : x.IsSupportedFiltration I) (hd : Disjoint I D) (t : ℝ) :
    x.truncateToFinset (I ∪ D) t = x.truncateToFinset I t ⊓ (inducedConstruction : IndexedPartitionFiltration N).truncateToFinset D t := by
  have := truncate_add_disjoint h (Shukta.IndexedPartitionFiltration.isSupported_zeroFiltration (I := D)) hd t
  rwa [Shukta.IndexedPartitionFiltration.add_zeroFiltration_right] at this

theorem partition_comparable_ite_coord (hY : Y.IsFinitelySupportedSubspace I) (p : Prop) [Decidable p] :
    Y ≤ (if p then coordPartition I else ⊤) ∨ (if p then coordPartition I else ⊤) ≤ Y := by
  split_ifs
  exacts [Or.inr hY, Or.inl le_top]

end Shukta.QuantileInnerProd
end
end
end

section
@[expose] public section

open Set
noncomputable section
namespace Shukta.QuantileInnerProd
open IndexedPartitionFiltration
set_option linter.unusedSectionVars false
variable {N : Type} [AlphabetFamily N] [DecidableEq N] {I I' D : Finset N} {x x' y y' : IndexedPartitionFiltration N} {Y Y' : ConstraintTerm N}

/-- Antitone real function recording the entropy of a filtration truncated to a finite index set. -/
def filtrationEntropyProfile (I : Finset N) (x : IndexedPartitionFiltration N) (t : ℝ) : ℝ := partitionEntropy I (x.truncateToFinset I t)

theorem quantile_eq_profileQuantile (x : IndexedPartitionFiltration N) (I : Finset N) : x.exists_level_extension_gadget I = profileQuantile (filtrationEntropyProfile I x) := rfl

/-- Builds an entropy-profile witness for a supported partition filtration. -/
theorem supportedEntropyProfile (h : x.IsSupportedFiltration I) : IsEntropyProfile (partitionEntropy I (coordPartition I)) (filtrationEntropyProfile I x) where
  anti _ _ hst := partitionEntropy_anti I (truncateToFinset_mono h hst)
  left t := by
    obtain ⟨ε, hε, hs⟩ := h.left t
    exact ⟨ε, hε, fun s hs' => by simp only [filtrationEntropyProfile, IndexedPartitionFiltration.truncateToFinset, hs s hs']⟩
  low :=
    let ⟨a, ha⟩ := h.low
    ⟨a, fun t ht => by simp [filtrationEntropyProfile, IndexedPartitionFiltration.truncateToFinset, le_bot_iff.1 ((h.mono ht).trans ha.le)]⟩
  high :=
    let ⟨b, hb⟩ := h.high
    ⟨b, fun t ht => by simp [filtrationEntropyProfile, IndexedPartitionFiltration.truncateToFinset, top_le_iff.1 (hb.ge.trans (h.mono ht)), partitionEntropy_top_eq_zero]⟩

theorem intervalIntegral_congr_entropy_Ioc {u v : ℝ → ℝ} (h : ∀ r ∈ Ioc 0 (partitionEntropy I (coordPartition I)), u r = v r) :
    ∫ r in (0 : ℝ)..partitionEntropy I (coordPartition I), u r = ∫ r in (0 : ℝ)..partitionEntropy I (coordPartition I), v r := by
  simp only [intervalIntegral.integral_of_le (partitionEntropy_nonneg I (coordPartition I))]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun r hr => h r hr

section IsFiniteStepPresentation
variable {r : ℝ}

theorem quantile_scale_eq_mul (x : IndexedPartitionFiltration N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) : (x.scaleFiltration ξ).exists_level_extension_gadget I r = ξ * x.exists_level_extension_gadget I r :=
  by
  open Pointwise in
  have e : {t | r ≤ partitionEntropy I ((x.scaleFiltration ξ).truncateToFinset I t)} = ξ • {t | r ≤ partitionEntropy I (x.truncateToFinset I t)} := by
    ext t
    simp [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne', IndexedPartitionFiltration.truncateToFinset, IndexedPartitionFiltration.scaleFiltration, div_eq_inv_mul]
  show sSup {t | r ≤ partitionEntropy I ((x.scaleFiltration ξ).truncateToFinset I t)} = ξ * sSup {t | r ≤ partitionEntropy I (x.truncateToFinset I t)}
  open Pointwise in rw [e, Real.sSup_smul_of_nonneg hξ.le, smul_eq_mul]

theorem quantile_lift_eq_add (h : x.IsSupportedFiltration I) (ϱ : ℝ) (hr : r ∈ Ioc 0 (partitionEntropy I (coordPartition I))) :
    (x.lift ϱ I).exists_level_extension_gadget I r = ϱ + x.exists_level_extension_gadget I r := by
  rw [quantile_eq_profileQuantile, quantile_eq_profileQuantile]
  refine profileQuantile_eq_of_iff_le fun t => ?_
  show r ≤ partitionEntropy I ((x.lift ϱ I).truncateToFinset I t) ↔ _
  rw [truncate_lift_eq_sub]
  exact ((supportedEntropyProfile h).le_profileQuantile_iff hr (t - ϱ)).symm.trans sub_le_iff_le_add'

theorem quantile_of_single_step_truncate {a : ℝ} (h : ∀ t, x.truncateToFinset I t = if t ≤ a then coordPartition I else ⊤)
    (hr : r ∈ Ioc 0 (partitionEntropy I (coordPartition I))) : x.exists_level_extension_gadget I r = a := by
  rw [quantile_eq_profileQuantile]
  refine profileQuantile_eq_of_iff_le fun t => ?_
  simp only [filtrationEntropyProfile, h]
  split_ifs with ht <;> simp [ht, partitionEntropy_top_eq_zero, hr.1, hr.2]

theorem quantile_stepFiltration (h : Y.IsFinitelySupportedSubspace I) (hr : r ∈ Ioc 0 (partitionEntropy I (coordPartition I))) :
    (F Y).exists_level_extension_gadget I r = if r ≤ partitionEntropy I Y then 1 else 0 := by
  rw [quantile_eq_profileQuantile]
  refine profileQuantile_eq_of_iff_le fun t => ?_
  simp only [filtrationEntropyProfile, truncate_stepFiltration h]
  split_ifs <;> (try rw [partitionEntropy_top_eq_zero]) <;> constructor <;> intro <;> linarith [hr.1, hr.2]

theorem quantile_move_eq {g : Equiv.Perm (ConfigSpace N)} (hg : Renaming g I) : (x.move g).exists_level_extension_gadget I = x.exists_level_extension_gadget I := by
  funext r
  simp only [IndexedPartitionFiltration.exists_level_extension_gadget, truncate_move_eq hg, (hg.partitionEntropy_move_eq (truncateToFinset_supported x I _)).2]

end IsFiniteStepPresentation

theorem filtrationInnerProd_zero_right (x : IndexedPartitionFiltration N) : filtrationInnerProd I x inducedConstruction = 0 := by
  have hz : ∀ r ∈ Ioc 0 (partitionEntropy I (coordPartition I)), x.exists_level_extension_gadget I r * (inducedConstruction : IndexedPartitionFiltration N).exists_level_extension_gadget I r = 0 :=
    fun r hr => by rw [quantile_of_single_step_truncate (a := 0) truncate_zeroFiltration hr, mul_zero]
  show ∫ r in (0 : ℝ)..partitionEntropy I (coordPartition I), x.exists_level_extension_gadget I r * (inducedConstruction : IndexedPartitionFiltration N).exists_level_extension_gadget I r = 0
  rw [intervalIntegral_congr_entropy_Ioc hz]
  simp

theorem filtrationInnerProd_stepFiltrations (h : Y.IsFinitelySupportedSubspace I) (le : Y ≤ Y') : filtrationInnerProd I (F Y) (F Y') = partitionEntropy I Y' := by
  have h' : Y'.IsFinitelySupportedSubspace I := le_trans h le
  have hc : partitionEntropy I Y' ≤ partitionEntropy I Y := partitionEntropy_anti I le
  have key : ∀ r ∈ Ioc 0 (partitionEntropy I (coordPartition I)),
      (F Y).exists_level_extension_gadget I r * (F Y').exists_level_extension_gadget I r = (Iic (partitionEntropy I Y')).indicator 1 r := fun r hr => by
    rw [quantile_stepFiltration h hr, quantile_stepFiltration h' hr, indicator_apply]
    split_ifs <;> simp_all <;> linarith
  show ∫ r in (0 : ℝ)..partitionEntropy I (coordPartition I), (F Y).exists_level_extension_gadget I r * (F Y').exists_level_extension_gadget I r = _
  rw [intervalIntegral_congr_entropy_Ioc key, intervalIntegral.integral_of_le (partitionEntropy_nonneg _ _),
    MeasureTheory.integral_indicator_one measurableSet_Iic,
    MeasureTheory.measureReal_restrict_apply measurableSet_Iic, Iic_inter_Ioc_of_le (hc.trans (partitionEntropy_anti I h)),
    Real.volume_real_Ioc_of_le (partitionEntropy_nonneg _ _), sub_zero]

theorem entropyProfile_add_disjoint (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I') (hd : Disjoint I I') (t : ℝ) :
    filtrationEntropyProfile (I ∪ I') (x.add x') t = filtrationEntropyProfile I x t + filtrationEntropyProfile I' x' t := by
  simp only [filtrationEntropyProfile, truncate_add_disjoint h h' hd, partitionEntropy_inf_disjoint_eq_add hd (truncateToFinset_supported _ _ _) (truncateToFinset_supported _ _ _)]

/-- Squared L2 norm of a disjoint sum of supported filtrations equals the sum of their squared norms. -/
theorem filtrationInnerProd_add_self_disjoint (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I') (hd : Disjoint I I') :
    filtrationInnerProd (I ∪ I') (x.add x') (x.add x') = filtrationInnerProd I x x + filtrationInnerProd I' x' x' :=
  (supportedEntropyProfile h).normSq_eq_add_of_profile_add (supportedEntropyProfile h') (supportedEntropyProfile (h.add h' hd)) (entropyProfile_add_disjoint h h' hd)

theorem truncate_le_of_chainCompatible_union (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I) (hd : Disjoint I D) (hc : IsChainCompatible (I ∪ D) x x')
    (hD : partitionEntropy D (coordPartition D) ≠ 0) {s t : ℝ} (hs : s ≤ 0) (ht : ¬t ≤ 0) : x.truncateToFinset I s ≤ x'.truncateToFinset I t := by
  have hxs : x.truncateToFinset (I ∪ D) s = x.truncateToFinset I s ⊓ coordPartition D := by simp [truncate_union_disjoint_eq_inf h hd, truncate_zeroFiltration, hs]
  have hxt : x'.truncateToFinset (I ∪ D) t = x'.truncateToFinset I t := by simp [truncate_union_disjoint_eq_inf h' hd, truncate_zeroFiltration, ht]
  rcases hc.2.2 s t with hle | hle <;> rw [hxs, hxt] at hle
  · exact le_of_inf_disjoint_coord_le (truncateToFinset_supported _ _ _) (truncateToFinset_supported _ _ _) hd hle
  ·
    have hIE : coordPartition I ≤ coordPartition D := le_trans (le_trans (truncateToFinset_supported x' I t) hle) inf_le_right
    have e := partitionEntropy_inf_disjoint_eq_add hd (Y := coordPartition I) (Y' := coordPartition D) le_rfl le_rfl
    rw [inf_eq_left.2 hIE, partitionEntropy_eq_of_subset Finset.subset_union_left (Y := coordPartition I) le_rfl] at e
    exact absurd (by linarith) hD

theorem isChainCompatible_symm (h : IsChainCompatible I x x') : IsChainCompatible I x' x := by
  exact ⟨h.2.1, h.1, fun s t => (h.2.2 t s).symm⟩

theorem filtrationInnerProd_union_disjoint (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I) (hd : Disjoint I D) (hc : IsChainCompatible (I ∪ D) x x') :
    filtrationInnerProd (I ∪ D) x x' = filtrationInnerProd I x x' := by
  have hEntropyNonnegD : 0 ≤ partitionEntropy D (coordPartition D) := partitionEntropy_nonneg _ _
  have hf : ∀ s, filtrationEntropyProfile D inducedConstruction s = if s ≤ 0 then partitionEntropy D (coordPartition D) else 0 := fun s => by
    split_ifs with hs <;> simp [filtrationEntropyProfile, truncate_zeroFiltration, hs, partitionEntropy_top_eq_zero]
  have hg : ∀ y : IndexedPartitionFiltration N, y.IsSupportedFiltration I → ∀ s, filtrationEntropyProfile (I ∪ D) y s = filtrationEntropyProfile I y s + filtrationEntropyProfile D inducedConstruction s :=
    fun y hy s => by
    simp only [filtrationEntropyProfile, truncate_union_disjoint_eq_inf hy hd, partitionEntropy_inf_disjoint_eq_add hd (truncateToFinset_supported _ _ _) (truncateToFinset_supported _ _ _)]
  have hZeroInnerProd := filtrationInnerProd_zero_right (I := D) (inducedConstruction : IndexedPartitionFiltration N)
  simp only [IndexedPartitionFiltration.filtrationInnerProd, quantile_eq_profileQuantile] at hZeroInnerProd ⊢
  have hz := supportedEntropyProfile (x := inducedConstruction) (I := D) isSupported_zeroFiltration
  rw [IsEntropyProfile.innerProd_eq_add_of_min_eq_add (supportedEntropyProfile h) (supportedEntropyProfile h') hz hz (supportedEntropyProfile (h.isSupported_subset_mono Finset.subset_union_left))
    (supportedEntropyProfile (h'.isSupported_subset_mono Finset.subset_union_left)) ?_, hZeroInnerProd, add_zero]
  intro s t
  rw [hg x h, hg x' h', hf, hf]
  rcases eq_or_ne (partitionEntropy D (coordPartition D)) 0 with hF | hF
  · simp [hF]
  by_cases hs : s ≤ 0 <;> by_cases ht : t ≤ 0 <;> simp only [hs, ht, ↓reduceIte, filtrationEntropyProfile, min_def] <;>
    split_ifs <;> first
    | linarith
    | linarith [partitionEntropy_anti I (truncate_le_of_chainCompatible_union h h' hd hc hF hs ht)]
    | linarith [partitionEntropy_anti I (truncate_le_of_chainCompatible_union h' h hd (isChainCompatible_symm hc) hF ht hs)]

/-- The quantile inner product of chain-compatible filtrations is invariant under enlarging the support finset. -/
theorem filtrationInnerProd_eq_of_subset (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I) (le : I ⊆ I') (hc : IsChainCompatible I' x x') :
    filtrationInnerProd I' x x' = filtrationInnerProd I x x' := by
  rw [← Finset.union_sdiff_of_subset le] at hc ⊢
  exact filtrationInnerProd_union_disjoint h h' Finset.disjoint_sdiff hc

theorem isChainCompatible_refl (h : x.IsSupportedFiltration I) : IsChainCompatible I x x := by
  exact ⟨h, h, fun s t => (le_total s t).imp (truncateToFinset_mono h ·) (truncateToFinset_mono h ·)⟩

/-- A supported filtration with zero quantile L2 norm is the zero filtration. -/
theorem eq_zeroFiltration_of_normSq_zero (h : x.IsSupportedFiltration I) (h₀ : filtrationInnerProd I x x = 0) : x = inducedConstruction := by
  obtain ⟨hp, hn⟩ := (supportedEntropyProfile h).entropyProfile_eq_step_of_norm_zero h₀
  funext t
  by_cases ht : t ≤ 0
  · have e : coordPartition I = x.truncateToFinset I t := eq_of_le_of_partitionEntropy_le le_rfl (truncateToFinset_supported x I t) (hn t ht).ge
    rw [h.neg t ht, ← e, coord_inf_complCoord_eq_bot]
    simp [IndexedPartitionFiltration.inducedConstruction, IndexedPartitionFiltration.F, ht]
  · have ht' : 0 < t := not_le.1 ht
    rw [← truncate_eq_self_of_pos h ht', eq_of_le_of_partitionEntropy_le (truncateToFinset_supported x I t) le_top (by rw [partitionEntropy_top_eq_zero]; exact (hp t ht').le)]
    simp [IndexedPartitionFiltration.inducedConstruction, IndexedPartitionFiltration.F, ht]

end Shukta.QuantileInnerProd
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false
variable {N : Type} [AlphabetFamily N] [DecidableEq N]

namespace IndexedPartitionFiltration
open QuantileInnerProd
variable {I I' : Finset N} {x x' y : IndexedPartitionFiltration N}

private lemma quantile_step_coord_eq_one {r : ℝ} (hr : r ∈ Set.Ioc 0 (partitionEntropy I (coordPartition I))) : (F (coordPartition I)).exists_level_extension_gadget I r = 1 := by
  rw [quantile_stepFiltration le_rfl hr]; simp [hr.2]

private lemma quantile_zeroFiltration_eq_zero {r : ℝ} (hr : r ∈ Set.Ioc 0 (partitionEntropy I (coordPartition I))) : (inducedConstruction : IndexedPartitionFiltration N).exists_level_extension_gadget I r = 0 := by
  rw [inducedConstruction, quantile_stepFiltration le_top hr, partitionEntropy_top_eq_zero]; simp [not_le.2 hr.1]

private lemma quantile_negUnitStep_top_eq_neg_one {r : ℝ} (hr : r ∈ Set.Ioc 0 (partitionEntropy I (coordPartition I))) : (negUnitStepFiltration ⊤ I).exists_level_extension_gadget I r = -1 := by
  have e := quantile_lift_eq_add (isSupported_negUnitStep (I := I) le_top) 1 hr
  rw [negUnitStep_top_lift_one, quantile_zeroFiltration_eq_zero hr] at e
  linarith

private lemma filtrationInnerProd_self_nonneg (I : Finset N) (x : IndexedPartitionFiltration N) : 0 ≤ filtrationInnerProd I x x :=
  intervalIntegral.integral_nonneg (partitionEntropy_nonneg _ _) fun _ _ => mul_self_nonneg _

theorem IsChainCompatible.symm (h : IsChainCompatible I x x') : IsChainCompatible I x' x := isChainCompatible_symm h

theorem IsSupportedFiltration.isChainCompatible_scale_pair (h : x.IsSupportedFiltration I) {ξ scaleFactorAlt : ℝ} (hξ : 0 < ξ) (hRatePos : 0 < scaleFactorAlt) :
    IsChainCompatible I (x.scaleFiltration ξ) (x.scaleFiltration scaleFactorAlt) :=
  ⟨h.scaleFiltration hξ, h.scaleFiltration hRatePos, fun s t =>
    (le_total (s / ξ) (t / scaleFactorAlt)).imp (fun e => truncateToFinset_mono h e) fun e => truncateToFinset_mono h e⟩

theorem IsSupportedFiltration.isChainCompatible_zeroFiltration (h : x.IsSupportedFiltration I) : IsChainCompatible I x inducedConstruction :=
  ⟨h, isSupported_zeroFiltration, fun s t => by rw [truncate_zeroFiltration]; exact partition_comparable_ite_coord (truncateToFinset_supported x I s) _⟩

theorem IsChainCompatible.lift' (h : IsChainCompatible I x x') {ϱ shiftLevelAlt : ℝ} (hShiftNonneg : 0 ≤ ϱ) (hShiftNonnegAlt : 0 ≤ shiftLevelAlt) :
    IsChainCompatible I (x.lift ϱ I) (x'.lift shiftLevelAlt I) :=
  ⟨h.1.lift hShiftNonneg, h.2.1.lift hShiftNonnegAlt, fun s t => by rw [truncate_lift_eq_sub, truncate_lift_eq_sub]; exact h.2.2 _ _⟩

theorem IsSupportedFiltration.chainCompatible_lift_and_steps (h : x.IsSupportedFiltration I) {ϱ shiftLevelAlt : ℝ} (hShiftNonneg : 0 ≤ ϱ) (hShiftNonnegAlt : 0 ≤ shiftLevelAlt) :
    IsChainCompatible I (x.lift ϱ I) (x.lift shiftLevelAlt I) ∧ IsChainCompatible I (x.lift ϱ I) (F (coordPartition I)) ∧
      IsChainCompatible I x (negUnitStepFiltration ⊤ I) :=
  ⟨isChainCompatible_refl h |>.lift' hShiftNonneg hShiftNonnegAlt,
    ⟨h.lift hShiftNonneg, isSupported_stepFiltration le_rfl, fun s t => by rw [truncate_stepFiltration_coord]; exact partition_comparable_ite_coord (truncateToFinset_supported _ I s) _⟩,
    ⟨h, isSupported_negUnitStep le_top, fun s t => by rw [truncate_negUnitStep_top]; exact partition_comparable_ite_coord (truncateToFinset_supported x I s) _⟩⟩

theorem IsChainCompatible.lift (h : IsChainCompatible I x x') {ϱ : ℝ} (hShiftNonneg : 0 ≤ ϱ) :
    IsChainCompatible I (x.lift ϱ I) (x'.lift ϱ I) ∧ filtrationL2Dist I (x.lift ϱ I) (x'.lift ϱ I) = filtrationL2Dist I x x' := by
  refine ⟨h.lift' hShiftNonneg hShiftNonneg, ?_⟩
  unfold filtrationL2Dist
  rw [intervalIntegral_congr_entropy_Ioc fun r hr => by rw [quantile_lift_eq_add h.1 ϱ hr, quantile_lift_eq_add h.2.1 ϱ hr, add_sub_add_left_eq_sub]]

theorem filtrationInnerProd_scale_bilin (x x' : IndexedPartitionFiltration N) {ξ scaleFactorAlt : ℝ} (hξ : 0 < ξ) (hRatePos : 0 < scaleFactorAlt) :
    filtrationInnerProd I (x.scaleFiltration ξ) (x'.scaleFiltration scaleFactorAlt) = ξ * scaleFactorAlt * filtrationInnerProd I x x' := by
  simp only [filtrationInnerProd, quantile_scale_eq_mul _ hξ, quantile_scale_eq_mul _ hRatePos, ← intervalIntegral.integral_const_mul]
  congr 1; ext r; ring


theorem chainCompatible_and_innerProd_step {Y Y' : ConstraintTerm N} (h : Y.IsFinitelySupportedSubspace I) (le : Y ≤ Y') :
    IsChainCompatible I (F Y) (F Y') ∧ filtrationInnerProd I (F Y) (F Y') = partitionEntropy I Y' := by
  have h' : Y'.IsFinitelySupportedSubspace I := le_trans h le
  refine ⟨⟨isSupported_stepFiltration h, isSupported_stepFiltration h', fun s t => ?_⟩, filtrationInnerProd_stepFiltrations h le⟩
  rw [truncate_stepFiltration h, truncate_stepFiltration h']
  split_ifs <;> first
    | exact Or.inl le_rfl | exact Or.inl le | exact Or.inl h | exact Or.inl h' | exact Or.inl le_top
    | exact Or.inr h | exact Or.inr h' | exact Or.inr le_top

/-- The quantile inner product of chain-compatible filtrations is independent of the choice of common support finset. -/
theorem filtrationInnerProd_indep_support (h : IsChainCompatible I x x') (h' : IsChainCompatible I' x x') : filtrationInnerProd I x x' = filtrationInnerProd I' x x' := by
  have hx := h.1.geodesic_convex_inter h'.1
  have hx' := h.2.1.geodesic_convex_inter h'.2.1
  rw [filtrationInnerProd_eq_of_subset hx hx' Finset.inter_subset_left h, filtrationInnerProd_eq_of_subset hx hx' Finset.inter_subset_right h']

theorem filtrationInnerProd_symm (I : Finset N) (x x' : IndexedPartitionFiltration N) : filtrationInnerProd I x x' = filtrationInnerProd I x' x := by
  simp only [filtrationInnerProd]; congr 1; ext r; ring

private lemma innerProd_eq_profileQuantile_integral (I : Finset N) (x x' : IndexedPartitionFiltration N) :
    filtrationInnerProd I x x' = ∫ r in (0 : ℝ)..partitionEntropy I (coordPartition I), profileQuantile (filtrationEntropyProfile I x) r * profileQuantile (filtrationEntropyProfile I x') r := by
  simp only [filtrationInnerProd, quantile_eq_profileQuantile]

theorem l2Dist_sq_eq_innerProd_expand (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I) :
    filtrationL2Dist I x x' ^ 2 = filtrationInnerProd I x x + filtrationInnerProd I x' x' - 2 * filtrationInnerProd I x x' := by
  rw [filtrationL2Dist, Real.sq_sqrt (intervalIntegral.integral_nonneg (partitionEntropy_nonneg _ _) fun _ _ => sq_nonneg _)]
  simp only [innerProd_eq_profileQuantile_integral, quantile_eq_profileQuantile]
  have := (supportedEntropyProfile h).quantile_linear_comb_normSq (supportedEntropyProfile h') 1
  simp only [one_mul, one_pow, mul_one] at this
  rw [this]

theorem filtrationInnerProd_cauchy_schwarz (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I) :
    filtrationInnerProd I x x' ^ 2 ≤ filtrationInnerProd I x x * filtrationInnerProd I x' x' := by
  simp only [innerProd_eq_profileQuantile_integral]; exact (supportedEntropyProfile h).profileQuantile_cauchy_schwarz (supportedEntropyProfile h')

set_option linter.unusedVariables false in
theorem filtrationInnerProd_lift_left (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I) {ϱ : ℝ} (hShiftNonneg : 0 ≤ ϱ) :
    filtrationInnerProd I (x.lift ϱ I) x' = ϱ * filtrationInnerProd I (F (coordPartition I)) x' + filtrationInnerProd I x x' := by
  have e : filtrationInnerProd I (x.lift ϱ I) x' = ∫ r in (0 : ℝ)..partitionEntropy I (coordPartition I),
      (ϱ * ((F (coordPartition I)).exists_level_extension_gadget I r * x'.exists_level_extension_gadget I r) + x.exists_level_extension_gadget I r * x'.exists_level_extension_gadget I r) := by
    unfold filtrationInnerProd
    exact intervalIntegral_congr_entropy_Ioc fun r hr => by rw [quantile_lift_eq_add h ϱ hr, quantile_step_coord_eq_one hr]; ring
  have i₁ := (supportedEntropyProfile (isSupported_stepFiltration (I := I) le_rfl)).profileQuantile_mul_intervalIntegrable (supportedEntropyProfile h')
  have i₂ := (supportedEntropyProfile h).profileQuantile_mul_intervalIntegrable (supportedEntropyProfile h')
  simp only [← quantile_eq_profileQuantile] at i₁ i₂
  rw [e, intervalIntegral.integral_add (i₁.const_mul ϱ) i₂, intervalIntegral.integral_const_mul]
  rfl

set_option linter.unusedVariables false in
theorem innerProd_negUnitStep_top (h : x.IsSupportedFiltration I) : filtrationInnerProd I (negUnitStepFiltration ⊤ I) x = -filtrationInnerProd I (F (coordPartition I)) x := by
  unfold filtrationInnerProd
  rw [← intervalIntegral.integral_neg]
  exact intervalIntegral_congr_entropy_Ioc fun r hr => by rw [quantile_negUnitStep_top_eq_neg_one hr, quantile_step_coord_eq_one hr]; ring

open Classical in
def norm (x : IndexedPartitionFiltration N) : ℝ := if h : x.HasFiniteFiltrationSupport then √(filtrationInnerProd h.choose x x) else 0

theorem filtration_norm_nonneg (x : IndexedPartitionFiltration N) : 0 ≤ x.norm := by
  unfold norm
  split_ifs
  exacts [Real.sqrt_nonneg _, le_rfl]

theorem IsSupportedFiltration.norm_sq_eq_innerProd (h : x.IsSupportedFiltration I) : x.norm ^ 2 = filtrationInnerProd I x x := by
  have hp : x.HasFiniteFiltrationSupport := ⟨I, h⟩
  simp only [norm, hp, ↓reduceDIte]
  rw [Real.sq_sqrt (filtrationInnerProd_self_nonneg _ _)]
  exact filtrationInnerProd_indep_support (isChainCompatible_refl hp.choose_spec) (isChainCompatible_refl h)

private lemma norm_eq_of_sq_eq {b : ℝ} (hb : 0 ≤ b) (e : x.norm ^ 2 = b ^ 2) : x.norm = b := by
  rw [← Real.sqrt_sq (filtration_norm_nonneg x), e, Real.sqrt_sq hb]

theorem norm_zeroFiltration_eq_zero : (inducedConstruction : IndexedPartitionFiltration N).norm = 0 :=
  norm_eq_of_sq_eq le_rfl <| by rw [(isSupported_zeroFiltration (I := (∅ : Finset N))).norm_sq_eq_innerProd, filtrationInnerProd_zero_right]; ring

theorem HasFiniteFiltrationSupport.norm_eq_zero_iff_eq_zeroFiltration (h : x.HasFiniteFiltrationSupport) : x.norm = 0 ↔ x = inducedConstruction := by
  obtain ⟨I, hI⟩ := h
  refine ⟨fun h0 => eq_zeroFiltration_of_normSq_zero hI ?_, fun e => e ▸ norm_zeroFiltration_eq_zero⟩
  rw [← hI.norm_sq_eq_innerProd, h0]; ring

theorem HasFiniteFiltrationSupport.norm_scale_eq_mul (h : x.HasFiniteFiltrationSupport) {ξ : ℝ} (hξ : 0 < ξ) : (x.scaleFiltration ξ).norm = ξ * x.norm := by
  obtain ⟨I, hI⟩ := h
  refine norm_eq_of_sq_eq (mul_nonneg hξ.le (filtration_norm_nonneg _)) ?_
  rw [(hI.scaleFiltration hξ).norm_sq_eq_innerProd, filtrationInnerProd_scale_bilin _ _ hξ hξ, mul_pow, hI.norm_sq_eq_innerProd]; ring

theorem HasFiniteFiltrationSupport.norm_move_eq (h : x.HasFiniteFiltrationSupport) {g : Equiv.Perm (ConfigSpace N)} (hg : IsFiniteRenaming g) : (x.move g).norm = x.norm := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, shift_scale_tendsto_atTop⟩ := hg
  have hK := shift_scale_tendsto_atTop.mono (Finset.subset_union_right (s₁ := I))
  have hx := hI.isSupported_subset_mono (Finset.subset_union_left (s₂ := J))
  refine norm_eq_of_sq_eq (filtration_norm_nonneg _) ?_
  rw [(hx.move hK.renaming_fixes_coord_and_compl.1 hK.renaming_fixes_coord_and_compl.2).norm_sq_eq_innerProd, hx.norm_sq_eq_innerProd]
  simp only [filtrationInnerProd, quantile_move_eq hK]

/-- Pythagorean identity for the norm of a disjoint sum of supported partition filtrations. -/
theorem norm_sq_add_disjoint (h : x.IsSupportedFiltration I) (h' : x'.IsSupportedFiltration I') (hd : Disjoint I I') :
    (x.add x').norm ^ 2 = x.norm ^ 2 + x'.norm ^ 2 := by
  rw [(h.add h' hd).norm_sq_eq_innerProd, filtrationInnerProd_add_self_disjoint h h' hd, h.norm_sq_eq_innerProd, h'.norm_sq_eq_innerProd]

theorem IsSupportedFiltration.l2Dist_scale_pair_eq_abs_sub_mul (h : x.IsSupportedFiltration I) {ξ scaleFactorAlt : ℝ} (hξ : 0 < ξ) (hRatePos : 0 < scaleFactorAlt) :
    filtrationL2Dist I (x.scaleFiltration ξ) (x.scaleFiltration scaleFactorAlt) = |ξ - scaleFactorAlt| * x.norm := by
  have e : filtrationL2Dist I (x.scaleFiltration ξ) (x.scaleFiltration scaleFactorAlt) = √((ξ - scaleFactorAlt) ^ 2 * filtrationInnerProd I x x) := by
    simp only [filtrationL2Dist, filtrationInnerProd, quantile_scale_eq_mul _ hξ, quantile_scale_eq_mul _ hRatePos, ← intervalIntegral.integral_const_mul]
    congr 2; ext r; ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, ← h.norm_sq_eq_innerProd, Real.sqrt_sq (filtration_norm_nonneg _)]

theorem IsSupportedFiltration.l2Dist_zeroFiltration_eq_norm (h : x.IsSupportedFiltration I) : filtrationL2Dist I x inducedConstruction = x.norm := by
  rw [← Real.sqrt_sq (filtration_norm_nonneg x), h.norm_sq_eq_innerProd, filtrationL2Dist, filtrationInnerProd]
  congr 1
  exact intervalIntegral_congr_entropy_Ioc fun r hr => by rw [quantile_zeroFiltration_eq_zero hr]; ring

/-- Squared norm of a pairwise disjoint finite sum of filtrations equals the sum of their squared norms. -/
theorem norm_sq_joinVal_disjoint {J : Type} (s : Finset J) (x : J → IndexedPartitionFiltration N) (A : J → Finset N)
    (h : ∀ j ∈ s, (x j).IsSupportedFiltration (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (joinVal s x).norm ^ 2 = ∑ j ∈ s, (x j).norm ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [joinVal_empty_eq_zero, norm_zeroFiltration_eq_zero]; simp
  | insert j s hj ih =>
    have hs : ∀ i ∈ s, (x i).IsSupportedFiltration (A i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hds : (s : Set J).PairwiseDisjoint A := hd.subset (by simp)
    have hdj : Disjoint (A j) (s.biUnion A) := (Finset.disjoint_biUnion_right _ _ _).2 fun i hi =>
      hd (by simp) (by simp [hi]) fun e => hj (e ▸ hi)
    rw [joinVal_insert_eq_add, norm_sq_add_disjoint (h j (Finset.mem_insert_self _ _)) (isSupported_joinVal_disjoint s x A hs hds) hdj, ih hs hds,
      Finset.sum_insert hj]
end IndexedPartitionFiltration

open IndexedPartitionFiltration in
/-- Norm of a replication-scheme average equals the norm of the unaveraged block sum. -/
theorem ReplicationScheme.replication_pow_norm_eq {m : ℕ} (c : ReplicationScheme m) {x : Fin m → IndexedPartitionFiltration RichIndex}
    (h : ∀ j, (x j).IsSupportedFiltration (c.I j)) :
    (c.pow x).norm = (IndexedPartitionFiltration.listAddFiltration (List.ofFn x)).norm := by
  classical
  have hm : ∀ j k, ((x j).move (c.g j k).1).IsSupportedFiltration (c.I' j k) := fun j k => (h j).move (c.move_coordPartition_eq j k) (c.move_complCoord_eq j k)
  have hB : ∀ j, (joinVal Finset.univ fun k => (x j).move (c.g j k).1).IsSupportedFiltration (Finset.univ.biUnion (c.I' j)) := fun j =>
    isSupported_joinVal_disjoint _ _ _ (fun k _ => hm j k) fun k _ k' _ hk => c.disjoint_copies fun e => hk (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  have hq : ∀ j, (0 : ℝ) < 1 / √(c.q j) := fun j => by have := c.pos j; positivity
  refine norm_eq_of_sq_eq (filtration_norm_nonneg _) ?_
  simp only [ReplicationScheme.pow, listAdd_ofFn_eq_joinVal]
  rw [norm_sq_joinVal_disjoint _ _ _ (fun j _ => (hB j).scaleFiltration (hq j)) fun j _ j' _ hj =>
      (Finset.disjoint_biUnion_left _ _ _).2 fun k _ => (Finset.disjoint_biUnion_right _ _ _).2 fun k' _ =>
        c.disjoint_copies fun e => hj (Sigma.mk.inj_iff.1 e).1,
    norm_sq_joinVal_disjoint _ _ c.I (fun j _ => h j) fun j _ j' _ hj => c.disjoint_base_supports hj]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hScalarSignOrAnnihilation : (c.q j : ℝ) ≠ 0 := by exact_mod_cast (c.pos j).ne'
  rw [HasFiniteFiltrationSupport.norm_scale_eq_mul ⟨_, hB j⟩ (hq j), mul_pow, norm_sq_joinVal_disjoint _ _ _ (fun k _ => hm j k)
      fun k _ k' _ hk => c.disjoint_copies fun e => hk (eq_of_heq (Sigma.mk.inj_iff.1 e).2)]
  simp only [HasFiniteFiltrationSupport.norm_move_eq ⟨_, h j⟩ (c.g _ _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp

open IndexedPartitionFiltration in
/-- Applying a unit-l2 weighted copy scheme preserves the filtration norm. -/
theorem WeightedCopyScheme.weightedCopies_norm_eq (W : WeightedCopyScheme) {x : IndexedPartitionFiltration RichIndex} (h : x.HasFiniteFiltrationSupport) : (W.applyWeightedCopies x).norm = x.norm := by
  obtain ⟨I, hI⟩ := h
  have hcp : ∀ c, (x.embedCopyFiltration c).norm = x.norm := fun c => by
    obtain ⟨g, -, -, hg⟩ := exists_renaming_copy_embed c I
    rw [hg x hI]; exact HasFiniteFiltrationSupport.norm_move_eq ⟨I, hI⟩ g.2
  refine norm_eq_of_sq_eq (filtration_norm_nonneg _) ?_
  rw [WeightedCopyScheme.applyWeightedCopies, norm_sq_joinVal_disjoint _ _ (fun c => I.image (RichIndex.pairCopyEmbed c)) (fun c hc => (hI.embedCopyFiltration c).scaleFiltration (W.pos c hc))
    fun c _ c' _ hcc => Finset.disjoint_left.2 fun n hn hn' => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨b, -, e⟩ := Finset.mem_image.1 hn'
      exact hcc (RichIndex.pairCopyEmbed_injective e).1.symm]
  calc ∑ c ∈ W.s, ((x.embedCopyFiltration c).scaleFiltration (W.w c)).norm ^ 2 = ∑ c ∈ W.s, W.w c ^ 2 * x.norm ^ 2 :=
        Finset.sum_congr rfl fun c hc => by rw [HasFiniteFiltrationSupport.norm_scale_eq_mul ⟨_, hI.embedCopyFiltration c⟩ (W.pos c hc), mul_pow, hcp]
    _ = x.norm ^ 2 := by rw [← Finset.sum_mul, W.sq, one_mul]
end Shukta
end
end
end

section
@[expose] public section

open Matrix
noncomputable section
namespace Shukta.SubspacePresentation
open SubspaceSystem SubspaceSystem.Sub
universe u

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

def gen (a : A) : FilteredMatrixPresentation R A Unit := ⟨fun _ : Unit => a, (0 : Matrix Empty Unit R), 1⟩
def bottomStep (ι : Type) : FilteredMatrixPresentation R A ι := ⟨(Empty.elim : Empty → A), (0 : Matrix Empty Empty R), 0⟩
open Classical in
def pow (a : A) (ι : Type) [Fintype ι] : FilteredMatrixPresentation R A ι := ⟨fun _ : ι => a, (0 : Matrix Empty ι R), 1⟩
def map (t : Matrix κ ι R) (d : FilteredMatrixPresentation R A ι) : FilteredMatrixPresentation R A κ := ⟨d.a, d.k, t * d.p⟩
def join_closed (d d' : FilteredMatrixPresentation R A ι) : FilteredMatrixPresentation R A ι := ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromCols d.p d'.p⟩
def degree_direct_sum_of_generated (d : FilteredMatrixPresentation R A ι) (d' : FilteredMatrixPresentation R A κ) : FilteredMatrixPresentation R A (ι ⊕ κ) :=
  ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromBlocks d.p 0 0 d'.p⟩
/-- Constructs a presentation or term representing the meet of one subspace with the matrix preimage of another. -/
def infComapTerm (t : Matrix κ ι R) (d : FilteredMatrixPresentation R A ι) (d' : FilteredMatrixPresentation R A κ) : FilteredMatrixPresentation R A ι :=
  ⟨Sum.elim d.a d'.a, fromRows (fromBlocks d.k 0 0 d'.k) (fromCols (t * d.p) (-d'.p)), fromCols d.p 0⟩

section Eval
private theorem sum_elim_eq_zero_iff {α β : Type} {f : α → M.W} {g : β → M.W} : Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 :=
  ⟨fun h => ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩,
    fun ⟨hf, hg⟩ => funext fun i => by cases i <;> simp [hf, hg]⟩

variable (U : A → M.Sub Unit)

theorem mem_presentation_eval_iff {d : FilteredMatrixPresentation R A ι} {y} : y ∈ (d.eval U).1 ↔
    ∃ x, (∀ j, (fun _ => x j) ∈ (U (d.a j)).1) ∧ generated_subspace_action M.W d.k x = 0 ∧ generated_subspace_action M.W d.p x = y := by
  constructor
  · rintro ⟨x, ⟨hU, hk⟩, rfl⟩
    exact ⟨x, Sub.mem_indexed_subspace_product.1 (Sub.mem_pullback_reindex_matrix.1 hU), Sub.mem_subspace_bot_iff.1 hk, rfl⟩
  · rintro ⟨x, hU, hk, rfl⟩
    exact ⟨x, ⟨Sub.mem_pullback_reindex_matrix.2 (Sub.mem_indexed_subspace_product.2 hU), Sub.mem_subspace_bot_iff.2 hk⟩, rfl⟩

theorem presentation_eval_gen (a : A) : (gen a).eval U = U a := Sub.ext fun y => by
  rw [mem_presentation_eval_iff]
  refine ⟨fun ⟨x, hx, _, e⟩ => ?_, fun hy => ⟨y, fun _ => hy, generated_subspace_action_zero_apply y, generated_subspace_action_one_apply y⟩⟩
  have one : generated_subspace_action M.W (gen a).p x = x := generated_subspace_action_one_apply (ι := Unit) x
  rw [← e, one]
  exact hx ()

theorem presentation_eval_bot : (bottomStep ι).eval U = ⊥ := Sub.ext fun y => by
  rw [mem_presentation_eval_iff, Sub.mem_subspace_bot_iff]
  exact ⟨fun ⟨x, _, _, e⟩ => e ▸ generated_subspace_action_zero_apply x, fun e => ⟨0, nofun, generated_subspace_action_zero_apply _, e ▸ generated_subspace_action_zero_apply _⟩⟩

theorem presentation_eval_pow (a : A) : (pow a ι).eval U = (U a).pow ι := Sub.ext fun y => by
  classical
  rw [mem_presentation_eval_iff, Sub.mem_subspace_coordinate_power]
  refine ⟨fun ⟨x, hx, _, e⟩ => ?_, fun hy => ⟨y, hy, generated_subspace_action_zero_apply y, generated_subspace_action_one_apply y⟩⟩
  rw [← e, show generated_subspace_action M.W (pow a ι).p x = x from generated_subspace_action_one_apply x]; exact hx

theorem presentation_eval_map (t : Matrix κ ι R) (d : FilteredMatrixPresentation R A ι) : (d.map t).eval U = (d.eval U).map t := (Sub.subspace_map_map_eq_mul t d.p _).symm

theorem presentation_eval_sup (d d' : FilteredMatrixPresentation R A ι) : (d.join_closed d').eval U = d.eval U ⊔ d'.eval U := Sub.ext fun y => by
  simp only [mem_presentation_eval_iff, Sub.mem_subspace_sup_iff, FilteredMatrixPresentation.join_closed, generated_action_fromBlocks_apply, generated_action_fromCols_apply, generated_subspace_action_zero_apply, add_zero, zero_add,
    sum_elim_eq_zero_iff]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    exact ⟨_, ⟨_, fun j => hx (.inl j), hk.1, rfl⟩, _, ⟨_, fun j => hx (.inr j), hk.2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', Sum.rec hx hx', ⟨hk, hk'⟩, rfl⟩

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
theorem isSplitSurjective_gen (a : A) : (gen a : FilteredMatrixPresentation R A Unit).IsSplitSurjective := fun _ z => ⟨z, funext nofun, generated_subspace_action_one_apply z⟩

omit [Fintype κ] in
theorem IsSplitSurjective.map {t : Matrix κ ι R} (ht : Function.Surjective (generated_subspace_action R t)) {d : FilteredMatrixPresentation R A ι} (h : d.IsSplitSurjective) :
    (d.map t).IsSplitSurjective := fun y z => by
  obtain ⟨w, rfl⟩ := ht z
  obtain ⟨x, hx, e⟩ := h y w
  exact ⟨x, hx, (generated_subspace_action_mul t d.p x).trans (congrArg _ e)⟩

omit [Fintype ι] [Fintype κ] in
theorem IsSplitSurjective.degree_direct_sum_of_generated {d : FilteredMatrixPresentation R A ι} {d' : FilteredMatrixPresentation R A κ} (h : d.IsSplitSurjective) (h' : d'.IsSplitSurjective) : (d.degree_direct_sum_of_generated d').IsSplitSurjective := by
  unfold FilteredMatrixPresentation.IsSplitSurjective FilteredMatrixPresentation.degree_direct_sum_of_generated
  intro y z
  obtain ⟨x, hx, e⟩ := h (fun i => y (.inl i)) (fun i => z (.inl i))
  obtain ⟨x', hx', e'⟩ := h' (fun i => y (.inr i)) (fun i => z (.inr i))
  refine ⟨Sum.elim x x', ?_, ?_⟩ <;> funext i <;> cases i <;> simp [generated_action_fromBlocks_apply, hx, hx', e, e']

theorem IsSplitSurjective.infComapTerm (t : Matrix κ ι R) {d : FilteredMatrixPresentation R A ι} {d' : FilteredMatrixPresentation R A κ} (h : d.IsSplitSurjective) (h' : d'.IsSplitSurjective) :
    (d.infComapTerm t d').IsSplitSurjective := by
  unfold FilteredMatrixPresentation.IsSplitSurjective FilteredMatrixPresentation.infComapTerm
  intro y z
  obtain ⟨x, hx, e⟩ := h (fun i => y (.inl (.inl i))) z
  obtain ⟨x', hx', e'⟩ := h' (fun i => y (.inl (.inr i))) (generated_subspace_action R t z - fun i => y (.inr i))
  refine ⟨Sum.elim x x', funext fun i => ?_, ?_⟩
  · rcases i with (i | i) | i <;> simp [generated_action_fromRows_apply, generated_action_fromBlocks_apply, generated_action_fromCols_apply, generated_subspace_action_neg_apply, generated_subspace_action_mul, hx, hx', e, e']
  · simp [generated_action_fromCols_apply, e]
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
  · obtain ⟨x, hx, hx'⟩ := h (fun i => w (.inl (f i))) (fun i => w (.inr i))
    refine ⟨x ∘ E, funext fun i => ?_⟩
    rcases i with i | i <;> simp [generated_action_fromRows_apply, generated_action_submatrix_apply, Function.comp_def, hx, hx']
  · refine Sub.ext fun y => ?_
    rw [mem_presentation_eval_iff, Sub.mem_subspace_map]
    constructor
    · rintro ⟨x, hx, hk, rfl⟩
      refine ⟨x ∘ E, ⟨Sub.mem_indexed_subspace_product.2 fun j => hx _, Sub.mem_subspace_bot_iff.2 ?_⟩, ?_⟩
      · ext i
        simp [generated_action_submatrix_apply, Function.comp_def, hk]
      · simp [generated_action_submatrix_apply, Function.comp_def]
    · rintro ⟨x, ⟨hx, hk⟩, rfl⟩
      refine ⟨x ∘ E.symm, fun j => ?_, funext fun i => ?_, (generated_action_submatrix_apply d.p id E x).symm⟩
      · have := Sub.mem_indexed_subspace_product.1 hx (e j)
        rw [Function.comp_apply, e.symm_apply_apply] at this
        exact this
      · simpa [generated_action_submatrix_apply] using congrFun (Sub.mem_subspace_bot_iff.1 (Sub.mem_subspace_pullback.1 hk)) (f i)
end FilteredMatrixPresentation

/-- Degree defect of a kernel-projected subspace equals the stacked-row image defect minus the kernel-matrix image defect. -/
theorem defect_ker_map_eq_sub_fromRows {R : Type} [CommRing R] (N : ShiftedLatticeSystem.{u} R) {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : N.toSubspaceSystem.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) (h : S.map (fromRows k p) ∈ N.L (κ ⊕ ι)) :
    N.integerMatrixDegreeDefect ((S ⊓ pullbackTensorValuation k ⊥).map p) = N.integerMatrixDegreeDefect (S.map (fromRows k p)) - N.integerMatrixDegreeDefect (S.map k) := by
  classical
  have e : (S.map (fromRows k p)).pullbackTensorValuation (fromRows (0 : Matrix κ ι R) 1) = (S ⊓ pullbackTensorValuation k ⊥).map p := by
    refine Sub.ext fun y => ⟨fun ⟨x, hx, e⟩ => ?_, fun ⟨x, ⟨hx, hk⟩, e⟩ => ⟨x, hx, ?_⟩⟩
    · rw [generated_action_fromRows_apply, generated_action_fromRows_apply, generated_subspace_action_zero_apply, generated_subspace_action_one_apply] at e
      exact ⟨x, ⟨hx, Sub.mem_subspace_bot_iff.2 (funext fun i => congrFun e (.inl i))⟩, funext fun i => congrFun e (.inr i)⟩
    · rw [generated_action_fromRows_apply, generated_action_fromRows_apply, generated_subspace_action_zero_apply, generated_subspace_action_one_apply, ← e, Sub.mem_subspace_bot_iff.1 (Sub.mem_subspace_pullback.1 hk)]
  have key := N.defect_eq_comap_add_map_split (fromRows (0 : Matrix κ ι R) 1) (fromCols (1 : Matrix κ κ R) 0) (fromCols (0 : Matrix ι κ R) 1)
    (fromRows (1 : Matrix κ κ R) 0) (by simp [fromCols_mul_fromRows]) (by simp [fromCols_mul_fromRows])
    (by rw [fromRows_mul_fromCols, fromRows_mul_fromCols, fromBlocks_add]; simp [fromBlocks_one])
    (by simp [fromCols_mul_fromRows]) h
  rw [e, Sub.subspace_map_map_eq_mul, fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero] at key
  linarith

theorem rank_kernel_image_eq_rank_sub {R : Type} [CommRing R] {M : RankedSubspaceSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : M.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) :
    RankedSubspaceSystem.subspaceRank ((S ⊓ pullbackTensorValuation k ⊥).map p : M.Sub ι) =
      RankedSubspaceSystem.subspaceRank (S.map (fromRows k p) : M.Sub _) - RankedSubspaceSystem.subspaceRank (S.map k : M.Sub κ) := by
  have e₁ := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel k S
  have e₂ := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel (fromRows k p) S
  have e₃ := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel p (S ⊓ pullbackTensorValuation k ⊥)
  have : S ⊓ pullbackTensorValuation k ⊥ ⊓ pullbackTensorValuation p ⊥ = S ⊓ pullbackTensorValuation (fromRows k p) ⊥ := Sub.ext fun x => by
    simp only [Sub.mem_subspace_inf_iff, Sub.mem_subspace_pullback, Sub.mem_subspace_bot_iff, generated_action_fromRows_apply, FilteredMatrixPresentation.sum_elim_eq_zero_iff, and_assoc]
  rw [this] at e₃
  linarith

end Shukta.SubspacePresentation
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false
universe u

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
  classical
  rw [isSplitSurjective_iff_exists_right_inv]
  refine ⟨fun ⟨s, hs⟩ y => ⟨generated_subspace_action R s y, by rw [generated_action_apply_apply_eq_mul, hs, generated_subspace_action_one_apply]⟩, fun h => ?_⟩
  choose x hx using fun j : ρ => h (Pi.single j 1)
  refine ⟨Matrix.of fun i j => x j i, Matrix.ext fun j j' => ?_⟩
  simpa [Matrix.mul_apply, generated_subspace_action_apply, Pi.single_apply, Matrix.one_apply] using congrFun (hx j') j

private theorem IsSplitSurjective.componentwiseSubmodule {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] {t : Matrix ρ (Unit × κ) R}
    (h : IsSplitSurjective t) : IsSplitSurjective (Matrix.of fun r j => t r ((), j)) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨Matrix.of fun j r => s ((), j) r, fun j j' => Eq.trans ?_ (hs j j')⟩
  change ∑ i, t j ((), i) * s ((), i) j' = ∑ q, t j q * s q j'
  rw [Fintype.sum_prod_type]; simp

private theorem IsSplitSurjective.isSplitSurjective_fromRows_left {R : Type} [CommRing R] {ρ ρ' κ : Type} [Fintype κ]
    {k : Matrix ρ κ R} {p : Matrix ρ' κ R} (h : IsSplitSurjective (Matrix.fromRows k p)) : IsSplitSurjective k := by
  obtain ⟨s, hs⟩ := h
  refine ⟨Matrix.of fun i j => s i (.inl j), fun j j' => (hs (.inl j) (.inl j')).trans ?_⟩
  by_cases h : j = j' <;> simp [h]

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
    | inf _ _ h h' => obtain ⟨w, rfl⟩ := h; obtain ⟨w', rfl⟩ := h'; exact ⟨.inf w w', rfl⟩
    | sup _ _ h h' => obtain ⟨w, rfl⟩ := h; obtain ⟨w', rfl⟩ := h'; exact ⟨.sup w w', rfl⟩
    | map t _ h => obtain ⟨w, rfl⟩ := h; exact ⟨.map t w, rfl⟩
    | comap t _ h => obtain ⟨w, rfl⟩ := h; exact ⟨.comap t w, rfl⟩
  · rintro ⟨w, rfl⟩
    induction w with
    | gen a => exact .gen ⟨a, rfl⟩
    | bot ι => exact .bot ι
    | inf _ _ h h' => exact .inf h h'
    | sup _ _ h h' => exact .sup h h'
    | map t _ h => exact .map t h
    | comap t _ h => exact .comap t h

open SubspacePresentation in
private theorem SubspaceTerm.exists_presentation_eq_eval {ι : Type} [Fintype ι] (w : SubspaceTerm R A ι) : ∃ d : FilteredMatrixPresentation R (Option A) ι,
    ∀ (M : SubspaceSystem.{u} R) (U : A → M.Sub Unit), w.eval U = d.eval fun o => o.elim ⊤ U := by
  classical
  induction w with
  | gen a => exact ⟨.gen (some a), fun M U => by simp [SubspaceTerm.eval, FilteredMatrixPresentation.presentation_eval_gen]⟩
  | bot ι => exact ⟨.bottomStep ι, fun M U => by simp [SubspaceTerm.eval, FilteredMatrixPresentation.presentation_eval_bot]⟩
  | inf _ _ h h' =>
    obtain ⟨⟨d, hd⟩, ⟨d', hd'⟩⟩ := And.intro h h'
    exact ⟨d.infComapTerm 1 d', fun M U => by simp [SubspaceTerm.eval, FilteredMatrixPresentation.presentation_eval_infComapTerm, hd, hd']⟩
  | sup _ _ h h' =>
    obtain ⟨⟨d, hd⟩, ⟨d', hd'⟩⟩ := And.intro h h'
    exact ⟨d.join_closed d', fun M U => by simp [SubspaceTerm.eval, FilteredMatrixPresentation.presentation_eval_sup, hd, hd']⟩
  | map t _ h =>
    obtain ⟨d, hd⟩ := h
    exact ⟨d.map t, fun M U => by simp [SubspaceTerm.eval, FilteredMatrixPresentation.presentation_eval_map, hd]⟩
  | comap t _ h =>
    obtain ⟨d, hd⟩ := h
    exact ⟨(FilteredMatrixPresentation.pow none _).infComapTerm t d, fun M U => by
      simp [SubspaceTerm.eval, FilteredMatrixPresentation.presentation_eval_infComapTerm, FilteredMatrixPresentation.presentation_eval_pow, hd]⟩

open SubspacePresentation in
private theorem PositiveSubspaceTerm.exists_presentation_eq_eval {ι : Type} [Fintype ι] (e : PositiveSubspaceTerm R A ι) : ∃ d : FilteredMatrixPresentation R A ι, d.IsSplitSurjective ∧
    ∀ (M : SubspaceSystem.{u} R) (U : A → M.Sub Unit), e.eval U = d.eval U := by
  induction e with
  | gen a => exact ⟨.gen a, FilteredMatrixPresentation.isSplitSurjective_gen a, fun M U => by simp [PositiveSubspaceTerm.eval, FilteredMatrixPresentation.presentation_eval_gen]⟩
  | degree_direct_sum_of_generated _ _ h h' =>
    obtain ⟨⟨d, o, hd⟩, ⟨d', o', hd'⟩⟩ := And.intro h h'
    exact ⟨d.degree_direct_sum_of_generated d', o.degree_direct_sum_of_generated o', fun M U => by simp [PositiveSubspaceTerm.eval, FilteredMatrixPresentation.presentation_eval_directSum, hd, hd']⟩
  | map t ht _ h =>
    obtain ⟨d, o, hd⟩ := h
    exact ⟨d.map t, o.map (isSplitSurjective_iff_surjective_action.1 ht), fun M U => by
      simp [PositiveSubspaceTerm.eval, FilteredMatrixPresentation.presentation_eval_map, hd]⟩
  | infComapTerm t _ _ h h' =>
    obtain ⟨⟨d, o, hd⟩, ⟨d', o', hd'⟩⟩ := And.intro h h'
    exact ⟨d.infComapTerm t d', o.infComapTerm t o', fun M U => by
      simp [PositiveSubspaceTerm.eval, FilteredMatrixPresentation.presentation_eval_infComapTerm, hd, hd']⟩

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

/-- Rank of any subspace term equals the difference of ranks of two matrix spans. -/
theorem SubspaceTerm.subspaceTerm_rank_eq_sub_spans {ι : Type} [Fintype ι] (w : SubspaceTerm R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      ∀ (M : RankedSubspaceSystem.{u} R) (U : A → M.Sub Unit), RankedSubspaceSystem.subspaceRank (M := M) (w.eval U) =
        RankedSubspaceSystem.subspaceRank (M := M) (SubspaceSystem.Sub.matrixSupSubspace v fun j => (a j).elim ⊤ U) -
          RankedSubspaceSystem.subspaceRank (M := M) (SubspaceSystem.Sub.matrixSupSubspace v' fun j => (a j).elim ⊤ U) := by
  obtain ⟨n, m, a, k, p, h⟩ := SubspaceTerm.exists_fin_subspace_presentation.{u} w
  refine ⟨n, m, a, Matrix.of fun r j => Matrix.fromRows k p r ((), j),
    Matrix.of fun r j => k r ((), j), fun M U => ?_⟩
  rw [h M.toSubspaceSystem U, SubspacePresentation.rank_kernel_image_eq_rank_sub, SubspaceSystem.Sub.indexed_prod_map_eq_matrixSup, SubspaceSystem.Sub.indexed_prod_map_eq_matrixSup]
/-- Pointwise convergence of matrix-span ranks implies convergence of ranks of all subspace terms. -/
theorem SubspaceTerm.tendsto_subspaceTerm_rank {I : Type*} (l : Filter I) (M : I → RankedSubspaceSystem.{u} R) (U : ∀ i, A → (M i).Sub Unit)
    (N : RankedSubspaceSystem.{u} R) (V : A → N.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → Option A),
      Tendsto (fun i => RankedSubspaceSystem.subspaceRank (M := M i) (SubspaceSystem.Sub.matrixSupSubspace v fun j => (a j).elim ⊤ (U i))) l
        (𝓝 (RankedSubspaceSystem.subspaceRank (M := N) (SubspaceSystem.Sub.matrixSupSubspace v fun j => (a j).elim ⊤ V))))
    {ι : Type} [Fintype ι] (w : SubspaceTerm R A ι) :
    Tendsto (fun i => RankedSubspaceSystem.subspaceRank (M := M i) (w.eval (U i))) l (𝓝 (RankedSubspaceSystem.subspaceRank (M := N) (w.eval V))) := by
  obtain ⟨n, m, a, v, v', e⟩ := SubspaceTerm.subspaceTerm_rank_eq_sub_spans.{u} w
  simp only [e]
  exact (h v a).sub (h v' a)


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
  have hd : IsUnit (∏ j', ((v j' i).den : ℚ)) :=
    isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => Nat.cast_ne_zero.2 (v j i).den_nz)
  rw [SubspaceSystem.Sub.localFiltrationBoxDefect, SubspaceSystem.Sub.localFiltrationBoxDefect, ← SubspaceSystem.Sub.matrix_map_unit_smul hd]
  congr 1; ext j u; simp [hz]

namespace ShiftedLatticeSystem
variable (N : ShiftedLatticeSystem.{u} R)
private theorem map_mem_lattice_of_splitSurjective {ι κ : Type} [Fintype ι] [Fintype κ] {t : Matrix κ ι R} (h : IsSplitSurjective t)
    {S : N.toSubspaceSystem.Sub ι} (hS : S ∈ N.L ι) : S.map t ∈ N.L κ := by
  classical
  obtain ⟨s, hs⟩ := isSplitSurjective_iff_exists_right_inv.1 h
  exact (N.map_mem' t s hs).1 S hS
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
  refine map_mem_lattice_of_splitSurjective N ?_ (indexed_product_mem_subspace_system hU)
  obtain ⟨s, hs⟩ := statusFlagWeight
  refine ⟨fun p j => s p.2 j, fun j j' => Eq.trans ?_ (hs j j')⟩
  change ∑ p : Unit × κ, v j p.2 * s p.2 j' = ∑ i, v j i * s i j'
  rw [Fintype.sum_prod_type]; simp
def DigitFiltrationRelations (U : A → N.toSubspaceSystem.Sub Unit) : Prop :=
  (∀ a, U a ∈ N.L Unit) ∧ ∀ (ι : Type) [Fintype ι], ∀ S ∈ N.L ι, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ e : PositiveSubspaceTerm R A ι, N.rel S (e.eval U) + N.rel (e.eval U) S < ε
end ShiftedLatticeSystem

/-- Defect of a positive term equals the difference of defects of two split-surjective matrix spans. -/
theorem PositiveSubspaceTerm.positiveTerm_defect_eq_sub_spans {ι : Type} [Fintype ι] (e : PositiveSubspaceTerm R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      IsSplitSurjective v ∧ IsSplitSurjective v' ∧ ∀ (N : ShiftedLatticeSystem.{u} R) (U : A → N.toSubspaceSystem.Sub Unit), (∀ a, U a ∈ N.L Unit) →
        N.integerMatrixDegreeDefect (e.eval U) = N.integerMatrixDegreeDefect (SubspaceSystem.Sub.matrixSupSubspace v fun j => U (a j)) - N.integerMatrixDegreeDefect (SubspaceSystem.Sub.matrixSupSubspace v' fun j => U (a j)) := by
  obtain ⟨n, m, a, k, p, ho, h⟩ := PositiveSubspaceTerm.exists_fin_subspace_presentation.{u} e
  refine ⟨n, m, a, Matrix.of fun r j => Matrix.fromRows k p r ((), j),
    Matrix.of fun r j => k r ((), j), ho.componentwiseSubmodule, ho.isSplitSurjective_fromRows_left.componentwiseSubmodule, fun N U hU => ?_⟩
  have hS := ShiftedLatticeSystem.matrixSupSubspace_mem_lattice N ho.componentwiseSubmodule fun j => hU (a j)
  rw [← SubspaceSystem.Sub.indexed_prod_map_eq_matrixSup] at hS
  rw [h N.toSubspaceSystem U, SubspacePresentation.defect_ker_map_eq_sub_fromRows N _ k p hS, SubspaceSystem.Sub.indexed_prod_map_eq_matrixSup,
    SubspaceSystem.Sub.indexed_prod_map_eq_matrixSup]
/-- Scaling of split-surjective matrix-span defects extends to all positive subspace terms and their relative ranks. -/
theorem PositiveSubspaceTerm.positiveTerm_defect_and_rel_scale (N N' : ShiftedLatticeSystem.{u} R) (U : A → N.toSubspaceSystem.Sub Unit) (U' : A → N'.toSubspaceSystem.Sub Unit)
    (hU : ∀ a, U a ∈ N.L Unit) (hU' : ∀ a, U' a ∈ N'.L Unit) (c : ℝ≥0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → A), IsSplitSurjective v →
      N'.integerMatrixDegreeDefect (SubspaceSystem.Sub.matrixSupSubspace v fun j => U' (a j)) = c * N.integerMatrixDegreeDefect (SubspaceSystem.Sub.matrixSupSubspace v fun j => U (a j)))
    {ι : Type} [Fintype ι] (e e' : PositiveSubspaceTerm R A ι) : N'.integerMatrixDegreeDefect (e.eval U') = c * N.integerMatrixDegreeDefect (e.eval U) ∧
      N'.rel (e.eval U') (e'.eval U') = c * N.rel (e.eval U) (e'.eval U) := by
  classical
  have key : ∀ f : PositiveSubspaceTerm R A ι, N'.integerMatrixDegreeDefect (f.eval U') = c * N.integerMatrixDegreeDefect (f.eval U) := fun f => by
    obtain ⟨n, m, a, v, v', statusFlagWeight, hv', hf⟩ := PositiveSubspaceTerm.positiveTerm_defect_eq_sub_spans.{u} f
    rw [hf N U hU, hf N' U' hU', h v a statusFlagWeight, h v' a hv', mul_sub]
  have r : ∀ (N : ShiftedLatticeSystem.{u} R) (V : A → N.toSubspaceSystem.Sub Unit), (∀ a, V a ∈ N.L Unit) →
      N.rel (e.eval V) (e'.eval V) =
      ENNReal.ofReal (N.integerMatrixDegreeDefect (e.eval V) - N.integerMatrixDegreeDefect ((PositiveSubspaceTerm.infComapTerm 1 e e').eval V)) := fun N V hV => by
    simp only [PositiveSubspaceTerm.eval, SubspaceSystem.Sub.subspace_pullback_one]
    exact ShiftedLatticeSystem.rel_eq_ofReal_lattice_rel ⟨_, N.positiveTerm_eval_mem_lattice hV e⟩ ⟨_, N.positiveTerm_eval_mem_lattice hV e'⟩
  refine ⟨key e, ?_⟩
  rw [r N' U' hU', r N U hU, key, key, ← mul_sub, ENNReal.ofReal_mul c.coe_nonneg,
    ENNReal.ofReal_coe_nnreal]

end Shukta
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false
universe u

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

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

end Shukta
end
end
end

section
@[expose] public section

open scoped BigOperators
noncomputable section
namespace Shukta.MatrixFiltration
open SubspaceSystem.Sub RankedSubspaceSystem
universe u

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{u} K} {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

theorem subspace_rank_mono {A B : M.Sub ρ} (h : A ≤ B) : subspaceRank A ≤ subspaceRank B := ContinuousValuedLattice.val_le_val_of_le h

theorem rel_image_le_of_val_control (t : Matrix ρ' ρ K) (A B : M.Sub ρ) :
    ContinuousValuedLattice.rel (L := M.Sub ρ') (A.map t) (B.map t) ≤ ContinuousValuedLattice.rel A B := by
  rw [← RankedSubspaceSystem.rel_toReal_eq_lattice_rel, ← RankedSubspaceSystem.rel_toReal_eq_lattice_rel]
  exact ENNReal.toReal_mono (RankedSubspaceSystem.relative_rank_ne_top _ _) (M.rel_image_le_of_val_control t A B)



theorem rank_map_eq_of_left_inv [DecidableEq ρ] {t : Matrix ρ' ρ K} {s : Matrix ρ ρ' K} (h : s * t = 1) (A : M.Sub ρ) :
    subspaceRank (M := M) (A.map t) = subspaceRank A := by
  rw [RankedSubspaceSystem.rank_eq_matrix_image_add_kernel t A, SubspaceSystem.Sub.matrix_comap_bot_of_left_inverse h, inf_bot_eq, RankedSubspaceSystem.subspace_rank_bot, add_zero]

section
omit [Fintype κ] [Fintype κ']
theorem boxDefect_le_matrixSpanSubspace (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) (i : κ) :
    localFiltrationBoxDefect (fun j => (v j i : K)) (U i) ≤ matrixSpanSubspace v U :=
  le_iSup (fun i => SubspaceSystem.Sub.localFiltrationBoxDefect (fun j => (v j i : K)) (U i)) i

theorem matrixSpanSubspace_le_of_forall {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit} {S : M.Sub ρ}
    (h : ∀ i, localFiltrationBoxDefect (fun j => (v j i : K)) (U i) ≤ S) : matrixSpanSubspace v U ≤ S := iSup_le h

theorem matrixSpanSubspace_mono (v : Matrix ρ κ ℤ) : Monotone (matrixSpanSubspace (M := M) v) := fun _ _ h =>
  matrixSpanSubspace_le_of_forall fun i => (SubspaceSystem.Sub.subspace_vector_image_mono _ (h i)).trans (boxDefect_le_matrixSpanSubspace v _ i)

theorem matrixSpanSubspace_bot (v : Matrix ρ κ ℤ) : matrixSpanSubspace (M := M) v ⊥ = ⊥ :=
  le_bot_iff.1 (matrixSpanSubspace_le_of_forall fun _ => (SubspaceSystem.Sub.subspace_map_bot _).le)

theorem matrixSpanSubspace_eq_top_of_cols [DecidableEq ρ] {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit}
    (h : ∀ j, ∃ i, U i = ⊤ ∧ ∀ j', v j' i = if j' = j then 1 else 0) : matrixSpanSubspace v U = ⊤ := by
  choose f hf using h
  refine top_unique (le_trans (SubspaceSystem.Sub.subspace_le_iff_mem_imp.2 fun x _ => ?_) (iSup_le fun j => boxDefect_le_matrixSpanSubspace v U (f j)))
  rw [RankedSubspaceSystem.coe_subspace_iSup_of_finite]
  have e : x = ∑ j, fun j' => ((v j' (f j) : ℤ) : K) • x j := by
    funext j'
    simp [Finset.sum_apply, hf]
  rw [e]
  exact Submodule.sum_mem_iSup fun j => SubspaceSystem.Sub.mem_subspace_vector_image.2 ⟨x j, by rw [(hf j).1]; exact SubspaceSystem.Sub.mem_subspace_top _, rfl⟩

theorem matrixSpanSubspace_top_of_stdCols [DecidableEq ρ] {v : Matrix ρ κ ℤ} (statusFlagWeight : HasStdBasisCols v) : matrixSpanSubspace (M := M) v ⊤ = ⊤ :=
  matrixSpanSubspace_eq_top_of_cols fun j => (statusFlagWeight j).imp fun _ hi => ⟨rfl, hi⟩

theorem matrixSpanSubspace_map_cast (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    (matrixSpanSubspace v U).map (castIntMatrix K p) = matrixSpanSubspace (p * v) U := by
  simp only [matrixSpanSubspace, RankedSubspaceSystem.matrix_map_iSup, SubspaceSystem.Sub.subspace_vector_image_map]
  congr 1
  funext i
  congr 1
  funext j
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

theorem matrixSpanSubspace_fromCols (v : Matrix ρ κ ℤ) (v' : Matrix ρ κ' ℤ) (U : κ ⊕ κ' → M.Sub Unit) :
    matrixSpanSubspace (Matrix.fromCols v v') U = matrixSpanSubspace v (fun i => U (.inl i)) ⊔ matrixSpanSubspace v' fun i => U (.inr i) := by
  simp only [matrixSpanSubspace, iSup_sum, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]

theorem matrixSpanSubspace_zero (U : κ → M.Sub Unit) : matrixSpanSubspace (0 : Matrix ρ κ ℤ) U = ⊥ :=
  le_bot_iff.1 <| matrixSpanSubspace_le_of_forall fun i => by
    show (U i).map _ ≤ ⊥
    convert (SubspaceSystem.Sub.subspace_map_zero (U i)).le using 2
    ext
    simp

theorem boxDefect_scale_eq_of_ne_zero {q : K} (hq : q ≠ 0) (w : ρ → K) (U : M.Sub Unit) : localFiltrationBoxDefect (fun j => q * w j) U = localFiltrationBoxDefect w U := by
  have e : (Matrix.of fun j (_ : Unit) => q * w j) = q • Matrix.of fun j (_ : Unit) => w j := by ext; simp
  simp only [SubspaceSystem.Sub.localFiltrationBoxDefect]
  rw [e, SubspaceSystem.Sub.matrix_map_unit_smul (IsUnit.mk0 q hq)]
end

private theorem matrixSpanSubspace_eq_prod_map (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    matrixSpanSubspace v U = (SubspaceSystem.Sub.indexedSubspaceProduct U).map (Matrix.of fun k (p : Unit × κ) => (v k p.2 : K)) :=
  RankedSubspaceSystem.iSup_column_images_eq_product_map (castIntMatrix K v) U

theorem rel_matrixSpanSubspace_le_sum (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    ContinuousValuedLattice.rel (matrixSpanSubspace v U) (matrixSpanSubspace v V) ≤ ∑ i, ContinuousValuedLattice.rel (U i) (V i) := by
  rw [matrixSpanSubspace_eq_prod_map, matrixSpanSubspace_eq_prod_map]
  refine (rel_image_le_of_val_control _ _ _).trans ?_
  rw [← RankedSubspaceSystem.rel_toReal_eq_lattice_rel, M.rel_product_eq_sum, ENNReal.toReal_sum fun _ _ => RankedSubspaceSystem.relative_rank_ne_top _ _]
  exact (Finset.sum_congr rfl fun i _ => RankedSubspaceSystem.rel_toReal_eq_lattice_rel _ _).le

theorem rank_matrixSpan_sub_le_sum_rel (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    subspaceRank (matrixSpanSubspace v U) - subspaceRank (matrixSpanSubspace v V) ≤ ∑ i, ContinuousValuedLattice.rel (U i) (V i) := by
  have e := rel_matrixSpanSubspace_le_sum v U V
  simp only [ContinuousValuedLattice.rel, RankedSubspaceSystem.lattice_val_eq_subspace_rank] at e ⊢
  linarith [subspace_rank_mono (M := M) (inf_le_right : matrixSpanSubspace v U ⊓ matrixSpanSubspace v V ≤ matrixSpanSubspace v V)]

theorem rank_matrixSpan_sub_le_of_le (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) (h : V ≤ U) :
    subspaceRank (matrixSpanSubspace v U) - subspaceRank (matrixSpanSubspace v V) ≤ ∑ i, (subspaceRank (U i) - subspaceRank (V i)) :=
  (rank_matrixSpan_sub_le_sum_rel v U V).trans_eq <| Finset.sum_congr rfl fun i _ => by
    rw [ContinuousValuedLattice.rel, inf_eq_right.2 (h i)]; rfl

theorem rank_matrixSpan_one_eq_sum [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    subspaceRank (matrixSpanSubspace (1 : Matrix ρ ρ ℤ) U) = ∑ j, subspaceRank (U j) := by
  rw [matrixSpanSubspace_eq_prod_map, rank_map_eq_of_left_inv (s := Matrix.of fun (p : Unit × ρ) k => ((1 : Matrix ρ ρ ℤ) k p.2 : K)),
    RankedSubspaceSystem.subspace_rank_product_eq_sum]
  ext ⟨⟨⟩, j⟩ ⟨⟨⟩, j'⟩
  simp [Matrix.mul_apply, Matrix.one_apply, @eq_comm _ j']

omit [Fintype κ'] in
theorem matrixSpanSubspace_mul_le (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ) {U : κ → M.Sub Unit} {U' : κ' → M.Sub Unit}
    (h : ∀ i i', q i i' ≠ 0 → U' i' ≤ U i) : matrixSpanSubspace (v * q) U' ≤ matrixSpanSubspace v U :=
  matrixSpanSubspace_le_of_forall fun i' => SubspaceSystem.Sub.subspace_le_iff_mem_imp.2 fun x hx => by
    obtain ⟨y, hy, hxy⟩ := SubspaceSystem.Sub.mem_subspace_vector_image.1 hx
    have e : x = ∑ i, fun j => (v j i : K) • ((q i i' : K) • y) := by
      rw [hxy]
      funext j
      simp [Matrix.mul_apply, Finset.sum_apply, Finset.sum_smul, mul_smul]
    rw [e]
    refine (matrixSpanSubspace v U).1.sum_mem fun i _ => ?_
    by_cases hq : q i i' = 0
    · convert (matrixSpanSubspace v U).1.zero_mem using 1; funext j; simp [hq]
    · exact SubspaceSystem.Sub.subspace_le_iff_mem_imp.1 (boxDefect_le_matrixSpanSubspace v U i) _ (SubspaceSystem.Sub.mem_subspace_vector_image.2
        ⟨_, SubspaceSystem.Sub.subspace_le_iff_mem_imp.1 (h i i' hq) _ ((U' i').1.smul_mem (q i i' : K) hy), rfl⟩)

section Blocks
omit [Fintype κ] [Fintype κ']
variable [DecidableEq ρ] [DecidableEq ρ'] (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
  (U : κ ⊕ κ' → M.Sub Unit)

omit [DecidableEq ρ'] in
private theorem rank_matrixSpan_fromRows_zero (V : κ → M.Sub Unit) :
    subspaceRank (matrixSpanSubspace (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) V) = subspaceRank (matrixSpanSubspace v V) := by
  have e : Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = Matrix.fromRows (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ' ρ ℤ) * v := by
    rw [Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  rw [e, ← matrixSpanSubspace_map_cast, rank_map_eq_of_left_inv (s := castIntMatrix K (Matrix.fromCols (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ ρ' ℤ)))]
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- Rank of a block upper-triangular integer matrix span is at least the sum of the diagonal block ranks. -/
theorem rank_matrixSpan_fromBlocks_upper_ge : subspaceRank (matrixSpanSubspace v fun i => U (.inl i)) + subspaceRank (matrixSpanSubspace v' fun i => U (.inr i)) ≤
    subspaceRank (matrixSpanSubspace (Matrix.fromBlocks v w 0 v') U) := by
  set X := matrixSpanSubspace (Matrix.fromBlocks v w 0 v') U
  let P : Matrix ρ' (ρ ⊕ ρ') ℤ := Matrix.fromCols 0 1
  have hP : P * Matrix.fromBlocks v w 0 v' = Matrix.fromCols 0 v' := by
    ext i (j | j) <;> simp [P, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hP0 : P * Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = 0 := by
    ext i j
    simp [P, Matrix.mul_apply, Fintype.sum_sum_type]
  have hActionCompatibility : X.map (castIntMatrix K P) = matrixSpanSubspace v' fun i => U (.inr i) := by
    rw [matrixSpanSubspace_map_cast, hP, matrixSpanSubspace_fromCols, matrixSpanSubspace_zero, bot_sup_eq]
  have hKernelCondition : matrixSpanSubspace (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) (fun i => U (.inl i)) ≤
      X ⊓ SubspaceSystem.Sub.pullbackTensorValuation (castIntMatrix K P) ⊥ := by
    refine le_inf (matrixSpanSubspace_le_of_forall fun i => ?_) (SubspaceSystem.Sub.subspace_map_le_iff_le_pullback.1 (by rw [matrixSpanSubspace_map_cast, hP0, matrixSpanSubspace_zero]))
    have e : (fun j => ((Matrix.fromRows v (0 : Matrix ρ' κ ℤ) j i : ℤ) : K)) =
        fun j => ((Matrix.fromBlocks v w 0 v' j (.inl i) : ℤ) : K) := by
      funext j; cases j <;> simp
    rw [e]; exact boxDefect_le_matrixSpanSubspace _ U (.inl i)
  have := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel (castIntMatrix K P) X
  rw [hActionCompatibility] at this
  linarith [subspace_rank_mono hKernelCondition, rank_matrixSpan_fromRows_zero (ρ' := ρ') v fun i => U (.inl i)]

/-- Rank of a block-diagonal integer matrix span equals the sum of the block span ranks. -/
theorem rank_matrixSpan_fromBlocks_diag : subspaceRank (matrixSpanSubspace (Matrix.fromBlocks v 0 0 v') U) =
    subspaceRank (matrixSpanSubspace v fun i => U (.inl i)) + subspaceRank (matrixSpanSubspace v' fun i => U (.inr i)) := by
  refine le_antisymm ((subspace_rank_mono (matrixSpanSubspace_le_of_forall ?_)).trans (RankedSubspaceSystem.subspace_rank_direct_sum _ _).le) (rank_matrixSpan_fromBlocks_upper_ge v 0 v' U)
  intro i
  refine SubspaceSystem.Sub.subspace_le_iff_mem_imp.2 fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := SubspaceSystem.Sub.mem_subspace_vector_image.1 hx
  subst hxy
  refine SubspaceSystem.Sub.mem_subspace_direct_sum.2 ⟨?_, ?_⟩ <;> rcases i with i | i
  · exact SubspaceSystem.Sub.subspace_le_iff_mem_imp.1 (boxDefect_le_matrixSpanSubspace v _ i) _ (SubspaceSystem.Sub.mem_subspace_vector_image.2 ⟨y, hy, by funext j; simp⟩)
  · convert (matrixSpanSubspace v fun i => U (.inl i)).1.zero_mem using 1; funext j; simp
  · convert (matrixSpanSubspace v' fun i => U (.inr i)).1.zero_mem using 1; funext j; simp
  · exact SubspaceSystem.Sub.subspace_le_iff_mem_imp.1 (boxDefect_le_matrixSpanSubspace v' _ i) _ (SubspaceSystem.Sub.mem_subspace_vector_image.2 ⟨y, hy, by funext j; simp⟩)
end Blocks

end Shukta.MatrixFiltration
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone MatrixFiltration
universe u

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ}

theorem is_filtration_finset_threshold_sup (statusFlagWeight : HasStdBasisCols v) (y : κ → M.F) (β : κ → ℝ) :
    IsValuedFiltration fun b => matrixSpanSubspace v fun i => (y i).step (b - β i) := by
  simpa only [ValuedFiltration.step_translate_levels] using
    ValuedFiltration.is_filtration_of_finite_product_map (matrixSpanSubspace_mono (M := M) v) (matrixSpanSubspace_top_of_stdCols statusFlagWeight) (matrixSpanSubspace_bot v)
    (fun U V h => rank_matrixSpan_sub_le_of_le v U V h) fun i => (y i).translateLevels (β i)

/-- Filtration object in the subspace lattice associated to a matrix with standard basis columns and shifted unit filtrations. -/
def matrixFiltrationObj (statusFlagWeight : HasStdBasisCols v) (y : κ → M.F) (β : κ → ℝ) : ValuedFiltration (M.Sub ρ) :=
  ValuedFiltration.ofSubspaceFamily (fun b => matrixSpanSubspace v fun i => (y i).step (b - β i)) (is_filtration_finset_threshold_sup statusFlagWeight y β)

theorem matrixFiltrationObj_step (statusFlagWeight : HasStdBasisCols v) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (matrixFiltrationObj statusFlagWeight y β).step b = matrixSpanSubspace v fun i => (y i).step (b - β i) := rfl

theorem matrixFiltrationObj_step_le_iff (statusFlagWeight : HasStdBasisCols v) {y : κ → M.F} {β : κ → ℝ} {b : ℝ} {S : M.Sub ρ} :
    (matrixFiltrationObj statusFlagWeight y β).step b ≤ S ↔ ∀ i, SubspaceSystem.Sub.localFiltrationBoxDefect (fun j => (v j i : K)) ((y i).step (b - β i)) ≤ S := by
  rw [matrixFiltrationObj_step]
  exact ⟨fun h i => (boxDefect_le_matrixSpanSubspace v _ i).trans h, matrixSpanSubspace_le_of_forall⟩

omit [DecidableEq ρ] in
theorem subspace_lattice_rank_eq_card_mul (hm : M.totalValuation = 1) : totalValuation (M.Sub ρ) = Fintype.card ρ := by
  classical
  have top : matrixSpanSubspace (1 : Matrix ρ ρ ℤ) (fun _ => (⊤ : M.Sub Unit)) = ⊤ :=
    matrixSpanSubspace_eq_top_of_cols fun j => ⟨j, rfl, fun j' => Matrix.one_apply⟩
  change RankedSubspaceSystem.subspaceRank (⊤ : M.Sub ρ) = _
  rw [← top, rank_matrixSpan_one_eq_sum, show RankedSubspaceSystem.subspaceRank (⊤ : M.Sub Unit) = 1 from hm, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

theorem matrixFiltrationIntegrand_eq_val_sub (hm : M.totalValuation = 1) (statusFlagWeight : HasStdBasisCols v) (y : κ → M.F) (β : κ → ℝ) :
    matrixFiltrationIntegrand v y β = fun b => val ((matrixFiltrationObj statusFlagWeight y β).step b) - if b < 0 then totalValuation (M.Sub ρ) else 0 := by
  funext b
  rw [matrixFiltrationIntegrand, matrixFiltrationObj_step, subspace_lattice_rank_eq_card_mul hm]
  rfl

/-- The matrix-filtration degree equals the mean of the associated subspace filtration object. -/
theorem matrixFiltrationDegree_eq_mean (hm : M.totalValuation = 1) (statusFlagWeight : HasStdBasisCols v) (y : κ → M.F) (β : κ → ℝ) :
    matrixFiltrationDegree v y β = (matrixFiltrationObj statusFlagWeight y β).slopeMoment := by
  rw [matrixFiltrationDegree, ValuedFiltration.slope_moment_eq_integral_strict_center, matrixFiltrationIntegrand_eq_val_sub hm statusFlagWeight]

theorem matrixFiltrationObj_shift_const (statusFlagWeight : HasStdBasisCols v) (y : κ → M.F) (β : κ → ℝ) (c : ℝ) :
    matrixFiltrationObj statusFlagWeight y (fun i => β i + c) = (matrixFiltrationObj statusFlagWeight y β).translateLevels c := by
  refine ValuedFiltration.ext (funext fun b => ?_)
  rw [ValuedFiltration.step_translate_levels, matrixFiltrationObj_step, matrixFiltrationObj_step]
  congr 1
  funext i
  rw [sub_add_eq_sub_sub, sub_right_comm]

theorem matrixFiltrationObj_smul (statusFlagWeight : HasStdBasisCols v) (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    matrixFiltrationObj statusFlagWeight (fun i => ξ • y i) (fun i => ξ * β i) = ξ • matrixFiltrationObj statusFlagWeight y β := by
  refine ValuedFiltration.ext (funext fun b => ?_)
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp only [MetricCone.zero_smul_cone_point, matrixFiltrationObj_step, ValuedFiltration.zero_filtration_step, NNReal.coe_zero, zero_mul, sub_zero]
    split_ifs
    · exact matrixSpanSubspace_top_of_stdCols (M := M) statusFlagWeight
    · exact matrixSpanSubspace_bot (M := M) v
  · rw [ValuedFiltration.smul_filtration_step hξ, matrixFiltrationObj_step, matrixFiltrationObj_step]
    congr 1
    funext i
    rw [ValuedFiltration.smul_filtration_step hξ]
    congr 1
    field_simp

/-- Convex combinations of shifts are dominated pointwise by the lattice convolution of the matrix filtrations. -/
theorem matrixFiltrationObj_step_convex_le (statusFlagWeight : HasStdBasisCols v) (y : κ → M.F) (β β' : κ → ℝ) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (hst : (s : ℝ) + t = 1) (c : ℝ) : (matrixFiltrationObj statusFlagWeight y fun i => s * β i + t * β' i).step c ≤
      (s • matrixFiltrationObj statusFlagWeight y β ⊞₂ t • matrixFiltrationObj statusFlagWeight y β').step c := by
  rw [ValuedFiltration.filtration_box_step]
  refine le_iInf₂ fun c' hc' =>
    ((matrixFiltrationObj statusFlagWeight y _).anti (le_of_lt hc')).trans ((matrixFiltrationObj_step_le_iff statusFlagWeight).2 fun i => ?_)
  set w := c' - (s * β i + t * β' i) with hw
  have col : ∀ (γ : κ → ℝ) (b : ℝ), b - γ i = w →
      SubspaceSystem.Sub.localFiltrationBoxDefect (fun j => (v j i : K)) ((y i).step w) ≤ (matrixFiltrationObj statusFlagWeight y γ).step b :=
    fun γ b e => e ▸ (matrixFiltrationObj_step_le_iff statusFlagWeight).1 le_rfl i
  have e : c' - s * (w + β i) = t * (w + β' i) := by linear_combination -hw - w * hst
  refine le_iSup_of_le (s * (w + β i)) (le_inf ?_ ?_)
  · rw [ValuedFiltration.smul_filtration_step hs, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hs)]
    exact col β _ (add_sub_cancel_right w _)
  · rw [ValuedFiltration.smul_filtration_step ht, e, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 ht)]
    exact col β' _ (add_sub_cancel_right w _)

end Shukta
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.MatrixFiltration
universe u

/-- Convergence of interval integrals of antitone functions implies pointwise convergence at continuity points of the limit. -/
theorem tendsto_zero_of_intervalIntegral_anti {I : Type*} {l : Filter I} {g : I → ℝ → ℝ} {G : ℝ → ℝ} (hg : ∀ i, Antitone (g i))
    (hG : Antitone G) (cont : ContinuousAt G 0)
    (h : ∀ a b, Tendsto (fun i => ∫ t in a..b, g i t) l (𝓝 (∫ t in a..b, G t))) :
    Tendsto (fun i => g i 0) l (𝓝 (G 0)) := by
  refine tendsto_order.2 ⟨fun w hw => ?_, fun u hu => ?_⟩
  ·
    obtain ⟨δ, hGδ, hδ : 0 < δ⟩ := ((cont.eventually (lt_mem_nhds hw)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin |>.exists
    have lo := intervalIntegral.integral_mono_on (μ := volume) hδ.le intervalIntegrable_const hG.intervalIntegrable
      fun t ht => hG ht.2
    filter_upwards [(h 0 δ).eventually (lt_mem_nhds ((mul_lt_mul_of_pos_left hGδ hδ).trans_le (by simpa using lo)))]
      with i hi
    have := intervalIntegral.integral_mono_on (μ := volume) hδ.le (hg i).intervalIntegrable intervalIntegrable_const
      fun t ht => hg i ht.1
    exact lt_of_mul_lt_mul_left (hi.trans_le (by simpa using this)) hδ.le
  ·
    obtain ⟨δ, hGδ, hδ : δ < 0⟩ := ((cont.eventually (gt_mem_nhds hu)).filter_mono
      (nhdsWithin_le_nhds (s := Iio 0))).and self_mem_nhdsWithin |>.exists
    have up := intervalIntegral.integral_mono_on (μ := volume) hδ.le hG.intervalIntegrable intervalIntegrable_const
      fun t ht => hG ht.1
    filter_upwards [(h δ 0).eventually (gt_mem_nhds ((by simpa using up : _ ≤ -δ * G δ).trans_lt
      (mul_lt_mul_of_pos_left hGδ (neg_pos.2 hδ))))] with i hi
    have := intervalIntegral.integral_mono_on (μ := volume) hδ.le intervalIntegrable_const (hg i).intervalIntegrable
      fun t ht => hg i ht.2
    exact lt_of_mul_lt_mul_left ((by simpa using this : -δ * g i 0 ≤ _).trans_lt hi) (neg_pos.2 hδ).le

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

/-- Rank of the matrix-span subspace at a given real level for shifted unit filtrations. -/
def matrixFiltrationRank (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) : ℝ :=
  RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun i => (y i).step (b - β i))

omit [Fintype κ] in
theorem matrixFiltrationRank_antitone (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : Antitone (matrixFiltrationRank v y β) := fun _ _ h =>
  subspace_rank_mono (matrixSpanSubspace_mono v fun i => (y i).anti (sub_le_sub_right h _))

theorem matrixFiltrationRank_continuousAt (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) {b : ℝ}
    (h : ∀ i, ContinuousAt (fun c => val ((y i).step c)) (b - β i)) : ContinuousAt (matrixFiltrationRank v y β) b := by
  have key : ∀ c, |matrixFiltrationRank v y β c - matrixFiltrationRank v y β b| ≤ ∑ i, |val ((y i).step (c - β i)) - val ((y i).step (b - β i))| := by
    intro c
    rcases le_total c b with hc | hc
    · rw [abs_of_nonneg (sub_nonneg.2 (matrixFiltrationRank_antitone v y β hc))]
      exact (rank_matrixSpan_sub_le_of_le v _ _ fun i => (y i).anti (sub_le_sub_right hc _)).trans
        (Finset.sum_le_sum fun i _ => le_abs_self _)
    · rw [abs_of_nonpos (sub_nonpos.2 (matrixFiltrationRank_antitone v y β hc)), neg_sub]
      exact (rank_matrixSpan_sub_le_of_le v _ _ fun i => (y i).anti (sub_le_sub_right hc _)).trans
        (Finset.sum_le_sum fun i _ => (le_abs_self _).trans (abs_sub_comm _ _).le)
  have lim := tendsto_finsetSum Finset.univ fun i _ =>
    (((h i).tendsto.comp ((continuous_sub_right (β i)).tendsto b)).sub_const (val ((y i).step (b - β i)))).abs
  simp only [sub_self, abs_zero, Finset.sum_const_zero] at lim
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun c => (Real.norm_eq_abs _).trans_le (key c)) lim

variable [DecidableEq ρ]

omit [Fintype ρ] [Fintype κ] in
theorem hasStdBasisCols_fromCols_one (v : Matrix ρ κ ℤ) : HasStdBasisCols (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) := fun j =>
  ⟨.inr j, fun j' => by rw [Matrix.fromCols_apply_inr, Matrix.one_apply]⟩

omit [Fintype κ] in
theorem matrixFiltrationRank_fromCols_one (hm : M.totalValuation = 1) (v : Matrix ρ κ ℤ) {y : κ ⊕ ρ → M.F} (hy : ∀ j, y (.inr j) = 0)
    (β : κ → ℝ) (φ b : ℝ) : matrixFiltrationRank (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => φ) b =
      if b ≤ φ then (Fintype.card ρ : ℝ) else matrixFiltrationRank v (fun i => y (.inl i)) β b := by
  simp only [matrixFiltrationRank, matrixSpanSubspace_fromCols, Sum.elim_inl, Sum.elim_inr, hy, ValuedFiltration.zero_filtration_step, sub_nonpos]
  split_ifs with h
  · rw [matrixSpanSubspace_eq_top_of_cols (U := fun _ => ⊤) fun j => ⟨j, rfl, fun j' => Matrix.one_apply⟩, sup_top_eq,
      RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, hm, mul_one]
  · rw [show matrixSpanSubspace (M := M) (1 : Matrix ρ ρ ℤ) (fun _ => ⊥) = ⊥ from matrixSpanSubspace_bot _, sup_bot_eq]

/-- Expresses the interval integral of the matrix-filtration rank via a difference of augmented matrix-filtration degrees. -/
theorem intervalIntegral_matrixFiltrationRank (hm : M.totalValuation = 1) (v : Matrix ρ κ ℤ) {y : κ ⊕ ρ → M.F} (hy : ∀ j, y (.inr j) = 0)
    (β : κ → ℝ) (a b : ℝ) : ∫ t in a..b, matrixFiltrationRank v (fun i => y (.inl i)) β t = (b - a) * Fintype.card ρ -
      (matrixFiltrationDegree (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => b) -
        matrixFiltrationDegree (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => a)) := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, this b a (le_of_not_ge hab)]; ring
  have int : ∀ φ, Integrable (matrixFiltrationIntegrand (Matrix.fromCols v 1) y (Sum.elim β fun _ => φ)) := fun φ => by
    rw [matrixFiltrationIntegrand_eq_val_sub hm (hasStdBasisCols_fromCols_one v)]; exact ValuedFiltration.integrable_val_step_sub_strict_baseline _
  have e : ∀ t, matrixFiltrationIntegrand (Matrix.fromCols v 1) y (Sum.elim β fun _ => b) t - matrixFiltrationIntegrand (Matrix.fromCols v 1) y
      (Sum.elim β fun _ => a) t = (Ioc a b).indicator (fun t => Fintype.card ρ - matrixFiltrationRank v (fun i => y (.inl i)) β t) t := by
    intro t
    show matrixFiltrationRank _ y _ t - _ - (matrixFiltrationRank _ y _ t - _) = _
    rw [matrixFiltrationRank_fromCols_one hm v hy, matrixFiltrationRank_fromCols_one hm v hy]
    rcases le_or_gt t a with hThresholdCase | hThresholdCase
    · rw [ite_eq_left hThresholdCase, ite_eq_left (hThresholdCase.trans hab), indicator_of_notMem fun h => h.1.not_ge hThresholdCase]; ring
    rcases le_or_gt t b with hLimitUpperCondition | hLimitUpperCondition
    · rw [ite_eq_right hThresholdCase.not_ge, ite_eq_left hLimitUpperCondition, indicator_of_mem (show t ∈ Ioc a b from ⟨hThresholdCase, hLimitUpperCondition⟩)]; ring
    · rw [ite_eq_right hThresholdCase.not_ge, ite_eq_right hLimitUpperCondition.not_ge, indicator_of_notMem fun h => h.2.not_gt hLimitUpperCondition]; ring
  rw [matrixFiltrationDegree, matrixFiltrationDegree, ← integral_sub (int b) (int a), integral_congr_ae (.of_forall e), integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_sub intervalIntegrable_const
    (matrixFiltrationRank_antitone _ _ _).intervalIntegrable, intervalIntegral.integral_const, smul_eq_mul]
  ring

end Shukta.MatrixFiltration
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space MatrixFiltration
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem integralDegreeFunctional_eq_degree {N : Type} [AlphabetFamily N] [DecidableEq N] (F : IndexedPartitionFiltration N → M.F) (s : FiltrationMatrixInput N ρ κ) :
    integralDegreeFunctional F s = matrixFiltrationDegree s.v (fun i => F (s.x i)) s.β := by
  have e : Fintype.ofFinite ρ = ‹Fintype ρ› := Subsingleton.elim _ _
  unfold integralDegreeFunctional
  rw [dif_pos (Finite.of_fintype ρ), e]
  rfl

private theorem boxDefect_unit_one_eq_self (U : M.Sub Unit) : SubspaceSystem.Sub.localFiltrationBoxDefect (fun _ : Unit => (1 : K)) U = U :=
  Subtype.ext <| Submodule.ext fun x => by
    rw [SubspaceSystem.Sub.mem_subspace_vector_image]
    refine ⟨fun ⟨w, hw, e⟩ => ?_, fun h => ⟨x (), h, funext fun _ => (one_smul _ _).symm⟩⟩
    rw [e]; simpa using hw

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
    rw [matrixFiltrationDegree, matrixFiltrationDegree, ← integral_sub (matrixFiltrationIntegrand_integrable hm statusFlagWeight z 0) (matrixFiltrationIntegrand_integrable hm statusFlagWeight z' 0)]
    calc _ ≤ ∫ b, ∑ i, ContinuousValuedLattice.rel ((z i).step b) ((z' i).step b) :=
          integral_mono ((matrixFiltrationIntegrand_integrable hm statusFlagWeight z 0).sub (matrixFiltrationIntegrand_integrable hm statusFlagWeight z' 0))
            (integrable_finsetSum _ int) fun b => by
              simpa [matrixFiltrationIntegrand] using
                rank_matrixSpan_sub_le_sum_rel v (fun i => (z i).step b) fun i => (z' i).step b
      _ = ∑ i, ∫ b, ContinuousValuedLattice.rel ((z i).step b) ((z' i).step b) := integral_finsetSum _ int
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
          ValuedFiltration.integral_rel_le_dist_of_val_one (RankedSubspaceSystem.total_valuation_eq_total_mass.trans hm) (z i) (z' i)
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
  have := ValuedFiltration.slope_moment_le_of_step_le
    (matrixFiltrationObj_step_convex_le statusFlagWeight y β β' (by exact_mod_cast hs.ne') (by exact_mod_cast ht.ne') hst)
  rwa [ValuedFiltration.slope_moment_box_add, ValuedFiltration.slope_moment_smul, ValuedFiltration.slope_moment_smul, ← matrixFiltrationDegree_eq_mean hm statusFlagWeight, ← matrixFiltrationDegree_eq_mean hm statusFlagWeight,
    ← matrixFiltrationDegree_eq_mean hm statusFlagWeight] at this
end

/-- Two-column matrix-filtration degree equals the expectation of the shifted maximum under the joint filtration measure. -/
theorem matrixFiltrationDegree_pair_eq_max (hm : M.totalValuation = 1) (y y' : M.F) (ϑ : ℝ) :
    matrixFiltrationDegree (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ∫ p, max p.1 (p.2 + ϑ) ∂ValuedFiltration.jointSlopeMeasure y y' := by
  have statusFlagWeight : HasStdBasisCols (ρ := Unit) (κ := Bool) fun _ _ => 1 := fun _ => ⟨true, fun _ => by simp⟩
  set J := matrixFiltrationObj statusFlagWeight (fun b => if b then y' else y) fun b => if b then ϑ else 0
  have hw : ∀ b, J.step b = y.step b ⊔ y'.step (b - ϑ) := fun b => by
    refine (matrixFiltrationObj_step statusFlagWeight _ _ b).trans ?_
    simp [matrixSpanSubspace, iSup_bool_eq, boxDefect_unit_one_eq_self, sup_comm]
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
      RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun k => (a k).elim ⊤ (filtrationStepFamily w)) =
      matrixFiltrationRank v (fun k => (a' k).elim 0 w) β 0 := fun w => by
    unfold matrixFiltrationRank
    congr 2
    funext k
    simp only [a', β]
    cases a k <;> simp [filtrationStepFamily, ValuedFiltration.zero_filtration_step]
  have hI : ∀ {L : RankedSubspaceSystem.{u} K} (hL : L.totalValuation = 1) (w : A → L.F) (s t : ℝ),
      ∫ r in s..t, matrixFiltrationRank v (fun k => (a' k).elim 0 w) β r = (t - s) * Fintype.card ρ -
        (matrixFiltrationDegree (Matrix.fromCols v 1) (fun k => (Sum.elim a' (fun _ : ρ => none) k).elim 0 w)
                 (Sum.elim β fun _ => t) -
          matrixFiltrationDegree (Matrix.fromCols v 1) (fun k => (Sum.elim a' (fun _ : ρ => none) k).elim 0 w)
            (Sum.elim β fun _ => s)) :=
    fun hL w s t => intervalIntegral_matrixFiltrationRank (y := fun k => (Sum.elim a' (fun _ : ρ => none) k).elim 0 w)
      hL v (fun _ => rfl) β s t
  simp only [e0]
  refine tendsto_zero_of_intervalIntegral_anti (g := fun i => matrixFiltrationRank v (fun k => (a' k).elim 0 (y i)) β)
    (G := matrixFiltrationRank v (fun k => (a' k).elim 0 z) β) (fun i => matrixFiltrationRank_antitone _ _ _) (matrixFiltrationRank_antitone _ _ _)
    (matrixFiltrationRank_continuousAt _ _ _ fun k => ?_) fun s t => ?_
  · simp only [a', β]
    cases a k with
    | none =>
      refine ContinuousAt.congr (f := fun _ => val (⊤ : N.Sub Unit)) continuousAt_const ?_
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) - 1 < 0 by norm_num)] with c hc
      simp [ValuedFiltration.zero_filtration_step, (Set.mem_Iio.1 hc).le]
    | some p => simpa using ValuedFiltration.continuousAt_val_step_of_no_atom (z p.1) (hAtomlessLaw p.1 p.2)
  · simp only [hI (hM _), hI hN]
    have hu := hasStdBasisCols_fromCols_one (ρ := ρ) v
    exact ((h _ _ _ hu).sub (h _ _ _ hu)).const_sub _

section Laws
variable {N : Type} [AlphabetFamily N] [DecidableEq N] {M : RankedSubspaceSystem.{u} ℚ} (hm : M.totalValuation = 1) (Q : IndexedPartitionFiltration N → Prop)
  (F : IndexedPartitionFiltration N → M.F)
include hm

omit hm [Fintype κ] [DecidableEq N] in
private theorem matrixFiltrationIntegrand_block_diff {ρ' κ' : Type} [Fintype ρ'] (t : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℤ) (s : FiltrationMatrixInput N ρ κ)
    (s' : FiltrationMatrixInput N ρ' κ') (b : ℝ) : matrixFiltrationIntegrand t (fun i => F (Sum.elim s.x s'.x i)) (Sum.elim s.β s'.β) b =
      matrixFiltrationIntegrand s.v (fun i => F (s.x i)) s.β b + matrixFiltrationIntegrand s'.v (fun i => F (s'.x i)) s'.β b +
        (RankedSubspaceSystem.subspaceRank (matrixSpanSubspace t fun i => (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)) -
          (RankedSubspaceSystem.subspaceRank (matrixSpanSubspace s.v fun i => (F (s.x i)).step (b - s.β i)) +
            RankedSubspaceSystem.subspaceRank (matrixSpanSubspace s'.v fun i => (F (s'.x i)).step (b - s'.β i)))) := by
  simp only [matrixFiltrationIntegrand, Fintype.card_sum, Nat.cast_add]
  split_ifs <;> ring

/-- The integral degree functional is additive on block-diagonal joins of admissible inputs. -/
theorem integralDegree_joinVal_eq_add {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : FiltrationMatrixInput N ρ κ)
    (s' : FiltrationMatrixInput N ρ' κ') (h : s.IsAdmissibleInput Q) (h' : s'.IsAdmissibleInput Q) :
    integralDegreeFunctional F (s.joinVal s') = integralDegreeFunctional F s + integralDegreeFunctional F s' := by
  simp only [integralDegreeFunctional_eq_degree, FiltrationMatrixInput.joinVal, FiltrationMatrixInput.initialIndicatorProfile, matrixFiltrationDegree]
  rw [← integral_add (matrixFiltrationIntegrand_integrable hm h.2 _ _) (matrixFiltrationIntegrand_integrable hm h'.2 _ _)]
  congr 1; funext b
  rw [matrixFiltrationIntegrand_block_diff, rank_matrixSpan_fromBlocks_diag]
  simp
/-- Monotonicity of the integral degree functional under unimodular left equivalence and right matrix factorization. -/
theorem integralDegree_mono_of_factor {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : FiltrationMatrixInput N ρ κ)
    (s' : FiltrationMatrixInput N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ) (q : Matrix κ κ' ℤ) (h : s.IsAdmissibleInput Q)
    (h' : s'.IsAdmissibleInput Q) (e : p * p' = 1) (e' : p' * p = 1) (statusFlagWeight : s'.v = p * s.v * q)
    (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) : integralDegreeFunctional F s' ≤ integralDegreeFunctional F s := by
  have hc : Fintype.card ρ' = Fintype.card ρ := by
    simpa using (LinearEquiv.ofLinear (Matrix.toLin' p') (Matrix.toLin' p)
      (by rw [← Matrix.toLin'_mul, e', Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, e, Matrix.toLin'_one])).finrank_eq
  have hp : castIntMatrix ℚ p' * castIntMatrix ℚ p = 1 := (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans
    (by rw [e']; exact Matrix.map_one _ (map_zero _) (map_one _))
  rw [integralDegreeFunctional_eq_degree, integralDegreeFunctional_eq_degree]
  refine integral_mono (matrixFiltrationIntegrand_integrable hm h'.2 _ _) (matrixFiltrationIntegrand_integrable hm h.2 _ _) fun b => ?_
  simp only [matrixFiltrationIntegrand, hc]
  refine sub_le_sub_right ?_ _
  rw [statusFlagWeight, Matrix.mul_assoc, ← matrixSpanSubspace_map_cast, rank_map_eq_of_left_inv hp]
  refine subspace_rank_mono (matrixSpanSubspace_mul_le _ _ fun i i' hSideCondition => ?_)
  obtain ⟨hx, hβ⟩ := hq i i' hSideCondition
  rw [hx]; exact (F _).anti (by linarith)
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
  simp only [Sum.elim_inl, Sum.elim_inr] at this
  simp only [matrixFiltrationIntegrand_block_diff]
  linarith
theorem integralDegree_shift_const [DecidableEq ρ] (s : FiltrationMatrixInput N ρ κ) (c : ℝ) (h : s.IsAdmissibleInput Q) :
    integralDegreeFunctional F (s.withShifts fun i => s.β i + c) = integralDegreeFunctional F s + Fintype.card ρ * c := by
  have statusFlagWeight : HasStdBasisCols s.v := h.2
  rw [integralDegreeFunctional_eq_degree, integralDegreeFunctional_eq_degree]
  simp only [FiltrationMatrixInput.withShifts]
  rw [matrixFiltrationDegree_eq_mean hm statusFlagWeight, matrixFiltrationDegree_eq_mean hm statusFlagWeight, matrixFiltrationObj_shift_const, ValuedFiltration.slope_moment_translate, RankedSubspaceSystem.subspace_lattice_rank_eq_card_mul, hm]
  ring
theorem integralDegree_scaleCol_zero_shift [DecidableEq κ] (s : FiltrationMatrixInput N ρ κ) (i : κ) (q : ℤ) (hq : q ≠ 0) :
    integralDegreeFunctional F (s.scaleColAndShift i q 0) = integralDegreeFunctional F s := by
  have e : ∀ U : κ → M.Sub Unit, matrixSpanSubspace (s.scaleColAndShift i q 0).v U = matrixSpanSubspace s.v U := fun U => by
    unfold matrixSpanSubspace
    refine iSup_congr fun k => ?_
    by_cases hk : k = i
    · subst hk
      simpa [FiltrationMatrixInput.scaleColAndShift] using boxDefect_scale_eq_of_ne_zero (Int.cast_ne_zero.2 hq) (fun j => (s.v j k : ℚ)) (U k)
    · simp [FiltrationMatrixInput.scaleColAndShift, hk]
  simp only [integralDegreeFunctional_eq_degree, matrixFiltrationDegree, matrixFiltrationIntegrand, e]
  simp [FiltrationMatrixInput.scaleColAndShift]
end Laws

end Shukta
end
end
end
