module

public import RankedSubspace.ClosedCorrespondence
public import Valuation.Local.ShiftProfileRealization
public import Valuation.Local.Saturation
public import RankedSubspace.GradedSubquotients
public import Ultraproduct.RankedSystems
import Filtration.Partition.EntropyInputs

/-! Embeds regular shifted lattices in closed systems and lifts their unit interval subquotients over the integers, rationals, and prime fields. -/

section
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false
universe u

private theorem ClosedSubspaceSystem.closed_system_origin_mem_closed {C : ClosedSubspaceSystem} : C.o ∈ C.C Unit := subspace_pow_unit_eq C.o ▸ base_pow_mem_closed (T := C) (ι := Unit)

open SubspaceSystem ShiftedLatticeCompletion in
private theorem matrix_sup_join_const_absorb_pow {M : SubspaceSystem.{0} ℤ} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    v (U : κ → M.Sub Unit) {W Z} (h : W.pow ρ ≤ Z) :
    (Sub.matrixSupSubspace v fun i ↦ U i ⊔ W) ⊔ Z = Sub.matrixSupSubspace v U ⊔ Z := by
  have : (Sub.matrixSupSubspace v fun _ ↦ W) ≤ W.pow ρ := Finset.sup_le fun i _ ↦ vector_image_le_coordinate_pow _ _
  rw [matrix_sup_sup_compat, sup_assoc, sup_eq_right.2 (this.trans h)]

namespace AbstractShiftProfile
variable {T : Type} [Preorder T] (τ : AbstractShiftProfile T)

open ShiftedLatticeCompletion ClosedSubspaceSystem
theorem nonempty_profile_realization : Nonempty τ.Real := by
  obtain ⟨P⟩ := τ.nonempty_lattice_realization
  obtain ⟨r⟩ := scalar_extension_comparison (base_tower_antitone (N := P.N))
  obtain ⟨C, e⟩ : Σ C : ClosedSubspaceSystem, P.N.ShiftedSystemIso C.toShiftedLatticeSystem := ⟨closeGeneratedSubspaces r P.prime_gap_nonneg_on_test_tensors, normalizationIso r _⟩
  have hp φ ι [Fintype ι] : e.ClosedCorrespondence (P.N.shiftedBasePow φ ι) (C.approx_tensor_pow φ (C.o.pow ι)) :=
    ⟨_, (e.closed_correspondence_shifted_base φ).2.trans (C.shift_eq_lattice_shift_neg φ ⟨_, C.base_pow_mem_lattice ι⟩).symm⟩
  have hc l (n : ℕ) : e.ClosedCorrespondence (P.U l ⊔ P.N.shiftedBasePow n Unit) (e.e Unit ⟨_, P.gen.1 (l, n)⟩).1 := ⟨_, rfl⟩
  choose V hV hL using fun l ↦ C.limit _ (fun n ↦ (hc l n).stepBoxUnion_mem_sublattice) fun n ↦ (hc l n).eq_of_same_limit_data (by
    have := (hc l (n + 1)).join_closed (hp n Unit)
    rwa [sup_assoc, sup_eq_right.2 (shifted_base_pow_antitone (ι := Unit) (by simp))] at this)
  have hT l φ : e.ClosedCorrespondence (P.U l ⊔ P.N.shiftedBasePow φ Unit) (V l ⊔ C.approx_tensor_pow φ (C.o.pow Unit)) := by
    have hn := Nat.le_ceil φ
    have := (hc l ⌈φ⌉₊).join_closed (hp φ Unit)
    rwa [sup_assoc, sup_eq_right.2 (shifted_base_pow_antitone hn), ← hL, sup_assoc, sup_eq_right.2 (shift_anti_closed hn base_pow_mem_closed)] at this
  refine ⟨⟨C, V, hV, fun l l' hl ↦ le_of_forall_le_nat_truncate (hV l) (hV l') fun n ↦ le_sup_left.trans ((hT l n).mono (hT l' n) (sup_le_sup_right (P.mono hl) _)),
    (ClosedSystemBasic.eq_of_forall_truncateAtLevel_eq (hV _) (C.shift_mem_closed 0 _ base_pow_mem_closed) fun φ ↦ (hT _ φ).eq_of_same_limit_data ?_).trans
      ((shift_zero_closed base_pow_mem_closed).trans (subspace_pow_unit_eq C.o)),
    fun ϑ l ↦ ClosedSystemBasic.eq_of_forall_truncateAtLevel_eq (hV _) (C.shift_mem_closed _ _ (hV l)) fun n ↦ (hT _ n).eq_of_same_limit_data ?_, e.gen (fun p ↦ hT p.1 p.2) P.gen, fun φ ρ κ _ _ v l ↦ ?_⟩⟩
  · have ho : P.U τ.o = P.N.shiftedBasePow 0 Unit := by
      rw [← P.eval_base_eq 0, neg_zero]
      exact le_antisymm (P.mono (τ.le_shift_of_nonneg2 0 le_rfl _)) (P.mono (τ.shift_zero_le _))
    rw [ho]
    exact (hp 0 Unit).join_closed (hp φ Unit)
  · have h2 := C.shift_eq_lattice_shift_neg (-ϑ) ⟨_, (hT l (n + ϑ)).stepBoxUnion_mem_sublattice⟩
    rw [neg_neg] at h2
    have := (hT l (n + ϑ)).shift ϑ
    rwa [P.shift ϑ (n + ϑ) l, ← h2, add_sub_cancel_right, ← sub_neg_eq_add, ← C.shift_sup_base_eq _ _ _ (hV l)] at this
  · have hW : (C.approx_tensor_pow φ (C.o.pow Unit)).pow ρ ≤ C.approx_tensor_pow φ (C.o.pow ρ) := by
      simp [shift_pow_closed φ closed_system_origin_mem_closed, subspace_pow_unit_eq]
    have key := (hp φ ρ).matrix_sup_sup_compat v fun i ↦ hT (l i) φ
    rw [matrix_sup_join_const_absorb_pow v _ (shifted_base_pow_unit_pow (N := P.N) φ).le, matrix_sup_join_const_absorb_pow v _ hW] at key
    exact key.integerMatrixDegreeDefect.trans (P.value φ v l)

end AbstractShiftProfile

open SubspaceSystem SubspaceSystem.Sub ClosedSubspaceSystem CompleteRelativeRankSystem RankedSubquotientCalculus

namespace ShiftedIntervalQuotient
variable {T : ClosedSubspaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev low (T : ClosedSubspaceSystem) ι [Fintype ι] : T.Sub ι := T.approx_tensor_pow 1 (T.o.pow ι)

theorem lower_level_le : low T ι ≤ T.o.pow ι := T.shift_le_self_of_nonneg 1 zero_le_one _ base_pow_mem_closed
theorem lower_interval_pow_eq : low T ι = (T.approx_tensor_pow 1 T.o).pow ι := shift_pow_closed 1 closed_system_origin_mem_closed
theorem map_lower_interval_le (t : Matrix κ ι ℤ) : (low T ι).map t ≤ low T κ := ClosedSystemBasic.map_shift_base_pow_le 1 t
theorem lower_interval_direct_sum : low T (ι ⊕ κ) = (low T ι).degree_direct_sum_of_generated (low T κ) := by
  simp [lower_interval_pow_eq, Sub.subspace_pow_sum]
theorem rel_lower_interval_ne_top {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.rel S (low T ι) ≠ ∞ :=
  SaturationCalculus.rel_le_base_shift_ne_top ho zero_le_one
theorem map_le_base_pow_of_le t {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : S.map t ≤ T.o.pow κ :=
  SaturationCalculus.map_le_base_pow_of_le t ho
theorem direct_sum_le_base_pow {S : T.Sub ι} {B : T.Sub κ} (ho : S ≤ T.o.pow ι) (ho' : B ≤ T.o.pow κ) :
    S.degree_direct_sum_of_generated B ≤ T.o.pow (ι ⊕ κ) :=
  (generated_direct_sum_mono ho ho').trans_eq (Sub.subspace_pow_sum _).symm
theorem truncateAtLevel_mem_lattice_of_closed {S : T.Sub ι} (hS : S ∈ T.C ι) : T.truncateAtLevel 1 S ∈ T.C ι := (T.C ι).sup_mem hS (SaturationCalculus.shift_base_pow_mem_closed 1)
theorem truncate_one_le_base_pow {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.truncateAtLevel 1 S ≤ T.o.pow ι := sup_le ho lower_level_le
theorem truncate_one_eq_of_lower_le {S : T.Sub ι} (h : low T ι ≤ S) : T.truncateAtLevel 1 S = S := sup_eq_left.2 h

structure Lift (T : ClosedSubspaceSystem) (R : Type) [CommRing R] where
  M : RankedSubspaceSystem.{0} R
  above : ∀ {ι : Type} [Fintype ι], M.Sub ι ↪o T.Sub ι
  range : ∀ {ι} [Fintype ι] (S : T.Sub ι), (∃ X, above X = S) ↔ S ∈ T.C ι ∧ low T ι ≤ S ∧ S ≤ T.o.pow ι
  subspaceRank : ∀ {ι} [Fintype ι] (X : M.Sub ι), RankedSubspaceSystem.subspaceRank X = T.endomorphismRank (above X)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub ι),
    above (X.map (castIntMatrix R t)) = (above X).map t ⊔ low T κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub κ),
    above (X.pullbackTensorValuation (castIntMatrix R t)) = (above X).pullbackTensorValuation t ⊓ T.o.pow ι

namespace Lift
variable {R : Type} [CommRing R] (l : Lift T R)

theorem stepBoxUnion_mem_sublattice X : l.above X ∈ T.C ι := ((l.range _).1 ⟨X, rfl⟩).1
theorem lower_level_le (X : l.M.Sub ι) : low T ι ≤ l.above X := ((l.range _).1 ⟨X, rfl⟩).2.1
theorem local_lift_le_base_pow X : l.above X ≤ T.o.pow ι := ((l.range _).1 ⟨X, rfl⟩).2.2
theorem lift_top_eq_upper_product : l.above (⊤ : l.M.Sub ι) = T.o.pow ι := by
  obtain ⟨X, e⟩ := (l.range (T.o.pow ι)).2 ⟨base_pow_mem_closed, ShiftedIntervalQuotient.lower_level_le, le_rfl⟩
  refine (l.local_lift_le_base_pow ⊤).antisymm ?_
  rw [← e]
  simp
theorem lifted_subspace_sup (X Y : l.M.Sub ι) : l.above (X ⊔ Y) = l.above X ⊔ l.above Y := by
  obtain ⟨Z, e⟩ := (l.range _).2 ⟨(T.C ι).sup_mem (l.stepBoxUnion_mem_sublattice X) (l.stepBoxUnion_mem_sublattice Y), le_sup_of_le_left (l.lower_level_le X),
    sup_le (l.local_lift_le_base_pow X) (l.local_lift_le_base_pow Y)⟩
  exact le_antisymm (e ▸ l.above.monotone (sup_le (l.above.le_iff_le.1 (e ▸ le_sup_left)) (l.above.le_iff_le.1 (e ▸ le_sup_right)))) (l.above.monotone.le_map_sup X Y)
theorem lifted_subspace_inf (X Y : l.M.Sub ι) : l.above (X ⊓ Y) = l.above X ⊓ l.above Y := by
  obtain ⟨Z, e⟩ := (l.range _).2 ⟨(T.C ι).inf_mem (l.stepBoxUnion_mem_sublattice X) (l.stepBoxUnion_mem_sublattice Y), le_inf (l.lower_level_le X) (l.lower_level_le Y),
    inf_le_of_left_le (l.local_lift_le_base_pow X)⟩
  exact le_antisymm (l.above.monotone.map_inf_le X Y) (e ▸ l.above.monotone (le_inf (l.above.le_iff_le.1 (e ▸ inf_le_left)) (l.above.le_iff_le.1 (e ▸ inf_le_right))))
theorem interval_lift_direct_sum X (Y : l.M.Sub κ) :
    l.above (X.degree_direct_sum_of_generated Y : l.M.Sub (ι ⊕ κ)) = (l.above X).degree_direct_sum_of_generated (l.above Y) := by
  have hs : ∀ {α β : Type} (f : α → β), castIntMatrix R (reindexMatrix ℤ f) = reindexMatrix R f := fun f ↦ reindex_matrix_map (Int.castRingHom R) f
  rw [subspace_direct_sum_eq_inf_pullbacks, ← hs, ← hs, l.lifted_subspace_inf, l.comap, l.comap, inf_inf_inf_comm, inf_idem, ← subspace_direct_sum_eq_inf_pullbacks,
    inf_eq_left.2 (direct_sum_le_base_pow (l.local_lift_le_base_pow X) (l.local_lift_le_base_pow Y))]
theorem totalValuation : l.M.totalValuation = 1 := by
  simp [RankedSubspaceSystem.totalValuation, l.subspaceRank, l.lift_top_eq_upper_product, isSaturated_base_pow_and_rank.2]

/-- Transfers an integral interval lift along a rank-preserving scalar equivalence. -/
def intervalLiftOfScalarEquivalence (l : Lift T ℤ) {N : RankedSubspaceSystem.{0} R} (B : RankedSubspaceSystem.RankedScalarEquivalence l.M N) : Lift T R where
  M := N
  above := (B.app _).symm.toOrderEmbedding.trans l.above
  range S := by
    rw [← l.range S]
    exact ((B.app _).symm.surjective.exists (p := (l.above · = S))).symm
  subspaceRank X := by simpa using (B.rank_app_eq _ ((B.app _).symm X)).trans (l.subspaceRank _)
  map t X := by
    obtain ⟨X, rfl⟩ := (B.app _).surjective X
    exact (congrArg _ (B.app_map_eq (castIntMatrix ℤ t) X).symm).trans (by simp [l.map])
  comap t X := by
    obtain ⟨X, rfl⟩ := (B.app _).surjective X
    exact (congrArg _ (B.app_pullback_eq (castIntMatrix ℤ t) X).symm).trans (by simp [l.comap])
end Lift

theorem unit_shift_origin_le_origin : T.approx_tensor_pow 1 T.o ≤ T.o := T.shift_le_self_of_nonneg 1 zero_le_one _ closed_system_origin_mem_closed
theorem rel_closed_base_pow_ne_top : T.rel T.o (T.approx_tensor_pow 1 T.o) ≠ ∞ := by
  simpa [lower_interval_pow_eq, ClosedSubspaceSystem.subspace_pow_unit_eq] using rel_lower_interval_ne_top (T := T) (ι := Unit) le_rfl

/-- The ranked subquotient between the base and its unit shift, carrying the integer scalar action. -/
abbrev unitIntervalQuotient (T : ClosedSubspaceSystem) := T.toCompleteRelativeRankSystem.subquotientSystem T.o (T.approx_tensor_pow 1 T.o) unit_shift_origin_le_origin rel_closed_base_pow_ne_top

/-- The order embedding that lifts a subspace of the unit interval quotient to the ambient system. -/
def subquotientLiftEmbedding : (unitIntervalQuotient T).Sub ι ↪o T.Sub ι :=
  OrderEmbedding.ofMapLEIff (fun X ↦ (up ι).symm (lift X)) fun _ _ ↦
    (up ι).symm.le_iff_le.trans ranked_lift_le_iff

theorem subquotient_lift_up_eq (X : (unitIntervalQuotient T).Sub ι) : up ι (subquotientLiftEmbedding X) = lift X :=
  (up ι).apply_symm_apply _
theorem subquotient_lift_embedding_bot : subquotientLiftEmbedding (⊥ : (unitIntervalQuotient T).Sub ι) = low T ι := by
  simp [subquotientLiftEmbedding, ranked_lift_bot, lower_interval_pow_eq, ← insert_unit_coordinate_pow]
theorem subquotient_lift_map_eq (t : Matrix κ ι ℤ) X :
    subquotientLiftEmbedding (X.map t : (unitIntervalQuotient T).Sub κ) = (subquotientLiftEmbedding X).map t ⊔ low T κ :=
  (up κ).injective (by
    rw [subquotient_lift_up_eq, ranked_lift_matrix_map, OrderIso.map_sup, insert_unit_coordinate_matrix_map, subquotient_lift_up_eq, lower_interval_pow_eq, insert_unit_coordinate_pow])
theorem subquotient_lift_embedding_comap (t : Matrix κ ι ℤ) X :
    subquotientLiftEmbedding (X.pullbackTensorValuation t : (unitIntervalQuotient T).Sub ι) = (subquotientLiftEmbedding X).pullbackTensorValuation t ⊓ T.o.pow ι :=
  (up ι).injective (by
    rw [subquotient_lift_up_eq, ranked_lift_matrix_comap, OrderIso.map_inf, insert_unit_coordinate_matrix_comap, subquotient_lift_up_eq, insert_unit_coordinate_pow])
theorem subquotient_lift_rel_eq (X Y : (unitIntervalQuotient T).Sub ι) : T.rel (subquotientLiftEmbedding X) (subquotientLiftEmbedding Y) = (unitIntervalQuotient T).rel X Y := by
  rw [subquotient_rel_eq_lift_rel, ← subquotient_lift_up_eq, ← subquotient_lift_up_eq, rel_insert_unit_coordinate T.toRelativeRankSubspaceSystem]

open ContinuousValuedLattice in
/-- The unit interval subquotient admits a lift over the integers. -/
theorem nonempty_integral_realization (T : ClosedSubspaceSystem) : Nonempty (Lift T ℤ) := by
  let h : IsClosedSubspaceFamily (M := (unitIntervalQuotient T).toSubspaceSystem) fun ι _ ↦ {X | subquotientLiftEmbedding X ∈ T.C ι} := {
    bot _ _ := by simp [subquotient_lift_embedding_bot, SaturationCalculus.shift_base_pow_mem_closed 1]
    inf hA hB := by simp_all [subquotientLiftEmbedding, ranked_lift_inf, Sublattice.inf_mem]
    sup hA hB := by simp_all [subquotientLiftEmbedding, ranked_lift_sup, Sublattice.sup_mem]
    map t _ hA := by simp_all [subquotient_lift_map_eq, Sublattice.sup_mem, T.map_mem_closed, SaturationCalculus.shift_base_pow_mem_closed 1]
    comap t _ hB := by simp_all [subquotient_lift_embedding_comap, inf_comm, T.inf_comap_mem_closed t _ base_pow_mem_closed] }
  refine ⟨⟨RankedSubspaceSystem.ofSubspaceFamily _ (RankedSubspaceSystem.ranked_structure_of_closed_subsystem h fun ι _ X hX ↦ ?_),
    OrderEmbedding.ofMapLEIff (fun X ↦ subquotientLiftEmbedding (h.subsystemInclusion.app _ X)) fun _ _ ↦ subquotientLiftEmbedding.le_iff_le.trans Iff.rfl,
    fun S ↦ ⟨?_, ?_⟩, fun X ↦ congrArg ENNReal.toReal ((subquotient_lift_rel_eq (h.subsystemInclusion.app _ X) ⊥).symm.trans (congrArg _ subquotient_lift_embedding_bot)),
    fun t X ↦ subquotient_lift_map_eq t (h.subsystemInclusion.app _ X), fun t X ↦ subquotient_lift_embedding_comap t (h.subsystemInclusion.app _ X)⟩⟩
  · choose Y hY hd using fun n : ℕ ↦ hX (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    exact T.lattice_le_closed ι (T.closed (fun n ↦ subquotientLiftEmbedding (Y n)) _ (fun n ↦ truncate_one_eq_of_lower_le ((subquotient_lift_embedding_bot (ι := ι)).symm.trans_le (subquotientLiftEmbedding.monotone bot_le)) ▸ T.truncateAtLevel_mem_lattice 1 _ (hY n))
      (by simpa [subquotient_lift_rel_eq, RankedSubspaceSystem.rel_eq_ofReal_lattice_rel, ← ENNReal.ofReal_add, rel_nonneg, valuation_distance_eq_rel_add_rel, add_comm] using
        ENNReal.tendsto_ofReal (squeeze_zero (fun n ↦ valuation_distance_nonneg X (Y n)) (fun n ↦ (hd n).le) tendsto_one_div_add_atTop_nhds_zero_nat)))
  · rintro ⟨X, rfl⟩
    exact ⟨X.2.2, subquotient_lift_embedding_bot.symm.trans_le (subquotientLiftEmbedding.monotone bot_le), (subquotientLiftEmbedding.monotone le_top).trans_eq (by simp [subquotientLiftEmbedding, ranked_lift_top, ← insert_unit_coordinate_pow])⟩
  · rintro ⟨hS, hl, ho⟩
    obtain ⟨Y, rfl⟩ : ∃ X, subquotientLiftEmbedding X = S := ⟨transportData (M := T.toCompleteRelativeRankSystem) unit_shift_origin_le_origin rel_closed_base_pow_ne_top (RankedSubquotientCalculus.up _ S),
      (RankedSubquotientCalculus.up _).injective (by simp_all [subquotient_lift_up_eq, ranked_lift_project_eq_clamp, ← insert_unit_coordinate_pow, ← lower_interval_pow_eq, inf_of_le_left, sup_of_le_left])⟩
    obtain ⟨X, e⟩ := h.range_inclusion_eq_closed_family.ge hS
    aesop

theorem Lift.lift_scalar_image_top (l : Lift T ℤ) (q : ℤ) : l.above (Sub.map (Matrix.of fun _ _ : Unit ↦ q) ⊤) =
    (T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ)) ⊔ low T Unit := by
  rw [← l.lift_top_eq_upper_product, ← l.map]
  congr
  aesop

open RankedSubspaceSystem in
/-- Scalar invariance gives a rational lift of the interval between the base and its unit shift. -/
theorem nonempty_rational_interval_lift (h : T.IsScalarInvariant) : Nonempty (Lift T ℚ) := by
  obtain ⟨l⟩ := nonempty_integral_realization T
  obtain ⟨N, B⟩ := exists_ranked_rat_system l.M fun n hn ↦ by
    have exists_output_row_eq_input : (⊤ : l.M.Sub Unit).map (Matrix.of fun _ _ : Unit ↦ n) = ⊤ := l.above.injective (by
      rw [l.lift_scalar_image_top, h _ (base_pow_mem_closed (ι := Unit)) n hn, sup_eq_left.2 lower_level_le, l.lift_top_eq_upper_product])
    have split := rank_eq_matrix_image_add_kernel (Matrix.of fun _ _ : Unit ↦ n) (⊤ : l.M.Sub Unit)
    exact (eq_of_le_of_rank_ge bot_le (by simp_all [subspaceRank])).symm
  exact B.map l.intervalLiftOfScalarEquivalence

/-- P-adic scaling gives a lift of the unit interval quotient over the corresponding prime field. -/
theorem nonempty_zmod_interval_lift (P : ℕ) [hP : Fact P.Prime] (h : T.IsPadicScalingAt P) : Nonempty (Lift T (ZMod P)) := by
  obtain ⟨l⟩ := nonempty_integral_realization T
  obtain ⟨N, B⟩ := RankedSubspaceSystem.exists_ranked_zmod_system l.M P (le_bot_iff.1 (l.above.le_iff_le.1 (Eq.trans_le (by
    rw [l.lift_scalar_image_top, h _ (base_pow_mem_closed (ι := Unit)) _ (Nat.cast_ne_zero.2 hP.out.ne_zero), padicValInt.self hP.out.one_lt, Nat.cast_one]
    simp) (l.lower_level_le ⊥))))
  exact B.map l.intervalLiftOfScalarEquivalence
end ShiftedIntervalQuotient

end Shukta
end
end
