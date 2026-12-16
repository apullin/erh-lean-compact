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

open ShiftedLatticeCompletion in
/-- Every regular shifted lattice system over the integers has an isomorphic shifted lattice in a closed subspace system. -/
theorem ShiftedLatticeSystem.exists_closed_system_with_shift_iso (N : ShiftedLatticeSystem.{0} ℤ) (h : N.IsRegularShiftedSystem) :
    ∃ T : ClosedSubspaceSystem, Nonempty (N.ShiftedSystemIso T.toShiftedLatticeSystem) := by
  obtain ⟨r⟩ := scalar_extension_comparison (M := N.toRelativeRankSubspaceSystem) (base_tower_antitone (N := N))
  exact ⟨closeGeneratedSubspaces r h, ⟨normalizationIso r h⟩⟩

namespace ClosedSubspaceSystem
variable {C : ClosedSubspaceSystem} {ι : Type} [Fintype ι] {S S' : C.Sub ι}
private theorem action_fixes_shift_base_pow φ : C.approx_tensor_pow φ (C.o.pow ι) = C.toShiftedLatticeSystem.shiftedBasePow φ ι := C.shift_eq_lattice_shift_neg φ ⟨_, C.base_pow_mem_lattice ι⟩
private theorem eq_of_forall_truncateAtLevel_eq (hS : S ∈ C.C ι) (hS' : S' ∈ C.C ι) (h : ∀ φ : ℕ, C.truncateAtLevel φ S = C.truncateAtLevel φ S') : S = S' :=
  le_antisymm (le_of_forall_le_nat_truncate hS hS' fun φ ↦ h φ ▸ le_sup_left) (le_of_forall_le_nat_truncate hS' hS fun φ ↦ h φ ▸ le_sup_left)
private theorem truncateAtLevel_shift_eq t φ (hS : S ∈ C.C ι) : C.truncateAtLevel φ (C.approx_tensor_pow t S) = C.approx_tensor_pow t (C.truncateAtLevel (φ - t) S) :=
  C.shift_sup_base_eq t φ S hS
private theorem closed_system_origin_mem_closed : C.o ∈ C.C Unit := subspace_pow_unit_eq C.o ▸ base_pow_mem_closed (T := C) (ι := Unit)
private theorem truncate_origin_of_nonneg {φ} (h : 0 ≤ φ) : C.truncateAtLevel φ C.o = C.o :=
  sup_eq_left.2 ((C.shift_le_self_of_nonneg φ h _ (base_pow_mem_closed (ι := Unit))).trans (subspace_pow_unit_eq C.o).le)
end ClosedSubspaceSystem

open SubspaceSystem in
private theorem matrix_sup_join_const_absorb_pow {R} [CommRing R] {M : SubspaceSystem.{0} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    v (U : κ → M.Sub Unit) W :
    (Sub.matrixSupSubspace v fun i ↦ U i ⊔ W) ⊔ W.pow ρ = Sub.matrixSupSubspace v U ⊔ W.pow ρ := by
  have : (Sub.matrixSupSubspace v fun _ ↦ W) ≤ W.pow ρ := Finset.sup_le fun i _ ↦ ShiftedLatticeCompletion.vector_image_le_coordinate_pow _ _
  rw [ShiftedLatticeCompletion.matrix_sup_sup_compat, sup_assoc, sup_eq_right.2 this]

namespace AbstractShiftProfile
variable {T : Type} [Preorder T] (τ : AbstractShiftProfile T)

open ClosedSubspaceSystem in
private theorem LatticeRealization.exists_from_compatible_truncations {τ : AbstractShiftProfile T} (P : τ.LatticeRealization) {C : ClosedSubspaceSystem} (e : P.N.ShiftedSystemIso C.toShiftedLatticeSystem)
    (l : T) : ∃ V ∈ C.C Unit, ∀ φ, e.ClosedCorrespondence (P.U l ⊔ P.N.shiftedBasePow φ Unit) (C.truncateAtLevel φ V) := by
  have hc : ∀ n : ℕ, e.ClosedCorrespondence (P.U l ⊔ P.N.shiftedBasePow n Unit) (e.e Unit ⟨_, P.gen.1 (l, n)⟩).1 := fun n ↦ ⟨_, rfl⟩
  have hp : ∀ φ, e.ClosedCorrespondence (P.N.shiftedBasePow φ Unit) (C.approx_tensor_pow φ (C.o.pow Unit)) := fun φ ↦ by rw [action_fixes_shift_base_pow]; exact e.closed_correspondence_shifted_base φ
  obtain ⟨V, hV, hLimitOrBound⟩ := C.limit _ (fun n ↦ (hc n).stepBoxUnion_mem_sublattice) fun n ↦ (hc n).eq_of_same_limit_data (by
    have := (hc (n + 1)).join_closed (hp n)
    rwa [sup_assoc, sup_eq_right.2 (ShiftedLatticeCompletion.shifted_base_pow_antitone (ι := Unit) (by simp))] at this)
  refine ⟨V, hV, fun φ ↦ ?_⟩
  have hn := Nat.le_ceil φ
  have := (hc ⌈φ⌉₊).join_closed (hp φ)
  rwa [sup_assoc, sup_eq_right.2 (ShiftedLatticeCompletion.shifted_base_pow_antitone hn), ← hLimitOrBound, sup_assoc,
    sup_eq_right.2 (shift_anti_closed hn base_pow_mem_closed)] at this

open ShiftedLatticeCompletion in
/-- A lattice realization with an isomorphism into a closed subspace system yields a realization of the abstract shift profile. -/
theorem LatticeRealization.nonempty_profile_realization {τ : AbstractShiftProfile T} (P : τ.LatticeRealization) {C : ClosedSubspaceSystem} (e : P.N.ShiftedSystemIso C.toShiftedLatticeSystem) :
    Nonempty τ.Real := by
  choose V hV hTruncationCorrespondence using P.exists_from_compatible_truncations e
  have hCharacterizingCondition : ∀ {l : T} {S : C.Sub Unit}, S ∈ C.C Unit → (∀ n : ℕ, e.ClosedCorrespondence (P.U l ⊔ P.N.shiftedBasePow n Unit) (C.truncateAtLevel n S)) → V l = S :=
    fun hS h ↦ ClosedSubspaceSystem.eq_of_forall_truncateAtLevel_eq (hV _) hS fun n ↦ (hTruncationCorrespondence _ n).eq_of_same_limit_data (h n)
  refine ⟨{
    C := C
    U := V
    mem := hV
    mono := fun l l' hl ↦ ClosedSubspaceSystem.le_of_forall_le_nat_truncate (hV l) (hV l') fun n ↦
      le_sup_left.trans ((hTruncationCorrespondence l n).mono (hTruncationCorrespondence l' n) (sup_le_sup_right (P.mono hl) _))
    eval_base_eq := hCharacterizingCondition ClosedSubspaceSystem.closed_system_origin_mem_closed fun n ↦ ?_
    eval_shift_eq := fun ϑ l ↦ hCharacterizingCondition (C.shift_mem_closed _ _ (hV l)) fun n ↦ ?_
    gen := e.gen (fun p ↦ hTruncationCorrespondence p.1 p.2) P.gen
    value := fun φ ρ κ _ _ v l ↦ ?_ }⟩
  · have ho : P.U τ.o = P.N.shiftedBasePow 0 Unit := by
      rw [← P.eval_base_eq 0, neg_zero]
      exact le_antisymm (P.mono (τ.le_shift_of_nonneg2 0 le_rfl _)) (P.mono (τ.shift_zero_le _))
    rw [ClosedSubspaceSystem.truncate_origin_of_nonneg n.cast_nonneg, ho, sup_eq_left.2 (shifted_base_pow_antitone n.cast_nonneg), ← ClosedSubspaceSystem.subspace_pow_unit_eq C.o,
      ← ClosedSubspaceSystem.shift_zero_closed ClosedSubspaceSystem.base_pow_mem_closed, ClosedSubspaceSystem.action_fixes_shift_base_pow]
    exact e.closed_correspondence_shifted_base 0
  · have h1 :=
      P.shift ϑ (n + ϑ) l
    have h2 := C.shift_eq_lattice_shift_neg (-ϑ) ⟨_, (hTruncationCorrespondence l (n + ϑ)).stepBoxUnion_mem_sublattice⟩
    rw [neg_neg] at h2
    have := (hTruncationCorrespondence l (n + ϑ)).shift ϑ
    rwa [h1, ← h2, add_sub_cancel_right, ← sub_neg_eq_add, ← ClosedSubspaceSystem.truncateAtLevel_shift_eq _ _ (hV l)] at this
  · rw [← P.value φ v l]
    have key := ShiftedLatticeSystem.ShiftedSystemIso.ClosedCorrespondence.matrix_sup_sup_compat v (fun i ↦ hTruncationCorrespondence (l i) φ) (e.closed_correspondence_shifted_base (ι := ρ) φ)
    simp only [ClosedSubspaceSystem.truncateAtLevel] at key
    rw [← shifted_base_pow_unit_pow (N := P.N) (ι := ρ) φ, matrix_sup_join_const_absorb_pow, ← shifted_base_pow_unit_pow (N := C.toShiftedLatticeSystem) (ι := ρ) φ,
      ← ClosedSubspaceSystem.action_fixes_shift_base_pow (ι := Unit), ClosedSubspaceSystem.subspace_pow_unit_eq C.o, matrix_sup_join_const_absorb_pow] at key
    rw [ClosedSubspaceSystem.truncateAtLevel, ClosedSubspaceSystem.shift_pow_closed φ ClosedSubspaceSystem.closed_system_origin_mem_closed, ← shifted_base_pow_unit_pow (N := P.N) (ι := ρ) φ]
    exact key.integerMatrixDegreeDefect

namespace Real
variable {τ} (R : τ.Real)




end Real

end AbstractShiftProfile

namespace AbstractShiftProfile
variable {T : Type} [Preorder T] (τ : AbstractShiftProfile T)

theorem nonempty_profile_realization : Nonempty τ.Real := by
  obtain ⟨P⟩ := τ.nonempty_lattice_realization
  obtain ⟨C, ⟨e⟩⟩ := ShiftedLatticeSystem.exists_closed_system_with_shift_iso P.N P.prime_gap_nonneg_on_test_tensors
  exact P.nonempty_profile_realization e

end AbstractShiftProfile

end Shukta
end
open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open SubspaceSystem SubspaceSystem.Sub

namespace ShiftedIntervalQuotient
variable {T : ClosedSubspaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev low (T : ClosedSubspaceSystem) ι [Fintype ι] : T.Sub ι := T.approx_tensor_pow 1 (T.o.pow ι)

theorem lower_bound_mem_closed : low T ι ∈ T.C ι := T.shift_mem_closed 1 _ ClosedSubspaceSystem.base_pow_mem_closed
theorem lower_level_le : low T ι ≤ T.o.pow ι := T.shift_le_self_of_nonneg 1 zero_le_one _ ClosedSubspaceSystem.base_pow_mem_closed
theorem base_pow_mem_lattice : T.o ∈ T.C Unit := ClosedSubspaceSystem.subspace_pow_unit_eq T.o ▸ ClosedSubspaceSystem.base_pow_mem_closed
theorem lower_interval_pow_eq : low T ι = (T.approx_tensor_pow 1 T.o).pow ι := ClosedSubspaceSystem.shift_pow_closed 1 base_pow_mem_lattice
theorem map_lower_interval_le (t : Matrix κ ι ℤ) : (low T ι).map t ≤ low T κ := by
  rw [lower_interval_pow_eq, lower_interval_pow_eq]
  exact matrix_map_pow_le t _
theorem lower_interval_direct_sum : low T (ι ⊕ κ) = (low T ι).degree_direct_sum_of_generated (low T κ) := by
  rw [lower_interval_pow_eq, lower_interval_pow_eq, lower_interval_pow_eq, subspace_pow_sum]
theorem rel_lower_interval_ne_top {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.rel S (low T ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (ClosedSubspaceSystem.shift_mem_lattice 1 (T.base_pow_mem_lattice ι))).2 (T.rel_le_rel_of_left_le ho _)
theorem map_le_base_pow_of_le t {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : S.map t ≤ T.o.pow κ :=
  (subspace_map_mono t ho).trans (matrix_map_pow_le t _)
theorem direct_sum_le_base_pow {S : T.Sub ι} {B : T.Sub κ} (ho : S ≤ T.o.pow ι) (ho' : B ≤ T.o.pow κ) :
    S.degree_direct_sum_of_generated B ≤ T.o.pow (ι ⊕ κ) :=
  (generated_direct_sum_mono ho ho').trans_eq (subspace_pow_sum _).symm
theorem truncateAtLevel_mem_lattice_of_closed {S : T.Sub ι} (hS : S ∈ T.C ι) : T.truncateAtLevel 1 S ∈ T.C ι := (T.C ι).sup_mem hS lower_bound_mem_closed
theorem truncate_one_le_base_pow {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.truncateAtLevel 1 S ≤ T.o.pow ι := sup_le ho lower_level_le
theorem truncate_one_eq_of_lower_le {S : T.Sub ι} (h : low T ι ≤ S) : T.truncateAtLevel 1 S = S := sup_eq_left.2 h

omit [Fintype ι] [Fintype κ] in
private theorem cast_int_matrix_int (t : Matrix κ ι ℤ) : castIntMatrix ℤ t = t := Matrix.ext fun _ _ ↦ by simp [castIntMatrix]

omit [Fintype ι] [Fintype κ] in
private theorem cast_int_matrix_map_algebra_map {R} [CommRing R] (t : Matrix κ ι ℤ) :
    (castIntMatrix ℤ t).map (algebraMap ℤ R) = castIntMatrix R t := Matrix.ext fun _ _ ↦ by simp [castIntMatrix]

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
  obtain ⟨X, e⟩ := (l.range (T.o.pow ι)).2 ⟨ClosedSubspaceSystem.base_pow_mem_closed, ShiftedIntervalQuotient.lower_level_le, le_rfl⟩
  refine (l.local_lift_le_base_pow ⊤).antisymm ?_
  rw [← e]
  exact l.above.monotone le_top
theorem lift_bot_eq_lower_product : l.above (⊥ : l.M.Sub ι) = low T ι := by
  obtain ⟨X, e⟩ := (l.range (low T ι)).2 ⟨lower_bound_mem_closed, le_rfl, ShiftedIntervalQuotient.lower_level_le⟩
  refine le_antisymm ?_ (l.lower_level_le ⊥)
  rw [← e]
  exact l.above.monotone bot_le
theorem lifted_subspace_sup (X Y : l.M.Sub ι) : l.above (X ⊔ Y) = l.above X ⊔ l.above Y := by
  obtain ⟨Z, e⟩ := (l.range _).2 ⟨(T.C ι).sup_mem (l.stepBoxUnion_mem_sublattice X) (l.stepBoxUnion_mem_sublattice Y), le_sup_of_le_left (l.lower_level_le X),
    sup_le (l.local_lift_le_base_pow X) (l.local_lift_le_base_pow Y)⟩
  refine le_antisymm ?_ (sup_le (l.above.monotone le_sup_left) (l.above.monotone le_sup_right))
  rw [← e]
  exact l.above.monotone (sup_le (l.above.le_iff_le.1 (e ▸ le_sup_left)) (l.above.le_iff_le.1 (e ▸ le_sup_right)))
theorem lifted_subspace_inf (X Y : l.M.Sub ι) : l.above (X ⊓ Y) = l.above X ⊓ l.above Y := by
  obtain ⟨Z, e⟩ := (l.range _).2 ⟨(T.C ι).inf_mem (l.stepBoxUnion_mem_sublattice X) (l.stepBoxUnion_mem_sublattice Y), le_inf (l.lower_level_le X) (l.lower_level_le Y),
    inf_le_of_left_le (l.local_lift_le_base_pow X)⟩
  refine le_antisymm (le_inf (l.above.monotone inf_le_left) (l.above.monotone inf_le_right)) ?_
  rw [← e]
  exact l.above.monotone (le_inf (l.above.le_iff_le.1 (e ▸ inf_le_left)) (l.above.le_iff_le.1 (e ▸ inf_le_right)))
theorem interval_lift_direct_sum X (Y : l.M.Sub κ) :
    l.above (X.degree_direct_sum_of_generated Y : l.M.Sub (ι ⊕ κ)) = (l.above X).degree_direct_sum_of_generated (l.above Y) := by
  have hs : ∀ {α β : Type} (f : α → β), castIntMatrix R (reindexMatrix ℤ f) = reindexMatrix R f := fun f ↦
    Matrix.ext fun _ _ ↦ by simp only [castIntMatrix, reindexMatrix, Matrix.map_apply]; split_ifs <;> simp
  rw [subspace_direct_sum_eq_inf_pullbacks, ← hs, ← hs, l.lifted_subspace_inf, l.comap, l.comap, inf_inf_inf_comm, inf_idem, subspace_direct_sum_eq_inf_pullbacks,
    inf_eq_left.2 (subspace_direct_sum_eq_inf_pullbacks (l.above X) (l.above Y) ▸ direct_sum_le_base_pow (l.local_lift_le_base_pow X) (l.local_lift_le_base_pow Y))]
theorem totalValuation : l.M.totalValuation = 1 := by
  rw [RankedSubspaceSystem.totalValuation, l.subspaceRank, l.lift_top_eq_upper_product, ClosedSubspaceSystem.isSaturated_base_pow_and_rank.2]
  simp

open OrderIso in
/-- Transfers an integral interval lift along a rank-preserving scalar equivalence. -/
def intervalLiftOfScalarEquivalence (l : Lift T ℤ) {N : RankedSubspaceSystem.{0} R} (B : RankedSubspaceSystem.RankedScalarEquivalence l.M N) : Lift T R where
  M := N
  above := (B.app _).symm.toOrderEmbedding.trans l.above
  range S := ⟨fun ⟨X, e⟩ ↦ (l.range S).1 ⟨_, e⟩, fun h ↦ let ⟨X, e⟩ := (l.range S).2 h
    ⟨B.app _ X, by simpa using e⟩⟩
  subspaceRank X := by
    have e := B.rank_app_eq _ ((B.app _).symm X)
    rw [apply_symm_apply] at e
    exact e.trans (l.subspaceRank _)
  map t X := by
    have e := B.app_map_eq (castIntMatrix ℤ t) ((B.app _).symm X)
    rw [apply_symm_apply, cast_int_matrix_map_algebra_map] at e
    simp only [RelEmbedding.coe_trans, Function.comp_apply, coe_toOrderEmbedding, ← e,
      symm_apply_apply, l.map]
  comap t X := by
    have e := B.app_pullback_eq (castIntMatrix ℤ t) ((B.app _).symm X)
    rw [apply_symm_apply, cast_int_matrix_map_algebra_map] at e
    simp only [RelEmbedding.coe_trans, Function.comp_apply, coe_toOrderEmbedding, ← e,
      symm_apply_apply, l.comap]
end Lift

theorem unit_shift_origin_le_origin : T.approx_tensor_pow 1 T.o ≤ T.o := T.shift_le_self_of_nonneg 1 zero_le_one _ base_pow_mem_lattice
theorem rel_closed_base_pow_ne_top : T.rel T.o (T.approx_tensor_pow 1 T.o) ≠ ∞ := by
  have h := rel_lower_interval_ne_top (T := T) (S := T.o.pow Unit) le_rfl
  rwa [lower_interval_pow_eq, ClosedSubspaceSystem.subspace_pow_unit_eq, ClosedSubspaceSystem.subspace_pow_unit_eq] at h

/-- The ranked subquotient between the base and its unit shift, carrying the integer scalar action. -/
abbrev unitIntervalQuotient (T : ClosedSubspaceSystem) := T.toCompleteRelativeRankSystem.subquotientSystem T.o (T.approx_tensor_pow 1 T.o) unit_shift_origin_le_origin rel_closed_base_pow_ne_top

/-- The order embedding that lifts a subspace of the unit interval quotient to the ambient system. -/
def subquotientLiftEmbedding : (unitIntervalQuotient T).Sub ι ↪o T.Sub ι :=
  OrderEmbedding.ofMapLEIff (fun X ↦ (RankedSubquotientCalculus.up ι).symm (CompleteRelativeRankSystem.lift X)) fun _ _ ↦
    (RankedSubquotientCalculus.up ι).symm.le_iff_le.trans CompleteRelativeRankSystem.ranked_lift_le_iff

theorem subquotient_lift_up_eq (X : (unitIntervalQuotient T).Sub ι) : RankedSubquotientCalculus.up ι (subquotientLiftEmbedding X) = CompleteRelativeRankSystem.lift X :=
  (RankedSubquotientCalculus.up ι).apply_symm_apply _
theorem subquotient_lift_embedding_inf (X Y : (unitIntervalQuotient T).Sub ι) : subquotientLiftEmbedding (X ⊓ Y) = subquotientLiftEmbedding X ⊓ subquotientLiftEmbedding Y :=
  (RankedSubquotientCalculus.up ι).injective (by rw [OrderIso.map_inf, subquotient_lift_up_eq, subquotient_lift_up_eq, subquotient_lift_up_eq, CompleteRelativeRankSystem.ranked_lift_inf])
theorem subquotient_lift_embedding_sup (X Y : (unitIntervalQuotient T).Sub ι) : subquotientLiftEmbedding (X ⊔ Y) = subquotientLiftEmbedding X ⊔ subquotientLiftEmbedding Y :=
  (RankedSubquotientCalculus.up ι).injective (by rw [OrderIso.map_sup, subquotient_lift_up_eq, subquotient_lift_up_eq, subquotient_lift_up_eq, CompleteRelativeRankSystem.ranked_lift_sup])
theorem subquotient_lift_embedding_bot : subquotientLiftEmbedding (⊥ : (unitIntervalQuotient T).Sub ι) = low T ι :=
  (RankedSubquotientCalculus.up ι).injective (by rw [subquotient_lift_up_eq, CompleteRelativeRankSystem.ranked_lift_bot, lower_interval_pow_eq, RankedSubquotientCalculus.insert_unit_coordinate_pow])
theorem subquotient_lift_embedding_top : subquotientLiftEmbedding (⊤ : (unitIntervalQuotient T).Sub ι) = T.o.pow ι :=
  (RankedSubquotientCalculus.up ι).injective (by rw [subquotient_lift_up_eq, CompleteRelativeRankSystem.ranked_lift_top, RankedSubquotientCalculus.insert_unit_coordinate_pow])
open RankedSubquotientCalculus in
theorem subquotient_lift_map_eq (t : Matrix κ ι ℤ) X :
    subquotientLiftEmbedding (X.map t : (unitIntervalQuotient T).Sub κ) = (subquotientLiftEmbedding X).map t ⊔ low T κ :=
  (up κ).injective (by
    rw [subquotient_lift_up_eq, CompleteRelativeRankSystem.ranked_lift_matrix_map, OrderIso.map_sup, insert_unit_coordinate_matrix_map, subquotient_lift_up_eq, lower_interval_pow_eq, insert_unit_coordinate_pow])
open RankedSubquotientCalculus in
theorem subquotient_lift_embedding_comap (t : Matrix κ ι ℤ) X :
    subquotientLiftEmbedding (X.pullbackTensorValuation t : (unitIntervalQuotient T).Sub ι) = (subquotientLiftEmbedding X).pullbackTensorValuation t ⊓ T.o.pow ι :=
  (up ι).injective (by
    rw [subquotient_lift_up_eq, CompleteRelativeRankSystem.ranked_lift_matrix_comap, OrderIso.map_inf, insert_unit_coordinate_matrix_comap, subquotient_lift_up_eq, insert_unit_coordinate_pow])
theorem subquotient_lift_rel_eq (X Y : (unitIntervalQuotient T).Sub ι) : T.rel (subquotientLiftEmbedding X) (subquotientLiftEmbedding Y) = (unitIntervalQuotient T).rel X Y := by
  rw [← RankedSubquotientCalculus.rel_insert_unit_coordinate T.toRelativeRankSubspaceSystem (subquotientLiftEmbedding X) (subquotientLiftEmbedding Y), subquotient_lift_up_eq, subquotient_lift_up_eq]
  rfl
open RankedSubquotientCalculus in
theorem exists_compact_cover_grid_slices {S : T.Sub ι} (h : low T ι ≤ S) (ho : S ≤ T.o.pow ι) : ∃ X : (unitIntervalQuotient T).Sub ι, subquotientLiftEmbedding X = S := by
  refine ⟨CompleteRelativeRankSystem.transportData (M := T.toCompleteRelativeRankSystem) unit_shift_origin_le_origin rel_closed_base_pow_ne_top (up ι S), (up ι).injective ?_⟩
  rw [subquotient_lift_up_eq, CompleteRelativeRankSystem.ranked_lift_project_eq_clamp, inf_eq_left.2, sup_eq_left.2]
  · rw [← insert_unit_coordinate_pow, ← lower_interval_pow_eq]
    exact (up ι).monotone h
  · rw [← insert_unit_coordinate_pow]
    exact (up ι).monotone ho

open Set in
theorem is_closed_subquotient_family : IsClosedSubspaceFamily (M := (unitIntervalQuotient T).toSubspaceSystem) fun ι _ ↦ {X | subquotientLiftEmbedding X ∈ T.C ι} where
  bot _ _ := by rw [mem_ofPred_eq, subquotient_lift_embedding_bot]; exact lower_bound_mem_closed
  inf hA hB := by rw [mem_ofPred_eq, subquotient_lift_embedding_inf]; exact (T.C _).inf_mem hA hB
  sup hA hB := by rw [mem_ofPred_eq, subquotient_lift_embedding_sup]; exact (T.C _).sup_mem hA hB
  map t _ hA := by rw [mem_ofPred_eq, subquotient_lift_map_eq]; exact (T.C _).sup_mem (T.map_mem_closed t _ hA) lower_bound_mem_closed
  comap t _ hB := by
    rw [mem_ofPred_eq, subquotient_lift_embedding_comap, inf_comm]
    exact T.inf_comap_mem_closed t _ ClosedSubspaceSystem.base_pow_mem_closed _ hB

open ContinuousValuedLattice in
theorem subquotient_lift_range_eq_interval (ι : Type) [Fintype ι] :
    valuationClosure (L := (unitIntervalQuotient T).Sub ι) {X | subquotientLiftEmbedding X ∈ T.C ι} ⊆ {X | subquotientLiftEmbedding X ∈ T.C ι} := by
  intro X hX
  choose Y hY hd using fun n : ℕ ↦ hX (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine T.lattice_le_closed ι (T.closed (fun n ↦ subquotientLiftEmbedding (Y n)) _ (fun n ↦ ?_) ?_)
  · have hw := T.truncateAtLevel_mem_lattice 1 _ (hY n)
    rwa [sup_eq_left.2 (subquotient_lift_embedding_bot.symm.trans_le (subquotientLiftEmbedding.monotone bot_le))] at hw
  · have e : ∀ n, ENNReal.ofReal (valuationDistance X (Y n)) =
        T.rel (subquotientLiftEmbedding (Y n)) (subquotientLiftEmbedding X) + T.rel (subquotientLiftEmbedding X) (subquotientLiftEmbedding (Y n)) := fun n ↦ by
      rw [subquotient_lift_rel_eq, subquotient_lift_rel_eq, RankedSubspaceSystem.rel_eq_ofReal_lattice_rel, RankedSubspaceSystem.rel_eq_ofReal_lattice_rel,
        ← ENNReal.ofReal_add (rel_nonneg _ _) (rel_nonneg _ _), valuation_distance_eq_rel_add_rel, add_comm]
    have lim := ENNReal.tendsto_ofReal (squeeze_zero (fun n ↦ valuation_distance_nonneg X (Y n))
      (fun n ↦ (hd n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [ENNReal.ofReal_zero] at lim
    exact lim.congr e

/-- The unit interval subquotient admits a lift over the integers. -/
theorem nonempty_integral_realization (T : ClosedSubspaceSystem) : Nonempty (Lift T ℤ) := by
  let h := is_closed_subquotient_family (T := T)
  refine ⟨{ M := RankedSubspaceSystem.ofSubspaceFamily _ (RankedSubspaceSystem.ranked_structure_of_closed_subsystem h subquotient_lift_range_eq_interval)
            above := OrderEmbedding.ofMapLEIff (fun X ↦ subquotientLiftEmbedding (h.subsystemInclusion.app _ X)) fun _ _ ↦
              subquotientLiftEmbedding.le_iff_le.trans ⟨fun l _ hx ↦ l hx, fun l _ hx ↦ l hx⟩
            range := fun S ↦ ⟨?_, ?_⟩
            subspaceRank := fun X ↦ ?_
            map := fun t X ↦ ?_
            comap := fun t X ↦ ?_ }⟩
  · rintro ⟨X, rfl⟩
    refine ⟨h.range_inclusion_eq_closed_family.le ⟨X, rfl⟩, ?_, ?_⟩
    · rw [← subquotient_lift_embedding_bot]
      exact subquotientLiftEmbedding.monotone bot_le
    · rw [← subquotient_lift_embedding_top]
      exact subquotientLiftEmbedding.monotone le_top
  · rintro ⟨hS, hl, ho⟩
    obtain ⟨Y, rfl⟩ := exists_compact_cover_grid_slices hl ho
    obtain ⟨X, e⟩ := h.range_inclusion_eq_closed_family.ge (hS)
    exact ⟨X, congrArg subquotientLiftEmbedding e⟩
  · have e := subquotient_lift_rel_eq (h.subsystemInclusion.app _ X) ⊥
    rw [subquotient_lift_embedding_bot] at e
    show ((unitIntervalQuotient T).rel (h.subsystemInclusion.app _ X) (h.subsystemInclusion.app _ ⊥)).toReal = (T.rel (subquotientLiftEmbedding (h.subsystemInclusion.app _ X)) (low T _)).toReal
    rw [e, h.subsystemInclusion.subspace_hom_app_bot]
  · show subquotientLiftEmbedding (h.subsystemInclusion.app _ (X.map (castIntMatrix ℤ t))) = (subquotientLiftEmbedding (h.subsystemInclusion.app _ X)).map t ⊔ low T _
    rw [h.subsystemInclusion.app_map_eq, cast_int_matrix_int, subquotient_lift_map_eq]
  · show subquotientLiftEmbedding (h.subsystemInclusion.app _ (X.pullbackTensorValuation (castIntMatrix ℤ t))) = (subquotientLiftEmbedding (h.subsystemInclusion.app _ X)).pullbackTensorValuation t ⊓ T.o.pow _
    rw [h.subsystemInclusion.app_pullback_eq, cast_int_matrix_int, subquotient_lift_embedding_comap]

theorem Lift.lift_scalar_image_top (l : Lift T ℤ) (q : ℤ) : l.above (Sub.map (Matrix.of fun _ _ : Unit ↦ q) ⊤) =
    (T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ)) ⊔ low T Unit := by
  have e : (Matrix.of fun _ _ : Unit ↦ q) = castIntMatrix ℤ (q • (1 : Matrix Unit Unit ℤ)) :=
    Matrix.ext fun i j ↦ by
    cases i
    cases j
    simp only [castIntMatrix, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Int.cast_id,
      Matrix.of_apply]
  rw [e, l.map, l.lift_top_eq_upper_product]

open RankedSubspaceSystem in
/-- Scalar invariance gives a rational lift of the interval between the base and its unit shift. -/
theorem nonempty_rational_interval_lift (h : T.IsScalarInvariant) : Nonempty (Lift T ℚ) := by
  obtain ⟨l⟩ := nonempty_integral_realization T
  obtain ⟨N, ⟨B⟩⟩ := exists_ranked_rat_system l.M fun n hn ↦ by
    have exists_output_row_eq_input : (⊤ : l.M.Sub Unit).map (Matrix.of fun _ _ : Unit ↦ n) = ⊤ := l.above.injective (by
      rw [l.lift_scalar_image_top, h _ (ClosedSubspaceSystem.base_pow_mem_closed (ι := Unit)) n hn, sup_eq_left.2 lower_level_le, l.lift_top_eq_upper_product])
    have split := rank_eq_matrix_image_add_kernel (Matrix.of fun _ _ : Unit ↦ n) (⊤ : l.M.Sub Unit)
    rw [exists_output_row_eq_input, top_inf_eq] at split
    exact (eq_of_le_of_rank_ge bot_le (by rw [subspace_rank_bot]; linarith)).symm
  exact ⟨l.intervalLiftOfScalarEquivalence B⟩

/-- P-adic scaling gives a lift of the unit interval quotient over the corresponding prime field. -/
theorem nonempty_zmod_interval_lift (P : ℕ) [hP : Fact P.Prime] (h : T.IsPadicScalingAt P) : Nonempty (Lift T (ZMod P)) := by
  obtain ⟨l⟩ := nonempty_integral_realization T
  have hP0 : (P : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hP.out.ne_zero
  obtain ⟨N, ⟨B⟩⟩ := RankedSubspaceSystem.exists_ranked_zmod_system l.M P (l.above.injective (by
    rw [l.lift_scalar_image_top, h _ (ClosedSubspaceSystem.base_pow_mem_closed (ι := Unit)) _ hP0, padicValInt.self hP.out.one_lt, Nat.cast_one,
      l.lift_bot_eq_lower_product]
    exact sup_idem _))
  exact ⟨l.intervalLiftOfScalarEquivalence B⟩
end ShiftedIntervalQuotient

end Shukta
end
end
end
