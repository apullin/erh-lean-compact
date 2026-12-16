module

public import RankedSubspace.ClosedCorrespondence
public import Valuation.Local.IntervalLifts
public import Valuation.Local.Saturation
public import Filtration.Partition.EntropyInputs
public import Filtration.Valued.OppositePairings
public import Filtration.Partition.GaussianPairLaws
public import Filtration.Valued.MeasuredCells
public import Filtration.Geometry.CatZeroSpaces
public import RankedSubspace.FilteredSymmetries
public import Filtration.Partition.QuantileGeometry
public import RankedSubspace.GradedSubquotients
public import RankedSubspace.ConstraintRealization
public import Ultraproduct.RankedSystems
public import RankedSubspace.IndependentSublattices
public import Filtration.Valued.SlopeMeasures
public import Filtration.Valued.ConvolutionMetric
public import Ultraproduct.TightFiltrations
public import Filtration.Valued.ConvolutionMoments
import Filtration.Valued.StepComparisons

/-! Constructs lattice degrees from limits of signed relative ranks and develops reduction, bounded truncation, and degree inequalities for matrix images. -/

section
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space ShiftedIntervalQuotient
set_option warn.classDefReducibility false
universe u

namespace ClosedSubspaceSystem

/-- A normalized ranked system over a field equipped with a reduction of bounded closed subspaces that respects the lattice and matrix operations. -/
structure SubspaceReduction (T : ClosedSubspaceSystem) (K : Type) [Field K] where
  M : RankedSubspaceSystem.{0} K
  mass : M.totalValuation = 1
  ρ : ∀ {ι : Type} [Fintype ι], T.Sub ι →o M.Sub ι
  surj : ∀ {ι} [Fintype ι] (B : M.Sub ι), ∃ S ∈ T.C ι, S ≤ T.o.pow ι ∧ ρ S = B
  reduce_preserves_rank : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → RankedSubspaceSystem.subspaceRank (M := M) (ρ S) = T.endomorphismRank S
  reduce_truncate_one : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ρ (T.truncateAtLevel 1 S) = ρ S
  reduce_sup_of_bounded_closed : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ S' ∈ T.C ι, S' ≤ T.o.pow ι →
    ρ (S ⊔ S') = ρ S ⊔ ρ S'
  reduce_matrix_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ρ (S.map t) = (ρ S).map (castIntMatrix K t)
  reduce_inf_comap_truncations : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ∀ B ∈ T.C κ, B ≤ T.o.pow κ →
      ρ (T.truncateAtLevel 1 S ⊓ (T.truncateAtLevel 1 B).pullbackTensorValuation t) = ρ S ⊓ (ρ B).pullbackTensorValuation (castIntMatrix K t)
  reduce_direct_sum : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ B ∈ T.C κ,
    B ≤ T.o.pow κ →
    ρ (S.degree_direct_sum_of_generated B) = ((ρ S).degree_direct_sum_of_generated (ρ B) : M.Sub (ι ⊕ κ))

section ReductionFromIntervalLift
variable {T : ClosedSubspaceSystem} {K : Type} [Field K] {ι : Type} [Fintype ι]

private def inducedValuation (l : Lift T K) : T.Sub ι →o l.M.Sub ι where
  toFun S := sSup {X | l.above X ≤ T.truncateAtLevel 1 S}
  monotone' _ _ h := sSup_le_sSup fun _ hX => hX.trans (sup_le_sup_right h _)

private theorem lift_reduction_eq_truncate_one (l : Lift T K) {S : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    l.above (inducedValuation l S) = T.truncateAtLevel 1 S := by
  obtain ⟨X, hX⟩ := (l.range (T.truncateAtLevel 1 S)).2 ⟨truncateAtLevel_mem_lattice_of_closed hS, le_sup_right, truncate_one_le_base_pow ho⟩
  rw [← hX]
  exact congrArg l.above (le_antisymm (sSup_le fun Y hY => l.above.le_iff_le.1 (le_trans hY hX.ge)) (le_sSup hX.le))
/-- Constructs a normalized subspace reduction by taking the greatest lift below the unit truncation. -/
private def reductionOfIntervalLift (l : Lift T K) : T.SubspaceReduction K where
  M := l.M
  mass := l.totalValuation
  ρ := inducedValuation l
  surj B := ⟨_, l.stepBoxUnion_mem_sublattice B, l.local_lift_le_base_pow B,
    l.above.injective ((lift_reduction_eq_truncate_one l (l.stepBoxUnion_mem_sublattice B) (l.local_lift_le_base_pow B)).trans (truncate_one_eq_of_lower_le (l.lower_level_le B)))⟩
  reduce_preserves_rank S hS ho := by rw [l.subspaceRank, lift_reduction_eq_truncate_one l hS ho, endomorphismRank, truncateAtLevel, T.rel_sup_right_eq, endomorphismRank]
  reduce_truncate_one S hS ho := l.above.injective <| by
    rw [lift_reduction_eq_truncate_one l (truncateAtLevel_mem_lattice_of_closed hS) (truncate_one_le_base_pow ho), lift_reduction_eq_truncate_one l hS ho]
    exact truncate_one_eq_of_lower_le le_sup_right
  reduce_sup_of_bounded_closed {ι} _ S hS ho S' hS' ho' := l.above.injective <| by
    rw [lift_reduction_eq_truncate_one l ((T.C ι).sup_mem hS hS') (sup_le ho ho'), l.lifted_subspace_sup, lift_reduction_eq_truncate_one l hS ho,
      lift_reduction_eq_truncate_one l hS' ho']
    exact sup_sup_distrib_right _ _ _
  reduce_matrix_map t S hS ho := l.above.injective <| by
    rw [lift_reduction_eq_truncate_one l (T.map_mem_closed t S hS) (map_le_base_pow_of_le t ho), l.map, lift_reduction_eq_truncate_one l hS ho, truncateAtLevel, truncateAtLevel,
      SubspaceSystem.Sub.subspace_map_sup,
      sup_assoc, sup_eq_right.2 (map_lower_interval_le t)]
  reduce_inf_comap_truncations t S hS ho B hB ho' := l.above.injective <| by
    rw [lift_reduction_eq_truncate_one l (T.inf_comap_mem_closed t _ (truncateAtLevel_mem_lattice_of_closed hS) _ (truncateAtLevel_mem_lattice_of_closed hB)) (inf_le_of_left_le (truncate_one_le_base_pow ho)),
      l.lifted_subspace_inf, l.comap, lift_reduction_eq_truncate_one l hS ho, lift_reduction_eq_truncate_one l hB ho', ← inf_assoc,
      inf_eq_left.2 (inf_le_of_left_le (truncate_one_le_base_pow ho))]
    exact truncate_one_eq_of_lower_le (le_inf le_sup_right (SubspaceSystem.Sub.subspace_map_le_iff_le_pullback.1 ((map_lower_interval_le t).trans le_sup_right)))
  reduce_direct_sum S hS ho B hB ho' := l.above.injective <| by
    rw [lift_reduction_eq_truncate_one l (T.directSum_mem_closed S hS B hB) (direct_sum_le_base_pow ho ho'), l.interval_lift_direct_sum, lift_reduction_eq_truncate_one l hS ho,
      lift_reduction_eq_truncate_one l hB ho', truncateAtLevel, truncateAtLevel, truncateAtLevel, SubspaceSystem.Sub.generated_direct_sum_sup, ← lower_interval_direct_sum]
end ReductionFromIntervalLift

/-- A scalar-invariant closed subspace system admits a normalized reduction over the rationals. -/
theorem nonempty_rational_reduction (T : ClosedSubspaceSystem) (h : T.IsScalarInvariant) : Nonempty (T.SubspaceReduction ℚ) :=
  (nonempty_rational_interval_lift h).map reductionOfIntervalLift
/-- P-adic scaling at a prime gives a normalized subspace reduction over the corresponding prime field. -/
theorem nonempty_zmod_reduction (T : ClosedSubspaceSystem) (P : ℕ) [Fact P.Prime] (h : T.IsPadicScalingAt P) :
    Nonempty (T.SubspaceReduction (ZMod P)) :=
  (nonempty_zmod_interval_lift P h).map reductionOfIntervalLift
namespace SubspaceReduction
variable {T : ClosedSubspaceSystem} {K : Type} [Field K] (r : T.SubspaceReduction K) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem reduce_base_pow_eq_top : r.ρ (T.o.pow ι) = ⊤ := by
  obtain ⟨S, -, hS, e⟩ := r.surj (⊤ : r.M.Sub ι)
  exact top_le_iff.1 (e.ge.trans (r.ρ.monotone hS))
/-- Relative rank after reduction equals ambient relative rank against the unit truncation of the target. -/
theorem reduced_rel_eq_rel_truncate {S S' : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι) : r.M.rel (r.ρ S) (r.ρ S') = T.rel S (T.truncateAtLevel 1 S') := by
  have e : T.rel (S ⊔ T.truncateAtLevel 1 S') (low T ι) =
      T.rel S (T.truncateAtLevel 1 S') + T.rel (T.truncateAtLevel 1 S') (low T ι) := by
    rw [T.rel_add (B := T.truncateAtLevel 1 S') le_sup_right le_sup_right, T.rel_sup_right_eq]
  have fin := rel_lower_interval_ne_top (sup_le ho (truncate_one_le_base_pow ho'))
  rw [e, ENNReal.add_ne_top] at fin
  rw [truncateAtLevel] at e fin ⊢
  rw [← ENNReal.toReal_eq_toReal_iff' (RankedSubspaceSystem.relative_rank_ne_top _ _) fin.1, RankedSubspaceSystem.rel_toReal_eq_lattice_rel,
    ContinuousValuedLattice.rel_eq_val_sup_sub,
    RankedSubspaceSystem.lattice_val_eq_subspace_rank, RankedSubspaceSystem.lattice_val_eq_subspace_rank, ← r.reduce_sup_of_bounded_closed S hS ho S' hS' ho', r.reduce_preserves_rank _ ((T.C ι).sup_mem hS hS') (sup_le ho ho'), r.reduce_preserves_rank S' hS' ho', endomorphismRank, endomorphismRank, ← T.rel_sup_right_eq S',
    ← T.rel_sup_right_eq (S ⊔ S'),
    sup_assoc, e, ENNReal.toReal_add fin.1 fin.2, add_sub_cancel_right]
private theorem reduce_bot : r.ρ (⊥ : T.Sub ι) = ⊥ := by
  obtain ⟨S, -, -, e⟩ := r.surj (⊥ : r.M.Sub ι)
  exact le_bot_iff.1 (e ▸ r.ρ.monotone bot_le)
private theorem reduce_finset_sup_bounded_closed (s : Finset κ) (f : κ → T.Sub ι)
    (h : ∀ i, f i ∈ T.C ι ∧ f i ≤ T.o.pow ι) :
    r.ρ (s.sup f) = s.sup (r.ρ ∘ f) ∧ s.sup f ∈ T.C ι ∧ s.sup f ≤ T.o.pow ι := by
  classical
  refine Finset.induction_on s ?_ fun i s _ ih => ?_
  · exact ⟨r.reduce_bot, T.bot_mem' ι, bot_le⟩
  rw [Finset.sup_insert, Finset.sup_insert, r.reduce_sup_of_bounded_closed _ (h i).1 (h i).2 _ ih.2.1 ih.2.2, ih.1]
  exact ⟨rfl, (T.C ι).sup_mem (h i).1 ih.2.1, sup_le (h i).2 ih.2.2⟩
/-- Reduction commutes with matrix spans of bounded closed subspaces after casting the integer matrix to the field. -/
theorem reduce_matrix_sup_subspace (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit}
    (h : ∀ i, V i ∈ T.C Unit ∧ V i ≤ T.o.pow Unit) :
    r.ρ (SubspaceSystem.Sub.matrixSupSubspace v V) = SubspaceSystem.Sub.matrixSupSubspace (castIntMatrix K v) fun i => r.ρ (V i) := by
  exact (r.reduce_finset_sup_bounded_closed _ _ fun i => ⟨T.map_mem_closed _ _ (h i).1, map_le_base_pow_of_le _ (h i).2⟩).1.trans
    (Finset.sup_congr rfl fun i _ => r.reduce_matrix_map _ _ (h i).1 (h i).2)
section SubspaceSystemAction
variable {Γ : Type} [Group Γ] (a : T.SubspaceSystemAction Γ) (g : Γ) {S S' : T.Sub ι}

private theorem action_le_base_pow_of_le (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g S ≤ T.o.pow ι :=
  a.o g ι ▸ (a.app_le_app_iff_of_order_reflecting g hS base_pow_mem_closed).2 ho
private theorem action_truncate_one (hS : S ∈ T.C ι) : a.app g (T.truncateAtLevel 1 S) = T.truncateAtLevel 1 (a.app g S) := by
  rw [truncateAtLevel, truncateAtLevel, a.sup g S hS _ (T.shift_mem_closed 1 _ base_pow_mem_closed), a.action_fixes_shift_base_pow]
private theorem reduced_action_le_of_reduce_le (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι)
    (h : r.ρ S ≤ r.ρ S') : r.ρ (a.app g S) ≤ r.ρ (a.app g S') := by
  refine r.M.strict ((r.reduced_rel_eq_rel_truncate (a.mem g S hS) (action_le_base_pow_of_le a g hS ho) (a.mem g S' hS')
    (action_le_base_pow_of_le a g hS' ho')).trans
      (T.rel_eq_zero_of_le (((a.app_le_app_iff_of_order_reflecting g hS (truncateAtLevel_mem_lattice_of_closed hS')).2 ?_).trans_eq (action_truncate_one a g hS'))))
  exact T.strict ((r.reduced_rel_eq_rel_truncate hS ho hS' ho').symm.trans (r.M.rel_eq_zero_of_le h))
private def limitComparison (B : r.M.Sub ι) : r.M.Sub ι := r.ρ (a.app g (r.surj B).choose)

private theorem reduced_action_apply_reduction (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    r.limitComparison a g (r.ρ S) = r.ρ (a.app g S) := by
  obtain ⟨h0, hWitnessCondition, e⟩ := (r.surj (r.ρ S)).choose_spec
  exact le_antisymm (r.reduced_action_le_of_reduce_le a g h0 hWitnessCondition hS ho e.le) (r.reduced_action_le_of_reduce_le a g hS ho h0 hWitnessCondition e.ge)
private theorem reduced_action_top : r.limitComparison a g (⊤ : r.M.Sub ι) = ⊤ := by
  rw [← r.reduce_base_pow_eq_top, r.reduced_action_apply_reduction a g base_pow_mem_closed le_rfl, a.o]
private theorem lc_mono : Monotone (r.limitComparison a g (ι := ι)) := fun X Y h => by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨S', hS', ho', rfl⟩ := r.surj Y
  rw [r.reduced_action_apply_reduction a g hS ho, r.reduced_action_apply_reduction a g hS' ho']
  exact r.reduced_action_le_of_reduce_le a g hS ho hS' ho' h
private theorem lc_inv (X : r.M.Sub ι) : r.limitComparison a g⁻¹ (r.limitComparison a g X) = X := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  rw [r.reduced_action_apply_reduction a g hS ho, r.reduced_action_apply_reduction a _ (a.mem g S hS) (action_le_base_pow_of_le a g hS ho), ← a.mul _ _ S hS, inv_mul_cancel, a.one S hS]
private def iso : r.M.Sub ι ≃o r.M.Sub ι :=
  Equiv.toOrderIso ⟨r.limitComparison a g, r.limitComparison a g⁻¹, r.lc_inv a g, fun X => by simpa using r.lc_inv a g⁻¹ X⟩ (r.lc_mono a g) (r.lc_mono a g⁻¹)
private theorem drop_unit_coordinate_comap (t : Matrix κ ι ℤ) (X : r.M.Sub ι) :
    r.limitComparison a g (X.map (castIntMatrix K t)) = (r.limitComparison a g X).map (castIntMatrix K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  rw [← r.reduce_matrix_map t S hS ho, r.reduced_action_apply_reduction a g (T.map_mem_closed t S hS) (map_le_base_pow_of_le t ho), r.reduced_action_apply_reduction a g hS ho,
    a.map g t S hS, r.reduce_matrix_map t _ (a.mem g S hS) (action_le_base_pow_of_le a g hS ho)]
private theorem reduced_action_inf_comap (t : Matrix κ ι ℤ) (X : r.M.Sub ι) (Y : r.M.Sub κ) :
    r.limitComparison a g (X ⊓ Y.pullbackTensorValuation (castIntMatrix K t)) = r.limitComparison a g X ⊓ (r.limitComparison a g Y).pullbackTensorValuation (castIntMatrix K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨B, hB, ho', rfl⟩ := r.surj Y
  rw [← r.reduce_inf_comap_truncations t S hS ho B hB ho',
    r.reduced_action_apply_reduction a g (T.inf_comap_mem_closed t _ (truncateAtLevel_mem_lattice_of_closed hS) _ (truncateAtLevel_mem_lattice_of_closed hB)) (inf_le_of_left_le (truncate_one_le_base_pow ho)),
    r.reduced_action_apply_reduction a g hS ho, r.reduced_action_apply_reduction a g hB ho', a.inf_comap_mem_closed g t _ (truncateAtLevel_mem_lattice_of_closed hS) _ (truncateAtLevel_mem_lattice_of_closed hB),
    action_truncate_one a g hS, action_truncate_one a g hB,
    r.reduce_inf_comap_truncations t _ (a.mem g S hS) (action_le_base_pow_of_le a g hS ho) _ (a.mem g B hB) (action_le_base_pow_of_le a g hB ho')]
private theorem drop_unit_coordinate_matrix_map (t : Matrix κ ι ℤ) (Y : r.M.Sub κ) :
    r.limitComparison a g (Y.pullbackTensorValuation (castIntMatrix K t)) = (r.limitComparison a g Y).pullbackTensorValuation (castIntMatrix K t) := by
  simpa only [top_inf_eq, r.reduced_action_top] using r.reduced_action_inf_comap a g t ⊤ Y
end SubspaceSystemAction

theorem exists_equivariant_group_action (hK : Function.Surjective (Int.cast : ℤ → K)) {Γ : Type} [Group Γ]
    (a : T.SubspaceSystemAction Γ) :
    ∃ b : SubspaceSystem.SubspaceSystemAction Γ r.M.toSubspaceSystem,
      (∀ g ι [Fintype ι] (B : r.M.Sub ι), RankedSubspaceSystem.subspaceRank (M := r.M) ((b.hom g).app ι B) = RankedSubspaceSystem.subspaceRank B) ∧
      ∀ g ι [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
        (b.hom g).app ι (r.ρ S) = r.ρ (a.app g S) := by
  have lift : ∀ {ι κ} (t : Matrix κ ι K), ∃ t' : Matrix κ ι ℤ, castIntMatrix K t' = t := fun t =>
    hK.comp_left.comp_left t
  let hom : Γ → r.M.toSubspaceSystem.Hom r.M.toSubspaceSystem := fun g =>
    { app := fun ι _ => r.iso a g (ι := ι)
      app_map_eq := fun t X => by
        obtain ⟨t', rfl⟩ := lift t
        exact r.drop_unit_coordinate_comap a g t' X
      app_pullback_eq := fun t Y => by
        obtain ⟨t', rfl⟩ := lift t
        exact r.drop_unit_coordinate_matrix_map a g t' Y }
  refine ⟨⟨hom, fun ι _ B => ?_, fun g h ι _ B => ?_⟩, fun g ι _ B => ?_,
    fun g ι _ S hS ho => r.reduced_action_apply_reduction a g hS ho⟩ <;> obtain ⟨S, hS, ho, rfl⟩ := r.surj B
  · exact (r.reduced_action_apply_reduction a 1 hS ho).trans (congrArg r.ρ (a.one S hS))
  · show r.limitComparison a (g * h) (r.ρ S) = r.limitComparison a g (r.limitComparison a h (r.ρ S))
    rw [r.reduced_action_apply_reduction a _ hS ho, r.reduced_action_apply_reduction a h hS ho, r.reduced_action_apply_reduction a g (a.mem h S hS) (action_le_base_pow_of_le a h hS ho),
      a.mul g h S hS]
  · show RankedSubspaceSystem.subspaceRank (r.limitComparison a g (r.ρ S)) = _
    rw [r.reduced_action_apply_reduction a g hS ho, r.reduce_preserves_rank _ (a.mem g S hS) (action_le_base_pow_of_le a g hS ho), r.reduce_preserves_rank S hS ho, endomorphismRank, endomorphismRank,
      ← a.rel g S hS _ (T.shift_mem_closed 1 _ base_pow_mem_closed), a.action_fixes_shift_base_pow]
end SubspaceReduction
end ClosedSubspaceSystem

end Shukta
end
end
end

section
@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Shukta.ShiftedRankCalculus
open SubspaceSystem SubspaceSystem.Sub ClosedSubspaceSystem
variable {T : ClosedSubspaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' X Y : T.toSubspaceSystem.Sub ι}
    {n : T.toSubspaceSystem.Sub Unit}

theorem signed_rel_rank_self (X : T.toSubspaceSystem.Sub ι) : T.signedRelRank X X = 0 := sub_self _

theorem signed_rel_rank_eq_neg_of_le (h : X ≤ Y) : T.signedRelRank X Y = -(T.rel Y X).toReal := by
  simp [ClosedSubspaceSystem.signedRelRank, T.rel_eq_zero_of_le h]

theorem signed_rel_rank_eq_of_ge (h : Y ≤ X) : T.signedRelRank X Y = (T.rel X Y).toReal := by
  simp [ClosedSubspaceSystem.signedRelRank, T.rel_eq_zero_of_le h]

theorem signed_rel_rank_mono_left (h : X ≤ Y) (hX : T.rel S X ≠ ∞) (hY : T.rel Y S ≠ ∞) : T.signedRelRank X S ≤ T.signedRelRank Y S :=
  sub_le_sub (ENNReal.toReal_mono hY (T.rel_le_rel_of_left_le h S)) (ENNReal.toReal_mono hX (T.rel_le_rel_of_right_ge S h))

theorem rel_ne_top_trans {Z : T.toSubspaceSystem.Sub ι} (h : T.rel X Y ≠ ∞) (h' : T.rel Y Z ≠ ∞) : T.rel X Z ≠
    ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (T.rel_triangle_bound X Y Z)

theorem relative_rank_ne_top (hX : X ∈ T.C ι) (hY : Y ∈ T.L ι) : T.rel X Y ≠ ∞ :=
    rel_ne_top_trans (rel_closed_base_pow_ne_top hX) (T.fin Y hY).2

theorem origin_mem_unit_lattice : T.o ∈ T.L Unit := by simpa only [ClosedSubspaceSystem.subspace_pow_unit_eq] using T.base_pow_mem_lattice Unit

theorem endomorphism_rank_mono_of_closed (hS' : T.IsSaturatedSubspace S') (h : S ≤ S') : T.endomorphismRank S ≤ T.endomorphismRank S' :=
    ENNReal.toReal_mono (relative_rank_ne_top hS'.1 (shift_mem_lattice 1 (T.base_pow_mem_lattice ι))) (T.rel_le_rel_of_left_le h _)

theorem saturate_eq_self_of_saturated (hS : T.IsSaturatedSubspace S) : T.saturateSubspace S = S :=
    le_antisymm (saturateSubspace_le_of_saturated hS.1 hS le_rfl) (saturateSubspace_spec hS.1 hS.2.1).2.1

theorem shift_saturated_inf_shift_base (hS : T.IsSaturatedSubspace S) {r s : ℝ} (h : r ≤ s) : T.approx_tensor_pow r S ⊓ T.approx_tensor_pow s (T.o.pow ι) =
    T.approx_tensor_pow s S := by
  rw [← add_sub_cancel r s, shift_add_closed _ _ base_pow_mem_closed, shift_add_closed _ _ hS.1,
    ← hS.2.2 (s - r) (sub_nonneg.2 h), shift_inf_closed _ hS.1 (T.shift_mem_closed _ _ base_pow_mem_closed)]

/-- The relative rank between two shifts of a saturated subspace is the shift difference times its rank, converted to an extended nonnegative real. -/
theorem rel_two_shifts_of_saturated (hS : T.IsSaturatedSubspace S) (r s : ℝ) :
    T.rel (T.approx_tensor_pow r S) (T.approx_tensor_pow s S) = ENNReal.ofReal ((s - r) * T.endomorphismRank S) := by
  rcases le_total r s with h | h
  · have e := ClosedSubspaceSystem.rel_shift_closed_eq r hS.1 (T.shift_mem_closed (s - r) S hS.1)
    rw [← shift_add_closed _ _ hS.1, add_sub_cancel] at e
    rw [e, hS.rel_shift_closed_eq (sub_nonneg.2 h)]
  · rw [T.rel_eq_zero_of_le (shift_anti_closed h hS.1), eq_comm, ENNReal.ofReal_eq_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) ENNReal.toReal_nonneg

theorem rel_shift_saturated_self (hS : T.IsSaturatedSubspace S) (r : ℝ) : T.rel (T.approx_tensor_pow r S) S = ENNReal.ofReal (-r * T.endomorphismRank S) :=
    by
  simpa only [shift_zero_closed hS.1, zero_sub] using rel_two_shifts_of_saturated hS r 0

theorem rel_saturated_self_shift (hS : T.IsSaturatedSubspace S) (r : ℝ) : T.rel S (T.approx_tensor_pow r S) = ENNReal.ofReal (r * T.endomorphismRank S) :=
    by
  simpa only [shift_zero_closed hS.1, sub_zero] using rel_two_shifts_of_saturated hS 0 r

theorem signed_rel_neg_shift_saturated (hS : T.IsSaturatedSubspace S) (φ : ℝ) : T.signedRelRank (T.approx_tensor_pow (-φ) S) S = φ * T.endomorphismRank S := by
  rw [ClosedSubspaceSystem.signedRelRank, rel_shift_saturated_self hS, rel_saturated_self_shift hS, neg_neg, neg_mul, ENNReal.toReal_ofReal',
    ENNReal.toReal_ofReal', max_zero_sub_max_neg_zero_eq_self]

theorem endomorphism_rank_add_le {S'' : T.toSubspaceSystem.Sub ι} (hS : T.IsSaturatedSubspace S) (hS' : T.IsSaturatedSubspace S') (hS'' : T.IsSaturatedSubspace S'')
    (h : S ⊔ S' ≤ S'') :
    T.endomorphismRank S + T.endomorphismRank S' ≤ T.endomorphismRank S'' + T.endomorphismRank (S ⊓ S') := by
  have e := saturatedRank_saturate_modular hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [saturate_eq_self_of_saturated hS, saturate_eq_self_of_saturated hS', saturate_eq_self_of_saturated (hS.meet_closed hS')] at e
  linarith [endomorphism_rank_mono_of_closed hS'' (saturateSubspace_le_of_saturated ((T.C ι).sup_mem hS.1 hS'.1) hS'' h)]

/-- For a map into a saturated target, the source rank is bounded by the rank of the restricted kernel plus the target rank. -/
theorem endo_rank_le_kernel_rank_add_target (t : Matrix κ ι ℤ) {B : T.toSubspaceSystem.Sub κ} (hS : T.IsSaturatedSubspace S)
    (hK : T.IsSaturatedSubspace (S ⊓ pullbackTensorValuation t ⊥))
    (hB : T.IsSaturatedSubspace B) (h : S.map t ≤ B) : T.endomorphismRank S ≤ T.endomorphismRank (S ⊓ pullbackTensorValuation t ⊥) + T.endomorphismRank B := by
  have e := saturatedRank_saturate_rank_nullity t hS.1 hS.2.1
  rw [saturate_eq_self_of_saturated hS, saturate_eq_self_of_saturated hK] at e
  linarith [endomorphism_rank_mono_of_closed hB (saturateSubspace_le_of_saturated (T.map_mem_closed t S hS.1) hB h)]

theorem rel_shift_saturated_lattice_ne_top (hS : T.IsSaturatedSubspace S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.rel (T.approx_tensor_pow φ S) (n.pow ι) ≠
    ∞ := relative_rank_ne_top (T.shift_mem_closed φ S hS.1) (ClosedSubspaceSystem.pow_mem_lattice_of_mem hn)

theorem rel_shift_inf_lattice_pow_ne_top (hS : T.IsSaturatedSubspace S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    T.rel (T.approx_tensor_pow φ S) (n.pow ι ⊓ T.approx_tensor_pow φ S) ≠ ∞ := by
  rw [inf_comm, T.rel_eq_rel_inf_right]
  exact rel_shift_saturated_lattice_ne_top hS hn φ

theorem rel_ne_top_of_le_shift_saturated (hS : T.IsSaturatedSubspace S) {φ : ℝ} (h : X ≤ T.approx_tensor_pow φ S) : T.rel X S ≠ ∞ :=
    ne_top_of_le_ne_top (by simp [rel_shift_saturated_self hS]) (T.rel_le_rel_of_left_le h S)

theorem rel_self_inf_shift_lattice_ne_top (hS : T.IsSaturatedSubspace S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    T.rel S (n.pow ι ⊓ T.approx_tensor_pow φ S) ≠ ∞ :=
    rel_ne_top_trans (by simp [rel_saturated_self_shift hS]) (rel_shift_inf_lattice_pow_ne_top hS hn φ)

/-- The signed rank of a shifted saturated subspace intersected with a lattice power equals its shift contribution minus the lost relative rank. -/
theorem signed_rel_inf_shift_eq_rank_sub_rel (hS : T.IsSaturatedSubspace S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.signedRelRank (n.pow ι ⊓ T.approx_tensor_pow (-φ) S) S =
    φ * T.endomorphismRank S - (T.rel (T.approx_tensor_pow (-φ) S) (n.pow ι)).toReal := by
  have hQP : n.pow ι ⊓ T.approx_tensor_pow (-φ) S ≤ T.approx_tensor_pow (-φ) S := inf_le_right
  rw [signedRelRank_add_trans ((T.rel_eq_zero_of_le hQP).trans_ne ENNReal.zero_ne_top) (rel_shift_inf_lattice_pow_ne_top hS hn _)
      (rel_ne_top_of_le_shift_saturated hS le_rfl) ((rel_saturated_self_shift hS _).trans_ne ENNReal.ofReal_ne_top),
    signed_rel_rank_eq_neg_of_le hQP, signed_rel_neg_shift_saturated hS, inf_comm, T.rel_eq_rel_inf_right]
  ring

theorem signed_rel_inf_shift_le_base_rel (hS : T.IsSaturatedSubspace S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : 0 ≤ φ) :
    T.signedRelRank (n.pow ι ⊓ T.approx_tensor_pow (-φ) S) S ≤ (T.rel (n.pow ι) (T.o.pow ι)).toReal := by
  have hP : T.approx_tensor_pow (-φ) S ⊓ T.o.pow ι = S := by
    simpa only [shift_zero_closed base_pow_mem_closed, shift_zero_closed hS.1] using shift_saturated_inf_shift_base hS (neg_nonpos.2 h)
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono (T.fin _ (pow_mem_lattice_of_mem hn)).1
    ((T.rel_eq_of_inf_eq (by rw [inf_assoc, inf_assoc, hP, inf_eq_right.2 (hP.symm.le.trans inf_le_left)])).trans_le (T.rel_le_rel_of_left_le inf_le_left _)))

theorem threshold_indicator_eq_Ioc_difference (hS : T.IsSaturatedSubspace S) {φ ψ : ℝ} (h : n ≤ T.approx_tensor_pow (-φ) T.o) (hψ : φ ≤ ψ) :
    n.pow ι ⊓ T.approx_tensor_pow (-ψ) S = n.pow ι ⊓ T.approx_tensor_pow (-φ) S := by
  rw [← shift_saturated_inf_shift_base hS (neg_le_neg hψ), inf_comm (T.approx_tensor_pow (-ψ) S), ← inf_assoc,
    inf_eq_left.2 ((pow_mono_of_le h).trans_eq (shift_pow_closed _ (T.lattice_le_closed Unit origin_mem_unit_lattice)).symm)]



end Shukta.ShiftedRankCalculus
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace Shukta.ShiftedRankCalculus
open SubspaceSystem SubspaceSystem.Sub ClosedSubspaceSystem
variable {T : ClosedSubspaceSystem} {n : T.toSubspaceSystem.Sub Unit}

def drop (A B : T.toSubspaceSystem.Sub Unit) (r : ℝ) : ℝ := (T.rel A (T.approx_tensor_pow (-r) B)).toReal

theorem drop_nonneg (A B : T.toSubspaceSystem.Sub Unit) (r : ℝ) : 0 ≤ drop A B r := ENNReal.toReal_nonneg

theorem valued_lattice_rel_shift_eq_drop (A B : T.L Unit) (r : ℝ) : ContinuousValuedLattice.rel A (ShiftedValuedLattice.shift r B) = drop A.1 B.1 r := by
  rw [drop, T.shift_eq_lattice_shift_neg, neg_neg, ShiftedLatticeSystem.rel_eq_ofReal_lattice_rel, ENNReal.toReal_ofReal (ContinuousValuedLattice.rel_nonneg _ _)]
  rfl


theorem coe_shifted_valued_lattice_base : (ShiftedValuedLattice.base : T.L Unit).1 = T.o := ClosedSubspaceSystem.subspace_pow_unit_eq T.o

variable {A A' B B' : T.toSubspaceSystem.Sub Unit}

theorem drop_antitone (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : Antitone (drop A B) := fun r _ h =>
  ENNReal.toReal_mono (ShiftedLatticeSystem.relative_rank_ne_top (N := T.toShiftedLatticeSystem) ⟨A, hA⟩ ⟨_, shift_mem_lattice (-r) hB⟩)
    (T.rel_le_rel_of_right_ge A (shift_anti_closed (neg_le_neg h) (T.lattice_le_closed _ hB)))

/-- Makes a point of the shifted lattice space from a lattice member bounded between opposite shifts of the base. -/
def pointOfShiftBounds (hn : n ∈ T.L Unit) {φ : ℝ} (h : T.approx_tensor_pow φ T.o ≤ n) (h' : n ≤ T.approx_tensor_pow (-φ) T.o) : T.toShiftedLatticeSystem.X :=
  have H := ShiftedLatticeFiltration.integrable_shift_tails_of_between (F := .shift (-φ) .o) (G := .shift φ .o) (a := (⟨n, hn⟩ : T.L Unit))
    (by rw [← coe_shifted_valued_lattice_base, T.shift_eq_lattice_shift_neg] at h; exact h) (by rw [← coe_shifted_valued_lattice_base, T.shift_eq_lattice_shift_neg, neg_neg] at h'; exact h')
  ⟨⟨n, hn⟩, fun s hs => ((shift_zero_closed (T.lattice_le_closed _ hn)).ge.trans (shift_anti_closed (neg_nonpos.2 hs) (T.lattice_le_closed _ hn))).trans
    (neg_neg s ▸ T.shift_eq_lattice_shift_neg (-s) ⟨n, hn⟩).le, H.1, H.2⟩


def trunc (x : T.toShiftedLatticeSystem.X) (φ : ℕ) : T.toShiftedLatticeSystem.X :=
  pointOfShiftBounds (n := x.pt.1 ⊓ T.approx_tensor_pow (-(φ : ℝ)) T.o ⊔ T.approx_tensor_pow φ T.o) (φ := φ)
    ((T.L Unit).sup_mem ((T.L Unit).inf_mem x.pt.2 (shift_mem_lattice _ origin_mem_unit_lattice)) (shift_mem_lattice _ origin_mem_unit_lattice)) le_sup_right
    (sup_le inf_le_right (shift_anti_closed (neg_le_self φ.cast_nonneg) (T.lattice_le_closed _ origin_mem_unit_lattice)))

theorem tendsto_trunc_symm_rel_zero (x : T.toShiftedLatticeSystem.X) :
    Tendsto (fun φ => T.rel (trunc x φ).pt.1 x.pt.1 + T.rel x.pt.1 (trunc x φ).pt.1) atTop (𝓝 0) := by
  have tails := (T.tails x.pt.1 x.pt.2).comp tendsto_natCast_atTop_atTop
  simp only [ClosedSubspaceSystem.subspace_pow_unit_eq] at tails
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tails (fun _ => bot_le) fun φ => ?_
  simp only [Function.comp_apply, trunc, pointOfShiftBounds]
  rw [add_comm]
  generalize T.approx_tensor_pow (-(φ : ℝ)) T.o = P
  generalize T.approx_tensor_pow (φ : ℝ) T.o = Q
  generalize x.pt.1 = X
  refine add_le_add ((T.rel_triangle_bound X (X ⊓ P) _).trans ?_) ((T.rel_triangle_bound _ (Q ⊔ X) X).trans ?_)
  · rw [T.rel_eq_zero_of_le le_sup_left, add_zero]
    simpa only [inf_idem, inf_comm P] using T.rel_inf_inf_le X P X
  · rw [T.rel_eq_zero_of_le (sup_le (inf_le_left.trans le_sup_right) le_sup_left), zero_add]
    simpa only [sup_idem] using T.rel_sup_sup_le Q X X

/-- The two drop profiles between a point and its truncation are dominated by the sum of the profiles against the origin. -/
theorem trunc_drop_sum_le_origin_drop_sum (x : T.toShiftedLatticeSystem.X) (φ : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r ≤ drop T.o x.pt.1 r + drop x.pt.1 T.o r := by
  have hC := T.lattice_le_closed _ origin_mem_unit_lattice
  let O : T.L Unit := ⟨T.o, origin_mem_unit_lattice⟩
  let P : T.L Unit := ⟨_, shift_mem_lattice (-(φ : ℝ)) origin_mem_unit_lattice⟩
  let Q : T.L Unit := ⟨_, shift_mem_lattice (φ : ℝ) origin_mem_unit_lattice⟩
  have hx : x.pt ≤ ShiftedValuedLattice.shift r x.pt := x.chain r hr
  have h₁ : Q ≤ O := T.shift_le_self_of_nonneg _ φ.cast_nonneg _ hC
  have h₂ : O ≤ P := (shift_zero_closed hC).ge.trans (shift_anti_closed (neg_nonpos.2 φ.cast_nonneg) hC)
  rw [← valued_lattice_rel_shift_eq_drop (trunc x φ).pt, ← valued_lattice_rel_shift_eq_drop x.pt (trunc x φ).pt, ← valued_lattice_rel_shift_eq_drop O, ← valued_lattice_rel_shift_eq_drop x.pt O]
  refine add_le_add ?_ ?_
  · refine (ContinuousValuedLattice.rel_sup_left_le_add (x.pt ⊓ P) Q _).trans ?_
    rw [ContinuousValuedLattice.rel_eq_zero_of_le (inf_le_left.trans hx), zero_add]
    exact ContinuousValuedLattice.rel_le_rel_of_left_le h₁ _
  · have le : x.pt ⊓ ShiftedValuedLattice.shift r O ≤ ShiftedValuedLattice.shift r (x.pt ⊓ P ⊔ Q) := by
      rw [OrderIso.map_sup, OrderIso.map_inf]
      exact le_sup_of_le_left (inf_le_inf hx ((ShiftedValuedLattice.shift r).monotone h₂))
    refine (ContinuousValuedLattice.rel_le_rel_of_right_ge _ le).trans_eq ?_
    rw [ContinuousValuedLattice.rel, ContinuousValuedLattice.rel, ← inf_assoc, inf_idem]

theorem tendsto_point_trunc (x : T.toShiftedLatticeSystem.X) : Tendsto (trunc x) atTop (𝓝 x) := by
  have hx := x.pt.2
  have hG : IntegrableOn (fun r => drop T.o x.pt.1 r + drop x.pt.1 T.o r) (Ioi 0) :=
    ((ShiftedLatticeFiltration.integrableOn_shift_loss_pos ShiftedLatticeFiltration.o x).add (ShiftedLatticeFiltration.integrableOn_shift_loss_pos x ShiftedLatticeFiltration.o)).congr_fun
      (fun r _ => by simp only [Pi.add_apply, ShiftedLatticeFiltration.local_scalar_map_eq_valuation_shift, valued_lattice_rel_shift_eq_drop, ShiftedLatticeFiltration.origin_point_eq_shift_base, coe_shifted_valued_lattice_base]) measurableSet_Ioi
  have lim : Tendsto (fun φ : ℕ => ∫ r in Ioi (0:ℝ),
      (drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r)) atTop (𝓝 (∫ _ in Ioi (0:ℝ), (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun φ => ((drop_antitone (trunc x φ).pt.2 hx).add
      (drop_antitone hx (trunc x φ).pt.2)).measurable.aestronglyMeasurable) hG (fun φ => ?_) ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      rw [Real.norm_of_nonneg (add_nonneg (drop_nonneg _ _ _) (drop_nonneg _ _ _))]
      exact trunc_drop_sum_le_origin_drop_sum x φ hr.le
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      have up := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_trunc_symm_rel_zero x)
      rw [ENNReal.toReal_zero] at up
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up
        (fun φ => add_nonneg (drop_nonneg _ _ _) (drop_nonneg _ _ _)) fun φ => ?_
      have ht := (trunc x φ).pt.2
      refine (add_le_add (drop_antitone ht hx hr.le) (drop_antitone hx ht hr.le)).trans_eq ?_
      rw [drop, drop, neg_zero, shift_zero_closed (T.lattice_le_closed _ hx), shift_zero_closed (T.lattice_le_closed _ ht), Function.comp_apply, ENNReal.toReal_add
        (ShiftedLatticeSystem.relative_rank_ne_top (N := T.toShiftedLatticeSystem) _ _) (ShiftedLatticeSystem.relative_rank_ne_top (N := T.toShiftedLatticeSystem) _ _)]
  have := (lim.const_mul 2).sqrt
  rw [integral_zero, mul_zero, Real.sqrt_zero] at this
  exact tendsto_iff_dist_tendsto_zero.2 <| this.congr fun φ => by simp only [ShiftedLatticeFiltration.dist_eq_sqrt_integrated_shift_loss, ShiftedLatticeFiltration.local_scalar_map_eq_valuation_shift, valued_lattice_rel_shift_eq_drop]

end Shukta.ShiftedRankCalculus
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space ShiftedRankCalculus
namespace ClosedSubspaceSystem
variable (T : ClosedSubspaceSystem) {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The limiting signed relative rank of a saturated subspace intersected with a lattice power after shifting the subspace outward. -/
def latticeDegree (S : T.toSubspaceSystem.Sub ι) (n : T.toSubspaceSystem.Sub Unit) : ℝ :=
  limUnder atTop fun φ : ℝ => T.signedRelRank (n.pow ι ⊓ T.approx_tensor_pow (-φ) S) S

/-- A subspace satisfies this predicate when it lies between the positive and negative shifts of the base at the given radius. -/
def IsBoundedByBaseShifts (n : T.toSubspaceSystem.Sub Unit) (φ : ℝ) : Prop := T.approx_tensor_pow φ T.o ≤ n ∧ n ≤ T.approx_tensor_pow (-φ) T.o

variable {T} {S S' : T.toSubspaceSystem.Sub ι} {n n' : T.toSubspaceSystem.Sub Unit}

theorem signed_rel_inf_shift_monotone (hS : T.IsSaturatedSubspace S) (hn : n ∈ T.L Unit) :
    Monotone fun φ : ℝ => T.signedRelRank (n.pow ι ⊓ T.approx_tensor_pow (-φ) S) S := fun _ _ h =>
  signed_rel_rank_mono_left (inf_le_inf_left _ (shift_anti_closed (neg_le_neg h) hS.1)) (rel_self_inf_shift_lattice_ne_top hS hn _)
    (rel_ne_top_of_le_shift_saturated hS inf_le_right)

/-- The signed rank of the clipped shifts of a saturated subspace converges to its degree against the given lattice member. -/
theorem tendsto_signed_rel_to_lattice_degree (hS : T.IsSaturatedSubspace S) (hn : n ∈ T.L Unit) :
    Tendsto (fun φ : ℝ => T.signedRelRank (n.pow ι ⊓ T.approx_tensor_pow (-φ) S) S) atTop (𝓝 (T.latticeDegree S n)) := by
  have mono := signed_rel_inf_shift_monotone hS hn
  have h := tendsto_atTop_ciSup mono ⟨_, Set.forall_mem_range.2 fun φ =>
    (mono (le_max_left φ 0)).trans (signed_rel_inf_shift_le_base_rel hS hn (le_max_right φ 0))⟩
  rwa [latticeDegree, h.limUnder_eq]

private theorem tendsto_shift_rank_sub_rel_to_degree (hS : T.IsSaturatedSubspace S) (hn : n ∈ T.L Unit) :
    Tendsto (fun φ : ℝ => φ * T.endomorphismRank S - (T.rel (T.approx_tensor_pow (-φ) S) (n.pow ι)).toReal) atTop
      (𝓝 (T.latticeDegree S n)) :=
  (tendsto_signed_rel_to_lattice_degree hS hn).congr fun φ => signed_rel_inf_shift_eq_rank_sub_rel hS hn φ

/-- The clipped signed rank is the degree defect of the lattice power minus that of the enlarged lattice, plus the shift contribution. -/
theorem signed_rel_inf_eq_degree_defects (hS : T.IsSaturatedSubspace S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    n.pow ι ⊔ T.approx_tensor_pow (-φ) S ∈ T.L ι ∧ T.signedRelRank (n.pow ι ⊓ T.approx_tensor_pow (-φ) S) S =
      T.toShiftedLatticeSystem.integerMatrixDegreeDefect (n.pow ι) - T.toShiftedLatticeSystem.integerMatrixDegreeDefect (n.pow ι ⊔ T.approx_tensor_pow (-φ) S) + φ * T.endomorphismRank S := by
  have hN := pow_mem_lattice_of_mem (ι := ι) hn
  have mem : n.pow ι ⊔ T.approx_tensor_pow (-φ) S ∈ T.L ι :=
    (mem_lattice_iff_rel_base_ne_top ((T.C ι).sup_mem (T.lattice_le_closed ι hN) (T.shift_mem_closed _ S hS.1))).2
      (ne_top_of_le_ne_top (T.fin _ hN).2 (T.rel_le_rel_of_right_ge _ le_sup_left))
  have e := signedRelRank_eq_defect_sub mem hN
  rw [signed_rel_rank_eq_of_ge le_sup_left, T.rel_sup_left_eq] at e
  exact ⟨mem, by rw [signed_rel_inf_shift_eq_rank_sub_rel hS hn]; linarith⟩

theorem lattice_degree_eq_of_upper_shift_bound (hS : T.IsSaturatedSubspace S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : n ≤ T.approx_tensor_pow (-φ) T.o) :
    T.latticeDegree S n = T.signedRelRank (n.pow ι ⊓ T.approx_tensor_pow (-φ) S) S :=
  tendsto_nhds_unique (tendsto_signed_rel_to_lattice_degree hS hn) (tendsto_const_nhds.congr'
    ((eventually_ge_atTop φ).mono fun _ hψ => (congrArg (T.signedRelRank · S) (threshold_indicator_eq_Ioc_difference hS h hψ)).symm))

theorem signed_rel_le_lattice_degree (hS : T.IsSaturatedSubspace S) (hn : n ∈ T.L Unit) {φ : ℝ} {X : T.toSubspaceSystem.Sub ι}
    (h₁ : X ≤ n.pow ι) (h₂ : X ≤ T.approx_tensor_pow (-φ) S) (hX : T.rel S X ≠ ∞) : T.signedRelRank X S ≤ T.latticeDegree S n :=
  (signed_rel_rank_mono_left (le_inf h₁ h₂) hX (rel_ne_top_of_le_shift_saturated hS inf_le_right)).trans
    ((signed_rel_inf_shift_monotone hS hn).ge_of_tendsto (tendsto_signed_rel_to_lattice_degree hS hn) φ)

theorem lattice_degree_at_origin (hS : T.IsSaturatedSubspace S) : T.latticeDegree S T.o = 0 := by
  rw [lattice_degree_eq_of_upper_shift_bound hS origin_mem_unit_lattice (φ := 0) (by rw [neg_zero, shift_zero_closed (T.lattice_le_closed _ origin_mem_unit_lattice)]),
    neg_zero, shift_zero_closed hS.1, inf_eq_right.2 hS.2.1, signed_rel_rank_self]

theorem lattice_degree_bot (hn : n ∈ T.L Unit) : T.latticeDegree (⊥ : T.toSubspaceSystem.Sub ι) n = 0 :=
  tendsto_nhds_unique (tendsto_signed_rel_to_lattice_degree isSaturated_bot_and_rank_zero.1 hn)
    (tendsto_const_nhds.congr fun φ => by rw [shift_bot_eq_bot, inf_bot_eq, signed_rel_rank_self])

theorem lattice_degree_base_pow (hn : n ∈ T.L Unit) :
    T.latticeDegree (T.o.pow ι) n = Fintype.card ι * T.toShiftedLatticeSystem.integerMatrixDegreeDefect n := by
  have hN := pow_mem_lattice_of_mem (ι := ι) hn
  have hO := isSaturated_base_pow_and_rank (T := T) (ι := ι)
  have e : T.toShiftedLatticeSystem.integerMatrixDegreeDefect (n.pow ι) = Fintype.card ι * T.toShiftedLatticeSystem.integerMatrixDegreeDefect n := by
    simp only [ShiftedLatticeSystem.integerMatrixDegreeDefect, T.rel_pow_eq_fintype_card_mul, subspace_pow_unit_eq, ENNReal.toReal_mul,
      ENNReal.toReal_natCast]
    ring
  have t := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails _ hN)
    (fun _ => zero_le) fun _ => le_self_add
  have t0 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t).const_sub
    (T.toShiftedLatticeSystem.integerMatrixDegreeDefect (n.pow ι))
  rw [ENNReal.toReal_zero, sub_zero, e] at t0
  refine tendsto_nhds_unique (tendsto_signed_rel_to_lattice_degree hO.1 hn) (t0.congr fun φ => ?_)
  obtain ⟨mem, h⟩ := signed_rel_inf_eq_degree_defects hO.1 hn φ
  have e2 := signedRelRank_eq_defect_sub mem (shift_mem_lattice (-φ) (T.base_pow_mem_lattice ι))
  rw [signed_rel_rank_eq_of_ge le_sup_right, T.rel_sup_right_eq, defect_shift_closed_eq _ (T.base_pow_mem_lattice ι), ShiftedLatticeSystem.defect_base_pow_eq_zero] at e2
  rw [h, hO.2, Function.comp_apply]
  linarith

theorem lattice_degree_shift_lattice_add (hS : T.IsSaturatedSubspace S) (hn : n ∈ T.L Unit) (ϑ : ℝ) :
    T.latticeDegree S (T.approx_tensor_pow (-ϑ) n) = T.latticeDegree S n + ϑ * T.endomorphismRank S := by
  refine tendsto_nhds_unique (tendsto_shift_rank_sub_rel_to_degree hS (shift_mem_lattice _ hn)) ((((tendsto_shift_rank_sub_rel_to_degree hS hn).comp
    (tendsto_atTop_add_const_right _ (-ϑ) tendsto_id)).add_const (ϑ * T.endomorphismRank S)).congr fun φ => ?_)
  rw [Function.comp_apply, id, ← shift_pow_closed _ (T.lattice_le_closed _ hn), show -φ = -ϑ + -(φ + -ϑ) by ring,
    shift_add_closed _ _ hS.1, rel_shift_closed_eq _ (T.shift_mem_closed _ _ hS.1) (coordinate_power_mem_system (T.lattice_le_closed _ hn))]
  ring

theorem lattice_degree_direct_sum_add {S' : T.toSubspaceSystem.Sub κ} (hS : T.IsSaturatedSubspace S) (hS' : T.IsSaturatedSubspace S') (hn : n ∈ T.L Unit) :
    T.latticeDegree (S.degree_direct_sum_of_generated S') n = T.latticeDegree S n + T.latticeDegree S' n :=
  tendsto_nhds_unique (tendsto_shift_rank_sub_rel_to_degree (hS.degree_direct_sum_of_generated hS').1 hn)
    (((tendsto_shift_rank_sub_rel_to_degree hS hn).add (tendsto_shift_rank_sub_rel_to_degree hS' hn)).congr fun φ => by
      rw [(hS.degree_direct_sum_of_generated hS').2, shift_directSum_closed _ hS.1 hS'.1, SubspaceSystem.Sub.subspace_pow_sum, T.rel_direct_sum_direct_sum,
        ENNReal.toReal_add (rel_shift_saturated_lattice_ne_top hS hn _) (rel_shift_saturated_lattice_ne_top hS' hn _)]
      ring)

theorem lattice_degree_sub_le_card_mul_rel (hS : T.IsSaturatedSubspace S) (hn : n ∈ T.L Unit) (hn' : n' ∈ T.L Unit) :
    T.latticeDegree S n - T.latticeDegree S n' ≤ Fintype.card ι * (T.rel n n').toReal := by
  refine le_of_tendsto' ((tendsto_shift_rank_sub_rel_to_degree hS hn).sub (tendsto_shift_rank_sub_rel_to_degree hS hn')) fun φ => ?_
  have h := ENNReal.toReal_le_add (T.rel_pow_eq_fintype_card_mul ι n n' ▸ T.rel_triangle_bound (T.approx_tensor_pow (-φ) S) (n.pow ι) (n'.pow ι))
    (rel_shift_saturated_lattice_ne_top hS hn (-φ)) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ShiftedRankCalculus.relative_rank_ne_top (T.lattice_le_closed _ hn) hn'))
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  linarith


/-- The sum of two degrees, corrected by the finite rank loss of the join, is bounded by the target and intersection degrees. -/
theorem lattice_degree_add_le_of_sup_le {S'' : T.toSubspaceSystem.Sub ι} (hS : T.IsSaturatedSubspace S) (hS' : T.IsSaturatedSubspace S') (hS'' : T.IsSaturatedSubspace S'')
    (h : S ⊔ S' ≤ S'') (hfin : T.rel S'' (S ⊔ S') ≠ ∞) (hn : n ∈ T.L Unit) :
    T.latticeDegree S n + T.latticeDegree S' n - (T.rel S'' (S ⊔ S')).toReal ≤ T.latticeDegree S'' n + T.latticeDegree (S ⊓ S') n := by
  refine le_of_tendsto_of_tendsto (((tendsto_shift_rank_sub_rel_to_degree hS hn).add (tendsto_shift_rank_sub_rel_to_degree hS' hn)).sub_const _)
    ((tendsto_shift_rank_sub_rel_to_degree hS'' hn).add (tendsto_shift_rank_sub_rel_to_degree (hS.meet_closed hS') hn))
    ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have sub := T.rel_sup_add_rel_inf_le (T.approx_tensor_pow (-φ) S) (T.approx_tensor_pow (-φ) S') (n.pow ι)
  rw [← shift_sup_closed _ hS.1 hS'.1, ← shift_inf_closed _ hS.1 hS'.1] at sub
  have upperTriangularBound := T.rel_triangle_bound (T.approx_tensor_pow (-φ) S'') (T.approx_tensor_pow (-φ) (S ⊔ S')) (n.pow ι)
  rw [rel_shift_closed_eq _ hS''.1 ((T.C ι).sup_mem hS.1 hS'.1)] at upperTriangularBound
  have ha := rel_shift_saturated_lattice_ne_top hS hn (-φ)
  have hb := rel_shift_saturated_lattice_ne_top hS' hn (-φ)
  have := ENNReal.toReal_le_add ((add_le_add upperTriangularBound le_rfl).trans ((add_assoc _ _ _).trans_le (add_le_add le_rfl sub))) hfin (ENNReal.add_ne_top.2 ⟨ha, hb⟩)
  rw [ENNReal.toReal_add ha hb,
    ENNReal.toReal_add (rel_shift_saturated_lattice_ne_top hS'' hn _) (rel_shift_saturated_lattice_ne_top (hS.meet_closed hS') hn _)] at this
  beta_reduce
  nlinarith [endomorphism_rank_add_le hS hS' hS'' h]

/-- The source degree is bounded by the kernel and target degrees plus the finite relative rank loss of the image. -/
theorem lattice_degree_le_kernel_add_target (t : Matrix κ ι ℤ) {S' : T.toSubspaceSystem.Sub κ} (hS : T.IsSaturatedSubspace S)
    (hK : T.IsSaturatedSubspace (S ⊓ SubspaceSystem.Sub.pullbackTensorValuation t ⊥))
    (hS' : T.IsSaturatedSubspace S') (h : S.map t ≤ S') (hfin : T.rel S' (S.map t) ≠ ∞) (hn : n ∈ T.L Unit) :
    T.latticeDegree S n ≤ T.latticeDegree (S ⊓ SubspaceSystem.Sub.pullbackTensorValuation t ⊥) n + T.latticeDegree S' n + (T.rel S' (S.map t)).toReal := by
  refine le_of_tendsto_of_tendsto (tendsto_shift_rank_sub_rel_to_degree hS hn)
    (((tendsto_shift_rank_sub_rel_to_degree hK hn).add (tendsto_shift_rank_sub_rel_to_degree hS' hn)).add_const _)
    ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have hMapAddKernelRel := T.rel_map_add_rel_ker_le t (T.approx_tensor_pow (-φ) S) (SubspaceSystem.Sub.matrix_map_pow_le t n)
  rw [← shift_map_closed _ t hS.1, ← shift_bot_eq_bot (-φ), ← shift_inf_comap_closed _ t hS.1 (T.bot_mem' κ)] at hMapAddKernelRel
  have upperTriangularBound := T.rel_triangle_bound (T.approx_tensor_pow (-φ) S') (T.approx_tensor_pow (-φ) (S.map t)) (n.pow κ)
  rw [rel_shift_closed_eq _ hS'.1 (T.map_mem_closed t S hS.1)] at upperTriangularBound
  have := ENNReal.toReal_le_add ((add_le_add upperTriangularBound le_rfl).trans ((add_assoc _ _ _).trans_le (add_le_add le_rfl hMapAddKernelRel))) hfin (rel_shift_saturated_lattice_ne_top hS hn _)
  rw [ENNReal.toReal_add (rel_shift_saturated_lattice_ne_top hS' hn _) (rel_shift_saturated_lattice_ne_top hK hn _)] at this
  beta_reduce
  nlinarith [endo_rank_le_kernel_rank_add_target t hS hK hS' h]

theorem lattice_degree_map_of_left_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1)
    (hS : T.IsSaturatedSubspace S) (hn : n ∈ T.L Unit) : T.latticeDegree (S.map t) n = T.latticeDegree S n := by
  unfold latticeDegree
  congr 1
  funext φ
  rw [shift_map_closed _ t hS.1, inf_comm, ← SubspaceSystem.Sub.subspace_inf_pullback_map, SubspaceSystem.Sub.pow_comap_of_left_inv h, ClosedSubspaceSystem.signedRelRank,
    ClosedSubspaceSystem.signedRelRank, T.rel_matrix_map_of_left_inverse h, T.rel_matrix_map_of_left_inverse h, inf_comm (T.approx_tensor_pow (-φ) S)]

/-- Each shifted lattice point admits explicit bounded truncations converging both in distance and in symmetric relative rank. -/
theorem exists_truncations_tendsto (x : T.toShiftedLatticeSystem.X) : ∃ tr : ℕ → T.toShiftedLatticeSystem.X,
    (∀ φ : ℕ, (tr φ).pt.1 = x.pt.1 ⊓ T.approx_tensor_pow (-(φ : ℝ)) T.o ⊔ T.approx_tensor_pow φ T.o) ∧ Tendsto tr atTop (𝓝 x) ∧
    Tendsto (fun φ => T.rel (tr φ).pt.1 x.pt.1 + T.rel x.pt.1 (tr φ).pt.1) atTop (𝓝 0) :=
  ⟨trunc x, fun _ => rfl, tendsto_point_trunc x, tendsto_trunc_symm_rel_zero x⟩

theorem exists_point_with_subspace (hn : n ∈ T.L Unit) {φ : ℝ} (hb : T.IsBoundedByBaseShifts n φ) :
    ∃ x : T.toShiftedLatticeSystem.X, x.pt.1 = n :=
  ⟨pointOfShiftBounds hn hb.1 hb.2, rfl⟩

theorem to_real_rel_le_point_dist (x x' : T.toShiftedLatticeSystem.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' := by
  have h := ShiftedLatticeFiltration.point_valuation_dist_le_sqrt_rank_dist x x'
  rw [show ShiftedValuedLattice.rank (T.L Unit) = 1 from Nat.cast_eq_one.2 Fintype.card_unit, Real.sqrt_one, one_mul, ContinuousValuedLattice.valuation_distance_eq_rel_add_rel] at h
  rw [ShiftedLatticeSystem.rel_eq_ofReal_lattice_rel, ENNReal.toReal_ofReal (ContinuousValuedLattice.rel_nonneg _ _)]
  linarith [ContinuousValuedLattice.rel_nonneg x'.pt x.pt]


end ClosedSubspaceSystem
end Shukta
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
namespace ValuedFiltration
open MetricCone ContinuousValuedLattice
variable {L : Type*} [NormalizedCompleteValuedLattice L] {s s' : ℝ → L} {x y : ValuedFiltration L}

structure IsLeftConstFiniteRange (s : ℝ → L) : Prop where
  anti : Antitone s
  low : ∃ a, s a = ⊤
  high : ∃ a, s a = ⊥

theorem left_const_endpoints_of_finite_range (h : (range x.step).Finite) : IsLeftConstFiniteRange x.step :=
  let ⟨R, h⟩ := exists_bounded_support_of_finite_range h
  ⟨x.anti, ⟨-R, h.low _ le_rfl⟩, ⟨R + 1, h.high _ (by linarith)⟩⟩

theorem IsLeftConstFiniteRange.exists_bounded_step_tails (h : IsLeftConstFiniteRange s) : ∃ R, 0 ≤ R ∧ (∀ a ≤ -R, s a = ⊤) ∧ ∀ a ≥ R, s a = ⊥ :=
  let ⟨anti, ⟨a, ha⟩, b, hb⟩ := h
  ⟨|a| + |b|, by positivity, fun c hc => top_unique (ha.ge.trans (anti (by linarith [neg_abs_le a, abs_nonneg b]))), fun c hc => bot_unique ((anti (by linarith [le_abs_self b, abs_nonneg a])).trans hb.le)⟩

theorem IsLeftConstFiniteRange.subtractProfiles (h : IsLeftConstFiniteRange s) (c : ℝ) : IsLeftConstFiniteRange fun a => s (a - c) :=
  let ⟨anti, ⟨a, ha⟩, b, hb⟩ := h
  ⟨fun u v huv => anti (by linarith), ⟨a + c, by simpa using ha⟩, b + c, by simpa using hb⟩

theorem IsLeftConstFiniteRange.meet_closed (h : IsLeftConstFiniteRange s) (h' : IsLeftConstFiniteRange s') : IsLeftConstFiniteRange fun a => s a ⊓ s' a :=
  let ⟨R, _, hl, _⟩ := h.exists_bounded_step_tails
  let ⟨R', _, hl', _⟩ := h'.exists_bounded_step_tails
  ⟨h.1.inf h'.1, ⟨-max R R', by rw [hl _ (by simp), hl' _ (by simp), top_inf_eq]⟩, h.3.imp fun _ e => by simp [e]⟩

theorem IsLeftConstFiniteRange.join_closed (h : IsLeftConstFiniteRange s) (h' : IsLeftConstFiniteRange s') : IsLeftConstFiniteRange fun a => s a ⊔ s' a :=
  let ⟨R, _, _, hh⟩ := h.exists_bounded_step_tails
  let ⟨R', _, _, hh'⟩ := h'.exists_bounded_step_tails
  ⟨h.1.sup h'.1, h.2.imp fun _ e => by simp [e], max R R', by rw [hh _ (by simp), hh' _ (by simp), bot_sup_eq]⟩

def realizeFiltration (s : ℝ → L) (a : ℝ) : ℝ := val (s a) - if a < 0 then totalValuation L else 0

private theorem centered_valuation_eq_zero_outside {R : ℝ} (hR : 0 ≤ R) (hl : ∀ a ≤ -R, s a = ⊤) (hh : ∀ a ≥ R, s a = ⊥)
    {a : ℝ} (ha : a ∉ Icc (-R) R) : realizeFiltration s a = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at ha
  rcases ha with ha | ha
  · simp [realizeFiltration, hl a ha.le, show a < 0 by linarith, totalValuation]
  · simp [realizeFiltration, hh a ha.le, NormalizedCompleteValuedLattice.val_bot, show ¬a < 0 by linarith]

private theorem degree_bound_of_finite_filtration (h : Antitone s) : Antitone fun a => val (s a) :=
  fun _ _ hab => val_le_val_of_le (h hab)

private theorem ite_antitone : Antitone fun a : ℝ => if a < 0 then totalValuation L else 0 := fun a b hab => by
  dsimp only
  split_ifs <;> linarith [NormalizedCompleteValuedLattice.total_valuation_nonneg (L := L)]

theorem IsLeftConstFiniteRange.integrable_slope_profile_of_finite_range (h : IsLeftConstFiniteRange s) : Integrable (realizeFiltration s) :=
  let ⟨_, hR, hl, hh⟩ := h.exists_bounded_step_tails
  IntegrableOn.integrable_of_forall_notMem_eq_zero ((((degree_bound_of_finite_filtration h.1).antitoneOn _).integrableOn_isCompact isCompact_Icc).sub (((ite_antitone (L := L)).antitoneOn _).integrableOn_isCompact isCompact_Icc)) fun _ => centered_valuation_eq_zero_outside hR hl hh


/-- For bounded step profiles, the integral of relative rank is the difference between the centered integrals of the first profile and the meet. -/
theorem IsLeftConstFiniteRange.integral_rel_eq_integral_sub_inf (h : IsLeftConstFiniteRange s) (h' : IsLeftConstFiniteRange s') :
    ∫ a, rel (s a) (s' a) = (∫ a, realizeFiltration s a) - ∫ a, realizeFiltration (fun a => s a ⊓ s' a) a := by
  rw [← integral_sub h.integrable_slope_profile_of_finite_range (h.meet_closed h').integrable_slope_profile_of_finite_range]
  simp [realizeFiltration, rel]

/-- For bounded step profiles, the integral of relative rank is the difference between the centered integrals of the join and the second profile. -/
theorem IsLeftConstFiniteRange.integral_rel_eq_integral_sup_sub (h : IsLeftConstFiniteRange s) (h' : IsLeftConstFiniteRange s') :
    ∫ a, rel (s a) (s' a) = (∫ a, realizeFiltration (fun a => s a ⊔ s' a) a) - ∫ a, realizeFiltration s' a := by
  rw [← integral_sub (h.join_closed h').integrable_slope_profile_of_finite_range h'.integrable_slope_profile_of_finite_range]
  simp [rel_eq_val_sup_sub, realizeFiltration]

theorem zero_filtration_support_zero : HasPrimeSupportInClosedInterval (0 : ValuedFiltration L) 0 :=
  ⟨fun a ha => by simp [zero_filtration_step, show a ≤ 0 by linarith],
    fun a ha => by simp [zero_filtration_step, not_le.2 ha]⟩

theorem IsLeftConstFiniteRange.degree_realization_endpoint_identity (h : IsLeftConstFiniteRange x.step) : x.slopeMoment = ∫ a, realizeFiltration x.step a := by
  obtain ⟨R, hR, hl, hh⟩ := h.exists_bounded_step_tails
  have e := pairing_eq_interval_integral_of_bounded hR (hl _ le_rfl) (fun a ha => hh a ha.le) (unitStep ⊤)
  simp only [pairing_unit_step_unit_step, inf_top_eq, slope_moment_unit_step] at e
  rw [cone_pairing_comm, unit_step_top_eq_const_one, pairing_const_eq_mul_moment, one_mul] at e
  have hi : ∫ a in (-R)..R, (if a < 0 then totalValuation L else 0) = R * totalValuation L := by
    rw [intervalIntegral.integral_of_le (by linarith),
      show (fun a : ℝ => if a < 0 then totalValuation L else 0) = (Iio 0).indicator fun _ => totalValuation L from rfl,
      integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, setIntegral_const,
      show Iio 0 ∩ Ioc (-R) R = Ioo (-R) 0 by ext; simp; grind]
    simp [hR]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun _ => centered_valuation_eq_zero_outside hR hl hh,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), e]
  unfold realizeFiltration
  rw [intervalIntegral.integral_sub (degree_bound_of_finite_filtration x.anti).intervalIntegrable (ite_antitone (L := L)).intervalIntegrable, hi, totalValuation]
  ring


theorem ae_eventually_step_eq_of_finite_range (hx : (range x.step).Finite) :
    ∀ᵐ a, ∀ᶠ b in 𝓝 a, x.step b = x.step a := by
  obtain ⟨n, β, -, -, hβ⟩ := exists_strictMono_step_thresholds hx
  filter_upwards [(finite_range β).countable.ae_notMem volume] with a ha
  have : ∀ᶠ b in 𝓝 a, ∀ i, (b ≤ β i ↔ a ≤ β i) := by
    refine eventually_all.2 fun i => (lt_or_gt_of_ne (fun e => ha ⟨i, e.symm⟩ : a ≠ β i)).elim (fun h => (eventually_lt_nhds h).mono fun b hb => iff_of_true hb.le h.le) fun h => (eventually_gt_nhds h).mono fun b hb => iff_of_false hb.not_ge h.not_ge
  filter_upwards [this] with b hb
  rw [hβ b, hβ a]
  exact iSup_congr fun i => iSup_congr_Prop (hb i) fun _ => rfl

theorem finite_range_valued_filtrations_dense : Dense {y : ValuedFiltration L | (range y.step).Finite} :=
  dense_finite_range_filtrations

theorem finite_range_step_translate (hx : (range x.step).Finite) (c : ℝ) : (range (x.translateLevels c).step).Finite :=
  hx.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a - c, (step_translate_levels x c a).symm⟩)

theorem finite_range_zero_step : (range (0 : ValuedFiltration L).step).Finite :=
  (toFinite ({⊤, ⊥} : Set L)).subset (by rintro _ ⟨a, rfl⟩; rw [zero_filtration_step]; split_ifs <;> simp)

theorem finite_range_step_smul (hx : (range x.step).Finite) (t : ℝ≥0) : (range (t • x).step).Finite := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [MetricCone.zero_smul' x]
    exact finite_range_zero_step
  · exact hx.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a / t, (smul_filtration_step ht x a).symm⟩)

theorem isometry_translate_filtration (c : ℝ) : Isometry fun x : ValuedFiltration L => x.translateLevels c :=
  Isometry.of_dist_eq fun x y => dist_translate_translate_eq x y c

theorem continuous_filtration_mean : Continuous (slopeMoment : ValuedFiltration L → ℝ) :=
  (continuous_cone_pairing.comp ((continuous_const (y := (const 1 : ValuedFiltration L))).prodMk continuous_id)).congr
    fun x => by simp [pairing_const_eq_mul_moment]

theorem centered_filtration_zero : (0 : ValuedFiltration L).centerBySlopeMoment = 0 := by
  rw [ValuedFiltration.centerBySlopeMoment, slope_moment_zero, neg_zero, translate_levels_zero]

theorem centered_filtration_smul (t : ℝ≥0) (x : ValuedFiltration L) : (t • x).centerBySlopeMoment = t • x.centerBySlopeMoment := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [MetricCone.zero_smul', MetricCone.zero_smul', centered_filtration_zero]
  · ext a
    simp only [ValuedFiltration.centerBySlopeMoment, step_translate_levels, slope_moment_smul, smul_filtration_step ht]
    congr 1
    field_simp

end ValuedFiltration
end Shukta
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space ValuedFiltration
namespace ClosedSubspaceSystem

/-- Embeds a normalized valued lattice into the saturated unit subspaces while preserving their valuations as ranks. -/
structure SaturatedLatticeEmbedding (T : ClosedSubspaceSystem) (𝔏 : Type) [NormalizedCompleteValuedLattice 𝔏] where
  total_valuation_eq_one : totalValuation 𝔏 = 1
  localSubspaceOrderHom : 𝔏 →o T.toSubspaceSystem.Sub Unit
  pure : ∀ S, T.IsSaturatedSubspace (localSubspaceOrderHom S)
  local_subspace_rank_eq_val : ∀ S, T.endomorphismRank (localSubspaceOrderHom S) = val S

namespace SaturatedLatticeEmbedding
variable {T : ClosedSubspaceSystem}

theorem base_mem_shifted_lattice_unit : T.o ∈ T.L Unit := by simpa only [subspace_pow_unit_eq] using T.base_pow_mem_lattice Unit
theorem origin_mem_closed_subspaces : T.o ∈ T.C Unit := T.lattice_le_closed Unit base_mem_shifted_lattice_unit
theorem base_point_subspace_eq_origin : (ShiftedLatticeFiltration.o : T.toShiftedLatticeSystem.X).pt.1 = T.o := subspace_pow_unit_eq T.o
theorem coe_valued_lattice_shift_eq (r : ℝ) (A : T.L Unit) : (ShiftedValuedLattice.shift r A).1 = T.approx_tensor_pow (-r) A.1 := by
  rw [T.shift_eq_lattice_shift_neg, neg_neg]; rfl
theorem unit_valued_lattice_rank_eq_one : ShiftedValuedLattice.rank (T.L Unit) = 1 := by
  show ((Fintype.card Unit : ℕ) : ℝ) = 1; simp
theorem point_eq_of_subspace_eq {F G : T.toShiftedLatticeSystem.X} (h : F.pt.1 = G.pt.1) : F = G := ShiftedLatticeFiltration.ext (Subtype.ext h)
theorem degree_defect_mono_on_lattice {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) (h : A ≤ B) :
    T.toShiftedLatticeSystem.integerMatrixDegreeDefect A ≤ T.toShiftedLatticeSystem.integerMatrixDegreeDefect B := ContinuousValuedLattice.val_le_val_of_le (show (⟨A, hA⟩ : T.L ι) ≤ ⟨B, hB⟩ from h)
theorem shift_neg_shift_closed {ι : Type} [Fintype ι] {A : T.Sub ι} (hA : A ∈ T.C ι) (c : ℝ) : T.approx_tensor_pow (-c) (T.approx_tensor_pow c A) = A := by
  rw [← shift_add_closed _ _ hA, neg_add_cancel, shift_zero_closed hA]
theorem shift_rel_eq_degree_sub_inf_degree (F G : T.toShiftedLatticeSystem.X) (r : ℝ) :
    ShiftedLatticeFiltration.local_scalar_map_eq_valuation_shift F G r = T.toShiftedLatticeSystem.integerMatrixDegreeDefect F.pt.1 - T.toShiftedLatticeSystem.integerMatrixDegreeDefect (F.pt.1 ⊓ T.approx_tensor_pow (-r) G.pt.1) := by
  rw [ShiftedLatticeFiltration.local_scalar_map_eq_valuation_shift, ContinuousValuedLattice.rel, ← coe_valued_lattice_shift_eq]; rfl
theorem shift_rel_eq_sup_degree_sub_degree (F G : T.toShiftedLatticeSystem.X) (r : ℝ) :
    ShiftedLatticeFiltration.local_scalar_map_eq_valuation_shift F G r = T.toShiftedLatticeSystem.integerMatrixDegreeDefect (F.pt.1 ⊔ T.approx_tensor_pow (-r) G.pt.1) - T.toShiftedLatticeSystem.integerMatrixDegreeDefect (T.approx_tensor_pow (-r) G.pt.1) := by
  rw [ShiftedLatticeFiltration.local_scalar_map_eq_valuation_shift, ContinuousValuedLattice.rel_eq_val_sup_sub, ← coe_valued_lattice_shift_eq]; rfl

variable {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (P : T.SaturatedLatticeEmbedding 𝔏) {s s' : ℝ → 𝔏} {n n' : T.Sub Unit}

theorem local_subspace_mem_closed (S : 𝔏) : P.localSubspaceOrderHom S ∈ T.C Unit := (P.pure S).1
theorem local_subspace_le_base (S : 𝔏) : P.localSubspaceOrderHom S ≤ T.o := subspace_pow_unit_eq T.o ▸ (P.pure S).2.1
theorem local_subspace_map_top : P.localSubspaceOrderHom ⊤ = T.o := by
  have h := isSaturated_base_pow_and_rank (T := T) (ι := Unit)
  rw [← subspace_pow_unit_eq T.o]
  refine IsSaturatedSubspace.saturated_eq_of_le_of_rank_le (P.pure ⊤) h.1 (P.pure ⊤).2.1 ?_
  rw [h.2, P.local_subspace_rank_eq_val, show val (⊤ : 𝔏) = totalValuation 𝔏 from rfl, P.total_valuation_eq_one]; simp
theorem local_subspace_map_bot : P.localSubspaceOrderHom ⊥ = ⊥ :=
  (IsSaturatedSubspace.saturated_eq_of_le_of_rank_le (isSaturated_bot_and_rank_zero (T := T) (ι := Unit)).1 (P.pure ⊥) bot_le
    (by rw [P.local_subspace_rank_eq_val, NormalizedCompleteValuedLattice.val_bot, (isSaturated_bot_and_rank_zero (T := T) (ι := Unit)).2])).symm

/-- A subspace satisfies this predicate when it is the least upper bound of the shifted embedded filtration levels. -/
def IsShiftedFiltrationSup (s : ℝ → 𝔏) (n : T.Sub Unit) : Prop := IsLUB (range fun β : ℝ => T.approx_tensor_pow (-β) (P.localSubspaceOrderHom (s β))) n

theorem exists_lub_of_parametric_range (hs : IsLeftConstFiniteRange s) : ∃ n ∈ T.L Unit, P.IsShiftedFiltrationSup s n ∧ T.toShiftedLatticeSystem.integerMatrixDegreeDefect n = ∫ β, realizeFiltration s β := by
  have e : ∀ b, (T.endomorphismRank (P.localSubspaceOrderHom (s b)) - if b < 0 then ((Fintype.card Unit : ℕ) : ℝ) else 0) = realizeFiltration s b := fun b => by
    simp [P.local_subspace_rank_eq_val, realizeFiltration, P.total_valuation_eq_one]
  have anti : Antitone fun b => P.localSubspaceOrderHom (s b) := P.localSubspaceOrderHom.monotone.comp_antitone hs.anti
  obtain ⟨n, hn, hc, statusFlagWeight⟩ := exists_lattice_closedSup_integral (fun b => P.pure (s b)) anti (by simpa only [e] using hs.integrable_slope_profile_of_finite_range)
  refine ⟨n, hn, isLub_of_closedSup_saturated_top (fun b => P.pure (s b)) anti
    (hs.low.imp fun a ha => by rw [ha, P.local_subspace_map_top, subspace_pow_unit_eq]) hc hn, ?_⟩
  simpa only [e] using statusFlagWeight

variable {P}
theorem IsShiftedFiltrationSup.le (h : P.IsShiftedFiltrationSup s n) (β : ℝ) : T.approx_tensor_pow (-β) (P.localSubspaceOrderHom (s β)) ≤ n := h.1 (mem_range_self β)
theorem IsShiftedFiltrationSup.le_of_forall_upper_bound (h : P.IsShiftedFiltrationSup s n) {U : T.Sub Unit} (hU : ∀ β, T.approx_tensor_pow (-β) (P.localSubspaceOrderHom (s β)) ≤ U) : n ≤ U :=
  h.2 (forall_mem_range.2 hU)
theorem IsShiftedFiltrationSup.action_mem_lattice (h : P.IsShiftedFiltrationSup s n) (hs : IsLeftConstFiniteRange s) : n ∈ T.L Unit :=
  let ⟨_, hm, hj, _⟩ := P.exists_lub_of_parametric_range hs
  IsLUB.unique h hj ▸ hm
theorem IsShiftedFiltrationSup.integerMatrixDegreeDefect (h : P.IsShiftedFiltrationSup s n) (hs : IsLeftConstFiniteRange s) : T.toShiftedLatticeSystem.integerMatrixDegreeDefect n = ∫ β, realizeFiltration s β :=
  let ⟨_, _, hj, e⟩ := P.exists_lub_of_parametric_range hs
  IsLUB.unique h hj ▸ e
theorem IsShiftedFiltrationSup.mono (h : P.IsShiftedFiltrationSup s n) (h' : P.IsShiftedFiltrationSup s' n') (le : ∀ β, s β ≤ s' β) : n ≤ n' :=
  h.le_of_forall_upper_bound fun β => ((shift_le_shift_iff_closed _ (P.local_subspace_mem_closed _) (P.local_subspace_mem_closed _)).2 (P.localSubspaceOrderHom.monotone (le β))).trans (h'.le β)

theorem IsShiftedFiltrationSup.approx_tensor_pow (h : P.IsShiftedFiltrationSup s n) (hs : IsLeftConstFiniteRange s) (c : ℝ) : P.IsShiftedFiltrationSup (fun β => s (β - c)) (T.approx_tensor_pow (-c) n) := by
  obtain ⟨m, hm', hm, -⟩ := P.exists_lub_of_parametric_range (hs.subtractProfiles c)
  have hn := T.lattice_le_closed _ (h.action_mem_lattice hs)
  have hShiftOrSizeBound := T.lattice_le_closed _ hm'
  suffices e : m = T.approx_tensor_pow (-c) n from e ▸ hm
  refine le_antisymm (hm.le_of_forall_upper_bound fun β => ?_) ?_
  · rw [show -β = -c + -(β - c) by ring, shift_add_closed _ _ (P.local_subspace_mem_closed _)]
    exact (shift_le_shift_iff_closed _ (T.shift_mem_closed _ _ (P.local_subspace_mem_closed _)) hn).2 (h.le _)
  · have : n ≤ T.approx_tensor_pow c m := h.le_of_forall_upper_bound fun β => by
      have := (shift_le_shift_iff_closed c (T.shift_mem_closed _ _ (P.local_subspace_mem_closed _)) hShiftOrSizeBound).2 (hm.le (β + c))
      rwa [← shift_add_closed _ _ (P.local_subspace_mem_closed _), add_sub_cancel_right, show c + -(β + c) = -β by ring] at this
    exact ((shift_le_shift_iff_closed _ hn (T.shift_mem_closed _ _ hShiftOrSizeBound)).2 this).trans_eq (shift_neg_shift_closed hShiftOrSizeBound c)

theorem IsShiftedFiltrationSup.join_closed (h : P.IsShiftedFiltrationSup s n) (h' : P.IsShiftedFiltrationSup s' n') (cmp : ∀ β, s β ≤ s' β ∨ s' β ≤ s β) :
    P.IsShiftedFiltrationSup (fun β => s β ⊔ s' β) (n ⊔ n') :=
  have mono := fun {a b : 𝔏} (e : a ≤ b) β => (shift_le_shift_iff_closed (-β) (P.local_subspace_mem_closed a) (P.local_subspace_mem_closed b)).2 (P.localSubspaceOrderHom.monotone e)
  ⟨forall_mem_range.2 fun β => (cmp β).elim (fun c => (sup_eq_right.2 c ▸ h'.le β).trans le_sup_right) fun c => (sup_eq_left.2 c ▸ h.le β).trans le_sup_left,
    fun U hU => sup_le (h.le_of_forall_upper_bound fun β => (mono le_sup_left β).trans (hU (mem_range_self β)))
      (h'.le_of_forall_upper_bound fun β => (mono le_sup_right β).trans (hU (mem_range_self β)))⟩

theorem exists_point_shifted_sup (hs : IsLeftConstFiniteRange s) : ∃ F : T.toShiftedLatticeSystem.X, P.IsShiftedFiltrationSup s F.pt.1 := by
  obtain ⟨n, -, h, -⟩ := P.exists_lub_of_parametric_range hs
  obtain ⟨R, -, low, high⟩ := hs.exists_bounded_step_tails
  refine (ClosedSubspaceSystem.exists_point_with_subspace (h.action_mem_lattice hs) (φ := R) ⟨?_, h.le_of_forall_upper_bound fun β => ?_⟩).imp fun F (e : F.pt.1 = n) => e ▸ h
  · have := h.le (-R)
    rwa [neg_neg, low _ le_rfl, P.local_subspace_map_top] at this
  · rcases le_total β R with hβ | hβ
    · exact ((shift_le_shift_iff_closed _ (P.local_subspace_mem_closed _) origin_mem_closed_subspaces).2 (P.local_subspace_le_base _)).trans
        (shift_anti_closed (neg_le_neg hβ) origin_mem_closed_subspaces)
    · rw [high _ hβ, P.local_subspace_map_bot, shift_bot_eq_bot]; exact bot_le

theorem zero_step_has_shifted_sup : P.IsShiftedFiltrationSup (0 : ValuedFiltration 𝔏).step T.o :=
  ⟨forall_mem_range.2 fun β => by
    rw [zero_filtration_step]
    split_ifs with hβ
    · rw [P.local_subspace_map_top]; exact T.shift_le_self_of_nonneg _ (neg_nonneg.2 hβ) _ origin_mem_closed_subspaces
    · rw [P.local_subspace_map_bot, shift_bot_eq_bot]; exact bot_le,
  fun U hU => by simpa [zero_filtration_step, P.local_subspace_map_top, shift_zero_closed origin_mem_closed_subspaces] using hU (mem_range_self 0)⟩

variable {y y' : ValuedFiltration 𝔏} {F G : T.toShiftedLatticeSystem.X}

/-- Relative rank between shifted filtration lifts is bounded by the corresponding relative valuation of the filtrations. -/
theorem IsShiftedFiltrationSup.lift_shift_rel_le_filtration_shift_rel (h : P.IsShiftedFiltrationSup y.step F.pt.1) (h' : P.IsShiftedFiltrationSup y'.step G.pt.1) (hy : IsLeftConstFiniteRange y.step)
    (hy' : IsLeftConstFiniteRange y'.step) (r : ℝ) : ShiftedLatticeFiltration.local_scalar_map_eq_valuation_shift F G r ≤ ValuedFiltration.local_scalar_map_eq_valuation_shift y y' r := by
  obtain ⟨k, hk, hj, statusFlagWeight⟩ := P.exists_lub_of_parametric_range (hy.meet_closed (hy'.subtractProfiles r))
  have := degree_defect_mono_on_lattice hk ((T.L Unit).inf_mem F.pt.2 (shift_mem_lattice _ G.pt.2)) (le_inf (hj.mono h fun _ => inf_le_left) (hj.mono (h'.approx_tensor_pow hy' r) fun _ => inf_le_right))
  rw [shift_rel_eq_degree_sub_inf_degree, h.integerMatrixDegreeDefect hy, ValuedFiltration.local_scalar_map_eq_valuation_shift, hy.integral_rel_eq_integral_sub_inf (hy'.subtractProfiles r)]
  linarith

theorem IsShiftedFiltrationSup.shift_loss_eq_integral_excess (h : P.IsShiftedFiltrationSup y.step F.pt.1) (h' : P.IsShiftedFiltrationSup y'.step G.pt.1) (hy : IsLeftConstFiniteRange y.step)
    (hy' : IsLeftConstFiniteRange y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) (r : ℝ) :
    ShiftedLatticeFiltration.local_scalar_map_eq_valuation_shift F G r = ValuedFiltration.local_scalar_map_eq_valuation_shift y y' r := by
  have hm := h'.approx_tensor_pow hy' r
  rw [shift_rel_eq_sup_degree_sub_degree, (h.join_closed hm fun β => cmp β (β - r)).integerMatrixDegreeDefect (hy.join_closed (hy'.subtractProfiles r)), hm.integerMatrixDegreeDefect (hy'.subtractProfiles r), ValuedFiltration.local_scalar_map_eq_valuation_shift,
    hy.integral_rel_eq_integral_sup_sub (hy'.subtractProfiles r)]

theorem IsShiftedFiltrationSup.dist_le_of_near_minimizers (h : P.IsShiftedFiltrationSup y.step F.pt.1) (h' : P.IsShiftedFiltrationSup y'.step G.pt.1) (hy : IsLeftConstFiniteRange y.step)
    (hy' : IsLeftConstFiniteRange y'.step) : dist F G ≤ dist y y' := by
  rw [ShiftedLatticeFiltration.dist_eq_sqrt_integrated_shift_loss, ValuedFiltration.dist_eq_sqrt_integrated_shift_loss]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (setIntegral_mono
    ((ShiftedLatticeFiltration.integrableOn_shift_loss_pos F G).add (ShiftedLatticeFiltration.integrableOn_shift_loss_pos G F)) ((integrableOn_shift_loss_pos y y').add
    (integrableOn_shift_loss_pos y' y)) fun r => add_le_add (h.lift_shift_rel_le_filtration_shift_rel h' hy hy' r) (h'.lift_shift_rel_le_filtration_shift_rel h hy' hy r)) zero_le_two)

theorem IsShiftedFiltrationSup.dist_eq_scaled_dist (h : P.IsShiftedFiltrationSup y.step F.pt.1) (h' : P.IsShiftedFiltrationSup y'.step G.pt.1) (hy : IsLeftConstFiniteRange y.step)
    (hy' : IsLeftConstFiniteRange y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) : dist F G = dist y y' := by
  rw [ShiftedLatticeFiltration.dist_eq_sqrt_integrated_shift_loss, ValuedFiltration.dist_eq_sqrt_integrated_shift_loss]
  simp only [h.shift_loss_eq_integral_excess h' hy hy' cmp, h'.shift_loss_eq_integral_excess h hy' hy fun a b => (cmp b a).symm]

theorem IsShiftedFiltrationSup.dist_shifted_sup_origin_eq_radial_norm (h : P.IsShiftedFiltrationSup y.step F.pt.1) (hy : IsLeftConstFiniteRange y.step) : dist F ShiftedLatticeFiltration.o = radialNorm y := by
  have h0 : P.IsShiftedFiltrationSup (0 : ValuedFiltration 𝔏).step (ShiftedLatticeFiltration.o : T.toShiftedLatticeSystem.X).pt.1 := base_point_subspace_eq_origin ▸ zero_step_has_shifted_sup
  exact h.dist_eq_scaled_dist h0 hy (left_const_endpoints_of_finite_range finite_range_zero_step) fun a b => by rw [zero_filtration_step]; split_ifs <;> simp

variable (P) in
/-- There is a continuous lift of filtrations whose value on every finite-range filtration is the supremum of its shifted embedded levels. -/
theorem exists_continuous_filtration_lift : ∃ filtrationLift : ValuedFiltration 𝔏 → T.toShiftedLatticeSystem.X, Continuous filtrationLift ∧
    ∀ y : ValuedFiltration 𝔏, (range y.step).Finite → P.IsShiftedFiltrationSup y.step (filtrationLift y).pt.1 := by
  let S := {y : ValuedFiltration 𝔏 | (range y.step).Finite}
  choose f hf using fun y : S => exists_point_shifted_sup (P := P) (left_const_endpoints_of_finite_range y.2)
  have nonexpansive : LipschitzWith 1 f := LipschitzWith.mk_one fun y y' =>
    (hf y).dist_le_of_near_minimizers (hf y') (left_const_endpoints_of_finite_range y.2) (left_const_endpoints_of_finite_range y'.2)
  have family_is_ultrafilter_tight := isUniformInducing_val S
  have hDenseRangeOrDegreeBound : DenseRange ((↑) : S → ValuedFiltration 𝔏) := finite_range_valued_filtrations_dense.denseRange_val
  refine ⟨(family_is_ultrafilter_tight.isDenseInducing hDenseRangeOrDegreeBound).extend f,
    (uniformContinuous_uniformly_extend family_is_ultrafilter_tight hDenseRangeOrDegreeBound nonexpansive.uniformContinuous).continuous, fun y hy => ?_⟩
  exact (congrArg (P.IsShiftedFiltrationSup y.step ·.pt.1) (uniformly_extend_of_ind family_is_ultrafilter_tight hDenseRangeOrDegreeBound nonexpansive.uniformContinuous ⟨y, hy⟩)).mpr (hf ⟨y, hy⟩)

end SaturatedLatticeEmbedding
end ClosedSubspaceSystem
end Shukta
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace Shukta
namespace ShiftedLatticeFiltration
open ShiftedValuedLattice
variable {L : Type*} [Lattice L] [ShiftedValuedLattice L]

private theorem integrable_shift_val_sub_inf_on_nonpos (F H : ShiftedLatticeFiltration L) :
    IntegrableOn (fun β => val (ShiftedValuedLattice.shift β F.pt) - val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt)) (Iic 0) := by
  have h := ((integrableOn_Ici_iff_integrableOn_Ioi).2 (integrableOn_shift_loss_pos F H)).comp_neg
  rw [Set.neg_Ici, neg_zero] at h
  refine h.congr_fun (fun β _ => ?_) measurableSet_Iic
  simp only [local_scalar_map_eq_valuation_shift]
  rw [← rel_shift_shift_eq β F.pt, ← ShiftedValuedLattice.shift_add, add_neg_cancel, ShiftedValuedLattice.shift_zero_eq_self, ContinuousValuedLattice.rel, inf_comm]

private theorem integrable_val_sub_shift_inf_on_pos (F H : ShiftedLatticeFiltration L) :
    IntegrableOn (fun β => val H.pt - val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt)) (Ioi 0) :=
  integrableOn_shift_loss_pos H F

/-- The difference of squared distances is twice the integral of the shifted meet valuation difference with the positive-tail correction. -/
theorem dist_sq_sub_eq_integral_shift_inf_diff (F H H' : ShiftedLatticeFiltration L) : (dist F H' ^ 2 - dist F H ^ 2) / 2 =
    ∫ β, (val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt) - val (H'.pt ⊓ ShiftedValuedLattice.shift β F.pt) -
      if 0 < β then val H.pt - val H'.pt else 0) := by
  set k := fun β =>
      val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt) - val (H'.pt ⊓ ShiftedValuedLattice.shift β F.pt) -
      if 0 < β then val H.pt - val H'.pt else 0
  have lo : EqOn k (fun β => (val (ShiftedValuedLattice.shift β F.pt) - val (H'.pt ⊓ ShiftedValuedLattice.shift β F.pt)) -
      (val (ShiftedValuedLattice.shift β F.pt) - val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt))) (Iic 0) := fun β hb => by
    simp only [k, ite_eq_right (not_lt.2 (mem_Iic.1 hb))]; ring
  have hi : EqOn k (fun β => (val H'.pt - val (H'.pt ⊓ ShiftedValuedLattice.shift β F.pt)) -
      (val H.pt - val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt))) (Ioi 0) := fun β hb => by
    simp only [k, ite_eq_left (mem_Ioi.1 hb)]; ring
  rw [← intervalIntegral.integral_Iic_add_Ioi (((integrable_shift_val_sub_inf_on_nonpos F H').sub (integrable_shift_val_sub_inf_on_nonpos F H)).congr_fun lo.symm
    measurableSet_Iic) (((integrable_val_sub_shift_inf_on_pos F H').sub (integrable_val_sub_shift_inf_on_pos F H)).congr_fun hi.symm measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Iic lo, setIntegral_congr_fun measurableSet_Ioi hi,
    integral_sub (integrable_shift_val_sub_inf_on_nonpos F H') (integrable_shift_val_sub_inf_on_nonpos F H),
    integral_sub (integrable_val_sub_shift_inf_on_pos F H') (integrable_val_sub_shift_inf_on_pos F H)]
  linarith [half_dist_sq_eq_split_val_integrals F H, half_dist_sq_eq_split_val_integrals F H']

end ShiftedLatticeFiltration
end Shukta
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space ValuedFiltration
namespace ClosedSubspaceSystem
namespace SaturatedLatticeEmbedding
variable {T : ClosedSubspaceSystem}

theorem degree_defect_sup_add_inf {A B : T.Sub Unit} (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) :
    T.toShiftedLatticeSystem.integerMatrixDegreeDefect (A ⊔ B) + T.toShiftedLatticeSystem.integerMatrixDegreeDefect (A ⊓ B) = T.toShiftedLatticeSystem.integerMatrixDegreeDefect A + T.toShiftedLatticeSystem.integerMatrixDegreeDefect B :=
  T.toShiftedLatticeSystem.defect_sup_add_inf ⟨A, hA⟩ ⟨B, hB⟩

private theorem vdist_le (F G : T.toShiftedLatticeSystem.X) : ContinuousValuedLattice.valuationDistance F.pt G.pt ≤ dist F G := by
  simpa [unit_valued_lattice_rank_eq_one] using ShiftedLatticeFiltration.point_valuation_dist_le_sqrt_rank_dist F G

theorem abs_degree_defect_sub_le_dist (F G : T.toShiftedLatticeSystem.X) : |T.toShiftedLatticeSystem.integerMatrixDegreeDefect F.pt.1 - T.toShiftedLatticeSystem.integerMatrixDegreeDefect G.pt.1| ≤ dist F G :=
  (ContinuousValuedLattice.abs_val_sub_val_le_valuation_distance _ _).trans (vdist_le F G)

theorem lattice_degree_origin_eq_degree_defect {n : T.Sub Unit} (hn : n ∈ T.L Unit) : T.latticeDegree T.o n = T.toShiftedLatticeSystem.integerMatrixDegreeDefect n := by
  simpa [subspace_pow_unit_eq] using T.lattice_degree_base_pow (ι := Unit) hn

theorem shift_saturated_inf_shift_base {S : T.Sub Unit} (hS : T.IsSaturatedSubspace S) {φ M : ℝ} (h : φ ≤ M) :
    T.approx_tensor_pow (-M) S ⊓ T.approx_tensor_pow (-φ) T.o = T.approx_tensor_pow (-φ) S := by
  simpa only [subspace_pow_unit_eq] using ShiftedRankCalculus.shift_saturated_inf_shift_base hS (neg_le_neg h)

private theorem sup_inf_eq_aux {α : Type*} [Lattice α] [IsModularLattice α] {n G A B C : α} (low : A ≤ G) (hB : B ≤ n) (high : G ≤ C ⊔ B)
    (hD : n ⊓ C ≤ A) : (n ⊔ A) ⊓ G = A ⊔ G ⊓ B := by
  refine le_antisymm ?_ (sup_le (le_inf le_sup_right low) (le_inf (inf_le_right.trans (hB.trans le_sup_left)) inf_le_left))
  rw [sup_comm, sup_inf_assoc_of_le n low]
  refine sup_le le_sup_left ?_
  calc n ⊓ G ≤ (A ⊔ B) ⊓ G := le_inf ((inf_le_inf_left n high).trans (by rw [← inf_sup_assoc_of_le _ hB]; exact sup_le_sup_right hD _)) inf_le_right
    _ = A ⊔ G ⊓ B := by rw [sup_inf_assoc_of_le _ low, inf_comm]

variable {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] {P : T.SaturatedLatticeEmbedding 𝔏} {s : ℝ → 𝔏} {G n : T.Sub Unit}

/-- When the filtration agrees at both bounding shifts, the difference of meet degrees equals the lattice degree of that common step. -/
theorem IsShiftedFiltrationSup.degree_inf_sub_origin_inf_eq (h : P.IsShiftedFiltrationSup s G) (hs : IsLeftConstFiniteRange s) (hn : n ∈ T.L Unit) {φ : ℝ} (hp : 0 ≤ φ)
    (hb : T.IsBoundedByBaseShifts n φ) (e : s (-φ) = s φ) :
    T.toShiftedLatticeSystem.integerMatrixDegreeDefect (n ⊓ G) - T.toShiftedLatticeSystem.integerMatrixDegreeDefect (T.o ⊓ G) = T.latticeDegree (P.localSubspaceOrderHom (s φ)) n := by
  obtain ⟨R, hR, -, hi⟩ := hs.exists_bounded_step_tails
  have hS := P.pure (s φ)
  have hG := h.action_mem_lattice hs
  have up : G ≤ T.approx_tensor_pow (-(φ + R)) (P.localSubspaceOrderHom (s φ)) ⊔ T.approx_tensor_pow φ T.o := h.le_of_forall_upper_bound fun β => by
    by_cases hb' : β < -φ
    · refine le_sup_of_le_right (((shift_le_shift_iff_closed _ (P.local_subspace_mem_closed _) origin_mem_closed_subspaces).2 (P.local_subspace_le_base _)).trans ?_)
      exact shift_anti_closed (by linarith) origin_mem_closed_subspaces
    have le : P.localSubspaceOrderHom (s β) ≤ P.localSubspaceOrderHom (s φ) := P.localSubspaceOrderHom.monotone (e ▸ hs.anti (not_lt.1 hb'))
    by_cases hc : β ≤ φ + R
    · exact le_sup_of_le_left (((shift_le_shift_iff_closed _ (P.local_subspace_mem_closed _) hS.1).2 le).trans (shift_anti_closed (by linarith) hS.1))
    · rw [hi β (by linarith), P.local_subspace_map_bot, shift_bot_eq_bot]
      exact bot_le
  have key : ∀ n ∈ T.L Unit, T.IsBoundedByBaseShifts n φ → T.toShiftedLatticeSystem.integerMatrixDegreeDefect (n ⊓ G) =
      T.latticeDegree (P.localSubspaceOrderHom (s φ)) n + (T.toShiftedLatticeSystem.integerMatrixDegreeDefect (T.approx_tensor_pow (-φ) (P.localSubspaceOrderHom (s φ)) ⊔ G ⊓ T.approx_tensor_pow φ T.o) -
        φ * T.endomorphismRank (P.localSubspaceOrderHom (s φ))) := fun n hn hb => by
    obtain ⟨hL, hidx⟩ := T.signed_rel_inf_eq_degree_defects hS hn φ
    have hb' := T.lattice_degree_eq_of_upper_shift_bound hS hn hb.2
    rw [subspace_pow_unit_eq] at hL hidx hb'
    have := degree_defect_sup_add_inf hn hG
    have m := degree_defect_sup_add_inf hL hG
    rw [sup_inf_eq_aux (h.le φ) hb.1 up ((inf_le_inf_right _ hb.2).trans (by rw [inf_comm, shift_saturated_inf_shift_base hS (by linarith)])),
      sup_assoc, sup_eq_right.2 (h.le φ)] at m
    linarith
  linarith [key n hn hb, key _ base_mem_shifted_lattice_unit ⟨T.shift_le_self_of_nonneg φ hp _ origin_mem_closed_subspaces,
    (shift_zero_closed origin_mem_closed_subspaces).ge.trans (shift_anti_closed (by linarith) origin_mem_closed_subspaces)⟩, T.lattice_degree_at_origin hS]

variable (P) in
/-- The lattice degree of a filtration level with the full lattice degree subtracted at negative parameters. -/
def centeredDegreeDensity (y : ValuedFiltration 𝔏) (n : T.Sub Unit) (β : ℝ) : ℝ :=
  T.latticeDegree (P.localSubspaceOrderHom (y.step β)) n - if β < 0 then T.toShiftedLatticeSystem.integerMatrixDegreeDefect n else 0

variable {y : ValuedFiltration 𝔏} {F : T.toShiftedLatticeSystem.X} {ξ : ℝ≥0} {φ : ℝ} {γ : ℝ≥0 → T.toShiftedLatticeSystem.X} {c : ℝ}

private theorem exists_tails (hy : (range y.step).Finite) : ∃ R, 0 ≤ R ∧ (∀ a ≤ -R, y.step a = ⊤) ∧ (∀ a ≥ R, y.step a = ⊥) ∧
    ∀ n ∈ T.L Unit, ∀ a ∉ Icc (-R) R, P.centeredDegreeDensity y n a = 0 := by
  obtain ⟨R, hR, lo, hi⟩ := (left_const_endpoints_of_finite_range hy).exists_bounded_step_tails
  refine ⟨R, hR, lo, hi, fun n hn a ha => ?_⟩
  rcases not_and_or.1 ha with h | h
  · rw [centeredDegreeDensity, lo a (by linarith), P.local_subspace_map_top, lattice_degree_origin_eq_degree_defect hn, ite_eq_left (by linarith : a < 0), sub_self]
  · rw [centeredDegreeDensity, hi a (by linarith), P.local_subspace_map_bot, T.lattice_degree_bot hn, ite_eq_right (not_lt.2 (by linarith : 0 ≤ a)), sub_self]

private theorem measurable_comp_finite_range_step (hy : (range y.step).Finite) (g : 𝔏 → ℝ) : Measurable fun β => g (y.step β) := fun s _ => by
  rw [show (fun β => g (y.step β)) ⁻¹' s = ⋃ v ∈ range y.step ∩ g ⁻¹' s, y.step ⁻¹' {v} by ext; simp]
  exact (hy.subset inter_subset_left).measurableSet_biUnion fun v _ => Set.OrdConnected.measurableSet
    ⟨fun a (ha : y.step a = v) b (hb : y.step b = v) c hc => le_antisymm ((y.anti hc.1).trans_eq ha) (hb.symm.trans_le (y.anti hc.2))⟩

theorem integrable_centered_degree_density (hy : (range y.step).Finite) (hn : n ∈ T.L Unit) : Integrable (P.centeredDegreeDensity y n) := by
  obtain ⟨R, -, -, -, z⟩ := exists_tails (P := P) hy
  have pointwise_bound : ∀ β, ‖P.centeredDegreeDensity y n β‖ ≤ ∑ v ∈ hy.toFinset, |T.latticeDegree (P.localSubspaceOrderHom v) n| + |T.toShiftedLatticeSystem.integerMatrixDegreeDefect n| := fun β =>
    (abs_sub _ _).trans (add_le_add (Finset.single_le_sum (f := fun v => |T.latticeDegree (P.localSubspaceOrderHom v) n|) (fun _ _ => abs_nonneg _)
      (hy.mem_toFinset.2 (mem_range_self β))) (by split_ifs <;> simp))
  exact (Measure.integrableOn_of_bounded (s := Icc (-R) R) measure_Icc_lt_top.ne ((measurable_comp_finite_range_step hy fun v => T.latticeDegree (P.localSubspaceOrderHom v) n).sub
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)).aestronglyMeasurable (.of_forall pointwise_bound)).integrable_of_forall_notMem_eq_zero (z n hn)

/-- The centered difference of shifted meet valuations against a lattice point and the origin. -/
private def busemannDistanceIntegrand (F H : T.toShiftedLatticeSystem.X) (β : ℝ) : ℝ :=
  val (H.pt ⊓ ShiftedValuedLattice.shift β F.pt) - val ((ShiftedLatticeFiltration.o : T.toShiftedLatticeSystem.X).pt ⊓ ShiftedValuedLattice.shift β F.pt) -
    if 0 < β then val H.pt - val (ShiftedLatticeFiltration.o : T.toShiftedLatticeSystem.X).pt else 0

private theorem measurable_busemann_distance_integrand (F H : T.toShiftedLatticeSystem.X) : Measurable (busemannDistanceIntegrand F H) := by
  have m : ∀ A : T.toShiftedLatticeSystem.X, Measurable fun β => val (A.pt ⊓ ShiftedValuedLattice.shift β F.pt) := fun A =>
    Monotone.measurable fun a b h => ContinuousValuedLattice.val_le_val_of_le (inf_le_inf_left _ (F.monotone_filtration_shift_orbit h))
  exact ((m H).sub (m _)).sub (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private theorem val_inf_shift_eq_degree_defect (A F : T.toShiftedLatticeSystem.X) (r : ℝ) :
    val (A.pt ⊓ ShiftedValuedLattice.shift r F.pt) = T.toShiftedLatticeSystem.integerMatrixDegreeDefect (A.pt.1 ⊓ T.approx_tensor_pow (-r) F.pt.1) := by
  rw [← coe_valued_lattice_shift_eq]
  rfl

/-- The shifted meet integrand agrees with the centered degree density when the filtration is constant across the relevant interval. -/
private theorem busemann_integrand_eq_degree_density (hy : (range y.step).Finite) (h : P.IsShiftedFiltrationSup (ξ • y).step F.pt.1) (hξ : 0 < ξ)
    {H : T.toShiftedLatticeSystem.X} (hp : 0 ≤ φ) (hb : T.IsBoundedByBaseShifts H.pt.1 φ) {a : ℝ}
    (e1 : y.step (a - φ / ξ) = y.step a) (e2 : y.step (a + φ / ξ) = y.step a) :
    busemannDistanceIntegrand F H (-ξ * a) = P.centeredDegreeDensity y H.pt.1 a := by
  have hs := left_const_endpoints_of_finite_range (finite_range_step_smul hy ξ)
  have hx : (0 : ℝ) < ξ := hξ
  have st : ∀ c, (ξ • y).step (c - -(ξ * a)) = y.step (a + c / ξ) := fun c => by
    rw [smul_filtration_step hξ.ne' y]
    congr 1
    field_simp
    ring
  have key := (h.approx_tensor_pow hs (-(ξ * a))).degree_inf_sub_origin_inf_eq (hs.subtractProfiles _) H.pt.2 hp hb
    (by rw [st, st, neg_div, ← sub_eq_add_neg, e1, e2])
  rw [st, e2, neg_neg] at key
  have z : val (ShiftedLatticeFiltration.o : T.toShiftedLatticeSystem.X).pt = 0 := ShiftedValuedLattice.val_base_eq_zero
  rw [busemannDistanceIntegrand, centeredDegreeDensity, val_inf_shift_eq_degree_defect, val_inf_shift_eq_degree_defect, base_point_subspace_eq_origin, z, neg_mul, neg_neg, ← key, sub_zero]
  congr 1
  exact if_congr ⟨fun _ => by nlinarith, fun _ => by nlinarith⟩ rfl rfl

/-- For a ray realizing the scaled steps of a finite-range filtration, the Busemann slope at a bounded point is the integrated degree density. -/
private theorem busemann_slope_eq_integral_of_bounded (hy : (range y.step).Finite) (h : ∀ ξ, P.IsShiftedFiltrationSup (ξ • y).step (γ ξ).pt.1)
    (h0 : γ 0 = ShiftedLatticeFiltration.o) (H : T.toShiftedLatticeSystem.X) (hp : 0 ≤ φ) (hb : T.IsBoundedByBaseShifts H.pt.1 φ) :
    busemannSlope γ H = ∫ β, P.centeredDegreeDensity y H.pt.1 β := by
  obtain ⟨R, hR, lo, hi, z⟩ := exists_tails (P := P) hy
  refine CompleteCAT0Space.busemann_slope_eq_of_tendsto (Tendsto.congr' ?_ (tendsto_integral_filter_of_dominated_convergence
    (F := fun t : ℝ≥0 => fun a => busemannDistanceIntegrand (γ t) H (-t * a)) ((Icc (-(R + φ)) (R + φ)).indicator fun _ => 2 * dist H ShiftedLatticeFiltration.o)
    (.of_forall fun t => ((measurable_busemann_distance_integrand (γ t) H).comp (measurable_id.const_mul (-(t : ℝ)))).aestronglyMeasurable) ?_
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc) ?_))
  · filter_upwards [eventually_gt_atTop 0] with t ht
    symm
    have e : (dist (γ t) ShiftedLatticeFiltration.o ^ 2 - dist (γ t) H ^ 2) / 2 = ∫ β, busemannDistanceIntegrand (γ t) H β :=
      ShiftedLatticeFiltration.dist_sq_sub_eq_integral_shift_inf_diff (γ t) H ShiftedLatticeFiltration.o
    have ht' : (0 : ℝ) < t := ht
    rw [Measure.integral_comp_mul_left (busemannDistanceIntegrand (γ t) H), ← e, CompleteCAT0Space.busemannQuotient, h0, dist_comm ShiftedLatticeFiltration.o, dist_comm H,
      smul_eq_mul, abs_inv, abs_neg, abs_of_pos ht']
    field_simp
  · filter_upwards [eventually_ge_atTop 1] with t ht
    refine .of_forall fun a => ?_
    have small : φ / t ≤ φ := div_le_self hp (by exact_mod_cast ht)
    have pos : 0 ≤ φ / t := by positivity
    by_cases ha : a ∈ Icc (-(R + φ)) (R + φ)
    · rw [indicator_of_mem ha, Real.norm_eq_abs, busemannDistanceIntegrand]
      have d := vdist_le H ShiftedLatticeFiltration.o
      have := abs_le.1 (((ContinuousValuedLattice.abs_val_sub_val_le_valuation_distance (H.pt ⊓ ShiftedValuedLattice.shift (-t * a) (γ t).pt) _).trans
        (ContinuousValuedLattice.valuation_distance_inf_inf_le _ _ _)).trans d)
      have := abs_le.1 ((ContinuousValuedLattice.abs_val_sub_val_le_valuation_distance _ _).trans d)
      split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [indicator_of_notMem ha]
    have z' := z _ H.pt.2 a fun h => ha ⟨by linarith [h.1], by linarith [h.2]⟩
    rcases not_and_or.1 ha with ha | ha
    · rw [busemann_integrand_eq_degree_density hy (h t) (by positivity) hp hb (by rw [lo _ (by linarith), lo a (by linarith)])
        (by rw [lo _ (by linarith), lo a (by linarith)]), z', norm_zero]
    · rw [busemann_integrand_eq_degree_density hy (h t) (by positivity) hp hb (by rw [hi _ (by linarith), hi a (by linarith)])
        (by rw [hi _ (by linarith), hi a (by linarith)]), z', norm_zero]
  · filter_upwards [ae_eventually_step_eq_of_finite_range hy] with a ha
    have lim : Tendsto (fun t : ℝ≥0 => φ / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
    have l1 : Tendsto (fun t : ℝ≥0 => a - φ / t) atTop (𝓝 a) := by simpa using tendsto_const_nhds.sub lim
    have l2 : Tendsto (fun t : ℝ≥0 => a + φ / t) atTop (𝓝 a) := by simpa using tendsto_const_nhds.add lim
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [l1.eventually ha, l2.eventually ha, eventually_gt_atTop 0] with t h1 h2 ht
    exact (busemann_integrand_eq_degree_density hy (h t) ht hp hb h1 h2).symm

private theorem continuous_integral_degree_density (hy : (range y.step).Finite) :
    Continuous fun H : T.toShiftedLatticeSystem.X => ∫ β, P.centeredDegreeDensity y H.pt.1 β := by
  obtain ⟨R, hR, -, -, z⟩ := exists_tails (P := P) hy
  refine (LipschitzWith.of_dist_le' (K := 4 * R) fun H H' => ?_).continuous
  rw [Real.dist_eq, ← integral_sub (integrable_centered_degree_density hy H.pt.2) (integrable_centered_degree_density hy H'.pt.2)]
  refine (norm_integral_le_of_norm_le (f := fun β => P.centeredDegreeDensity y H.pt.1 β - P.centeredDegreeDensity y H'.pt.1 β)
    (g := (Icc (-R) R).indicator fun _ => 2 * dist H H')
    ((integrableOn_const (μ := volume) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
    (.of_forall fun β => ?_)).trans_eq ?_
  · by_cases hx : β ∈ Icc (-R) R
    · rw [indicator_of_mem hx, Real.norm_eq_abs, centeredDegreeDensity, centeredDegreeDensity]
      have h1 := T.lattice_degree_sub_le_card_mul_rel (P.pure (y.step β)) H.pt.2 H'.pt.2
      have h2 := T.lattice_degree_sub_le_card_mul_rel (P.pure (y.step β)) H'.pt.2 H.pt.2
      have := T.to_real_rel_le_point_dist H H'
      have := T.to_real_rel_le_point_dist H' H
      have := abs_le.1 (abs_degree_defect_sub_le_dist H H')
      have := dist_comm H H'
      simp only [Fintype.card_unit, Nat.cast_one, one_mul] at h1 h2
      split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [indicator_of_notMem hx, z _ H.pt.2 β hx, z _ H'.pt.2 β hx, sub_zero, norm_zero]
  · rw [integral_indicator_const _ measurableSet_Icc, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    ring

/-- The Busemann slope of the lifted filtration ray is the integral of its centered degree density. -/
theorem busemann_slope_eq_integral_degree (hy : (range y.step).Finite) (h : ∀ ξ, P.IsShiftedFiltrationSup (ξ • y).step (γ ξ).pt.1)
    (upperRayWithBot : IsConstantSpeedRay γ c) (h₀ : γ 0 = ShiftedLatticeFiltration.o) (H : T.toShiftedLatticeSystem.X) : busemannSlope γ H = ∫ β, P.centeredDegreeDensity y H.pt.1 β := by
  obtain ⟨tr, e, lim, -⟩ := T.exists_truncations_tendsto H
  exact tendsto_nhds_unique (((upperRayWithBot.continuous_busemann_slope.tendsto H).comp lim).congr fun k =>
    busemann_slope_eq_integral_of_bounded hy h h₀ (tr k) k.cast_nonneg (by
      rw [e k]
      exact ⟨le_sup_right, sup_le inf_le_right (shift_anti_closed (neg_le_self k.cast_nonneg) origin_mem_closed_subspaces)⟩))
    (((continuous_integral_degree_density hy).tendsto H).comp lim)

end SaturatedLatticeEmbedding
end ClosedSubspaceSystem
end Shukta
end
end
end
section
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
universe u

theorem ClosedSubspaceSystem.exists_continuous_filtration_lift (T : ClosedSubspaceSystem) {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (hm : totalValuation 𝔏 = 1) (localSubspaceOrderHom : 𝔏 →o T.toSubspaceSystem.Sub Unit)
    (pure : ∀ S, T.IsSaturatedSubspace (localSubspaceOrderHom S)) (local_subspace_rank_eq_val : ∀ S, T.endomorphismRank (localSubspaceOrderHom S) = val S) :
    ∃ filtrationLift : ValuedFiltration 𝔏 → T.toShiftedLatticeSystem.X, Continuous filtrationLift ∧ ∀ y : ValuedFiltration 𝔏, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.approx_tensor_pow (-β) (localSubspaceOrderHom (y.step β))) (filtrationLift y).pt.1 :=
  SaturatedLatticeEmbedding.exists_continuous_filtration_lift ⟨hm, localSubspaceOrderHom, pure, local_subspace_rank_eq_val⟩

/-- A continuous realization of valued-lattice filtrations in a closed geodesically convex subset of the shifted lattice space. -/
structure FiltrationLift (𝔏 : Type) [NormalizedCompleteValuedLattice 𝔏] where
  T : ClosedSubspaceSystem
  total_valuation_eq_one : totalValuation 𝔏 = 1
  localSubspaceOrderHom : 𝔏 →o T.toSubspaceSystem.Sub Unit
  pure : ∀ S, T.IsSaturatedSubspace (localSubspaceOrderHom S)
  local_subspace_rank_eq_val : ∀ S, T.endomorphismRank (localSubspaceOrderHom S) = val S
  B : Set T.toShiftedLatticeSystem.X
  is_nonempty_closed_geodesic_convex : IsNonemptyClosedGeodesicConvex B
  filtrationLift : ValuedFiltration 𝔏 → T.toShiftedLatticeSystem.X
  filtration_lift_mem_target : ∀ y, filtrationLift y ∈ B
  continuous_filtration_lift : Continuous filtrationLift
  finite_range_lift_spec : ∀ y : ValuedFiltration 𝔏, (Set.range y.step).Finite →
    IsLUB (Set.range fun β : ℝ => T.approx_tensor_pow (-β) (localSubspaceOrderHom (y.step β))) (filtrationLift y).pt.1

namespace FiltrationLift
variable {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏)
def integerMatrixDegreeDefect (n : v.T.toShiftedLatticeSystem.X) : ℝ := v.T.toShiftedLatticeSystem.integerMatrixDegreeDefect n.pt.1
/-- Lifts the mean-centered filtration into the shifted lattice space. -/
def centeredFiltrationLift (y : ValuedFiltration 𝔏) : v.T.toShiftedLatticeSystem.X := v.filtrationLift y.centerBySlopeMoment
def b (y : ValuedFiltration 𝔏) (n : v.T.toShiftedLatticeSystem.X) : ℝ := busemannSlope (fun ξ : ℝ≥0 => v.centeredFiltrationLift (ξ • y)) n
/-- Constructs the filtration lift from a rank-preserving map to saturated subspaces, using the whole shifted lattice space as its target set. -/
def ofSaturatedLatticeEmbedding (T : ClosedSubspaceSystem) (hm : totalValuation 𝔏 = 1) (localSubspaceOrderHom : 𝔏 →o T.toSubspaceSystem.Sub Unit)
    (pure : ∀ S, T.IsSaturatedSubspace (localSubspaceOrderHom S)) (local_subspace_rank_eq_val : ∀ S, T.endomorphismRank (localSubspaceOrderHom S) = val S) : FiltrationLift 𝔏 where
  T := T
  total_valuation_eq_one := hm
  localSubspaceOrderHom := localSubspaceOrderHom
  pure := pure
  local_subspace_rank_eq_val := local_subspace_rank_eq_val
  B := Set.univ
  is_nonempty_closed_geodesic_convex := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, ⟨ShiftedLatticeFiltration.o, trivial⟩⟩
  filtrationLift := (T.exists_continuous_filtration_lift hm localSubspaceOrderHom pure local_subspace_rank_eq_val).choose
  filtration_lift_mem_target _ := trivial
  continuous_filtration_lift := (T.exists_continuous_filtration_lift hm localSubspaceOrderHom pure local_subspace_rank_eq_val).choose_spec.1
  finite_range_lift_spec := (T.exists_continuous_filtration_lift hm localSubspaceOrderHom pure local_subspace_rank_eq_val).choose_spec.2

open ClosedSubspaceSystem.SaturatedLatticeEmbedding ValuedFiltration

private def pre : v.T.SaturatedLatticeEmbedding 𝔏 := ⟨v.total_valuation_eq_one, v.localSubspaceOrderHom, v.pure, v.local_subspace_rank_eq_val⟩

private theorem finite_range_lift_is_shifted_sup {y : ValuedFiltration 𝔏} (hy : (Set.range y.step).Finite) : v.pre.IsShiftedFiltrationSup y.step (v.filtrationLift y).pt.1 :=
  v.finite_range_lift_spec y hy

private theorem eq_of_continuous_finite_range_eq {Y : Type} [MetricSpace Y] {f g : ValuedFiltration 𝔏 → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y : ValuedFiltration 𝔏, (Set.range y.step).Finite → f y = g y) : ∀ y, f y = g y :=
  congrFun (hf.ext_on finite_range_valued_filtrations_dense hg h)

theorem local_subspace_map_top : v.localSubspaceOrderHom ⊤ = v.T.o := v.pre.local_subspace_map_top
theorem local_subspace_map_bot : v.localSubspaceOrderHom ⊥ = ⊥ := v.pre.local_subspace_map_bot

private theorem dist_lift_le_dist (a b : ValuedFiltration 𝔏) : dist (v.filtrationLift a) (v.filtrationLift b) ≤ dist a b :=
  isClosed_property2 (p := fun a a' => dist (v.filtrationLift a) (v.filtrationLift a') ≤ dist a a') finite_range_valued_filtrations_dense.denseRange_val
    (isClosed_le ((v.continuous_filtration_lift.comp continuous_fst).dist (v.continuous_filtration_lift.comp continuous_snd)) continuous_dist)
    (fun a a' => (v.finite_range_lift_is_shifted_sup a.2).dist_le_of_near_minimizers (v.finite_range_lift_is_shifted_sup a'.2) (left_const_endpoints_of_finite_range a.2) (left_const_endpoints_of_finite_range a'.2)) a b

theorem lipschitz_filtration_lift : LipschitzWith 1 v.filtrationLift := LipschitzWith.mk_one v.dist_lift_le_dist

private theorem filtration_lift_zero : v.filtrationLift 0 = ShiftedLatticeFiltration.o :=
  point_eq_of_subspace_eq ((IsLUB.unique (v.finite_range_lift_is_shifted_sup finite_range_zero_step) zero_step_has_shifted_sup).trans base_point_subspace_eq_origin.symm)

private theorem dist_lift_origin_eq_radial_norm (y : ValuedFiltration 𝔏) : dist (v.filtrationLift y) ShiftedLatticeFiltration.o = radialNorm y :=
  eq_of_continuous_finite_range_eq (v.continuous_filtration_lift.dist continuous_const)
    (continuous_id.dist continuous_const) (fun _ hy => (v.finite_range_lift_is_shifted_sup hy).dist_shifted_sup_origin_eq_radial_norm (left_const_endpoints_of_finite_range hy)) y

private theorem filtration_lift_constant_speed_ray (y : ValuedFiltration 𝔏) : IsConstantSpeedRay (fun ξ : ℝ≥0 => v.filtrationLift (ξ • y)) (radialNorm y) := fun s t => by
  refine le_antisymm ((v.dist_lift_le_dist _ _).trans_eq (is_constant_speed_ray_smul y s t)) ?_
  have h := abs_dist_sub_le (v.filtrationLift (s • y)) (v.filtrationLift (t • y)) ShiftedLatticeFiltration.o
  rwa [v.dist_lift_origin_eq_radial_norm, v.dist_lift_origin_eq_radial_norm, radial_norm_smul, radial_norm_smul, ← sub_mul, abs_mul,
    abs_of_nonneg (radial_norm_nonneg y), mul_comm] at h

private theorem local_projection_and_pairing_action (ξ : ℝ≥0) (y : ValuedFiltration 𝔏) : v.centeredFiltrationLift (ξ • y) = v.filtrationLift (ξ • y.centerBySlopeMoment) :=
  congrArg v.filtrationLift (centered_filtration_smul ξ y)

private theorem centered_lift_constant_speed_ray (y : ValuedFiltration 𝔏) : IsConstantSpeedRay (fun ξ : ℝ≥0 => v.centeredFiltrationLift (ξ • y)) (radialNorm y.centerBySlopeMoment) := by
  simpa only [v.local_projection_and_pairing_action] using v.filtration_lift_constant_speed_ray y.centerBySlopeMoment

private theorem centered_lift_zero_smul (y : ValuedFiltration 𝔏) : v.centeredFiltrationLift ((0 : ℝ≥0) • y) = ShiftedLatticeFiltration.o := by
  rw [v.local_projection_and_pairing_action, MetricCone.zero_smul', v.filtration_lift_zero]

private theorem centered_busemann_slope_eq (y : ValuedFiltration 𝔏) (n : v.T.toShiftedLatticeSystem.X) :
    v.b y n = busemannSlope (fun ξ : ℝ≥0 => v.filtrationLift (ξ • y.centerBySlopeMoment)) n :=
  congrArg (busemannSlope · n) (funext fun ξ => v.local_projection_and_pairing_action ξ y)

theorem degree_defect_lift_eq_mean (y : ValuedFiltration 𝔏) : v.integerMatrixDegreeDefect (v.filtrationLift y) = y.slopeMoment :=
  eq_of_continuous_finite_range_eq (f := fun y => v.integerMatrixDegreeDefect (v.filtrationLift y)) (ShiftedLatticeFiltration.continuous_shifted_point_valuation.comp v.continuous_filtration_lift) continuous_filtration_mean
    (fun y hy => by rw [integerMatrixDegreeDefect, (v.finite_range_lift_is_shifted_sup hy).integerMatrixDegreeDefect (left_const_endpoints_of_finite_range hy), (left_const_endpoints_of_finite_range hy).degree_realization_endpoint_identity]) y

theorem filtration_lift_translate (y : ValuedFiltration 𝔏) (c : ℝ) : (v.filtrationLift (y.translateLevels c)).pt.1 = v.T.approx_tensor_pow (-c) (v.filtrationLift y).pt.1 := by
  have e : v.filtrationLift (y.translateLevels c) = (v.filtrationLift y).shift c := by
    refine eq_of_continuous_finite_range_eq (f := fun y => v.filtrationLift (y.translateLevels c)) (g := fun y => (v.filtrationLift y).shift c)
      (v.continuous_filtration_lift.comp (isometry_translate_filtration c).continuous)
      ((Isometry.of_dist_eq (ShiftedLatticeFiltration.dist_shift_shift_eq_dist c)).continuous.comp v.continuous_filtration_lift) (fun y hy => ?_) y
    refine point_eq_of_subspace_eq (IsLUB.unique (v.finite_range_lift_is_shifted_sup (finite_range_step_translate hy c)) ?_)
    rw [ShiftedLatticeFiltration.shift_point_eq_lattice_shift, coe_valued_lattice_shift_eq]
    exact (v.finite_range_lift_is_shifted_sup hy).approx_tensor_pow (left_const_endpoints_of_finite_range hy) c
  rw [e]
  exact coe_valued_lattice_shift_eq c _

theorem centered_lift_eq_shift_by_mean (y : ValuedFiltration 𝔏) : (v.centeredFiltrationLift y).pt.1 = v.T.approx_tensor_pow y.slopeMoment (v.filtrationLift y).pt.1 :=
  (v.filtration_lift_translate y _).trans (by rw [neg_neg])

theorem centered_filtration_lift_zero : v.centeredFiltrationLift 0 = ShiftedLatticeFiltration.o := (congrArg v.filtrationLift centered_filtration_zero).trans v.filtration_lift_zero

theorem centered_lift_mem_target (y : ValuedFiltration 𝔏) : v.centeredFiltrationLift y ∈ v.B := v.filtration_lift_mem_target _

theorem defect_base_pow_eq_zero : v.integerMatrixDegreeDefect ShiftedLatticeFiltration.o = 0 := by rw [← v.filtration_lift_zero, degree_defect_lift_eq_mean, slope_moment_zero]

/-- On the degree-zero fiber, the centered slope of a finite-range filtration is the integral of the lattice degrees of its steps. -/
theorem busemann_eq_integral_on_degree_zero (y : ValuedFiltration 𝔏) (hy : (Set.range y.step).Finite) (n) (h0 : v.integerMatrixDegreeDefect n = 0) :
    v.b y n = ∫ β, v.T.latticeDegree (v.localSubspaceOrderHom (y.step β)) n.pt.1 := by
  have hc : (Set.range y.centerBySlopeMoment.step).Finite := finite_range_step_translate hy _
  rw [integerMatrixDegreeDefect] at h0
  rw [v.centered_busemann_slope_eq, busemann_slope_eq_integral_degree (P := v.pre) hc (fun ξ => v.finite_range_lift_is_shifted_sup (finite_range_step_smul hc ξ))
    (v.filtration_lift_constant_speed_ray _) (by rw [MetricCone.zero_smul', v.filtration_lift_zero]) n]
  simp only [centeredDegreeDensity, centerBySlopeMoment, step_translate_levels, h0, ite_self, sub_zero]
  exact integral_sub_right_eq_self (fun β => v.T.latticeDegree (v.localSubspaceOrderHom (y.step β)) n.pt.1) _

/-- The centered lift is nonexpansive, lies in the degree-zero fiber, and gives rays whose Busemann slope differences satisfy a product distance bound. -/
theorem centered_lift_metric_and_slope (y y' : ValuedFiltration 𝔏) : dist (v.centeredFiltrationLift y) (v.centeredFiltrationLift y') ≤ dist y.centerBySlopeMoment y'.centerBySlopeMoment ∧ v.integerMatrixDegreeDefect (v.centeredFiltrationLift y) = 0 ∧
    IsConstantSpeedRay (fun ξ : ℝ≥0 => v.centeredFiltrationLift (ξ • y)) (radialNorm y.centerBySlopeMoment) ∧ v.centeredFiltrationLift ((0 : ℝ≥0) • y) = ShiftedLatticeFiltration.o ∧
    ∀ n n', v.integerMatrixDegreeDefect n = 0 → v.integerMatrixDegreeDefect n' = 0 →
      |(v.b y n - v.b y' n) - (v.b y n' - v.b y' n')| ≤ dist y.centerBySlopeMoment y'.centerBySlopeMoment * dist n n' := by
  refine ⟨v.dist_lift_le_dist _ _, (v.degree_defect_lift_eq_mean _).trans (centered_mean_eq_zero v.total_valuation_eq_one _), v.centered_lift_constant_speed_ray y, v.centered_lift_zero_smul y,
    fun n n' _ _ => (v.centered_lift_constant_speed_ray y).abs_busemann_slope_sub_sub_le (v.centered_lift_constant_speed_ray y') (fun t => ?_) n n'⟩
  rw [v.local_projection_and_pairing_action, v.local_projection_and_pairing_action, mul_comm, ← MetricCone.dist_smul_eq_mul_dist]
  exact v.dist_lift_le_dist _ _

theorem filtration_busemann_slope_at_origin (y : ValuedFiltration 𝔏) : v.b y ShiftedLatticeFiltration.o = 0 := by
  rw [b, ← v.centered_lift_zero_smul y, busemann_slope_at_origin]

theorem busemann_scale_translate (ξ : ℝ≥0) (c : ℝ) (y : ValuedFiltration 𝔏) (n) : v.b ((ξ • y).translateLevels c) n = ξ * v.b y n := by
  rw [v.centered_busemann_slope_eq, v.centered_busemann_slope_eq, centered_shift_eq v.total_valuation_eq_one, centered_filtration_smul,
    ← (v.filtration_lift_constant_speed_ray _).busemann_slope_rescale_ray ξ n]
  simp only [mul_smul]

theorem filtration_busemann_slope_geodesic_concave (y : ValuedFiltration 𝔏) : IsGeodesicConcave (v.b y) := by
  unfold b; exact busemann_slope_geodesic_concave (v.centered_lift_constant_speed_ray y)

theorem abs_busemann_le_norm_mul_dist (y : ValuedFiltration 𝔏) (n) : |v.b y n| ≤ radialNorm y.centerBySlopeMoment * dist n ShiftedLatticeFiltration.o := by
  simpa only [← b.eq_1, filtration_busemann_slope_at_origin, sub_zero] using (v.centered_lift_constant_speed_ray y).abs_busemann_slope_sub_le n ShiftedLatticeFiltration.o

theorem dist_centered_lift_origin (y : ValuedFiltration 𝔏) : dist (v.centeredFiltrationLift y) ShiftedLatticeFiltration.o = radialNorm y.centerBySlopeMoment := v.dist_lift_origin_eq_radial_norm _

theorem is_convex_nonempty_degree_fiber : IsNonemptyClosedGeodesicConvex {n ∈ v.B | v.integerMatrixDegreeDefect n = 0} :=
  v.is_nonempty_closed_geodesic_convex.geodesic_convex_inter (ShiftedLatticeFiltration.is_convex_nonempty_degree_fiber ⟨ShiftedLatticeFiltration.o, v.defect_base_pow_eq_zero⟩)
    ⟨ShiftedLatticeFiltration.o, v.centered_filtration_lift_zero ▸ v.centered_lift_mem_target 0, v.defect_base_pow_eq_zero⟩

private theorem cone_pairing_le_busemann_slope (u w : ValuedFiltration 𝔏) : conePairing u w ≤ busemannSlope (fun ξ : ℝ≥0 => v.filtrationLift (ξ • u)) (v.filtrationLift w) := by
  have L := v.filtration_lift_constant_speed_ray u
  have lim := (tendsto_const_div_two_mul_time (radialNorm w ^ 2)).const_sub (conePairing u w)
  rw [sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim (L.tendsto_busemann_quotient _) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (0 : ℝ) < t := ht
  have sq := pow_le_pow_left₀ dist_nonneg (v.dist_lift_le_dist w (t • u)) 2
  rw [dist_sq_eq_norm_sq_sub_pairing w, radial_norm_smul, cone_pairing_smul_right, cone_pairing_comm w u] at sq
  rw [busemannQuotient, L.dist_ray_origin_eq_speed_mul, le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
  nlinarith

/-- The centered lift bounds cone pairings from below by Busemann slopes and satisfies a squared-distance estimate on the degree-zero fiber. -/
theorem centered_lift_pairing_and_dist_bounds (y z : ValuedFiltration 𝔏) : conePairing y.centerBySlopeMoment z.centerBySlopeMoment ≤ v.b y (v.centeredFiltrationLift z) ∧ ∀ n, v.integerMatrixDegreeDefect n = 0 →
    dist n (v.centeredFiltrationLift y) ^ 2 ≤ dist n ShiftedLatticeFiltration.o ^ 2 + radialNorm y.centerBySlopeMoment ^ 2 - 2 * v.b y n :=
  ⟨v.centered_busemann_slope_eq y _ ▸ v.cone_pairing_le_busemann_slope _ _, fun n _ => by
    simpa only [one_smul, v.centered_lift_zero_smul, ← b.eq_1] using (v.centered_lift_constant_speed_ray y).dist_sq_ray_one_le_busemann n⟩

/-- Equivariance of the lift on finite-range filtrations extends to the centered lift and its Busemann slopes. -/
theorem centered_lift_and_slope_equivariant (g : v.T.toShiftedLatticeSystem.X → v.T.toShiftedLatticeSystem.X) (hg : Isometry g) (γ : ValuedFiltration 𝔏 → ValuedFiltration 𝔏)
    (hγ : Continuous γ) (hs : ∀ (ξ : ℝ≥0) y, γ (ξ • y) = ξ • γ y) (hc : ∀ y, γ y.centerBySlopeMoment = (γ y).centerBySlopeMoment)
    (h : ∀ y, (Set.range y.step).Finite → v.filtrationLift (γ y) = g (v.filtrationLift y)) (y : ValuedFiltration 𝔏) (n) :
    v.centeredFiltrationLift (γ y) = g (v.centeredFiltrationLift y) ∧ v.b (γ y) (g n) = v.b y n := by
  have hu : ∀ w, v.centeredFiltrationLift (γ w) = g (v.centeredFiltrationLift w) := fun w => (congrArg v.filtrationLift (hc w)).symm.trans
    (eq_of_continuous_finite_range_eq (v.continuous_filtration_lift.comp hγ) (hg.continuous.comp v.continuous_filtration_lift) h _)
  exact ⟨hu y, by simp only [b, ← hs, hu]; exact busemann_slope_isometry hg _ n⟩
end FiltrationLift

namespace SaturatedSubspaceRealization
open SubspaceSystem SubspaceSystem.Sub Matrix

private theorem sum_elim_eq_zero_iff {α β W : Type*} [Zero W] {a : α → W} {b : β → W} :
    Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := by simp [funext_iff, Sum.forall]

section Calculus
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ι κ μ ι' κ' : Type}

theorem cast_int_matrix_int (t : Matrix κ ι ℤ) : castIntMatrix ℤ t = t := rfl
theorem cast_int_matrix_one [DecidableEq ι] : castIntMatrix R (1 : Matrix ι ι ℤ) = 1 :=
    Matrix.map_one _ Int.cast_zero Int.cast_one
theorem cast_int_matrix_zero : castIntMatrix R (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
theorem cast_int_matrix_neg (t : Matrix κ ι ℤ) : castIntMatrix R (-t) = -castIntMatrix R t := Matrix.map_neg _ Int.cast_neg t
theorem cast_int_matrix_reindex_matrix (f : κ → ι) : castIntMatrix R (reindexMatrix ℤ f) = reindexMatrix R f := reindex_matrix_map (Int.castRingHom R) f
theorem cast_int_matrix_mul [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : castIntMatrix R (s * t) =
    castIntMatrix R s * castIntMatrix R t :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem cast_int_matrix_from_rows (s : Matrix κ ι ℤ) (t : Matrix μ ι ℤ) :
    castIntMatrix R (fromRows s t) = fromRows (castIntMatrix R s) (castIntMatrix R t) := fromRows_map ..
theorem cast_int_matrix_from_cols (s : Matrix ι κ ℤ) (t : Matrix ι μ ℤ) :
    castIntMatrix R (fromCols s t) = fromCols (castIntMatrix R s) (castIntMatrix R t) := fromCols_map ..
theorem cast_int_matrix_block_diag (s : Matrix κ ι ℤ) (t : Matrix κ' ι' ℤ) :
    castIntMatrix R (fromBlocks s 0 0 t) = fromBlocks (castIntMatrix R s) 0 0 (castIntMatrix R t) := by
  ext (i | i) (j | j) <;> simp
/-- Every finite rational matrix is a nonzero scalar multiple of the cast of an integer matrix. -/
theorem exists_unit_smul_int_matrix [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • castIntMatrix ℚ t' := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun p : κ × ι => t p.1 p.2
  have h0 : ((b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b)
  refine ⟨((b : ℤ) : ℚ)⁻¹, .of fun k i => (hb (k, i)).choose, (inv_ne_zero h0).isUnit, ?_⟩
  ext k i
  have := (hb (k, i)).choose_spec
  simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at this
  simp [this, h0]

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem matrix_comap_fromRows_bot (s : Matrix κ ι R) (t : Matrix μ ι R) :
    pullbackTensorValuation (fromRows s t) (⊥ : M.Sub (κ ⊕ μ)) = pullbackTensorValuation s ⊥ ⊓ pullbackTensorValuation t ⊥ :=
  subspace_eq_of_mem_iff fun x => by simp only [mem_subspace_inf_iff, mem_subspace_pullback, mem_subspace_bot_iff, generated_action_fromRows_apply,
      sum_elim_eq_zero_iff]

theorem matrix_sup_le_pow_of_forall_le (v : Matrix ι κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    matrixSupSubspace v U ≤ V.pow ι := Finset.sup_le fun i _ => by
  have := matrix_map_pow_le (Matrix.of fun j (_ : Unit) => v j i) (U i)
  rw [subspace_pow_unit_eq] at this
  exact this.trans fun _ hx => mem_subspace_coordinate_power.2 fun j => h i (mem_subspace_coordinate_power.1 hx j)

theorem matrixSup_fromCols_elim (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    matrixSupSubspace (fromCols v v') (Sum.elim U U') = matrixSupSubspace v U ⊔ matrixSupSubspace v' U' := by
  simp only [matrixSupSubspace]
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem matrix_sup_block_diag (v : Matrix ι κ R) (v' : Matrix ι' κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    matrixSupSubspace (fromBlocks v 0 0 v') (Sum.elim U U') = (matrixSupSubspace v U).degree_direct_sum_of_generated (matrixSupSubspace v' U') := by
  classical
  rw [← fromCols_fromRows_eq_fromBlocks, matrixSup_fromCols_elim, ← subspace_map_one (Sub.degree_direct_sum_of_generated _ _), ← fromBlocks_one,
    ← fromCols_fromRows_eq_fromBlocks, matrix_map_direct_sum_fromCols]
  simp only [matrixSupSubspace_map, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]

theorem indexed_product_eq_matrix_sup (U : κ → M.Sub Unit) : Sub.indexedSubspaceProduct U = matrixSupSubspace (reindexMatrix R Prod.snd) U := by
  classical
  have e : (fun j (q : Unit × κ) => reindexMatrix R Prod.snd j q.2) =
      (1 : Matrix (Unit × κ) (Unit × κ) R) := by
    ext ⟨⟨⟩, j⟩ ⟨⟨⟩, j'⟩; simp [reindexMatrix, one_apply, eq_comm]
  rw [subspace_restrict_le, e, subspace_map_one]

/-- The intersection of two constrained images is the image of their direct sum subject to the original constraints and equality of outputs. -/
theorem inf_matrix_images_eq_constrained_map (X : M.Sub ι) (X' : M.Sub ι') (k : Matrix κ ι R) (k' : Matrix κ' ι' R) (p : Matrix μ ι R)
    (p' : Matrix μ ι' R) :
    (X.degree_direct_sum_of_generated X' ⊓ pullbackTensorValuation (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) ⊥).map (fromCols p 0) =
      (X ⊓ pullbackTensorValuation k ⊥).map p ⊓ (X' ⊓ pullbackTensorValuation k' ⊥).map p' := subspace_eq_of_mem_iff fun y => by
  simp only [mem_subspace_map, mem_subspace_inf_iff, mem_subspace_direct_sum, mem_subspace_pullback, mem_subspace_bot_iff, generated_action_fromRows_apply,
      generated_action_fromBlocks_apply,
    generated_action_fromCols_apply, generated_subspace_action_zero_apply, generated_subspace_action_neg_apply, add_zero, zero_add, sum_elim_eq_zero_iff, add_neg_eq_zero]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, ⟨hk, hk'⟩, hp⟩, rfl⟩
    exact ⟨⟨_, ⟨h, hk⟩, rfl⟩, _, ⟨h', hk'⟩, hp.symm⟩
  · rintro ⟨⟨a, ⟨ha, hk⟩, rfl⟩, a', ⟨ha', hk'⟩, hp⟩
    exact ⟨Sum.elim a a', ⟨⟨ha, ha'⟩, ⟨hk, hk'⟩, hp.symm⟩, rfl⟩
end Calculus

/-- A presentation of a subspace by a matrix span of generators followed by kernel constraints and a matrix image. -/
structure MatrixSubspacePresentation (A ι : Type) : Type 1 where
  (ρ κ μ : Type)
  [ambientIndexFintype : Fintype ρ]
  [matrixGeneratorIndexFintype : Fintype κ]
  [constraintIndexFintype : Fintype μ]
  v : Matrix ρ κ ℤ
  a : κ → A
  k : Matrix μ ρ ℤ
  p : Matrix ι ρ ℤ
attribute [instance] MatrixSubspacePresentation.ambientIndexFintype MatrixSubspacePresentation.matrixGeneratorIndexFintype MatrixSubspacePresentation.constraintIndexFintype

namespace MatrixSubspacePresentation
variable {A ι κ : Type} [Fintype ι] [Fintype κ] {R : Type} [CommRing R] {M : SubspaceSystem.{u} R}

def eval (d : MatrixSubspacePresentation A ι) (U : A → M.Sub Unit) : M.Sub ι :=
  (matrixSupSubspace (castIntMatrix R d.v) (fun i => U (d.a i)) ⊓ pullbackTensorValuation (castIntMatrix R d.k) ⊥).map (castIntMatrix R d.p)

def gen (a : A) : MatrixSubspacePresentation A Unit := ⟨Unit, Unit, Unit, 1, fun _ => a, 0, 1⟩
def map (t : Matrix κ ι ℤ) (d : MatrixSubspacePresentation A ι) : MatrixSubspacePresentation A κ := ⟨d.ρ, d.κ, d.μ, d.v, d.a, d.k, t * d.p⟩
def meet_closed (d d' : MatrixSubspacePresentation A ι) : MatrixSubspacePresentation A ι :=
  ⟨d.ρ ⊕ d'.ρ, d.κ ⊕ d'.κ, (d.μ ⊕ d'.μ) ⊕ ι, fromBlocks d.v 0 0 d'.v, Sum.elim d.a d'.a,
    fromRows (fromBlocks d.k 0 0 d'.k) (fromCols d.p (-d'.p)), fromCols d.p 0⟩

variable (U : A → M.Sub Unit)

theorem presentation_eval_gen (a : A) : (gen a).eval U = U a := by
  have h0 : pullbackTensorValuation (0 : Matrix Unit Unit R) (⊥ : M.Sub Unit) = ⊤ := top_unique fun x _ => by simp
  have h1 : (Matrix.of fun i (_ : Unit) => (1 : Matrix Unit Unit R) i default) = 1 := by ext; simp
  have e : (gen a).eval U = Sub.map (castIntMatrix R (1 : Matrix Unit Unit ℤ))
      (matrixSupSubspace (castIntMatrix R (1 : Matrix Unit Unit ℤ)) (fun _ : Unit => U a) ⊓ pullbackTensorValuation (castIntMatrix R (0 : Matrix Unit Unit ℤ)) ⊥) := rfl
  rw [e, cast_int_matrix_one, cast_int_matrix_zero, h0, inf_top_eq, subspace_map_one]
  simp only [matrixSupSubspace, Finset.univ_unique, Finset.sup_singleton]
  show Sub.map _ (U a) = U a
  rw [h1, subspace_map_one]

theorem presentation_eval_map (t : Matrix κ ι ℤ) (d : MatrixSubspacePresentation A ι) :
    (d.map t).eval U = (d.eval U).map (castIntMatrix R t) := by
  unfold eval
  rw [subspace_map_map_eq_mul, ← cast_int_matrix_mul]
  rfl

theorem presentation_eval_intersect (d d' : MatrixSubspacePresentation A ι) : (d.meet_closed d').eval U = d.eval U ⊓ d'.eval U := by
  have hU : (fun i => U (Sum.elim d.a d'.a i)) =
      Sum.elim (fun i => U (d.a i)) (fun i => U (d'.a i)) := by
    funext i; cases i <;> rfl
  show Sub.map (castIntMatrix R (fromCols d.p 0)) (matrixSupSubspace (castIntMatrix R (fromBlocks d.v 0 0 d'.v))
    (fun i => U (Sum.elim d.a d'.a i)) ⊓ pullbackTensorValuation (castIntMatrix R (fromRows (fromBlocks d.k 0 0 d'.k) (fromCols d.p (-d'.p)))) ⊥) = _
  rw [hU, cast_int_matrix_from_cols, cast_int_matrix_block_diag, cast_int_matrix_from_rows, cast_int_matrix_block_diag, cast_int_matrix_from_cols,
      cast_int_matrix_neg, cast_int_matrix_zero,
    matrix_sup_block_diag, inf_matrix_images_eq_constrained_map]
  rfl

/-- Every rational subspace generated by a family containing the top subspace has an integer matrix presentation. -/
theorem exists_presentation_of_generated {M : SubspaceSystem.{u} ℚ} {U : A → M.Sub Unit} (top : ∃ a, U a = ⊤) {S : M.Sub ι}
    (h : IsGeneratedSubspace (Set.range U) ι S) : ∃ d : MatrixSubspacePresentation A ι, d.eval U = S := by
  obtain ⟨a₀, ha₀⟩ := top
  obtain ⟨w, rfl⟩ := (SubspaceSystem.isGeneratedSubspace_iff_exists_term U S).1 h
  obtain ⟨n, m, a, k, p, hw⟩ := w.exists_fin_subspace_presentation
  obtain ⟨c, k', hc, rfl⟩ := exists_unit_smul_int_matrix k
  obtain ⟨c', p', hc', rfl⟩ := exists_unit_smul_int_matrix p
  refine ⟨⟨Unit × Fin n, Fin n, Fin m, reindexMatrix ℤ Prod.snd, fun j => (a j).elim a₀ id, k', p'⟩, ?_⟩
  have e : (fun j => U ((a j).elim a₀ id)) = fun j => (a j).elim ⊤ U :=
      funext fun j => by cases a j <;> simp [ha₀]
  rw [hw M U, matrix_map_unit_smul hc', matrix_comap_unit_smul hc]
  simp only [eval]
  rw [cast_int_matrix_reindex_matrix, ← indexed_product_eq_matrix_sup, e]

theorem subspaceTerm_rank_eq_sub_spans {M : RankedSubspaceSystem.{u} R} (U : A → M.Sub Unit) (d : MatrixSubspacePresentation A ι) : RankedSubspaceSystem.subspaceRank (M := M) (d.eval U) =
    RankedSubspaceSystem.subspaceRank (M := M) (matrixSupSubspace (castIntMatrix R (fromRows d.k d.p * d.v)) fun i => U (d.a i)) -
      RankedSubspaceSystem.subspaceRank (M := M) (matrixSupSubspace (castIntMatrix R (d.k * d.v)) fun i => U (d.a i)) := by
  rw [eval, cast_int_matrix_mul, cast_int_matrix_mul, cast_int_matrix_from_rows, ← matrixSupSubspace_map, ← matrixSupSubspace_map]
  generalize (matrixSupSubspace (castIntMatrix R d.v) fun i => U (d.a i)) = X
  have h1 := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel (M := M) (castIntMatrix R d.p) (X ⊓ pullbackTensorValuation (castIntMatrix R d.k) ⊥)
  have h2 := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel (M := M) (castIntMatrix R d.k) X
  have h3 := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel (M := M) (fromRows (castIntMatrix R d.k) (castIntMatrix R d.p)) X
  rw [matrix_comap_fromRows_bot, ← inf_assoc] at h3
  linarith
end MatrixSubspacePresentation

end SaturatedSubspaceRealization
end Shukta
end
end
end

section
@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shukta
namespace SaturatedSubspaceRealization
open SubspaceSystem SubspaceSystem.Sub ClosedSubspaceSystem
variable {T : ClosedSubspaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem rel_le_base_shift_ne_top (hS : S ∈ T.C ι) (φ : ℝ) : T.rel S (T.approx_tensor_pow φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨rel_closed_base_pow_ne_top hS, (T.fin _ (shift_mem_lattice φ (T.base_pow_mem_lattice ι))).2⟩) (T.rel_triangle_bound _ _ _)

theorem valuationShift_mono_subspace (hS' : S' ∈ T.C ι) (h : S ≤ S') (φ : ℝ) : T.local_scalar_map_eq_valuation_shift S φ ≤ T.local_scalar_map_eq_valuation_shift S' φ :=
  ENNReal.toReal_mono (rel_le_base_shift_ne_top hS' φ) (T.rel_le_rel_of_left_le h _)

theorem endomorphism_rank_mono_of_closed (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.endomorphismRank S ≤ T.endomorphismRank S' := valuationShift_mono_subspace hS' h 1

theorem saturate_eq_self_of_saturated (hS : T.IsSaturatedSubspace S) : T.saturateSubspace S = S := le_antisymm (saturateSubspace_le_of_saturated hS.1 hS le_rfl) (saturateSubspace_spec hS.1 hS.2.1).2.1

theorem map_le_base_pow_of_le (t : Matrix κ ι ℤ) (h : S ≤ T.o.pow ι) : S.map t ≤ T.o.pow κ :=
  ShiftedIntervalQuotient.map_le_base_pow_of_le t h

theorem valuation_shift_le_rel_add_shift (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (φ : ℝ) :
    T.local_scalar_map_eq_valuation_shift S φ ≤ (T.rel S (T.truncateAtLevel φ S')).toReal + T.local_scalar_map_eq_valuation_shift S' φ :=
  ENNReal.toReal_le_add ((T.rel_triangle_bound _ (T.truncateAtLevel φ S') _).trans_eq (by rw [truncateAtLevel, T.rel_sup_right_eq]))
    (ne_top_of_le_ne_top (rel_le_base_shift_ne_top hS φ) (T.rel_le_rel_of_right_ge S le_sup_right)) (rel_le_base_shift_ne_top hS' φ)

/-- A limit characterized by convergence of the valuation shifts of saturated subspaces is saturated and has the limiting rank. -/
theorem saturated_of_tendsto_valuation_shift {α : Type} {l : Filter α} [l.NeBot] {A : α → T.Sub ι} {P : T.Sub ι → Prop} (hA : ∀ x, T.IsSaturatedSubspace (A x))
    (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hP : P S) (h : ∀ φ, Tendsto (fun x => T.local_scalar_map_eq_valuation_shift (A x) φ) l (𝓝 (T.local_scalar_map_eq_valuation_shift S φ))) :
    ∃ S, T.IsSaturatedSubspace S ∧ P S ∧ Tendsto (fun x => T.endomorphismRank (A x)) l (𝓝 (T.endomorphismRank S)) :=
  ⟨S, (isSaturated_iff_linear_valuationShift hS ho).2 fun φ hφ => tendsto_nhds_unique (h φ) (((h 1).const_mul φ).congr fun x => ((isSaturated_iff_linear_valuationShift (hA x).1 (hA x).2.1).1 (hA x) φ hφ).symm), hP, h 1⟩

/-- An increasing sequence of saturated subspaces has a saturated upper bound whose rank is the limit of their ranks. -/
theorem exists_rank_limit_of_saturated_mono {A : ℕ → T.Sub ι} (hA : ∀ n, T.IsSaturatedSubspace (A n)) (mono : Monotone A) :
    ∃ S, T.IsSaturatedSubspace S ∧ (∀ n, A n ≤ S) ∧ Tendsto (fun n => T.endomorphismRank (A n)) atTop (𝓝 (T.endomorphismRank S)) := by
  obtain ⟨⟨hS, up, least⟩, lim⟩ := closedSup_spec_monotone_curve (A := fun t : ℝ≥0 => A ⌊t⌋₊) (fun t => (hA _).1)
    (mono.comp Nat.floor_mono) base_pow_mem_closed fun t => (hA _).2.1
  set S := T.closedSup (Set.range fun t : ℝ≥0 => A ⌊t⌋₊)
  have hA' n : A n ≤ S := by simpa using up _ ⟨(n : ℝ≥0), rfl⟩
  refine saturated_of_tendsto_valuation_shift hA hS (least _ base_pow_mem_closed (Set.forall_mem_range.2 fun t => (hA _).2.1)) hA' fun φ => ?_
  have r : Tendsto (fun n : ℕ => (T.rel S (T.truncateAtLevel φ (A n))).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((lim φ).comp (tendsto_natCast_atTop_atTop (R := ℝ≥0)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [sub_zero] using tendsto_const_nhds.sub r)
    tendsto_const_nhds (fun n => by linarith [valuation_shift_le_rel_add_shift hS (hA n).1 φ]) (fun n => valuationShift_mono_subspace hS (hA' n) φ)

/-- A decreasing sequence of saturated subspaces has a saturated lower bound whose rank is the limit of their ranks. -/
theorem exists_rank_limit_of_saturated_anti {A : ℕ → T.Sub ι} (hA : ∀ n, T.IsSaturatedSubspace (A n)) (anti : Antitone A) :
    ∃ S, T.IsSaturatedSubspace S ∧ (∀ n, S ≤ A n) ∧ Tendsto (fun n => T.endomorphismRank (A n)) atTop (𝓝 (T.endomorphismRank S)) := by
  obtain ⟨⟨hS, low, -⟩, lim⟩ := closedInf_spec_antitone_curve (A := fun t : ℝ => A ⌊t⌋₊) (fun t => (hA _).1)
    (anti.comp_monotone Nat.floor_mono)
  set S := T.closedInf (Set.range fun t : ℝ => A ⌊t⌋₊)
  have hA' n : S ≤ A n := by simpa using low _ ⟨(n : ℝ), rfl⟩
  refine saturated_of_tendsto_valuation_shift hA hS ((hA' 0).trans (hA 0).2.1) hA' fun φ => ?_
  have r : Tendsto (fun n : ℕ => (T.rel (A n) (T.truncateAtLevel φ S)).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((lim φ).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_add] using r.add (tendsto_const_nhds (x := T.local_scalar_map_eq_valuation_shift S φ)))
    (fun n => valuationShift_mono_subspace (hA n).1 (hA' n) φ)
    (fun n => valuation_shift_le_rel_add_shift (hA n).1 hS φ)

variable (T ι) in
/-- The subtype of subspaces of a closed subspace system that satisfy saturation. -/
def SaturatedSubspace : Type := {S : T.Sub ι // T.IsSaturatedSubspace S}

/-- Saturates a closed subspace bounded by the base power and bundles the resulting saturation proof. -/
def toSaturatedSubspace (S : T.Sub ι) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : SaturatedSubspace T ι := ⟨T.saturateSubspace S, (saturateSubspace_spec hS ho).1⟩

instance : SemilatticeInf (SaturatedSubspace T ι) := Subtype.semilatticeInf fun _ _ => IsSaturatedSubspace.meet_closed

theorem le_saturated_subspace_coe (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : S ≤ (toSaturatedSubspace S hS ho).1 := (saturateSubspace_spec hS ho).2.1

instance : Lattice (SaturatedSubspace T ι) where
  sup X Y := toSaturatedSubspace (X.1 ⊔ Y.1) ((T.C ι).sup_mem X.2.1 Y.2.1) (sup_le X.2.2.1 Y.2.2.1)
  le_sup_left _ _ := le_sup_left.trans (le_saturated_subspace_coe _ _)
  le_sup_right _ _ := le_sup_right.trans (le_saturated_subspace_coe _ _)
  sup_le X Y Z h h' := saturateSubspace_le_of_saturated ((T.C ι).sup_mem X.2.1 Y.2.1) Z.2 (sup_le h h')
  __ := (inferInstance : SemilatticeInf (SaturatedSubspace T ι))

theorem endomorphism_rank_sup_add_rank_inf (X Y : SaturatedSubspace T ι) : T.endomorphismRank (X ⊔ Y).1 + T.endomorphismRank (X ⊓ Y).1 = T.endomorphismRank X.1 + T.endomorphismRank Y.1 := by
  have := saturatedRank_saturate_modular X.2.1 X.2.2.1 Y.2.1 Y.2.2.1
  rwa [saturate_eq_self_of_saturated X.2, saturate_eq_self_of_saturated Y.2, saturate_eq_self_of_saturated (X.2.meet_closed Y.2)] at this

theorem saturated_rank_strict_mono : StrictMono fun X : SaturatedSubspace T ι => T.endomorphismRank X.1 := fun X Y h =>
  (endomorphism_rank_mono_of_closed Y.2.1 h.le).lt_of_ne fun e => h.ne (Subtype.ext (X.2.saturated_eq_of_le_of_rank_le Y.2 h.le e.ge))

instance : ContinuousValuedLattice (SaturatedSubspace T ι) where
  val X := T.endomorphismRank X.1
  val_sup_add_val_inf := endomorphism_rank_sup_add_rank_inf
  strict := saturated_rank_strict_mono
  up A h _ := (exists_rank_limit_of_saturated_mono (fun n => (A n).2) h).elim fun S hS => ⟨⟨S, hS.1⟩, hS.2⟩
  down A h _ := (exists_rank_limit_of_saturated_anti (fun n => (A n).2) h).elim fun S hS => ⟨⟨S, hS.1⟩, hS.2⟩

/-- The image of a saturated subspace under an integer matrix, saturated in the target coordinate space. -/
def saturatedMatrixImage (t : Matrix κ ι ℤ) (X : SaturatedSubspace T ι) : SaturatedSubspace T κ :=
  toSaturatedSubspace (X.1.map t) (T.map_mem_closed t _ X.2.1) (map_le_base_pow_of_le t X.2.2.1)

/-- The rank of a saturated subspace splits into the ranks of its saturated image and its intersection with the kernel. -/
theorem saturated_rank_image_add_kernel (hS : T.IsSaturatedSubspace S) (t : Matrix κ ι ℤ) :
    T.endomorphismRank S = T.endomorphismRank (T.saturateSubspace (S.map t)) + T.endomorphismRank (S ⊓ pullbackTensorValuation t ⊥) := by
  simpa only [saturate_eq_self_of_saturated, hS, hS.inf_comap_mem_closed t isSaturated_bot_and_rank_zero.1] using saturatedRank_saturate_rank_nullity t hS.1 hS.2.1

open Matrix MatrixSubspacePresentation
variable {M : RankedSubspaceSystem.{0} ℚ} {A : Type} {U : A → M.Sub Unit} {V : A → T.Sub Unit}

section
variable (pure : ∀ a, T.IsSaturatedSubspace (V a))
include pure

theorem matrixSupSubspace_mem_lattice {ρ : Type} [Fintype ρ] (v : Matrix ρ κ ℤ) (a : κ → A) :
    (matrixSupSubspace v fun i => V (a i)) ∈ T.C ρ ∧ (matrixSupSubspace v fun i => V (a i)) ≤ T.o.pow ρ :=
  ⟨matrixSup_mem_closed v fun i => (pure (a i)).1, matrix_sup_le_pow_of_forall_le v fun i => (pure (a i)).2.1.trans_eq (ClosedSubspaceSystem.subspace_pow_unit_eq _)⟩

theorem positiveTerm_eval_mem_lattice (d : MatrixSubspacePresentation A ι) : d.eval V ∈ T.C ι ∧ d.eval V ≤ T.o.pow ι :=
  (matrixSupSubspace_mem_lattice pure (castIntMatrix ℤ d.v) d.a).elim fun hC ho =>
    ⟨T.map_mem_closed _ _ (T.inf_comap_mem_closed _ _ hC _ (T.bot_mem' _)), map_le_base_pow_of_le _ (inf_le_left.trans ho)⟩

/-- The saturated rank of a presentation is the difference between the stacked constraint-and-output span rank and the constraint span rank. -/
theorem saturated_eval_rank_eq_sub (d : MatrixSubspacePresentation A ι) : T.endomorphismRank (T.saturateSubspace (d.eval V)) =
    T.endomorphismRank (T.saturateSubspace (matrixSupSubspace (fromRows d.k d.p * d.v) fun i => V (d.a i))) -
      T.endomorphismRank (T.saturateSubspace (matrixSupSubspace (d.k * d.v) fun i => V (d.a i))) := by
  obtain ⟨hC, ho⟩ := matrixSupSubspace_mem_lattice pure d.v d.a
  have h₁ := saturatedRank_saturate_rank_nullity (fromRows d.k d.p) hC ho
  have h₂ := saturatedRank_saturate_rank_nullity d.k hC ho
  simp only [matrixSupSubspace_map, matrix_comap_fromRows_bot, ← inf_assoc] at h₁ h₂
  simp only [MatrixSubspacePresentation.eval, cast_int_matrix_int]
  linarith [saturatedRank_saturate_rank_nullity d.p (T.inf_comap_mem_closed d.k _ hC ⊥ (T.bot_mem' _)) (inf_le_left.trans ho)]

/-- Evaluates a matrix presentation on saturated generators and saturates the resulting subspace. -/
def evalSaturatedPresentation (d : MatrixSubspacePresentation A ι) : SaturatedSubspace T ι := (positiveTerm_eval_mem_lattice pure d).elim (toSaturatedSubspace _)
end

/-- Agreement of matrix span ranks yields an extension from the generators that preserves rank and intersections and intertwines matrix images after saturation. -/
theorem exists_rank_preserving_extension (gen : ∀ (ι : Type) [Fintype ι], M.generatedSubspaceClosure (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.IsSaturatedSubspace (V a)) (top : ∃ a, U a = ⊤)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.endomorphismRank (T.saturateSubspace (matrixSupSubspace v fun i => V (a i))) = RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun i => U (a i))) :
    ∃ f : ∀ (ι : Type) [Fintype ι], M.Sub ι → SaturatedSubspace T ι, (∀ a, (f Unit (U a)).1 = V a) ∧
      (∀ (ι : Type) [Fintype ι] (S : M.Sub ι), T.endomorphismRank (f ι S).1 = RankedSubspaceSystem.subspaceRank S) ∧
      (∀ (ι : Type) [Fintype ι] (S S' : M.Sub ι), f ι (S ⊓ S') = f ι S ⊓ f ι S') ∧
      ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
        f κ (S.map (castIntMatrix ℚ t)) = saturatedMatrixImage t (f ι S) := by
  have dense (ι : Type) [Fintype ι] (S : M.Sub ι) : S ∈ ContinuousValuedLattice.valuationClosure {S | ∃ d : MatrixSubspacePresentation A ι, d.eval U = S} :=
    fun ε hε => ((gen ι).ge trivial ε hε).imp fun _ ⟨hB, h⟩ => ⟨exists_presentation_of_generated top hB, h⟩
  choose f ext val inf using fun (ι : Type) [Fintype ι] => ContinuousValuedLattice.exists_unique_extension_of_dense
      (P := fun S X => ∃ d : MatrixSubspacePresentation A ι, d.eval U = S ∧ evalSaturatedPresentation pure d = X)
      (by
        rintro _ _ ⟨d, rfl, rfl⟩
        show T.endomorphismRank (T.saturateSubspace _) = RankedSubspaceSystem.subspaceRank _
        rw [saturated_eval_rank_eq_sub pure, subspaceTerm_rank_eq_sub_spans U d, rk, rk, matrixSpanSubspace_eq_matrixSup, matrixSpanSubspace_eq_matrixSup])
      (by
        rintro _ _ _ _ ⟨d, rfl, rfl⟩ ⟨d', rfl, rfl⟩
        exact ⟨d.meet_closed d', presentation_eval_intersect U d d', Subtype.ext <| (congrArg T.saturateSubspace (presentation_eval_intersect V d d')).trans <|
          (positiveTerm_eval_mem_lattice pure d).elim fun h h' => (positiveTerm_eval_mem_lattice pure d').elim (saturateSubspace_inf_eq h h')⟩)
      fun S ε hε => (dense ι S ε hε).elim fun B ⟨⟨d, hd⟩, h⟩ => ⟨B, ⟨_, d, hd, rfl⟩, h⟩
  have iso (ι : Type) [Fintype ι] (S S' : M.Sub ι) : ContinuousValuedLattice.valuationDistance (f ι S) (f ι S') = ContinuousValuedLattice.valuationDistance S S' := by
    simp only [ContinuousValuedLattice.valuation_distance_eq_add_sub_inf, ← inf, val]
  refine ⟨f, fun a => ?_, val, inf, fun ι κ _ _ t S => ContinuousValuedLattice.eq_of_eq_on_dense_nonexpansive (dense ι)
      (fun X Y => (iso κ _ _).trans_le (RankedSubspaceSystem.lattice_dist_matrix_map_le _ X Y)) (fun X Y => (ContinuousValuedLattice.dist_map_le_of_val_diff_le (f := saturatedMatrixImage t) (fun X Y h => saturateSubspace_le_of_saturated (T.map_mem_closed t _ X.2.1) (saturatedMatrixImage t Y).2 ((subspace_map_mono t h).trans (le_saturated_subspace_coe _ _))) (fun a b h => show T.endomorphismRank (T.saturateSubspace _) - T.endomorphismRank (T.saturateSubspace _) ≤ T.endomorphismRank a.1 - T.endomorphismRank b.1 by
        linarith [saturated_rank_image_add_kernel a.2 t, saturated_rank_image_add_kernel b.2 t, endomorphism_rank_mono_of_closed (a.2.inf_comap_mem_closed t isSaturated_bot_and_rank_zero.1).1 (inf_le_inf_right (pullbackTensorValuation t ⊥) h)]) _ _).trans_eq (iso ι X Y)) ?_ S⟩
  · rw [← presentation_eval_gen U a, ext _ _ _ ⟨_, rfl, rfl⟩]
    exact (congrArg T.saturateSubspace (presentation_eval_gen V a)).trans (saturate_eq_self_of_saturated (pure a))
  · rintro _ ⟨d, rfl⟩
    rw [← presentation_eval_map, ext _ _ _ ⟨_, rfl, rfl⟩, ext _ _ _ ⟨d, rfl, rfl⟩]
    exact Subtype.ext ((congrArg T.saturateSubspace (by rw [presentation_eval_map, cast_int_matrix_int])).trans
      ((positiveTerm_eval_mem_lattice pure d).elim (saturate_map_saturate_eq t)).symm)

end SaturatedSubspaceRealization
end Shukta
end
end
end
section
@[expose] public section

noncomputable section
namespace Shukta
section
open SubspaceSystem.Sub ClosedSubspaceSystem SaturatedSubspaceRealization

/-- An order-preserving embedding of a rational ranked subspace system into saturated subspaces that respects ranks, direct sums, and matrix operations. -/
structure SaturatedSubspaceEmbedding (M : RankedSubspaceSystem.{0} ℚ) (T : ClosedSubspaceSystem) where
  localSubspaceOrderHom : ∀ {ι : Type} [Fintype ι], M.Sub ι →o T.Sub ι
  pure : ∀ {ι} [Fintype ι] (S : M.Sub ι), T.IsSaturatedSubspace (localSubspaceOrderHom S) ∧ T.endomorphismRank (localSubspaceOrderHom S) = RankedSubspaceSystem.subspaceRank S
  degree_direct_sum_of_generated : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    localSubspaceOrderHom (S.degree_direct_sum_of_generated S' : M.Sub (ι ⊕ κ)) = (localSubspaceOrderHom S).degree_direct_sum_of_generated (localSubspaceOrderHom S')
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    localSubspaceOrderHom (S ⊓ S'.pullbackTensorValuation (castIntMatrix ℚ t)) = localSubspaceOrderHom S ⊓ (localSubspaceOrderHom S').pullbackTensorValuation t
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (localSubspaceOrderHom S).map t ≤ localSubspaceOrderHom (S.map (castIntMatrix ℚ t))

/-- Rank agreement on matrix spans extends the correspondence of generators to a saturated embedding of the rational ranked subspace system. -/
theorem exists_saturated_subspace_embedding (M : RankedSubspaceSystem.{0} ℚ) (hm : M.totalValuation = 1) (T : ClosedSubspaceSystem) {A : Type} (U : A → M.Sub Unit)
    (V : A → T.Sub Unit) (gen : ∀ (ι : Type) [Fintype ι], M.generatedSubspaceClosure (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.IsSaturatedSubspace (V a)) (top : ∃ a, U a = ⊤ ∧ V a = T.o)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.endomorphismRank (T.saturateSubspace (SubspaceSystem.Sub.matrixSupSubspace v fun i => V (a i))) = RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun i => U (a i))) :
    ∃ b : SaturatedSubspaceEmbedding M T, ∀ a, b.localSubspaceOrderHom (U a) = V a := by
  obtain ⟨f, hU, hrk, hinf, hA⟩ := exists_rank_preserving_extension gen pure (top.imp fun _ h => h.1) rk
  have hi : ∀ {ι : Type} [Fintype ι] (S S' : M.Sub ι), (f ι (S ⊓ S')).1 = (f ι S).1 ⊓ (f ι S').1 :=
    fun S S' => congrArg Subtype.val (hinf _ S S')
  have mono : ∀ {ι : Type} [Fintype ι] {S S' : M.Sub ι}, S ≤ S' → (f ι S).1 ≤ (f ι S').1 := fun h => by
    rw [← inf_eq_left.2 h, hi]; exact inf_le_right
  have hs : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
      T.saturateSubspace ((f ι S).1.map t) = (f κ (S.map (castIntMatrix ℚ t))).1 := fun t S => by rw [hA]; rfl
  have hle : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
      (f ι S).1.map t ≤ (f κ (S.map (castIntMatrix ℚ t))).1 := fun t S => hs t S ▸
    (saturateSubspace_spec (T.map_mem_closed t _ (f _ S).2.1) (map_le_base_pow_of_le t (f _ S).2.2.1)).2.1
  have hc : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
      S.map (castIntMatrix ℚ t) ≤ S' → (f ι S).1 ≤ (f κ S').1.pullbackTensorValuation t := fun t S S' h =>
    subspace_map_le_iff_le_pullback.1 ((hle t S).trans (mono h))
  refine ⟨⟨⟨fun S => (f _ S).1, fun _ _ => mono⟩, fun S => ⟨(f _ S).2, hrk _ S⟩, fun S S' => ?_, fun t S S' => ?_, hle⟩, hU⟩
  · have hp := (f _ S).2.degree_direct_sum_of_generated (f _ S').2
    show (f _ _).1 = ((f _ S).1).degree_direct_sum_of_generated (f _ S').1
    refine (f _ _).2.saturated_eq_of_le_of_rank_le hp.1 ?_ (by rw [hp.2, hrk, hrk, hrk, RankedSubspaceSystem.subspace_rank_direct_sum])
    rw [subspace_direct_sum_eq_inf_pullbacks (f _ S).1]
    refine le_inf (hc _ _ _ ?_) (hc _ _ _ ?_) <;> rw [cast_int_matrix_reindex_matrix, subspace_map_le_iff_le_pullback, subspace_direct_sum_eq_inf_pullbacks]
    exacts [inf_le_left, inf_le_right]
  · have hX := (f _ S).2
    have hY := (f _ S').2
    show (f _ _).1 = (f _ S).1 ⊓ ((f _ S').1).pullbackTensorValuation t
    refine (f _ _).2.saturated_eq_of_le_of_rank_le (hX.inf_comap_mem_closed t hY) (le_inf (mono inf_le_left) (hc _ _ _ (subspace_map_le_iff_le_pullback.2 inf_le_right))) ?_
    have e1 := saturated_rank_image_add_kernel (hX.inf_comap_mem_closed t hY) t
    rw [inf_assoc, ← subspace_pullback_inf, inf_bot_eq, subspace_inf_pullback_map, saturateSubspace_inf_eq (T.map_mem_closed t _ hX.1)
        (map_le_base_pow_of_le t hX.2.1) hY.1 hY.2.1, saturate_eq_self_of_saturated hY, hs, ← hi, hrk] at e1
    have e2 := saturated_rank_image_add_kernel hX t
    rw [hs, hrk, hrk] at e2
    have m1 := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel (castIntMatrix ℚ t) (S ⊓ S'.pullbackTensorValuation (castIntMatrix ℚ t))
    rw [subspace_inf_pullback_map, inf_assoc, ← subspace_pullback_inf, inf_bot_eq] at m1
    rw [hrk]; linarith [RankedSubspaceSystem.rank_eq_matrix_image_add_kernel (castIntMatrix ℚ t) S]

namespace SaturatedSubspaceEmbedding
variable {M : RankedSubspaceSystem.{0} ℚ} {T : ClosedSubspaceSystem} (b : SaturatedSubspaceEmbedding M T) {ι κ : Type} [Fintype ι] [Fintype κ]
private theorem matrix_map_and_comap_unit_smul {c : ℚ} (hc : IsUnit c) (t : Matrix κ ι ℚ) (A : M.Sub ι) (B : M.Sub κ) :
    A.map (c • t) = A.map t ∧ B.pullbackTensorValuation (c • t) = B.pullbackTensorValuation t := by
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩ <;> simp [generated_subspace_action_smul, Submodule.map_smul, Submodule.comap_smul, hc.ne_zero]

theorem local_subspace_map_top (hm : M.totalValuation = 1) : b.localSubspaceOrderHom (⊤ : M.Sub ι) = T.o.pow ι :=
  (b.pure ⊤).1.saturated_eq_of_le_of_rank_le isSaturated_base_pow_and_rank.1 (b.pure ⊤).1.2.1 (by rw [(b.pure ⊤).2, RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, hm,
      mul_one, isSaturated_base_pow_and_rank.2])
theorem local_subspace_map_bot : b.localSubspaceOrderHom (⊥ : M.Sub ι) = ⊥ :=
  (isSaturated_bot_and_rank_zero.1.saturated_eq_of_le_of_rank_le (b.pure ⊥).1 bot_le (by rw [(b.pure ⊥).2, RankedSubspaceSystem.subspace_rank_bot,
      isSaturated_bot_and_rank_zero.2])).symm
theorem local_subspace_map_inf (S S' : M.Sub ι) : b.localSubspaceOrderHom (S ⊓ S') = b.localSubspaceOrderHom S ⊓ b.localSubspaceOrderHom S' := by
  classical
  simpa [cast_int_matrix_one] using b.comap 1 S S'
theorem local_subspace_map_sup_saturate (S S' : M.Sub ι) : b.localSubspaceOrderHom (S ⊔ S') = T.saturateSubspace (b.localSubspaceOrderHom S ⊔ b.localSubspaceOrderHom S') := by
  have hX := (b.pure S).1
  have hY := (b.pure S').1
  have hC := (T.C ι).sup_mem hX.1 hY.1
  have e := saturatedRank_saturate_modular hX.1 hX.2.1 hY.1 hY.2.1
  rw [saturate_eq_self_of_saturated hX, saturate_eq_self_of_saturated hY, saturate_eq_self_of_saturated (hX.meet_closed hY), ← b.local_subspace_map_inf, (b.pure _).2, (b.pure _).2,
      (b.pure _).2] at e
  refine ((saturateSubspace_spec hC (sup_le hX.2.1 hY.2.1)).1.saturated_eq_of_le_of_rank_le (b.pure _).1
    (saturateSubspace_le_of_saturated hC (b.pure _).1 (b.localSubspaceOrderHom.mono.le_map_sup S S')) ?_).symm
  rw [(b.pure _).2]; linarith [RankedSubspaceSystem.subspace_rank_modular S S']
theorem rel_saturated_truncate_le (S S' : M.Sub ι) (φ : ℕ) :
    T.rel (b.localSubspaceOrderHom S) (T.truncateAtLevel φ (b.localSubspaceOrderHom S')) ≤ ENNReal.ofReal φ * M.rel S S' := by
  have h := (b.pure S).1.rel_saturated_truncate_le (b.pure S').1 φ.cast_nonneg
  rw [← b.local_subspace_map_inf, (b.pure _).2, (b.pure _).2] at h
  refine h.trans_eq ?_
  rw [RankedSubspaceSystem.rel_eq_ofReal_lattice_rel, ← ENNReal.ofReal_mul φ.cast_nonneg]; rfl
private theorem local_matrix_image_le (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    b.localSubspaceOrderHom (S.map (castIntMatrix ℚ t)) = T.saturateSubspace ((b.localSubspaceOrderHom S).map t) := by
  have hX := (b.pure S).1
  have hC := T.map_mem_closed t _ hX.1
  refine ((saturateSubspace_spec hC (map_le_base_pow_of_le t hX.2.1)).1.saturated_eq_of_le_of_rank_le (b.pure _).1 (saturateSubspace_le_of_saturated hC (b.pure _).1
      (b.map t S)) ?_).symm
  have e := saturated_rank_image_add_kernel hX t
  rw [← b.local_subspace_map_bot, ← b.comap, (b.pure S).2, (b.pure _).2] at e
  rw [(b.pure _).2]; linarith [RankedSubspaceSystem.rank_eq_matrix_image_add_kernel (castIntMatrix ℚ t) S]


/-- A rank-preserving action on the rational system extends to the local realization with the required equivariance. -/
theorem exists_equivariant_local_action (hm : M.totalValuation = 1) {Γ : Type} [Group Γ] (a : SubspaceSystem.SubspaceSystemAction Γ M.toSubspaceSystem)
    (ha : ∀ g ι [Fintype ι] (S : M.Sub ι), RankedSubspaceSystem.subspaceRank (M := M) ((a.hom g).app ι S) = RankedSubspaceSystem.subspaceRank S) (a' : T.SubspaceSystemAction Γ)
    {𝒰 : Set (M.Sub Unit)} (gen : ∀ (ι : Type) [Fintype ι], M.generatedSubspaceClosure 𝒰 ι = Set.univ)
    (h : ∀ g, ∀ U ∈ 𝒰, a'.app g (b.localSubspaceOrderHom U) = b.localSubspaceOrderHom ((a.hom g).app Unit U)) (g : Γ) (S : M.Sub ι) :
    a'.app g (b.localSubspaceOrderHom S) = b.localSubspaceOrderHom ((a.hom g).app ι S) := by
  have e : ∀ {ι} [Fintype ι] {S : M.Sub ι}, SubspaceSystem.IsGeneratedSubspace 𝒰 ι S → a'.app g (b.localSubspaceOrderHom S) = b.localSubspaceOrderHom ((a.hom g).app ι S) := by
    intro ι _ S hS
    have hK : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub κ),
        b.localSubspaceOrderHom (X.pullbackTensorValuation (castIntMatrix ℚ t)) = T.o.pow ι ⊓ (b.localSubspaceOrderHom X).pullbackTensorValuation t := fun t X => by
      have := b.comap t ⊤ X; rwa [top_inf_eq, b.local_subspace_map_top hm] at this
    induction hS with
    | gen hU => exact h g _ hU
    | bot => rw [b.local_subspace_map_bot, a'.bottomStep, map_bot, b.local_subspace_map_bot]
    | @inf ι _ A B _ _ h1 h2 =>
      rw [b.local_subspace_map_inf, a'.meet_closed g (b.pure A).1.1 (b.pure B).1.1, h1, h2, map_inf, b.local_subspace_map_inf]
    | @sup ι _ A B _ _ h1 h2 =>
      have hX := (b.pure A).1
      have hY := (b.pure B).1
      rw [b.local_subspace_map_sup_saturate, a'.saturateSubspace g ((T.C ι).sup_mem hX.1 hY.1) (sup_le hX.2.1 hY.2.1), a'.sup g _ hX.1 _ hY.1, h1, h2,
        map_sup, b.local_subspace_map_sup_saturate]
    | @map ι κ _ _ t A _ ih =>
      obtain ⟨c, t', hc, rfl⟩ := exists_unit_smul_int_matrix t
      have hX := (b.pure A).1
      rw [(a.hom g).app_map_eq, (matrix_map_and_comap_unit_smul hc _ _ ⊥).1, (matrix_map_and_comap_unit_smul hc _ _ ⊥).1, b.local_matrix_image_le, b.local_matrix_image_le,
        a'.saturateSubspace g (T.map_mem_closed _ _ hX.1) (map_le_base_pow_of_le _ hX.2.1), a'.map g _ _ hX.1, ih]
    | @comap ι κ _ _ t B _ ih =>
      obtain ⟨c, t', hc, rfl⟩ := exists_unit_smul_int_matrix t
      rw [(a.hom g).app_pullback_eq, (matrix_map_and_comap_unit_smul hc _ ⊥ _).2, (matrix_map_and_comap_unit_smul hc _ ⊥ _).2, hK, hK,
        a'.inf_comap_mem_closed g _ _ base_pow_mem_closed _ (b.pure B).1.1, a'.o, ih]
  let P := fun F : M.Sub ι → T.Sub ι => (∀ S, F S ∈ T.C ι) ∧
    ∀ S S' (φ : ℕ), T.rel (F S) (T.truncateAtLevel φ (F S')) ≤ ENNReal.ofReal φ * M.rel S S'
  have key : ∀ F G, P F → P G → (∀ B, SubspaceSystem.IsGeneratedSubspace 𝒰 ι B → F B = G B) → ∀ S, F S ≤ G S := by
    rintro F G ⟨hF, lF⟩ ⟨hG, lG⟩ e S
    refine le_of_forall_le_nat_truncate (hF S) (hG S) fun φ => T.strict (le_antisymm (ENNReal.le_of_forall_pos_le_add
        fun ε hε _ => ?_) bot_le)
    obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ φ * δ ≤ ε := ⟨ε / (φ + 1), by positivity, by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [ε.coe_nonneg]⟩
    obtain ⟨B, hB, hd⟩ := (gen ι ▸ Set.mem_univ S : S ∈ M.generatedSubspaceClosure 𝒰 ι) δ hδ0
    refine (T.rel_triangle_bound _ (T.truncateAtLevel φ (G B)) _).trans ((add_le_add (e B hB ▸ lF S B φ) (le_trans ?_ (lG B S φ))).trans ?_)
    · simpa [truncateAtLevel, sup_assoc] using T.rel_sup_sup_le (G B) (T.truncateAtLevel φ (G S)) (T.approx_tensor_pow φ (T.o.pow ι))
    rw [← mul_add, RankedSubspaceSystem.rel_eq_ofReal_lattice_rel, RankedSubspaceSystem.rel_eq_ofReal_lattice_rel, ← ENNReal.ofReal_add
      (ContinuousValuedLattice.rel_nonneg _ _) (ContinuousValuedLattice.rel_nonneg _ _), ← ContinuousValuedLattice.valuation_distance_eq_rel_add_rel,
      ← ENNReal.ofReal_mul (by positivity), zero_add, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hd.le (by positivity)).trans hδ)
  have hP1 : P fun S => a'.app g (b.localSubspaceOrderHom S) := ⟨fun S => a'.mem g _ (b.pure S).1.1, fun S S' φ => by
    dsimp only
    rw [truncateAtLevel, ← a'.action_fixes_shift_base_pow g φ, ← a'.sup g _ (b.pure S').1.1 _ (T.shift_mem_closed _ _ base_pow_mem_closed), a'.rel g
        _ (b.pure S).1.1 _ ((T.C ι).sup_mem (b.pure S').1.1 (T.shift_mem_closed φ _ base_pow_mem_closed))]
    exact b.rel_saturated_truncate_le S S' φ⟩
  have hP2 : P fun S => b.localSubspaceOrderHom ((a.hom g).app ι S) := ⟨fun S => (b.pure _).1.1, fun S S' φ =>
    (b.rel_saturated_truncate_le _ _ φ).trans_eq (by rw [RankedSubspaceSystem.IsRankPreservingHom.rel (ha g)])⟩
  exact le_antisymm (key _ _ hP1 hP2 (fun _ => e) S) (key _ _ hP2 hP1 (fun _ h => (e h).symm) S)
end SaturatedSubspaceEmbedding
end

open Polynomial
open scoped NNReal

def IsValuedFiltration.actOnFiltration2 {L : Type*} [NormalizedCompleteValuedLattice L] {f : ℝ → L} (h : IsValuedFiltration f) : ValuedFiltration L := ValuedFiltration.ofSubspaceFamily f h
@[simp] theorem IsValuedFiltration.filtration_action_step2 {L : Type*} [NormalizedCompleteValuedLattice L] {f : ℝ → L} (h : IsValuedFiltration f) (a : ℝ) :
    h.actOnFiltration2.step a = f a := rfl
namespace PolynomialFiltrations
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

open Classical in
/-- The subspace whose coordinates individually lie in the prescribed unit subspaces. -/
def coordinateProduct {J : Type} [Fintype J] (A : J → M.Sub Unit) : M.Sub J :=
  ⨅ j, (A j).pullbackTensorValuation fun (_ : Unit) i => if i = j then 1 else 0
/-- A filtration constant on the intervals determined by the ceiling function and equal to top and bottom beyond the given integral cutoffs. -/
def IsBoundedIntegralFiltration (z : M.F) (R : ℕ) : Prop :=
  (∀ a, z.step a = z.step (⌈a⌉ : ℤ)) ∧ z.step (-R) = ⊤ ∧ z.step (R + 1) = ⊥
/-- Clips a filtration to the given radius and samples its levels at integers. -/
def truncateToIntegralFiltration (R : ℕ) (z : M.F) : M.F := (z.truncateRange R).discretizeLevels 1 0 one_pos

section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
/-- The linear polynomial whose two coefficients are the entries of a matrix row. -/
def rowLinearPolynomial (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) : A[X] := C (g i 0) * X + C (g i 1)
/-- The coefficient matrix for the action of a two-by-two matrix on homogeneous binary polynomials. -/
def homogeneousSubstitutionMatrix (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) : Matrix (Fin e) (Fin e) A :=
  fun i j =>
  (rowLinearPolynomial g 0 ^ (j : ℕ) * rowLinearPolynomial g 1 ^ (e - 1 - j)).coeff i
/-- The row matrix for evaluating homogeneous binary polynomials at a coordinate pair. -/
def homogeneousEvaluationMatrix (p : A × A) (e : ℕ) : Matrix Unit (Fin e) A :=
  fun _ i => p.1 ^ (i : ℕ) * p.2 ^ (e - 1 - i)
/-- The matrix of multiplication by a polynomial on truncated coefficient vectors. -/
def polynomialMulMatrix (q : A[X]) (e e' : ℕ) : Matrix (Fin e') (Fin e) A :=
  fun r i => (q * X ^ (i : ℕ)).coeff r
/-- The bidiagonal matrix for multiplication by a linear polynomial. -/
def linearPolynomialMulMatrix (α β : A) (e : ℕ) : Matrix (Fin (e + 1)) (Fin e) A := fun i j =>
  (if (i : ℕ) = j + 1 then α else 0) + if (i : ℕ) = j then β else 0
def trunc (A : Type) [CommRing A] (q e : ℕ) : Matrix (Fin q) (Fin e) A :=
  fun i j => if (i : ℕ) = j then 1 else 0
def tensorFunctional (A : Type) [CommRing A] (e i : ℕ) : Matrix Unit (Fin e) A :=
  fun _ j => if (j : ℕ) = i then 1 else 0
end Ring
/-- The vector obtained by rotating the first row so that the row annihilates it. -/
def firstRowKernelVector (g : Matrix (Fin 2) (Fin 2) K) : K × K := (-g 0 1, g 0 0)
/-- The determinant-one matrix whose first row vanishes at the specified point of the projective line. -/
def projectiveChartMatrix (s : OnePoint K) : Matrix (Fin 2) (Fin 2) K :=
  s.elim !![0, 1; -1, 0] fun a => !![1, -a; 0, 1]
def toRealCoordinates (s : OnePoint K) : K × K := s.elim (1, 0) fun a => (a, 1)

/-- Changes from the given polynomial basis and extracts its initial coefficients. -/
def jetExtractionMatrix (g : Matrix (Fin 2) (Fin 2) K) (q e : ℕ) : Matrix (Fin q) (Fin e) K :=
  trunc K q e * (homogeneousSubstitutionMatrix g e)⁻¹

structure IsAdmissibleReindexing (K : Type) [Field K] where
  q : ℕ
  q_pos : 0 < q
  φ : K ≃+* K
  field_equiv_apply_eq_pow : ∀ x, φ x = x ^ q
  poly : ∀ s, (X - C s) ^ q = X ^ q - C (φ s)
namespace IsAdmissibleReindexing
def trivialObject (K : Type) [Field K] : IsAdmissibleReindexing K := ⟨1, one_pos, RingEquiv.refl K, by simp, by simp⟩
def frobeniusAction (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] : IsAdmissibleReindexing K :=
  ⟨p, (Fact.out : p.Prime).pos, frobeniusEquiv K p, fun _ => rfl, fun s => by
    rw [sub_pow_char, ← C_pow]; rfl⟩
variable (Λ : IsAdmissibleReindexing K)
def Q (f : ℕ) : ℝ≥0 := (Λ.q ^ f : ℕ)
def up (f : ℕ) : OnePoint K → OnePoint K := OnePoint.map Λ.φ^[f]
/-- Applies the iterated inverse of the given field automorphism to a projective point. -/
def inverseIterate (f : ℕ) : OnePoint K → OnePoint K := OnePoint.map Λ.φ.symm^[f]
theorem frobenius_Q_pos (f : ℕ) : 0 < Λ.Q f :=
  Nat.cast_pos.2 (pow_pos Λ.q_pos f)
@[simp] theorem trivial_frobenius_Q_eq_one (f : ℕ) : (trivialObject K).Q f = 1 := by
  simp [Q, trivialObject]
end IsAdmissibleReindexing

end PolynomialFiltrations
end Shukta
end
end
end

section
@[expose] public section

open MeasureTheory Set
open scoped NNReal
noncomputable section
namespace Shukta.PolynomialFiltrations.IntegralStepCalculus
open MetricCone ValuedFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L] {z z' : ValuedFiltration L}

/-- A filtration whose level at each real parameter equals its level at the ceiling of that parameter. -/
def IsIntegralStepFiltration (z : ValuedFiltration L) : Prop := ∀ a, z.step a = z.step (⌈a⌉ : ℤ)

private theorem integral_ceiling_step_eq_sum {g : ℝ → ℝ} (hg : ∀ a, g a = g (⌈a⌉ : ℤ))
    (int : ∀ a b, IntervalIntegrable g volume a b) (m : ℤ) (n : ℕ) :
    ∫ a in (m - n : ℝ)..m, g a = ∑ i ∈ Finset.range n, g (m - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ_comm, ← ih, ← intervalIntegral.integral_add_adjacent_intervals (int _ (m - n : ℝ)) (int _ _)]
    congr 1
    rw [intervalIntegral.integral_congr_ae (g := fun _ => g (m - n)) (.of_forall fun a ha => ?_)]
    · simp
    rw [uIoc_of_le (by push_cast; linarith)] at ha
    rw [hg a, (Int.ceil_eq_iff (z := m - n)).2 ⟨?_, ?_⟩] <;> push_cast at * <;> linarith [ha.1, ha.2]

private theorem sum_sum_min_eq_weighted_sum (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, f (min i k) =
    ∑ i ∈ Finset.range n, (2 * (n - i : ℝ) - 1) * f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∀ i ∈ Finset.range n, f (min i n) = f i := fun i hi => by rw [min_eq_left (Finset.mem_range.1 hi).le]
    have h2 : ∀ k ∈ Finset.range n, f (min n k) = f k := fun k hk => by rw [min_eq_right (Finset.mem_range.1 hk).le]
    have e : ∀ i ∈ Finset.range n,
        (2 * (((n + 1 : ℕ) : ℝ) - i) - 1) * f i = (2 * ((n : ℝ) - i) - 1) * f i + 2 * f i :=
      fun i _ => by push_cast; ring
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, min_self]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ih, Finset.sum_congr rfl e, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    push_cast; ring

theorem IsIntegralStepFiltration.filtration_box_step (h : IsIntegralStepFiltration z) (h' : IsIntegralStepFiltration z') (c : ℝ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (⌈c⌉ - a : ℤ) := by
  have lt := Int.ceil_lt_add_one c
  refine le_antisymm ?_ (iSup_le fun a => (step_inf_le_box_step_add z z' _ _).trans ((z ⊞₂ z').anti (by push_cast; linarith [Int.le_ceil c])))
  rw [ValuedFiltration.filtration_box_step]
  refine iInf₂_le_of_le ((⌈c⌉ - 1 + c) / 2) (by simp only [mem_Iio]; linarith) (iSup_le fun a => le_iSup_of_le ⌈a⌉ ?_)
  rw [h a, h' (_ - a)]
  refine inf_le_inf_left _ (z'.anti ?_)
  have h1 := Int.lt_ceil.2 (by push_cast; linarith : ((⌈c⌉ - 1 : ℤ) : ℝ) < (⌈c⌉ - 1 + c) / 2)
  have h2 := Int.ceil_add_le ((⌈c⌉ - 1 + c) / 2 - a) a
  rw [sub_add_cancel] at h2
  exact_mod_cast (by omega : ⌈c⌉ - ⌈a⌉ ≤ ⌈(⌈c⌉ - 1 + c) / 2 - a⌉)

theorem IsIntegralStepFiltration.box (h : IsIntegralStepFiltration z) (h' : IsIntegralStepFiltration z') : IsIntegralStepFiltration (z ⊞₂ z') := fun c => by
  rw [h.filtration_box_step h', h.filtration_box_step h', Int.ceil_intCast]

theorem bounded_support_box_add {R R' : ℝ} (h : HasPrimeSupportInClosedInterval z R) (h' : HasPrimeSupportInClosedInterval z' R') : HasPrimeSupportInClosedInterval (z ⊞₂ z') (R + R') where
  low a ha := by simpa [h.low (-R) le_rfl, h'.low (R + a) (by linarith)] using step_inf_le_box_step_add z z' (-R) (R + a)
  high a ha := by
    obtain ⟨c, hc, hca⟩ := exists_between ha
    rw [ValuedFiltration.filtration_box_step, ← le_bot_iff]
    refine iInf₂_le_of_le c hca (iSup_le fun b => ?_)
    rcases le_or_gt b R with hb | hb
    · simp [h'.high (c - b) (by linarith)]
    · simp [h.high b hb]

theorem IsIntegralStepFiltration.inducedConstruction : IsIntegralStepFiltration (0 : ValuedFiltration L) := fun a => by
  simp only [ValuedFiltration.zero_filtration_step, Int.cast_nonpos, Int.ceil_le, Int.cast_zero]

theorem IsIntegralStepFiltration.smul (h : IsIntegralStepFiltration z) (n : ℕ) : IsIntegralStepFiltration ((n : ℝ≥0) • z) := fun a => by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using IsIntegralStepFiltration.inducedConstruction (L := L) a
  have ht : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [ValuedFiltration.smul_filtration_step ht, ValuedFiltration.smul_filtration_step ht, NNReal.coe_natCast, h (a / n), h ((⌈a⌉ : ℝ) / n)]
  congr 2
  refine le_antisymm (Int.ceil_mono (by gcongr; apply Int.le_ceil)) (Int.ceil_le.2 ((div_le_iff₀ hn').2 ?_))
  exact_mod_cast Int.ceil_le.2 (by push_cast; exact (div_le_iff₀ hn').1 (Int.le_ceil _) : a ≤ ((⌈a / n⌉ * n : ℤ) : ℝ))

theorem IsIntegralStepFiltration.translateLevels (h : IsIntegralStepFiltration z) (q : ℤ) : IsIntegralStepFiltration (z.translateLevels q) := fun a => by
  simp only [step_translate_levels]
  rw [h (a - q), h (⌈a⌉ - q), Int.ceil_sub_intCast, Int.ceil_sub_intCast, Int.ceil_intCast]

/-- The pairing with a bounded integral filtration is the sum of the pairings with its step filtrations minus the lower-tail contribution. -/
theorem IsIntegralStepFiltration.cone_pairing_eq_sum_step_pairings (h : IsIntegralStepFiltration z) {R : ℕ} (hR : HasPrimeSupportInClosedInterval z R) (y : ValuedFiltration L) :
    conePairing z y = -R * y.slopeMoment + ∑ i ∈ Finset.range (2 * R), conePairing (unitStep (z.step (R - i))) y := by
  have := integral_ceiling_step_eq_sum (g := fun a => conePairing (unitStep (z.step a)) y) (fun a => by simp only [h a])
    (intervalIntegrable_pairing_unit_steps z y) R (2 * R)
  push_cast [show (R : ℝ) - 2 * R = -R by ring] at this
  rw [pairing_eq_interval_integral_of_bounded (Nat.cast_nonneg R) (hR.low _ le_rfl) hR.high y, this]

/-- The pairing of a subspace filtration with a bounded integral filtration is a finite sum of intersection ranks with an endpoint correction. -/
theorem IsIntegralStepFiltration.pairing_step_eq_sum_inf_rank (h : IsIntegralStepFiltration z) {R : ℕ} (hR : HasPrimeSupportInClosedInterval z R) (S : L) :
    conePairing (unitStep S) z + R * val S = ∑ i ∈ Finset.range (2 * R), val (S ⊓ z.step (R - i)) := by
  rw [cone_pairing_comm, h.cone_pairing_eq_sum_step_pairings hR, slope_moment_unit_step]
  simp only [pairing_unit_step_unit_step, inf_comm]; ring

end Shukta.PolynomialFiltrations.IntegralStepCalculus
end
end
end
section
@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
theorem IsValuedFiltration.of_truncation_eq_self {L : Type*} [NormalizedCompleteValuedLattice L] {f : ℝ → L} (anti : Antitone f)
    (left : ∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, f s = f a) (low : ∃ a, f a = ⊤) (high : ∃ a, f a = ⊥) :
    IsValuedFiltration f := by
  obtain ⟨p, hp⟩ := low
  obtain ⟨q, hq⟩ := high
  have hlo : ∀ a ≤ -(|p| + |q|), f a = ⊤ := fun a ha =>
    top_le_iff.1 (hp ▸ anti (by linarith [neg_abs_le p, abs_nonneg q]))
  have hhi : ∀ a > |p| + |q|, f a = ⊥ := fun a ha =>
    le_bot_iff.1 (hq ▸ anti (by linarith [le_abs_self q, abs_nonneg p]))
  obtain ⟨h1, h2⟩ := ValuedFiltration.integrable_weighted_tails_of_bounded anti hlo hhi
  refine ⟨anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti hb.le) ?_,
    top_le_iff.1 (le_iSup_of_le _ (hlo _ le_rfl).ge),
    le_bot_iff.1 (iInf_le_of_le _ (hhi _ (lt_add_one _)).le), h1, h2⟩
  obtain ⟨e, he, hs⟩ := left a
  exact iInf₂_le_of_le (a - e / 2) (by simpa) (hs _ ⟨by linarith, by linarith⟩).le

namespace PolynomialFiltrations
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}
open IntegralStepCalculus

section
variable {J : Type} [Fintype J]
theorem mem_coordinate_product_iff (A : J → M.Sub Unit) (x : J → M.W) : x ∈ (coordinateProduct A).1 ↔ ∀ j, (fun _ => x j) ∈ (A j).1 := by
  unfold coordinateProduct
  rw [RankedSubspaceSystem.mem_subspace_iInf_of_finite]
  refine forall_congr' fun j => Iff.of_eq ?_
  change (generated_subspace_action M.W _ x ∈ (A j).1) = _
  congr 1
  funext u
  exact (generated_subspace_action_apply _ x u).trans (by classical simp)
theorem rank_coordinate_product_eq_sum (A : J → M.Sub Unit) : RankedSubspaceSystem.subspaceRank (coordinateProduct A) = ∑ j, RankedSubspaceSystem.subspaceRank (A j) := by
  have e : coordinateProduct A = (SubspaceSystem.Sub.indexedSubspaceProduct A).pullbackTensorValuation (reindexMatrix K (Equiv.punitProd J)) := SubspaceSystem.Sub.ext fun x => by
    rw [mem_coordinate_product_iff, SubspaceSystem.Sub.mem_pullback_reindex_matrix, SubspaceSystem.Sub.mem_indexed_subspace_product]
    rfl
  rw [e, RankedSubspaceSystem.rank_reindex_subspace, RankedSubspaceSystem.subspace_rank_product_eq_sum]
theorem coordinate_product_inf (A B : J → M.Sub Unit) : coordinateProduct A ⊓ coordinateProduct B = coordinateProduct fun j => A j ⊓ B j :=
  SubspaceSystem.Sub.ext fun x => by simp only [SubspaceSystem.Sub.coe_subspace_inf, Submodule.mem_inf, mem_coordinate_product_iff, forall_and]
theorem coordinate_product_mono {A B : J → M.Sub Unit} (h : ∀ j, A j ≤ B j) : coordinateProduct A ≤ coordinateProduct B :=
  SubspaceSystem.Sub.subspace_le_iff_coe_le.2 fun x hx => (mem_coordinate_product_iff B x).2 fun j => h j ((mem_coordinate_product_iff A x).1 hx j)
theorem coordinate_product_top : coordinateProduct (fun _ : J => (⊤ : M.Sub Unit)) = ⊤ :=
  SubspaceSystem.Sub.ext fun x => by simp [mem_coordinate_product_iff]
theorem coordinate_product_bot : coordinateProduct (fun _ : J => (⊥ : M.Sub Unit)) = ⊥ :=
  SubspaceSystem.Sub.ext fun x => by simp [mem_coordinate_product_iff, funext_iff]
theorem coordinate_product_is_filtration (x : J → M.F) : IsValuedFiltration fun a => coordinateProduct fun j => (x j).step a :=
  ValuedFiltration.is_filtration_of_finite_product_map (f := coordinateProduct) (fun _ _ h => coordinate_product_mono h) coordinate_product_top coordinate_product_bot
    (fun U V _ => by simp [RankedSubspaceSystem.lattice_val_eq_subspace_rank, rank_coordinate_product_eq_sum]) x
/-- The filtration obtained by taking the coordinate product at each level. -/
def coordinateFiltrationProduct (x : J → M.F) : ValuedFiltration (M.Sub J) := (coordinate_product_is_filtration x).actOnFiltration2
private theorem coordinate_filtration_product_step (x : J → M.F) (a : ℝ) :
    (coordinateFiltrationProduct x).step a = coordinateProduct fun j => (x j).step a := rfl
theorem cone_pairing_coordinate_product (x y : J → M.F) : conePairing (coordinateFiltrationProduct x) (coordinateFiltrationProduct y) = ∑ j, conePairing (x j) (y j) := by
  have e : ValuedFiltration.jointSlopeMeasure (coordinateFiltrationProduct x) (coordinateFiltrationProduct y) = ∑ j, ValuedFiltration.jointSlopeMeasure (x j) (y j) := by
    refine ValuedFiltration.joint_slope_measure_eq_of_rectangle _ _ fun a b => ?_
    rw [measureReal_def, Measure.coe_finsetSum, Finset.sum_apply,
      ENNReal.toReal_sum fun j _ => measure_ne_top _ _, coordinate_filtration_product_step, coordinate_filtration_product_step, coordinate_product_inf]
    exact (Finset.sum_congr rfl fun j _ => ValuedFiltration.joint_slope_real_Ici_prod_Ici _ _ a b).trans (rank_coordinate_product_eq_sum _).symm
  simp only [ValuedFiltration.cone_pairing_eq_joint_moment]
  rw [e, integral_finsetSum_measure (f := fun p : ℝ × ℝ => p.1 * p.2)
    fun j _ => (ValuedFiltration.memLp_fst_joint_slope_measure _ _).integrable_mul (ValuedFiltration.memLp_snd_joint_slope_measure _ _)]
private theorem dist_sq_coordinate_product (x y : J → M.F) :
    dist (coordinateFiltrationProduct x) (coordinateFiltrationProduct y) ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  simp only [dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, cone_pairing_coordinate_product]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
theorem coordinate_filtration_product_box (x y : J → M.F) : coordinateFiltrationProduct x ⊞₂ coordinateFiltrationProduct y = coordinateFiltrationProduct fun j => x j ⊞₂ y j := by
  have dampTransferAlongProduct : ∀ {c : ℝ} (u v : J → M.F), 0 ≤ c → (∀ j, dist (u j) (v j) = c * dist (x j) (y j)) →
      dist (coordinateFiltrationProduct u) (coordinateFiltrationProduct v) = c * dist (coordinateFiltrationProduct x) (coordinateFiltrationProduct y) := fun u v hc h => by
    rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg hc dist_nonneg), mul_pow, dist_sq_coordinate_product, dist_sq_coordinate_product,
      Finset.mul_sum]
    simp only [h, mul_pow]
  have sumThresholdSup : (1 / 2 : ℝ≥0) • (coordinateFiltrationProduct fun j => x j ⊞₂ y j) = coordinateFiltrationProduct fun j => mid (x j) (y j) := by
    refine ValuedFiltration.ext (funext fun a => ?_)
    simp only [ValuedFiltration.smul_filtration_step (by norm_num : (1 / 2 : ℝ≥0) ≠ 0), coordinate_filtration_product_step, mid_eq_half_smul_box]
  have e : (1 / 2 : ℝ≥0) • (coordinateFiltrationProduct fun j => x j ⊞₂ y j) = mid (coordinateFiltrationProduct x) (coordinateFiltrationProduct y) := by
    refine eq_geodesic_interpolate_of_dist_le (t := 1 / 2) (by norm_num) ?_ ?_ <;> rw [sumThresholdSup]
    · exact (dampTransferAlongProduct _ _ (by norm_num) fun j => dist_left_geodesic_interpolate _ _ (by norm_num)).le
    · exact (dampTransferAlongProduct _ _ (by norm_num) fun j => dist_geodesic_interpolate_right _ _ (by norm_num)).le
  change (2 : ℝ≥0) • mid (coordinateFiltrationProduct x) (coordinateFiltrationProduct y) = _
  rw [← e, ← mul_smul]
  norm_num
end

private theorem IsBoundedIntegralFiltration.has_bounded_support_of_integral {z : M.F} {R : ℕ} (h : IsBoundedIntegralFiltration z R) : z.HasPrimeSupportInClosedInterval R where
  low a ha := top_le_iff.1 (h.2.1 ▸ z.anti ha)
  high a ha := by
    rw [h.1, ← le_bot_iff, ← h.2.2]
    exact z.anti (by exact_mod_cast Int.add_one_le_of_lt (Int.lt_ceil.2 (by exact_mod_cast ha) : (R : ℤ) < ⌈a⌉))
private theorem bounded_integral_of_support_le {z : M.F} {R : ℕ} (h : IsIntegralStepFiltration z) {r : ℝ}
    (hr : z.HasPrimeSupportInClosedInterval r) (le : r ≤ R) : IsBoundedIntegralFiltration z R :=
  ⟨h, (hr.mono le).low _ le_rfl, (hr.mono le).high _ (by linarith)⟩
private theorem truncate_to_integral_step_eq (R : ℕ) (z : M.F) (a : ℝ) :
    (truncateToIntegralFiltration R z).step a = (z.truncateRange R).step (⌈a⌉ : ℤ) := by
  simp [truncateToIntegralFiltration]
theorem truncate_to_integral_is_bounded (R : ℕ) (z : M.F) : IsBoundedIntegralFiltration (truncateToIntegralFiltration R z) R := by
  refine ⟨fun a => by simp [truncate_to_integral_step_eq], ?_, ?_⟩
  · simp [truncate_to_integral_step_eq, ValuedFiltration.step_truncate_range, Int.ceil_neg]
  · rw [truncate_to_integral_step_eq]
    exact (ValuedFiltration.bounded_support_truncate_range z R).high _ (by simp)
theorem IsBoundedIntegralFiltration.truncateToIntegralFiltration {z : M.F} {R : ℕ} (h : IsBoundedIntegralFiltration z R) : truncateToIntegralFiltration R z = z := by
  refine ValuedFiltration.ext (funext fun a => ?_)
  rw [truncate_to_integral_step_eq, ValuedFiltration.HasPrimeSupportInClosedInterval.truncate_range_eq_self_of_bounded (by simpa using h.has_bounded_support_of_integral)]
  exact (h.1 a).symm
theorem IsBoundedIntegralFiltration.mono {z : M.F} {R R' : ℕ} (h : IsBoundedIntegralFiltration z R) (hR : R ≤ R') : IsBoundedIntegralFiltration z R' :=
  bounded_integral_of_support_le h.1 h.has_bounded_support_of_integral (by exact_mod_cast hR)
theorem IsBoundedIntegralFiltration.inducedConstruction : IsBoundedIntegralFiltration (0 : M.F) 0 :=
  ⟨IsIntegralStepFiltration.inducedConstruction, by simp [ValuedFiltration.zero_filtration_step], by simp [ValuedFiltration.zero_filtration_step]⟩
theorem IsBoundedIntegralFiltration.box {z z' : M.F} {R R' : ℕ} (h : IsBoundedIntegralFiltration z R) (h' : IsBoundedIntegralFiltration z' R') : IsBoundedIntegralFiltration (z ⊞₂ z') (R + R') :=
  bounded_integral_of_support_le (IsIntegralStepFiltration.box h.1 h'.1) (bounded_support_box_add h.has_bounded_support_of_integral h'.has_bounded_support_of_integral)
    (by simp)
theorem IsBoundedIntegralFiltration.filtration_box_step {z z' : M.F} {R R' : ℕ} (h : IsBoundedIntegralFiltration z R) (h' : IsBoundedIntegralFiltration z' R') (c : ℤ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (c - a : ℤ) := by
  rw [IsIntegralStepFiltration.filtration_box_step h.1 h'.1, Int.ceil_intCast]
theorem IsBoundedIntegralFiltration.smul {z : M.F} {R : ℕ} (h : IsBoundedIntegralFiltration z R) (n : ℕ) : IsBoundedIntegralFiltration ((n : ℝ≥0) • z) (n * R) :=
  bounded_integral_of_support_le (IsIntegralStepFiltration.smul h.1 n) (h.has_bounded_support_of_integral.smul n) (by simp)
theorem IsBoundedIntegralFiltration.translateLevels {z : M.F} {R : ℕ} (h : IsBoundedIntegralFiltration z R) (q : ℤ) : IsBoundedIntegralFiltration (z.translateLevels q) (R + q.natAbs) := by
  have := abs_le.1 (le_refl |(q : ℝ)|)
  obtain ⟨l, u⟩ := h.has_bounded_support_of_integral
  exact bounded_integral_of_support_le (IsIntegralStepFiltration.translateLevels h.1 q) (r := R + |(q : ℝ)|)
    ⟨fun a ha => l _ (by linarith), fun a ha => u _ (by linarith)⟩ (by simp)
theorem IsBoundedIntegralFiltration.pairing_step_eq_sum_inf_rank {z : M.F} {R : ℕ} (h : IsBoundedIntegralFiltration z R) (S : M.Sub Unit) :
    conePairing (ValuedFiltration.unitStep S) z + R * RankedSubspaceSystem.subspaceRank S = ∑ i ∈ Finset.range (2 * R), RankedSubspaceSystem.subspaceRank (M := M) (S ⊓ z.step (R - i)) :=
  IsIntegralStepFiltration.pairing_step_eq_sum_inf_rank h.1 h.has_bounded_support_of_integral S
theorem IsBoundedIntegralFiltration.degree_realization_endpoint_identity {z : M.F} {R : ℕ} (h : IsBoundedIntegralFiltration z R) :
    z.slopeMoment + R * M.totalValuation = ∑ i ∈ Finset.range (2 * R), RankedSubspaceSystem.subspaceRank (z.step (R - i)) := by
  simpa [ValuedFiltration.unit_step_top_eq_const_one, ValuedFiltration.pairing_const_eq_mul_moment, RankedSubspaceSystem.totalValuation] using h.pairing_step_eq_sum_inf_rank ⊤
theorem IsBoundedIntegralFiltration.radial_norm_sq_eq_weighted_rank_sum {z : M.F} {R : ℕ} (h : IsBoundedIntegralFiltration z R) :
    radialNorm z ^ 2 = R ^ 2 * M.totalValuation + ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * RankedSubspaceSystem.subspaceRank (z.step (R - i)) := by
  have hm : Monotone fun i : ℕ => z.step (R - i) := fun i k hik => z.anti (by gcongr)
  have e : ∀ i : ℕ, conePairing (ValuedFiltration.unitStep (z.step (R - i))) z =
      ∑ k ∈ Finset.range (2 * R), RankedSubspaceSystem.subspaceRank (z.step (R - min i k)) - R * RankedSubspaceSystem.subspaceRank (z.step (R - i)) := fun i => by
    rw [eq_sub_iff_add_eq, h.pairing_step_eq_sum_inf_rank]
    exact Finset.sum_congr rfl fun k _ => congrArg RankedSubspaceSystem.subspaceRank (hm.map_inf i k).symm
  have key : ∑ i ∈ Finset.range (2 * R), (2 * (((2 * R : ℕ) : ℝ) - i) - 1) * RankedSubspaceSystem.subspaceRank (z.step (R - i)) =
      ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * RankedSubspaceSystem.subspaceRank (z.step (R - i)) +
        2 * R * ∑ i ∈ Finset.range (2 * R), RankedSubspaceSystem.subspaceRank (z.step (R - i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [← cone_pairing_self, IsIntegralStepFiltration.cone_pairing_eq_sum_step_pairings h.1 h.has_bounded_support_of_integral, Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib,
    sum_sum_min_eq_weighted_sum (fun i => RankedSubspaceSystem.subspaceRank (z.step (R - i))), ← Finset.mul_sum]
  linear_combination key - (R : ℝ) * h.degree_realization_endpoint_identity

end PolynomialFiltrations
end Shukta
end
end
end

section
@[expose] public section

open Polynomial Matrix Module
noncomputable section
namespace Shukta.PolynomialFiltrations.HomogeneousPolynomialMatrices
variable {A : Type} [CommRing A]

/-- Records the initial coefficients of a polynomial in a vector of the prescribed length. -/
def coefficientVector (e : ℕ) (f : A[X]) : Fin e → A := fun i => f.coeff i

theorem sum_monomials_eq_of_degree_lt {f : A[X]} {e : ℕ} (hf : f.degree < e) :
    ∑ i : Fin e, C (f.coeff i) * X ^ (i : ℕ) = f :=
  (sum_fin (fun i a => C a * X ^ i) (by simp) hf).trans f.sum_C_mul_X_pow_eq

theorem degree_mul_lt_add_of_nat_degree_le {q f : A[X]} {m e : ℕ} (hq : q.natDegree ≤ m) (hf : f.degree < e) :
    (q * f).degree < (e + m : ℕ) := by
  by_cases h0 : f = 0
  · simp [h0]
  exact degree_le_natDegree.trans_lt (by exact_mod_cast natDegree_mul_le.trans_lt (by have := (natDegree_lt_iff_degree_lt h0).2 hf; omega))

theorem degree_X_pow_fin_lt {e : ℕ} (i : Fin e) : (X ^ (i : ℕ) : A[X]).degree < e :=
  (degree_X_pow_le _).trans_lt (by exact_mod_cast i.isLt)

theorem polynomial_mul_matrix_mul_vec_coeff (q : A[X]) {f : A[X]} {e : ℕ} (hf : f.degree < e) (e' : ℕ) :
    polynomialMulMatrix q e e' *ᵥ coefficientVector e f = coefficientVector e' (q * f) := by
  funext r
  conv_rhs => rw [← sum_monomials_eq_of_degree_lt hf]
  simp only [mulVec, dotProduct, polynomialMulMatrix, coefficientVector, Finset.mul_sum, finsetSum_coeff]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm, coeff_C_mul, mul_comm]

theorem row_linear_polynomial_nat_degree_le (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) : (rowLinearPolynomial g i).natDegree ≤ 1 :=
  natDegree_linear_le

theorem row_linear_polynomial_pow_degree_le (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) : (rowLinearPolynomial g i ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n (row_linear_polynomial_nat_degree_le g i)

theorem degree_row_polynomial_basis_lt (g : Matrix (Fin 2) (Fin 2) A) {e : ℕ} (j : Fin e) :
    (rowLinearPolynomial g 0 ^ (j : ℕ) * rowLinearPolynomial g 1 ^ (e - 1 - j)).degree < e :=
  degree_le_natDegree.trans_lt (by exact_mod_cast natDegree_mul_le.trans_lt (by have := row_linear_polynomial_pow_degree_le g 0 j; have := row_linear_polynomial_pow_degree_le g 1 (e - 1 - j); omega))

theorem exists_polynomial_of_coeff_vector {e : ℕ} (x : Fin e → A) : ∃ f : A[X], f.degree < e ∧ x = coefficientVector e f :=
  ⟨_, degree_sum_fin_lt x, funext fun i => by simp [coefficientVector, Fin.val_inj]⟩

theorem polynomial_eq_of_coeff_vector_eq {e : ℕ} {f f' : A[X]} (hf : f.degree < e) (hf' : f'.degree < e)
    (h : coefficientVector e f = coefficientVector e f') : f = f' := by
  rw [← sum_monomials_eq_of_degree_lt hf, ← sum_monomials_eq_of_degree_lt hf']
  simp_all [coefficientVector, funext_iff]

def val (p : A × A) (d : ℕ) (f : A[X]) : A := MvPolynomial.eval ![p.1, p.2] (f.homogenize d)

theorem homogeneous_eval_eq_coeff_sum (p : A × A) (d : ℕ) (f : A[X]) :
    val p d f = ∑ i : Fin (d + 1), p.1 ^ (i : ℕ) * p.2 ^ (d - i) * f.coeff i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => p.1 ^ i * p.2 ^ (d - i) * f.coeff i) (d + 1),
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.1 ^ i * p.2 ^ j * f.coeff i)]
  simp only [val, homogenize, map_sum, MvPolynomial.eval_monomial]
  refine Finset.sum_congr rfl fun kl _ => ?_
  simp [Finsupp.prod_pow, Fin.prod_univ_two]
  ring

/-- At compatible homogenization degrees, evaluation of a product is the product of the corresponding evaluations. -/
theorem homogeneous_eval_mul (p : A × A) {f f' : A[X]} {d d' : ℕ} (h : f.natDegree ≤ d) (h' : f'.natDegree ≤ d') :
    val p (d + d') (f * f') = val p d f * val p d' f' := by
  simp only [val, homogenize_mul _ _ h h', map_mul]

theorem homogeneous_eval_row_linear_pow (p : A × A) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) :
    val p n (rowLinearPolynomial g i ^ n) = (g i 0 * p.1 + g i 1 * p.2) ^ n := by
  induction n with
  | zero => simp [homogeneous_eval_eq_coeff_sum]
  | succ n ih =>
    rw [pow_succ, homogeneous_eval_mul p (row_linear_polynomial_pow_degree_le g i n) (row_linear_polynomial_nat_degree_le g i), ih, pow_succ]
    congr 1
    simp [homogeneous_eval_eq_coeff_sum, rowLinearPolynomial, Fin.sum_univ_two, coeff_X, coeff_C]
    ring

theorem homogeneous_substitution_matrix_map {B : Type} [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    (homogeneousSubstitutionMatrix g e).map φ = homogeneousSubstitutionMatrix (g.map φ) e := by
  ext i j
  simp [homogeneousSubstitutionMatrix, rowLinearPolynomial, ← coeff_map]

/-- Evaluating after homogeneous substitution is evaluation at the transformed coordinate pair. -/
theorem evaluation_matrix_mul_substitution (γ : Matrix (Fin 2) (Fin 2) A) (p : A × A) (e : ℕ) : homogeneousEvaluationMatrix p e * homogeneousSubstitutionMatrix γ e =
    homogeneousEvaluationMatrix (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) e := by
  ext u j
  obtain _ | k := e
  · exact j.elim0
  have h := homogeneous_eval_mul p (row_linear_polynomial_pow_degree_le γ 0 j) (row_linear_polynomial_pow_degree_le γ 1 (k - j))
  rw [show (j : ℕ) + (k - j) = k by omega, homogeneous_eval_row_linear_pow, homogeneous_eval_row_linear_pow, homogeneous_eval_eq_coeff_sum] at h
  simp only [Matrix.mul_apply, homogeneousEvaluationMatrix, homogeneousSubstitutionMatrix, add_tsub_cancel_right]
  exact h

/-- The substitution matrix sends a coefficient vector to the coefficients of the corresponding combination of products of the two row polynomials. -/
theorem homogeneous_substitution_mul_vec (g : Matrix (Fin 2) (Fin 2) A) {e : ℕ} (y : Fin e → A) :
    homogeneousSubstitutionMatrix g e *ᵥ y = coefficientVector e (∑ j, C (y j) * (rowLinearPolynomial g 0 ^ (j : ℕ) * rowLinearPolynomial g 1 ^ (e - 1 - j))) := by
  funext i
  simp [mulVec, dotProduct, homogeneousSubstitutionMatrix, coefficientVector, finsetSum_coeff, mul_comm]

theorem row_linear_polynomial_mul (g γ : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    rowLinearPolynomial (g * γ) i = C (g i 0) * rowLinearPolynomial γ 0 + C (g i 1) * rowLinearPolynomial γ 1 := by
  simp [rowLinearPolynomial, Matrix.mul_apply]
  ring

/-- Substitution by a product of two matrices composes their homogeneous coefficient matrices in reverse order. -/
theorem homogeneous_substitution_matrix_mul (g γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) : homogeneousSubstitutionMatrix (g * γ) e = homogeneousSubstitutionMatrix γ e * homogeneousSubstitutionMatrix g e := by
  ext i j
  have h := congrFun (congrFun (evaluation_matrix_mul_substitution (g.map C) (rowLinearPolynomial γ 0, rowLinearPolynomial γ 1) e) ()) j
  rw [← homogeneous_substitution_matrix_map] at h
  simp only [Matrix.mul_apply, homogeneousEvaluationMatrix, Matrix.map_apply] at h
  simp only [homogeneousSubstitutionMatrix, row_linear_polynomial_mul, ← h, finsetSum_coeff, Matrix.mul_apply, coeff_mul_C]

theorem homogeneous_substitution_matrix_one (e : ℕ) : homogeneousSubstitutionMatrix (1 : Matrix (Fin 2) (Fin 2) A) e = 1 := by
  ext i j
  simp [homogeneousSubstitutionMatrix, rowLinearPolynomial, Matrix.one_apply, coeff_X_pow, Fin.ext_iff]

theorem homogeneous_substitution_det_ne_zero {K : Type} [Field K] {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) :
    (homogeneousSubstitutionMatrix g e).det ≠ 0 :=
  det_ne_zero_of_right_inverse (B := homogeneousSubstitutionMatrix g⁻¹ e) (by rw [← homogeneous_substitution_matrix_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg), homogeneous_substitution_matrix_one])

variable {K : Type} [Field K]

/-- If the image of the first matrix contains the kernel of the second, the given dimension inequality forces the second matrix to be surjective. -/
theorem mul_vec_surjective_of_exact_dim {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) (hc : Fintype.card ι + Fintype.card μ ≤ Fintype.card κ) :
    Function.Surjective t.mulVec := by
  have := LinearMap.finrank_range_add_finrank_ker t.mulVecLin
  have := Submodule.finrank_mono (show LinearMap.ker t.mulVecLin ≤ LinearMap.range s.mulVecLin from h)
  have := LinearMap.finrank_range_le s.mulVecLin
  have := Submodule.finrank_le (LinearMap.range t.mulVecLin)
  simp only [finrank_fintype_fun_eq_card] at *
  exact (LinearMap.range_eq_top (f := t.mulVecLin)).1 (Submodule.eq_top_of_finrank_eq (by rw [finrank_fintype_fun_eq_card]; omega))

/-- For a complex with injective first matrix and surjective second matrix, the dimension inequality forces every kernel vector to have a preimage. -/
theorem exists_mul_vec_of_exact_dim {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h₀ : t * s = 0) (hs : ∀ y, s *ᵥ y = 0 → y = 0) (ht : Function.Surjective t.mulVec)
    (hc : Fintype.card κ ≤ Fintype.card ι + Fintype.card μ) (x : κ → K) (hx : t *ᵥ x = 0) : ∃ y, s *ᵥ y = x := by
  have hle : LinearMap.range s.mulVecLin ≤ LinearMap.ker t.mulVecLin := by
    rintro _ ⟨y, rfl⟩
    simp [mulVec_mulVec, h₀]
  have h1 := LinearMap.finrank_range_add_finrank_ker t.mulVecLin
  have h2 := LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero s.mulVecLin).2 hs)
  rw [LinearMap.range_eq_top.2 ht, finrank_top] at h1
  simp only [finrank_fintype_fun_eq_card] at h1 h2
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega) ▸ hx : x ∈ LinearMap.range s.mulVecLin)

section One
variable {g : Matrix (Fin 2) (Fin 2) K}

theorem jet_extract_mul_vec_substitution (hg : g.det ≠ 0) (q : ℕ) {e : ℕ} (y : Fin e → K) :
    jetExtractionMatrix g q e *ᵥ (homogeneousSubstitutionMatrix g e *ᵥ y) = trunc K q e *ᵥ y := by
  rw [jetExtractionMatrix, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (homogeneous_substitution_det_ne_zero hg e)),
    Matrix.mul_one]

theorem trunc_mul_vec_eq_zero_iff {q e : ℕ} {y : Fin e → K} : trunc K q e *ᵥ y = 0 ↔ ∀ j : Fin e, j < q → y j = 0 := by
  refine ⟨fun h j hj => by simpa [trunc, mulVec, dotProduct, Fin.val_inj] using congrFun h ⟨j, hj⟩, fun h => ?_⟩
  funext i
  show ∑ j, trunc K q e i j * y j = 0
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [trunc]
  split_ifs with hij
  · rw [h j (by omega), mul_zero]
  · rw [zero_mul]

theorem exists_substitution_coeff_preimage (hg : g.det ≠ 0) {e : ℕ} (x : Fin e → K) : ∃ y, x = homogeneousSubstitutionMatrix g e *ᵥ y :=
  ⟨(homogeneousSubstitutionMatrix g e)⁻¹ *ᵥ x, by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (homogeneous_substitution_det_ne_zero hg e)), one_mulVec]⟩

theorem degree_row_basis_sum_lt (g : Matrix (Fin 2) (Fin 2) K) {e : ℕ} (y : Fin e → K) :
    (∑ j, C (y j) * (rowLinearPolynomial g 0 ^ (j : ℕ) * rowLinearPolynomial g 1 ^ (e - 1 - j))).degree < e :=
  mem_degreeLT.1 (Submodule.sum_mem _ fun j _ => by rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (mem_degreeLT.2 (degree_row_polynomial_basis_lt g j)))

/-- Vanishing initial coefficients allow the corresponding power of the first row polynomial to be factored out of the basis expansion. -/
private theorem row_basis_sum_factor_of_initial_zero {m q : ℕ} (y : Fin (m + q) → K) (hy : ∀ j : Fin (m + q), j < q → y j = 0) :
    ∑ i, C (y i) * (rowLinearPolynomial g 0 ^ (i : ℕ) * rowLinearPolynomial g 1 ^ (m + q - 1 - i)) =
      rowLinearPolynomial g 0 ^ q * ∑ j : Fin m, C (y (j.addNat q)) * (rowLinearPolynomial g 0 ^ (j : ℕ) * rowLinearPolynomial g 1 ^ (m - 1 - j)) := by
  rw [Finset.mul_sum]
  refine (Fintype.sum_of_injective (Fin.addNat · q) (fun a b => (Fin.addNat_inj q).1) _ _
    (fun i hi => ?_) fun j => ?_).symm
  · simp [hy i (by by_contra h; exact hi ⟨⟨i - q, by omega⟩, Fin.ext (by simp; omega)⟩)]
  · simp only [Fin.val_addNat, show m + q - 1 - ((j : ℕ) + q) = m - 1 - j by omega, pow_add]
    ring

/-- Vanishing of the first jet coefficients forces divisibility by the required power of the first row polynomial with a bounded-degree quotient. -/
theorem exists_row_pow_factor_of_jet_zero (hg : g.det ≠ 0) {q m : ℕ} {f : K[X]} (hf : f.degree < (m + q : ℕ))
    (h : jetExtractionMatrix g q (m + q) *ᵥ coefficientVector (m + q) f = 0) : ∃ u : K[X], u.degree < m ∧ f = rowLinearPolynomial g 0 ^ q * u := by
  obtain ⟨y, hy⟩ := exists_substitution_coeff_preimage hg (coefficientVector (m + q) f)
  have hz := (trunc_mul_vec_eq_zero_iff (q := q)).1 (by rw [← jet_extract_mul_vec_substitution hg, ← hy, h])
  exact ⟨_, degree_row_basis_sum_lt g _, (polynomial_eq_of_coeff_vector_eq hf (degree_row_basis_sum_lt g y) (by rw [hy, homogeneous_substitution_mul_vec])).trans (row_basis_sum_factor_of_initial_zero y hz)⟩

theorem jet_extract_row_pow_mul_eq_zero (hg : g.det ≠ 0) (q : ℕ) {m : ℕ} {u : K[X]} (hu : u.degree < m) :
    jetExtractionMatrix g q (m + q) *ᵥ coefficientVector (m + q) (rowLinearPolynomial g 0 ^ q * u) = 0 := by
  obtain ⟨z, hz⟩ := exists_substitution_coeff_preimage hg (coefficientVector m u)
  let y : Fin (m + q) → K := fun i => if h : q ≤ (i : ℕ) then z ⟨i - q, by omega⟩ else 0
  have hy : ∀ j : Fin (m + q), j < q → y j = 0 := fun j hj => by simp [y, show ¬ q ≤ (j : ℕ) by omega]
  have key : rowLinearPolynomial g 0 ^ q * u = ∑ i, C (y i) * (rowLinearPolynomial g 0 ^ (i : ℕ) * rowLinearPolynomial g 1 ^ (m + q - 1 - i)) := by
    rw [row_basis_sum_factor_of_initial_zero y hy, polynomial_eq_of_coeff_vector_eq hu (degree_row_basis_sum_lt g z) (by rw [hz, homogeneous_substitution_mul_vec])]
    simp [y]
  rw [key, ← homogeneous_substitution_mul_vec, jet_extract_mul_vec_substitution hg, trunc_mul_vec_eq_zero_iff]
  exact hy

theorem first_row_polynomial_ne_zero (hg : g.det ≠ 0) : rowLinearPolynomial g 0 ≠ 0 := fun h => hg <| by
  have h1 := congrArg (coeff · 1) h
  have h0 := congrArg (coeff · 0) h
  simp [rowLinearPolynomial] at h0 h1
  simp [det_fin_two, h0, h1]

theorem is_coprime_row_linear_of_det_ne {g' : Matrix (Fin 2) (Fin 2) K} (h : g 0 0 * g' 0 1 ≠ g 0 1 * g' 0 0) :
    IsCoprime (rowLinearPolynomial g 0) (rowLinearPolynomial g' 0) := by
  have e := congrArg C (inv_mul_cancel₀ (sub_ne_zero.2 h))
  refine ⟨C (g 0 0 * g' 0 1 - g 0 1 * g' 0 0)⁻¹ * -C (g' 0 0), C (g 0 0 * g' 0 1 - g 0 1 * g' 0 0)⁻¹ * C (g 0 0), ?_⟩
  simp only [rowLinearPolynomial, map_mul, map_sub, map_one] at e ⊢
  linear_combination e
end One

section SimultaneousJetKernels
variable {k : ℕ} {g : Fin k → Matrix (Fin 2) (Fin 2) K} (hg : ∀ v, (g v).det ≠ 0) (q : Fin k → ℕ)

include hg in
/-- The product of the designated row powers kills each corresponding jet after multiplication by a polynomial of the degree allowed by the coefficient space. -/
theorem jet_extract_row_pow_prod_eq_zero {e : ℕ} {u : K[X]} (hu : u.degree < e) (v : Fin k) :
    jetExtractionMatrix (g v) (q v) (e + ∑ w, q w) *ᵥ coefficientVector _ ((∏ w, rowLinearPolynomial (g w) 0 ^ q w) * u) = 0 := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v), ← add_assoc, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), mul_assoc]
  exact jet_extract_row_pow_mul_eq_zero (hg v) (q v) (degree_mul_lt_add_of_nat_degree_le ((natDegree_prod_le _ _).trans (Finset.sum_le_sum fun _ _ => row_linear_polynomial_pow_degree_le _ _ _)) hu)

include hg in
/-- For pairwise independent chart rows, vanishing of all prescribed jets forces divisibility by the product of the corresponding row powers. -/
theorem exists_factor_of_all_jets_zero (pairwise_distinct_directions : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) {e : ℕ} {f : K[X]}
    (hf : f.degree < (e + ∑ w, q w : ℕ)) (h : ∀ v, jetExtractionMatrix (g v) (q v) (e + ∑ w, q w) *ᵥ coefficientVector _ f = 0) :
    ∃ u : K[X], u.degree < e ∧ f = (∏ w, rowLinearPolynomial (g w) 0 ^ q w) * u := by
  classical
  by_cases f0 : f = 0
  · exact ⟨0, by simp, by simp [f0]⟩
  have hL (v : Fin k) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v), ← add_assoc] at hf h
    exact exists_row_pow_factor_of_jet_zero (hg v) hf (h v)
  obtain ⟨u, rfl⟩ : (∏ w, rowLinearPolynomial (g w) 0 ^ q w) ∣ f :=
    Fintype.prod_dvd_of_coprime (fun v w hvw => (is_coprime_row_linear_of_det_ne (pairwise_distinct_directions hvw)).pow)
      fun v => let ⟨u, _, hu⟩ := hL v; ⟨u, hu⟩
  have hu0 := right_ne_zero_of_mul f0
  refine ⟨u, (natDegree_lt_iff_degree_lt hu0).1 ?_, rfl⟩
  have hP w : rowLinearPolynomial (g w) 0 ^ q w ≠ 0 := pow_ne_zero _ (first_row_polynomial_ne_zero (hg w))
  have hS (s : Finset (Fin k)) (H : ∀ w ∈ s, g w 0 0 ≠ 0) : (∏ w ∈ s, rowLinearPolynomial (g w) 0 ^ q w).natDegree = ∑ w ∈ s, q w := by
    rw [natDegree_prod _ _ fun w _ => hP w]
    exact Finset.sum_congr rfl fun w hw => by simp [rowLinearPolynomial, natDegree_linear (H w hw)]
  by_cases hinf : ∃ v, g v 0 0 = 0
  · obtain ⟨v, hv⟩ := hinf
    obtain ⟨u', hu', hF⟩ := hL v
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v), mul_assoc] at hF f0
    obtain rfl := mul_left_cancel₀ (hP v) hF
    have := (natDegree_lt_iff_degree_lt (right_ne_zero_of_mul f0)).2 hu'
    rw [natDegree_mul (left_ne_zero_of_mul (right_ne_zero_of_mul f0)) hu0, hS _ fun w hw h0 => pairwise_distinct_directions (Finset.ne_of_mem_erase hw) (by simp [h0, hv])] at this
    omega
  · have := (natDegree_lt_iff_degree_lt f0).2 hf
    rw [natDegree_mul (left_ne_zero_of_mul f0) hu0, hS _ fun w _ h0 => hinf ⟨w, h0⟩] at this
    omega
end SimultaneousJetKernels

end Shukta.PolynomialFiltrations.HomogeneousPolynomialMatrices
end
end
end
section
@[expose] public section

open Matrix
noncomputable section
namespace Shukta
universe u
variable {K : Type} [Field K] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

/-- Every matrix over a field admits an inner inverse whose insertion between two copies of the matrix recovers the original matrix. -/
theorem exists_matrix_inner_inverse (t : Matrix μ κ K) : ∃ b : Matrix κ μ K, t * b * t = t := by
  classical
  set f := mulVecLin t
  obtain ⟨g₁, hg₁⟩ :=
    f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g₂, hg₂⟩ :=
    f.range.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  refine ⟨LinearMap.toMatrix' (g₁ ∘ₗ g₂), ext_iff_mulVec.2 fun x => ?_⟩
  have e : g₂ (f x) = f.rangeRestrict x := LinearMap.congr_fun hg₂ (f.rangeRestrict x)
  simp [← mulVec_mulVec]
  exact e ▸ congrArg Subtype.val (LinearMap.congr_fun hg₁ _)

namespace SubspaceSystem.Sub
variable {M : SubspaceSystem.{u} K}

theorem pullback_bot_eq_map_top_of_exact {s : Matrix κ ι K} {t : Matrix μ κ K} (h₀ : t * s = 0)
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) : pullbackTensorValuation t (⊥ : M.Sub μ) = map s ⊤ := by
  classical
  obtain ⟨a, ha⟩ := exists_matrix_inner_inverse s
  obtain ⟨b, hb⟩ := exists_matrix_inner_inverse t
  have hab : s * (a * (1 - b * t)) = 1 - b * t := ext_iff_mulVec.2 fun x => by
    obtain ⟨y, hy⟩ := h ((1 - b * t) *ᵥ x) (by simp [mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, hb])
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hy]
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, ha]
  ext x
  simp
  refine ⟨fun hx => ⟨generated_subspace_action M.W (a * (1 - b * t)) x, ?_⟩, by rintro ⟨y, rfl⟩; rw [generated_action_apply_apply_eq_mul, h₀, generated_subspace_action_zero_apply]⟩
  rw [generated_action_apply_apply_eq_mul, hab, generated_subspace_action_sub_apply, generated_subspace_action_one_apply, generated_subspace_action_mul, hx, map_zero, sub_zero]

theorem matrix_map_top_of_mul_vec_surj {s : Matrix κ ι K} (h : Function.Surjective s.mulVec) :
    map s (⊤ : M.Sub ι) = ⊤ := by
  rw [← pullback_bot_eq_map_top_of_exact (μ := Unit) (Matrix.zero_mul s) fun x _ => h x,
    subspace_pullback_zero]

end SubspaceSystem.Sub
end Shukta
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace PolynomialFiltrations
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
theorem homogeneous_substitution_matrix_map (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    (homogeneousSubstitutionMatrix g e).map φ = homogeneousSubstitutionMatrix (g.map φ) e := HomogeneousPolynomialMatrices.homogeneous_substitution_matrix_map φ g e
theorem homogeneous_evaluation_matrix_map (φ : A →+* B) (p : A × A) (e : ℕ) : (homogeneousEvaluationMatrix p e).map φ = homogeneousEvaluationMatrix (φ p.1, φ p.2) e := by
  ext; simp [homogeneousEvaluationMatrix]
theorem polynomial_mul_matrix_map (φ : A →+* B) (q : A[X]) (e e' : ℕ) : (polynomialMulMatrix q e e').map φ = polynomialMulMatrix (q.map φ) e e' := by
  ext; simp only [Matrix.map_apply, polynomialMulMatrix, coeff_mul_X_pow', coeff_map]; split_ifs <;> simp
theorem linear_polynomial_mul_matrix_map (φ : A →+* B) (α β : A) (e : ℕ) : (linearPolynomialMulMatrix α β e).map φ = linearPolynomialMulMatrix (φ α) (φ β) e := by
  ext; simp only [Matrix.map_apply, linearPolynomialMulMatrix]; split_ifs <;> simp
theorem linear_mul_matrix_eq_polynomial_mul (α β : A) (e : ℕ) : linearPolynomialMulMatrix α β e = polynomialMulMatrix (C α * X + C β) e (e + 1) := by
  ext i j; simp [linearPolynomialMulMatrix, polynomialMulMatrix, add_mul, mul_assoc, ← pow_succ', coeff_C_mul, coeff_X_pow]
theorem homogeneous_substitution_matrix_one (e : ℕ) : homogeneousSubstitutionMatrix (1 : Matrix (Fin 2) (Fin 2) A) e = 1 := HomogeneousPolynomialMatrices.homogeneous_substitution_matrix_one e
theorem homogeneous_substitution_matrix_mul (g γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    homogeneousSubstitutionMatrix (g * γ) e = homogeneousSubstitutionMatrix γ e * homogeneousSubstitutionMatrix g e := HomogeneousPolynomialMatrices.homogeneous_substitution_matrix_mul g γ e
theorem evaluation_matrix_mul_substitution (γ : Matrix (Fin 2) (Fin 2) A) (p : A × A) (e : ℕ) : homogeneousEvaluationMatrix p e * homogeneousSubstitutionMatrix γ e =
    homogeneousEvaluationMatrix (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) e := HomogeneousPolynomialMatrices.evaluation_matrix_mul_substitution γ p e
end Ring
theorem homogeneous_substitution_det_ne_zero {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) : (homogeneousSubstitutionMatrix g e).det ≠ 0 :=
  HomogeneousPolynomialMatrices.homogeneous_substitution_det_ne_zero hg e
open SubspaceSystem.Sub HomogeneousPolynomialMatrices Matrix
theorem projective_chart_det_eq_one (s : OnePoint K) : (projectiveChartMatrix s).det = 1 := by
  cases s <;> simp [projectiveChartMatrix, det_fin_two]
theorem projective_coordinates_ne_zero (s : OnePoint K) : toRealCoordinates s ≠ 0 := by
  cases s <;> simp [toRealCoordinates, Prod.ext_iff]
theorem chart_kernel_vector_eq_or_neg (s : OnePoint K) : firstRowKernelVector (projectiveChartMatrix s) = toRealCoordinates s ∨ firstRowKernelVector (projectiveChartMatrix s) = -toRealCoordinates s := by
  cases s <;> simp [firstRowKernelVector, projectiveChartMatrix, toRealCoordinates]
theorem chart_row_eval_eq_zero_iff (v s : OnePoint K) :
    projectiveChartMatrix v 0 0 * (toRealCoordinates s).1 + projectiveChartMatrix v 0 1 * (toRealCoordinates s).2 = 0 ↔ v = s := by
  cases v <;> cases s <;> simp [projectiveChartMatrix, toRealCoordinates, add_neg_eq_zero, eq_comm]
/-- The homogeneous coordinates transformed by an invertible matrix are a nonzero scalar multiple of the canonical coordinates of the transformed point. -/
theorem exists_nonzero_smul_projective_action [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) : ∃ c : K, c ≠ 0 ∧
    (γ 0 0 * (toRealCoordinates s).1 + γ 0 1 * (toRealCoordinates s).2, γ 1 0 * (toRealCoordinates s).1 + γ 1 1 * (toRealCoordinates s).2) = c • toRealCoordinates (γ • s) := by
  have hd := γ.det_ne_zero
  rw [det_fin_two] at hd
  cases s with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    by_cases h : γ 1 0 = 0
    · exact ⟨γ 0 0, fun h0 => hd (by simp [h, h0]), by simp [h, toRealCoordinates]⟩
    · exact ⟨γ 1 0, h, by simp [h, toRealCoordinates, mul_div_cancel₀ _ h]⟩
  | coe a =>
    rw [OnePoint.smul_some_eq_ite]
    by_cases h : γ 1 0 * a + γ 1 1 = 0
    · refine ⟨γ 0 0 * a + γ 0 1, fun h0 => hd ?_, by simp [h, toRealCoordinates]⟩
      linear_combination γ 0 0 * h - γ 1 0 * h0
    · exact ⟨γ 1 0 * a + γ 1 1, h, by simp [h, toRealCoordinates, mul_div_cancel₀ _ h]⟩
private theorem polynomial_mul_matrix_mul_vec_inj {q : K[X]} (hq : q ≠ 0) {e m : ℕ} (hm : q.natDegree ≤ m) (x : Fin e → K)
    (hx : polynomialMulMatrix q e (e + m) *ᵥ x = 0) : x = 0 := by
  obtain ⟨f, hf, rfl⟩ := exists_polynomial_of_coeff_vector x
  rw [polynomial_mul_matrix_mul_vec_coeff q hf] at hx
  have h0 : q * f = 0 := polynomial_eq_of_coeff_vector_eq (degree_mul_lt_add_of_nat_degree_le hm hf)
    (by simp) (hx.trans (funext fun _ => by simp [coefficientVector]))
  rw [(mul_eq_zero.1 h0).resolve_left hq]; funext; simp [coefficientVector]
/-- Multiplication by a nonzero polynomial has trivial kernel when the output coefficient range contains the whole product. -/
theorem pullback_bot_polynomial_mul_matrix {q : K[X]} (hq : q ≠ 0) (e m : ℕ) (hm : q.natDegree ≤ m) :
    SubspaceSystem.Sub.pullbackTensorValuation (M := M.toSubspaceSystem) (polynomialMulMatrix q e (e + m)) ⊥ = ⊥ := by
  rw [pullback_bot_eq_map_top_of_exact (ι := Unit) (Matrix.mul_zero _) fun x hx => ⟨0, by simp [polynomial_mul_matrix_mul_vec_inj hq hm x hx]⟩, subspace_map_zero]
theorem pullback_bot_homogeneous_evaluation {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    SubspaceSystem.Sub.pullbackTensorValuation (M := M.toSubspaceSystem) (homogeneousEvaluationMatrix p (e + 1)) ⊥ = SubspaceSystem.Sub.map (linearPolynomialMulMatrix p.2 (-p.1) e) ⊤ := by
  have hl : C p.2 * X + C (-p.1) ≠ 0 := fun h => hp (Prod.ext (by simpa using congrArg (coeff · 0) h)
    (by simpa using congrArg (coeff · 1) h))
  have h0 : homogeneousEvaluationMatrix p (e + 1) * linearPolynomialMulMatrix p.2 (-p.1) e = 0 := by
    ext u j
    have e1 : ∀ i : Fin (e + 1), ((i : ℕ) = j + 1 ↔ i = j.succ) := fun i => by simp [Fin.ext_iff]
    have e2 : ∀ i : Fin (e + 1), ((i : ℕ) = j ↔ i = j.castSucc) := fun i => by simp [Fin.ext_iff]
    simp only [Matrix.mul_apply, homogeneousEvaluationMatrix, linearPolynomialMulMatrix, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, e1, e2,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.val_succ, Fin.val_castSucc, Matrix.zero_apply]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt j.2
    rw [show e + 1 - 1 - (j + 1) = k by omega, show e + 1 - 1 - j = k + 1 by omega]; ring
  have ht : Function.Surjective (homogeneousEvaluationMatrix p (e + 1)).mulVec := by
    intro c
    by_cases h2 : p.2 = 0
    · have h1 : p.1 ≠ 0 := fun h1 => hp (Prod.ext h1 h2)
      exact ⟨Pi.single (Fin.last e) (c () / p.1 ^ e), funext fun ⟨⟩ => by simp [homogeneousEvaluationMatrix]; field_simp⟩
    · exact ⟨Pi.single 0 (c () / p.2 ^ e), funext fun ⟨⟩ => by simp [homogeneousEvaluationMatrix]; field_simp⟩
  have hs : ∀ y, linearPolynomialMulMatrix p.2 (-p.1) e *ᵥ y = 0 → y = 0 := fun y hy =>
    polynomial_mul_matrix_mul_vec_inj hl natDegree_linear_le y (by rwa [linear_mul_matrix_eq_polynomial_mul] at hy)
  exact pullback_bot_eq_map_top_of_exact h0 (exists_mul_vec_of_exact_dim h0 hs ht (by simp))
/-- For distinct chart directions, the simultaneous jet matrix fits into an exact sequence with multiplication by the product of the prescribed row powers. -/
theorem simultaneous_jet_matrix_exact {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (pairwise_distinct_directions : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q : Fin k → ℕ) (e : ℕ) :
    let J : Matrix (Σ v, Fin (q v)) (Fin (e + ∑ v, q v)) K := fun i j => jetExtractionMatrix (g i.1) (q i.1) _ i.2 j
    SubspaceSystem.Sub.map (M := M.toSubspaceSystem) J ⊤ = ⊤ ∧
      SubspaceSystem.Sub.pullbackTensorValuation (M := M.toSubspaceSystem) J ⊥ = SubspaceSystem.Sub.map (polynomialMulMatrix (∏ v, rowLinearPolynomial (g v) 0 ^ q v) e _) ⊤ := by
  intro J
  have shift_scale_tendsto_atTop : ∀ x, J *ᵥ x = 0 ↔ ∀ v, jetExtractionMatrix (g v) (q v) (e + ∑ w, q w) *ᵥ x = 0 := fun x =>
    ⟨fun h v => funext fun i => congrFun h ⟨v, i⟩, fun h => funext fun ⟨v, i⟩ => congrFun (h v) i⟩
  have hex : ∀ x, J *ᵥ x = 0 → ∃ y, polynomialMulMatrix (∏ v, rowLinearPolynomial (g v) 0 ^ q v) e (e + ∑ w, q w) *ᵥ y = x := by
    intro x hx
    obtain ⟨f, hf, rfl⟩ := exists_polynomial_of_coeff_vector x
    obtain ⟨u, hu, rfl⟩ := exists_factor_of_all_jets_zero hg q pairwise_distinct_directions hf ((shift_scale_tendsto_atTop _).1 hx)
    exact ⟨_, polynomial_mul_matrix_mul_vec_coeff _ hu _⟩
  refine ⟨matrix_map_top_of_mul_vec_surj (mul_vec_surjective_of_exact_dim hex (by simp)),
    pullback_bot_eq_map_top_of_exact (ext_iff_mulVec.2 fun y => ?_) hex⟩
  obtain ⟨u, hu, rfl⟩ := exists_polynomial_of_coeff_vector y
  rw [← mulVec_mulVec, zero_mulVec, shift_scale_tendsto_atTop, polynomial_mul_matrix_mul_vec_coeff _ hu]
  exact jet_extract_row_pow_prod_eq_zero hg q hu

namespace IsAdmissibleReindexing
variable (Λ : IsAdmissibleReindexing K)
theorem up_apply_inverse_iterate (f : ℕ) (s : OnePoint K) : Λ.up f (Λ.inverseIterate f s) = s := by
  cases s <;> simp [up, inverseIterate, (Function.LeftInverse.iterate Λ.φ.apply_symm_apply f) _]
theorem inverse_iterate_apply_up (f : ℕ) (s : OnePoint K) : Λ.inverseIterate f (Λ.up f s) = s := by
  cases s <;> simp [up, inverseIterate, (Function.LeftInverse.iterate Λ.φ.symm_apply_apply f) _]
@[simp] theorem inverse_iterate_zero (s : OnePoint K) : Λ.inverseIterate 0 s = s := by
  cases s <;> simp [inverseIterate]
theorem up_one_inverse_iterate_succ (f : ℕ) (s : OnePoint K) : Λ.up 1 (Λ.inverseIterate (f + 1) s) = Λ.inverseIterate f s := by
  have h : ∀ x, Λ.φ (Λ.φ.symm^[f] (Λ.φ.symm x)) = Λ.φ.symm^[f] x := fun x => by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', RingEquiv.apply_symm_apply]
  cases s <;> simp [up, inverseIterate, h]
theorem inverse_iterate_commutes_up (f e : ℕ) (s : OnePoint K) : Λ.inverseIterate f (Λ.up e s) = Λ.up e (Λ.inverseIterate f s) := by
  have hc : Function.Commute Λ.φ.symm Λ.φ := fun x => by simp
  cases s <;> simp [up, inverseIterate, (hc.iterate_iterate f e).eq]
theorem projective_coordinates_up_one (s : OnePoint K) : toRealCoordinates (Λ.up 1 s) = (Λ.φ (toRealCoordinates s).1, Λ.φ (toRealCoordinates s).2) := by
  cases s <;> simp [up, toRealCoordinates]
end IsAdmissibleReindexing
end PolynomialFiltrations
end Shukta
end
end
end

section
@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace PolynomialFiltrations
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

/-- A family of subspaces indexed by the length of the polynomial coefficient space. -/
abbrev GradedSubspaceFamily (M : RankedSubspaceSystem.{0} K) := ∀ e : ℕ, M.Sub (Fin e)
/-- A graded family is stable when multiplication by a linear polynomial carries each level into the next. -/
def GradedSubspaceFamily.IsLinearMulStable (a : GradedSubspaceFamily M) : Prop := ∀ α β e, (a e).map (linearPolynomialMulMatrix α β e) ≤ a (e + 1)
/-- A graded family is saturated when pulling back its next level along any nonzero linear polynomial multiplication recovers the current level. -/
def GradedSubspaceFamily.IsSaturated (a : GradedSubspaceFamily M) : Prop := ∀ α β e, (α, β) ≠ 0 → (a (e + 1)).pullbackTensorValuation (linearPolynomialMulMatrix α β e) = a e
/-- Saturates a graded family by taking the join of the pullbacks along all products of nonzero linear forms. -/
def GradedSubspaceFamily.saturateGradedFamily (a : GradedSubspaceFamily M) : GradedSubspaceFamily M := fun e =>
  ⨆ (m : ℕ) (l : Fin m → K × K) (_ : ∀ i, l i ≠ 0),
    (a (e + m)).pullbackTensorValuation (polynomialMulMatrix (∏ i, (C (l i).1 * X + C (l i).2)) e (e + m))
/-- Extracts the coefficient coordinates in one residue class modulo the specified modulus. -/
def residueCoordinateMatrix (K : Type) [Field K] (q r e : ℕ) : Matrix (Fin ((e + q - 1 - r) / q)) (Fin e) K :=
  fun j i => if (i : ℕ) = q * j + r then 1 else 0
def GradedSubspaceFamily.pull (q : ℕ) (a : GradedSubspaceFamily M) : GradedSubspaceFamily M := fun e => ⨅ r : Fin q, (a _).pullbackTensorValuation (residueCoordinateMatrix K q r e)
end PolynomialFiltrations
end Shukta
end
end
end

section
@[expose] public section

open scoped BigOperators
noncomputable section
namespace Shukta
namespace PolynomialFiltrations
namespace GradedMatrixCalculus
open SubspaceSystem.Sub RankedSubspaceSystem
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem mem_iInf_subspace_iff {J : Type} [Fintype J] {A : J → M.Sub ι} {x} : x ∈ (⨅ j, A j).1 ↔ ∀ j, x ∈ (A j).1 := by
  rw [← Finset.inf_univ_eq_iInf, mem_subspace_finset_inf_iff]; simp


theorem subspace_eq_of_le_of_rank_ge {A B : M.Sub ι} (h : A ≤ B) (h' : subspaceRank B ≤ subspaceRank A) : A = B := eq_of_le_of_rank_ge h h'

theorem matrix_map_add_le_sup (s t : Matrix κ ι K) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_subspace_sup_iff.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, (generated_subspace_action_add_apply s t x).symm⟩

theorem matrix_map_sum_le_of_forall {J : Type} (s : Finset J) (t : J → Matrix κ ι K) {A : M.Sub ι} {B : M.Sub κ}
    (h : ∀ j ∈ s, A.map (t j) ≤ B) : A.map (∑ j ∈ s, t j) ≤ B :=
  Finset.sum_induction _ (fun u => A.map u ≤ B) (fun a b ha hb => (matrix_map_add_le_sup a b A).trans (sup_le ha hb)) (by simp) h

theorem rank_matrix_map_of_trivial_kernel {t : Matrix κ ι K} (ht : pullbackTensorValuation t (⊥ : M.Sub κ) = ⊥) (A : M.Sub ι) :
    subspaceRank (M := M) (A.map t) = subspaceRank A := by
  rw [eq_comm, rank_eq_matrix_image_add_kernel t A, ht, inf_bot_eq, subspace_rank_bot, add_zero]

theorem pullback_bot_of_det_ne [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) : pullbackTensorValuation t (⊥ : M.Sub ι) = ⊥ :=
  matrix_comap_bot_of_left_inverse (Matrix.nonsing_inv_mul t (isUnit_iff_ne_zero.2 ht))

theorem pullback_map_eq_of_det_ne [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.map t).pullbackTensorValuation t = A := by
  rw [pullback_map_eq_sup_ker, pullback_bot_of_det_ne ht, sup_bot_eq]

theorem pullback_eq_map_inv_of_det_ne [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    A.pullbackTensorValuation t = A.map t⁻¹ :=
  (subspace_map_eq_pullback_inverse (Matrix.nonsing_inv_mul t (isUnit_iff_ne_zero.2 ht))
    (Matrix.mul_nonsing_inv t (isUnit_iff_ne_zero.2 ht)) A).symm


/-- For an exact matrix pair with trivial first kernel, the rank of a subspace splits into its kernel contribution and its image rank. -/
theorem rank_eq_kernel_part_add_image_rank {μ : Type} [Fintype μ] {J : Matrix μ κ K} {t : Matrix κ ι K}
    (ht : pullbackTensorValuation t (⊥ : M.Sub κ) = ⊥) (shift_scale_tendsto_atTop : pullbackTensorValuation J (⊥ : M.Sub μ) = (⊤ : M.Sub ι).map t) (B : M.Sub κ) :
    subspaceRank B = subspaceRank (M := M) (B.map J) + subspaceRank (M := M) (B.pullbackTensorValuation t) := by
  rw [rank_eq_matrix_image_add_kernel J B, shift_scale_tendsto_atTop, inf_comm, ← map_pullback_eq_range_inf, rank_matrix_map_of_trivial_kernel ht]

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] (f : ∀ j, τ j → ι)

/-- The subspace of vectors whose restrictions to the specified coordinate blocks lie in the corresponding subspaces. -/
def blockSubspaceProduct (A : ∀ j, M.Sub (τ j)) : M.Sub ι := ⨅ j, (A j).pullbackTensorValuation (reindexMatrix K (f j))

theorem mem_block_subspace_product_iff {A : ∀ j, M.Sub (τ j)} {x} : x ∈ (blockSubspaceProduct f A).1 ↔ ∀ j, x ∘ f j ∈ (A j).1 :=
  mem_iInf_subspace_iff.trans (forall_congr' fun _ => mem_pullback_reindex_matrix)

theorem block_subspace_product_inf (A B : ∀ j, M.Sub (τ j)) :
    blockSubspaceProduct f A ⊓ blockSubspaceProduct f B = blockSubspaceProduct f fun j => A j ⊓ B j :=
  subspace_eq_of_mem_iff fun x => by simp only [mem_subspace_inf_iff, mem_block_subspace_product_iff, forall_and]

theorem matrix_map_le_block_product {t : Matrix ι κ K} {B : M.Sub κ} {A : ∀ j, M.Sub (τ j)}
    (h : ∀ j, B.map (t.submatrix (f j) id) ≤ A j) : B.map t ≤ blockSubspaceProduct f A := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_block_subspace_product_iff _).2 fun j => ?_
  convert h j ⟨x, hx, rfl⟩ using 1
  funext k; simp [generated_subspace_action_apply]

variable {f} (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2)
include hf

omit [Fintype κ] in
theorem matrix_action_eq_sum_block_actions (t : Matrix κ ι K) (x : ι → M.W) :
    generated_subspace_action M.W t x = ∑ j, generated_subspace_action M.W (t.submatrix id (f j)) (x ∘ f j) := by
  funext k; simp only [generated_subspace_action_apply, Finset.sum_apply, Matrix.submatrix_apply, id, Function.comp_apply]
  rw [← (Equiv.ofBijective _ hf).sum_comp, Fintype.sum_sigma]
  rfl

theorem block_product_map_le {t : Matrix κ ι K} {A : ∀ j, M.Sub (τ j)} {B : M.Sub κ}
    (h : ∀ j, (A j).map (t.submatrix id (f j)) ≤ B) : (blockSubspaceProduct f A).map t ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [matrix_action_eq_sum_block_actions hf]
  exact B.1.sum_mem fun j _ => h j ⟨x ∘ f j, (mem_block_subspace_product_iff _).1 hx j, rfl⟩

theorem rank_block_product_eq_sum (A : ∀ j, M.Sub (τ j)) : subspaceRank (blockSubspaceProduct f A) = ∑ j, subspaceRank (A j) := by
  classical
  have inj : ∀ {a b : J} {k : τ a} {l : τ b}, f a k = f b l → a = b ∧ HEq k l := fun e => Sigma.mk.inj_iff.1 (hf.1 e)
  have key : ∀ s : Finset J, subspaceRank (blockSubspaceProduct f fun i => if i ∈ s then A i else ⊥) = ∑ j ∈ s, subspaceRank (A j) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      have h0 : (blockSubspaceProduct f fun i => if i ∈ (∅ : Finset J) then A i else ⊥) = ⊥ :=
        bot_unique fun x hx => mem_subspace_bot_iff.2 <| funext fun i => by
          obtain ⟨⟨a, k⟩, rfl⟩ := hf.2 i
          simpa using congrFun ((mem_block_subspace_product_iff _).1 hx a) k
      rw [h0, subspace_rank_bot, Finset.sum_empty]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, ← ih, rank_eq_matrix_image_add_kernel (reindexMatrix K (f j))]
      congr 2
      · refine le_antisymm (subspace_map_le_iff_le_pullback.2 (iInf_le_of_le j (by simp))) fun y hy => ?_
        have xj : Function.extend (f j) y 0 ∘ f j = y := funext fun k => Function.Injective.extend_apply (fun _ _ e => eq_of_heq (inj e).2) _ _ _
        refine mem_map_reindex_matrix.2 ⟨_, (mem_block_subspace_product_iff _).2 fun i => ?_, xj⟩
        rcases eq_or_ne i j with rfl | hij
        · simpa [xj] using hy
        · simp [show Function.extend (f j) y 0 ∘ f i = 0 from funext fun k => Function.extend_apply' _ _ _ fun ⟨a, e⟩ => hij (inj e).1.symm]
      · refine le_antisymm (le_iInf fun i => ?_) (le_inf (iInf_mono fun i => subspace_pullback_mono _ ?_) (iInf_le_of_le j (by simp [hj])))
        · rcases eq_or_ne i j with rfl | hij
          · exact inf_le_right.trans (by simp [hj])
          · exact inf_le_left.trans (iInf_le_of_le i (by simp [hij]))
        · by_cases h : i ∈ s <;> simp [h]
  simpa using key Finset.univ
end Blocks

section Hom
variable {N : RankedSubspaceSystem.{0} K} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
  (hφ : ∀ A : M.Sub Unit, subspaceRank (M := N) (φ.app Unit A) = subspaceRank A)
include hφ

theorem hom_preserves_all_subspace_ranks (A : M.Sub ι) : subspaceRank (M := N) (φ.app ι A) = subspaceRank A := by
  classical
  suffices ∀ s : Finset ι, ∀ A : M.Sub ι, (∀ x ∈ A.1, ∀ k ∉ s, x k = 0) → subspaceRank (M := N) (φ.app ι A) = subspaceRank A from
    this Finset.univ A (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro A hA
    rw [show A = ⊥ from bot_unique fun x hx => mem_subspace_bot_iff.2 (funext fun k => hA x hx k (by simp)), φ.subspace_hom_app_bot, subspace_rank_bot, subspace_rank_bot]
  | insert i s hi ih =>
    intro A hA
    rw [rank_eq_matrix_image_add_kernel (reindexMatrix K fun _ : Unit => i) A, ← hφ, ← ih _ fun x hx k hk => ?_, φ.app_map_eq, φ.subspace_hom_app_inf, φ.app_pullback_eq, φ.subspace_hom_app_bot]
    · exact rank_eq_matrix_image_add_kernel _ _
    rcases eq_or_ne k i with rfl | h
    · exact congrFun (mem_subspace_bot_iff.1 (mem_pullback_reindex_matrix.1 hx.2)) ()
    · exact hA x hx.1 k (by simp [h, hk])

theorem rank_preserving_hom_app_iSup {J : Type} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j : M.Sub ι) = (⨆ j, φ.app ι (A j) : N.Sub ι) :=
  RankedSubspaceSystem.IsRankPreservingHom.rank_preserving_hom_app_iSup (fun _ _ B => hom_preserves_all_subspace_ranks φ hφ B) A
end Hom

end GradedMatrixCalculus
end PolynomialFiltrations
end Shukta
end
end
end
