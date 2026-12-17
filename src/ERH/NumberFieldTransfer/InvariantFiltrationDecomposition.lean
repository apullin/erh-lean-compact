module

public import ERH.NumberFieldTransfer.NodeLevelTransitions
public import Mathlib
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Data.Real.Archimedean
public import Mathlib.NumberTheory.NumberField.House

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations MetricCone

private theorem fixed_off_after_swap {X : Type} [MulAction DigitRenamingGroup X]
    {I J : Finset RichIndex} {g : DigitRenamingGroup} {y : X}
    (hy : IsFixedOffCoordinates I y) (hg : IsDigitBlockSwap g I J) : IsFixedOffCoordinates J (g • y) := by
  simpa using IsFixedOffCoordinates.is_convergent_basis_average (I := ∅)
    (by simp_all) hg (Finset.disjoint_empty_left _)

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem invariant_projection_is_fixed (x : h.W.M.F) : IsGloballyDigitFixed (projGloballyFixed x) :=
  fun g ↦ (global_proj_invariant_under_smul g x).2

theorem pairing_fixed_eq_projection_pairing (x p : h.W.M.F) (hp : IsGloballyDigitFixed p) : conePairing x p = conePairing (projGloballyFixed x) p := by
  obtain ⟨q, hq, -, e⟩ := h.exists_invariant_box_antipode p hp
  obtain ⟨C, hC⟩ := globally_fixed_is_closed_cone (X := h.W.M.F)
  have le := (proj_closed_cone_properties C hC x).2.2.1
  change ∀ u, IsGloballyDigitFixed u → conePairing x u ≤ conePairing (projGloballyFixed x) u at le
  linarith [le p hp, le q hq, e x, e (projGloballyFixed x)]

theorem nonpositive_on_fixed_iff_proj_eq_zero (x : h.W.M.F) : IsNonpositiveOnFixedPoints x ↔ ∀ p : h.W.M.F, IsGloballyDigitFixed p → conePairing x p = 0 := by
  constructor
  · intro hx p hp
    rw [h.pairing_fixed_eq_projection_pairing x p hp,
      (DigitFiltrations.nonpositive_on_fixed_iff_proj_eq_zero x).1 hx, cone_pairing_zero_left]
  · intro hx p hp
    exact (hx p hp).le

theorem replication_bound_smul_box : IsClosed {x : h.W.M.F | IsNonpositiveOnFixedPoints x} ∧ (∀ x y : h.W.M.F, IsNonpositiveOnFixedPoints x → IsNonpositiveOnFixedPoints y → IsNonpositiveOnFixedPoints (x ⊞₂ y)) ∧
    ∀ (c : ℝ≥0) (x : h.W.M.F), IsNonpositiveOnFixedPoints x → IsNonpositiveOnFixedPoints (c • x) := by
  refine ⟨is_closed_nonpositive_on_fixed, fun x y hx hy p hp ↦ ?_, fun c x hx ↦ hx.smul c⟩
  rw [(h.box_pairing_assoc_dist_of_fixed p hp x y).1]
  exact add_nonpos (hx p hp) (hy p hp)

/-- The invariant projection is renaming invariant, preserves convolution and scaling, and is unchanged by renaming its input. -/
theorem invariant_projection_box_smul_rename (x y : h.W.M.F) (c : ℝ≥0) (g : finiteRenamingGroup RichIndex) :
    IsGloballyDigitFixed (projGloballyFixed x) ∧ projGloballyFixed (x ⊞₂ y) = projGloballyFixed x ⊞₂ projGloballyFixed y ∧ projGloballyFixed (c • x) = c • projGloballyFixed x ∧ projGloballyFixed (g • x) = projGloballyFixed x := by
  obtain ⟨C, hC⟩ := globally_fixed_is_closed_cone (X := h.W.M.F)
  have invariant_projection_eq_of_pairings (z q : h.W.M.F) (hq : IsGloballyDigitFixed q)
      (e : ∀ u : h.W.M.F, IsGloballyDigitFixed u → conePairing z u = conePairing q u) :=
    (proj_eq_of_pairing_eq_on_cone C hC e).trans
      (CompleteCAT0Space.proj_eq_self_of_mem_closed_convex (C.is_nonempty_closed_geodesic_convex hC) hq)
  refine ⟨h.invariant_projection_is_fixed x, ?_, ?_, (global_proj_invariant_under_smul g x).1⟩
  · apply invariant_projection_eq_of_pairings
    · exact C.box _ (h.invariant_projection_is_fixed x) _ (h.invariant_projection_is_fixed y)
    · intro u hu
      rw [(h.box_pairing_assoc_dist_of_fixed u hu x y).1, (h.box_pairing_assoc_dist_of_fixed u hu (projGloballyFixed x) (projGloballyFixed y)).1, ← h.pairing_fixed_eq_projection_pairing x u hu,
        ← h.pairing_fixed_eq_projection_pairing y u hu]
  · apply invariant_projection_eq_of_pairings
    · exact C.smul c _ (h.invariant_projection_is_fixed x)
    · intro u hu
      rw [cone_pairing_smul_left, cone_pairing_smul_left, ← h.pairing_fixed_eq_projection_pairing x u hu]

def extensionRules (x : h.W.M.F) : h.W.M.F := x ⊞₂ (h.exists_invariant_box_antipode (projGloballyFixed x) (h.invariant_projection_box_smul_rename x x 0 1).1).choose

theorem pairing_box_fixed_right_add (q : h.W.M.F) (hq : IsGloballyDigitFixed q) z n :
    conePairing z (n ⊞₂ q) = conePairing z n + conePairing z q := by
  obtain ⟨q', -, hPreservedCondition, hsum⟩ := h.exists_invariant_box_antipode q hq
  exact FlatLocus.pairing_sum_le_pairing_box hPreservedCondition (hsum n) (hsum z)

private theorem pairing_box_orthogonal_fixed_add (n n' q q' : h.W.M.F) (hn : IsNonpositiveOnFixedPoints n) (hn' : IsNonpositiveOnFixedPoints n') (hq : IsGloballyDigitFixed q) (hq' : IsGloballyDigitFixed q') : conePairing (n ⊞₂ q) (n' ⊞₂ q') = conePairing n n' + conePairing q q' := by
  rw [h.pairing_box_fixed_right_add q' hq', (h.box_pairing_assoc_dist_of_fixed q' hq' n q).1, (h.nonpositive_on_fixed_iff_proj_eq_zero n).1 hn q' hq', cone_pairing_comm (n ⊞₂ q) n',
    h.pairing_box_fixed_right_add q hq, (h.nonpositive_on_fixed_iff_proj_eq_zero n').1 hn' q hq, cone_pairing_comm n' n]
  ring

/-- Every filtration splits as the convolution of its orthogonal and invariant components, with distance to the orthogonal component equal to the invariant norm. -/
theorem orthogonal_projection_decomposition (x : h.W.M.F) : IsNonpositiveOnFixedPoints (h.extensionRules x) ∧ x = h.extensionRules x ⊞₂ projGloballyFixed x ∧ dist (h.extensionRules x) x = radialNorm (projGloballyFixed x) := by
  let e := h.exists_invariant_box_antipode (projGloballyFixed x) (h.invariant_projection_is_fixed x)
  let p' := e.choose
  have hrc : h.extensionRules x = x ⊞₂ p' := rfl
  have hx : x = h.extensionRules x ⊞₂ projGloballyFixed x := by
    have he : p' ⊞₂ projGloballyFixed x = 0 := by
      rw [cone_box_comm]
      exact e.choose_spec.2.1
    rw [hrc]
    exact (FlatLocus.box_cancel_opposite_translation he (by grind [MetricCone.FlatLocus])).symm
  exact ⟨(by
    intro p hp
    rw [hrc, (h.box_pairing_assoc_dist_of_fixed p hp x p').1, h.pairing_fixed_eq_projection_pairing x p hp,
      cone_pairing_comm (projGloballyFixed x) p, cone_pairing_comm p' p, e.choose_spec.2.2 p]), hx, (congrArg (dist (h.extensionRules x)) hx).trans (dist_left_box_eq_radial_norm _ _)⟩

/-- The orthogonal component preserves finite coordinate support and measurability with respect to a given digit map. -/
theorem orthogonal_component_preserves_support (x : h.W.M.F) I {Γ : Type} (Z : DigitSampleSpace → Γ) :
    (IsFixedOffCoordinates I x → IsFixedOffCoordinates I (h.extensionRules x)) ∧ (IsFixedOverVariable Z x → IsFixedOverVariable Z (h.extensionRules x)) := by
  let e := h.exists_invariant_box_antipode (projGloballyFixed x) (h.invariant_projection_is_fixed x)
  have fixed (g : DigitRenamingGroup) (hg : g • x = x) : g • h.extensionRules x = h.extensionRules x := by
    change g • (x ⊞₂ e.choose) = x ⊞₂ e.choose
    rw [smul_box_eq, hg, e.choose_spec.1 g]
  tauto

theorem orthogonal_projection_rename_eq (g : finiteRenamingGroup RichIndex) (x : h.W.M.F) : h.extensionRules (g • x) = g • h.extensionRules x := by
  have hf := h.invariant_projection_is_fixed x
  have e := (global_proj_invariant_under_smul g x).1
  simp only [extensionRules, smul_box_eq, (h.exists_invariant_box_antipode _ hf).choose_spec.1 g]
  congr 1
  congr 1
  rw [e]

theorem dist_orthogonal_projection_le (x y : h.W.M.F) : dist (h.extensionRules x) (h.extensionRules y) ≤ dist x y := by
  let K := {z : h.W.M.F | IsNonpositiveOnFixedPoints z}
  obtain ⟨hK, hb, hs⟩ := h.replication_bound_smul_box
  have C : IsBoxCone K := ⟨fun p _ ↦ by simp, hs, fun x hx y hy ↦ hb x y hx hy⟩
  have hC := C.is_nonempty_closed_geodesic_convex hK
  have ep (z : h.W.M.F) : CompleteCAT0Space.proj K z = h.extensionRules z := by
    obtain ⟨hn, ez, -⟩ := h.orthogonal_projection_decomposition z
    refine (proj_eq_of_pairing_eq_on_cone C hK fun p hp ↦ ?_).trans
      (CompleteCAT0Space.proj_eq_self_of_mem_closed_convex hC hn)
    nth_rw 1 [ez]
    rw [cone_pairing_comm (h.extensionRules z ⊞₂ _), h.pairing_box_fixed_right_add _ (h.invariant_projection_is_fixed z),
      (h.nonpositive_on_fixed_iff_proj_eq_zero p).1 hp _ (h.invariant_projection_is_fixed z), add_zero,
      cone_pairing_comm p]
  simpa [ep] using (CompleteCAT0Space.lipschitzWith_proj_closed_convex hC).dist_le_mul x y

theorem orthogonal_projection_eq_of_orthogonal (x : h.W.M.F) (hx : IsNonpositiveOnFixedPoints x) : h.extensionRules x = x := by
  simpa only [(Shukta.DigitFiltrations.nonpositive_on_fixed_iff_proj_eq_zero x).1 hx, box_zero_right] using
    (h.orthogonal_projection_decomposition x).2.1.symm

end Ext

open MeasureTheory Set in
theorem exists_slope_nonatom_in_Ioo {Λ : Type*} [NormalizedCompleteValuedLattice Λ] (x : ValuedFiltration Λ) a b (hab : a < b) :
    ∃ c ∈ Ioo a b, x.slopeMeasure {c} = 0 := 
  Measure.exists_mem_of_measure_ne_zero_of_ae (by simp [hab])
    (ae_restrict_of_ae (ValuedFiltration.FiltrationPairingTheory.ae_slope_measure_singleton_eq_zero x))

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

/-- A unit subspace is fixed by every finite renaming of the index set. -/
def IsRenamingFixedSubspace (S : h.W.M.Sub Unit) : Prop := ∀ g : finiteRenamingGroup RichIndex, (h.W.act.hom g).app Unit S = S

/-- A family of nonzero fixed subspaces is pairwise disjoint and decomposes the rank of every unit subspace by intersection. -/
structure IsFixedSubspaceDecomposition (k : ℕ) (A : Fin k → h.W.M.Sub Unit) : Prop where
  fixed : ∀ j, h.IsRenamingFixedSubspace (A j)
  ne_bot : ∀ j, A j ≠ ⊥
  sum : ∀ T : h.W.M.Sub Unit, ∑ j, RankedSubspaceSystem.subspaceRank (T ⊓ A j) = RankedSubspaceSystem.subspaceRank T
  disjoint_base_supports : ∀ i j, i ≠ j → A i ⊓ A j = ⊥

/-- A fixed subspace decomposition whose components have no proper nonzero fixed subspaces. -/
structure IsFixedAtomDecomposition (k : ℕ) (A : Fin k → h.W.M.Sub Unit) : Prop extends
    h.IsFixedSubspaceDecomposition k A where
  atom : ∀ S, h.IsRenamingFixedSubspace S → ∀ j, A j ⊓ S = ⊥ ∨ A j ⊓ S = A j

open ValuedFiltration in
theorem fixed_subspace_iff_step_filtration_fixed (S : h.W.M.Sub Unit) : h.IsRenamingFixedSubspace S ↔ IsGloballyDigitFixed (unitStep S : h.W.M.F) := by
  have step (g : finiteRenamingGroup RichIndex) :
      g • (unitStep S : h.W.M.F) = unitStep ((h.W.act.hom g).app Unit S) := by
    rw [FilteredSubspaceSystem.smul_eq_act_on_filtration, FilteredSubspaceSystem.actOnFiltration,
      RankedSubspaceSystem.mapFiltration, map_valuation_preserving_unit_step]
    rfl
  constructor
  · intro hs g
    rw [step, hs g]
  · intro hs g
    simpa only [unit_step_eq_element_of_pos_le_one _ one_pos le_rfl] using
      congrArg (fun y ↦ y.step 1) ((step g).symm.trans (hs g))

theorem fixed_filtration_step_renaming_fixed (p : h.W.M.F) (hp : IsGloballyDigitFixed p) a : h.IsRenamingFixedSubspace (p.step a) := fun g ↦ by
  rw [← FilteredSubspaceSystem.filtration_action_step, ← FilteredSubspaceSystem.smul_eq_act_on_filtration, hp g]

theorem field_unit_top_rank_eq_one : RankedSubspaceSystem.subspaceRank (⊤ : h.W.M.Sub Unit) = 1 := by
  simp [RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, h.W.mass]

open RankedSubspaceSystem in
theorem field_unit_rank_pos_of_ne_bot (S : h.W.M.Sub Unit) (h0 : S ≠ ⊥) : 0 < subspaceRank S := by
  simpa only [subspace_rank_bot] using strictMono_subspace_rank (bot_lt_iff_ne_bot.2 h0)

open ValuedFiltration RankedSubspaceSystem in
/-- A nonzero renaming-invariant unit subspace has rank at least the reciprocal of the basis cardinality. -/
theorem fixed_nonbot_rank_ge_inv_basis_card (S : h.W.M.Sub Unit) (hS : h.IsRenamingFixedSubspace S) (h0 : S ≠ ⊥) :
    1 / (Fintype.card h.D : ℝ) ≤ subspaceRank S := by
  have e := h.sum_galois_pairing_of_renaming_fixed (unitStep S) ((h.fixed_subspace_iff_step_filtration_fixed S).1 hS) (unitStep S)
  rw [finsum_eq_sum_of_fintype, slope_moment_unit_step, lattice_val_eq_subspace_rank] at e
  have le := Finset.single_le_sum
    (f := fun σ ↦ conePairing (unitStep S) (h.galoisActOnFiltration σ (unitStep S)))
    (fun σ _ ↦ by
      rw [galoisActOnFiltration, map_valuation_preserving_unit_step, pairing_unit_step_unit_step]
      exact NormalizedCompleteValuedLattice.val_nonneg_of_normalized _)
    (Finset.mem_univ (1 : L ≃ₐ[ℚ] L))
  rw [(h.galois_filtration_mul_and_one 1 1 _).2, pairing_unit_step_unit_step, inf_idem,
    lattice_val_eq_subspace_rank, e] at le
  apply (div_le_iff₀' h.basis_card_cast_pos).2
  exact (mul_le_mul_iff_of_pos_right (h.field_unit_rank_pos_of_ne_bot S h0)).1 (by simpa using le)

open Fintype in
theorem fixed_decomposition_card_le_basis_card {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.IsFixedSubspaceDecomposition k A) : k ≤ card h.D := by
  have e := hA.sum ⊤
  simp [h.field_unit_top_rank_eq_one] at e
  have le := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
    h.fixed_nonbot_rank_ge_inv_basis_card _ (hA.fixed j) (hA.ne_bot j)
  rw [e] at le
  rw [Finset.sum_const, Finset.card_univ, card_fin, nsmul_eq_mul, mul_one_div,
    div_le_one h.basis_card_cast_pos] at le
  exact_mod_cast le

open Fin RankedSubspaceSystem in
/-- A fixed subspace that properly splits a component refines a fixed decomposition into one with an additional component. -/
theorem exists_fixed_decomposition_refinement {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.IsFixedSubspaceDecomposition k A) (j : Fin k)
    (S : h.W.M.Sub Unit) (hS : h.IsRenamingFixedSubspace S) (h1 : A j ⊓ S ≠ ⊥) (h2 : A j ⊓ S ≠ A j) :
    ∃ B : Fin (k + 1) → h.W.M.Sub Unit, h.IsFixedSubspaceDecomposition (k + 1) B := by
  have is_renaming_fixed_subspace_inf {S T : h.W.M.Sub Unit} (hS : h.IsRenamingFixedSubspace S) (hT : h.IsRenamingFixedSubspace T) : h.IsRenamingFixedSubspace (S ⊓ T) := by simp_all [IsRenamingFixedSubspace]
  have exists_renaming_fixed_complement : ∃ S', h.IsRenamingFixedSubspace S' ∧ S ⊓ S' = ⊥ ∧ ∀ T : h.W.M.Sub Unit, T = (T ⊓ S) ⊔ (T ⊓ S') := by
    obtain ⟨p', hp', hPreservedCondition, hsum⟩ := h.exists_invariant_box_antipode _ ((h.fixed_subspace_iff_step_filtration_fixed S).1 hS)
    obtain ⟨a, ⟨ha0, hFirstConstraint⟩, hla⟩ := exists_slope_nonatom_in_Ioo (ValuedFiltration.unitStep S : h.W.M.F) 0 1 one_pos
    have hPrimaryStepRepresentation : (ValuedFiltration.unitStep S : h.W.M.F).step a = S := ValuedFiltration.unit_step_eq_element_of_pos_le_one _ ha0 hFirstConstraint.le
    refine ⟨p'.step (-a), h.fixed_filtration_step_renaming_fixed p' hp' _, ?_, fun T ↦ ?_⟩
    · have hc := hPreservedCondition.isCompl_steps_of_atomless_level hla
      rw [hPrimaryStepRepresentation] at hc
      exact hc.inf_eq_bot
    · have hk := hsum (ValuedFiltration.unitStep T)
      have e := (hPreservedCondition.is_split_element_iff_step_decomposition T).1 hk a hla
      grind
  classical
  obtain ⟨hf, hb, hs, hd⟩ := hA
  obtain ⟨S', hS', hSourceSubspaceLe, hsplit⟩ := exists_renaming_fixed_complement
  have hle i : Function.update A j (A j ⊓ S) i ≤ A i := by
    by_cases hi : i = j <;> simp [hi]
  have hlg : ∀ T : h.W.M.Sub Unit,
      subspaceRank (T ⊓ A j) = subspaceRank (T ⊓ (A j ⊓ S)) + subspaceRank (T ⊓ (A j ⊓ S')) := by
    intro T
    have e := hsplit (T ⊓ A j)
    have m := subspace_rank_modular (T ⊓ A j ⊓ S) (T ⊓ A j ⊓ S')
    rw [← e, (eq_bot_iff.2 (le_trans (inf_le_inf inf_le_right inf_le_right) hSourceSubspaceLe.le)), subspace_rank_bot, add_zero] at m
    grind
  have key i : (A j ⊓ S') ⊓ Function.update A j (A j ⊓ S) i = ⊥ := by
    by_cases hi : i = j
    · subst i
      rw [Function.update_self]
      exact eq_bot_iff.2 ((inf_le_inf inf_le_right inf_le_right).trans (by grind))
    · exact eq_bot_iff.2 ((inf_le_inf inf_le_left (hle i)).trans (hd _ _ (Ne.symm hi)).le)
  refine ⟨cons (A j ⊓ S') (Function.update A j (A j ⊓ S)), ?_, ?_, ?_, ?_⟩
  · simp only [forall_fin_succ, cons_zero, cons_succ]
    exact ⟨is_renaming_fixed_subspace_inf (hf j) hS', fun i ↦ by
      by_cases hi : i = j <;> simp [hi, hf, is_renaming_fixed_subspace_inf (hf j) hS]⟩
  · simp only [forall_fin_succ, cons_zero, cons_succ]
    exact ⟨by grind, fun i ↦ by by_cases hi : i = j <;> simp [hi, h1, hb]⟩
  · intro T
    have e := hs T
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hlg T] at e
    simp only [sum_univ_succ, cons_zero, cons_succ]
    simp_rw [Function.apply_update (fun _ U ↦ subspaceRank (T ⊓ U))]
    rw [Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
    linarith
  · let B : Fin (k + 1) → h.W.M.Sub Unit := cons (A j ⊓ S') (Function.update A j (A j ⊓ S))
    change Pairwise (fun i l ↦ B i ⊓ B l = ⊥)
    simp only [pairwise_fin_succ_iff, B, cons_zero, cons_succ]
    exact ⟨fun i ↦ by rw [inf_comm, key], key, fun i l hn ↦
      eq_bot_iff.2 ((inf_le_inf (hle i) (hle l)).trans (hd _ _ hn).le)⟩

open Nat Fintype in
/-- The fixed unit subspaces admit a decomposition into atoms with at most as many components as the basis cardinality. -/
theorem exists_fixed_atom_decomposition : ∃ k ≤ card h.D, ∃ A : Fin k → h.W.M.Sub Unit, h.IsFixedAtomDecomposition k A := by
  classical
  let P := fun k ↦ ∃ A : Fin k → h.W.M.Sub Unit, h.IsFixedSubspaceDecomposition k A
  obtain ⟨A, hA⟩ := findGreatest_spec (P := P) (card_pos_iff.2 h.b.index_nonempty) (by
    refine ⟨fun _ ↦ ⊤, fun _ g ↦ map_top _, fun _ e ↦ ?_, fun T ↦ by simp, ?_⟩
    · simpa [e, RankedSubspaceSystem.subspace_rank_bot] using h.field_unit_top_rank_eq_one
    simp)
  refine ⟨_, findGreatest_le _, A, ⟨hA, fun S hS j ↦ ?_⟩⟩
  by_contra hc
  push_neg at hc
  obtain ⟨B, hB⟩ := h.exists_fixed_decomposition_refinement hA j S hS hc.1 hc.2
  have := le_findGreatest (P := P)
    (h.fixed_decomposition_card_le_basis_card hB) ⟨B, hB⟩
  omega

/-- A renaming-invariant filtration pairing to zero with every fixed atom is zero. -/
theorem fixed_eq_zero_of_atom_pairings_zero {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.IsFixedAtomDecomposition k A) (p : h.W.M.F) (hp : IsGloballyDigitFixed p)
    (h0 : ∀ j, conePairing p (ValuedFiltration.unitStep (A j)) = 0) : p = 0 := by
  have pos (q : h.W.M.F) (hq : IsGloballyDigitFixed q)
      (e : ∀ j, conePairing q (ValuedFiltration.unitStep (A j)) = 0) a (ha : 0 < a) :
      q.step a = ⊥ := by
    have meet j : q.step a ⊓ A j = ⊥ := by
      rw [inf_comm]
      rcases hA.atom _ (h.fixed_filtration_step_renaming_fixed q hq a) j with hz | hz
      · exact hz
      exfalso
      let f (b : ℝ) := val (A j ⊓ q.step b) - if b ≤ 0 then val (A j) else 0
      have hq' b (hb : b ≤ a) : A j ⊓ q.step b = A j :=
        inf_eq_left.2 ((inf_eq_left.1 hz).trans (q.anti hb))
      have hf : 0 ≤ f := fun b ↦ by
        by_cases hb : b ≤ 0
        · simp [f, hb, hq' b (hb.trans ha.le)]
        · simpa [f, hb, RankedSubspaceSystem.lattice_val_eq_subspace_rank] using
            RankedSubspaceSystem.subspace_rank_nonneg (A j ⊓ q.step b)
      have hs : Set.Ioc 0 a ⊆ Function.support f := fun b hb ↦ by
        simpa [f, not_le.mpr hb.1, hq' b hb.2, RankedSubspaceSystem.lattice_val_eq_subspace_rank] using
          (h.field_unit_rank_pos_of_ne_bot _ (hA.ne_bot j)).ne'
      have hm : 0 < MeasureTheory.volume (Set.Ioc 0 a) := by simp [ha]
      have hi := (MeasureTheory.integral_pos_iff_support_of_nonneg hf
        (ValuedFiltration.integrable_centered_val_inf_step (A j) q)).2 (hm.trans_le (MeasureTheory.measure_mono hs))
      change 0 < ∫ b, val (A j ⊓ q.step b) - (if b ≤ 0 then val (A j) else 0) at hi
      rw [← ValuedFiltration.pairing_unit_step_eq_integral_val_inf, cone_pairing_comm, e j] at hi
      exact hi.false
    have hr := hA.sum (q.step a)
    simp [meet, RankedSubspaceSystem.subspace_rank_bot] at hr
    by_contra hn
    exact (h.field_unit_rank_pos_of_ne_bot _ hn).ne hr
  obtain ⟨p', hp', hc, e⟩ := h.exists_invariant_box_antipode p hp
  have hpos := pos p' hp' (fun j ↦ by
    simpa only [cone_pairing_comm _ p, h0 j, zero_add, cone_pairing_comm _ p'] using e (ValuedFiltration.unitStep (A j)))
  have hneg a (ha : a < 0) : p.step a = ⊤ := by
    obtain ⟨b, ⟨hab, hb⟩, hl⟩ := exists_slope_nonatom_in_Ioo p a 0 ha
    have hb' := (hc.isCompl_steps_of_atomless_level hl).sup_eq_top
    rw [hpos _ (neg_pos.mpr hb), sup_bot_eq] at hb'
    exact top_unique (hb' ▸ p.anti hab.le)
  apply ValuedFiltration.ext
  funext a
  rw [ValuedFiltration.zero_filtration_step]
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · simp [ha.le, hneg a ha]
  · rw [if_pos le_rfl, p.left 0]
    simpa only [iInf_eq_top, Set.mem_Iio] using hneg
  · simp [not_le.mpr ha, pos p hp h0 a ha]

open ValuedFiltration RankedSubspaceSystem in
/-- Pairings against fixed atoms detect orthogonality, are additive under convolution, and are bounded in absolute value by the invariant projection norm. -/
theorem fixed_atom_pairing_properties {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.IsFixedAtomDecomposition k A) (x y : h.W.M.F) :
    (IsNonpositiveOnFixedPoints x ↔ ∀ j, conePairing x (unitStep (A j)) = 0) ∧
      (∀ j, conePairing (x ⊞₂ y) (unitStep (A j)) = conePairing x (unitStep (A j)) + conePairing y (unitStep (A j))) ∧
      ∀ j, |conePairing x (unitStep (A j))| ≤ radialNorm (projGloballyFixed x) := by
  have hf j := (h.fixed_subspace_iff_step_filtration_fixed _).1 (hA.fixed j)
  refine ⟨⟨fun hx j ↦ (h.nonpositive_on_fixed_iff_proj_eq_zero x).1 hx _ (hf j), fun e p hp' ↦ ?_⟩,
    fun j ↦ (h.box_pairing_assoc_dist_of_fixed _ (hf j) x y).1, fun j ↦ ?_⟩
  · have ez := h.fixed_eq_zero_of_atom_pairings_zero hA _ (h.invariant_projection_is_fixed x) fun j ↦
      (h.pairing_fixed_eq_projection_pairing x _ (hf j)).symm.trans (e j)
    rw [h.pairing_fixed_eq_projection_pairing x p hp', ez, cone_pairing_zero_left]
  · rw [h.pairing_fixed_eq_projection_pairing x _ (hf j)]
    refine (abs_cone_pairing_le_mul_norm _ _).trans ?_
    apply mul_le_of_le_one_right (radial_norm_nonneg _)
    have e : radialNorm (unitStep (A j) : h.W.M.F) ^ 2 ≤ 1 := by
      rw [radial_norm_unit_step_sq, lattice_val_eq_subspace_rank, ← h.field_unit_top_rank_eq_one]
      exact subspace_rank_mono le_top
    nlinarith

end Ext

end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field

namespace NearIdentityMatrices

open Finset in
/-- The coordinate change under multiplication by a near-identity matrix is at most one tenth of the vector norm. -/
theorem abs_mul_vec_change_le_tenth {k : ℕ} (N : Matrix (Fin k) (Fin k) ℝ)
    (hN : ∀ i, ∑ j, |N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤ 1 / 10) (v w : Fin k → ℝ)
    (statusFlagWeight : ∀ i, ∑ j, N i j * v j = w i) (i : Fin k) : |v i - w i| ≤ ‖v‖ / 10 := by
  have e : ∑ j, (N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j) * v j = w i - v i := by
    simp [sub_mul, sum_sub_distrib, statusFlagWeight, Matrix.one_apply]
  rw [abs_sub_comm, ← e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul]
  calc
    _ ≤ ∑ j, |N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j| * ‖v‖ := by
      gcongr with j
      simpa using norm_le_pi_norm v j
    _ ≤ _ := by rw [← sum_mul, div_eq_inv_mul]; gcongr; simpa using hN i

open Matrix in
theorem exists_invariant_degree_on_classes {k : ℕ} (N : Matrix (Fin k) (Fin k) ℝ)
    (hN : ∀ i, ∑ j, |N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤ 1 / 10) (b : Fin k → ℝ) {B} (hB0 : 0 ≤ B)
    (hB : ∀ i, |b i| ≤ B) :
    ∃ c : Fin k → ℝ, (∀ i, ∑ j, N i j * c j = -b i + 2 * B) ∧ ∀ j, 0 ≤ c j ∧ c j ≤ 4 * B := by
  have hdet : N.det ≠ 0 := det_ne_zero_of_sum_row_lt_diag fun i ↦ by
    have e := hN i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at e
    have he (j) (hj : j ∈ Finset.univ.erase i) :
        |N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j| = ‖N i j‖ := by
      simp [(Finset.ne_of_mem_erase hj).symm, Real.norm_eq_abs]
    rw [Finset.sum_congr rfl he, Matrix.one_apply_eq] at e
    rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (1 : ℝ) (N i i), abs_sub_comm 1 (N i i), abs_one (α := ℝ)]
  obtain ⟨c, hc⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 hdet.isUnit)
    (fun i ↦ -b i + 2 * B)
  have hCoordinateFormula := congrFun hc
  change ∀ i, ∑ j, N i j * c j = -b i + 2 * B at hCoordinateFormula
  have hd := abs_mul_vec_change_le_tenth N hN c _ hCoordinateFormula
  have hnorm : ‖c‖ ≤ 10 * B / 3 := by
    have h1 : ‖c‖ ≤ 3 * B + ‖c‖ / 10 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
      rw [Real.norm_eq_abs]
      grind
    linarith
  refine ⟨c, hCoordinateFormula, fun j ↦ ?_⟩
  grind
end NearIdentityMatrices

open Shukta Shukta.DigitFiltrations MetricCone

namespace RecursiveStepGeneration

variable {X} [NormalizedCompleteValuedLattice X]

open ValuedFiltration in
theorem range_smul_step_filtration_subset (c : ℝ≥0) (S : X) :
    Set.range (c • unitStep S).step ⊆ insert ⊤ (insert ⊥ {S}) := by
  rintro _ ⟨b, rfl⟩
  by_cases hc : c = 0
  · rw [hc, smul_eq_act_on_filtration, scale_filtration_zero, ← ultralimit_cone_smul_compat, zero_filtration_step]
    aesop
  · rw [smul_filtration_step hc, step_unit_step]
    grind

end RecursiveStepGeneration

namespace FiniteBoxStepSets
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

open Set ValuedFiltration in
/-- A finite family of generated subspaces has a common finite generated step set for convolutions of all its nonnegative scaled step filtrations. -/
theorem exists_finite_generated_box_step_set {k : ℕ} (T : Fin k → h.W.M.Sub Unit) (hT : ∀ j, h.W.IsGeneratedSubspace (T j)) :
    ∃ F : Finset (h.W.M.Sub Unit), (∀ U ∈ F, h.W.IsGeneratedSubspace U) ∧
      ∀ (c : Fin k → ℝ≥0) (a : ℝ), (finsetBoxFold Finset.univ fun j ↦ c j • unitStep (T j)).step a ∈ F := by
  classical
  have top := SubspaceSystem.IsGeneratedSubspace.gen h.W.top_mem_generating_filtration_steps
  have bot : h.W.IsGeneratedSubspace ⊥ := SubspaceSystem.IsGeneratedSubspace.bot Unit
  have aux (l : List (Fin k)) : ∃ F : Set (h.W.M.Sub Unit), F.Finite ∧
      (∀ U ∈ F, h.W.IsGeneratedSubspace U) ∧
      ∀ (c : Fin k → ℝ≥0) (a : ℝ), ((l.map fun j ↦ c j • unitStep (T j)).foldr (· ⊞₂ ·) 0).step a ∈ F := by
    induction l with
    | nil =>
      refine ⟨{⊤, ⊥}, (finite_singleton _).insert _, ?_, fun c a ↦ ?_⟩
      · aesop
      · rw [List.map_nil, List.foldr_nil, zero_filtration_step]
        grind
    | cons j l ih =>
      obtain ⟨F, hF, hgen, hstep⟩ := ih
      let E := image2 (· ⊓ ·) ({⊤, ⊥, T j} : Set (h.W.M.Sub Unit)) F
      have hE : E.Finite := (((finite_singleton _).insert _).insert _).image2 _ hF
      refine ⟨sInf '' 𝒫 (sSup '' 𝒫 E), (hE.powerset.image _).powerset.image _, ?_, fun c a ↦ ?_⟩
      · rintro _ ⟨U, hU, rfl⟩
        refine RankedSubspaceSystem.isGeneratedSubspace_sInf_finite ((hE.powerset.image sSup).subset hU) ?_
        rintro _ hy
        obtain ⟨V, hV, rfl⟩ := hU hy
        refine RankedSubspaceSystem.isGeneratedSubspace_sSup_finite (hE.subset hV) ?_
        intro _ hx
        obtain ⟨S, hS, B, hB, rfl⟩ := hV hx
        exact SubspaceSystem.IsGeneratedSubspace.inf (by rcases hS with rfl | rfl | rfl <;> first | assumption | aesop) (hgen _ hB)
      · let x : h.W.M.F := c j • unitStep (T j)
        let y : h.W.M.F := (l.map fun j ↦ c j • unitStep (T j)).foldr (· ⊞₂ ·) 0
        exact image_mono (powerset_mono.2 (image_mono (powerset_mono.2 (image2_subset (RecursiveStepGeneration.range_smul_step_filtration_subset (c j) (T j)) (by
          rintro _ ⟨b, rfl⟩
          exact hstep c b)))))
          (box_step_mem_inf_sup_step_meets x y a)
  obtain ⟨F, hF, hgen, hstep⟩ := aux Finset.univ.toList
  exact ⟨hF.toFinset, fun U hU ↦ hgen U (by simp_all), fun c a ↦ by aesop⟩

end FiniteBoxStepSets

namespace NonnegativeSlopeSupport
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

def IsBoundedStepSequence {M : Type*} [NormalizedCompleteValuedLattice M] (x : ValuedFiltration M) A :=
  (∀ a ≤ 0, x.step a = ⊤) ∧ ∀ a, A < a → x.step a = ⊥

open ValuedFiltration in
theorem nonnegative_slope_support_smul_step {M : Type*} [NormalizedCompleteValuedLattice M] (c : ℝ≥0) (T : M) :
    IsBoundedStepSequence (c • unitStep T) (c : ℝ) := by
  rcases eq_zero_or_pos c with rfl | hc
  · simp +contextual [IsBoundedStepSequence, zero_filtration_step]
  exact ⟨fun a ha ↦ by
    rw [smul_filtration_step hc.ne']
    exact unit_step_eq_top_of_nonpos T (div_nonpos_of_nonpos_of_nonneg ha c.2),
    fun a ha ↦ by
      rw [smul_filtration_step hc.ne']
      exact unit_step_eq_bot_of_one_lt T ((one_lt_div (by exact_mod_cast hc)).2 ha)⟩

open List ValuedFiltration in
theorem nonnegative_slope_support_fold_box {M : Type*} [NormalizedCompleteValuedLattice M] {ι : Type} (u : ι → ValuedFiltration M) (r : ι → ℝ)
    (hu : ∀ j, IsBoundedStepSequence (u j) (r j)) (l : List ι) :
    IsBoundedStepSequence ((l.map u).foldr (· ⊞₂ ·) 0) (l.map r).sum := by
  have nonnegative_slope_support_box [NormalizedCompleteValuedLattice M] {x y : ValuedFiltration M} {A B : ℝ} (hx : IsBoundedStepSequence x A) (hy : IsBoundedStepSequence y B) : IsBoundedStepSequence (x ⊞₂ y) (A + B) := by
    refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · apply top_unique
      simpa [hx.1 c hc, hy.1 0 le_rfl] using step_inf_le_box_step_add x y c 0
    · rw [filtration_box_step]
      refine le_antisymm ?_ bot_le
      refine le_trans (iInf₂_le ((A + B + c) / 2) (by
        grind)) (iSup_le fun a ↦ ?_)
      by_cases ha : A < a
      · rw [hx.2 a ha, bot_inf_eq]
      · rw [hy.2 _ (by linarith), inf_bot_eq]
  induction l with
  | nil => simp +contextual [IsBoundedStepSequence, zero_filtration_step]
  | cons j l ih =>
    simp_all

open Finset ValuedFiltration in
/-- The convolution of nonnegative scaled step filtrations has slopes between zero and the sum of the scales. -/
theorem scaled_step_box_support_bounds {k : ℕ} (T : Fin k → h.W.M.Sub Unit) (c : Fin k → ℝ≥0) :
    (∀ a ≤ 0, (finsetBoxFold univ fun j ↦ c j • unitStep (T j)).step a = ⊤) ∧
      ∀ a, ∑ j, (c j : ℝ) < a → (finsetBoxFold univ fun j ↦ c j • unitStep (T j)).step a = ⊥ := by
  have key := nonnegative_slope_support_fold_box (fun j ↦ c j • unitStep (T j)) (fun j ↦ (c j : ℝ))
    (fun j ↦ nonnegative_slope_support_smul_step (c j) (T j)) (univ : Finset (Fin k)).toList
  aesop

end NonnegativeSlopeSupport

namespace StepDegreeBounds
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

open MeasureTheory Set in
/-- The degree is at most twice the slope radius times a uniform bound on the negative degrees of its steps. -/
theorem filtration_degree_le_width_mul_bound (y : h.W.M.F) (hy : h.IsFinitelyGeneratedFiltration y) {R c} (hR : 0 ≤ R) (hc : 0 ≤ c)
    (hyR : HasBoundedSlopeRange y R) (hWitnessQuantitativeBound : ∀ a, -h.normalizedLevelObjective (y.step a) ≤ c) : h.numberFieldFiltrationDegree y ≤ 2 * R * c := by
  have key a : -h.normalizedLevelObjective (y.step a) ≤ (Icc (-R) R).indicator (fun _ ↦ c) a := by
    by_cases hl : a < -R
    · have ht := top_unique (hyR.1 ▸ y.anti hl.le)
      simp [ht, h.field_degree_top_eq_zero, not_le.mpr hl]
    by_cases hr : R < a
    · simp [hyR.2 a hr, h.field_degree_bot_eq_zero, not_le.mpr hr]
    simpa [not_lt.mp hl, not_lt.mp hr] using hWitnessQuantitativeBound a
  rw [numberFieldFiltrationDegree, ← integral_neg]
  calc
    _ ≤ _ := integral_mono (h.integrable_field_degree_steps hy).neg
      ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc) key
    _ = _ := by rw [integral_indicator_const _ measurableSet_Icc]
                simp only [Real.volume_real_Icc_of_le (by linarith : -R ≤ R), smul_eq_mul]
                ring

end StepDegreeBounds

namespace OrthogonalizationSupports
open Shukta

theorem generated_subspace_mono_generators {R : Type} [CommRing R] {M : SubspaceSystem R} {U V : Set (M.Sub Unit)} (hUV : U ⊆ V) {ι : Type}
    [Fintype ι] {S} (hS : SubspaceSystem.IsGeneratedSubspace U ι S) : SubspaceSystem.IsGeneratedSubspace V ι S := by
  simpa using (SubspaceSystem.Hom.identityHom M).mapGeneratedSubspace (𝒱 := V)
    (fun _ hu ↦ .gen (hUV hu)) hS

theorem map_finset_box_eq_sum_of_additive {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] (f : X → ℝ) (h0 : f 0 = 0)
    (hAdditivityLaw : ∀ x y, f (x ⊞₂ y) = f x + f y) {σ : Type} (s : Finset σ) (u : σ → X) :
    f (finsetBoxFold s u) = ∑ i ∈ s, f (u i) :=
  relation_finset_box_fold (r := fun x a ↦ f x = a) h0 (by
    intro x a y b hx hy
    rw [hAdditivityLaw, hx, hy]) (fun _ _ ↦ rfl)

end OrthogonalizationSupports

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

open ValuedFiltration Finset in
/-- A centered filtration admits a finitely generated, disjointly supported correction whose convolution is orthogonal and whose slopes and degree are controlled. -/
theorem exists_disjoint_orthogonalizing_box : ∃ c : ℝ, ∀ (x : h.W.M.F) (I₀ : Finset RichIndex), x.slopeMoment = 0 →
    ∃ (φ : h.W.M.F) (J : Finset RichIndex), h.IsFinitelyGeneratedFiltration φ ∧ φ.slopeMoment = 0 ∧ IsFixedOffCoordinates J φ ∧ Disjoint J I₀ ∧
      HasBoundedSlopeRange φ (8 * (Fintype.card h.D : ℝ) ^ 2 * radialNorm (projGloballyFixed x)) ∧ IsNonpositiveOnFixedPoints (x ⊞₂ φ) ∧
      h.numberFieldFiltrationDegree φ ≤ c * radialNorm (projGloballyFixed x) := by
  have sum_fixed_atom_pairings_eq_mean {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.IsFixedAtomDecomposition k A) (x : h.W.M.F) : ∑ j, conePairing x (unitStep (A j)) = x.slopeMoment := by
    simp_rw [cone_pairing_comm x, FiltrationPairingTheory.pairing_unit_step_eq_integral_val_inf]
    rw [← MeasureTheory.integral_finsetSum _ (fun j _ ↦ FiltrationPairingTheory.integrable_centered_val_inf_step (A j) x),
      ← FiltrationPairingTheory.pairing_unit_step_top_eq_moment x, FiltrationPairingTheory.pairing_unit_step_eq_integral_val_inf]
    congr 1
    funext a
    have e (S : h.W.M.Sub Unit) : ∑ j, val (A j ⊓ S) = val S := by
      simpa only [inf_comm S, RankedSubspaceSystem.lattice_val_eq_subspace_rank] using hA.sum S
    simp only [sum_sub_distrib, sum_ite_irrel, sum_const_zero, e, (by simpa only [inf_top_eq] using e ⊤), top_inf_eq]
  classical
  have hDerivedBoundOrVanishing : (1 : ℝ) ≤ Fintype.card h.D := by exact_mod_cast h.basis_card_cast_pos
  generalize hd : (Fintype.card h.D : ℝ) = d at hDerivedBoundOrVanishing ⊢
  have hDenominatorCondition : (0 : ℝ) < d := by linarith
  obtain ⟨k, hk, A, hA⟩ := h.exists_fixed_atom_decomposition
  have hk' : (k : ℝ) ≤ d := by aesop
  have sum_le (f : Fin k → ℝ) {a : ℝ} (ha : 0 ≤ a) (hf : ∀ i, f i ≤ a) :
      ∑ i, f i ≤ d * a := by
    have e := sum_le_card_nsmul univ f a fun i _ ↦ hf i
    simp [nsmul_eq_mul] at e
    exact e.trans (mul_le_mul_of_nonneg_right hk' ha)
  have hε : 0 < 1 / (10 * d ^ 2) := by positivity
  choose T hT hDist using fun j ↦ h.dense Unit (A j) _ hε
  choose J hJ using fun j ↦ exists_finite_support_of_generated (W := h.W) (hT j)
  let combinedAtomSupport := univ.biUnion J
  have hBlockRealization := fun j ↦
    OrthogonalizationSupports.generated_subspace_mono_generators
      (generating_steps_mono_support (subset_biUnion_of_mem J (mem_univ j))) (hJ j)
  obtain ⟨F, hFiniteStepFamilyGenerated, hF⟩ := FiniteBoxStepSets.exists_finite_generated_box_step_set h T hT
  let c' : ℝ := ∑ U ∈ F, |h.normalizedLevelObjective U|
  have hDegreeMajorantNonneg : 0 ≤ c' := by positivity
  have hFiniteStepNegativeDegreeLe : ∀ U ∈ F, -h.normalizedLevelObjective U ≤ c' := fun U hU ↦
    (neg_le_abs _).trans (single_le_sum (f := fun U ↦ |h.normalizedLevelObjective U|) (fun _ _ ↦ abs_nonneg _) hU)
  refine ⟨16 * d ^ 2 * c', fun x I₀ hx ↦ ?_⟩
  let θ := radialNorm (projGloballyFixed x)
  have hParameterPositive : 0 ≤ θ := dist_nonneg
  have hlg : ∀ i, 1 / d ≤ val (A i) := fun i ↦ by
    rw [RankedSubspaceSystem.lattice_val_eq_subspace_rank, ← hd]
    exact h.fixed_nonbot_rank_ge_inv_basis_card _ (hA.fixed i) (hA.ne_bot i)
  have hAtomValuationPos := fun i ↦ lt_of_lt_of_le (by positivity) (hlg i)
  have hAtomValMulDegreeGeOne := fun i ↦ (div_le_iff₀ hDenominatorCondition).1 (hlg i)
  have hLinearFormulaBound : ∀ i, |conePairing x (unitStep (A i))| ≤ θ := fun i ↦ (h.fixed_atom_pairing_properties hA x x).2.2 i
  have divide_le_mul (i : Fin k) {v r : ℝ} (hv : v ≤ r) (hr : 0 ≤ r) : v / val (A i) ≤ d * r :=
    (div_le_iff₀ (hAtomValuationPos i)).2 (by
      nlinarith only [hv, mul_le_mul_of_nonneg_right (hAtomValMulDegreeGeOne i) hr])
  have hb (i : Fin k) : |conePairing x (unitStep (A i)) / val (A i)| ≤ d * θ := by
    rw [abs_div, abs_of_pos (hAtomValuationPos i)]
    simp_all
  let N : Matrix (Fin k) (Fin k) ℝ := fun i j ↦ val (T j ⊓ A i) / val (A i)
  have hAtomMatrixRowErrorLe i : ∑ j, |N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤ 1 / 10 := by
    refine (sum_le _ (a := d * (1 / (10 * d ^ 2))) (by positivity) fun j ↦ ?_).trans_eq (by field_simp)
    have hi := hAtomValuationPos i
    have diag : val (A j ⊓ A i) / val (A i) = (1 : Matrix (Fin k) (Fin k) ℝ) i j := by
      by_cases hij : i = j
      · subst j
        simp [hi.ne']
      · rw [Matrix.one_apply, if_neg hij, hA.disjoint_base_supports j i (Ne.symm hij),
          NormalizedCompleteValuedLattice.val_bot, zero_div]
    dsimp [N]
    rw [← diag, ← sub_div, abs_div, abs_of_pos hi]
    refine divide_le_mul i ((ContinuousValuedLattice.abs_val_sub_val_le_valuation_distance _ _).trans
      ((ContinuousValuedLattice.valuation_distance_inf_inf_le _ _ _).trans ?_)) hε.le
    simpa only [ContinuousValuedLattice.valuation_distance_comm] using (hDist j).le
  obtain ⟨c, hCorrectionLinearSystem, hc⟩ := NearIdentityMatrices.exists_invariant_degree_on_classes _ hAtomMatrixRowErrorLe
    (fun i ↦ conePairing x (unitStep (A i)) / val (A i)) (mul_nonneg hDenominatorCondition.le hParameterPositive) hb
  set cc : Fin k → ℝ≥0 := fun j ↦ ⟨c j, (hc j).1⟩ with hcc
  have hNNRealCoeffCast : ∀ j, (cc j : ℝ) = c j := fun j ↦ rfl
  set correctionFiltration : h.W.M.F := finsetBoxFold univ fun j ↦ cc j • unitStep (T j) with hCorrectionFiltrationDef
  have hCorrectionPairingBounds : ∀ i, conePairing correctionFiltration (unitStep (A i)) = -conePairing x (unitStep (A i)) + 2 * (d * θ) * val (A i) := by
    intro i
    rw [hCorrectionFiltrationDef, OrthogonalizationSupports.map_finset_box_eq_sum_of_additive (fun y ↦ conePairing y (unitStep (A i))) (cone_pairing_zero_left _)
      (fun y z ↦ (h.fixed_atom_pairing_properties hA y z).2.1 i)]
    have hi := congrArg (val (A i) * ·) (hCorrectionLinearSystem i)
    simp only [N, mul_sum, ← mul_assoc, mul_add, mul_neg, mul_div_cancel₀ _ (hAtomValuationPos i).ne'] at hi
    simp only [cone_pairing_smul_left, pairing_unit_step_unit_step, hNNRealCoeffCast, mul_comm] at hi ⊢
    linear_combination hi
  have hAtomMassOrLocalPairingFormula : ∑ i, val (A i) = 1 := by
    simpa only [RankedSubspaceSystem.lattice_val_eq_subspace_rank, top_inf_eq, h.field_unit_top_rank_eq_one] using hA.sum ⊤
  have hμ : correctionFiltration.slopeMoment = 2 * (d * θ) := by
    rw [← sum_fixed_atom_pairings_eq_mean hA correctionFiltration]
    simp only [hCorrectionPairingBounds, sum_add_distrib, sum_neg_distrib, ← mul_sum, hAtomMassOrLocalPairingFormula,
      sum_fixed_atom_pairings_eq_mean hA x, hx]
    ring
  have hCorrectionScaleSumLe : ∑ j, (cc j : ℝ) ≤ 4 * d ^ 2 * θ :=
    (sum_le _ (by positivity) (fun j ↦ (hc j).2)).trans_eq (by ring)
  obtain ⟨hr0, hr1⟩ := NonnegativeSlopeSupport.scaled_step_box_support_bounds h T cc
  have hCorrectionFinitelyGenerated : h.IsFinitelyGeneratedFiltration correctionFiltration := by
    unfold IsFinitelyGeneratedFiltration
    exact ⟨F.finite_toSet.subset (Set.range_subset_iff.2 (hF cc)), fun a ↦ hFiniteStepFamilyGenerated _ (hF cc a)⟩
  have radius : 0 ≤ ∑ j, (cc j : ℝ) := by positivity
  have hrange : HasBoundedSlopeRange correctionFiltration (∑ j, (cc j : ℝ)) :=
    ⟨hr0 _ (neg_nonpos.mpr radius), hr1⟩
  let U := supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.W.F combinedAtomSupport
  let D := h.W.M.generatedSubspaceClosure U Unit
  have hD : IsClosedValuedSublattice D := is_closed_lattice_generated_unit (W := h.W) U
  have cone : IsBoxCone {y : h.W.M.F | ∀ t, y.step t ∈ D} :=
    ⟨hD.zero_filtration_step, fun c _ hy ↦ hD.smul_filtration_step c hy,
      fun _ hx _ hy ↦ hD.filtration_box_step hx hy⟩
  have hStep (j : Fin k) (t : ℝ) : (unitStep (T j) : h.W.M.F).step t ∈ D := by
    rw [step_unit_step]
    split_ifs
    exacts [hD.top, RankedSubspaceSystem.isGeneratedSubspace_mem_closure (M := h.W.M) (𝒰 := U) (hBlockRealization j), hD.bot]
  have hCenteredCorrectionSupported : IsFixedOffCoordinates combinedAtomSupport correctionFiltration.centerBySlopeMoment :=
    supported_filtration_of_steps fun t ↦
      (cone.finsetBoxFold (s := univ) (u := fun j ↦ cc j • unitStep (T j))
        (fun j _ ↦ hD.smul_filtration_step (cc j) (hStep j))) _
  obtain ⟨g, I', hRenamedSupportDisjoint, hRenamedSupportTransfer⟩ := exists_fresh_digit_block_swap combinedAtomSupport I₀
  have hr := (IsRat.centerBySlopeMoment (h := h) hCorrectionFinitelyGenerated hrange).actOnFiltration g
  refine ⟨g • correctionFiltration.centerBySlopeMoment, I', hr.fin, hr.mean,
    fixed_off_after_swap hCenteredCorrectionSupported hRenamedSupportTransfer, ?_, hr.range.mono ?_, ?_,
    hr.ht.trans ?_⟩
  · simp_all
  · rw [hμ, abs_of_nonneg (by positivity)]
    nlinarith only [hCorrectionScaleSumLe,
      mul_nonneg hParameterPositive (show 0 ≤ 4 * d ^ 2 - 2 * d by nlinarith)]
  · refine (h.fixed_atom_pairing_properties hA (x ⊞₂ g • correctionFiltration.centerBySlopeMoment) x).1.2 fun i ↦ ?_
    have hfix := (h.fixed_subspace_iff_step_filtration_fixed (A i)).1 (hA.fixed i) g
    have hLogarithmicErrorBound := pairing_smul_eq g correctionFiltration.centerBySlopeMoment (unitStep (A i))
    rw [hfix] at hLogarithmicErrorBound
    rw [(h.fixed_atom_pairing_properties hA x (g • correctionFiltration.centerBySlopeMoment)).2.1 i, hLogarithmicErrorBound, centerBySlopeMoment, pairing_translate_left, slope_moment_unit_step, hCorrectionPairingBounds, hμ]
    ring
  · refine (StepDegreeBounds.filtration_degree_le_width_mul_bound h correctionFiltration hCorrectionFinitelyGenerated
      radius hDegreeMajorantNonneg hrange (fun a ↦ hFiniteStepNegativeDegreeLe _ (hF cc a))).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hCorrectionScaleSumLe hDegreeMajorantNonneg]

end Ext

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

open DigitBlock in
/-- A supported filtration splits into an orthogonal component with replicated finite support and a renaming-invariant projection. -/
theorem supported_orthogonal_decomposition {I : Finset RichIndex} {x : h.W.M.F} (hx : IsFixedOffCoordinates I x) :
    h.extensionRules x ∈ {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ (replicatedSupport I).IsFinitelySupportedSubspace y} ∧ IsGloballyDigitFixed (projGloballyFixed x) ∧ x = h.extensionRules x ⊞₂ projGloballyFixed x := by
  obtain ⟨hn, e, _⟩ := h.orthogonal_projection_decomposition x
  refine ⟨⟨hn, ?_⟩, h.invariant_projection_is_fixed x, e⟩
  simpa [IsFinitelySupportedSubspace, replicatedSupport] using
    (h.orthogonal_component_preserves_support x I (fun _ ↦ ())).1 hx

open DigitBlock in
/-- Convolutions on disjoint supports commute across pairs, and their cross pairings are determined by the invariant projections. -/
theorem box_pairing_identities_disjoint_support (I J : Finset RichIndex) (hIJ : Disjoint I J) (x x' u u' : h.W.M.F) (hx : IsFixedOffCoordinates I x)
    (hx' : IsFixedOffCoordinates I x') (hu : IsFixedOffCoordinates J u) (hu' : IsFixedOffCoordinates J u') :
    (x ⊞₂ u) ⊞₂ (x' ⊞₂ u') = (x ⊞₂ x') ⊞₂ (u ⊞₂ u') ∧ conePairing x u = conePairing (projGloballyFixed x) (projGloballyFixed u) ∧
      conePairing (x ⊞₂ u) (x' ⊞₂ u') = conePairing x x' + conePairing u u' + conePairing (projGloballyFixed x) (projGloballyFixed u') + conePairing (projGloballyFixed x') (projGloballyFixed u) := by
  let n := h.extensionRules
  let p : h.W.M.F → h.W.M.F := projGloballyFixed
  obtain ⟨_, boxOrth, smulOrth⟩ := h.replication_bound_smul_box
  let K (A : Finset RichIndex) := {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧
    (replicatedSupport A).IsFinitelySupportedSubspace y}
  have cone (A : Finset RichIndex) : IsBoxCone (K A) := by
    have C := (block_fixed_set_is_closed_cone (X := h.W.M.F) (replicatedSupport A)).1
    exact ⟨⟨fun q _ ↦ by simp, C.zero⟩, fun c y hy ↦ ⟨smulOrth c y hy.1, C.smul c y hy.2⟩,
      fun y hy z hz ↦ ⟨boxOrth y z hy.1 hz.1, C.box y hy.2 z hz.2⟩⟩
  obtain ⟨nx, px, ex⟩ := h.supported_orthogonal_decomposition hx
  obtain ⟨nx', px', ex'⟩ := h.supported_orthogonal_decomposition hx'
  obtain ⟨nu, pu, eu⟩ := h.supported_orthogonal_decomposition hu
  obtain ⟨nu', pu', eu'⟩ := h.supported_orthogonal_decomposition hu'
  haveI := h.extended_filtered_system_is_dense
  have away {y : h.W.M.F} (hy : (replicatedSupport J).IsFinitelySupportedSubspace y) :
      (replicatedSupport I).IsOffDivisor h.W y := by
    have hs : IsFixedOffCoordinates J y := by
      simpa [IsFinitelySupportedSubspace, replicatedSupport] using hy
    simpa [IsOffDivisor, replicatedSupport] using hs.complCoordPartition (W := h.W) hIJ
  obtain ⟨_, orthPair, orthBox⟩ :=
    box_product_identities_of_cone (cone I) (fun _ hy ↦ hy) nx nx' (away nu.2) (away nu'.2)
  have assoc {q : h.W.M.F} (hq : IsGloballyDigitFixed q) (a b : h.W.M.F) :
      (a ⊞₂ b) ⊞₂ q = a ⊞₂ (b ⊞₂ q) := by
    simpa only [cone_box_comm] using (h.box_pairing_assoc_dist_of_fixed q hq b a).2.1.symm
  have rearrange {q r : h.W.M.F} (hq : IsGloballyDigitFixed q) (hr : IsGloballyDigitFixed r) (a b : h.W.M.F) :
      (a ⊞₂ q) ⊞₂ (b ⊞₂ r) = (a ⊞₂ b) ⊞₂ (q ⊞₂ r) := by
    rw [← assoc hr, cone_box_comm (a ⊞₂ q) b, ← assoc hq, cone_box_comm b a, assoc hr]
  have boxFixed := (globally_fixed_is_closed_cone (X := h.W.M.F)).1.box
  have cross := h.pairing_box_orthogonal_fixed_add _ _ _ _ nx.1 nu.1 px pu
  rw [← ex, ← eu, pairing_block_away_eq_zero nx.1 nx.2 (away nu.2), zero_add] at cross
  refine ⟨?_, cross, ?_⟩
  · rw [ex, ex', eu, eu', rearrange px pu, rearrange px' pu',
      rearrange (boxFixed _ px _ pu) (boxFixed _ px' _ pu'), orthBox,
      rearrange px px', rearrange pu pu' (n u) (n u'), rearrange (boxFixed _ px _ px') (boxFixed _ pu _ pu'),
      rearrange pu pu']
  · have pairX := h.pairing_box_orthogonal_fixed_add _ _ _ _ nx.1 nx'.1 px px'
    have pairU := h.pairing_box_orthogonal_fixed_add _ _ _ _ nu.1 nu'.1 pu pu'
    rw [← ex, ← ex'] at pairX
    rw [← eu, ← eu'] at pairU
    conv_lhs => rw [ex, ex', eu, eu', rearrange px pu, rearrange px' pu']
    rw [h.pairing_box_orthogonal_fixed_add _ _ _ _ (boxOrth _ _ nx.1 nu.1)
        (boxOrth _ _ nx'.1 nu'.1) (boxFixed _ px _ pu) (boxFixed _ px' _ pu'), orthPair, pairX, pairU,
      h.pairing_box_fixed_right_add _ pu', (h.box_pairing_assoc_dist_of_fixed _ px' _ _).1,
      (h.box_pairing_assoc_dist_of_fixed _ pu' _ _).1, cone_pairing_comm (p u) (p x')]
    ring

end Ext

open Shukta Shukta.DigitFiltrations

namespace SupportedGridApproximation
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

open ValuedFiltration Real in
/-- A bounded finitely generated filtration admits a nearby grid approximation on the same support with degree at most the original degree. -/
theorem exists_supported_grid_approximation {y : h.W.M.F} {R R' δ : ℝ} {I : Finset RichIndex} (hδ : 0 < δ) (hy : h.IsFinitelyGeneratedFiltration y)
    (hR : HasBoundedSlopeRange y R) (hR' : R + 2 * δ ≤ R') (hI : IsFixedOffCoordinates I y) :
    ∃ w : h.W.M.F, h.IsFinitelyGeneratedFiltration w ∧ IsBoundedGridFiltration w δ R' ∧ IsFixedOffCoordinates I w ∧ h.numberFieldFiltrationDegree w ≤ h.numberFieldFiltrationDegree y ∧ dist w y ≤ 2 * δ := by
  obtain ⟨θ, hθ, hle⟩ := h.filtration_comparison_bound hy hδ
  have hm : totalValuation (h.W.M.Sub Unit) = 1 := h.W.mass
  let v := y.discretizeLevels δ θ hδ
  have hM := grid_filtration_of_round_and_shift hδ
    (⟨fun a ha ↦ top_unique (hR.1 ▸ y.anti ha), hR.2⟩) hθ
  refine ⟨v.translateLevels (-θ), ?_, hM.grid_filtration_radius_mono hR', ?_, ?_, ?_⟩
  · simpa using h.finitely_generated_smul_shift 1 (-θ) (h.finitely_generated_discretize hδ hy)
  · intro g I' hg hd
    have e := hI g I' hg hd
    rw [h.W.smul_eq_act_on_filtration] at e ⊢
    rw [h.W.filtration_action_shift]
    congr 1
    apply ValuedFiltration.ext
    funext a
    simp only [v, h.W.filtration_action_step, step_discretize_levels, ← h.W.filtration_action_step, e]
  · rwa [h.filtration_degree_shift_eq]
  · refine (dist_triangle _ v _).trans ?_
    rw [dist_translate_self_of_total_val_one hm, abs_neg, abs_of_nonneg hθ.1, dist_comm v, two_mul]
    exact add_le_add hθ.2.le (by simpa [hm] using dist_discretize_le_grid_mul_sqrt_val (θ := θ) hδ y)

end SupportedGridApproximation

open Shukta Shukta.DigitFiltrations MetricCone

namespace CenteredRationalApproximation
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem box_degree_le {h : NumberFieldLocalShuktaData L} {C : ℝ}
    (hc : h.HasGridBoxDefectLowerBound C) {y z : h.W.M.F} {δ R : ℝ} (hδ : 0 < δ) (hR : δ ≤ R)
    (hy : h.IsFinitelyGeneratedFiltration y) (hz : h.IsFinitelyGeneratedFiltration z)
    (hy' : IsBoundedGridFiltration y δ R) (hz' : IsBoundedGridFiltration z δ R) :
    h.numberFieldFiltrationDegree (y ⊞₂ z) ≤ h.numberFieldFiltrationDegree y + h.numberFieldFiltrationDegree z +
      C * R * Real.log (2 * R / δ) := by
  let ν : h.PrimeLocalPointFamily := ⟨∅, fun _ ↦ ShiftedLatticeFiltration.o, fun p ↦
    (h.toPlaceEmbedding p).defect_base_pow_eq_zero⟩
  simpa [NumberFieldLocalShuktaData.localPointAdjustedFiltrationDegree, ν] using
    hc y z δ R hδ hR hy hz hy' hz' ν ∅ (by simp)

open ShiftedLatticeFiltration Finset in
/-- A bound on the base degree increase transfers to the adjusted degree with an error controlled by distance and local point mass. -/
theorem adjusted_degree_le_add_dist_mass (h : NumberFieldLocalShuktaData L) ν y y' K (hK : h.numberFieldFiltrationDegree y' ≤ h.numberFieldFiltrationDegree y + K) :
    h.localPointAdjustedFiltrationDegree ν y' ≤ h.localPointAdjustedFiltrationDegree ν y + K + dist y' y * h.weightedLocalPointDistance ν := by
  have abs_slope_sub_le_of_defect_zero p n (hn : (h.toPlaceEmbedding p).integerMatrixDegreeDefect n = 0) : |(h.toPlaceEmbedding p).b y n - (h.toPlaceEmbedding p).b y' n| ≤ dist y y' * dist n o := by
    have key := ((h.toPlaceEmbedding p).centered_lift_metric_and_slope y y').2.2.2.2 n o hn (h.toPlaceEmbedding p).defect_base_pow_eq_zero
    simp [(h.toPlaceEmbedding p).filtration_busemann_slope_at_origin] at key
    exact key.trans (mul_le_mul_of_nonneg_right (ValuedFiltration.centered_dist_le_dist (show totalValuation (h.W.M.Sub Unit) = 1 from h.W.mass) y y') dist_nonneg)
  unfold NumberFieldLocalShuktaData.localPointAdjustedFiltrationDegree NumberFieldLocalShuktaData.weightedLocalPointDistance
  have key : ∑ p ∈ ν.supp, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b y (ν.n p) -
      ∑ p ∈ ν.supp, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b y' (ν.n p) ≤
      dist y' y * ∑ p ∈ ν.supp, h.normalizedPrimeLogWeight p * dist (ν.n p) o := by
    rw [← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun p _ ↦ ?_
    have hb := abs_slope_sub_le_of_defect_zero p (ν.n p) (ν.integerMatrixDegreeDefect p)
    rw [dist_comm y y'] at hb
    rw [← mul_sub, mul_left_comm (dist y' y)]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb)
      (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
  linarith

theorem supported_box_union {h : Ext L} {K K' : Finset RichIndex} {x x' : h.W.M.F} (hx : IsFixedOffCoordinates K x) (hx' : IsFixedOffCoordinates K' x') :
    IsFixedOffCoordinates (K ∪ K') (x ⊞₂ x') :=
  (fixed_off_is_closed_cone (K ∪ K')).1.box _ (hx.mono Finset.subset_union_left) _ (hx'.mono Finset.subset_union_right)


end CenteredRationalApproximation

namespace NumberFieldLocalShuktaData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

/-- Above a fixed field-dependent threshold, the centered rational approximation estimate holds. -/
theorem exists_threshold_centered_approx : ∃ c : ℝ, ∀ fieldConstant ≥ c, h.HasSmallInvariantPartApproximation fieldConstant := by
  classical
  obtain ⟨c0, hc0⟩ := h.toExt.exists_disjoint_orthogonalizing_box
  obtain ⟨localCompleteCAT0Space, hCutoffMem⟩ := h.degreeComparison
  have hd : (1 : ℝ) ≤ Fintype.card h.D := by exact_mod_cast h.basis_card_cast_pos
  set basisRadiusFactor : ℝ := 8 * (Fintype.card h.D : ℝ) ^ 2 with hBasisRadiusFactorDef
  have hBasisRadiusFactorGeEight : 8 ≤ basisRadiusFactor := by nlinarith
  set boundWitness := max localCompleteCAT0Space 0 with hNonnegCostConstantDef
  have hWitnessSecondCondition : 0 ≤ boundWitness := le_max_right _ _
  have hB0 := hCutoffMem boundWitness (le_max_left _ _)
  have hLogLowerBound : 0 < Real.log 2 := by positivity
  set M : ℝ := 1 + Real.log (8 * (basisRadiusFactor + 1)) / Real.log 2 with hThresholdDef
  have hLogScaleEstimate : 0 ≤ Real.log (8 * (basisRadiusFactor + 1)) := by bound
  have hM : 0 ≤ M := by positivity
  set K : ℝ := boundWitness * (basisRadiusFactor + 1) * M + |c0| / Real.log 2 with hGrowthMajorantDef
  have hK : 0 ≤ K := by positivity
  refine ⟨2 * basisRadiusFactor + 3 + K, fun fieldConstant data_const_le_T ↦ ?_⟩
  intro y R B δ I I₀ hy hI hR hδ hδ1
  clear_value basisRadiusFactor boundWitness M K
  have hm : totalValuation (h.W.M.Sub Unit) = 1 := h.W.mass
  have hZeroCondition : 0 ≤ R := by linarith
  set normOrScale := radialNorm (projGloballyFixed y) with hProjectedNormDef
  have hProjectedNormNonneg : 0 ≤ normOrScale := radial_norm_nonneg _
  have hParameterPositive : normOrScale ≤ R := by
    have hz : projGloballyFixed (0 : h.W.M.F) = 0 :=
      (DigitFiltrations.nonpositive_on_fixed_iff_proj_eq_zero _).1 (by simp [IsNonpositiveOnFixedPoints])
    have hp : normOrScale ≤ radialNorm y := by
      simpa [hProjectedNormDef, hz, radialNorm] using EntropyProjection.projected_norm_le_add_dist y 0
    exact hp.trans (SlopeRangeEstimates.radial_norm_le_of_bounded_slopes hm hZeroCondition hy.range)
  obtain ⟨φ, J, hInitialApproximation, hReindexingMeasurability, hConditionalSampleSupport, hIdealNeBot, hRealizationOrInvariance, hN, hInitialDegreeEstimate⟩ := hc0 y I₀ hy.mean
  rw [← hProjectedNormDef] at hRealizationOrInvariance hInitialDegreeEstimate
  set ε := δ / 8 with hApproximationErrorDef
  have hε : 0 < ε := by positivity
  set hRadiusBoundOrEq := (basisRadiusFactor + 1) * R with hBasisErrorRadiusDef
  obtain ⟨yr, hBaseFinitelyGenerated, hBaseGridBounds, hBaseFiltrationSupport, hBaseDegreeEstimate, hBaseApproximationConclusion⟩ :=
    SupportedGridApproximation.exists_supported_grid_approximation h.toExt (R' := hRadiusBoundOrEq) hε hy.fin hy.range (by nlinarith) hI
  obtain ⟨correctionFiltration, hConstructedCorrectionFinitelyGenerated, hCorrectionGridBounds, hCorrectionSupport, hCorrectionDegreeEstimate, hCorrectionConclusion⟩ :=
    SupportedGridApproximation.exists_supported_grid_approximation h.toExt (R' := hRadiusBoundOrEq) hε hInitialApproximation hRealizationOrInvariance (by nlinarith) hConditionalSampleSupport
  have hErrorLeEnlargedRadius : ε ≤ hRadiusBoundOrEq := by nlinarith
  clear_value normOrScale ε hRadiusBoundOrEq
  have hConvolutionClosed := CenteredRationalApproximation.box_degree_le hB0 hε hErrorLeEnlargedRadius
    hBaseFinitelyGenerated hConstructedCorrectionFinitelyGenerated hBaseGridBounds hCorrectionGridBounds
  set z := yr ⊞₂ correctionFiltration with hConstructedFiltrationDef
  have hBoxFinitelyGenerated := h.pairing_add_inner_le_pairing_box hBaseFinitelyGenerated hConstructedCorrectionFinitelyGenerated
  have hBoundedApproximationSupport := HasBoundedSlopeRange.bounded_slope_range_box_same_radius ⟨hBaseGridBounds.2.1, hBaseGridBounds.2.2⟩ ⟨hCorrectionGridBounds.2.1, hCorrectionGridBounds.2.2⟩
  have hr := Ext.IsRat.centerBySlopeMoment (h := h.toExt) (y := z) hBoxFinitelyGenerated hBoundedApproximationSupport
  set x := y ⊞₂ φ with hScalarArgumentDef
  have hxm : x.slopeMoment = 0 := by rw [hScalarArgumentDef, ValuedFiltration.slope_moment_box_add, hy.mean, hReindexingMeasurability, add_zero]
  have hApproximationDistLe : dist z x ≤ 4 * ε := by
    have := dist_box_le_sum_dist yr correctionFiltration y φ
    linarith
  have hMeanAbsBound : |z.slopeMoment| ≤ 4 * ε := by
    simpa only [hxm, sub_zero] using (ValuedFiltration.abs_slope_moment_sub_le_dist hm z x).trans hApproximationDistLe
  have hCenteredApproximationDist := ((DigitFiltrations.centered_dist_le_dist hm z hxm).1).trans hApproximationDistLe
  have hEventualCoordinateEstimate := SlopeRangeEstimates.radial_norm_le_of_bounded_slopes hm (by positivity) hRealizationOrInvariance
  have hdist : dist z.centerBySlopeMoment y ≤ basisRadiusFactor * normOrScale + 4 * ε := by
    have e := dist_triangle z.centerBySlopeMoment x y
    rw [dist_comm x y, show x = y ⊞₂ φ from rfl, dist_left_box_eq_radial_norm] at e
    linarith
  have hInvariantProjectionZero := (DigitFiltrations.nonpositive_on_fixed_iff_proj_eq_zero x).1 hN
  have hNonnegativeOrProjectedNorm : radialNorm (projGloballyFixed z.centerBySlopeMoment) ≤ 4 * ε := by
    have := EntropyProjection.projected_norm_le_add_dist z.centerBySlopeMoment x
    rw [hInvariantProjectionZero, radial_norm_zero] at this
    linarith
  set Λ := Real.log (2 * R / δ) with hPenaltyParameterDef
  have hΛ : Real.log 2 ≤ Λ := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hδ]
    linarith
  have hPenaltyNonneg := hLogLowerBound.le.trans hΛ
  clear_value Λ
  have hFirstWitness : Real.log (2 * hRadiusBoundOrEq / ε) = Real.log (8 * (basisRadiusFactor + 1)) + Λ := by
    rw [hBasisErrorRadiusDef, hApproximationErrorDef, hPenaltyParameterDef,
      ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    ring
  have scale (a : ℝ) (ha : 0 ≤ a) : a ≤ a / Real.log 2 * Λ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hLogLowerBound]
    exact mul_le_mul_of_nonneg_left hΛ ha
  have hL : Real.log (2 * hRadiusBoundOrEq / ε) ≤ M * Λ := by
    rw [hThresholdDef, add_mul, one_mul]
    linarith only [hFirstWitness, scale _ hLogScaleEstimate]
  have hLogarithmicCostBound := mul_le_mul_of_nonneg_left hL
    (mul_nonneg hWitnessSecondCondition (hε.le.trans hErrorLeEnlargedRadius))
  rw [hBasisErrorRadiusDef] at hLogarithmicCostBound hConvolutionClosed
  have hCorrectionDegreeBound : h.numberFieldFiltrationDegree correctionFiltration ≤ |c0| / Real.log 2 * (R * Λ) := by
    have h1 : c0 * normOrScale ≤ |c0| * R :=
      by bound
    linarith only [hCorrectionDegreeEstimate, hInitialDegreeEstimate, h1,
      mul_le_mul_of_nonneg_right (scale _ (abs_nonneg c0)) hZeroCondition]
  have hRadiusLogProductNonneg := mul_nonneg hZeroCondition hPenaltyNonneg
  have hConvolutionDegreeLe : h.numberFieldFiltrationDegree z ≤ h.numberFieldFiltrationDegree y + fieldConstant * R * Λ := by
    have e := mul_le_mul_of_nonneg_right (show K ≤ fieldConstant by linarith) hRadiusLogProductNonneg
    rw [hGrowthMajorantDef] at e
    linarith only [hConvolutionClosed, hBaseDegreeEstimate, hCorrectionDegreeBound, hLogarithmicCostBound, e]
  have hcR : (2 * basisRadiusFactor + 3) * R ≤ fieldConstant * R := by bound
  have hWeightedNormBound : basisRadiusFactor * normOrScale ≤ fieldConstant * normOrScale := by bound
  refine ⟨z.centerBySlopeMoment, J, hIdealNeBot, ?_, ?_, ?_, ?_, ?_⟩
  · intro g I' hg hd
    have e := CenteredRationalApproximation.supported_box_union hBaseFiltrationSupport hCorrectionSupport g I' hg hd
    rw [FilteredSubspaceSystem.smul_eq_act_on_filtration] at e ⊢
    simp [z, ValuedFiltration.centerBySlopeMoment, FilteredSubspaceSystem.filtration_action_shift, e]
  · refine hr.mono ?_ ?_
    · linarith only [hMeanAbsBound, hBasisErrorRadiusDef, hApproximationErrorDef, hR, hδ1, hcR]
    · linarith only [hy.ht, hConvolutionDegreeLe]
  · linarith
  · linarith
  · exact fun ν ↦ CenteredRationalApproximation.adjusted_degree_le_add_dist_mass h ν y _ _ (hr.ht.trans hConvolutionDegreeLe)

end NumberFieldLocalShuktaData


end ShuktaAnalysis.Field
end
noncomputable section
namespace ShuktaAnalysis.Field.DegreeLowerBounds

/-- A nonnegative function admits an approximate minimizer with controlled distance from the starting point and a global lower comparison. -/
theorem exists_approx_minimizer_dist_bound {X} [PseudoMetricSpace X] (C : Set X) (f : X → ℝ)
    (hf : ∀ u ∈ C, 0 ≤ f u) {S₀} (hAuxiliaryCardBound : S₀ ∈ C) {B s} (hB : f S₀ ≤ B) (hs : 0 < s) :
    ∃ BucketPayloadArray ∈ C, f BucketPayloadArray ≤ B + 1 ∧ s * dist BucketPayloadArray S₀ ≤ B + 1 ∧ ∀ u ∈ C, f BucketPayloadArray - 1 - s * dist u BucketPayloadArray ≤ f u := by
  let g := fun u ↦ f u + s * dist u S₀
  have lower : BddBelow (g '' C) :=
    ⟨0, Set.forall_mem_image.2 fun u hu ↦ add_nonneg (hf u hu) (mul_nonneg hs.le dist_nonneg)⟩
  have le u (hu : u ∈ C) : sInf (g '' C) ≤ g u := csInf_le lower ⟨u, hu, rfl⟩
  have ne : (g '' C).Nonempty := ⟨_, S₀, hAuxiliaryCardBound, rfl⟩
  obtain ⟨_, ⟨v, hv, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt ne (lt_add_one _)
  have h₀ := le S₀ hAuxiliaryCardBound
  simp [g] at h₀ hlt
  refine ⟨v, hv, ?_, by linarith [hf v hv], fun u hu ↦ ?_⟩
  · linarith [mul_nonneg hs.le (dist_nonneg (x := v) (y := S₀))]
  · have hu' : sInf (g '' C) ≤ f u + s * dist u S₀ := le u hu
    nlinarith [mul_le_mul_of_nonneg_left (dist_triangle u v S₀) hs.le]

end ShuktaAnalysis.Field.DegreeLowerBounds
open scoped BigOperators NumberField NNReal

namespace ShuktaAnalysis.Field.DyadicFiltrationStep
open Shukta Shukta.DigitFiltrations MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Int in
/-- A bounded filtration on an integer multiple of a grid spacing is also on the finer grid. -/
theorem bounded_grid_of_nat_mul_spacing {M : Type} [NormalizedCompleteValuedLattice M] {y : ValuedFiltration M} {δ R} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n)
    (h : IsBoundedGridFiltration y (n * δ) R) : IsBoundedGridFiltration y δ R := by
  refine ⟨fun a ↦ ?_, h.2⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  apply le_antisymm
  · rw [h.1 a]
    apply y.anti
    have hc := (div_le_iff₀ (mul_pos hn' hδ)).1 (le_ceil (a / (n * δ)))
    have he : a / δ ≤ ((n * ⌈a / (n * δ)⌉ : ℤ) : ℝ) := by
      push_cast
      exact (div_le_iff₀ hδ).2 (by linarith)
    have hce : (⌈a / δ⌉ : ℝ) ≤ (n : ℝ) * ⌈a / (n * δ)⌉ := by exact_mod_cast ceil_le.2 he
    simpa only [← mul_assoc, mul_comm δ (n : ℝ)] using mul_le_mul_of_nonneg_left hce hδ.le
  · exact y.anti ((div_le_iff₀ hδ).1 (le_ceil _) |>.trans_eq (mul_comm _ _))

open ValuedFiltration in
/-- Positive scaling multiplies the grid spacing and the slope radius by the same factor. -/
theorem bounded_grid_filtration_smul {M : Type} [NormalizedCompleteValuedLattice M] {y : ValuedFiltration M} {δ R : ℝ} (h : IsBoundedGridFiltration y δ R) {t : ℝ≥0} (ht : 0 < t) :
    IsBoundedGridFiltration (t • y) (t * δ) (t * R) := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  refine ⟨fun a ↦ ?_, ?_, fun a ha ↦ ?_⟩ <;> simp only [smul_filtration_step ht.ne']
  · rw [h.1 (a / t), div_div, mul_assoc, mul_div_cancel_left₀ _ ht'.ne']
  · rw [neg_div, mul_div_cancel_left₀ _ ht'.ne', h.2.1]
  · exact h.2.2 _ ((lt_div_iff₀ ht').2 (by simpa [mul_comm] using ha))

end ShuktaAnalysis.Field.DyadicFiltrationStep

namespace ShuktaAnalysis.Field.DegreeLowerBounds
open Shukta MetricCone CompleteCAT0Space

namespace DyadicIteration
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open FilteredSubspaceSystem in
theorem bounded_grid_of_renaming_action (h : Ext L) g {y : h.W.M.F} {δ R : ℝ} (hy : IsBoundedGridFiltration y δ R) :
    IsBoundedGridFiltration (h.W.actOnFiltration g y) δ R := 
  ⟨fun a ↦ by simp only [filtration_action_step, ← hy.1 a],
    by simp [filtration_action_step, hy.2.1], fun a ha ↦ by simp [filtration_action_step, hy.2.2 a ha]⟩

end DyadicIteration

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

open DigitFiltrations Finset in
theorem two_mul_card_fiber_le_card_add_one : ∃ C : ℝ, 0 ≤ C ∧ ∀ (BucketPayloadArray v : h.W.M.F) (R₁ R₂ δ' : ℝ) (J' K I' : Finset RichIndex),
    h.IsFinitelyGeneratedFiltration BucketPayloadArray → IsBoundedGridFiltration BucketPayloadArray δ' R₁ → IsFixedOffCoordinates J' BucketPayloadArray → h.IsFinitelyGeneratedFiltration v → IsBoundedGridFiltration v δ' R₂ →
    IsFixedOffCoordinates K v → Disjoint K (J' ∪ I') → 0 < δ' → δ' ≤ R₁ + R₂ →
    ∃ (v' : h.W.M.F) (K' : Finset RichIndex), h.IsFinitelyGeneratedFiltration v' ∧ IsBoundedGridFiltration v' (δ' / 2) R₂ ∧ IsFixedOffCoordinates K' v' ∧
      Disjoint K' (J' ∪ I') ∧ projGloballyFixed v' = projGloballyFixed v ∧
      radialNorm v' ^ 2 = (radialNorm v ^ 2 + radialNorm (projGloballyFixed v) ^ 2) / 2 ∧
      h.numberFieldFiltrationDegree (BucketPayloadArray ⊞₂ v') ≤ h.numberFieldFiltrationDegree (BucketPayloadArray ⊞₂ v) + C * (R₁ + R₂) * Real.log (2 * (R₁ + R₂) / δ') := by
  obtain ⟨c, hc⟩ := h.degreeComparison
  let C := max c 0
  have hC := hc C (le_max_left _ _)
  have hC₀ : 0 ≤ C := le_max_right _ _
  refine ⟨C / 2, by positivity, ?_⟩
  intro y v R₁ R₂ δ' J K I hy hyG hyJ hv hvG hvK hKI hδ' hδR
  obtain ⟨g, K', hK', hg⟩ := exists_fresh_digit_block_swap K (J ∪ I)
  let w := g • v
  have hwF : h.IsFinitelyGeneratedFiltration w := h.finitely_generated_act_on_filtration g hv
  have hwG : IsBoundedGridFiltration w δ' R₂ := DyadicIteration.bounded_grid_of_renaming_action h.toExt g hvG
  have hwK := fixed_off_after_swap hvK hg
  have hKK' := (hK'.mono_right subset_union_left).symm
  have hdisj : Disjoint (K ∪ K') (J ∪ I) := disjoint_union_left.2 ⟨hKI, hK'.mono_right subset_union_right⟩
  set u := (1 / 2 : ℝ≥0) • (v ⊞₂ w) with huEq
  have hu : h.IsFinitelyGeneratedFiltration u := by
    simpa [u] using h.finitely_generated_smul_shift (1 / 2 : ℝ≥0) 0 (h.pairing_add_inner_le_pairing_box hv hwF)
  have hp : projGloballyFixed w = projGloballyFixed v := (global_proj_invariant_under_smul g v).1
  have hip : conePairing v w = radialNorm (projGloballyFixed v) ^ 2 := by
    rw [(h.toExt.box_pairing_identities_disjoint_support K K' hKK' v v w w hvK hvK hwK hwK).2.1,
      hp, cone_pairing_self]
  have double (z : h.W.M.F) : z ⊞₂ z = (2 : ℝ≥0) • z := by
    simpa [one_add_one_eq_two] using smul_box_smul_same (1 : ℝ≥0) 1 z
  refine ⟨u, K ∪ K', hu, ?_, (fixed_off_is_closed_cone _).1.smul _ _
    (CenteredRationalApproximation.supported_box_union hvK hwK), hdisj, ?_, ?_, ?_⟩
  · convert DyadicFiltrationStep.bounded_grid_filtration_smul (hvG.box hδ' hwG)
      (t := (1 / 2 : ℝ≥0)) (by norm_num) using 2 <;> push_cast <;> ring
  · rw [huEq, (h.toExt.invariant_projection_box_smul_rename (v ⊞₂ w) v (1 / 2) g).2.2.1,
      (h.toExt.invariant_projection_box_smul_rename v w 0 g).2.1, hp, double, smul_smul]
    norm_num
  · have hw : radialNorm w ^ 2 = radialNorm v ^ 2 := by simpa [w, cone_pairing_self] using pairing_smul_eq g v v
    rw [huEq, radial_norm_smul, mul_pow, radial_norm_sq_box, hw, hip]
    push_cast
    ring
  · set a := y ⊞₂ v with haEq
    have ha : h.IsFinitelyGeneratedFiltration a := h.pairing_add_inner_le_pairing_box hy hv
    have hd := hdisj.symm.mono_left subset_union_left
    have hb : g • a = y ⊞₂ w := by
      rw [haEq, smul_box_eq, hyJ g (K ∪ K') (IsDigitBlockSwap.renaming hg).1 hd]
    have haG := hyG.box hδ' hvG
    have hD := CenteredRationalApproximation.box_degree_le hC hδ' hδR ha
      (h.finitely_generated_act_on_filtration g ha) haG (DyadicIteration.bounded_grid_of_renaming_action h.toExt g haG)
    have e : a ⊞₂ g • a = (2 : ℝ≥0) • (y ⊞₂ u) := by
      rw [hb, haEq, (h.toExt.box_pairing_identities_disjoint_support J (K ∪ K') hd y y v w hyJ hyJ
        (hvK.mono subset_union_left) (hwK.mono subset_union_right)).1, double, smul_box_distrib, huEq, smul_smul]
      norm_num
    rw [← FilteredSubspaceSystem.smul_eq_act_on_filtration, e] at hD
    have hD' : h.numberFieldFiltrationDegree (g • a) = h.numberFieldFiltrationDegree a :=
      h.filtration_degree_renaming_eq g ha
    rw [hD'] at hD
    have hp := h.filtration_degree_smul_shift (2 : ℝ≥0) 0 (y ⊞₂ u)
    simp at hp
    linarith

end ShuktaAnalysis.Field.DegreeLowerBounds
namespace ShuktaAnalysis.Field.DegreeLowerBounds
open Shukta MetricCone CompleteCAT0Space

namespace DyadicIteration
open Shukta.DigitFiltrations
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open ValuedFiltration Int in
/-- Clipping at a grid-aligned cutoff gives a filtration on the same grid with radius bounded by any upper bound for the cutoff. -/
theorem bounded_grid_clip_of_grid_cutoff {L' : Type} [NormalizedCompleteValuedLattice L'] {w : ValuedFiltration L'} {δ R R' : ℝ} (hδ : 0 < δ) (hw : IsBoundedGridFiltration w δ R') (n : ℤ) (A : ℝ≥0)
    (hA : (A : ℝ) = δ * n) (hCutoffOrIndependence : (A : ℝ) ≤ R) : IsBoundedGridFiltration (w.truncateRange A) δ R := by
  have le_grid_point_iff_ceil_le (m : ℤ) a : a ≤ δ * m ↔ δ * ⌈a / δ⌉ ≤ δ * m := by
    rw [mul_le_mul_iff_of_pos_left hδ, cast_le, ceil_le, div_le_iff₀ hδ, mul_comm]
  obtain ⟨h1, -, -⟩ := hw
  have e1 : ∀ a, a ≤ -(A : ℝ) ↔ δ * ⌈a / δ⌉ ≤ -(A : ℝ) := fun a ↦ by
    have e := le_grid_point_iff_ceil_le (-n) a
    simp_all
  refine ⟨fun a ↦ ?_, ?_, fun a ha ↦ ?_⟩
  · rw [step_truncate_range, step_truncate_range]
    grind
  · rw [step_truncate_range, if_pos (by linarith)]
  · rw [step_truncate_range, if_neg (by linarith), if_neg (by linarith)]

open Int in
theorem clip_eq_self_at_grid_floor {L' : Type} [NormalizedCompleteValuedLattice L'] {y : ValuedFiltration L'} {δ R : ℝ} (hδ : 0 < δ) (hy : IsBoundedGridFiltration y δ R) (A : ℝ≥0)
    (hA : (A : ℝ) = ⌊R / δ⌋₊ * δ) : y.truncateRange A = y := by
  apply ValuedFiltration.HasPrimeSupportInClosedInterval.truncate_range_eq_self_of_bounded
  rw [hA]
  exact (hy.grid_filtration_floor_radius hδ).has_bounded_filtration_support

open Real in
/-- A dyadic exponent dominates the squared radius-to-spacing ratio while keeping its logarithmic cost bounded by a squared logarithm. -/
theorem exists_dyadic_exponent_log_bound {R δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hScaledThirdCondition : δ ≤ 1 / 3) : ∃ k : ℕ,
    (R / δ) ^ 2 ≤ 2 ^ k ∧ 0 ≤ log (2 * (2 * R + 1) * 2 ^ k / δ) ∧
    (k : ℝ) * log (2 * (2 * R + 1) * 2 ^ k / δ) ≤ 20 * log (2 * R / δ) ^ 2 := by
  have h6 : 6 ≤ 2 * R / δ := (le_div_iff₀ hδ).2 (by linarith)
  set L := log (2 * R / δ) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, ← log_exp 1]
    exact log_le_log (exp_pos _) (by linarith [exp_one_lt_d9])
  let k := ⌈3 * L⌉₊
  have hk : 2 * L ≤ (k : ℝ) * log 2 := by
    have e := mul_le_mul_of_nonneg_right (Nat.le_ceil (3 * L)) (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    change 3 * L * log 2 ≤ (k : ℝ) * log 2 at e
    nlinarith [log_two_gt_d9]
  have hk' : (k : ℝ) ≤ 4 * L := by
    have e : (k : ℝ) < 3 * L + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hr : 0 < R / δ := by positivity
  refine ⟨k, ?_, ?_, ?_⟩
  · rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
    have : log (R / δ) ≤ L := by rw [hL]; gcongr; linarith
    linarith
  · apply log_nonneg
    rw [le_div_iff₀ hδ]
    have : (1 : ℝ) ≤ 2 ^ k := by bound
    nlinarith
  · have hlog : log (2 * (2 * R + 1) * 2 ^ k / δ) ≤ 5 * L := by
      have he : log (2 * (2 * R + 1) * 2 ^ k / δ) ≤ log (3 * (2 * R / δ) * 2 ^ k) := by
        gcongr
        field_simp
        linarith
      rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity), log_pow, ← hL] at he
      have h3 := log_le_log (show 0 < (3 : ℝ) by norm_num) (show 3 ≤ 2 * R / δ by linarith)
      nlinarith [log_two_lt_d9]
    nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k), mul_le_mul_of_nonneg_right hk' (show 0 ≤ L by linarith)]

end DyadicIteration

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

open DigitFiltrations DyadicIteration in
set_option maxHeartbeats 800000 in
/-- A grid near-minimizer gives a uniform lower degree bound after convolution with a disjointly supported filtration of small invariant norm. -/
theorem degree_box_lower_of_near_minimizer : ∃ C : ℝ, ∀ fieldConstant ≥ C, h.HasStableBoxDegreeApproximation fieldConstant := by
  obtain ⟨c₁, hc₁, step⟩ := two_mul_card_fiber_le_card_add_one h
  refine ⟨5 + 60 * c₁, fun fieldConstant hc ↦ ?_⟩
  intro S₀ R B κ δ J₀ I' hS₀F hS₀G hS₀J hB hIJ₀ hR hB0 hκ hκ1 hδ hδκ
  let s := (B + 3) / κ
  have hs0 : 0 < s := by positivity
  have hs : 3 ≤ s := by dsimp [s]; rw [le_div_iff₀ hκ]; linarith
  have hκs : κ * s = B + 3 := by dsimp [s]; field_simp
  have hinv : κ / (B + 3) = 1 / s := by simp [s]
  obtain ⟨BucketPayloadArray, ⟨hBaseFiniteGeneration, hBaseBoundedGrid, J', hBaseDigitSupport, hJI⟩, hDegree, hDist, hMinimizerCondition⟩ :=
    exists_approx_minimizer_dist_bound
      {u : h.W.M.F | h.IsFinitelyGeneratedFiltration u ∧ IsBoundedGridFiltration u δ (R + 1) ∧ ∃ K : Finset RichIndex, IsFixedOffCoordinates K u ∧ Disjoint K I'}
      h.numberFieldFiltrationDegree (fun u hu ↦ h.number_field_filtration_degree_nonneg hu.1)
      ⟨hS₀F, hS₀G.grid_filtration_radius_mono (by linarith), J₀, hS₀J, hIJ₀.symm⟩ hB hs0
  refine ⟨BucketPayloadArray, hBaseFiniteGeneration, hBaseBoundedGrid, ⟨J', hBaseDigitSupport, hJI⟩,
    by nlinarith, hDegree, fun x hxF hInputFiltrationBound hxI hx₀ ↦ ?_⟩
  have hd' := hinv ▸ hδκ
  have hx0 := hinv ▸ hx₀
  clear_value s
  have hSpacingMulScaleLeOne := (le_div_iff₀ hs0).1 hd'
  have hScaledThirdCondition := hd'.trans (one_div_le_one_div_of_le (by norm_num) hs)
  obtain ⟨g, J, hJ, hex⟩ := exists_fresh_digit_block_swap I' J'
  have hInitialSupportDisjoint : Disjoint J (J' ∪ I') := by grind
  have hBaseFixedByRenaming : h.W.actOnFiltration g BucketPayloadArray = BucketPayloadArray :=
    hBaseDigitSupport g (I' ∪ J) (IsDigitBlockSwap.renaming hex).1
      (Finset.disjoint_union_right.mpr ⟨hJI, (hJ.mono_right Finset.subset_union_right).symm⟩)
  have hIterateFinitelyGenerated := h.finitely_generated_act_on_filtration g hxF
  have hIterateGridBounds := bounded_grid_of_renaming_action h.toExt g hInputFiltrationBound
  have hInitialDigitSupport : IsFixedOffCoordinates J (h.W.actOnFiltration g x) :=
    fixed_off_after_swap hxI hex
  have hReferenceImageEq : h.numberFieldFiltrationDegree (BucketPayloadArray ⊞₂ h.W.actOnFiltration g x) = h.numberFieldFiltrationDegree (BucketPayloadArray ⊞₂ x) := by
    conv_lhs => rw [← hBaseFixedByRenaming, ← FilteredSubspaceSystem.filtration_action_box]
    exact h.filtration_degree_renaming_eq g (h.pairing_add_inner_le_pairing_box hBaseFiniteGeneration hxF)
  have hp : radialNorm (projGloballyFixed (h.W.actOnFiltration g x)) ≤ 1 / s :=
    (global_proj_invariant_under_smul g x).1 ▸ hx0
  generalize h.W.actOnFiltration g x = v₀ at hIterateFinitelyGenerated hIterateGridBounds hInitialDigitSupport hReferenceImageEq hp
  have hv₀ : radialNorm v₀ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (radial_norm_nonneg _)
    (HasBoundedSlopeRange.radial_norm_le_support_radius
      ⟨hIterateGridBounds.2.1, hIterateGridBounds.2.2⟩ h.W.mass).1 _
  obtain ⟨k, hk, hk₀, hProductEstimate⟩ := exists_dyadic_exponent_log_bound hR hδ hScaledThirdCondition
  let a := c₁ * (2 * R + 1)
  let ℓ := Real.log (2 * (2 * R + 1) * 2 ^ k / δ)
  have ha : 0 ≤ a := by positivity
  have iterate (j : ℕ) (hj : j ≤ k) : ∃ (v : h.W.M.F) (K : Finset RichIndex),
      h.IsFinitelyGeneratedFiltration v ∧ IsBoundedGridFiltration v (δ / 2 ^ j) R ∧
      IsFixedOffCoordinates K v ∧ Disjoint K (J' ∪ I') ∧
      projGloballyFixed v = projGloballyFixed v₀ ∧
      radialNorm v ^ 2 ≤ radialNorm (projGloballyFixed v₀) ^ 2 + R ^ 2 / 2 ^ j ∧
      h.numberFieldFiltrationDegree (BucketPayloadArray ⊞₂ v) ≤ h.numberFieldFiltrationDegree (BucketPayloadArray ⊞₂ v₀) + j * a * ℓ := by
    induction j with
    | zero => grind [sq_nonneg]
    | succ j ih =>
      obtain ⟨v, K, hv, hvg, hsupp, hd, hpv, hn, hdeg⟩ := ih (by omega)
      have hp : 0 < δ / 2 ^ j := by positivity
      have hG := DyadicFiltrationStep.bounded_grid_of_nat_mul_spacing hp Nat.one_le_two_pow
        (y := BucketPayloadArray) (R := R + 1) (by
          convert hBaseBoundedGrid using 2
          push_cast
          field_simp)
      obtain ⟨v', K', hF', hM', hL', hD', hReindexedWeightCondition, hn', hParameterLowerBound⟩ :=
        step BucketPayloadArray v (R + 1) R (δ / 2 ^ j) J' K I' hBaseFiniteGeneration hG hBaseDigitSupport
          hv hvg hsupp hd hp ((div_le_self hδ.le (by bound)).trans (by linarith))
      refine ⟨v', K', hF', by rwa [pow_succ, ← div_div], hL', hD',
        hReindexedWeightCondition.trans hpv, ?_, ?_⟩
      · rw [hn', hpv, pow_succ (2 : ℝ) j, ← div_div]
        linarith only [hn]
      · have e : Real.log (2 * (R + 1 + R) / (δ / 2 ^ j)) ≤ ℓ := by
          dsimp [ℓ]
          rw [div_div_eq_mul_div, show R + 1 + R = 2 * R + 1 by ring]
          gcongr <;> first | positivity | omega | norm_num
        push_cast
        nlinarith only [hdeg, hParameterLowerBound, mul_le_mul_of_nonneg_left e ha]
  obtain ⟨smallNormFiltration, KeyCoordinate, hAuxiliaryFiltrationEstimate, hAuxiliaryGridBounds,
      hEncodedKeyBoundOrFormula, hAuxiliarySupportDisjoint, -, hIndexBound, hSubsetMembershipCase⟩ := iterate k le_rfl
  have hScaledAuxiliaryNormLe : s * radialNorm smallNormFiltration ≤ 3 / 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)] at hk
    have he : R ^ 2 / 2 ^ k ≤ δ ^ 2 := (div_le_iff₀ (by positivity)).2 (by rwa [mul_comm])
    have hn := mul_le_mul_of_nonneg_left (hIndexBound.trans (add_le_add_right he _)) (sq_nonneg s)
    have h₀ := pow_le_pow_left₀ (mul_nonneg hs0.le (radial_norm_nonneg _)) ((le_div_iff₀' hs0).1 hp) 2
    have h₁ := pow_le_pow_left₀ (mul_nonneg hδ.le hs0.le) hSpacingMulScaleLeOne 2
    nlinarith only [hn, h₀, h₁]
  obtain ⟨w, hTransportedFinitelyGenerated, hChosenValueIdentity, hTransportedDigitSupport, hwH, hTransportedMembership⟩ :=
    SupportedGridApproximation.exists_supported_grid_approximation h.toExt (R' := R + 1 + R + 2 * δ) hδ (h.pairing_add_inner_le_pairing_box hBaseFiniteGeneration hAuxiliaryFiltrationEstimate)
      (HasBoundedSlopeRange.box ⟨hBaseBoundedGrid.2.1, hBaseBoundedGrid.2.2⟩ ⟨hAuxiliaryGridBounds.2.1, hAuxiliaryGridBounds.2.2⟩) le_rfl (CenteredRationalApproximation.supported_box_union hBaseDigitSupport hEncodedKeyBoundOrFormula)
  let A : ℝ≥0 := ⟨⌊(R + 1) / δ⌋₊ * δ, by positivity⟩
  have hA : (A : ℝ) = δ * (⌊(R + 1) / δ⌋₊ : ℤ) := by
    change (⌊(R + 1) / δ⌋₊ : ℝ) * δ = _
    rw [Int.cast_natCast, mul_comm]
  have hTailConstraint :=
    Finset.disjoint_union_left.mpr ⟨hJI, (Finset.disjoint_union_right.mp hAuxiliarySupportDisjoint).2⟩
  have hRankProfileEq := hMinimizerCondition (w.truncateRange A) ⟨h.finitely_generated_clip A hTransportedFinitelyGenerated, bounded_grid_clip_of_grid_cutoff hδ hChosenValueIdentity _ A hA (by
    rw [hA]
    push_cast
    exact (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hδ.le).trans_eq (by field_simp)),
    J' ∪ KeyCoordinate, by
      intro g I'' hg hd
      exact (RankedSubspaceSystem.map_filtration_truncate _ (h.W.subspace_action_preserves_rank g Unit) A w).trans
        (congrArg (fun z ↦ z.truncateRange A) (hTransportedDigitSupport g I'' hg hd)), hTailConstraint⟩
  have huH := (h.filtration_degree_clip_le hTransportedFinitelyGenerated A).trans hwH
  have hud : dist (w.truncateRange A) BucketPayloadArray ≤ 2 * δ + radialNorm smallNormFiltration := by
    have e := (ValuedFiltration.lipschitzWith_truncate_range A).dist_le_mul w BucketPayloadArray
    rw [clip_eq_self_at_grid_floor hδ hBaseBoundedGrid A rfl, NNReal.coe_one, one_mul] at e
    have hd := dist_triangle w (BucketPayloadArray ⊞₂ smallNormFiltration) BucketPayloadArray
    rw [dist_comm (BucketPayloadArray ⊞₂ smallNormFiltration), dist_left_box_eq_radial_norm] at hd
    linarith
  generalize dist (w.truncateRange A) BucketPayloadArray = d at hud hRankProfileEq
  change (k : ℝ) * ℓ ≤ _ at hProductEstimate
  generalize Real.log (2 * R / δ) = Lδ at hProductEstimate ⊢
  have hRepresentativeReconstruction : s * d ≤ 7 / 2 := by
    have := mul_le_mul_of_nonneg_left hud hs0.le
    linarith
  have hP : a ≤ 3 * c₁ * R := by dsimp [a]; nlinarith
  have hFirstDerivedBound := mul_le_mul_of_nonneg_right hP (by positivity : (0 : ℝ) ≤ 20 * Lδ ^ 2)
  have hBudgetTermNonneg : 0 ≤ R * Lδ ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_left hProductEstimate ha,
    mul_le_mul_of_nonneg_right hc hBudgetTermNonneg]

end ShuktaAnalysis.Field.DegreeLowerBounds
namespace ShuktaAnalysis.Field
open Shukta MetricCone CompleteCAT0Space

namespace NumberFieldLocalShuktaData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

end NumberFieldLocalShuktaData

open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
open Shukta MetricCone CompleteCAT0Space DigitFiltrations

namespace NumberFieldLocalShuktaData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

open Nat List in
/-- Produces a single constant fieldConstant ≥ c₀ and threshold m0 simultaneously satisfying all quantitative axioms of UniformDegreeEstimates. -/
theorem exists_uniform_field_constants (c₀ : ℝ) : ∃ (fieldConstant : ℝ) (m0 : ℕ), c₀ ≤ fieldConstant ∧ UniformDegreeEstimates h fieldConstant m0 := by
  obtain ⟨c1, h1⟩ := h.exists_discretized_realization_bound
  obtain ⟨c2, h2⟩ := h.degreeComparison
  obtain ⟨c3, h3⟩ := h.exists_integral_evaluation_degree_bound
  obtain ⟨c4, h4⟩ := h.exists_uniform_level_subspace_bound
  obtain ⟨c5, h5⟩ := h.exists_uniform_shear_degree_bound
  obtain ⟨c6, h6⟩ := h.exists_node_evaluation_degree_bound
  obtain ⟨c7, h7⟩ := h.exists_threshold_centered_approx
  obtain ⟨c8, h8⟩ := DegreeLowerBounds.degree_box_lower_of_near_minimizer h
  obtain ⟨c9, h9⟩ := h.exists_uniform_node_reduction_bounds
  obtain ⟨c10, h10⟩ := h.exists_uniform_ideal_coset_cover
  obtain ⟨c11, h11⟩ := h.exists_uniform_basis_house_comparison
  obtain ⟨m0, c12, hm0, h12⟩ := h.exists_uniform_balanced_ideal_elements
  let cs := [|c₀|, |c1|, |c2|, |c3|, |c4|, |c5|, |c6|, |c7|, |c8|, |c9|, |c10|, |c11|, |c12|]
  have hn : ∀ c ∈ cs, 0 ≤ c := by aesop
  let C := 100 + (Fintype.card h.D : ℝ) + (m0 : ℝ) + cs.sum
  have lower (c : ℝ) (hc : |c| ∈ cs) : c ≤ C := by
    have := single_le_sum hn _ hc
    grind
  have hs := sum_nonneg hn
  refine ⟨C, m0, lower _ (by simp [cs]), ⟨by grind, by grind, hm0,
    by grind, h1 C ?_, h2 C ?_, h3 C ?_, h4 C ?_, h5 C ?_, h6 C ?_, h7 C ?_, h8 C ?_,
    h9 C ?_, h10 C ?_, h11 C ?_, h12 C ?_⟩⟩ <;> exact lower _ (by simp [cs])

end NumberFieldLocalShuktaData

open scoped BigOperators
open Shukta DigitFiltrations

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

/-- Reduces each integral basis coordinate modulo the given modulus. -/
def reduceBasisCoords (b : Module.Basis D ℤ O) q (t : O) : modularBasisCoordinates D q := fun j ↦ ((b.repr t j : ℤ) : ZMod q)

/-- Adds the reduced integral basis coordinates of a translation to a modular coordinate vector. -/
def translateModularCoords (b : Module.Basis D ℤ O) {q} (x : modularBasisCoordinates D q) (t : O) := x + reduceBasisCoords b q t

/-- Takes the maximum absolute value of the integral basis coordinates. -/
def basisCoeffMaxAbs (b : Module.Basis D ℤ O) (t : O) := Finset.univ.sup fun j ↦ (b.repr t j).natAbs

def optionalClassCode {q : ℕ} (Ω : ℕ) (x : modularBasisCoordinates D q) : D → ℕ := fun j ↦ (x j).val / Ω

end ShuktaAnalysis.Field
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

open Nat in
structure ShuktaAnalyticData (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] extends NumberFieldLocalShuktaData L where
  fieldConstant : ℝ
  m0 : ℕ
  uniform_field_degree_estimates : UniformDegreeEstimates toNumberFieldLocalShuktaData fieldConstant m0
  explicit_digit_interval_criteria : HasExplicitDigitIntervalCriteria
  core : ∀ P : Primes, Core (A.res P)
  digits : ∀ P : Primes, SingleDigitFiltrationSystem (p := (P : ℕ)) (core P).W'
  sys : ∀ P : Primes, 7 ≤ (P : ℕ) → DigitFiltrationSynthesis.FiltrationMatrixInput (digits P)
  CoordinateSubspace : Set Primes
  coordinate_prime_discriminant_coprime : ∀ P ∈ CoordinateSubspace, IsDiscriminantCoprimePrime L P
  ι : ∀ P : Primes, P ∈ CoordinateSubspace → 𝓞 L →+* primeFieldAlgClosure P
  primePowerResidueHom : ∀ P : Primes, P ∈ CoordinateSubspace → ∀ n : ℕ, 𝓞 L →+* ZMod ((P : ℕ) ^ n)
  residue_tower_compatible : ∀ (P : Primes) (hP : P ∈ CoordinateSubspace) (n : ℕ) (a : 𝓞 L),
    (((primePowerResidueHom P hP (n + 1) a).val : ℕ) : ZMod ((P : ℕ) ^ n)) = primePowerResidueHom P hP n a
  residue_embedding_eq_level_one : ∀ (P : Primes) (hP : P ∈ CoordinateSubspace) (a : 𝓞 L), ι P hP a = (((primePowerResidueHom P hP 1 a).val : ℕ) : primeFieldAlgClosure P)


namespace ShuktaAnalyticData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

/-- Forgets the number field data and retains the underlying rational Shukta analytic data. -/
def toRationalShuktaData : ShuktaAnalysis.ShuktaAnalyticData := ⟨w.A, w.deg, w.degree_bounds_at_two_thousand, w.exact, w.explicit_digit_interval_criteria, w.core, w.digits, w.sys⟩

open Classical in
def readIndexedCoordinate (P : Nat.Primes) n : 𝓞 L →+ ZMod ((P : ℕ) ^ n) :=
  if hP : P ∈ w.CoordinateSubspace then (w.primePowerResidueHom P hP n).toAddMonoidHom else 0

open Classical in
def reducedSubspaceHom (P : Nat.Primes) (y : w.W.M.F) : (w.A.res P).M.F :=
  if hP : P ∈ w.CoordinateSubspace then w.reduceFiltration ⟨⟨P, w.ι P hP⟩, w.coordinate_prime_discriminant_coprime P hP⟩ y else 0

def selectedPair (P : Nat.Primes) (hP : P ∈ w.CoordinateSubspace) : LiftedFiltration L := ⟨⟨P, w.ι P hP⟩, w.coordinate_prime_discriminant_coprime P hP⟩

/-- Lifts a modular coordinate variable pointwise through the chosen Galois-transformed integral basis. -/
abbrev liftBasisVariable (β : L ≃ₐ[ℚ] L) {q} (X : DigitSampleSpace → modularBasisCoordinates w.D q) : DigitSampleSpace → 𝓞 L := fun o ↦ liftModularBasisVector (w.binaryFormBasisPolynomial β) (X o)

/-- Translates a modular coordinate variable pointwise using the chosen Galois-transformed basis. -/
abbrev translateBasisVariable (β : L ≃ₐ[ℚ] L) {q} (X : DigitSampleSpace → modularBasisCoordinates w.D q) (t : DigitSampleSpace → 𝓞 L) : DigitSampleSpace → modularBasisCoordinates w.D q :=
  fun o ↦ translateModularCoords (w.binaryFormBasisPolynomial β) (X o) (t o)



def HasFiniteSupportBound (ω : PrimeWeightDistribution) : Prop := ↑ω.S ⊆ w.CoordinateSubspace

/-- A uniform residue variable approximates reduction of the integral variable with mismatch probability at most the prescribed tolerance. -/
def IsApproximateUniformReduction (P : Nat.Primes) (n : ℕ) [NeZero ((P : ℕ) ^ n)] (τ : ℝ) (E : DigitSampleSpace → ZMod ((P : ℕ) ^ n))
    (V : DigitSampleSpace → 𝓞 L) : Prop :=
  IsLocallyUniform E ∧ uniformEventProb (fun o ↦ E o ≠ w.readIndexedCoordinate P n (V o)) ≤ τ

def HasApproximateDigitReductions (ω : PrimeWeightDistribution) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (β : L ≃ₐ[ℚ] L) {q : ℕ}
    (X : DigitSampleSpace → modularBasisCoordinates w.D q) (x : w.W.M.F) e τ ε :=
  ω.HasSmallExceptionalPrimeWeight ε fun P ↦ ∀ E : DigitSampleSpace → ZMod ((P : ℕ) ^ n), w.IsApproximateUniformReduction P n τ E (fun o ↦ liftModularBasisVector (w.binaryFormBasisPolynomial β) (X o)) →
    dist (w.reducedSubspaceHom P x) (w.toRationalShuktaData.specialFiberDigitFiltration P n a E) ≤ e

structure DigitPatternLiftFamily (ω : PrimeWeightDistribution) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] (n : ℕ)
    (a : ℕ → ℝ → ℝ≥0) (R B e τ ε : ℝ) where
  Y : (DigitSampleSpace → modularBasisCoordinates w.D q) → w.W.M.F
  eqv : Eqv Y
  replication_bound : ∀ X, IsLocallyUniform X → IsNonpositiveOnFixedPoints (Y X)
  fix : ∀ X, IsLocallyUniform X → IsFixedOverVariable X (Y X)
  approx : ∀ X, IsLocallyUniform X → w.HasNearbyRationalFiltration (Y X) R B e
  names : ∀ X, IsLocallyUniform X → w.HasApproximateDigitReductions ω n a β X (Y X) e τ ε

end ShuktaAnalyticData

open scoped NumberField
open Shukta Shukta.DigitFiltrations ShuktaAnalysis.Field

/-- Prop-valued structure bundling the global existence, degree bound, local system, and base-change hypotheses for arithmetic Shuktas. -/
structure ArithmeticShuktaHypotheses : Prop where
  arith : ∃ A : ArithmeticShukta, HasExactLocalStepJoins A ∧ IsFrobeniusInvariant A
  degree : ∀ A : ArithmeticShukta, Nonempty (ShuktaDegree A)
  degree_bounds_at_two_thousand : ∀ (A : ArithmeticShukta) (d : ShuktaDegree A), d.HasUniformShuktaDegreeBounds 2000
  explicit_digit_interval_criteria : HasExplicitDigitIntervalCriteria
  baseChange : HasCompatibleNumberFieldExtensions

/-- Predicate on a Galois number field L/ℚ asserting the existence of Shukta witnesses over L with parameter exceeding any real threshold c₀. -/
def HasUnboundedShuktaWitnesses (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∀ c₀ : ℝ, ∃ w : ShuktaAnalyticData L, c₀ ≤ w.fieldConstant

open Nat in
/-- Constructs Shukta witnesses of arbitrarily large parameter over any Galois number field L/ℚ from the global arithmetic Shukta hypotheses. -/
theorem exists_unbounded_shukta_witnesses (h : ArithmeticShuktaHypotheses) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : HasUnboundedShuktaWitnesses L := by
  classical
  intro c₀
  obtain ⟨A, hA, hF⟩ := h.arith
  obtain ⟨d⟩ := h.degree A
  obtain ⟨H, -, -⟩ := exists_field_shukta_package L A d (h.degree_bounds_at_two_thousand A d) hA hF h.baseChange
  obtain ⟨fieldConstant, m0, hle, hUniformFieldEstimates⟩ := H.exists_uniform_field_constants c₀
  have hK : ∀ P : Primes, ∃ α : primeFieldAlgClosure P, α ≠ 0 ∧ α ≠ 1 := fun P ↦ by
    obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (primeFieldAlgClosure P))
    simp at hα
    bound
  let core : ∀ P : Primes, Core (H.A.res P) := fun P ↦ (nonempty_core_of_nontrivial_field (hK P) (H.A.res P)).some
  let digits : ∀ P : Primes, SingleDigitFiltrationSystem (p := (P : ℕ)) (core P).W' := fun P ↦
    (exists_uniform_digit_model (W := (core P).W')).some
  refine ⟨
    { toNumberFieldLocalShuktaData := H
      fieldConstant := fieldConstant
      m0 := m0
      uniform_field_degree_estimates := hUniformFieldEstimates
      explicit_digit_interval_criteria := h.explicit_digit_interval_criteria
      core := core
      digits := digits
      sys := fun P hP ↦ (DigitFiltrationSynthesis.exists_filtration_realization (digits P) hP).some
      CoordinateSubspace := ∅
      coordinate_prime_discriminant_coprime := fun _ hP ↦ False.elim hP
      ι := fun _ hP ↦ False.elim hP
      primePowerResidueHom := fun _ hP ↦ False.elim hP
      residue_tower_compatible := fun _ hP ↦ False.elim hP
      residue_embedding_eq_level_one := fun _ hP ↦ False.elim hP }, hle⟩

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

namespace ShuktaAnalyticData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

structure HasApproximateProjectivePair (sc : DigitApproximationScales) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] (a : ℕ → ℝ → ℝ≥0) extends
    w.DigitPatternLiftFamily sc.ω β q sc.n a sc.G sc.G sc.e sc.τ sc.e where
  prime_support_in_coordinates : w.HasFiniteSupportBound sc.ω
  prefixAggregate : IsBoundedDecreasingDigitProfile sc.n a
  le_one : ∀ m μ, a m μ ≤ 1
  supp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo
  hat : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q
  log_modulus_le_budget : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T

theorem HasApproximateProjectivePair.rescaleRank {sc sc' : DigitApproximationScales} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.HasApproximateProjectivePair sc β q a) (hω : sc'.ω = sc.ω) (hn : sc'.n = sc.n) (hlo : sc'.lo = sc.lo) (hY : sc'.Y = sc.Y)
    (hT : sc.T ≤ sc'.T) (he : sc.e ≤ sc'.e) (hG : sc.G ≤ sc'.G) (hτ : sc'.τ ≤ sc.τ)
    (hConvolutionClosed : 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * q) :
    ∃ J' : w.HasApproximateProjectivePair sc' β q a, J'.Y = J.Y := by
  cases sc'
  subst hω hn hlo hY
  refine ⟨{J with
    approx := fun X hX ↦ ?_
    names := fun X hX ↦ ?_
    hat := hConvolutionClosed
    log_modulus_le_budget := J.log_modulus_le_budget.trans hT}, rfl⟩
  · obtain ⟨y, hy, hd⟩ := J.approx X hX
    exact ⟨y, hy.mono hG hG, hd.trans he⟩
  · classical
    exact PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono sc.ω (J.names X hX) he
      fun P _ h E hE ↦ (h E ⟨hE.1, hE.2.trans hτ⟩).trans he

variable {sc : DigitApproximationScales} {β : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)]

def boxDigitPatternLifts {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.HasApproximateProjectivePair sc β (q α) (a α)) (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) :=
  finsetBoxFold Finset.univ fun α ↦ (J α).Y (X α)

def HasRationalDigitBoxApproximation {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.HasApproximateProjectivePair sc β (q α) (a α)) (R D ε : ℝ) :=
  ∀ X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α), IsLocallyUniform (fun o α ↦ X α o) →
    w.HasNearbyRationalFiltration (w.boxDigitPatternLifts J X) R D (ε * Real.sqrt (Fintype.card σ))

open Classical in
/-- Bounds the coordinatewise mismatch of a jointly uniform residue family with reductions of all Galois conjugates. -/
def IsApproximateGaloisResidueFamily {ν : Type} [Fintype ν] (P : Nat.Primes) n (ε : ℝ)
    (E : ν × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) (V : ν → DigitSampleSpace → 𝓞 L) :=
  IsLocallyUniform (fun o i ↦ E i o) ∧ ∀ α τ', uniformEventProb (fun o ↦ E (α, τ') o ≠ w.readIndexedCoordinate P n (τ' • V α o)) ≤ ε

open Classical in
def HasCenteredDigitBoxLift {ν : Type} [Fintype ν] (sc : DigitApproximationScales) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (V : ν → DigitSampleSpace → 𝓞 L) (x : w.W.M.F) : Prop :=
  x.slopeMoment = 0 ∧ w.HasNearbyRationalFiltration x sc.G sc.G sc.e ∧ sc.ω.HasSmallExceptionalPrimeWeight (1 / 10) fun P ↦
    ∀ E : ν × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.IsApproximateGaloisResidueFamily P sc.n sc.τ E V →
      dist (w.reducedSubspaceHom P x) (finsetBoxFold Finset.univ fun i ↦ w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (a i) (E i)) ≤ sc.e

end ShuktaAnalyticData

namespace ShuktaAnalyticData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

open Fintype in
/-- Requires short prime support and an ideal-norm witness with controlled embeddings and local perturbations of exact valuation one. -/
def HasTripleDivisorWindow (ω : PrimeWeightDistribution) (Y : ℕ) (ζ : ℝ) :=
  ω.HasShortIntervalPrimeSupport Y ζ ∧ w.HasFiniteSupportBound ω ∧ ∃ (m₀ : ℕ) (H : 𝓞 L) (𝔞 : Ideal (𝓞 L)), 0 < m₀ ∧ (m₀ : ℝ) ≤ w.fieldConstant ∧
    Ideal.absNorm 𝔞 = Y ∧ (∀ x ∈ 𝔞, H ∣ (m₀ : 𝓞 L) * x) ∧
    (∀ φ : L →+* ℂ, (Y : ℝ) ^ ((1 : ℝ) / card w.D) ≤ w.fieldConstant * ‖φ (H : L)‖ ∧
      ‖φ (H : L)‖ ≤ w.fieldConstant * (Y : ℝ) ^ ((1 : ℝ) / card w.D)) ∧
    ∀ P ∈ ω.S, w.readIndexedCoordinate P 1 H ≠ 0 ∧ ∃ u : 𝓞 L,
      NumberField.house (u : L) ≤ ζ * (Y : ℝ) ^ ((1 : ℝ) / card w.D) ∧
      w.readIndexedCoordinate P 1 (H + (m₀ : 𝓞 L) * u) = 0 ∧ w.readIndexedCoordinate P 2 (H + (m₀ : 𝓞 L) * u) ≠ 0

theorem HasTripleDivisorWindow.mono {ω : PrimeWeightDistribution} {Y : ℕ} {ζ ζ' : ℝ} (hζ : ζ ≤ ζ') (h : w.HasTripleDivisorWindow ω Y ζ) :
    w.HasTripleDivisorWindow ω Y ζ' := by
  obtain ⟨h, hf, m, H, I, hm, hc, hN, hd, he, hp⟩ := h
  refine ⟨fun P hP ↦ ⟨(h P hP).1, (h P hP).2.trans (by gcongr)⟩,
    hf, m, H, I, hm, hc, hN, hd, he, fun P hP ↦ ?_⟩
  obtain ⟨h0, u, hu, h12⟩ := hp P hP
  exact ⟨h0, u, hu.trans (by gcongr), h12⟩

theorem HasTripleDivisorWindow.exists_short_interval_prime_support {ω : PrimeWeightDistribution} {Y : ℕ} {ζ : ℝ} (h : w.HasTripleDivisorWindow ω Y ζ) : ω.HasShortIntervalPrimeSupport Y ζ := h.1

theorem HasTripleDivisorWindow.prime_support_in_coordinates {ω : PrimeWeightDistribution} {Y : ℕ} {ζ : ℝ} (h : w.HasTripleDivisorWindow ω Y ζ) : w.HasFiniteSupportBound ω := h.2.1

/-- Extends the scaled prime window with a triple divisor witness and a bound on the field constant. -/
def HasScaledFieldWindow (c : ℕ) (sc : DigitApproximationScales) g T' :=
  HasScaledPrimeWindow c sc g T' ∧ w.HasTripleDivisorWindow sc.ω ⌊sc.lo⌋₊ (T' ^ c)⁻¹ ∧ w.fieldConstant ^ 10 ≤ T'

/-- Combines accurate scaled prime window conditions with the number field divisor conditions. -/
def HasAccurateFieldWindow (c : ℕ) (sc : DigitApproximationScales) g := HasAccurateScaledWindow c sc g ∧ w.HasScaledFieldWindow c sc g sc.T

theorem HasScaledFieldWindow.prime_window_of_exponent_le {c c' : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {T' : ℝ} (hW : w.HasScaledFieldWindow c sc g T') (hT : 1 ≤ T')
    (hc : c' ≤ c) : w.HasScaledFieldWindow c' sc g T' := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, -, h8⟩, h, h9⟩ := hW
  have p := pow_le_pow_right₀ hT hc
  have q := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le ((one_le_pow₀ hT).trans h3) hT) hc
  have h' := HasTripleDivisorWindow.mono w (inv_anti₀ (by positivity) p) h
  exact ⟨⟨h1, h2, p.trans h3, q.trans h4, q.trans h5, h6, h'.1, h8⟩, h', h9⟩

end ShuktaAnalyticData

open MeasureTheory
open scoped NNReal BigOperators NumberField
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

def HasIntervalDigitPatternLifts (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (β : L ≃ₐ[ℚ] L) (T : ℝ), 2 ≤ T → w.fieldConstant ≤ T →
    ∀ (n j : ℕ) (lam lo hi Y : ℝ) (Y₀ : ℕ) (ω : PrimeWeightDistribution) (q : ℕ) [NeZero q],
    (n : ℝ) ≤ T → j ≤ n → T ^ c ≤ lam → 0.96 * lam < lo → lo < hi → hi < 1.09 * lam →
    ω.HasPrimeSupportInClosedInterval (lam ^ c) Y → w.HasTripleDivisorWindow ω Y₀ (T ^ c)⁻¹ → Real.log Y ≤ T → lam ^ c ≤ ω.Λ → Y ^ n * lam ^ c ≤ q →
    (q : ℝ) ≤ Real.exp T →
    Nonempty (w.DigitPatternLiftFamily ω β q n (initialIndicatorProfile j (Set.Ioc lo hi)) (T ^ c) (lam * T ^ c) T⁻¹ (T ^ 4)⁻¹ T⁻¹)

def HasStepDigitPatternLifts (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∀ c₁ : ℕ, ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (β : L ≃ₐ[ℚ] L) (sc : DigitApproximationScales) (g : IsScaledIntegral), w.HasScaledFieldWindow c sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], IsBoundedDecreasingDigitProfile sc.n a → g.IsLogGridStepProfile a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.DigitPatternLiftFamily sc.ω β q sc.n a (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

def HasEquivariantProfileDecomposition (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c c' : ℕ, 1 ≤ c ∧ ∀ (w : ShuktaAnalyticData L) (m : ℕ) (ℓ : ℝ) (sc sc₁ : DigitApproximationScales) (g : IsScaledIntegral) (Lp : ℕ),
    c' ≤ m → 2 ≤ ℓ → sc.n = 2 * m → sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ →
    sc₁.G = sc.G → sc₁.lo = sc.lo → sc₁.Y = sc.Y → sc.Y ≤ 4 * sc.lo → w.HasAccurateFieldWindow c' sc g → w.fieldConstant ≤ ℓ →
    Real.log sc.Y ≤ ℓ → ℓ ≤ m → ℓ ^ c ≤ m → g.η ≤ ((m : ℝ) ^ c')⁻¹ →
    let vr := Real.exp (Lp * g.η)
    let j₀ := g.β * vr
    let wd := j₀ * (m : ℝ) ^ c
    let M := m * wd
    let a := (m : ℝ) ^ 2 * wd
    (m : ℝ) ^ c' ≤ vr → 4 * a ≤ g.β * Real.exp (g.K * g.η) → (m : ℝ) ^ c' ≤ sc.T →
    ∃ (k : ℕ) (r : Fin k → ℝ) (rankProfile : Fin k → EquivariantLimitData g Lp) (iA tileEnd : Fin k → ℕ) (F : Fin k → ℝ → ℝ) (idxType : ℝ),
      0 < k ∧ (k : ℝ) ≤ (m : ℝ) ^ c' ∧ (m : ℝ) / ℓ ^ c ≤ idxType ∧ idxType ≤ m ∧
      (∀ α, 1 / 2 ≤ r α ∧ r α ≤ 2 ∧ (rankProfile α).n ≤ 2 * m ∧ Lp ≤ iA α ∧ iA α ≤ tileEnd α ∧ tileEnd α ≤ g.K) ∧
      (∀ α, r α * a = g.β * Real.exp (tileEnd α * g.η)) ∧
      (∀ α i, iA α ≤ i → i < tileEnd α → (rankProfile α).rankProfile i = 1) ∧ (∀ α i, tileEnd α ≤ i → (rankProfile α).rankProfile i = 0) ∧
      (∀ α, M / c ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) ≤ c * M) ∧
      (∀ α, Measurable (F α)) ∧
      (∀ α μ, j₀ ≤ μ → 0 ≤ F α μ ∧ F α μ ≤ min (m : ℝ) (c * M / μ)) ∧
      (∀ α μ μ', j₀ ≤ μ → μ ≤ μ' → F α μ' ≤ F α μ + 10) ∧
      (∀ α μ μ', j₀ ≤ μ → μ ≤ μ' → μ * F α μ ≤ μ' * F α μ') ∧
      (∀ α μ, j₀ ≤ μ → μ ≤ r α * a → F α μ ≤ (rankProfile α).limitRankIntegrand μ) ∧
      (∀ μ, 2 * j₀ ≤ μ →
        (∑ α, r α) * idxType * quarticSmoothingKernel (μ / wd) - k * ℓ ^ c ≤ ∑ α, r α * F α (r α * μ) ∧
        ∑ α, r α * (rankProfile α).limitRankIntegrand (r α * μ) ≤ (∑ α, r α) * idxType * quarticSmoothingKernel (μ / wd) + k * ℓ ^ c) ∧
      ∑ α, r α * (rankProfile α).n ≤ 4 * (∑ α, r α) * idxType + k * ℓ ^ c ∧
      ∀ (intervalAutomorphism rankDropAutomorphism : L ≃ₐ[ℚ] L) (commonModulus : ℕ) [NeZero commonModulus] (modulusByDepth : ℕ → ℕ),
        sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ commonModulus → Real.log commonModulus ≤ m * ℓ ^ 2 →
        (∀ α, sc.Y * (g.β * sc.T) ^ c' ≤ modulusByDepth (rankProfile α).n + 1 ∧ modulusByDepth (rankProfile α).n + 1 ≤ commonModulus ∧
          Real.exp (ℓ ^ c) ≤ modulusByDepth (rankProfile α).n + 1) →
        ∀ (tileProjectivePair : ∀ α, w.HasApproximateProjectivePair sc₁ intervalAutomorphism (modulusByDepth (rankProfile α).n + 1) (g.intervalBlockDigitProfile (iA α) (tileEnd α)))
          (JB : ∀ α, w.HasApproximateProjectivePair sc rankDropAutomorphism commonModulus ((rankProfile α).prefixRankDropProfile (iA α))),
          w.HasRationalDigitBoxApproximation tileProjectivePair ((m : ℝ) ^ c') (∑ α, r α * a * Real.log (modulusByDepth (rankProfile α).n + 1) + k * a * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹ ∧
          w.HasRationalDigitBoxApproximation JB ((m : ℝ) ^ c') (k * m * M * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
noncomputable section
open scoped BigOperators
namespace ShuktaAnalysis.Field
open Shukta

variable {O : Type} [CommRing O] {D : Type} [Fintype D] {T : Type} [Fintype T] {m : ℕ}

/-- Evaluates a modular basis vector under a family of residue homomorphisms. -/
def evalResidueCoordinates (b : Module.Basis D ℤ O) (ρ : T → O →+* ZMod m) (x : D → ZMod m) : T → ZMod m :=
  fun τ ↦ ∑ j, x j * ρ τ (b j)

end ShuktaAnalysis.Field
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field
open Shukta DigitFiltrations

section RenamingActionSection

variable {O : Type} [CommRing O] {D : Type} [Fintype D] {T : Type} [Fintype T] {m : ℕ}

theorem eval_reduced_basis_coords (b : Module.Basis D ℤ O) (ρ : T → O →+* ZMod m) (V : O) τ :
    evalResidueCoordinates b ρ (reduceBasisCoords b m V) τ = ρ τ V := by
  simpa [evalResidueCoordinates, reduceBasisCoords, zsmul_eq_mul] using congrArg (ρ τ) (b.sum_repr V)

open Equiv in
/-- Bijective residue-coordinate evaluation preserves joint uniformity of a modular basis family. -/
theorem joint_uniform_residue_coordinates [NeZero m] [DecidableEq D] [DecidableEq T] {σ : Type} [Fintype σ] [DecidableEq σ]
    (b : Module.Basis D ℤ O) (ρ : T → O →+* ZMod m) (hb : Function.Bijective (evalResidueCoordinates b ρ))
    {E : DigitSampleSpace → σ → modularBasisCoordinates D m} (hE : IsLocallyUniform E) :
    IsLocallyUniform fun o (p : σ × T) ↦ evalResidueCoordinates b ρ (E o p.1) p.2 :=
  DigitProbabilityLemmas.locally_uniform_comp_equiv hE
    ((piCongrRight fun _ ↦ ofBijective _ hb).trans (curry σ T (ZMod m)).symm)

end RenamingActionSection

section Galois

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem isUnit_zmod_pow_iff {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (x : ZMod (p ^ n)) :
    IsUnit x ↔ ¬ p ∣ x.val := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_natCast_iff_not_dvd_pow hp hn]

/-- Precomposes a residue homomorphism with the action of a Galois automorphism on the ring of integers. -/
def galoisResidueHom {m : ℕ} (ρ : 𝓞 L →+* ZMod m) τ :=
  ρ.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)

theorem galois_residue_hom_apply {m : ℕ} (ρ : 𝓞 L →+* ZMod m) τ x :
    galoisResidueHom ρ τ x = ρ (τ • x) := rfl

open ZMod Matrix in
/-- At a discriminant-coprime prime, evaluation in all conjugate residue coordinates is bijective. -/
theorem bijective_galois_residue_coordinates {D : Type} [Fintype D] {P : Nat.Primes} (hP : IsDiscriminantCoprimePrime L P) {n : ℕ}
    (ρ : 𝓞 L →+* ZMod ((P : ℕ) ^ n)) (b : Module.Basis D ℤ (𝓞 L)) :
    Function.Bijective (evalResidueCoordinates b (galoisResidueHom ρ)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (ZMod ((P : ℕ) ^ 0)) := by rw [pow_zero]; infer_instance
    exact Function.bijective_of_subsingleton' _
  letI : Fact (P : ℕ).Prime := ⟨P.2⟩
  letI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card D := by
    rw [← Module.finrank_eq_card_basis b, NumberField.RingOfIntegers.rank, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
  let e := Fintype.equivOfCardEq hcard
  let ψ := (algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))).comp
    (castHom (dvd_pow_self _ hn.ne') _)
  let ι (τ : L ≃ₐ[ℚ] L) := ψ.comp (galoisResidueHom ρ τ)
  have hfix (x : 𝓞 L) : ι 1 x ^ (P : ℕ) = ι 1 x := by
    simp [ι, ψ]
    rw [← map_pow, pow_card]
  obtain ⟨_, -, hu⟩ := exists_unique_residue_frobenius (L := L) (P : ℕ) hP (ι 1)
  have hinj : Function.Injective ι := by
    intro τ τ' h
    apply mul_inv_eq_one.mp
    refine (hu _ ?_).trans (hu 1 (by simp [hfix])).symm
    intro x
    rw [hfix]
    simpa [ι, galoisResidueHom, mul_smul] using DFunLike.congr_fun h (τ'⁻¹ • x)
  have hli := (residue_basis_evaluations_independent (L := L) (P : ℕ) hP b).comp ι hinj
  let A : Matrix (L ≃ₐ[ℚ] L) (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ n)) := fun τ k ↦ galoisResidueHom ρ τ (b (e k))
  have hA : IsUnit (ψ.mapMatrix A) := by
    rw [← linearIndependent_rows_iff_isUnit]
    have := hli.map' (LinearEquiv.funCongrLeft (AlgebraicClosure (ZMod (P : ℕ)))
      (AlgebraicClosure (ZMod (P : ℕ))) e).toLinearMap (LinearEquiv.ker _)
    simpa
  have hAu : IsUnit A := by
    rw [isUnit_iff_isUnit_det, isUnit_zmod_pow_iff P.2 hn]
    intro h
    apply ((isUnit_iff_isUnit_det _).mp hA).ne_zero
    rw [← RingHom.map_det]
    simp [ψ, castHom_apply, cast_eq_val, (natCast_eq_zero_iff _ _).2 h]
  convert (mulVec_injective_of_isUnit hAu).bijective_of_finite.comp
    (Equiv.arrowCongr e.symm (Equiv.refl _)).bijective using 1
  funext x τ
  simpa [evalResidueCoordinates, mulVec, dotProduct, A, mul_comm] using
    (Equiv.sum_comp e (fun j ↦ x j * galoisResidueHom ρ τ (b j))).symm

/-- At a discriminant-coprime prime, Galois residue evaluations of jointly uniform basis coordinates are jointly uniform. -/
theorem joint_uniform_galois_residues {D : Type} [Fintype D] [DecidableEq D] [DecidableEq (L ≃ₐ[ℚ] L)] {P : Nat.Primes}
    (hP : IsDiscriminantCoprimePrime L P) {n : ℕ} (ρ : 𝓞 L →+* ZMod ((P : ℕ) ^ n)) (b : Module.Basis D ℤ (𝓞 L))
    {σ} [Fintype σ] [DecidableEq σ] {E : DigitSampleSpace → σ → modularBasisCoordinates D ((P : ℕ) ^ n)} (hE : IsLocallyUniform E) :
    IsLocallyUniform fun o (p : σ × (L ≃ₐ[ℚ] L)) ↦ evalResidueCoordinates b (galoisResidueHom ρ) (E o p.1) p.2 := joint_uniform_residue_coordinates b (galoisResidueHom ρ) (bijective_galois_residue_coordinates hP ρ b) hE

theorem lift_galois_basis_eq_smul (h : Ext L) τ {q : ℕ} (x : modularBasisCoordinates h.D q) :
    liftModularBasisVector (h.binaryFormBasisPolynomial τ) x = τ • liftModularBasisVector h.ω x := by
  change _ = MulSemiringAction.toAlgEquiv ℤ (𝓞 L) τ _
  simp only [liftModularBasisVector, Ext.binaryFormBasisPolynomial, Module.Basis.map_apply, map_sum, map_zsmul] <;> rfl

end Galois

end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def digitBoxSum {h : NumberFieldLocalShuktaData L} (ν : h.PrimeLocalPointFamily) (y : h.W.M.F) :=
  ∑ p ∈ ν.supp, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b y (ν.n p)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

namespace ShuktaAnalyticData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

def ShiftScaleData (ω : PrimeWeightDistribution) (S G : ℝ) := ShuktaAnalysis.ShiftScaleData ω S G ∧ w.HasFiniteSupportBound ω ∧ w.fieldConstant ^ 10 ≤ S

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def ShiftData (ω : PrimeWeightDistribution) (S : ℝ) (n : ℕ) (q : σ → ℕ) : Prop :=
  ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ S ∧ ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q α

def IsApproximateUniformResidueFamily (P : Nat.Primes) (n : ℕ) (τ : ℝ) (E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) (V : σ → DigitSampleSpace → 𝓞 L) :=
  IsLocallyUniform (fun o α ↦ E α o) ∧ ∀ α, uniformEventProb (fun o ↦ E α o ≠ w.readIndexedCoordinate P n (V α o)) ≤ τ

def IsRegularShiftedSystem (ω : PrimeWeightDistribution) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → DigitSampleSpace → 𝓞 L) : Prop :=
  (∀ α, Loc (V α)) ∧ (Fintype.card σ : ℝ) ≤ S ∧
    ∀ P ∈ ω.S, (∀ α, IsBoundedDecreasingDigitProfile n (a P α)) ∧ (∀ α m μ, (a P α m μ : ℝ) ≤ S) ∧ (n : ℝ) * Real.log P ≤ S ∧
      ∃ E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n), w.IsApproximateUniformResidueFamily P n (matrixDefectLogSum S) E V

def HasWeightedRationalDigitLift (ω : PrimeWeightDistribution) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → DigitSampleSpace → 𝓞 L)
    (R B e : ℝ) : Prop :=
  ∃ (y : w.W.M.F) (f : Nat.Primes → ℝ), w.IsRat y R B ∧ (∀ P, 0 ≤ f P) ∧
    ∑ P ∈ ω.S, ω.w P * f P ≤ e ∧
      ∀ P ∈ ω.S, ∀ E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n), w.IsApproximateUniformResidueFamily P n (matrixDefectLogSum S) E V →
        dist (w.reducedSubspaceHom P y) (w.toRationalShuktaData.assembleDigitBox P n (a P) E) ≤ f P

def HasCubicRadiusDigitLift (ω : PrimeWeightDistribution) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → DigitSampleSpace → 𝓞 L) (B e : ℝ) :
    Prop :=
  w.HasWeightedRationalDigitLift ω S n a V (S ^ 3) B e

def HasValuationTableEntry (ω : PrimeWeightDistribution) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (β : L ≃ₐ[ℚ] L) (q : σ → ℕ)
    [∀ α, NeZero (q α)] (B e : ℝ) : Prop :=
  ∀ X : (α : σ) → DigitSampleSpace → modularBasisCoordinates w.D (q α), IsLocallyUniform (fun o α ↦ X α o) →
    w.HasCubicRadiusDigitLift ω S n a (fun α o ↦ liftModularBasisVector (w.binaryFormBasisPolynomial β) (X α o)) B e

end Family

end ShuktaAnalyticData

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

namespace ShuktaAnalyticData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

open Classical in
/-- Evaluates the residue embedding at a coordinate prime and returns zero outside the coordinate set. -/
def coordinateResidueOrZero (P : Nat.Primes) : 𝓞 L → primeFieldAlgClosure P :=
  if hP : P ∈ w.CoordinateSubspace then w.ι P hP else fun _ ↦ 0

end ShuktaAnalyticData

structure ProjectiveNodeData {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L) (Hn : ℕ)
    (t₀ lam σ : ℝ) where
  k : ℕ
  integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)
  det_eq : ∀ v, (integralNodeMatrices v).det = 1
  pairwise_distinct_directions : Pairwise fun v v' : Fin k ↦ integralNodeMatrices v 0 0 * integralNodeMatrices v' 0 1 ≠ integralNodeMatrices v 0 1 * integralNodeMatrices v' 0 0
  pi_house_le_bound : ∀ v i j, NumberField.house ((integralNodeMatrices v i j : 𝓞 L) : L) ≤ Hn
  node_count_mul_step_eq_scale : (k : ℝ) * t₀ = lam
  discretized_realization_degree_bound : Fin k → IndexedPartitionFiltration RichIndex
  secondNodeCorrection : Fin k → IndexedPartitionFiltration RichIndex
  plus : ∀ v, (discretized_realization_degree_bound v).HasFiniteFiltrationSupport ∧ (secondNodeCorrection v).HasFiniteFiltrationSupport
  radial_norm_le_support_radius : ∀ v, radialNorm (w.W.F (discretized_realization_degree_bound v)) ≤ σ ∧ radialNorm (w.W.F (secondNodeCorrection v)) ≤ σ
  read : ∀ v, integralNodeMatrices v 0 1 ≠ 0

namespace ProjectiveNodeData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ShuktaAnalyticData L} {Hn : ℕ} {t₀ lam σ : ℝ}
  (D : ProjectiveNodeData w Hn t₀ lam σ)

open Classical in
def chartTransformedFamily (P : Nat.Primes) (v : Fin D.k) :=
  if w.coordinateResidueOrZero P (D.integralNodeMatrices v 0 0) = 0 then OnePoint.infty
  else ((-(w.coordinateResidueOrZero P (D.integralNodeMatrices v 0 1)) / w.coordinateResidueOrZero P (D.integralNodeMatrices v 0 0) : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P))

def IsDiscriminantCoprimePrime (P : Nat.Primes) : Prop :=
  Function.Injective (D.chartTransformedFamily P) ∧ ∀ v, D.chartTransformedFamily P v ≠ ((0 : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P))

open Classical in
def projectiveNodeAverage (P : Nat.Primes) (W : FilteredSubspaceSystem (primeFieldAlgClosure P)) (u : W.M.F) : W.M.F :=
  lam.toNNReal⁻¹ • projectiveConv (P : ℕ) (Finset.univ.image (D.chartTransformedFamily P))
    (fun x ↦ if h : ∃ v, D.chartTransformedFamily P v = x then
      t₀.toNNReal • ((u ⊞₂ W.F (D.discretized_realization_degree_bound h.choose)) ⊞₂ W.F (D.secondNodeCorrection h.choose)) else 0)
    ((0 : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P))

end ProjectiveNodeData

namespace ShuktaAnalyticData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

open Classical in
def PositiveSpreadFiltration (ω : PrimeWeightDistribution) (S : ℝ) (n : ℕ) (V : Fin 2 → DigitSampleSpace → 𝓞 L) (γ : ℝ → ℝ) (e : ℝ) (i₀ : ℕ)
    (o : ℝ) (Hn : ℕ) (t₀ lam σ : ℝ) :=
  ∀ om : ℕ → ℝ → ℝ≥0, IsBoundedDecreasingDigitProfile i₀ om → (∀ i μ, (om i μ : ℝ) ≤ S) →
    (∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (γ μ) 0) →
    (∀ i μ μ', 0 < μ → 0 < μ' → |(om i μ : ℝ) - om i μ'| ≤ S * |Real.log μ - Real.log μ'|) →
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (D : Θ → ProjectiveNodeData w Hn t₀ lam σ), ∀ P ∈ ω.S,
      ((Finset.univ.filter fun θ ↦ ¬ (D θ).IsDiscriminantCoprimePrime P).card : ℝ) / Fintype.card Θ ≤ o ∧
      ∃ E : Fin 2 → DigitSampleSpace → ZMod ((P : ℕ) ^ n), w.IsApproximateUniformResidueFamily P n (matrixDefectLogSum S) E V ∧
        (∑ θ, if (D θ).IsDiscriminantCoprimePrime P then
            dist ((D θ).projectiveNodeAverage P (w.A.res P) (w.toRationalShuktaData.assembleDigitBox P n ![om, om] E))
              (w.toRationalShuktaData.assembleDigitBox P n ![backwardAverageProfile γ e om, forwardAverageProfile e om] E)
          else 0) / Fintype.card Θ ≤ o

def HasDigitLiftAveragingEstimate (ω : PrimeWeightDistribution) (S G : ℝ) (n : ℕ) (V : Fin 2 → DigitSampleSpace → 𝓞 L) : Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), IsBoundedDecreasingDigitProfile n a → IsBoundedDecreasingDigitProfile n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.HasCubicRadiusDigitLift ω S n (fun _ ↦ ![a, c]) V B e →
      w.HasCubicRadiusDigitLift ω S n (fun _ ↦ ![fun i μ ↦ (a i μ + c i μ) / 2, fun i μ ↦ (a i μ + c i μ) / 2]) V
        (B + S ^ 30) (e + 2 / S)

def HasDigitLiftProjectionEstimate (ω : PrimeWeightDistribution) (S G : ℝ) (n : ℕ) (V : Fin 2 → DigitSampleSpace → 𝓞 L) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] :
    Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), IsBoundedDecreasingDigitProfile n a → IsBoundedDecreasingDigitProfile n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.HasCubicRadiusDigitLift ω S n (fun _ ↦ ![a, c]) V B e →
      w.HasValuationTableEntry ω S n (fun _ _ ↦ a) β (fun _ : Unit ↦ q) (B + S ^ 30) (e + 1 / S)

def IsRegularDigitShiftPair (ω : PrimeWeightDistribution) (S : ℝ) (n : ℕ) (V : Fin 2 → DigitSampleSpace → 𝓞 L) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] :
    Prop :=
  (∀ i, Loc (V i)) ∧ (∃ U : DigitSampleSpace → modularBasisCoordinates w.D q, IsLocallyUniform U ∧ V 0 = w.liftBasisVariable β U) ∧
    (∃ g : DigitRenamingGroup, renameDigits g (V 0) = (fun o ↦ V 0 o + V 1 o) ∧ renameDigits g (V 1) = fun o ↦ -V 1 o) ∧
    ∀ P ∈ ω.S, ∃ E : Fin 2 → DigitSampleSpace → ZMod ((P : ℕ) ^ n), w.IsApproximateUniformResidueFamily P n (matrixDefectLogSum S) E V ∧
      Indep (E 1) (commonRefinement (V 0) (E 0))

end ShuktaAnalyticData

open Real Fintype in
/-- Asserts existence of a regular shift pair supporting quantitative projective profile averaging on a short prime window. -/
def HasShortWindowProjectiveApprox (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (β : L ≃ₐ[ℚ] L) (ω : PrimeWeightDistribution) (S G : ℝ), w.ShiftScaleData ω S G →
    ∀ (Y n N' : ℕ) [NeZero (Y * N')], w.HasTripleDivisorWindow ω Y (S ^ c)⁻¹ →
      (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * N' : ℕ) : ℝ) →
      (card w.D : ℝ) * log ((Y * N' : ℕ) : ℝ) ≤ S / 2 → S ^ c ≤ (Y : ℝ) →
      ∃ V : Fin 2 → DigitSampleSpace → 𝓞 L, w.IsRegularDigitShiftPair ω S n V β (Y * N') ∧
        ∀ (t : ℝ) (k B i₀ : ℕ), S ^ c ≤ t → S ^ c ≤ (k : ℝ) → ((k : ℝ) * t) ^ c ≤ (Y : ℝ) → 2 ≤ B →
          (B : ℝ) ≤ S → i₀ + B + 3 ≤ n →
          w.PositiveSpreadFiltration ω S n V (adjacentProfileIncrement t ((k : ℝ) * t)) (1 / (2 * (B : ℝ))) i₀ (S⁻¹ ^ 8) (Y ^ 2) t
            ((k : ℝ) * t)
            (sqrt (2 * (card w.D : ℝ) * log ((Y * N' : ℕ) : ℝ) + 2))

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
namespace ShuktaAnalysis.Field.SubspaceReduction
open Shukta MetricCone
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R}
  (Z : SubspaceReduction B ι R)

theorem reduce_preserves_finite_level {z : M.F} {R' : ℕ} (h : PolynomialFiltrations.IsBoundedIntegralFiltration z R') : PolynomialFiltrations.IsBoundedIntegralFiltration (Z.reduceFiltration z) R' := by
  rcases h with ⟨h, ht, hb⟩
  exact ⟨by simp_all, by simp [reduceFiltration_step_eq, ht, reduction_top_eq_top2],
    by simp [reduceFiltration_step_eq, hb, reduction_bot_eq_bot]⟩

open PolynomialFiltrations in
theorem reduce_filtration_level_component (z : M.F) (R' : ℕ) : integralStepWindow (Z.reduceFiltration z) R' = Z.red (integralStepWindow z R') := by
  simp [integralStepWindow, red_box_subspace_eq]

end ShuktaAnalysis.Field.SubspaceReduction
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field

section Ring
variable {O : Type} [CommRing O] {D : Type} [Fintype D] (b : Module.Basis D ℤ O)

theorem basis_repr_lift_modular_vector {q : ℕ} (x : modularBasisCoordinates D q) j : b.repr (liftModularBasisVector b x) j = ((x j).val : ℤ) := by
  simpa [liftModularBasisVector] using congrFun (b.equivFun.apply_symm_apply (fun c ↦ ((x c).val : ℤ))) j

theorem reduce_basis_coords_lift {q : ℕ} [NeZero q] (x : modularBasisCoordinates D q) : reduceBasisCoords b q (liftModularBasisVector b x) = x := by
  ext j
  simp [reduceBasisCoords, basis_repr_lift_modular_vector]

theorem reduce_basis_coords_add (q : ℕ) (s t : O) : reduceBasisCoords b q (s + t) = reduceBasisCoords b q s + reduceBasisCoords b q t := by
  funext j
  simp [reduceBasisCoords]

theorem reduce_basis_coords_zero (q : ℕ) : reduceBasisCoords b q 0 = 0 := by
  funext j
  simp [reduceBasisCoords]

/-- The additive homomorphism reducing integral basis coordinates modulo the specified modulus. -/
def reduceBasisCoordsHom (q : ℕ) : O →+ modularBasisCoordinates D q where
  toFun := reduceBasisCoords b q
  map_zero' := reduce_basis_coords_zero b q
  map_add' := reduce_basis_coords_add b q

theorem reduce_basis_coords_hom_apply (q : ℕ) (t : O) : reduceBasisCoordsHom b q t = reduceBasisCoords b q t := rfl

open Ideal in
theorem reduce_basis_coords_eq_zero_iff (q : ℕ) (t : O) : reduceBasisCoords b q t = 0 ↔ t ∈ span {(q : O)} := by
  have e (y : O) : y * (q : O) = (q : ℤ) • y := by simp [zsmul_eq_mul, mul_comm]
  simp only [funext_iff, reduceBasisCoords, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd,
    ← pi_dvd_iff (x := fun _ : D ↦ (q : ℤ)), mem_span_singleton', e]
  change ((fun _ : D ↦ (q : ℤ)) ∣ b.equivFun t) ↔ ∃ y : O, _ = t
  exact (b.equivFun.toEquiv.exists_congr (fun y ↦ by
    rw [← b.equivFun.apply_eq_iff_eq, map_zsmul]
    exact eq_comm)).symm

theorem lift_modular_basis_vector_injective {q : ℕ} [NeZero q] : Function.Injective (liftModularBasisVector b : modularBasisCoordinates D q → O) :=
  Function.LeftInverse.injective (reduce_basis_coords_lift b)

theorem basis_max_coeff_lift_lt_modulus {q : ℕ} [NeZero q] (x : modularBasisCoordinates D q) : basisCoeffMaxAbs b (liftModularBasisVector b x) < q := by
  rw [basisCoeffMaxAbs, Finset.sup_lt_iff (NeZero.pos q)]
  exact fun j _ ↦ by simpa only [basis_repr_lift_modular_vector, Int.natAbs_natCast] using (x j).val_lt

theorem abs_basis_coeff_le_max (t : O) (j : D) : (|(b.repr t j : ℝ)|) ≤ basisCoeffMaxAbs b t := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact_mod_cast Finset.le_sup (f := fun j ↦ (b.repr t j).natAbs) (Finset.mem_univ j)

open Finset in
theorem basis_coeff_max_abs_le {r : ℝ} (hr : 0 ≤ r) {t : O} (h : ∀ j, (|(b.repr t j : ℝ)|) ≤ r) :
    (basisCoeffMaxAbs b t : ℝ) ≤ r := by
  refine (Nat.floor_le hr).trans' (Nat.cast_le.mpr (Finset.sup_le fun j _ ↦ Nat.le_floor ?_))
  simpa using h j

end Ring

section NumberField
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]

open NumberField Module in
theorem abs_norm_span_singleton_le_house_pow (b : Basis D ℤ (𝓞 L)) (π : 𝓞 L) :
    (Ideal.absNorm (Ideal.span {π}) : ℝ) ≤ house (π : L) ^ Fintype.card D := by
  classical
  rw [← finrank_eq_card_basis b, RingOfIntegers.rank]
  calc
    _ = ‖Algebra.norm ℚ (π : L)‖ := by
      rw [Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int]
      simp only [Int.norm_cast_rat, Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
    _ = ∏ σ : L →ₐ[ℚ] ℂ, ‖σ (π : L)‖ := by
      rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings, eq_ratCast, Complex.norm_ratCast,
        ← Rat.norm_cast_real, Real.norm_eq_abs]
    _ ≤ _ := by
      rw [← AlgHom.card ℚ L ℂ, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun σ _ ↦ norm_embedding_le_house _ σ.toRingHom)

/-- Bundles quantitative bounds comparing integral basis coordinates with the house and controlling representatives of ideal residue classes. -/
structure HasIntegralBasisBounds (b : Module.Basis D ℤ (𝓞 L)) (c : ℝ) : Prop where
  one_le : 1 ≤ c
  card_le : (Fintype.card D : ℝ) ≤ c
  cover : ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ → ∀ x : 𝓞 L, ∃ y : 𝓞 L, x - y ∈ 𝔞 ∧
    ∀ j, (|b.repr y j| : ℝ) ≤ c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D)
  basis_coeff_le_house_bound : ∀ (a : 𝓞 L) j, (|b.repr a j| : ℝ) ≤ c * NumberField.house (a : L)
  pi_house_le_bound : ∀ a : 𝓞 L, NumberField.house (a : L) ≤ c * ∑ j, (|b.repr a j| : ℝ)

namespace HasIntegralBasisBounds
variable {b : Module.Basis D ℤ (𝓞 L)} {c} (hb : HasIntegralBasisBounds b c)
include hb

theorem house_le_sq_const_mul_max_coeff (a : 𝓞 L) : NumberField.house (a : L) ≤ c ^ 2 * basisCoeffMaxAbs b a := by
  refine (hb.pi_house_le_bound a).trans ?_
  rw [pow_two, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hb.one_le)
  exact (Finset.sum_le_sum (fun j _ ↦ abs_basis_coeff_le_max b a j)).trans <| by
    simpa using mul_le_mul_of_nonneg_right hb.card_le (Nat.cast_nonneg (basisCoeffMaxAbs b a))

theorem basis_max_coeff_le_const_mul_house (a t : 𝓞 L) {s : ℝ} (hs : 0 ≤ s)
    (h : NumberField.house (a : L) ≤ s * NumberField.house (t : L)) :
    (basisCoeffMaxAbs b a : ℝ) ≤ c ^ 3 * s * basisCoeffMaxAbs b t := by
  have hc := zero_le_one.trans hb.one_le
  have ha := basis_coeff_max_abs_le b (mul_nonneg hc (NumberField.house_nonneg _))
    (fun j ↦ by simpa using hb.basis_coeff_le_house_bound a j)
  calc
    _ ≤ c * (s * (c ^ 2 * basisCoeffMaxAbs b t)) :=
      ha.trans (mul_le_mul_of_nonneg_left (h.trans (by gcongr; exact hb.house_le_sq_const_mul_max_coeff t)) hc)
    _ = _ := by ring

open NumberField in
theorem basis_max_coeff_mul_le (a t : 𝓞 L) :
    (basisCoeffMaxAbs b (a * t) : ℝ) ≤ c ^ 3 * house (a : L) * basisCoeffMaxAbs b t :=
  hb.basis_max_coeff_le_const_mul_house _ _ (house_nonneg _) (by simpa using house_mul_le (a : L) (t : L))

open NumberField in
/-- Bounding the house of a multiplier's inverse bounds the maximum basis coefficient of the corresponding quotient. -/
theorem basis_max_coeff_le_of_mul_eq {π t z : 𝓞 L} {s} (hπ : π ≠ 0)
    (hs : house ((π : L)⁻¹) ≤ s) (h : π * t = z) :
    (basisCoeffMaxAbs b t : ℝ) ≤ c ^ 3 * s * basisCoeffMaxAbs b z := by
  have ht : (t : L) = (π : L)⁻¹ * (z : L) := by aesop
  apply hb.basis_max_coeff_le_const_mul_house t z ((house_nonneg _).trans hs)
  rw [ht]
  exact (house_mul_le _ _).trans (mul_le_mul_of_nonneg_right hs (house_nonneg _))

theorem scalar_extension_comparison {𝔞 : Ideal (𝓞 L)} (weighted_point_bound : 𝔞 ≠ ⊥) :
    ∃ rep : 𝓞 L ⧸ 𝔞 → 𝓞 L, (∀ r, Ideal.Quotient.mk 𝔞 (rep r) = r) ∧
      ∀ r, (basisCoeffMaxAbs b (rep r) : ℝ) ≤ c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) := by
  choose x hx using (Ideal.Quotient.mk_surjective (I := 𝔞))
  choose y hy h using fun r ↦ hb.cover 𝔞 weighted_point_bound (x r)
  have := hb.one_le
  exact ⟨y, fun r ↦ (Ideal.Quotient.eq.2 (hy r)).symm.trans (hx r),
    fun r ↦ basis_coeff_max_abs_le b (by positivity) (fun j ↦ by simpa using h r j)⟩

end HasIntegralBasisBounds
end NumberField

end ShuktaAnalysis.Field
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

theorem nonempty_ring_integers_embedding_int (L : Type) [Field L] [NumberField L] : Nonempty (𝓞 L ↪ ℤ) := by
  obtain ⟨f⟩ := (countable_iff_nonempty_embedding.mp (NumberField.RingOfIntegers.basis L).equivFun.injective.countable)
  exact ⟨f.trans ⟨_, Nat.cast_injective⟩⟩

/-- Chooses an injection from the ring of integers into the integers. -/
def ringIntegersIntoInt (L : Type) [Field L] [NumberField L] : 𝓞 L ↪ ℤ := Classical.choice (nonempty_ring_integers_embedding_int L)

namespace ShuktaAnalyticData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

/-- Raises the ideal norm to the reciprocal of the integral basis size. -/
def idealNormRoot (Y : ℕ) : ℝ := (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)

/-- Computes the number of modular basis vectors per residue class of an ideal of norm equal to the window base. -/
def tripleFiberCard (Y N' : ℕ) : ℕ := (Y * N') ^ Fintype.card w.D / Y

/-- Collects the tensor coordinate indices needed for the two field-valued lifts and their difference. -/
def fieldTripleSupport (Y N' : ℕ) : Finset RichIndex := tripleTensorSupport Y (w.tripleFiberCard Y N')

/-- Records an ideal of the prescribed norm, a common divisor, and small local perturbations of exact valuation one. -/
structure TripleDivisorWitness (ω : PrimeWeightDistribution) (Y : ℕ) (ζ : ℝ) where
  m₀ : ℕ
  H : 𝓞 L
  𝔞 : Ideal (𝓞 L)
  u : Nat.Primes → 𝓞 L
  divisor_multiplier_pos : 0 < m₀
  divisor_multiplier_le_field_constant : (m₀ : ℝ) ≤ w.fieldConstant
  absNorm_eq : Ideal.absNorm 𝔞 = Y
  dvd : ∀ x ∈ 𝔞, H ∣ (m₀ : 𝓞 L) * x
  emb : ∀ φ : L →+* ℂ, w.idealNormRoot Y ≤ w.fieldConstant * ‖φ (H : L)‖ ∧ ‖φ (H : L)‖ ≤ w.fieldConstant * w.idealNormRoot Y
  unit : ∀ P ∈ ω.S, w.readIndexedCoordinate P 1 H ≠ 0
  local_perturbation_house_le : ∀ P ∈ ω.S, NumberField.house (u P : L) ≤ ζ * w.idealNormRoot Y
  residue_level_one_eq : ∀ P ∈ ω.S, w.readIndexedCoordinate P 1 (H + (m₀ : 𝓞 L) * u P) = 0
  perturbed_divisor_mod_prime_sq_ne_zero : ∀ P ∈ ω.S, w.readIndexedCoordinate P 2 (H + (m₀ : 𝓞 L) * u P) ≠ 0

theorem HasTripleDivisorWindow.nonempty_triple_divisor_witness {ω : PrimeWeightDistribution} {Y : ℕ} {ζ : ℝ} (h : w.HasTripleDivisorWindow ω Y ζ) :
    Nonempty (w.TripleDivisorWitness ω Y ζ) := by
  classical
  obtain ⟨-, -, m, H, I, hm, hc, hN, hd, he, hP⟩ := h
  choose! u hu h1 h2 using fun P hp ↦ (hP P hp).2
  exact ⟨⟨m, H, I, u, hm, hc, hN, hd, he, fun P hp ↦ (hP P hp).1, hu, h1, h2⟩⟩

def HasTripleDivisorWindow.tripleDivisorData {ω : PrimeWeightDistribution} {Y : ℕ} {ζ : ℝ} (h : w.HasTripleDivisorWindow ω Y ζ) :=
  Classical.choice (HasTripleDivisorWindow.nonempty_triple_divisor_witness w h)

namespace TripleDivisorWitness
variable {w} {ω : PrimeWeightDistribution} {Y : ℕ} {ζ : ℝ} (T : w.TripleDivisorWitness ω Y ζ)

/-- There is a modular coordinate equivalence whose first component classifies lifts modulo the witness ideal. -/
theorem exists_equiv_ideal_coset_coordinates (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    ∃ ψ : ZMod Y × ZMod (w.tripleFiberCard Y N') ≃ modularBasisCoordinates w.D (Y * N'), ∀ a a' x x',
      liftModularBasisVector (w.binaryFormBasisPolynomial β) (ψ (a, x)) - liftModularBasisVector (w.binaryFormBasisPolynomial β) (ψ (a', x')) ∈ T.𝔞 ↔ a = a' := by
  classical
  let b := w.binaryFormBasisPolynomial β
  have hqa : Ideal.span {((Y * N' : ℕ) : 𝓞 L)} ≤ T.𝔞 := by
    rw [Ideal.span_singleton_le_iff_mem, Nat.cast_mul]
    exact T.𝔞.mul_mem_right _ (by simpa only [T.absNorm_eq] using Ideal.absNorm_mem T.𝔞)
  let f := reduceBasisCoordsHom b (Y * N')
  let g := (Ideal.Quotient.mk T.𝔞).toAddMonoidHom
  let u := liftModularBasisVector b (q := Y * N')
  have hr : Function.RightInverse u f := reduce_basis_coords_lift b
  have hj : f.ker ≤ g.ker := fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.2
    (hqa ((reduce_basis_coords_eq_zero_iff b _ _).1 ha))
  let φ := f.liftOfRightInverseAux u hr g hj
  have hf : Function.Surjective φ := by
    intro c
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨f t, f.liftOfRightInverseAux_comp_apply u hr g hj t⟩
  haveI := Finite.of_surjective φ hf
  let G := (Equiv.sigmaEquivProdOfEquiv (φ.fiberEquivKerOfSurjective hf)).symm.trans (Equiv.sigmaFiberEquiv φ)
  have hG (c : 𝓞 L ⧸ T.𝔞) (k : φ.ker) : φ (G (c, k)) = c :=
    ((φ.fiberEquivKerOfSurjective hf c).symm k).2
  have hY : Nat.card (𝓞 L ⧸ T.𝔞) = Y := T.absNorm_eq
  have hK : Nat.card φ.ker = w.tripleFiberCard Y N' := by
    have h := Nat.card_congr G
    simp [hY] at h
    simp [tripleFiberCard, ← h, NeZero.pos Y]
  letI : NeZero (w.tripleFiberCard Y N') := ⟨hK ▸ Nat.card_pos.ne'⟩
  obtain ⟨e⟩ := Finite.card_eq.1 ((Nat.card_zmod Y).trans hY.symm)
  obtain ⟨g⟩ := Finite.card_eq.1 ((Nat.card_zmod _).trans hK.symm)
  refine ⟨(e.prodCongr g).trans G, fun a a' x x' ↦ ?_⟩
  rw [← Ideal.Quotient.eq]
  change φ (G (e a, g x)) = φ (G (e a', g x')) ↔ _
  simp only [hG, Equiv.apply_eq_iff_eq]

def windowBump (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    ZMod Y × ZMod (w.tripleFiberCard Y N') ≃ modularBasisCoordinates w.D (Y * N') :=
  (T.exists_equiv_ideal_coset_coordinates β N').choose

/-- Uses the common ideal-class coordinate and the second tensor coordinate to form a modular basis variable. -/
def firstTripleCoordinates (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : DigitSampleSpace → modularBasisCoordinates w.D (Y * N') :=
  fun o ↦ T.windowBump β N' (tensorFunctional Y 0 o, tensorFunctional (w.tripleFiberCard Y N') 1 o)

/-- Uses the common ideal-class coordinate and the third tensor coordinate to form a modular basis variable. -/
def secondTripleCoordinates (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : DigitSampleSpace → modularBasisCoordinates w.D (Y * N') :=
  fun o ↦ T.windowBump β N' (tensorFunctional Y 0 o, tensorFunctional (w.tripleFiberCard Y N') 2 o)

def U (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : DigitSampleSpace → 𝓞 L := w.liftBasisVariable β (T.firstTripleCoordinates β N')

def U' (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : DigitSampleSpace → 𝓞 L := w.liftBasisVariable β (T.secondTripleCoordinates β N')

open Classical in
/-- Chooses the quotient of the multiplier times the lift difference by the common divisor, with zero as fallback. -/
def tripleDifferenceQuotient (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : DigitSampleSpace → 𝓞 L := fun o ↦
  if h : T.H ∣ (T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) then h.choose else 0

def chartTransformedFamily (l : Bool × 𝓞 L) : 𝓞 L := if l.1 then T.H + (T.m₀ : 𝓞 L) * l.2 else (T.m₀ : 𝓞 L) * l.2

/-- Selects one of the two lifts and translates it by a multiple of their scaled difference quotient. -/
def tripleWindowVariable (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) : DigitSampleSpace → 𝓞 L := fun o ↦
  (if l.1 then T.U' β N' o else T.U β N' o) + l.2 * T.tripleDifferenceQuotient β N' o

def timeBitLength (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) : DigitSampleSpace → ℤ := fun o ↦
  ringIntegersIntoInt L (T.tripleWindowVariable β N' l o)

def V (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : Fin 2 → DigitSampleSpace → 𝓞 L :=
  ![T.U β N', fun o ↦ T.U' β N' o - T.U β N' o]

end TripleDivisorWitness

end ShuktaAnalyticData

namespace ResidueNormBounds

open Finset Real in
theorem sum_log_prime_divisors_le_log (T : Finset Nat.Primes) {m} (hm : m ≠ 0)
    (hT : ∀ P ∈ T, (P : ℕ) ∣ m) : ∑ P ∈ T, log (P : ℕ) ≤ log m := by
  classical
  let e : Nat.Primes ↪ ℕ := ⟨(↑), Subtype.val_injective⟩
  change ∑ P ∈ T, log (e P : ℕ) ≤ _
  rw [← sum_map T e (fun p ↦ log (p : ℕ)), log_nat_eq_sum_factorization, Finsupp.sum]
  apply (sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ ↦ log_natCast_nonneg p)).trans (sum_le_sum ?_)
  · intro p hp
    obtain ⟨P, hP, rfl⟩ := mem_map.1 hp
    exact Nat.mem_primeFactors.2 ⟨P.2, hT P hP, hm⟩
  · intro p hp
    apply le_mul_of_one_le_left (log_natCast_nonneg _)
    exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hp)

open NumberField RingOfIntegers in
theorem nat_abs_int_norm_le_house_pow {L : Type} [Field L] [NumberField L] {a : 𝓞 L} {Hn} (hH : house (a : L) ≤ Hn) :
    ((Algebra.norm ℤ a).natAbs : ℝ) ≤ Hn ^ Module.finrank ℚ L := by
  rw [← Ideal.absNorm_span_singleton, ← RingOfIntegers.rank, Module.finrank_eq_card_basis (basis L)]
  exact (abs_norm_span_singleton_le_house_pow (basis L) a).trans (pow_le_pow_left₀ (house_nonneg _) hH _)

end ResidueNormBounds

namespace ShuktaAnalyticData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

section AtCoordinatePrime
variable {P} (hP : P ∈ w.CoordinateSubspace)
include hP

theorem prime_power_residue_eq_tower_hom (n : ℕ) (a : 𝓞 L) : w.readIndexedCoordinate P n a = w.primePowerResidueHom P hP n a := by
  simp [readIndexedCoordinate, hP]

theorem prime_power_residue_mul (n : ℕ) (a b : 𝓞 L) : w.readIndexedCoordinate P n (a * b) = w.readIndexedCoordinate P n a * w.readIndexedCoordinate P n b := by
  simp [w.prime_power_residue_eq_tower_hom hP]

theorem prime_power_residue_intCast (n : ℕ) (k : ℤ) : w.readIndexedCoordinate P n (k : 𝓞 L) = (k : ZMod ((P : ℕ) ^ n)) := by
  rw [w.prime_power_residue_eq_tower_hom hP, map_intCast]

theorem prime_power_residue_natCast (n k : ℕ) : w.readIndexedCoordinate P n (k : 𝓞 L) = (k : ZMod ((P : ℕ) ^ n)) := by
  rw [w.prime_power_residue_eq_tower_hom hP, map_natCast]

open ZMod Nat in
theorem cast_prime_power_residue {j n : ℕ} hj (a : 𝓞 L) :
    castHom (pow_dvd_pow (P : ℕ) hj) (ZMod ((P : ℕ) ^ j)) (w.readIndexedCoordinate P n a) = w.readIndexedCoordinate P j a := by
  simp only [w.prime_power_residue_eq_tower_hom hP]
  induction n, hj using le_induction with
  | base => simp
  | succ m hm ih =>
    rwa [← castHom_comp (pow_dvd_pow _ hm) (pow_dvd_pow _ (le_succ m)), RingHom.comp_apply,
      castHom_apply (h := pow_dvd_pow _ (le_succ m)), ← natCast_val, w.residue_tower_compatible]

private theorem isUnit_readIndexedCoordinate_iff {n : ℕ} (hn : 0 < n) (a : 𝓞 L) :
    IsUnit (w.readIndexedCoordinate P n a) ↔ w.readIndexedCoordinate P 1 a ≠ 0 := by
  rw [isUnit_zmod_pow_iff P.2 hn, ← w.cast_prime_power_residue hP hn,
    ZMod.castHom_apply, ZMod.cast_eq_val, ne_eq, ZMod.natCast_eq_zero_iff, pow_one]

open ZMod in
theorem exists_basis_residue_is_unit (β : L ≃ₐ[ℚ] L) (n : ℕ) : ∃ j, IsUnit (w.readIndexedCoordinate P n (w.binaryFormBasisPolynomial β j)) := by
  let b := w.binaryFormBasisPolynomial β
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (ZMod ((P : ℕ) ^ 0)) := by rw [pow_zero]; infer_instance
    exact b.index_nonempty.elim fun j ↦ ⟨j, isUnit_of_subsingleton _⟩
  by_contra! h
  have key j := not_ne_iff.mp (mt (isUnit_readIndexedCoordinate_iff w hP hn (b j)).2 (h j))
  haveI : Fact (1 < (P : ℕ) ^ 1) := ⟨by simpa using P.2.one_lt⟩
  apply one_ne_zero (α := ZMod ((P : ℕ) ^ 1))
  rw [← map_one (w.primePowerResidueHom P hP 1), ← b.sum_repr 1]
  simp only [map_sum, map_zsmul, ← w.prime_power_residue_eq_tower_hom hP, key, zsmul_zero, Finset.sum_const_zero]

theorem residue_embedding_eq_zero_iff_level_one (a : 𝓞 L) : w.ι P hP a = 0 ↔ w.readIndexedCoordinate P 1 a = 0 := by
  rw [w.residue_embedding_eq_level_one, w.prime_power_residue_eq_tower_hom hP,
    CharP.cast_eq_zero_iff (primeFieldAlgClosure P) (P : ℕ), ← ZMod.val_eq_zero]
  have e := (w.primePowerResidueHom P hP 1 a).val_lt
  simp only [pow_one] at e
  exact ⟨fun h ↦ Nat.eq_zero_of_dvd_of_lt h e, fun h ↦ h ▸ dvd_zero _⟩

open Ideal RingHom in
theorem prime_dvd_norm_of_residue_zero {a : 𝓞 L} (h : w.readIndexedCoordinate P 1 a = 0) : ((P : ℕ) : ℤ) ∣ Algebra.norm ℤ a := by
  have hd := absNorm_dvd_norm_of_mem (I := ker (w.primePowerResidueHom P hP 1)) (x := a)
    (by rwa [mem_ker, ← w.prime_power_residue_eq_tower_hom hP])
  rwa [absNorm_apply, Submodule.cardQuot_apply,
    Nat.card_congr (quotientKerEquivOfSurjective (ZMod.ringHom_surjective (w.primePowerResidueHom P hP 1))).toEquiv,
    Nat.card_zmod, pow_one] at hd

end AtCoordinatePrime

open Real Fintype in
/-- The exceptional weight of coordinate primes where a nonzero algebraic integer vanishes is bounded logarithmically in its house. -/
theorem exceptional_weight_residue_vanishing {ω : PrimeWeightDistribution} (hω : w.HasFiniteSupportBound ω) {a : 𝓞 L} (ha : a ≠ 0) {Hn}
    (hH : NumberField.house (a : L) ≤ Hn) (h1 : 1 ≤ Hn) :
    ω.HasSmallExceptionalPrimeWeight ((card w.D : ℝ) * log Hn / ω.Λ) fun P ↦ ∀ hP : P ∈ w.CoordinateSubspace, w.ι P hP a ≠ 0 := by
  classical
  unfold PrimeWeightDistribution.HasSmallExceptionalPrimeWeight
  rw [Finset.filter_congr_decidable ω.S (fun P ↦ ¬ ∀ hP : P ∈ w.CoordinateSubspace, w.ι P hP a ≠ 0) _]
  refine (Finset.sum_le_sum (fun P hp ↦ ω.prime_weight_le_log_ratio P (Finset.mem_filter.mp hp).1)).trans ?_
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ ω.prime_weight_normalizer_pos.le
  have hn : (Algebra.norm ℤ a).natAbs ≠ 0 := by simp [ha]
  refine (ResidueNormBounds.sum_log_prime_divisors_le_log _ hn (fun P hp ↦ ?_)).trans ?_
  · have h := (Finset.mem_filter.mp hp).2
    push Not at h
    obtain ⟨hP, hz⟩ := h
    exact Int.natCast_dvd.1 (w.prime_dvd_norm_of_residue_zero hP ((w.residue_embedding_eq_zero_iff_level_one hP a).1 hz))
  rw [← log_pow, ← Module.finrank_eq_card_basis w.ω, NumberField.RingOfIntegers.rank]
  exact log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn) (ResidueNormBounds.nat_abs_int_norm_le_house_pow hH)

end ShuktaAnalyticData

open MeasureTheory
open scoped NNReal BigOperators NumberField
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

namespace ShuktaAnalyticData.TripleDivisorWitness
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {Y : ℕ} {ζ : ℝ}
  (T : w.TripleDivisorWitness ω Y ζ)

/-- Adds the multiplier times the local perturbation to the common divisor. -/
def perturbedDivisor (P : Nat.Primes) : 𝓞 L := T.H + (T.m₀ : 𝓞 L) * T.u P

/-- Selects the local scale factor used in the residue normalization or the profile recurrence. -/
def localScaleFactor (P : Nat.Primes) n : ZMod ((P : ℕ) ^ (n + 1)) :=
  (((w.readIndexedCoordinate P (n + 1) (T.perturbedDivisor P)).val / (P : ℕ) : ℕ) : ZMod ((P : ℕ) ^ (n + 1)))

/-- Reduces the common divisor modulo the successor prime power. -/
def divisorResidue (P : Nat.Primes) n : ZMod ((P : ℕ) ^ (n + 1)) := w.readIndexedCoordinate P (n + 1) T.H

def assemblePairingCoordinates (P : Nat.Primes) (n : ℕ) (l : Bool × 𝓞 L) :=
  (((T.localScaleFactor P n)⁻¹ * w.readIndexedCoordinate P (n + 1) (T.chartTransformedFamily l)).val : ℤ)

/-- Reduces the lift difference and scales it by the perturbed divisor quotient and the inverse common divisor residue. -/
def normalizedDifferenceResidue (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (P : Nat.Primes) n :
    DigitSampleSpace → ZMod ((P : ℕ) ^ (n + 1)) := fun o ↦
  T.localScaleFactor P n * (T.divisorResidue P n)⁻¹ * w.readIndexedCoordinate P (n + 1) (T.U' β N' o - T.U β N' o)

/-- Multiplies a residue variable by the reduced ratio of the perturbed divisor quotient to the common divisor. -/
def rescaleDifferenceResidue (P : Nat.Primes) n (E : DigitSampleSpace → ZMod ((P : ℕ) ^ n)) : DigitSampleSpace → ZMod ((P : ℕ) ^ n) := fun o ↦
  ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)) (T.localScaleFactor P n * (T.divisorResidue P n)⁻¹) * E o

/-- Returns integer representatives of the first lift residue and the normalized difference residue. -/
def normalizedTripleResiduePair (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (P : Nat.Primes) (n : ℕ) : Fin 2 → DigitSampleSpace → ℤ :=
  ![fun o ↦ ((w.readIndexedCoordinate P (n + 1) (T.U β N' o)).val : ℤ), fun o ↦ ((T.normalizedDifferenceResidue β N' P n o).val : ℤ)]

variable {P : Nat.Primes} {n : ℕ}

theorem normalized_triple_depends_on_support (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') i :
    DependsOn (T.normalizedTripleResiduePair β N' P n i) (w.fieldTripleSupport Y N' : Set RichIndex) := by
  intro a b h
  have h0 := h (digitCoordinate Y 0) (by simp [fieldTripleSupport, tripleTensorSupport])
  have hi j (hj : j = 1 ∨ j = 2) := h (digitCoordinate (w.tripleFiberCard Y N') j)
    (by rcases hj with rfl | rfl <;> simp [fieldTripleSupport, tripleTensorSupport])
  simp [normalizedTripleResiduePair, normalizedDifferenceResidue, U, U', liftBasisVariable, firstTripleCoordinates,
    secondTripleCoordinates, tensorFunctional, h0, hi 1 (Or.inl rfl), hi 2 (Or.inr rfl)]

theorem divisor_mul_difference_quotient (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (o : DigitSampleSpace) :
    T.H * T.tripleDifferenceQuotient β N' o = (T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) := by
  have h : T.H ∣ (T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) :=
    T.dvd _ (((T.exists_equiv_ideal_coset_coordinates β N').choose_spec _ _ _ _).2 rfl)
  simpa only [tripleDifferenceQuotient, dite_eq_left h] using h.choose_spec.symm

open ZMod in
/-- The perturbed divisor residue is the prime times its computed quotient, and that quotient is a unit. -/
theorem perturbed_residue_eq_prime_mul_unit (hIn : w.HasFiniteSupportBound ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) :
    IsUnit (T.localScaleFactor P n) ∧ w.readIndexedCoordinate P (n + 1) (T.perturbedDivisor P) = ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) * T.localScaleFactor P n := by
  unfold localScaleFactor
  set a := T.perturbedDivisor P
  set x := w.readIndexedCoordinate P (n + 1) a
  have hx (j : ℕ) (hj : j ≤ n + 1) : ((P : ℕ) ^ j ∣ x.val) ↔ w.readIndexedCoordinate P j a = 0 := by
    rw [← w.cast_prime_power_residue (hIn hP) hj, castHom_apply, cast_eq_val, natCast_eq_zero_iff]
  have h1 := (hx 1 (by omega)).2 (T.residue_level_one_eq P hP)
  have h2 := mt (hx 2 (by omega)).1 (T.perturbed_divisor_mod_prime_sq_ne_zero P hP)
  rw [pow_one] at h1
  have e := Nat.mul_div_cancel' h1
  refine ⟨(isUnit_natCast_iff_not_dvd_pow P.2 (Nat.succ_pos _)).2 (fun h ↦ h2 ?_), ?_⟩
  · simpa only [pow_two] using (Nat.dvd_div_iff_mul_dvd h1).1 h
  · rw [← Nat.cast_mul, e, natCast_zmod_val]

open ZMod in
theorem divisor_residue_is_unit (hIn : w.HasFiniteSupportBound ω) (hP : P ∈ ω.S) : IsUnit (T.divisorResidue P n) :=
  (isUnit_readIndexedCoordinate_iff w (hIn hP) (Nat.succ_pos n) T.H).2 (T.unit P hP)

/-- Reduction of each window variable is affine in the normalized difference variable with the specified window coefficient. -/
theorem triple_window_residue_eq_affine (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hIn : w.HasFiniteSupportBound ω) (hP : P ∈ ω.S) (hn : 1 ≤ n)
    l o :
    w.readIndexedCoordinate P (n + 1) (T.tripleWindowVariable β N' l o) =
      w.readIndexedCoordinate P (n + 1) (T.U β N' o) + ((T.assemblePairingCoordinates P n l : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) * T.normalizedDifferenceResidue β N' P n o := by
  have h : T.H * (T.tripleWindowVariable β N' l o - T.U β N' o) = T.chartTransformedFamily l * (T.U' β N' o - T.U β N' o) := by
    have := T.divisor_mul_difference_quotient β N' o
    rcases l with ⟨_ | _, u⟩ <;> simp [tripleWindowVariable, chartTransformedFamily] <;> grind
  have hS := hIn hP
  have hu := ZMod.inv_mul_of_unit _ (T.perturbed_residue_eq_prime_mul_unit hIn hP hn).1
  have hv := ZMod.inv_mul_of_unit _ (T.divisor_residue_is_unit (n := n) hIn hP)
  have := congrArg (w.primePowerResidueHom P hS (n + 1)) h
  simp [assemblePairingCoordinates, normalizedDifferenceResidue, divisorResidue, w.prime_power_residue_eq_tower_hom hS] at hv ⊢
  grind

theorem normalized_coefficient_add_prime (hIn : w.HasFiniteSupportBound ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) u :
    ((T.assemblePairingCoordinates P n (true, u + T.u P) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) =
      ((T.assemblePairingCoordinates P n (false, u) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) + ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) := by
  obtain ⟨hu, he⟩ := T.perturbed_residue_eq_prime_mul_unit hIn hP hn
  have e1 := ZMod.inv_mul_of_unit _ hu
  have e : T.chartTransformedFamily (true, u + T.u P) =
      T.chartTransformedFamily (false, u) + T.perturbedDivisor P := by
    simp [chartTransformedFamily, perturbedDivisor]
    ring
  simp [assemblePairingCoordinates, e]
  grind

open ZMod in
theorem residue_embedding_eq_cast_tower (hS : P ∈ w.CoordinateSubspace) (a : 𝓞 L) :
    w.ι P hS a = castHom (dvd_pow_self (P : ℕ) (Nat.succ_ne_zero n)) (primeFieldAlgClosure P) (w.readIndexedCoordinate P (n + 1) a) := by
  rw [w.residue_embedding_eq_level_one, ← w.prime_power_residue_eq_tower_hom hS,
    ← w.cast_prime_power_residue hS (Nat.succ_pos n), castHom_apply, cast_eq_val, val_natCast, pow_one,
    castHom_apply, cast_eq_val, ← CharP.cast_eq_mod (primeFieldAlgClosure P) (P : ℕ)]

open ZMod in
/-- The residue of the window coefficient factors as the normalized coefficient times the reduced local divisor quotient. -/
theorem window_coefficient_residue_factor (hIn : w.HasFiniteSupportBound ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) l :
    w.ι P (hIn hP) (T.chartTransformedFamily l) = (((T.localScaleFactor P n).val : ℕ) : primeFieldAlgClosure P) * ((T.assemblePairingCoordinates P n l : ℤ) : primeFieldAlgClosure P) := by
  rw [residue_embedding_eq_cast_tower (n := n), assemblePairingCoordinates, Int.cast_natCast]
  simp only [← cast_eq_val,
    ← castHom_apply (h := dvd_pow_self (P : ℕ) (Nat.succ_ne_zero n))]
  rw [← map_mul, ← mul_assoc, mul_inv_of_unit _ (T.perturbed_residue_eq_prime_mul_unit hIn hP hn).1, one_mul]

open ZMod Nat in
/-- Rescaling the second residue coordinate transfers the uniform approximation to the normalized integer-valued triple variables. -/
theorem residue_approx_normalized_triple (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] [NeZero ((P : ℕ) ^ n)] (hIn : w.HasFiniteSupportBound ω)
    (hP : P ∈ ω.S) (hn : 1 ≤ n) {τ : ℝ} {E : Fin 2 → DigitSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hE : w.IsApproximateUniformResidueFamily P n τ E (T.V β N')) :
    ShuktaAnalysis.IsApproximateUniformResidueFamily τ ![E 0, T.rescaleDifferenceResidue P n (E 1)] (T.normalizedTripleResiduePair β N' P n) := by
  let c := castHom (pow_dvd_pow (P : ℕ) (le_succ n)) (ZMod ((P : ℕ) ^ n))
  have hi := inv_mul_of_unit _ (T.divisor_residue_is_unit (n := n) hIn hP)
  let m := c (T.localScaleFactor P n * (T.divisorResidue P n)⁻¹)
  have hc : IsUnit m := ((T.perturbed_residue_eq_prime_mul_unit hIn hP hn).1.mul (isUnit_iff_exists_inv.2 ⟨_, hi⟩)).map c
  have hval (a : ZMod ((P : ℕ) ^ (n + 1))) : ((a.val : ℤ) : ZMod ((P : ℕ) ^ n)) = c a := by
    simp only [Int.cast_natCast, c, castHom_apply, cast_eq_val]
  have hr := w.cast_prime_power_residue (hIn hP) (le_succ n)
  have hd o : ((T.normalizedTripleResiduePair β N' P n 1 o : ℤ) : ZMod ((P : ℕ) ^ n)) =
      m * w.readIndexedCoordinate P n (T.V β N' 1 o) := by
    simp only [normalizedTripleResiduePair, normalizedDifferenceResidue, hval, map_mul, c, hr, m, V,
      Matrix.cons_val_one, Matrix.cons_val_zero]
  refine ⟨IsLocallyUniform.uniform_of_same_fibers hE.1 (fun o o' ↦ ?_), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · simp only [funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, rescaleDifferenceResidue]
    change _ ↔ (_ ∧ m * E 1 o = m * E 1 o')
    simp only [hc.mul_right_inj]
  · simpa only [normalizedTripleResiduePair, reduceIntVariable, Matrix.cons_val_zero, hval, c, hr, V] using hE.2 0
  · change uniformEventProb (fun o ↦ m * E 1 o ≠ _) ≤ τ
    simpa only [reduceIntVariable, hd, ne_eq, hc.mul_right_inj] using hE.2 1

end ShuktaAnalyticData.TripleDivisorWitness

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FieldWindowNumericBounds

private theorem inverse_scale_bounds {S u : ℝ} (hS : 100 ≤ S) (hu : S⁻¹ = u) :
    S * u = 1 ∧ 0 < u ∧ u ≤ 1 / 100 := by
  subst u
  have hp : 0 < S := by linarith
  exact ⟨mul_inv_cancel₀ hp.ne', inv_pos.2 hp, by simpa using inv_anti₀ (by norm_num) hS⟩

open Nat in
theorem exists_scale_budget {S t u c r} {k Y P d H : ℕ} (hS : 100 ≤ S) (hu : S⁻¹ = u) (hc : c ^ 10 ≤ S)
    (hc1 : 100 ≤ c) (hDerivedBoundOrVanishing : 1 ≤ d) (ht : S ^ (300 * d) ≤ t) (hk : S ^ (300 * d) ≤ (k : ℝ))
    (hY : ((k : ℝ) * t) ^ (300 * d) ≤ Y) (hWindowBaseLtPrime : Y < P) (scaleCutoff : r = (Y : ℝ) ^ ((d : ℝ)⁻¹))
    (hEvaluationRewrite : H = ⌊r * u ^ 200⌋₊) :
    (1 ≤ H ∧ k ≤ H ∧ 2 * H ^ d + k + 1 ≤ P ∧ 3 * c ^ 2 * (H : ℝ) ≤ r ∧
      (2 * c ^ 3 * (H : ℝ)) ^ d < P ∧ 2 * c * r ≤ (Y : ℝ) ^ 2) ∧
      (1 : ℝ) ≤ H ∧ (k : ℝ) ^ 4 * S ^ 800 ≤ 2 * H ∧ r * u ^ 200 ≤ 2 * H ∧ 0 ≤ r ∧ S ^ 1000 ≤ Y := by
  have hS1 : 1 ≤ S := by linarith
  have cp {j : ℕ} (hj : j ≤ 10) : c ^ j ≤ S :=
    (pow_le_pow_right₀ (by linarith) hj).trans hc
  have hd0 : d ≠ 0 := by omega
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
  obtain ⟨he, hu0, hu1⟩ := inverse_scale_bounds hS hu
  have hu' : u ≤ 1 := by linarith
  have small (j : ℕ) (hj : 1 ≤ j) : u ^ j ≤ 1 / 100 :=
    (pow_le_pow_of_le_one hu0.le hu' hj).trans (by simpa using hu1)
  have hk1 := (one_le_pow₀ hS1).trans hk
  have ht1 := (one_le_pow₀ hS1).trans ht
  have hr : (k : ℝ) ^ 4 * S ^ 1000 ≤ r := calc
    _ ≤ ((k : ℝ) * t) ^ 4 := by
      rw [mul_pow]
      gcongr
      exact (pow_le_pow_right₀ hS1 (show 1000 ≤ 300 * d * 4 by omega)).trans
        (by rw [pow_mul]; gcongr)
    _ ≤ _ := by
      rw [scaleCutoff, Real.le_rpow_inv_iff_of_pos (by positivity) (cast_nonneg _) hd,
        Real.rpow_natCast, ← pow_mul]
      exact (pow_le_pow_right₀ (by bound) (by omega)).trans hY
  have hR : S ^ 1000 ≤ r := (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hk1)).trans hr
  have hS' : S ≤ r := (le_self_pow₀ hS1 (by decide)).trans hR
  have hr1 := hS1.trans hS' 
  have hrd : r ^ d = Y := scaleCutoff ▸ Real.rpow_inv_natCast_pow (cast_nonneg _) hd0
  have hrY : r ≤ Y := hrd ▸ le_self_pow₀ hr1 hd0
  have hf : (k : ℝ) ^ 4 * S ^ 800 ≤ r * u ^ 200 := by
    have e : S ^ 1000 * u ^ 200 = S ^ 800 := by grind
    simpa only [mul_assoc, e] using mul_le_mul_of_nonneg_right hr (pow_nonneg hu0.le 200)
  have hk4 := le_self_pow₀ hk1 (by decide : 4 ≠ 0)
  have hb : (k : ℝ) * 100 ≤ r * u ^ 200 := calc
    _ ≤ (k : ℝ) ^ 4 * S ^ 800 := by gcongr; exact hS.trans (le_self_pow₀ hS1 (by decide))
    _ ≤ _ := hf
  have hH : (H : ℝ) ≤ r * u ^ 200 := hEvaluationRewrite ▸ floor_le (by positivity)
  have hg : r * u ^ 200 < (H : ℝ) + 1 := by bound
  have hkH : (k : ℝ) ≤ H := by linarith
  have hH1 := hk1.trans hkH
  have hYP : (Y : ℝ) + 1 ≤ P := by exact_mod_cast hWindowBaseLtPrime
  have hP : 2 * H ^ d + k + 1 ≤ P := by
    have hHd : (H : ℝ) ^ d ≤ Y * (1 / 100) := by
      refine (pow_le_pow_left₀ (by positivity) hH _).trans ?_
      rw [mul_pow, ← pow_mul, hrd]
      gcongr
      exact small _ (by omega)
    have hHd' := hkH.trans (le_self_pow₀ hH1 hd0)
    exact_mod_cast (show 2 * (H : ℝ) ^ d + k + 1 ≤ P by linarith)
  have budget (j : ℕ) (hj : j ≤ 10) : c ^ j * (H : ℝ) ≤ r / 100 := calc
    _ ≤ S * (r * u ^ 200) := mul_le_mul (cp hj) hH (by positivity) (by positivity)
    _ = r * u ^ 199 := by grind
    _ ≤ _ := by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (small 199 (by decide)) (show 0 ≤ r by positivity)
  have hP' : (2 * c ^ 3 * (H : ℝ)) ^ d < P := calc
    _ ≤ r ^ d := pow_le_pow_left₀ (by positivity) (by linarith [budget 3 (by decide)]) _
    _ < _ := by linarith only [hrd, hYP]
  have h2cr : 2 * c * r ≤ (Y : ℝ) ^ 2 := by
    rw [pow_two]
    gcongr
    linarith [show 2 * c ≤ S by nlinarith [cp (by decide : 2 ≤ 10)]]
  exact ⟨⟨by exact_mod_cast hH1, by exact_mod_cast hkH, hP, by linarith [budget 2 (by decide)], hP', h2cr⟩,
    hH1, by linarith, by linarith, by positivity, hR.trans hrY⟩

open Real in
/-- Bounds the combined mismatch by an inverse power and its entropy radius by four times a smaller inverse power. -/
theorem mismatch_and_entropy_radius_bounds {S u c τ η x₀ x₁ l} {d : ℕ} (hS : 100 ≤ S) (hu : S⁻¹ = u) (hc : c ^ 10 ≤ S)
    (hc1 : 100 ≤ c) (hd : (d : ℝ) ≤ c) (hFirstComponentCondition : 0 ≤ x₀) (h0 : x₀ ≤ u ^ 1000) (hAuxiliaryNumericBound : 0 ≤ x₁)
    (h1 : x₁ ≤ u ^ 1000) (hl : l ≤ S / 2) (hCombinedMismatchFormula : τ = 4 * x₀ + 4 * d * (8 * c ^ 7 * u ^ 200 + x₁))
    (eη : η = 2 * sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * (2 * l + 2))) :
    0 ≤ τ ∧ τ ≤ u ^ 190 ∧ η ≤ 4 * u ^ 73 := by
  obtain ⟨he, hu0, hu1⟩ := inverse_scale_bounds hS hu
  have uc : u ≤ 1 := by linarith
  have up := pow_right_anti₀ hu0.le uc
  have hc1' : 1 ≤ c := by linarith
  have hdS := hd.trans ((le_self_pow₀ hc1' (by decide : 10 ≠ 0)).trans hc)
  have hc7 := (pow_le_pow_right₀ hc1' (by decide : 7 ≤ 10)).trans hc
  have hx : 0 ≤ 8 * c ^ 7 * u ^ 200 + x₁ := by positivity
  have ht0 : 0 ≤ τ := by nlinarith
  have ht : τ ≤ 40 * u ^ 198 := by
    have h := mul_le_mul_of_nonneg_right hc7 (pow_nonneg hu0.le 200)
    have hX : 8 * c ^ 7 * u ^ 200 + x₁ ≤ 8 * S * u ^ 200 + u ^ 1000 := by linarith
    have hp : S ^ 2 * u ^ 200 = u ^ 198 := by grind
    have hq := up (show 198 ≤ 999 by decide)
    nlinarith
  have h196 : τ ≤ u ^ 196 := ht.trans (by
    rw [show (198 : ℕ) = 196 + 2 by decide, pow_add, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by nlinarith))
  have h147 : τ ^ ((3 : ℝ) / 4) ≤ u ^ 147 := calc
    _ ≤ (u ^ 196) ^ ((3 : ℝ) / 4) := by gcongr
    _ = _ := by
      rw [← rpow_natCast u 196, ← rpow_mul hu0.le, ← rpow_natCast u 147]
      norm_num
  refine ⟨ht0, h196.trans (up (by decide)), ?_⟩
  rw [eη, show 4 * u ^ 73 = 2 * (2 * u ^ 73) by ring, mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)]
  rw [sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h : τ * (2 * l + 2) ≤ u ^ 196 * (S + 2) := by nlinarith
  have h195 : S * u ^ 196 = u ^ 195 := by grind
  nlinarith [up (show 148 ≤ 195 by decide)]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FieldWindowNumericBounds
end
end
end
