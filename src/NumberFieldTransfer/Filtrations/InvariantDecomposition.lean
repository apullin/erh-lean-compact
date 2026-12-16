module

public import NumberFieldTransfer.Nodes.LevelTransitions
public import Filtration.Valued.OppositePairings
public import Mathlib
public import Filtration.Valued.ConvolutionMetric
import Filtration.Valued.SlopeMeasures
import ShuktaDegree.Elimination.LocalMatrixDefects
public import DigitFiltration.Probability.StabilizerGeometry
public import NumberFieldTransfer.Scalars.PrimeComponents
public import NumberFieldTransfer.Scalars.IntegralCoordinates
public import Filtration.Partition.GaussianPairLaws
public import DigitFiltration.Profiles.FiberFieldExpansion
public import DigitFiltration.Probability.SampleSpaces
public import RankedSubspace.IndependentSublattices
public import DigitFiltration.Replication.IndependentCones
import ShuktaDegree.AdelicConstruction
import Ultraproduct.TightFiltrations
public import NumberFieldTransfer.Nodes.ReductionErrors
import Filtration.Valued.StepComparisons
public import DigitFiltration.Equivariance.PrimePowerActions
import DigitFiltration.Profiles.CombinationCores
import DigitFiltration.Windows.AnalyticSetup
import Filtration.Geometry.CatZeroSpaces
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Data.Real.Archimedean
public import Shukta.AnalyticPrerequisites
public import Amplification.Windows.InterpolationScales
public import NumberFieldTransfer.Scalars.StableBlockRanks
public import PrimeEstimate.QuarticSmoothing
public import DigitFiltration.Projective.SectionSplitting
public import Mathlib.NumberTheory.NumberField.House
public import DigitFiltration.Shears.CarrylessComparison

/-! Decomposes filtrations into invariant and orthogonal components, constructs fixed atoms, and bounds degrees using finite generated step sets. -/

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations MetricCone

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem invariant_projection_is_fixed (x : h.W.M.F) : IsGloballyDigitFixed (projGloballyFixed x) :=
  (proj_closed_cone_properties (globally_fixed_is_closed_cone (X := h.W.M.F)).1 (globally_fixed_is_closed_cone (X := h.W.M.F)).2 x).1

theorem pairing_fixed_eq_projection_pairing (x p : h.W.M.F) (hp : IsGloballyDigitFixed p) : conePairing x p = conePairing (projGloballyFixed x) p := by
  obtain ⟨p', hp', -, hsum⟩ := h.exists_invariant_box_antipode p hp
  have hc := proj_closed_cone_properties (globally_fixed_is_closed_cone (X := h.W.M.F)).1 (globally_fixed_is_closed_cone (X := h.W.M.F)).2 x
  have h1 : conePairing x p ≤ conePairing (projGloballyFixed x) p := hc.2.2.1 p hp
  have h2 : conePairing x p' ≤ conePairing (projGloballyFixed x) p' := hc.2.2.1 p' hp'
  have h3 := hsum x
  have h4 := hsum (projGloballyFixed x)
  linarith

theorem nonpositive_on_fixed_iff_proj_eq_zero (x : h.W.M.F) : IsNonpositiveOnFixedPoints x ↔ ∀ p : h.W.M.F, IsGloballyDigitFixed p → conePairing x p = 0 := by
  constructor
  · intro hx p hp
    obtain ⟨p', hp', -, hsum⟩ := h.exists_invariant_box_antipode p hp
    have h1 := hx p hp
    have h2 := hx p' hp'
    have h3 := hsum x
    linarith
  · intro hx p hp
    exact (hx p hp).le

theorem replication_bound_smul_box : IsClosed {x : h.W.M.F | IsNonpositiveOnFixedPoints x} ∧ (∀ x y : h.W.M.F, IsNonpositiveOnFixedPoints x → IsNonpositiveOnFixedPoints y → IsNonpositiveOnFixedPoints (x ⊞₂ y)) ∧
    ∀ (c : ℝ≥0) (x : h.W.M.F), IsNonpositiveOnFixedPoints x → IsNonpositiveOnFixedPoints (c • x) := by
  refine ⟨is_closed_nonpositive_on_fixed, fun x y hx hy => ?_, fun c x hx => hx.smul c⟩
  intro p hp
  rw [(h.box_pairing_assoc_dist_of_fixed p hp x y).1]
  have h1 := hx p hp
  have h2 := hy p hp
  linarith

theorem invariant_projection_eq_of_pairings (z q : h.W.M.F) (hq : IsGloballyDigitFixed q) (e : ∀ u : h.W.M.F, IsGloballyDigitFixed u → conePairing z u = conePairing q u) :
    projGloballyFixed z = q := by
  have h1 : projGloballyFixed z = projGloballyFixed q := proj_eq_of_pairing_eq_on_cone (globally_fixed_is_closed_cone (X := h.W.M.F)).1 (globally_fixed_is_closed_cone (X := h.W.M.F)).2 e
  rw [h1]
  exact CompleteCAT0Space.proj_eq_self_of_mem_closed_convex ((globally_fixed_is_closed_cone (X := h.W.M.F)).1.is_nonempty_closed_geodesic_convex (globally_fixed_is_closed_cone (X := h.W.M.F)).2) hq

/-- The invariant projection is renaming invariant, preserves convolution and scaling, and is unchanged by renaming its input. -/
theorem invariant_projection_box_smul_rename (x y : h.W.M.F) (c : ℝ≥0) (g : finiteRenamingGroup RichIndex) :
    IsGloballyDigitFixed (projGloballyFixed x) ∧ projGloballyFixed (x ⊞₂ y) = projGloballyFixed x ⊞₂ projGloballyFixed y ∧ projGloballyFixed (c • x) = c • projGloballyFixed x ∧ projGloballyFixed (g • x) = projGloballyFixed x := by
  refine ⟨h.invariant_projection_is_fixed x, ?_, ?_, (global_proj_invariant_under_smul g x).1⟩
  · apply h.invariant_projection_eq_of_pairings
    · exact (globally_fixed_is_closed_cone (X := h.W.M.F)).1.box _ (h.invariant_projection_is_fixed x) _ (h.invariant_projection_is_fixed y)
    · intro u hu
      rw [(h.box_pairing_assoc_dist_of_fixed u hu x y).1, (h.box_pairing_assoc_dist_of_fixed u hu (projGloballyFixed x) (projGloballyFixed y)).1, ← h.pairing_fixed_eq_projection_pairing x u hu,
        ← h.pairing_fixed_eq_projection_pairing y u hu]
  · apply h.invariant_projection_eq_of_pairings
    · exact (globally_fixed_is_closed_cone (X := h.W.M.F)).1.smul c _ (h.invariant_projection_is_fixed x)
    · intro u hu
      rw [cone_pairing_smul_left, cone_pairing_smul_left, ← h.pairing_fixed_eq_projection_pairing x u hu]

def extensionRules (x : h.W.M.F) : h.W.M.F := x ⊞₂ (h.exists_invariant_box_antipode (projGloballyFixed x) (h.invariant_projection_box_smul_rename x x 0 1).1).choose

/-- The invariant projection admits an invariant convolution inverse whose addition yields the orthogonal component. -/
theorem exists_invariant_inverse_for_projection (x : h.W.M.F) : ∃ p' : h.W.M.F, IsGloballyDigitFixed p' ∧ projGloballyFixed x ⊞₂ p' = 0 ∧
    (∀ y : h.W.M.F, conePairing y (projGloballyFixed x) + conePairing y p' = 0) ∧ h.extensionRules x = x ⊞₂ p' := by
  obtain ⟨a, b, c⟩ := (h.exists_invariant_box_antipode (projGloballyFixed x) (h.invariant_projection_box_smul_rename x x 0 1).1).choose_spec
  exact ⟨_, a, b, c, rfl⟩

theorem chosen_invariant_antipode_congr {a b : h.W.M.F} (ha : IsGloballyDigitFixed a) (hb : IsGloballyDigitFixed b) (e : a = b) :
    (h.exists_invariant_box_antipode a ha).choose = (h.exists_invariant_box_antipode b hb).choose := by
  subst e
  rfl

theorem pairing_box_fixed_right_add (q : h.W.M.F) (hq : IsGloballyDigitFixed q) (z n : h.W.M.F) :
    conePairing z (n ⊞₂ q) = conePairing z n + conePairing z q := by
  obtain ⟨q', -, hPreservedCondition, hsum⟩ := h.exists_invariant_box_antipode q hq
  have hAntipodeIdentity : q ⊞₂ q' = 0 := hPreservedCondition
  exact FlatLocus.pairing_sum_le_pairing_box hAntipodeIdentity (hsum n) (hsum z)

/-- The cone pairing of two decomposed filtrations is the sum of the orthogonal-component pairing and the invariant-component pairing. -/
theorem pairing_box_orthogonal_fixed_add (n n' q q' : h.W.M.F) (hn : IsNonpositiveOnFixedPoints n) (hn' : IsNonpositiveOnFixedPoints n') (hq : IsGloballyDigitFixed q) (hq' : IsGloballyDigitFixed q') :
    conePairing (n ⊞₂ q) (n' ⊞₂ q') = conePairing n n' + conePairing q q' := by
  rw [h.pairing_box_fixed_right_add q' hq', (h.box_pairing_assoc_dist_of_fixed q' hq' n q).1, (h.nonpositive_on_fixed_iff_proj_eq_zero n).1 hn q' hq', cone_pairing_comm (n ⊞₂ q) n',
    h.pairing_box_fixed_right_add q hq, (h.nonpositive_on_fixed_iff_proj_eq_zero n').1 hn' q hq, cone_pairing_comm n' n]
  ring

/-- Squared distances between convolutions of orthogonal and invariant components equal the sum of the squared component distances. -/
theorem dist_sq_box_orthogonal_fixed_add (n n' q q' : h.W.M.F) (hn : IsNonpositiveOnFixedPoints n) (hn' : IsNonpositiveOnFixedPoints n') (hq : IsGloballyDigitFixed q) (hq' : IsGloballyDigitFixed q') :
    dist (n ⊞₂ q) (n' ⊞₂ q') ^ 2 = dist n n' ^ 2 + dist q q' ^ 2 := by
  have e1 := dist_sq_eq_norm_sq_sub_pairing (n ⊞₂ q) (n' ⊞₂ q')
  have e2 := dist_sq_eq_norm_sq_sub_pairing n n'
  have hFirstDerivedBound := dist_sq_eq_norm_sq_sub_pairing q q'
  have s1 := h.pairing_box_orthogonal_fixed_add n n' q q' hn hn' hq hq'
  have s2 := h.pairing_box_orthogonal_fixed_add n n q q hn hn hq hq
  have hInstantiatedEstimate := h.pairing_box_orthogonal_fixed_add n' n' q' q' hn' hn' hq' hq'
  rw [cone_pairing_self, cone_pairing_self, cone_pairing_self] at s2 hInstantiatedEstimate
  linarith

theorem dist_orthogonal_box_fixed_eq_norm (n q : h.W.M.F) (hn : IsNonpositiveOnFixedPoints n) (hq : IsGloballyDigitFixed q) : dist n (n ⊞₂ q) = radialNorm q := by
  have e := h.dist_sq_box_orthogonal_fixed_add n n 0 q hn hn (globally_fixed_is_closed_cone (X := h.W.M.F)).1.zero hq
  rw [box_zero_right, dist_self] at e
  have hScalarSignOrAnnihilation : 0 ≤ radialNorm q := dist_nonneg
  have e' : dist n (n ⊞₂ q) ^ 2 = radialNorm q ^ 2 := by
    rw [e, dist_comm]
    show (0 : ℝ) ^ 2 + dist q 0 ^ 2 = dist q 0 ^ 2
    ring
  nlinarith [dist_nonneg (x := n) (y := n ⊞₂ q)]

/-- Every filtration splits as the convolution of its orthogonal and invariant components, with distance to the orthogonal component equal to the invariant norm. -/
theorem orthogonal_projection_decomposition (x : h.W.M.F) : IsNonpositiveOnFixedPoints (h.extensionRules x) ∧ x = h.extensionRules x ⊞₂ projGloballyFixed x ∧ dist (h.extensionRules x) x = radialNorm (projGloballyFixed x) := by
  obtain ⟨p', hp', hPreservedCondition, hsum, hrc⟩ := h.exists_invariant_inverse_for_projection x
  have hn : IsNonpositiveOnFixedPoints (h.extensionRules x) := by
    intro p hp
    have e : conePairing (h.extensionRules x) p = 0 := by
      rw [hrc, (h.box_pairing_assoc_dist_of_fixed p hp x p').1, h.pairing_fixed_eq_projection_pairing x p hp, ← (h.box_pairing_assoc_dist_of_fixed p hp (projGloballyFixed x) p').1, hPreservedCondition,
        cone_pairing_zero_left]
    exact e.le
  have hx : x = h.extensionRules x ⊞₂ projGloballyFixed x := by
    have hInducedComparison : p' ⊞₂ projGloballyFixed x = 0 := by rw [cone_box_comm]; exact hPreservedCondition
    have embedTransportSlot : FlatLocus p' (projGloballyFixed x) x := by
      show conePairing x p' + conePairing x (projGloballyFixed x) = 0
      rw [add_comm]
      exact hsum x
    rw [hrc]
    exact (FlatLocus.box_cancel_opposite_translation hInducedComparison embedTransportSlot).symm
  refine ⟨hn, hx, ?_⟩
  have e := h.dist_orthogonal_box_fixed_eq_norm (h.extensionRules x) (projGloballyFixed x) hn (h.invariant_projection_is_fixed x)
  rw [← hx] at e
  exact e

/-- The orthogonal component preserves finite coordinate support and measurability with respect to a given digit map. -/
theorem orthogonal_component_preserves_support (x : h.W.M.F) (I : Finset RichIndex) {Γ : Type} (Z : DigitSampleSpace → Γ) :
    (IsFixedOffCoordinates I x → IsFixedOffCoordinates I (h.extensionRules x)) ∧ (IsFixedOverVariable Z x → IsFixedOverVariable Z (h.extensionRules x)) := by
  obtain ⟨p', hp', -, -, hrc⟩ := h.exists_invariant_inverse_for_projection x
  constructor
  · intro hl g I' hg hd
    rw [hrc, smul_box_eq, hl g I' hg hd, hp' g]
  · intro hf g hg
    rw [hrc, smul_box_eq, hf g hg, hp' g]

theorem orthogonal_projection_rename_eq (g : finiteRenamingGroup RichIndex) (x : h.W.M.F) : h.extensionRules (g • x) = g • h.extensionRules x := by
  have hc := h.chosen_invariant_antipode_congr (h.invariant_projection_box_smul_rename (g • x) (g • x) 0 1).1 (h.invariant_projection_box_smul_rename x x 0 1).1 (global_proj_invariant_under_smul g x).1
  have hinv : IsGloballyDigitFixed (h.exists_invariant_box_antipode (projGloballyFixed x) (h.invariant_projection_box_smul_rename x x 0 1).1).choose :=
    (h.exists_invariant_box_antipode (projGloballyFixed x) (h.invariant_projection_box_smul_rename x x 0 1).1).choose_spec.1
  show g • x ⊞₂ (h.exists_invariant_box_antipode (projGloballyFixed (g • x)) (h.invariant_projection_box_smul_rename (g • x) (g • x) 0 1).1).choose =
    g • (x ⊞₂ (h.exists_invariant_box_antipode (projGloballyFixed x) (h.invariant_projection_box_smul_rename x x 0 1).1).choose)
  rw [hc, smul_box_eq, hinv g]

theorem dist_orthogonal_projection_le (x y : h.W.M.F) : dist (h.extensionRules x) (h.extensionRules y) ≤ dist x y := by
  obtain ⟨hnx, hx, -⟩ := h.orthogonal_projection_decomposition x
  obtain ⟨hny, hy, -⟩ := h.orthogonal_projection_decomposition y
  have e := h.dist_sq_box_orthogonal_fixed_add (h.extensionRules x) (h.extensionRules y) (projGloballyFixed x) (projGloballyFixed y) hnx hny (h.invariant_projection_is_fixed x)
    (h.invariant_projection_is_fixed y)
  rw [← hx, ← hy] at e
  nlinarith [dist_nonneg (x := h.extensionRules x) (y := h.extensionRules y), dist_nonneg (x := x) (y := y),
    sq_nonneg (dist (projGloballyFixed x) (projGloballyFixed y))]

theorem orthogonal_projection_eq_of_orthogonal (x : h.W.M.F) (hx : IsNonpositiveOnFixedPoints x) : h.extensionRules x = x := by
  have h0 : projGloballyFixed x = 0 := (Shukta.DigitFiltrations.nonpositive_on_fixed_iff_proj_eq_zero x).1 hx
  have e := (h.orthogonal_projection_decomposition x).2.1
  rw [h0, box_zero_right] at e
  exact e.symm

end Ext

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations MetricCone

theorem exists_slope_nonatom_in_Ioo {Λ : Type*} [NormalizedCompleteValuedLattice Λ] (x : ValuedFiltration Λ) (a b : ℝ) (hab : a < b) :
    ∃ c ∈ Set.Ioo a b, x.slopeMeasure {c} = 0 := by
  have hSideCondition : MeasureTheory.volume (Set.Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
  obtain ⟨c, hc, hc'⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae hSideCondition
    (MeasureTheory.ae_restrict_of_ae (ValuedFiltration.FiltrationPairingTheory.ae_slope_measure_singleton_eq_zero x))
  exact ⟨c, hc, hc'⟩

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

/-- A unit subspace is fixed by every finite renaming of the index set. -/
def IsRenamingFixedSubspace (S : h.W.M.Sub Unit) : Prop := ∀ g : finiteRenamingGroup RichIndex, (h.W.act.hom g).app Unit S = S

/-- A family of nonzero fixed atoms gives pairwise disjoint components whose intersection ranks sum to the rank of every unit subspace. -/
structure IsFixedAtomDecomposition (k : ℕ) (A : Fin k → h.W.M.Sub Unit) : Prop where
  fixed : ∀ j, h.IsRenamingFixedSubspace (A j)
  ne_bot : ∀ j, A j ≠ ⊥
  sum : ∀ T : h.W.M.Sub Unit, ∑ j, RankedSubspaceSystem.subspaceRank (T ⊓ A j) = RankedSubspaceSystem.subspaceRank T
  disjoint_base_supports : ∀ i j, i ≠ j → A i ⊓ A j = ⊥
  atom : ∀ S, h.IsRenamingFixedSubspace S → ∀ j, A j ⊓ S = ⊥ ∨ A j ⊓ S = A j

theorem renaming_unit_top_bot_eq (g : finiteRenamingGroup RichIndex) :
    (h.W.act.hom g).app Unit ⊤ = ⊤ ∧ (h.W.act.hom g).app Unit ⊥ = ⊥ := by
  have e : ∀ a, (h.W.act.hom g).app Unit ((0 : h.W.M.F).step a) = (0 : h.W.M.F).step a := fun a => by
    rw [← FilteredSubspaceSystem.filtration_action_step, FilteredSubspaceSystem.filtration_action_zero]
  have e0 := e 0
  have e1 := e 1
  rw [ValuedFiltration.zero_filtration_step, if_pos le_rfl] at e0
  rw [ValuedFiltration.zero_filtration_step, if_neg (by norm_num)] at e1
  exact ⟨e0, e1⟩

theorem renaming_step_filtration_eq (g : finiteRenamingGroup RichIndex) (S : h.W.M.Sub Unit) :
    g • (ValuedFiltration.unitStep S : h.W.M.F) = ValuedFiltration.unitStep ((h.W.act.hom g).app Unit S) := by
  obtain ⟨ht, hb⟩ := h.renaming_unit_top_bot_eq g
  apply ValuedFiltration.ext
  funext a
  rw [FilteredSubspaceSystem.smul_eq_act_on_filtration, FilteredSubspaceSystem.filtration_action_step]
  by_cases h0 : a ≤ 0
  · rw [ValuedFiltration.unit_step_eq_top_of_nonpos _ h0, ValuedFiltration.unit_step_eq_top_of_nonpos _ h0, ht]
  · by_cases h1 : a ≤ 1
    · rw [ValuedFiltration.unit_step_eq_element_of_pos_le_one _ (lt_of_not_ge h0) h1, ValuedFiltration.unit_step_eq_element_of_pos_le_one _ (lt_of_not_ge h0) h1]
    · rw [ValuedFiltration.unit_step_eq_bot_of_one_lt _ (lt_of_not_ge h1), ValuedFiltration.unit_step_eq_bot_of_one_lt _ (lt_of_not_ge h1), hb]

theorem fixed_subspace_iff_step_filtration_fixed (S : h.W.M.Sub Unit) : h.IsRenamingFixedSubspace S ↔ IsGloballyDigitFixed (ValuedFiltration.unitStep S : h.W.M.F) := by
  constructor
  · intro hS g
    rw [h.renaming_step_filtration_eq, hS g]
  · intro hS g
    have e := congrArg (fun y : h.W.M.F => y.step 1) ((h.renaming_step_filtration_eq g S).symm.trans (hS g))
    simpa only [ValuedFiltration.unit_step_eq_element_of_pos_le_one _ one_pos le_rfl] using e

theorem fixed_filtration_step_renaming_fixed (p : h.W.M.F) (hp : IsGloballyDigitFixed p) (a : ℝ) : h.IsRenamingFixedSubspace (p.step a) := fun g => by
  rw [← FilteredSubspaceSystem.filtration_action_step, ← FilteredSubspaceSystem.smul_eq_act_on_filtration, hp g]

theorem is_renaming_fixed_subspace_inf {S T : h.W.M.Sub Unit} (hS : h.IsRenamingFixedSubspace S) (hT : h.IsRenamingFixedSubspace T) :
    h.IsRenamingFixedSubspace (S ⊓ T) := fun g => by
  have k : RankedSubspaceSystem.IsRankPreservingHom (h.W.act.hom g) := h.W.subspace_action_preserves_rank g
  have e := k.rank_preserving_hom_app_iInf (ι := Unit) (fun b : Bool => cond b S T)
  rw [iInf_bool_eq, iInf_bool_eq] at e
  simpa [hS g, hT g] using e

theorem field_unit_top_rank_eq_one : RankedSubspaceSystem.subspaceRank (⊤ : h.W.M.Sub Unit) = 1 := by
  rw [RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, h.W.mass, Fintype.card_unit]; norm_num

theorem field_unit_rank_nonneg (S : h.W.M.Sub Unit) : 0 ≤ RankedSubspaceSystem.subspaceRank S := by
  have := RankedSubspaceSystem.strictMono_subspace_rank.monotone (bot_le : (⊥ : h.W.M.Sub Unit) ≤ S)
  rwa [RankedSubspaceSystem.subspace_rank_bot] at this

theorem field_unit_rank_pos_of_ne_bot (S : h.W.M.Sub Unit) (h0 : S ≠ ⊥) : 0 < RankedSubspaceSystem.subspaceRank S := by
  have := RankedSubspaceSystem.strictMono_subspace_rank (bot_lt_iff_ne_bot.2 h0)
  rwa [RankedSubspaceSystem.subspace_rank_bot] at this

theorem step_pairing_nonneg_of_nonneg_slopes (S : h.W.M.Sub Unit) (y : h.W.M.F) (hy : ∀ a ≤ 0, y.step a = ⊤) :
    0 ≤ conePairing (ValuedFiltration.unitStep S) y := by
  rw [ValuedFiltration.pairing_unit_step_eq_integral_val_inf]
  apply MeasureTheory.integral_nonneg
  intro a
  simp only [Pi.zero_apply]
  by_cases ha : a ≤ 0
  · simp only [hy a ha, inf_top_eq, if_pos ha, sub_self, le_refl]
  · rw [if_neg ha, sub_zero, RankedSubspaceSystem.lattice_val_eq_subspace_rank]
    exact h.field_unit_rank_nonneg _

/-- A nonzero renaming-invariant unit subspace has rank at least the reciprocal of the basis cardinality. -/
theorem fixed_nonbot_rank_ge_inv_basis_card (S : h.W.M.Sub Unit) (hS : h.IsRenamingFixedSubspace S) (h0 : S ≠ ⊥) :
    1 / (Fintype.card h.D : ℝ) ≤ RankedSubspaceSystem.subspaceRank S := by
  have hp : IsGloballyDigitFixed (ValuedFiltration.unitStep S : h.W.M.F) := (h.fixed_subspace_iff_step_filtration_fixed S).1 hS
  have e := h.sum_galois_pairing_of_renaming_fixed (ValuedFiltration.unitStep S) hp (ValuedFiltration.unitStep S)
  rw [finsum_eq_sum_of_fintype, ValuedFiltration.slope_moment_unit_step, RankedSubspaceSystem.lattice_val_eq_subspace_rank] at e
  have hnn : ∀ σ ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 0 ≤ conePairing (ValuedFiltration.unitStep S) (h.galoisActOnFiltration σ (ValuedFiltration.unitStep S)) :=
    fun σ _ => h.step_pairing_nonneg_of_nonneg_slopes S _ fun a ha => by
      rw [galoisActOnFiltration, ValuedFiltration.step_map_valuation_preserving, ValuedFiltration.unit_step_eq_top_of_nonpos _ ha]; exact h.galois_subspace_unit_top_eq σ
  have h1 : conePairing (ValuedFiltration.unitStep S) (h.galoisActOnFiltration 1 (ValuedFiltration.unitStep S)) = RankedSubspaceSystem.subspaceRank S := by
    rw [(h.galois_filtration_mul_and_one 1 1 _).2, ValuedFiltration.pairing_unit_step_unit_step, inf_idem, RankedSubspaceSystem.lattice_val_eq_subspace_rank]
  have hle := Finset.single_le_sum hnn (Finset.mem_univ (1 : L ≃ₐ[ℚ] L))
  rw [h1, e] at hle
  have hpos := h.field_unit_rank_pos_of_ne_bot S h0
  have h2 : 1 ≤ (Fintype.card h.D : ℝ) * RankedSubspaceSystem.subspaceRank S := by
    by_contra hc
    push_neg at hc
    nlinarith
  have hc : (0 : ℝ) < Fintype.card h.D := by
    by_contra hc
    push_neg at hc
    nlinarith
  exact (div_le_iff₀' hc).2 h2

/-- Every fixed unit subspace has a fixed complement that splits all unit subspaces by intersection. -/
theorem exists_renaming_fixed_complement (S : h.W.M.Sub Unit) (hS : h.IsRenamingFixedSubspace S) :
    ∃ S', h.IsRenamingFixedSubspace S' ∧ S ⊓ S' = ⊥ ∧ ∀ T : h.W.M.Sub Unit, T = (T ⊓ S) ⊔ (T ⊓ S') := by
  have hp : IsGloballyDigitFixed (ValuedFiltration.unitStep S : h.W.M.F) := (h.fixed_subspace_iff_step_filtration_fixed S).1 hS
  obtain ⟨p', hp', hPreservedCondition, hsum⟩ := h.exists_invariant_box_antipode _ hp
  obtain ⟨a, ⟨ha0, hFirstConstraint⟩, hla⟩ := exists_slope_nonatom_in_Ioo (ValuedFiltration.unitStep S : h.W.M.F) 0 1 one_pos
  have hPrimaryStepRepresentation : (ValuedFiltration.unitStep S : h.W.M.F).step a = S := ValuedFiltration.unit_step_eq_element_of_pos_le_one _ ha0 hFirstConstraint.le
  refine ⟨p'.step (-a), h.fixed_filtration_step_renaming_fixed p' hp' _, ?_, fun T => ?_⟩
  · have hc := hPreservedCondition.isCompl_steps_of_atomless_level hla
    rw [hPrimaryStepRepresentation] at hc
    exact hc.inf_eq_bot
  · have hk : ValuedFiltration.IsSplitElement (ValuedFiltration.unitStep S) p' T := hsum (ValuedFiltration.unitStep T)
    have e := (hPreservedCondition.is_split_element_iff_step_decomposition T).1 hk a hla
    rwa [hPrimaryStepRepresentation] at e


/-- A family of nonzero fixed subspaces is pairwise disjoint and decomposes the rank of every unit subspace by intersection. -/
def IsFixedSubspaceDecomposition (k : ℕ) (A : Fin k → h.W.M.Sub Unit) : Prop :=
  (∀ j, h.IsRenamingFixedSubspace (A j)) ∧ (∀ j, A j ≠ ⊥) ∧ (∀ T : h.W.M.Sub Unit, ∑ j, RankedSubspaceSystem.subspaceRank (T ⊓ A j) = RankedSubspaceSystem.subspaceRank T) ∧
    ∀ i j, i ≠ j → A i ⊓ A j = ⊥

theorem fixed_decomposition_card_le_basis_card {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.IsFixedSubspaceDecomposition k A) : k ≤ Fintype.card h.D := by
  obtain ⟨hf, hb, hs, -⟩ := hA
  have e := hs ⊤
  simp only [top_inf_eq] at e
  rw [h.field_unit_top_rank_eq_one] at e
  have hle : ∑ _j : Fin k, (1 / (Fintype.card h.D : ℝ)) ≤ ∑ j, RankedSubspaceSystem.subspaceRank (A j) :=
    Finset.sum_le_sum fun j _ => h.fixed_nonbot_rank_ge_inv_basis_card _ (hf j) (hb j)
  rw [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast Fintype.card_pos_iff.2 h.b.index_nonempty
  rw [mul_one_div, div_le_one hd] at hle
  exact_mod_cast hle

/-- A fixed subspace that properly splits a component refines a fixed decomposition into one with an additional component. -/
theorem exists_fixed_decomposition_refinement {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.IsFixedSubspaceDecomposition k A) (j : Fin k)
    (S : h.W.M.Sub Unit) (hS : h.IsRenamingFixedSubspace S) (h1 : A j ⊓ S ≠ ⊥) (h2 : A j ⊓ S ≠ A j) :
    ∃ B : Fin (k + 1) → h.W.M.Sub Unit, h.IsFixedSubspaceDecomposition (k + 1) B := by
  classical
  obtain ⟨hf, hb, hs, hd⟩ := hA
  obtain ⟨S', hS', hSourceSubspaceLe, hsplit⟩ := h.exists_renaming_fixed_complement S hS
  have hle : ∀ i, Function.update A j (A j ⊓ S) i ≤ A i := fun i => by
    by_cases hi : i = j
    · subst hi; rw [Function.update_self]; exact inf_le_left
    · rw [Function.update_of_ne hi]
  have hlg : ∀ T : h.W.M.Sub Unit,
      RankedSubspaceSystem.subspaceRank (T ⊓ A j) = RankedSubspaceSystem.subspaceRank (T ⊓ (A j ⊓ S)) + RankedSubspaceSystem.subspaceRank (T ⊓ (A j ⊓ S')) := by
    intro T
    have e := hsplit (T ⊓ A j)
    have hbot : (T ⊓ A j ⊓ S) ⊓ (T ⊓ A j ⊓ S') = ⊥ :=
      eq_bot_iff.2 (le_trans (inf_le_inf inf_le_right inf_le_right) hSourceSubspaceLe.le)
    have m := RankedSubspaceSystem.subspace_rank_modular (T ⊓ A j ⊓ S) (T ⊓ A j ⊓ S')
    rw [← e, hbot, RankedSubspaceSystem.subspace_rank_bot, add_zero] at m
    rw [m, inf_assoc, inf_assoc]
  have key : ∀ i, (A j ⊓ S') ⊓ Function.update A j (A j ⊓ S) i = ⊥ := by
    intro i
    by_cases hi : i = j
    · subst hi
      rw [Function.update_self]
      refine eq_bot_iff.2 (le_trans (inf_le_inf inf_le_right inf_le_right) ?_)
      rw [inf_comm]; exact hSourceSubspaceLe.le
    · exact eq_bot_iff.2 (le_trans (inf_le_inf inf_le_left (hle i)) (hd j i (Ne.symm hi)).le)
  refine ⟨Fin.cons (A j ⊓ S') (Function.update A j (A j ⊓ S)), ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [Fin.cons_zero] using h.is_renaming_fixed_subspace_inf (hf j) hS'
    · simp only [Fin.cons_succ]
      by_cases hi : i = j
      · subst hi; rw [Function.update_self]; exact h.is_renaming_fixed_subspace_inf (hf i) hS
      · rw [Function.update_of_ne hi]; exact hf i
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      intro e
      have e' := hsplit (A j)
      rw [e, sup_bot_eq] at e'
      exact h2 e'.symm
    · simp only [Fin.cons_succ]
      by_cases hi : i = j
      · subst hi; rw [Function.update_self]; exact h1
      · rw [Function.update_of_ne hi]; exact hb i
  · intro T
    have e1 : ∑ i, RankedSubspaceSystem.subspaceRank (T ⊓ Function.update A j (A j ⊓ S) i) =
        RankedSubspaceSystem.subspaceRank (T ⊓ (A j ⊓ S)) + ∑ i ∈ Finset.univ.erase j, RankedSubspaceSystem.subspaceRank (T ⊓ A i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have e2 := hs T
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hlg T] at e2
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [e1]
    linarith
  · intro i i' hii'
    induction i using Fin.cases with
    | zero =>
      induction i' using Fin.cases with
      | zero => exact absurd rfl hii'
      | succ i' => simpa only [Fin.cons_zero, Fin.cons_succ] using key i'
    | succ i =>
      induction i' using Fin.cases with
      | zero => simpa only [Fin.cons_zero, Fin.cons_succ, inf_comm] using key i
      | succ i' =>
        simp only [Fin.cons_succ]
        have hSideCondition : i ≠ i' := fun e => hii' (by rw [e])
        exact eq_bot_iff.2 (le_trans (inf_le_inf (hle i) (hle i')) (hd i i' hSideCondition).le)

/-- The fixed unit subspaces admit a decomposition into atoms with at most as many components as the basis cardinality. -/
theorem exists_fixed_atom_decomposition : ∃ k ≤ Fintype.card h.D, ∃ A : Fin k → h.W.M.Sub Unit, h.IsFixedAtomDecomposition k A := by
  classical
  have hd : 1 ≤ Fintype.card h.D := Fintype.card_pos_iff.2 h.b.index_nonempty
  have hP1 : ∃ A : Fin 1 → h.W.M.Sub Unit, h.IsFixedSubspaceDecomposition 1 A := by
    refine ⟨fun _ => ⊤, fun _ g => (h.renaming_unit_top_bot_eq g).1, fun _ e => ?_, fun T => by simp, ?_⟩
    · have e0 : (⊤ : h.W.M.Sub Unit) = ⊥ := e
      have e' := h.field_unit_top_rank_eq_one
      rw [e0, RankedSubspaceSystem.subspace_rank_bot] at e'
      norm_num at e'
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
  obtain ⟨A, hA⟩ := Nat.findGreatest_spec (P := fun k => ∃ A : Fin k → h.W.M.Sub Unit, h.IsFixedSubspaceDecomposition k A) hd hP1
  refine ⟨_, Nat.findGreatest_le _, A, ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2, fun S hS j => ?_⟩⟩
  by_contra hc
  push_neg at hc
  obtain ⟨B, hB⟩ := h.exists_fixed_decomposition_refinement hA j S hS hc.1 hc.2
  have := Nat.le_findGreatest (P := fun k => ∃ A : Fin k → h.W.M.Sub Unit, h.IsFixedSubspaceDecomposition k A)
    (h.fixed_decomposition_card_le_basis_card hB) ⟨B, hB⟩
  omega

/-- If an invariant filtration pairs to zero with each fixed atom, every positive-level step is bottom. -/
theorem fixed_step_eq_bot_of_atom_pairings_zero {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.IsFixedAtomDecomposition k A) (q : h.W.M.F) (hq : IsGloballyDigitFixed q)
    (h0 : ∀ j, conePairing (ValuedFiltration.unitStep (A j)) q = 0) (a : ℝ) (ha : 0 < a) : q.step a = ⊥ := by
  have hMeetFormula : ∀ j, q.step a ⊓ A j = ⊥ := by
    intro j
    rw [inf_comm]
    rcases hA.atom _ (h.fixed_filtration_step_renaming_fixed q hq a) j with e | e
    · exact e
    · exfalso
      have hComponentOrNumericLowerBound : A j ≤ q.step a := by rw [← e]; exact inf_le_right
      have hpos := h.field_unit_rank_pos_of_ne_bot _ (hA.ne_bot j)
      have hint := ValuedFiltration.integrable_centered_val_inf_step (A j) q
      have hic : MeasureTheory.Integrable ((Set.Ioc 0 a).indicator fun _ => RankedSubspaceSystem.subspaceRank (A j)) :=
        (MeasureTheory.integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
          measurableSet_Ioc
      have hmono : ∫ b, (Set.Ioc 0 a).indicator (fun _ => RankedSubspaceSystem.subspaceRank (A j)) b ≤
          ∫ b, (val (A j ⊓ q.step b) - if b ≤ 0 then val (A j) else 0) := by
        refine MeasureTheory.integral_mono hic hint fun b => ?_
        simp only [Set.indicator_apply, Set.mem_Ioc]
        by_cases hb : b ≤ a
        · have hm : A j ⊓ q.step b = A j := inf_eq_left.2 (hComponentOrNumericLowerBound.trans (q.anti hb))
          rw [hm]
          by_cases hWitnessSecondCondition : b ≤ 0
          · rw [if_pos hWitnessSecondCondition, if_neg (fun hh => absurd hh.1 (not_lt.2 hWitnessSecondCondition)), sub_self]
          · rw [if_neg hWitnessSecondCondition, if_pos ⟨lt_of_not_ge hWitnessSecondCondition, hb⟩, sub_zero, RankedSubspaceSystem.lattice_val_eq_subspace_rank]
        · have hWitnessSecondCondition : ¬ b ≤ 0 := fun hh => hb (hh.trans ha.le)
          rw [if_neg (fun hh => hb hh.2), if_neg hWitnessSecondCondition, sub_zero, RankedSubspaceSystem.lattice_val_eq_subspace_rank]
          exact h.field_unit_rank_nonneg _
      rw [MeasureTheory.integral_indicator_const _ measurableSet_Ioc, ← ValuedFiltration.pairing_unit_step_eq_integral_val_inf, h0 j,
        MeasureTheory.measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ha.le, smul_eq_mul] at hmono
      nlinarith
  have e := hA.sum (q.step a)
  simp only [hMeetFormula, RankedSubspaceSystem.subspace_rank_bot, Finset.sum_const_zero] at e
  by_contra hSideCondition
  exact (h.field_unit_rank_pos_of_ne_bot _ hSideCondition).ne e

/-- A renaming-invariant filtration pairing to zero with every fixed atom is zero. -/
theorem fixed_eq_zero_of_atom_pairings_zero {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.IsFixedAtomDecomposition k A) (p : h.W.M.F) (hp : IsGloballyDigitFixed p)
    (h0 : ∀ j, conePairing p (ValuedFiltration.unitStep (A j)) = 0) : p = 0 := by
  obtain ⟨p', hp', hPreservedCondition, hsum⟩ := h.exists_invariant_box_antipode p hp
  have hReindexedWeightCondition : ∀ j, conePairing (ValuedFiltration.unitStep (A j)) p = 0 := fun j => by rw [cone_pairing_comm]; exact h0 j
  have h1 : ∀ j, conePairing (ValuedFiltration.unitStep (A j)) p' = 0 := fun j => by linarith [hsum (ValuedFiltration.unitStep (A j)), hReindexedWeightCondition j]
  have hpos := h.fixed_step_eq_bot_of_atom_pairings_zero hA p hp hReindexedWeightCondition
  have hDerivedCaseBound := h.fixed_step_eq_bot_of_atom_pairings_zero hA p' hp' h1
  have hneg : ∀ a < 0, p.step a = ⊤ := by
    intro a ha
    obtain ⟨c, ⟨hac, hc0⟩, hlc⟩ := exists_slope_nonatom_in_Ioo p a 0 ha
    have hc := hPreservedCondition.isCompl_steps_of_atomless_level hlc
    rw [hDerivedCaseBound (-c) (by linarith)] at hc
    have htop : p.step c = ⊤ := by simpa using hc.sup_eq_top
    exact top_le_iff.1 (by rw [← htop]; exact p.anti hac.le)
  apply ValuedFiltration.ext
  funext a
  rw [ValuedFiltration.zero_filtration_step]
  split_ifs with ha
  · rcases ha.lt_or_eq with ha | ha
    · exact hneg a ha
    · rw [ha, p.left 0]
      exact le_antisymm le_top (le_iInf₂ fun b hb => (hneg b hb).ge)
  · exact hpos a (lt_of_not_ge ha)

/-- Pairings against fixed atoms detect orthogonality, are additive under convolution, and are bounded in absolute value by the invariant projection norm. -/
theorem fixed_atom_pairing_properties {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.IsFixedAtomDecomposition k A) (x y : h.W.M.F) :
    (IsNonpositiveOnFixedPoints x ↔ ∀ j, conePairing x (ValuedFiltration.unitStep (A j)) = 0) ∧
      (∀ j, conePairing (x ⊞₂ y) (ValuedFiltration.unitStep (A j)) = conePairing x (ValuedFiltration.unitStep (A j)) + conePairing y (ValuedFiltration.unitStep (A j))) ∧
      ∀ j, |conePairing x (ValuedFiltration.unitStep (A j))| ≤ radialNorm (projGloballyFixed x) := by
  have hfix : ∀ j, IsGloballyDigitFixed (ValuedFiltration.unitStep (A j) : h.W.M.F) := fun j => (h.fixed_subspace_iff_step_filtration_fixed _).1 (hA.fixed j)
  have hpr : IsGloballyDigitFixed (projGloballyFixed x) := (h.invariant_projection_box_smul_rename x x 0 1).1
  refine ⟨⟨fun hx j => (h.nonpositive_on_fixed_iff_proj_eq_zero x).1 hx _ (hfix j), fun hx => (h.nonpositive_on_fixed_iff_proj_eq_zero x).2 fun p hp => ?_⟩,
    fun j => (h.box_pairing_assoc_dist_of_fixed _ (hfix j) x y).1, fun j => ?_⟩
  · have hz : projGloballyFixed x = 0 := h.fixed_eq_zero_of_atom_pairings_zero hA (projGloballyFixed x) hpr fun j => by
      rw [← h.pairing_fixed_eq_projection_pairing x _ (hfix j)]; exact hx j
    rw [h.pairing_fixed_eq_projection_pairing x p hp, hz, cone_pairing_comm, cone_pairing_zero_right]
  · rw [h.pairing_fixed_eq_projection_pairing x _ (hfix j)]
    have hn : radialNorm (ValuedFiltration.unitStep (A j) : h.W.M.F) ≤ 1 := by
      have e : radialNorm (ValuedFiltration.unitStep (A j) : h.W.M.F) ^ 2 ≤ 1 := by
        rw [← cone_pairing_self, ValuedFiltration.pairing_unit_step_unit_step, inf_idem, RankedSubspaceSystem.lattice_val_eq_subspace_rank, ← h.field_unit_top_rank_eq_one]
        exact RankedSubspaceSystem.strictMono_subspace_rank.monotone le_top
      nlinarith [radial_norm_nonneg (ValuedFiltration.unitStep (A j) : h.W.M.F)]
    calc |conePairing (projGloballyFixed x) (ValuedFiltration.unitStep (A j))| ≤ radialNorm (projGloballyFixed x) * radialNorm (ValuedFiltration.unitStep (A j) : h.W.M.F) := abs_cone_pairing_le_mul_norm _ _
      _ ≤ radialNorm (projGloballyFixed x) * 1 := mul_le_mul_of_nonneg_left hn (radial_norm_nonneg _)
      _ = radialNorm (projGloballyFixed x) := mul_one _

end Ext

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field

namespace NearIdentityMatrices

/-- An error row of absolute sum at most one tenth has dot product bounded in absolute value by one tenth of the vector norm. -/
theorem abs_identity_error_row_dot_le {k : ℕ} (N : Matrix (Fin k) (Fin k) ℝ)
    (hN : ∀ i, ∑ j, |N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤ 1 / 10) (v : Fin k → ℝ) (i : Fin k) :
    |∑ j, (N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j) * v j| ≤ ‖v‖ / 10 := by
  calc |∑ j, (N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j) * v j|
      ≤ ∑ j, |(N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j) * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j| * |v j| := by simp only [abs_mul]
    _ ≤ ∑ j, |N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j| * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
    _ = (∑ j, |N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 / 10 * ‖v‖ := mul_le_mul_of_nonneg_right (hN i) (norm_nonneg _)
    _ = ‖v‖ / 10 := by ring

theorem matrix_action_coord_as_sum {k : ℕ} (N : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) (i : Fin k) :
    ∑ j, N i j * v j = v i + ∑ j, (N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j) * v j := by
  have h1 : ∑ j, (1 : Matrix (Fin k) (Fin k) ℝ) i j * v j = v i := by
    simp [Matrix.one_apply]
  simp only [sub_mul, Finset.sum_sub_distrib, h1]
  ring

/-- The coordinate change under multiplication by a near-identity matrix is at most one tenth of the vector norm. -/
theorem abs_mul_vec_change_le_tenth {k : ℕ} (N : Matrix (Fin k) (Fin k) ℝ)
    (hN : ∀ i, ∑ j, |N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤ 1 / 10) (v w : Fin k → ℝ)
    (statusFlagWeight : ∀ i, ∑ j, N i j * v j = w i) (i : Fin k) : |v i - w i| ≤ ‖v‖ / 10 := by
  have h := abs_identity_error_row_dot_le N hN v i
  have e := matrix_action_coord_as_sum N v i
  rw [statusFlagWeight i] at e
  have : v i - w i = -∑ j, (N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j) * v j := by linarith
  rw [this, abs_neg]
  exact h

/-- A real matrix whose rowwise absolute deviation from the identity is at most one tenth acts injectively on vectors. -/
theorem mul_vec_injective_of_row_error_le {k : ℕ} (N : Matrix (Fin k) (Fin k) ℝ)
    (hN : ∀ i, ∑ j, |N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤ 1 / 10) :
    Function.Injective N.mulVec := by
  intro v w hvw
  have h0 : N.mulVec (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
  have hCoordinateFormula : ∀ i, ∑ j, N i j * (v - w) j = (0 : Fin k → ℝ) i := by
    intro i
    have := congrFun h0 i
    simpa [Matrix.mulVec, dotProduct] using this
  have hle : ‖v - w‖ ≤ ‖v - w‖ / 10 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have := abs_mul_vec_change_le_tenth N hN (v - w) 0 hCoordinateFormula i
    simpa [Real.norm_eq_abs] using this
  have hz : ‖v - w‖ = 0 := le_antisymm (by linarith [norm_nonneg (v - w)]) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 hz)

theorem exists_invariant_degree_on_classes {k : ℕ} (N : Matrix (Fin k) (Fin k) ℝ)
    (hN : ∀ i, ∑ j, |N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤ 1 / 10) (b : Fin k → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i, |b i| ≤ B) :
    ∃ c : Fin k → ℝ, (∀ i, ∑ j, N i j * c j = -b i + 2 * B) ∧ ∀ j, 0 ≤ c j ∧ c j ≤ 4 * B := by
  have hsurj : Function.Surjective N.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.2 (Matrix.mulVec_injective_iff_isUnit.1 (mul_vec_injective_of_row_error_le N hN))
  obtain ⟨c, hc⟩ := hsurj (fun i => -b i + 2 * B)
  have hCoordinateFormula : ∀ i, ∑ j, N i j * c j = -b i + 2 * B := by
    intro i
    have := congrFun hc i
    simpa [Matrix.mulVec, dotProduct] using this
  have hd : ∀ i, |c i - (-b i + 2 * B)| ≤ ‖c‖ / 10 := abs_mul_vec_change_le_tenth N hN c _ hCoordinateFormula
  have hnorm : ‖c‖ ≤ 10 * B / 3 := by
    have h1 : ‖c‖ ≤ 3 * B + ‖c‖ / 10 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      rw [Real.norm_eq_abs]
      have hb := abs_le.1 (hB i)
      have hdi := abs_le.1 (hd i)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  refine ⟨c, hCoordinateFormula, fun j => ?_⟩
  have hb := abs_le.1 (hB j)
  have hdj := abs_le.1 (hd j)
  constructor <;> linarith
end NearIdentityMatrices

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations MetricCone

namespace RecursiveStepGeneration

variable {X : Type*} [NormalizedCompleteValuedLattice X]

def gen (C : Set X) : ℕ → Set X
  | 0 => {⊤, ⊥}
  | n + 1 => sInf '' 𝒫 (sSup '' 𝒫 Set.image2 (· ⊓ ·) C (gen C n))

theorem finite_recursive_lattice_generation {C : Set X} (hC : C.Finite) : ∀ n, (gen C n).Finite
  | 0 => ((Set.finite_singleton _).insert _)
  | n + 1 => (((hC.image2 _ (finite_recursive_lattice_generation hC n)).powerset.image _).powerset.image _)

/-- All generation stages lie in any set containing the starting elements and closed under the relevant finite lattice operations. -/
theorem recursive_lattice_gen_subset_closed {𝒟 C : Set X} (hCf : C.Finite) (hC : C ⊆ 𝒟) (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟)
    (inf : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊓ b ∈ 𝒟) (sup : ∀ s : Set X, s.Finite → s ⊆ 𝒟 → sSup s ∈ 𝒟)
    (hFiniteInfClosed : ∀ s : Set X, s.Finite → s ⊆ 𝒟 → sInf s ∈ 𝒟) : ∀ n, gen C n ⊆ 𝒟
  | 0 => by
    rintro _ (rfl | rfl)
    · exact top
    · exact bot
  | n + 1 => by
    have h2 : Set.image2 (· ⊓ ·) C (gen C n) ⊆ 𝒟 := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact inf a (hC ha) b (recursive_lattice_gen_subset_closed hCf hC top bot inf sup hFiniteInfClosed n hb)
    have f2 := hCf.image2 (· ⊓ ·) (finite_recursive_lattice_generation hCf n)
    have h1 : sSup '' 𝒫 Set.image2 (· ⊓ ·) C (gen C n) ⊆ 𝒟 := by
      rintro _ ⟨t, ht, rfl⟩
      exact sup t (f2.subset ht) (fun x hx => h2 (ht hx))
    have f1 := f2.powerset.image sSup
    rintro _ ⟨s, hs, rfl⟩
    exact hFiniteInfClosed s (f1.subset hs) (fun x hx => h1 (hs hx))

/-- Steps of a folded convolution belong to the recursively generated lattice set at the depth given by the list length. -/
theorem fold_box_step_mem_generated_lattice {C : Set X} :
    ∀ (l : List (ValuedFiltration X)), (∀ x ∈ l, Set.range x.step ⊆ C) → ∀ a : ℝ,
      (l.foldr (· ⊞₂ ·) 0).step a ∈ gen C l.length
  | [], _, a => by
    rw [List.foldr_nil, ValuedFiltration.zero_filtration_step]
    split_ifs <;> simp [gen]
  | x :: l, hl, a => by
    have ih := fold_box_step_mem_generated_lattice l (fun y hy => hl y (List.mem_cons_of_mem x hy))
    have hr : Set.range (l.foldr (· ⊞₂ ·) 0).step ⊆ gen C l.length := by
      rintro _ ⟨b, rfl⟩
      exact ih b
    have hx : Set.range x.step ⊆ C := hl x List.mem_cons_self
    have hm := ValuedFiltration.box_step_mem_inf_sup_step_meets x (l.foldr (· ⊞₂ ·) 0) a
    rw [List.foldr_cons, List.length_cons]
    exact Set.image_mono (Set.powerset_mono.2 (Set.image_mono (Set.powerset_mono.2
      (Set.image2_subset hx hr)))) hm

theorem range_smul_step_filtration_subset (c : ℝ≥0) (S : X) :
    Set.range (c • ValuedFiltration.unitStep S).step ⊆ insert ⊤ (insert ⊥ {S}) := by
  rintro _ ⟨b, rfl⟩
  by_cases hc : c = 0
  · rw [hc, ValuedFiltration.smul_eq_act_on_filtration, ValuedFiltration.scale_filtration_zero, ← ValuedFiltration.ultralimit_cone_smul_compat, ValuedFiltration.zero_filtration_step]
    split_ifs <;> simp
  · rw [ValuedFiltration.smul_filtration_step hc, ValuedFiltration.step_unit_step]
    split_ifs <;> simp

end RecursiveStepGeneration

namespace FiniteBoxStepSets
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

/-- A finite family of generated subspaces has a common finite generated step set for convolutions of all its nonnegative scaled step filtrations. -/
theorem exists_finite_generated_box_step_set {k : ℕ} (T : Fin k → h.W.M.Sub Unit) (hT : ∀ j, h.W.IsGeneratedSubspace (T j)) :
    ∃ F : Finset (h.W.M.Sub Unit), (∀ U ∈ F, h.W.IsGeneratedSubspace U) ∧
      ∀ (c : Fin k → ℝ≥0) (a : ℝ), (finsetBoxFold Finset.univ fun j => c j • ValuedFiltration.unitStep (T j)).step a ∈ F := by
  classical
  set C : Set (h.W.M.Sub Unit) := insert ⊤ (insert ⊥ (Set.range T)) with hChosenConstructionEq
  have hCf : C.Finite := ((Set.finite_range T).insert _).insert _
  have top : h.W.IsGeneratedSubspace (⊤ : h.W.M.Sub Unit) := SubspaceSystem.IsGeneratedSubspace.gen h.W.top_mem_generating_filtration_steps
  have hsub : RecursiveStepGeneration.gen C k ⊆ {U | h.W.IsGeneratedSubspace U} := by
    refine RecursiveStepGeneration.recursive_lattice_gen_subset_closed hCf ?_ top (SubspaceSystem.IsGeneratedSubspace.bot Unit)
      (fun _ ha _ hb => SubspaceSystem.IsGeneratedSubspace.inf ha hb) (fun s hs hs' => RankedSubspaceSystem.isGeneratedSubspace_sSup_finite hs hs')
      (fun s hs hs' => RankedSubspaceSystem.isGeneratedSubspace_sInf_finite hs hs') k
    rintro _ (rfl | rfl | ⟨j, rfl⟩)
    · exact top
    · exact SubspaceSystem.IsGeneratedSubspace.bot Unit
    · exact hT j
  refine ⟨(RecursiveStepGeneration.finite_recursive_lattice_generation hCf k).toFinset, fun U hU => hsub ((Set.Finite.mem_toFinset _).1 hU),
    fun c a => ?_⟩
  rw [Set.Finite.mem_toFinset]
  have hl : ∀ x ∈ (Finset.univ.toList.map fun j => c j • ValuedFiltration.unitStep (T j)), Set.range x.step ⊆ C := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    refine (RecursiveStepGeneration.range_smul_step_filtration_subset (c j) (T j)).trans ?_
    rintro _ (rfl | rfl | rfl)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  have key := RecursiveStepGeneration.fold_box_step_mem_generated_lattice _ hl a
  have hlen : (Finset.univ.toList.map fun j => c j • ValuedFiltration.unitStep (T j)).length = k := by simp
  rw [hlen] at key
  exact key

end FiniteBoxStepSets

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations MetricCone

namespace NonnegativeSlopeSupport
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

def IsBoundedStepSequence {M : Type*} [NormalizedCompleteValuedLattice M] (x : ValuedFiltration M) (A : ℝ) : Prop :=
  (∀ a ≤ 0, x.step a = ⊤) ∧ ∀ a, A < a → x.step a = ⊥

theorem nonnegative_slope_support_zero {M : Type*} [NormalizedCompleteValuedLattice M] : IsBoundedStepSequence (0 : ValuedFiltration M) 0 := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [ValuedFiltration.zero_filtration_step, if_pos ha]
  · rw [ValuedFiltration.zero_filtration_step, if_neg (not_le.mpr ha)]

theorem nonnegative_slope_support_smul_step {M : Type*} [NormalizedCompleteValuedLattice M] (c : ℝ≥0) (T : M) :
    IsBoundedStepSequence (c • ValuedFiltration.unitStep T) (c : ℝ) := by
  by_cases hc : c = 0
  · subst hc
    rw [MetricCone.zero_smul_cone_point]
    simpa using (nonnegative_slope_support_zero : IsBoundedStepSequence (0 : ValuedFiltration M) 0)
  · have hpos : (0 : ℝ) < c := lt_of_le_of_ne c.2 (fun h => hc (NNReal.coe_eq_zero.mp h.symm))
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [ValuedFiltration.smul_filtration_step hc]
      exact ValuedFiltration.unit_step_eq_top_of_nonpos T (div_nonpos_of_nonpos_of_nonneg ha hpos.le)
    · rw [ValuedFiltration.smul_filtration_step hc]
      exact ValuedFiltration.unit_step_eq_bot_of_one_lt T ((one_lt_div hpos).mpr ha)

theorem nonnegative_slope_support_box {M : Type*} [NormalizedCompleteValuedLattice M] {x y : ValuedFiltration M} {A B : ℝ} (hx : IsBoundedStepSequence x A)
    (hy : IsBoundedStepSequence y B) : IsBoundedStepSequence (x ⊞₂ y) (A + B) := by
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · rw [ValuedFiltration.filtration_box_step]
    refine le_antisymm le_top (le_iInf₂ fun c' hc' => ?_)
    have hCombinedEstimate : c' < c := hc'
    refine le_trans ?_ (le_iSup (fun a => x.step a ⊓ y.step (c' - a)) (c' / 2))
    rw [hx.1 _ (by linarith), hy.1 _ (by linarith), inf_top_eq]
  · rw [ValuedFiltration.filtration_box_step]
    refine le_antisymm ?_ bot_le
    have hm : (A + B + c) / 2 ∈ Set.Iio c := by
      show (A + B + c) / 2 < c
      linarith
    refine le_trans (iInf₂_le ((A + B + c) / 2) hm) (iSup_le fun a => ?_)
    by_cases ha : A < a
    · rw [hx.2 a ha, bot_inf_eq]
    · rw [hy.2 _ (by linarith), inf_bot_eq]

theorem nonnegative_slope_support_fold_box {M : Type*} [NormalizedCompleteValuedLattice M] {ι : Type} (u : ι → ValuedFiltration M) (r : ι → ℝ)
    (hu : ∀ j, IsBoundedStepSequence (u j) (r j)) (l : List ι) :
    IsBoundedStepSequence ((l.map u).foldr (· ⊞₂ ·) 0) (l.map r).sum := by
  induction l with
  | nil => simpa using (nonnegative_slope_support_zero : IsBoundedStepSequence (0 : ValuedFiltration M) 0)
  | cons j l ih =>
    simpa only [List.map_cons, List.foldr_cons, List.sum_cons] using nonnegative_slope_support_box (hu j) ih

/-- The convolution of nonnegative scaled step filtrations has slopes between zero and the sum of the scales. -/
theorem scaled_step_box_support_bounds {k : ℕ} (T : Fin k → h.W.M.Sub Unit) (c : Fin k → ℝ≥0) :
    (∀ a ≤ 0, (finsetBoxFold Finset.univ fun j => c j • ValuedFiltration.unitStep (T j)).step a = ⊤) ∧
      ∀ a, ∑ j, (c j : ℝ) < a → (finsetBoxFold Finset.univ fun j => c j • ValuedFiltration.unitStep (T j)).step a = ⊥ := by
  have key := nonnegative_slope_support_fold_box (fun j => c j • ValuedFiltration.unitStep (T j)) (fun j => (c j : ℝ))
    (fun j => nonnegative_slope_support_smul_step (c j) (T j)) (Finset.univ : Finset (Fin k)).toList
  rw [Finset.sum_map_toList] at key
  exact key

end NonnegativeSlopeSupport

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations MetricCone

namespace FixedAtomMean
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

/-- The sum of a filtration's cone pairings with the fixed atoms equals its mean. -/
theorem sum_fixed_atom_pairings_eq_mean {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.IsFixedAtomDecomposition k A) (x : h.W.M.F) :
    ∑ j, conePairing x (ValuedFiltration.unitStep (A j)) = x.slopeMoment := by
  have hj : ∀ j, conePairing x (ValuedFiltration.unitStep (A j)) =
      ∫ a, (Shukta.ContinuousValuedLattice.val (A j ⊓ x.step a) - if a ≤ 0 then Shukta.ContinuousValuedLattice.val (A j) else 0) := by
    intro j
    rw [MetricCone.cone_pairing_comm]
    exact Shukta.ValuedFiltration.FiltrationPairingTheory.pairing_unit_step_eq_integral_val_inf (A j) x
  simp_rw [hj]
  rw [← MeasureTheory.integral_finset_sum _
    (fun j _ => Shukta.ValuedFiltration.FiltrationPairingTheory.integrable_centered_val_inf_step (A j) x)]
  rw [← Shukta.ValuedFiltration.FiltrationPairingTheory.pairing_unit_step_top_eq_moment x, Shukta.ValuedFiltration.FiltrationPairingTheory.pairing_unit_step_eq_integral_val_inf]
  congr 1
  funext a
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ j, Shukta.ContinuousValuedLattice.val (A j ⊓ x.step a) = Shukta.ContinuousValuedLattice.val ((⊤ : h.W.M.Sub Unit) ⊓ x.step a) := by
    simp only [RankedSubspaceSystem.lattice_val_eq_subspace_rank, top_inf_eq]
    rw [← hA.sum (x.step a)]
    exact Finset.sum_congr rfl fun j _ => by rw [inf_comm]
  have h2 : ∑ j, Shukta.ContinuousValuedLattice.val (A j) = Shukta.ContinuousValuedLattice.val (⊤ : h.W.M.Sub Unit) := by
    simp only [RankedSubspaceSystem.lattice_val_eq_subspace_rank]
    rw [← hA.sum ⊤]
    exact Finset.sum_congr rfl fun j _ => by rw [top_inf_eq]
  rw [h1]
  split_ifs with ha
  · rw [h2]
  · simp

end FixedAtomMean

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations MetricCone

namespace StepDegreeBounds
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

/-- The degree is at most twice the slope radius times a uniform bound on the negative degrees of its steps. -/
theorem filtration_degree_le_width_mul_bound (y : h.W.M.F) (hy : h.IsFinitelyGeneratedFiltration y) {R c : ℝ} (hR : 0 ≤ R) (hc : 0 ≤ c)
    (hyR : HasBoundedSlopeRange y R) (hWitnessQuantitativeBound : ∀ a, -h.normalizedLevelObjective (y.step a) ≤ c) : h.numberFieldFiltrationDegree y ≤ 2 * R * c := by
  have hf : MeasureTheory.Integrable fun a => h.normalizedLevelObjective (y.step a) := h.integrable_field_degree_steps hy
  have key : ∀ a, -h.normalizedLevelObjective (y.step a) ≤ (Set.Icc (-R) R).indicator (fun _ => c) a := by
    intro a
    by_cases ha : a ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem ha]
      exact hWitnessQuantitativeBound a
    · rw [Set.indicator_of_notMem ha]
      rcases not_and_or.mp ha with h1 | h1
      · push_neg at h1
        have htop : y.step a = ⊤ := top_unique (by rw [← hyR.1]; exact y.anti h1.le)
        rw [htop, h.field_degree_top_eq_zero]
        simp
      · push_neg at h1
        rw [hyR.2 a h1, h.field_degree_bot_eq_zero]
        simp
  have hint : MeasureTheory.Integrable ((Set.Icc (-R) R).indicator (fun _ => c)) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Icc).2
      (MeasureTheory.integrableOn_const (by simp))
  unfold numberFieldFiltrationDegree
  rw [← MeasureTheory.integral_neg]
  calc ∫ a, -h.normalizedLevelObjective (y.step a) ≤ ∫ a, (Set.Icc (-R) R).indicator (fun _ => c) a :=
        MeasureTheory.integral_mono hf.neg hint key
    _ = 2 * R * c := by
        rw [MeasureTheory.integral_indicator_const _ measurableSet_Icc]
        simp only [Real.volume_real_Icc_of_le (by linarith : -R ≤ R), smul_eq_mul]
        ring

end StepDegreeBounds

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations MetricCone

namespace OrthogonalizationSupports
open Shukta

theorem generated_subspace_mono_generators {R : Type} [CommRing R] {M : SubspaceSystem R} {U V : Set (M.Sub Unit)} (hUV : U ⊆ V) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : SubspaceSystem.IsGeneratedSubspace U ι S) : SubspaceSystem.IsGeneratedSubspace V ι S := by
  induction hS with
  | gen hU => exact .gen (hUV hU)
  | bot ι => exact .bot ι
  | inf _ _ ha hb => exact .inf ha hb
  | sup _ _ ha hb => exact .sup ha hb
  | map t _ ha => exact .map t ha
  | comap t _ hb => exact .comap t hb

theorem hom_app_is_generated {R : Type} [CommRing R] {M N : SubspaceSystem R} (φ : M.Hom N) {U : Set (M.Sub Unit)}
    {V : Set (N.Sub Unit)} (hUV : ∀ S ∈ U, φ.app Unit S ∈ V) {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : SubspaceSystem.IsGeneratedSubspace U ι S) : SubspaceSystem.IsGeneratedSubspace V ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact .gen (hUV _ hU)
  | bot ι => rw [map_bot]; exact .bot ι
  | inf _ _ ha hb => rw [map_inf]; exact .inf ha hb
  | sup _ _ ha hb => rw [map_sup]; exact .sup ha hb
  | map t _ ha => rw [φ.app_map_eq]; exact .map t ha
  | comap t _ hb => rw [φ.app_pullback_eq]; exact .comap t hb

theorem exists_action_realizing_frame (I : Finset RichIndex) : ∀ (k : ℕ) (I₀ : Finset RichIndex),
    ∃ (g : Fin k → finiteRenamingGroup RichIndex) (J : Fin k → Finset RichIndex),
      (∀ j, ∃ I', I ⊆ I' ∧ (coordPartition I').move (g j).1 = coordPartition (J j) ∧ (complCoordPartition I').move (g j).1 = complCoordPartition (J j)) ∧
      (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧ ∀ j, Disjoint (J j) I₀
  | 0, _ => ⟨Fin.elim0, Fin.elim0, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0⟩
  | k + 1, I₀ => by
    obtain ⟨g, J, hm, hd, h0⟩ := exists_action_realizing_frame I k I₀
    obtain ⟨I', g', hdisj, -, hf, ho⟩ :=
      Shukta.IndependentDecoupling.exists_disjoint_copy_renaming (I ∪ I₀ ∪ Finset.univ.biUnion J)
    have shift_scale_tendsto_atTop : ∀ j, Disjoint (J j) I' := fun j =>
      Finset.disjoint_of_subset_left
        ((Finset.subset_biUnion_of_mem J (Finset.mem_univ j)).trans Finset.subset_union_right) hdisj
    refine ⟨Fin.snoc (α := fun _ => finiteRenamingGroup RichIndex) g g', Fin.snoc (α := fun _ => Finset RichIndex) J I', ?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · exact ⟨_, Finset.subset_union_left.trans Finset.subset_union_left, by simpa using hf,
          by simpa using ho⟩
      · simpa using hm j
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j => simpa using (shift_scale_tendsto_atTop j).symm
      | cast i =>
        induction j using Fin.lastCases with
        | last => simpa using shift_scale_tendsto_atTop i
        | cast j =>
          simpa using hd i j (fun e => hij (by rw [e]))
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa using (Finset.disjoint_of_subset_left
          (Finset.subset_union_right.trans Finset.subset_union_left) hdisj).symm
      · simpa using h0 j

theorem map_finset_box_eq_sum_of_additive {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] (f : X → ℝ) (h0 : f 0 = 0)
    (hAdditivityLaw : ∀ x y, f (x ⊞₂ y) = f x + f y) {σ : Type} (s : Finset σ) (u : σ → X) :
    f (finsetBoxFold s u) = ∑ i ∈ s, f (u i) := by
  unfold finsetBoxFold
  rw [← Finset.sum_map_toList s (fun i => f (u i))]
  generalize s.toList = l
  induction l with
  | nil => simpa using h0
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, List.sum_cons, hAdditivityLaw, ih]

theorem step_filtration_mem_closed_lattice {L' : Type} [NormalizedCompleteValuedLattice L'] {D : Set L'} (hD : IsClosedValuedSublattice D) {S : L'} (hS : S ∈ D) (t : ℝ) :
    (ValuedFiltration.unitStep S).step t ∈ D := by
  rw [ValuedFiltration.step_unit_step]
  split_ifs
  exacts [hD.top, hS, hD.bot]

theorem finset_box_step_mem_closed_lattice {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)
    {D : Set (h.W.M.Sub Unit)} (hD : IsClosedValuedSublattice D) {k : ℕ} (u : Fin k → h.W.M.F)
    (hu : ∀ j t, (u j).step t ∈ D) (t : ℝ) : (finsetBoxFold Finset.univ u).step t ∈ D := by
  have hc : IsBoxCone {y : h.W.M.F | ∀ t, y.step t ∈ D} :=
    ⟨fun t => hD.zero_filtration_step t, fun c y hy => hD.smul_filtration_step c hy, fun x hx y hy => hD.filtration_box_step hx hy⟩
  exact (hc.finsetBoxFold (fun j _ => hu j)) t

end OrthogonalizationSupports

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

/-- Fixed atoms admit generated approximations on pairwise disjoint finite supports avoiding a prescribed set, with uniform valuation distance and negative degree bounds. -/
theorem exists_disjoint_fixed_atom_approximants {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.IsFixedAtomDecomposition k A) :
    ∃ fieldConstant : ℝ, ∀ I₀ : Finset RichIndex, ∃ (T : Fin k → h.W.M.Sub Unit) (J : Fin k → Finset RichIndex),
      (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧ (∀ j, Disjoint (J j) I₀) ∧
      ∀ j, SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.W.F (J j)) Unit (T j) ∧
        ContinuousValuedLattice.valuationDistance (T j) (A j) ≤ 1 / (10 * (Fintype.card h.D : ℝ) ^ 2) ∧ -h.normalizedLevelObjective (T j) ≤ fieldConstant := by
  have hε : (0 : ℝ) < 1 / (10 * (Fintype.card h.D : ℝ) ^ 2) := by
    have : 0 < Fintype.card h.D := Fintype.card_pos_iff.mpr h.b.index_nonempty
    positivity
  choose time_ge_ten_pow_eight hAtomApproxGenerated hAtomApproxDistance using fun j => h.dense Unit (A j) _ hε
  choose I hI using fun j => exists_finite_support_of_generated (W := h.W) (hAtomApproxGenerated j)
  refine ⟨∑ j, |h.normalizedLevelObjective (time_ge_ten_pow_eight j)|, fun I₀ => ?_⟩
  obtain ⟨g, J, hm, hdisj, h0⟩ := OrthogonalizationSupports.exists_action_realizing_frame (Finset.univ.biUnion I) k I₀
  refine ⟨fun j => (h.W.act.hom (g j)).app Unit (time_ge_ten_pow_eight j), J, hdisj, h0, fun j => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨I', hDisjointCoordinateSupports, hf, ho⟩ := hm j
    refine OrthogonalizationSupports.hom_app_is_generated _ (fun S hS => map_generated_steps_of_move hf ho hS) ?_
    exact OrthogonalizationSupports.generated_subspace_mono_generators
      (generating_steps_mono_support ((Finset.subset_biUnion_of_mem I (Finset.mem_univ j)).trans hDisjointCoordinateSupports)) (hI j)
  · have hfix := hA.fixed j (g j)
    calc ContinuousValuedLattice.valuationDistance ((h.W.act.hom (g j)).app Unit (time_ge_ten_pow_eight j)) (A j)
        = ContinuousValuedLattice.valuationDistance ((h.W.act.hom (g j)).app Unit (time_ge_ten_pow_eight j)) ((h.W.act.hom (g j)).app Unit (A j)) := by
          rw [hfix]
      _ ≤ ContinuousValuedLattice.valuationDistance (time_ge_ten_pow_eight j) (A j) :=
          ContinuousValuedLattice.valuation_distance_image_le (OrderHomClass.mono _)
            (fun a => by rw [RankedSubspaceSystem.lattice_val_eq_subspace_rank, RankedSubspaceSystem.lattice_val_eq_subspace_rank]; exact h.W.subspace_action_preserves_rank _ _ _) _ _
      _ = ContinuousValuedLattice.valuationDistance (A j) (time_ge_ten_pow_eight j) := ContinuousValuedLattice.valuation_distance_comm _ _
      _ ≤ _ := (hAtomApproxDistance j).le
  · have hWitnessQuantitativeBound : h.normalizedLevelObjective ((h.W.act.hom (g j)).app Unit (time_ge_ten_pow_eight j)) = h.normalizedLevelObjective (time_ge_ten_pow_eight j) := by
      simp only [Ext.normalizedLevelObjective]
      rw [h.restriction_embedding_equivariant, h.deg.act _ _ (h.is_generated_restriction_image _ (hAtomApproxGenerated j))]
    rw [hWitnessQuantitativeBound]
    exact (neg_le_abs _).trans
      (Finset.single_le_sum (f := fun i => |h.normalizedLevelObjective (time_ge_ten_pow_eight i)|) (fun i _ => abs_nonneg _) (Finset.mem_univ j))

/-- A centered filtration admits a finitely generated, disjointly supported correction whose convolution is orthogonal and whose slopes and degree are controlled. -/
theorem exists_disjoint_orthogonalizing_box : ∃ c : ℝ, ∀ (x : h.W.M.F) (I₀ : Finset RichIndex), x.slopeMoment = 0 →
    ∃ (φ : h.W.M.F) (J : Finset RichIndex), h.IsFinitelyGeneratedFiltration φ ∧ φ.slopeMoment = 0 ∧ IsFixedOffCoordinates J φ ∧ Disjoint J I₀ ∧
      HasBoundedSlopeRange φ (8 * (Fintype.card h.D : ℝ) ^ 2 * radialNorm (projGloballyFixed x)) ∧ IsNonpositiveOnFixedPoints (x ⊞₂ φ) ∧
      h.numberFieldFiltrationDegree φ ≤ c * radialNorm (projGloballyFixed x) := by
  classical
  have hDerivedBoundOrVanishing : (1 : ℝ) ≤ (Fintype.card h.D : ℝ) := by
    have : 0 < Fintype.card h.D := Fintype.card_pos_iff.mpr h.b.index_nonempty
    exact_mod_cast this
  generalize hd : (Fintype.card h.D : ℝ) = d at hDerivedBoundOrVanishing ⊢
  have hDenominatorCondition : (0 : ℝ) < d := by linarith
  obtain ⟨k, hk, A, hA⟩ := h.exists_fixed_atom_decomposition
  have hRankOrCardComparison : (k : ℝ) ≤ d := by rw [← hd]; exact_mod_cast hk
  obtain ⟨fieldConstant, hT⟩ := h.exists_disjoint_fixed_atom_approximants hA
  obtain ⟨T, J, -, -, hSupportedAtomApproxSpec⟩ := hT ∅
  rw [hd] at hSupportedAtomApproxSpec
  set combinedAtomSupport := Finset.univ.biUnion J with hCombinedSupportDef
  have hSupportedStepsIncluded : supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.W.F combinedAtomSupport ⊆ h.W.generatingFiltrationSteps := by
    rintro U ⟨y, a, hy, -, rfl⟩
    exact ⟨y, a, hy, rfl⟩
  have hBlockRealization : ∀ j, SubspaceSystem.IsGeneratedSubspace (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.W.F combinedAtomSupport) Unit (T j) := fun j =>
    OrthogonalizationSupports.generated_subspace_mono_generators (generating_steps_mono_support (Finset.subset_biUnion_of_mem J (Finset.mem_univ j))) (hSupportedAtomApproxSpec j).1
  have hFamilyGenerationOrSumBound : ∀ j, h.W.IsGeneratedSubspace (T j) := fun j => OrthogonalizationSupports.generated_subspace_mono_generators hSupportedStepsIncluded (hBlockRealization j)
  obtain ⟨F, hFiniteStepFamilyGenerated, hF⟩ := FiniteBoxStepSets.exists_finite_generated_box_step_set h T hFamilyGenerationOrSumBound
  set c' : ℝ := ∑ U ∈ F, |h.normalizedLevelObjective U| with hc'
  have hDegreeMajorantNonneg : 0 ≤ c' := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hFiniteStepNegativeDegreeLe : ∀ U ∈ F, -h.normalizedLevelObjective U ≤ c' := fun U hU =>
    (neg_le_abs _).trans (Finset.single_le_sum (f := fun U => |h.normalizedLevelObjective U|) (fun _ _ => abs_nonneg _) hU)
  refine ⟨16 * d ^ 2 * c', fun x I₀ hx => ?_⟩
  set θ := radialNorm (projGloballyFixed x) with hθ
  have hParameterPositive : 0 ≤ θ := dist_nonneg
  have hlg : ∀ i, 1 / d ≤ val (A i) := fun i => by
    rw [RankedSubspaceSystem.lattice_val_eq_subspace_rank, ← hd]; exact h.fixed_nonbot_rank_ge_inv_basis_card _ (hA.fixed i) (hA.ne_bot i)
  have hAtomValuationPos : ∀ i, 0 < val (A i) := fun i => lt_of_lt_of_le (by positivity) (hlg i)
  have hAtomValMulDegreeGeOne : ∀ i, 1 ≤ val (A i) * d := fun i => (div_le_iff₀ hDenominatorCondition).1 (hlg i)
  have hLinearFormulaBound : ∀ i, |conePairing x (ValuedFiltration.unitStep (A i))| ≤ θ := fun i => (h.fixed_atom_pairing_properties hA x x).2.2 i
  have hb : ∀ i, |conePairing x (ValuedFiltration.unitStep (A i)) / val (A i)| ≤ d * θ := by
    intro i
    rw [abs_div, abs_of_pos (hAtomValuationPos i), div_le_iff₀ (hAtomValuationPos i)]
    calc |conePairing x (ValuedFiltration.unitStep (A i))| ≤ θ * 1 := by rw [mul_one]; exact hLinearFormulaBound i
      _ ≤ θ * (val (A i) * d) := mul_le_mul_of_nonneg_left  (hAtomValMulDegreeGeOne i) hParameterPositive
      _ = d * θ * val (A i) := by ring
  have hCoordinateFormula : ∀ i j, |val (T j ⊓ A i) / val (A i) - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤
      ContinuousValuedLattice.valuationDistance (T j) (A j) / val (A i) := by
    intro i j
    have hl := hAtomValuationPos i
    rw [Matrix.one_apply]
    split_ifs with hij
    · subst hij
      have hmono : val (T i ⊓ A i) ≤ val (A i) := ContinuousValuedLattice.strict.monotone inf_le_right
      have hrel : val (A i) - val (T i ⊓ A i) ≤ ContinuousValuedLattice.valuationDistance (T i) (A i) := by
        have : val (A i) ≤ val (T i ⊔ A i) := ContinuousValuedLattice.strict.monotone le_sup_right
        unfold ContinuousValuedLattice.valuationDistance; linarith
      rw [abs_sub_comm, abs_of_nonneg (by rw [sub_nonneg, div_le_one hl]; exact hmono),
        one_sub_div hl.ne']
      exact div_le_div_of_nonneg_right hrel hl.le
    · rw [sub_zero, abs_of_nonneg (div_nonneg (NormalizedCompleteValuedLattice.val_nonneg_of_normalized _) hl.le)]
      apply div_le_div_of_nonneg_right _ hl.le
      have hbot : T j ⊓ A i ⊓ A j = ⊥ := by rw [inf_assoc, hA.disjoint_base_supports i j hij, inf_bot_eq]
      have hIndexedEstimate := ContinuousValuedLattice.val_sup_add_val_inf (T j ⊓ A i) (A j)
      rw [hbot, NormalizedCompleteValuedLattice.val_bot] at hIndexedEstimate
      have h1 : val (T j ⊓ A i ⊔ A j) ≤ val (T j ⊔ A j) :=
        ContinuousValuedLattice.strict.monotone (sup_le_sup_right inf_le_left _)
      have h2 : val (T j ⊓ A j) ≤ val (A j) := ContinuousValuedLattice.strict.monotone inf_le_right
      unfold ContinuousValuedLattice.valuationDistance; linarith
  have hAtomMatrixRowErrorLe : ∀ i, ∑ j, |(fun i j => val (T j ⊓ A i) / val (A i) : Matrix (Fin k) (Fin k) ℝ) i j -
      (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤ 1 / 10 := by
    intro i
    have hPointwiseTermControl : ∀ j, |val (T j ⊓ A i) / val (A i) - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤
        d * (1 / (10 * d ^ 2)) := by
      intro j
      refine (hCoordinateFormula i j).trans ?_
      rw [div_le_iff₀ (hAtomValuationPos i)]
      calc ContinuousValuedLattice.valuationDistance (T j) (A j) ≤ 1 / (10 * d ^ 2) * 1 := by rw [mul_one]; exact (hSupportedAtomApproxSpec j).2.1
        _ ≤ 1 / (10 * d ^ 2) * (val (A i) * d) := mul_le_mul_of_nonneg_left (hAtomValMulDegreeGeOne i) (by positivity)
        _ = d * (1 / (10 * d ^ 2)) * val (A i) := by ring
    calc _ ≤ ∑ _j : Fin k, d * (1 / (10 * d ^ 2)) := Finset.sum_le_sum fun j _ => hPointwiseTermControl j
      _ = k * (d * (1 / (10 * d ^ 2))) := by simp
      _ ≤ d * (d * (1 / (10 * d ^ 2))) := mul_le_mul_of_nonneg_right hRankOrCardComparison (by positivity)
      _ = 1 / 10 := by
          have := hDenominatorCondition.ne'
          first | (field_simp; done) | (field_simp; ring)
  obtain ⟨c, hCorrectionLinearSystem, hc⟩ := NearIdentityMatrices.exists_invariant_degree_on_classes _ hAtomMatrixRowErrorLe
    (fun i => conePairing x (ValuedFiltration.unitStep (A i)) / val (A i)) (mul_nonneg hDenominatorCondition.le hParameterPositive) hb
  set cc : Fin k → ℝ≥0 := fun j => ⟨c j, (hc j).1⟩ with hcc
  have hNNRealCoeffCast : ∀ j, (cc j : ℝ) = c j := fun j => rfl
  set correctionFiltration : h.W.M.F := finsetBoxFold Finset.univ fun j => cc j • ValuedFiltration.unitStep (T j) with hCorrectionFiltrationDef
  have hZeroPairingOrReductionStep : ∀ z : h.W.M.F, conePairing (0 : h.W.M.F) z = 0 := fun z => by
    simp [MetricCone.conePairing, MetricCone.radialNorm, dist_comm]
  have hCorrectionPairingBounds : ∀ i, conePairing correctionFiltration (ValuedFiltration.unitStep (A i)) = -conePairing x (ValuedFiltration.unitStep (A i)) + 2 * (d * θ) * val (A i) := by
    intro i
    rw [hCorrectionFiltrationDef, OrthogonalizationSupports.map_finset_box_eq_sum_of_additive (fun y => conePairing y (ValuedFiltration.unitStep (A i))) (hZeroPairingOrReductionStep _)
      (fun y z => (h.fixed_atom_pairing_properties hA y z).2.1 i)]
    have hi := hCorrectionLinearSystem i
    beta_reduce at hi
    simp only [cone_pairing_smul_left, ValuedFiltration.pairing_unit_step_unit_step, hNNRealCoeffCast]
    have hl := (hAtomValuationPos i).ne'
    have : ∑ j, c j * val (T j ⊓ A i) =
        val (A i) * ∑ j, val (T j ⊓ A i) / val (A i) * c j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; field_simp
    rw [this, hi]
    first | (field_simp; done) | (field_simp; ring)
  have hAtomMassOrLocalPairingFormula : ∑ i, val (A i) = 1 := by
    have := hA.sum ⊤
    simp only [top_inf_eq] at this
    have hm1 : RankedSubspaceSystem.subspaceRank (⊤ : h.W.M.Sub Unit) = 1 := h.W.mass
    simp only [RankedSubspaceSystem.lattice_val_eq_subspace_rank]
    rw [this, hm1]
  have hμ : correctionFiltration.slopeMoment = 2 * (d * θ) := by
    rw [← FixedAtomMean.sum_fixed_atom_pairings_eq_mean h hA correctionFiltration]
    simp only [hCorrectionPairingBounds, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, hAtomMassOrLocalPairingFormula,
      FixedAtomMean.sum_fixed_atom_pairings_eq_mean h hA x, hx]
    ring
  have hCorrectionScaleSumLe : ∑ j, (cc j : ℝ) ≤ 4 * d ^ 2 * θ := by
    calc ∑ j, (cc j : ℝ) ≤ ∑ _j : Fin k, 4 * (d * θ) := Finset.sum_le_sum fun j _ => (hc j).2
      _ = k * (4 * (d * θ)) := by simp
      _ ≤ d * (4 * (d * θ)) := mul_le_mul_of_nonneg_right hRankOrCardComparison (by positivity)
      _ = 4 * d ^ 2 * θ := by ring
  obtain ⟨hr0, hr1⟩ := NonnegativeSlopeSupport.scaled_step_box_support_bounds h T cc
  have hCorrectionFinitelyGenerated : h.IsFinitelyGeneratedFiltration correctionFiltration := by
    unfold Ext.IsFinitelyGeneratedFiltration
    exact ⟨F.finite_toSet.subset (by rintro _ ⟨a, rfl⟩; exact hF cc a), fun a => hFiniteStepFamilyGenerated _ (hF cc a)⟩
  have hCenteredNormEstimate : correctionFiltration.centerBySlopeMoment = ((1 : ℝ≥0) • correctionFiltration).translateLevels (-correctionFiltration.slopeMoment) := by rw [one_smul]; rfl
  have hCenteredCorrectionFinitelyGenerated : h.IsFinitelyGeneratedFiltration correctionFiltration.centerBySlopeMoment := by rw [hCenteredNormEstimate]; exact h.finitely_generated_smul_shift 1 _ hCorrectionFinitelyGenerated
  have hTotalValuationComparison : Shukta.totalValuation (h.W.M.Sub Unit) = 1 := by rw [RankedSubspaceSystem.total_valuation_eq_total_mass]; exact h.W.mass
  have hCenteredCorrectionStepShift : ∀ t, correctionFiltration.centerBySlopeMoment.step t = correctionFiltration.step (t + 2 * (d * θ)) := fun t => by
    rw [hCenteredNormEstimate, one_smul, ValuedFiltration.step_translate_levels, hμ, sub_neg_eq_add]
  have hD := is_closed_lattice_generated_unit (W := h.W) (supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.W.F combinedAtomSupport)
  have hCenteredCorrectionSupported : IsFixedOffCoordinates combinedAtomSupport correctionFiltration.centerBySlopeMoment := by
    apply supported_filtration_of_steps
    intro t
    rw [hCenteredCorrectionStepShift]
    rw [hCorrectionFiltrationDef]
    exact OrthogonalizationSupports.finset_box_step_mem_closed_lattice h hD _ (fun j t => hD.smul_filtration_step (cc j)
      (OrthogonalizationSupports.step_filtration_mem_closed_lattice hD
        (RankedSubspaceSystem.isGeneratedSubspace_mem_closure (M := h.W.M) (𝒰 := supportedStepSet IndexedPartitionFiltration.HasFiniteFiltrationSupport h.W.F combinedAtomSupport) (hBlockRealization j))) t) _
  obtain ⟨g, I', hRenamedSupportDisjoint, hRenamedSupportTransfer⟩ := exists_fresh_digit_block_swap combinedAtomSupport I₀
  refine ⟨g • correctionFiltration.centerBySlopeMoment, I', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [FilteredSubspaceSystem.smul_eq_act_on_filtration]; exact h.finitely_generated_act_on_filtration g hCenteredCorrectionFinitelyGenerated
  · rw [FilteredSubspaceSystem.smul_eq_act_on_filtration, FilteredSubspaceSystem.filtration_action_preserves_mean]; exact ValuedFiltration.centered_mean_eq_zero hTotalValuationComparison correctionFiltration
  · have := IsFixedOffCoordinates.is_convergent_basis_average (I := ∅) (by simpa using hCenteredCorrectionSupported) hRenamedSupportTransfer (Finset.disjoint_empty_left _)
    simpa using this
  · exact Finset.disjoint_of_subset_right Finset.subset_union_right hRenamedSupportDisjoint
  · unfold HasBoundedSlopeRange
    refine ⟨?_, fun a ha => ?_⟩
    · have h4 : (0 : ℝ) ≤ 4 * d - 1 := by linarith
      have hle : -(8 * d ^ 2 * θ) + 2 * (d * θ) ≤ 0 := by
        nlinarith [mul_nonneg hDenominatorCondition.le hParameterPositive, mul_nonneg (mul_nonneg hDenominatorCondition.le hParameterPositive) h4]
      rw [step_smul_action, hCenteredCorrectionStepShift, hr0 _ hle, map_top]
    · have hlt : ∑ j, (cc j : ℝ) < a + 2 * (d * θ) := by
        nlinarith [hCorrectionScaleSumLe, ha, mul_nonneg (sq_nonneg d) hParameterPositive, mul_nonneg hDenominatorCondition.le hParameterPositive]
      rw [step_smul_action, hCenteredCorrectionStepShift, hr1 _ hlt, map_bot]
  · refine (h.fixed_atom_pairing_properties hA (x ⊞₂ g • correctionFiltration.centerBySlopeMoment) x).1.2 fun i => ?_
    have hfix : g • ValuedFiltration.unitStep (A i) = ValuedFiltration.unitStep (A i) := by
      refine ValuedFiltration.ext (funext fun t => ?_)
      rw [step_smul_action, ValuedFiltration.step_unit_step]
      split_ifs
      · exact map_top ((h.W.act.hom g).app Unit)
      · exact hA.fixed i g
      · exact map_bot ((h.W.act.hom g).app Unit)
    have hLogarithmicErrorBound : conePairing (g • correctionFiltration.centerBySlopeMoment) (ValuedFiltration.unitStep (A i)) = conePairing correctionFiltration.centerBySlopeMoment (ValuedFiltration.unitStep (A i)) := by
      conv_lhs => rw [← hfix]
      rw [FilteredSubspaceSystem.smul_eq_act_on_filtration, FilteredSubspaceSystem.smul_eq_act_on_filtration, FilteredSubspaceSystem.filtration_action_preserves_inner]
    rw [(h.fixed_atom_pairing_properties hA x (g • correctionFiltration.centerBySlopeMoment)).2.1 i, hLogarithmicErrorBound, ValuedFiltration.centerBySlopeMoment, ValuedFiltration.pairing_translate_left, ValuedFiltration.slope_moment_unit_step, hCorrectionPairingBounds, hμ]
    ring
  · rw [FilteredSubspaceSystem.smul_eq_act_on_filtration, h.filtration_degree_renaming_eq g hCenteredCorrectionFinitelyGenerated, hCenteredNormEstimate, h.filtration_degree_smul_shift, NNReal.coe_one, one_mul]
    have hZeroCondition : 0 ≤ ∑ j, (cc j : ℝ) := Finset.sum_nonneg fun j _ => (cc j).2
    have hR : HasBoundedSlopeRange correctionFiltration (∑ j, (cc j : ℝ)) := by
      unfold HasBoundedSlopeRange
      exact ⟨hr0 _ (neg_nonpos.2 hZeroCondition), fun a ha => hr1 a ha⟩
    refine (StepDegreeBounds.filtration_degree_le_width_mul_bound h correctionFiltration hCorrectionFinitelyGenerated hZeroCondition hDegreeMajorantNonneg hR fun a => hFiniteStepNegativeDegreeLe _ (hF cc a)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hCorrectionScaleSumLe hDegreeMajorantNonneg, mul_nonneg (mul_nonneg (sq_nonneg d) hParameterPositive) hDegreeMajorantNonneg]

end Ext

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations MetricCone

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem fixed_filtration_is_away {p : h.W.M.F} (hp : IsGloballyDigitFixed p) (I : Finset RichIndex) : (DigitBlock.replicatedSupport I).IsOffDivisor h.W p := by
  haveI := h.extended_filtered_system_is_dense
  have h0 : IsFixedOffCoordinates (∅ : Finset RichIndex) p := fun g _ _ _ => hp g
  have := h0.complCoordPartition (W := h.W) (Finset.disjoint_empty_right I)
  simpa [DigitBlock.IsOffDivisor, DigitBlock.replicatedSupport] using this

theorem is_away_of_disjoint_supported {I J : Finset RichIndex} (hIJ : Disjoint I J) {u : h.W.M.F} (hu : IsFixedOffCoordinates J u) :
    (DigitBlock.replicatedSupport I).IsOffDivisor h.W u := by
  haveI := h.extended_filtered_system_is_dense
  have := hu.complCoordPartition (W := h.W) hIJ
  simpa [DigitBlock.IsOffDivisor, DigitBlock.replicatedSupport] using this

theorem replicated_finite_support_of_supported {I : Finset RichIndex} {u : h.W.M.F} (hu : IsFixedOffCoordinates I u) : (DigitBlock.replicatedSupport I).IsFinitelySupportedSubspace u := by
  simpa [DigitBlock.IsFinitelySupportedSubspace, DigitBlock.replicatedSupport] using hu

theorem orthogonal_supported_filtrations_cone (I : Finset RichIndex) :
    IsBoxCone {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ (DigitBlock.replicatedSupport I).IsFinitelySupportedSubspace y} := by
  have hc := (block_fixed_set_is_closed_cone (X := h.W.M.F) (DigitBlock.replicatedSupport I)).1
  obtain ⟨_, hb, hs⟩ := h.replication_bound_smul_box
  refine ⟨?_, ?_, ?_⟩
  · simp only [Set.mem_setOf_eq]
    exact ⟨fun p _ => by simp, hc.zero⟩
  · intro c x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    exact ⟨hs c x hx.1, hc.smul c x hx.2⟩
  · intro x hx y hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    exact ⟨hb x y hx.1 hy.1, hc.box x hx.2 y hy.2⟩

theorem fixed_filtrations_is_flat_subcone : IsFlatSubcone {y : h.W.M.F | IsGloballyDigitFixed y} := by
  have hc := (globally_fixed_is_closed_cone (X := h.W.M.F)).1
  refine ⟨hc.zero, hc.smul, hc.box, fun x _ y _ z hz => ?_⟩
  rw [cone_pairing_comm, (h.box_pairing_assoc_dist_of_fixed z hz x y).1, cone_pairing_comm x z, cone_pairing_comm y z]

/-- A supported filtration splits into an orthogonal component with replicated finite support and a renaming-invariant projection. -/
theorem supported_orthogonal_decomposition {I : Finset RichIndex} {x : h.W.M.F} (hx : IsFixedOffCoordinates I x) :
    h.extensionRules x ∈ {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ (DigitBlock.replicatedSupport I).IsFinitelySupportedSubspace y} ∧ IsGloballyDigitFixed (projGloballyFixed x) ∧ x = h.extensionRules x ⊞₂ projGloballyFixed x :=
  ⟨⟨(h.orthogonal_projection_decomposition x).1, h.replicated_finite_support_of_supported ((h.orthogonal_component_preserves_support x I (fun _ => (0 : ℕ))).1 hx)⟩,
    (h.invariant_projection_box_smul_rename x x 0 1).1, (h.orthogonal_projection_decomposition x).2.1⟩

/-- Convolutions on disjoint supports commute across pairs, and their cross pairings are determined by the invariant projections. -/
theorem box_pairing_identities_disjoint_support (I J : Finset RichIndex) (hIJ : Disjoint I J) (x x' u u' : h.W.M.F) (hx : IsFixedOffCoordinates I x)
    (hx' : IsFixedOffCoordinates I x') (hu : IsFixedOffCoordinates J u) (hu' : IsFixedOffCoordinates J u') :
    (x ⊞₂ u) ⊞₂ (x' ⊞₂ u') = (x ⊞₂ x') ⊞₂ (u ⊞₂ u') ∧ conePairing x u = conePairing (projGloballyFixed x) (projGloballyFixed u) ∧
      conePairing (x ⊞₂ u) (x' ⊞₂ u') = conePairing x x' + conePairing u u' + conePairing (projGloballyFixed x) (projGloballyFixed u') + conePairing (projGloballyFixed x') (projGloballyFixed u) := by
  haveI := h.extended_filtered_system_is_dense
  have hJI : Disjoint J I := hIJ.symm
  set leftOrthogonalSupportCone := {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ (DigitBlock.replicatedSupport I).IsFinitelySupportedSubspace y}
  set rightOrthogonalSupportCone := {y : h.W.M.F | IsNonpositiveOnFixedPoints y ∧ (DigitBlock.replicatedSupport J).IsFinitelySupportedSubspace y}
  have hCoordinateDomainSpec : IsBoxCone leftOrthogonalSupportCone := h.orthogonal_supported_filtrations_cone I
  have hSupportedConeStructure : IsBoxCone rightOrthogonalSupportCone := h.orthogonal_supported_filtrations_cone J
  have hLeftConeMembershipSpec : ∀ y ∈ leftOrthogonalSupportCone, IsNonpositiveOnFixedPoints y ∧ (DigitBlock.replicatedSupport I).IsFinitelySupportedSubspace y := fun y hy => hy
  have hRightConeMembershipSpec : ∀ y ∈ rightOrthogonalSupportCone, IsNonpositiveOnFixedPoints y ∧ (DigitBlock.replicatedSupport J).IsFinitelySupportedSubspace y := fun y hy => hy
  obtain ⟨hLeftOrthogonalSupported, hLeftProjectionFixed, ex⟩ := h.supported_orthogonal_decomposition hx
  obtain ⟨hOtherLeftOrthogonalSupported, hOtherLeftProjectionFixed, ex'⟩ := h.supported_orthogonal_decomposition hx'
  obtain ⟨hRightOrthogonalSupported, hRightProjectionFixed, hRightDecompositionEq⟩ := h.supported_orthogonal_decomposition hu
  obtain ⟨hOtherRightOrthogonalSupported, hOtherRightProjectionFixed, hOtherRightDecompositionEq⟩ := h.supported_orthogonal_decomposition hu'
  set hDigitFlatRepresentative := h.extensionRules x
  set otherLeftOrthogonalComponent := h.extensionRules x'
  set tripleBitCoord := h.extensionRules u
  set rightOrthogonalComponent := h.extensionRules u'
  set projectiveNumerator := projGloballyFixed x
  set otherLeftInvariantProjection := projGloballyFixed x'
  set pu := projGloballyFixed u
  set pu' := projGloballyFixed u'
  have hFixedFiltrationAwayLeft := fun {p : h.W.M.F} (hp : IsGloballyDigitFixed p) => h.fixed_filtration_is_away hp I
  have shiftPairingError := fun {p : h.W.M.F} (hp : IsGloballyDigitFixed p) => h.fixed_filtration_is_away hp J
  have hAwayConeClosedLeft := (is_closed_cone_generated_away (W := h.W) (DigitBlock.replicatedSupport I).I).1
  have hAwayConeClosedRight := (is_closed_cone_generated_away (W := h.W) (DigitBlock.replicatedSupport J).I).1
  have hAwayLeftBoxClosed : ∀ y y' : h.W.M.F, (DigitBlock.replicatedSupport I).IsOffDivisor h.W y → (DigitBlock.replicatedSupport I).IsOffDivisor h.W y' →
      (DigitBlock.replicatedSupport I).IsOffDivisor h.W (y ⊞₂ y') := by
    intro y y' hy hy'
    simp only [DigitBlock.IsOffDivisor, DigitBlock.replicatedSupport, inv_one, one_smul] at hy hy' ⊢
    exact hAwayConeClosedLeft.box y hy y' hy'
  have hAwayBoxClosedRight : ∀ y y' : h.W.M.F, (DigitBlock.replicatedSupport J).IsOffDivisor h.W y → (DigitBlock.replicatedSupport J).IsOffDivisor h.W y' →
      (DigitBlock.replicatedSupport J).IsOffDivisor h.W (y ⊞₂ y') := by
    intro y y' hy hy'
    simp only [DigitBlock.IsOffDivisor, DigitBlock.replicatedSupport, inv_one, one_smul] at hy hy' ⊢
    exact hAwayConeClosedRight.box y hy y' hy'
  have hRightFiltrationAwayLeft := h.is_away_of_disjoint_supported hIJ hu
  have hOtherRightFiltrationAwayLeft := h.is_away_of_disjoint_supported hIJ hu'
  have F := h.fixed_filtrations_is_flat_subcone
  have hFixedFiltrationBoxClosed : ∀ a b : h.W.M.F, IsGloballyDigitFixed a → IsGloballyDigitFixed b → IsGloballyDigitFixed (a ⊞₂ b) := fun a b ha hb =>
    (globally_fixed_is_closed_cone (X := h.W.M.F)).1.box a ha b hb
  have A1 : x ⊞₂ u = hDigitFlatRepresentative ⊞₂ (projectiveNumerator ⊞₂ u) := by
    rw [(box_dist_assoc_of_away hLeftOrthogonalSupported.1 hLeftOrthogonalSupported.2 (hFixedFiltrationAwayLeft hLeftProjectionFixed) hRightFiltrationAwayLeft).2, ← ex]
  have A2 : x' ⊞₂ u' = otherLeftOrthogonalComponent ⊞₂ (otherLeftInvariantProjection ⊞₂ u') := by
    rw [(box_dist_assoc_of_away hOtherLeftOrthogonalSupported.1 hOtherLeftOrthogonalSupported.2 (hFixedFiltrationAwayLeft hOtherLeftProjectionFixed) hOtherRightFiltrationAwayLeft).2, ← ex']
  have B := box_product_identities_of_cone hCoordinateDomainSpec hLeftConeMembershipSpec hLeftOrthogonalSupported hOtherLeftOrthogonalSupported (hAwayLeftBoxClosed _ _ (hFixedFiltrationAwayLeft hLeftProjectionFixed) hRightFiltrationAwayLeft) (hAwayLeftBoxClosed _ _ (hFixedFiltrationAwayLeft hOtherLeftProjectionFixed) hOtherRightFiltrationAwayLeft)
  rw [← A1, ← A2] at B
  have C := box_product_identities_of_cone hCoordinateDomainSpec hLeftConeMembershipSpec hLeftOrthogonalSupported hOtherLeftOrthogonalSupported (hFixedFiltrationAwayLeft hLeftProjectionFixed) (hFixedFiltrationAwayLeft hOtherLeftProjectionFixed)
  rw [← ex, ← ex'] at C
  have D1 : projectiveNumerator ⊞₂ u = tripleBitCoord ⊞₂ (pu ⊞₂ projectiveNumerator) := by
    rw [(box_dist_assoc_of_away hRightOrthogonalSupported.1 hRightOrthogonalSupported.2 (shiftPairingError hRightProjectionFixed) (shiftPairingError hLeftProjectionFixed)).2, ← hRightDecompositionEq, cone_box_comm]
  have D2 : otherLeftInvariantProjection ⊞₂ u' = rightOrthogonalComponent ⊞₂ (pu' ⊞₂ otherLeftInvariantProjection) := by
    rw [(box_dist_assoc_of_away hOtherRightOrthogonalSupported.1 hOtherRightOrthogonalSupported.2 (shiftPairingError hOtherRightProjectionFixed) (shiftPairingError hOtherLeftProjectionFixed)).2, ← hOtherRightDecompositionEq, cone_box_comm]
  have D := box_product_identities_of_cone hSupportedConeStructure hRightConeMembershipSpec hRightOrthogonalSupported hOtherRightOrthogonalSupported (shiftPairingError (hFixedFiltrationBoxClosed _ _ hRightProjectionFixed hLeftProjectionFixed)) (shiftPairingError (hFixedFiltrationBoxClosed _ _ hOtherRightProjectionFixed hOtherLeftProjectionFixed))
  rw [← D1, ← D2] at D
  have E := box_product_identities_of_cone hSupportedConeStructure hRightConeMembershipSpec hRightOrthogonalSupported hOtherRightOrthogonalSupported (shiftPairingError hRightProjectionFixed) (shiftPairingError hOtherRightProjectionFixed)
  rw [← hRightDecompositionEq, ← hOtherRightDecompositionEq] at E
  have hInvariantPairingExpansion : conePairing (pu ⊞₂ projectiveNumerator) (pu' ⊞₂ otherLeftInvariantProjection) = conePairing pu pu' + conePairing pu otherLeftInvariantProjection + (conePairing projectiveNumerator pu' + conePairing projectiveNumerator otherLeftInvariantProjection) := by
    rw [F.add _ hOtherRightProjectionFixed _ hOtherLeftProjectionFixed _ (hFixedFiltrationBoxClosed _ _ hRightProjectionFixed hLeftProjectionFixed), cone_pairing_comm (pu ⊞₂ projectiveNumerator) pu', cone_pairing_comm (pu ⊞₂ projectiveNumerator) otherLeftInvariantProjection,
      F.add _ hRightProjectionFixed _ hLeftProjectionFixed _ hOtherRightProjectionFixed, F.add _ hRightProjectionFixed _ hLeftProjectionFixed _ hOtherLeftProjectionFixed, cone_pairing_comm pu' pu, cone_pairing_comm pu' projectiveNumerator,
      cone_pairing_comm otherLeftInvariantProjection pu, cone_pairing_comm otherLeftInvariantProjection projectiveNumerator]
    ring
  have hInvariantBoxReorder : (pu ⊞₂ projectiveNumerator) ⊞₂ (pu' ⊞₂ otherLeftInvariantProjection) = (pu ⊞₂ pu') ⊞₂ (projectiveNumerator ⊞₂ otherLeftInvariantProjection) := by
    rw [IsFlatSubcone.box_assoc_on_compatible_points F hRightProjectionFixed hLeftProjectionFixed (hFixedFiltrationBoxClosed _ _ hOtherRightProjectionFixed hOtherLeftProjectionFixed), ← IsFlatSubcone.box_assoc_on_compatible_points F hLeftProjectionFixed hOtherRightProjectionFixed hOtherLeftProjectionFixed,
      cone_box_comm projectiveNumerator pu', IsFlatSubcone.box_assoc_on_compatible_points F hOtherRightProjectionFixed hLeftProjectionFixed hOtherLeftProjectionFixed, ← IsFlatSubcone.box_assoc_on_compatible_points F hRightProjectionFixed hOtherRightProjectionFixed (hFixedFiltrationBoxClosed _ _ hLeftProjectionFixed hOtherLeftProjectionFixed)]
  refine ⟨?_, ?_, ?_⟩
  ·
    have hLeftOrthogonalBoxSupported := hCoordinateDomainSpec.box _ hLeftOrthogonalSupported _ hOtherLeftOrthogonalSupported
    have hRightOrthogonalBoxSupported := hSupportedConeStructure.box _ hRightOrthogonalSupported _ hOtherRightOrthogonalSupported
    rw [B.2.2, C.2.2, (box_dist_assoc_of_away hLeftOrthogonalBoxSupported.1 hLeftOrthogonalBoxSupported.2 (hFixedFiltrationAwayLeft (hFixedFiltrationBoxClosed _ _ hLeftProjectionFixed hOtherLeftProjectionFixed))
        (hAwayLeftBoxClosed _ _ hRightFiltrationAwayLeft hOtherRightFiltrationAwayLeft)).2.symm]
    congr 1
    rw [D.2.2, hInvariantBoxReorder, cone_box_comm (projectiveNumerator ⊞₂ otherLeftInvariantProjection), E.2.2,
      (box_dist_assoc_of_away hRightOrthogonalBoxSupported.1 hRightOrthogonalBoxSupported.2 (shiftPairingError (hFixedFiltrationBoxClosed _ _ hRightProjectionFixed hOtherRightProjectionFixed)) (shiftPairingError (hFixedFiltrationBoxClosed _ _ hLeftProjectionFixed hOtherLeftProjectionFixed))).2]
  ·
    have val_table_size_le_pow := (box_product_identities_of_cone hCoordinateDomainSpec hLeftConeMembershipSpec hLeftOrthogonalSupported hCoordinateDomainSpec.zero (hFixedFiltrationAwayLeft hLeftProjectionFixed) hRightFiltrationAwayLeft).2.1
    rw [← ex, box_zero_left, cone_pairing_zero_right, zero_add] at val_table_size_le_pow
    have two_mul_denom_lt_pow := (box_product_identities_of_cone hSupportedConeStructure hRightConeMembershipSpec hRightOrthogonalSupported hSupportedConeStructure.zero (shiftPairingError hRightProjectionFixed) (shiftPairingError hLeftProjectionFixed)).2.1
    rw [← hRightDecompositionEq, box_zero_left, cone_pairing_zero_right, zero_add] at two_mul_denom_lt_pow
    rw [val_table_size_le_pow, cone_pairing_comm projectiveNumerator u, two_mul_denom_lt_pow, cone_pairing_comm pu projectiveNumerator]
  ·
    rw [B.2.1, D.2.1, hInvariantPairingExpansion, C.2.1, E.2.1, cone_pairing_comm otherLeftInvariantProjection pu]
    ring

end Ext

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations

namespace SupportedGridApproximation
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

/-- A bounded finitely generated filtration admits a nearby grid approximation on the same support with degree at most the original degree. -/
theorem exists_supported_grid_approximation {y : h.W.M.F} {R R' δ : ℝ} {I : Finset RichIndex} (hδ : 0 < δ) (hy : h.IsFinitelyGeneratedFiltration y)
    (hR : HasBoundedSlopeRange y R) (hR' : R + 2 * δ ≤ R') (hI : IsFixedOffCoordinates I y) :
    ∃ w : h.W.M.F, h.IsFinitelyGeneratedFiltration w ∧ IsBoundedGridFiltration w δ R' ∧ IsFixedOffCoordinates I w ∧ h.numberFieldFiltrationDegree w ≤ h.numberFieldFiltrationDegree y ∧ dist w y ≤ 2 * δ := by
  obtain ⟨θ, hθ, hle⟩ := h.filtration_comparison_bound hy hδ
  have hm : totalValuation (h.W.M.Sub Unit) = 1 := by rw [RankedSubspaceSystem.total_valuation_eq_total_mass]; exact h.W.mass
  have hW : y.HasPrimeSupportInClosedInterval R := ⟨fun a ha => by
    have e := y.anti ha
    rw [hR.1] at e
    exact top_unique e, hR.2⟩
  have hM := ValuedFiltration.grid_filtration_of_round_and_shift hδ hW hθ
  have hfin : h.IsFinitelyGeneratedFiltration ((y.discretizeLevels δ θ hδ).translateLevels (-θ)) := by
    simpa using h.finitely_generated_smul_shift 1 (-θ) (h.finitely_generated_discretize hδ hy)
  refine ⟨(y.discretizeLevels δ θ hδ).translateLevels (-θ), hfin, hM.grid_filtration_radius_mono hR', ?_, ?_, ?_⟩
  · intro g I' hg hd
    have e := hI g I' hg hd
    rw [h.W.smul_eq_act_on_filtration] at e ⊢
    rw [h.W.filtration_action_shift]
    congr 1
    ext1
    funext a
    rw [h.W.filtration_action_step, ValuedFiltration.step_discretize_levels, ← h.W.filtration_action_step, e]
  · have e := h.filtration_degree_smul_shift 1 (-θ) (y.discretizeLevels δ θ hδ)
    simp only [one_smul, NNReal.coe_one, one_mul] at e
    rw [e]
    exact hle
  · have d1 := FiltrationUltralimitTheory.dist_translate_le_abs_sub_mul (y.discretizeLevels δ θ hδ) (-θ) 0
    have d2 := ValuedFiltration.dist_discretize_le_grid_mul_sqrt_val hδ y (θ := θ)
    rw [ValuedFiltration.translate_levels_zero, hm, Real.sqrt_one, mul_one] at d1
    rw [hm, Real.sqrt_one, mul_one] at d2
    have := dist_triangle ((y.discretizeLevels δ θ hδ).translateLevels (-θ)) (y.discretizeLevels δ θ hδ) y
    rw [dist_comm (y.discretizeLevels δ θ hδ) y] at this
    have hShiftUpper : |-θ - 0| ≤ δ := by rw [sub_zero, abs_neg, abs_of_nonneg hθ.1]; exact hθ.2.le
    linarith

end SupportedGridApproximation

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations MetricCone

namespace CenteredRationalApproximation
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem total_valuation_eq_one (h : Ext L) : totalValuation (h.W.M.Sub Unit) = 1 := by
  rw [RankedSubspaceSystem.total_valuation_eq_total_mass]; exact h.W.mass

theorem local_place_weight_nonneg (h : Ext L) (p : LiftedFiltration L) : 0 ≤ h.normalizedPrimeLogWeight p :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

def baseLocalPointFamily (h : NumberFieldLocalShuktaData L) : h.PrimeLocalPointFamily := ⟨∅, fun _ => ShiftedLatticeFiltration.o, fun p => (h.toPlaceEmbedding p).defect_base_pow_eq_zero⟩

theorem adjusted_degree_empty_family (h : NumberFieldLocalShuktaData L) (y : h.W.M.F) : h.localPointAdjustedFiltrationDegree (baseLocalPointFamily h) y = h.numberFieldFiltrationDegree y := by
  simp [NumberFieldLocalShuktaData.localPointAdjustedFiltrationDegree, baseLocalPointFamily]

/-- At a local point with zero degree defect, the slope difference is bounded by filtration distance times the point's distance from the origin. -/
theorem abs_slope_sub_le_of_defect_zero (h : NumberFieldLocalShuktaData L) (p : LiftedFiltration L) (y y' : h.W.M.F) (n : (h.toPlaceEmbedding p).T.toShiftedLatticeSystem.X)
    (hn : (h.toPlaceEmbedding p).integerMatrixDegreeDefect n = 0) :
    |(h.toPlaceEmbedding p).b y n - (h.toPlaceEmbedding p).b y' n| ≤ dist y y' * dist n ShiftedLatticeFiltration.o := by
  have key := ((h.toPlaceEmbedding p).centered_lift_metric_and_slope y y').2.2.2.2 n ShiftedLatticeFiltration.o hn (h.toPlaceEmbedding p).defect_base_pow_eq_zero
  simp only [(h.toPlaceEmbedding p).filtration_busemann_slope_at_origin, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (ValuedFiltration.centered_dist_le_dist (total_valuation_eq_one h.toExt) y y') dist_nonneg)

/-- A bound on the base degree increase transfers to the adjusted degree with an error controlled by distance and local point mass. -/
theorem adjusted_degree_le_add_dist_mass (h : NumberFieldLocalShuktaData L) (ν : h.PrimeLocalPointFamily) (y y' : h.W.M.F) (K : ℝ) (hK : h.numberFieldFiltrationDegree y' ≤ h.numberFieldFiltrationDegree y + K) :
    h.localPointAdjustedFiltrationDegree ν y' ≤ h.localPointAdjustedFiltrationDegree ν y + K + dist y' y * h.weightedLocalPointDistance ν := by
  unfold NumberFieldLocalShuktaData.localPointAdjustedFiltrationDegree NumberFieldLocalShuktaData.weightedLocalPointDistance
  have key : ∑ p ∈ ν.supp, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b y (ν.n p) -
      ∑ p ∈ ν.supp, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b y' (ν.n p) ≤
      dist y' y * ∑ p ∈ ν.supp, h.normalizedPrimeLogWeight p * dist (ν.n p) ShiftedLatticeFiltration.o := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have hb := abs_slope_sub_le_of_defect_zero h p y y' (ν.n p) (ν.integerMatrixDegreeDefect p)
    rw [dist_comm y y'] at hb
    have hw := local_place_weight_nonneg h.toExt p
    calc h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b y (ν.n p) - h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b y' (ν.n p)
        = h.normalizedPrimeLogWeight p * ((h.toPlaceEmbedding p).b y (ν.n p) - (h.toPlaceEmbedding p).b y' (ν.n p)) := by ring
      _ ≤ h.normalizedPrimeLogWeight p * (dist y' y * dist (ν.n p) ShiftedLatticeFiltration.o) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb) hw
      _ = dist y' y * (h.normalizedPrimeLogWeight p * dist (ν.n p) ShiftedLatticeFiltration.o) := by ring
  linarith

theorem supported_filtration_mono {h : Ext L} {K K' : Finset RichIndex} {x : h.W.M.F} (hK : K ⊆ K') (hx : IsFixedOffCoordinates K x) :
    IsFixedOffCoordinates K' x :=
  fun g I' hg hd => hx g I' hg (hd.mono_left hK)

theorem supported_centered_filtration {h : Ext L} {K : Finset RichIndex} {x : h.W.M.F} (hx : IsFixedOffCoordinates K x) : IsFixedOffCoordinates K x.centerBySlopeMoment := by
  intro g I' hg hd
  have e := hx g I' hg hd
  rw [FilteredSubspaceSystem.smul_eq_act_on_filtration] at e ⊢
  simp only [ValuedFiltration.centerBySlopeMoment, FilteredSubspaceSystem.filtration_action_shift, FilteredSubspaceSystem.filtration_action_preserves_mean, e]

theorem supported_box_union {h : Ext L} {K K' : Finset RichIndex} {x x' : h.W.M.F} (hx : IsFixedOffCoordinates K x) (hx' : IsFixedOffCoordinates K' x') :
    IsFixedOffCoordinates (K ∪ K') (x ⊞₂ x') := by
  intro g I' hg hd
  have e := supported_filtration_mono Finset.subset_union_left hx g I' hg hd
  have e' := supported_filtration_mono Finset.subset_union_right hx' g I' hg hd
  rw [FilteredSubspaceSystem.smul_eq_act_on_filtration] at e e' ⊢
  rw [FilteredSubspaceSystem.filtration_action_box, e, e']

theorem invariant_norm_le_radial_norm (h : Ext L) (y : h.W.M.F) : radialNorm (projGloballyFixed y) ≤ radialNorm y := by
  obtain ⟨hN, hMappedVectorWitness, -⟩ := h.orthogonal_projection_decomposition y
  have hip := (h.nonpositive_on_fixed_iff_proj_eq_zero (h.extensionRules y)).1 hN _ (h.invariant_projection_box_smul_rename y y 0 1).1
  have hsq := radial_norm_sq_box (h.extensionRules y) (projGloballyFixed y)
  rw [← hMappedVectorWitness, hip] at hsq
  nlinarith [radial_norm_nonneg (projGloballyFixed y), radial_norm_nonneg y, sq_nonneg (radialNorm (h.extensionRules y))]

theorem invariant_norm_le_add_dist (h : Ext L) (u u' : h.W.M.F) : radialNorm (projGloballyFixed u) ≤ radialNorm (projGloballyFixed u') + dist u u' :=
  EntropyProjection.projected_norm_le_add_dist u u'

end CenteredRationalApproximation

namespace NumberFieldLocalShuktaData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

/-- Above a fixed field-dependent threshold, the centered rational approximation estimate holds. -/
theorem exists_threshold_centered_approx : ∃ c : ℝ, ∀ fieldConstant ≥ c, h.HasSmallInvariantPartApproximation fieldConstant := by
  classical
  obtain ⟨c0, hc0⟩ := h.toExt.exists_disjoint_orthogonalizing_box
  obtain ⟨localCompleteCAT0Space, hCutoffMem⟩ := h.degreeComparison
  have hd : (1 : ℝ) ≤ (Fintype.card h.D : ℝ) := by
    have e := Module.finrank_pos (R := ℚ) (M := L)
    rw [Module.finrank_eq_card_basis h.b] at e
    exact_mod_cast e
  set basisRadiusFactor : ℝ := 8 * (Fintype.card h.D : ℝ) ^ 2 with hBasisRadiusFactorDef
  have hBasisRadiusFactorGeEight : 8 ≤ basisRadiusFactor := by nlinarith
  set boundWitness := max localCompleteCAT0Space 0 with hNonnegCostConstantDef
  have hWitnessSecondCondition : 0 ≤ boundWitness := le_max_right _ _
  have hB0 : h.HasGridBoxDefectLowerBound boundWitness := hCutoffMem boundWitness (le_max_left _ _)
  have hLogLowerBound : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M : ℝ := 1 + Real.log (8 * (basisRadiusFactor + 1)) / Real.log 2 with hThresholdDef
  have hLogScaleEstimate : 0 ≤ Real.log (8 * (basisRadiusFactor + 1)) := Real.log_nonneg (by nlinarith)
  have hM : 0 ≤ M := by positivity
  set K : ℝ := boundWitness * (basisRadiusFactor + 1) * M + |c0| / Real.log 2 with hGrowthMajorantDef
  have hK : 0 ≤ K := by positivity
  refine ⟨2 * basisRadiusFactor + 3 + K, fun fieldConstant data_const_le_T => ?_⟩
  intro y R B δ I I₀ hy hI hR hδ hδ1
  clear_value basisRadiusFactor boundWitness M K
  have hm := CenteredRationalApproximation.total_valuation_eq_one h.toExt
  have hZeroCondition : 0 ≤ R := by linarith
  set normOrScale := radialNorm (projGloballyFixed y) with hProjectedNormDef
  have hProjectedNormNonneg : 0 ≤ normOrScale := radial_norm_nonneg _
  have hParameterPositive : normOrScale ≤ R :=
    (CenteredRationalApproximation.invariant_norm_le_radial_norm h.toExt y).trans (SlopeRangeEstimates.radial_norm_le_of_bounded_slopes hm hZeroCondition hy.range)
  obtain ⟨φ, J, hInitialApproximation, hReindexingMeasurability, hConditionalSampleSupport, hIdealNeBot, hRealizationOrInvariance, hN, hInitialDegreeEstimate⟩ := hc0 y I₀ hy.mean
  rw [← hProjectedNormDef] at hRealizationOrInvariance hInitialDegreeEstimate
  set ε := δ / 8 with hApproximationErrorDef
  have hε : 0 < ε := by positivity
  set hRadiusBoundOrEq := basisRadiusFactor * R + 2 * ε with hBasisErrorRadiusDef
  obtain ⟨yr, hBaseFinitelyGenerated, hBaseGridBounds, hBaseFiltrationSupport, hBaseDegreeEstimate, hBaseApproximationConclusion⟩ :=
    SupportedGridApproximation.exists_supported_grid_approximation h.toExt (R' := hRadiusBoundOrEq) hε hy.fin hy.range (by nlinarith) hI
  obtain ⟨correctionFiltration, hConstructedCorrectionFinitelyGenerated, hCorrectionGridBounds, hCorrectionSupport, hCorrectionDegreeEstimate, hCorrectionConclusion⟩ :=
    SupportedGridApproximation.exists_supported_grid_approximation h.toExt (R' := hRadiusBoundOrEq) hε hInitialApproximation hRealizationOrInvariance (by nlinarith) hConditionalSampleSupport
  have hErrorLeEnlargedRadius : ε ≤ hRadiusBoundOrEq := by nlinarith
  clear_value normOrScale ε hRadiusBoundOrEq
  have hConvolutionClosed := hB0 yr correctionFiltration ε hRadiusBoundOrEq hε hErrorLeEnlargedRadius hBaseFinitelyGenerated hConstructedCorrectionFinitelyGenerated hBaseGridBounds hCorrectionGridBounds (CenteredRationalApproximation.baseLocalPointFamily h) ∅ (by simp)
  simp only [Finset.sum_empty, add_zero, CenteredRationalApproximation.adjusted_degree_empty_family] at hConvolutionClosed
  set z := yr ⊞₂ correctionFiltration with hConstructedFiltrationDef
  have hBoxFinitelyGenerated : h.IsFinitelyGeneratedFiltration z := h.pairing_add_inner_le_pairing_box hBaseFinitelyGenerated hConstructedCorrectionFinitelyGenerated
  have hBoundedApproximationSupport : HasBoundedSlopeRange z (2 * hRadiusBoundOrEq) := HasBoundedSlopeRange.bounded_slope_range_box_same_radius ⟨hBaseGridBounds.2.1, hBaseGridBounds.2.2⟩ ⟨hCorrectionGridBounds.2.1, hCorrectionGridBounds.2.2⟩
  have hUniformLowerOrUpper : |yr.slopeMoment| ≤ 2 * ε := by
    have e := ValuedFiltration.abs_slope_moment_sub_le_dist hm yr y
    rw [hy.mean, sub_zero] at e
    linarith
  have hCorrectionPairingBounds : |correctionFiltration.slopeMoment| ≤ 2 * ε := by
    have e := ValuedFiltration.abs_slope_moment_sub_le_dist hm correctionFiltration φ
    rw [hReindexingMeasurability, sub_zero] at e
    linarith
  have hMeanAbsBound : |z.slopeMoment| ≤ 4 * ε := by
    rw [hConstructedFiltrationDef, ValuedFiltration.slope_moment_box_add]
    have := abs_add_le yr.slopeMoment correctionFiltration.slopeMoment
    linarith
  have hr := Ext.IsRat.centerBySlopeMoment (h := h.toExt) hBoxFinitelyGenerated hBoundedApproximationSupport
  set x := y ⊞₂ φ with hScalarArgumentDef
  have hxm : x.slopeMoment = 0 := by rw [hScalarArgumentDef, ValuedFiltration.slope_moment_box_add, hy.mean, hReindexingMeasurability, add_zero]
  have hApproximationDistLe : dist z x ≤ 4 * ε := by
    have := dist_box_le_sum_dist yr correctionFiltration y φ
    linarith
  have hCenteredApproximationDist : dist z.centerBySlopeMoment x ≤ 4 * ε := ((DigitFiltrations.centered_dist_le_dist hm z hxm).1).trans hApproximationDistLe
  have hEventualCoordinateEstimate : radialNorm φ ≤ basisRadiusFactor * normOrScale := SlopeRangeEstimates.radial_norm_le_of_bounded_slopes hm (by positivity) hRealizationOrInvariance
  have hDistEqCorrectionNorm : dist x y = radialNorm φ := by rw [dist_comm]; exact dist_left_box_eq_radial_norm y φ
  have hdist : dist z.centerBySlopeMoment y ≤ basisRadiusFactor * normOrScale + 4 * ε := by
    have := dist_triangle z.centerBySlopeMoment x y
    linarith
  have hInvariantProjectionZero : projGloballyFixed x = 0 := (DigitFiltrations.nonpositive_on_fixed_iff_proj_eq_zero x).1 hN
  have hNonnegativeOrProjectedNorm : radialNorm (projGloballyFixed z.centerBySlopeMoment) ≤ 4 * ε := by
    have := CenteredRationalApproximation.invariant_norm_le_add_dist h.toExt z.centerBySlopeMoment x
    rw [hInvariantProjectionZero, radial_norm_zero] at this
    linarith
  set Λ := Real.log (2 * R / δ) with hPenaltyParameterDef
  have hΛ : Real.log 2 ≤ Λ := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hδ]; linarith
  have hPenaltyNonneg : 0 ≤ Λ := hLogLowerBound.le.trans hΛ
  clear_value Λ
  have hTwoErrorLeRadius : 2 * ε ≤ R := by rw [hApproximationErrorDef]; linarith
  have hEnlargedRadiusLe : hRadiusBoundOrEq ≤ (basisRadiusFactor + 1) * R := by rw [hBasisErrorRadiusDef]; linarith
  have hEnlargedRadiusPos : 0 < hRadiusBoundOrEq := hε.trans_le hErrorLeEnlargedRadius
  have hFirstWitness : Real.log (2 * hRadiusBoundOrEq / ε) ≤ Real.log (8 * (basisRadiusFactor + 1)) + Λ := by
    rw [hPenaltyParameterDef, ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    calc 2 * hRadiusBoundOrEq / ε = 16 * hRadiusBoundOrEq / δ := by rw [hApproximationErrorDef]; field_simp; ring
      _ ≤ 16 * ((basisRadiusFactor + 1) * R) / δ := div_le_div_of_nonneg_right (by nlinarith) hδ.le
      _ = 8 * (basisRadiusFactor + 1) * (2 * R / δ) := by    ring
  have hL2 : Real.log (8 * (basisRadiusFactor + 1)) ≤ Real.log (8 * (basisRadiusFactor + 1)) / Real.log 2 * Λ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hLogLowerBound]
    exact mul_le_mul_of_nonneg_left hΛ hLogScaleEstimate
  have hL : Real.log (2 * hRadiusBoundOrEq / ε) ≤ M * Λ := by
    calc Real.log (2 * hRadiusBoundOrEq / ε) ≤ Real.log (8 * (basisRadiusFactor + 1)) + Λ := hFirstWitness
      _ ≤ Real.log (8 * (basisRadiusFactor + 1)) / Real.log 2 * Λ + Λ := by linarith
      _ = M * Λ := by rw [hThresholdDef]; ring
  have hZeroTermFiniteOrScalePos : 0 ≤ Real.log (2 * hRadiusBoundOrEq / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hRadiusFactorSuccNonneg : 0 ≤ basisRadiusFactor + 1 := by linarith only [hBasisRadiusFactorGeEight]
  have hLogarithmicCostBound : boundWitness * hRadiusBoundOrEq * Real.log (2 * hRadiusBoundOrEq / ε) ≤ boundWitness * (basisRadiusFactor + 1) * M * (R * Λ) := by
    calc boundWitness * hRadiusBoundOrEq * Real.log (2 * hRadiusBoundOrEq / ε) ≤ boundWitness * ((basisRadiusFactor + 1) * R) * (M * Λ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hEnlargedRadiusLe hWitnessSecondCondition) hL hZeroTermFiniteOrScalePos (mul_nonneg hWitnessSecondCondition (mul_nonneg hRadiusFactorSuccNonneg hZeroCondition))
      _ = boundWitness * (basisRadiusFactor + 1) * M * (R * Λ) := by ring
  have hCorrectionDegreeBound : h.numberFieldFiltrationDegree correctionFiltration ≤ |c0| / Real.log 2 * (R * Λ) := by
    have h1 : c0 * normOrScale ≤ |c0| * R :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) hProjectedNormNonneg).trans (mul_le_mul_of_nonneg_left hParameterPositive (abs_nonneg _))
    have h2 : |c0| * R ≤ |c0| / Real.log 2 * (R * Λ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hLogLowerBound]
      have e := mul_le_mul_of_nonneg_left hΛ (mul_nonneg (abs_nonneg c0) hZeroCondition)
      have e' : |c0| * R * Real.log 2 ≤ |c0| * R * Λ := e
      calc |c0| * R * Real.log 2 ≤ |c0| * R * Λ := e'
        _ = |c0| * (R * Λ) := by ring
    linarith only [h1, h2, hCorrectionDegreeEstimate, hInitialDegreeEstimate]
  have hRadiusLogProductNonneg : 0 ≤ R * Λ := mul_nonneg hZeroCondition hPenaltyNonneg
  have hDegreeConstantLe : K ≤ fieldConstant := by linarith only [data_const_le_T, hBasisRadiusFactorGeEight, hK]
  have hConvolutionDegreeLe : h.numberFieldFiltrationDegree z ≤ h.numberFieldFiltrationDegree y + fieldConstant * R * Λ := by
    have e2 : K * (R * Λ) ≤ fieldConstant * (R * Λ) := mul_le_mul_of_nonneg_right hDegreeConstantLe hRadiusLogProductNonneg
    have hFirstDerivedBound : K * (R * Λ) = boundWitness * (basisRadiusFactor + 1) * M * (R * Λ) + |c0| / Real.log 2 * (R * Λ) := by rw [hGrowthMajorantDef]; ring
    have : fieldConstant * R * Λ = fieldConstant * (R * Λ) := by ring
    rw [this]
    linarith only [e2, hFirstDerivedBound, hConvolutionClosed, hBaseDegreeEstimate, hCorrectionDegreeBound, hLogarithmicCostBound]
  have hProjectiveHeightEstimate : h.numberFieldFiltrationDegree z.centerBySlopeMoment ≤ h.numberFieldFiltrationDegree y + fieldConstant * R * Λ := hr.ht.trans hConvolutionDegreeLe
  have hcR : (2 * basisRadiusFactor + 3) * R ≤ fieldConstant * R := mul_le_mul_of_nonneg_right (by linarith only [data_const_le_T, hK]) hZeroCondition
  have hWeightedNormBound : basisRadiusFactor * normOrScale ≤ fieldConstant * normOrScale := mul_le_mul_of_nonneg_right (by linarith only [data_const_le_T, hK, hBasisRadiusFactorGeEight]) hProjectedNormNonneg
  have hSecondErrorConstraint : 8 * ε = δ := by rw [hApproximationErrorDef]; ring
  refine ⟨z.centerBySlopeMoment, J, hIdealNeBot, CenteredRationalApproximation.supported_centered_filtration (CenteredRationalApproximation.supported_box_union hBaseFiltrationSupport hCorrectionSupport), ?_, ?_, ?_, ?_⟩
  · refine hr.mono ?_ ?_
    · have e : 2 * hRadiusBoundOrEq = 2 * (basisRadiusFactor * R) + 4 * ε := by rw [hBasisErrorRadiusDef]; ring
      linarith only [e, hMeanAbsBound, hcR, hSecondErrorConstraint, hδ1, hR]
    · linarith only [hy.ht, hConvolutionDegreeLe]
  · linarith only [hdist, hWeightedNormBound, hSecondErrorConstraint, hε]
  · linarith only [hNonnegativeOrProjectedNorm, hSecondErrorConstraint, hε]
  · intro ν
    exact CenteredRationalApproximation.adjusted_degree_le_add_dist_mass h ν y z.centerBySlopeMoment _ hProjectiveHeightEstimate

end NumberFieldLocalShuktaData


end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field.DegreeLowerBounds

/-- A nonnegative function admits an approximate minimizer with controlled distance from the starting point and a global lower comparison. -/
theorem exists_approx_minimizer_dist_bound {X : Type*} [PseudoMetricSpace X] (C : Set X) (f : X → ℝ)
    (hf : ∀ u ∈ C, 0 ≤ f u) {S₀ : X} (hAuxiliaryCardBound : S₀ ∈ C) {B s : ℝ} (hB : f S₀ ≤ B) (hs : 0 < s) :
    ∃ BucketPayloadArray ∈ C, f BucketPayloadArray ≤ B + 1 ∧ s * dist BucketPayloadArray S₀ ≤ B + 1 ∧ ∀ u ∈ C, f BucketPayloadArray - 1 - s * dist u BucketPayloadArray ≤ f u := by
  have hSideCondition : ((fun u => f u + s * dist u S₀) '' C).Nonempty := ⟨_, S₀, hAuxiliaryCardBound, rfl⟩
  have hbdd : BddBelow ((fun u => f u + s * dist u S₀) '' C) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact add_nonneg (hf u hu) (mul_nonneg hs.le dist_nonneg)
  obtain ⟨_, ⟨BucketPayloadArray, hBucketPayloadArrayEq, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hSideCondition (lt_add_one _)
  beta_reduce at hlt
  have hinf : ∀ u ∈ C, sInf ((fun u => f u + s * dist u S₀) '' C) ≤ f u + s * dist u S₀ :=
    fun u hu => csInf_le hbdd ⟨u, hu, rfl⟩
  have h0 := hinf S₀ hAuxiliaryCardBound
  rw [dist_self, mul_zero, add_zero] at h0
  have hd : 0 ≤ s * dist BucketPayloadArray S₀ := mul_nonneg hs.le dist_nonneg
  have hPointwiseComparison := hf BucketPayloadArray hBucketPayloadArrayEq
  refine ⟨BucketPayloadArray, hBucketPayloadArrayEq, by linarith, by linarith, fun u hu => ?_⟩
  have hu' := hinf u hu
  have upperTriangularBound : dist u S₀ ≤ dist u BucketPayloadArray + dist BucketPayloadArray S₀ := dist_triangle u BucketPayloadArray S₀
  have := mul_le_mul_of_nonneg_left upperTriangularBound hs.le
  linarith

end ShuktaAnalysis.Field.DegreeLowerBounds
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal

namespace ShuktaAnalysis.Field.DyadicFiltrationStep
open Shukta Shukta.DigitFiltrations MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def baseLocalPointFamily (h : NumberFieldLocalShuktaData L) : h.PrimeLocalPointFamily := ⟨∅, fun _ => ShiftedLatticeFiltration.o, fun p => (h.toPlaceEmbedding p).defect_base_pow_eq_zero⟩

theorem adjusted_degree_empty_family (h : NumberFieldLocalShuktaData L) (y : h.W.M.F) : h.localPointAdjustedFiltrationDegree (baseLocalPointFamily h) y = h.numberFieldFiltrationDegree y := by
  simp [NumberFieldLocalShuktaData.localPointAdjustedFiltrationDegree, baseLocalPointFamily]

/-- A bounded filtration on an integer multiple of a grid spacing is also on the finer grid. -/
theorem bounded_grid_of_nat_mul_spacing {M : Type} [NormalizedCompleteValuedLattice M] {y : ValuedFiltration M} {δ R : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n)
    (h : IsBoundedGridFiltration y (n * δ) R) : IsBoundedGridFiltration y δ R := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, h2, h3⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnd : 0 < (n : ℝ) * δ := mul_pos hn' hδ
  have hColDefectLeShift : a ≤ δ * ⌈a / δ⌉ := by
    have := Int.le_ceil (a / δ)
    rwa [div_le_iff₀ hδ, mul_comm] at this
  have hRescaledResidualLe : δ * ⌈a / δ⌉ ≤ (n * δ) * ⌈a / (n * δ)⌉ := by
    have hc : a / (n * δ) ≤ ⌈a / (n * δ)⌉ := Int.le_ceil _
    have hc' : a / δ ≤ ((n * ⌈a / (n * δ)⌉ : ℤ) : ℝ) := by
      push_cast
      rw [div_le_iff₀ hnd] at hc
      rw [div_le_iff₀ hδ]
      nlinarith
    have := Int.ceil_le.2 hc'
    have h' : ((⌈a / δ⌉ : ℤ) : ℝ) ≤ ((n * ⌈a / (n * δ)⌉ : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    nlinarith
  apply le_antisymm
  · rw [h1 a]
    exact y.anti hRescaledResidualLe
  · exact y.anti hColDefectLeShift

/-- Positive scaling multiplies the grid spacing and the slope radius by the same factor. -/
theorem bounded_grid_filtration_smul {M : Type} [NormalizedCompleteValuedLattice M] {y : ValuedFiltration M} {δ R : ℝ} (h : IsBoundedGridFiltration y δ R) {t : ℝ≥0} (ht : 0 < t) :
    IsBoundedGridFiltration (t • y) (t * δ) (t * R) := by
  obtain ⟨h1, h2, h3⟩ := h
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hPositiveOrNonneg : t ≠ 0 := ht.ne'
  have htp : (0 : ℝ) < t := by exact_mod_cast ht
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [ValuedFiltration.smul_filtration_step hPositiveOrNonneg, ValuedFiltration.smul_filtration_step hPositiveOrNonneg, h1 (a / t), div_div, mul_assoc, mul_div_cancel_left₀ _ ht']
  · rw [ValuedFiltration.smul_filtration_step hPositiveOrNonneg, neg_div, mul_div_cancel_left₀ _ ht', h2]
  · rw [ValuedFiltration.smul_filtration_step hPositiveOrNonneg]
    apply h3
    rw [gt_iff_lt, lt_div_iff₀ htp, mul_comm]
    exact ha

theorem bounded_grid_of_renaming_action (h : Ext L) (g : finiteRenamingGroup RichIndex) {y : h.W.M.F} {δ R : ℝ} (hy : IsBoundedGridFiltration y δ R) :
    IsBoundedGridFiltration (h.W.actOnFiltration g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [FilteredSubspaceSystem.filtration_action_step, FilteredSubspaceSystem.filtration_action_step, ← h1 a]
  · rw [FilteredSubspaceSystem.filtration_action_step, h2]; simp
  · rw [FilteredSubspaceSystem.filtration_action_step, h3 a ha]; simp

theorem box_supported_on_union {h : Ext L} {K K' : Finset RichIndex} {x x' : h.W.M.F} (hx : IsFixedOffCoordinates K x)
    (hx' : IsFixedOffCoordinates K' x') : IsFixedOffCoordinates (K ∪ K') (x ⊞₂ x') := by
  intro g I' hg hd
  have e := hx.mono Finset.subset_union_left g I' hg hd
  have e' := hx'.mono Finset.subset_union_right g I' hg hd
  rw [FilteredSubspaceSystem.smul_eq_act_on_filtration] at e e' ⊢
  rw [FilteredSubspaceSystem.filtration_action_box, e, e']

theorem smul_preserves_digit_support {h : Ext L} {K : Finset RichIndex} {x : h.W.M.F} (hx : IsFixedOffCoordinates K x) (c : ℝ≥0) :
    IsFixedOffCoordinates K (c • x) := by
  intro g I' hg hd
  have e := hx g I' hg hd
  rw [FilteredSubspaceSystem.smul_eq_act_on_filtration] at e ⊢
  rw [FilteredSubspaceSystem.filtration_action_nnreal_smul, e]

theorem half_smul_self_box {h : Ext L} (x : h.W.M.F) : (1 / 2 : ℝ≥0) • (x ⊞₂ x) = x := by
  rw [smul_box_distrib, smul_box_smul_same]
  norm_num

theorem two_smul_half_smul_filtration {h : Ext L} (x : h.W.M.F) : (2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • x) = x := by
  rw [smul_smul]
  norm_num

theorem box_smul_same {h : Ext L} (x : h.W.M.F) : x ⊞₂ x = (2 : ℝ≥0) • x := by
  have e := smul_box_smul_same (1 : ℝ≥0) 1 x
  rw [one_smul] at e
  rw [e]
  norm_num

end ShuktaAnalysis.Field.DyadicFiltrationStep

namespace ShuktaAnalysis.Field.DegreeLowerBounds
open Shukta MetricCone CompleteCAT0Space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

theorem two_mul_card_fiber_le_card_add_one : ∃ C : ℝ, ∀ (BucketPayloadArray v : h.W.M.F) (R₁ R₂ δ δ' : ℝ) (m : ℕ) (J' K I' : Finset RichIndex),
    h.IsFinitelyGeneratedFiltration BucketPayloadArray → IsBoundedGridFiltration BucketPayloadArray δ R₁ → DigitFiltrations.IsFixedOffCoordinates J' BucketPayloadArray → h.IsFinitelyGeneratedFiltration v → IsBoundedGridFiltration v δ' R₂ →
    DigitFiltrations.IsFixedOffCoordinates K v → Disjoint K (J' ∪ I') → 1 ≤ m → δ = m * δ' → 0 < δ' → δ ≤ 1 → 1 ≤ R₁ → 1 ≤ R₂ →
    ∃ (v' : h.W.M.F) (K' : Finset RichIndex), h.IsFinitelyGeneratedFiltration v' ∧ IsBoundedGridFiltration v' (δ' / 2) R₂ ∧ DigitFiltrations.IsFixedOffCoordinates K' v' ∧
      Disjoint K' (J' ∪ I') ∧ DigitFiltrations.projGloballyFixed v' = DigitFiltrations.projGloballyFixed v ∧
      radialNorm v' ^ 2 = (radialNorm v ^ 2 + radialNorm (DigitFiltrations.projGloballyFixed v) ^ 2) / 2 ∧
      h.numberFieldFiltrationDegree (BucketPayloadArray ⊞₂ v') ≤ h.numberFieldFiltrationDegree (BucketPayloadArray ⊞₂ v) + C * (R₁ + R₂) * Real.log (2 * (R₁ + R₂) / δ') := by
  classical
  obtain ⟨localCompleteCAT0Space, hCutoffMem⟩ := h.degreeComparison
  set boundWitness := max localCompleteCAT0Space 0 with hNonnegCostConstantDef
  have hB0 : h.HasGridBoxDefectLowerBound boundWitness := hCutoffMem boundWitness (le_max_left _ _)
  refine ⟨boundWitness / 2, ?_⟩
  intro BucketPayloadArray v R₁ R₂ δ δ' m J' K I' hBaseFiniteGeneration hBaseBoundedGrid hBaseDigitSupport hFirstMembership hInputGridBounds hInputDigitSupport hdisj hm hδ base_error_le_comparison_error hδ1 hR₁ hR₂
  obtain ⟨g, K₂, hK₂, hex⟩ := DigitFiltrations.exists_fresh_digit_block_swap K (J' ∪ I')
  have hRenamingOnPairSupport := (DigitFiltrations.IsDigitBlockSwap.renaming hex).1
  set w := g • v with hTransportedTermDef
  have hRenamingActionEq : w = h.W.actOnFiltration g v := FilteredSubspaceSystem.smul_eq_act_on_filtration h.W g v
  have hTransportedFinitelyGenerated : h.IsFinitelyGeneratedFiltration w := hRenamingActionEq ▸ h.finitely_generated_act_on_filtration g hFirstMembership
  have hChosenValueIdentity : IsBoundedGridFiltration w δ' R₂ := hRenamingActionEq ▸ DyadicFiltrationStep.bounded_grid_of_renaming_action h.toExt g hInputGridBounds
  have hwK : DigitFiltrations.IsFixedOffCoordinates K₂ w := by
    have e := DigitFiltrations.IsFixedOffCoordinates.is_convergent_basis_average (I := ∅) (by simpa using hInputDigitSupport) hex (by simp)
    simpa using e
  have hPairSupportsDisjoint : Disjoint K K₂ := (hK₂.mono_right Finset.subset_union_left).symm
  have hBaseDisjointFromPairSupport : Disjoint J' (K ∪ K₂) := by
    refine Finset.disjoint_union_right.2 ⟨?_, ?_⟩
    · exact (hdisj.mono_right Finset.subset_union_left).symm
    · exact (hK₂.mono_right (fun x hx => Finset.mem_union_right _ (Finset.mem_union_left _ hx))).symm
  set v' := (1 / 2 : ℝ≥0) • (v ⊞₂ w) with hNewFiltrationDef
  have hvw : v ⊞₂ w = (2 : ℝ≥0) • v' := (DyadicFiltrationStep.two_smul_half_smul_filtration (v ⊞₂ w)).symm
  have hAverageFinitelyGenerated : h.IsFinitelyGeneratedFiltration v' := by
    have e := h.finitely_generated_smul_shift (1 / 2 : ℝ≥0) 0 (h.pairing_add_inner_le_pairing_box hFirstMembership hTransportedFinitelyGenerated)
    simp only [ValuedFiltration.translate_levels_zero] at e
    exact e
  have hAveragedSupportUnion : DigitFiltrations.IsFixedOffCoordinates (K ∪ K₂) v' := DyadicFiltrationStep.smul_preserves_digit_support (DyadicFiltrationStep.box_supported_on_union hInputDigitSupport hwK) _
  have hp := h.toExt.invariant_projection_box_smul_rename v w (1 / 2) g
  have hAuxiliaryComparison : DigitFiltrations.projGloballyFixed w = DigitFiltrations.projGloballyFixed v := (h.toExt.invariant_projection_box_smul_rename v v 0 g).2.2.2
  have hAverageInvariantProjection : DigitFiltrations.projGloballyFixed v' = DigitFiltrations.projGloballyFixed v := by
    rw [hNewFiltrationDef, (h.toExt.invariant_projection_box_smul_rename (v ⊞₂ w) v (1 / 2) g).2.2.1, (h.toExt.invariant_projection_box_smul_rename v w 0 g).2.1, hAuxiliaryComparison,
      DyadicFiltrationStep.half_smul_self_box]
  have hProductEstimate := h.toExt.box_pairing_identities_disjoint_support K K₂ hPairSupportsDisjoint v v w w hInputDigitSupport hInputDigitSupport hwK hwK
  have hWitnessNormIdentity : radialNorm w ^ 2 = radialNorm v ^ 2 := by
    rw [← cone_pairing_self, ← cone_pairing_self, hRenamingActionEq, FilteredSubspaceSystem.filtration_action_preserves_inner]
  have hip : conePairing v w = radialNorm (DigitFiltrations.projGloballyFixed v) ^ 2 := by
    rw [hProductEstimate.2.1, hAuxiliaryComparison, cone_pairing_self]
  refine ⟨v', K ∪ K₂, hAverageFinitelyGenerated, ?_, hAveragedSupportUnion, ?_, hAverageInvariantProjection, ?_, ?_⟩
  ·
    have e := DyadicFiltrationStep.bounded_grid_filtration_smul (IsBoundedGridFiltration.box base_error_le_comparison_error hInputGridBounds hChosenValueIdentity) (t := (1 / 2 : ℝ≥0)) (by norm_num)
    convert e using 2
    · push_cast; ring
    · push_cast; ring
  · exact Finset.disjoint_union_left.2 ⟨hdisj, hK₂.mono_right Finset.subset_union_right⟩
  ·
    rw [hNewFiltrationDef, radial_norm_smul, mul_pow, radial_norm_sq_box, hWitnessNormIdentity, hip]
    push_cast
    ring
  ·
    have hBaseFixedBySmul : g • BucketPayloadArray = BucketPayloadArray := hBaseDigitSupport g (K ∪ K₂) hRenamingOnPairSupport hBaseDisjointFromPairSupport
    set a := BucketPayloadArray ⊞₂ v with hDecayRateDef
    have haF : h.IsFinitelyGeneratedFiltration a := h.pairing_add_inner_le_pairing_box hBaseFiniteGeneration hFirstMembership
    have hga : g • a = BucketPayloadArray ⊞₂ w := by
      rw [hDecayRateDef, FilteredSubspaceSystem.smul_eq_act_on_filtration, FilteredSubspaceSystem.filtration_action_box, ← FilteredSubspaceSystem.smul_eq_act_on_filtration, ← FilteredSubspaceSystem.smul_eq_act_on_filtration, hBaseFixedBySmul]
    have hRenamedBaseFinitelyGenerated : h.IsFinitelyGeneratedFiltration (g • a) := by rw [FilteredSubspaceSystem.smul_eq_act_on_filtration]; exact h.finitely_generated_act_on_filtration g haF
    have hFineSpacingLe : δ' ≤ δ := by
      rw [hδ]; have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    have hBaseOnFineGrid : IsBoundedGridFiltration BucketPayloadArray δ' R₁ := DyadicFiltrationStep.bounded_grid_of_nat_mul_spacing base_error_le_comparison_error hm (hδ ▸ hBaseBoundedGrid)
    have haM : IsBoundedGridFiltration a δ' (R₁ + R₂) := IsBoundedGridFiltration.box base_error_le_comparison_error hBaseOnFineGrid hInputGridBounds
    have hRenamedBoxGrid : IsBoundedGridFiltration (g • a) δ' (R₁ + R₂) := by
      rw [FilteredSubspaceSystem.smul_eq_act_on_filtration]; exact DyadicFiltrationStep.bounded_grid_of_renaming_action h.toExt g haM
    have hConvolutionClosed := hB0 a (g • a) δ' (R₁ + R₂) base_error_le_comparison_error (by linarith) haF hRenamedBaseFinitelyGenerated haM hRenamedBoxGrid (DyadicFiltrationStep.baseLocalPointFamily h) ∅
      (by simp)
    simp only [Finset.sum_empty, add_zero, DyadicFiltrationStep.adjusted_degree_empty_family] at hConvolutionClosed
    have hRenamedDegreeEq : h.numberFieldFiltrationDegree (g • a) = h.numberFieldFiltrationDegree a := by rw [FilteredSubspaceSystem.smul_eq_act_on_filtration]; exact h.filtration_degree_renaming_eq g haF
    have hvw' : DigitFiltrations.IsFixedOffCoordinates (K ∪ K₂) v := hInputDigitSupport.mono Finset.subset_union_left
    have hww' : DigitFiltrations.IsFixedOffCoordinates (K ∪ K₂) w := hwK.mono Finset.subset_union_right
    have hRealPartFormula : a ⊞₂ g • a = (2 : ℝ≥0) • (BucketPayloadArray ⊞₂ v') := by
      rw [hga, hDecayRateDef, (h.toExt.box_pairing_identities_disjoint_support J' (K ∪ K₂) hBaseDisjointFromPairSupport BucketPayloadArray BucketPayloadArray v w hBaseDigitSupport hBaseDigitSupport hvw' hww').1, hvw,
        DyadicFiltrationStep.box_smul_same, ← smul_box_distrib]
    have h2 : h.numberFieldFiltrationDegree (a ⊞₂ g • a) = 2 * h.numberFieldFiltrationDegree (BucketPayloadArray ⊞₂ v') := by
      rw [hRealPartFormula]
      have e := h.filtration_degree_smul_shift (2 : ℝ≥0) 0 (BucketPayloadArray ⊞₂ v')
      simp only [ValuedFiltration.translate_levels_zero] at e
      exact_mod_cast e
    rw [h2, hRenamedDegreeEq] at hConvolutionClosed
    have e : boundWitness / 2 * (R₁ + R₂) * Real.log (2 * (R₁ + R₂) / δ') =
        boundWitness * (R₁ + R₂) * Real.log (2 * (R₁ + R₂) / δ') / 2 := by ring
    rw [e]
    linarith

end ShuktaAnalysis.Field.DegreeLowerBounds
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field.DegreeLowerBounds
open Shukta MetricCone CompleteCAT0Space

namespace DyadicIteration
open Shukta.DigitFiltrations
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem total_valuation_eq_one (h : Ext L) : totalValuation (h.W.M.Sub Unit) = 1 := by
  rw [RankedSubspaceSystem.total_valuation_eq_total_mass]; exact h.W.mass

theorem bounded_grid_of_renaming_action (h : Ext L) (g : finiteRenamingGroup RichIndex) {y : h.W.M.F} {δ R : ℝ} (hy : IsBoundedGridFiltration y δ R) :
    IsBoundedGridFiltration (h.W.actOnFiltration g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [FilteredSubspaceSystem.filtration_action_step, FilteredSubspaceSystem.filtration_action_step, h1 a]
  · rw [FilteredSubspaceSystem.filtration_action_step, h2, map_top]
  · rw [FilteredSubspaceSystem.filtration_action_step, h3 a ha, map_bot]

theorem act_on_filtration_clip (h : Ext L) (g : finiteRenamingGroup RichIndex) (A : ℝ≥0) (y : h.W.M.F) :
    h.W.actOnFiltration g (y.truncateRange A) = (h.W.actOnFiltration g y).truncateRange A := by
  refine ValuedFiltration.ext (funext fun a => ?_)
  rw [FilteredSubspaceSystem.filtration_action_step, ValuedFiltration.step_truncate_range, ValuedFiltration.step_truncate_range, FilteredSubspaceSystem.filtration_action_step]
  split_ifs
  · exact map_top _
  · rfl
  · exact map_bot _

theorem clip_preserves_digit_support {h : Ext L} {K : Finset RichIndex} {y : h.W.M.F} (hy : IsFixedOffCoordinates K y) (A : ℝ≥0) :
    IsFixedOffCoordinates K (y.truncateRange A) := by
  intro g I' hg hd
  have e := hy g I' hg hd
  rw [FilteredSubspaceSystem.smul_eq_act_on_filtration] at e ⊢
  rw [act_on_filtration_clip, e]

theorem supported_box_union {h : Ext L} {K K' : Finset RichIndex} {x x' : h.W.M.F} (hx : IsFixedOffCoordinates K x)
    (hx' : IsFixedOffCoordinates K' x') : IsFixedOffCoordinates (K ∪ K') (x ⊞₂ x') := by
  intro g I' hg hd
  have e := hx g I' hg (hd.mono_left Finset.subset_union_left)
  have e' := hx' g I' hg (hd.mono_left Finset.subset_union_right)
  rw [FilteredSubspaceSystem.smul_eq_act_on_filtration] at e e' ⊢
  rw [FilteredSubspaceSystem.filtration_action_box, e, e']

theorem le_grid_point_iff_ceil_le {δ : ℝ} (hδ : 0 < δ) (m : ℤ) (a : ℝ) : a ≤ δ * m ↔ δ * ⌈a / δ⌉ ≤ δ * m := by
  rw [mul_le_mul_iff_of_pos_left hδ, Int.cast_le, Int.ceil_le, div_le_iff₀ hδ, mul_comm]

/-- Clipping at a grid-aligned cutoff gives a filtration on the same grid with radius bounded by any upper bound for the cutoff. -/
theorem bounded_grid_clip_of_grid_cutoff {L' : Type} [NormalizedCompleteValuedLattice L'] {w : ValuedFiltration L'} {δ R R' : ℝ} (hδ : 0 < δ) (hw : IsBoundedGridFiltration w δ R') (n : ℤ) (A : ℝ≥0)
    (hA : (A : ℝ) = δ * n) (hCutoffOrIndependence : (A : ℝ) ≤ R) : IsBoundedGridFiltration (w.truncateRange A) δ R := by
  obtain ⟨h1, -, -⟩ := hw
  have e1 : ∀ a, a ≤ -(A : ℝ) ↔ δ * ⌈a / δ⌉ ≤ -(A : ℝ) := fun a => by
    have e := le_grid_point_iff_ceil_le hδ (-n) a
    rw [hA]
    push_cast at e
    simpa only [mul_neg] using e
  have e2 : ∀ a, a ≤ (A : ℝ) ↔ δ * ⌈a / δ⌉ ≤ (A : ℝ) := fun a => by
    rw [hA]
    exact le_grid_point_iff_ceil_le hδ n a
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [ValuedFiltration.step_truncate_range, ValuedFiltration.step_truncate_range]
    by_cases hFirstConstraint : a ≤ -(A : ℝ)
    · rw [if_pos hFirstConstraint, if_pos ((e1 a).1 hFirstConstraint)]
    · rw [if_neg hFirstConstraint, if_neg (mt (e1 a).2 hFirstConstraint)]
      by_cases hSecondConstraint : a ≤ (A : ℝ)
      · rw [if_pos hSecondConstraint, if_pos ((e2 a).1 hSecondConstraint)]
        exact h1 a
      · rw [if_neg hSecondConstraint, if_neg (mt (e2 a).2 hSecondConstraint)]
  · rw [ValuedFiltration.step_truncate_range, if_pos (by linarith)]
  · have hSupportingCondition : (0 : ℝ) ≤ A := A.2
    rw [ValuedFiltration.step_truncate_range, if_neg (by linarith), if_neg (by linarith)]

theorem clip_eq_self_at_grid_floor {L' : Type} [NormalizedCompleteValuedLattice L'] {y : ValuedFiltration L'} {δ R : ℝ} (hδ : 0 < δ) (hy : IsBoundedGridFiltration y δ R) (A : ℝ≥0)
    (hA : (A : ℝ) = δ * ⌊R / δ⌋) : y.truncateRange A = y := by
  obtain ⟨h1, h2, h3⟩ := hy
  apply HasBoundedSlopeRange.truncate_range_eq_self_of_bounded
  refine ⟨?_, fun a ha => ?_⟩
  · have e : -(A : ℝ) = δ * ⌈-R / δ⌉ := by
      rw [hA, neg_div, Int.ceil_neg]
      push_cast
      ring
    rw [e, ← h1, h2]
  · have h4 : (⌊R / δ⌋ : ℝ) < a / δ := by
      rw [lt_div_iff₀ hδ, mul_comm, ← hA]
      exact ha
    have h5 : ⌊R / δ⌋ < ⌈a / δ⌉ := by exact_mod_cast h4.trans_le (Int.le_ceil _)
    have hLowerBudgetEstimate : ⌊R / δ⌋ + 1 ≤ ⌈a / δ⌉ := Int.add_one_le_iff.mpr h5
    have hPositiveMargin : (⌊R / δ⌋ : ℝ) + 1 ≤ ⌈a / δ⌉ := by exact_mod_cast hLowerBudgetEstimate
    have h7 : R / δ < (⌊R / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hArithmeticRewrite := (div_lt_iff₀ hδ).1 (h7.trans_le hPositiveMargin)
    rw [h1 a]
    exact h3 _ (by linarith [mul_comm (⌈a / δ⌉ : ℝ) δ])

/-- Each dyadic averaging step halves the excess squared norm while retaining the invariant projection and controlling the accumulated degree increase. -/
theorem exists_dyadic_variance_reduction (h : NumberFieldLocalShuktaData L) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ (BucketPayloadArray v₀ : h.W.M.F) (R δ : ℝ) (J' K₀ I' : Finset RichIndex), h.IsFinitelyGeneratedFiltration BucketPayloadArray → IsBoundedGridFiltration BucketPayloadArray δ (R + 1) →
    DigitFiltrations.IsFixedOffCoordinates J' BucketPayloadArray → h.IsFinitelyGeneratedFiltration v₀ → IsBoundedGridFiltration v₀ δ R → DigitFiltrations.IsFixedOffCoordinates K₀ v₀ → Disjoint K₀ (J' ∪ I') →
    0 < δ → δ ≤ 1 → 1 ≤ R → ∀ j : ℕ, ∃ (v : h.W.M.F) (K : Finset RichIndex), h.IsFinitelyGeneratedFiltration v ∧ IsBoundedGridFiltration v (δ / 2 ^ j) R ∧
      DigitFiltrations.IsFixedOffCoordinates K v ∧ Disjoint K (J' ∪ I') ∧ DigitFiltrations.projGloballyFixed v = DigitFiltrations.projGloballyFixed v₀ ∧
      radialNorm v ^ 2 - radialNorm (DigitFiltrations.projGloballyFixed v₀) ^ 2 = (radialNorm v₀ ^ 2 - radialNorm (DigitFiltrations.projGloballyFixed v₀) ^ 2) / 2 ^ j ∧
      h.numberFieldFiltrationDegree (BucketPayloadArray ⊞₂ v) ≤ h.numberFieldFiltrationDegree (BucketPayloadArray ⊞₂ v₀) +
        j * (c * (2 * R + 1) * Real.log (2 * (2 * R + 1) * 2 ^ j / δ)) := by
  obtain ⟨C₁, hC₁⟩ := two_mul_card_fiber_le_card_add_one h
  refine ⟨max C₁ 0, le_max_right _ _, ?_⟩
  intro BucketPayloadArray v₀ R δ J' K₀ I' hBaseFiniteGeneration hBaseBoundedGrid hBaseDigitSupport hIterateFinitelyGenerated hIterateGridBounds hInitialDigitSupport hInitialSupportDisjoint hδ hδ1 hR j
  have hc₁ : 0 ≤ max C₁ 0 := le_max_right _ _
  induction j with
  | zero => exact ⟨v₀, K₀, hIterateFinitelyGenerated, by simpa using hIterateGridBounds, hInitialDigitSupport, hInitialSupportDisjoint, rfl, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨v, K, hFirstMembership, hInputGridBounds, hIterateDigitSupport, hVectorExclusion, hComponentIdentity, hAuxiliaryVectorBound, hIteratedDegreeBound⟩ := ih
    have hActiveSlotComparison : δ = ((2 ^ j : ℕ) : ℝ) * (δ / 2 ^ j) := by
      push_cast
      field_simp
    obtain ⟨v', K', hF', hM', hL', hD', hReindexedWeightCondition, hn', hParameterLowerBound⟩ :=
      hC₁ BucketPayloadArray v (R + 1) R δ (δ / 2 ^ j) (2 ^ j) J' K I' hBaseFiniteGeneration hBaseBoundedGrid hBaseDigitSupport hFirstMembership hInputGridBounds hIterateDigitSupport hVectorExclusion
        Nat.one_le_two_pow hActiveSlotComparison (by positivity) hδ1 (by linarith) hR
    refine ⟨v', K', hF', by rw [pow_succ, ← div_div]; exact hM', hL', hD', hReindexedWeightCondition.trans hComponentIdentity, ?_, ?_⟩
    · have e : radialNorm v ^ 2 = radialNorm (DigitFiltrations.projGloballyFixed v₀) ^ 2 +
          (radialNorm v₀ ^ 2 - radialNorm (DigitFiltrations.projGloballyFixed v₀) ^ 2) / 2 ^ j := by linarith
      rw [hn', hComponentIdentity, e, pow_succ]
      ring
    · have hScaleCalculation : 2 * (R + 1 + R) / (δ / 2 ^ j) = 2 * (2 * R + 1) * 2 ^ j / δ := by
        rw [div_div_eq_mul_div]
        ring
      rw [hScaleCalculation] at hParameterLowerBound
      have hpos : 0 < 2 * (2 * R + 1) * 2 ^ j / δ := by positivity
      have hZeroTermFiniteOrScalePos : 0 ≤ Real.log (2 * (2 * R + 1) * 2 ^ j / δ) := by
        apply Real.log_nonneg
        rw [le_div_iff₀ hδ]
        have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      have hLimitPreservesConstraint : Real.log (2 * (2 * R + 1) * 2 ^ j / δ) ≤
          Real.log (2 * (2 * R + 1) * 2 ^ (j + 1) / δ) := by
        apply Real.log_le_log hpos
        gcongr
        · norm_num
        · omega
      have hP : 0 ≤ max C₁ 0 * (2 * R + 1) := mul_nonneg hc₁ (by linarith)
      have hC : C₁ * (R + 1 + R) * Real.log (2 * (2 * R + 1) * 2 ^ j / δ) ≤
          max C₁ 0 * (2 * R + 1) * Real.log (2 * (2 * R + 1) * 2 ^ j / δ) := by
        have e : R + 1 + R = 2 * R + 1 := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) hZeroTermFiniteOrScalePos
      have h1 := mul_le_mul_of_nonneg_left hLimitPreservesConstraint hP
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      push_cast
      linarith

/-- A dyadic exponent dominates the squared radius-to-spacing ratio while keeping its logarithmic cost bounded by a squared logarithm. -/
theorem exists_dyadic_exponent_log_bound {R δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hScaledThirdCondition : δ ≤ 1 / 3) : ∃ k : ℕ,
    (R / δ) ^ 2 ≤ 2 ^ k ∧ 0 ≤ Real.log (2 * (2 * R + 1) * 2 ^ k / δ) ∧
    (k : ℝ) * Real.log (2 * (2 * R + 1) * 2 ^ k / δ) ≤ 20 * Real.log (2 * R / δ) ^ 2 := by
  have hSixLeDoubleRadiusRatio : 6 ≤ 2 * R / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  have hLogMajorantGeOne : 1 ≤ Real.log (2 * R / δ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * R / δ) := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  generalize hℓ : Real.log (2 * R / δ) = ℓ at hLogMajorantGeOne
  have hLowerEstimate := Real.log_two_gt_d9
  have hPowerAtLeastTwo := Real.log_two_lt_d9
  refine ⟨⌈2 * ℓ / Real.log 2⌉₊, ?_⟩
  generalize hk : ⌈2 * ℓ / Real.log 2⌉₊ = k
  have hCastLower : 2 * ℓ ≤ k * Real.log 2 := by
    have := Nat.le_ceil (2 * ℓ / Real.log 2)
    rw [hk, div_le_iff₀ (by linarith)] at this
    exact this
  have hCastUpper : (k : ℝ) ≤ 4 * ℓ := by
    have e := Nat.ceil_lt_add_one (show 0 ≤ 2 * ℓ / Real.log 2 by positivity)
    rw [hk] at e
    have e2 : 2 * ℓ / Real.log 2 ≤ 3 * ℓ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hIndexPos : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hRadiusOverSpacingPos : 0 < R / δ := by positivity
  have hDyadicGrowthLower : (R / δ) ^ 2 ≤ 2 ^ k := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have : Real.log (R / δ) ≤ ℓ := by
      rw [← hℓ]
      exact Real.log_le_log hRadiusOverSpacingPos (by rw [mul_div_assoc]; linarith)
    push_cast
    linarith
  have hpos : 0 < 2 * (2 * R + 1) * 2 ^ k / δ := by positivity
  have hDyadicLogNonneg : 0 ≤ Real.log (2 * (2 * R + 1) * 2 ^ k / δ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hδ]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have hSuccLeScaledExponent : Real.log (2 * (2 * R + 1) * 2 ^ k / δ) ≤ 5 * ℓ := by
    have e : 2 * (2 * R + 1) * 2 ^ k / δ ≤ 3 * 2 ^ k * (2 * R / δ) := by
      rw [div_le_iff₀ hδ]
      have hFirstDerivedBound : 3 * 2 ^ k * (2 * R / δ) * δ = 6 * R * 2 ^ k := by
        rw [mul_assoc, div_mul_cancel₀ _ hδ.ne']
        ring
      rw [hFirstDerivedBound]
      have : (0 : ℝ) < 2 ^ k := by positivity
      nlinarith
    have e2 := Real.log_le_log hpos e
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, hℓ] at e2
    have h3 : Real.log 3 ≤ ℓ := by
      rw [← hℓ]
      exact Real.log_le_log (by norm_num) (by linarith)
    have hIdxEq : (k : ℝ) * Real.log 2 ≤ 3 * ℓ := by nlinarith
    linarith
  refine ⟨hDyadicGrowthLower, hDyadicLogNonneg, ?_⟩
  have := mul_le_mul hCastUpper hSuccLeScaledExponent hDyadicLogNonneg (by linarith)
  linarith

/-- Sufficient decay of the squared norm excess bounds the scaled norm by three halves. -/
theorem scaled_norm_le_of_dyadic_decay {s p δ n₀ n R : ℝ} {k : ℕ} (hs : 0 < s) (hp : 0 ≤ p) (hps : p * s ≤ 1) (hδ : 0 < δ)
    (hApproximantValueBound : δ * s ≤ 1) (hn₀ : 0 ≤ n₀) (hInitialNormLeRadius : n₀ ≤ R) (hn : 0 ≤ n) (hR : R ^ 2 ≤ 2 ^ k * δ ^ 2)
    (he : n ^ 2 - p ^ 2 = (n₀ ^ 2 - p ^ 2) / 2 ^ k) : s * n ≤ 3 / 2 := by
  have hX : (n₀ ^ 2 - p ^ 2) / 2 ^ k ≤ δ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hScaledProjectionSqLeOne : s ^ 2 * p ^ 2 ≤ 1 := by
    calc s ^ 2 * p ^ 2 = (p * s) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ (mul_nonneg hp hs.le) hps
  have hScaledSpacingSqLeOne : s ^ 2 * δ ^ 2 ≤ 1 := by
    calc s ^ 2 * δ ^ 2 = (δ * s) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ (mul_nonneg hδ.le hs.le) hApproximantValueBound
  have e : n ^ 2 ≤ p ^ 2 + δ ^ 2 := by linarith
  have e2 := mul_le_mul_of_nonneg_left e (sq_nonneg s)
  by_contra hc
  push_neg at hc
  have := mul_lt_mul'' hc hc (by norm_num) (by norm_num)
  nlinarith

end DyadicIteration

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

set_option maxHeartbeats 800000 in
/-- A grid near-minimizer gives a uniform lower degree bound after convolution with a disjointly supported filtration of small invariant norm. -/
theorem degree_box_lower_of_near_minimizer : ∃ C : ℝ, ∀ (BucketPayloadArray : h.W.M.F) (R s δ : ℝ) (J' I' : Finset RichIndex), h.IsFinitelyGeneratedFiltration BucketPayloadArray →
    IsBoundedGridFiltration BucketPayloadArray δ (R + 1) → DigitFiltrations.IsFixedOffCoordinates J' BucketPayloadArray → Disjoint J' I' → 1 ≤ R → 3 ≤ s → 0 < δ → δ ≤ 1 / s →
    (∀ u : h.W.M.F, h.IsFinitelyGeneratedFiltration u → IsBoundedGridFiltration u δ (R + 1) → (∃ K : Finset RichIndex, DigitFiltrations.IsFixedOffCoordinates K u ∧ Disjoint K I') →
      h.numberFieldFiltrationDegree BucketPayloadArray - 1 - s * dist u BucketPayloadArray ≤ h.numberFieldFiltrationDegree u) →
    ∀ x : h.W.M.F, h.IsFinitelyGeneratedFiltration x → IsBoundedGridFiltration x δ R → DigitFiltrations.IsFixedOffCoordinates I' x → radialNorm (DigitFiltrations.projGloballyFixed x) ≤ 1 / s →
      h.numberFieldFiltrationDegree BucketPayloadArray - C - C * R * Real.log (2 * R / δ) ^ 2 ≤ h.numberFieldFiltrationDegree (BucketPayloadArray ⊞₂ x) := by
  obtain ⟨c₁, hc₁, hC₁⟩ := DyadicIteration.exists_dyadic_variance_reduction h
  refine ⟨5 + 60 * c₁, ?_⟩
  intro BucketPayloadArray R s δ J' I' hBaseFiniteGeneration hBaseBoundedGrid hBaseDigitSupport hJI hR hs hδ hApproximantValueBound hMinimizerCondition x hxF hInputFiltrationBound hxI hx0
  have hm := DyadicIteration.total_valuation_eq_one h.toExt
  have hs0 : 0 < s := by linarith
  have hSpacingMulScaleLeOne : δ * s ≤ 1 := (le_div_iff₀ hs0).1 hApproximantValueBound
  have hScaledThirdCondition : δ ≤ 1 / 3 := hApproximantValueBound.trans (one_div_le_one_div_of_le (by norm_num) hs)
  have hδ1 : δ ≤ 1 := by linarith
  obtain ⟨σ, shiftedLiftPair, hc, hIdealNeBot⟩ := DigitFiltrations.exists_fresh_disjoint_copy_sequence (I := ∅) (I₁ := I') (Finset.disjoint_empty_left _) J'
  have hex := hc.is_convergent_basis_average 0
  have hBaseFixedBySmul : σ 0 • BucketPayloadArray = BucketPayloadArray := hBaseDigitSupport (σ 0) (I' ∪ shiftedLiftPair 0) (DigitFiltrations.IsDigitBlockSwap.renaming hex).1
    (Finset.disjoint_union_right.mpr ⟨hJI, (hIdealNeBot 0).symm⟩)
  have hBaseFixedByRenaming : h.W.actOnFiltration (σ 0) BucketPayloadArray = BucketPayloadArray := by rw [← FilteredSubspaceSystem.smul_eq_act_on_filtration]; exact hBaseFixedBySmul
  have hIterateFinitelyGenerated : h.IsFinitelyGeneratedFiltration (h.W.actOnFiltration (σ 0) x) := h.finitely_generated_act_on_filtration (σ 0) hxF
  have hIterateGridBounds : IsBoundedGridFiltration (h.W.actOnFiltration (σ 0) x) δ R := DyadicIteration.bounded_grid_of_renaming_action h.toExt (σ 0) hInputFiltrationBound
  have hInitialDigitSupport : DigitFiltrations.IsFixedOffCoordinates (shiftedLiftPair 0) (h.W.actOnFiltration (σ 0) x) := by
    have e := DigitFiltrations.IsFixedOffCoordinates.is_convergent_basis_average (I := ∅) (by simpa using hxI) hex (Finset.disjoint_empty_left _)
    rw [Finset.empty_union, FilteredSubspaceSystem.smul_eq_act_on_filtration] at e
    exact e
  have hInitialSupportDisjoint : Disjoint (shiftedLiftPair 0) (J' ∪ I') :=
    Finset.disjoint_union_right.mpr ⟨hIdealNeBot 0, by simpa using hc.of_filtration_steps 0⟩
  have hReferenceImageEq : h.numberFieldFiltrationDegree (BucketPayloadArray ⊞₂ h.W.actOnFiltration (σ 0) x) = h.numberFieldFiltrationDegree (BucketPayloadArray ⊞₂ x) := by
    conv_lhs => rw [← hBaseFixedByRenaming, ← FilteredSubspaceSystem.filtration_action_box]
    exact h.filtration_degree_renaming_eq (σ 0) (h.pairing_add_inner_le_pairing_box hBaseFiniteGeneration hxF)
  have hp0 : DigitFiltrations.projGloballyFixed (h.W.actOnFiltration (σ 0) x) = DigitFiltrations.projGloballyFixed x := by
    rw [← FilteredSubspaceSystem.smul_eq_act_on_filtration]
    exact (DigitFiltrations.global_proj_invariant_under_smul (σ 0) x).1
  have hTransportedNormLeRadius : radialNorm (h.W.actOnFiltration (σ 0) x) ≤ R := (DigitFiltrations.HasBoundedSlopeRange.radial_norm_le_support_radius ⟨hIterateGridBounds.2.1, hIterateGridBounds.2.2⟩ hm).1
  have hp : radialNorm (DigitFiltrations.projGloballyFixed (h.W.actOnFiltration (σ 0) x)) ≤ 1 / s := by rw [hp0]; exact hx0
  generalize h.W.actOnFiltration (σ 0) x = v₀ at hIterateFinitelyGenerated hIterateGridBounds hInitialDigitSupport hInitialSupportDisjoint hReferenceImageEq hTransportedNormLeRadius hp
  obtain ⟨k, hDyadicGrowthLower, hDyadicLogNonneg, hProductEstimate⟩ := DyadicIteration.exists_dyadic_exponent_log_bound hR hδ hScaledThirdCondition
  obtain ⟨smallNormFiltration, KeyCoordinate, hAuxiliaryFiltrationEstimate, hAuxiliaryGridBounds, hEncodedKeyBoundOrFormula, hAuxiliarySupportDisjoint, -, hIndexBound, hSubsetMembershipCase⟩ :=
    hC₁ BucketPayloadArray v₀ R δ J' (shiftedLiftPair 0) I' hBaseFiniteGeneration hBaseBoundedGrid hBaseDigitSupport hIterateFinitelyGenerated hIterateGridBounds hInitialDigitSupport hInitialSupportDisjoint hδ hδ1 hR k
  have hRescaledBudget : R ^ 2 ≤ 2 ^ k * δ ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)] at hDyadicGrowthLower
    exact hDyadicGrowthLower
  have hScaledAuxiliaryNormLe : s * radialNorm smallNormFiltration ≤ 3 / 2 :=
    DyadicIteration.scaled_norm_le_of_dyadic_decay hs0 (radial_norm_nonneg _) ((le_div_iff₀ hs0).1 hp) hδ hSpacingMulScaleLeOne (radial_norm_nonneg _) hTransportedNormLeRadius
      (radial_norm_nonneg _) hRescaledBudget hIndexBound
  obtain ⟨w, hTransportedFinitelyGenerated, hChosenValueIdentity, hTransportedDigitSupport, hwH, hTransportedMembership⟩ :=
    SupportedGridApproximation.exists_supported_grid_approximation h.toExt (R' := R + 1 + R + 2 * δ) hδ (h.pairing_add_inner_le_pairing_box hBaseFiniteGeneration hAuxiliaryFiltrationEstimate)
      (DigitFiltrations.HasBoundedSlopeRange.box ⟨hBaseBoundedGrid.2.1, hBaseBoundedGrid.2.2⟩ ⟨hAuxiliaryGridBounds.2.1, hAuxiliaryGridBounds.2.2⟩) le_rfl (DyadicIteration.supported_box_union hBaseDigitSupport hEncodedKeyBoundOrFormula)
  have hCardNatPos : (0 : ℝ) ≤ (⌊(R + 1) / δ⌋ : ℤ) := by
    exact_mod_cast Int.floor_nonneg.mpr (by positivity)
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, (A : ℝ) = δ * (⌊(R + 1) / δ⌋ : ℤ) :=
    ⟨⟨δ * (⌊(R + 1) / δ⌋ : ℤ), mul_nonneg hδ.le hCardNatPos⟩, rfl⟩
  have hCutoffOrIndependence : (A : ℝ) ≤ R + 1 := by
    rw [hA]
    have := Int.floor_le ((R + 1) / δ)
    calc δ * (⌊(R + 1) / δ⌋ : ℝ) ≤ δ * ((R + 1) / δ) := mul_le_mul_of_nonneg_left this hδ.le
      _ = R + 1 := by field_simp
  have hTailConstraint : Disjoint (J' ∪ KeyCoordinate) I' :=
    Finset.disjoint_union_left.mpr ⟨hJI, (Finset.disjoint_union_right.mp hAuxiliarySupportDisjoint).2⟩
  have hRankProfileEq := hMinimizerCondition (w.truncateRange A) (h.finitely_generated_clip A hTransportedFinitelyGenerated) (DyadicIteration.bounded_grid_clip_of_grid_cutoff hδ hChosenValueIdentity _ A hA hCutoffOrIndependence)
    ⟨J' ∪ KeyCoordinate, DyadicIteration.clip_preserves_digit_support hTransportedDigitSupport A, hTailConstraint⟩
  have huH : h.numberFieldFiltrationDegree (w.truncateRange A) ≤ h.numberFieldFiltrationDegree (BucketPayloadArray ⊞₂ smallNormFiltration) := (h.filtration_degree_clip_le hTransportedFinitelyGenerated A).trans hwH
  have hud : dist (w.truncateRange A) BucketPayloadArray ≤ 2 * δ + radialNorm smallNormFiltration := by
    have e1 : dist (w.truncateRange A) (BucketPayloadArray.truncateRange A) ≤ dist w BucketPayloadArray := by
      have := (ValuedFiltration.lipschitzWith_truncate_range A).dist_le_mul w BucketPayloadArray
      simpa using this
    rw [DyadicIteration.clip_eq_self_at_grid_floor hδ hBaseBoundedGrid A hA] at e1
    have e2 : dist (BucketPayloadArray ⊞₂ smallNormFiltration) BucketPayloadArray = radialNorm smallNormFiltration := by rw [dist_comm]; exact dist_left_box_eq_radial_norm BucketPayloadArray smallNormFiltration
    calc dist (w.truncateRange A) BucketPayloadArray ≤ dist w BucketPayloadArray := e1
      _ ≤ dist w (BucketPayloadArray ⊞₂ smallNormFiltration) + dist (BucketPayloadArray ⊞₂ smallNormFiltration) BucketPayloadArray := dist_triangle _ _ _
      _ ≤ 2 * δ + radialNorm smallNormFiltration := add_le_add hTransportedMembership e2.le
  generalize dist (w.truncateRange A) BucketPayloadArray = d at hud hRankProfileEq
  generalize h.numberFieldFiltrationDegree (w.truncateRange A) = roundedHouseSucc at hRankProfileEq huH
  generalize radialNorm smallNormFiltration = auxiliaryRadialNorm at hud hScaledAuxiliaryNormLe
  generalize Real.log (2 * (2 * R + 1) * 2 ^ k / δ) = ShareFourCycleChannel at hDyadicLogNonneg hProductEstimate hSubsetMembershipCase
  generalize Real.log (2 * R / δ) = ℓ at hProductEstimate ⊢
  have hRepresentativeReconstruction : s * d ≤ 7 / 2 := by
    have := mul_le_mul_of_nonneg_left hud hs0.le
    have e : s * (2 * δ + auxiliaryRadialNorm) = 2 * (δ * s) + s * auxiliaryRadialNorm := by ring
    linarith
  have hP : c₁ * (2 * R + 1) ≤ c₁ * (3 * R) := mul_le_mul_of_nonneg_left (by linarith) hc₁
  have e2 := mul_le_mul_of_nonneg_left hProductEstimate (mul_nonneg hc₁ (by linarith : (0 : ℝ) ≤ 2 * R + 1))
  have hFirstDerivedBound := mul_le_mul_of_nonneg_right hP (by positivity : (0 : ℝ) ≤ 20 * ℓ ^ 2)
  have hSecondDerivedBound : (k : ℝ) * (c₁ * (2 * R + 1) * ShareFourCycleChannel) = c₁ * (2 * R + 1) * ((k : ℝ) * ShareFourCycleChannel) := by ring
  have hBudgetTermNonneg : 0 ≤ R * ℓ ^ 2 := by positivity
  linarith

end ShuktaAnalysis.Field.DegreeLowerBounds
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field
open Shukta MetricCone CompleteCAT0Space

namespace NumberFieldLocalShuktaData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

/-- A sufficiently large field constant satisfies the uniform lower bound for degrees of convolutions. -/
theorem exists_threshold_degree_lower : ∃ c : ℝ, ∀ fieldConstant ≥ c, h.HasStableBoxDegreeApproximation fieldConstant := by
  obtain ⟨C, hC⟩ := DegreeLowerBounds.degree_box_lower_of_near_minimizer h
  refine ⟨C, fun fieldConstant data_const_le_T => ?_⟩
  intro S₀ R B κ δ J I' hAuxiliaryCardBound hReindexedFiltrationControl shift_scale_tendsto_atTop hB hSupportDisjointness hR hB0 hκ hPackingWidthBound hδ hAuxiliaryParameterBound
  have hs : 0 < (B + 3) / κ := div_pos (by linarith) hκ
  have hDerivedScaleLower : 3 ≤ (B + 3) / κ := by
    rw [le_div_iff₀ hκ]
    linarith
  have hκs : κ * ((B + 3) / κ) = B + 3 := by field_simp
  have hinv : κ / (B + 3) = 1 / ((B + 3) / κ) := by rw [one_div_div]
  have hStartingGridEnlarged : IsBoundedGridFiltration S₀ δ (R + 1) := by
    obtain ⟨h1, h2, h3⟩ := hReindexedFiltrationControl
    refine ⟨h1, ?_, fun a ha => h3 a (by linarith)⟩
    exact top_le_iff.1 (h2 ▸ S₀.anti (by linarith))
  obtain ⟨BucketPayloadArray, ⟨hBaseFiniteGeneration, hBaseBoundedGrid, K, hK, hKI⟩, hMinimizerDegreeUpper, hMinimizerDistBound, hMinimizerCondition⟩ :=
    DegreeLowerBounds.exists_approx_minimizer_dist_bound
      {u : h.W.M.F | h.IsFinitelyGeneratedFiltration u ∧ IsBoundedGridFiltration u δ (R + 1) ∧ ∃ K : Finset RichIndex, DigitFiltrations.IsFixedOffCoordinates K u ∧ Disjoint K I'}
      h.numberFieldFiltrationDegree (fun u hu => h.number_field_filtration_degree_nonneg hu.1) ⟨hAuxiliaryCardBound, hStartingGridEnlarged, J, shift_scale_tendsto_atTop, hSupportDisjointness.symm⟩ hB hs
  refine ⟨BucketPayloadArray, hBaseFiniteGeneration, hBaseBoundedGrid, ⟨K, hK, hKI⟩, ?_, hMinimizerDegreeUpper, fun x hx hxm hxI hx0 => ?_⟩
  · have hd : dist BucketPayloadArray S₀ * ((B + 3) / κ) ≤ κ * ((B + 3) / κ) := by
      rw [hκs]
      nlinarith [dist_nonneg (x := BucketPayloadArray) (y := S₀)]
    exact le_of_mul_le_mul_right hd hs
  · have := hC BucketPayloadArray R ((B + 3) / κ) δ K I' hBaseFiniteGeneration hBaseBoundedGrid hK hKI hR hDerivedScaleLower hδ (hinv ▸ hAuxiliaryParameterBound)
      (fun u hu1 hu2 hu3 => hMinimizerCondition u ⟨hu1, hu2, hu3⟩) x hx hxm hxI (hinv ▸ hx0)
    have hl : 0 ≤ R * Real.log (2 * R / δ) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hm := mul_le_mul_of_nonneg_right data_const_le_T hl
    nlinarith

end NumberFieldLocalShuktaData

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ShuktaAnalysis.Field
open Shukta MetricCone CompleteCAT0Space DigitFiltrations

namespace NumberFieldLocalShuktaData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

/-- Produces a single constant fieldConstant ≥ c₀ and threshold m0 simultaneously satisfying all quantitative axioms of UniformDegreeEstimates. -/
theorem exists_uniform_field_constants (c₀ : ℝ) : ∃ (fieldConstant : ℝ) (m0 : ℕ), c₀ ≤ fieldConstant ∧ UniformDegreeEstimates h fieldConstant m0 := by
  obtain ⟨c1, h1⟩ := h.exists_discretized_realization_bound
  obtain ⟨c2, h2⟩ := h.degreeComparison
  obtain ⟨hTransportedIdentity, h3⟩ := h.exists_integral_evaluation_degree_bound
  obtain ⟨fourCycleCellLabels, h4⟩ := h.exists_uniform_level_subspace_bound
  obtain ⟨shiftedCellLabel, h5⟩ := h.exists_uniform_shear_degree_bound
  obtain ⟨mainSlopeLift, hTerminalRelation⟩ := h.exists_node_evaluation_degree_bound
  obtain ⟨centeredApproxThreshold, h7⟩ := h.exists_threshold_centered_approx
  obtain ⟨degreeLowerThreshold, hPositiveMargin⟩ := h.exists_threshold_degree_lower
  obtain ⟨arithmeticEstimateThreshold, hArithmeticRewrite⟩ := h.exists_uniform_node_reduction_bounds
  obtain ⟨lowerLeftOrCoverConstant, hAuxiliaryNumericBound⟩ := h.exists_uniform_ideal_coset_cover
  obtain ⟨lowerRightOrHouseConstant, hSecondComponentCondition⟩ := h.exists_uniform_basis_house_comparison
  obtain ⟨m0, largeIndexEstimateConstant, hm0, h12⟩ := h.exists_uniform_balanced_ideal_elements
  have hD : (0 : ℝ) ≤ Fintype.card h.D := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m0 := Nat.cast_nonneg _
  have a0 := abs_nonneg c₀
  have ha := And.intro (And.intro (abs_nonneg c1) (abs_nonneg c2)) (And.intro (abs_nonneg hTransportedIdentity) (abs_nonneg fourCycleCellLabels))
  have hb := And.intro (And.intro (abs_nonneg shiftedCellLabel) (abs_nonneg mainSlopeLift)) (And.intro (abs_nonneg centeredApproxThreshold) (abs_nonneg degreeLowerThreshold))
  have hc := And.intro (And.intro (abs_nonneg arithmeticEstimateThreshold) (abs_nonneg lowerLeftOrCoverConstant)) (And.intro (abs_nonneg lowerRightOrHouseConstant) (abs_nonneg largeIndexEstimateConstant))
  obtain ⟨⟨a1, a2⟩, a3, hPairingSelfFormula⟩ := ha
  obtain ⟨⟨hBoxComparisonBound, hPairingOrOrderBound⟩, a7, hFinalAbsoluteBound⟩ := hb
  obtain ⟨⟨hFirstCombinedEstimate, hSecondCombinedEstimate⟩, hThirdCombinedEstimate, hFinalUniformCondition⟩ := hc
  set fieldConstant : ℝ := 100 + Fintype.card h.D + m0 + |c₀| + (|c1| + |c2| + |hTransportedIdentity| + |fourCycleCellLabels| + |shiftedCellLabel| + |mainSlopeLift| + |centeredApproxThreshold| + |degreeLowerThreshold| + |arithmeticEstimateThreshold| +
    |lowerLeftOrCoverConstant| + |lowerRightOrHouseConstant| + |largeIndexEstimateConstant|) with data_const_le_T
  refine ⟨fieldConstant, m0, by linarith [le_abs_self c₀], ?_⟩
  exact
    { hundred := by linarith
      generated_integral_le_generic_pairing := by linarith
      clearing_integer_pos := hm0
      clearing_integer_le_constant := by linarith
      discretized_realization_degree_bound := h1 fieldConstant (by linarith [le_abs_self c1])
      box := h2 fieldConstant (by linarith [le_abs_self c2])
      integral_evaluation_degree_bound := h3 fieldConstant (by linarith [le_abs_self hTransportedIdentity])
      levelSubspace := h4 fieldConstant (by linarith [le_abs_self fourCycleCellLabels])
      shear_evaluation_degree_bound := h5  fieldConstant (by linarith [le_abs_self shiftedCellLabel])
      node := hTerminalRelation fieldConstant (by linarith [le_abs_self mainSlopeLift])
      small_invariant_part_approximation := h7 fieldConstant (by linarith [le_abs_self centeredApproxThreshold])
      stable_box_degree_approximation := hPositiveMargin fieldConstant (by linarith [le_abs_self degreeLowerThreshold])
      goodReduction := hArithmeticRewrite fieldConstant (by linarith [le_abs_self arithmeticEstimateThreshold])
      cover := hAuxiliaryNumericBound fieldConstant (by linarith [le_abs_self lowerLeftOrCoverConstant])
      house := hSecondComponentCondition fieldConstant (by linarith [le_abs_self lowerRightOrHouseConstant])
      short := h12 fieldConstant (by linarith [le_abs_self largeIndexEstimateConstant]) }

end NumberFieldLocalShuktaData

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators
namespace ShuktaAnalysis.Field
open Shukta DigitFiltrations

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

/-- Reduces each integral basis coordinate modulo the given modulus. -/
def reduceBasisCoords (b : Module.Basis D ℤ O) (q : ℕ) (t : O) : modularBasisCoordinates D q := fun j => ((b.repr t j : ℤ) : ZMod q)

/-- Adds the reduced integral basis coordinates of a translation to a modular coordinate vector. -/
def translateModularCoords (b : Module.Basis D ℤ O) {q : ℕ} (x : modularBasisCoordinates D q) (t : O) : modularBasisCoordinates D q := x + reduceBasisCoords b q t

/-- Takes the maximum absolute value of the integral basis coordinates. -/
def basisCoeffMaxAbs (b : Module.Basis D ℤ O) (t : O) : ℕ := Finset.univ.sup fun j => (b.repr t j).natAbs

def optionalClassCode {q : ℕ} (Ω : ℕ) (x : modularBasisCoordinates D q) : D → ℕ := fun j => (x j).val / Ω

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

structure ShuktaAnalyticData (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] extends NumberFieldLocalShuktaData L where
  fieldConstant : ℝ
  m0 : ℕ
  uniform_field_degree_estimates : UniformDegreeEstimates toNumberFieldLocalShuktaData fieldConstant m0
  explicit_digit_interval_criteria : HasExplicitDigitIntervalCriteria
  core : ∀ P : Nat.Primes, Core (A.res P)
  digits : ∀ P : Nat.Primes, SingleDigitFiltrationSystem (p := (P : ℕ)) (core P).W'
  sys : ∀ P : Nat.Primes, 7 ≤ (P : ℕ) → Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput (digits P)
  CoordinateSubspace : Set Nat.Primes
  coordinate_prime_discriminant_coprime : ∀ P ∈ CoordinateSubspace, IsDiscriminantCoprimePrime L P
  ι : ∀ P : Nat.Primes, P ∈ CoordinateSubspace → 𝓞 L →+* primeFieldAlgClosure P
  primePowerResidueHom : ∀ P : Nat.Primes, P ∈ CoordinateSubspace → ∀ n : ℕ, 𝓞 L →+* ZMod ((P : ℕ) ^ n)
  residue_tower_compatible : ∀ (P : Nat.Primes) (hP : P ∈ CoordinateSubspace) (n : ℕ) (a : 𝓞 L),
    (((primePowerResidueHom P hP (n + 1) a).val : ℕ) : ZMod ((P : ℕ) ^ n)) = primePowerResidueHom P hP n a
  residue_embedding_eq_level_one : ∀ (P : Nat.Primes) (hP : P ∈ CoordinateSubspace) (a : 𝓞 L), ι P hP a = (((primePowerResidueHom P hP 1 a).val : ℕ) : primeFieldAlgClosure P)


namespace ShuktaAnalyticData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

/-- Forgets the number field data and retains the underlying rational Shukta analytic data. -/
def toRationalShuktaData : ShuktaAnalysis.ShuktaAnalyticData := ⟨w.A, w.deg, w.degree_bounds_at_two_thousand, w.exact, w.explicit_digit_interval_criteria, w.core, w.digits, w.sys⟩

open Classical in
def readIndexedCoordinate (P : Nat.Primes) (n : ℕ) : 𝓞 L →+ ZMod ((P : ℕ) ^ n) :=
  if hP : P ∈ w.CoordinateSubspace then (w.primePowerResidueHom P hP n).toAddMonoidHom else 0

open Classical in
def reducedSubspaceHom (P : Nat.Primes) (y : w.W.M.F) : (w.A.res P).M.F :=
  if hP : P ∈ w.CoordinateSubspace then w.reduceFiltration ⟨⟨P, w.ι P hP⟩, w.coordinate_prime_discriminant_coprime P hP⟩ y else 0

def selectedPair (P : Nat.Primes) (hP : P ∈ w.CoordinateSubspace) : LiftedFiltration L := ⟨⟨P, w.ι P hP⟩, w.coordinate_prime_discriminant_coprime P hP⟩

/-- Lifts a modular coordinate variable pointwise through the chosen Galois-transformed integral basis. -/
abbrev liftBasisVariable (β : L ≃ₐ[ℚ] L) {q : ℕ} (X : DigitSampleSpace → modularBasisCoordinates w.D q) : DigitSampleSpace → 𝓞 L := fun o => liftModularBasisVector (w.binaryFormBasisPolynomial β) (X o)

/-- Translates a modular coordinate variable pointwise using the chosen Galois-transformed basis. -/
abbrev translateBasisVariable (β : L ≃ₐ[ℚ] L) {q : ℕ} (X : DigitSampleSpace → modularBasisCoordinates w.D q) (t : DigitSampleSpace → 𝓞 L) : DigitSampleSpace → modularBasisCoordinates w.D q :=
  fun o => translateModularCoords (w.binaryFormBasisPolynomial β) (X o) (t o)



def HasFiniteSupportBound (ω : PrimeWeightDistribution) : Prop := ↑ω.S ⊆ w.CoordinateSubspace

/-- A uniform residue variable approximates reduction of the integral variable with mismatch probability at most the prescribed tolerance. -/
def IsApproximateUniformReduction (P : Nat.Primes) (n : ℕ) [NeZero ((P : ℕ) ^ n)] (τ : ℝ) (E : DigitSampleSpace → ZMod ((P : ℕ) ^ n))
    (V : DigitSampleSpace → 𝓞 L) : Prop :=
  IsLocallyUniform E ∧ uniformEventProb (fun o => E o ≠ w.readIndexedCoordinate P n (V o)) ≤ τ

def HasApproximateDigitReductions (ω : PrimeWeightDistribution) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (β : L ≃ₐ[ℚ] L) {q : ℕ}
    (X : DigitSampleSpace → modularBasisCoordinates w.D q) (x : w.W.M.F) (e τ ε : ℝ) : Prop :=
  ω.HasSmallExceptionalPrimeWeight ε fun P => ∀ E : DigitSampleSpace → ZMod ((P : ℕ) ^ n), w.IsApproximateUniformReduction P n τ E (fun o => liftModularBasisVector (w.binaryFormBasisPolynomial β) (X o)) →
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

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
open scoped NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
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

/-- Constructs Shukta witnesses of arbitrarily large parameter over any Galois number field L/ℚ from the global arithmetic Shukta hypotheses. -/
theorem exists_unbounded_shukta_witnesses (h : ArithmeticShuktaHypotheses) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : HasUnboundedShuktaWitnesses L := by
  classical
  intro c₀
  obtain ⟨A, hA, hF⟩ := h.arith
  obtain ⟨d⟩ := h.degree A
  obtain ⟨H, -, -⟩ := exists_field_shukta_package L A d (h.degree_bounds_at_two_thousand A d) hA hF h.baseChange
  obtain ⟨fieldConstant, m0, hle, hUniformFieldEstimates⟩ := H.exists_uniform_field_constants c₀
  have hK : ∀ P : Nat.Primes, ∃ α : primeFieldAlgClosure P, α ≠ 0 ∧ α ≠ 1 := fun P => by
    obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (primeFieldAlgClosure P))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
    exact ⟨α, hα⟩
  let core : ∀ P : Nat.Primes, Core (H.A.res P) := fun P => (nonempty_core_of_nontrivial_field (hK P) (H.A.res P)).some
  let digits : ∀ P : Nat.Primes, SingleDigitFiltrationSystem (p := (P : ℕ)) (core P).W' := fun P =>
    (exists_uniform_digit_model (W := (core P).W')).some
  have hE : ∀ P : Nat.Primes, P ∉ (∅ : Set Nat.Primes) := fun P hP => hP
  refine ⟨
    { toNumberFieldLocalShuktaData := H
      fieldConstant := fieldConstant
      m0 := m0
      uniform_field_degree_estimates := hUniformFieldEstimates
      explicit_digit_interval_criteria := h.explicit_digit_interval_criteria
      core := core
      digits := digits
      sys := fun P hP => (Shukta.DigitFiltrationSynthesis.exists_filtration_realization (digits P) hP).some
      CoordinateSubspace := ∅
      coordinate_prime_discriminant_coprime := fun P hP => absurd hP (hE P)
      ι := fun P hP => absurd hP (hE P)
      primePowerResidueHom := fun P hP => absurd hP (hE P)
      residue_tower_compatible := fun P hP => absurd hP (hE P)
      residue_embedding_eq_level_one := fun P hP => absurd hP (hE P) }, hle⟩

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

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
  obtain ⟨ω', n', T', e', τ', G', lo', Y', h1, h2, h3, h4, h5, hTerminalRelation, h7, hPositiveMargin, hArithmeticRewrite, hAuxiliaryNumericBound⟩ := sc'
  dsimp only at hω hn hlo hY hT he hG hτ hConvolutionClosed ⊢
  subst hω hn hlo hY
  refine ⟨⟨⟨J.Y, J.eqv, J.replication_bound, J.fix, fun X hX => ?_, fun X hX => ?_⟩, J.prime_support_in_coordinates, J.prefixAggregate, J.le_one, J.supp,
    hConvolutionClosed, J.log_modulus_le_budget.trans hT⟩, rfl⟩
  · obtain ⟨y, hy, hd⟩ := J.approx X hX
    exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hG, hy.ht.trans hG⟩, hd.trans he⟩
  · have h := J.names X hX
    unfold HasApproximateDigitReductions PrimeWeightDistribution.HasSmallExceptionalPrimeWeight at h ⊢
    classical
    refine le_trans ?_ (h.trans he)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro P hP
      simp only [Finset.mem_filter] at hP ⊢
      exact ⟨hP.1, fun hQ => hP.2 fun E hE => (hQ E ⟨hE.1, hE.2.trans hτ⟩).trans he⟩
    · intro P _ _
      exact sc.ω.nonneg P

variable {sc : DigitApproximationScales} {β : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)]

def boxDigitPatternLifts {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.HasApproximateProjectivePair sc β (q α) (a α)) (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) :
    w.W.M.F :=
  finsetBoxFold Finset.univ fun α => (J α).Y (X α)

def HasRationalDigitBoxApproximation {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.HasApproximateProjectivePair sc β (q α) (a α)) (R D ε : ℝ) : Prop :=
  ∀ X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α), IsLocallyUniform (fun o α => X α o) →
    w.HasNearbyRationalFiltration (w.boxDigitPatternLifts J X) R D (ε * Real.sqrt (Fintype.card σ))

open Classical in
/-- Bounds the coordinatewise mismatch of a jointly uniform residue family with reductions of all Galois conjugates. -/
def IsApproximateGaloisResidueFamily {ν : Type} [Fintype ν] (P : Nat.Primes) (n : ℕ) (ε : ℝ)
    (E : ν × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) (V : ν → DigitSampleSpace → 𝓞 L) : Prop :=
  IsLocallyUniform (fun o i => E i o) ∧ ∀ α τ', uniformEventProb (fun o => E (α, τ') o ≠ w.readIndexedCoordinate P n (τ' • V α o)) ≤ ε

open Classical in
def HasCenteredDigitBoxLift {ν : Type} [Fintype ν] (sc : DigitApproximationScales) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (V : ν → DigitSampleSpace → 𝓞 L) (x : w.W.M.F) : Prop :=
  x.slopeMoment = 0 ∧ w.HasNearbyRationalFiltration x sc.G sc.G sc.e ∧ sc.ω.HasSmallExceptionalPrimeWeight (1 / 10) fun P =>
    ∀ E : ν × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.IsApproximateGaloisResidueFamily P sc.n sc.τ E V →
      dist (w.reducedSubspaceHom P x) (finsetBoxFold Finset.univ fun i => w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (a i) (E i)) ≤ sc.e

end ShuktaAnalyticData

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

namespace ShuktaAnalyticData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

/-- Requires short prime support and an ideal-norm witness with controlled embeddings and local perturbations of exact valuation one. -/
def HasTripleDivisorWindow (ω : PrimeWeightDistribution) (Y : ℕ) (ζ : ℝ) : Prop :=
  ω.HasShortIntervalPrimeSupport Y ζ ∧ w.HasFiniteSupportBound ω ∧ ∃ (m₀ : ℕ) (H : 𝓞 L) (𝔞 : Ideal (𝓞 L)), 0 < m₀ ∧ (m₀ : ℝ) ≤ w.fieldConstant ∧
    Ideal.absNorm 𝔞 = Y ∧ (∀ x ∈ 𝔞, H ∣ (m₀ : 𝓞 L) * x) ∧
    (∀ φ : L →+* ℂ, (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ w.fieldConstant * ‖φ (H : L)‖ ∧
      ‖φ (H : L)‖ ≤ w.fieldConstant * (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)) ∧
    ∀ P ∈ ω.S, w.readIndexedCoordinate P 1 H ≠ 0 ∧ ∃ u : 𝓞 L,
      NumberField.house (u : L) ≤ ζ * (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ∧
      w.readIndexedCoordinate P 1 (H + (m₀ : 𝓞 L) * u) = 0 ∧ w.readIndexedCoordinate P 2 (H + (m₀ : 𝓞 L) * u) ≠ 0

theorem HasTripleDivisorWindow.mono {ω : PrimeWeightDistribution} {Y : ℕ} {ζ ζ' : ℝ} (hζ : ζ ≤ ζ') (h : w.HasTripleDivisorWindow ω Y ζ) :
    w.HasTripleDivisorWindow ω Y ζ' := by
  obtain ⟨hT, hIn, m₀, H, 𝔞, h0, hm, hN, hdvd, hEmbeddingScaleFormula, hP⟩ := h
  refine ⟨fun P hSelectedWitnessCondition => ⟨(hT P hSelectedWitnessCondition).1, (hT P hSelectedWitnessCondition).2.trans ?_⟩, hIn, m₀, H, 𝔞, h0, hm, hN, hdvd, hEmbeddingScaleFormula,
    fun P hSelectedWitnessCondition => ?_⟩
  · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · obtain ⟨hSideCondition, u, hu, h1, h2⟩ := hP P hSelectedWitnessCondition
    exact ⟨hSideCondition, u, hu.trans (mul_le_mul_of_nonneg_right hζ (Real.rpow_nonneg (Nat.cast_nonneg _) _)), h1, h2⟩

theorem HasTripleDivisorWindow.exists_short_interval_prime_support {ω : PrimeWeightDistribution} {Y : ℕ} {ζ : ℝ} (h : w.HasTripleDivisorWindow ω Y ζ) : ω.HasShortIntervalPrimeSupport Y ζ := h.1

theorem HasTripleDivisorWindow.prime_support_in_coordinates {ω : PrimeWeightDistribution} {Y : ℕ} {ζ : ℝ} (h : w.HasTripleDivisorWindow ω Y ζ) : w.HasFiniteSupportBound ω := h.2.1

/-- Extends the scaled prime window with a triple divisor witness and a bound on the field constant. -/
def HasScaledFieldWindow (c : ℕ) (sc : DigitApproximationScales) (g : IsScaledIntegral) (T' : ℝ) : Prop :=
  HasScaledPrimeWindow c sc g T' ∧ w.HasTripleDivisorWindow sc.ω ⌊sc.lo⌋₊ (T' ^ c)⁻¹ ∧ w.fieldConstant ^ 10 ≤ T'

/-- Combines accurate scaled prime window conditions with the number field divisor conditions. -/
def HasAccurateFieldWindow (c : ℕ) (sc : DigitApproximationScales) (g : IsScaledIntegral) : Prop := HasAccurateScaledWindow c sc g ∧ w.HasScaledFieldWindow c sc g sc.T

theorem HasScaledFieldWindow.prime_window_of_exponent_le {c c' : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {T' : ℝ} (hW : w.HasScaledFieldWindow c sc g T') (hT : 1 ≤ T')
    (hc : c' ≤ c) : w.HasScaledFieldWindow c' sc g T' := by
  obtain ⟨⟨h1, h2, h3, h4, h5, hTerminalRelation, h7, hPositiveMargin⟩, hTripleDivisorWindow, data_const_le_T⟩ := hW
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans h3
  have hBetaMulScaleGeOne : 1 ≤ g.β * T' := one_le_mul_of_one_le_of_one_le hβ hT
  have p1 : T' ^ c' ≤ T' ^ c := pow_le_pow_right₀ hT hc
  have p2 : (g.β * T') ^ c' ≤ (g.β * T') ^ c := pow_le_pow_right₀ hBetaMulScaleGeOne hc
  have hinv : (T' ^ c)⁻¹ ≤ (T' ^ c')⁻¹ := inv_anti₀ (by positivity) p1
  refine ⟨⟨h1, h2, p1.trans h3, p2.trans h4, p2.trans h5, hTerminalRelation, fun P hP => ?_, hPositiveMargin⟩, HasTripleDivisorWindow.mono w hinv hTripleDivisorWindow, data_const_le_T⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  gcongr

end ShuktaAnalyticData

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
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
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators
namespace ShuktaAnalysis.Field
open Shukta

variable {O : Type} [CommRing O] {D : Type} [Fintype D] {T : Type} [Fintype T] {m : ℕ}

/-- Evaluates a modular basis vector under a family of residue homomorphisms. -/
def evalResidueCoordinates (b : Module.Basis D ℤ O) (ρ : T → O →+* ZMod m) (x : D → ZMod m) : T → ZMod m :=
  fun τ => ∑ j, x j * ρ τ (b j)

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field
open Shukta DigitFiltrations

section RenamingActionSection

variable {O : Type} [CommRing O] {D : Type} [Fintype D] {T : Type} [Fintype T] {m : ℕ}

theorem eval_reduced_basis_coords (b : Module.Basis D ℤ O) (ρ : T → O →+* ZMod m) (V : O) (τ : T) :
    evalResidueCoordinates b ρ (reduceBasisCoords b m V) τ = ρ τ V := by
  unfold evalResidueCoordinates reduceBasisCoords
  conv_rhs => rw [← b.sum_repr V]
  simp [map_sum, map_zsmul, zsmul_eq_mul]

/-- Bijective residue-coordinate evaluation preserves joint uniformity of a modular basis family. -/
theorem joint_uniform_residue_coordinates [NeZero m] [DecidableEq D] [DecidableEq T] {σ : Type} [Fintype σ] [DecidableEq σ]
    (b : Module.Basis D ℤ O) (ρ : T → O →+* ZMod m) (hb : Function.Bijective (evalResidueCoordinates b ρ))
    {E : DigitSampleSpace → σ → modularBasisCoordinates D m} (hE : IsLocallyUniform E) :
    IsLocallyUniform fun o (p : σ × T) => evalResidueCoordinates b ρ (E o p.1) p.2 := by
  let e : (σ → modularBasisCoordinates D m) ≃ (σ × T → ZMod m) :=
    (Equiv.piCongrRight fun _ => Equiv.ofBijective _ hb).trans (Equiv.curry σ T (ZMod m)).symm
  exact DigitProbabilityLemmas.locally_uniform_comp_equiv hE e

end RenamingActionSection

section Galois

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Precomposes a residue homomorphism with the action of a Galois automorphism on the ring of integers. -/
def galoisResidueHom {m : ℕ} (ρ : 𝓞 L →+* ZMod m) (τ : L ≃ₐ[ℚ] L) : 𝓞 L →+* ZMod m :=
  ρ.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)

theorem galois_residue_hom_apply {m : ℕ} (ρ : 𝓞 L →+* ZMod m) (τ : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    galoisResidueHom ρ τ x = ρ (τ • x) := by
  rfl

/-- At a discriminant-coprime prime, evaluation in all conjugate residue coordinates is bijective. -/
theorem bijective_galois_residue_coordinates {D : Type} [Fintype D] {P : Nat.Primes} (hP : IsDiscriminantCoprimePrime L P) {n : ℕ}
    (ρ : 𝓞 L →+* ZMod ((P : ℕ) ^ n)) (b : Module.Basis D ℤ (𝓞 L)) :
    Function.Bijective (evalResidueCoordinates b (galoisResidueHom ρ)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (ZMod ((P : ℕ) ^ 0)) := by rw [pow_zero]; infer_instance
    exact ⟨fun x y _ => Subsingleton.elim x y, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  haveI hPf : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card D := by
    rw [← Module.finrank_eq_card_basis b, NumberField.RingOfIntegers.rank, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
  let e : (L ≃ₐ[ℚ] L) ≃ D := Fintype.equivOfCardEq hcard
  let ψ : ZMod ((P : ℕ) ^ n) →+* AlgebraicClosure (ZMod (P : ℕ)) :=
    (algebraMap (ZMod (P : ℕ)) (AlgebraicClosure (ZMod (P : ℕ)))).comp
      (ZMod.castHom (dvd_pow_self _ hn.ne') _)
  let ι : (L ≃ₐ[ℚ] L) → (𝓞 L →+* AlgebraicClosure (ZMod (P : ℕ))) := fun τ => ψ.comp (galoisResidueHom ρ τ)
  have hι : ∀ τ x, ι τ x = ψ (ρ (τ • x)) := fun _ _ => rfl
  have hfix : ∀ τ x, ι τ x ^ (P : ℕ) = ι τ x := by
    intro τ x
    simp only [ι, ψ, RingHom.comp_apply]
    rw [← map_pow, ZMod.pow_card]
  have hinj : Function.Injective ι := by
    intro τ τ' hTauInvolutive
    obtain ⟨residueAutomorphism, -, huniq⟩ := exists_unique_residue_frobenius (L := L) (P : ℕ) hP (ι 1)
    have h1 : (1 : L ≃ₐ[ℚ] L) = residueAutomorphism := huniq 1 fun x => by rw [one_smul, hfix]
    have key : ∀ x : 𝓞 L, ι 1 ((τ * τ'⁻¹) • x) = ι 1 x ^ (P : ℕ) := by
      intro x
      rw [hfix, hι, hι, one_smul, one_smul, mul_smul]
      have := congrArg (fun f : 𝓞 L →+* AlgebraicClosure (ZMod (P : ℕ)) => f (τ'⁻¹ • x)) hTauInvolutive
      simp only [hι] at this
      rw [this, smul_inv_smul]
    have h2 := huniq _ key
    rw [← h1] at h2
    exact mul_inv_eq_one.mp h2
  have hli := (residue_basis_evaluations_independent (L := L) (P : ℕ) hP b).comp ι hinj
  let A : Matrix (L ≃ₐ[ℚ] L) (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ n)) := fun τ k => galoisResidueHom ρ τ (b (e k))
  have hAK : IsUnit (ψ.mapMatrix A) := by
    rw [← Matrix.linearIndependent_rows_iff_isUnit]
    have := hli.map' (LinearEquiv.funCongrLeft (AlgebraicClosure (ZMod (P : ℕ)))
      (AlgebraicClosure (ZMod (P : ℕ))) e).toLinearMap (LinearEquiv.ker _)
    convert this using 1
    funext τ k
    rfl
  have hDeterminantNeZero : (ψ.mapMatrix A).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hAK).ne_zero
  rw [← RingHom.map_det] at hDeterminantNeZero
  have hMatrixDetNeZero : IsUnit A.det := by
    rw [← ZMod.natCast_zmod_val A.det, ZMod.isUnit_natCast_iff_not_dvd_pow P.2 hn]
    intro hdvd
    apply hDeterminantNeZero
    have h0 : ((A.det.val : ℕ) : ZMod (P : ℕ)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [ZMod.natCast_val] at h0
    simp only [ψ, RingHom.comp_apply, ZMod.castHom_apply, h0, map_zero]
  have hMulVecSurjective : Function.Surjective A.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr hMatrixDetNeZero)
  have hsurj : Function.Surjective (evalResidueCoordinates b (galoisResidueHom ρ)) := by
    intro y
    obtain ⟨z, hz⟩ := hMulVecSurjective y
    refine ⟨z ∘ e.symm, ?_⟩
    rw [← hz]
    funext τ
    simp only [evalResidueCoordinates, Matrix.mulVec, dotProduct, A, Function.comp_apply]
    rw [← Equiv.sum_comp e]
    simp [mul_comm]
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, ?_⟩
  simp [Fintype.card_fun, hcard]

/-- At a discriminant-coprime prime, Galois residue evaluations of jointly uniform basis coordinates are jointly uniform. -/
theorem joint_uniform_galois_residues {D : Type} [Fintype D] [DecidableEq D] [DecidableEq (L ≃ₐ[ℚ] L)] {P : Nat.Primes}
    (hP : IsDiscriminantCoprimePrime L P) {n : ℕ} (ρ : 𝓞 L →+* ZMod ((P : ℕ) ^ n)) (b : Module.Basis D ℤ (𝓞 L))
    {σ : Type} [Fintype σ] [DecidableEq σ] {E : DigitSampleSpace → σ → modularBasisCoordinates D ((P : ℕ) ^ n)} (hE : IsLocallyUniform E) :
    IsLocallyUniform fun o (p : σ × (L ≃ₐ[ℚ] L)) => evalResidueCoordinates b (galoisResidueHom ρ) (E o p.1) p.2 := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  exact joint_uniform_residue_coordinates b (galoisResidueHom ρ) (bijective_galois_residue_coordinates hP ρ b) hE

theorem lift_galois_basis_eq_smul (h : Ext L) (τ : L ≃ₐ[ℚ] L) {q : ℕ} (x : modularBasisCoordinates h.D q) :
    liftModularBasisVector (h.binaryFormBasisPolynomial τ) x = τ • liftModularBasisVector h.ω x := by
  unfold liftModularBasisVector Ext.binaryFormBasisPolynomial
  have hs : ∀ y : 𝓞 L, τ • y = (MulSemiringAction.toAlgEquiv ℤ (𝓞 L) τ) y := fun _ => rfl
  rw [hs, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_zsmul, Module.Basis.map_apply]
  rfl

end Galois

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def digitBoxSum {h : NumberFieldLocalShuktaData L} (ν : h.PrimeLocalPointFamily) (y : h.W.M.F) : ℝ :=
  ∑ p ∈ ν.supp, h.normalizedPrimeLogWeight p * (h.toPlaceEmbedding p).b y (ν.n p)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

namespace ShuktaAnalyticData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

def ShiftScaleData (ω : PrimeWeightDistribution) (S G : ℝ) : Prop := ShuktaAnalysis.ShiftScaleData ω S G ∧ w.HasFiniteSupportBound ω ∧ w.fieldConstant ^ 10 ≤ S

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def ShiftData (ω : PrimeWeightDistribution) (S : ℝ) (n : ℕ) (q : σ → ℕ) : Prop :=
  ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ S ∧ ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q α

def IsApproximateUniformResidueFamily (P : Nat.Primes) (n : ℕ) (τ : ℝ) (E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) (V : σ → DigitSampleSpace → 𝓞 L) : Prop :=
  IsLocallyUniform (fun o α => E α o) ∧ ∀ α, uniformEventProb (fun o => E α o ≠ w.readIndexedCoordinate P n (V α o)) ≤ τ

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
  ∀ X : (α : σ) → DigitSampleSpace → modularBasisCoordinates w.D (q α), IsLocallyUniform (fun o α => X α o) →
    w.HasCubicRadiusDigitLift ω S n a (fun α o => liftModularBasisVector (w.binaryFormBasisPolynomial β) (X α o)) B e

end Family

end ShuktaAnalyticData

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

namespace ShuktaAnalyticData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

open Classical in
/-- Evaluates the residue embedding at a coordinate prime and returns zero outside the coordinate set. -/
def coordinateResidueOrZero (P : Nat.Primes) : 𝓞 L → primeFieldAlgClosure P :=
  if hP : P ∈ w.CoordinateSubspace then w.ι P hP else fun _ => 0

end ShuktaAnalyticData

structure ProjectiveNodeData {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L) (Hn : ℕ)
    (t₀ lam σ : ℝ) where
  k : ℕ
  integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)
  det_eq : ∀ v, (integralNodeMatrices v).det = 1
  pairwise_distinct_directions : Pairwise fun v v' : Fin k => integralNodeMatrices v 0 0 * integralNodeMatrices v' 0 1 ≠ integralNodeMatrices v 0 1 * integralNodeMatrices v' 0 0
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
def chartTransformedFamily (P : Nat.Primes) (v : Fin D.k) : OnePoint (primeFieldAlgClosure P) :=
  if w.coordinateResidueOrZero P (D.integralNodeMatrices v 0 0) = 0 then OnePoint.infty
  else ((-(w.coordinateResidueOrZero P (D.integralNodeMatrices v 0 1)) / w.coordinateResidueOrZero P (D.integralNodeMatrices v 0 0) : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P))

def IsDiscriminantCoprimePrime (P : Nat.Primes) : Prop :=
  Function.Injective (D.chartTransformedFamily P) ∧ ∀ v, D.chartTransformedFamily P v ≠ ((0 : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P))

open Classical in
def projectiveNodeAverage (P : Nat.Primes) (W : FilteredSubspaceSystem (primeFieldAlgClosure P)) (u : W.M.F) : W.M.F :=
  lam.toNNReal⁻¹ • projectiveConv (P : ℕ) (Finset.univ.image (D.chartTransformedFamily P))
    (fun x => if h : ∃ v, D.chartTransformedFamily P v = x then
      t₀.toNNReal • ((u ⊞₂ W.F (D.discretized_realization_degree_bound h.choose)) ⊞₂ W.F (D.secondNodeCorrection h.choose)) else 0)
    ((0 : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P))

end ProjectiveNodeData

namespace ShuktaAnalyticData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

open Classical in
def PositiveSpreadFiltration (ω : PrimeWeightDistribution) (S : ℝ) (n : ℕ) (V : Fin 2 → DigitSampleSpace → 𝓞 L) (γ : ℝ → ℝ) (e : ℝ) (i₀ : ℕ)
    (o : ℝ) (Hn : ℕ) (t₀ lam σ : ℝ) : Prop :=
  ∀ om : ℕ → ℝ → ℝ≥0, IsBoundedDecreasingDigitProfile i₀ om → (∀ i μ, (om i μ : ℝ) ≤ S) →
    (∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (γ μ) 0) →
    (∀ i μ μ', 0 < μ → 0 < μ' → |(om i μ : ℝ) - om i μ'| ≤ S * |Real.log μ - Real.log μ'|) →
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (D : Θ → ProjectiveNodeData w Hn t₀ lam σ), ∀ P ∈ ω.S,
      ((Finset.univ.filter fun θ => ¬ (D θ).IsDiscriminantCoprimePrime P).card : ℝ) / Fintype.card Θ ≤ o ∧
      ∃ E : Fin 2 → DigitSampleSpace → ZMod ((P : ℕ) ^ n), w.IsApproximateUniformResidueFamily P n (matrixDefectLogSum S) E V ∧
        (∑ θ, if (D θ).IsDiscriminantCoprimePrime P then
            dist ((D θ).projectiveNodeAverage P (w.A.res P) (w.toRationalShuktaData.assembleDigitBox P n ![om, om] E))
              (w.toRationalShuktaData.assembleDigitBox P n ![ShuktaAnalysis.backwardAverageProfile γ e om, ShuktaAnalysis.forwardAverageProfile e om] E)
          else 0) / Fintype.card Θ ≤ o

def HasDigitLiftAveragingEstimate (ω : PrimeWeightDistribution) (S G : ℝ) (n : ℕ) (V : Fin 2 → DigitSampleSpace → 𝓞 L) : Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), IsBoundedDecreasingDigitProfile n a → IsBoundedDecreasingDigitProfile n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.HasCubicRadiusDigitLift ω S n (fun _ => ![a, c]) V B e →
      w.HasCubicRadiusDigitLift ω S n (fun _ => ![fun i μ => (a i μ + c i μ) / 2, fun i μ => (a i μ + c i μ) / 2]) V
        (B + S ^ 30) (e + 2 / S)

def HasDigitLiftProjectionEstimate (ω : PrimeWeightDistribution) (S G : ℝ) (n : ℕ) (V : Fin 2 → DigitSampleSpace → 𝓞 L) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] :
    Prop :=
  ∀ (a c : ℕ → ℝ → ℝ≥0) (B e : ℝ), IsBoundedDecreasingDigitProfile n a → IsBoundedDecreasingDigitProfile n c → (∀ i μ, (a i μ : ℝ) ≤ S) → c ≤ a →
    B ≤ G → e ≤ 1 → w.HasCubicRadiusDigitLift ω S n (fun _ => ![a, c]) V B e →
      w.HasValuationTableEntry ω S n (fun _ _ => a) β (fun _ : Unit => q) (B + S ^ 30) (e + 1 / S)

def IsRegularDigitShiftPair (ω : PrimeWeightDistribution) (S : ℝ) (n : ℕ) (V : Fin 2 → DigitSampleSpace → 𝓞 L) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] :
    Prop :=
  (∀ i, Loc (V i)) ∧ (∃ U : DigitSampleSpace → modularBasisCoordinates w.D q, IsLocallyUniform U ∧ V 0 = w.liftBasisVariable β U) ∧
    (∃ g : DigitRenamingGroup, renameDigits g (V 0) = (fun o => V 0 o + V 1 o) ∧ renameDigits g (V 1) = fun o => -V 1 o) ∧
    ∀ P ∈ ω.S, ∃ E : Fin 2 → DigitSampleSpace → ZMod ((P : ℕ) ^ n), w.IsApproximateUniformResidueFamily P n (matrixDefectLogSum S) E V ∧
      Indep (E 1) (commonRefinement (V 0) (E 0))

end ShuktaAnalyticData

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

/-- Asserts existence of a regular shift pair supporting quantitative projective profile averaging on a short prime window. -/
def HasShortWindowProjectiveApprox (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (β : L ≃ₐ[ℚ] L) (ω : PrimeWeightDistribution) (S G : ℝ), w.ShiftScaleData ω S G →
    ∀ (Y n N' : ℕ) [NeZero (Y * N')], w.HasTripleDivisorWindow ω Y (S ^ c)⁻¹ →
      (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * N' : ℕ) : ℝ) →
      (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) ≤ S / 2 → S ^ c ≤ (Y : ℝ) →
      ∃ V : Fin 2 → DigitSampleSpace → 𝓞 L, w.IsRegularDigitShiftPair ω S n V β (Y * N') ∧
        ∀ (t : ℝ) (k B i₀ : ℕ), S ^ c ≤ t → S ^ c ≤ (k : ℝ) → ((k : ℝ) * t) ^ c ≤ (Y : ℝ) → 2 ≤ B →
          (B : ℝ) ≤ S → i₀ + B + 3 ≤ n →
          w.PositiveSpreadFiltration ω S n V (adjacentProfileIncrement t ((k : ℝ) * t)) (1 / (2 * (B : ℝ))) i₀ (S⁻¹ ^ 8) (Y ^ 2) t
            ((k : ℝ) * t)
            (Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2))

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field.SubspaceReduction
open Shukta MetricCone
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : RankedSubspaceSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeLocalScalarExtension 𝔽 O M P 𝔓} {ι : O →+* primeFieldAlgClosure P} {R : RankedSubspaceSystem.{0} (primeFieldAlgClosure P)}
  (Z : SubspaceReduction B ι R)

theorem reduce_preserves_finite_level {z : M.F} {R' : ℕ} (h : PolynomialFiltrations.IsBoundedIntegralFiltration z R') : PolynomialFiltrations.IsBoundedIntegralFiltration (Z.reduceFiltration z) R' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [reduceFiltration_step_eq, reduceFiltration_step_eq, h1 a]
  · rw [reduceFiltration_step_eq, h2]
    exact reduction_top_eq_top2 Z
  · rw [reduceFiltration_step_eq, h3]
    exact reduction_bot_eq_bot Z

theorem reduce_filtration_level_component (z : M.F) (R' : ℕ) : PolynomialFiltrations.integralStepWindow (Z.reduceFiltration z) R' = Z.red (PolynomialFiltrations.integralStepWindow z R') := by
  unfold PolynomialFiltrations.integralStepWindow
  rw [red_box_subspace_eq]
  simp only [reduceFiltration_step_eq]

end ShuktaAnalysis.Field.SubspaceReduction
end
end
end

section
@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field

section Ring
variable {O : Type} [CommRing O] {D : Type} [Fintype D] (b : Module.Basis D ℤ O)

theorem basis_repr_lift_modular_vector {q : ℕ} (x : modularBasisCoordinates D q) (j : D) : b.repr (liftModularBasisVector b x) j = ((x j).val : ℤ) := by
  have h : liftModularBasisVector b x = b.equivFun.symm (fun c => ((x c).val : ℤ)) := by
    simp [liftModularBasisVector, Module.Basis.equivFun_symm_apply]
  rw [h, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem reduce_basis_coords_lift {q : ℕ} [NeZero q] (x : modularBasisCoordinates D q) : reduceBasisCoords b q (liftModularBasisVector b x) = x := by
  funext j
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

theorem reduce_basis_coords_eq_zero_iff (q : ℕ) (t : O) : reduceBasisCoords b q t = 0 ↔ t ∈ Ideal.span {(q : O)} := by
  constructor
  · intro h
    have hd : ∀ j, (q : ℤ) ∣ b.repr t j := fun j =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun h j)
    choose f hf using hd
    refine Ideal.mem_span_singleton'.2 ⟨b.equivFun.symm f, ?_⟩
    have e : b.equivFun.symm f * (q : O) = (q : ℤ) • b.equivFun.symm f := by
      rw [zsmul_eq_mul, mul_comm]; push_cast; rfl
    rw [e]
    apply b.equivFun.injective
    funext j
    rw [map_zsmul, LinearEquiv.apply_symm_apply, Module.Basis.equivFun_apply]
    simp [hf j]
  · intro h
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 h
    have e : y * (q : O) = (q : ℤ) • y := by
      rw [zsmul_eq_mul, mul_comm]; push_cast; rfl
    funext j
    show (((b.repr (y * (q : O))) j : ℤ) : ZMod q) = 0
    rw [e, map_zsmul, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul]
    simp

theorem lift_modular_basis_vector_injective {q : ℕ} [NeZero q] : Function.Injective (liftModularBasisVector b : modularBasisCoordinates D q → O) := by
  intro x y h
  have := congrArg (reduceBasisCoords b q) h
  rwa [reduce_basis_coords_lift, reduce_basis_coords_lift] at this

theorem basis_max_coeff_lift_lt_modulus {q : ℕ} [NeZero q] (x : modularBasisCoordinates D q) : basisCoeffMaxAbs b (liftModularBasisVector b x) < q := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  unfold basisCoeffMaxAbs
  rw [Finset.sup_lt_iff (by simpa using hq)]
  intro j _
  show (b.repr (liftModularBasisVector b x) j).natAbs < q
  rw [basis_repr_lift_modular_vector, Int.natAbs_natCast]
  exact ZMod.val_lt (x j)

theorem abs_basis_coeff_le_max (t : O) (j : D) : (|(b.repr t j : ℝ)|) ≤ basisCoeffMaxAbs b t := by
  have h : (b.repr t j).natAbs ≤ basisCoeffMaxAbs b t :=
    Finset.le_sup (f := fun j => (b.repr t j).natAbs) (Finset.mem_univ j)
  have h' : ((b.repr t j).natAbs : ℝ) ≤ basisCoeffMaxAbs b t := by exact_mod_cast h
  rwa [Nat.cast_natAbs, Int.cast_abs] at h'

theorem basis_coeff_max_abs_le {r : ℝ} (hr : 0 ≤ r) {t : O} (h : ∀ j, (|(b.repr t j : ℝ)|) ≤ r) :
    (basisCoeffMaxAbs b t : ℝ) ≤ r := by
  rcases isEmpty_or_nonempty D with hD | hD
  · simp [basisCoeffMaxAbs, Finset.univ_eq_empty, hr]
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun j => (b.repr t j).natAbs)
    rw [basisCoeffMaxAbs, hj, Nat.cast_natAbs, Int.cast_abs]
    exact h j

end Ring

section NumberField
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]

theorem abs_norm_span_singleton_le_house_pow (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) :
    (Ideal.absNorm (Ideal.span {π}) : ℝ) ≤ NumberField.house (π : L) ^ Fintype.card D := by
  have hd : Fintype.card D = Module.finrank ℚ L := by
    rw [← Module.finrank_eq_card_basis b, NumberField.RingOfIntegers.rank]
  have hpos : 0 < Module.finrank ℚ L := Module.finrank_pos
  obtain ⟨σ⟩ : Nonempty (L →+* ℂ) := inferInstance
  have h1 := NumberField.norm_norm_le_norm_mul_house_pow (π : L) σ
  have h2 : ‖σ (π : L)‖ ≤ NumberField.house (π : L) := NumberField.norm_embedding_le_house _ σ
  have h3 : (Ideal.absNorm (Ideal.span {π}) : ℝ) = ‖Algebra.norm ℚ (π : L)‖ := by
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, ← Algebra.coe_norm_int, ← Rat.norm_cast_real,
      Rat.cast_intCast, Real.norm_eq_abs, Int.cast_abs]
  rw [h3, hd]
  calc ‖Algebra.norm ℚ (π : L)‖ ≤ ‖σ (π : L)‖ * NumberField.house (π : L) ^ (Module.finrank ℚ L - 1) := h1
    _ ≤ NumberField.house (π : L) * NumberField.house (π : L) ^ (Module.finrank ℚ L - 1) :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg (NumberField.house_nonneg _) _)
    _ = NumberField.house (π : L) ^ Module.finrank ℚ L := by
        rw [← pow_succ']; congr 1; omega

/-- Bundles quantitative bounds comparing integral basis coordinates with the house and controlling representatives of ideal residue classes. -/
structure HasIntegralBasisBounds (b : Module.Basis D ℤ (𝓞 L)) (c : ℝ) : Prop where
  one_le : 1 ≤ c
  card_le : (Fintype.card D : ℝ) ≤ c
  cover : ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ → ∀ x : 𝓞 L, ∃ y : 𝓞 L, x - y ∈ 𝔞 ∧
    ∀ j, (|b.repr y j| : ℝ) ≤ c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D)
  basis_coeff_le_house_bound : ∀ (a : 𝓞 L) j, (|b.repr a j| : ℝ) ≤ c * NumberField.house (a : L)
  pi_house_le_bound : ∀ a : 𝓞 L, NumberField.house (a : L) ≤ c * ∑ j, (|b.repr a j| : ℝ)

namespace HasIntegralBasisBounds
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : HasIntegralBasisBounds b c)
include hb

theorem house_le_sq_const_mul_max_coeff (a : 𝓞 L) : NumberField.house (a : L) ≤ c ^ 2 * basisCoeffMaxAbs b a := by
  have hc : 0 ≤ c := le_trans zero_le_one hb.one_le
  have hs : ∑ j, (|b.repr a j| : ℝ) ≤ Fintype.card D * (basisCoeffMaxAbs b a : ℝ) := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun j => (|b.repr a j| : ℝ)) (basisCoeffMaxAbs b a)
      (fun j _ => by simpa using abs_basis_coeff_le_max b a j)
    simpa [nsmul_eq_mul] using this
  calc NumberField.house (a : L) ≤ c * ∑ j, (|b.repr a j| : ℝ) := hb.pi_house_le_bound a
    _ ≤ c * (Fintype.card D * (basisCoeffMaxAbs b a : ℝ)) := by gcongr
    _ ≤ c * (c * (basisCoeffMaxAbs b a : ℝ)) := by gcongr; exact hb.card_le
    _ = c ^ 2 * basisCoeffMaxAbs b a := by ring

theorem basis_max_coeff_le_const_mul_house (a : 𝓞 L) : (basisCoeffMaxAbs b a : ℝ) ≤ c * NumberField.house (a : L) := by
  have hc : 0 ≤ c := le_trans zero_le_one hb.one_le
  exact basis_coeff_max_abs_le b (mul_nonneg hc (NumberField.house_nonneg _)) (fun j => by
    simpa using hb.basis_coeff_le_house_bound a j)

theorem basis_max_coeff_mul_le (a t : 𝓞 L) :
    (basisCoeffMaxAbs b (a * t) : ℝ) ≤ c ^ 3 * NumberField.house (a : L) * basisCoeffMaxAbs b t := by
  have hc : 0 ≤ c := le_trans zero_le_one hb.one_le
  calc (basisCoeffMaxAbs b (a * t) : ℝ) ≤ c * NumberField.house ((a * t : 𝓞 L) : L) := hb.basis_max_coeff_le_const_mul_house _
    _ ≤ c * (NumberField.house (a : L) * NumberField.house (t : L)) := by
        gcongr; push_cast; exact NumberField.house_mul_le _ _
    _ ≤ c * (NumberField.house (a : L) * (c ^ 2 * basisCoeffMaxAbs b t)) := by
        gcongr
        · exact NumberField.house_nonneg _
        · exact hb.house_le_sq_const_mul_max_coeff t
    _ = c ^ 3 * NumberField.house (a : L) * basisCoeffMaxAbs b t := by ring

/-- Bounding the house of a multiplier's inverse bounds the maximum basis coefficient of the corresponding quotient. -/
theorem basis_max_coeff_le_of_mul_eq {π t z : 𝓞 L} {s : ℝ} (hπ : π ≠ 0)
    (hs : NumberField.house ((π : L)⁻¹) ≤ s) (h : π * t = z) :
    (basisCoeffMaxAbs b t : ℝ) ≤ c ^ 3 * s * basisCoeffMaxAbs b z := by
  have hc : 0 ≤ c := le_trans zero_le_one hb.one_le
  have hπ' : (π : L) ≠ 0 := by exact_mod_cast hπ
  have ht : (t : L) = (π : L)⁻¹ * (z : L) := by
    rw [← h]; push_cast; field_simp
  have hs0 : 0 ≤ s := le_trans (NumberField.house_nonneg _) hs
  calc (basisCoeffMaxAbs b t : ℝ) ≤ c * NumberField.house (t : L) := hb.basis_max_coeff_le_const_mul_house t
    _ ≤ c * (s * (c ^ 2 * basisCoeffMaxAbs b z)) := by
        gcongr
        rw [ht]
        calc NumberField.house ((π : L)⁻¹ * (z : L)) ≤ NumberField.house ((π : L)⁻¹) * NumberField.house (z : L) :=
              NumberField.house_mul_le _ _
          _ ≤ s * (c ^ 2 * basisCoeffMaxAbs b z) :=
              mul_le_mul hs (hb.house_le_sq_const_mul_max_coeff z) (NumberField.house_nonneg _) hs0
    _ = c ^ 3 * s * basisCoeffMaxAbs b z := by ring

theorem scalar_extension_comparison {𝔞 : Ideal (𝓞 L)} (weighted_point_bound : 𝔞 ≠ ⊥) :
    ∃ rep : 𝓞 L ⧸ 𝔞 → 𝓞 L, (∀ r, Ideal.Quotient.mk 𝔞 (rep r) = r) ∧
      ∀ r, (basisCoeffMaxAbs b (rep r) : ℝ) ≤ c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) := by
  have hc : 0 ≤ c := le_trans zero_le_one hb.one_le
  have hr : ∀ r : 𝓞 L ⧸ 𝔞, ∃ y : 𝓞 L, Ideal.Quotient.mk 𝔞 y = r ∧
      (basisCoeffMaxAbs b y : ℝ) ≤ c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) := by
    intro r
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨y, hxy, hy⟩ := hb.cover 𝔞 weighted_point_bound x
    refine ⟨y, (Ideal.Quotient.eq.2 hxy).symm, ?_⟩
    exact basis_coeff_max_abs_le b (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (fun j => by simpa using hy j)
  choose rep h1 h2 using hr
  exact ⟨rep, h1, h2⟩

end HasIntegralBasisBounds
end NumberField

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

theorem nonempty_ring_integers_embedding_int (L : Type) [Field L] [NumberField L] : Nonempty (𝓞 L ↪ ℤ) := by
  haveI : Countable (𝓞 L) := (NumberField.RingOfIntegers.basis L).equivFun.injective.countable
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (𝓞 L)
  exact ⟨⟨fun x => (f x : ℤ), fun a b h => hf (Nat.cast_injective h)⟩⟩

/-- Chooses an injection from the ring of integers into the integers. -/
def ringIntegersIntoInt (L : Type) [Field L] [NumberField L] : 𝓞 L ↪ ℤ := Classical.choice (nonempty_ring_integers_embedding_int L)

namespace ShuktaAnalyticData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

/-- Raises the ideal norm to the reciprocal of the integral basis size. -/
def idealNormRoot (Y : ℕ) : ℝ := (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)

/-- Computes the number of modular basis vectors per residue class of an ideal of norm equal to the window base. -/
def tripleFiberCard (Y N' : ℕ) : ℕ := (Y * N') ^ Fintype.card w.D / Y

/-- Collects the tensor coordinate indices needed for the two field-valued lifts and their difference. -/
def fieldTripleSupport (Y N' : ℕ) : Finset RichIndex := ShuktaAnalysis.tripleTensorSupport Y (w.tripleFiberCard Y N')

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
  obtain ⟨-, -, m₀, H, 𝔞, h0, hm, hN, hdvd, hEmbeddingScaleFormula, hP⟩ := h
  refine ⟨⟨m₀, H, 𝔞, fun P => if hP' : P ∈ ω.S then (hP P hP').2.choose else 0, h0, hm, hN, hdvd, hEmbeddingScaleFormula,
    fun P hP' => (hP P hP').1, ?_, ?_, ?_⟩⟩
  · intro P hP'
    simp only [dif_pos hP']
    exact (hP P hP').2.choose_spec.1
  · intro P hP'
    simp only [dif_pos hP']
    exact (hP P hP').2.choose_spec.2.1
  · intro P hP'
    simp only [dif_pos hP']
    exact (hP P hP').2.choose_spec.2.2

def HasTripleDivisorWindow.tripleDivisorData {ω : PrimeWeightDistribution} {Y : ℕ} {ζ : ℝ} (h : w.HasTripleDivisorWindow ω Y ζ) : w.TripleDivisorWitness ω Y ζ :=
  Classical.choice (HasTripleDivisorWindow.nonempty_triple_divisor_witness w h)

namespace TripleDivisorWitness
variable {w} {ω : PrimeWeightDistribution} {Y : ℕ} {ζ : ℝ} (T : w.TripleDivisorWitness ω Y ζ)

/-- There is a modular coordinate equivalence whose first component classifies lifts modulo the witness ideal. -/
theorem exists_equiv_ideal_coset_coordinates (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    ∃ ψ : ZMod Y × ZMod (w.tripleFiberCard Y N') ≃ modularBasisCoordinates w.D (Y * N'), ∀ a a' x x',
      liftModularBasisVector (w.binaryFormBasisPolynomial β) (ψ (a, x)) - liftModularBasisVector (w.binaryFormBasisPolynomial β) (ψ (a', x')) ∈ T.𝔞 ↔ a = a' := by
  classical
  haveI : NeZero (Y * N') := ⟨Nat.mul_ne_zero (NeZero.ne Y) (NeZero.ne N')⟩
  set b := w.binaryFormBasisPolynomial β
  let f : modularBasisCoordinates w.D (Y * N') → 𝓞 L ⧸ T.𝔞 := fun x => Ideal.Quotient.mk T.𝔞 (liftModularBasisVector b x)
  have hqa : Ideal.span {(((Y * N' : ℕ)) : 𝓞 L)} ≤ T.𝔞 := by
    rw [Ideal.span_singleton_le_iff_mem, Nat.cast_mul]
    have h := Ideal.absNorm_mem T.𝔞
    rw [T.absNorm_eq] at h
    exact T.𝔞.mul_mem_right _ h
  have hIndexedEstimate : ∀ s t : 𝓞 L, reduceBasisCoords b (Y * N') s = reduceBasisCoords b (Y * N') t →
      Ideal.Quotient.mk T.𝔞 s = Ideal.Quotient.mk T.𝔞 t := by
    intro s t h
    rw [Ideal.Quotient.eq]
    apply hqa
    rw [← reduce_basis_coords_eq_zero_iff b, ← reduce_basis_coords_hom_apply, map_sub, reduce_basis_coords_hom_apply, reduce_basis_coords_hom_apply, h, sub_self]
  have hAdditivityLaw : ∀ x y, f (x + y) = f x + f y := by
    intro x y
    show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ + Ideal.Quotient.mk _ _
    rw [← map_add]
    apply hIndexedEstimate
    rw [reduce_basis_coords_add, reduce_basis_coords_lift, reduce_basis_coords_lift, reduce_basis_coords_lift]
  have hsurj : ∀ c, ∃ x, f x = c := by
    intro c
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨reduceBasisCoords b (Y * N') t, hIndexedEstimate _ _ (reduce_basis_coords_lift b _)⟩
  let s : 𝓞 L ⧸ T.𝔞 → modularBasisCoordinates w.D (Y * N') := fun c => (hsurj c).choose
  have hs : ∀ c, f (s c) = c := fun c => (hsurj c).choose_spec
  have hsub : ∀ x y, f (x - y) = f x - f y := by
    intro x y
    rw [eq_sub_iff_add_eq, ← hAdditivityLaw, sub_add_cancel]
  have h0 : f 0 = 0 := by
    have h := hsub 0 0
    rwa [sub_self, sub_self] at h
  let K := {x : modularBasisCoordinates w.D (Y * N') // f x = 0}
  have hG : ∀ (c : 𝓞 L ⧸ T.𝔞) (k : K), f (s c + k.1) = c := by
    intro c k
    rw [hAdditivityLaw, hs, k.2, add_zero]
  let G : (𝓞 L ⧸ T.𝔞) × K ≃ modularBasisCoordinates w.D (Y * N') :=
    { toFun := fun p => s p.1 + p.2.1
      invFun := fun x => (f x, ⟨x - s (f x), by rw [hsub, hs, sub_self]⟩)
      left_inv := by
        rintro ⟨c, k⟩
        refine Prod.ext (hG c k) (Subtype.ext ?_)
        show s c + k.1 - s (f (s c + k.1)) = k.1
        rw [hG c k, add_sub_cancel_left]
      right_inv := by
        intro x
        show s (f x) + (x - s (f x)) = x
        rw [add_sub_cancel] }
  have hIdealQuotientCard : Nat.card (𝓞 L ⧸ T.𝔞) = Y := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, T.absNorm_eq]
  haveI : Finite (𝓞 L ⧸ T.𝔞) := Nat.finite_of_card_ne_zero (by rw [hIdealQuotientCard]; exact NeZero.ne Y)
  haveI : Finite K := Subtype.finite
  haveI : Nonempty K := ⟨⟨0, h0⟩⟩
  have hPositiveScaleFactor : Nat.card (modularBasisCoordinates w.D (Y * N')) = (Y * N') ^ Fintype.card w.D := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]
  have hK : Nat.card K = w.tripleFiberCard Y N' := by
    have h := Nat.card_congr G
    rw [Nat.card_prod, hIdealQuotientCard, hPositiveScaleFactor] at h
    unfold tripleFiberCard
    rw [← h, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne Y))]
  haveI : NeZero (w.tripleFiberCard Y N') := ⟨by rw [← hK]; exact Nat.card_pos.ne'⟩
  haveI := Fintype.ofFinite (𝓞 L ⧸ T.𝔞)
  haveI := Fintype.ofFinite K
  let auxSpliceData : 𝓞 L ⧸ T.𝔞 ≃ ZMod Y :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_eq_nat_card, hIdealQuotientCard, Nat.card_zmod])
  let sublatticeSetEquiv : K ≃ ZMod (w.tripleFiberCard Y N') :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_eq_nat_card, hK, Nat.card_zmod])
  refine ⟨(auxSpliceData.prodCongr sublatticeSetEquiv).symm.trans G, ?_⟩
  intro a a' x x'
  rw [← Ideal.Quotient.eq]
  change f (s (auxSpliceData.symm a) + (sublatticeSetEquiv.symm x).1) = f (s (auxSpliceData.symm a') + (sublatticeSetEquiv.symm x').1) ↔ a = a'
  rw [hG, hG, Equiv.apply_eq_iff_eq]

def windowBump (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    ZMod Y × ZMod (w.tripleFiberCard Y N') ≃ modularBasisCoordinates w.D (Y * N') :=
  (T.exists_equiv_ideal_coset_coordinates β N').choose

/-- Uses the common ideal-class coordinate and the second tensor coordinate to form a modular basis variable. -/
def firstTripleCoordinates (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : DigitSampleSpace → modularBasisCoordinates w.D (Y * N') :=
  fun o => T.windowBump β N' (tensorFunctional Y 0 o, tensorFunctional (w.tripleFiberCard Y N') 1 o)

/-- Uses the common ideal-class coordinate and the third tensor coordinate to form a modular basis variable. -/
def secondTripleCoordinates (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : DigitSampleSpace → modularBasisCoordinates w.D (Y * N') :=
  fun o => T.windowBump β N' (tensorFunctional Y 0 o, tensorFunctional (w.tripleFiberCard Y N') 2 o)

def U (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : DigitSampleSpace → 𝓞 L := w.liftBasisVariable β (T.firstTripleCoordinates β N')

def U' (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : DigitSampleSpace → 𝓞 L := w.liftBasisVariable β (T.secondTripleCoordinates β N')

open Classical in
/-- Chooses the quotient of the multiplier times the lift difference by the common divisor, with zero as fallback. -/
def tripleDifferenceQuotient (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : DigitSampleSpace → 𝓞 L := fun o =>
  if h : T.H ∣ (T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) then h.choose else 0

def chartTransformedFamily (l : Bool × 𝓞 L) : 𝓞 L := if l.1 then T.H + (T.m₀ : 𝓞 L) * l.2 else (T.m₀ : 𝓞 L) * l.2

/-- Selects one of the two lifts and translates it by a multiple of their scaled difference quotient. -/
def tripleWindowVariable (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) : DigitSampleSpace → 𝓞 L := fun o =>
  (if l.1 then T.U' β N' o else T.U β N' o) + l.2 * T.tripleDifferenceQuotient β N' o

def timeBitLength (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) : DigitSampleSpace → ℤ := fun o =>
  ringIntegersIntoInt L (T.tripleWindowVariable β N' l o)

def V (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] : Fin 2 → DigitSampleSpace → 𝓞 L :=
  ![T.U β N', fun o => T.U' β N' o - T.U β N' o]

end TripleDivisorWitness

end ShuktaAnalyticData

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

namespace ResidueNormBounds

theorem sum_log_prime_divisors_le_log (T : Finset Nat.Primes) {m : ℕ} (hm : m ≠ 0)
    (hT : ∀ P ∈ T, (P : ℕ) ∣ m) : ∑ P ∈ T, Real.log (P : ℕ) ≤ Real.log m := by
  classical
  have hProductEstimate : ∏ P ∈ T, (P : ℕ) ∣ m := by
    have h := Finset.prod_primes_dvd (s := T.map ⟨Subtype.val, Subtype.val_injective⟩) m
      (fun a ha => by
        obtain ⟨P, -, rfl⟩ := Finset.mem_map.1 ha
        exact P.2.prime)
      (fun a ha => by
        obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 ha
        exact hT P hP)
    calc ∏ P ∈ T, (P : ℕ) = ∏ p ∈ T.map ⟨Subtype.val, Subtype.val_injective⟩, p :=
          (Finset.prod_map T ⟨Subtype.val, Subtype.val_injective⟩ fun x => x).symm
      _ ∣ m := h
  have hle : ∏ P ∈ T, (P : ℕ) ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hProductEstimate
  have hpos : ∀ P ∈ T, ((P : ℕ) : ℝ) ≠ 0 := fun P _ => by exact_mod_cast P.2.ne_zero
  rw [← Real.log_prod hpos]
  apply Real.log_le_log
  · exact Finset.prod_pos fun P _ => by exact_mod_cast P.2.pos
  · exact_mod_cast hle

theorem prime_dvd_val_of_nonunit (P : Nat.Primes) (k : ℕ) (x : ZMod ((P : ℕ) ^ k)) (hx : ¬ IsUnit x) :
    (P : ℕ) ∣ x.val := by
  have : NeZero ((P : ℕ) ^ k) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime] at hx
  by_contra hd
  exact hx (Nat.Coprime.pow_right _ (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd P.2).2 hd)))

theorem nat_abs_int_norm_le_house_pow {L : Type} [Field L] [NumberField L] {a : 𝓞 L} {Hn : ℝ} (hH : NumberField.house (a : L) ≤ Hn) :
    ((Algebra.norm ℤ a).natAbs : ℝ) ≤ Hn ^ Module.finrank ℚ L := by
  have hd : 0 < Module.finrank ℚ L := Module.finrank_pos
  have hSideCondition : Nonempty (L →+* ℂ) := by
    rw [← Fintype.card_pos_iff, NumberField.Embeddings.card]
    exact hd
  obtain ⟨σ⟩ := hSideCondition
  have h1 := NumberField.norm_norm_le_norm_mul_house_pow (a : L) σ
  have h2 : ‖σ (a : L)‖ ≤ NumberField.house (a : L) := NumberField.norm_embedding_le_house _ σ
  have h0 : 0 ≤ NumberField.house (a : L) := NumberField.house_nonneg _
  have h3 : ((Algebra.norm ℤ a).natAbs : ℝ) = ‖Algebra.norm ℚ (a : L)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast, Nat.cast_natAbs,
      Int.cast_abs]
  rw [h3]
  calc ‖Algebra.norm ℚ (a : L)‖ ≤ ‖σ (a : L)‖ * NumberField.house (a : L) ^ (Module.finrank ℚ L - 1) := h1
    _ ≤ NumberField.house (a : L) * NumberField.house (a : L) ^ (Module.finrank ℚ L - 1) := by gcongr
    _ = NumberField.house (a : L) ^ Module.finrank ℚ L := by
      rw [← pow_succ']
      congr 1
      omega
    _ ≤ Hn ^ Module.finrank ℚ L := by gcongr

end ResidueNormBounds

namespace ShuktaAnalyticData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

section AtCoordinatePrime
variable {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace)
include hP

theorem prime_power_residue_eq_tower_hom (n : ℕ) (a : 𝓞 L) : w.readIndexedCoordinate P n a = w.primePowerResidueHom P hP n a := by
  simp [readIndexedCoordinate, hP]

theorem prime_power_residue_mul (n : ℕ) (a b : 𝓞 L) : w.readIndexedCoordinate P n (a * b) = w.readIndexedCoordinate P n a * w.readIndexedCoordinate P n b := by
  rw [w.prime_power_residue_eq_tower_hom hP, w.prime_power_residue_eq_tower_hom hP, w.prime_power_residue_eq_tower_hom hP, map_mul]

theorem residue_level_one_eq (n : ℕ) : w.readIndexedCoordinate P n 1 = 1 := by
  rw [w.prime_power_residue_eq_tower_hom hP, map_one]

theorem prime_power_residue_intCast (n : ℕ) (k : ℤ) : w.readIndexedCoordinate P n (k : 𝓞 L) = (k : ZMod ((P : ℕ) ^ n)) := by
  rw [w.prime_power_residue_eq_tower_hom hP, map_intCast]

theorem prime_power_residue_natCast (n k : ℕ) : w.readIndexedCoordinate P n (k : 𝓞 L) = (k : ZMod ((P : ℕ) ^ n)) := by
  rw [w.prime_power_residue_eq_tower_hom hP, map_natCast]

theorem cast_prime_power_residue {j n : ℕ} (hj : j ≤ n) (a : 𝓞 L) :
    ZMod.castHom (pow_dvd_pow (P : ℕ) hj) (ZMod ((P : ℕ) ^ j)) (w.readIndexedCoordinate P n a) = w.readIndexedCoordinate P j a := by
  rw [w.prime_power_residue_eq_tower_hom hP, w.prime_power_residue_eq_tower_hom hP]
  induction n, hj using Nat.le_induction with
  | base => rw [ZMod.castHom_apply, ZMod.cast_id]
  | succ m hjm ih =>
    have : NeZero ((P : ℕ) ^ (m + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have h1 : (P : ℕ) ^ j ∣ (P : ℕ) ^ m := pow_dvd_pow _ hjm
    have h2 : (P : ℕ) ^ m ∣ (P : ℕ) ^ (m + 1) := pow_dvd_pow _ (Nat.le_succ m)
    rw [← ZMod.castHom_comp h1 h2, RingHom.comp_apply, ZMod.castHom_apply (h := h2), ← ZMod.natCast_val,
      w.residue_tower_compatible P hP m a]
    exact ih

theorem exists_basis_residue_is_unit (β : L ≃ₐ[ℚ] L) (n : ℕ) : ∃ j, IsUnit (w.readIndexedCoordinate P n (w.binaryFormBasisPolynomial β j)) := by
  classical
  by_contra hSideCondition
  push Not at hSideCondition
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨j⟩ : Nonempty w.D := (w.binaryFormBasisPolynomial β).index_nonempty
    apply hSideCondition j
    have : NeZero ((P : ℕ) ^ 0) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    rw [← ZMod.natCast_zmod_val (w.readIndexedCoordinate P 0 (w.binaryFormBasisPolynomial β j)), ZMod.isUnit_iff_coprime]
    exact (Nat.coprime_one_right _ : Nat.Coprime _ 1)
  · have key : ∀ j, w.readIndexedCoordinate P 1 (w.binaryFormBasisPolynomial β j) = 0 := by
      intro j
      have : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
      rw [← w.cast_prime_power_residue hP (j := 1) hn, ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.natCast_eq_zero_iff,
        pow_one]
      exact ResidueNormBounds.prime_dvd_val_of_nonunit P n _ (hSideCondition j)
    have h1 : w.readIndexedCoordinate P 1 (1 : 𝓞 L) = 0 := by
      rw [← (w.binaryFormBasisPolynomial β).sum_repr 1, map_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [map_zsmul, key j, zsmul_zero]
    have : Fact (1 < (P : ℕ) ^ 1) := ⟨by rw [pow_one]; exact P.2.one_lt⟩
    exact one_ne_zero ((w.residue_level_one_eq hP 1).symm.trans h1)

theorem residue_embedding_eq_zero_iff_level_one (a : 𝓞 L) : w.ι P hP a = 0 ↔ w.readIndexedCoordinate P 1 a = 0 := by
  have : NeZero ((P : ℕ) ^ 1) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  rw [w.residue_embedding_eq_level_one P hP a, w.prime_power_residue_eq_tower_hom hP, CharP.cast_eq_zero_iff (primeFieldAlgClosure P) (P : ℕ)]
  constructor
  · intro h
    have hlt : (w.primePowerResidueHom P hP 1 a).val < (P : ℕ) := by simpa using ZMod.val_lt (w.primePowerResidueHom P hP 1 a)
    exact (ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt h hlt)
  · intro h
    simp [h]

theorem abs_norm_ker_level_one_residue : Ideal.absNorm (RingHom.ker (w.primePowerResidueHom P hP 1)) = (P : ℕ) := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective (w.primePowerResidueHom P hP 1))).toEquiv,
    Nat.card_zmod, pow_one]

theorem prime_dvd_norm_of_residue_zero {a : 𝓞 L} (h : w.readIndexedCoordinate P 1 a = 0) : ((P : ℕ) : ℤ) ∣ Algebra.norm ℤ a := by
  have hmem : a ∈ RingHom.ker (w.primePowerResidueHom P hP 1) := by
    rw [RingHom.mem_ker, ← w.prime_power_residue_eq_tower_hom hP]
    exact h
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hmem)
  rw [w.abs_norm_ker_level_one_residue hP, Ideal.absNorm_span_singleton] at hd
  exact Int.natCast_dvd.2 hd

end AtCoordinatePrime

/-- The exceptional weight of coordinate primes where a nonzero algebraic integer vanishes is bounded logarithmically in its house. -/
theorem exceptional_weight_residue_vanishing {ω : PrimeWeightDistribution} (hω : w.HasFiniteSupportBound ω) {a : 𝓞 L} (ha : a ≠ 0) {Hn : ℝ}
    (hH : NumberField.house (a : L) ≤ Hn) (h1 : 1 ≤ Hn) :
    ω.HasSmallExceptionalPrimeWeight ((Fintype.card w.D : ℝ) * Real.log Hn / ω.Λ) fun P => ∀ hP : P ∈ w.CoordinateSubspace, w.ι P hP a ≠ 0 := by
  classical
  unfold PrimeWeightDistribution.HasSmallExceptionalPrimeWeight
  suffices key : ∀ T : Finset Nat.Primes, (∀ P ∈ T, P ∈ ω.S ∧ ¬ ∀ hP : P ∈ w.CoordinateSubspace, w.ι P hP a ≠ 0) →
      ∑ P ∈ T, ω.w P ≤ (Fintype.card w.D : ℝ) * Real.log Hn / ω.Λ by
    convert key (ω.S.filter fun P => ¬ ∀ hP : P ∈ w.CoordinateSubspace, w.ι P hP a ≠ 0) fun P hP => Finset.mem_filter.1 hP
  intro T hSplitPartBounds
  have hScalarNeZero : (Algebra.norm ℤ a).natAbs ≠ 0 := by
    rw [Ne, Int.natAbs_eq_zero, Algebra.norm_eq_zero_iff]
    exact ha
  have hdvd : ∀ P ∈ T, (P : ℕ) ∣ (Algebra.norm ℤ a).natAbs := by
    intro P hApproximationBound
    obtain ⟨-, hExceptionalPrimeEstimate⟩ := hSplitPartBounds P hApproximationBound
    push Not at hExceptionalPrimeEstimate
    obtain ⟨hP, h0⟩ := hExceptionalPrimeEstimate
    exact Int.natCast_dvd.1 (w.prime_dvd_norm_of_residue_zero hP ((w.residue_embedding_eq_zero_iff_level_one hP a).1 h0))
  have log_node_abs_le_sq := ResidueNormBounds.sum_log_prime_divisors_le_log T hScalarNeZero hdvd
  have hcard : Fintype.card w.D = Module.finrank ℚ L := by
    rw [← Module.finrank_eq_card_basis w.ω, NumberField.RingOfIntegers.rank]
  have hpos : (0 : ℝ) < ((Algebra.norm ℤ a).natAbs : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hScalarNeZero
  have hLogPowerProductExpansion : Real.log ((Algebra.norm ℤ a).natAbs : ℝ) ≤ (Fintype.card w.D : ℝ) * Real.log Hn := by
    rw [hcard, ← Real.log_pow]
    exact Real.log_le_log hpos (ResidueNormBounds.nat_abs_int_norm_le_house_pow hH)
  calc ∑ P ∈ T, ω.w P ≤ ∑ P ∈ T, Real.log (P : ℕ) / ω.Λ :=
        Finset.sum_le_sum fun P hP => ω.prime_weight_le_log_ratio P (hSplitPartBounds P hP).1
    _ = (∑ P ∈ T, Real.log (P : ℕ)) / ω.Λ := by rw [Finset.sum_div]
    _ ≤ (Fintype.card w.D : ℝ) * Real.log Hn / ω.Λ := by
      apply div_le_div_of_nonneg_right _ ω.prime_weight_normalizer_pos.le
      exact log_node_abs_le_sq.trans hLogPowerProductExpansion

end ShuktaAnalyticData

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

namespace ShuktaAnalyticData.TripleDivisorWitness
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {Y : ℕ} {ζ : ℝ}
  (T : w.TripleDivisorWitness ω Y ζ)

/-- Adds the multiplier times the local perturbation to the common divisor. -/
def perturbedDivisor (P : Nat.Primes) : 𝓞 L := T.H + (T.m₀ : 𝓞 L) * T.u P

/-- Selects the local scale factor used in the residue normalization or the profile recurrence. -/
def localScaleFactor (P : Nat.Primes) (n : ℕ) : ZMod ((P : ℕ) ^ (n + 1)) :=
  (((w.readIndexedCoordinate P (n + 1) (T.perturbedDivisor P)).val / (P : ℕ) : ℕ) : ZMod ((P : ℕ) ^ (n + 1)))

/-- Reduces the common divisor modulo the successor prime power. -/
def divisorResidue (P : Nat.Primes) (n : ℕ) : ZMod ((P : ℕ) ^ (n + 1)) := w.readIndexedCoordinate P (n + 1) T.H

def assemblePairingCoordinates (P : Nat.Primes) (n : ℕ) (l : Bool × 𝓞 L) : ℤ :=
  (((T.localScaleFactor P n)⁻¹ * w.readIndexedCoordinate P (n + 1) (T.chartTransformedFamily l)).val : ℤ)

/-- Reduces the lift difference and scales it by the perturbed divisor quotient and the inverse common divisor residue. -/
def normalizedDifferenceResidue (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (P : Nat.Primes) (n : ℕ) :
    DigitSampleSpace → ZMod ((P : ℕ) ^ (n + 1)) := fun o =>
  T.localScaleFactor P n * (T.divisorResidue P n)⁻¹ * w.readIndexedCoordinate P (n + 1) (T.U' β N' o - T.U β N' o)

/-- Multiplies a residue variable by the reduced ratio of the perturbed divisor quotient to the common divisor. -/
def rescaleDifferenceResidue (P : Nat.Primes) (n : ℕ) (E : DigitSampleSpace → ZMod ((P : ℕ) ^ n)) : DigitSampleSpace → ZMod ((P : ℕ) ^ n) := fun o =>
  ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)) (T.localScaleFactor P n * (T.divisorResidue P n)⁻¹) * E o

/-- Returns integer representatives of the first lift residue and the normalized difference residue. -/
def normalizedTripleResiduePair (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (P : Nat.Primes) (n : ℕ) : Fin 2 → DigitSampleSpace → ℤ :=
  ![fun o => ((w.readIndexedCoordinate P (n + 1) (T.U β N' o)).val : ℤ), fun o => ((T.normalizedDifferenceResidue β N' P n o).val : ℤ)]

variable {P : Nat.Primes} {n : ℕ}

theorem normalized_triple_depends_on_support (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') (i : Fin 2) :
    DependsOn (T.normalizedTripleResiduePair β N' P n i) (w.fieldTripleSupport Y N' : Set RichIndex) := by
  have hM : IsDeterminedBy (T.normalizedTripleResiduePair β N' P n i) (restrictDigitCoordinates (w.fieldTripleSupport Y N')) := by
    intro a b hab
    have h0 : a (digitCoordinate Y 0) = b (digitCoordinate Y 0) := congrFun hab ⟨digitCoordinate Y 0, by simp [ShuktaAnalyticData.fieldTripleSupport, ShuktaAnalysis.tripleTensorSupport]⟩
    have h1 : a (digitCoordinate (w.tripleFiberCard Y N') 1) = b (digitCoordinate (w.tripleFiberCard Y N') 1) :=
      congrFun hab ⟨digitCoordinate (w.tripleFiberCard Y N') 1, by simp [ShuktaAnalyticData.fieldTripleSupport, ShuktaAnalysis.tripleTensorSupport]⟩
    have h2 : a (digitCoordinate (w.tripleFiberCard Y N') 2) = b (digitCoordinate (w.tripleFiberCard Y N') 2) :=
      congrFun hab ⟨digitCoordinate (w.tripleFiberCard Y N') 2, by simp [ShuktaAnalyticData.fieldTripleSupport, ShuktaAnalysis.tripleTensorSupport]⟩
    have hU : T.firstTripleCoordinates β N' a = T.firstTripleCoordinates β N' b := by simp only [firstTripleCoordinates, tensorFunctional, h0, h1]
    have hU' : T.secondTripleCoordinates β N' a = T.secondTripleCoordinates β N' b := by simp only [secondTripleCoordinates, tensorFunctional, h0, h2]
    have hCompShiftU : T.U β N' a = T.U β N' b := by simp only [U, liftBasisVariable, hU]
    have hSecondLiftEqOnSupport : T.U' β N' a = T.U' β N' b := by simp only [U', liftBasisVariable, hU']
    fin_cases i
    · simp [normalizedTripleResiduePair, hCompShiftU]
    · simp [normalizedTripleResiduePair, normalizedDifferenceResidue, hCompShiftU, hSecondLiftEqOnSupport]
  exact DigitProbabilityLemmas.depends_on_of_determined_by (DigitProbabilityLemmas.depends_on_restrict_digit_coordinates _) hM

theorem cast_normalized_window_coefficient (l : Bool × 𝓞 L) :
    ((T.assemblePairingCoordinates P n l : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) = (T.localScaleFactor P n)⁻¹ * w.readIndexedCoordinate P (n + 1) (T.chartTransformedFamily l) := by
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  simp only [assemblePairingCoordinates, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem divisor_mul_difference_quotient (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (o : DigitSampleSpace) :
    T.H * T.tripleDifferenceQuotient β N' o = (T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) := by
  have hmem : T.U' β N' o - T.U β N' o ∈ T.𝔞 :=
    ((T.exists_equiv_ideal_coset_coordinates β N').choose_spec (tensorFunctional Y 0 o) (tensorFunctional Y 0 o) (tensorFunctional (w.tripleFiberCard Y N') 2 o)
      (tensorFunctional (w.tripleFiberCard Y N') 1 o)).2 rfl
  have hd := T.dvd _ hmem
  simp only [tripleDifferenceQuotient, dif_pos hd]
  exact hd.choose_spec.symm

/-- Multiplying a translated window variable minus the base lift by the common divisor gives the window coefficient times the lift difference. -/
theorem divisor_mul_window_sub_base (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) (o : DigitSampleSpace) :
    T.H * (T.tripleWindowVariable β N' l o - T.U β N' o) = T.chartTransformedFamily l * (T.U' β N' o - T.U β N' o) := by
  have hY := T.divisor_mul_difference_quotient β N' o
  rcases l with ⟨b, u⟩
  cases b
  · show T.H * (T.U β N' o + u * T.tripleDifferenceQuotient β N' o - T.U β N' o) = (T.m₀ : 𝓞 L) * u * (T.U' β N' o - T.U β N' o)
    linear_combination u * hY
  · show T.H * (T.U' β N' o + u * T.tripleDifferenceQuotient β N' o - T.U β N' o) =
      (T.H + (T.m₀ : 𝓞 L) * u) * (T.U' β N' o - T.U β N' o)
    linear_combination u * hY

/-- The perturbed divisor residue is the prime times its computed quotient, and that quotient is a unit. -/
theorem perturbed_residue_eq_prime_mul_unit (hIn : w.HasFiniteSupportBound ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) :
    IsUnit (T.localScaleFactor P n) ∧ w.readIndexedCoordinate P (n + 1) (T.perturbedDivisor P) = ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) * T.localScaleFactor P n := by
  have hS : P ∈ w.CoordinateSubspace := hIn hP
  have hp := P.2
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h1 := w.cast_prime_power_residue hS (show 1 ≤ n + 1 by omega) (T.perturbedDivisor P)
  have h2 := w.cast_prime_power_residue hS (show 2 ≤ n + 1 by omega) (T.perturbedDivisor P)
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1 h2
  have e1 : w.readIndexedCoordinate P 1 (T.perturbedDivisor P) = 0 := T.residue_level_one_eq P hP
  have e2 : w.readIndexedCoordinate P 2 (T.perturbedDivisor P) ≠ 0 := T.perturbed_divisor_mod_prime_sq_ne_zero P hP
  rw [← h1, ZMod.natCast_eq_zero_iff, pow_one] at e1
  rw [← h2, Ne, ZMod.natCast_eq_zero_iff] at e2
  obtain ⟨k, hk⟩ := e1
  have hDiagonalProductValLe : (w.readIndexedCoordinate P (n + 1) (T.perturbedDivisor P)).val / (P : ℕ) = k := by
    rw [hk]; exact Nat.mul_div_cancel_left k hp.pos
  have hLocalFactorCalculation : T.localScaleFactor P n = (k : ZMod ((P : ℕ) ^ (n + 1))) := by
    unfold localScaleFactor; rw [hDiagonalProductValLe]
  refine ⟨?_, ?_⟩
  · rw [hLocalFactorCalculation, ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.pow_right _ (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 ?_))
    rintro ⟨j, rfl⟩
    apply e2
    rw [hk]
    exact ⟨j, by ring⟩
  · rw [hLocalFactorCalculation, ← ZMod.natCast_zmod_val (w.readIndexedCoordinate P (n + 1) (T.perturbedDivisor P)), hk, Nat.cast_mul]

theorem divisor_residue_is_unit (hIn : w.HasFiniteSupportBound ω) (hP : P ∈ ω.S) : IsUnit (T.divisorResidue P n) := by
  have hS : P ∈ w.CoordinateSubspace := hIn hP
  have hp := P.2
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h1 := w.cast_prime_power_residue hS (show 1 ≤ n + 1 by omega) T.H
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1
  have hu := T.unit P hP
  rw [← h1, Ne, ZMod.natCast_eq_zero_iff, pow_one] at hu
  unfold divisorResidue
  rw [← ZMod.natCast_zmod_val (w.readIndexedCoordinate P (n + 1) T.H), ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_right _ (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hu))

/-- Reduction of each window variable is affine in the normalized difference variable with the specified window coefficient. -/
theorem triple_window_residue_eq_affine (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hIn : w.HasFiniteSupportBound ω) (hP : P ∈ ω.S) (hn : 1 ≤ n)
    (l : Bool × 𝓞 L) (o : DigitSampleSpace) :
    w.readIndexedCoordinate P (n + 1) (T.tripleWindowVariable β N' l o) =
      w.readIndexedCoordinate P (n + 1) (T.U β N' o) + ((T.assemblePairingCoordinates P n l : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) * T.normalizedDifferenceResidue β N' P n o := by
  have hS : P ∈ w.CoordinateSubspace := hIn hP
  have e1 := ZMod.inv_mul_of_unit _ (T.perturbed_residue_eq_prime_mul_unit hIn hP hn).1
  have e2 := ZMod.inv_mul_of_unit _ (T.divisor_residue_is_unit (n := n) hIn hP)
  have hL := congrArg (w.primePowerResidueHom P hS (n + 1)) (T.divisor_mul_window_sub_base β N' l o)
  simp only [map_mul, map_sub] at hL
  rw [T.cast_normalized_window_coefficient]
  simp only [normalizedDifferenceResidue, divisorResidue, w.prime_power_residue_eq_tower_hom hS, map_sub] at e2 ⊢
  linear_combination
    (-(w.primePowerResidueHom P hS (n + 1) (T.tripleWindowVariable β N' l o) - w.primePowerResidueHom P hS (n + 1) (T.U β N' o)) *
        (w.primePowerResidueHom P hS (n + 1) T.H)⁻¹ * w.primePowerResidueHom P hS (n + 1) T.H) * e1 +
      (-(w.primePowerResidueHom P hS (n + 1) (T.tripleWindowVariable β N' l o) - w.primePowerResidueHom P hS (n + 1) (T.U β N' o))) * e2 +
      ((T.localScaleFactor P n)⁻¹ * T.localScaleFactor P n * (w.primePowerResidueHom P hS (n + 1) T.H)⁻¹) * hL

theorem window_coefficient_true_add_shift (u : 𝓞 L) : T.chartTransformedFamily (true, u + T.u P) = T.chartTransformedFamily (false, u) + T.perturbedDivisor P := by
  show T.H + (T.m₀ : 𝓞 L) * (u + T.u P) = (T.m₀ : 𝓞 L) * u + (T.H + (T.m₀ : 𝓞 L) * T.u P)
  ring

theorem normalized_coefficient_add_prime (hIn : w.HasFiniteSupportBound ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (u : 𝓞 L) :
    ((T.assemblePairingCoordinates P n (true, u + T.u P) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) =
      ((T.assemblePairingCoordinates P n (false, u) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) + ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) := by
  have e1 := ZMod.inv_mul_of_unit _ (T.perturbed_residue_eq_prime_mul_unit hIn hP hn).1
  rw [T.cast_normalized_window_coefficient, T.cast_normalized_window_coefficient, T.window_coefficient_true_add_shift, map_add, (T.perturbed_residue_eq_prime_mul_unit hIn hP hn).2]
  linear_combination ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) * e1

theorem residue_embedding_eq_cast_tower (hS : P ∈ w.CoordinateSubspace) (a : 𝓞 L) :
    w.ι P hS a = ZMod.castHom (dvd_pow_self (P : ℕ) (Nat.succ_ne_zero n)) (primeFieldAlgClosure P) (w.readIndexedCoordinate P (n + 1) a) := by
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h1 := w.cast_prime_power_residue hS (show 1 ≤ n + 1 by omega) a
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1
  rw [w.residue_embedding_eq_level_one P hS a, ← w.prime_power_residue_eq_tower_hom hS, ← h1, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast, pow_one,
    ← CharP.cast_eq_mod (primeFieldAlgClosure P) (P : ℕ)]

/-- The residue of the window coefficient factors as the normalized coefficient times the reduced local divisor quotient. -/
theorem window_coefficient_residue_factor (hIn : w.HasFiniteSupportBound ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (l : Bool × 𝓞 L) :
    w.ι P (hIn hP) (T.chartTransformedFamily l) = (((T.localScaleFactor P n).val : ℕ) : primeFieldAlgClosure P) * ((T.assemblePairingCoordinates P n l : ℤ) : primeFieldAlgClosure P) := by
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have e1 := ZMod.mul_inv_of_unit _ (T.perturbed_residue_eq_prime_mul_unit hIn hP hn).1
  have hsplit : w.readIndexedCoordinate P (n + 1) (T.chartTransformedFamily l) =
      T.localScaleFactor P n * ((T.localScaleFactor P n)⁻¹ * w.readIndexedCoordinate P (n + 1) (T.chartTransformedFamily l)) := by
    linear_combination (-(w.readIndexedCoordinate P (n + 1) (T.chartTransformedFamily l))) * e1
  rw [residue_embedding_eq_cast_tower (n := n) (hIn hP), hsplit, map_mul, ZMod.castHom_apply, ZMod.castHom_apply,
    ZMod.cast_eq_val, ZMod.cast_eq_val, assemblePairingCoordinates, Int.cast_natCast]

/-- Rescaling the second residue coordinate transfers the uniform approximation to the normalized integer-valued triple variables. -/
theorem residue_approx_normalized_triple (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] [NeZero ((P : ℕ) ^ n)] (hIn : w.HasFiniteSupportBound ω)
    (hP : P ∈ ω.S) (hn : 1 ≤ n) {τ : ℝ} {E : Fin 2 → DigitSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hE : w.IsApproximateUniformResidueFamily P n τ E (T.V β N')) :
    ShuktaAnalysis.IsApproximateUniformResidueFamily τ ![E 0, T.rescaleDifferenceResidue P n (E 1)] (T.normalizedTripleResiduePair β N' P n) := by
  have hS : P ∈ w.CoordinateSubspace := hIn hP
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hk := (T.perturbed_residue_eq_prime_mul_unit hIn hP hn).1
  have hh := T.divisor_residue_is_unit (n := n) hIn hP
  have hcu : IsUnit (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n))
      (T.localScaleFactor P n * (T.divisorResidue P n)⁻¹)) :=
    (hk.mul ⟨⟨(T.divisorResidue P n)⁻¹, T.divisorResidue P n, ZMod.inv_mul_of_unit _ hh, ZMod.mul_inv_of_unit _ hh⟩, rfl⟩).map
      (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)))
  have hcomp : ∀ a : 𝓞 L, (((w.readIndexedCoordinate P (n + 1) a).val : ℤ) : ZMod ((P : ℕ) ^ n)) = w.readIndexedCoordinate P n a := by
    intro a
    rw [Int.cast_natCast, w.prime_power_residue_eq_tower_hom hS, w.prime_power_residue_eq_tower_hom hS, w.residue_tower_compatible P hS n a]
  have hy : ∀ o, (((T.normalizedDifferenceResidue β N' P n o).val : ℤ) : ZMod ((P : ℕ) ^ n)) =
      ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)) (T.localScaleFactor P n * (T.divisorResidue P n)⁻¹) *
        w.readIndexedCoordinate P n (T.U' β N' o - T.U β N' o) := by
    intro o
    rw [Int.cast_natCast, ← ZMod.cast_eq_val, ← ZMod.castHom_apply (h := pow_dvd_pow (P : ℕ) (Nat.le_succ n))]
    simp only [normalizedDifferenceResidue, map_mul]
    rw [w.cast_prime_power_residue hS (Nat.le_succ n)]
  refine ⟨IsLocallyUniform.uniform_of_same_fibers hE.1 fun o o' => ?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · simp only [funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, rescaleDifferenceResidue]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨h0, by rw [h1]⟩
    · rintro ⟨h0, h1⟩
      exact ⟨h0, hcu.mul_left_cancel h1⟩
  · refine le_trans (Shukta.DigitFiltrations.DigitProbability.uniform_event_prob_mono ?_) (hE.2 0)
    intro o ho h0
    apply ho
    show E 0 o = (((w.readIndexedCoordinate P (n + 1) (T.U β N' o)).val : ℤ) : ZMod ((P : ℕ) ^ n))
    rw [hcomp, h0]
    rfl
  · refine le_trans (Shukta.DigitFiltrations.DigitProbability.uniform_event_prob_mono ?_) (hE.2 1)
    intro o ho h1
    apply ho
    show ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)) (T.localScaleFactor P n * (T.divisorResidue P n)⁻¹) *
        E 1 o = (((T.normalizedDifferenceResidue β N' P n o).val : ℤ) : ZMod ((P : ℕ) ^ n))
    rw [hy, h1]
    rfl

end ShuktaAnalyticData.TripleDivisorWitness

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FieldWindowNumericBounds

theorem exists_scale_budget {S t u c r : ℝ} {k Y P d H : ℕ} (hS : 100 ≤ S) (hu : S⁻¹ = u) (hc : c ^ 10 ≤ S)
    (hc1 : 100 ≤ c) (hDerivedBoundOrVanishing : 1 ≤ d) (ht : S ^ (300 * d) ≤ t) (hk : S ^ (300 * d) ≤ (k : ℝ))
    (hY : ((k : ℝ) * t) ^ (300 * d) ≤ Y) (hWindowBaseLtPrime : Y < P) (scaleCutoff : r = (Y : ℝ) ^ ((d : ℝ)⁻¹))
    (hEvaluationRewrite : H = ⌊r * u ^ 200⌋₊) :
    (1 ≤ H ∧ k ≤ H ∧ 2 * H ^ d + k + 1 ≤ P ∧ 3 * c ^ 2 * (H : ℝ) ≤ r ∧
      (2 * c ^ 3 * (H : ℝ)) ^ d < P ∧ 2 * c * r ≤ (Y : ℝ) ^ 2) ∧
      (1 : ℝ) ≤ H ∧ (k : ℝ) ^ 4 * S ^ 800 ≤ 2 * H ∧ r * u ^ 200 ≤ 2 * H ∧ 0 ≤ r ∧ S ^ 1000 ≤ Y := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hDenominatorCondition : (1 : ℝ) ≤ d := by exact_mod_cast hDerivedBoundOrVanishing
  have hFieldDegreeNeZero : d ≠ 0 := by omega
  have hSd : S ^ 300 ≤ S ^ (300 * d) := pow_le_pow_right₀ hS1 (by omega)
  have ht' : S ^ 300 ≤ t := hSd.trans ht
  have hk' : S ^ 300 ≤ (k : ℝ) := hSd.trans hk
  have hExtendedConstraint : S ≤ S ^ 300 := le_self_pow₀ hS1 (by norm_num)
  have hCastLower : (1 : ℝ) ≤ k := by linarith
  have hAlmostEverywhereCondition : 1 ≤ t := by linarith
  have hOneLeBlockScaleProduct : (1 : ℝ) ≤ k * t := one_le_mul_of_one_le_of_one_le hCastLower hAlmostEverywhereCondition
  have hLocalComponentIdentity : (1 : ℝ) ≤ Y := le_trans (one_le_pow₀ hOneLeBlockScaleProduct) hY
  have hFirstIdentity : S * u = 1 := by rw [← hu]; exact mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 < u := by rw [← hu]; exact inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_right hS hu0.le]
  have hDerivedComparison : ∀ a b : ℕ, S ^ (b + a) * u ^ a = S ^ b := fun a b => by
    rw [pow_add, mul_assoc, ← mul_pow, hFirstIdentity, one_pow, mul_one]
  have hScaleMulInvSuccPow : ∀ b : ℕ, S * u ^ (b + 1) = u ^ b := fun b => by
    rw [pow_add, pow_one, mul_comm (u ^ b), ← mul_assoc, hFirstIdentity, one_mul]
  have hUniformUpperOrConvexity : ∀ m m' : ℕ, m ≤ m' → u ^ m' ≤ u ^ m := fun m m' h =>
    pow_le_pow_of_le_one hu0.le (by linarith) h
  have hc0 : 0 ≤ c := by linarith
  have hWitnessProperty : c ≤ S := (le_self_pow₀ (by linarith) (by norm_num : 10 ≠ 0)).trans hc
  have hSecondaryRatePos : c ^ 2 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 10)).trans hc
  have hBlockScaleNonneg : (0 : ℝ) ≤ k * t := by linarith
  have node_count_mul_scale_le_prime : S ^ 600 ≤ (k : ℝ) * t := by
    have e : S ^ 600 = S ^ 300 * S ^ 300 := by rw [← pow_add]
    rw [e]; exact mul_le_mul hk' ht' (by positivity) (by positivity)
  have hBlockScalePowLeRoot : ((k : ℝ) * t) ^ 300 ≤ r := by
    have e : (((k : ℝ) * t) ^ 300) ^ d ≤ Y := by rw [← pow_mul]; exact hY
    rw [scaleCutoff]
    calc ((k : ℝ) * t) ^ 300 = ((((k : ℝ) * t) ^ 300) ^ d) ^ ((d : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (pow_nonneg hBlockScaleNonneg _) hFieldDegreeNeZero).symm
      _ ≤ (Y : ℝ) ^ ((d : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg (pow_nonneg hBlockScaleNonneg _) _) e (by positivity)
  have hRootLeWindowOrMem : r ≤ Y := by
    rw [scaleCutoff]
    calc (Y : ℝ) ^ ((d : ℝ)⁻¹) ≤ (Y : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hLocalComponentIdentity (inv_le_one_of_one_le₀ hDenominatorCondition)
      _ = Y := Real.rpow_one _
  have hrd : r ^ d = Y := by rw [scaleCutoff]; exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hFieldDegreeNeZero
  have hr0 : 0 ≤ r := by rw [scaleCutoff]; positivity
  have hrk : (k : ℝ) ^ 4 * S ^ 1000 ≤ r := by
    have e1 : (k : ℝ) ^ 4 ≤ ((k : ℝ) * t) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) hAlmostEverywhereCondition) 4
    have e2 : S ^ 1000 ≤ ((k : ℝ) * t) ^ 296 :=
      calc S ^ 1000 ≤ S ^ (600 * 296) := pow_le_pow_right₀ hS1 (by norm_num)
        _ = (S ^ 600) ^ 296 := pow_mul S 600 296
        _ ≤ ((k : ℝ) * t) ^ 296 := pow_le_pow_left₀ (by positivity) node_count_mul_scale_le_prime 296
    calc (k : ℝ) ^ 4 * S ^ 1000 ≤ ((k : ℝ) * t) ^ 4 * ((k : ℝ) * t) ^ 296 :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = ((k : ℝ) * t) ^ 300 := by rw [← pow_add]
      _ ≤ r := hBlockScalePowLeRoot
  have hChosenExponent : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hCastLower (by norm_num)
  have hOneLeBlockCountPowFour : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hCastLower
  have hScaleLePowThousand : S ≤ S ^ 1000 := le_self_pow₀ hS1 (by norm_num)
  have hScalePowThousandLeRoot : S ^ 1000 ≤ r := le_trans (le_mul_of_one_le_left (by positivity) hOneLeBlockCountPowFour) hrk
  have hScalePowThousandLeWindow : S ^ 1000 ≤ Y := hScalePowThousandLeRoot.trans hRootLeWindowOrMem
  have hYStrict : (0 : ℝ) < Y := by linarith
  have hFixedFirst : 100 * (k : ℝ) ≤ Y := by
    have := mul_le_mul hChosenExponent (show (100 : ℝ) ≤ S ^ 1000 by linarith) (by norm_num) (by positivity)
    linarith
  have hh : (k : ℝ) ^ 4 * S ^ 800 ≤ r * u ^ 200 := by
    have e2 : S ^ 1000 * u ^ 200 = S ^ 800 := hDerivedComparison 200 800
    calc (k : ℝ) ^ 4 * S ^ 800 = (k : ℝ) ^ 4 * S ^ 1000 * u ^ 200 := by rw [mul_assoc, e2]
      _ ≤ r * u ^ 200 := mul_le_mul_of_nonneg_right hrk (pow_nonneg hu0.le 200)
  have hHundredLeScalePow : (100 : ℝ) ≤ S ^ 800 := le_trans hS (le_self_pow₀ hS1 (by norm_num))
  have hHundredMulFourthPowLe : (k : ℝ) ^ 4 * 100 ≤ (k : ℝ) ^ 4 * S ^ 800 :=
    mul_le_mul_of_nonneg_left hHundredLeScalePow (by positivity)
  have hScaledWindowGeHundred : (100 : ℝ) ≤ r * u ^ 200 := by linarith
  have hH : (H : ℝ) ≤ r * u ^ 200 := by
    rw [hEvaluationRewrite]; exact Nat.floor_le (mul_nonneg hr0 (pow_nonneg hu0.le _))
  have hParameterLowerBound : r * u ^ 200 < (H : ℝ) + 1 := by rw [hEvaluationRewrite]; exact Nat.lt_floor_add_one _
  have hSizeComparedToOne : (1 : ℝ) ≤ H := by linarith
  have hFourthPowerBudgetLeWidth : (k : ℝ) ^ 4 * S ^ 800 ≤ 2 * H := by linarith
  have hEntireProduct : (H : ℝ) ^ d ≤ Y * u ^ 200 :=
    calc (H : ℝ) ^ d ≤ (r * u ^ 200) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hH d
      _ = r ^ d * u ^ (200 * d) := by rw [mul_pow, ← pow_mul]
      _ = Y * u ^ (200 * d) := by rw [hrd]
      _ ≤ Y * u ^ 200 := mul_le_mul_of_nonneg_left (hUniformUpperOrConvexity 200 (200 * d) (by omega)) hYStrict.le
  have hHundredScaleCondition : u ^ 200 ≤ 1 / 100 := by
    have := hUniformUpperOrConvexity 1 200 (by norm_num); rw [pow_one] at this; linarith
  have val_table_size_le_pow : 1 ≤ H := by exact_mod_cast hSizeComparedToOne
  have two_mul_denom_lt_pow : k ≤ H := by rw [hEvaluationRewrite]; apply Nat.le_floor; linarith
  have first_block_card_le_two_pow_time : 2 * H ^ d + k + 1 ≤ P := by
    have hBaseSuccLePrime : Y + 1 ≤ P := hWindowBaseLtPrime
    have hCastBaseSuccLePrime : (Y : ℝ) + 1 ≤ P := by exact_mod_cast hBaseSuccLePrime
    have e1 := mul_le_mul_of_nonneg_left hHundredScaleCondition hYStrict.le
    exact_mod_cast (show 2 * (H : ℝ) ^ d + k + 1 ≤ P by linarith)
  have first_stage_work_le_setup_cost : 3 * c ^ 2 * (H : ℝ) ≤ r := by
    have e1 : c ^ 2 * (H : ℝ) ≤ S * (r * u ^ 200) := mul_le_mul hSecondaryRatePos hH (Nat.cast_nonneg _) hS0.le
    have e : S * u ^ 200 = u ^ 199 := hScaleMulInvSuccPow 199
    have e2 : S * (r * u ^ 200) = r * u ^ 199 := by rw [← e]; ring
    have hFirstDerivedBound : u ^ 199 ≤ 1 / 100 := by
      have := hUniformUpperOrConvexity 1 199 (by norm_num); rw [pow_one] at this; linarith
    have hSecondDerivedBound := mul_le_mul_of_nonneg_left hFirstDerivedBound hr0
    linarith
  have setup_cost_le_two_pow_time : 2 * c * r ≤ (Y : ℝ) ^ 2 := by
    have hDoubleScaleEstimate : 2 * S ≤ S ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hS0.le
    have hS2 : S ^ 2 ≤ S ^ 1000 := pow_le_pow_right₀ hS1 (by norm_num)
    have hDoubleFieldConstantLeWindow : 2 * c ≤ Y := by linarith
    calc 2 * c * r ≤ (Y : ℝ) * Y := mul_le_mul hDoubleFieldConstantLeWindow hRootLeWindowOrMem hr0 hYStrict.le
      _ = (Y : ℝ) ^ 2 := (sq _).symm
  have hHouseNormBoundLtPrime : (2 * c ^ 3 * (H : ℝ)) ^ d < P := by
    have hc3 : c ^ 3 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num : 3 ≤ 10)).trans hc
    have e0 : 0 ≤ 2 * c ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hc0 3)
    have e1 : 2 * c ^ 3 * (H : ℝ) ≤ 2 * c ^ 3 * (r * u ^ 200) := mul_le_mul_of_nonneg_left hH e0
    have e2 : 2 * c ^ 3 * (r * u ^ 200) = 2 * c ^ 3 * u ^ 200 * r := by ring
    have e : S * u ^ 200 = u ^ 199 := hScaleMulInvSuccPow 199
    have hFirstDerivedBound : 2 * c ^ 3 * u ^ 200 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hc3 (pow_nonneg hu0.le 200)
      have := hUniformUpperOrConvexity 1 199 (by norm_num); rw [pow_one] at this; linarith
    have hSecondDerivedBound : 0 ≤ 2 * c ^ 3 * u ^ 200 := mul_nonneg e0 (pow_nonneg hu0.le _)
    calc (2 * c ^ 3 * (H : ℝ)) ^ d ≤ (2 * c ^ 3 * u ^ 200 * r) ^ d :=
          pow_le_pow_left₀ (mul_nonneg e0 (Nat.cast_nonneg _)) (e1.trans e2.le) d
      _ = (2 * c ^ 3 * u ^ 200) ^ d * r ^ d := mul_pow _ _ _
      _ ≤ 1 * r ^ d := mul_le_mul_of_nonneg_right (pow_le_one₀ hSecondDerivedBound hFirstDerivedBound) (pow_nonneg hr0 _)
      _ = Y := by rw [one_mul, hrd]
      _ < P := by exact_mod_cast hWindowBaseLtPrime
  exact ⟨⟨val_table_size_le_pow, two_mul_denom_lt_pow, first_block_card_le_two_pow_time, first_stage_work_le_setup_cost, hHouseNormBoundLtPrime, setup_cost_le_two_pow_time⟩, hSizeComparedToOne, hFourthPowerBudgetLeWidth, by linarith, hr0, hScalePowThousandLeWindow⟩

/-- Bounds the combined mismatch by an inverse power and its entropy radius by four times a smaller inverse power. -/
theorem mismatch_and_entropy_radius_bounds {S u c τ η x₀ x₁ l : ℝ} {d : ℕ} (hS : 100 ≤ S) (hu : S⁻¹ = u) (hc : c ^ 10 ≤ S)
    (hc1 : 100 ≤ c) (hd : (d : ℝ) ≤ c) (hFirstComponentCondition : 0 ≤ x₀) (h0 : x₀ ≤ u ^ 1000) (hAuxiliaryNumericBound : 0 ≤ x₁)
    (h1 : x₁ ≤ u ^ 1000) (hl : l ≤ S / 2) (hCombinedMismatchFormula : τ = 4 * x₀ + 4 * d * (8 * c ^ 7 * u ^ 200 + x₁))
    (eη : η = 2 * Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * (2 * l + 2))) :
    0 ≤ τ ∧ τ ≤ u ^ 190 ∧ η ≤ 4 * u ^ 73 := by
  have hS0 : 0 < S := by linarith
  have hFirstIdentity : S * u = 1 := by rw [← hu]; exact mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 < u := by rw [← hu]; exact inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_right hS hu0.le]
  have key : ∀ a b : ℕ, S ^ a * u ^ (b + a) = u ^ b := fun a b => by
    rw [pow_add, mul_comm (u ^ b), ← mul_assoc, ← mul_pow, hFirstIdentity, one_pow, one_mul]
  have hScaleMulInvSuccPow : ∀ b : ℕ, S * u ^ (b + 1) = u ^ b := fun b => by
    have := key 1 b; rwa [pow_one] at this
  have hUniformUpperOrConvexity : ∀ m m' : ℕ, m ≤ m' → u ^ m' ≤ u ^ m := fun m m' h =>
    pow_le_pow_of_le_one hu0.le (by linarith) h
  have hMappedStepMeasurable : ∀ m e : ℕ, u ^ (m + e) ≤ u ^ m * (1 / 100) ^ e := fun m e => by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 e) (pow_nonneg hu0.le m)
  have hc0 : 0 ≤ c := by linarith
  have hWitnessProperty : c ≤ S := (le_self_pow₀ (by linarith) (by norm_num : 10 ≠ 0)).trans hc
  have hFieldConstantPowSevenLe : c ^ 7 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num : 7 ≤ 10)).trans hc
  have hBasisSizeLeScale : (d : ℝ) ≤ S := hd.trans hWitnessProperty
  have hQuantityNonneg : 0 ≤ 8 * c ^ 7 * u ^ 200 + x₁ :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hc0 7)) (pow_nonneg hu0.le 200)) hAuxiliaryNumericBound
  have hWeightNonneg : 0 ≤ τ := by
    rw [hCombinedMismatchFormula]; exact add_nonneg (by linarith) (mul_nonneg (by positivity) hQuantityNonneg)
  have hτ : τ ≤ 40 * u ^ 198 := by
    rw [hCombinedMismatchFormula]
    have e1 : c ^ 7 * u ^ 200 ≤ S * u ^ 200 := mul_le_mul_of_nonneg_right hFieldConstantPowSevenLe (pow_nonneg hu0.le _)
    have hX : 8 * c ^ 7 * u ^ 200 + x₁ ≤ 8 * S * u ^ 200 + u ^ 1000 := by linarith
    have h4 := mul_le_mul (show 4 * (d : ℝ) ≤ 4 * S by linarith) hX hQuantityNonneg (by linarith)
    have e2 : 4 * S * (8 * S * u ^ 200 + u ^ 1000) = 32 * (S ^ 2 * u ^ 200) + 4 * (S * u ^ 1000) := by
      ring
    have hFirstDerivedBound : S ^ 2 * u ^ 200 = u ^ 198 := key 2 198
    have hSecondDerivedBound : S * u ^ 1000 = u ^ 999 := hScaleMulInvSuccPow 999
    have hOutputRelation := hUniformUpperOrConvexity 198 999 (by norm_num)
    have hBasisOrProductIdentity := hUniformUpperOrConvexity 198 1000 (by norm_num)
    linarith
  have hMismatchLeInvPow196 : τ ≤ u ^ 196 := by
    have e : u ^ 198 ≤ u ^ 196 * (1 / 100) ^ 2 := hMappedStepMeasurable 196 2; have := pow_pos hu0 196
    linarith
  have hMismatchLeInvPow190 : τ ≤ u ^ 190 := by
    have e : u ^ 198 ≤ u ^ 190 * (1 / 100) ^ 8 := hMappedStepMeasurable 190 8; have := pow_pos hu0 190
    linarith
  have hrp : τ ^ ((3 : ℝ) / 4) ≤ u ^ 147 := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (u ^ 196) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow hWeightNonneg hMismatchLeInvPow196 (by norm_num)
      _ = u ^ 147 := by
          rw [show u ^ 196 = (u ^ 49) ^ 4 by ring, ← Real.rpow_natCast (u ^ 49) 4,
            ← Real.rpow_mul (by positivity)]
          norm_num
          ring
  refine ⟨hWeightNonneg, hMismatchLeInvPow190, ?_⟩
  rw [eη]
  have hs : Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * (2 * l + 2)) ≤ 2 * u ^ 73 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by have := pow_pos hu0 73; linarith, ?_⟩
    have e1 : τ * (2 * l + 2) ≤ u ^ 196 * (S + 2) :=
      calc _ ≤ τ * (S + 2) := mul_le_mul_of_nonneg_left (by linarith) hWeightNonneg
        _ ≤ u ^ 196 * (S + 2) := mul_le_mul_of_nonneg_right hMismatchLeInvPow196 (by linarith)
    have e2 : S * u ^ 196 = u ^ 195 := hScaleMulInvSuccPow 195
    have hFirstDerivedBound := hUniformUpperOrConvexity 148 195 (by norm_num)
    have hSecondDerivedBound := hUniformUpperOrConvexity 148 196 (by norm_num)
    have hOutputRelation : u ^ 148 ≤ u ^ 147 * (1 / 100) ^ 1 := hMappedStepMeasurable 147 1
    have hBasisOrProductIdentity := hUniformUpperOrConvexity 146 147 (by norm_num)
    have hScaledProductBound : (2 * u ^ 73) ^ 2 = 4 * u ^ 146 := by ring
    rw [hScaledProductBound]
    linarith
  linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FieldWindowNumericBounds
end
end
end
