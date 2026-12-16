module

public import PolynomialFiltration.SectionUltralimits
public import Filtration.Valued.SlopeMeasures
public import PolynomialFiltration.DivisorGeneration
import Filtration.Valued.StepComparisons

/-! Controls cell specialization and completes finite-degree projective families under uniform approximation. -/

@[expose] public section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace PolynomialFiltrations
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}
namespace GradedLeadingTerms
open SubspaceSystem SubspaceSystem.Sub RankedSubspaceSystem

/-- The linear map sends each step of both source filtrations into the corresponding step of the target filtrations. -/
def PreservesCellSteps (p : M.W →ₗ[K] M.W) (c c' : IntegralOppositePair M) :=
  (∀ m, ∀ w ∈ (integerStep c.z m).unitSubmodule, p w ∈ (integerStep c'.z m).unitSubmodule) ∧ ∀ m, ∀ w ∈ (integerStep c.z' m).unitSubmodule, p w ∈ (integerStep c'.z' m).unitSubmodule

theorem PreservesCellSteps.swap {p : M.W →ₗ[K] M.W} {c c' : IntegralOppositePair M} (h : PreservesCellSteps p c c') : PreservesCellSteps p (swap c) (swap c') :=
    ⟨h.2, h.1⟩

private theorem rank_sub_inf_le_rank_sub_inf_of_le_sup {ι} [Fintype ι] {U X Y : M.Sub ι} (h : U ≤ X ⊔ Y) :
    subspaceRank U - subspaceRank (U ⊓ X) ≤ subspaceRank Y - subspaceRank (X ⊓ Y) := by
  have := subspace_rank_modular U X; have := subspace_rank_modular X Y
  have := strictMono_subspace_rank.monotone (sup_le h (le_sup_left : X ≤ X ⊔ Y))
  linarith

private theorem rank_inf_sub_rank_inf_le {ι} [Fintype ι] J {X Y : M.Sub ι} (h : Y ≤ X) :
    subspaceRank (J ⊓ X) - subspaceRank (J ⊓ Y) ≤ subspaceRank X - subspaceRank Y := by
  have := rank_sub_inf_le_rank_sub_inf_of_le_sup (U := J ⊓ X) (X := Y) (Y := X) (inf_le_right.trans le_sup_right)
  rwa [inf_assoc, inf_eq_right.2 h, inf_eq_left.2 h] at this

section Projection
variable {p : M.W →ₗ[K] M.W} {B : M.Sub Unit} (ker : ∀ w, w ∈ B.unitSubmodule ↔ p w = 0) (cellGradeComplement : ∀ w, w - p w ∈ B.unitSubmodule)
  {c c' : IntegralOppositePair M} (h : PreservesCellSteps p c c') (h' : PreservesCellSteps p c' c')

include h in
private theorem map_cell_proj_eq_proj_map (m : ℤ) (w : M.W) : p (uniformEventProb c m w) = uniformEventProb c' m (p w) := by
  have hc := fun l ↦
    grade_component_eq_self_of_mem (h.1 l _ (grade_component_mem_step c l w)) (h.2 (-l) _ (grade_component_mem_opposite c l w))
  conv_rhs => rw [← sum_fiber_dens_eq_one c w]
  simp only [map_sum]
  rw [Finset.sum_eq_single m (fun l _ hl ↦ by rw [← hc l, grade_component_other_eq_zero c' hl.symm]) fun hm ↦ ?_]
  · exact (hc m).symm
  · simp only [Finset.mem_Icc, not_and_or, not_le] at hm
    rcases hm with hm | hm <;> simp [component_eq_zero_below_radius, component_eq_zero_above_radius, hm]

include ker cellGradeComplement h h' in
private theorem cell_retract_le_of_ker_le {V : M.Sub Unit} (hV : B ≤ V) : c.localAssociatedGradedSubspace Unit V ≤ c'.localAssociatedGradedSubspace Unit V := by
  have hB := le_of_unit_submodule_le fun b hb ↦ by
    rw [← sum_fiber_dens_eq_one c' b]
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    have hComponentBound : uniformEventProb c' m b ∈ B.unitSubmodule := (ker _).2 (by rw [map_cell_proj_eq_proj_map h', (ker b).1 hb, map_zero])
    simpa only [grade_component_idempotent] using component_mem_graded_subspace (unit_submodule_mono hV hComponentBound) (grade_component_mem_step c' m b)
  have hMapsIntoSubspace : ∀ a ∈ V.unitSubmodule, p a ∈ V.unitSubmodule := fun a ha ↦ by simpa using sub_mem ha (unit_submodule_mono hV (cellGradeComplement a))
  rw [graded_subspace_eq_iSup c V]
  refine iSup_le fun m ↦ le_of_unit_submodule_le fun w hw ↦ ?_
  obtain ⟨hw1, hCompanionIdentity⟩ := mem_unit_inf_iff.1 hw
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_unit_sup_iff_exists_add.1 hw1
  obtain ⟨hComponentMembership, ham⟩ := mem_unit_inf_iff.1 ha
  have hCombinedMembership := add_mem ham (unit_submodule_mono (integer_step_antitone c.z (by omega)) hb)
  have e : a + b = uniformEventProb c m a := by
    rw [← grade_component_eq_self_of_mem hCombinedMembership hCompanionIdentity, map_add, (mem_step_iff_lower_components_zero.1 hb) m (by omega), add_zero]
  rw [e, ← sub_add_cancel (uniformEventProb c m a) (p (uniformEventProb c m a))]
  refine add_mem (unit_submodule_mono hB (cellGradeComplement _)) ?_
  rw [map_cell_proj_eq_proj_map h]
  exact component_mem_graded_subspace (hMapsIntoSubspace a hComponentMembership) (h.1 m a ham)

variable {n : ℕ} {N : ℤ}

include cellGradeComplement h in
private theorem rank_cell_leading_piece (m : ℤ) :
    subspaceRank (integerStep c.z (m + 1) ⊓ integerStep c'.z m) - subspaceRank (integerStep c.z (m + 1) ⊓ integerStep c'.z (m + 1)) ≤
      subspaceRank (integerStep c'.z m ⊓ B) - subspaceRank (integerStep c'.z (m + 1) ⊓ B) := by
  have hs : integerStep c'.z (m + 1) ≤ integerStep c'.z m := integer_step_antitone c'.z (by omega)
  have := rank_sub_inf_le_rank_sub_inf_of_le_sup (U := integerStep c.z (m + 1) ⊓ integerStep c'.z m) (X := integerStep c'.z (m + 1)) (Y := integerStep c'.z m ⊓ B)
    (le_of_unit_submodule_le fun w hw ↦ mem_unit_sup_iff_exists_sub.2 ⟨p w, h.1 (m + 1) w (mem_unit_inf_iff.1 hw).1,
      mem_unit_inf_iff.2 ⟨sub_mem (mem_unit_inf_iff.1 hw).2
        (unit_submodule_mono hs (h.1 (m + 1) w (mem_unit_inf_iff.1 hw).1)), cellGradeComplement w⟩⟩)
  rwa [inf_assoc, inf_eq_right.2 hs, ← inf_assoc, inf_eq_left.2 hs] at this

open Finset in
include cellGradeComplement h in
private theorem rank_common_cell_filtration_bound : subspaceRank (truncateAtLevel (fun m ↦ integerStep c.z m ⊓ integerStep c'.z m) n N ⊓ truncateAtLevel (integerStep c.z) n (N + 1)) -
    subspaceRank (truncateAtLevel (fun m ↦ integerStep c.z m ⊓ integerStep c'.z m) n (N + 1)) ≤ subspaceRank B := by
  let f : ℕ → ℝ := fun i ↦ subspaceRank (integerStep c'.z (N + 1 - i) ⊓ B)
  have key : ∀ i : ℕ, subspaceRank (integerStep c.z (N - i) ⊓ integerStep c'.z (N - i) ⊓ integerStep c.z (N + 1 - i)) -
      subspaceRank (integerStep c.z (N + 1 - i) ⊓ integerStep c'.z (N + 1 - i)) ≤ f (i + 1) - f i := fun i ↦ by
    have e : N + 1 - (i : ℤ) = N - i + 1 := by ring
    have e' : N + 1 - ((i + 1 : ℕ) : ℤ) = N - i := by push_cast; ring
    simp only [f, e, e', inf_right_comm _ (integerStep c'.z _),
      inf_eq_right.2 (integer_step_antitone c.z (by omega : N - i ≤ N - i + 1))]
    linarith [rank_cell_leading_piece cellGradeComplement h (N - i)]
  simp only [truncateAtLevel, coordinate_product_inf, rank_coordinate_product_eq_sum, ← sum_sub_distrib]
  calc _ ≤ ∑ i : Fin n, (f (i + 1) - f i) := sum_le_sum fun i _ ↦ key i
    _ = f n - f 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ f (i + 1) - f i), sum_range_sub]
    _ ≤ subspaceRank B :=
      (sub_le_self _ ENNReal.toReal_nonneg).trans (strictMono_subspace_rank.monotone inf_le_right)

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedGradedFamily M)

include hg ker cellGradeComplement h h' in
/-- The directed rank defect between the specializations is at most twice the rank of the projection kernel. -/
private theorem specialization_rel_le_two_mul_rank : ContinuousValuedLattice.rel (𝔟.gradedJetEvaluation g c) (𝔟.gradedJetEvaluation g c') ≤ 2 * subspaceRank B := by
  obtain ⟨R, hR, hR'⟩ : ∃ R : ℕ, c.R ≤ R ∧ c'.R ≤ R := ⟨_, le_max_left _ _, le_max_right _ _⟩
  set E := rowBasisProductSubspace 𝔟 (fun m ↦ integerStep c.z m ⊓ integerStep c'.z m) g (2 * R + 1) R with hEd
  have hE : E ≤ truncateAtLevel (integerStep c.z) (2 * R + 1) R :=
    (filtered_jets_le_step_window 𝔟 _).trans (step_window_mono fun _ ↦ inf_le_left)
  have hlg : 𝔟.endomorphismRank - subspaceRank (lead c (2 * R + 1) R E) ≤ subspaceRank B := by
    have hΓ : Antitone fun m ↦ integerStep c.z m ⊓ integerStep c'.z m := fun a b hab ↦
      inf_le_inf (integer_step_antitone _ hab) (integer_step_antitone _ hab)
    have e := rank_filtered_jets_sub_eq_fiber_rank 𝔟 (fun m ↦ integerStep c.z m ⊓ integerStep c'.z m) hg (n := 2 * R) (N := R)
      (by simp only [integer_step_eq_bot_of_radius_lt c.int (by omega : (c.R : ℤ) < R + 1), bot_inf_eq])
      (by simp only [integer_step_eq_top_of_le_neg_radius c.int (by omega : (R : ℤ) - (2 * R : ℕ) ≤ -c.R),
        integer_step_eq_top_of_le_neg_radius c'.int (by omega : (R : ℤ) - (2 * R : ℕ) ≤ -c'.R), inf_top_eq])
    have := rank_inf_sub_rank_inf_le (𝔟.jetFiber g (2 * R + 1))
      (le_inf (step_window_succ_le hΓ (2 * R + 1) R) (step_window_mono (s' := integerStep c.z) fun _ ↦ inf_le_left))
    have := rank_common_cell_filtration_bound cellGradeComplement h (n := 2 * R + 1) (N := R)
    rw [rank_lead_eq_rank_sub hE, hEd]
    simp only [rowBasisProductSubspace, inf_assoc] at e this ⊢
    linarith
  rw [← rank_leading_fiber 𝔟 hg c] at hlg
  have hPointwiseCompatibility : E ≤ truncateAtLevel (integerStep c'.z) (2 * R + 1) R :=
    (filtered_jets_le_step_window 𝔟 _).trans (step_window_mono fun _ ↦ inf_le_right)
  have hG : lead c (2 * R + 1) R E ≤ leadingFiber 𝔟 g c :=
    (lead_subspace_mono (inf_le_inf_left _ (step_window_mono fun _ ↦ inf_le_left))).trans_eq (lead_eq_leading_fiber_of_bounds 𝔟 hg (by omega) (by omega))
  have hG' : lead c' (2 * R + 1) R E ≤ leadingFiber 𝔟 g c' :=
    (lead_subspace_mono (inf_le_inf_left _ (step_window_mono fun _ ↦ inf_le_right))).trans_eq (lead_eq_leading_fiber_of_bounds 𝔟 hg (by omega) (by omega))
  replace hG' : lead c (2 * R + 1) R E ≤ leadingFiber 𝔟 g c' ⊔ B := (le_of_unit_submodule_le fun w hw ↦ by
    obtain ⟨x, hx, rfl⟩ := (mem_lead_iff_exists_leading_sum hE).1 hw
    refine mem_unit_sup_iff_exists_sub.2 ⟨leadingSum c' _ _ x, (mem_lead_iff_exists_leading_sum hPointwiseCompatibility).2 ⟨x, hx, rfl⟩, ?_⟩
    rw [leadingSum, leadingSum, ← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun i _ ↦ (ker _).2 (by rw [map_sub, map_cell_proj_eq_proj_map h, map_cell_proj_eq_proj_map h', sub_self])).trans (sup_le_sup_right hG' B)
  rw [cell_specialization_eq_swapped_retract, cell_specialization_eq_swapped_retract]
  have hY := ((swap c).associated_graded_monotone Unit hG').trans
    (cell_retract_le_of_ker_le ker cellGradeComplement h.swap h'.swap le_sup_right)
  have h1 := rank_inf_sub_rank_inf_le ((swap c).localAssociatedGradedSubspace Unit (leadingFiber 𝔟 g c)) ((swap c').associated_graded_monotone Unit
    (le_sup_left : leadingFiber 𝔟 g c' ≤ leadingFiber 𝔟 g c' ⊔ B))
  have h2 := strictMono_subspace_rank.monotone (le_inf ((swap c).associated_graded_monotone Unit hG) hY)
  have h3 := subspace_rank_modular (leadingFiber 𝔟 g c') B
  have h4 : 0 ≤ subspaceRank (leadingFiber 𝔟 g c' ⊓ B) := ENNReal.toReal_nonneg
  simp only [IntegralOppositePair.associated_graded_rank_eq] at h1 h2
  rw [ContinuousValuedLattice.rel, lattice_val_eq_subspace_rank, lattice_val_eq_subspace_rank, IntegralOppositePair.associated_graded_rank_eq]
  linarith

end Projection

end GradedLeadingTerms

/-- A subspace splits over two summands when it is the join of its intersections with them. -/
def IsSplitBy (A B S : M.Sub Unit) := S = (S ⊓ A) ⊔ (S ⊓ B)

namespace SaturatedGradedFamily
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedGradedFamily M) (c : IntegralOppositePair M)
include hg
theorem rank_cell_specialization : RankedSubspaceSystem.subspaceRank (𝔟.gradedJetEvaluation g c) = 𝔟.endomorphismRank := GradedLeadingTerms.rank_cell_specialization hg 𝔟 c
omit hg in
theorem cell_specialization_mono {𝔟 upperGradedFamily : SaturatedGradedFamily M} (h : 𝔟 ≤ upperGradedFamily) : 𝔟.gradedJetEvaluation g c ≤ upperGradedFamily.gradedJetEvaluation g c :=
  GradedLeadingTerms.cell_specialization_mono h g c
theorem cell_specialization_const S : (const S).gradedJetEvaluation g c = c.localAssociatedGradedSubspace Unit S :=
  GradedLeadingTerms.cell_specialization_const hg c S
theorem cell_specialization_compatible : ValuedFiltration.IsSplitElement c.z c.z' (𝔟.gradedJetEvaluation g c) := GradedLeadingTerms.cell_specialization_compatible 𝔟 g c
/-- Proportional projective coordinates and opposite shifts of the cell filtrations preserve specialization. -/
theorem cell_specialization_congr {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K} (h : g' 0 = a • g 0) (c' : IntegralOppositePair M)
    (m : ℤ) (hz : c'.z = c.z.translateLevels m) (hz' : c'.z' = c.z'.translateLevels (-m)) :
    𝔟.gradedJetEvaluation g' c' = 𝔟.gradedJetEvaluation g c :=
  (GradedLeadingTerms.specialization_eq_of_first_row_smul hg hg' h 𝔟 c').trans (GradedLeadingTerms.cell_specialization_eq_of_shifts hz hz' hg 𝔟)
/-- Specialization is equivariant under projective changes of coordinates. -/
theorem cell_specialization_gl_equivariant γ : (𝔟.changeProjectiveCoordinates γ).gradedJetEvaluation (g * γ) c = 𝔟.gradedJetEvaluation g c := by
  simp only [gradedJetEvaluation, shiftedMeet, change_coordinates_jet_fiber]
open RankedSubspaceSystem in
theorem cell_specialization_hom {N} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
    (hφ : ∀ A : M.Sub Unit, subspaceRank (M := N) (φ.app Unit A) = subspaceRank A) c'
    (hz : c'.z = mapFiltration φ hφ c.z) (hz' : c'.z' = mapFiltration φ hφ c.z') :
    (𝔟.hom φ).gradedJetEvaluation g c' = φ.app Unit (𝔟.gradedJetEvaluation g c) :=
  GradedLeadingTerms.cell_specialization_hom φ hg 𝔟 c hφ c' hz hz'
omit hg in
theorem cell_specialization_pull Λ s :
    (𝔟.pull Λ).gradedJetEvaluation (projectiveChartMatrix s) (c.smul Λ.q) = 𝔟.gradedJetEvaluation (projectiveChartMatrix (Λ.up 1 s)) c :=
  GradedLeadingTerms.cell_specialization_pull 𝔟 c Λ s
theorem pairing_sub_le_cell_specialization y :
    𝔟.asymptoticJetPairing g y - 𝔟.asymptoticJetPairing g c.z ≤ conePairing (ValuedFiltration.unitStep (𝔟.gradedJetEvaluation g c)) (c.inducedRankedMorphism.actOnFiltration2 y ⊞₂ c.z') :=
  GradedLeadingTerms.pairing_sub_le_cell_specialization hg 𝔟 c y
theorem specialization_dist_le_four_mul_rank (c' : IntegralOppositePair M) {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, IsSplitBy A B (c.z.step a) ∧ IsSplitBy A B (c.z'.step a) ∧ IsSplitBy A B (c'.z.step a) ∧
      IsSplitBy A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    ContinuousValuedLattice.valuationDistance (𝔟.gradedJetEvaluation g c) (𝔟.gradedJetEvaluation g c') ≤ 4 * RankedSubspaceSystem.subspaceRank B := by
  open SubspaceSystem.Sub GradedLeadingTerms in
  obtain ⟨p, hp, ker, hB⟩ : ∃ p : M.W →ₗ[K] M.W, (∀ a ∈ A.unitSubmodule, p a = a) ∧
      (∀ w, w ∈ B.unitSubmodule ↔ p w = 0) ∧ ∀ w, w - p w ∈ B.unitSubmodule := by
    have hc : IsCompl A.1 B.1 := ⟨disjoint_iff.2 (congrArg Subtype.val hAB.inf_eq_bot), codisjoint_iff.2 (congrArg Subtype.val hAB.sup_eq_top)⟩
    exact ⟨LinearMap.proj () ∘ₗ A.1.projection B.1 hc ∘ₗ LinearMap.pi fun _ ↦ LinearMap.id,
      fun a ha ↦ congrFun (A.1.projection_apply_of_mem_left hc (x := fun _ ↦ a) ha) (),
      fun w ↦ (A.1.projection_apply_eq_zero_iff hc (x := fun _ ↦ w)).symm.trans ⟨fun h0 ↦ congrFun h0 (), fun h0 ↦ funext fun _ ↦ h0⟩,
      fun w ↦ mem_iff_apply_unit_mem.1 (A.1.sub_projection_mem hc (fun _ ↦ w))⟩
  have key {S} (hS : IsSplitBy A B S) {S'} (hS' : S ⊓ A ≤ S') w (hw : w ∈ S.unitSubmodule) : p w ∈ S'.unitSubmodule := by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_unit_sup_iff_exists_add.1 (hS ▸ hw)
    rw [map_add, (ker b).1 (mem_unit_inf_iff.1 hb).2, add_zero, hp a (mem_unit_inf_iff.1 ha).2]
    exact unit_submodule_mono hS' ha
  have := specialization_rel_le_two_mul_rank ker hB
    ⟨fun m ↦ key (hs m).1 ((he m).1.le.trans inf_le_left), fun m ↦ key (hs m).2.1 ((he m).2.le.trans inf_le_left)⟩
    ⟨fun m ↦ key (hs m).2.2.1 inf_le_left, fun m ↦ key (hs m).2.2.2 inf_le_left⟩ hg 𝔟
  have := specialization_rel_le_two_mul_rank ker hB
    ⟨fun m ↦ key (hs m).2.2.1 ((he m).1.ge.trans inf_le_left), fun m ↦ key (hs m).2.2.2 ((he m).2.ge.trans inf_le_left)⟩
    ⟨fun m ↦ key (hs m).1 inf_le_left, fun m ↦ key (hs m).2.1 inf_le_left⟩ hg 𝔟
  linarith [ContinuousValuedLattice.valuation_distance_eq_rel_add_rel (𝔟.gradedJetEvaluation g c) (𝔟.gradedJetEvaluation g c')]
end SaturatedGradedFamily

open GradedLeadingTerms in
/-- Specializing each step of a finite family filtration yields the steps of a filtration. -/
theorem FiniteGradedFamilyFiltration.is_filtration_cell_specialization (b : FiniteGradedFamilyFiltration M) {g} (hg : g.det ≠ 0) c :
    IsValuedFiltration fun a ↦ (b.step a).gradedJetEvaluation g c :=
  b.is_filtration_of_monotone_family_image (fun 𝔟 ↦ 𝔟.gradedJetEvaluation g c) (fun _ _ h ↦ cell_specialization_mono h g c)
    ((cell_specialization_const hg c ⊤).trans (c.associated_graded_top Unit))
    ((cell_specialization_const hg c ⊥).trans (c.associated_graded_bot Unit))
def FiniteGradedFamilyFiltration.gradedJetEvaluation (b : FiniteGradedFamilyFiltration M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (c : IntegralOppositePair M) : M.F :=
  (b.is_filtration_cell_specialization hg c).actOnFiltration2
end PolynomialFiltrations
namespace PolynomialFiltrations
variable {K : Type} [Field K] (Λ : IsAdmissibleReindexing K) {M : RankedSubspaceSystem.{0} K}

def SaturatedGradedFamily.at (𝔟 : SaturatedGradedFamily M) (Λ : IsAdmissibleReindexing K) (f : ℕ) : OnePoint K → M.Sub Unit :=
  fun s ↦ 𝔟.evaluationFiber (toRealCoordinates (Λ.inverseIterate f s))
def IsReductionCompatible (x : OnePoint K → M.Sub Unit) (f : ℕ) (𝔟 : SaturatedGradedFamily M) ε :=
  𝔟.HasBoundedDegreeDefect ∧ ∀ s, ContinuousValuedLattice.valuationDistance (x s) (𝔟.at Λ f s) ≤ ε
/-- A family is uniformly approximable when finite-degree level families approximate it to every positive tolerance. -/
def IsUniformlyApproximable (x : OnePoint K → M.Sub Unit) : Prop := ∀ ε > 0, ∃ f 𝔟, IsReductionCompatible Λ x f 𝔟 ε
/-- A projective family of subspaces that is uniformly approximable by finite-degree level families. -/
def CompletedSubspaceFamily (Λ : IsAdmissibleReindexing K) (M : RankedSubspaceSystem.{0} K) := {x : OnePoint K → M.Sub Unit // IsUniformlyApproximable Λ x}

namespace CompletedSubspaceFamily
variable {Λ}
instance : PartialOrder (CompletedSubspaceFamily Λ M) := Subtype.partialOrder _
@[ext] theorem ext {x y : CompletedSubspaceFamily Λ M} (h : ∀ s, x.1 s = y.1 s) : x = y :=
  Subtype.ext (funext h)
theorem is_approximable_family_at_level {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) f : IsUniformlyApproximable Λ (𝔟.at Λ f) :=
  fun _ hε ↦ ⟨f, 𝔟, h, fun s ↦ (ContinuousValuedLattice.valuation_distance_self _).trans_le hε.le⟩
def gen (Λ : IsAdmissibleReindexing K) (f : ℕ) (𝔟 : SaturatedGradedFamily M) (h : 𝔟.HasBoundedDegreeDefect) : CompletedSubspaceFamily Λ M := ⟨_, is_approximable_family_at_level h f⟩
def endomorphismRank (x : CompletedSubspaceFamily Λ M) : ℝ := RankedSubspaceSystem.subspaceRank (x.1 OnePoint.infty)
def degreeDefect (x : CompletedSubspaceFamily Λ M) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), ⨅ (f : ℕ) (𝔟 : SaturatedGradedFamily M) (_ : IsReductionCompatible Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.degreeDefect / Λ.Q f)
/-- Evaluates the local pairing at the inverse-twisted point and divides by the level scale after scaling the test filtration. -/
def _root_.Shukta.PolynomialFiltrations.SaturatedGradedFamily.normalizedLevelPairing (𝔟 : SaturatedGradedFamily M) (Λ : IsAdmissibleReindexing K) (f : ℕ) s z :=
  𝔟.asymptoticJetPairing (projectiveChartMatrix (Λ.inverseIterate f s)) (Λ.Q f • z) / Λ.Q f
end CompletedSubspaceFamily
end PolynomialFiltrations
namespace PolynomialFiltrations
variable {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}
namespace CompletedFamilyLattice
open ContinuousValuedLattice
private theorem projective_coordinates_ne_zero (s : OnePoint K) : toRealCoordinates s ≠ 0 := by
  induction s using OnePoint.rec <;> simp [toRealCoordinates]

theorem eval_pull_succ_eq (𝔟 : SaturatedGradedFamily M) (f : ℕ) : (𝔟.pull Λ).at Λ (f + 1) = 𝔟.at Λ f := by
  funext s
  simp only [SaturatedGradedFamily.at]
  rw [𝔟.frobenius_pull_evaluation_fiber Λ _ (projective_coordinates_ne_zero _)]
  congr 1
  induction s using OnePoint.rec <;>
    simp [toRealCoordinates, IsAdmissibleReindexing.inverseIterate, -Function.iterate_succ, Function.iterate_succ_apply']

theorem exists_level_approx_of_level_le {x : OnePoint K → M.Sub Unit} {f g} {𝔟 : SaturatedGradedFamily M} {ε} (h : IsReductionCompatible Λ x f 𝔟 ε)
    (hfg : f ≤ g) : ∃ 𝔠, IsReductionCompatible Λ x g 𝔠 ε := by
  induction g, hfg using Nat.le_induction with
  | base => exact ⟨𝔟, h⟩
  | succ g _ ih =>
    obtain ⟨𝔠, h⟩ := ih
    exact ⟨_, (𝔠.frobenius_pull_degree_defect Λ).2.1.2 h.1, fun s ↦ by rw [eval_pull_succ_eq]; exact h.2 s⟩

theorem exists_common_level_approximations (x y : CompletedSubspaceFamily Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ f 𝔞 𝔟, IsReductionCompatible Λ x.1 f 𝔞 ε ∧ IsReductionCompatible Λ y.1 f 𝔟 ε := by
  obtain ⟨⟨f, 𝔞, ha⟩, g, 𝔟, hb⟩ := And.intro (x.2 ε hε) (y.2 ε hε)
  obtain ⟨⟨𝔞, ha⟩, 𝔟, hb⟩ := And.intro (exists_level_approx_of_level_le ha (le_max_left f g)) (exists_level_approx_of_level_le hb (le_max_right f g))
  exact ⟨_, 𝔞, 𝔟, ha, hb⟩

theorem val_level_eval_eq_level_rank (𝔟 : SaturatedGradedFamily M) f s : val (𝔟.at Λ f s) = 𝔟.endomorphismRank := 𝔟.rank_evaluation_fiber_eq_asymptotic (projective_coordinates_ne_zero _)

theorem val_eval_eq_family_val (x : CompletedSubspaceFamily Λ M) (s : OnePoint K) : val (x.1 s) = x.endomorphismRank := by
  show val (x.1 s) = val (x.1 .infty)
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨f, 𝔟, h⟩ := x.2 (ε / 2) (half_pos hε)
  have h1 := abs_le.1 ((abs_val_sub_val_le_valuation_distance (x.1 s) _).trans (h.2 s))
  have h2 := abs_le.1 ((abs_val_sub_val_le_valuation_distance (x.1 .infty) _).trans (h.2 .infty))
  rw [val_level_eval_eq_level_rank] at h1 h2
  exact (Real.dist_eq _ _).le.trans (abs_le.2 ⟨by linarith, by linarith⟩)

theorem is_approximable_of_uniform_limits {g : OnePoint K → M.Sub Unit} (h : ∀ ε > 0, ∃ c : CompletedSubspaceFamily Λ M, ∀ s, valuationDistance (g s) (c.1 s) ≤ ε) :
    IsUniformlyApproximable Λ g := fun ε hε ↦ by
  obtain ⟨c, hc⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨f, 𝔟, h⟩ := c.2 (ε / 2) (half_pos hε)
  exact ⟨f, 𝔟, h.1, fun s ↦ (valuation_distance_triangle _ (c.1 s) _).trans (by linarith [hc s, h.2 s])⟩

theorem is_approximable_of_rank_dist_limit {g : OnePoint K → M.Sub Unit} {a : ℕ → CompletedSubspaceFamily Λ M}
    (lim : ∀ s, Tendsto (fun n ↦ (a n).endomorphismRank) atTop (𝓝 (val (g s)))) (h : ∀ n s, (a n).1 s ≤ g s ∨ g s ≤ (a n).1 s) :
    IsUniformlyApproximable Λ g := by
  refine is_approximable_of_uniform_limits fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := ((lim .infty).eventually (Metric.ball_mem_nhds _ hε)).exists
  rw [Real.dist_eq, abs_lt] at hn
  refine ⟨a n, fun s ↦ ?_⟩
  have := tendsto_nhds_unique (lim s) (lim .infty)
  rcases h n s with h' | h' <;> simp [valuationDistance, h'] <;> linarith [val_eval_eq_family_val (a n) s]

theorem exists_family_limit_of_dist_le (c : ℕ → CompletedSubspaceFamily Λ M) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ m n s, valuationDistance ((c m).1 s) ((c n).1 s) ≤ δ m + δ n) :
    ∃ b : CompletedSubspaceFamily Λ M, ∀ n s, valuationDistance (b.1 s) ((c n).1 s) ≤ δ n := by
  have hC : ∀ ε > 0, ∃ k, ∀ n ≥ k, δ n < ε / 2 := fun ε hε ↦
    eventually_atTop.1 (hδ.eventually (gt_mem_nhds (half_pos hε)))
  choose b hb using fun s ↦ exists_limit_of_valuation_cauchy (fun n ↦ (c n).1 s) fun ε hε ↦ by
    obtain ⟨k, hk⟩ := hC ε hε
    exact ⟨k, fun m hm n hn ↦ (h m n s).trans_lt (by linarith [hk m hm, hk n hn])⟩
  have key := fun n s ↦ by
    have := ge_of_tendsto' ((hb s).add (hδ.add_const (δ n))) fun m ↦
      (valuation_distance_triangle (b s) ((c m).1 s) ((c n).1 s)).trans (by rw [valuation_distance_comm (b s)]; exact add_le_add le_rfl (h m n s))
    simpa using this
  refine ⟨⟨b, is_approximable_of_uniform_limits fun ε hε ↦ ?_⟩, key⟩
  obtain ⟨k, hk⟩ := hC ε hε
  exact ⟨c k, fun s ↦ (key k s).trans (by linarith [hk k le_rfl])⟩

theorem dist_inf_le_add_dist {L} [Lattice L] [ContinuousValuedLattice L] (a b a' b' : L) :
    valuationDistance (a ⊓ a') (b ⊓ b') ≤ valuationDistance a b + valuationDistance a' b' := by
  linarith [valuation_dist_sup_inf_le_add a b a' b', valuation_distance_nonneg (a ⊔ a') (b ⊔ b')]

theorem tendsto_rank_inf_level_eval {𝔞 𝔟 : SaturatedGradedFamily M} (ha : 𝔞.HasBoundedDegreeDefect) (hb : 𝔟.HasBoundedDegreeDefect) f :
    Tendsto (fun s ↦ val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 (𝔞.meet_closed 𝔟).endomorphismRank) :=
  (SaturatedGradedFamily.tendsto_subspace_inf ha hb).comp (Function.Injective.tendsto_cofinite (Option.map_injective (Λ.φ.symm.injective.iterate f)))

theorem rank_inf_ge_of_cofinite (x y : CompletedSubspaceFamily Λ M) {c} (h : ∀ᶠ s in cofinite, c ≤ val (x.1 s ⊓ y.1 s))
    (s : OnePoint K) : c ≤ val (x.1 s ⊓ y.1 s) := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := exists_common_level_approximations x y (show 0 < ε / 4 by positivity)
  have H t := abs_le.1 ((abs_val_sub_val_le_valuation_distance (x.1 t ⊓ y.1 t) (𝔞.at Λ f t ⊓ 𝔟.at Λ f t)).trans ((dist_inf_le_add_dist _ _ _ _).trans (add_le_add (ha.2 t) (hb.2 t))))
  have hrk : c - ε / 2 ≤ (𝔞.meet_closed 𝔟).endomorphismRank := ge_of_tendsto (tendsto_rank_inf_level_eval (Λ := Λ) ha.1 hb.1 f)
    (h.mono fun t ht ↦ by linarith [(H t).2])
  have hs : (𝔞.meet_closed 𝔟).endomorphismRank ≤ val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) := SaturatedGradedFamily.asymptotic_inf_rank_le_fiber_rank 𝔞 𝔟 (projective_coordinates_ne_zero _)
  linarith [(H s).1]

theorem le_of_rel_tendsto_zero_sandwich {x y : CompletedSubspaceFamily Λ M} {δ : OnePoint K → ℝ} (hδ : Tendsto δ cofinite (𝓝 0))
    (h : ∀ s, rel (x.1 s) (y.1 s) ≤ δ s) : x ≤ y := fun s ↦
  le_of_rel_nonpos (le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ by
    have key t : rel (x.1 t) (y.1 t) = x.endomorphismRank - val (x.1 t ⊓ y.1 t) := by rw [rel, val_eval_eq_family_val]
    linarith [key s, rank_inf_ge_of_cofinite x y (c := x.endomorphismRank - ε) ((hδ.eventually (eventually_le_nhds hε)).mono fun t ht ↦ by linarith [key t, h t]) s])

private theorem rel_le_dist_of_left_le {L} [Lattice L] [ContinuousValuedLattice L] {a b} (c : L) (h : a ≤ b) :
    rel a c ≤ valuationDistance c b := by
  linarith [rel_triangle_bound a b c, rel_eq_zero_of_le h, valuation_distance_eq_rel_add_rel b c, valuation_distance_comm b c, rel_nonneg c b]

private theorem rel_le_dist_of_right_le {L} [Lattice L] [ContinuousValuedLattice L] a {b c : L} (h : b ≤ c) :
    rel a c ≤ valuationDistance a b := by
  linarith [rel_triangle_bound a b c, rel_eq_zero_of_le h, valuation_distance_eq_rel_add_rel a b, rel_nonneg b a]

theorem tendsto_val_of_cofinite_dist_zero {c : CompletedSubspaceFamily Λ M} {g : OnePoint K → M.Sub Unit}
    (h : Tendsto (fun s ↦ valuationDistance (c.1 s) (g s)) cofinite (𝓝 0)) : Tendsto (fun s ↦ val (g s)) cofinite (𝓝 c.endomorphismRank) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) h
  rw [Real.norm_eq_abs, ← val_eval_eq_family_val c s, abs_sub_comm]
  exact abs_val_sub_val_le_valuation_distance _ _
end CompletedFamilyLattice

namespace CompletedSubspaceFamily
open CompletedFamilyLattice ContinuousValuedLattice
theorem exists_universal_filtered_tuple {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : CompletedSubspaceFamily Λ M, ∀ᶠ s in cofinite, ContinuousValuedLattice.valuationDistance (c.1 s) (g s) ≤ ε) :
    ∃ c : CompletedSubspaceFamily Λ M, Tendsto (fun s ↦ ContinuousValuedLattice.valuationDistance (c.1 s) (g s)) cofinite (𝓝 0) := by
  choose c hc using fun n : ℕ ↦ h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨b, hb⟩ := exists_family_limit_of_dist_le c tendsto_one_div_add_atTop_nhds_zero_nat fun m n s ↦ by
    have key t : valuationDistance ((c m).1 t) ((c n).1 t) = (c m).endomorphismRank + (c n).endomorphismRank - 2 * val ((c m).1 t ⊓ (c n).1 t) := by
      rw [valuation_distance_eq_add_sub_inf, val_eval_eq_family_val, val_eval_eq_family_val]
    linarith [key s, rank_inf_ge_of_cofinite (c m) (c n) (c := ((c m).endomorphismRank + (c n).endomorphismRank - (1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1))) / 2) (((hc m).and (hc n)).mono fun t ht ↦ by
      linarith [key t, valuation_distance_triangle ((c m).1 t) (g t) ((c n).1 t), valuation_distance_comm (g t) ((c n).1 t), ht.1, ht.2]) s]
  refine ⟨b, tendsto_order.2 ⟨fun a ha ↦ .of_forall fun s ↦ ha.trans_le (valuation_distance_nonneg _ _), fun a ha ↦ ?_⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos ha)
  exact (hc n).mono fun s hs ↦ by
    have h1 := hb n s
    linarith [valuation_distance_triangle (b.1 s) ((c n).1 s) (g s)]

theorem is_approximable_const_family (S : M.Sub Unit) : IsUniformlyApproximable Λ fun _ ↦ S := fun ε hε ↦
  ⟨0, SaturatedGradedFamily.const S, (SaturatedGradedFamily.const_family_bounded_zero_defect S).1, fun s ↦ by simp [SaturatedGradedFamily.at, SaturatedGradedFamily.evaluation_fiber_const, valuation_distance_self, hε.le]⟩

theorem exists_completed_upper_bound_with_rank_limit (a : ℕ → CompletedSubspaceFamily Λ M) (h : Monotone a) (hb : BddAbove (Set.range fun n ↦ endomorphismRank (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n ↦ endomorphismRank (a n)) atTop (𝓝 (endomorphismRank b)) := by
  have lim := fun s ↦ by
    simpa only [val_eval_eq_family_val] using NormalizedCompleteValuedLattice.tendsto_val_iSup_of_monotone (fun m n hmn ↦ h hmn s : Monotone fun n ↦ (a n).1 s)
  exact ⟨⟨_, is_approximable_of_rank_dist_limit lim fun n s ↦ .inl (le_iSup (fun n ↦ (a n).1 s) n)⟩, fun n s ↦ le_iSup (fun n ↦ (a n).1 s) n, lim _⟩

theorem exists_completed_lower_bound_with_rank_limit (a : ℕ → CompletedSubspaceFamily Λ M) (h : Antitone a) (hb : BddBelow (Set.range fun n ↦ endomorphismRank (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n ↦ endomorphismRank (a n)) atTop (𝓝 (endomorphismRank b)) := by
  have lim := fun s ↦ by
    simpa only [val_eval_eq_family_val] using NormalizedCompleteValuedLattice.tendsto_val_iInf_of_antitone (fun m n hmn ↦ h hmn s : Antitone fun n ↦ (a n).1 s)
  exact ⟨⟨_, is_approximable_of_rank_dist_limit lim fun n s ↦ .inr (iInf_le (fun n ↦ (a n).1 s) n)⟩, fun n s ↦ iInf_le (fun n ↦ (a n).1 s) n, lim _⟩
end CompletedSubspaceFamily

namespace CompletedFamilyLattice
open ContinuousValuedLattice

theorem strictMono_completed_family_rank : StrictMono (CompletedSubspaceFamily.endomorphismRank : CompletedSubspaceFamily Λ M → ℝ) := fun x y h ↦ by
  refine lt_of_le_of_ne ?_ fun he ↦ h.ne (CompletedSubspaceFamily.ext fun s ↦ eq_of_le_of_val_le (h.le s) ?_)
  · simpa only [val_eval_eq_family_val] using val_le_val_of_le (h.le .infty)
  · rw [val_eval_eq_family_val, val_eval_eq_family_val, he]

open SaturatedGradedFamily in
theorem tendsto_level_inf_eval_dist_zero {𝔞 𝔟 : SaturatedGradedFamily M} (ha : 𝔞.HasBoundedDegreeDefect) (hb : 𝔟.HasBoundedDegreeDefect) f :
    Tendsto (fun s ↦ valuationDistance ((𝔞.meet_closed 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 0) ∧
      Tendsto (fun s ↦ valuationDistance ((𝔞.ofWeightedSteps 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have := (tendsto_rank_inf_level_eval (Λ := Λ) ha hb f).sub_const (𝔞.meet_closed 𝔟).endomorphismRank
  rw [sub_self] at this
  refine ⟨this.congr fun s ↦ ?_, this.congr fun s ↦ ?_⟩
  · have hle : (𝔞.meet_closed 𝔟).at Λ f s ≤ 𝔞.at Λ f s ⊓ 𝔟.at Λ f s :=
      le_inf (evaluation_fiber_mono (subspace_le_iff_coe_le.2 fun e ↦ inf_le_left) _) (evaluation_fiber_mono (subspace_le_iff_coe_le.2 fun e ↦ inf_le_right) _)
    rw [valuation_distance_eq_sub_of_le hle, val_level_eval_eq_level_rank]
  · have hle : 𝔞.at Λ f s ⊔ 𝔟.at Λ f s ≤ (𝔞.ofWeightedSteps 𝔟).at Λ f s :=
      sup_le (evaluation_fiber_mono le_saturated_join_left _) (evaluation_fiber_mono le_saturated_join_right _)
    rw [valuation_distance_comm, valuation_distance_eq_sub_of_le hle]
    linarith [val_sup_add_val_inf (𝔞.at Λ f s) (𝔟.at Λ f s), val_level_eval_eq_level_rank (Λ := Λ) (𝔞.ofWeightedSteps 𝔟) f s,
      val_level_eval_eq_level_rank (Λ := Λ) 𝔞 f s, val_level_eval_eq_level_rank (Λ := Λ) 𝔟 f s, asymptotic_rank_join_add_inf ha hb]

theorem exists_cofinite_pointwise_inf (x y : CompletedSubspaceFamily Λ M) :
    (∃ m : CompletedSubspaceFamily Λ M, Tendsto (fun s ↦ valuationDistance (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0)) ∧
      ∃ j : CompletedSubspaceFamily Λ M, Tendsto (fun s ↦ valuationDistance (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) := by
  have H (op : M.Sub Unit → M.Sub Unit → M.Sub Unit) (hop : ∀ a b a' b', valuationDistance (op a a') (op b b') ≤ valuationDistance a b + valuationDistance a' b')
      (lev : ∀ f (𝔞 𝔟 : SaturatedGradedFamily M), 𝔞.HasBoundedDegreeDefect → 𝔟.HasBoundedDegreeDefect →
        ∃ m : CompletedSubspaceFamily Λ M, Tendsto (fun s ↦ valuationDistance (m.1 s) (op (𝔞.at Λ f s) (𝔟.at Λ f s))) cofinite (𝓝 0)) :
      ∃ m : CompletedSubspaceFamily Λ M, Tendsto (fun s ↦ valuationDistance (m.1 s) (op (x.1 s) (y.1 s))) cofinite (𝓝 0) := by
    refine CompletedSubspaceFamily.exists_universal_filtered_tuple fun ε hε ↦ ?_
    obtain ⟨f, 𝔞, 𝔟, ⟨ha, ha'⟩, hb, hb'⟩ := exists_common_level_approximations x y (by positivity : 0 < ε / 3)
    obtain ⟨m, hm⟩ := lev f 𝔞 𝔟 ha hb
    refine ⟨m, (hm.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 3))).mono fun s hs ↦ ?_⟩
    linarith [valuation_distance_triangle (m.1 s) (op (𝔞.at Λ f s) (𝔟.at Λ f s)) (op (x.1 s) (y.1 s)), ha' s, hb' s,
      hop (𝔞.at Λ f s) (x.1 s) (𝔟.at Λ f s) (y.1 s), valuation_distance_comm (x.1 s) (𝔞.at Λ f s), valuation_distance_comm (y.1 s) (𝔟.at Λ f s), Set.mem_Iic.1 hs]
  exact ⟨H (· ⊓ ·) dist_inf_le_add_dist fun f 𝔞 𝔟 ha hb ↦ ⟨CompletedSubspaceFamily.gen Λ f _ (ha.meet_closed hb), (tendsto_level_inf_eval_dist_zero ha hb f).1⟩,
    H (· ⊔ ·) (fun a b a' b' ↦ by linarith [valuation_dist_sup_inf_le_add a b a' b', valuation_distance_nonneg (a ⊓ a') (b ⊓ b')]) fun f 𝔞 𝔟 ha hb ↦ ⟨CompletedSubspaceFamily.gen Λ f _ (ha.ofWeightedSteps hb), (tendsto_level_inf_eval_dist_zero ha hb f).2⟩⟩

theorem isGLB_of_cofinite_pointwise_inf {x y m : CompletedSubspaceFamily Λ M} (h : Tendsto (fun s ↦ valuationDistance (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0)) :
    IsGLB {x, y} m :=
  ⟨by rintro z (rfl | rfl) <;> exact le_of_rel_tendsto_zero_sandwich h fun s ↦ rel_le_dist_of_right_le _ (by simp),
    fun w hw ↦ le_of_rel_tendsto_zero_sandwich h fun s ↦ rel_le_dist_of_left_le _ (le_inf (hw (Set.mem_insert _ _) s) (hw (Set.mem_insert_of_mem _ rfl) s))⟩

theorem isLUB_of_cofinite_pointwise_sup {x y j : CompletedSubspaceFamily Λ M} (h : Tendsto (fun s ↦ valuationDistance (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0)) :
    IsLUB {x, y} j :=
  ⟨by rintro z (rfl | rfl) <;> exact le_of_rel_tendsto_zero_sandwich h fun s ↦ rel_le_dist_of_left_le _ (by simp),
    fun w hw ↦ le_of_rel_tendsto_zero_sandwich h fun s ↦ rel_le_dist_of_right_le _ (sup_le (hw (Set.mem_insert _ _) s) (hw (Set.mem_insert_of_mem _ rfl) s))⟩

theorem tendsto_pointwise_inf_of_isGLB {x y m : CompletedSubspaceFamily Λ M} (h : IsGLB {x, y} m) :
    Tendsto (fun s ↦ valuationDistance (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨m', hm'⟩ := (exists_cofinite_pointwise_inf x y).1
  rwa [h.unique (isGLB_of_cofinite_pointwise_inf hm')]

theorem endomorphism_rank_sup_add_rank_inf {x y j m : CompletedSubspaceFamily Λ M} (hj : IsLUB {x, y} j) (hm : IsGLB {x, y} m) :
    j.endomorphismRank + m.endomorphismRank = x.endomorphismRank + y.endomorphismRank := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  obtain ⟨j', hj'⟩ := (exists_cofinite_pointwise_inf x y).2
  rw [hj.unique (isLUB_of_cofinite_pointwise_sup hj')]
  refine tendsto_nhds_unique ((tendsto_val_of_cofinite_dist_zero hj').add
    (tendsto_val_of_cofinite_dist_zero (tendsto_pointwise_inf_of_isGLB hm))) ?_
  simp only [val_sup_add_val_inf, val_eval_eq_family_val]
  exact tendsto_const_nhds
end CompletedFamilyLattice

namespace CompletedSubspaceFamily
open CompletedFamilyLattice ContinuousValuedLattice
theorem exists_isLUB_ranked_subspaces (S : Set (CompletedSubspaceFamily Λ M)) : ∃ b, IsLUB S b := by
  have hj (x y : CompletedSubspaceFamily Λ M) := isLUB_of_cofinite_pointwise_sup (exists_cofinite_pointwise_inf x y).2.choose_spec
  have hm (x y : CompletedSubspaceFamily Λ M) := isGLB_of_cofinite_pointwise_inf (exists_cofinite_pointwise_inf x y).1.choose_spec
  let _ : Lattice (CompletedSubspaceFamily Λ M) :=
    { (inferInstance : PartialOrder (CompletedSubspaceFamily Λ M)) with
      sup := fun x y ↦ (exists_cofinite_pointwise_inf x y).2.choose
      inf := fun x y ↦ (exists_cofinite_pointwise_inf x y).1.choose
      le_sup_left := fun x y ↦ (hj x y).1 (by simp)
      le_sup_right := fun x y ↦ (hj x y).1 (by simp)
      sup_le := fun x y z hx hy ↦ (hj x y).2 (by simp [*])
      inf_le_left := fun x y ↦ (hm x y).1 (by simp)
      inf_le_right := fun x y ↦ (hm x y).1 (by simp)
      le_inf := fun x y z hy hz ↦ (hm y z).2 (by simp [*]) }
  let _ : ContinuousValuedLattice (CompletedSubspaceFamily Λ M) := ⟨endomorphismRank,
    fun a b ↦ endomorphism_rank_sup_add_rank_inf (hj a b) (hm a b),
    strictMono_completed_family_rank, exists_completed_upper_bound_with_rank_limit, exists_completed_lower_bound_with_rank_limit⟩
  let _ : BoundedOrder (CompletedSubspaceFamily Λ M) :=
    { top := ⟨_, is_approximable_const_family ⊤⟩, le_top := fun _ _ ↦ le_top,
      bot := ⟨_, is_approximable_const_family ⊥⟩, bot_le := fun _ _ ↦ bot_le }
  exact exists_isLUB_of_bounded_order S
instance : SupSet (CompletedSubspaceFamily Λ M) := ⟨fun S ↦ (exists_isLUB_ranked_subspaces S).choose⟩
instance : CompleteLattice (CompletedSubspaceFamily Λ M) := completeLatticeOfSup _ fun S ↦ (exists_isLUB_ranked_subspaces S).choose_spec
theorem endomorphism_rank_sup_add_rank_inf (x y : CompletedSubspaceFamily Λ M) : endomorphismRank (x ⊔ y) + endomorphismRank (x ⊓ y) = endomorphismRank x + endomorphismRank y :=
  CompletedFamilyLattice.endomorphism_rank_sup_add_rank_inf isLUB_pair isGLB_pair
theorem strictMono_completed_family_rank : StrictMono (endomorphismRank : CompletedSubspaceFamily Λ M → ℝ) := CompletedFamilyLattice.strictMono_completed_family_rank
private theorem bot_family_apply_aux (s : OnePoint K) : (⊥ : CompletedSubspaceFamily Λ M).1 s = ⊥ :=
  le_antisymm (@bot_le (CompletedSubspaceFamily Λ M) _ _ ⟨fun _ ↦ ⊥, is_approximable_const_family ⊥⟩ s) bot_le
theorem completed_rank_bot : endomorphismRank (⊥ : CompletedSubspaceFamily Λ M) = 0 :=
  (congrArg RankedSubspaceSystem.subspaceRank (bot_family_apply_aux _)).trans (NormalizedCompleteValuedLattice.val_bot (L := M.Sub Unit))
instance : NormalizedCompleteValuedLattice (CompletedSubspaceFamily Λ M) where
  val := endomorphismRank
  val_sup_add_val_inf := endomorphism_rank_sup_add_rank_inf
  strict := strictMono_completed_family_rank
  up := exists_completed_upper_bound_with_rank_limit
  down := exists_completed_lower_bound_with_rank_limit
  val_bot := completed_rank_bot

theorem val_eval_eq_family_val (s : OnePoint K) (x : CompletedSubspaceFamily Λ M) : val (x.1 s) = val x := CompletedFamilyLattice.val_eval_eq_family_val x s
theorem top_family_apply (s : OnePoint K) : (⊤ : CompletedSubspaceFamily Λ M).1 s = ⊤ :=
  le_antisymm le_top (@le_top (CompletedSubspaceFamily Λ M) _ _ ⟨fun _ ↦ ⊤, is_approximable_const_family ⊤⟩ s)
theorem bot_family_apply (s : OnePoint K) : (⊥ : CompletedSubspaceFamily Λ M).1 s = ⊥ := bot_family_apply_aux s
theorem total_valuation_eq_total_mass : totalValuation (CompletedSubspaceFamily Λ M) = M.totalValuation := congrArg RankedSubspaceSystem.subspaceRank (top_family_apply OnePoint.infty)
def ev (s : OnePoint K) : CompletedSubspaceFamily Λ M →o M.Sub Unit := ⟨fun x ↦ x.1 s, fun _ _ h ↦ h s⟩
theorem tendsto_subspace_inf (x y : CompletedSubspaceFamily Λ M) : Tendsto (fun s ↦ val (x.1 s ⊓ y.1 s)) cofinite (𝓝 (val (x ⊓ y))) :=
  tendsto_val_of_cofinite_dist_zero (tendsto_pointwise_inf_of_isGLB isGLB_pair)
/-- The family distance is bounded by a real number exactly when every pointwise distance is bounded by that number. -/
theorem family_dist_le_iff_pointwise (x y : CompletedSubspaceFamily Λ M) (ε : ℝ) : valuationDistance x y ≤ ε ↔ ∀ s, valuationDistance (x.1 s) (y.1 s) ≤ ε :=
  by
  have e s : valuationDistance (x.1 s) (y.1 s) = val x + val y - 2 * val (x.1 s ⊓ y.1 s) := by
    rw [valuation_distance_eq_add_sub_inf, val_eval_eq_family_val, val_eval_eq_family_val]
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  simp only [valuation_distance_eq_add_sub_inf x, e]
  refine ⟨fun h s ↦ ?_, fun h ↦ le_of_tendsto (((tendsto_subspace_inf x y).const_mul 2).const_sub _) (.of_forall h)⟩
  have := valuation_mono_of_order (le_inf ((inf_le_left : x ⊓ y ≤ x) s) ((inf_le_right : x ⊓ y ≤ y) s))
  rw [val_eval_eq_family_val] at this
  linarith
theorem val_gen_eq_level_rank (f : ℕ) (𝔟 : SaturatedGradedFamily M) (h : 𝔟.HasBoundedDegreeDefect) : val (gen Λ f 𝔟 h) = 𝔟.endomorphismRank :=
  val_level_eval_eq_level_rank (Λ := Λ) 𝔟 f OnePoint.infty
theorem gen_inf_eq (f : ℕ) {𝔟 upperGradedFamily : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) (h' : upperGradedFamily.HasBoundedDegreeDefect) :
    gen Λ f (𝔟.meet_closed upperGradedFamily) (h.meet_closed h') = gen Λ f 𝔟 h ⊓ gen Λ f upperGradedFamily h' :=
  (isGLB_of_cofinite_pointwise_inf (x := gen Λ f 𝔟 h) (y := gen Λ f upperGradedFamily h') (m := gen Λ f _ (h.meet_closed h'))
    (tendsto_level_inf_eval_dist_zero h h' f).1).unique isGLB_pair
theorem gen_sup_eq (f : ℕ) {𝔟 upperGradedFamily : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) (h' : upperGradedFamily.HasBoundedDegreeDefect) :
    gen Λ f (𝔟.ofWeightedSteps upperGradedFamily) (h.ofWeightedSteps h') = gen Λ f 𝔟 h ⊔ gen Λ f upperGradedFamily h' :=
  (isLUB_of_cofinite_pointwise_sup (x := gen Λ f 𝔟 h) (y := gen Λ f upperGradedFamily h') (j := gen Λ f _ (h.ofWeightedSteps h'))
    (tendsto_level_inf_eval_dist_zero h h' f).2).unique isLUB_pair
theorem gen_pull_succ_eq (f : ℕ) {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) :
    gen Λ (f + 1) (𝔟.pull Λ) ((𝔟.frobenius_pull_degree_defect Λ).2.1.2 h) = gen Λ f 𝔟 h :=
      Subtype.ext (eval_pull_succ_eq 𝔟 f)
def constantLift (Λ : IsAdmissibleReindexing K) (S : M.Sub Unit) : CompletedSubspaceFamily Λ M := ⟨_, is_approximable_const_family S⟩
theorem const_family_inf (S T : M.Sub Unit) : constantLift Λ (S ⊓ T) = constantLift Λ S ⊓ constantLift Λ T :=
  (isGLB_of_cofinite_pointwise_inf (x := constantLift Λ S) (y := constantLift Λ T) (m := constantLift Λ (S ⊓ T))
    (tendsto_const_nhds.congr fun _ ↦ (valuation_distance_self _).symm)).unique isGLB_pair
theorem const_family_sup (S T : M.Sub Unit) : constantLift Λ (S ⊔ T) = constantLift Λ S ⊔ constantLift Λ T :=
  (isLUB_of_cofinite_pointwise_sup (x := constantLift Λ S) (y := constantLift Λ T) (j := constantLift Λ (S ⊔ T))
    (tendsto_const_nhds.congr fun _ ↦ (valuation_distance_self _).symm)).unique isLUB_pair
theorem const_family_top : constantLift Λ (⊤ : M.Sub Unit) = ⊤ := le_antisymm le_top fun _ ↦ le_top
theorem const_family_bot : constantLift Λ (⊥ : M.Sub Unit) = ⊥ := le_antisymm (fun _ ↦ bot_le) bot_le
/-- Embeds subspaces as constant projective families by a bounded lattice homomorphism. -/
def constFamilyLatticeHom (Λ : IsAdmissibleReindexing K) (M : RankedSubspaceSystem.{0} K) : BoundedLatticeHom (M.Sub Unit) (CompletedSubspaceFamily Λ M) where
  toFun := constantLift Λ
  map_sup' := const_family_sup
  map_inf' := const_family_inf
  map_top' := const_family_top
  map_bot' := const_family_bot

theorem le_of_rel_tendsto_zero_sandwich {x y : CompletedSubspaceFamily Λ M} (h : Tendsto (fun s ↦ ContinuousValuedLattice.rel (x.1 s) (y.1 s)) cofinite (𝓝 0)) :
    x ≤ y := CompletedFamilyLattice.le_of_rel_tendsto_zero_sandwich h fun _ ↦ le_rfl
/-- Any two completed families can be approximated within a positive tolerance by generators at the same level. -/
theorem exists_common_level_gen_dist_le (x y : CompletedSubspaceFamily Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ f 𝔞 𝔟 ha hb,
    ContinuousValuedLattice.valuationDistance x (gen Λ f 𝔞 ha) ≤ ε ∧ ContinuousValuedLattice.valuationDistance y (gen Λ f 𝔟 hb) ≤ ε :=
  let ⟨f, 𝔞, 𝔟, ha, hb⟩ := exists_common_level_approximations x y hε
  ⟨f, 𝔞, 𝔟, ha.1, hb.1, (family_dist_le_iff_pointwise _ _ _).2 ha.2, (family_dist_le_iff_pointwise _ _ _).2 hb.2⟩
end CompletedSubspaceFamily

namespace CompletedFamilyPairings
open ContinuousValuedLattice CompletedSubspaceFamily

theorem level_scale_succ (Λ : IsAdmissibleReindexing K) f : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  rw [IsAdmissibleReindexing.Q, IsAdmissibleReindexing.Q, pow_succ', Nat.cast_mul]

theorem level_scale_pos (Λ : IsAdmissibleReindexing K) f : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (Λ.frobenius_Q_pos f)

theorem projective_matrix_det_ne_zero (s : OnePoint K) : (projectiveChartMatrix s).det ≠ 0 := by
  rw [projective_chart_det_eq_one]; exact one_ne_zero

theorem nonempty_integral_realization {f g} {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) (hfg : f ≤ g) : ∃ 𝔠 hc, gen Λ g 𝔠 hc = gen Λ f 𝔟 h ∧
    𝔠.degreeDefect / Λ.Q g = 𝔟.degreeDefect / Λ.Q f ∧ ∀ s z, 𝔠.normalizedLevelPairing Λ g s z = 𝔟.normalizedLevelPairing Λ f s z := by
  induction g, hfg using Nat.le_induction with
  | base => exact ⟨𝔟, h, rfl, rfl, fun _ _ ↦ rfl⟩
  | succ g _ ih =>
    obtain ⟨𝔠, hc, e, d, c⟩ := ih
    have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
    refine ⟨𝔠.pull Λ, (𝔠.frobenius_pull_degree_defect Λ).2.1.2 hc, (gen_pull_succ_eq g hc).trans e, ?_, fun s z ↦ ?_⟩
    · rw [← d, (𝔠.frobenius_pull_degree_defect Λ).2.2, level_scale_succ, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq.ne']
    · rw [← c, SaturatedGradedFamily.normalizedLevelPairing, SaturatedGradedFamily.normalizedLevelPairing, level_scale_succ, mul_smul,
        SaturatedGradedFamily.slope_pairing_frobenius_pullback, Λ.up_one_inverse_iterate_succ, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq.ne']

theorem level_approx_iff_gen_dist_le {x : CompletedSubspaceFamily Λ M} {f} {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) {ε} :
    IsReductionCompatible Λ x.1 f 𝔟 ε ↔ valuationDistance x (gen Λ f 𝔟 h) ≤ ε := by
  rw [family_dist_le_iff_pointwise]; exact and_iff_right h

open SaturatedGradedFamily in
theorem const_family_eq_gen_const (S : M.Sub Unit) : constantLift Λ S = gen Λ 0 (const S) (const_family_bounded_zero_defect S).1 :=
    ext fun _ ↦ (evaluation_fiber_const S _).symm

/-- Takes the infimum of normalized degrees among level approximations at a given tolerance. -/
def approximationDegree (x : CompletedSubspaceFamily Λ M) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (f : ℕ) (𝔟 : SaturatedGradedFamily M) (_ : IsReductionCompatible Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.degreeDefect / Λ.Q f)

theorem degree_eq_iSup_approximation_degree (x : CompletedSubspaceFamily Λ M) : degreeDefect x = ⨆ ε ∈ Set.Ioi (0 : ℝ), approximationDegree x ε := rfl

theorem approximation_degree_le_of_gen_near {x : CompletedSubspaceFamily Λ M} {f} {𝔟 : SaturatedGradedFamily M} {h ε} (tendsto_of_approximation : valuationDistance x (gen Λ f 𝔟 h) ≤ ε) :
    approximationDegree x ε ≤ ENNReal.ofReal (𝔟.degreeDefect / Λ.Q f) := by
  unfold approximationDegree; exact iInf₂_le_of_le f 𝔟 (iInf_le_of_le ((level_approx_iff_gen_dist_le h).2 tendsto_of_approximation) le_rfl)

open ENNReal in
theorem valuation_limit_comparison (x : CompletedSubspaceFamily Λ M) (hx : degreeDefect x ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in atTop,
    ∃ 𝔠 hc, valuationDistance x (gen Λ g 𝔠 hc) ≤ ε ∧ 𝔠.degreeDefect / Λ.Q g ≤ (degreeDefect x).toReal + ε := by
  have lt : approximationDegree x ε < ENNReal.ofReal ((degreeDefect x).toReal + ε) := by
    rw [ofReal_add toReal_nonneg hε.le, ofReal_toReal hx]
    exact (le_iSup₂_of_le ε hε le_rfl : approximationDegree x ε ≤ degreeDefect x).trans_lt (lt_add_right hx (ofReal_pos.2 hε).ne')
  simp only [approximationDegree, iInf_lt_iff] at lt
  obtain ⟨f, 𝔟, n, lt⟩ := lt
  filter_upwards [eventually_ge_atTop f] with g hg
  obtain ⟨𝔠, hc, e, d, -⟩ := nonempty_integral_realization n.1 hg
  refine ⟨𝔠, hc, ?_, ?_⟩
  · rw [e]; exact (level_approx_iff_gen_dist_le n.1).1 n
  · rw [d]
    exact ((ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos toReal_nonneg hε)).1 lt).le

/-- A function on a nonempty indexed family extends to the ambient space subject to a directed cost bound satisfying the triangle inequality. -/
theorem exists_extension_of_sub_le_cost {X I : Type*} [Nonempty I] {ρ : X → X → ℝ} (self : ∀ x, ρ x x = 0)
    (upperTriangularBound : ∀ x y w, ρ x w ≤ ρ x y + ρ y w) {g : I → X} {v : I → ℝ} (statusFlagWeight : ∀ i j, v i - v j ≤ ρ (g i) (g j)) :
    ∃ c : X → ℝ, (∀ i, c (g i) = v i) ∧ ∀ x y, c x - c y ≤ ρ x y := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have bdd : ∀ x, BddBelow (Set.range fun i ↦ v i + ρ x (g i)) := fun x ↦
    ⟨v i₀ - ρ (g i₀) x, Set.forall_mem_range.2 fun i ↦ by linarith [statusFlagWeight i₀ i, upperTriangularBound (g i₀) x (g i)]⟩
  refine ⟨fun x ↦ ⨅ i, v i + ρ x (g i), fun j ↦ le_antisymm ?_ ?_, fun x y ↦ ?_⟩
  · simpa [self] using ciInf_le (bdd (g j)) j
  · exact le_ciInf fun i ↦ by linarith [statusFlagWeight j i]
  · exact sub_le_comm.1 (le_ciInf fun i ↦ by linarith [ciInf_le (bdd x) i, upperTriangularBound x y (g i)])

open Real in
theorem sqrt_rank_dist_triangle {L} [Lattice L] [ContinuousValuedLattice L] (x y w : L) : √(valuationDistance x w) ≤ √(valuationDistance x y) + √(valuationDistance y w) := by
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [valuation_distance_triangle x y w, sq_sqrt (valuation_distance_nonneg x y), sq_sqrt (valuation_distance_nonneg y w),
    sqrt_nonneg (valuationDistance x y), sqrt_nonneg (valuationDistance y w)]

open SaturatedGradedFamily in
theorem level_pairing_sub_le_sqrt_gen_dist {f g} {𝔞 𝔟 : SaturatedGradedFamily M} (ha : 𝔞.HasBoundedDegreeDefect) (hb : 𝔟.HasBoundedDegreeDefect) s z :
    𝔞.normalizedLevelPairing Λ f s z - 𝔟.normalizedLevelPairing Λ g s z ≤ radialNorm z * √(valuationDistance (gen Λ f 𝔞 ha) (gen Λ g 𝔟 hb)) := by
  obtain ⟨liftedLeftFamily, ha', e₁, -, c₁⟩ := nonempty_integral_realization (Λ := Λ) ha (le_max_left f g)
  obtain ⟨upperGradedFamily, hb', e₂, -, c₂⟩ := nonempty_integral_realization (Λ := Λ) hb (le_max_right f g)
  have key := bundle_slope_pairing_sub_le (projective_matrix_det_ne_zero (Λ.inverseIterate (max f g) s)) liftedLeftFamily upperGradedFamily ha' hb' (Λ.Q (max f g) • z)
  rw [radial_norm_smul] at key
  rw [← c₁, ← c₂, ← e₁, ← e₂, valuation_distance_eq_add_sub_inf, val_gen_eq_level_rank, val_gen_eq_level_rank, ← gen_inf_eq, val_gen_eq_level_rank, normalizedLevelPairing, normalizedLevelPairing,
    ← sub_div, div_le_iff₀ (level_scale_pos Λ _)]
  linarith

theorem tendsto_val_of_tendsto {L} [Lattice L] [ContinuousValuedLattice L] {u : ℕ → L} {x : L}
    (h : Tendsto (fun n ↦ valuationDistance x (u n)) atTop (𝓝 0)) : Tendsto (fun n ↦ val (u n)) atTop (𝓝 (val x)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ ?_) h)
  rw [Real.dist_eq, valuation_distance_comm]
  exact abs_val_sub_val_le_valuation_distance _ _

/-- Ordered completed families admit ordered sequences of generators at common levels converging to them. -/
theorem exists_ordered_gen_sequences {x y : CompletedSubspaceFamily Λ M} (h : y ≤ x) : ∃ (f : ℕ → ℕ) (𝔞 𝔟 : ℕ → SaturatedGradedFamily M) (ha : ∀ n, (𝔞 n).HasBoundedDegreeDefect)
    (hb : ∀ n, (𝔟 n).HasBoundedDegreeDefect), (∀ n, 𝔟 n ≤ 𝔞 n) ∧ Tendsto (fun n ↦ valuationDistance x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ valuationDistance y (gen Λ (f n) (𝔟 n) (hb n))) atTop (𝓝 0) := by
  choose f 𝔞 𝔟 ha hb hx hy using fun n : ℕ ↦ exists_common_level_gen_dist_le (Λ := Λ) x y (Nat.one_div_pos_of_nat (n := n))
  have lim : Tendsto (fun n : ℕ ↦ 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  refine ⟨f, fun n ↦ (𝔞 n).ofWeightedSteps (𝔟 n), fun n ↦ (𝔟 n).meet_closed (𝔞 n), fun n ↦ (ha n).ofWeightedSteps (hb n),
    fun n ↦ (hb n).meet_closed (ha n), fun n ↦ (SaturatedGradedFamily.subspace_le_iff_coe_le.2 fun _ ↦ inf_le_right).trans SaturatedGradedFamily.le_saturated_join_left,
    squeeze_zero (fun n ↦ valuation_distance_nonneg _ _) (fun n ↦ ?_) lim, squeeze_zero (fun n ↦ valuation_distance_nonneg _ _) (fun n ↦ ?_) lim⟩
  · rw [gen_sup_eq _ (ha n) (hb n), ← sup_eq_left.2 h]
    exact (le_of_add_le_of_nonneg_left (valuation_dist_sup_inf_le_add ..) (valuation_distance_nonneg ..)).trans (by linarith [hx n, hy n])
  · rw [gen_inf_eq _ (hb n) (ha n), ← inf_eq_left.2 h]
    exact (le_of_add_le_of_nonneg_right (valuation_dist_sup_inf_le_add ..) (valuation_distance_nonneg ..)).trans (by linarith [hx n, hy n])

section Level
variable (𝔟 : SaturatedGradedFamily M) (f : ℕ) (s : OnePoint K)

theorem normalized_level_pairing_level_zero (z : M.F) : 𝔟.normalizedLevelPairing Λ 0 s z = 𝔟.asymptoticJetPairing (projectiveChartMatrix s) z := by simp [SaturatedGradedFamily.normalizedLevelPairing, IsAdmissibleReindexing.Q]

open ValuedFiltration SaturatedGradedFamily in
theorem normalized_level_pairing_shift (z : M.F) a : 𝔟.normalizedLevelPairing Λ f s (z.translateLevels a) = 𝔟.normalizedLevelPairing Λ f s z + a * 𝔟.endomorphismRank := by
  have hQ := (level_scale_pos Λ f).ne'
  have e : Λ.Q f • z.translateLevels a = (Λ.Q f • z).translateLevels ((Λ.Q f : ℝ) * a) := by
    ext b
    rw [smul_filtration_step (Λ.frobenius_Q_pos f).ne', step_translate_levels, step_translate_levels, smul_filtration_step (Λ.frobenius_Q_pos f).ne']
    field_simp
  rw [normalizedLevelPairing, normalizedLevelPairing, e, slope_pairing_shift (projective_matrix_det_ne_zero _), add_div, mul_assoc, mul_div_cancel_left₀ _ hQ]

end Level
end CompletedFamilyPairings

namespace CompletedSubspaceFamily
open CompletedFamilyPairings ContinuousValuedLattice
/-- There exists a pairing extending the normalized level values with the stated square root distance bound. -/
theorem exists_pairing_extending_level (s : OnePoint K) (z : M.F) : ∃ c : CompletedSubspaceFamily Λ M → ℝ,
    (∀ f 𝔟 h, c (gen Λ f 𝔟 h) = 𝔟.normalizedLevelPairing Λ f s z) ∧
      ∀ x y, c x - c y ≤ radialNorm z * √(ContinuousValuedLattice.valuationDistance x y) := by
  obtain ⟨c, hc, nonexpansive⟩ := @exists_extension_of_sub_le_cost _ (Σ _ : ℕ, {𝔟 : SaturatedGradedFamily M // 𝔟.HasBoundedDegreeDefect}) ⟨⟨0, _, (SaturatedGradedFamily.const_family_bounded_zero_defect ⊤).1⟩⟩
    (fun x y : CompletedSubspaceFamily Λ M ↦ radialNorm z * √(valuationDistance x y)) (fun x ↦ by simp [valuation_distance_self])
    (fun x y w ↦ by simpa only [← mul_add] using mul_le_mul_of_nonneg_left (sqrt_rank_dist_triangle x y w) (radial_norm_nonneg z))
    (fun i ↦ gen Λ i.1 i.2.1 i.2.2) (fun i ↦ i.2.1.normalizedLevelPairing Λ i.1 s z) fun i j ↦ level_pairing_sub_le_sqrt_gen_dist i.2.2 j.2.2 s z
  exact ⟨c, fun f 𝔟 h ↦ hc ⟨f, 𝔟, h⟩, nonexpansive⟩
def asymptoticJetPairing (s : OnePoint K) (z : M.F) : CompletedSubspaceFamily Λ M → ℝ := (exists_pairing_extending_level s z).choose
theorem completed_pairing_gen (s : OnePoint K) (z : M.F) (f : ℕ) (𝔟 : SaturatedGradedFamily M) (h : 𝔟.HasBoundedDegreeDefect) :
    asymptoticJetPairing s z (gen Λ f 𝔟 h) = 𝔟.normalizedLevelPairing Λ f s z :=
  (exists_pairing_extending_level s z).choose_spec.1 ..
theorem bundle_slope_pairing_sub_le (s : OnePoint K) (z : M.F) (x y : CompletedSubspaceFamily Λ M) :
    asymptoticJetPairing s z x - asymptoticJetPairing s z y ≤ radialNorm z * √(ContinuousValuedLattice.valuationDistance x y) :=
  (exists_pairing_extending_level s z).choose_spec.2 ..
private theorem is_completed_pairing_chosen (s) (z : M.F) {x : CompletedSubspaceFamily Λ M} {f : ℕ → ℕ} {𝔞 : ℕ → SaturatedGradedFamily M} {ha : ∀ n, (𝔞 n).HasBoundedDegreeDefect}
    (lim : Tendsto (fun n ↦ valuationDistance x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (𝔞 n).normalizedLevelPairing Λ (f n) s z) atTop (𝓝 (asymptoticJetPairing s z x)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ ?_) (by simpa using lim.sqrt.const_mul (radialNorm z)))
  rw [← completed_pairing_gen s z (f n) (𝔞 n) (ha n), Real.dist_eq, abs_sub_le_iff]
  exact ⟨(bundle_slope_pairing_sub_le ..).trans_eq (by rw [valuation_distance_comm]), bundle_slope_pairing_sub_le ..⟩
theorem degree_gen_le_normalized_degree (f : ℕ) (𝔟 : SaturatedGradedFamily M) (h : 𝔟.HasBoundedDegreeDefect) :
    degreeDefect (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.degreeDefect / Λ.Q f) := by
  exact iSup₂_le fun ε hε ↦ approximation_degree_le_of_gen_near ((valuation_distance_self _).le.trans (le_of_lt hε))
theorem completed_degree_const_eq_zero (S : M.Sub Unit) : degreeDefect (constantLift Λ S) = 0 := nonpos_iff_eq_zero.1 <| by
  rw [const_family_eq_gen_const]
  exact (degree_gen_le_normalized_degree ..).trans (by simp [(SaturatedGradedFamily.const_family_bounded_zero_defect S).2])
open ENNReal in
theorem degree_le_of_tendsto_dist_zero (x : ℕ → CompletedSubspaceFamily Λ M) (y : CompletedSubspaceFamily Λ M) (c : ℝ≥0∞)
    (h : Tendsto (fun i ↦ ContinuousValuedLattice.valuationDistance (x i) y) atTop (𝓝 0))
    (hc : ∀ i, degreeDefect (x i) ≤ c) : degreeDefect y ≤ c := by
  rcases eq_or_ne c ∞ with rfl | hc'
  · exact le_top
  rw [← ofReal_toReal hc']
  refine iSup₂_le fun ε hε ↦ le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have η := half_pos (lt_min hε (NNReal.coe_pos.2 hδ))
  obtain ⟨i, hi⟩ := (h.eventually (gt_mem_nhds η)).exists
  obtain ⟨f, 𝔟, hb, n, d⟩ := (valuation_limit_comparison (x i) (ne_top_of_le_ne_top hc' (hc i)) η).exists
  calc approximationDegree y ε ≤ ENNReal.ofReal (𝔟.degreeDefect / Λ.Q f) := approximation_degree_le_of_gen_near
        (by linarith [valuation_distance_triangle y (x i) (gen Λ f 𝔟 hb), valuation_distance_comm y (x i), min_le_left ε δ])
  _ ≤ ENNReal.ofReal (c.toReal + δ) := ofReal_le_ofReal (by linarith [toReal_mono hc' (hc i), min_le_right ε (δ : ℝ)])
  _ ≤ _ := ofReal_add_le.trans_eq (by rw [ofReal_coe_nnreal])
open ENNReal in
theorem completed_degree_sup_add_inf_le (x y : CompletedSubspaceFamily Λ M) : degreeDefect (x ⊔ y) + degreeDefect (x ⊓ y) ≤ degreeDefect x + degreeDefect y := by
  rcases eq_or_ne (degreeDefect x) ∞ with hx | hx; · simp [hx]
  rcases eq_or_ne (degreeDefect y) ∞ with hy | hy; · simp [hy]
  rw [degree_eq_iSup_approximation_degree (x ⊔ y), degree_eq_iSup_approximation_degree (x ⊓ y), ← ofReal_toReal hx, ← ofReal_toReal hy,
    ← ofReal_add toReal_nonneg toReal_nonneg]
  refine biSup_add_biSup_le Set.nonempty_Ioi Set.nonempty_Ioi fun ε hε δ hδ ↦ le_of_forall_pos_le_add fun η hη _ ↦ ?_
  have hθ := half_pos (lt_min (lt_min hε hδ) (NNReal.coe_pos.2 hη))
  obtain ⟨f, ⟨𝔞, ha, nx, dx⟩, 𝔟, hb, ny, dy⟩ :=
    ((valuation_limit_comparison x hx hθ).and (valuation_limit_comparison y hy hθ)).exists
  have hd : (𝔞.ofWeightedSteps 𝔟).degreeDefect + (𝔞.meet_closed 𝔟).degreeDefect ≤ 𝔞.degreeDefect + 𝔟.degreeDefect := by simpa using SaturatedGradedFamily.drop ha hb ∅
  have h1 := div_le_div_of_nonneg_right hd (level_scale_pos Λ f).le
  rw [add_div, add_div] at h1
  have h2 := valuation_dist_sup_inf_le_add x (gen Λ f 𝔞 ha) y (gen Λ f 𝔟 hb)
  rw [← gen_sup_eq f ha hb, ← gen_inf_eq f ha hb] at h2
  have := valuation_distance_nonneg (x ⊔ y) (gen Λ f _ (ha.ofWeightedSteps hb))
  have := valuation_distance_nonneg (x ⊓ y) (gen Λ f _ (ha.meet_closed hb))
  have := min_le_left (min ε δ) η
  have := min_le_left ε δ
  have := min_le_right ε δ
  calc _ ≤ ENNReal.ofReal ((𝔞.ofWeightedSteps 𝔟).degreeDefect / Λ.Q f) + ENNReal.ofReal ((𝔞.meet_closed 𝔟).degreeDefect / Λ.Q f) :=
        add_le_add (approximation_degree_le_of_gen_near (h := ha.ofWeightedSteps hb) (by linarith)) (approximation_degree_le_of_gen_near (h := ha.meet_closed hb) (by linarith))
    _ ≤ ENNReal.ofReal ((degreeDefect x).toReal + (degreeDefect y).toReal + η) := by
        rw [← ofReal_add (div_nonneg (SaturatedGradedFamily.degree_defect_nonneg _) (level_scale_pos Λ f).le)
          (div_nonneg (SaturatedGradedFamily.degree_defect_nonneg _) (level_scale_pos Λ f).le)]
        exact ofReal_le_ofReal (by linarith [min_le_right (min ε δ) (η : ℝ)])
    _ ≤ _ := ofReal_add_le.trans_eq (by rw [ofReal_coe_nnreal])
theorem valuation_limit_comparison (x : CompletedSubspaceFamily Λ M) (h : degreeDefect x ≠ ∞) {ε} (hε : 0 < ε) f₀ :
    ∃ f ≥ f₀, ∃ 𝔟, IsReductionCompatible Λ x.1 f 𝔟 ε ∧ 𝔟.degreeDefect / Λ.Q f ≤ (degreeDefect x).toReal + ε := by
  obtain ⟨g, ⟨𝔠, hc, hd, hq⟩, hg⟩ :=
    ((CompletedFamilyPairings.valuation_limit_comparison x h hε).and (eventually_ge_atTop f₀)).exists
  exact ⟨g, hg, 𝔠, (level_approx_iff_gen_dist_le hc).2 hd, hq⟩
theorem pairing_const_family_eq_inner (s : OnePoint K) (z : M.F) (S : M.Sub Unit) :
    asymptoticJetPairing s z (constantLift Λ S) = conePairing (ValuedFiltration.unitStep S) z := by
  rw [const_family_eq_gen_const, completed_pairing_gen, normalized_level_pairing_level_zero, SaturatedGradedFamily.const_slope_pairing_eq (projective_matrix_det_ne_zero s)]
theorem slope_pairing_zero (s : OnePoint K) (x : CompletedSubspaceFamily Λ M) : asymptoticJetPairing s (0 : M.F) x = 0 := by
  obtain ⟨f, 𝔞, -, ha, -, -, lim, -⟩ := exists_ordered_gen_sequences (le_refl x)
  exact tendsto_nhds_unique (by simpa only [SaturatedGradedFamily.normalizedLevelPairing, smul_cone_origin, SaturatedGradedFamily.slope_pairing_zero (projective_matrix_det_ne_zero _), zero_div] using is_completed_pairing_chosen s 0 lim) tendsto_const_nhds
theorem slope_pairing_shift (s : OnePoint K) (z : M.F) (a : ℝ) (x : CompletedSubspaceFamily Λ M) :
    asymptoticJetPairing s (z.translateLevels a) x = asymptoticJetPairing s z x + a * val x := by
  obtain ⟨f, 𝔞, -, ha, -, -, lim, -⟩ := exists_ordered_gen_sequences (le_refl x)
  exact tendsto_nhds_unique (by simpa only [normalized_level_pairing_shift] using is_completed_pairing_chosen s (z.translateLevels a) lim)
    (by simpa only [val_gen_eq_level_rank] using (is_completed_pairing_chosen s z lim).add ((tendsto_val_of_tendsto lim).const_mul a))
theorem slope_pairing_sub_mono (s : OnePoint K) {x y : CompletedSubspaceFamily Λ M} (h : y ≤ x) {z z' : M.F}
    (hz : ∀ a, z.step a ≤ z'.step a) :
    asymptoticJetPairing s z x - asymptoticJetPairing s z y ≤ asymptoticJetPairing s z' x - asymptoticJetPairing s z' y := by
  obtain ⟨f, 𝔞, 𝔟, ha, hb, hle, la, lb⟩ := exists_ordered_gen_sequences h
  exact le_of_tendsto_of_tendsto' ((is_completed_pairing_chosen s z la).sub (is_completed_pairing_chosen s z lb))
    ((is_completed_pairing_chosen s z' la).sub (is_completed_pairing_chosen s z' lb)) fun n ↦ by
    simp only [SaturatedGradedFamily.normalizedLevelPairing, div_sub_div_same]
    refine div_le_div_of_nonneg_right (SaturatedGradedFamily.slope_pairing_sub_mono (projective_matrix_det_ne_zero _) _ _ (hle n) fun a ↦ ?_) (level_scale_pos Λ _).le
    simpa only [ValuedFiltration.smul_filtration_step (Λ.frobenius_Q_pos _).ne'] using hz _
end CompletedSubspaceFamily
end PolynomialFiltrations
end Shukta
end
end
