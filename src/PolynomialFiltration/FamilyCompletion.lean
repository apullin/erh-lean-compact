module

public import PolynomialFiltration.SectionUltralimits
public import Filtration.Valued.SlopeMeasures
public import PolynomialFiltration.DivisorGeneration
import Filtration.Valued.StepComparisons

/-! Controls cell specialization and completes finite-degree projective families under uniform approximation. -/

section
@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space SubspaceSystem SubspaceSystem.Sub
namespace PolynomialFiltrations.GradedLeadingTerms
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

/-- The linear map sends each step of both source filtrations into the corresponding step of the target filtrations. -/
def PreservesCellSteps (p : M.W →ₗ[K] M.W) (c c' : IntegralOppositePair M) :=
  (∀ m, ∀ w ∈ (integerStep c.z m).unitSubmodule, p w ∈ (integerStep c'.z m).unitSubmodule) ∧ ∀ m, ∀ w ∈ (integerStep c.z' m).unitSubmodule, p w ∈ (integerStep c'.z' m).unitSubmodule

theorem PreservesCellSteps.swap {p : M.W →ₗ[K] M.W} {c c' : IntegralOppositePair M} (h : PreservesCellSteps p c c') : PreservesCellSteps p (swap c) (swap c') :=
    ⟨h.2, h.1⟩

open RankedSubspaceSystem in
private theorem rank_sub_inf_le_rank_sub_inf_of_le_sup {ι} [Fintype ι] {U X Y : M.Sub ι} (h : U ≤ X ⊔ Y) :
    subspaceRank U - subspaceRank (U ⊓ X) ≤ subspaceRank Y - subspaceRank (X ⊓ Y) := by
  have := subspace_rank_modular U X; have := subspace_rank_modular X Y
  have := strictMono_subspace_rank.monotone (sup_le h (le_sup_left : X ≤ X ⊔ Y))
  linarith

open RankedSubspaceSystem in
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

include ker h h' in
private theorem lead_le_projected_lead_sup_ker {E : M.Sub (Fin n)} (hE : E ≤ truncateAtLevel (integerStep c.z) n N) (hPointwiseCompatibility : E ≤ truncateAtLevel (integerStep c'.z) n N) :
    lead c n N E ≤ lead c' n N E ⊔ B := le_of_unit_submodule_le fun w hw ↦ by
  obtain ⟨x, hx, rfl⟩ := (mem_lead_iff_exists_leading_sum hE).1 hw
  refine mem_unit_sup_iff_exists_sub.2 ⟨leadingSum c' n N x, (mem_lead_iff_exists_leading_sum hPointwiseCompatibility).2 ⟨x, hx, rfl⟩, ?_⟩
  rw [leadingSum, leadingSum, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun i _ ↦ (ker _).2 (by rw [map_sub, map_cell_proj_eq_proj_map h, map_cell_proj_eq_proj_map h', sub_self])

open RankedSubspaceSystem in
include cellGradeComplement h in
private theorem rank_cell_leading_piece (m : ℤ) :
    subspaceRank (M := M) (integerStep c.z (m + 1) ⊓ integerStep c'.z m) - subspaceRank (M := M) (integerStep c.z (m + 1) ⊓ integerStep c'.z (m + 1)) ≤
      subspaceRank (M := M) (integerStep c'.z m ⊓ B) - subspaceRank (M := M) (integerStep c'.z (m + 1) ⊓ B) := by
  have hs : integerStep c'.z (m + 1) ≤ integerStep c'.z m := integer_step_antitone c'.z (by omega)
  have := rank_sub_inf_le_rank_sub_inf_of_le_sup (U := integerStep c.z (m + 1) ⊓ integerStep c'.z m) (X := integerStep c'.z (m + 1)) (Y := integerStep c'.z m ⊓ B)
    (le_of_unit_submodule_le fun w hw ↦ mem_unit_sup_iff_exists_sub.2 ⟨p w, h.1 (m + 1) w (mem_unit_inf_iff.1 hw).1,
      mem_unit_inf_iff.2 ⟨sub_mem (mem_unit_inf_iff.1 hw).2
        (unit_submodule_mono hs (h.1 (m + 1) w (mem_unit_inf_iff.1 hw).1)), cellGradeComplement w⟩⟩)
  rwa [inf_assoc, inf_eq_right.2 hs, ← inf_assoc, inf_eq_left.2 hs] at this

open RankedSubspaceSystem Finset in
include cellGradeComplement h in
private theorem rank_common_cell_filtration_bound : subspaceRank (M := M) (truncateAtLevel (fun m ↦ integerStep c.z m ⊓ integerStep c'.z m) n N ⊓ truncateAtLevel (integerStep c.z) n (N + 1)) -
    subspaceRank (truncateAtLevel (fun m ↦ integerStep c.z m ⊓ integerStep c'.z m) n (N + 1)) ≤ subspaceRank B := by
  let f : ℕ → ℝ := fun i ↦ subspaceRank (M := M) (integerStep c'.z (N + 1 - i) ⊓ B)
  have key : ∀ i : ℕ, subspaceRank (M := M) (integerStep c.z (N - i) ⊓ integerStep c'.z (N - i) ⊓ integerStep c.z (N + 1 - i)) -
      subspaceRank (M := M) (integerStep c.z (N + 1 - i) ⊓ integerStep c'.z (N + 1 - i)) ≤ f (i + 1) - f i := fun i ↦ by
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

include hg cellGradeComplement h in
/-- The leading term of the intersection filtered by both cells loses at most the rank of the projection kernel. -/
private theorem lead_rank_deficit_le_ker_rank (h₀ : (c.R : ℤ) ≤ N) (h₁ : N - n ≤ -c.R) (h₁' : N - n ≤ -c'.R) :
    𝔟.endomorphismRank - RankedSubspaceSystem.subspaceRank (lead c (n + 1) N (rowBasisProductSubspace 𝔟 (fun m ↦ integerStep c.z m ⊓ integerStep c'.z m) g (n + 1) N)) ≤ RankedSubspaceSystem.subspaceRank B := by
  have hΓ : Antitone fun m ↦ integerStep c.z m ⊓ integerStep c'.z m := fun a b hab ↦
    inf_le_inf (integer_step_antitone _ hab) (integer_step_antitone _ hab)
  have hS : rowBasisProductSubspace 𝔟 (fun m ↦ integerStep c.z m ⊓ integerStep c'.z m) g (n + 1) N ≤ truncateAtLevel (integerStep c.z) (n + 1) N :=
    (filtered_jets_le_step_window 𝔟 _).trans (step_window_mono fun _ ↦ inf_le_left)
  have e := rank_filtered_jets_sub_eq_fiber_rank 𝔟 (fun m ↦ integerStep c.z m ⊓ integerStep c'.z m) hg (n := n) (N := N)
    (by simp only [integer_step_eq_bot_of_radius_lt c.int (by omega : (c.R : ℤ) < N + 1), bot_inf_eq])
    (by simp only [integer_step_eq_top_of_le_neg_radius c.int h₁, integer_step_eq_top_of_le_neg_radius c'.int h₁', inf_top_eq])
  have := rank_inf_sub_rank_inf_le (𝔟.jetFiber g (n + 1))
    (le_inf (step_window_succ_le hΓ (n + 1) N) (step_window_mono (s' := integerStep c.z) fun _ ↦ inf_le_left))
  have := rank_common_cell_filtration_bound cellGradeComplement h (n := n + 1) (N := N)
  rw [rank_lead_eq_rank_sub hS]
  simp only [rowBasisProductSubspace, inf_assoc] at e this ⊢
  linarith

open RankedSubspaceSystem in
include hg ker cellGradeComplement h h' in
/-- The directed rank defect between the specializations is at most twice the rank of the projection kernel. -/
private theorem specialization_rel_le_two_mul_rank : ContinuousValuedLattice.rel (𝔟.gradedJetEvaluation g c) (𝔟.gradedJetEvaluation g c') ≤ 2 * subspaceRank B := by
  obtain ⟨R, hR, hR'⟩ : ∃ R : ℕ, c.R ≤ R ∧ c'.R ≤ R := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hlg := lead_rank_deficit_le_ker_rank cellGradeComplement h hg 𝔟 (n := 2 * R) (N := R) (by omega) (by omega) (by omega)
  rw [← rank_leading_fiber 𝔟 hg c] at hlg
  set E := rowBasisProductSubspace 𝔟 (fun m ↦ integerStep c.z m ⊓ integerStep c'.z m) g (2 * R + 1) R
  have hE : E ≤ truncateAtLevel (integerStep c.z) (2 * R + 1) R :=
    (filtered_jets_le_step_window 𝔟 _).trans (step_window_mono fun _ ↦ inf_le_left)
  have hPointwiseCompatibility : E ≤ truncateAtLevel (integerStep c'.z) (2 * R + 1) R :=
    (filtered_jets_le_step_window 𝔟 _).trans (step_window_mono fun _ ↦ inf_le_right)
  have hG : lead c (2 * R + 1) R E ≤ leadingFiber 𝔟 g c := by
    rw [← lead_eq_leading_fiber_of_bounds (c := c) (n := 2 * R + 1) (N := R) 𝔟 hg (by omega) (by omega)]
    exact lead_subspace_mono (inf_le_inf_left _ (step_window_mono fun _ ↦ inf_le_left))
  have hG' : lead c' (2 * R + 1) R E ≤ leadingFiber 𝔟 g c' := by
    rw [← lead_eq_leading_fiber_of_bounds (c := c') (n := 2 * R + 1) (N := R) 𝔟 hg (by omega) (by omega)]
    exact lead_subspace_mono (inf_le_inf_left _ (step_window_mono fun _ ↦ inf_le_right))
  replace hG' := (lead_le_projected_lead_sup_ker ker h h' hE hPointwiseCompatibility).trans (sup_le_sup_right hG' B)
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

open RankedSubspaceSystem ContinuousValuedLattice in
/-- If two cells split over a common complement and agree on its other summand, their specialization distance is bounded by four times the complement rank. -/
theorem specialization_dist_le_four_mul_rank {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedGradedFamily M) c c'
    {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, ∀ S ∈ [c.z.step a, c.z'.step a, c'.z.step a, c'.z'.step a], S = (S ⊓ A) ⊔ (S ⊓ B))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    valuationDistance (𝔟.gradedJetEvaluation g c) (𝔟.gradedJetEvaluation g c') ≤ 4 * subspaceRank B := by
  obtain ⟨p, hProjectionControl, ker, cellGradeComplement⟩ : ∃ p : M.W →ₗ[K] M.W, (∀ a ∈ A.unitSubmodule, p a = a) ∧
      (∀ w, w ∈ B.unitSubmodule ↔ p w = 0) ∧ ∀ w, w - p w ∈ B.unitSubmodule := by
    have hc : IsCompl A.1 B.1 := ⟨disjoint_iff.2 (congrArg Subtype.val hAB.inf_eq_bot),
      codisjoint_iff.2 (congrArg Subtype.val hAB.sup_eq_top)⟩
    refine ⟨LinearMap.proj () ∘ₗ A.1.projection B.1 hc ∘ₗ LinearMap.pi fun _ ↦ LinearMap.id,
      fun a ha ↦ congrFun (A.1.projection_apply_of_mem_left hc (x := fun _ ↦ a) ha) (),
      fun w ↦ ?_,
      fun w ↦ mem_iff_apply_unit_mem.1 (A.1.sub_projection_mem hc (fun _ ↦ w))⟩
    refine (A.1.projection_apply_eq_zero_iff hc (x := fun _ ↦ w)).symm.trans
      ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · exact congrFun h0 ()
    · exact funext fun _ ↦ h0
  have key : ∀ (a : ℝ), ∀ S ∈ [c.z.step a, c.z'.step a, c'.z.step a, c'.z'.step a],
      ∀ S' : M.Sub Unit, S ⊓ A ≤ S' → ∀ w ∈ S.unitSubmodule, p w ∈ S'.unitSubmodule := by
    intro a S hS S' hS' w hw
    rw [hs a S hS] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_unit_sup_iff_exists_add.1 hw
    rw [map_add, (ker b).1 (mem_unit_inf_iff.1 hb).2, add_zero, hProjectionControl a (mem_unit_inf_iff.1 ha).2]
    exact unit_submodule_mono hS' ha
  have h1 := specialization_rel_le_two_mul_rank ker cellGradeComplement
    ⟨fun m ↦ key m _ (by simp [integerStep]) _ ((he m).1.le.trans inf_le_left),
      fun m ↦ key m _ (by simp [integerStep]) _ ((he m).2.le.trans inf_le_left)⟩
    ⟨fun m ↦ key m _ (by simp [integerStep]) _ inf_le_left,
      fun m ↦ key m _ (by simp [integerStep]) _ inf_le_left⟩ hg 𝔟
  have h2 := specialization_rel_le_two_mul_rank ker cellGradeComplement
    ⟨fun m ↦ key m _ (by simp [integerStep]) _ ((he m).1.ge.trans inf_le_left),
      fun m ↦ key m _ (by simp [integerStep]) _ ((he m).2.ge.trans inf_le_left)⟩
    ⟨fun m ↦ key m _ (by simp [integerStep]) _ inf_le_left,
      fun m ↦ key m _ (by simp [integerStep]) _ inf_le_left⟩ hg 𝔟
  have hm := subspace_rank_modular (𝔟.gradedJetEvaluation g c) (𝔟.gradedJetEvaluation g c')
  rw [rel, lattice_val_eq_subspace_rank, lattice_val_eq_subspace_rank] at h1 h2
  rw [inf_comm] at h2
  rw [valuationDistance, lattice_val_eq_subspace_rank, lattice_val_eq_subspace_rank]
  linarith

end PolynomialFiltrations.GradedLeadingTerms
end Shukta
end
end
@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace PolynomialFiltrations
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

/-- A subspace splits over two summands when it is the join of its intersections with them. -/
def IsSplitBy (A B S : M.Sub Unit) := S = (S ⊓ A) ⊔ (S ⊓ B)

namespace SaturatedGradedFamily
set_option linter.unusedSectionVars false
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
  refine GradedLeadingTerms.specialization_dist_le_four_mul_rank hg 𝔟 c c' hAB (fun a S hS ↦ ?_) he
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hs a
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl
  exacts [h₁, h₂, h₃, h₄]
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
end Shukta
end
end
@[expose] public section

open Filter Topology
noncomputable section
namespace Shukta
namespace PolynomialFiltrations
namespace CompletedFamilyLattice
open ContinuousValuedLattice
variable {K : Type} [Field K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}
private theorem projective_coordinates_ne_zero (s : OnePoint K) : toRealCoordinates s ≠ 0 := by
  induction s using OnePoint.rec <;> simp [toRealCoordinates]

theorem eval_pull_succ_eq (𝔟 : SaturatedGradedFamily M) (f : ℕ) : (𝔟.pull Λ).at Λ (f + 1) = 𝔟.at Λ f := by
  funext s
  simp only [SaturatedGradedFamily.at]
  rw [𝔟.frobenius_pull_evaluation_fiber Λ _ (projective_coordinates_ne_zero _)]
  congr 1
  induction s using OnePoint.rec <;>
    simp [toRealCoordinates, IsAdmissibleReindexing.inverseIterate, -Function.iterate_succ, Function.iterate_succ_apply']

private theorem level_approximation_pull_succ {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedGradedFamily M} {ε : ℝ} (h : IsReductionCompatible Λ x f 𝔟 ε) :
    IsReductionCompatible Λ x (f + 1) (𝔟.pull Λ) ε :=
  ⟨(𝔟.frobenius_pull_degree_defect Λ).2.1.2 h.1, fun s ↦ by rw [eval_pull_succ_eq]; exact h.2 s⟩

/-- A level approximation can be lifted to any higher level with the same tolerance. -/
theorem exists_level_approx_of_level_le {x : OnePoint K → M.Sub Unit} {f g : ℕ} {𝔟 : SaturatedGradedFamily M} {ε : ℝ} (h : IsReductionCompatible Λ x f 𝔟 ε)
    (hfg : f ≤ g) : ∃ 𝔠, IsReductionCompatible Λ x g 𝔠 ε := by
  induction g, hfg using Nat.le_induction with
  | base => exact ⟨𝔟, h⟩
  | succ g _ ih => obtain ⟨𝔠, hLiftedWitness⟩ := ih; exact ⟨_, level_approximation_pull_succ hLiftedWitness⟩

/-- Two completed families admit approximants at a common level for any positive tolerance. -/
theorem exists_common_level_approximations (x y : CompletedSubspaceFamily Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ f 𝔞 𝔟, IsReductionCompatible Λ x.1 f 𝔞 ε ∧ IsReductionCompatible Λ y.1 f 𝔟 ε := by
  obtain ⟨⟨f, 𝔞, ha⟩, ⟨g, 𝔟, hb⟩⟩ := And.intro (x.2 ε hε) (y.2 ε hε)
  obtain ⟨⟨liftedLeftFamily, ha'⟩, ⟨upperGradedFamily, hb'⟩⟩ :=
    And.intro (exists_level_approx_of_level_le ha (le_max_left f g)) (exists_level_approx_of_level_le hb (le_max_right f g))
  exact ⟨_, liftedLeftFamily, upperGradedFamily, ha', hb'⟩

theorem val_level_eval_eq_level_rank (𝔟 : SaturatedGradedFamily M) f s : val (𝔟.at Λ f s) = 𝔟.endomorphismRank := 𝔟.rank_evaluation_fiber_eq_asymptotic (projective_coordinates_ne_zero _)
open OnePoint in
theorem val_eval_eq_family_val (x : CompletedSubspaceFamily Λ M) (s : OnePoint K) : val (x.1 s) = x.endomorphismRank := by
  show val (x.1 s) = val (x.1 infty)
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨f, 𝔟, h⟩ := x.2 (ε / 2) (half_pos hε)
  have h1 := abs_le.1 ((abs_val_sub_val_le_valuation_distance (x.1 s) _).trans (h.2 s))
  have h2 := abs_le.1 ((abs_val_sub_val_le_valuation_distance (x.1 infty) _).trans (h.2 infty))
  rw [val_level_eval_eq_level_rank] at h1 h2
  exact (Real.dist_eq _ _).le.trans (abs_le.2 ⟨by linarith, by linarith⟩)

/-- A uniform limit of approximable projective families is approximable. -/
theorem is_approximable_of_uniform_limits {g : OnePoint K → M.Sub Unit} (h : ∀ ε > 0, ∃ c : CompletedSubspaceFamily Λ M, ∀ s, valuationDistance (g s) (c.1 s) ≤ ε) :
    IsUniformlyApproximable Λ g := by
  intro ε hε
  obtain ⟨c, hc⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨f, 𝔟, hApproximationComparison⟩ := c.2 (ε / 2) (half_pos hε)
  exact ⟨f, 𝔟, hApproximationComparison.1, fun s ↦ (valuation_distance_triangle _ (c.1 s) _).trans (by linarith [hc s, hApproximationComparison.2 s])⟩
/-- A sequence with pairwise pointwise distances bounded by sums of vanishing errors has a family limit within the stated errors. -/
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
theorem dist_sup_sup_le_add {L} [Lattice L] [ContinuousValuedLattice L] (a b a' b' : L) :
    valuationDistance (a ⊔ a') (b ⊔ b') ≤ valuationDistance a b + valuationDistance a' b' := by
  linarith [valuation_dist_sup_inf_le_add a b a' b', valuation_distance_nonneg (a ⊓ a') (b ⊓ b')]

theorem tendsto_inverse_twist_cofinite f : Tendsto (Λ.inverseIterate f) cofinite cofinite :=
  Function.Injective.tendsto_cofinite (Option.map_injective (Λ.φ.symm.injective.iterate f))

variable [Infinite K]

/-- The ranks of pointwise intersections converge cofinitely to the rank of the level-family meet. -/
theorem tendsto_rank_inf_level_eval {𝔞 𝔟 : SaturatedGradedFamily M} (ha : 𝔞.HasBoundedDegreeDefect) (hb : 𝔟.HasBoundedDegreeDefect) f :
    Tendsto (fun s ↦ val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 (𝔞.meet_closed 𝔟).endomorphismRank) :=
  (SaturatedGradedFamily.tendsto_subspace_inf ha hb).comp (tendsto_inverse_twist_cofinite f)

/-- An eventual cofinite lower bound on intersection rank holds at every point of two completed families. -/
theorem rank_inf_ge_of_cofinite (x y : CompletedSubspaceFamily Λ M) {c} (h : ∀ᶠ s in cofinite, c ≤ val (x.1 s ⊓ y.1 s))
    (s : OnePoint K) : c ≤ val (x.1 s ⊓ y.1 s) := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := exists_common_level_approximations x y (show 0 < ε / 4 by positivity)
  have tendsto_of_approximation : ∀ t, |val (x.1 t ⊓ y.1 t) - val (𝔞.at Λ f t ⊓ 𝔟.at Λ f t)| ≤ ε / 2 := fun t ↦
    (abs_val_sub_val_le_valuation_distance _ _).trans ((dist_inf_le_add_dist _ _ _ _).trans (by linarith [ha.2 t, hb.2 t]))
  have hrk : c - ε / 2 ≤ (𝔞.meet_closed 𝔟).endomorphismRank := ge_of_tendsto (tendsto_rank_inf_level_eval (Λ := Λ) ha.1 hb.1 f)
    (h.mono fun t ht ↦ by linarith [(abs_le.1 (tendsto_of_approximation t)).2])
  have hs : (𝔞.meet_closed 𝔟).endomorphismRank ≤ val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) := SaturatedGradedFamily.asymptotic_inf_rank_le_fiber_rank 𝔞 𝔟 (projective_coordinates_ne_zero _)
  linarith [(abs_le.1 (tendsto_of_approximation s)).1]

/-- A cofinite directed rank bound between completed families extends to all points. -/
theorem pointwise_rel_le_of_cofinite (x y : CompletedSubspaceFamily Λ M) {ε} (h : ∀ᶠ s in cofinite, rel (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : rel (x.1 s) (y.1 s) ≤ ε := by
  have key : ∀ t, rel (x.1 t) (y.1 t) = x.endomorphismRank - val (x.1 t ⊓ y.1 t) := fun t ↦ by rw [rel, val_eval_eq_family_val]
  have := rank_inf_ge_of_cofinite x y (c := x.endomorphismRank - ε) (h.mono fun t ht ↦ by linarith [key t]) s
  linarith [key s]

/-- An eventual cofinite distance bound between completed families holds at every point. -/
theorem pointwise_dist_le_of_cofinite (x y : CompletedSubspaceFamily Λ M) {ε} (h : ∀ᶠ s in cofinite, valuationDistance (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : valuationDistance (x.1 s) (y.1 s) ≤ ε := by
  have key : ∀ t, valuationDistance (x.1 t) (y.1 t) = x.endomorphismRank + y.endomorphismRank - 2 * val (x.1 t ⊓ y.1 t) := fun t ↦ by
    rw [valuation_distance_eq_add_sub_inf, val_eval_eq_family_val, val_eval_eq_family_val]
  have := rank_inf_ge_of_cofinite x y (c := (x.endomorphismRank + y.endomorphismRank - ε) / 2) (h.mono fun t ht ↦ by linarith [key t]) s
  linarith [key s]

theorem le_of_rel_tendsto_zero_sandwich {x y : CompletedSubspaceFamily Λ M} {δ : OnePoint K → ℝ} (hδ : Tendsto δ cofinite (𝓝 0))
    (h : ∀ s, rel (x.1 s) (y.1 s) ≤ δ s) : x ≤ y := fun s ↦
  le_of_rel_nonpos (le_of_forall_gt_imp_ge_of_dense fun _ hε ↦
    pointwise_rel_le_of_cofinite x y ((hδ.eventually (eventually_le_nhds hε)).mono fun t ht ↦ (h t).trans ht) s)

theorem exists_universal_filtered_tuple {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : CompletedSubspaceFamily Λ M, ∀ᶠ s in cofinite, valuationDistance (c.1 s) (g s) ≤ ε) :
    ∃ c : CompletedSubspaceFamily Λ M, Tendsto (fun s ↦ valuationDistance (c.1 s) (g s)) cofinite (𝓝 0) := by
  choose c hc using fun n : ℕ ↦ h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨b, hb⟩ := exists_family_limit_of_dist_le c tendsto_one_div_add_atTop_nhds_zero_nat fun m n s ↦ by
    show _ ≤ 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1)
    exact pointwise_dist_le_of_cofinite _ _ (((hc m).and (hc n)).mono fun t ht ↦
      (valuation_distance_triangle _ (g t) _).trans (by rw [valuation_distance_comm (g t)]; linarith [ht.1, ht.2])) s
  refine ⟨b, tendsto_order.2 ⟨fun a ha ↦ .of_forall fun s ↦ ha.trans_le (valuation_distance_nonneg _ _), fun a ha ↦ ?_⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos ha)
  exact (hc n).mono fun s hs ↦ by
    have h1 := hb n s
    linarith [valuation_distance_triangle (b.1 s) ((c n).1 s) (g s)]

end CompletedFamilyLattice
namespace CompletedFamilyLattice
open ContinuousValuedLattice
variable {K : Type} [Field K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}

private theorem rel_le_dist_of_left_le {L} [Lattice L] [ContinuousValuedLattice L] {a b} (c : L) (h : a ≤ b) :
    rel a c ≤ valuationDistance c b := by
  linarith [rel_triangle_bound a b c, rel_eq_zero_of_le h, valuation_distance_eq_rel_add_rel b c, valuation_distance_comm b c, rel_nonneg c b]

private theorem rel_le_dist_of_right_le {L} [Lattice L] [ContinuousValuedLattice L] a {b c : L} (h : b ≤ c) :
    rel a c ≤ valuationDistance a b := by
  linarith [rel_triangle_bound a b c, rel_eq_zero_of_le h, valuation_distance_eq_rel_add_rel a b, rel_nonneg b a]

theorem is_approximable_const_family (S : M.Sub Unit) : IsUniformlyApproximable Λ fun _ ↦ S := fun ε hε ↦
  ⟨0, SaturatedGradedFamily.const S, (SaturatedGradedFamily.const_family_bounded_zero_defect S).1, fun s ↦ by simp [SaturatedGradedFamily.at, SaturatedGradedFamily.evaluation_fiber_const, valuation_distance_self, hε.le]⟩

theorem strictMono_completed_family_rank : StrictMono (CompletedSubspaceFamily.endomorphismRank : CompletedSubspaceFamily Λ M → ℝ) := fun x y h ↦ by
  have hle := fun s ↦ h.le s
  refine lt_of_le_of_ne ?_ fun he ↦ h.ne (CompletedSubspaceFamily.ext fun s ↦ eq_of_le_of_val_le (hle s) ?_)
  · simpa only [val_eval_eq_family_val] using val_le_val_of_le (hle OnePoint.infty)
  · rw [val_eval_eq_family_val, val_eval_eq_family_val, he]

/-- Convergence of ranks gives approximability when the pointwise distances equal the absolute rank differences. -/
theorem is_approximable_of_rank_dist_limit {g : OnePoint K → M.Sub Unit} {a : ℕ → CompletedSubspaceFamily Λ M}
    (lim : ∀ s, Tendsto (fun n ↦ (a n).endomorphismRank) atTop (𝓝 (val (g s))))
    (h : ∀ n s, valuationDistance (g s) ((a n).1 s) = |val (g s) - (a n).endomorphismRank|) : IsUniformlyApproximable Λ g := by
  have statusFlagWeight : ∀ s, val (g s) = val (g OnePoint.infty) := fun s ↦ tendsto_nhds_unique (lim s) (lim _)
  refine is_approximable_of_uniform_limits fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := ((lim OnePoint.infty).eventually (Metric.ball_mem_nhds _ hε)).exists
  have hn' := Metric.mem_ball.1 hn
  rw [Real.dist_eq] at hn'
  exact ⟨a n, fun s ↦ by rw [h, statusFlagWeight, abs_sub_comm]; exact hn'.le⟩

/-- A monotone sequence of families with bounded ranks has an upper bound whose rank is their limit. -/
theorem exists_completed_upper_bound_with_rank_limit (a : ℕ → CompletedSubspaceFamily Λ M) (h : Monotone a) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n ↦ (a n).endomorphismRank) atTop (𝓝 b.endomorphismRank) := by
  let g : OnePoint K → M.Sub Unit := fun s ↦ ⨆ n, (a n).1 s
  have le := fun n s ↦ le_iSup (fun n ↦ (a n).1 s) n
  have lim := fun s ↦ by
    simpa only [val_eval_eq_family_val] using
      NormalizedCompleteValuedLattice.tendsto_val_iSup_of_monotone (fun m n hmn ↦ h hmn s : Monotone fun n ↦ (a n).1 s)
  let b : CompletedSubspaceFamily Λ M := ⟨g, is_approximable_of_rank_dist_limit lim fun n s ↦ by
    rw [valuation_distance_comm, valuation_distance_eq_sub_of_le (le n s), val_eval_eq_family_val,
      abs_of_nonneg (sub_nonneg.2 (val_eval_eq_family_val (a n) s ▸ val_le_val_of_le (le n s)))]⟩
  exact ⟨b, fun n s ↦ le n s, val_eval_eq_family_val b OnePoint.infty ▸ lim _⟩

/-- An antitone sequence of families with ranks bounded below has a lower bound whose rank is their limit. -/
theorem exists_completed_lower_bound_with_rank_limit (a : ℕ → CompletedSubspaceFamily Λ M) (h : Antitone a) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n ↦ (a n).endomorphismRank) atTop (𝓝 b.endomorphismRank) := by
  let g : OnePoint K → M.Sub Unit := fun s ↦ ⨅ n, (a n).1 s
  have le := fun n s ↦ iInf_le (fun n ↦ (a n).1 s) n
  have lim := fun s ↦ by
    simpa only [val_eval_eq_family_val] using
      NormalizedCompleteValuedLattice.tendsto_val_iInf_of_antitone (fun m n hmn ↦ h hmn s : Antitone fun n ↦ (a n).1 s)
  let b : CompletedSubspaceFamily Λ M := ⟨g, is_approximable_of_rank_dist_limit lim fun n s ↦ by
    rw [valuation_distance_eq_sub_of_le (le n s), val_eval_eq_family_val, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (val_eval_eq_family_val (a n) s ▸ val_le_val_of_le (le n s)))]⟩
  exact ⟨b, fun n s ↦ le n s, val_eval_eq_family_val b OnePoint.infty ▸ lim _⟩

theorem tendsto_val_of_cofinite_dist_zero {c : CompletedSubspaceFamily Λ M} {g : OnePoint K → M.Sub Unit}
    (h : Tendsto (fun s ↦ valuationDistance (c.1 s) (g s)) cofinite (𝓝 0)) : Tendsto (fun s ↦ val (g s)) cofinite (𝓝 c.endomorphismRank) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) h
  rw [Real.norm_eq_abs, ← val_eval_eq_family_val c s, abs_sub_comm]
  exact abs_val_sub_val_le_valuation_distance _ _

variable [Infinite K]

section LevelMeetJoin
variable {𝔞 𝔟 : SaturatedGradedFamily M} (ha : 𝔞.HasBoundedDegreeDefect) (hb : 𝔟.HasBoundedDegreeDefect) (f : ℕ)
include ha hb

open SaturatedGradedFamily in
theorem tendsto_level_inf_eval_dist_zero :
    Tendsto (fun s ↦ valuationDistance ((𝔞.meet_closed 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have e : ∀ s, valuationDistance ((𝔞.meet_closed 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) =
      val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) - (𝔞.meet_closed 𝔟).endomorphismRank := fun s ↦ by
    have hle : (𝔞.meet_closed 𝔟).at Λ f s ≤ 𝔞.at Λ f s ⊓ 𝔟.at Λ f s :=
      le_inf (evaluation_fiber_mono (subspace_le_iff_coe_le.2 fun e ↦ inf_le_left) _)
        (evaluation_fiber_mono (subspace_le_iff_coe_le.2 fun e ↦ inf_le_right) _)
    rw [valuation_distance_eq_sub_of_le hle, val_level_eval_eq_level_rank]
  simp only [e]
  simpa using (tendsto_rank_inf_level_eval ha hb f).sub_const (𝔞.meet_closed 𝔟).endomorphismRank

open SaturatedGradedFamily in
theorem tendsto_level_sup_eval_dist_zero :
    Tendsto (fun s ↦ valuationDistance ((𝔞.ofWeightedSteps 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have e : ∀ s, valuationDistance ((𝔞.ofWeightedSteps 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) =
      val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) - (𝔞.meet_closed 𝔟).endomorphismRank := fun s ↦ by
    have hle : 𝔞.at Λ f s ⊔ 𝔟.at Λ f s ≤ (𝔞.ofWeightedSteps 𝔟).at Λ f s :=
      sup_le (evaluation_fiber_mono le_saturated_join_left _) (evaluation_fiber_mono le_saturated_join_right _)
    rw [valuation_distance_comm, valuation_distance_eq_sub_of_le hle]
    linarith [val_sup_add_val_inf (𝔞.at Λ f s) (𝔟.at Λ f s), val_level_eval_eq_level_rank (Λ := Λ) (𝔞.ofWeightedSteps 𝔟) f s,
      val_level_eval_eq_level_rank (Λ := Λ) 𝔞 f s, val_level_eval_eq_level_rank (Λ := Λ) 𝔟 f s, asymptotic_rank_join_add_inf ha hb]
  simp only [e]
  simpa using (tendsto_rank_inf_level_eval ha hb f).sub_const (𝔞.meet_closed 𝔟).endomorphismRank
end LevelMeetJoin

/-- Some completed family is asymptotically equal to the pointwise meet in the cofinite filter. -/
theorem exists_cofinite_pointwise_inf (x y : CompletedSubspaceFamily Λ M) : ∃ m : CompletedSubspaceFamily Λ M, Tendsto (fun s ↦ valuationDistance (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) := by
  refine exists_universal_filtered_tuple fun ε hε ↦ ?_
  obtain ⟨f, 𝔞, 𝔟, ⟨ha, ha'⟩, hb, hb'⟩ := exists_common_level_approximations x y (by positivity : 0 < ε / 3)
  refine ⟨CompletedSubspaceFamily.gen Λ f _ (ha.meet_closed hb), ?_⟩
  filter_upwards [(tendsto_level_inf_eval_dist_zero (Λ := Λ) ha hb f).eventually
    (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 3))] with s hs
  show valuationDistance ((𝔞.meet_closed 𝔟).at Λ f s) _ ≤ ε
  linarith [valuation_distance_triangle ((𝔞.meet_closed 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) (x.1 s ⊓ y.1 s), ha' s, hb' s,
    dist_inf_le_add_dist (𝔞.at Λ f s) (x.1 s) (𝔟.at Λ f s) (y.1 s), valuation_distance_comm (x.1 s) (𝔞.at Λ f s),
    valuation_distance_comm (y.1 s) (𝔟.at Λ f s), Set.mem_Iic.1 hs]

theorem exists_lub_of_parametric_range (x y : CompletedSubspaceFamily Λ M) : ∃ j : CompletedSubspaceFamily Λ M, Tendsto (fun s ↦ valuationDistance (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) := by
  refine exists_universal_filtered_tuple fun ε hε ↦ ?_
  obtain ⟨f, 𝔞, 𝔟, ⟨ha, ha'⟩, hb, hb'⟩ := exists_common_level_approximations x y (by positivity : 0 < ε / 3)
  refine ⟨CompletedSubspaceFamily.gen Λ f _ (ha.ofWeightedSteps hb), ?_⟩
  filter_upwards [(tendsto_level_sup_eval_dist_zero (Λ := Λ) ha hb f).eventually
    (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 3))] with s hs
  show valuationDistance ((𝔞.ofWeightedSteps 𝔟).at Λ f s) _ ≤ ε
  linarith [valuation_distance_triangle ((𝔞.ofWeightedSteps 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) (x.1 s ⊔ y.1 s), ha' s, hb' s,
    dist_sup_sup_le_add (𝔞.at Λ f s) (x.1 s) (𝔟.at Λ f s) (y.1 s), valuation_distance_comm (x.1 s) (𝔞.at Λ f s),
    valuation_distance_comm (y.1 s) (𝔟.at Λ f s), Set.mem_Iic.1 hs]

theorem isGLB_of_cofinite_pointwise_inf {x y m : CompletedSubspaceFamily Λ M} (h : Tendsto (fun s ↦ valuationDistance (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0)) :
    IsGLB {x, y} m := by
  have hx := le_of_rel_tendsto_zero_sandwich h fun s ↦ rel_le_dist_of_right_le _ inf_le_left
  have hy := le_of_rel_tendsto_zero_sandwich h fun s ↦ rel_le_dist_of_right_le _ inf_le_right
  refine ⟨by rintro z (rfl | rfl) <;> assumption, fun w hw ↦ le_of_rel_tendsto_zero_sandwich h fun s ↦ ?_⟩
  exact rel_le_dist_of_left_le _ (le_inf (hw (Set.mem_insert _ _) s) (hw (Set.mem_insert_of_mem _ rfl) s))

theorem isLUB_of_cofinite_pointwise_sup {x y j : CompletedSubspaceFamily Λ M} (h : Tendsto (fun s ↦ valuationDistance (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0)) :
    IsLUB {x, y} j := by
  have hx := le_of_rel_tendsto_zero_sandwich h fun s ↦ rel_le_dist_of_left_le _ le_sup_left
  have hy := le_of_rel_tendsto_zero_sandwich h fun s ↦ rel_le_dist_of_left_le _ le_sup_right
  refine ⟨by rintro z (rfl | rfl) <;> assumption, fun w hw ↦ le_of_rel_tendsto_zero_sandwich h fun s ↦ ?_⟩
  exact rel_le_dist_of_right_le _ (sup_le (hw (Set.mem_insert _ _) s) (hw (Set.mem_insert_of_mem _ rfl) s))

theorem tendsto_pointwise_inf_of_isGLB {x y m : CompletedSubspaceFamily Λ M} (h : IsGLB {x, y} m) :
    Tendsto (fun s ↦ valuationDistance (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨m', hm'⟩ := exists_cofinite_pointwise_inf x y
  rwa [h.unique (isGLB_of_cofinite_pointwise_inf hm')]

theorem tendsto_pointwise_sup_of_isLUB {x y j : CompletedSubspaceFamily Λ M} (h : IsLUB {x, y} j) :
    Tendsto (fun s ↦ valuationDistance (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨j', hj'⟩ := exists_lub_of_parametric_range x y
  rwa [h.unique (isLUB_of_cofinite_pointwise_sup hj')]

theorem endomorphism_rank_sup_add_rank_inf {x y j m : CompletedSubspaceFamily Λ M} (hj : IsLUB {x, y} j) (hm : IsGLB {x, y} m) :
    j.endomorphismRank + m.endomorphismRank = x.endomorphismRank + y.endomorphismRank := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  refine tendsto_nhds_unique ((tendsto_val_of_cofinite_dist_zero (tendsto_pointwise_sup_of_isLUB hj)).add
    (tendsto_val_of_cofinite_dist_zero (tendsto_pointwise_inf_of_isGLB hm))) ?_
  simp only [val_sup_add_val_inf, val_eval_eq_family_val]
  exact tendsto_const_nhds

open Set in
theorem exists_isLUB_with_valuation (S : Set (CompletedSubspaceFamily Λ M)) : ∃ b, IsLUB S b := by
  let _ : Lattice (CompletedSubspaceFamily Λ M) :=
    { (inferInstance : PartialOrder (CompletedSubspaceFamily Λ M)) with
      sup := fun x y ↦ (exists_lub_of_parametric_range x y).choose
      inf := fun x y ↦ (exists_cofinite_pointwise_inf x y).choose
      le_sup_left := fun x y ↦ (isLUB_of_cofinite_pointwise_sup (exists_lub_of_parametric_range x y).choose_spec).1 (mem_insert _ _)
      le_sup_right := fun x y ↦
        (isLUB_of_cofinite_pointwise_sup (exists_lub_of_parametric_range x y).choose_spec).1 (mem_insert_of_mem _ rfl)
      sup_le := fun x y z hx hy ↦
        (isLUB_of_cofinite_pointwise_sup (exists_lub_of_parametric_range x y).choose_spec).2 (by rintro w (rfl | rfl) <;> assumption)
      inf_le_left := fun x y ↦ (isGLB_of_cofinite_pointwise_inf (exists_cofinite_pointwise_inf x y).choose_spec).1 (mem_insert _ _)
      inf_le_right := fun x y ↦
        (isGLB_of_cofinite_pointwise_inf (exists_cofinite_pointwise_inf x y).choose_spec).1 (mem_insert_of_mem _ rfl)
      le_inf := fun x y z hy hz ↦
        (isGLB_of_cofinite_pointwise_inf (exists_cofinite_pointwise_inf y z).choose_spec).2 (by rintro w (rfl | rfl) <;> assumption) }
  let _ : ContinuousValuedLattice (CompletedSubspaceFamily Λ M) := ⟨CompletedSubspaceFamily.endomorphismRank,
    fun a b ↦ endomorphism_rank_sup_add_rank_inf (isLUB_of_cofinite_pointwise_sup (exists_lub_of_parametric_range a b).choose_spec)
      (isGLB_of_cofinite_pointwise_inf (exists_cofinite_pointwise_inf a b).choose_spec),
    strictMono_completed_family_rank, fun a h _ ↦ exists_completed_upper_bound_with_rank_limit a h, fun a h _ ↦ exists_completed_lower_bound_with_rank_limit a h⟩
  let _ : BoundedOrder (CompletedSubspaceFamily Λ M) :=
    { top := ⟨_, is_approximable_const_family ⊤⟩, le_top := fun _ _ ↦ le_top,
      bot := ⟨_, is_approximable_const_family ⊥⟩, bot_le := fun _ _ ↦ bot_le }
  exact exists_isLUB_of_bounded_order S

end CompletedFamilyLattice
end PolynomialFiltrations
end Shukta
end
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace PolynomialFiltrations
variable {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}

namespace CompletedSubspaceFamily
theorem exists_isLUB_ranked_subspaces (S : Set (CompletedSubspaceFamily Λ M)) : ∃ b, IsLUB S b := CompletedFamilyLattice.exists_isLUB_with_valuation S
instance : SupSet (CompletedSubspaceFamily Λ M) := ⟨fun S ↦ (exists_isLUB_ranked_subspaces S).choose⟩
instance : CompleteLattice (CompletedSubspaceFamily Λ M) := completeLatticeOfSup _ fun S ↦ (exists_isLUB_ranked_subspaces S).choose_spec
theorem endomorphism_rank_sup_add_rank_inf (x y : CompletedSubspaceFamily Λ M) : endomorphismRank (x ⊔ y) + endomorphismRank (x ⊓ y) = endomorphismRank x + endomorphismRank y :=
  CompletedFamilyLattice.endomorphism_rank_sup_add_rank_inf isLUB_pair isGLB_pair
set_option linter.unusedSectionVars false in
theorem strictMono_completed_family_rank : StrictMono (endomorphismRank : CompletedSubspaceFamily Λ M → ℝ) := CompletedFamilyLattice.strictMono_completed_family_rank
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem exists_completed_upper_bound_with_rank_limit (a : ℕ → CompletedSubspaceFamily Λ M) (h : Monotone a) (hb : BddAbove (Set.range fun n ↦ endomorphismRank (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n ↦ endomorphismRank (a n)) atTop (𝓝 (endomorphismRank b)) := CompletedFamilyLattice.exists_completed_upper_bound_with_rank_limit a h
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem exists_completed_lower_bound_with_rank_limit (a : ℕ → CompletedSubspaceFamily Λ M) (h : Antitone a) (hb : BddBelow (Set.range fun n ↦ endomorphismRank (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n ↦ endomorphismRank (a n)) atTop (𝓝 (endomorphismRank b)) := CompletedFamilyLattice.exists_completed_lower_bound_with_rank_limit a h
private theorem bot_family_apply_aux (s : OnePoint K) : (⊥ : CompletedSubspaceFamily Λ M).1 s = ⊥ :=
  le_antisymm (@bot_le (CompletedSubspaceFamily Λ M) _ _ ⟨fun _ ↦ ⊥, CompletedFamilyLattice.is_approximable_const_family ⊥⟩ s) bot_le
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
  le_antisymm le_top (@le_top (CompletedSubspaceFamily Λ M) _ _ ⟨fun _ ↦ ⊤, CompletedFamilyLattice.is_approximable_const_family ⊤⟩ s)
theorem bot_family_apply (s : OnePoint K) : (⊥ : CompletedSubspaceFamily Λ M).1 s = ⊥ := bot_family_apply_aux s
theorem total_valuation_eq_total_mass : totalValuation (CompletedSubspaceFamily Λ M) = M.totalValuation := congrArg RankedSubspaceSystem.subspaceRank (top_family_apply OnePoint.infty)
def ev (s : OnePoint K) : CompletedSubspaceFamily Λ M →o M.Sub Unit := ⟨fun x ↦ x.1 s, fun _ _ h ↦ h s⟩
theorem tendsto_subspace_inf (x y : CompletedSubspaceFamily Λ M) : Tendsto (fun s ↦ val (x.1 s ⊓ y.1 s)) cofinite (𝓝 (val (x ⊓ y))) :=
  CompletedFamilyLattice.tendsto_val_of_cofinite_dist_zero (CompletedFamilyLattice.tendsto_pointwise_inf_of_isGLB isGLB_pair)
open ContinuousValuedLattice in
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
  CompletedFamilyLattice.val_level_eval_eq_level_rank (Λ := Λ) 𝔟 f OnePoint.infty
theorem gen_inf_eq (f : ℕ) {𝔟 upperGradedFamily : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) (h' : upperGradedFamily.HasBoundedDegreeDefect) :
    gen Λ f (𝔟.meet_closed upperGradedFamily) (h.meet_closed h') = gen Λ f 𝔟 h ⊓ gen Λ f upperGradedFamily h' :=
  (CompletedFamilyLattice.isGLB_of_cofinite_pointwise_inf (x := gen Λ f 𝔟 h) (y := gen Λ f upperGradedFamily h') (m := gen Λ f _ (h.meet_closed h'))
    (CompletedFamilyLattice.tendsto_level_inf_eval_dist_zero h h' f)).unique isGLB_pair
theorem gen_sup_eq (f : ℕ) {𝔟 upperGradedFamily : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) (h' : upperGradedFamily.HasBoundedDegreeDefect) :
    gen Λ f (𝔟.ofWeightedSteps upperGradedFamily) (h.ofWeightedSteps h') = gen Λ f 𝔟 h ⊔ gen Λ f upperGradedFamily h' :=
  (CompletedFamilyLattice.isLUB_of_cofinite_pointwise_sup (x := gen Λ f 𝔟 h) (y := gen Λ f upperGradedFamily h') (j := gen Λ f _ (h.ofWeightedSteps h'))
    (CompletedFamilyLattice.tendsto_level_sup_eval_dist_zero h h' f)).unique isLUB_pair
set_option linter.unusedSectionVars false in
theorem gen_pull_succ_eq (f : ℕ) {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) :
    gen Λ (f + 1) (𝔟.pull Λ) ((𝔟.frobenius_pull_degree_defect Λ).2.1.2 h) = gen Λ f 𝔟 h :=
      Subtype.ext (CompletedFamilyLattice.eval_pull_succ_eq 𝔟 f)
set_option linter.unusedSectionVars false in
theorem is_approximable_const_family (S : M.Sub Unit) : IsUniformlyApproximable Λ fun _ ↦ S := CompletedFamilyLattice.is_approximable_const_family S
def constantLift (Λ : IsAdmissibleReindexing K) (S : M.Sub Unit) : CompletedSubspaceFamily Λ M := ⟨_, is_approximable_const_family S⟩
theorem const_family_inf (S T : M.Sub Unit) : constantLift Λ (S ⊓ T) = constantLift Λ S ⊓ constantLift Λ T :=
  (CompletedFamilyLattice.isGLB_of_cofinite_pointwise_inf (x := constantLift Λ S) (y := constantLift Λ T) (m := constantLift Λ (S ⊓ T))
    (tendsto_const_nhds.congr fun _ ↦ (ContinuousValuedLattice.valuation_distance_self _).symm)).unique isGLB_pair
theorem const_family_sup (S T : M.Sub Unit) : constantLift Λ (S ⊔ T) = constantLift Λ S ⊔ constantLift Λ T :=
  (CompletedFamilyLattice.isLUB_of_cofinite_pointwise_sup (x := constantLift Λ S) (y := constantLift Λ T) (j := constantLift Λ (S ⊔ T))
    (tendsto_const_nhds.congr fun _ ↦ (ContinuousValuedLattice.valuation_distance_self _).symm)).unique isLUB_pair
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
theorem exists_universal_filtered_tuple {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : CompletedSubspaceFamily Λ M, ∀ᶠ s in cofinite, ContinuousValuedLattice.valuationDistance (c.1 s) (g s) ≤ ε) :
    ∃ c : CompletedSubspaceFamily Λ M, Tendsto (fun s ↦ ContinuousValuedLattice.valuationDistance (c.1 s) (g s)) cofinite (𝓝 0) :=
  CompletedFamilyLattice.exists_universal_filtered_tuple h
/-- Any two completed families can be approximated within a positive tolerance by generators at the same level. -/
theorem exists_common_level_gen_dist_le (x y : CompletedSubspaceFamily Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ f 𝔞 𝔟 ha hb,
    ContinuousValuedLattice.valuationDistance x (gen Λ f 𝔞 ha) ≤ ε ∧ ContinuousValuedLattice.valuationDistance y (gen Λ f 𝔟 hb) ≤ ε :=
  let ⟨f, 𝔞, 𝔟, ha, hb⟩ := CompletedFamilyLattice.exists_common_level_approximations x y hε
  ⟨f, 𝔞, 𝔟, ha.1, hb.1, (family_dist_le_iff_pointwise _ _ _).2 ha.2, (family_dist_le_iff_pointwise _ _ _).2 hb.2⟩

end CompletedSubspaceFamily
end PolynomialFiltrations
end Shukta
end
end
@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
namespace PolynomialFiltrations
namespace CompletedFamilyPairings
open ContinuousValuedLattice CompletedSubspaceFamily
variable {K : Type} [Field K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}

theorem level_scale_succ (Λ : IsAdmissibleReindexing K) f : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  rw [IsAdmissibleReindexing.Q, IsAdmissibleReindexing.Q, pow_succ', Nat.cast_mul]

theorem level_scale_pos (Λ : IsAdmissibleReindexing K) f : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (Λ.frobenius_Q_pos f)

theorem projective_matrix_det_ne_zero (s : OnePoint K) : (projectiveChartMatrix s).det ≠ 0 := by
  rw [projective_chart_det_eq_one]; exact one_ne_zero

theorem normalized_degree_pull_succ (𝔟 : SaturatedGradedFamily M) f : (𝔟.pull Λ).degreeDefect / Λ.Q (f + 1) = 𝔟.degreeDefect / Λ.Q f := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  rw [(𝔟.frobenius_pull_degree_defect Λ).2.2, level_scale_succ, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq.ne']

open SaturatedGradedFamily in
theorem normalized_level_pairing_pull (𝔟 : SaturatedGradedFamily M) f s z :
    (𝔟.pull Λ).normalizedLevelPairing Λ (f + 1) s z = 𝔟.normalizedLevelPairing Λ f s z := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  rw [normalizedLevelPairing, normalizedLevelPairing, level_scale_succ, mul_smul, slope_pairing_frobenius_pullback, Λ.up_one_inverse_iterate_succ, NNReal.coe_mul,
    NNReal.coe_natCast, mul_div_mul_left _ _ hq.ne']

variable [Infinite K]

omit [Infinite K] in
private theorem ofReal_toReal_add_of_ne_top {a b} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ENNReal.ofReal (a.toReal + b.toReal) = a + b := by
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha,
    ENNReal.ofReal_toReal hb]

theorem nonempty_integral_realization {f g : ℕ} {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) (hfg : f ≤ g) : ∃ 𝔠 hc, gen Λ g 𝔠 hc = gen Λ f 𝔟 h ∧
    𝔠.degreeDefect / Λ.Q g = 𝔟.degreeDefect / Λ.Q f ∧ ∀ s z, 𝔠.normalizedLevelPairing Λ g s z = 𝔟.normalizedLevelPairing Λ f s z := by
  induction g, hfg using Nat.le_induction with
  | base => exact ⟨𝔟, h, rfl, rfl, fun _ _ ↦ rfl⟩
  | succ g _ ih =>
    obtain ⟨𝔠, hc, e, d, c⟩ := ih
    exact ⟨𝔠.pull Λ, (𝔠.frobenius_pull_degree_defect Λ).2.1.2 hc, (gen_pull_succ_eq g hc).trans e, (normalized_degree_pull_succ 𝔠 g).trans d,
      fun s z ↦ (normalized_level_pairing_pull 𝔠 g s z).trans (c s z)⟩

theorem level_approx_iff_gen_dist_le {x : CompletedSubspaceFamily Λ M} {f : ℕ} {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) {ε : ℝ} :
    IsReductionCompatible Λ x.1 f 𝔟 ε ↔ valuationDistance x (gen Λ f 𝔟 h) ≤ ε := by
  rw [family_dist_le_iff_pointwise]; exact and_iff_right h

open SaturatedGradedFamily in
theorem const_family_eq_gen_const (S : M.Sub Unit) : constantLift Λ S = gen Λ 0 (const S) (const_family_bounded_zero_defect S).1 :=
    ext fun _ ↦ (evaluation_fiber_const S _).symm

/-- Takes the infimum of normalized degrees among level approximations at a given tolerance. -/
def approximationDegree (x : CompletedSubspaceFamily Λ M) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (f : ℕ) (𝔟 : SaturatedGradedFamily M) (_ : IsReductionCompatible Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.degreeDefect / Λ.Q f)

omit [Infinite K] in
theorem degree_eq_iSup_approximation_degree (x : CompletedSubspaceFamily Λ M) : degreeDefect x = ⨆ ε ∈ Set.Ioi (0 : ℝ), approximationDegree x ε := rfl

theorem approximation_degree_le_of_gen_near {x : CompletedSubspaceFamily Λ M} {f : ℕ} {𝔟 : SaturatedGradedFamily M} {h : 𝔟.HasBoundedDegreeDefect} {ε : ℝ} (tendsto_of_approximation : valuationDistance x (gen Λ f 𝔟 h) ≤ ε) :
    approximationDegree x ε ≤ ENNReal.ofReal (𝔟.degreeDefect / Λ.Q f) := by
  unfold approximationDegree; exact iInf₂_le_of_le f 𝔟 (iInf_le_of_le ((level_approx_iff_gen_dist_le h).2 tendsto_of_approximation) le_rfl)

theorem degree_gen_le_normalized_degree (f : ℕ) (𝔟 : SaturatedGradedFamily M) (h : 𝔟.HasBoundedDegreeDefect) : degreeDefect (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.degreeDefect / Λ.Q f) := by
  rw [degree_eq_iSup_approximation_degree]; exact iSup₂_le fun ε hε ↦ approximation_degree_le_of_gen_near ((valuation_distance_self _).le.trans (le_of_lt hε))

theorem valuation_limit_comparison (x : CompletedSubspaceFamily Λ M) (hx : degreeDefect x ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in atTop,
    ∃ 𝔠 hc, valuationDistance x (gen Λ g 𝔠 hc) ≤ ε ∧ 𝔠.degreeDefect / Λ.Q g ≤ (degreeDefect x).toReal + ε := by
  have le : approximationDegree x ε ≤ degreeDefect x := by rw [degree_eq_iSup_approximation_degree]; exact le_iSup₂_of_le ε hε le_rfl
  have lt : approximationDegree x ε < ENNReal.ofReal ((degreeDefect x).toReal + ε) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le, ENNReal.ofReal_toReal hx]
    exact le.trans_lt (ENNReal.lt_add_right hx (ENNReal.ofReal_pos.2 hε).ne')
  simp only [approximationDegree, iInf_lt_iff] at lt
  obtain ⟨f, 𝔟, n, lt⟩ := lt
  filter_upwards [eventually_ge_atTop f] with g hg
  obtain ⟨𝔠, hc, e, d, -⟩ := nonempty_integral_realization n.1 hg
  refine ⟨𝔠, hc, ?_, ?_⟩
  · rw [e]; exact (level_approx_iff_gen_dist_le n.1).1 n
  · rw [d]
    exact ((ENNReal.ofReal_lt_ofReal_iff
      (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε)).1 lt).le

/-- Arbitrarily close approximants with degrees arbitrarily close to an upper bound imply that bound for the completed family. -/
theorem degree_le_of_approx_degree_le {x : CompletedSubspaceFamily Λ M} {c : ℝ}
    (h : ∀ ε > 0, ∃ f 𝔟 hb, valuationDistance x (gen Λ f 𝔟 hb) ≤ ε ∧ 𝔟.degreeDefect / Λ.Q f ≤ c + ε) : degreeDefect x ≤ ENNReal.ofReal c := by
  rw [degree_eq_iSup_approximation_degree]
  refine iSup₂_le fun ε hε ↦ ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  obtain ⟨f, 𝔟, hb, n, d⟩ := h (min ε δ) (lt_min hε (NNReal.coe_pos.2 hδ))
  calc approximationDegree x ε ≤ ENNReal.ofReal (𝔟.degreeDefect / Λ.Q f) := approximation_degree_le_of_gen_near (n.trans (min_le_left _ _))
  _ ≤ ENNReal.ofReal (c + δ) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right ε (δ : ℝ)])
  _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])

/-- A uniform upper bound on completed degrees passes to the limit of a converging sequence. -/
theorem degree_le_of_tendsto_dist_zero (x : ℕ → CompletedSubspaceFamily Λ M) (y : CompletedSubspaceFamily Λ M) (c : ℝ≥0∞) (h : Tendsto (fun i ↦ valuationDistance (x i) y) atTop (𝓝 0))
    (hc : ∀ i, degreeDefect (x i) ≤ c) : degreeDefect y ≤ c := by
  rcases eq_or_ne c ∞ with rfl | hc'
  · exact le_top
  rw [← ENNReal.ofReal_toReal hc']
  refine degree_le_of_approx_degree_le fun ε hε ↦ ?_
  obtain ⟨i, hi⟩ := (h.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨f, 𝔟, hb, n, d⟩ :=
    (valuation_limit_comparison (x i) (ne_top_of_le_ne_top hc' (hc i)) (half_pos hε)).exists
  refine ⟨f, 𝔟, hb, ?_, d.trans ?_⟩
  · linarith [valuation_distance_triangle y (x i) (gen Λ f 𝔟 hb), valuation_distance_comm y (x i)]
  · linarith [ENNReal.toReal_mono hc' (hc i)]

open Set in
/-- A uniform bound on the sum of two simultaneous approximation degrees and a nonnegative constant passes to the completed degrees. -/
theorem degree_add_le_of_common_approximants {u v : CompletedSubspaceFamily Λ M} {r c : ℝ} (hr : 0 ≤ r)
    (h : ∀ ε > 0, ∃ f 𝔞 𝔟 ha hb, valuationDistance u (gen Λ f 𝔞 ha) ≤ ε ∧ valuationDistance v (gen Λ f 𝔟 hb) ≤ ε ∧
      𝔞.degreeDefect / Λ.Q f + 𝔟.degreeDefect / Λ.Q f + r ≤ c + ε) : degreeDefect u + degreeDefect v + ENNReal.ofReal r ≤ ENNReal.ofReal c := by
  have key : ∀ ε ∈ Ioi (0 : ℝ), ∀ δ ∈ Ioi (0 : ℝ),
      approximationDegree u ε + ENNReal.ofReal r + approximationDegree v δ ≤ ENNReal.ofReal c := by
    intro ε hε δ hδ
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
    obtain ⟨f, 𝔞, 𝔟, ha, hb, nu, binaryDigitsToNat, d⟩ := h _ (lt_min (lt_min hε hδ) (NNReal.coe_pos.2 hη))
    have a0 := div_nonneg 𝔞.degree_defect_nonneg (level_scale_pos Λ f).le
    have boundWitness := div_nonneg 𝔟.degree_defect_nonneg (level_scale_pos Λ f).le
    calc _ ≤ ENNReal.ofReal (𝔞.degreeDefect / Λ.Q f) + ENNReal.ofReal r +
            ENNReal.ofReal (𝔟.degreeDefect / Λ.Q f) := by
          gcongr
          exacts [approximation_degree_le_of_gen_near (nu.trans ((min_le_left _ _).trans (min_le_left _ _))),
            approximation_degree_le_of_gen_near (binaryDigitsToNat.trans ((min_le_left _ _).trans (min_le_right _ _)))]
    _ = ENNReal.ofReal (𝔞.degreeDefect / Λ.Q f + 𝔟.degreeDefect / Λ.Q f + r) := by
          rw [← ENNReal.ofReal_add a0 hr, ← ENNReal.ofReal_add (add_nonneg a0 hr) boundWitness,
            add_right_comm]
    _ ≤ ENNReal.ofReal (c + η) :=
        ENNReal.ofReal_le_ofReal (d.trans (by linarith [min_le_right (min ε δ) (η : ℝ)]))
    _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])
  rw [degree_eq_iSup_approximation_degree, degree_eq_iSup_approximation_degree, add_right_comm, ENNReal.biSup_add nonempty_Ioi]
  exact ENNReal.biSup_add_biSup_le nonempty_Ioi nonempty_Ioi key

/-- Common-level approximations within η give approximations to both the join and the meet within twice η. -/
theorem dist_sup_inf_gen_le_two_mul {x y : CompletedSubspaceFamily Λ M} {f : ℕ} {𝔞 𝔟 : SaturatedGradedFamily M} {ha : 𝔞.HasBoundedDegreeDefect} {hb : 𝔟.HasBoundedDegreeDefect} {η : ℝ}
    (hParallelToFirstPair : valuationDistance x (gen Λ f 𝔞 ha) ≤ η) (ny : valuationDistance y (gen Λ f 𝔟 hb) ≤ η) :
    valuationDistance (x ⊔ y) (gen Λ f _ (ha.ofWeightedSteps hb)) ≤ 2 * η ∧ valuationDistance (x ⊓ y) (gen Λ f _ (ha.meet_closed hb)) ≤ 2 * η := by
  rw [gen_sup_eq f ha hb, gen_inf_eq f ha hb]
  have h1 : valuationDistance (x ⊔ y) (gen Λ f 𝔞 ha ⊔ gen Λ f 𝔟 hb) + valuationDistance (x ⊓ y) (gen Λ f 𝔞 ha ⊓ gen Λ f 𝔟 hb) ≤
      valuationDistance x (gen Λ f 𝔞 ha) + valuationDistance y (gen Λ f 𝔟 hb) := valuation_dist_sup_inf_le_add _ _ _ _
  have h2 : valuationDistance x (gen Λ f 𝔞 ha) + valuationDistance y (gen Λ f 𝔟 hb) ≤ 2 * η := by
    rw [two_mul]; exact add_le_add hParallelToFirstPair ny
  exact ⟨(le_add_of_nonneg_right (valuation_distance_nonneg _ _)).trans (h1.trans h2),
    (le_add_of_nonneg_left (valuation_distance_nonneg _ _)).trans (h1.trans h2)⟩

/-- Completed degree is submodular with respect to the join and meet. -/
theorem completed_degree_sup_add_inf_le (x y : CompletedSubspaceFamily Λ M) : degreeDefect (x ⊔ y) + degreeDefect (x ⊓ y) ≤ degreeDefect x + degreeDefect y := by
  rcases eq_or_ne (degreeDefect x) ∞ with hx | hx; · simp [hx]
  rcases eq_or_ne (degreeDefect y) ∞ with hy | hy; · simp [hy]
  suffices H : degreeDefect (x ⊔ y) + degreeDefect (x ⊓ y) + ENNReal.ofReal 0 ≤
      ENNReal.ofReal ((degreeDefect x).toReal + (degreeDefect y).toReal) by
    rwa [ENNReal.ofReal_zero, add_zero, ofReal_toReal_add_of_ne_top hx hy] at H
  refine degree_add_le_of_common_approximants le_rfl fun ε hε ↦ ?_
  obtain ⟨f, ⟨𝔞, ha, hAtomlessLaw, dist_last_first_eq_side⟩, 𝔟, hb, nb, hSecondDegreeBound⟩ :=
    ((valuation_limit_comparison x hx (half_pos hε)).and (valuation_limit_comparison y hy (half_pos hε))).exists
  have hd : (𝔞.ofWeightedSteps 𝔟).degreeDefect + (𝔞.meet_closed 𝔟).degreeDefect ≤ 𝔞.degreeDefect + 𝔟.degreeDefect := by simpa using SaturatedGradedFamily.drop ha hb ∅
  have h1 := div_le_div_of_nonneg_right hd (level_scale_pos Λ f).le
  rw [add_div, add_div] at h1
  refine ⟨f, _, _, ha.ofWeightedSteps hb, ha.meet_closed hb, ?_, ?_, by linarith⟩
  · linarith [(dist_sup_inf_gen_le_two_mul hAtomlessLaw nb).1]
  · linarith [(dist_sup_inf_gen_le_two_mul hAtomlessLaw nb).2]



end CompletedFamilyPairings
namespace CompletedFamilyPairings
open ContinuousValuedLattice CompletedSubspaceFamily MetricCone
variable {K : Type} [Field K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}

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

variable [Infinite K]

open SaturatedGradedFamily in
/-- Normalized pairing differences across levels obey a square root distance bound for the associated completed generators. -/
theorem level_pairing_sub_le_sqrt_gen_dist {f g : ℕ} {𝔞 𝔟 : SaturatedGradedFamily M} (ha : 𝔞.HasBoundedDegreeDefect) (hb : 𝔟.HasBoundedDegreeDefect) s z :
    𝔞.normalizedLevelPairing Λ f s z - 𝔟.normalizedLevelPairing Λ g s z ≤ radialNorm z * √(valuationDistance (gen Λ f 𝔞 ha) (gen Λ g 𝔟 hb)) := by
  obtain ⟨liftedLeftFamily, ha', e₁, -, c₁⟩ := nonempty_integral_realization (Λ := Λ) ha (le_max_left f g)
  obtain ⟨upperGradedFamily, hb', e₂, -, c₂⟩ := nonempty_integral_realization (Λ := Λ) hb (le_max_right f g)
  have key := bundle_slope_pairing_sub_le (projective_matrix_det_ne_zero (Λ.inverseIterate (max f g) s)) liftedLeftFamily upperGradedFamily ha' hb' (Λ.Q (max f g) • z)
  rw [radial_norm_smul] at key
  rw [← c₁, ← c₂, ← e₁, ← e₂, valuation_distance_eq_add_sub_inf, val_gen_eq_level_rank, val_gen_eq_level_rank, ← gen_inf_eq, val_gen_eq_level_rank, normalizedLevelPairing, normalizedLevelPairing,
    ← sub_div, div_le_iff₀ (level_scale_pos Λ _)]
  linarith

/-- An extension of the normalized level pairings satisfies a one-sided bound by the test norm times the square root of the family distance. -/
def IsCompletedPairing (s : OnePoint K) (z : M.F) (c : CompletedSubspaceFamily Λ M → ℝ) : Prop :=
  (∀ f 𝔟 h, c (gen Λ f 𝔟 h) = 𝔟.normalizedLevelPairing Λ f s z) ∧ ∀ x y, c x - c y ≤ radialNorm z * √(valuationDistance x y)

/-- Every choice of a point and test filtration admits a completed pairing. -/
theorem exists_completed_pairing (s : OnePoint K) (z : M.F) : ∃ c : CompletedSubspaceFamily Λ M → ℝ, IsCompletedPairing s z c := by
  obtain ⟨c, hc, nonexpansive⟩ := @exists_extension_of_sub_le_cost _ (Σ _ : ℕ, {𝔟 : SaturatedGradedFamily M // 𝔟.HasBoundedDegreeDefect}) ⟨⟨0, _, (SaturatedGradedFamily.const_family_bounded_zero_defect ⊤).1⟩⟩
    (fun x y : CompletedSubspaceFamily Λ M ↦ radialNorm z * √(valuationDistance x y)) (fun x ↦ by simp [valuation_distance_self])
    (fun x y w ↦ by simpa only [← mul_add] using mul_le_mul_of_nonneg_left (sqrt_rank_dist_triangle x y w) (radial_norm_nonneg z))
    (fun i ↦ gen Λ i.1 i.2.1 i.2.2) (fun i ↦ i.2.1.normalizedLevelPairing Λ i.1 s z) fun i j ↦ level_pairing_sub_le_sqrt_gen_dist i.2.2 j.2.2 s z
  exact ⟨c, fun f 𝔟 h ↦ hc ⟨f, 𝔟, h⟩, nonexpansive⟩

/-- A square root distance bound on function differences implies sequential continuity. -/
theorem tendsto_of_sqrt_rank_dist_bound {L} [Lattice L] [ContinuousValuedLattice L] {c : L → ℝ} {C : ℝ}
    (nonexpansive : ∀ x y, c x - c y ≤ C * √(valuationDistance x y)) {u : ℕ → L} {x : L} (h : Tendsto (fun n ↦ valuationDistance x (u n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ c (u n)) atTop (𝓝 (c x)) := by
  have h0 : Tendsto (fun n ↦ |C| * √(valuationDistance x (u n))) atTop (𝓝 0) := by simpa using h.sqrt.const_mul |C|
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ ?_) h0)
  have hC := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg (valuationDistance x (u n)))
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨(nonexpansive _ _).trans (by rwa [valuation_distance_comm]), (nonexpansive _ _).trans hC⟩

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

/-- Every completed family is a limit of a sequence of level generators. -/
theorem exists_gen_sequence_tendsto (x : CompletedSubspaceFamily Λ M) : ∃ (f : ℕ → ℕ) (𝔞 : ℕ → SaturatedGradedFamily M) (ha : ∀ n, (𝔞 n).HasBoundedDegreeDefect),
    Tendsto (fun n ↦ valuationDistance x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) := by
  obtain ⟨f, 𝔞, -, ha, -, -, lim, -⟩ := exists_ordered_gen_sequences (le_refl x)
  exact ⟨f, 𝔞, ha, lim⟩

section Level
omit [Infinite K]
variable (𝔟 : SaturatedGradedFamily M) (f : ℕ) (s : OnePoint K)

theorem normalized_level_pairing_level_zero (z : M.F) : 𝔟.normalizedLevelPairing Λ 0 s z = 𝔟.asymptoticJetPairing (projectiveChartMatrix s) z := by simp [SaturatedGradedFamily.normalizedLevelPairing, IsAdmissibleReindexing.Q]


theorem normalized_level_pairing_zero : 𝔟.normalizedLevelPairing Λ f s 0 = 0 := by
  rw [SaturatedGradedFamily.normalizedLevelPairing, smul_cone_origin, SaturatedGradedFamily.slope_pairing_zero (projective_matrix_det_ne_zero _), zero_div]

open ValuedFiltration SaturatedGradedFamily in
theorem normalized_level_pairing_shift (z : M.F) a : 𝔟.normalizedLevelPairing Λ f s (z.translateLevels a) = 𝔟.normalizedLevelPairing Λ f s z + a * 𝔟.endomorphismRank := by
  have hQ := (level_scale_pos Λ f).ne'
  have e : Λ.Q f • z.translateLevels a = (Λ.Q f • z).translateLevels ((Λ.Q f : ℝ) * a) := by
    ext b
    rw [smul_filtration_step (Λ.frobenius_Q_pos f).ne', step_translate_levels, step_translate_levels, smul_filtration_step (Λ.frobenius_Q_pos f).ne']
    field_simp
  rw [normalizedLevelPairing, normalizedLevelPairing, e, slope_pairing_shift (projective_matrix_det_ne_zero _), add_div, mul_assoc, mul_div_cancel_left₀ _ hQ]

/-- For ordered level families, the difference of normalized pairings is monotone in the test filtration. -/
theorem normalized_pairing_sub_mono_test {upperGradedFamily} (h : upperGradedFamily ≤ 𝔟) {z z'} (hz : ∀ a, z.step a ≤ z'.step a) :
    𝔟.normalizedLevelPairing Λ f s z - upperGradedFamily.normalizedLevelPairing Λ f s z ≤ 𝔟.normalizedLevelPairing Λ f s z' - upperGradedFamily.normalizedLevelPairing Λ f s z' := by
  simp only [SaturatedGradedFamily.normalizedLevelPairing, div_sub_div_same]
  refine div_le_div_of_nonneg_right (SaturatedGradedFamily.slope_pairing_sub_mono (projective_matrix_det_ne_zero _) 𝔟 upperGradedFamily h fun a ↦ ?_) (level_scale_pos Λ f).le
  simpa only [ValuedFiltration.smul_filtration_step (Λ.frobenius_Q_pos f).ne'] using hz _


end Level

namespace IsCompletedPairing
variable {s : OnePoint K} {z z' : M.F} {c c' : CompletedSubspaceFamily Λ M → ℝ}

theorem tendsto_defect_sequence (h : IsCompletedPairing s z c) {x : CompletedSubspaceFamily Λ M} {f : ℕ → ℕ} {𝔞 : ℕ → SaturatedGradedFamily M} {ha : ∀ n, (𝔞 n).HasBoundedDegreeDefect}
    (lim : Tendsto (fun n ↦ valuationDistance x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (𝔞 n).normalizedLevelPairing Λ (f n) s z) atTop (𝓝 (c x)) :=
  (tendsto_of_sqrt_rank_dist_bound h.2 lim).congr fun _ ↦ h.1 _ _ _

theorem constantLift (h : IsCompletedPairing s z c) (S : M.Sub Unit) : c (constantLift Λ S) = conePairing (ValuedFiltration.unitStep S) z := by
  rw [const_family_eq_gen_const, h.1, normalized_level_pairing_level_zero, SaturatedGradedFamily.const_slope_pairing_eq (projective_matrix_det_ne_zero s)]

theorem inducedConstruction (h : IsCompletedPairing s 0 c) (x : CompletedSubspaceFamily Λ M) : c x = 0 := by
  obtain ⟨f, 𝔞, ha, lim⟩ := exists_gen_sequence_tendsto x
  exact tendsto_nhds_unique (by simpa only [normalized_level_pairing_zero] using h.tendsto_defect_sequence lim) tendsto_const_nhds

theorem translateLevels {a : ℝ} (h : IsCompletedPairing s z c) (h' : IsCompletedPairing s (z.translateLevels a) c') (x : CompletedSubspaceFamily Λ M) :
    c' x = c x + a * val x := by
  obtain ⟨f, 𝔞, ha, lim⟩ := exists_gen_sequence_tendsto x
  exact tendsto_nhds_unique (by simpa only [normalized_level_pairing_shift] using h'.tendsto_defect_sequence lim)
    (by simpa only [val_gen_eq_level_rank] using (h.tendsto_defect_sequence lim).add ((tendsto_val_of_tendsto lim).const_mul a))

theorem rank_increment_monotone (h : IsCompletedPairing s z c) (h' : IsCompletedPairing s z' c') {x y : CompletedSubspaceFamily Λ M} (hxy : y ≤ x)
    (hz : ∀ a, z.step a ≤ z'.step a) : c x - c y ≤ c' x - c' y := by
  obtain ⟨f, 𝔞, 𝔟, ha, hb, hle, la, lb⟩ := exists_ordered_gen_sequences hxy
  exact le_of_tendsto_of_tendsto' ((h.tendsto_defect_sequence la).sub (h.tendsto_defect_sequence lb)) ((h'.tendsto_defect_sequence la).sub (h'.tendsto_defect_sequence lb))
    fun n ↦ normalized_pairing_sub_mono_test (𝔞 n) (f n) s (hle n) hz

end IsCompletedPairing

end CompletedFamilyPairings
end PolynomialFiltrations
end Shukta
end
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace PolynomialFiltrations
variable {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}

namespace CompletedSubspaceFamily
/-- There exists a pairing extending the normalized level values with the stated square root distance bound. -/
theorem exists_pairing_extending_level (s : OnePoint K) (z : M.F) : ∃ c : CompletedSubspaceFamily Λ M → ℝ,
    (∀ f 𝔟 h, c (gen Λ f 𝔟 h) = 𝔟.normalizedLevelPairing Λ f s z) ∧
      ∀ x y, c x - c y ≤ radialNorm z * √(ContinuousValuedLattice.valuationDistance x y) :=
  CompletedFamilyPairings.exists_completed_pairing s z
def asymptoticJetPairing (s : OnePoint K) (z : M.F) : CompletedSubspaceFamily Λ M → ℝ := (exists_pairing_extending_level s z).choose
theorem completed_pairing_gen (s : OnePoint K) (z : M.F) (f : ℕ) (𝔟 : SaturatedGradedFamily M) (h : 𝔟.HasBoundedDegreeDefect) :
    asymptoticJetPairing s z (gen Λ f 𝔟 h) = 𝔟.normalizedLevelPairing Λ f s z :=
  (exists_pairing_extending_level s z).choose_spec.1 ..
theorem bundle_slope_pairing_sub_le (s : OnePoint K) (z : M.F) (x y : CompletedSubspaceFamily Λ M) :
    asymptoticJetPairing s z x - asymptoticJetPairing s z y ≤ radialNorm z * √(ContinuousValuedLattice.valuationDistance x y) :=
  (exists_pairing_extending_level s z).choose_spec.2 ..
private theorem is_completed_pairing_chosen (s) (z : M.F) : CompletedFamilyPairings.IsCompletedPairing s z (asymptoticJetPairing (Λ := Λ) s z) :=
  (exists_pairing_extending_level s z).choose_spec
theorem degree_gen_le_normalized_degree (f : ℕ) (𝔟 : SaturatedGradedFamily M) (h : 𝔟.HasBoundedDegreeDefect) :
    degreeDefect (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.degreeDefect / Λ.Q f) :=
  CompletedFamilyPairings.degree_gen_le_normalized_degree ..
theorem completed_degree_const_eq_zero (S : M.Sub Unit) : degreeDefect (constantLift Λ S) = 0 := nonpos_iff_eq_zero.1 <| by
  rw [CompletedFamilyPairings.const_family_eq_gen_const]
  exact (CompletedFamilyPairings.degree_gen_le_normalized_degree ..).trans (by simp [(SaturatedGradedFamily.const_family_bounded_zero_defect S).2])
theorem degree_le_of_tendsto_dist_zero (x : ℕ → CompletedSubspaceFamily Λ M) (y : CompletedSubspaceFamily Λ M) (c : ℝ≥0∞)
    (h : Tendsto (fun i ↦ ContinuousValuedLattice.valuationDistance (x i) y) atTop (𝓝 0))
    (hc : ∀ i, degreeDefect (x i) ≤ c) : degreeDefect y ≤ c :=
  CompletedFamilyPairings.degree_le_of_tendsto_dist_zero _ _ _ h hc
theorem valuation_limit_comparison (x : CompletedSubspaceFamily Λ M) (h : degreeDefect x ≠ ∞) {ε} (hε : 0 < ε) f₀ :
    ∃ f ≥ f₀, ∃ 𝔟, IsReductionCompatible Λ x.1 f 𝔟 ε ∧ 𝔟.degreeDefect / Λ.Q f ≤ (degreeDefect x).toReal + ε := by
  obtain ⟨g, ⟨𝔠, hc, hd, hq⟩, hg⟩ :=
    ((CompletedFamilyPairings.valuation_limit_comparison x h hε).and (eventually_ge_atTop f₀)).exists
  exact ⟨g, hg, 𝔠, (CompletedFamilyPairings.level_approx_iff_gen_dist_le hc).2 hd, hq⟩
theorem completed_degree_sup_add_inf_le (x y : CompletedSubspaceFamily Λ M) : degreeDefect (x ⊔ y) + degreeDefect (x ⊓ y) ≤ degreeDefect x + degreeDefect y :=
  CompletedFamilyPairings.completed_degree_sup_add_inf_le ..
theorem pairing_const_family_eq_inner (s : OnePoint K) (z : M.F) (S : M.Sub Unit) :
    asymptoticJetPairing s z (constantLift Λ S) = conePairing (ValuedFiltration.unitStep S) z :=
  (is_completed_pairing_chosen s z).constantLift S
theorem slope_pairing_zero (s : OnePoint K) (x : CompletedSubspaceFamily Λ M) : asymptoticJetPairing s (0 : M.F) x = 0 :=
  (is_completed_pairing_chosen s 0).inducedConstruction x
theorem slope_pairing_shift (s : OnePoint K) (z : M.F) (a : ℝ) (x : CompletedSubspaceFamily Λ M) :
    asymptoticJetPairing s (z.translateLevels a) x = asymptoticJetPairing s z x + a * val x :=
  (is_completed_pairing_chosen s z).translateLevels (is_completed_pairing_chosen s (z.translateLevels a)) x
theorem slope_pairing_sub_mono (s : OnePoint K) {x y : CompletedSubspaceFamily Λ M} (h : y ≤ x) {z z' : M.F}
    (hz : ∀ a, z.step a ≤ z'.step a) :
    asymptoticJetPairing s z x - asymptoticJetPairing s z y ≤ asymptoticJetPairing s z' x - asymptoticJetPairing s z' y :=
  (is_completed_pairing_chosen s z).rank_increment_monotone (is_completed_pairing_chosen s z') h hz
end CompletedSubspaceFamily
end PolynomialFiltrations
end Shukta
end
end
end
