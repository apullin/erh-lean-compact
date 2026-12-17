module

public import Shukta.PolynomialFiltration.DivisorFiberConvolution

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
  let P (x y : M.F) := ∀ m, ∀ w ∈ (integerStep x m).unitSubmodule, p w ∈ (integerStep y m).unitSubmodule
  P c.z c'.z ∧ P c.z' c'.z'

section Projection
variable {p : M.W →ₗ[K] M.W} {B : M.Sub Unit} (ker : ∀ w, w ∈ B.unitSubmodule ↔ p w = 0) (cellGradeComplement : ∀ w, w - p w ∈ B.unitSubmodule)
  {c c' : IntegralOppositePair M} (h : PreservesCellSteps p c c') (h' : PreservesCellSteps p c' c')

variable {n : ℕ} {N : ℤ}

open Finset in
include h in
private theorem map_cell_proj_eq_proj_map (m : ℤ) (w : M.W) : p (uniformEventProb c m w) = uniformEventProb c' m (p w) := by
  have hc l := grade_component_eq_self_of_mem (h.1 l _ (grade_component_mem_step c l w)) (h.2 (-l) _ (grade_component_mem_opposite c l w))
  rw [← sum_fiber_dens_eq_one c w]
  simp only [map_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  obtain rfl | hl := eq_or_ne m l
  · rw [grade_component_idempotent, hc]
  rw [grade_component_other_eq_zero c hl, map_zero, ← hc l, grade_component_other_eq_zero c' hl]

include ker cellGradeComplement h h' in
private theorem cell_retract_le_of_ker_le {V : M.Sub Unit} (hV : B ≤ V) : c.localAssociatedGradedSubspace Unit V ≤ c'.localAssociatedGradedSubspace Unit V := by
  have hB := le_of_unit_submodule_le fun b hb ↦ by
    rw [← sum_fiber_dens_eq_one c' b]
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    rw [← grade_component_idempotent c' m b]
    refine component_mem_graded_subspace (unit_submodule_mono hV ((ker _).2 ?_)) (grade_component_mem_step ..)
    rw [map_cell_proj_eq_proj_map h', (ker b).1 hb, map_zero]
  rw [graded_subspace_eq_iSup]
  refine iSup_le fun m ↦ le_of_unit_submodule_le fun w hw ↦ ?_
  rw [← sub_add_cancel w (p w)]
  refine add_mem (unit_submodule_mono hB (cellGradeComplement _)) ?_
  rw [graded_subspace_eq_iSup]
  refine unit_submodule_mono (le_iSup _ m) ?_
  refine ⟨?_, h.2 _ _ hw.2⟩
  obtain ⟨a, ha, hb⟩ := mem_unit_sup_iff_exists_sub.1 hw.1
  refine mem_unit_sup_iff_exists_sub.2 ⟨p a, ⟨?_, h.1 _ _ ha.2⟩, by simpa using h.1 _ _ hb⟩
  simpa using sub_mem ha.1 (unit_submodule_mono hV (cellGradeComplement a))

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedGradedFamily M)

include hg ker cellGradeComplement h h' in
/-- The directed rank defect between the specializations is at most twice the rank of the projection kernel. -/
private theorem specialization_rel_le_two_mul_rank : ContinuousValuedLattice.rel (𝔟.gradedJetEvaluation g c) (𝔟.gradedJetEvaluation g c') ≤ 2 * subspaceRank B := by
  have rank {ι} [Fintype ι] J {X Y : M.Sub ι} (hy : Y ≤ X) := by
    have t := ContinuousValuedLattice.rel_le_rel_of_left_le (inf_le_right : J ⊓ X ≤ X) Y
    simp only [ContinuousValuedLattice.rel, lattice_val_eq_subspace_rank, inf_assoc, inf_eq_right.2 hy] at t
    exact t
  let R := max c.R c'.R
  let F m := integerStep c.z m ⊓ integerStep c'.z m
  let n := 2 * R + 1
  let E := rowBasisProductSubspace 𝔟 F g n R
  have hE : E ≤ truncateAtLevel (integerStep c.z) n R :=
    inf_le_right.trans (step_window_mono fun _ ↦ inf_le_left)
  have hlg : 𝔟.endomorphismRank - subspaceRank (lead c n R E) ≤ subspaceRank B := by
    have hΓ : Antitone F := (integer_step_antitone _).inf (integer_step_antitone _)
    have e := rank_filtered_jets_sub_eq_fiber_rank 𝔟 F hg (n := 2 * R) (N := R)
      (bot_unique <| inf_le_left.trans_eq (integer_step_eq_bot_of_radius_lt c.int (by omega)))
      (top_unique <| le_inf (integer_step_eq_top_of_le_neg_radius c.int (by omega)).ge
        (integer_step_eq_top_of_le_neg_radius c'.int (by omega)).ge)
    have bound := rank (𝔟.jetFiber g n)
      (le_inf (step_window_succ_le hΓ n R) (step_window_mono (s' := integerStep c.z) fun _ ↦ inf_le_left))
    replace bound := bound.trans (c := subspaceRank B) (by
      let f : ℕ → ℝ := fun i ↦ subspaceRank (integerStep c'.z (R + 1 - i) ⊓ B)
      simp [F, truncateAtLevel, coordinate_product_inf, rank_coordinate_product_eq_sum, ← Finset.sum_sub_distrib]
      refine le_trans (b := ∑ i : Fin n, (f (i + 1) - f i)) (Finset.sum_le_sum fun i _ ↦ ?_) ?_
      · simp [f]
        rw [add_sub_right_comm]
        generalize (R : ℤ) - (i : ℤ) = m
        rw [inf_right_comm, inf_eq_right.2 (integer_step_antitone c.z (by omega))]
        have hs := integer_step_antitone c'.z (show m ≤ m + 1 by omega)
        let X := integerStep c'.z (m + 1)
        let Y := integerStep c'.z m ⊓ B
        let U := integerStep c.z (m + 1) ⊓ integerStep c'.z m
        have hu : U ≤ X ⊔ Y := le_of_unit_submodule_le fun w hw ↦ by
          have hw' := h.1 _ w hw.1
          exact mem_unit_sup_iff_exists_sub.2 ⟨_, hw', sub_mem hw.2 (unit_submodule_mono hs hw'), cellGradeComplement w⟩
        have h1 := subspace_rank_modular U X
        have h2 := subspace_rank_modular X Y
        have h3 := subspace_rank_mono (sup_le hu (le_sup_left : X ≤ X ⊔ Y))
        rw [inf_assoc, inf_eq_right.2 hs] at h1
        rw [← inf_assoc, inf_eq_left.2 hs] at h2
        linarith
      · rw [Fin.sum_univ_eq_sum_range (fun i ↦ f (i + 1) - f i), Finset.sum_range_sub]
        exact (sub_le_self _ ENNReal.toReal_nonneg).trans (subspace_rank_mono inf_le_right))
    rw [rank_lead_eq_rank_sub hE]
    simp only [E, F, n, rowBasisProductSubspace, inf_assoc] at *
    linarith
  rw [← rank_leading_fiber 𝔟 hg c] at hlg
  have H (d : IntegralOppositePair M) (hd : d.R ≤ R) :
      lead d n R (rowBasisProductSubspace 𝔟 (integerStep d.z) g n R) = leadingFiber 𝔟 g d :=
    lead_eq_leading_fiber_of_bounds 𝔟 hg (by omega) (by omega)
  have hG := (lead_subspace_mono (S := E) (le_inf inf_le_left hE)).trans_eq (H c (le_max_left ..))
  have hG' : lead c n R E ≤ leadingFiber 𝔟 g c' ⊔ B := by
    rw [← H c' (le_max_right ..)]
    refine le_of_unit_submodule_le fun w hw ↦ ?_
    obtain ⟨x, hx, rfl⟩ := (mem_lead_iff_exists_leading_sum hE).1 hw
    refine mem_unit_sup_iff_exists_sub.2 ⟨leadingSum c' n R x,
      (mem_lead_iff_exists_leading_sum inf_le_right).2 ⟨x, ⟨hx.1, ?_⟩, rfl⟩, ?_⟩
    · exact mem_step_window_iff.2 fun i ↦ (mem_step_window_iff.1 hx.2 i).2
    rw [leadingSum, leadingSum, ← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun i _ ↦ (ker _).2 (by rw [map_sub, map_cell_proj_eq_proj_map h, map_cell_proj_eq_proj_map h', sub_self])
  simp only [cell_specialization_eq_swapped_retract]
  have h1 := rank ((swap c).localAssociatedGradedSubspace Unit (leadingFiber 𝔟 g c)) ((swap c').associated_graded_monotone Unit
    (le_sup_left : leadingFiber 𝔟 g c' ≤ leadingFiber 𝔟 g c' ⊔ B))
  have h2 := subspace_rank_mono (le_inf ((swap c).associated_graded_monotone Unit hG) (((swap c).associated_graded_monotone Unit hG').trans
    (cell_retract_le_of_ker_le (c := swap c) (c' := swap c') ker cellGradeComplement ⟨h.2, h.1⟩ ⟨h'.2, h'.1⟩ le_sup_right)))
  have h3 := subspace_rank_modular (leadingFiber 𝔟 g c') B
  have h4 : 0 ≤ subspaceRank (leadingFiber 𝔟 g c' ⊓ B) := ENNReal.toReal_nonneg
  simp [IntegralOppositePair.associated_graded_rank_eq] at h1 h2
  simp only [ContinuousValuedLattice.rel, lattice_val_eq_subspace_rank, IntegralOppositePair.associated_graded_rank_eq]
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
  simp [gradedJetEvaluation, shiftedMeet, change_coordinates_jet_fiber]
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
  have hc : IsCompl A.unitSubmodule B.unitSubmodule :=
    ⟨Submodule.disjoint_def.2 fun w ha hb ↦ mem_unit_bot_iff.1 (hAB.inf_eq_bot ▸ mem_unit_inf_iff.2 ⟨ha, hb⟩),
      codisjoint_iff.2 (top_unique fun w _ ↦ Submodule.mem_sup.2
        (mem_unit_sup_iff_exists_add.1 (hAB.sup_eq_top.symm ▸ mem_unit_top w)))⟩
  let p := A.unitSubmodule.projection B.unitSubmodule hc
  have key {S} (hS : IsSplitBy A B S) {S'} (hS' : S ⊓ A ≤ S') w (hw : w ∈ S.unitSubmodule) : p w ∈ S'.unitSubmodule := by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_unit_sup_iff_exists_add.1 (hS ▸ hw)
    rw [map_add, Submodule.projection_apply_of_mem_left hc ha.2, (Submodule.projection_apply_eq_zero_iff hc).2 hb.2, add_zero]
    exact unit_submodule_mono hS' ha
  have H := specialization_rel_le_two_mul_rank (p := p) (B := B)
    (fun _ ↦ (Submodule.projection_apply_eq_zero_iff hc).symm) (Submodule.sub_projection_mem hc)
    ⟨fun m ↦ key (hs m).1 ((he m).1.le.trans inf_le_left), fun m ↦ key (hs m).2.1 ((he m).2.le.trans inf_le_left)⟩
    ⟨fun m ↦ key (hs m).2.2.1 inf_le_left, fun m ↦ key (hs m).2.2.2 inf_le_left⟩ hg 𝔟
  simp only [ContinuousValuedLattice.valuation_distance_eq_add_sub_inf, ContinuousValuedLattice.rel,
    RankedSubspaceSystem.lattice_val_eq_subspace_rank, rank_cell_specialization hg] at H ⊢
  linarith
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
instance instPartialOrder : PartialOrder (CompletedSubspaceFamily Λ M) := Subtype.partialOrder _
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
theorem eval_pull_succ_eq (𝔟 : SaturatedGradedFamily M) (f : ℕ) : (𝔟.pull Λ).at Λ (f + 1) = 𝔟.at Λ f := by
  funext s
  simp [SaturatedGradedFamily.at, 𝔟.frobenius_pull_evaluation_fiber Λ _ (projective_coordinates_ne_zero _),
    ← Λ.projective_coordinates_up_one, Λ.up_one_inverse_iterate_succ]

theorem exists_level_approx_of_level_le (Λ : IsAdmissibleReindexing K) f {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) :
    ∀ᶠ g in atTop, ∃ 𝔠 hc, CompletedSubspaceFamily.gen Λ g 𝔠 hc = CompletedSubspaceFamily.gen Λ f 𝔟 h ∧
    𝔠.degreeDefect / Λ.Q g = 𝔟.degreeDefect / Λ.Q f ∧ ∀ s z, 𝔠.normalizedLevelPairing Λ g s z = 𝔟.normalizedLevelPairing Λ f s z := by
  refine eventually_atTop.2 ⟨f, fun g hfg ↦ ?_⟩
  induction g, hfg using Nat.le_induction with
  | base => aesop
  | succ g _ ih =>
    obtain ⟨𝔠, hc, e, d, c⟩ := ih
    have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
    refine ⟨𝔠.pull Λ, (𝔠.frobenius_pull_degree_defect Λ).2.1.2 hc, (Subtype.ext (eval_pull_succ_eq 𝔠 g)).trans e, ?_, fun s z ↦ ?_⟩
    all_goals
      simp only [← d, ← c]
      simp only [(𝔠.frobenius_pull_degree_defect Λ).2.2, SaturatedGradedFamily.normalizedLevelPairing,
        IsAdmissibleReindexing.Q, pow_succ', Nat.cast_mul, mul_smul,
        SaturatedGradedFamily.slope_pairing_frobenius_pullback, Λ.up_one_inverse_iterate_succ,
        NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq.ne']

theorem exists_common_level_approximations (x y : CompletedSubspaceFamily Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ f 𝔞 𝔟, IsReductionCompatible Λ x.1 f 𝔞 ε ∧ IsReductionCompatible Λ y.1 f 𝔟 ε := by
  obtain ⟨f, _, ha, hx⟩ := x.2 ε hε
  obtain ⟨g, _, hb, hy⟩ := y.2 ε hε
  obtain ⟨i, ⟨a, h, e, -⟩, b, k, d, -⟩ :=
    ((exists_level_approx_of_level_le Λ f ha).and (exists_level_approx_of_level_le Λ g hb)).exists
  refine ⟨i, a, b, ?_⟩
  simp_all [IsReductionCompatible, CompletedSubspaceFamily.gen, CompletedSubspaceFamily]


theorem val_eval_eq_family_val (x : CompletedSubspaceFamily Λ M) (s : OnePoint K) : val (x.1 s) = x.endomorphismRank := by
  show val (x.1 s) = val (x.1 .infty)
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨f, 𝔟, h⟩ := x.2 (ε / 2) (half_pos hε)
  have H t := (abs_val_sub_val_le_valuation_distance _ _).trans (h.2 t)
  simp only [SaturatedGradedFamily.at, RankedSubspaceSystem.lattice_val_eq_subspace_rank,
    𝔟.rank_evaluation_fiber_eq_asymptotic (projective_coordinates_ne_zero _), abs_le, Real.dist_eq] at H ⊢
  grind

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

theorem dist_inf_le_add_dist {L} [Lattice L] [ContinuousValuedLattice L] {a b c d : L} {ε}
    (h : valuationDistance a b ≤ ε) (h' : valuationDistance c d ≤ ε) :
    valuationDistance (a ⊓ c) (b ⊓ d) ≤ ε + ε ∧ valuationDistance (a ⊔ c) (b ⊔ d) ≤ ε + ε :=
  have H := (valuation_dist_sup_inf_le_add a b c d).trans (add_le_add h h')
  ⟨le_of_add_le_of_nonneg_right H (valuation_distance_nonneg ..),
   le_of_add_le_of_nonneg_left H (valuation_distance_nonneg ..)⟩

theorem rank_inf_ge_of_cofinite (x y : CompletedSubspaceFamily Λ M) {c} (h : ∀ᶠ s in cofinite, c ≤ val (x.1 s ⊓ y.1 s))
    (s : OnePoint K) : c ≤ val (x.1 s ⊓ y.1 s) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := exists_common_level_approximations x y (show 0 < ε / 4 by positivity)
  have H t := abs_le.1 ((abs_val_sub_val_le_valuation_distance _ _).trans (dist_inf_le_add_dist (ha.2 t) (hb.2 t)).1)
  have hrk : c - ε / 2 ≤ (𝔞.meet_closed 𝔟).endomorphismRank :=
    ge_of_tendsto ((SaturatedGradedFamily.tendsto_subspace_inf ha.1 hb.1).comp (Function.Injective.tendsto_cofinite (Option.map_injective (Λ.φ.symm.injective.iterate f))))
      (h.mono fun t ht ↦ by linarith! [H t])
  linarith! [H s, SaturatedGradedFamily.asymptotic_inf_rank_le_fiber_rank 𝔞 𝔟 (projective_coordinates_ne_zero (Λ.inverseIterate f s))]

theorem le_of_rel_tendsto_zero_sandwich {x y : CompletedSubspaceFamily Λ M} {δ : OnePoint K → ℝ} (hδ : Tendsto δ cofinite (𝓝 0))
    (h : ∀ s, rel (x.1 s) (y.1 s) ≤ δ s) : x ≤ y := fun s ↦
  le_of_rel_nonpos (le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ by
    simp only [rel, val_eval_eq_family_val] at h ⊢
    exact sub_le_comm.1 (rank_inf_ge_of_cofinite x y
      ((hδ.eventually (eventually_le_nhds hε)).mono fun t ht ↦ sub_le_comm.1 ((h t).trans ht)) s))

theorem tendsto_val_of_cofinite_dist_zero {c : CompletedSubspaceFamily Λ M} {g : OnePoint K → M.Sub Unit}
    (h : Tendsto (fun s ↦ valuationDistance (c.1 s) (g s)) cofinite (𝓝 0)) : Tendsto (fun s ↦ val (g s)) cofinite (𝓝 c.endomorphismRank) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun s ↦ ?_) h
  rw [dist_comm, ← val_eval_eq_family_val c s]
  exact abs_val_sub_val_le_valuation_distance _ _
end CompletedFamilyLattice

namespace CompletedSubspaceFamily
open CompletedFamilyLattice ContinuousValuedLattice
theorem exists_universal_filtered_tuple {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : CompletedSubspaceFamily Λ M, ∀ᶠ s in cofinite, valuationDistance (c.1 s) (g s) ≤ ε) :
    ∃ c : CompletedSubspaceFamily Λ M, Tendsto (fun s ↦ valuationDistance (c.1 s) (g s)) cofinite (𝓝 0) := by
  obtain ⟨δ, _, hp, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose c hc using fun n ↦ h (δ n) (hp n)
  have H m n s : valuationDistance ((c m).1 s) ((c n).1 s) ≤ δ m + δ n := by
    have ev := ((hc m).and (hc n)).mono fun t ht ↦
      (valuation_distance_triangle ..).trans (add_le_add ht.1 ((valuation_distance_comm ..).trans_le ht.2))
    simp only [valuation_distance_eq_add_sub_inf, val_eval_eq_family_val] at ev ⊢
    rw [sub_le_comm, ← div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
    exact rank_inf_ge_of_cofinite _ _ (ev.mono fun t ht ↦ by linarith) s
  letI := valuationMetricSpace (L := M.Sub Unit)
  letI := completeSpace_of_valuation_metric (L := M.Sub Unit)
  have C s : CauchySeq fun n ↦ (c n).1 s := Metric.cauchySeq_iff.2 fun ε hε ↦ by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (half_pos hε)))
    exact ⟨k, fun m hm n hn ↦ (H m n s).trans_lt (by grind)⟩
  choose b hb using fun s ↦ cauchySeq_tendsto_of_complete (C s)
  have key n s : valuationDistance (b s) ((c n).1 s) ≤ δ n := by
    simpa using! le_of_tendsto_of_tendsto' ((hb s).dist tendsto_const_nhds) (lim.add_const (δ n)) (fun m ↦ H m n s)
  refine ⟨⟨b, is_approximable_of_uniform_limits fun ε hε ↦ ?_⟩, tendsto_order.2
    ⟨fun a ha ↦ .of_forall fun s ↦ ha.trans_le (valuation_distance_nonneg ..), fun a ha ↦ ?_⟩⟩
  · obtain ⟨k, hk⟩ := (lim.eventually (gt_mem_nhds hε)).exists
    exact ⟨c k, fun s ↦ (key k s).trans hk.le⟩
  · obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds (half_pos ha))).exists
    exact (hc n).mono fun s hs ↦ (valuation_distance_triangle ..).trans_lt
      ((add_le_add (key n s) hs).trans_lt (by linarith))

theorem is_approximable_const_family (S : M.Sub Unit) : IsUniformlyApproximable Λ fun _ ↦ S := by
  have h := is_approximable_family_at_level (Λ := Λ) (SaturatedGradedFamily.const_family_bounded_zero_defect S).1 0
  unfold SaturatedGradedFamily.at at h
  simpa [SaturatedGradedFamily.evaluation_fiber_const] using h

theorem exists_completed_upper_bound_with_rank_limit (a : ℕ → CompletedSubspaceFamily Λ M) (h : Monotone a) (hb : BddAbove (Set.range fun n ↦ endomorphismRank (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n ↦ endomorphismRank (a n)) atTop (𝓝 (endomorphismRank b)) := by
  have lim := fun s ↦ by
    simpa only [val_eval_eq_family_val] using NormalizedCompleteValuedLattice.tendsto_val_iSup_of_monotone (fun m n hmn ↦ h hmn s : Monotone fun n ↦ (a n).1 s)
  have u n s := le_iSup (fun n ↦ (a n).1 s) n
  exact ⟨⟨_, is_approximable_of_rank_dist_limit lim fun n s ↦ .inl (u n s)⟩, u, lim _⟩

theorem exists_completed_lower_bound_with_rank_limit (a : ℕ → CompletedSubspaceFamily Λ M) (h : Antitone a) (hb : BddBelow (Set.range fun n ↦ endomorphismRank (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n ↦ endomorphismRank (a n)) atTop (𝓝 (endomorphismRank b)) := by
  have lim := fun s ↦ by
    simpa only [val_eval_eq_family_val] using NormalizedCompleteValuedLattice.tendsto_val_iInf_of_antitone (fun m n hmn ↦ h hmn s : Antitone fun n ↦ (a n).1 s)
  exact ⟨⟨_, is_approximable_of_rank_dist_limit lim fun n s ↦ .inr (iInf_le _ n)⟩, fun n s ↦ iInf_le _ n, lim _⟩
end CompletedSubspaceFamily

namespace CompletedFamilyLattice
open ContinuousValuedLattice

open SaturatedGradedFamily in
theorem tendsto_level_inf_eval_dist_zero {𝔞 𝔟 : SaturatedGradedFamily M} (ha : 𝔞.HasBoundedDegreeDefect) (hb : 𝔟.HasBoundedDegreeDefect) f :
    Tendsto (fun s ↦ valuationDistance ((𝔞.meet_closed 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 0) ∧
      Tendsto (fun s ↦ valuationDistance ((𝔞.ofWeightedSteps 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s)) cofinite (𝓝 0) := by

  have := ((tendsto_subspace_inf ha hb).comp (Function.Injective.tendsto_cofinite (Option.map_injective (Λ.φ.symm.injective.iterate f)))).sub_const (𝔞.meet_closed 𝔟).endomorphismRank
  rw [sub_self] at this
  constructor <;> refine this.congr fun s ↦ ?_
  case' left =>
    rw [valuation_distance_eq_sub_of_le (le_inf ?_ ?_)]
    rotate_left
    · exact evaluation_fiber_mono (fun _ ↦ inf_le_left) _
    · exact evaluation_fiber_mono (fun _ ↦ inf_le_right) _
  case' right =>
    rw [valuation_distance_comm, valuation_distance_eq_sub_of_le (sup_le ?_ ?_)]
    rotate_left
    · exact evaluation_fiber_mono le_saturated_join_left _
    · exact evaluation_fiber_mono le_saturated_join_right _
  all_goals
    have H := val_sup_add_val_inf (𝔞.at Λ f s) (𝔟.at Λ f s)
    simp only [SaturatedGradedFamily.at, RankedSubspaceSystem.lattice_val_eq_subspace_rank,
      rank_evaluation_fiber_eq_asymptotic _ (projective_coordinates_ne_zero _)] at H ⊢
    linarith! [asymptotic_rank_join_add_inf ha hb]

open CompletedSubspaceFamily in
theorem exists_cofinite_pointwise_inf (x y : CompletedSubspaceFamily Λ M) :
    (∃ m : CompletedSubspaceFamily Λ M, Tendsto (fun s ↦ valuationDistance (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0)) ∧
      ∃ j : CompletedSubspaceFamily Λ M, Tendsto (fun s ↦ valuationDistance (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) := by
  constructor <;> refine exists_universal_filtered_tuple fun ε hε ↦ ?_
  all_goals
    have e : 0 < ε / 3 := by positivity
    obtain ⟨f, a, b, ⟨ha, hx⟩, hb, hy⟩ := exists_common_level_approximations x y e
    have lim := tendsto_level_inf_eval_dist_zero (Λ := Λ) ha hb f
    have H s := dist_inf_le_add_dist (hx s) (hy s)
  case' left =>
    refine ⟨gen Λ f _ (ha.meet_closed hb), (lim.1.eventually (Iic_mem_nhds e)).mono fun s hs ↦ ?_⟩
    have h := (H s).1
  case' right =>
    refine ⟨gen Λ f _ (ha.ofWeightedSteps hb), (lim.2.eventually (Iic_mem_nhds e)).mono fun s hs ↦ ?_⟩
    have h := (H s).2
  all_goals
    rw [valuation_distance_comm] at h
    refine (valuation_distance_triangle _ _ _).trans ((add_le_add hs h).trans ?_)
    linarith

theorem isGLB_of_cofinite_pointwise_inf {x y m : CompletedSubspaceFamily Λ M} (h : Tendsto (fun s ↦ valuationDistance (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0)) :
    IsGLB {x, y} m :=
  ⟨by rintro z (rfl | rfl) <;> exact le_of_rel_tendsto_zero_sandwich h fun s ↦
      (rel_le_rel_of_right_ge _ (by simp)).trans (rel_le_valuation_distance ..),
    fun w hw ↦ le_of_rel_tendsto_zero_sandwich h fun s ↦
      (rel_le_rel_of_left_le (le_inf (hw (by simp) s) (hw (by simp) s)) _).trans
        ((rel_le_valuation_distance ..).trans_eq (valuation_distance_comm ..))⟩

theorem isLUB_of_cofinite_pointwise_sup {x y j : CompletedSubspaceFamily Λ M} (h : Tendsto (fun s ↦ valuationDistance (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0)) :
    IsLUB {x, y} j :=
  ⟨by rintro z (rfl | rfl) <;> exact le_of_rel_tendsto_zero_sandwich h fun s ↦
      (rel_le_rel_of_left_le (by simp) _).trans ((rel_le_valuation_distance ..).trans_eq (valuation_distance_comm ..)),
    fun w hw ↦ le_of_rel_tendsto_zero_sandwich h fun s ↦
      (rel_le_rel_of_right_ge _ (sup_le (hw (by simp) s) (hw (by simp) s))).trans (rel_le_valuation_distance ..)⟩

theorem endomorphism_rank_sup_add_rank_inf {x y j m : CompletedSubspaceFamily Λ M} (hj : IsLUB {x, y} j) (hm : IsGLB {x, y} m) :
    j.endomorphismRank + m.endomorphismRank = x.endomorphismRank + y.endomorphismRank := by
  obtain ⟨⟨m', hm'⟩, j', hj'⟩ := exists_cofinite_pointwise_inf x y
  rw [hj.unique (isLUB_of_cofinite_pointwise_sup hj'), hm.unique (isGLB_of_cofinite_pointwise_inf hm')]
  refine tendsto_nhds_unique ((tendsto_val_of_cofinite_dist_zero hj').add (tendsto_val_of_cofinite_dist_zero hm')) ?_
  simp [val_sup_add_val_inf, val_eval_eq_family_val]
end CompletedFamilyLattice

namespace CompletedSubspaceFamily
open CompletedFamilyLattice ContinuousValuedLattice
def constantLift (Λ : IsAdmissibleReindexing K) (S : M.Sub Unit) : CompletedSubspaceFamily Λ M := ⟨_, is_approximable_const_family S⟩

theorem strictMono_completed_family_rank : StrictMono (endomorphismRank : CompletedSubspaceFamily Λ M → ℝ) := fun x y h ↦ by
  refine lt_of_le_of_ne (val_le_val_of_le (h.le .infty)) fun he ↦ h.ne (ext fun s ↦ eq_of_le_of_val_le (h.le s) ?_)
  rw [val_eval_eq_family_val, val_eval_eq_family_val, he]

theorem exists_isLUB_ranked_subspaces (S : Set (CompletedSubspaceFamily Λ M)) : ∃ b, IsLUB S b := by
  have hj (x y : CompletedSubspaceFamily Λ M) := isLUB_of_cofinite_pointwise_sup (exists_cofinite_pointwise_inf x y).2.choose_spec
  have hm (x y : CompletedSubspaceFamily Λ M) := isGLB_of_cofinite_pointwise_inf (exists_cofinite_pointwise_inf x y).1.choose_spec
  let _ := Lattice.ofIsLUBofIsGLB _ _ hj hm
  let _ : ContinuousValuedLattice (CompletedSubspaceFamily Λ M) := ⟨endomorphismRank,
    fun a b ↦ endomorphism_rank_sup_add_rank_inf (hj a b) (hm a b),
    strictMono_completed_family_rank, exists_completed_upper_bound_with_rank_limit, exists_completed_lower_bound_with_rank_limit⟩
  let _ : BoundedOrder (CompletedSubspaceFamily Λ M) :=
    { top := constantLift Λ ⊤, le_top := fun _ _ ↦ le_top,
      bot := constantLift Λ ⊥, bot_le := fun _ _ ↦ bot_le }
  exact exists_isLUB_of_bounded_order S
instance instSupSet : SupSet (CompletedSubspaceFamily Λ M) := ⟨fun S ↦ (exists_isLUB_ranked_subspaces S).choose⟩
instance instCompleteLattice : CompleteLattice (CompletedSubspaceFamily Λ M) := completeLatticeOfSup _ fun S ↦ (exists_isLUB_ranked_subspaces S).choose_spec
theorem endomorphism_rank_sup_add_rank_inf (x y : CompletedSubspaceFamily Λ M) : endomorphismRank (x ⊔ y) + endomorphismRank (x ⊓ y) = endomorphismRank x + endomorphismRank y :=
  CompletedFamilyLattice.endomorphism_rank_sup_add_rank_inf isLUB_pair isGLB_pair
theorem const_family_top : constantLift Λ (⊤ : M.Sub Unit) = ⊤ := le_antisymm le_top fun _ ↦ le_top
theorem const_family_bot : constantLift Λ (⊥ : M.Sub Unit) = ⊥ := le_antisymm (fun _ ↦ bot_le) bot_le
theorem bot_family_apply (s : OnePoint K) : (⊥ : CompletedSubspaceFamily Λ M).1 s = ⊥ := by
  rw [← const_family_bot]
  rfl
theorem completed_rank_bot : endomorphismRank (⊥ : CompletedSubspaceFamily Λ M) = 0 := by
  rw [← const_family_bot]
  exact NormalizedCompleteValuedLattice.val_bot (L := M.Sub Unit)
instance instNormalizedCompleteValuedLattice : NormalizedCompleteValuedLattice (CompletedSubspaceFamily Λ M) where
  val := endomorphismRank
  val_sup_add_val_inf := endomorphism_rank_sup_add_rank_inf
  strict := strictMono_completed_family_rank
  up := exists_completed_upper_bound_with_rank_limit
  down := exists_completed_lower_bound_with_rank_limit
  val_bot := completed_rank_bot

theorem val_eval_eq_family_val (s : OnePoint K) (x : CompletedSubspaceFamily Λ M) : val (x.1 s) = val x := CompletedFamilyLattice.val_eval_eq_family_val x s
theorem top_family_apply (s : OnePoint K) : (⊤ : CompletedSubspaceFamily Λ M).1 s = ⊤ := by
  rw [← const_family_top]
  rfl
theorem total_valuation_eq_total_mass : totalValuation (CompletedSubspaceFamily Λ M) = M.totalValuation := congrArg RankedSubspaceSystem.subspaceRank (top_family_apply OnePoint.infty)
def ev (s : OnePoint K) : CompletedSubspaceFamily Λ M →o M.Sub Unit := ⟨fun x ↦ x.1 s, fun _ _ h ↦ h s⟩
theorem tendsto_subspace_inf (x y : CompletedSubspaceFamily Λ M) : Tendsto (fun s ↦ val (x.1 s ⊓ y.1 s)) cofinite (𝓝 (val (x ⊓ y))) := by
  obtain ⟨m, hm⟩ := (exists_cofinite_pointwise_inf x y).1
  rw [← (isGLB_of_cofinite_pointwise_inf hm).unique isGLB_pair]
  exact tendsto_val_of_cofinite_dist_zero hm
/-- The family distance is bounded by a real number exactly when every pointwise distance is bounded by that number. -/
theorem family_dist_le_iff_pointwise (x y : CompletedSubspaceFamily Λ M) (ε : ℝ) : valuationDistance x y ≤ ε ↔ ∀ s, valuationDistance (x.1 s) (y.1 s) ≤ ε :=
  ⟨fun h s ↦ (valuation_distance_image_le (ev s).monotone (val_eval_eq_family_val s) x y).trans h,
    fun h ↦ by
      simp only [valuation_distance_eq_add_sub_inf, val_eval_eq_family_val] at h ⊢
      exact le_of_tendsto' (((tendsto_subspace_inf x y).const_mul 2).const_sub _) h⟩
theorem val_gen_eq_level_rank (f : ℕ) (𝔟 : SaturatedGradedFamily M) (h : 𝔟.HasBoundedDegreeDefect) : val (gen Λ f 𝔟 h) = 𝔟.endomorphismRank :=
  𝔟.rank_evaluation_fiber_eq_asymptotic (projective_coordinates_ne_zero _)
theorem gen_inf_eq (f : ℕ) {𝔟 upperGradedFamily : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) (h' : upperGradedFamily.HasBoundedDegreeDefect) :
    gen Λ f (𝔟.meet_closed upperGradedFamily) (h.meet_closed h') = gen Λ f 𝔟 h ⊓ gen Λ f upperGradedFamily h' := by
  refine IsGLB.unique ?_ isGLB_pair
  apply isGLB_of_cofinite_pointwise_inf
  exact (tendsto_level_inf_eval_dist_zero h h' f).1
theorem gen_sup_eq (f : ℕ) {𝔟 upperGradedFamily : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) (h' : upperGradedFamily.HasBoundedDegreeDefect) :
    gen Λ f (𝔟.ofWeightedSteps upperGradedFamily) (h.ofWeightedSteps h') = gen Λ f 𝔟 h ⊔ gen Λ f upperGradedFamily h' := by
  refine IsLUB.unique ?_ isLUB_pair
  apply isLUB_of_cofinite_pointwise_sup
  exact (tendsto_level_inf_eval_dist_zero h h' f).2
theorem gen_pull_succ_eq (f : ℕ) {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) :
    gen Λ (f + 1) (𝔟.pull Λ) ((𝔟.frobenius_pull_degree_defect Λ).2.1.2 h) = gen Λ f 𝔟 h :=
      Subtype.ext (eval_pull_succ_eq 𝔟 f)
theorem const_family_inf (S T : M.Sub Unit) : constantLift Λ (S ⊓ T) = constantLift Λ S ⊓ constantLift Λ T :=
  le_antisymm (le_inf (fun _ ↦ inf_le_left) fun _ ↦ inf_le_right)
    fun s ↦ (ev s).monotone.map_inf_le _ _
theorem const_family_sup (S T : M.Sub Unit) : constantLift Λ (S ⊔ T) = constantLift Λ S ⊔ constantLift Λ T :=
  le_antisymm (fun s ↦ (ev s).monotone.le_map_sup (constantLift Λ S) (constantLift Λ T))
    (sup_le (fun _ ↦ le_sup_left) fun _ ↦ le_sup_right)
/-- Embeds subspaces as constant projective families by a bounded lattice homomorphism. -/
def constFamilyLatticeHom (Λ : IsAdmissibleReindexing K) (M : RankedSubspaceSystem.{0} K) : BoundedLatticeHom (M.Sub Unit) (CompletedSubspaceFamily Λ M) where
  toFun := constantLift Λ
  map_sup' := const_family_sup
  map_inf' := const_family_inf
  map_top' := const_family_top
  map_bot' := const_family_bot

/-- Any two completed families can be approximated within a positive tolerance by generators at the same level. -/
theorem exists_common_level_gen_dist_le (x y : CompletedSubspaceFamily Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ f 𝔞 𝔟 ha hb,
    valuationDistance x (gen Λ f 𝔞 ha) ≤ ε ∧ valuationDistance y (gen Λ f 𝔟 hb) ≤ ε :=
  let ⟨f, 𝔞, 𝔟, ha, hb⟩ := exists_common_level_approximations x y hε
  ⟨f, 𝔞, 𝔟, ha.1, hb.1, (family_dist_le_iff_pointwise _ _ _).2 ha.2, (family_dist_le_iff_pointwise _ _ _).2 hb.2⟩
end CompletedSubspaceFamily

namespace CompletedFamilyPairings
open ContinuousValuedLattice CompletedSubspaceFamily

theorem level_scale_succ (Λ : IsAdmissibleReindexing K) f : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  grind [IsAdmissibleReindexing.Q]

theorem level_scale_pos (Λ : IsAdmissibleReindexing K) f : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (Λ.frobenius_Q_pos f)

theorem projective_matrix_det_ne_zero (s : OnePoint K) : (projectiveChartMatrix s).det ≠ 0 := by
  simp [projective_chart_det_eq_one]

theorem level_approx_iff_gen_dist_le {x : CompletedSubspaceFamily Λ M} {f} {𝔟 : SaturatedGradedFamily M} (h : 𝔟.HasBoundedDegreeDefect) {ε} :
    IsReductionCompatible Λ x.1 f 𝔟 ε ↔ valuationDistance x (gen Λ f 𝔟 h) ≤ ε := by
  rw [family_dist_le_iff_pointwise]
  exact and_iff_right h

open SaturatedGradedFamily in
theorem const_family_eq_gen_const (S : M.Sub Unit) : constantLift Λ S = gen Λ 0 (const S) (const_family_bounded_zero_defect S).1 :=
    ext fun _ ↦ (evaluation_fiber_const S _).symm

/-- Takes the infimum of normalized degrees among level approximations at a given tolerance. -/
def approximationDegree (x : CompletedSubspaceFamily Λ M) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (f : ℕ) (𝔟 : SaturatedGradedFamily M) (_ : IsReductionCompatible Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.degreeDefect / Λ.Q f)

theorem approximation_degree_le_of_gen_near {x : CompletedSubspaceFamily Λ M} {f} {𝔟 : SaturatedGradedFamily M} {h ε} (tendsto_of_approximation : valuationDistance x (gen Λ f 𝔟 h) ≤ ε) :
    approximationDegree x ε ≤ ENNReal.ofReal (𝔟.degreeDefect / Λ.Q f) := iInf₂_le_of_le f 𝔟 (iInf_le _ ((level_approx_iff_gen_dist_le h).2 tendsto_of_approximation))

open ENNReal in
theorem valuation_limit_comparison (x : CompletedSubspaceFamily Λ M) (hx : degreeDefect x ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in atTop,
    ∃ 𝔠 hc, valuationDistance x (gen Λ g 𝔠 hc) ≤ ε ∧ 𝔠.degreeDefect / Λ.Q g ≤ (degreeDefect x).toReal + ε := by
  have lt : approximationDegree x ε < ENNReal.ofReal ((degreeDefect x).toReal + ε) :=
    (le_iSup₂ ε hε : _ ≤ degreeDefect x).trans_lt ((lt_ofReal_iff_toReal_lt hx).2 (by linarith))
  simp only [approximationDegree, iInf_lt_iff, ofReal_lt_ofReal_iff'] at lt
  obtain ⟨f, 𝔟, n, lt⟩ := lt
  filter_upwards [CompletedFamilyLattice.exists_level_approx_of_level_le Λ f n.1] with g ⟨𝔠, hc, e, d, _⟩
  exact ⟨𝔠, hc, by rw [e]; exact (level_approx_iff_gen_dist_le n.1).1 n, d.trans_le lt.1.le⟩

open Real in
open SaturatedGradedFamily in
theorem tendsto_val_of_tendsto {L} [Lattice L] [ContinuousValuedLattice L] {u : ℕ → L} {x : L}
    (h : Tendsto (fun n ↦ valuationDistance x (u n)) atTop (𝓝 0)) : Tendsto (fun n ↦ val (u n)) atTop (𝓝 (val x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun _ ↦
    (abs_val_sub_val_le_valuation_distance ..).trans_eq (valuation_distance_comm ..)) h

/-- Ordered completed families admit ordered sequences of generators at common levels converging to them. -/
theorem exists_ordered_gen_sequences {x y : CompletedSubspaceFamily Λ M} (h : y ≤ x) : ∃ (f : ℕ → ℕ) (𝔞 𝔟 : ℕ → SaturatedGradedFamily M) (ha : ∀ n, (𝔞 n).HasBoundedDegreeDefect)
    (hb : ∀ n, (𝔟 n).HasBoundedDegreeDefect), (∀ n, 𝔟 n ≤ 𝔞 n) ∧ Tendsto (fun n ↦ valuationDistance x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ valuationDistance y (gen Λ (f n) (𝔟 n) (hb n))) atTop (𝓝 0) := by
  obtain ⟨δ, _, hp, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose f 𝔞 𝔟 ha hb hx hy using fun n ↦ exists_common_level_gen_dist_le x y (hp n)
  refine ⟨f, 𝔞, fun n ↦ (𝔞 n).meet_closed (𝔟 n), ha, fun n ↦ (ha n).meet_closed (hb n),
    fun _ _ ↦ inf_le_left, squeeze_zero (fun _ ↦ valuation_distance_nonneg ..) hx lim, ?_⟩
  have H n := (CompletedFamilyLattice.dist_inf_le_add_dist (hx n) (hy n)).1
  simp only [inf_eq_right.2 h, ← gen_inf_eq] at H
  exact squeeze_zero (fun _ ↦ valuation_distance_nonneg ..) H (by simpa using lim.add lim)

section Level
variable (𝔟 : SaturatedGradedFamily M) (f : ℕ) (s : OnePoint K)

open ValuedFiltration SaturatedGradedFamily in
theorem normalized_level_pairing_shift (z : M.F) a : 𝔟.normalizedLevelPairing Λ f s (z.translateLevels a) = 𝔟.normalizedLevelPairing Λ f s z + a * 𝔟.endomorphismRank := by
  have hQ := (level_scale_pos Λ f).ne'
  have e : Λ.Q f • z.translateLevels a = (Λ.Q f • z).translateLevels ((Λ.Q f : ℝ) * a) := by
    ext b
    simp only [smul_filtration_step (Λ.frobenius_Q_pos f).ne', step_translate_levels]
    field_simp
  simp only [normalizedLevelPairing, e, slope_pairing_shift (projective_matrix_det_ne_zero _), add_div, mul_assoc, mul_div_cancel_left₀ _ hQ]

end Level
end CompletedFamilyPairings

namespace CompletedSubspaceFamily
open CompletedFamilyPairings ContinuousValuedLattice
/-- There exists a pairing extending the normalized level values with the stated square root distance bound. -/
theorem exists_pairing_extending_level (s : OnePoint K) (z : M.F) : ∃ c : CompletedSubspaceFamily Λ M → ℝ,
    (∀ f 𝔟 h, c (gen Λ f 𝔟 h) = 𝔟.normalizedLevelPairing Λ f s z) ∧
      ∀ x y, c x - c y ≤ radialNorm z * √(valuationDistance x y) := by
  let I := ℕ × {a : SaturatedGradedFamily M // a.HasBoundedDegreeDefect}
  let G (i : I) := gen Λ i.1 i.2.1 i.2.2
  let v (i : I) := i.2.1.normalizedLevelPairing Λ i.1 s z
  let d (x y : CompletedSubspaceFamily Λ M) := radialNorm z * √(valuationDistance x y)
  have H : ∀ i j, v i - v j ≤ d (G i) (G j) := by
    rintro ⟨f, a, ha⟩ ⟨g, b, hb⟩
    dsimp only [v, d, G]
    obtain ⟨k, ⟨u, ha', e, -, c⟩, w, hb', e', -, c'⟩ :=
      ((CompletedFamilyLattice.exists_level_approx_of_level_le Λ f ha).and
        (CompletedFamilyLattice.exists_level_approx_of_level_le Λ g hb)).exists
    have key := SaturatedGradedFamily.bundle_slope_pairing_sub_le (projective_matrix_det_ne_zero (Λ.inverseIterate k s)) u w ha' hb' (Λ.Q k • z)
    rw [radial_norm_smul] at key
    rw [← c, ← c', ← e, ← e']
    simp only [valuation_distance_eq_add_sub_inf, val_gen_eq_level_rank, ← gen_inf_eq,
      SaturatedGradedFamily.normalizedLevelPairing, ← sub_div, div_le_iff₀ (level_scale_pos Λ k)]
    linarith
  have tri x y w : d x w ≤ d x y + d y w := by
    simp only [d, ← mul_add, ← ValuedFiltration.FiltrationPairingTheory.dist_unit_step_eq_sqrt_valuation_dist]
    exact mul_le_mul_of_nonneg_left (dist_triangle ..) (radial_norm_nonneg _)
  let j : I := ⟨0, _, (SaturatedGradedFamily.const_family_bounded_zero_defect ⊤).1⟩
  have : Nonempty I := ⟨j⟩
  have bdd x : BddBelow (Set.range fun i ↦ v i + d x (G i)) :=
    ⟨v j - d (G j) x, Set.forall_mem_range.2 fun i ↦ by linarith [H j i, tri (G j) x (G i)]⟩
  refine ⟨fun x ↦ ⨅ i, v i + d x (G i), ?_, fun x y ↦ ?_⟩
  · intro f a h
    let k : I := ⟨f, a, h⟩
    change (⨅ i, v i + d (G k) (G i)) = v k
    exact le_antisymm (by simpa [d, valuation_distance_self] using ciInf_le (bdd (G k)) k)
      (le_ciInf fun i ↦ by linarith [H k i])
  · exact sub_le_comm.1 (le_ciInf fun i ↦ by linarith [ciInf_le (bdd x) i, tri x y (G i)])
def asymptoticJetPairing (s : OnePoint K) (z : M.F) : CompletedSubspaceFamily Λ M → ℝ := (exists_pairing_extending_level s z).choose
theorem completed_pairing_gen (s : OnePoint K) (z : M.F) (f : ℕ) (𝔟 : SaturatedGradedFamily M) (h : 𝔟.HasBoundedDegreeDefect) :
    asymptoticJetPairing s z (gen Λ f 𝔟 h) = 𝔟.normalizedLevelPairing Λ f s z :=
  (exists_pairing_extending_level s z).choose_spec.1 ..
theorem bundle_slope_pairing_sub_le (s : OnePoint K) (z : M.F) (x y : CompletedSubspaceFamily Λ M) :
    asymptoticJetPairing s z x - asymptoticJetPairing s z y ≤ radialNorm z * √(valuationDistance x y) :=
  (exists_pairing_extending_level s z).choose_spec.2 ..
private theorem is_completed_pairing_chosen s z {x} {u : ℕ → CompletedSubspaceFamily Λ M}
    (lim : Tendsto (fun n ↦ valuationDistance x (u n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ asymptoticJetPairing s z (u n)) atTop (𝓝 (asymptoticJetPairing s z x)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ ?_) (by simpa using lim.sqrt.const_mul (radialNorm z)))
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨(bundle_slope_pairing_sub_le ..).trans_eq (by rw [valuation_distance_comm]), bundle_slope_pairing_sub_le ..⟩
theorem degree_gen_le_normalized_degree (f : ℕ) (𝔟 : SaturatedGradedFamily M) (h : 𝔟.HasBoundedDegreeDefect) :
    degreeDefect (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.degreeDefect / Λ.Q f) := iSup₂_le fun ε hε ↦ approximation_degree_le_of_gen_near ((valuation_distance_self _).trans_le hε.le)
theorem completed_degree_const_eq_zero (S : M.Sub Unit) : degreeDefect (constantLift Λ S) = 0 := nonpos_iff_eq_zero.1 <| by
  rw [const_family_eq_gen_const]
  exact (degree_gen_le_normalized_degree ..).trans (by simp [(SaturatedGradedFamily.const_family_bounded_zero_defect S).2])
open ENNReal in
theorem degree_le_of_tendsto_dist_zero (x : ℕ → CompletedSubspaceFamily Λ M) (y : CompletedSubspaceFamily Λ M) (c : ℝ≥0∞)
    (h : Tendsto (fun i ↦ valuationDistance (x i) y) atTop (𝓝 0))
    (hc : ∀ i, degreeDefect (x i) ≤ c) : degreeDefect y ≤ c := by
  refine iSup₂_le fun ε hε ↦ ?_
  obtain ⟨i, hi⟩ := (h.eventually (gt_mem_nhds (half_pos hε))).exists
  refine le_trans ?_ (le_trans (le_iSup₂ _ (half_pos hε)) (hc i))
  refine le_iInf₂ fun f a ↦ le_iInf fun ha ↦ approximation_degree_le_of_gen_near (h := ha.1) ?_
  rw [valuation_distance_comm] at hi
  exact (valuation_distance_triangle ..).trans ((add_le_add hi.le ((level_approx_iff_gen_dist_le ha.1).1 ha)).trans_eq (add_halves _))
open ENNReal SaturatedGradedFamily in
theorem completed_degree_sup_add_inf_le (x y : CompletedSubspaceFamily Λ M) : degreeDefect (x ⊔ y) + degreeDefect (x ⊓ y) ≤ degreeDefect x + degreeDefect y := by
  refine biSup_add_biSup_le' ⟨1, one_pos⟩ ⟨1, one_pos⟩ fun ε hε δ hδ ↦ ?_
  have hp := half_pos (lt_min hε hδ)
  refine le_trans ?_ (add_le_add (le_iSup₂ _ hp) (le_iSup₂ _ hp))
  conv_rhs => simp only [iInf_add, add_iInf]
  simp only [le_iInf_iff]
  intro g b hb f a ha
  obtain ⟨k, ⟨A, hA, e, d, -⟩, B, hB, e', d', -⟩ :=
    ((CompletedFamilyLattice.exists_level_approx_of_level_le Λ f ha.1).and
      (CompletedFamilyLattice.exists_level_approx_of_level_le Λ g hb.1)).exists
  have H := CompletedFamilyLattice.dist_inf_le_add_dist ((level_approx_iff_gen_dist_le ha.1).1 ha)
    ((level_approx_iff_gen_dist_le hb.1).1 hb)
  rw [← e, ← e', ← gen_inf_eq, ← gen_sup_eq, add_halves] at H
  refine (add_le_add (approximation_degree_le_of_gen_near (H.2.trans (min_le_left ..)))
    (approximation_degree_le_of_gen_near (H.1.trans (min_le_right ..)))).trans ?_
  have hq := (level_scale_pos Λ k).le
  rw [← ofReal_add (div_nonneg (degree_defect_nonneg _) hq) (div_nonneg (degree_defect_nonneg _) hq), ← d, ← d', ← add_div]
  exact (ofReal_le_ofReal (div_le_div_of_nonneg_right (by simpa using drop hA hB ∅) hq)).trans (by rw [add_div]; exact ofReal_add_le)
theorem pairing_const_family_eq_inner (s : OnePoint K) (z : M.F) (S : M.Sub Unit) :
    asymptoticJetPairing s z (constantLift Λ S) = conePairing (ValuedFiltration.unitStep S) z := by
  rw [const_family_eq_gen_const, completed_pairing_gen]
  simp [SaturatedGradedFamily.normalizedLevelPairing, IsAdmissibleReindexing.Q,
    SaturatedGradedFamily.const_slope_pairing_eq (projective_matrix_det_ne_zero s)]
theorem slope_pairing_zero (s : OnePoint K) (x : CompletedSubspaceFamily Λ M) : asymptoticJetPairing s (0 : M.F) x = 0 := by
  obtain ⟨f, 𝔞, -, ha, -, -, lim, -⟩ := exists_ordered_gen_sequences (le_refl x)
  simpa [completed_pairing_gen, SaturatedGradedFamily.normalizedLevelPairing, smul_cone_origin,
    SaturatedGradedFamily.slope_pairing_zero (projective_matrix_det_ne_zero _), eq_comm] using is_completed_pairing_chosen s 0 lim
theorem slope_pairing_shift (s : OnePoint K) (z : M.F) (a : ℝ) (x : CompletedSubspaceFamily Λ M) :
    asymptoticJetPairing s (z.translateLevels a) x = asymptoticJetPairing s z x + a * val x := by
  obtain ⟨f, 𝔞, -, ha, -, -, lim, -⟩ := exists_ordered_gen_sequences (le_refl x)
  refine tendsto_nhds_unique_of_eventuallyEq (is_completed_pairing_chosen s (z.translateLevels a) lim)
    ((is_completed_pairing_chosen s z lim).add ((tendsto_val_of_tendsto lim).const_mul a)) ?_
  exact .of_forall fun n ↦ by simp [completed_pairing_gen, normalized_level_pairing_shift, val_gen_eq_level_rank]
theorem slope_pairing_sub_mono (s : OnePoint K) {x y : CompletedSubspaceFamily Λ M} (h : y ≤ x) {z z' : M.F}
    (hz : ∀ a, z.step a ≤ z'.step a) :
    asymptoticJetPairing s z x - asymptoticJetPairing s z y ≤ asymptoticJetPairing s z' x - asymptoticJetPairing s z' y := by
  obtain ⟨f, 𝔞, 𝔟, ha, hb, hle, la, lb⟩ := exists_ordered_gen_sequences h
  have H u := (is_completed_pairing_chosen s u la).sub (is_completed_pairing_chosen s u lb)
  exact le_of_tendsto_of_tendsto' (H z) (H z') fun n ↦ by
    simp [completed_pairing_gen, SaturatedGradedFamily.normalizedLevelPairing, div_sub_div_same]
    refine div_le_div_of_nonneg_right (SaturatedGradedFamily.slope_pairing_sub_mono (projective_matrix_det_ne_zero _) _ _ (hle n) fun a ↦ ?_) (level_scale_pos Λ _).le
    simpa only [ValuedFiltration.smul_filtration_step (Λ.frobenius_Q_pos _).ne'] using hz _
end CompletedSubspaceFamily
end PolynomialFiltrations
end Shukta
end
end
