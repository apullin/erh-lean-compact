module

public import Shukta.DigitFiltration.EquivariantProjectiveGeometry
import Shukta.PolynomialFiltration.DivisorFiberConvolution
public import Shukta.PolynomialFiltration.GradedSaturationPullbacks

/-! Coordinate subspaces, integer gradings from complementary cuts, and vector-covector realizations of projective digit systems. -/

section
@[expose] public section

open Filter Module Submodule
noncomputable section
namespace Shukta.DigitFiltrations.Top
variable {p : ℕ} [Fact p.Prime]

/-- The projective coordinate subspaces are the linear subspaces of the finitely supported coordinate space over the prime field. -/
abbrev CoordinateSubspace (p : ℕ) [Fact p.Prime] := Submodule (ZMod p) (DigitVector p)
abbrev projectiveLineSubspace (d : DigitVector p) : CoordinateSubspace p := span (ZMod p) {d}
abbrev tensorFunctional (p : ℕ) [Fact p.Prime] (s : Finset ℕ) : CoordinateSubspace p :=
  Finsupp.supported (ZMod p) (ZMod p) (s : Set ℕ)
abbrev A (p : ℕ) [Fact p.Prime] (n : ℕ) : CoordinateSubspace p := tensorFunctional p (Finset.range n)

open Finsupp finitaryDigitAutomorphisms

instance instFiniteDimensionalZModSubtypeDigitVectorMemCoordinateSubspaceTensorFunctional (s : Finset ℕ) : FiniteDimensional (ZMod p) (tensorFunctional p s) := by
  rw [tensorFunctional, supported_eq_span_single]
  exact FiniteDimensional.span_of_finite _ (s.finite_toSet.image _)
theorem supported_empty_eq_bot : tensorFunctional p ∅ = ⊥ := by simp [tensorFunctional]
theorem supported_insert_eq_line_sup i (s : Finset ℕ) :
    tensorFunctional p (insert i s) = projectiveLineSubspace (e p i) ⊔ tensorFunctional p s := by
  rw [tensorFunctional, Finset.coe_insert, Set.insert_eq, supported_union,
    supported_eq_span_single, Set.image_singleton, ← e]
theorem basis_mem_supported_iff {i} {s : Finset ℕ} : e p i ∈ tensorFunctional p s ↔ i ∈ s := by
  simp [e, mem_supported]
theorem supported_inf_coord_ker s (i : ℕ) :
    tensorFunctional p s ⊓ LinearMap.ker (coordinateCovector p i) = tensorFunctional p (s.erase i) := by
  ext v
  simp [mem_supported', coordinateCovector]
  grind
theorem eventually_mem_initial_coordinate_span (v : DigitVector p) : ∀ᶠ n in atTop, v ∈ A p n :=
  eventually_atTop.2 $ v.support.exists_nat_subset_range.imp fun _ h _ hn ↦ h.trans (Finset.range_mono hn)

theorem finrank_line_sup_of_not_mem {B : CoordinateSubspace p} [FiniteDimensional (ZMod p) B] {d} (hd : d ∉ B) :
    (finrank (ZMod p) ↥(projectiveLineSubspace d ⊔ B) : ℝ) = finrank (ZMod p) B + 1 := by
  have h := finrank_sup_add_finrank_inf_eq (projectiveLineSubspace d) B
  rw [(disjoint_span_singleton_of_notMem hd).symm.eq_bot, finrank_bot, add_zero,
    finrank_span_singleton (by aesop), add_comm] at h
  simp_all
theorem line_sup_inf_ker_eq_of_apply_ne_zero {B} {d} {φ : DigitCovector p} (hd : d ∈ B) (h : φ d ≠ 0) :
    projectiveLineSubspace d ⊔ B ⊓ LinearMap.ker φ = B := by
  rw [inf_comm B, ← sup_inf_assoc_of_le _ (span_singleton_le_iff_mem .. |>.2 hd),
    φ.span_singleton_sup_ker_eq_top h, top_inf_eq]
theorem finrank_inf_ker_add_one {B : CoordinateSubspace p} [FiniteDimensional (ZMod p) B] {d} {φ : DigitCovector p}
    (hd : d ∈ B) (h : φ d ≠ 0) :
    (finrank (ZMod p) B : ℝ) = finrank (ZMod p) ↥(B ⊓ LinearMap.ker φ) + 1 := by
  have := finrank_line_sup_of_not_mem (B := B ⊓ LinearMap.ker φ) (d := d) fun hv ↦ h hv.2
  rwa [line_sup_inf_ker_eq_of_apply_ne_zero hd h] at this
theorem not_mem_line_sup_of_independent {C : CoordinateSubspace p} {u v} (hu : u ∉ C) (statusFlagWeight : v ∉ projectiveLineSubspace u ⊔ C) :
    u ∉ projectiveLineSubspace v ⊔ C := fun h ↦ statusFlagWeight $ by
  rw [← span_eq C] at h hu ⊢
  rw [← span_insert] at h ⊢
  exact mem_span_insert_exchange h hu
/-- Proves a property of a finite dimensional subspace by adjoining independent vectors above a given initial subspace. -/
theorem finite_subspace_induction_on_span {P : CoordinateSubspace p → Prop} {C B : CoordinateSubspace p} [FiniteDimensional (ZMod p) B] (le : C ≤ B)
    (base : P C) (step : ∀ D d, D ≤ B → d ∈ B → d ∉ D → P D → P (projectiveLineSubspace d ⊔ D)) : P B := by
  rcases le.eq_or_lt with rfl | h
  · exact base
  rcases SetLike.exists_of_lt h with ⟨d, hd, hn⟩
  have hl := sup_le (span_singleton_le_iff_mem .. |>.2 hd) le
  exact finite_subspace_induction_on_span hl (step C d le hd hn base) step
termination_by finrank (ZMod p) B - finrank (ZMod p) C
decreasing_by
  have := finiteDimensional_of_le hl
  have := finrank_mono hl
  have := finrank_lt_finrank_of_lt (covBy_span_singleton_sup hn).1
  omega

open Fin Set in
theorem exists_dual_eval_eq_one {B : CoordinateSubspace p} [FiniteDimensional (ZMod p) B] {d} (hd : d ∉ B) :
    ∃ φ : DigitCovector p, IsFiniteNonzeroCovector p φ ∧ φ d = 1 ∧ ∀ v ∈ B, φ v = 0 := by
  let b := finBasis (ZMod p) B
  let v := B.subtype ∘ b
  have hs : span (ZMod p) (range v) = B := by rw [range_comp, span_image, b.span_eq, map_subtype_top]
  rcases exists_finite_biorthogonal_covectors (Fin.cons d v)
    (linearIndependent_finCons.2 ⟨b.linearIndependent.map' B.subtype B.ker_subtype, hs.symm ▸ hd⟩) with ⟨φ, hf, h⟩
  refine ⟨φ 0, hf 0, h 0 0, fun _ hv ↦ (span_le (p := LinearMap.ker (φ 0))).2 ?_ (hs.ge hv)⟩
  rintro _ ⟨i, rfl⟩
  simpa [(succ_ne_zero i).symm] using h 0 i.succ
theorem exists_translate_dist_sq_eq_two_norm_sq {B : CoordinateSubspace p} [FiniteDimensional (ZMod p) B] {d} (hd : d ∉ B) :
    ∃ g : finitaryDigitAutomorphisms p, g.1 (e p 0) = d ∧
      ∀ᶠ n in atTop, ∀ v ∈ B.map (g⁻¹).1.toLinearMap, (finitaryBasisSwap p 0 n).1 v = v := by
  rcases exists_dual_eval_eq_one hd with ⟨φ, hf, hd1, hB⟩
  rcases exists_finitary_map_standard_frame ![d] ![φ] (by simp_all) (by simp_all) with ⟨g, hg⟩
  simp at hg
  refine ⟨g, hg.1, ?_⟩
  rcases FG.of_finite (N := B.map (g⁻¹).1.toLinearMap) with ⟨s, hs⟩
  filter_upwards [(eventually_all_finset s).2 fun v _ ↦ eventually_mem_initial_coordinate_span v] with n hn v hv
  have h0 : v 0 = 0 := by
    simpa [← hg.2, coordinateCovector] using hB (g.1 v) ((mem_map_equiv _).1 hv)
  have hn' := (mem_supported' _ _).1 (span_le.2 hn (hs.ge hv)) n (by simp)
  exact ext (Equiv.apply_swap_eq_self (h0.trans hn'.symm))
theorem exists_common_covering_system {u v} (statusFlagWeight : v ≠ 0) (hu : u ∉ projectiveLineSubspace v) :
    ∃ g : finitaryDigitAutomorphisms p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v := by
  rcases exists_finite_biorthogonal_covectors ![u, v] $
    linearIndependent_fin2.2 ⟨statusFlagWeight, by simpa [mem_span_singleton] using hu⟩ with ⟨φ, hf, h⟩
  rcases exists_finitary_map_standard_frame _ φ hf h with ⟨g, hg⟩
  aesop

def partitionStabilizer (B : CoordinateSubspace p) : Subgroup (finitaryDigitAutomorphisms p) where
  carrier := {g | ∀ v, g.1 v ∈ B ↔ v ∈ B}
  mul_mem' hg hh v := (hg _).trans (hh v)
  one_mem' _ := Iff.rfl
  inv_mem' {g} hg v := by simpa using (hg ((g⁻¹).1 v)).symm
theorem eventually_mem_initial_span_stabilizer (g : finitaryDigitAutomorphisms p) : ∀ᶠ n in atTop, g ∈ partitionStabilizer (A p n) := by
  rcases eventually_atTop.1 (eventually_fixes_coordinate_covectors g⁻¹) with ⟨N, hN⟩
  refine eventually_atTop.2 ⟨N, fun n hn v ↦ ?_⟩
  have h i (hi : n ≤ i) : (g.1 v) i = v i := LinearMap.congr_fun (hN i (hn.trans hi)) v
  simp +contextual [mem_supported', h]
theorem map_subspace_eq_of_mem_stabilizer {B} {g : finitaryDigitAutomorphisms p} (hg : g ∈ partitionStabilizer B) : B.map g.1.toLinearMap = B :=
  ext fun v ↦ by simpa using (hg (g.1.symm v)).symm
open LinearMap in
theorem map_inf_ker_of_mem_stabilizer {B} {g} (hg : g ∈ partitionStabilizer B) (φ : DigitCovector p) :
    (B ⊓ ker φ).map g.1.toLinearMap = B ⊓ ker (contragredientAction g φ) := by
  rw [map_inf _ g.1.injective, map_subspace_eq_of_mem_stabilizer hg, map_equiv_eq_comap_symm, contragredientAction, ker_comp]

end Shukta.DigitFiltrations.Top
end
open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone PolynomialFiltrations
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}
/-- The image of the full subspace under a system endomorphism. -/
def endomorphismImageTop (f : M.toSubspaceSystem.admissibleEndomorphismAlgebra) : M.Sub Unit := SubspaceSystem.Sub.endomorphismImage f ⊤
def Stab (f : M.toSubspaceSystem.admissibleEndomorphismAlgebra) (S : M.Sub Unit) := S.endomorphismImage f ≤ S
open RankedSubspaceSystem in
theorem rank_unit_subspace_image (u : M.toSubspaceSystem.admissibleEndomorphismAlgebraˣ) {ι} [Fintype ι] (S : M.Sub ι) :
    subspaceRank (M := M) (S.endomorphismImage u.1) = subspaceRank S := by
  rcases exists_hom_of_endomorphism_unit u with ⟨φ, h, e⟩
  exact e ι S ▸ h ι S
/-- A unit endomorphism induces a system homomorphism acting on all subspaces by its image map. -/
theorem exists_unit_subspace_system_hom (u : M.toSubspaceSystem.admissibleEndomorphismAlgebraˣ) : ∃ φ : M.toSubspaceSystem.Hom M.toSubspaceSystem,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), φ.app ι S = S.endomorphismImage u.1 := SubspaceSystem.exists_hom_of_endomorphism_unit u
/-- The system homomorphism obtained from the subspace image action of a unit endomorphism. -/
def unitSubspaceSystemHom (u : M.toSubspaceSystem.admissibleEndomorphismAlgebraˣ) : M.toSubspaceSystem.Hom M.toSubspaceSystem := (exists_unit_subspace_system_hom u).choose
theorem rank_unit_hom_app_unit u (S : M.Sub Unit) : RankedSubspaceSystem.subspaceRank (M := M) ((unitSubspaceSystemHom u).app Unit S)
    = RankedSubspaceSystem.subspaceRank S := ((exists_unit_subspace_system_hom u).choose_spec Unit S).symm ▸ rank_unit_subspace_image u S
/-- Acts on a filtration by mapping its steps through the system homomorphism of a unit endomorphism. -/
def unitFiltrationAction (u : M.toSubspaceSystem.admissibleEndomorphismAlgebraˣ) (x : M.F) := RankedSubspaceSystem.mapFiltration (unitSubspaceSystemHom u) (rank_unit_hom_app_unit u) x
theorem unit_filtration_action_step u (x : M.F) a : (unitFiltrationAction u x).step a = (x.step a).endomorphismImage
    u.1 := (exists_unit_subspace_system_hom u).choose_spec ..
theorem unit_filtration_action_mul u u' (x : M.F) : unitFiltrationAction (u * u') x = unitFiltrationAction u (unitFiltrationAction u' x) := by
  ext a
  simp [unit_filtration_action_step, SubspaceSystem.Sub.endomorphism_image_mul]
theorem unit_filtration_action_smul u (c : ℝ≥0) (x : M.F) : unitFiltrationAction u (c • x) = c • unitFiltrationAction u x := RankedSubspaceSystem.map_filtration_smul ..
theorem unit_filtration_action_eq_self {u} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) : unitFiltrationAction u x = x := by
  ext1
  funext a
  rw [unit_filtration_action_step]
  exact RankedSubspaceSystem.eq_of_le_of_rank_ge (h a) (rank_unit_subspace_image u _).ge
section Calculus
open SubspaceSystem.Sub
variable {e f g : M.toSubspaceSystem.admissibleEndomorphismAlgebra} {S : M.Sub Unit}
theorem endomorphism_image_mul_eq (f g : M.toSubspaceSystem.admissibleEndomorphismAlgebra) : endomorphismImageTop (f * g) = (endomorphismImageTop g).endomorphismImage f := endomorphism_image_mul ..
theorem endomorphism_image_mul_le_left (f g : M.toSubspaceSystem.admissibleEndomorphismAlgebra) : endomorphismImageTop (f * g) ≤ endomorphismImageTop f := endomorphism_image_top_mul_le f g
theorem endomorphism_image_eq_bot_iff : endomorphismImageTop f = ⊥ ↔ f = 0 := endomorphism_image_top_eq_bot_iff
theorem end_image_le_idem_image_iff (he : e * e = e) : endomorphismImageTop f ≤ endomorphismImageTop e ↔ e * f = f := endomorphism_image_le_idempotent_iff he
theorem subspace_image_le_endomorphism_image f (S : M.Sub Unit) : S.endomorphismImage f ≤ endomorphismImageTop f :=
  endomorphism_image_mono f le_top
theorem Stab.inducedConstruction (S : M.Sub Unit) : Stab 0 S := (endomorphism_image_zero S).trans_le bot_le
theorem Stab.trivialObject (S : M.Sub Unit) : Stab 1 S := (endomorphism_image_one S).le
theorem Stab.mul (hf : Stab f S) (hg : Stab g S) : Stab (f * g) S := (endomorphism_image_mul f g S).trans_le ((endomorphism_image_mono f hg).trans hf)
theorem Stab.add (hf : Stab f S) (hg : Stab g S) : Stab (f + g) S :=
  (endomorphism_image_add_le_sup f g S).trans $ sup_le hf hg
theorem Stab.subtractProfiles (hf : Stab f S) (hg : Stab g S) : Stab (f - g) S :=
  (endomorphism_image_sub_le_sup f g S).trans $ sup_le hf hg
theorem Stab.smul (c : K) (hf : Stab f S) : Stab (c • f) S := (endomorphism_image_smul_le c f S).trans hf
theorem Stab.joinVal {J} {s : Finset J} {a : J → M.toSubspaceSystem.admissibleEndomorphismAlgebra} (h : ∀ j ∈ s, Stab (a j) S) :
    Stab (∑ j ∈ s, a j) S := endomorphism_image_sum_le_of_forall h
open RankedSubspaceSystem in
/-- An endomorphism vanishes if its rank is eventually bounded by a quantity tending to zero along a nontrivial filter. -/
theorem endomorphism_eq_zero_of_rank_tendsto {α} {l : Filter α} [l.NeBot] {r : α → ℝ} (hr : Tendsto r l (𝓝 0))
    (h : ∀ᶠ n in l, endomorphismRank f ≤ r n) : f = 0 :=
  endomorphism_rank_eq_zero_iff.1 (le_antisymm (ge_of_tendsto hr h) (endomorphism_rank_nonneg f))
end Calculus
/-- A complete family of pairwise orthogonal integer-indexed idempotents with summable rank-weighted squared indices. -/
structure IntegerProjectionGrading (M : RankedSubspaceSystem.{0} K) where
  π : ℤ → M.toSubspaceSystem.admissibleEndomorphismAlgebra
  idem : ∀ i, π i * π i = π i
  mul_eq_zero_of_ne : ∀ i j, i ≠ j → π i * π j = 0
  total : ⨆ i, endomorphismImageTop (π i) = ⊤
  sq : Summable fun i : ℤ ↦ (i : ℝ) ^ 2 * RankedSubspaceSystem.subspaceRank (endomorphismImageTop (π i))
namespace IntegerProjectionGrading
open RankedSubspaceSystem Set Finset SubspaceSystem.Sub
variable (G : IntegerProjectionGrading M)
/-- The join of the images of all grading projections at or above the threshold. -/
def upperGradeSubspace (i : ℤ) : M.Sub Unit := ⨆ l ≥ i, endomorphismImageTop (G.π l)
/-- The join of the images of all grading projections with indices strictly below the threshold. -/
def lowerGradeSubspace (i : ℤ) : M.Sub Unit := ⨆ l < i, endomorphismImageTop (G.π l)
/-- The grading projections vanish outside the interval from the negative cutoff up to the cutoff with the upper endpoint excluded. -/
def HasBoundedGradeSupport (n : ℕ) : Prop := ∀ i : ℤ, i < -n ∨ n ≤ i → G.π i = 0
theorem grade_projection_mul_eq_if (i j : ℤ) : G.π i * G.π j = if i = j then G.π i else 0 := by split <;> grind [idem, mul_eq_zero_of_ne]
theorem summable_grade_projection_ranks : Summable fun i ↦ endomorphismRank (π G i) := by
  apply G.sq.of_norm_bounded_eventually
  filter_upwards [eventually_cofinite_ne 0] with i hi
  rw [Real.norm_of_nonneg (endomorphism_rank_nonneg _)]
  exact le_mul_of_one_le_left (endomorphism_rank_nonneg _) $ by exact_mod_cast Int.add_one_le_iff.2 (sq_pos_of_ne_zero hi)
/-- The rank of the complement of a finite sum of grading projections tends to zero as the finite set exhausts the grades. -/
theorem tendsto_rank_one_sub_sum_projections : Tendsto (fun s : Finset ℤ ↦ endomorphismRank (1 - ∑ i ∈ s, G.π i)) atTop (𝓝
    0) := by
  let e (s : Finset ℤ) := ∑ i ∈ s, π G i
  have sum_mul_subset {s t} (h : s ⊆ t) : e t * e s = e s := by
    simp [e, mul_sum]
    exact sum_congr rfl fun i hi ↦ by simp [sum_mul, grade_projection_mul_eq_if, h hi]
  have idem s := sum_mul_subset (subset_refl s)
  have hl := (NormalizedCompleteValuedLattice.tendsto_val_iSup_of_monotone (fun _ t h ↦ (end_image_le_idem_image_iff (idem t)).2 (sum_mul_subset h))).const_sub (val (⊤ : M.Sub Unit))
  rw [(top_unique $ G.total.ge.trans $ iSup_le fun i ↦ le_iSup_of_le {i} (by aesop)), sub_self] at hl
  exact hl.congr fun s ↦ sub_eq_of_eq_add' (rank_add_rank_of_is_compl (is_compl_idempotent_image (idem s))).symm
theorem summable_shifted_grade_second_moment (t : ℝ) : Summable fun i : ℤ ↦ (i + t) ^ 2 * subspaceRank (endomorphismImageTop (G.π i)) := by
  refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (sq_nonneg _) (subspace_rank_nonneg _))
    (fun i ↦ ?_) ((G.sq.mul_left 2).add (G.summable_grade_projection_ranks.mul_left (2 * t ^ 2)))
  nlinarith! [mul_nonneg (sq_nonneg ((i : ℝ) - t)) (endomorphism_rank_nonneg (π G i))]
theorem endomorphism_image_eq_iSup_grade_images (f : M.toSubspaceSystem.admissibleEndomorphismAlgebra) : endomorphismImageTop f = ⨆ i, endomorphismImageTop (f * G.π i) := by
  simp_rw [endomorphism_image_mul_eq, ← endomorphism_image_iSup, total]
  rfl
theorem endomorphism_ext_mul_grade_right {f g : M.toSubspaceSystem.admissibleEndomorphismAlgebra} (h : ∀ i, f * G.π i = g * G.π i) : f = g := by
  rw [← sub_eq_zero, ← endomorphism_image_eq_bot_iff, endomorphism_image_eq_iSup_grade_images G]
  simp [sub_mul, h, endomorphism_image_eq_bot_iff]
theorem endomorphism_ext_mul_grade_left {f g : M.toSubspaceSystem.admissibleEndomorphismAlgebra} (h : ∀ i, G.π i * f = G.π i * g) : f = g := by
  refine sub_eq_zero.1 (endomorphism_eq_zero_of_rank_tendsto G.tendsto_rank_one_sub_sum_projections (.of_forall fun s ↦ ?_))
  have H := (endomorphism_rank_mul_le_factors (1 - ∑ i ∈ s, π G i) (f - g)).1
  rw [sub_mul, one_mul, sum_mul] at H
  simpa [mul_sub, h] using H
/-- Arbitrary endomorphism components on the grading projections can be combined into a single endomorphism extending each component. -/
theorem exists_endomorphism_of_grade_components (a : ℤ → M.toSubspaceSystem.admissibleEndomorphismAlgebra) : ∃ u : M.toSubspaceSystem.admissibleEndomorphismAlgebra, ∀ i, u * G.π i = a i * G.π i := by
  rcases exists_rank_limit_of_summable_family (fun i ↦ a i * π G i)
    (Summable.of_nonneg_of_le (fun _ ↦ endomorphism_rank_nonneg _) (fun _ ↦ (endomorphism_rank_mul_le_factors _ _).2) G.summable_grade_projection_ranks) with ⟨u, hu⟩
  refine ⟨u, fun i ↦ Eq.symm (sub_eq_zero.1 (endomorphism_eq_zero_of_rank_tendsto hu ?_))⟩
  filter_upwards [eventually_ge_atTop {i}] with s hs
  simpa [sub_mul, sum_mul, mul_assoc, grade_projection_mul_eq_if, show i ∈ s from hs (by simp)]
    using (endomorphism_rank_mul_le_factors ((∑ j ∈ s, a j * π G j) - u) (π G i)).1
/-- Acts on each graded component by multiplying it by the corresponding scalar. -/
def gradeScalarEndomorphism (f : ℤ → K) := (G.exists_endomorphism_of_grade_components fun i ↦ f i • 1).choose
theorem grade_scalar_end_mul_projection f (i : ℤ) : G.gradeScalarEndomorphism f * G.π i = f i • G.π i := by
  simpa [gradeScalarEndomorphism] using (G.exists_endomorphism_of_grade_components fun i ↦ f i • 1).choose_spec i
theorem grade_projection_mul_scalar_end f (i : ℤ) : G.π i * G.gradeScalarEndomorphism f = f i • G.π i := endomorphism_ext_mul_grade_right G fun j ↦ by
  simp +contextual [mul_assoc, grade_scalar_end_mul_projection, grade_projection_mul_eq_if]
theorem grade_scalar_endomorphism_mul (f g : ℤ → K) : G.gradeScalarEndomorphism (f * g) = G.gradeScalarEndomorphism f * G.gradeScalarEndomorphism g := endomorphism_ext_mul_grade_right G fun i ↦ by
  simp [mul_assoc, grade_scalar_end_mul_projection, smul_smul, mul_comm]
theorem grade_scalar_endomorphism_add (f g : ℤ → K) : G.gradeScalarEndomorphism (f + g) = G.gradeScalarEndomorphism f + G.gradeScalarEndomorphism g := endomorphism_ext_mul_grade_right G fun i ↦ by simp [add_mul, grade_scalar_end_mul_projection, add_smul]
theorem grade_scalar_endomorphism_smul (c : K) (f : ℤ → K) : G.gradeScalarEndomorphism (c • f) = c • G.gradeScalarEndomorphism f := endomorphism_ext_mul_grade_right G fun i ↦ by simp [grade_scalar_end_mul_projection, smul_smul]
theorem grade_scalar_endomorphism_one : G.gradeScalarEndomorphism 1 = 1 := endomorphism_ext_mul_grade_right G fun i ↦ by simp [grade_scalar_end_mul_projection]
/-- A subspace stabilized by every grade block of an endomorphism is stabilized by the whole endomorphism. -/
theorem stabilizes_of_all_grade_blocks {f} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j)
    S) :
    Stab f S := by
  let e (s : Finset ℤ) := ∑ i ∈ s, π G i
  let b s := e s * f * e s
  refine le_of_eventually_le_sup_rank_zero (l := atTop) (T := fun s ↦ endomorphismImageTop (f - b s)) ?_ (.of_forall fun s ↦ ?_)
  · have t := G.tendsto_rank_one_sub_sum_projections
    refine squeeze_zero (fun _ ↦ subspace_rank_nonneg _) (fun s ↦ ?_) (by simpa using t.add t)
    rw [show f - b s = (1 - e s) * f + e s * f * (1 - e s) by
      unfold b
      bound]
    exact (endomorphism_rank_add_le ..).trans $ add_le_add (endomorphism_rank_mul_le_factors ..).1 (endomorphism_rank_mul_le_factors ..).2
  · simpa using (endomorphism_image_add_le_sup (b s) (f - b s) S).trans $ sup_le_sup (by
      simp [b, e, sum_mul, mul_sum]
      exact Stab.joinVal fun i _ ↦ Stab.joinVal fun j _ ↦ h j i) (subspace_image_le_endomorphism_image ..)
-- @[keep_shukta_api]
def uniformEventProb (s : Set ℤ) := G.gradeScalarEndomorphism (s.indicator 1)
open Classical in
theorem grade_set_projection_idempotent (s : Set ℤ) : G.uniformEventProb s * G.uniformEventProb s = G.uniformEventProb s := by
  rw [uniformEventProb, ← grade_scalar_endomorphism_mul, ← inter_indicator_one, inter_self]
theorem one_sub_grade_set_projection (s : Set ℤ) : 1 - G.uniformEventProb s = G.uniformEventProb sᶜ := by
  rw [sub_eq_iff_eq_add, uniformEventProb, uniformEventProb, ← grade_scalar_endomorphism_add,
    indicator_compl, sub_add_cancel, grade_scalar_endomorphism_one]
theorem image_grade_set_projection_eq_iSup f (s : Set ℤ) : (endomorphismImageTop (G.uniformEventProb s)).endomorphismImage f = ⨆ l ∈ s, endomorphismImageTop (f *
    G.π l) := by
  classical
  rw [← endomorphism_image_mul_eq, endomorphism_image_eq_iSup_grade_images G]
  simp [mul_assoc, uniformEventProb, grade_scalar_end_mul_projection, indicator_apply, apply_ite, iSup_ite, endomorphism_image_eq_bot_iff.2 rfl]
theorem grade_set_projection_image_eq_iSup (s : Set ℤ) : endomorphismImageTop (G.uniformEventProb s) = ⨆ l ∈ s, endomorphismImageTop (G.π l) := by
  simpa [endomorphism_image_one] using G.image_grade_set_projection_eq_iSup 1 s
theorem upper_grade_subspace_eq_proj_image (i : ℤ) : G.upperGradeSubspace i = endomorphismImageTop (G.uniformEventProb (Ici i)) := (grade_set_projection_image_eq_iSup G _).symm
theorem upper_grade_subspace_antitone : Antitone G.upperGradeSubspace := fun _ _ h ↦ biSup_mono fun _ hl ↦ h.trans hl
theorem lower_grade_subspace_monotone : Monotone G.lowerGradeSubspace :=
  fun _ _ h ↦ biSup_mono fun _ hl ↦ hl.trans_le h
theorem projection_image_le_upper_grade {i l} (h : i ≤ l) : endomorphismImageTop (G.π l) ≤ G.upperGradeSubspace i := le_iSup₂_of_le l h le_rfl
theorem projection_image_le_lower_grade {i l} (h : l < i) : endomorphismImageTop (G.π l) ≤ G.lowerGradeSubspace i := le_iSup₂_of_le l h le_rfl
theorem isCompl_steps_of_atomless_level (i : ℤ) : IsCompl (G.upperGradeSubspace i) (G.lowerGradeSubspace i) := by
  simpa [← endomorphismImageTop.eq_def, one_sub_grade_set_projection, grade_set_projection_image_eq_iSup]
    using! is_compl_idempotent_image (ι := Unit) (G.grade_set_projection_idempotent (Ici i))
theorem image_upper_grade_eq_iSup f (i : ℤ) : (G.upperGradeSubspace i).endomorphismImage f = ⨆ l ≥ i, endomorphismImageTop (f * G.π l) := by simp [upperGradeSubspace, endomorphism_image_iSup, endomorphism_image_mul_eq]
theorem image_lower_grade_eq_iSup f (i : ℤ) : (G.lowerGradeSubspace i).endomorphismImage f = ⨆ l < i, endomorphismImageTop (f * G.π l) := by simp [lowerGradeSubspace, endomorphism_image_iSup, endomorphism_image_mul_eq]
/-- A subspace is stabilized by every grading projection exactly when it splits along every pair of complementary grading cuts. -/
theorem stabilizes_projections_iff_splits (S : M.Sub Unit) : (∀ i, Stab (G.π i) S) ↔ ∀ i, S = S ⊓ G.upperGradeSubspace i ⊔ S ⊓ G.lowerGradeSubspace i
    := by
  have q (i : ℤ) := SubspaceSystem.endomorphism_stable_iff_idempotent_split (G.grade_set_projection_idempotent (Ici i)) S
  simp [← endomorphismImageTop.eq_def, one_sub_grade_set_projection, grade_set_projection_image_eq_iSup] at q
  simp [upperGradeSubspace, lowerGradeSubspace, ← q]
  refine ⟨fun h i ↦ G.stabilizes_of_all_grade_blocks fun j k ↦ ?_, fun h i ↦ ?_⟩
  · rw [uniformEventProb, grade_projection_mul_scalar_end, smul_mul_assoc]
    exact ((h j).mul (h k)).smul _
  · convert Stab.subtractProfiles (h i) (h (i + 1)) using 1
    apply G.endomorphism_ext_mul_grade_right
    intro j
    simp [sub_mul, uniformEventProb, grade_scalar_end_mul_projection, indicator_apply, grade_projection_mul_eq_if]
    split_ifs <;> grind
/-- Reverses the integer grading by replacing each index with its negative minus one. -/
def reverseIntegerGrading : IntegerProjectionGrading M where
  π i := G.π (-i - 1)
  idem _ := G.idem _
  mul_eq_zero_of_ne i j h := G.mul_eq_zero_of_ne _ _ (by omega)
  total := top_le_iff.1 (G.total.ge.trans (iSup_le fun i ↦ le_iSup_of_le (-i - 1) (by simp)))
  sq := by
    have inj : Function.Injective fun i : ℤ ↦ -i - 1 := fun i j (h : -i - 1 = -j - 1) ↦ by omega
    simpa [Function.comp_def] using (G.summable_shifted_grade_second_moment 1).comp_injective inj
theorem reverse_grading_upper_eq_lower (i : ℤ) : G.reverseIntegerGrading.upperGradeSubspace i = G.lowerGradeSubspace (-i) := le_antisymm (iSup₂_le fun _ _ ↦ projection_image_le_lower_grade G (by omega))
  (iSup₂_le fun l _ ↦ le_iSup₂_of_le (-l - 1) (by omega) (by simp [reverseIntegerGrading]))
theorem rank_grade_set_projection_le_tsum i : subspaceRank (G.upperGradeSubspace i) ≤
    ∑' l, (Ici i).indicator (fun i ↦ endomorphismRank (π G i)) l := by
  rw [upperGradeSubspace, iSup_subtype', ← _root_.tsum_subtype]
  exact NormalizedCompleteValuedLattice.val_iSup_le_tsum_of_summable
    (a := fun l : Ici i ↦ endomorphismImageTop (π G l)) (G.summable_grade_projection_ranks.subtype _)
theorem tendsto_index_mul_upper_grade_rank : Tendsto (fun n : ℕ ↦ (n : ℝ) * subspaceRank (G.upperGradeSubspace n)) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun n ↦ mul_nonneg n.cast_nonneg (subspace_rank_nonneg _))
    ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (∑' l : ℤ, (l : ℝ) ^ 2 * endomorphismRank (π G l)))
  refine (mul_le_mul_of_nonneg_left (G.rank_grade_set_projection_le_tsum _) n.cast_nonneg).trans ?_
  rw [← tsum_mul_left, ← tsum_div_const]
  refine ((G.summable_grade_projection_ranks.indicator _).mul_left _).tsum_le_tsum ?_ (G.sq.div_const _)
  intro l
  have := endomorphism_rank_nonneg (π G l)
  rw [le_div_iff₀ (Nat.cast_pos.2 hn), mul_right_comm, ← pow_two, indicator_apply, mul_ite, mul_zero]
  split_ifs with h
  · gcongr <;> exact_mod_cast h
  positivity
theorem iInf_upper_grade_eq_bot : ⨅ i, G.upperGradeSubspace i = ⊥ := by
  apply NormalizedCompleteValuedLattice.eq_bot_of_val_nonpos
  refine ge_of_tendsto (tendsto_index_mul_upper_grade_rank G) ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  exact (subspace_rank_mono (iInf_le _ (n : ℤ))).trans $ le_mul_of_one_le_left (subspace_rank_nonneg _) (by simp_all)
open Int ENNReal Real in
theorem upper_grade_steps_form_filtration : IsValuedFiltration fun a : ℝ ↦ G.upperGradeSubspace ⌈a - 1 / 2⌉ := by
  let c (a : ℝ) := ⌈a - 1 / 2⌉
  have hs : Function.Surjective c := fun i ↦ ⟨i + 1 / 2, by aesop⟩
  have ha (H : IntegerProjectionGrading M) : Antitone (H.upperGradeSubspace ∘ c) :=
    H.upper_grade_subspace_antitone.comp_monotone fun _ _ h ↦ ceil_mono (sub_le_sub_right h _)
  have hv (H) := strictMono_subspace_rank.monotone.comp_antitone (ha H)
  have pos (H : IntegerProjectionGrading M) : IntegrableOn (fun a ↦ a * val (H.upperGradeSubspace (c a))) (Ioi 0) := by
    refine integrable_mul_of_summable_step_bound (fun _ ↦ subspace_rank_nonneg _) (H.summable_shifted_grade_second_moment (1 / 2))
      (hv H) (fun _ ↦ subspace_rank_nonneg _) fun a _ ↦ ?_
    refine (ofReal_le_ofReal (H.rank_grade_set_projection_le_tsum _)).trans_eq ?_
    rw [ofReal_tsum_of_nonneg (fun _ ↦ indicator_nonneg (fun _ _ ↦ endomorphism_rank_nonneg _) _) (H.summable_grade_projection_ranks.indicator _)]
    simp +contextual [indicator_apply, c, ceil_le, apply_ite, endomorphismRank, endomorphismImageTop]
  refine ⟨ha G, fun a ↦ ?_, (hs.iSup_comp _).trans ?_, (hs.iInf_comp _).trans G.iInf_upper_grade_eq_bot, pos G, ?_⟩
  · refine le_antisymm (le_iInf₂ fun _ h ↦ ha G h.le) ?_
    rcases exists_between (ceil_lt_add_one (a - 1 / 2)) with ⟨b, hb, hba⟩
    exact iInf₂_le_of_le (b - 1 / 2) (by grind) (G.upper_grade_subspace_antitone (le_ceil_iff.2 (by linarith)))
  · exact top_unique $ G.total.ge.trans $ iSup_mono fun _ ↦ G.projection_image_le_upper_grade le_rfl
  have hp := pos G.reverseIntegerGrading
  rw [← neg_zero] at hp
  refine hp.comp_neg_Iio.mono' (measurable_id.mul (measurable_const.sub (hv G).measurable)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Iio fun a h ↦ ?_)
  rw [total_valuation_eq_total_mass, lattice_val_eq_subspace_rank,
    sub_eq_of_eq_add' (rank_add_rank_of_is_compl (G.isCompl_steps_of_atomless_level (c a))).symm,
    norm_mul, norm_of_nonpos h.le, norm_of_nonneg (subspace_rank_nonneg _), reverse_grading_upper_eq_lower]
  refine mul_le_mul_of_nonneg_left (subspace_rank_mono (G.lower_grade_subspace_monotone ?_)) (neg_nonneg.2 h.le)
  exact le_neg.2 (ceil_le.2 (by grind [ceil_lt_add_one]))
theorem lower_grade_steps_form_filtration : IsValuedFiltration fun a : ℝ ↦ G.lowerGradeSubspace (-⌈a - 1 / 2⌉) := by simpa [reverse_grading_upper_eq_lower] using upper_grade_steps_form_filtration G.reverseIntegerGrading
/-- The decreasing filtration obtained by rounding to half-integer thresholds and taking the upper graded tails. -/
def gradingFiltration : M.F := G.upper_grade_steps_form_filtration.actOnFiltration2
def w' : M.F := G.lower_grade_steps_form_filtration.actOnFiltration2
theorem grading_filtration_step (a : ℝ) : G.gradingFiltration.step a = G.upperGradeSubspace ⌈a - 1 / 2⌉ := rfl
open Int ValuedFiltration in
theorem grading_filtrations_are_opposite : IsOppositeFiltration G.gradingFiltration G.w' := by
  refine is_opposite_of_isCompl_on_dense ((countable_range fun i : ℤ ↦ (i : ℝ) + 1 / 2).dense_compl ℝ) fun a ha ↦ ?_
  change IsCompl (G.upperGradeSubspace _) (G.lowerGradeSubspace _)
  rw [neg_eq_iff_eq_neg.2 ?_]
  · exact isCompl_steps_of_atomless_level G _
  rw [ceil_eq_iff, cast_neg]
  have h := (le_ceil (a - 1 / 2)).lt_of_ne fun e ↦ ha ⟨⌈a - 1 / 2⌉, by linarith⟩
  grind [ceil_lt_add_one]
open Int in
theorem HasBoundedGradeSupport.scaled_grading_has_integral_cutoff {G : IntegerProjectionGrading M} {n} (h : G.HasBoundedGradeSupport n) (m : ℕ) : IsBoundedIntegralFiltration (((2 * m : ℕ) : ℝ≥0) • G.gradingFiltration)
    (2 * m * n) := by
  have st (a : ℝ) : ((2 : ℝ≥0) • G.gradingFiltration).step a = G.upperGradeSubspace (⌈a⌉ / 2) := by
    rw [ValuedFiltration.smul_filtration_step (by norm_num), grading_filtration_step]
    refine congrArg _ (eq_of_forall_ge_iff fun k ↦ ?_)
    rw [ediv_le_iff_le_mul (by omega), ← le_sub_one_iff, ceil_le, ceil_le]
    push_cast
    grind
  have H : IsBoundedIntegralFiltration ((2 : ℝ≥0) • G.gradingFiltration) (2 * n) := by
    simp only [IsBoundedIntegralFiltration, st, ceil_intCast, ceil_neg, floor_natCast, ceil_add_one, ceil_natCast]
    refine ⟨fun _ ↦ trivial, ?_, iSup₂_eq_bot.2 fun l hl ↦ endomorphism_image_eq_bot_iff.2 (h l (.inr (by omega)))⟩
    have hb : G.lowerGradeSubspace (-n) = ⊥ :=
      iSup₂_eq_bot.2 fun l hl ↦ endomorphism_image_eq_bot_iff.2 (h l (.inl hl))
    simpa [hb, neg_ediv_of_dvd] using (G.isCompl_steps_of_atomless_level (-n)).sup_eq_top
  simpa [smul_smul, mul_comm, mul_left_comm] using H.smul m
/-- Complementary monotone chains with full range and summable squared rank drops determine an integer projection grading. -/
theorem exists_projection_grading_of_chains {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C) (h : ∀ i,
    IsCompl (A i) (C i))
    (top : ⨆ i, A i = ⊤) (bot : ⨅ i, A i = ⊥)
    (sq : Summable fun i : ℤ ↦ (i : ℝ) ^ 2 * (subspaceRank (A i) - subspaceRank (A (i + 1)))) :
    ∃ G : IntegerProjectionGrading M, (∀ i, G.upperGradeSubspace i = A i) ∧ ∀ i, G.lowerGradeSubspace i = C i := by
  have hc i := SubspaceSystem.exists_idempotent_of_isCompl (h i)
  simp only [← endomorphismImageTop.eq_def] at hc
  choose e idem im imC using hc
  have mul (i j : ℤ) : e i * e j = e (max i j) := by
    rcases le_total i j with hj | hj
    · rw [max_eq_right hj, ← end_image_le_idem_image_iff (idem i)]
      simpa [im] using hA hj
    · rw [max_eq_left hj]
      have H := hC hj
      rwa [← imC, ← imC, end_image_le_idem_image_iff (IsIdempotentElem.one_sub (idem i)),
        sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, sub_eq_zero, eq_comm] at H
  let d (i : ℤ) := e i - e (i + 1)
  have md (i j) : e i * d j = if i ≤ j then d j else 0 := by
    simp [d, mul_sub, mul, max_def]
    split_ifs <;> first | omega | simp [sub_eq_zero] <;> congr 1 <;> omega
  have dd (i j) : d i * d j = if i = j then d j else 0 := by
    rw [sub_mul, md, md]
    split_ifs <;> first | omega | simp
  have hd i := (dd i i).trans (ite_eq_left rfl)
  have r i := eq_sub_of_add_eq (endomorphism_rank_add_of_orthogonal (hd i) (idem (i + 1))
    (by simp [d, sub_mul, mul])
    (by simp [md])).symm
  simp [endomorphismRank, ← endomorphismImageTop.eq_def, im] at r
  have small := NormalizedCompleteValuedLattice.tendsto_val_iInf_of_antitone hA
  simp [bot, lattice_val_eq_subspace_rank, subspace_rank_bot] at small
  -- At any later cut, the remaining upper tail accounts for the missing grades.
  have image_le i : A i ≤ ⨆ l, endomorphismImageTop (d l) := by
    refine le_of_eventually_le_sup_rank_zero small ((eventually_ge_atTop i).mono fun j hj ↦ ?_)
    refine Int.leInduction le_sup_right (fun j _ ih ↦ ih.trans (sup_le le_sup_left ?_)) j hj
    rw [← im, ← sub_add_cancel (e j) (e (j + 1))]
    exact (endomorphism_image_add_le_sup ..).trans $ sup_le_sup (le_iSup (endomorphismImageTop ∘ d) j) (im _).le
  let G : IntegerProjectionGrading M := ⟨d, hd, fun i j h ↦ by simp [dd, h],
    top_unique (top.ge.trans (iSup_le image_le)),
    by aesop⟩
  -- The chain idempotents act on the grades by membership in their upper tails.
  have tail i : e i = G.uniformEventProb (Ici i) :=
    G.endomorphism_ext_mul_grade_right fun j ↦ by
      simpa [uniformEventProb, grade_scalar_end_mul_projection, indicator_apply] using md i j
  simp [tail, one_sub_grade_set_projection, grade_set_projection_image_eq_iSup] at im imC
  exact ⟨G, im, imC⟩
end IntegerProjectionGrading
open Int ValuedFiltration in
/-- Discretizing opposite filtrations gives complementary graded cuts with the stated atom condition and stabilization by adapted subspaces. -/
theorem exists_grading_of_opposite_filtrations {n n' : M.F} (h : IsOppositeFiltration n n') {δ : ℝ} (hδ : 0 < δ) : ∃ G : IntegerProjectionGrading M,
    (∀ i : ℤ, G.upperGradeSubspace i = n.step (i * δ)) ∧ (∀ i : ℤ, n.slopeMeasure {i * δ} = 0 → G.lowerGradeSubspace i = n'.step (-(i * δ)))
        ∧
      ∀ S, IsSplitElement n n' S → ∀ i, Stab (G.π i) S := open RankedSubspaceSystem in by
  have m := cast_mono.mul_const hδ.le
  rcases IntegerProjectionGrading.exists_projection_grading_of_chains
    (n.anti.comp_monotone m)
    (by exact fun _ _ hij ↦ biSup_mono fun _ hb ↦ (neg_le_neg (m hij)).trans_lt hb)
    (fun i : ℤ ↦ h.isCompl_step_sup_opposite_strict (i * δ))
    ((iSup_eq_iSup_subseq_of_antitone n.anti
      ((tendsto_intCast_atBot_iff.2 tendsto_id).atBot_mul_const hδ)).symm.trans n.top)
    ((iInf_eq_iInf_subseq_of_antitone n.anti
      (tendsto_intCast_atTop_atTop.atTop_mul_const hδ)).symm.trans n.bot)
    (n.summable_sq_mul_discrete_step_drop hδ) with ⟨G, ge, lt⟩
  refine ⟨G, ge, fun i hi ↦ eq_of_le_of_rank_ge ((lt i).trans_le (iSup₂_le fun b hb ↦ n'.anti hb.le)) ?_,
    fun S hS ↦ (G.stabilizes_projections_iff_splits S).2 fun i ↦ ?_⟩
  · have h1 := rank_add_rank_of_is_compl (h.isCompl_steps_of_atomless_level hi)
    have h2 := rank_add_rank_of_is_compl (G.isCompl_steps_of_atomless_level i)
    grind
  · simpa [ge, lt] using h.parallel_subspace_eq_inf_sup hS (i * δ)
end Shukta.DigitFiltrations
end
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} K}
/-- Realizes digit vectors and covectors as filtrations respecting the group action, scaling, duality, and basis convolution laws. -/
structure ProjectiveDigitRealization (a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M) where
  F : DigitVector p → M.F
  H : DigitCovector p → M.F
  vector_equivariant : ∀ (g : finitaryDigitAutomorphisms p) d, d ≠ 0 → a.actOnFiltration2 g (F d) = F (g.1 d)
  covector_equivariant : ∀ (g : finitaryDigitAutomorphisms p) φ, IsFiniteNonzeroCovector p φ → a.actOnFiltration2 g (H φ) = H (φ ∘ₗ g.1.symm.toLinearMap)
  vector_smul_invariant : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  covector_smul_invariant : ∀ (c : ZMod p) φ, c ≠ 0 → H (c • φ) = H φ
  mean : (F (e p 0)).slopeMoment = 0
  opposite_pairs : ValuedFiltration.IsOppositeFiltration (F (e p 0)) (H (coordinateCovector p 0))
  basis_vector_pairing_zero : conePairing (F (e p 0)) (F (e p 1)) = 0
  basis_vector_dual_pairing_zero : conePairing (F (e p 0)) (H (coordinateCovector p 1)) = 0
  basis_dual_pairing_zero : conePairing (H (coordinateCovector p 0)) (H (coordinateCovector p 1)) = 0
  vector_basis_shear_box : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  dual_basis_shear_box : H (coordinateCovector p 0 + coordinateCovector p 1) ⊞₂ H (coordinateCovector p 1) = H (coordinateCovector p 0) ⊞₂ H (coordinateCovector p 1)
/-- Realizes the digit vectors as filtrations satisfying equivariance, scale invariance, centering, and the basic orthogonality and shear laws. -/
structure PrimalDigitRealization (a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M) where
  F : DigitVector p → M.F
  vector_equivariant : ∀ (g : finitaryDigitAutomorphisms p) d, d ≠ 0 → a.actOnFiltration2 g (F d) = F (g.1 d)
  vector_smul_invariant : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  mean : (F (e p 0)).slopeMoment = 0
  basis_vector_pairing_zero : conePairing (F (e p 0)) (F (e p 1)) = 0
  vector_basis_shear_box : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
variable {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
namespace ProjectiveDigitRealization
abbrev f (X : ProjectiveDigitRealization a) i := X.F (e p i)
abbrev h (X : ProjectiveDigitRealization a) i := X.H (coordinateCovector p i)
/-- A filtration lies in the parallel set of the opposite pair at the given basis index. -/
abbrev IsParallelToDigitBasis (X : ProjectiveDigitRealization a) (i : ℕ) (z : M.F) := ValuedFiltration.IsSplitAlongFiltration (X.f i) (X.h i) z
def Eqv (X Y : ProjectiveDigitRealization a) := X.f 0 = Y.f 0 ∧ X.h 0 = Y.h 0
/-- The first two basis filtrations and their duals in one realization lie in the parallel set of the first standard opposite pair in the other. -/
def AreCompatibleRealizations (X Y : ProjectiveDigitRealization a) :=
  Y.IsParallelToDigitBasis 0 (X.f 0) ∧ Y.IsParallelToDigitBasis 0 (X.h 0) ∧ Y.IsParallelToDigitBasis 0 (X.f 1) ∧ Y.IsParallelToDigitBasis 0 (X.h 1)
/-- Takes half the convolution of the vector and covector filtrations associated with a projective point. -/
def projectivePointFiltration (X : ProjectiveDigitRealization a) s := (1 / 2 : ℝ≥0) • (X.F (projectiveDigitVector s) ⊞₂ X.H
    (projectiveDigitCovector s))
/-- Pairs the zeroth standard vector filtrations of two realizations. -/
abbrev basisVectorPairing (X Y : ProjectiveDigitRealization a) := conePairing (X.f 0) (Y.f 0)
def V (X : ProjectiveDigitRealization a) := X.f 0 ⊞₂ X.f 1
def V' (X : ProjectiveDigitRealization a) := X.h 0 ⊞₂ X.h 1
variable {X Y : ProjectiveDigitRealization a}

section FrameComparisons
open ProjectivePlanePairs
variable {u v : DigitVector p} {φ ψ : DigitCovector p}
/-- Records how the action carries the first two standard vector and covector filtrations to the components of a specified frame. -/
private structure FrameActionData (a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M) (g : finitaryDigitAutomorphisms p) (u v : DigitVector p) (φ ψ : DigitCovector p) : Prop where
  f₀ : ∀ X : ProjectiveDigitRealization a, X.F u = a.actOnFiltration2 g (X.f 0)
  f₁ : ∀ X : ProjectiveDigitRealization a, X.F v = a.actOnFiltration2 g (X.f 1)
  h₀ : ∀ X : ProjectiveDigitRealization a, X.H φ = a.actOnFiltration2 g (X.h 0)
  h₁ : ∀ X : ProjectiveDigitRealization a, X.H ψ = a.actOnFiltration2 g (X.h 1)
/-- A single group element simultaneously realizes the four entries of a biorthogonal frame in every realization. -/
private theorem exists_action_realizing_frame (a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M) (h : IsBiorthogonalPair u v φ ψ) : ∃ g, FrameActionData a g u v φ ψ := by
  rcases h with ⟨hf, hg, hv, hw, _, _⟩
  have h1 := inv_ne_zero hv
  have h2 := inv_ne_zero hw
  rcases IsBiorthogonalPair.exists_finitary_map_normalized_pair
    (u := u) (v := v)
    ⟨hf.smul h1, hg.smul h2, by simp_all, by simp_all, by simp_all, by simp_all⟩ (by simp_all) (by simp_all) with ⟨g, g0, g1, d0, d1⟩
  refine ⟨g, ?_⟩
  constructor <;> intro X <;>
    simp [f, ProjectiveDigitRealization.h, X.vector_equivariant, digit_basis_vector_ne_zero,
      X.covector_equivariant, coordinate_covector_is_finite, g0, g1, d0, d1,
      X.covector_smul_invariant _ _ h1, X.covector_smul_invariant _ _ h2]

end FrameComparisons
open ProjectivePlanePairs

theorem Eqv.F (h : Eqv X Y) {d} (hd : d ≠ 0) : X.F d = Y.F d := by
  rcases exists_biorthogonal_pair_of_vector hd with ⟨_, _, _, fr⟩
  rcases exists_action_realizing_frame a fr with ⟨_, k, -⟩
  rw [k, k Y, h.1]

theorem Eqv.H (h : Eqv X Y) {φ} (hφ : IsFiniteNonzeroCovector p φ) : X.H φ = Y.H φ := by
  rcases exists_biorthogonal_pair_of_covector hφ with ⟨_, _, _, fr⟩
  rcases exists_action_realizing_frame a fr with ⟨_, _, _, k, _⟩
  rw [k, k Y, h.2]

theorem reversed_directions_are_opposite (X : ProjectiveDigitRealization a) {d φ} (hφ : IsFiniteNonzeroCovector p φ) (h : φ d ≠ 0) : ValuedFiltration.IsOppositeFiltration (X.F d) (X.H φ) := by
  rcases exists_biorthogonal_extension_of_eval hφ h with ⟨v, ψ, fr⟩
  rcases exists_action_realizing_frame a fr with ⟨_, f, _, h, _⟩
  rw [f, h]
  exact RankedSubspaceSystem.opposite_map_filtration _ _ X.opposite_pairs

theorem realization_mean_zero_and_norm (X : ProjectiveDigitRealization a) {d} (hd : d ≠ 0) : (X.F d).slopeMoment = 0 := by
  rcases exists_biorthogonal_pair_of_vector hd with ⟨_, _, _, fr⟩
  rcases exists_action_realizing_frame a fr with ⟨_, k, -⟩
  rw [k]
  exact (isometric_hom_map_mean_eq ..).trans X.mean

theorem dual_realization_mean_zero (X : ProjectiveDigitRealization a) {φ} (hφ : IsFiniteNonzeroCovector p φ) : (X.H φ).slopeMoment = 0 := by
  rcases exists_covector_apply_ne_zero hφ with ⟨d, hd⟩
  rw [(X.reversed_directions_are_opposite hφ hd).slopeMoment,
    X.realization_mean_zero_and_norm (by aesop), neg_zero]

theorem vector_realization_norm_eq (X : ProjectiveDigitRealization a) {d} (hd : d ≠ 0) : radialNorm (X.F d) = radialNorm (X.f 0) := by
  rcases exists_biorthogonal_pair_of_vector hd with ⟨_, _, _, fr⟩
  rcases exists_action_realizing_frame a fr with ⟨_, k, -⟩
  rw [k]
  exact rank_hom_filtration_norm ..

theorem covector_realization_norm_eq (X : ProjectiveDigitRealization a) {φ} (hφ : IsFiniteNonzeroCovector p φ) : radialNorm (X.H φ) = radialNorm (X.f 0) := by
  rcases exists_covector_apply_ne_zero hφ with ⟨d, hd⟩
  exact (X.reversed_directions_are_opposite hφ hd).realization_norm_eq.trans $ X.vector_realization_norm_eq (by aesop)

private theorem basis_same_kind_pairings_zero (X : ProjectiveDigitRealization a) {i j : ℕ} (h : i ≠ j) :
    conePairing (X.f i) (X.f j) = 0 ∧ conePairing (X.h i) (X.h j) = 0 ∧ conePairing (X.f i) (X.h j) = 0 := by
  rcases exists_action_realizing_frame a (is_biorthogonal_pair_basis h) with ⟨_, a0, a1, b0, b1⟩
  simp [f, ProjectiveDigitRealization.h, a0, a1, b0, b1,
    SubspaceSystemAction.actOnFiltration2, isometric_hom_map_innerProd_eq]
  exact ⟨X.basis_vector_pairing_zero, X.basis_dual_pairing_zero, X.basis_vector_dual_pairing_zero⟩

theorem realizations_compatible_self (X : ProjectiveDigitRealization a) : AreCompatibleRealizations X X :=
  ⟨X.opposite_pairs.is_split_along_opposite_left, X.opposite_pairs.is_split_along_opposite_right,
    (X.opposite_pairs.is_split_along_iff_pairing_sum_zero _).2 (by rw [cone_pairing_comm, X.basis_vector_pairing_zero, (X.basis_same_kind_pairings_zero one_ne_zero).2.2, add_zero]),
    (X.opposite_pairs.is_split_along_iff_pairing_sum_zero _).2 (by rw [cone_pairing_comm, X.basis_vector_dual_pairing_zero, cone_pairing_comm, X.basis_dual_pairing_zero, add_zero])⟩

open ValuedFiltration in
/-- Compatibility places all four filtrations of a biorthogonal frame in the parallel set of its first opposite pair in the other realization. -/
private theorem AreCompatibleRealizations.frame_components_mem_parallel_set (h : AreCompatibleRealizations X Y) {u v φ ψ} (fr : IsBiorthogonalPair u v φ ψ) :
    let P := IsSplitAlongFiltration (Y.F u) (Y.H φ)
    P (X.F u) ∧ P (X.H φ) ∧ P (X.F v) ∧ P (X.H ψ) := by
  rcases exists_action_realizing_frame a fr with ⟨_, a0, a1, b0, b1⟩
  simp [a0, a1, b0, b1, SubspaceSystemAction.actOnFiltration2, isometric_hom_preserves_convolution]
  exact h

theorem AreCompatibleRealizations.symm (h : AreCompatibleRealizations X Y) : AreCompatibleRealizations Y X := by
  have h' := h.frame_components_mem_parallel_set (is_biorthogonal_pair_basis one_ne_zero)
  have k := mutual_filtration_parallelism X.opposite_pairs Y.opposite_pairs h.1 h.2.1
  exact ⟨k.1, k.2, mutual_filtration_parallelism X.opposite_pairs (Y.reversed_directions_are_opposite (coordinate_covector_is_finite 1) (d := e p 1) (by simp)) h'.2.2.1 h'.2.2.2⟩

theorem AreCompatibleRealizations.congr {X' Y'} (h : AreCompatibleRealizations X Y) (hX : Eqv X X') (hY : Eqv Y Y') : AreCompatibleRealizations X' Y' := by
  simpa [AreCompatibleRealizations, IsParallelToDigitBasis, f, ProjectiveDigitRealization.h, hX.F, hX.H,
    hY.F, hY.H, digit_basis_vector_ne_zero, coordinate_covector_is_finite] using h

/-- A compatible vector filtration is parallel to the given opposite pair when its input lies in the covector kernel or the given vector line. -/
theorem AreCompatibleRealizations.vector_parallel_of_kernel_or_line (h : AreCompatibleRealizations X Y) {d φ v} (hφ : IsFiniteNonzeroCovector p φ) (hd : φ d ≠ 0) (statusFlagWeight : v ≠ 0)
    (hf : φ v = 0 ∨ ∃ c : ZMod p, v = c • d) : ValuedFiltration.IsSplitAlongFiltration (Y.F d) (Y.H φ) (X.F v) := by
  rcases hf with hf | ⟨c, rfl⟩
  · rcases exists_second_covector_of_annihilation hφ hd statusFlagWeight hf with ⟨ψ, fr⟩
    exact (h.frame_components_mem_parallel_set fr).2.2.1
  · rcases exists_biorthogonal_extension_of_eval hφ hd with ⟨w, ψ, fr⟩
    rw [X.vector_smul_invariant c d (by simp_all)]
    exact (h.frame_components_mem_parallel_set fr).1

/-- A compatible dual filtration is parallel to the opposite pair when its covector annihilates the given vector or lies on the reference dual line. -/
theorem AreCompatibleRealizations.dual_parallel_of_kernel_or_line (h : AreCompatibleRealizations X Y) {d φ ψ} (hφ : IsFiniteNonzeroCovector p φ) (hd : φ d ≠ 0) (hψ : IsFiniteNonzeroCovector p ψ)
    (hf : ψ d = 0 ∨ ∃ c : ZMod p, ψ = c • φ) : ValuedFiltration.IsSplitAlongFiltration (Y.F d) (Y.H φ) (X.H ψ) := by
  rcases hf with hf | ⟨c, rfl⟩
  · rcases exists_second_vector_of_annihilation hφ hd hψ hf with ⟨v, fr⟩
    exact (h.frame_components_mem_parallel_set fr).2.2.2
  · rcases exists_biorthogonal_extension_of_eval hφ hd with ⟨w, ψ, fr⟩
    rw [X.covector_smul_invariant c φ (by have := hψ.1; simp_all)]
    exact (h.frame_components_mem_parallel_set fr).2.1

/-- Partial convolutions along any injective enumeration of the vector or dual basis have squared norm equal to their length times the common squared norm. -/
theorem reindexed_basis_sum_norm_sq (X : ProjectiveDigitRealization a) (ι : ℕ ↪ ℕ) (n) :
    radialNorm (partialConvolution (fun i ↦ X.f (ι i)) n) ^ 2 = radialNorm (X.f 0) ^ 2 * n ∧
      radialNorm (partialConvolution (fun i ↦ X.h (ι i)) n) ^ 2 = radialNorm (X.f 0) ^ 2 * n := by
  have o i := X.reversed_directions_are_opposite (d := e p (ι i)) (coordinate_covector_is_finite (ι i)) (by simp)
  have hi {i k} (hk : i < k) := ι.injective.ne hk.ne'
  have k {i j} (h : i < j) := X.realizations_compatible_self.frame_components_mem_parallel_set (is_biorthogonal_pair_basis (hi h))
  exact ⟨partial_convolution_norm_sq_orthogonal o
    (fun i ↦ X.vector_realization_norm_eq (digit_basis_vector_ne_zero _))
    (fun i j h ↦ ⟨(o j).to_param_constraints (k h).2.2.1, (X.basis_same_kind_pairings_zero (hi h)).1⟩) n,
    partial_convolution_norm_sq_orthogonal (fun i ↦ (o i).symm)
    (fun i ↦ X.covector_realization_norm_eq (coordinate_covector_is_finite _))
    (fun i j h ↦ ⟨(o j).symm.to_param_constraints (k h).2.2.2.symm, (X.basis_same_kind_pairings_zero (hi h)).2.1⟩) n⟩

/-- Constant pairings along a subsequence of basis vectors and covectors are nonpositive. -/
private theorem off_diagonal_frame_pairings_nonpos (X : ProjectiveDigitRealization a) (ι : ℕ ↪ ℕ) (z : M.F) {r s}
    (H : ∀ i, conePairing (X.f (ι i)) z = r ∧ conePairing (X.h (ι i)) z = s) : r ≤ 0 ∧ s ≤ 0 := by
  have b := X.reindexed_basis_sum_norm_sq ι
  exact ⟨pairing_lower_bound_nonpos_of_growth (fun n ↦ (b n).1.le) (fun i ↦ (H i).1.ge),
    pairing_lower_bound_nonpos_of_growth (fun n ↦ (b n).2.le) (fun i ↦ (H i).2.ge)⟩

/-- Records the matching, opposite, and off-diagonal pairing formulas of two realizations on a biorthogonal frame. -/
private structure BiorthogonalFramePairings (X Y : ProjectiveDigitRealization a) (u v : DigitVector p) (φ ψ : DigitCovector p) : Prop where
  matchingVectorPairing : conePairing (X.F u) (Y.F u) = basisVectorPairing X Y
  first_vector_dual_pairing_eq_neg : conePairing (X.F u) (Y.H φ) = -basisVectorPairing X Y
  HF : conePairing (X.H φ) (Y.F u) = -basisVectorPairing X Y
  HH : conePairing (X.H φ) (Y.H φ) = basisVectorPairing X Y
  second_vector_first_vector_pairing_zero : conePairing (X.F v) (Y.F u) = 0
  second_vector_first_dual_cross_zero : conePairing (X.F v) (Y.H φ) = 0
  second_dual_first_vector_pairing_zero : conePairing (X.H ψ) (Y.F u) = 0
  second_dual_first_dual_pairing_zero : conePairing (X.H ψ) (Y.H φ) = 0
/-- Records the pairings associated with the vector and covector components of a frame. -/
private theorem AreCompatibleRealizations.framePairingData (h : AreCompatibleRealizations X Y) {u v φ ψ} (fr : IsBiorthogonalPair u v φ ψ) : BiorthogonalFramePairings X Y u v φ ψ := by
  rcases exists_action_realizing_frame a fr with ⟨_, a0, a1, b0, b1⟩
  have e := X.opposite_pairs.pairing_opposite_eq_neg h.symm.1
  simp [AreCompatibleRealizations, IsParallelToDigitBasis, Y.opposite_pairs.is_split_along_iff_pairing_sum_zero] at h
  have n (z : M.F) (hz : z = Y.f 0 ∨ z = Y.h 0) : conePairing (X.f 1) z ≤ 0 ∧ conePairing (X.h 1) z ≤ 0 := by
    refine X.off_diagonal_frame_pairings_nonpos succIndexEmbedding z fun i ↦ ?_
    rcases exists_action_realizing_frame a (is_biorthogonal_pair_basis (Nat.succ_ne_zero i).symm) with ⟨_, u0, u1, v0, v1⟩
    rcases hz with rfl | rfl <;> constructor <;>
      conv_lhs =>
        simp [f, ProjectiveDigitRealization.h, u1, v1]
        first | rw [u0] | rw [v0]
        simp [SubspaceSystemAction.actOnFiltration2, isometric_hom_map_innerProd_eq]
  have nf := n _ (.inl rfl)
  have nh := n _ (.inr rfl)
  simp [cone_pairing_comm (Y.f 0)] at e
  constructor <;>
    simp [a0, a1, b0, b1, SubspaceSystemAction.actOnFiltration2, isometric_hom_map_innerProd_eq, basisVectorPairing] <;> linarith

theorem AreCompatibleRealizations.vector_pairing_eq_basis_pairing (h : AreCompatibleRealizations X Y) {d} (hd : d ≠ 0) : conePairing (X.F d) (Y.F d) = basisVectorPairing X Y := by
  rcases exists_biorthogonal_pair_of_vector hd with ⟨v, φ, ψ, fr⟩
  exact (h.framePairingData fr).matchingVectorPairing

theorem AreCompatibleRealizations.dual_pairing_eq_basis_pairing (h : AreCompatibleRealizations X Y) {φ} (hφ : IsFiniteNonzeroCovector p φ) : conePairing (X.H φ) (Y.H φ) = basisVectorPairing X Y := by
  rcases exists_biorthogonal_pair_of_covector hφ with ⟨u, v, ψ, fr⟩
  exact (h.framePairingData fr).HH

/-- The mixed pairing of compatible realizations vanishes on zero evaluation and equals the negative reference pairing otherwise. -/
theorem AreCompatibleRealizations.vector_dual_pairing_eq_if (h : AreCompatibleRealizations X Y) {d φ} (hφ : IsFiniteNonzeroCovector p φ) (hd : d ≠ 0) :
    conePairing (X.F d) (Y.H φ) = if φ d = 0 then 0 else -basisVectorPairing X Y := by
  split_ifs with h0
  · rcases exists_pair_of_covector_annihilates hφ hd h0 with ⟨u, ψ, fr⟩
    exact (h.framePairingData fr).second_vector_first_dual_cross_zero
  · rcases exists_biorthogonal_extension_of_eval hφ h0 with ⟨v, ψ, fr⟩
    exact (h.framePairingData fr).first_vector_dual_pairing_eq_neg

theorem AreCompatibleRealizations.vector_pairing_eq_zero_of_independent (h : AreCompatibleRealizations X Y) {u v} (huv : LinearIndependent (ZMod p) ![u, v]) :
    conePairing (X.F u) (Y.F v) = 0 := by
  rcases exists_biorthogonal_pair_of_indep huv with ⟨φ, ψ, fr, -⟩
  exact (h.framePairingData fr.symm).second_vector_first_vector_pairing_zero

theorem AreCompatibleRealizations.dual_pairing_eq_zero_of_independent (h : AreCompatibleRealizations X Y) {φ ψ} (hφ : IsFiniteNonzeroCovector p φ) (hψ : IsFiniteNonzeroCovector p ψ)
    (huv : LinearIndependent (ZMod p) ![φ, ψ]) : conePairing (X.H φ) (Y.H ψ) = 0 := by
  rcases exists_biorthogonal_pair_of_dual_indep hφ hψ huv with ⟨u, v, fr, -⟩
  exact (h.framePairingData fr.symm).second_dual_first_dual_pairing_zero

/-- The convolution of the filtrations for an independent vector pair depends only on the spanned plane. -/
theorem vector_box_eq_of_span_eq (X : ProjectiveDigitRealization a) {u v u' v'} (h : LinearIndependent (ZMod p) ![u, v])
    (hs : span (ZMod p) {u, v} = span (ZMod p) {u', v'}) :
    X.F u ⊞₂ X.F v = X.F u' ⊞₂ X.F v' := by
  refine pairing_eq_of_span_eq (P := ⊤) (B := fun u v ↦ X.F u ⊞₂ X.F v) (fun _ _ ↦ cone_box_comm ..)
    (fun c u v hc ↦ by rw [X.vector_smul_invariant c u hc]) ?_ trivial trivial h hs
  intro x _ y _ i
  rcases exists_biorthogonal_pair_of_indep i with ⟨_, _, fr, h1, h2⟩
  rcases fr.exists_finitary_map_normalized_pair h1 h2 with ⟨g, rfl, rfl, -⟩
  simp [← map_add, ← X.vector_equivariant g, digit_basis_vector_ne_zero,
    DigitRealizationLemmas.first_two_digit_basis_add_ne_zero]
  simp [SubspaceSystemAction.actOnFiltration2, ← map_filtration_convolution, X.vector_basis_shear_box]

/-- The convolution of two independent finite covector filtrations depends only on their span. -/
theorem dual_box_eq_of_span_eq (X : ProjectiveDigitRealization a) {u v u' v'} (hu : IsFiniteNonzeroCovector p u) (statusFlagWeight : IsFiniteNonzeroCovector p v)
    (h : LinearIndependent (ZMod p) ![u, v])
    (hs : span (ZMod p) {u, v} = span (ZMod p) {u', v'}) :
    X.H u ⊞₂ X.H v = X.H u' ⊞₂ X.H v' := by
  refine pairing_eq_of_span_eq (P := finiteCovectorSubmodule p) (B := fun u v ↦ X.H u ⊞₂ X.H v) (fun _ _ ↦ cone_box_comm ..)
    (fun c u v hc ↦ by rw [X.covector_smul_invariant c u hc]) ?_ hu.2 statusFlagWeight.2 h hs
  intro x hx y hy i
  rcases exists_biorthogonal_pair_of_dual_indep ⟨i.ne_zero 0, hx⟩ ⟨i.ne_zero 1, hy⟩ i with ⟨_, _, fr, h1, h2⟩
  rcases fr.exists_finitary_map_normalized_pair h1 h2 with ⟨g, -, -, rfl, rfl⟩
  simp [← LinearMap.add_comp, ← X.covector_equivariant g, coordinate_covector_is_finite,
    DigitRealizationLemmas.is_finite_covector_add_first_two]
  simp [SubspaceSystemAction.actOnFiltration2, ← map_filtration_convolution, X.dual_basis_shear_box]

open ValuedFiltration in
theorem plane_filtrations_are_opposite (X : ProjectiveDigitRealization a) : ValuedFiltration.IsOppositeFiltration X.V X.V' := by
  have k := X.realizations_compatible_self
  rw [V, V', cone_box_comm, cone_box_comm (X.h 0)]
  exact X.opposite_pairs.box (X.reversed_directions_are_opposite (coordinate_covector_is_finite 1) (by simp)) k.2.2.1 k.2.2.2

open ValuedFiltration in
/-- The constant filtration pairs to zero with both members of an opposite pair when the subspace satisfies the stated stabilization condition. -/
theorem const_pairings_zero_of_stabilized_pairs (X : ProjectiveDigitRealization a) {χ : DigitCovector p} (hχ : χ = 0 ∨ IsFiniteNonzeroCovector p χ) {S}
    (h : ∀ v ψ, χ v = 0 → IsFiniteNonzeroCovector p ψ → ψ v ≠ 0 → IsSplitElement (X.F v) (X.H ψ) S) {v ψ} (statusFlagWeight : χ v =
      0)
    (hψ : IsFiniteNonzeroCovector p ψ) (h' : ψ v ≠ 0) : conePairing (unitStep S) (X.F v) = 0 ∧ conePairing (unitStep S) (X.H ψ) = 0 :=
      by
  rcases exists_translate_dist_sq_eq_two_norm_sq hχ hψ h' with ⟨N, hN⟩
  have bounds : conePairing (unitStep S) (X.F v) ≤ 0 ∧ conePairing (unitStep S) (X.H ψ) ≤ 0 := by
    refine X.off_diagonal_frame_pairings_nonpos ⟨fun i ↦ i + N, add_left_injective N⟩ (unitStep S) fun i ↦ ?_
    rcases hN (i + N) (by omega) with ⟨hz, w, hw, hv, hn⟩
    have := h _ _ hz (coordinate_covector_is_finite (i + N)) (by simp)
    simp [f, ProjectiveDigitRealization.h, cone_pairing_comm _ (unitStep S)]
    grind [IsSplitElement]
  grind [IsSplitElement]

theorem projective_point_filtrations_opposite (X : ProjectiveDigitRealization a) {s t} (h : s ≠ t) : ValuedFiltration.IsOppositeFiltration (X.projectivePointFiltration s) (X.projectivePointFiltration t) := by
  have fr := is_biorthogonal_pair_projective h
  have k := X.realizations_compatible_self.frame_components_mem_parallel_set fr
  have o := (X.reversed_directions_are_opposite fr.integrable_point_from_shifted_base fr.first_diagonal_eval_ne_zero).box (X.reversed_directions_are_opposite fr.integrable_shifted_point_from_base fr.second_diagonal_eval_ne_zero).symm k.2.2.2 k.2.2.1
  rw [cone_box_comm (X.H (projectiveDigitCovector s))] at o
  exact o.smul _

open OnePoint in
/-- Every projective point has a distinct partner whose vector and covector filtrations give the two standard plane convolutions. -/
private theorem exists_projective_point_plane_pair (X : ProjectiveDigitRealization a) s : ∃ t, s ≠ t ∧
    X.V = X.F (projectiveDigitVector s) ⊞₂ X.F (projectiveDigitVector t) ∧ X.V' = X.H (projectiveDigitCovector t) ⊞₂ X.H (projectiveDigitCovector s) := by
  have b := is_biorthogonal_pair_basis (p := p) zero_ne_one
  have v c := X.vector_box_eq_of_span_eq b.indep_generated_of_disjoint_supports (span_digit_basis_eq_projective c)
  have w c := X.dual_box_eq_of_span_eq b.integrable_point_from_shifted_base b.integrable_shifted_point_from_base b.indep' (span_coordinate_covectors_eq_projective c)
  cases s with
  | infty => exact ⟨(0 : ZMod p), infty_ne_coe _, (v 0).trans (cone_box_comm ..), (w 0).trans (cone_box_comm ..)⟩
  | coe c => exact ⟨infty, coe_ne_infty _, v c, w c⟩

/-- Projective point filtrations of compatible realizations pair to half the reference pairing on the diagonal and its negative off the diagonal. -/
theorem AreCompatibleRealizations.projective_pairing_eq_if (h : AreCompatibleRealizations X Y) (s t) [Decidable (s = t)] :
    conePairing (X.projectivePointFiltration s) (Y.projectivePointFiltration t) = if s = t then basisVectorPairing X Y / 2 else -basisVectorPairing X Y / 2 := by
  -- The two lower bounds add up to the upper bound from oppositeness.
  have q (x y z : M.F) := (MetricCone.pairing_sum_le_pairing_box z x y).trans_eq (cone_pairing_comm ..)
  have b i := (add_le_add
    (q (Y.F (projectiveDigitVector i)) (Y.H (projectiveDigitCovector i)) (X.F (projectiveDigitVector s)))
    (q _ _ (X.H (projectiveDigitCovector s)))).trans (q _ _ _)
  rcases X.exists_projective_point_plane_pair s with ⟨u, hu, -⟩
  have hv : s ≠ if s = t then u else t := by split <;> assumption
  have fr := is_biorthogonal_pair_projective hv
  cases h.framePairingData fr
  cases h.framePairingData fr.symm
  have op := (Y.projective_point_filtrations_opposite hv).pairing_opposite_add_nonpos (X.projectivePointFiltration s)
  have := b (if s = t then u else t)
  simp [projectivePointFiltration, cone_pairing_smul_smul] at op ⊢
  have bs := b s
  split_ifs at * <;> subst_vars <;> linarith

/-- For two distinct points, both point filtrations lie in the parallel set of the corresponding opposite pair in a compatible realization. -/
theorem AreCompatibleRealizations.point_filtrations_mem_parallel_set (h : AreCompatibleRealizations X Y) {s t} (hst : s ≠ t) :
    ValuedFiltration.IsSplitAlongFiltration (Y.projectivePointFiltration s) (Y.projectivePointFiltration t) (X.projectivePointFiltration s) ∧ ValuedFiltration.IsSplitAlongFiltration (Y.projectivePointFiltration s) (Y.projectivePointFiltration t) (X.projectivePointFiltration t) := by
  classical
  simp [(Y.projective_point_filtrations_opposite hst).is_split_along_iff_pairing_sum_zero,
    h.projective_pairing_eq_if, hst, hst.symm, neg_div]

open ValuedFiltration in
/-- The projective point filtration and both of its components lie in the parallel set defined by the other realization’s plane filtrations. -/
theorem AreCompatibleRealizations.plane_parallel_set_contains_point_data (h : AreCompatibleRealizations X Y) (s) : IsSplitAlongFiltration Y.V Y.V' (X.projectivePointFiltration s) ∧
    IsSplitAlongFiltration Y.V Y.V' (X.F (projectiveDigitVector s)) ∧ IsSplitAlongFiltration Y.V Y.V' (X.H (projectiveDigitCovector s)) := by
  rcases Y.exists_projective_point_plane_pair s with ⟨t, hst, v, w⟩
  have fr := is_biorthogonal_pair_projective hst
  have o := Y.plane_filtrations_are_opposite
  cases h.framePairingData fr
  cases h.framePairingData fr.symm
  refine ⟨o.is_split_along_smul (o.is_split_along_box ?_ ?_) _, ?_, ?_⟩ <;>
    apply o.mem_parallel_set_of_pairing_add_nonneg <;> rw [v, w] <;>
    refine le_trans ?_ (add_le_add (MetricCone.pairing_sum_le_pairing_box ..)
      (MetricCone.pairing_sum_le_pairing_box ..)) <;> linarith

/-- Convolving the point filtration with half the vector or dual plane filtration recovers the corresponding point component. -/
theorem point_box_half_plane_eq_components (X : ProjectiveDigitRealization a) (s) : X.projectivePointFiltration s ⊞₂ (1 / 2 : ℝ≥0) • X.V = X.F (projectiveDigitVector s) ∧
    X.projectivePointFiltration s ⊞₂ (1 / 2 : ℝ≥0) • X.V' = X.H (projectiveDigitCovector s) := by
  rcases X.exists_projective_point_plane_pair s with ⟨t, hst, v, w⟩
  have fr := is_biorthogonal_pair_projective hst
  have k := X.realizations_compatible_self.frame_components_mem_parallel_set fr
  have k' := X.realizations_compatible_self.frame_components_mem_parallel_set fr.symm
  have o := X.reversed_directions_are_opposite fr.integrable_point_from_shifted_base fr.first_diagonal_eval_ne_zero
  have o' := (X.reversed_directions_are_opposite fr.integrable_shifted_point_from_base fr.second_diagonal_eval_ne_zero).symm
  have r := o'.to_param_constraints k'.2.2.1.symm
  have q := o.to_param_constraints k.2.2.2
  rw [v, w, projectivePointFiltration, ← smul_box_distrib, ← smul_box_distrib,
    FlatLocus.box_translate_cancel_opposites o' r r, cone_box_comm (X.F _) (X.H _),
    cone_box_comm (X.H (projectiveDigitCovector t)), FlatLocus.box_translate_cancel_opposites o q q]
  norm_num [smul_box_distrib, smul_box_smul_same]

theorem Eqv.projectivePointFiltration (h : Eqv X Y) (s) : X.projectivePointFiltration s = Y.projectivePointFiltration s := by
  simp [ProjectiveDigitRealization.projectivePointFiltration, h.F (projective_vector_ne_zero s), h.H (projective_covector_is_finite s)]

open Equiv OnePoint in
/-- Canonical averages over distant swaps of zero and infinity point filtrations converge to half of the respective basis filtrations. -/
theorem tendsto_point_swap_averages (X : ProjectiveDigitRealization a) (n : ℕ) :
    Tendsto (inductiveMean fun l ↦ a.actOnFiltration2 (finitaryBasisSwap p 1 (l + n + 1)) (X.projectivePointFiltration (0 : ZMod p))) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.f 0)) ∧
    Tendsto (inductiveMean fun l ↦ a.actOnFiltration2 (finitaryBasisSwap p 1 (l + n + 1)) (X.projectivePointFiltration OnePoint.infty)) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.h 0)) := by
  let ι : ℕ ↪ ℕ := ⟨fun l ↦ l + (n + 1), add_left_injective _⟩
  have hn := X.covector_smul_invariant (-1) (coordinateCovector p 1) (by simp)
  simp at hn
  simp [projectivePointFiltration, projectiveDigitVector, projectiveDigitCovector,
    hn, SubspaceSystemAction.actOnFiltration2,
    map_filtration_smul, map_filtration_convolution]
  simp [← SubspaceSystemAction.actOnFiltration2.eq_def, X.vector_equivariant, digit_basis_vector_ne_zero,
    X.covector_equivariant, coordinate_covector_is_finite, finitaryBasisSwap,
    swap_apply_of_ne_of_ne zero_ne_one (Nat.succ_ne_zero _).symm]
  simp_rw [cone_box_comm (X.F (e p 0))]
  have b := reindexed_basis_sum_norm_sq X ι
  have k i := (realizations_compatible_self X).frame_components_mem_parallel_set
    (is_biorthogonal_pair_basis (show 0 ≠ ι i by simp))
  exact ⟨tendsto_scaled_translated_average X.opposite_pairs
    (fun i ↦ X.opposite_pairs.to_param_constraints (k i).2.2.2) (fun n ↦ (b n).2) _,
    tendsto_scaled_translated_average X.opposite_pairs.symm
    (fun i ↦ X.opposite_pairs.symm.to_param_constraints (k i).2.2.1.symm) (fun n ↦ (b n).1) _⟩

end ProjectiveDigitRealization

end Shukta.DigitFiltrations
end
end
end
