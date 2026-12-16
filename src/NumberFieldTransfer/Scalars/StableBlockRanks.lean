module

public import NumberFieldTransfer.Scalars.IntegralCoordinates
public import RankedSubspace.GradedSubquotients
public import Mathlib
public import RankedSubspace.ConstraintRealization
public import Valuation.Local.ShiftProfileRealization
public import Valuation.Local.Saturation
public import RankedSubspace.FilteredSymmetries
public import ShuktaDegree.Nodes.FiniteJetProfiles
public import ShuktaDegree.Elimination.LocalMatrixDefects

/-! Builds complete relative-rank systems on scalar-stable coordinate blocks and transports their ranks and shifts to coefficient-ring subspaces. -/

section
@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ShuktaAnalysis.Field
open Shukta

attribute [local instance 2000] Pi.Function.module SubspaceSystem.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O) (T : ClosedSubspaceSystem)
  {κ : Type} [Fintype κ]

/-- Normalizes the ambient relative rank of two embedded stable integer subspaces by the prescribed factor. -/
def stableIntCoordinateRel (f : ℕ) {κ} [Fintype κ] A B :=
  T.rel (embedStableIntSubspace ω T κ A) (embedStableIntSubspace ω T κ B) / f

/-- The ambient relative rank divided by the prescribed scale defines a relative rank on stable integer coordinate subspaces. -/
theorem is_relative_rank_stable_int_coords (f : ℕ) : IsRelativeRank (stableIntCoordinateSystem ω T) (stableIntCoordinateRel ω T f) where
  rel_eq_zero_of_le h := by
    rw [stableIntCoordinateRel, T.rel_eq_zero_of_le ((embed_stable_int_subspace_le_iff ω T).mpr h), ENNReal.zero_div]
  rel_eq_rel_inf_right A B := by
    rw [stableIntCoordinateRel, stableIntCoordinateRel, embed_stable_int_subspace_inf, T.rel_eq_rel_inf_right]
  rel_add hCB hBA := by
    rw [stableIntCoordinateRel, stableIntCoordinateRel, stableIntCoordinateRel, T.rel_add ((embed_stable_int_subspace_le_iff ω T).mpr hCB) ((embed_stable_int_subspace_le_iff ω T).mpr hBA), ENNReal.add_div]
  rel_map t A B := by
    rw [stableIntCoordinateRel, stableIntCoordinateRel, embed_stable_int_subspace_sup, embed_stable_int_subspace_map, embed_stable_int_subspace_comap, restrictedMatrixImage, restrictedMatrixComap, T.rel_map]

/-- Equip the stable integer coordinate system with the relative rank induced from the ambient lattice and divided by the scale. -/
def stableIntRelativeRankSystem (f : ℕ) : RelativeRankSubspaceSystem ℤ := RelativeRankSubspaceSystem.ofSubspaceFamily (stableIntCoordinateSystem ω T) (stableIntCoordinateRel ω T f) (is_relative_rank_stable_int_coords ω T f)

theorem scalar_stable_of_subspace_limit [DecidableEq κ] {S : T.Sub (κ × D)} (A : ℕ → T.Sub (κ × D))
    (hA : ∀ n, IsIntegralScalarStable T ω (A n))
    (h : Tendsto (fun n ↦ T.rel S (A n) + T.rel (A n) S) atTop (𝓝 0)) : IsIntegralScalarStable T ω S := by
  intro a
  apply T.strict
  refine le_antisymm (ge_of_tendsto' h fun n ↦ ?_) zero_le
  calc T.rel (integralScalarImage T ω a S) S
      ≤ T.rel (integralScalarImage T ω a S) (integralScalarImage T ω a (A n)) + T.rel (integralScalarImage T ω a (A n)) S :=
        RelativeRankSubspaceSystem.rel_triangle_bound _ _ _ _
    _ ≤ T.rel S (A n) + (T.rel (integralScalarImage T ω a (A n)) (A n) + T.rel (A n) S) :=
        add_le_add (RelativeRankSubspaceSystem.rel_image_le_of_val_control _ _ _ _) (RelativeRankSubspaceSystem.rel_triangle_bound _ _ _ _)
    _ = T.rel S (A n) + T.rel (A n) S := by
        rw [T.rel_eq_zero_of_le (hA n a), zero_add]

theorem ambient_rel_eq_mul_stable_int_rel {f} (hf : 0 < f) A B :
    T.rel (embedStableIntSubspace ω T κ A) (embedStableIntSubspace ω T κ B) = f * stableIntCoordinateRel ω T f A B :=
  (ENNReal.mul_div_cancel (by positivity) (ENNReal.natCast_ne_top f)).symm

theorem le_of_stable_int_rel_eq_zero {f : ℕ} (hf : 0 < f) {A B : (stableIntCoordinateSystem ω T).Sub κ} (h : stableIntCoordinateRel ω T f A B = 0) : A ≤ B := by
  rw [stableIntCoordinateRel, ENNReal.div_eq_zero_iff] at h
  rcases h with h | h
  · exact (embed_stable_int_subspace_le_iff ω T).mp (T.strict h)
  simp_all

/-- The stable integer coordinate system is complete for relative rank normalized by a positive scale. -/
theorem stable_int_relative_rank_complete {f : ℕ} (hf : 0 < f) : (stableIntRelativeRankSystem ω T f).IsRelRankComplete where
  up {κ} _ A hA hb := by
    classical
    obtain ⟨S, h0, hl⟩ := T.complete.up (fun n ↦ embedStableIntSubspace ω T κ (A n))
      (fun m n h ↦ (embed_stable_int_subspace_le_iff ω T).mpr (hA h)) (by
        rw [iSup_congr fun n ↦ ambient_rel_eq_mul_stable_int_rel ω T hf (A n) (A 0), ← ENNReal.mul_iSup]
        exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top f) hb)
    obtain ⟨B, rfl⟩ := (mem_stable_int_embedding_range_iff ω T S).mpr (scalar_stable_of_subspace_limit ω T _
      (fun n ↦ (mem_stable_int_embedding_range_iff ω T _).mp ⟨A n, rfl⟩) (by simp_all))
    refine ⟨B, fun n ↦ ?_, ?_⟩
    · change T.rel _ _ / f = 0
      simp_all
    · have := ENNReal.Tendsto.div_const hl (b := (f : ℝ≥0∞)) (Or.inr (by positivity))
      simpa
  down {κ} _ A hA hb := by
    classical
    obtain ⟨S, h0, hl⟩ := T.complete.down (fun n ↦ embedStableIntSubspace ω T κ (A n))
      (fun m n h ↦ (embed_stable_int_subspace_le_iff ω T).mpr (hA h)) (by
        rw [iSup_congr fun n ↦ ambient_rel_eq_mul_stable_int_rel ω T hf (A 0) (A n), ← ENNReal.mul_iSup]
        exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top f) hb)
    obtain ⟨B, rfl⟩ := (mem_stable_int_embedding_range_iff ω T S).mpr (scalar_stable_of_subspace_limit ω T _
      (fun n ↦ (mem_stable_int_embedding_range_iff ω T _).mp ⟨A n, rfl⟩) (by simp_all))
    refine ⟨B, fun n ↦ ?_, ?_⟩
    · change T.rel _ _ / f = 0
      simp_all
    · have := ENNReal.Tendsto.div_const hl (b := (f : ℝ≥0∞)) (Or.inr (by positivity))
      simpa

/-- Equips stable integer coordinate subspaces with a complete and strict relative rank at a positive scale. -/
def completeStableIntRankSystem (f : ℕ) (hf : 0 < f) : CompleteRelativeRankSystem.{0} ℤ where
  toRelativeRankSubspaceSystem := stableIntRelativeRankSystem ω T f
  strict h := le_of_stable_int_rel_eq_zero ω T hf h
  complete := stable_int_relative_rank_complete ω T hf

end ShuktaAnalysis.Field
end
noncomputable section
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field
open Shukta

attribute [local instance 2000] Pi.Function.module SubspaceSystem.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O) (T : ClosedSubspaceSystem)
  {κ κ' : Type} [Fintype κ] [Fintype κ']

/-- Selects coefficient-ring submodules whose restrictions belong to the admissible stable integer coordinate family. -/
def integralCoordinateSubmoduleFamily κ : Set (Submodule O (κ → IntegralCoordinateModule ω T.W)) :=
  {S | S.restrictScalars ℤ ∈ stableIntCoordinateFamily ω T κ}

theorem mem_integral_coordinate_family_iff {S : Submodule O (κ → IntegralCoordinateModule ω T.W)} :
    S ∈ integralCoordinateSubmoduleFamily ω T κ ↔
      (S.restrictScalars ℤ).map (fourVertexInputs ω T.W κ : (κ → IntegralCoordinateModule ω T.W) →ₗ[ℤ] (κ × D → T.W)) ∈ T.D (κ × D) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun a _ hx ↦ S.smul_mem a hx⟩⟩

/-- The admissible coefficient-ring coordinate submodules form a subspace system family. -/
theorem is_integral_coordinate_family : IsSubspaceSystemFamily O (IntegralCoordinateModule ω T.W) (integralCoordinateSubmoduleFamily ω T) where
  bot_mem ι _ := (is_stable_int_coordinate_family ω T).bot_mem ι
  inf_mem {ι} _ S S' hS hS' := (is_stable_int_coordinate_family ω T).inf_mem hS hS'
  sup_mem {ι} _ S S' hS hS' := by
    change (S ⊔ S').restrictScalars ℤ ∈ stableIntCoordinateFamily ω T ι
    have e : (S ⊔ S').restrictScalars ℤ = S.restrictScalars ℤ ⊔ S'.restrictScalars ℤ := by
      simp
    rw [e]
    exact (is_stable_int_coordinate_family ω T).sup_mem hS hS'
  map_mem t S hS := by
    rw [mem_integral_coordinate_family_iff, restrict_integral_submodule_map]
    exact T.map_mem _ ((mem_integral_coordinate_family_iff ω T).mp hS)
  matrix_preimage_mem t S hS := by
    rw [mem_integral_coordinate_family_iff, restrict_integral_submodule_comap]
    exact T.matrix_preimage_mem _ ((mem_integral_coordinate_family_iff ω T).mp hS)

/-- Builds the coefficient-ring subspace system from submodules whose flattened coordinate images are admissible. -/
def integralCoordinateSubspaceSystem : SubspaceSystem O := SubspaceSystem.ofSubspaceFamily (IntegralCoordinateModule ω T.W) (integralCoordinateSubmoduleFamily ω T) (is_integral_coordinate_family ω T)

/-- Regards a scalar-stable integer subspace as a submodule over the coefficient ring. -/
def stableIntSubspaceAsRingSubmodule (A : (stableIntCoordinateSystem ω T).Sub κ) : Submodule O (κ → IntegralCoordinateModule ω T.W) where
  carrier := ((A.1 : Submodule ℤ (κ → (stableIntCoordinateSystem ω T).W)) : Set (κ → (stableIntCoordinateSystem ω T).W))
  add_mem' hx hy := A.1.add_mem hx hy
  zero_mem' := A.1.zero_mem
  smul_mem' a x hx := A.2.2 a x hx

/-- Identifies coefficient-ring subspaces with scalar-stable integer subspaces by restriction of scalars. -/
def integralCoordinateOrderIso (κ : Type) [Fintype κ] : (integralCoordinateSubspaceSystem ω T).Sub κ ≃o (stableIntCoordinateSystem ω T).Sub κ where
  toFun S := ⟨S.1.restrictScalars ℤ, S.2⟩
  invFun A := ⟨stableIntSubspaceAsRingSubmodule ω T A, by
    change (stableIntSubspaceAsRingSubmodule ω T A).restrictScalars ℤ ∈ stableIntCoordinateFamily ω T κ
    have e : (stableIntSubspaceAsRingSubmodule ω T A).restrictScalars ℤ = A.1 := Submodule.ext fun _ ↦ Iff.rfl
    rw [e]
    exact A.2⟩
  left_inv _ := Subtype.ext (Submodule.ext fun _ ↦ Iff.rfl)
  right_inv _ := Subtype.ext (Submodule.ext fun _ ↦ Iff.rfl)
  map_rel_iff' := Iff.rfl

/-- Computes relative rank over the coefficient ring through the corresponding stable integer subspaces. -/
def integralCoordinateRel (f : ℕ) {κ} [Fintype κ] A B :=
  stableIntCoordinateRel ω T f (integralCoordinateOrderIso ω T κ A) (integralCoordinateOrderIso ω T κ B)

theorem integral_coordinate_embed_map t (A : (integralCoordinateSubspaceSystem ω T).Sub κ) :
    embedStableIntSubspace ω T κ' (integralCoordinateOrderIso ω T κ' (A.map t)) = restrictedMatrixImage T ω t (embedStableIntSubspace ω T κ (integralCoordinateOrderIso ω T κ A)) :=
  Subtype.ext (restrict_integral_submodule_map ω T.W t A.1)

theorem integral_coordinate_embed_comap t (B : (integralCoordinateSubspaceSystem ω T).Sub κ') :
    embedStableIntSubspace ω T κ (integralCoordinateOrderIso ω T κ (B.pullbackTensorValuation t)) = restrictedMatrixComap T ω t (embedStableIntSubspace ω T κ' (integralCoordinateOrderIso ω T κ' B)) :=
  Subtype.ext (restrict_integral_submodule_comap ω T.W t B.1)

/-- The rank transported along the order isomorphism with stable integer subspaces satisfies the coefficient-ring relative rank axioms. -/
theorem is_relative_rank_integral_coordinates (f : ℕ) : IsRelativeRank (integralCoordinateSubspaceSystem ω T) (integralCoordinateRel ω T f) where
  rel_eq_zero_of_le h := (is_relative_rank_stable_int_coords ω T f).rel_eq_zero_of_le ((integralCoordinateOrderIso ω T _).monotone h)
  rel_eq_rel_inf_right A B := by
    rw [integralCoordinateRel, integralCoordinateRel, map_inf]
    exact (is_relative_rank_stable_int_coords ω T f).rel_eq_rel_inf_right _ _
  rel_add hCB hBA := (is_relative_rank_stable_int_coords ω T f).rel_add ((integralCoordinateOrderIso ω T _).monotone hCB) ((integralCoordinateOrderIso ω T _).monotone hBA)
  rel_map t A B := by
    rw [integralCoordinateRel, integralCoordinateRel, stableIntCoordinateRel, stableIntCoordinateRel, map_sup, embed_stable_int_subspace_sup, integral_coordinate_embed_map, integral_coordinate_embed_comap, restrictedMatrixImage, restrictedMatrixComap, T.rel_map]

/-- Forms the coefficient-ring relative rank system with rank transported from the rescaled integer coordinate system. -/
def integralCoordinateRankSystem (f : ℕ) : RelativeRankSubspaceSystem O := RelativeRankSubspaceSystem.ofSubspaceFamily (integralCoordinateSubspaceSystem ω T) (integralCoordinateRel ω T f) (is_relative_rank_integral_coordinates ω T f)

theorem restrict_scalars_map_cast_int t (S : Submodule O (κ → IntegralCoordinateModule ω T.W)) :
    (S.map (generated_subspace_action (IntegralCoordinateModule ω T.W) (toshiftedReference t : Matrix κ' κ O))).restrictScalars ℤ =
      (S.restrictScalars ℤ).map (generated_subspace_action (IntegralCoordinateModule ω T.W) t) := by
  ext x
  simp [Submodule.restrictScalars_mem, int_matrix_action_cast_eq]

theorem restrict_scalars_comap_cast_int t (S : Submodule O (κ' → IntegralCoordinateModule ω T.W)) :
    (S.comap (generated_subspace_action (IntegralCoordinateModule ω T.W) (toshiftedReference t : Matrix κ' κ O))).restrictScalars ℤ =
      (S.restrictScalars ℤ).comap (generated_subspace_action (IntegralCoordinateModule ω T.W) t) := by
  ext x
  simp [Submodule.restrictScalars_mem, int_matrix_action_cast_eq]

theorem integral_coordinate_iso_map_int t (A : (integralCoordinateSubspaceSystem ω T).Sub κ) :
    integralCoordinateOrderIso ω T κ' (A.map (toshiftedReference t)) = (integralCoordinateOrderIso ω T κ A).map t :=
  Subtype.ext (restrict_scalars_map_cast_int ω T t A.1)

theorem integral_coordinate_iso_comap_int t (B : (integralCoordinateSubspaceSystem ω T).Sub κ') :
    integralCoordinateOrderIso ω T κ (B.pullbackTensorValuation (toshiftedReference t)) = (integralCoordinateOrderIso ω T κ' B).pullbackTensorValuation t :=
  Subtype.ext (restrict_scalars_comap_cast_int ω T t B.1)

theorem integral_coordinate_iso_direct_sum A (B : (integralCoordinateSubspaceSystem ω T).Sub κ') :
    integralCoordinateOrderIso ω T (κ ⊕ κ') (A.degree_direct_sum_of_generated B) = (integralCoordinateOrderIso ω T κ A).degree_direct_sum_of_generated (integralCoordinateOrderIso ω T κ' B) :=
  rfl

end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field
open Shukta

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

open Classical in
/-- Bundles the rescaled integer and coefficient-ring rank systems, their order isomorphism, and the embedding into the ambient local system. -/
structure RescaledStableCoordinateModel (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O) (f : ℕ) where
  Q : CompleteRelativeRankSystem.{0} ℤ
  coefficientRankSystem : RelativeRankSubspaceSystem.{0} O
  J : ∀ (κ : Type) [Fintype κ], Q.toSubspaceSystem.Sub κ ↪o T.Sub (κ × D)
  iso : ∀ (κ : Type) [Fintype κ], coefficientRankSystem.toSubspaceSystem.Sub κ ≃o Q.toSubspaceSystem.Sub κ
  embed_range_iff_scalar_stable : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : T.Sub (κ × D)),
    S ∈ Set.range (J κ) ↔ IsIntegralScalarStable T ω S
  embed_rel_eq_scale_mul : ∀ {κ : Type} [Fintype κ] (A B : Q.toSubspaceSystem.Sub κ), T.rel (J κ A) (J κ B) = (f : ℝ≥0∞) * Q.rel A B
  iso_preserves_relative_rank : ∀ {κ : Type} [Fintype κ] (A B : coefficientRankSystem.toSubspaceSystem.Sub κ), Q.rel (iso κ A) (iso κ B) = coefficientRankSystem.rel A B
  embed_int_matrix_image : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : Q.toSubspaceSystem.Sub κ),
    J κ' (A.map t) = restrictedMatrixImage T ω (toshiftedReference t) (J κ A)
  embed_int_matrix_comap : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : Q.toSubspaceSystem.Sub κ'),
    J κ (B.pullbackTensorValuation t) = restrictedMatrixComap T ω (toshiftedReference t) (J κ' B)
  embed_direct_sum_eq_reindex : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : Q.toSubspaceSystem.Sub κ) (B : Q.toSubspaceSystem.Sub κ'),
    J (κ ⊕ κ') (A.degree_direct_sum_of_generated B) = ((J κ A).degree_direct_sum_of_generated (J κ' B)).map (intEquivPermutationMatrix (Equiv.sumProdDistrib κ κ' D).symm)
  embed_coefficient_matrix_image : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (A : coefficientRankSystem.toSubspaceSystem.Sub κ),
    J κ' (iso κ' (A.map t)) = restrictedMatrixImage T ω t (J κ (iso κ A))
  embed_coefficient_comap : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (B : coefficientRankSystem.toSubspaceSystem.Sub κ'),
    J κ (iso κ (B.pullbackTensorValuation t)) = restrictedMatrixComap T ω t (J κ' (iso κ' B))
  iso_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : coefficientRankSystem.toSubspaceSystem.Sub κ),
    iso κ' (A.map (toshiftedReference t)) = (iso κ A).map t
  iso_preserves_int_comap : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : coefficientRankSystem.toSubspaceSystem.Sub κ'),
    iso κ (B.pullbackTensorValuation (toshiftedReference t)) = (iso κ' B).pullbackTensorValuation t
  iso_preserves_direct_sum : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : coefficientRankSystem.toSubspaceSystem.Sub κ) (B : coefficientRankSystem.toSubspaceSystem.Sub κ'),
    iso (κ ⊕ κ') (A.degree_direct_sum_of_generated B) = (iso κ A).degree_direct_sum_of_generated (iso κ' B)

theorem exists_rescaled_block_digit_model T (ω : Module.Basis D ℤ O) f (hf : 0 < f) :
    Nonempty (RescaledStableCoordinateModel T ω f) := by
  classical
  exact ⟨{
    Q := completeStableIntRankSystem ω T f hf
    coefficientRankSystem := integralCoordinateRankSystem ω T f
    J := fun κ _ ↦ OrderEmbedding.ofMapLEIff (embedStableIntSubspace ω T κ) (fun _ _ ↦ embed_stable_int_subspace_le_iff ω T)
    iso := fun κ _ ↦ integralCoordinateOrderIso ω T κ
    embed_range_iff_scalar_stable := fun S ↦ by
      convert mem_stable_int_embedding_range_iff ω T S using 1
      exact ⟨fun ⟨A, h⟩ ↦ ⟨A, h⟩, fun ⟨A, h⟩ ↦ ⟨A, h⟩⟩
    embed_rel_eq_scale_mul := fun A B ↦ ambient_rel_eq_mul_stable_int_rel ω T hf A B
    iso_preserves_relative_rank := fun _ _ ↦ rfl
    embed_int_matrix_image := fun t A ↦ embed_stable_int_subspace_map ω T t A
    embed_int_matrix_comap := fun t B ↦ embed_stable_int_subspace_comap ω T t B
    embed_direct_sum_eq_reindex := fun A B ↦ embed_stable_int_direct_sum ω T A B
    embed_coefficient_matrix_image := fun t A ↦ integral_coordinate_embed_map ω T t A
    embed_coefficient_comap := fun t B ↦ integral_coordinate_embed_comap ω T t B
    iso_map := fun t A ↦ integral_coordinate_iso_map_int ω T t A
    iso_preserves_int_comap := fun t B ↦ integral_coordinate_iso_comap_int ω T t B
    iso_preserves_direct_sum := fun A B ↦ integral_coordinate_iso_direct_sum ω T A B }⟩

end ShuktaAnalysis.Field
open Filter Topology
namespace ShuktaAnalysis.Field
open Shukta

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

section RelativeRankInequalities
variable {R : Type} [CommRing R] {M : RelativeRankSubspaceSystem.{0} R} {ι : Type} [Fintype ι]

theorem rel_sup_right_eq_rel (A B : M.toSubspaceSystem.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  have h := M.rel_map (1 : Matrix ι ι R) A B
  simp_all

theorem rel_monotone_source {A A'} (h : A ≤ A') (B : M.toSubspaceSystem.Sub ι) : M.rel A B ≤ M.rel A' B := by
  calc M.rel A B ≤ M.rel A A' + M.rel A' B := M.rel_triangle_bound A A' B
    _ = M.rel A' B := by rw [M.rel_eq_zero_of_le h, zero_add]

theorem rel_antitone_target A {B B' : M.toSubspaceSystem.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  calc M.rel A B' ≤ M.rel A B + M.rel B B' := M.rel_triangle_bound A B B'
    _ = M.rel A B := by rw [M.rel_eq_zero_of_le h, add_zero]

theorem rel_sup_source_le_add (A A' B : M.toSubspaceSystem.Sub ι) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B := by
  rw [← rel_sup_right_eq_rel (A ⊔ A') B, sup_assoc, M.rel_add (le_sup_right : B ≤ A' ⊔ B) le_sup_right,
    rel_sup_right_eq_rel, rel_sup_right_eq_rel]
  exact add_le_add (rel_antitone_target A le_sup_right) le_rfl

theorem rel_inf_target_le_add (A B B' : M.toSubspaceSystem.Sub ι) : M.rel A (B ⊓ B') ≤ M.rel A B + M.rel A B' := by
  rw [← M.rel_eq_rel_inf_right A (B ⊓ B')]
  calc M.rel A (A ⊓ (B ⊓ B')) ≤ M.rel A (A ⊓ B) + M.rel (A ⊓ B) (A ⊓ (B ⊓ B')) := M.rel_triangle_bound _ _ _
    _ = M.rel A B + M.rel (A ⊓ B) B' := by rw [M.rel_eq_rel_inf_right, ← inf_assoc, M.rel_eq_rel_inf_right]
    _ ≤ M.rel A B + M.rel A B' := add_le_add le_rfl (rel_monotone_source inf_le_left B')

theorem rel_sup_eq_of_right_le_target A {B C : M.toSubspaceSystem.Sub ι} (h : B ≤ C) : M.rel (A ⊔ B) C = M.rel A C := by
  rw [← rel_sup_right_eq_rel (A ⊔ B) C, sup_assoc, sup_eq_right.2 h, rel_sup_right_eq_rel]

end RelativeRankInequalities

theorem sup_inf_eq_of_left_le {R} [CommRing R] {M : SubspaceSystem.{0} R} {ι} [Fintype ι] {a c} (b : M.Sub ι)
    (h : a ≤ c) : (a ⊔ b) ⊓ c = a ⊔ b ⊓ c := sup_inf_assoc_of_le _ (SubspaceSystem.Sub.subspace_le_iff_coe_le.1 h)

section Stable
variable (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ]

theorem integral_scalar_stable_sup {S S' : T.Sub (κ × D)} (h : IsIntegralScalarStable T ω S) (h' : IsIntegralScalarStable T ω S') :
    IsIntegralScalarStable T ω (S ⊔ S') := fun a ↦ by
  unfold integralScalarImage restrictedMatrixImage at *
  rw [SubspaceSystem.Sub.subspace_map_sup]
  exact sup_le_sup (h a) (h' a)

theorem integral_scalar_stable_inf {S S' : T.Sub (κ × D)} (h : IsIntegralScalarStable T ω S) (h' : IsIntegralScalarStable T ω S') :
    IsIntegralScalarStable T ω (S ⊓ S') := fun a ↦ le_inf ((SubspaceSystem.Sub.subspace_map_mono _ inf_le_left).trans (h a)) ((SubspaceSystem.Sub.subspace_map_mono _ inf_le_right).trans (h' a))

theorem integral_scalar_stable_bot : IsIntegralScalarStable T ω (⊥ : T.Sub (κ × D)) := fun a ↦ by
  unfold integralScalarImage restrictedMatrixImage
  simp

end Stable

namespace RescaledStableCoordinateModel
variable {T : ClosedSubspaceSystem} {ω : Module.Basis D ℤ O} {f : ℕ} (stableModel : RescaledStableCoordinateModel T ω f) {κ : Type} [Fintype κ]

theorem stable_coordinate_image_is_stable [DecidableEq κ] A : IsIntegralScalarStable T ω (stableModel.J κ A) :=
  (stableModel.embed_range_iff_scalar_stable (stableModel.J κ A)).1 ⟨A, rfl⟩

theorem exists_embed_preimage_of_stable [DecidableEq κ] {S} (h : IsIntegralScalarStable T ω S) : ∃ A, stableModel.J κ A = S :=
  (stableModel.embed_range_iff_scalar_stable S).2 h

theorem stable_coordinate_embed_sup (A B : stableModel.Q.toSubspaceSystem.Sub κ) : stableModel.J κ (A ⊔ B) = stableModel.J κ A ⊔ stableModel.J κ B := by
  classical
  obtain ⟨X, hX⟩ := stableModel.exists_embed_preimage_of_stable (integral_scalar_stable_sup T ω (stableModel.stable_coordinate_image_is_stable A) (stableModel.stable_coordinate_image_is_stable B))
  apply le_antisymm
  · rw [← hX]
    refine (stableModel.J κ).le_iff_le.2 (sup_le ((stableModel.J κ).le_iff_le.1 ?_) ((stableModel.J κ).le_iff_le.1 ?_)) <;> rw [hX]
    exacts [le_sup_left, le_sup_right]
  · exact sup_le ((stableModel.J κ).monotone le_sup_left) ((stableModel.J κ).monotone le_sup_right)

theorem stable_coordinate_embed_inf (A B : stableModel.Q.toSubspaceSystem.Sub κ) : stableModel.J κ (A ⊓ B) = stableModel.J κ A ⊓ stableModel.J κ B := by
  classical
  obtain ⟨X, hX⟩ := stableModel.exists_embed_preimage_of_stable (integral_scalar_stable_inf T ω (stableModel.stable_coordinate_image_is_stable A) (stableModel.stable_coordinate_image_is_stable B))
  apply le_antisymm
  · exact le_inf ((stableModel.J κ).monotone inf_le_left) ((stableModel.J κ).monotone inf_le_right)
  · rw [← hX]
    refine (stableModel.J κ).le_iff_le.2 (le_inf ((stableModel.J κ).le_iff_le.1 ?_) ((stableModel.J κ).le_iff_le.1 ?_)) <;> rw [hX]
    exacts [inf_le_left, inf_le_right]

theorem stable_coordinate_embed_bot : stableModel.J κ ⊥ = ⊥ := by
  classical
  obtain ⟨X, hX⟩ := stableModel.exists_embed_preimage_of_stable (integral_scalar_stable_bot T ω (κ := κ))
  exact le_antisymm (((stableModel.J κ).monotone bot_le).trans hX.le) bot_le

open Classical in
/-- Chooses a modeled preimage of an ambient subspace when one exists and returns bottom otherwise. -/
def chooseStablePreimage S := if h : ∃ A, stableModel.J κ A = S then h.choose else ⊥

theorem embed_chosen_stable_preimage [DecidableEq κ] {S} (h : IsIntegralScalarStable T ω S) : stableModel.J κ (stableModel.chooseStablePreimage S) = S := by
  have h' := stableModel.exists_embed_preimage_of_stable h
  unfold chooseStablePreimage
  aesop

theorem isometric_pair_rel_eq (hf : 0 < f) A B :
    stableModel.Q.rel A B = (f : ℝ≥0∞)⁻¹ * T.rel (stableModel.J κ A) (stableModel.J κ B) := by
  rw [stableModel.embed_rel_eq_scale_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top f), one_mul]

theorem tendsto_rel_to_limit_rel {α : Type} {l : Filter α} (hf : 0 < f) (A B : α → stableModel.Q.toSubspaceSystem.Sub κ)
    (h : Tendsto (fun a ↦ T.rel (stableModel.J κ (A a)) (stableModel.J κ (B a))) l (𝓝 0)) :
    Tendsto (fun a ↦ stableModel.Q.rel (A a) (B a)) l (𝓝 0) := by
  simp_rw [stableModel.isometric_pair_rel_eq hf]
  have := ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.inv_ne_top.2 (show (f : ℝ≥0∞) ≠ 0 by positivity)))
  simp_all

end RescaledStableCoordinateModel

/-- Bundles two complementary saturated stable blocks, the matrix compatibility of the main block, and its rank formula. -/
structure ComplementaryIntegralBlocks (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O) (f : ℕ) where
  u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)
  u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)
  pure : ∀ (κ : Type) [Fintype κ], T.IsSaturatedSubspace (u κ)
  pure' : ∀ (κ : Type) [Fintype κ], T.IsSaturatedSubspace (u' κ)
  stable_of_generated_subspace : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], IsIntegralScalarStable T ω (u κ)
  complement_scalar_stable : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], IsIntegralScalarStable T ω (u' κ)
  op : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), restrictedMatrixImage T ω t (u κ) ≤ u κ'
  sup : ∀ (κ : Type) [Fintype κ], u κ ⊔ u' κ = T.o.pow (κ × D)
  inf : ∀ (κ : Type) [Fintype κ], u κ ⊓ u' κ = ⊥
  rk : ∀ (κ : Type) [Fintype κ], T.endomorphismRank (u κ) = f * Fintype.card κ

namespace ComplementaryIntegralBlocks
variable {T : ClosedSubspaceSystem} {ω : Module.Basis D ℤ O} {f : ℕ} (B : ComplementaryIntegralBlocks T ω f) {κ κ' : Type} [Fintype κ]
  [Fintype κ']

def HasFiniteSupportBound (S : T.Sub (κ × D)) := Tendsto (fun φ : ℝ ↦ T.rel S (T.approx_tensor_pow (-φ) (B.u κ))) atTop (𝓝 0)

theorem main_block_mem_closed : B.u κ ∈ T.C (κ × D) := (B.pure κ).1

theorem complement_block_mem_closed : B.u' κ ∈ T.C (κ × D) := (B.pure' κ).1

theorem shifted_complementary_blocks_inf_bot a b : T.approx_tensor_pow a (B.u κ) ⊓ T.approx_tensor_pow b (B.u' κ) = ⊥ := by
  refine le_antisymm ?_ bot_le
  calc T.approx_tensor_pow a (B.u κ) ⊓ T.approx_tensor_pow b (B.u' κ) ≤ T.approx_tensor_pow (min a b) (B.u κ) ⊓ T.approx_tensor_pow (min a b) (B.u' κ) :=
        inf_le_inf (ClosedSubspaceSystem.shift_anti_closed (min_le_left a b) B.main_block_mem_closed) (ClosedSubspaceSystem.shift_anti_closed (min_le_right a b) B.complement_block_mem_closed)
    _ = ⊥ := by rw [← ClosedSubspaceSystem.shift_inf_closed _ B.main_block_mem_closed B.complement_block_mem_closed, B.inf, ClosedSubspaceSystem.shift_bot_eq_bot]

theorem HasFiniteSupportBound.mono {S S' : T.Sub (κ × D)} (h : B.HasFiniteSupportBound S) (le : S' ≤ S) : B.HasFiniteSupportBound S' :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ bot_le)
    (fun _ ↦ rel_monotone_source le _)

theorem HasFiniteSupportBound.join_closed {S S' : T.Sub (κ × D)} (h : B.HasFiniteSupportBound S) (h' : B.HasFiniteSupportBound S') : B.HasFiniteSupportBound (S ⊔ S') := by
  have := h.add h'
  rw [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ ↦ bot_le)
    (fun _ ↦ rel_sup_source_le_add _ _ _)

theorem main_block_is_asymptotically_inside : B.HasFiniteSupportBound (B.u κ) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with φ hφ
  refine (T.rel_eq_zero_of_le ?_).symm
  calc B.u κ = T.approx_tensor_pow 0 (B.u κ) := (ClosedSubspaceSystem.shift_zero_closed B.main_block_mem_closed).symm
    _ ≤ T.approx_tensor_pow (-φ) (B.u κ) := ClosedSubspaceSystem.shift_anti_closed (by linarith) B.main_block_mem_closed

theorem bot_is_asymptotically_in_block : B.HasFiniteSupportBound (⊥ : T.Sub (κ × D)) := HasFiniteSupportBound.mono B (main_block_is_asymptotically_inside B) bot_le

theorem HasFiniteSupportBound.approx_tensor_pow {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) (h : B.HasFiniteSupportBound S) r : B.HasFiniteSupportBound (T.approx_tensor_pow r S) := by
  refine (h.comp (tendsto_atTop_add_const_right _ r tendsto_id)).congr (fun φ ↦ ?_)
  show T.rel S (T.approx_tensor_pow (-(φ + r)) (B.u κ)) = T.rel (T.approx_tensor_pow r S) (T.approx_tensor_pow (-φ) (B.u κ))
  rw [← ClosedSubspaceSystem.rel_shift_closed_eq r hS (T.shift_mem_closed _ _ B.main_block_mem_closed), ← ClosedSubspaceSystem.shift_add_closed r _ B.main_block_mem_closed, show r + -(φ + r) = -φ by ring]

theorem inf_shifted_complement_eq_bot {S : T.Sub (κ × D)} (h : B.HasFiniteSupportBound S) ψ : S ⊓ T.approx_tensor_pow ψ (B.u' κ) = ⊥ := by
  set Z := S ⊓ T.approx_tensor_pow ψ (B.u' κ)
  have key := fun φ ↦ by
    have integerNodeProjectiveConv : Z ⊓ T.approx_tensor_pow (-φ) (B.u κ) = ⊥ := by
      refine le_antisymm ?_ bot_le
      calc Z ⊓ T.approx_tensor_pow (-φ) (B.u κ) ≤ T.approx_tensor_pow (-φ) (B.u κ) ⊓ T.approx_tensor_pow ψ (B.u' κ) :=
            le_inf inf_le_right (inf_le_left.trans inf_le_right)
        _ = ⊥ := B.shifted_complementary_blocks_inf_bot _ _
    calc T.rel Z ⊥ = T.rel Z (T.approx_tensor_pow (-φ) (B.u κ)) := by rw [← integerNodeProjectiveConv, T.rel_eq_rel_inf_right]
      _ ≤ _ := rel_monotone_source inf_le_left _
  exact le_antisymm (T.strict (le_antisymm (ge_of_tendsto' h key) bot_le)) bot_le

/-- Adding a shifted complementary block to both subspaces preserves their relative rank when they are asymptotically inside the main block. -/
theorem rel_sup_shifted_complement_eq {S S' : T.Sub (κ × D)} (h : B.HasFiniteSupportBound S) (h' : B.HasFiniteSupportBound S') (ψ : ℝ) :
    T.rel (S ⊔ T.approx_tensor_pow ψ (B.u' κ)) (S' ⊔ T.approx_tensor_pow ψ (B.u' κ)) = T.rel S S' := by
  set V := T.approx_tensor_pow ψ (B.u' κ)
  have hW : S ⊓ (S' ⊔ V) = S ⊓ S' := by
    refine le_antisymm ?_ (inf_le_inf_left _ le_sup_left)
    have h1 : S ⊓ (S' ⊔ V) ⊔ S' = S' := by
      have e := sup_inf_eq_of_left_le V (le_sup_right : S' ≤ S ⊓ (S' ⊔ V) ⊔ S')
      rw [inf_eq_right.2 (sup_le inf_le_right le_sup_left)] at e
      have : V ⊓ (S ⊓ (S' ⊔ V) ⊔ S') = ⊥ := by
        refine le_antisymm ?_ bot_le
        calc V ⊓ (S ⊓ (S' ⊔ V) ⊔ S') ≤ (S ⊔ S') ⊓ V :=
              le_inf (inf_le_right.trans (sup_le_sup_right inf_le_left _)) inf_le_left
          _ = ⊥ := inf_shifted_complement_eq_bot B (HasFiniteSupportBound.join_closed B h h') ψ
      simp_all
    simp_all
  rw [rel_sup_eq_of_right_le_target S (le_sup_right : V ≤ S' ⊔ V), ← T.rel_eq_rel_inf_right S (S' ⊔ V), hW, T.rel_eq_rel_inf_right]

theorem HasFiniteSupportBound.ofComparison {S : T.Sub (κ × D)} (h : B.HasFiniteSupportBound S) (t : Matrix κ' κ O) : B.HasFiniteSupportBound (restrictedMatrixImage T ω t S) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ bot_le) (fun φ ↦ ?_)
  calc T.rel (restrictedMatrixImage T ω t S) (T.approx_tensor_pow (-φ) (B.u κ')) ≤ T.rel (restrictedMatrixImage T ω t S) (restrictedMatrixImage T ω t (T.approx_tensor_pow (-φ) (B.u κ))) :=
        rel_antitone_target _ (by
    unfold restrictedMatrixImage
    rw [← ClosedSubspaceSystem.shift_map_closed _ _ B.main_block_mem_closed]
    exact (ClosedSubspaceSystem.shift_le_shift_iff_closed _ (T.map_mem_closed _ _ B.main_block_mem_closed) B.main_block_mem_closed).2 (B.op t))
    _ ≤ T.rel S (T.approx_tensor_pow (-φ) (B.u κ)) := RelativeRankSubspaceSystem.rel_image_le_of_val_control _ _ _ _

theorem action_fixes_shift_base_pow r : T.approx_tensor_pow r (T.o.pow (κ × D)) = T.approx_tensor_pow r (B.u κ) ⊔ T.approx_tensor_pow r (B.u' κ) := by
  rw [← ClosedSubspaceSystem.shift_sup_closed _ B.main_block_mem_closed B.complement_block_mem_closed, B.sup]

end ComplementaryIntegralBlocks

theorem integral_scalar_stable_shift {T : ClosedSubspaceSystem} {ω : Module.Basis D ℤ O} {κ} [Fintype κ] [DecidableEq κ]
    {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) (h : IsIntegralScalarStable T ω S) r : IsIntegralScalarStable T ω (T.approx_tensor_pow r S) := fun a ↦ by
  unfold integralScalarImage restrictedMatrixImage at *
  rw [← ClosedSubspaceSystem.shift_map_closed _ _ hS]
  exact (ClosedSubspaceSystem.shift_le_shift_iff_closed _ (T.map_mem_closed _ _ hS) hS).2 (h a)

theorem sum_mem_finset_sup_submodule {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {κ : Type} [DecidableEq κ]
    (p : κ → Submodule R W) (g : κ → W) (h : ∀ i, g i ∈ p i) s : ∑ i ∈ s, g i ∈ s.sup p := by
  refine Finset.induction_on s (by simp) ?_
  intro i s hi ih
  rw [Finset.sum_insert hi, Finset.sup_insert]
  exact Submodule.add_mem_sup (h i) ih

/-- Returns the column that inserts a single coordinate at the chosen index. -/
def coordinateInclusionColumn (R : Type) [CommRing R] {κ : Type} [DecidableEq κ] (i : κ) : Matrix κ Unit R :=
  Matrix.of fun k _ ↦ if k = i then 1 else 0

theorem le_sup_of_coordinate_images {R : Type} [CommRing R] {M : SubspaceSystem.{0} R} {κ} [Fintype κ] [DecidableEq κ]
    (A : M.Sub κ) :
    A ≤ Finset.univ.sup fun i : κ ↦ (A.map (reindexMatrix R fun _ : Unit ↦ i)).map (coordinateInclusionColumn R i) := by
  rw [SubspaceSystem.Sub.subspace_le_iff_coe_le, SubspaceSystem.Sub.coe_subspace_finset_sup]
  intro x hx
  have hx' : x = ∑ i, generated_subspace_action M.W (coordinateInclusionColumn R i) (generated_subspace_action M.W (reindexMatrix R fun _ : Unit ↦ i) x) := by
    funext k
    simp [generated_subspace_action, coordinateInclusionColumn, reindexMatrix]
  rw [hx']
  refine sum_mem_finset_sup_submodule _ _ (fun i ↦ ?_) _
  exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hx)

namespace RescaledStableCoordinateModel
variable {T : ClosedSubspaceSystem} {ω : Module.Basis D ℤ O} {f : ℕ} (stableModel : RescaledStableCoordinateModel T ω f)

theorem stable_coordinate_embed_finset_sup {κ} [Fintype κ] {ι : Type} [DecidableEq ι] (s : Finset ι)
    (A : ι → stableModel.Q.toSubspaceSystem.Sub κ) : stableModel.J κ (s.sup A) = s.sup fun i ↦ stableModel.J κ (A i) := by
  refine Finset.induction_on s (by simp [stableModel.stable_coordinate_embed_bot]) ?_
  intro i s _ ih
  rw [Finset.sup_insert, Finset.sup_insert, stableModel.stable_coordinate_embed_sup, ih]

/-- Chooses the modeled subspace corresponding to the main block in unit arity. -/
def blockBaseSubspace (B : ComplementaryIntegralBlocks T ω f) := stableModel.chooseStablePreimage (B.u Unit)

theorem embed_block_base_pow_eq_main (B : ComplementaryIntegralBlocks T ω f) κ [Fintype κ] :
    stableModel.J κ ((stableModel.blockBaseSubspace B).pow κ) = B.u κ := by
  have embed_block_base_eq_main_block : stableModel.J Unit (stableModel.blockBaseSubspace B) = B.u Unit := 
    stableModel.embed_chosen_stable_preimage (B.stable_of_generated_subspace Unit)
  classical
  apply le_antisymm
  · calc stableModel.J κ ((stableModel.blockBaseSubspace B).pow κ) ≤ stableModel.J κ (Finset.univ.sup fun i : κ ↦
          (((stableModel.blockBaseSubspace B).pow κ).map (reindexMatrix ℤ fun _ : Unit ↦ i)).map (coordinateInclusionColumn ℤ i)) :=
          (stableModel.J κ).monotone (le_sup_of_coordinate_images _)
      _ ≤ B.u κ := by
        rw [stableModel.stable_coordinate_embed_finset_sup]
        refine Finset.sup_le fun i _ ↦ ?_
        rw [stableModel.embed_int_matrix_image]
        exact (SubspaceSystem.Sub.subspace_map_mono _ (by
          rw [← embed_block_base_eq_main_block]
          refine (stableModel.J Unit).monotone ?_
          rw [SubspaceSystem.Sub.subspace_map_le_iff_le_pullback, SubspaceSystem.Sub.subspace_pow_eq_inf_pullbacks]
          exact Finset.inf_le (Finset.mem_univ i)) : restrictedMatrixImage T ω _ _ ≤ restrictedMatrixImage T ω _ _).trans (B.op _)
  · have hX := stableModel.embed_chosen_stable_preimage (B.stable_of_generated_subspace κ)
    rw [← hX]
    refine (stableModel.J κ).monotone ?_
    rw [SubspaceSystem.Sub.subspace_pow_eq_inf_pullbacks]
    refine Finset.le_inf fun i _ ↦ ?_
    rw [← SubspaceSystem.Sub.subspace_map_le_iff_le_pullback, ← (stableModel.J Unit).le_iff_le, stableModel.embed_int_matrix_image, hX, embed_block_base_eq_main_block]
    exact B.op _

end RescaledStableCoordinateModel

/-- Pulling back along a right inverse equals projecting the intersection with the kernel of the complementary idempotent. -/
theorem comap_right_inverse_eq_kernel_map {R} [CommRing R] {M : SubspaceSystem.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) A :
    A.pullbackTensorValuation s = (A ⊓ (⊥ : M.Sub ι).pullbackTensorValuation (1 - s * t)).map t := by
  ext y
  simp 
  constructor
  · intro hy
    refine ⟨generated_subspace_action M.W s y, ⟨hy, ?_⟩, ?_⟩
    · rw [generated_subspace_action_sub_apply, generated_subspace_action_one_apply, ← generated_action_apply_apply_eq_mul, generated_action_apply_apply_eq_mul t s, h, generated_subspace_action_one_apply, sub_self]
    · rw [generated_action_apply_apply_eq_mul, h, generated_subspace_action_one_apply]
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    rw [generated_subspace_action_sub_apply, generated_subspace_action_one_apply, sub_eq_zero] at hx0
    rw [generated_action_apply_apply_eq_mul, ← hx0]
    simpa

theorem ComplementaryIntegralBlocks.rel_block_base_ne_top_of_inside {T : ClosedSubspaceSystem} {ω : Module.Basis D ℤ O} {f : ℕ} (B : ComplementaryIntegralBlocks T ω f) {κ}
    [Fintype κ] {X} (h : B.HasFiniteSupportBound X) : T.rel X (B.u κ) ≠ ∞ := by
  obtain ⟨φ, hφ, hFunctionalOnStep⟩ := ((h.eventually (gt_mem_nhds zero_lt_one)).and (eventually_ge_atTop (0 : ℝ))).exists
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_lt hφ, (by
    have e := ClosedSubspaceSystem.rel_shift_closed_eq φ (T.shift_mem_closed (-φ) _ (B.main_block_mem_closed (κ := κ))) (B.main_block_mem_closed (κ := κ))
    rw [← ClosedSubspaceSystem.shift_add_closed _ _ B.main_block_mem_closed, add_neg_cancel, ClosedSubspaceSystem.shift_zero_closed B.main_block_mem_closed] at e
    rw [← e, (B.pure κ).rel_shift_closed_eq hFunctionalOnStep]
    simp)⟩) (T.rel_triangle_bound _ _ _)

namespace ShiftedPrimeBlockConstruction
variable {T : ClosedSubspaceSystem} {ω : Module.Basis D ℤ O} {f : ℕ} (stableModel : RescaledStableCoordinateModel T ω f) (B : ComplementaryIntegralBlocks T ω f)

/-- Selects modeled subspaces whose images are closed and lie asymptotically inside the distinguished block. -/
def closedBlockSublattice (κ : Type) [Fintype κ] : Sublattice (stableModel.Q.toSubspaceSystem.Sub κ) where
  carrier := {A | stableModel.J κ A ∈ T.C (κ × D) ∧ B.HasFiniteSupportBound (stableModel.J κ A)}
  supClosed' := fun A hA A' hA' ↦ by
    refine ⟨?_, ?_⟩ <;> rw [stableModel.stable_coordinate_embed_sup]
    exacts [(T.C _).sup_mem hA.1 hA'.1, ComplementaryIntegralBlocks.HasFiniteSupportBound.join_closed B hA.2 hA'.2]
  infClosed' := fun A hA A' hA' ↦ by
    refine ⟨?_, ?_⟩ <;> rw [stableModel.stable_coordinate_embed_inf]
    exacts [(T.C _).inf_mem hA.1 hA'.1, ComplementaryIntegralBlocks.HasFiniteSupportBound.mono B hA.2 inf_le_left]

/-- Selects closed subspaces asymptotically in the block whose embedded images have finite relative codimension in the block base. -/
def finiteBlockLattice (κ : Type) [Fintype κ] : Sublattice (stableModel.Q.toSubspaceSystem.Sub κ) where
  carrier := {A | A ∈ closedBlockSublattice stableModel B κ ∧ T.rel (B.u κ) (stableModel.J κ A) ≠ ∞}
  supClosed' := fun A hA A' hA' ↦ by
    refine ⟨(closedBlockSublattice stableModel B κ).sup_mem hA.1 hA'.1, ?_⟩
    rw [stableModel.stable_coordinate_embed_sup]
    exact ne_top_of_le_ne_top hA.2 (rel_antitone_target _ le_sup_left)
  infClosed' := fun A hA A' hA' ↦ by
    refine ⟨(closedBlockSublattice stableModel B κ).inf_mem hA.1 hA'.1, ?_⟩
    rw [stableModel.stable_coordinate_embed_inf]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA.2, hA'.2⟩) (rel_inf_target_le_add _ _ _)

/-- Applies the ambient shift to a modeled subspace through its embedding and chooses a preimage. -/
def transportedBlockShift (r : ℝ) {κ} [Fintype κ] A := stableModel.chooseStablePreimage (T.approx_tensor_pow r (stableModel.J κ A))

variable {stableModel B}

theorem embed_block_shift_eq_shift {κ} [Fintype κ] {A} (hA : A ∈ closedBlockSublattice stableModel B κ) r :
    stableModel.J κ (transportedBlockShift stableModel r A) = T.approx_tensor_pow r (stableModel.J κ A) := by
  classical
  exact stableModel.embed_chosen_stable_preimage (integral_scalar_stable_shift hA.1 (stableModel.stable_coordinate_image_is_stable A) r)

theorem block_shift_mem_closed_sublattice {κ} [Fintype κ] {A : stableModel.Q.toSubspaceSystem.Sub κ} (hA : A ∈ closedBlockSublattice stableModel B κ) r :
    transportedBlockShift stableModel r A ∈ closedBlockSublattice stableModel B κ := by
  refine ⟨?_, ?_⟩ <;> rw [embed_block_shift_eq_shift hA]
  exacts [T.shift_mem_closed _ _ hA.1, ComplementaryIntegralBlocks.HasFiniteSupportBound.approx_tensor_pow B hA.1 hA.2 r]

theorem block_base_pow_mem_closed_sublattice (κ : Type) [Fintype κ] : (stableModel.blockBaseSubspace B).pow κ ∈ closedBlockSublattice stableModel B κ := by
  refine ⟨?_, ?_⟩ <;> rw [stableModel.embed_block_base_pow_eq_main]
  exacts [B.main_block_mem_closed, ComplementaryIntegralBlocks.main_block_is_asymptotically_inside B]

theorem block_base_pow_mem_finite_lattice (κ : Type) [Fintype κ] : (stableModel.blockBaseSubspace B).pow κ ∈ finiteBlockLattice stableModel B κ :=
  ⟨block_base_pow_mem_closed_sublattice κ, by rw [stableModel.embed_block_base_pow_eq_main, T.rel_eq_zero_of_le le_rfl]
                                              simp⟩

theorem embed_shift_block_base_pow (κ : Type) [Fintype κ] r :
    stableModel.J κ (transportedBlockShift stableModel r ((stableModel.blockBaseSubspace B).pow κ)) = T.approx_tensor_pow r (B.u κ) := by
  rw [embed_block_shift_eq_shift (block_base_pow_mem_closed_sublattice κ), stableModel.embed_block_base_pow_eq_main]

end ShiftedPrimeBlockConstruction

namespace ShiftedPrimeBlockConstruction
variable {T : ClosedSubspaceSystem} {ω : Module.Basis D ℤ O} {f : ℕ} {stableModel : RescaledStableCoordinateModel T ω f} {B : ComplementaryIntegralBlocks T ω f}
  {κ : Type} [Fintype κ]

theorem transported_block_shift_add s t {A} (hA : A ∈ closedBlockSublattice stableModel B κ) :
    transportedBlockShift stableModel (s + t) A = transportedBlockShift stableModel s (transportedBlockShift stableModel t A) := by
  apply (stableModel.J κ).injective
  rw [embed_block_shift_eq_shift hA, embed_block_shift_eq_shift (block_shift_mem_closed_sublattice hA t), embed_block_shift_eq_shift hA, ClosedSubspaceSystem.shift_add_closed _ _ hA.1]

theorem transported_block_shift_zero {A} (hA : A ∈ closedBlockSublattice stableModel B κ) : transportedBlockShift stableModel 0 A = A := by
  apply (stableModel.J κ).injective
  rw [embed_block_shift_eq_shift hA, ClosedSubspaceSystem.shift_zero_closed hA.1]

theorem transported_block_shift_le_iff r {A A'} (hA : A ∈ closedBlockSublattice stableModel B κ) (hA' : A' ∈ closedBlockSublattice stableModel B κ) :
    transportedBlockShift stableModel r A ≤ transportedBlockShift stableModel r A' ↔ A ≤ A' := by
  rw [← (stableModel.J κ).le_iff_le, embed_block_shift_eq_shift hA, embed_block_shift_eq_shift hA', ClosedSubspaceSystem.shift_le_shift_iff_closed _ hA.1 hA'.1, (stableModel.J κ).le_iff_le]

theorem rel_main_block_shift_ne_top r : T.rel (B.u κ) (T.approx_tensor_pow r (B.u κ)) ≠ ∞ := by
  rcases le_or_gt 0 r with hr | hr
  · rw [(B.pure κ).rel_shift_closed_eq hr]
    simp
  · rw [T.rel_eq_zero_of_le (by
      calc B.u κ = T.approx_tensor_pow (-r) (T.approx_tensor_pow r (B.u κ)) := (by
        rw [← ClosedSubspaceSystem.shift_add_closed _ _ B.main_block_mem_closed, neg_add_cancel, ClosedSubspaceSystem.shift_zero_closed B.main_block_mem_closed])
        _ ≤ T.approx_tensor_pow r (B.u κ) := T.shift_le_self_of_nonneg (-r) (by linarith) _ (T.shift_mem_closed r _ B.main_block_mem_closed))]
    simp

theorem block_shift_mem_finite_lattice {A} (hA : A ∈ finiteBlockLattice stableModel B κ) r : transportedBlockShift stableModel r A ∈ finiteBlockLattice stableModel B κ := by
  refine ⟨block_shift_mem_closed_sublattice hA.1 r, ?_⟩
  rw [embed_block_shift_eq_shift hA.1]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨rel_main_block_shift_ne_top r, ?_⟩)
    (T.rel_triangle_bound _ (T.approx_tensor_pow r (B.u κ)) _)
  rw [ClosedSubspaceSystem.rel_shift_closed_eq r B.main_block_mem_closed hA.1.1]
  exact hA.2

variable (stableModel B) in
def transportedShift (s : ℝ) κ [Fintype κ] : finiteBlockLattice stableModel B κ ≃o finiteBlockLattice stableModel B κ where
  toFun A := ⟨transportedBlockShift stableModel (-s) A.1, block_shift_mem_finite_lattice A.2 _⟩
  invFun A := ⟨transportedBlockShift stableModel s A.1, block_shift_mem_finite_lattice A.2 _⟩
  left_inv A := Subtype.ext (by
    change transportedBlockShift stableModel s (transportedBlockShift stableModel (-s) A.1) = A.1
    rw [← transported_block_shift_add _ _ A.2.1, add_neg_cancel, transported_block_shift_zero A.2.1])
  right_inv A := Subtype.ext (by
    change transportedBlockShift stableModel (-s) (transportedBlockShift stableModel s A.1) = A.1
    rw [← transported_block_shift_add _ _ A.2.1, neg_add_cancel, transported_block_shift_zero A.2.1])
  map_rel_iff' {A A'} := by
    change transportedBlockShift stableModel (-s) A.1 ≤ transportedBlockShift stableModel (-s) A'.1 ↔ A.1 ≤ A'.1
    exact transported_block_shift_le_iff _ A.2.1 A'.2.1

theorem block_shift_order_iso_apply s A : (transportedShift stableModel B s κ A).1 = transportedBlockShift stableModel (-s) A.1 := rfl

end ShiftedPrimeBlockConstruction

namespace ShiftedPrimeBlockConstruction
variable {T : ClosedSubspaceSystem} {ω : Module.Basis D ℤ O} {f : ℕ} {stableModel : RescaledStableCoordinateModel T ω f} {B : ComplementaryIntegralBlocks T ω f}

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem embed_base_power_eq_block (κ : Type) [Fintype κ] : stableModel.J κ ((stableModel.blockBaseSubspace B).pow κ) = B.u κ := stableModel.embed_block_base_pow_eq_main B κ

theorem block_embedding_map_int t A :
    stableModel.J κ (A.map t) = (stableModel.J ι A).map (restrictScalarsMatrix ω (toshiftedReference t)) := stableModel.embed_int_matrix_image t A

theorem block_embedding_comap_int t A :
    stableModel.J ι (A.pullbackTensorValuation t) = (stableModel.J κ A).pullbackTensorValuation (restrictScalarsMatrix ω (toshiftedReference t)) := stableModel.embed_int_matrix_comap t A

theorem embed_block_shift_of_mem_closed {A} (hA : stableModel.J κ A ∈ T.C (κ × D)) r :
    stableModel.J κ (transportedBlockShift stableModel r A) = T.approx_tensor_pow r (stableModel.J κ A) := by
  classical
  exact stableModel.embed_chosen_stable_preimage (integral_scalar_stable_shift hA (stableModel.stable_coordinate_image_is_stable A) r)

theorem main_block_le_int_comap t : B.u ι ≤ (B.u κ).pullbackTensorValuation (restrictScalarsMatrix ω (toshiftedReference t)) :=
  SubspaceSystem.Sub.subspace_map_le_iff_le_pullback.1 (B.op (toshiftedReference t))

theorem bot_mem_closed_block_sublattice : (⊥ : stableModel.Q.toSubspaceSystem.Sub κ) ∈ closedBlockSublattice stableModel B κ := by
  refine ⟨?_, ?_⟩ <;> rw [stableModel.stable_coordinate_embed_bot]
  exacts [T.bot_mem' _, ComplementaryIntegralBlocks.bot_is_asymptotically_in_block B]

theorem matrix_image_mem_closed_block (t : Matrix κ ι ℤ) : ∀ S ∈ closedBlockSublattice stableModel B ι, S.map t ∈ closedBlockSublattice stableModel B κ := by
  intro S hS
  refine ⟨?_, ?_⟩ <;> rw [block_embedding_map_int]
  exacts [T.map_mem_closed _ _ hS.1, ComplementaryIntegralBlocks.HasFiniteSupportBound.ofComparison B hS.2 (toshiftedReference t)]

theorem inf_comap_mem_closed_block (t : Matrix κ ι ℤ) : ∀ S ∈ closedBlockSublattice stableModel B ι, ∀ S' ∈ closedBlockSublattice stableModel B κ, S ⊓ S'.pullbackTensorValuation t ∈ closedBlockSublattice stableModel B ι := by
  intro S hS S' hS'
  refine ⟨?_, ?_⟩ <;> rw [stableModel.stable_coordinate_embed_inf, block_embedding_comap_int]
  exacts [T.inf_comap_mem_closed _ _ hS.1 _ hS'.1, ComplementaryIntegralBlocks.HasFiniteSupportBound.mono B hS.2 inf_le_left]

theorem finite_block_rel_base_both_directions (hf : 0 < f) : ∀ A ∈ finiteBlockLattice stableModel B κ,
    stableModel.Q.rel A ((stableModel.blockBaseSubspace B).pow κ) ≠ ∞ ∧ stableModel.Q.rel ((stableModel.blockBaseSubspace B).pow κ) A ≠ ∞ := by
  have rel_ne_top_iff_embed_rel_ne_top A B : stableModel.Q.rel A B ≠ ∞ ↔ T.rel (stableModel.J κ A) (stableModel.J κ B) ≠ ∞ := by
    have h0 : (f : ℝ≥0∞) ≠ 0 := by positivity
    rw [stableModel.embed_rel_eq_scale_mul]
    constructor
    · intro h
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top f) h
    aesop
  intro A hA
  rw [rel_ne_top_iff_embed_rel_ne_top, rel_ne_top_iff_embed_rel_ne_top, embed_base_power_eq_block]
  exact ⟨B.rel_block_base_ne_top_of_inside hA.1.2, hA.2⟩

theorem inf_comap_mem_finite_block (t : Matrix κ ι ℤ) : ∀ A ∈ finiteBlockLattice stableModel B ι, ∀ A' ∈ finiteBlockLattice stableModel B κ, A ⊓ A'.pullbackTensorValuation t ∈ finiteBlockLattice stableModel B ι := by
  intro A hA A' hA'
  refine ⟨inf_comap_mem_closed_block t A hA.1 A' hA'.1, ?_⟩
  rw [stableModel.stable_coordinate_embed_inf, block_embedding_comap_int]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA.2, ?_⟩) (rel_inf_target_le_add _ _ _)
  exact ne_top_of_le_ne_top hA'.2 ((rel_monotone_source (main_block_le_int_comap t) _).trans (RelativeRankSubspaceSystem.rel_matrix_comap_le _ _ _ _))

theorem map_sup_mem_finite_block (t : Matrix κ ι ℤ) : ∀ A ∈ finiteBlockLattice stableModel B ι, ∀ A' ∈ finiteBlockLattice stableModel B κ, A.map t ⊔ A' ∈ finiteBlockLattice stableModel B κ := by
  intro A hA A' hA'
  refine ⟨(closedBlockSublattice stableModel B κ).sup_mem (matrix_image_mem_closed_block t A hA.1) hA'.1, ?_⟩
  rw [stableModel.stable_coordinate_embed_sup]
  exact ne_top_of_le_ne_top hA'.2 (rel_antitone_target _ le_sup_right)

/-- Matrix images and pullbacks along a right inverse preserve membership in the finite block lattice. -/
theorem block_map_comap_mem_of_right_inv [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : t * s = 1) :
    (∀ A ∈ finiteBlockLattice stableModel B ι, A.map t ∈ finiteBlockLattice stableModel B κ) ∧ ∀ A ∈ finiteBlockLattice stableModel B ι, A.pullbackTensorValuation s ∈ finiteBlockLattice stableModel B κ := by
  refine ⟨fun A hA ↦ ⟨matrix_image_mem_closed_block t A hA.1, ?_⟩, fun A hA ↦ ⟨?_, ?_⟩⟩
  · have h1 := rel_monotone_source ((stableModel.J κ).monotone (by
      calc (stableModel.blockBaseSubspace B).pow κ = ((stableModel.blockBaseSubspace B).pow κ).map (t * s) := by simp_all
        _ = (((stableModel.blockBaseSubspace B).pow κ).map s).map t := (SubspaceSystem.Sub.subspace_map_map_eq_mul _ _ _).symm
        _ ≤ ((stableModel.blockBaseSubspace B).pow ι).map t := SubspaceSystem.Sub.subspace_map_mono _ (by
          rw [← (stableModel.J ι).le_iff_le, block_embedding_map_int, embed_base_power_eq_block, embed_base_power_eq_block]
          exact B.op (toshiftedReference s)))) (stableModel.J κ (A.map t))
    rw [embed_base_power_eq_block, block_embedding_map_int, block_embedding_map_int, embed_base_power_eq_block] at h1
    rw [block_embedding_map_int]
    exact ne_top_of_le_ne_top hA.2 (h1.trans (RelativeRankSubspaceSystem.rel_image_le_of_val_control _ _ _ _))
  · rw [comap_right_inverse_eq_kernel_map h]
    exact matrix_image_mem_closed_block t _ (inf_comap_mem_closed_block _ A hA.1 ⊥ bot_mem_closed_block_sublattice)
  · rw [block_embedding_comap_int]
    exact ne_top_of_le_ne_top hA.2 ((rel_monotone_source (main_block_le_int_comap s) _).trans (RelativeRankSubspaceSystem.rel_matrix_comap_le _ _ _ _))

theorem finite_block_lattice_le_closed κ [Fintype κ] : finiteBlockLattice stableModel B κ ≤ closedBlockSublattice stableModel B κ := fun _ hA ↦ hA.1

theorem block_shift_le_self_of_nonneg t (ht : 0 ≤ t) : ∀ S ∈ closedBlockSublattice stableModel B κ, transportedBlockShift stableModel t S ≤ S := by
  intro S hS
  rw [← (stableModel.J κ).le_iff_le, embed_block_shift_eq_shift hS]
  exact T.shift_le_self_of_nonneg t ht _ hS.1

theorem block_shift_sup_shifted_base (t φ : ℝ) : ∀ S ∈ closedBlockSublattice stableModel B κ, transportedBlockShift stableModel t S ⊔ transportedBlockShift stableModel φ ((stableModel.blockBaseSubspace B).pow κ) =
    transportedBlockShift stableModel t (S ⊔ transportedBlockShift stableModel (φ - t) ((stableModel.blockBaseSubspace B).pow κ)) := by
  intro S hS
  have ho := block_base_pow_mem_closed_sublattice (stableModel := stableModel) (B := B) κ
  apply (stableModel.J κ).injective
  rw [stableModel.stable_coordinate_embed_sup, embed_block_shift_eq_shift hS, embed_block_shift_eq_shift ho, embed_block_shift_eq_shift ((closedBlockSublattice stableModel B κ).sup_mem hS (block_shift_mem_closed_sublattice ho _)), stableModel.stable_coordinate_embed_sup, embed_block_shift_eq_shift ho, embed_base_power_eq_block,
    ClosedSubspaceSystem.shift_sup_closed _ hS.1 (T.shift_mem_closed _ _ B.main_block_mem_closed), ← ClosedSubspaceSystem.shift_add_closed _ _ B.main_block_mem_closed, add_sub_cancel]

theorem sup_shift_base_mem_finite_block (φ : ℝ) : ∀ S ∈ closedBlockSublattice stableModel B κ, S ⊔ transportedBlockShift stableModel φ ((stableModel.blockBaseSubspace B).pow κ) ∈ finiteBlockLattice stableModel B κ := by
  intro S hS
  refine ⟨(closedBlockSublattice stableModel B κ).sup_mem hS (block_shift_mem_closed_sublattice (block_base_pow_mem_closed_sublattice κ) _), ?_⟩
  rw [stableModel.stable_coordinate_embed_sup, embed_shift_block_base_pow]
  exact ne_top_of_le_ne_top (rel_main_block_shift_ne_top φ) (rel_antitone_target _ le_sup_right)

theorem block_shift_sup r {A A'} (hA : A ∈ closedBlockSublattice stableModel B κ) (hA' : A' ∈ closedBlockSublattice stableModel B κ) :
    transportedBlockShift stableModel r (A ⊔ A') = transportedBlockShift stableModel r A ⊔ transportedBlockShift stableModel r A' := by
  apply (stableModel.J κ).injective
  rw [embed_block_shift_eq_shift ((closedBlockSublattice stableModel B κ).sup_mem hA hA'), stableModel.stable_coordinate_embed_sup, stableModel.stable_coordinate_embed_sup, embed_block_shift_eq_shift hA, embed_block_shift_eq_shift hA', ClosedSubspaceSystem.shift_sup_closed _ hA.1 hA'.1]

theorem block_shift_matrix_image r (t : Matrix κ ι ℤ) {A} (hA : A ∈ closedBlockSublattice stableModel B ι) :
    transportedBlockShift stableModel r (A.map t) = (transportedBlockShift stableModel r A).map t := by
  apply (stableModel.J κ).injective
  rw [embed_block_shift_eq_shift (matrix_image_mem_closed_block t A hA), block_embedding_map_int, block_embedding_map_int, embed_block_shift_eq_shift hA, ClosedSubspaceSystem.shift_map_closed _ _ hA.1]

theorem block_shift_inf_comap r t {A} (hA : A ∈ closedBlockSublattice stableModel B ι)
    {A'} (hA' : A' ∈ closedBlockSublattice stableModel B κ) :
    transportedBlockShift stableModel r (A ⊓ A'.pullbackTensorValuation t) = transportedBlockShift stableModel r A ⊓ (transportedBlockShift stableModel r A').pullbackTensorValuation t := by
  apply (stableModel.J ι).injective
  rw [embed_block_shift_eq_shift (inf_comap_mem_closed_block t A hA A' hA'), stableModel.stable_coordinate_embed_inf, stableModel.stable_coordinate_embed_inf, block_embedding_comap_int, block_embedding_comap_int, embed_block_shift_eq_shift hA, embed_block_shift_eq_shift hA',
    ClosedSubspaceSystem.shift_inf_comap_closed _ _ hA.1 hA'.1]

theorem transported_block_shift_bot (r : ℝ) : transportedBlockShift stableModel r (⊥ : stableModel.Q.toSubspaceSystem.Sub κ) = ⊥ := by
  apply (stableModel.J κ).injective
  rw [embed_block_shift_of_mem_closed (by rw [stableModel.stable_coordinate_embed_bot]
                                          exact T.bot_mem' _), stableModel.stable_coordinate_embed_bot, ClosedSubspaceSystem.shift_bot_eq_bot]

theorem block_shift_comap_of_right_inv [DecidableEq ι] [DecidableEq κ] (r : ℝ) {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : t * s = 1) {A : stableModel.Q.toSubspaceSystem.Sub ι} (hA : A ∈ closedBlockSublattice stableModel B ι) :
    transportedBlockShift stableModel r (A.pullbackTensorValuation s) = (transportedBlockShift stableModel r A).pullbackTensorValuation s := by
  rw [comap_right_inverse_eq_kernel_map h, comap_right_inverse_eq_kernel_map h, block_shift_matrix_image r t (inf_comap_mem_closed_block _ A hA ⊥ bot_mem_closed_block_sublattice),
    block_shift_inf_comap r _ hA bot_mem_closed_block_sublattice, transported_block_shift_bot]

theorem block_shift_direct_sum r {A} (hA : A ∈ closedBlockSublattice stableModel B ι) {A'}
    (hA' : A' ∈ closedBlockSublattice stableModel B κ) : transportedBlockShift stableModel r (A.degree_direct_sum_of_generated A') = (transportedBlockShift stableModel r A).degree_direct_sum_of_generated (transportedBlockShift stableModel r A') := by
  classical
  apply (stableModel.J (ι ⊕ κ)).injective
  rw [embed_block_shift_of_mem_closed (by
    rw [stableModel.embed_direct_sum_eq_reindex]
    exact T.map_mem_closed _ _ (T.directSum_mem_closed _ hA.1 _ hA'.1)), stableModel.embed_direct_sum_eq_reindex, stableModel.embed_direct_sum_eq_reindex, embed_block_shift_eq_shift hA, embed_block_shift_eq_shift hA',
    ClosedSubspaceSystem.shift_map_closed _ _ (T.directSum_mem_closed _ hA.1 _ hA'.1), ClosedSubspaceSystem.shift_directSum_closed _ hA.1 hA'.1]

theorem block_shift_order_iso_add (s t : ℝ) κ [Fintype κ] (A : finiteBlockLattice stableModel B κ) :
    transportedShift stableModel B (s + t) κ A = transportedShift stableModel B s κ (transportedShift stableModel B t κ A) := by
  apply Subtype.ext
  rw [block_shift_order_iso_apply, block_shift_order_iso_apply, block_shift_order_iso_apply, neg_add, transported_block_shift_add _ _ A.2.1]

theorem block_shift_order_iso_preserves_rel (hf : 0 < f) (s : ℝ) κ [Fintype κ] A A' :
    stableModel.Q.rel (transportedShift stableModel B s κ A).1 (transportedShift stableModel B s κ A').1 = stableModel.Q.rel A.1 A'.1 := by
  rw [block_shift_order_iso_apply, block_shift_order_iso_apply, stableModel.isometric_pair_rel_eq hf, stableModel.isometric_pair_rel_eq hf, embed_block_shift_eq_shift A.2.1, embed_block_shift_eq_shift A'.2.1,
    ClosedSubspaceSystem.rel_shift_closed_eq _ A.2.1.1 A'.2.1.1]

/-- A nonnegative order shift enlarges the modeled base, with relative rank equal to the shift multiplied by the arity. -/
theorem block_base_le_shift_and_rel_eq (hf : 0 < f) (s : ℝ) κ [Fintype κ] (hs : 0 ≤ s) :
    (stableModel.blockBaseSubspace B).pow κ ≤ (transportedShift stableModel B s κ ⟨_, block_base_pow_mem_finite_lattice κ⟩).1 ∧
    stableModel.Q.rel (transportedShift stableModel B s κ ⟨_, block_base_pow_mem_finite_lattice κ⟩).1 ((stableModel.blockBaseSubspace B).pow κ) = ENNReal.ofReal (s * Fintype.card κ) := by
  rw [block_shift_order_iso_apply]
  have hm : T.approx_tensor_pow (-s) (B.u κ) ∈ T.C (κ × D) := T.shift_mem_closed _ _ B.main_block_mem_closed
  have e : B.u κ = T.approx_tensor_pow s (T.approx_tensor_pow (-s) (B.u κ)) := by
    rw [← ClosedSubspaceSystem.shift_add_closed _ _ B.main_block_mem_closed, add_neg_cancel, ClosedSubspaceSystem.shift_zero_closed B.main_block_mem_closed]
  refine ⟨?_, ?_⟩
  · rw [← (stableModel.J κ).le_iff_le, embed_shift_block_base_pow, embed_base_power_eq_block]
    calc B.u κ = T.approx_tensor_pow s (T.approx_tensor_pow (-s) (B.u κ)) := e
      _ ≤ T.approx_tensor_pow (-s) (B.u κ) := T.shift_le_self_of_nonneg s hs _ hm
  · rw [stableModel.isometric_pair_rel_eq hf, embed_shift_block_base_pow, embed_base_power_eq_block]
    have e2 : T.rel (T.approx_tensor_pow (-s) (B.u κ)) (B.u κ) = T.rel (B.u κ) (T.approx_tensor_pow s (B.u κ)) := by
      rw [← ClosedSubspaceSystem.rel_shift_closed_eq s hm B.main_block_mem_closed, ← e]
    rw [e2, (B.pure κ).rel_shift_closed_eq hs, B.rk]
    rw [show s * ((f : ℝ) * (Fintype.card κ : ℝ)) = (f : ℝ) * (s * Fintype.card κ) by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← mul_assoc,
      ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top f), one_mul]

end ShiftedPrimeBlockConstruction

namespace RelativeRankClosedness

/-- A relative-rank limit of a sequence of closed subspaces belongs to the closed sublattice. -/
theorem mem_closed_of_symmetric_rel_tendsto {T : ClosedSubspaceSystem} {ι : Type} [Fintype ι] (X : ℕ → T.Sub ι) (Y : T.Sub ι)
    (hX : ∀ n, X n ∈ T.C ι) (h : Tendsto (fun n ↦ T.rel (X n) Y + T.rel Y (X n)) atTop (𝓝 0)) :
    Y ∈ T.C ι := by
  have ho : T.o.pow ι ∈ T.C ι := ClosedSubspaceSystem.base_pow_mem_closed
  have hw : ∀ A A' P : T.Sub ι, T.rel (A ⊔ P) (A' ⊔ P) ≤ T.rel A A' := fun A A' P ↦ by
    rw [rel_sup_eq_of_right_le_target A (le_sup_right : P ≤ A' ⊔ P)]
    exact rel_antitone_target A le_sup_left
  obtain ⟨Y', hY', hClosedLimitTruncationWitness⟩ := T.limit (fun n ↦ Y ⊔ T.approx_tensor_pow n (T.o.pow ι)) (by
    intro N
    refine T.closed (fun n ↦ X n ⊔ T.approx_tensor_pow N (T.o.pow ι)) _ (fun n ↦ T.truncateAtLevel_mem_lattice N _ (hX n)) ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ bot_le)
      (fun n ↦ add_le_add (hw _ _ _) (hw _ _ _))) (by
    intro n
    rw [sup_assoc, sup_eq_right.2 (ClosedSubspaceSystem.shift_anti_closed (by exact_mod_cast Nat.le_succ n) ho)])
  have hClosedReplacementTruncationEq := hClosedLimitTruncationWitness
  have hb1 : ∀ n, T.rel Y' (X n) ≤ T.rel Y (X n) := fun n ↦ by
    rw [T.rel_eq_iSup_truncate Y' hY' (X n) (hX n)]
    refine iSup_le fun φ ↦ ?_
    rw [sup_right_comm, hClosedReplacementTruncationEq φ, sup_right_comm, sup_assoc, rel_sup_right_eq_rel]
    exact rel_antitone_target Y le_sup_left
  have hb2 : ∀ n, T.rel (X n) Y' ≤ T.rel (X n) Y := fun n ↦ by
    rw [T.rel_eq_iSup_truncate (X n) (hX n) Y' hY']
    refine iSup_le fun φ ↦ ?_
    rw [sup_assoc, hClosedReplacementTruncationEq φ, rel_sup_right_eq_rel]
    exact rel_antitone_target (X n) le_sup_left
  have h2 := ge_of_tendsto' h fun n ↦
    calc T.rel Y Y' ≤ T.rel Y (X n) + T.rel (X n) Y' := T.rel_triangle_bound _ _ _
      _ ≤ T.rel Y (X n) + T.rel (X n) Y := by bound
      _ = T.rel (X n) Y + T.rel Y (X n) := add_comm _ _
  have e := le_antisymm (T.strict (le_antisymm h2 bot_le)) (T.strict (le_antisymm (ge_of_tendsto' h fun n ↦
    calc T.rel Y' Y ≤ T.rel Y' (X n) + T.rel (X n) Y := T.rel_triangle_bound _ _ _
      _ ≤ T.rel Y (X n) + T.rel (X n) Y := by bound
      _ = T.rel (X n) Y + T.rel Y (X n) := add_comm _ _) bot_le))
  simp_all

end RelativeRankClosedness

namespace ShiftedPrimeBlockConstruction
variable {T : ClosedSubspaceSystem} {ω : Module.Basis D ℤ O} {f : ℕ} {stableModel : RescaledStableCoordinateModel T ω f} {B : ComplementaryIntegralBlocks T ω f}

/-- The finite block lattice is closed under convergence in symmetric relative rank. -/
theorem finite_block_lattice_is_closed (hf : 0 < f) {ι : Type} [Fintype ι] (A : ℕ → stableModel.Q.toSubspaceSystem.Sub ι) (A' : stableModel.Q.toSubspaceSystem.Sub ι)
    (hA : ∀ n, A n ∈ finiteBlockLattice stableModel B ι)
    (h : Tendsto (fun n ↦ stableModel.Q.rel (A n) A' + stableModel.Q.rel A' (A n)) atTop (𝓝 0)) : A' ∈ finiteBlockLattice stableModel B ι := by
  have hT : Tendsto (fun n ↦ T.rel (stableModel.J ι (A n)) (stableModel.J ι A') + T.rel (stableModel.J ι A') (stableModel.J ι (A n)))
      atTop (𝓝 0) := by
    simp_rw [stableModel.embed_rel_eq_scale_mul, ← mul_add]
    simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.natCast_ne_top f))
  have hC := RelativeRankClosedness.mem_closed_of_symmetric_rel_tendsto _ _ (fun n ↦ (hA n).1.1) hT
  obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 hT) 1 zero_lt_one).exists
  refine ⟨⟨hC, (by
    show Tendsto (fun φ : ℝ ↦ T.rel (stableModel.J ι A') (T.approx_tensor_pow (-φ) (B.u ι))) atTop (𝓝 0)
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 hT) (ε / 2) (ENNReal.half_pos hε.ne')).exists
    filter_upwards [(ENNReal.tendsto_nhds_zero.1 (hA n).1.2) (ε / 2) (ENNReal.half_pos hε.ne')] with φ hφ
    calc T.rel (stableModel.J ι A') (T.approx_tensor_pow (-φ) (B.u ι))
        ≤ T.rel (stableModel.J ι A') (stableModel.J ι (A n)) + T.rel (stableModel.J ι (A n)) (T.approx_tensor_pow (-φ) (B.u ι)) := T.rel_triangle_bound _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (le_add_self.trans hn) hφ
      _ = ε := by simp)⟩, ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(hA n).2, ?_⟩)
    (T.rel_triangle_bound _ (stableModel.J ι (A n)) _)⟩
  aesop

/-- A compatible sequence of finite block truncations has a closed block limit with exactly the prescribed truncations. -/
theorem exists_block_limit_of_truncations (hf : 0 < f) {ι : Type} [Fintype ι] (S : ℕ → stableModel.Q.toSubspaceSystem.Sub ι) (hS : ∀ n, S n ∈ finiteBlockLattice stableModel B ι)
    (h : ∀ n : ℕ, S n = S (n + 1) ⊔ transportedBlockShift stableModel (n : ℝ) ((stableModel.blockBaseSubspace B).pow ι)) :
    ∃ S' ∈ closedBlockSublattice stableModel B ι, ∀ n : ℕ, S' ⊔ transportedBlockShift stableModel (n : ℝ) ((stableModel.blockBaseSubspace B).pow ι) = S n := by
  classical
  have ho : T.o.pow (ι × D) ∈ T.C (ι × D) := ClosedSubspaceSystem.base_pow_mem_closed
  have hu := B.main_block_mem_closed (κ := ι)
  have hu' := B.complement_block_mem_closed (κ := ι)
  have hComplementBlockLeBase := (le_sup_right : B.u' ι ≤ B.u ι ⊔ B.u' ι).trans (B.sup ι).le
  have hXC := fun n ↦ (hS n).1.1
  have hSequenceInsideBlock := fun n ↦ (hS n).1.2
  have hX : ∀ n : ℕ, stableModel.J ι (S n) = stableModel.J ι (S (n + 1)) ⊔ T.approx_tensor_pow n (B.u ι) := fun n ↦ by
    rw [h n, stableModel.stable_coordinate_embed_sup, embed_shift_block_base_pow]
  have hanti : ∀ n, stableModel.J ι (S n) ≤ stableModel.J ι (S 0) := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ k ih => exact (le_sup_left.trans (hX k).ge).trans ih
  obtain ⟨U, hUnitMemC, hLimitTruncationCompatibility⟩ := T.limit (fun N ↦ stableModel.J ι (S N) ⊔ T.approx_tensor_pow N (B.u' ι)) (by
    intro N
    refine (ClosedSubspaceSystem.mem_lattice_iff_rel_base_ne_top ((T.C _).sup_mem (hXC N) (T.shift_mem_closed _ _ hu'))).2 ?_
    rw [← B.sup ι]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩) (rel_sup_source_le_add _ _ _)
    · exact ne_top_of_le_ne_top (hS N).2 (rel_antitone_target _ le_sup_left)
    · refine ne_top_of_le_ne_top ?_ (rel_antitone_target _ le_sup_right)
      rw [(B.pure' ι).rel_shift_closed_eq (Nat.cast_nonneg N)]
      exact ENNReal.ofReal_ne_top) (by
    intro n
    rw [B.action_fixes_shift_base_pow, hX n]
    have hle : T.approx_tensor_pow ((n + 1 : ℕ) : ℝ) (B.u' ι) ≤ T.approx_tensor_pow n (B.u' ι) :=
      ClosedSubspaceSystem.shift_anti_closed (by exact_mod_cast Nat.le_succ n) hu'
    apply le_antisymm
    · exact sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
        (le_sup_right.trans le_sup_right)
    · exact sup_le (sup_le (le_sup_left.trans le_sup_left) (hle.trans le_sup_right))
        (sup_le (le_sup_right.trans le_sup_left) le_sup_right))
  have hAmbientTruncationEq := hLimitTruncationCompatibility
  have hLimitInsideMainBlock := ComplementaryIntegralBlocks.HasFiniteSupportBound.mono B (hSequenceInsideBlock 0) (by
    refine ClosedSubspaceSystem.le_of_forall_le_nat_truncate hUnitMemC (hXC 0) fun φ ↦ ?_
    calc U ≤ U ⊔ T.approx_tensor_pow φ (T.o.pow (ι × D)) := le_sup_left
      _ = stableModel.J ι (S φ) ⊔ T.approx_tensor_pow φ (B.u' ι) := hAmbientTruncationEq φ
      _ ≤ stableModel.J ι (S 0) ⊔ T.approx_tensor_pow φ (T.o.pow (ι × D)) :=
        sup_le_sup (hanti φ) ((ClosedSubspaceSystem.shift_le_shift_iff_closed _ hu' ho).2 hComplementBlockLeBase))
  have hBlockTruncationIdentity : ∀ n : ℕ, U ⊔ T.approx_tensor_pow n (B.u ι) = stableModel.J ι (S n) := by
    intro n
    have hLimitJoinInsideBlock : B.HasFiniteSupportBound (U ⊔ T.approx_tensor_pow n (B.u ι)) :=
      ComplementaryIntegralBlocks.HasFiniteSupportBound.join_closed B hLimitInsideMainBlock (ComplementaryIntegralBlocks.HasFiniteSupportBound.approx_tensor_pow B hu (ComplementaryIntegralBlocks.main_block_is_asymptotically_inside B) _)
    have he : U ⊔ T.approx_tensor_pow n (B.u ι) ⊔ T.approx_tensor_pow n (B.u' ι) = stableModel.J ι (S n) ⊔ T.approx_tensor_pow n (B.u' ι) := by
      rw [sup_assoc, ← B.action_fixes_shift_base_pow, hAmbientTruncationEq]
    have h1 := ComplementaryIntegralBlocks.rel_sup_shifted_complement_eq B hLimitJoinInsideBlock (hSequenceInsideBlock n) (n : ℝ)
    have h2 := ComplementaryIntegralBlocks.rel_sup_shifted_complement_eq B (hSequenceInsideBlock n) hLimitJoinInsideBlock (n : ℝ)
    rw [he, T.rel_eq_zero_of_le (le_refl (stableModel.J ι (S n) ⊔ T.approx_tensor_pow n (B.u' ι)))] at h1 h2
    exact le_antisymm (T.strict h1.symm) (T.strict h2.symm)
  have shift_scale_tendsto_atTop := stableModel.embed_chosen_stable_preimage (fun a ↦ by
    refine ClosedSubspaceSystem.le_of_forall_le_nat_truncate (T.map_mem_closed _ _ hUnitMemC) hUnitMemC fun φ ↦ ?_
    calc integralScalarImage T ω a U ≤ integralScalarImage T ω a (stableModel.J ι (S φ) ⊔ T.approx_tensor_pow φ (B.u' ι)) :=
          SubspaceSystem.Sub.subspace_map_mono _ (le_sup_left.trans (hAmbientTruncationEq φ).le)
      _ ≤ stableModel.J ι (S φ) ⊔ T.approx_tensor_pow φ (B.u' ι) := (fun φ ↦
      integral_scalar_stable_sup T ω (stableModel.stable_coordinate_image_is_stable _) (integral_scalar_stable_shift hu' (B.complement_scalar_stable ι) _)) φ a
      _ = U ⊔ T.approx_tensor_pow φ (T.o.pow (ι × D)) := (hAmbientTruncationEq φ).symm)
  refine ⟨stableModel.chooseStablePreimage U, ?_, fun n ↦ ?_⟩
  · refine ⟨?_, ?_⟩ <;> rw [shift_scale_tendsto_atTop]
    exacts [hUnitMemC, hLimitInsideMainBlock]
  · apply (stableModel.J ι).injective
    rw [stableModel.stable_coordinate_embed_sup, embed_shift_block_base_pow, shift_scale_tendsto_atTop, hBlockTruncationIdentity n]

end ShiftedPrimeBlockConstruction

namespace ShiftedPrimeBlockConstruction
variable {T : ClosedSubspaceSystem} {ω : Module.Basis D ℤ O} {f : ℕ} {stableModel : RescaledStableCoordinateModel T ω f} {B : ComplementaryIntegralBlocks T ω f}

/-- The relative rank of two closed block subspaces is the supremum of the ranks computed after adjoining deeper base shifts. -/
theorem block_rel_eq_iSup_truncated_rel (hf : 0 < f) {ι : Type} [Fintype ι] : ∀ S ∈ closedBlockSublattice stableModel B ι, ∀ S' ∈ closedBlockSublattice stableModel B ι,
    stableModel.Q.rel S S' = ⨆ φ : ℕ, stableModel.Q.rel (S ⊔ S' ⊔ transportedBlockShift stableModel (φ : ℝ) ((stableModel.blockBaseSubspace B).pow ι))
      (S' ⊔ transportedBlockShift stableModel (φ : ℝ) ((stableModel.blockBaseSubspace B).pow ι)) := by
  intro S hS S' hS'
  have key : ∀ φ : ℕ, T.rel (stableModel.J ι S ⊔ stableModel.J ι S' ⊔ T.approx_tensor_pow (φ : ℝ) (T.o.pow (ι × D)))
      (stableModel.J ι S' ⊔ T.approx_tensor_pow (φ : ℝ) (T.o.pow (ι × D))) =
      T.rel (stableModel.J ι (S ⊔ S' ⊔ transportedBlockShift stableModel (φ : ℝ) ((stableModel.blockBaseSubspace B).pow ι)))
        (stableModel.J ι (S' ⊔ transportedBlockShift stableModel (φ : ℝ) ((stableModel.blockBaseSubspace B).pow ι))) := by
    intro φ
    have hu : B.HasFiniteSupportBound (T.approx_tensor_pow (φ : ℝ) (B.u ι)) := ComplementaryIntegralBlocks.HasFiniteSupportBound.approx_tensor_pow B B.main_block_mem_closed (ComplementaryIntegralBlocks.main_block_is_asymptotically_inside B) _
    rw [stableModel.stable_coordinate_embed_sup, stableModel.stable_coordinate_embed_sup, stableModel.stable_coordinate_embed_sup, embed_shift_block_base_pow, B.action_fixes_shift_base_pow]
    simp [← sup_assoc]
    exact B.rel_sup_shifted_complement_eq (ComplementaryIntegralBlocks.HasFiniteSupportBound.join_closed B (ComplementaryIntegralBlocks.HasFiniteSupportBound.join_closed B hS.2 hS'.2) hu)
      (ComplementaryIntegralBlocks.HasFiniteSupportBound.join_closed B hS'.2 hu) _
  rw [stableModel.isometric_pair_rel_eq hf S S', T.rel_eq_iSup_truncate (stableModel.J ι S) hS.1 (stableModel.J ι S') hS'.1, ENNReal.mul_iSup]
  refine iSup_congr fun φ ↦ ?_
  rw [stableModel.isometric_pair_rel_eq hf, key φ]

/-- The sum of the two relative-rank tails against opposite base shifts tends to zero on the finite block lattice. -/
theorem tendsto_block_rel_shift_errors (hf : 0 < f) {ι : Type} [Fintype ι] : ∀ A ∈ finiteBlockLattice stableModel B ι, Tendsto (fun φ : ℝ ↦
    stableModel.Q.rel A (transportedBlockShift stableModel (-φ) ((stableModel.blockBaseSubspace B).pow ι)) + stableModel.Q.rel (transportedBlockShift stableModel φ ((stableModel.blockBaseSubspace B).pow ι)) A) atTop (𝓝 0) := by
  intro A hA
  have hXI := hA.1.2
  have hCompletedSubspaceMembership : stableModel.J ι A ⊔ B.u' ι ∈ T.L (ι × D) := by
    rw [ClosedSubspaceSystem.mem_lattice_iff_rel_base_ne_top ((T.C _).sup_mem (hA.1.1) B.complement_block_mem_closed), ← B.sup ι]
    refine ne_top_of_le_ne_top ?_ (rel_sup_source_le_add _ _ _)
    rw [T.rel_eq_zero_of_le (le_sup_right : B.u' ι ≤ stableModel.J ι A ⊔ B.u' ι), add_zero]
    exact ne_top_of_le_ne_top hA.2 (rel_antitone_target _ le_sup_left)
  have h1 : Tendsto (fun φ : ℝ ↦ T.rel (stableModel.J ι A) (T.approx_tensor_pow (-φ) (B.u ι))) atTop (𝓝 0) := hXI
  have e1 := stableModel.tendsto_rel_to_limit_rel hf (fun _ : ℝ ↦ A) (fun φ : ℝ ↦ transportedBlockShift stableModel (-φ) ((stableModel.blockBaseSubspace B).pow ι))
    (by simpa only [embed_shift_block_base_pow] using h1)
  have e2 := stableModel.tendsto_rel_to_limit_rel hf (fun φ : ℝ ↦ transportedBlockShift stableModel φ ((stableModel.blockBaseSubspace B).pow ι)) (fun _ : ℝ ↦ A)
    (by simpa only [embed_shift_block_base_pow] using (by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails _ hCompletedSubspaceMembership)
      (fun _ ↦ zero_le) (fun φ ↦ ?_)
    calc T.rel (T.approx_tensor_pow φ (B.u ι)) (stableModel.J ι A)
        = T.rel (T.approx_tensor_pow φ (B.u ι) ⊔ T.approx_tensor_pow 0 (B.u' ι)) (stableModel.J ι A ⊔ T.approx_tensor_pow 0 (B.u' ι)) :=
          (B.rel_sup_shifted_complement_eq (ComplementaryIntegralBlocks.HasFiniteSupportBound.approx_tensor_pow B B.main_block_mem_closed (ComplementaryIntegralBlocks.main_block_is_asymptotically_inside B) φ) hXI 0).symm
      _ = T.rel (T.approx_tensor_pow φ (B.u ι)) (stableModel.J ι A ⊔ B.u' ι) := by
          rw [ClosedSubspaceSystem.shift_zero_closed B.complement_block_mem_closed, rel_sup_eq_of_right_le_target _ le_sup_right]
      _ ≤ T.rel (T.approx_tensor_pow φ (T.o.pow (ι × D))) (stableModel.J ι A ⊔ B.u' ι) := by
          apply rel_monotone_source
          rw [B.action_fixes_shift_base_pow]
          exact le_sup_left
      _ ≤ _ := le_add_self))
  simpa only [add_zero] using e1.add e2

end ShiftedPrimeBlockConstruction

namespace BlockDirectSumCalculus

theorem rel_direct_sum_le_add (T : ClosedSubspaceSystem) {ι κ} [Fintype ι] [Fintype κ] (A A' : T.Sub ι) (C C' : T.Sub κ) :
    T.rel (A.degree_direct_sum_of_generated C) (A'.degree_direct_sum_of_generated C') ≤ T.rel A A' + T.rel C C' := by
  rw [SubspaceSystem.Sub.subspace_direct_sum_eq_inf_pullbacks, SubspaceSystem.Sub.subspace_direct_sum_eq_inf_pullbacks]
  refine (rel_inf_target_le_add _ _ _).trans (add_le_add ?_ ?_)
  · exact (rel_monotone_source inf_le_left _).trans (RelativeRankSubspaceSystem.rel_matrix_comap_le _ _ _ _)
  · exact (rel_monotone_source inf_le_right _).trans (RelativeRankSubspaceSystem.rel_matrix_comap_le _ _ _ _)

open Classical in
theorem main_block_direct_sum_eq_reindex {T : ClosedSubspaceSystem} {ω : Module.Basis D ℤ O} {f : ℕ} (stableModel : RescaledStableCoordinateModel T ω f) (B : ComplementaryIntegralBlocks T ω f)
    ι κ [Fintype ι] [Fintype κ] :
    B.u (ι ⊕ κ) = ((B.u ι).degree_direct_sum_of_generated (B.u κ)).map (intEquivPermutationMatrix (Equiv.sumProdDistrib ι κ D).symm) := by
  rw [← stableModel.embed_block_base_pow_eq_main B (ι ⊕ κ), RankedSubquotientCalculus.subspace_pow_sum, stableModel.embed_direct_sum_eq_reindex, stableModel.embed_block_base_pow_eq_main, stableModel.embed_block_base_pow_eq_main]

end BlockDirectSumCalculus

namespace ShiftedPrimeBlockConstruction
variable {T : ClosedSubspaceSystem} {ω : Module.Basis D ℤ O} {f : ℕ} {stableModel : RescaledStableCoordinateModel T ω f} {B : ComplementaryIntegralBlocks T ω f}

theorem direct_sum_mem_closed_block {ι κ : Type} [Fintype ι] [Fintype κ] : ∀ S ∈ closedBlockSublattice stableModel B ι, ∀ S' ∈ closedBlockSublattice stableModel B κ,
    S.degree_direct_sum_of_generated S' ∈ closedBlockSublattice stableModel B (ι ⊕ κ) := by
  intro S hS S' hS'
  refine ⟨?_, ?_⟩ <;> rw [stableModel.embed_direct_sum_eq_reindex]
  · exact T.map_mem_closed _ _ (T.directSum_mem_closed _ hS.1 _ hS'.1)
  · have h := hS.2.add hS'.2
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ bot_le) (fun φ ↦ ?_)
    rw [BlockDirectSumCalculus.main_block_direct_sum_eq_reindex stableModel B ι κ, ClosedSubspaceSystem.shift_map_closed _ _ (T.directSum_mem_closed _ B.main_block_mem_closed _ B.main_block_mem_closed),
      ClosedSubspaceSystem.shift_directSum_closed _ B.main_block_mem_closed B.main_block_mem_closed]
    exact (RelativeRankSubspaceSystem.rel_image_le_of_val_control _ _ _ _).trans (BlockDirectSumCalculus.rel_direct_sum_le_add T _ _ _ _)

theorem direct_sum_mem_finite_block {ι κ : Type} [Fintype ι] [Fintype κ] : ∀ A ∈ finiteBlockLattice stableModel B ι, ∀ A' ∈ finiteBlockLattice stableModel B κ,
    A.degree_direct_sum_of_generated A' ∈ finiteBlockLattice stableModel B (ι ⊕ κ) := by
  intro A hA A' hA'
  refine ⟨direct_sum_mem_closed_block A hA.1 A' hA'.1, ?_⟩
  rw [stableModel.embed_direct_sum_eq_reindex, BlockDirectSumCalculus.main_block_direct_sum_eq_reindex stableModel B ι κ]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA.2, hA'.2⟩)
    ((RelativeRankSubspaceSystem.rel_image_le_of_val_control _ _ _ _).trans (BlockDirectSumCalculus.rel_direct_sum_le_add T _ _ _ _))

end ShiftedPrimeBlockConstruction

/-- The valuation shift formula extends to closed stable subspaces asymptotically contained in the selected prime block. -/
theorem scalar_image_eq_shift_of_block_limit [IsDedekindDomain O] {T : ClosedSubspaceSystem} {ω : Module.Basis D ℤ O} {P : Nat.Primes}
    (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (rayClassCharacterData : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (idempotent_sub_one_mem_prime_pow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (otherPrimeIdeal : Ideal O), otherPrimeIdeal.IsPrime → ((P : ℕ) : O) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → ε N ∈ otherPrimeIdeal ^ N)
    {f : ℕ} (B : ComplementaryIntegralBlocks T ω f) (hu : IsIdempotentImageFamily T ω ε B.u) {κ} [Fintype κ] [DecidableEq κ]
    {X : T.Sub (κ × D)} (hX : X ∈ T.C (κ × D)) (hst : IsIntegralScalarStable T ω X) (hIn : B.HasFiniteSupportBound X) a (ha : a ≠ 0) :
    integralScalarImage T ω a X = T.approx_tensor_pow (val a : ℝ) X := by
  have hC : ∀ φ : ℝ, X ⊓ T.approx_tensor_pow (-φ) (B.u κ) ∈ T.C (κ × D) := fun φ ↦
    (T.C _).inf_mem hX (T.shift_mem_closed _ _ B.main_block_mem_closed)
  have hCardinalityPos :=
    fun φ ↦ scalar_image_eq_shift_on_prime_block T ω hT hε 𝔓 val rayClassCharacterData hP idempotent_sub_one_mem_prime_pow hε0 hu _ (hC φ) ((fun φ ↦
    integral_scalar_stable_inf (h := hst) (h' := integral_scalar_stable_shift B.main_block_mem_closed (B.stable_of_generated_subspace κ) _)) φ) φ inf_le_right a ha
  have hlim :=
    hIn.congr (fun φ ↦ (T.rel_eq_rel_inf_right _ _).symm)
  have hGroupWidthLowerBound : ∀ φ : ℝ, integralScalarImage T ω a (X ⊓ T.approx_tensor_pow (-φ) (B.u κ)) ≤ integralScalarImage T ω a X := fun φ ↦
    SubspaceSystem.Sub.subspace_map_mono _ inf_le_left
  have hGroupCountLeAddressCapacity : ∀ φ : ℝ, integralScalarImage T ω a (X ⊓ T.approx_tensor_pow (-φ) (B.u κ)) ≤ T.approx_tensor_pow (val a : ℝ) X := fun φ ↦ by
    rw [hCardinalityPos φ]
    exact (ClosedSubspaceSystem.shift_le_shift_iff_closed _ (hC φ) hX).2 inf_le_left
  have hFiberComparison :=
    fun φ ↦ by
      calc T.rel (integralScalarImage T ω a X) (T.approx_tensor_pow (val a : ℝ) X)
          ≤ T.rel (integralScalarImage T ω a X) (integralScalarImage T ω a (X ⊓ T.approx_tensor_pow (-φ) (B.u κ)))
            + T.rel (integralScalarImage T ω a (X ⊓ T.approx_tensor_pow (-φ) (B.u κ))) (T.approx_tensor_pow (val a : ℝ) X) :=
            RelativeRankSubspaceSystem.rel_triangle_bound _ _ _ _
        _ = T.rel (integralScalarImage T ω a X) (integralScalarImage T ω a (X ⊓ T.approx_tensor_pow (-φ) (B.u κ))) := by
            rw [T.rel_eq_zero_of_le (hGroupCountLeAddressCapacity φ), add_zero]
        _ ≤ T.rel X (X ⊓ T.approx_tensor_pow (-φ) (B.u κ)) := RelativeRankSubspaceSystem.rel_image_le_of_val_control _ _ _ _
  have hRelativeRankComparison :=
    fun φ ↦ by
      calc T.rel (T.approx_tensor_pow (val a : ℝ) X) (integralScalarImage T ω a X)
          ≤ T.rel (T.approx_tensor_pow (val a : ℝ) X) (integralScalarImage T ω a (X ⊓ T.approx_tensor_pow (-φ) (B.u κ)))
            + T.rel (integralScalarImage T ω a (X ⊓ T.approx_tensor_pow (-φ) (B.u κ))) (integralScalarImage T ω a X) :=
            RelativeRankSubspaceSystem.rel_triangle_bound _ _ _ _
        _ = T.rel (T.approx_tensor_pow (val a : ℝ) X) (T.approx_tensor_pow (val a : ℝ) (X ⊓ T.approx_tensor_pow (-φ) (B.u κ))) := by
            rw [T.rel_eq_zero_of_le (hGroupWidthLowerBound φ), add_zero, hCardinalityPos φ]
        _ = T.rel X (X ⊓ T.approx_tensor_pow (-φ) (B.u κ)) := ClosedSubspaceSystem.rel_shift_closed_eq _ hX (hC φ)
  exact le_antisymm (T.strict (le_antisymm (ge_of_tendsto' hlim hFiberComparison) bot_le)) (T.strict (le_antisymm (ge_of_tendsto' hlim hRelativeRankComparison) bot_le))

end ShuktaAnalysis.Field
end
noncomputable section
namespace ShuktaAnalysis.Field.ScalarMatrixNorm

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem det_restrict_scalar_eq_norm_pow (ω : Module.Basis D ℤ O) {κ} [Fintype κ] [DecidableEq κ] (a : O) :
    (restrictScalarsMatrix ω (a • (1 : Matrix κ κ O))).det = Algebra.norm ℤ a ^ Fintype.card κ := by
  have h : restrictScalarsMatrix ω (a • (1 : Matrix κ κ O)) =
      Matrix.kroneckerMap (· * ·) (1 : Matrix κ κ ℤ) (Algebra.leftMulMatrix ω a) := by
    ext ⟨k, d⟩ ⟨i, c⟩
    rw [Matrix.kroneckerMap_apply, Algebra.leftMulMatrix_eq_repr_mul]
    by_cases hki : k = i
    · subst hki
      simp [restrictScalarsMatrix]
    simp_all [restrictScalarsMatrix]
  rw [h, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul, Algebra.norm_eq_matrix_det ω]

end ShuktaAnalysis.Field.ScalarMatrixNorm
namespace ShuktaAnalysis.Field.ScalarMatrixNorm

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

/-- An element of valuation one at the chosen prime and zero at the other primes has norm valuation equal to the residue degree. -/
theorem padic_val_norm_eq_residue_degree [IsDedekindDomain O] (ω : Module.Basis D ℤ O) (P : Nat.Primes)
    (𝔓 : Ideal O) [𝔓.IsPrime] f (hcard : Nat.card (O ⧸ 𝔓) = (P : ℕ) ^ f) a (hFirstConstraint : a ∈ 𝔓)
    (hSecondConstraint : a ∉ 𝔓 ^ 2) (ha : ∀ otherPrimeIdeal : Ideal O, otherPrimeIdeal.IsPrime → ((P : ℕ) : O) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → a ∉ otherPrimeIdeal) :
    padicValInt P (Algebra.norm ℤ a) = f := by
  classical
  haveI : Module.Free ℤ O := Module.Free.of_basis ω
  haveI := Module.Finite.of_basis ω
  haveI : Infinite O := Module.Free.infinite ℤ O
  have hPrimeIdealNormEq : Ideal.absNorm 𝔓 = (P : ℕ) ^ f := by
    simpa
  have hle := (Ideal.span_singleton_le_iff_mem _).2 hFirstConstraint
  obtain ⟨J, shift_scale_tendsto_atTop⟩ := Ideal.dvd_iff_le.2 hle
  have haJ : a ∈ 𝔓 * J := by
    rw [← shift_scale_tendsto_atTop]
    exact Ideal.mem_span_singleton_self a
  have hIdealNeBot : J ≠ ⊥ := by
    rintro rfl
    simp_all
  have hcop : J ⊔ Ideal.span {((P : ℕ) : O)} = ⊤ := by
    by_contra hSideCondition
    obtain ⟨Q, hQ, hIdealLeMaximalOrBound⟩ := Ideal.exists_le_maximal _ hSideCondition
    have hIdealProductCondition := le_trans le_sup_left hIdealLeMaximalOrBound
    have hPQ :=
      hIdealLeMaximalOrBound (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    by_cases hContainingPrimeEqSelected : Q = 𝔓
    · apply hSecondConstraint
      rw [pow_two]
      exact (Ideal.mul_mono_right (hContainingPrimeEqSelected ▸ hIdealProductCondition)) haJ
    · exact ha Q hQ.isPrime hPQ hContainingPrimeEqSelected (hIdealProductCondition (by
        rw [mul_comm] at haJ
        exact Ideal.mul_le_left haJ))
  have hN : (Algebra.norm ℤ a).natAbs = (P : ℕ) ^ f * Ideal.absNorm J := by
    rw [← Ideal.absNorm_span_singleton, shift_scale_tendsto_atTop, map_mul, hPrimeIdealNormEq]
  have hRepresentativeNormNonzero := fun h ↦ hIdealNeBot (Ideal.absNorm_eq_zero_iff.1 h)
  unfold padicValInt
  rw [hN, padicValNat.mul (pow_ne_zero _ P.2.ne_zero) hRepresentativeNormNonzero, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by
    intro hdvd
    have hfin :=
      (Ideal.absNorm_ne_zero_iff J).1 (fun h ↦ hIdealNeBot (Ideal.absNorm_eq_zero_iff.1 h))
    letI : Fintype (O ⧸ J) := Fintype.ofFinite _
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card] at hdvd
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card (P : ℕ) hdvd
    have hpx : (P : ℕ) • x = 0 := by
      rw [← hx]
      exact addOrderOf_nsmul_eq_zero x
    obtain ⟨x0, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_nsmul, Ideal.Quotient.eq_zero_iff_mem, nsmul_eq_mul] at hpx
    have h1 : (1 : O) ∈ J ⊔ Ideal.span {((P : ℕ) : O)} := by
      rw [hcop]
      exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 h1
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    have hx0 : x0 ∈ J := by
      have e : x0 = y * x0 + c * (((P : ℕ) : O) * x0) := by
        grind
      rw [e]
      exact J.add_mem (J.mul_mem_right _ hy) (J.mul_mem_left _ hpx)
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hx0, addOrderOf_zero] at hx
    exact P.2.one_lt.ne hx), add_zero]

end ShuktaAnalysis.Field.ScalarMatrixNorm
open scoped BigOperators ENNReal
open Filter Topology
namespace ShuktaAnalysis.Field
open Shukta

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

/-- The endomorphism rank of the idempotent image equals the residue degree times the arity when the ambient system has the determinant defect formula. -/
theorem idempotent_block_rank_eq_residue_mul [IsDedekindDomain O] {T : ClosedSubspaceSystem} {ω : Module.Basis D ℤ O} {P : Nat.Primes}
    (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (rayClassCharacterData : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (idempotent_sub_one_mem_prime_pow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (otherPrimeIdeal : Ideal O), otherPrimeIdeal.IsPrime → ((P : ℕ) : O) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → ε N ∈ otherPrimeIdeal ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card (O ⧸ 𝔓) = (P : ℕ) ^ f)
    (hMatrixDetNeZero : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : Matrix ι ι ℤ), p.det ≠ 0 →
      T.rel (T.o.pow ι) ((T.o.pow ι).map p) = (padicValInt P p.det : ℕ))
    (κ : Type) [Fintype κ] : T.endomorphismRank (u κ) = f * Fintype.card κ := by
  classical
  haveI := Module.Free.of_basis ω
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hε' : IsPadicIdempotentSequence P (fun N ↦ 1 - ε N) := by
    intro N
    obtain ⟨h1, h2⟩ := hε N
    refine ⟨?_, ?_⟩
    · have e : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
      grind
    · have e : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
      rw [e]
      exact (Ideal.neg_mem_iff _).2 h2
  obtain ⟨u', hu'⟩ := exists_local_idempotent_images T ω hT hε'
  have hP0 : ((P : ℕ) : O) ≠ 0 := by
    have e : ((P : ℕ) : O) = ((P : ℕ) : ℤ) • (1 : O) := by simp
    rw [e]
    exact smul_ne_zero (by exact_mod_cast P.2.ne_zero) one_ne_zero
  have hP1 : ((P : ℕ) : O) ∈ 𝔓 := by
    have h := (rayClassCharacterData _ hP0 1).2 (by rw [hP])
    rwa [pow_one] at h
  have hP2 : ((P : ℕ) : O) ∉ 𝔓 ^ 2 := by simp_all
  set a : O := ε 2 * ((P : ℕ) : O) + (1 - ε 2) with hBaseTermDef
  have hε2 := Ideal.pow_le_self two_ne_zero (idempotent_sub_one_mem_prime_pow 2)
  have hFirstConstraint : a ∈ 𝔓 := by
    have e : a = ε 2 * ((P : ℕ) : O) - (ε 2 - 1) := by rw [hBaseTermDef]
                                                       ring
    rw [e]
    exact 𝔓.sub_mem (𝔓.mul_mem_left _ hP1) hε2
  have hSecondConstraint := fun h ↦ by
    have e : ((P : ℕ) : O) = a - (ε 2 - 1) * (((P : ℕ) : O) - 1) := by rw [hBaseTermDef]
                                                                       ring
    exact hP2 (e ▸ (𝔓 ^ 2).sub_mem h ((𝔓 ^ 2).mul_mem_right _ (idempotent_sub_one_mem_prime_pow 2)))
  have ha' : ∀ otherPrimeIdeal : Ideal O, otherPrimeIdeal.IsPrime → ((P : ℕ) : O) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → a ∉ otherPrimeIdeal := by
    intro otherPrimeIdeal hOtherIdealIsPrime hP' hSideCondition h
    have h2 := Ideal.pow_le_self two_ne_zero (hε0 2 otherPrimeIdeal hOtherIdealIsPrime hP' hSideCondition)
    have e : (1 : O) = a - ε 2 * (((P : ℕ) : O) - 1) := by rw [hBaseTermDef]
                                                           ring
    exact hOtherIdealIsPrime.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ otherPrimeIdeal.sub_mem h (otherPrimeIdeal.mul_mem_right _ h2)))
  have ha0 : a ≠ 0 := fun h ↦ hSecondConstraint (h ▸ (𝔓 ^ 2).zero_mem)
  have hva : val a = 1 := by
    have h1 := (rayClassCharacterData a ha0 1).1 (by rwa [pow_one])
    grind
  have hmem := (hu κ).1
  have hImageOrSpaceMem := (hu' κ).1
  have hpu := local_idem_image_saturated_stable T ω hT hε hu (κ := κ)
  have hA : integralScalarImage T ω a (u κ) = T.approx_tensor_pow 1 (u κ) := by
    have h := scalar_image_eq_shift_on_prime_block T ω hT hε 𝔓 val rayClassCharacterData hP idempotent_sub_one_mem_prime_pow hε0 hu (u κ) hmem hpu.2 0
      (le_of_eq (by rw [neg_zero, ClosedSubspaceSystem.shift_zero_closed hmem])) a ha0
    rw [h, hva, Nat.cast_one]
  have hB :=
    scalar_image_eq_self_on_other_block T ω hT hε 𝔓 idempotent_sub_one_mem_prime_pow hε0 hu' (u' κ) hImageOrSpaceMem (local_idem_image_saturated_stable T ω hT hε' hu' (κ := κ)).2 0
      (le_of_eq (by rw [neg_zero, ClosedSubspaceSystem.shift_zero_closed hImageOrSpaceMem])) a ha'
  obtain ⟨hsup, hinf⟩ := idempotent_image_complementary T ω hT hε hu hu' (κ := κ)
  have hImageComparison := T.shift_le_self_of_nonneg 1 zero_le_one _ hmem
  have hao : (T.o.pow (κ × D)).map (restrictScalarsMatrix ω (a • (1 : Matrix κ κ O))) = T.approx_tensor_pow 1 (u κ) ⊔ u' κ := by
    rw [← hsup, SubspaceSystem.Sub.subspace_map_sup]
    exact congrArg₂ (· ⊔ ·) hA hB
  have hDecompositionEq : u κ ⊓ (T.approx_tensor_pow 1 (u κ) ⊔ u' κ) = T.approx_tensor_pow 1 (u κ) := by
    rw [inf_comm, sup_inf_assoc_of_le _ hImageComparison, inf_comm, hinf, sup_bot_eq]
  have hRelativeRankBoundOrEq :=
    RelativeRankTheory.rel_eq_of_inf_eq _ ((hpu.1.2.2 1 zero_le_one).trans hDecompositionEq.symm)
  have hBaseRelEqMainBlockRel : T.rel (T.o.pow (κ × D)) (T.approx_tensor_pow 1 (u κ) ⊔ u' κ) = T.rel (u κ) (T.approx_tensor_pow 1 (u κ) ⊔ u' κ) := by
    have e : T.o.pow (κ × D) = u κ ⊔ (T.approx_tensor_pow 1 (u κ) ⊔ u' κ) := by
      rw [← sup_assoc, sup_eq_left.2 hImageComparison, hsup]
    rw [e, RelativeRankTheory.rel_sup_right_eq]
  have statusFlagWeight := ScalarMatrixNorm.padic_val_norm_eq_residue_degree ω P 𝔓 f hcard a hFirstConstraint hSecondConstraint ha'
  have hN : Algebra.norm ℤ a ≠ 0 := fun h ↦ by rw [h, padicValInt.zero] at statusFlagWeight
                                               omega
  have hd := ScalarMatrixNorm.det_restrict_scalar_eq_norm_pow ω (κ := κ) a
  have hValidTagPairing : padicValInt P (restrictScalarsMatrix ω (a • (1 : Matrix κ κ O))).det = Fintype.card κ * f := by
    rw [hd, padicValInt, Int.natAbs_pow, padicValNat.pow]
    rw [padicValInt] at statusFlagWeight
    rw [statusFlagWeight]
  have key := hMatrixDetNeZero (restrictScalarsMatrix ω (a • (1 : Matrix κ κ O))) (by rw [hd]
                                                                                      exact pow_ne_zero _ hN)
  rw [hao, hBaseRelEqMainBlockRel, hValidTagPairing] at key
  unfold ClosedSubspaceSystem.endomorphismRank
  rw [hRelativeRankBoundOrEq, key, ENNReal.toReal_natCast]
  grind

namespace ShiftedPrimeBlockConstruction
variable {T : ClosedSubspaceSystem} {ω : Module.Basis D ℤ O} {f : ℕ}

/-- Constructs the closed shifted local subspace system from a positive rescaling and a pair of complementary integral blocks. -/
def closedPrimeBlockSystem (hf : 0 < f) (stableModel : RescaledStableCoordinateModel T ω f) (B : ComplementaryIntegralBlocks T ω f) : ClosedSubspaceSystem where
  toCompleteRelativeRankSystem := stableModel.Q
  o := stableModel.blockBaseSubspace B
  L := finiteBlockLattice stableModel B
  base_pow_mem_lattice := block_base_pow_mem_finite_lattice
  fin := finite_block_rel_base_both_directions hf
  inf_comap_mem_lattice := inf_comap_mem_finite_block
  map_sup_mem_lattice := map_sup_mem_finite_block
  map_mem' t s h := by classical exact block_map_comap_mem_of_right_inv t s h
  directSum_mem_lattice := direct_sum_mem_finite_block
  closed A A' hA h := finite_block_lattice_is_closed hf A A' hA h
  shift := transportedShift stableModel B
  shift_add s t κ _ A := block_shift_order_iso_add s t κ A
  rel_shift_invariant s κ _ A A' := block_shift_order_iso_preserves_rel hf s κ A A'
  base_pow_le_shift_and_rel s κ _ hs := block_base_le_shift_and_rel_eq hf s κ hs
  shift_map_sup_eq s {ι κ} _ _ t A A' := by
    change transportedBlockShift stableModel (-s) (A.1.map t ⊔ A'.1) = (transportedBlockShift stableModel (-s) A.1).map t ⊔ transportedBlockShift stableModel (-s) A'.1
    rw [block_shift_sup _ (matrix_image_mem_closed_block t _ A.2.1) A'.2.1, block_shift_matrix_image _ t A.2.1]
  shift_inf_comap_eq s {ι κ} _ _ t A A' := by
    change transportedBlockShift stableModel (-s) (A.1 ⊓ A'.1.pullbackTensorValuation t) = transportedBlockShift stableModel (-s) A.1 ⊓ (transportedBlockShift stableModel (-s) A'.1).pullbackTensorValuation t
    exact block_shift_inf_comap _ t A.2.1 A'.2.1
  shift_map_and_comap_of_right_inv r {ι κ} _ _ _ t s h A := by
    classical
    exact ⟨block_shift_matrix_image _ t A.2.1, block_shift_comap_of_right_inv _ h A.2.1⟩
  shift_directSum_eq r {ι κ} _ _ A A' := by
    change transportedBlockShift stableModel (-r) (A.1.degree_direct_sum_of_generated A'.1) = (transportedBlockShift stableModel (-r) A.1).degree_direct_sum_of_generated (transportedBlockShift stableModel (-r) A'.1)
    exact block_shift_direct_sum _ A.2.1 A'.2.1
  C := closedBlockSublattice stableModel B
  lattice_le_closed := finite_block_lattice_le_closed
  bot_mem' _ _ := bot_mem_closed_block_sublattice
  map_mem_closed := matrix_image_mem_closed_block
  inf_comap_mem_closed := inf_comap_mem_closed_block
  directSum_mem_closed := direct_sum_mem_closed_block
  approx_tensor_pow r := fun A ↦ transportedBlockShift stableModel r A
  shift_mem_closed r := fun S hS ↦ block_shift_mem_closed_sublattice hS r
  shift_eq_lattice_shift_neg t := fun A ↦ by
    change transportedBlockShift stableModel t A.1 = transportedBlockShift stableModel (-(-t)) A.1
    rw [neg_neg]
  shift_le_self_of_nonneg t ht := fun S hS ↦ block_shift_le_self_of_nonneg t ht S hS
  shift_sup_base_eq t φ := fun S hS ↦ block_shift_sup_shifted_base t φ S hS
  truncateAtLevel_mem_lattice φ := fun S hS ↦ sup_shift_base_mem_finite_block φ S hS
  rel_eq_iSup_truncate := block_rel_eq_iSup_truncated_rel hf
  limit S hS h := exists_block_limit_of_truncations hf S hS h
  tails := tendsto_block_rel_shift_errors hf

variable {stableModel : RescaledStableCoordinateModel T ω f} {B : ComplementaryIntegralBlocks T ω f} {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem embed_iso_coefficient_matrix_image t S :
    stableModel.J κ' (stableModel.iso κ' (((stableModel.iso κ).symm S).map t)) = restrictedMatrixImage T ω t (stableModel.J κ S) := by
  have h := stableModel.embed_coefficient_matrix_image t ((stableModel.iso κ).symm S)
  simp_all

theorem embed_iso_coefficient_comap t S :
    stableModel.J κ (stableModel.iso κ (((stableModel.iso κ').symm S).pullbackTensorValuation t)) = restrictedMatrixComap T ω t (stableModel.J κ' S) := by
  have h := stableModel.embed_coefficient_comap t ((stableModel.iso κ').symm S)
  simp_all

theorem iso_matrix_image_mem_closed_block (t : Matrix κ' κ O) : ∀ S ∈ closedBlockSublattice stableModel B κ, stableModel.iso κ' (((stableModel.iso κ).symm S).map t) ∈ closedBlockSublattice stableModel B κ' := by
  intro S hS
  refine ⟨?_, ?_⟩ <;> rw [embed_iso_coefficient_matrix_image]
  exacts [T.map_mem_closed _ _ hS.1, ComplementaryIntegralBlocks.HasFiniteSupportBound.ofComparison B hS.2 t]

theorem iso_inf_comap_mem_closed_block (t : Matrix κ' κ O) : ∀ S ∈ closedBlockSublattice stableModel B κ, ∀ S' ∈ closedBlockSublattice stableModel B κ',
    S ⊓ stableModel.iso κ (((stableModel.iso κ').symm S').pullbackTensorValuation t) ∈ closedBlockSublattice stableModel B κ := by
  intro S hS S' hS'
  refine ⟨?_, ?_⟩ <;> rw [stableModel.stable_coordinate_embed_inf, embed_iso_coefficient_comap]
  exacts [T.inf_comap_mem_closed _ _ hS.1 _ hS'.1, ComplementaryIntegralBlocks.HasFiniteSupportBound.mono B hS.2 inf_le_left]

theorem block_shift_iso_matrix_image r t {S} (hS : S ∈ closedBlockSublattice stableModel B κ) :
    transportedBlockShift stableModel r (stableModel.iso κ' (((stableModel.iso κ).symm S).map t)) = stableModel.iso κ' (((stableModel.iso κ).symm (transportedBlockShift stableModel r S)).map t) := by
  apply (stableModel.J κ').injective
  rw [embed_block_shift_eq_shift (iso_matrix_image_mem_closed_block t S hS), embed_iso_coefficient_matrix_image, embed_iso_coefficient_matrix_image, embed_block_shift_eq_shift hS]
  exact ClosedSubspaceSystem.shift_map_closed _ _ hS.1

theorem block_shift_iso_inf_comap r t {S} (hS : S ∈ closedBlockSublattice stableModel B κ)
    {S'} (hS' : S' ∈ closedBlockSublattice stableModel B κ') :
    transportedBlockShift stableModel r (S ⊓ stableModel.iso κ (((stableModel.iso κ').symm S').pullbackTensorValuation t)) =
      transportedBlockShift stableModel r S ⊓ stableModel.iso κ (((stableModel.iso κ').symm (transportedBlockShift stableModel r S')).pullbackTensorValuation t) := by
  apply (stableModel.J κ).injective
  rw [embed_block_shift_eq_shift (iso_inf_comap_mem_closed_block t S hS S' hS'), stableModel.stable_coordinate_embed_inf, stableModel.stable_coordinate_embed_inf, embed_iso_coefficient_comap, embed_iso_coefficient_comap, embed_block_shift_eq_shift hS, embed_block_shift_eq_shift hS']
  exact ClosedSubspaceSystem.shift_inf_comap_closed _ _ hS.1 hS'.1

theorem iso_matrix_image_block_base_le (t : Matrix κ' κ O) :
    stableModel.iso κ' (((stableModel.iso κ).symm ((stableModel.blockBaseSubspace B).pow κ)).map t) ≤ (stableModel.blockBaseSubspace B).pow κ' := by
  rw [← (stableModel.J κ').le_iff_le, embed_iso_coefficient_matrix_image, embed_base_power_eq_block, embed_base_power_eq_block]
  exact B.op t

end ShiftedPrimeBlockConstruction

/-- The chosen prime idempotent image extends to complementary integral block data with rank scaled by the residue degree. -/
theorem exists_complementary_integral_blocks [IsDedekindDomain O] {T : ClosedSubspaceSystem} {ω : Module.Basis D ℤ O} {P : Nat.Primes}
    (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (rayClassCharacterData : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (idempotent_sub_one_mem_prime_pow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (otherPrimeIdeal : Ideal O), otherPrimeIdeal.IsPrime → ((P : ℕ) : O) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → ε N ∈ otherPrimeIdeal ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card (O ⧸ 𝔓) = (P : ℕ) ^ f)
    (hMatrixDetNeZero : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : Matrix ι ι ℤ), p.det ≠ 0 →
      T.rel (T.o.pow ι) ((T.o.pow ι).map p) = (padicValInt P p.det : ℕ)) :
    ∃ B : ComplementaryIntegralBlocks T ω f, B.u = u := by
  classical
  have hε' : IsPadicIdempotentSequence P (fun N ↦ 1 - ε N) := by
    intro N
    obtain ⟨h1, h2⟩ := hε N
    refine ⟨?_, ?_⟩
    · have e : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
      simp_all
    · have e : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
      rw [e]
      bound
  obtain ⟨u', hu'⟩ := exists_local_idempotent_images T ω hT hε'
  exact ⟨{ u := u, u' := u'
           pure := fun κ _ ↦ (local_idem_image_saturated_stable T ω hT hε hu).1
           pure' := fun κ _ ↦ (local_idem_image_saturated_stable T ω hT hε' hu').1
           stable_of_generated_subspace := fun κ _ _ ↦ (local_idem_image_saturated_stable T ω hT hε hu).2
           complement_scalar_stable := fun κ _ _ ↦ (local_idem_image_saturated_stable T ω hT hε' hu').2
           op := fun t ↦ restricted_matrix_image_le_idem_block T ω hT hε hu t
           sup := fun κ _ ↦ (idempotent_image_complementary T ω hT hε hu hu').1
           inf := fun κ _ ↦ (idempotent_image_complementary T ω hT hε hu hu').2
           rk := fun κ _ ↦ idempotent_block_rank_eq_residue_mul hT hε 𝔓 val rayClassCharacterData hP idempotent_sub_one_mem_prime_pow hε0 hu f hf hcard hMatrixDetNeZero κ }, rfl⟩

attribute [reducible] ShiftedPrimeBlockConstruction.closedPrimeBlockSystem

/-- Records a closed prime-block model as a positive scale, a rescaled coordinate model and complementary integral blocks. -/
structure ClosedBlockCoordinateModel (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O) (f : ℕ) where
  hf : 0 < f
  M : RescaledStableCoordinateModel T ω f
  B : ComplementaryIntegralBlocks T ω f

namespace ClosedBlockCoordinateModel
variable {T : ClosedSubspaceSystem} {ω : Module.Basis D ℤ O} {f : ℕ} (closedBlockModel : ClosedBlockCoordinateModel T ω f)

abbrev T' := ShiftedPrimeBlockConstruction.closedPrimeBlockSystem closedBlockModel.hf closedBlockModel.M closedBlockModel.B

abbrev J := closedBlockModel.M.J

theorem embed_rel_eq_scale_mul {κ} [Fintype κ] (A B : closedBlockModel.T'.Sub κ) : T.rel (closedBlockModel.J κ A) (closedBlockModel.J κ B) = f * closedBlockModel.T'.rel A B :=
  closedBlockModel.M.embed_rel_eq_scale_mul A B

theorem embed_base_pow_eq_block κ [Fintype κ] : closedBlockModel.J κ (closedBlockModel.T'.o.pow κ) = closedBlockModel.B.u κ :=
  ShiftedPrimeBlockConstruction.embed_base_power_eq_block κ

theorem embed_closed_block_shift (r : ℝ) {κ} [Fintype κ] : ∀ S ∈ closedBlockModel.T'.C κ, closedBlockModel.J κ (closedBlockModel.T'.approx_tensor_pow r S) = T.approx_tensor_pow r (closedBlockModel.J κ S) :=
  fun _ hS ↦ ShiftedPrimeBlockConstruction.embed_block_shift_eq_shift hS r

variable {P : Nat.Primes} {ε : ℕ → O} {Γ : Type} [Group Γ]

/-- The ambient action on an embedded closed subspace has a closed preimage under the block embedding. -/
theorem acted_image_has_closed_preimage (hT : T.IsPadicScalingAt P) (hε : IsPadicIdempotentSequence P ε) (hu : IsIdempotentImageFamily T ω ε closedBlockModel.B.u) (a : T.SubspaceSystemAction Γ) g
    {κ} [Fintype κ] {S : closedBlockModel.T'.Sub κ} (hS : S ∈ closedBlockModel.T'.C κ) :
    closedBlockModel.J κ (closedBlockModel.M.chooseStablePreimage (a.app g (closedBlockModel.J κ S))) = a.app g (closedBlockModel.J κ S) ∧ closedBlockModel.M.chooseStablePreimage (a.app g (closedBlockModel.J κ S)) ∈ closedBlockModel.T'.C κ := by
  classical
  obtain ⟨hC, hlim⟩ := hS
  have hst : IsIntegralScalarStable T ω (a.app g (closedBlockModel.J κ S)) := fun c ↦ by
    have h1 := closedBlockModel.M.stable_coordinate_image_is_stable S c
    simp only [integralScalarImage, restrictedMatrixImage] at h1 ⊢
    have hm : (closedBlockModel.J κ S).map (restrictScalarsMatrix ω (c • (1 : Matrix κ κ O))) ∈ T.C (κ × D) := T.map_mem_closed _ _ hC
    rw [← a.map g _ _ hC]
    exact (a.app_le_app_iff_of_order_reflecting g hm hC).2 h1
  have shift_scale_tendsto_atTop := closedBlockModel.M.embed_chosen_stable_preimage hst
  refine ⟨shift_scale_tendsto_atTop, ?_, ?_⟩ <;> rw [shift_scale_tendsto_atTop]
  · exact a.mem g _ hC
  · refine hlim.congr fun φ ↦ ?_
    have hMainBlockClosedAtArity := (hu κ).1
    rw [← a.rel g _ hC _ (T.shift_mem_closed (-φ) _ hMainBlockClosedAtArity), a.approx_tensor_pow g (-φ) _ hMainBlockClosedAtArity, local_action_fixes_idempotent_image T ω hT hε hu a g]

open Classical in
/-- Transports the ambient action to closed modeled subspaces and fixes subspaces outside the closed sublattice. -/
def transportClosedBlockAction (a : T.SubspaceSystemAction Γ) (g : Γ) {κ} [Fintype κ] (S : closedBlockModel.T'.Sub κ) :=
  if S ∈ closedBlockModel.T'.C κ then closedBlockModel.M.chooseStablePreimage (a.app g (closedBlockModel.J κ S)) else S

theorem block_action_eq_inverse_of_closed (a : T.SubspaceSystemAction Γ) g {κ} [Fintype κ] {S : closedBlockModel.T'.Sub κ} (hS : S ∈ closedBlockModel.T'.C κ) :
    closedBlockModel.transportClosedBlockAction a g S = closedBlockModel.M.chooseStablePreimage (a.app g (closedBlockModel.J κ S)) := by
  unfold transportClosedBlockAction
  split_ifs
  rfl

variable (hT : T.IsPadicScalingAt P) (hε : IsPadicIdempotentSequence P ε) (hu : IsIdempotentImageFamily T ω ε closedBlockModel.B.u) (a : T.SubspaceSystemAction Γ)
include hT hε hu

theorem embed_transported_block_action (g : Γ) {κ : Type} [Fintype κ] {S : closedBlockModel.T'.Sub κ} (hS : S ∈ closedBlockModel.T'.C κ) :
    closedBlockModel.J κ (closedBlockModel.transportClosedBlockAction a g S) = a.app g (closedBlockModel.J κ S) := by
  rw [closedBlockModel.block_action_eq_inverse_of_closed a g hS]
  exact (closedBlockModel.acted_image_has_closed_preimage hT hε hu a g hS).1

theorem block_action_mem_closed (g : Γ) {κ : Type} [Fintype κ] {S : closedBlockModel.T'.Sub κ} (hS : S ∈ closedBlockModel.T'.C κ) :
    closedBlockModel.transportClosedBlockAction a g S ∈ closedBlockModel.T'.C κ := by
  rw [closedBlockModel.block_action_eq_inverse_of_closed a g hS]
  exact (closedBlockModel.acted_image_has_closed_preimage hT hε hu a g hS).2

theorem block_action_preserves_sup g {κ : Type} [Fintype κ] {S S' : closedBlockModel.T'.Sub κ} (hS : S ∈ closedBlockModel.T'.C κ)
    (hS' : S' ∈ closedBlockModel.T'.C κ) : closedBlockModel.transportClosedBlockAction a g (S ⊔ S') = closedBlockModel.transportClosedBlockAction a g S ⊔ closedBlockModel.transportClosedBlockAction a g S' := by
  apply (closedBlockModel.J κ).injective
  rw [closedBlockModel.embed_transported_block_action hT hε hu a g (Sublattice.sup_mem hS hS'), closedBlockModel.M.stable_coordinate_embed_sup, closedBlockModel.M.stable_coordinate_embed_sup,
    closedBlockModel.embed_transported_block_action hT hε hu a g hS, closedBlockModel.embed_transported_block_action hT hε hu a g hS']
  exact a.sup g _ hS.1 _ hS'.1

theorem block_action_matrix_image g {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : closedBlockModel.T'.Sub ι}
    (hS : S ∈ closedBlockModel.T'.C ι) : closedBlockModel.transportClosedBlockAction a g (S.map t) = (closedBlockModel.transportClosedBlockAction a g S).map t := by
  apply (closedBlockModel.J κ).injective
  rw [closedBlockModel.embed_transported_block_action hT hε hu a g (closedBlockModel.T'.map_mem_closed t S hS), closedBlockModel.M.embed_int_matrix_image, closedBlockModel.M.embed_int_matrix_image, closedBlockModel.embed_transported_block_action hT hε hu a g hS]
  simp only [restrictedMatrixImage]
  exact a.map g _ _ hS.1

theorem block_action_inf_comap (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : closedBlockModel.T'.Sub ι}
    (hS : S ∈ closedBlockModel.T'.C ι) {B : closedBlockModel.T'.Sub κ} (hB : B ∈ closedBlockModel.T'.C κ) :
    closedBlockModel.transportClosedBlockAction a g (S ⊓ B.pullbackTensorValuation t) = closedBlockModel.transportClosedBlockAction a g S ⊓ (closedBlockModel.transportClosedBlockAction a g B).pullbackTensorValuation t := by
  apply (closedBlockModel.J ι).injective
  rw [closedBlockModel.embed_transported_block_action hT hε hu a g (closedBlockModel.T'.inf_comap_mem_closed t S hS B hB), closedBlockModel.M.stable_coordinate_embed_inf, closedBlockModel.M.stable_coordinate_embed_inf, closedBlockModel.M.embed_int_matrix_comap, closedBlockModel.M.embed_int_matrix_comap,
    closedBlockModel.embed_transported_block_action hT hε hu a g hS, closedBlockModel.embed_transported_block_action hT hε hu a g hB]
  simp only [restrictedMatrixComap]
  exact a.inf_comap_mem_closed g _ _ hS.1 _ hB.1

theorem block_action_commutes_shift g (r : ℝ) {κ} [Fintype κ] {S : closedBlockModel.T'.Sub κ} (hS : S ∈ closedBlockModel.T'.C κ) :
    closedBlockModel.transportClosedBlockAction a g (closedBlockModel.T'.approx_tensor_pow r S) = closedBlockModel.T'.approx_tensor_pow r (closedBlockModel.transportClosedBlockAction a g S) := by
  apply (closedBlockModel.J κ).injective
  rw [closedBlockModel.embed_transported_block_action hT hε hu a g (closedBlockModel.T'.shift_mem_closed r S hS), closedBlockModel.embed_closed_block_shift r S hS,
    closedBlockModel.embed_closed_block_shift r _ (closedBlockModel.block_action_mem_closed hT hε hu a g hS), closedBlockModel.embed_transported_block_action hT hε hu a g hS]
  exact a.approx_tensor_pow g r _ hS.1

theorem block_action_preserves_rel g {κ} [Fintype κ] {S S' : closedBlockModel.T'.Sub κ} (hS : S ∈ closedBlockModel.T'.C κ)
    (hS' : S' ∈ closedBlockModel.T'.C κ) : closedBlockModel.T'.rel (closedBlockModel.transportClosedBlockAction a g S) (closedBlockModel.transportClosedBlockAction a g S') = closedBlockModel.T'.rel S S' := by
  refine (ENNReal.mul_right_inj (by exact_mod_cast closedBlockModel.hf.ne') (ENNReal.natCast_ne_top f)).1 ?_
  rw [← closedBlockModel.embed_rel_eq_scale_mul, ← closedBlockModel.embed_rel_eq_scale_mul, closedBlockModel.embed_transported_block_action hT hε hu a g hS, closedBlockModel.embed_transported_block_action hT hε hu a g hS']
  exact a.rel g _ hS.1 _ hS'.1

def generated_subspace_action : closedBlockModel.T'.SubspaceSystemAction Γ where
  app g := closedBlockModel.transportClosedBlockAction a g
  mem := by
    intro g ι _ S hS
    exact closedBlockModel.block_action_mem_closed hT hε hu a g hS
  one := by
    intro ι _ S hS
    apply (closedBlockModel.J ι).injective
    rw [closedBlockModel.embed_transported_block_action hT hε hu a 1 hS]
    exact a.one _ hS.1
  mul := by
    intro g h ι _ S hS
    apply (closedBlockModel.J ι).injective
    rw [closedBlockModel.embed_transported_block_action hT hε hu a (g * h) hS, closedBlockModel.embed_transported_block_action hT hε hu a g (closedBlockModel.block_action_mem_closed hT hε hu a h hS),
      closedBlockModel.embed_transported_block_action hT hε hu a h hS]
    exact a.mul g h _ hS.1
  rel := by
    intro g ι _ S hS S' hS'
    exact closedBlockModel.block_action_preserves_rel hT hε hu a g hS hS'
  o := by
    intro g ι _
    apply (closedBlockModel.J ι).injective
    rw [closedBlockModel.embed_transported_block_action hT hε hu a g (ClosedSubspaceSystem.base_pow_mem_closed (ι := ι)), closedBlockModel.embed_base_pow_eq_block]
    classical
    exact local_action_fixes_idempotent_image T ω hT hε hu a g
  sup := by
    intro g ι _ S hS S' hS'
    exact closedBlockModel.block_action_preserves_sup hT hε hu a g hS hS'
  map := by
    intro g ι κ _ _ t S hS
    exact closedBlockModel.block_action_matrix_image hT hε hu a g t hS
  inf_comap_mem_closed := by
    intro g ι κ _ _ t S hS B hB
    exact closedBlockModel.block_action_inf_comap hT hε hu a g t hS hB
  degree_direct_sum_of_generated := by
    intro g ι κ _ _ S hS B hB
    classical
    have h1 : S.map (Matrix.fromRows (1 : Matrix ι ι ℤ) (0 : Matrix κ ι ℤ)) ∈ closedBlockModel.T'.C (ι ⊕ κ) :=
      closedBlockModel.T'.map_mem_closed _ S hS
    have h2 : B.map (Matrix.fromRows (0 : Matrix ι κ ℤ) (1 : Matrix κ κ ℤ)) ∈ closedBlockModel.T'.C (ι ⊕ κ) :=
      closedBlockModel.T'.map_mem_closed _ B hB
    rw [ShiftedLatticeCompletion.direct_sum_eq_sup_row_embeddings, ShiftedLatticeCompletion.direct_sum_eq_sup_row_embeddings, closedBlockModel.block_action_preserves_sup hT hε hu a g h1 h2, closedBlockModel.block_action_matrix_image hT hε hu a g _ hS,
      closedBlockModel.block_action_matrix_image hT hε hu a g _ hB]
  approx_tensor_pow := by
    intro g r ι _ S hS
    exact closedBlockModel.block_action_commutes_shift hT hε hu a g r hS

end ClosedBlockCoordinateModel

/-- An ambient subspace action induces a closed-block action intertwining the embedding on each closed subspace. -/
theorem exists_compatible_closed_block_action {T : ClosedSubspaceSystem} {ω : Module.Basis D ℤ O} {P : Nat.Primes} (hT : T.IsPadicScalingAt P)
    {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε) {f : ℕ} (closedBlockModel : ClosedBlockCoordinateModel T ω f)
    (hu : IsIdempotentImageFamily T ω ε closedBlockModel.B.u) {Γ} [Group Γ] (a : T.SubspaceSystemAction Γ) :
    ∃ a' : closedBlockModel.T'.SubspaceSystemAction Γ, ∀ (g : Γ) {κ : Type} [Fintype κ], ∀ S ∈ closedBlockModel.T'.C κ, closedBlockModel.J κ (a'.app g S) = a.app g (closedBlockModel.J κ S) :=
  ⟨closedBlockModel.generated_subspace_action hT hε hu a, fun g _ _ _ hS ↦ closedBlockModel.embed_transported_block_action hT hε hu a g hS⟩

/-- Bundles a closed prime block with the prime valuation determining its scalar action. -/
structure PrimeBlockValuationModel (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O) (P : Nat.Primes) (𝔓 : Ideal O) (f : ℕ)
    extends ClosedBlockCoordinateModel T ω f where
  val : O → ℕ
  mem_prime_pow_iff_le_valuation : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a
  valuation_rational_prime_eq_one : val ((P : ℕ) : O) = 1

end ShuktaAnalysis.Field
open scoped BigOperators ENNReal
namespace ShuktaAnalysis.Field
open Shukta

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem prime_pow_dvd_restrict_scalar_sub {P N : ℕ} {a b} (h : a - b ∈ Ideal.span {(P : O) ^ N}) k i :
    ((P : ℤ) ^ N) ∣ restrictScalarsMatrix ω (a • (1 : Matrix κ κ O)) k i - restrictScalarsMatrix ω (b • (1 : Matrix κ κ O)) k i := by
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h
  refine ⟨ω.repr (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) k.2, ?_⟩
  simp [restrictScalarsMatrix, smul_eq_mul]
  rw [← Finsupp.sub_apply, ← map_sub, ← sub_mul, ← sub_mul, ← hd]
  have e : d * (P : O) ^ N * (1 : Matrix κ κ O) k.1 i.1 * ω i.2
      = ((P : ℤ) ^ N) • (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [e, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

theorem integral_scalar_image_mono a {S S' : T.Sub (κ × D)} (h : S ≤ S') : integralScalarImage T ω a S ≤ integralScalarImage T ω a S' :=
  SubspaceSystem.Sub.subspace_map_mono _ h

theorem integral_scalar_image_sup a (S S' : T.Sub (κ × D)) :
    integralScalarImage T ω a (S ⊔ S') = integralScalarImage T ω a S ⊔ integralScalarImage T ω a S' :=
  SubspaceSystem.Sub.subspace_map_sup _ _ _

theorem integral_scalar_image_zero (S : T.Sub (κ × D)) : integralScalarImage T ω (0 : O) S = ⊥ := by
  have e : restrictScalarsMatrix ω ((0 : O) • (1 : Matrix κ κ O)) = 0 := by
    ext p q
    simp [restrictScalarsMatrix]
  simp only [integralScalarImage, restrictedMatrixImage, e, SubspaceSystem.Sub.subspace_map_zero]

theorem scalar_image_comp_mul a b (S : T.Sub (κ × D)) :
    integralScalarImage T ω a (integralScalarImage T ω b S) = integralScalarImage T ω (a * b) S := by
  classical
  have e : restrictScalarsMatrix ω (a • (1 : Matrix κ κ O)) * restrictScalarsMatrix ω (b • (1 : Matrix κ κ O)) = restrictScalarsMatrix ω ((a * b) • (1 : Matrix κ κ O)) := by
    rw [← restrict_scalars_matrix_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  simp [integralScalarImage, restrictedMatrixImage, SubspaceSystem.Sub.subspace_map_map_eq_mul, e]

theorem le_sup_scalar_images_of_add_eq_one a b (hab : a + b = 1) (X : T.Sub (κ × D)) :
    X ≤ integralScalarImage T ω a X ⊔ integralScalarImage T ω b X := by
  classical
  have h1 : restrictScalarsMatrix ω (a • (1 : Matrix κ κ O)) + restrictScalarsMatrix ω (b • (1 : Matrix κ κ O)) = 1 := by
    rw [← restrict_scalars_matrix_add, ← add_smul, hab, one_smul, restrict_scalars_matrix_one]
  intro x hx
  refine SubspaceSystem.Sub.mem_subspace_sup_iff.mpr ⟨_, SubspaceSystem.Sub.mem_subspace_map.mpr ⟨x, hx, rfl⟩, _, SubspaceSystem.Sub.mem_subspace_map.mpr ⟨x, hx, rfl⟩, ?_⟩
  letI : Module ℤ T.W := T.mod
  rw [← generated_subspace_action_add_apply, h1, generated_subspace_action_one_apply]

theorem padic_idempotent_sequence_complement {P : ℕ} {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε) : IsPadicIdempotentSequence P (fun N ↦ 1 - ε N) := by
  intro N
  refine ⟨?_, ?_⟩
  · convert (hε N).1 using 1
    ring
  · convert neg_mem (hε N).2 using 1
    ring

theorem local_sup_inf_assoc_of_le {ι} [Fintype ι] {X Z} (Y : T.Sub ι) (h : X ≤ Z) :
    (X ⊔ Y) ⊓ Z = X ⊔ (Y ⊓ Z) := by
  refine le_antisymm ?_ (le_inf (sup_le_sup_left inf_le_left _) (sup_le h inf_le_right))
  intro x hx
  obtain ⟨hxy, hz⟩ := SubspaceSystem.Sub.mem_subspace_inf_iff.mp hx
  obtain ⟨a, ha, b, hb, rfl⟩ := SubspaceSystem.Sub.mem_subspace_sup_iff.mp hxy
  have hRightSummandMemTarget : b ∈ Z.1 := by
    have := sub_mem hz ((SubspaceSystem.Sub.subspace_le_iff_mem_imp.mp h) a ha)
    simp_all
  exact SubspaceSystem.Sub.mem_subspace_sup_iff.mpr ⟨a, ha, b, SubspaceSystem.Sub.mem_subspace_inf_iff.mpr ⟨hb, hRightSummandMemTarget⟩, rfl⟩

theorem scalar_idem_image_le_shift_of_mul_mem {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {η : ℕ → O}
    {v : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (statusFlagWeight : IsIdempotentImageFamily T ω η v) a N
    (h : a * η N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    integralScalarImage T ω a (v κ) ≤ T.approx_tensor_pow N (T.o.pow (κ × D)) := by
  have padic_val_int_prime_pow_cast N : padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ N) = N := by
    simp [padicValInt]
  have h1 : v κ ≤ integralScalarImage T ω (η N) (T.o.pow (κ × D)) ⊔ T.approx_tensor_pow N (T.o.pow (κ × D)) := by
    rw [← ((statusFlagWeight κ).2 N)]
    simp
  refine (integral_scalar_image_mono T ω a h1).trans ?_
  rw [integral_scalar_image_sup, scalar_image_comp_mul]
  refine sup_le ?_ (ClosedSystemBasic.map_shift_base_pow_le (T := T) (N : ℝ) (restrictScalarsMatrix ω (a • (1 : Matrix κ κ O))))
  have h2 := FiniteJetPairings.map_le_sup_shift_of_entry_congr (T := T) hT (c := ((P : ℕ) : ℤ) ^ N)
    (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero))
    (t := restrictScalarsMatrix ω ((a * η N) • (1 : Matrix κ κ O))) (t' := restrictScalarsMatrix ω ((0 : O) • (1 : Matrix κ κ O)))
    (fun k i ↦ prime_pow_dvd_restrict_scalar_sub ω (by simp_all) k i) (le_refl (T.o.pow (κ × D)))
  rw [padic_val_int_prime_pow_cast] at h2
  refine h2.trans (sup_le ?_ le_rfl)
  have h3 := integral_scalar_image_zero T ω (T.o.pow (κ × D))
  simp [integralScalarImage, restrictedMatrixImage] at h3
  simp_all

/-- Complementary idempotent congruences imply that intersecting the join with the complement by the main block lies below the original stable subspace. -/
theorem sup_complement_inf_main_le {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {η η' : ℕ → O}
    (hsum : ∀ N, η N + η' N = 1) (hProductEstimate : ∀ N, η N * η' N ∈ Ideal.span {((P : ℕ) : O) ^ N})
    {v v' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (statusFlagWeight : IsIdempotentImageFamily T ω η v)
    (hv' : IsIdempotentImageFamily T ω η' v') (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hSubspaceIntegralScalarStable : IsIntegralScalarStable T ω S) :
    (S ⊔ v' κ) ⊓ v κ ≤ S := by
  refine ClosedSubspaceSystem.le_of_forall_le_nat_truncate ((T.C _).inf_mem ((T.C _).sup_mem hS (hv' κ).1) (statusFlagWeight κ).1) hS fun N ↦ ?_
  refine (le_sup_scalar_images_of_add_eq_one T ω (η N) (η' N) (hsum N) _).trans (sup_le ?_ ?_)
  · refine (integral_scalar_image_mono T ω _ inf_le_left).trans ?_
    rw [integral_scalar_image_sup]
    exact sup_le_sup (hSubspaceIntegralScalarStable _) (scalar_idem_image_le_shift_of_mul_mem T ω hT hv' _ N (hProductEstimate N))
  · exact ((integral_scalar_image_mono T ω _ inf_le_right).trans
      (scalar_idem_image_le_shift_of_mul_mem T ω hT statusFlagWeight _ N (by grind))).trans le_sup_right

/-- Every closed stable subspace below the base is the join of its intersections with the two complementary idempotent blocks. -/
theorem stable_subspace_eq_sup_block_infs {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u)
    (hu' : IsIdempotentImageFamily T ω (fun N ↦ 1 - ε N) u')
    (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hSubspaceIntegralScalarStable : IsIntegralScalarStable T ω S) (hSo : S ≤ T.o.pow (κ × D)) :
    S = (S ⊓ u κ) ⊔ (S ⊓ u' κ) := by
  have p1 : ∀ N, ε N * (1 - ε N) ∈ Ideal.span {((P : ℕ) : O) ^ N} := fun N ↦ by
    convert neg_mem (hε N).1 using 1
    ring
  have hA := sup_complement_inf_main_le T ω hT (η := ε) (η' := fun N ↦ 1 - ε N)
    (fun N ↦ add_sub_cancel _ _) p1 hu hu' S hS hSubspaceIntegralScalarStable
  have hB := sup_complement_inf_main_le T ω hT (η := fun N ↦ 1 - ε N) (η' := ε)
    (fun N ↦ sub_add_cancel _ _) (fun N ↦ by rw [mul_comm]
                                             simp_all) hu' hu S hS hSubspaceIntegralScalarStable
  have hc :=
    congrArg Subtype.val (idempotent_image_complementary T ω hT hε hu hu' (κ := κ)).1
  refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := SubspaceSystem.Sub.mem_subspace_sup_iff.mp (by
    rw [hc]
    exact hSo hx)
  exact SubspaceSystem.Sub.mem_subspace_sup_iff.mpr ⟨y, SubspaceSystem.Sub.mem_subspace_inf_iff.mpr ⟨(hA (SubspaceSystem.Sub.mem_subspace_inf_iff.mpr
    ⟨SubspaceSystem.Sub.mem_subspace_sup_iff.mpr ⟨y + z, hx, -z, neg_mem hz, by abel⟩, hy⟩)), hy⟩, z, SubspaceSystem.Sub.mem_subspace_inf_iff.mpr ⟨(hB (SubspaceSystem.Sub.mem_subspace_inf_iff.mpr
    ⟨SubspaceSystem.Sub.mem_subspace_sup_iff.mpr ⟨y + z, hx, -y, neg_mem hy, by abel⟩, hz⟩)), hz⟩, rfl⟩

/-- Intersecting a join of closed stable subspaces below the base with an idempotent block distributes over the join. -/
theorem sup_inf_idem_block_eq {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u)
    (hu' : IsIdempotentImageFamily T ω (fun N ↦ 1 - ε N) u')
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hSubspaceIntegralScalarStable : IsIntegralScalarStable T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (hSecondSubspaceScalarStable : IsIntegralScalarStable T ω S') (hSecondSubspaceLeBase : S' ≤ T.o.pow (κ × D)) :
    (S ⊔ S') ⊓ u κ = (S ⊓ u κ) ⊔ (S' ⊓ u κ) := by
  have hc := idempotent_image_complementary T ω hT hε hu hu' (κ := κ)
  have e1 := stable_subspace_eq_sup_block_infs T ω hT hε hu hu' S hS hSubspaceIntegralScalarStable hSo
  have e2 := stable_subspace_eq_sup_block_infs T ω hT hε hu hu' S' hS' hSecondSubspaceScalarStable hSecondSubspaceLeBase
  have hY : ((S ⊓ u' κ) ⊔ (S' ⊓ u' κ)) ⊓ u κ = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_right _ (sup_le inf_le_right inf_le_right)).trans
      (le_of_eq (by grind)))
  have hFirstDerivedBound : S ⊔ S' = ((S ⊓ u κ) ⊔ (S' ⊓ u κ)) ⊔ ((S ⊓ u' κ) ⊔ (S' ⊓ u' κ)) := by
    grind
  rw [hFirstDerivedBound, local_sup_inf_assoc_of_le T _ (sup_le inf_le_right inf_le_right), hY, sup_bot_eq]

/-- Matrix image of a closed stable subspace below the base commutes with taking its intersection with the main idempotent block. -/
theorem restricted_matrix_image_inf_block {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u)
    (hu' : IsIdempotentImageFamily T ω (fun N ↦ 1 - ε N) u')
    t (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hSubspaceIntegralScalarStable : IsIntegralScalarStable T ω S) (hSo : S ≤ T.o.pow (κ × D)) :
    restrictedMatrixImage T ω t S ⊓ u κ' = restrictedMatrixImage T ω t (S ⊓ u κ) := by
  have hX : restrictedMatrixImage T ω t (S ⊓ u κ) ≤ u κ' :=
    (SubspaceSystem.Sub.subspace_map_mono _ inf_le_right).trans (restricted_matrix_image_le_idem_block T ω hT hε hu t)
  have hY : restrictedMatrixImage T ω t (S ⊓ u' κ) ≤ u' κ' :=
    (SubspaceSystem.Sub.subspace_map_mono _ inf_le_right).trans (restricted_matrix_image_le_idem_block T ω hT (padic_idempotent_sequence_complement hε) hu' t)
  have e2 : restrictedMatrixImage T ω t S = restrictedMatrixImage T ω t (S ⊓ u κ) ⊔ restrictedMatrixImage T ω t (S ⊓ u' κ) := by
    conv_lhs => rw [(stable_subspace_eq_sup_block_infs T ω hT hε hu hu' S hS hSubspaceIntegralScalarStable hSo)]
    exact SubspaceSystem.Sub.subspace_map_sup _ _ _
  rw [e2, local_sup_inf_assoc_of_le T _ hX, (eq_bot_iff.mpr ((inf_le_inf_right _ hY).trans (le_of_eq (by rw [inf_comm, (idempotent_image_complementary T ω hT hε hu hu' (κ := κ')).2])))), sup_bot_eq]

/-- Relative rank between closed stable subspaces below the base is the sum of the relative ranks in the two complementary blocks. -/
theorem rel_eq_add_of_idempotent_blocks {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u)
    (hu' : IsIdempotentImageFamily T ω (fun N ↦ 1 - ε N) u')
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hSubspaceIntegralScalarStable : IsIntegralScalarStable T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (hSecondSubspaceScalarStable : IsIntegralScalarStable T ω S') (hSecondSubspaceLeBase : S' ≤ T.o.pow (κ × D)) :
    T.rel S S' = T.rel (S ⊓ u κ) (S' ⊓ u κ) + T.rel (S ⊓ u' κ) (S' ⊓ u' κ) := by
  have rel_eq_block_sum_of_le (S' : T.Sub (κ × D)) (hS' : S' ∈ T.C (κ × D)) (hSecondSubspaceScalarStable : IsIntegralScalarStable T ω S') (hSecondSubspaceLeBase : S' ≤ T.o.pow (κ × D)) (hle : S' ≤ S) : T.rel S S' = T.rel (S ⊓ u κ) (S' ⊓ u κ) + T.rel (S ⊓ u' κ) (S' ⊓ u' κ) := by
    have hSubblocksInfEqBot : ∀ {A B : T.Sub (κ × D)}, A ≤ u κ → B ≤ u' κ → A ⊓ B = ⊥ := fun hA hB ↦
      eq_bot_iff.mpr ((inf_le_inf hA hB).trans (le_of_eq ((idempotent_image_complementary T ω hT hε hu hu' (κ := κ)).2)))
    have hSourceFamilyCompatible : S' ⊓ u κ ≤ S ⊓ u κ := inf_le_inf_right _ hle
    have hTargetFamilyCompatible : S' ⊓ u' κ ≤ S ⊓ u' κ := inf_le_inf_right _ hle
    have hComplementPartInfMainPart : (S ⊓ u' κ) ⊓ (S ⊓ u κ) = ⊥ := by rw [inf_comm]
                                                                       simp_all
    have e1 := stable_subspace_eq_sup_block_infs T ω hT hε hu hu' S hS hSubspaceIntegralScalarStable hSo
    have e2 := stable_subspace_eq_sup_block_infs T ω hT hε hu hu' S' hS' hSecondSubspaceScalarStable hSecondSubspaceLeBase
    have a1 : (S ⊓ u κ) ⊔ (S ⊓ u' κ) = (S ⊓ u κ) ⊔ ((S' ⊓ u κ) ⊔ (S ⊓ u' κ)) := by
      rw [← sup_assoc, sup_eq_left.mpr hSourceFamilyCompatible]
    have a2 : (S' ⊓ u κ) ⊔ (S ⊓ u' κ) = (S ⊓ u' κ) ⊔ ((S' ⊓ u κ) ⊔ (S' ⊓ u' κ)) := by
      rw [sup_left_comm, sup_eq_left.mpr hTargetFamilyCompatible]
    have c1 : T.rel ((S ⊓ u κ) ⊔ (S ⊓ u' κ)) ((S' ⊓ u κ) ⊔ (S ⊓ u' κ)) = T.rel (S ⊓ u κ) (S' ⊓ u κ) := by
      rw [a1, RelativeRankTheory.rel_sup_right_eq]
      refine RelativeRankTheory.rel_eq_of_inf_eq _ ?_
      rw [inf_comm, local_sup_inf_assoc_of_le T _ hSourceFamilyCompatible, hComplementPartInfMainPart, sup_bot_eq, inf_eq_right.mpr hSourceFamilyCompatible]
    have c2 : T.rel ((S' ⊓ u κ) ⊔ (S ⊓ u' κ)) ((S' ⊓ u κ) ⊔ (S' ⊓ u' κ)) =
        T.rel (S ⊓ u' κ) (S' ⊓ u' κ) := by
      rw [a2, RelativeRankTheory.rel_sup_right_eq]
      refine RelativeRankTheory.rel_eq_of_inf_eq _ ?_
      rw [inf_comm, sup_comm, local_sup_inf_assoc_of_le T _ hTargetFamilyCompatible, (hSubblocksInfEqBot inf_le_right inf_le_right), sup_bot_eq, inf_eq_right.mpr hTargetFamilyCompatible]
    calc T.rel S S' = T.rel ((S ⊓ u κ) ⊔ (S ⊓ u' κ)) ((S' ⊓ u κ) ⊔ (S' ⊓ u' κ)) := by
          grind
      _ = _ := T.rel_add (sup_le_sup_left hTargetFamilyCompatible _) (sup_le_sup_right hSourceFamilyCompatible _)
      _ = _ := by grind
  have hIs := fun a ↦
    (SubspaceSystem.Sub.matrix_map_inf_le _ S S').trans (inf_le_inf (hSubspaceIntegralScalarStable a) (hSecondSubspaceScalarStable a))
  have hBoundaryCase : T.rel S S' = T.rel S (S ⊓ S') := RelativeRankTheory.rel_eq_of_inf_eq _ (by simp)
  have r1 : ∀ v : T.Sub (κ × D), T.rel (S ⊓ v) (S' ⊓ v) = T.rel (S ⊓ v) ((S ⊓ S') ⊓ v) := fun v ↦
    RelativeRankTheory.rel_eq_of_inf_eq _ (by aesop)
  rw [hBoundaryCase, r1 (u κ), r1 (u' κ)]
  exact rel_eq_block_sum_of_le (S ⊓ S') ((T.C _).inf_mem hS hS') hIs (inf_le_left.trans hSo) inf_le_left

end ShuktaAnalysis.Field
end
noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ShuktaAnalysis.Field
open Shukta

section Stable
variable {O : Type} [CommRing O] {D : Type} [Fintype D] {T : ClosedSubspaceSystem}
  {ω : Module.Basis D ℤ O} {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem scalar_stable_meet {A B : T.Sub (κ × D)} (hA : IsIntegralScalarStable T ω A) (hB : IsIntegralScalarStable T ω B) :
    IsIntegralScalarStable T ω (A ⊓ B) := fun a ↦
  le_inf ((SubspaceSystem.Sub.subspace_map_mono _ inf_le_left).trans (hA a)) ((SubspaceSystem.Sub.subspace_map_mono _ inf_le_right).trans (hB a))

theorem integral_scalar_stable_matrix_image [DecidableEq D] (t : Matrix κ' κ O) {A} (hA : IsIntegralScalarStable T ω A) :
    IsIntegralScalarStable T ω (restrictedMatrixImage T ω t A) := fun a ↦ by
  have hc : (a • (1 : Matrix κ' κ' O)) * t = t * (a • (1 : Matrix κ κ O)) := by
    simp
  unfold integralScalarImage restrictedMatrixImage
  rw [SubspaceSystem.Sub.subspace_map_map_eq_mul, ← restrict_scalars_matrix_mul, hc, restrict_scalars_matrix_mul, ← SubspaceSystem.Sub.subspace_map_map_eq_mul]
  exact SubspaceSystem.Sub.subspace_map_mono _ (hA a)

end Stable

theorem int_matrix_map_local_base_le {T : ClosedSubspaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ] t :
    (T.o.pow ι).map t ≤ T.o.pow κ := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubspaceSystem.Sub.mem_subspace_map.1 hy
  rw [SubspaceSystem.Sub.mem_subspace_coordinate_power] at hx ⊢
  intro k
  convert Submodule.sum_mem T.o.1 (fun i _ ↦ Submodule.smul_mem T.o.1 (t k i) (hx i)) using 1
  aesop

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem rational_place_has_padic_scaling ℓ : (h.A.pl ℓ).T.IsPadicScalingAt ℓ := fun S hS q hq ↦ h.A.local_scalar_map_eq_valuation_shift ℓ S hS q hq

theorem to_field_scalar_matrix {κ} [Fintype κ] [DecidableEq κ] (a : 𝓞 L) :
    (toF (a • (1 : Matrix κ κ (𝓞 L))) : Matrix κ κ L) = (a : L) • (1 : Matrix κ κ L) := by
  ext i j
  by_cases hij : i = j <;> simp [toF, hij]

theorem matrix_map_smul_le {κ} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) (c : L) :
    S.map (c • (1 : Matrix κ κ L)) ≤ S := by
  rw [SubspaceSystem.Sub.subspace_le_iff_coe_le, SubspaceSystem.Sub.coe_subspace_map, Submodule.map_le_iff_le_comap]
  intro x hx
  rw [Submodule.mem_comap, generated_subspace_action_smul_apply, generated_subspace_action_one_apply]
  aesop

theorem extended_scalar_image_eq_self {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) {c : L} (hc : c ≠ 0) :
    S.map (c • (1 : Matrix κ κ L)) = S := by
  refine le_antisymm (h.matrix_map_smul_le S c) ?_
  calc S = (S.map (c⁻¹ • (1 : Matrix κ κ L))).map (c • (1 : Matrix κ κ L)) := by
        rw [SubspaceSystem.Sub.subspace_map_map_eq_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul,
          SubspaceSystem.Sub.subspace_map_one]
    _ ≤ S.map (c • (1 : Matrix κ κ L)) := SubspaceSystem.Sub.subspace_map_mono _ (h.matrix_map_smul_le S _)

theorem embed_integral_matrix_image {κ κ' : Type} [Fintype κ] [Fintype κ'] t S :
    h.e κ' (S.map (toF t)) = (h.e κ S).map (castIntMatrix ℚ (restrictScalarsMatrix h.ω t)) := by
  rw [h.e_map, restrict_scalars_matrix_integral_cast h.ω h.b h.b_eq]

theorem embed_integral_matrix_comap {κ κ' : Type} [Fintype κ] [Fintype κ'] t S :
    h.e κ (S.pullbackTensorValuation (toF t)) = (h.e κ' S).pullbackTensorValuation (castIntMatrix ℚ (restrictScalarsMatrix h.ω t)) := by
  rw [h.restriction_embedding_comap, restrict_scalars_matrix_integral_cast h.ω h.b h.b_eq]

theorem localized_restriction_is_scalar_stable ℓ {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    IsIntegralScalarStable (h.A.pl ℓ).T h.ω (h.A.localSubspaceOrderHom ℓ (h.e κ S)) := fun a ↦ by
  calc (h.A.localSubspaceOrderHom ℓ (h.e κ S)).map (restrictScalarsMatrix h.ω (a • (1 : Matrix κ κ (𝓞 L))))
      ≤ h.A.localSubspaceOrderHom ℓ ((h.e κ S).map (castIntMatrix ℚ (restrictScalarsMatrix h.ω (a • (1 : Matrix κ κ (𝓞 L)))))) := h.A.local_matrix_image_le ℓ _ _
    _ = h.A.localSubspaceOrderHom ℓ (h.e κ (S.map (toF (a • (1 : Matrix κ κ (𝓞 L)))))) := by rw [h.embed_integral_matrix_image]
    _ ≤ h.A.localSubspaceOrderHom ℓ (h.e κ S) := by
        apply (h.A.localSubspaceOrderHom ℓ).monotone
        apply OrderHomClass.mono
        rw [to_field_scalar_matrix]
        exact h.matrix_map_smul_le S _

theorem localized_extended_step_join_eq ℓ {U U'} (hU : U ∈ h.W.generatingFiltrationSteps) (hU' : U' ∈ h.W.generatingFiltrationSteps) :
    h.A.localSubspaceOrderHom ℓ (h.e Unit U ⊔ h.e Unit U') = h.A.localSubspaceOrderHom ℓ (h.e Unit U) ⊔ h.A.localSubspaceOrderHom ℓ (h.e Unit U') := by
  obtain ⟨x, a, hx, rfl⟩ := hU
  obtain ⟨x', a', hx', rfl⟩ := hU'
  rw [h.extended_realization_step x a hx, h.extended_realization_step x' a' hx', h.embed_scalar_extension_eq_copies, h.embed_scalar_extension_eq_copies, h.A.loc_pi_subspace_eq, h.A.loc_pi_subspace_eq]
  rw [((SubspaceSystem.Sub.indexed_subspace_product_sup (fun _ ↦ (h.A.F x).step a) (fun _ ↦ (h.A.F x').step a')).symm), h.A.loc_pi_subspace_eq, h.exact ℓ _ ⟨x, a, hx, rfl⟩ _ ⟨x', a', hx', rfl⟩]
  exact SubspaceSystem.Sub.indexed_subspace_product_sup (fun _ ↦ h.A.localSubspaceOrderHom ℓ ((h.A.F x).step a)) (fun _ ↦ h.A.localSubspaceOrderHom ℓ ((h.A.F x').step a'))

end Ext

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

/-- The rational local defect of an extended scalar multiplication equals the norm valuation times the rank over the number field. -/
theorem ext_local_scalar_defect_norm_formula ℓ S (a : 𝓞 L) (ha : a ≠ 0) :
    h.A.localMatrixDefectENNReal ℓ (restrictScalarsMatrix h.ω (a • (1 : Matrix κ κ (𝓞 L)))) (h.e κ S) =
      (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (RankedSubspaceSystem.subspaceRank S) :=
  h.scalar ℓ S a ha

end Ext

end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field.PrimeBlockRank
open Shukta

section Norm
variable {L : Type} [Field L] [NumberField L]

/-- There is a valuation-one algebraic integer in the chosen prime outside its square and outside all the other primes above the rational prime. -/
theorem exists_uniformizer_avoiding_other_primes {P : Nat.Primes} 𝔓 (val : 𝓞 L → ℕ)
    (rayClassCharacterData : ∀ a : 𝓞 L, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : 𝓞 L) = 1)
    (ε : ℕ → 𝓞 L) (idempotent_sub_one_mem_prime_pow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (otherPrimeIdeal : Ideal (𝓞 L)), otherPrimeIdeal.IsPrime → ((P : ℕ) : 𝓞 L) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → ε N ∈ otherPrimeIdeal ^ N) :
    ∃ a : 𝓞 L, a ≠ 0 ∧ val a = 1 ∧ a ∈ 𝔓 ∧ a ∉ 𝔓 ^ 2 ∧
      ∀ otherPrimeIdeal : Ideal (𝓞 L), otherPrimeIdeal.IsPrime → ((P : ℕ) : 𝓞 L) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → a ∉ otherPrimeIdeal := by
  have hp0 : ((P : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 P.2.ne_zero
  have hp2 : ((P : ℕ) : 𝓞 L) ∉ 𝔓 ^ 2 := by simp_all
  have hdiff : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) - ((P : ℕ) : 𝓞 L) ∈ 𝔓 ^ 2 := by
    have e : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) - ((P : ℕ) : 𝓞 L) = (((P : ℕ) : 𝓞 L) - 1) * (ε 2 - 1) := by ring
    rw [e]
    exact Ideal.mul_mem_left _ _ (idempotent_sub_one_mem_prime_pow 2)
  have hSecondConstraint : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) ∉ 𝔓 ^ 2 := fun h2 ↦ by
    have := (𝔓 ^ 2).sub_mem h2 hdiff
    rw [sub_sub_cancel] at this
    exact hp2 this
  have hFirstConstraint : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) ∈ 𝔓 := by
    have h1 := 𝔓.add_mem (Ideal.pow_le_self two_ne_zero hdiff) (by
    have := (rayClassCharacterData _ hp0 1).2 (by rw [hP])
    rwa [pow_one] at this)
    rwa [sub_add_cancel] at h1
  have ha0 : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) ≠ 0 := by aesop
  refine ⟨_, ha0, ?_, hFirstConstraint, hSecondConstraint, ?_⟩
  · have h1 := (rayClassCharacterData _ ha0 1).1 (by simp_all)
    grind
  · intro otherPrimeIdeal hOtherIdealIsPrime hp' _hne hmem
    have he := Ideal.pow_le_self two_ne_zero (hε0 2 otherPrimeIdeal hOtherIdealIsPrime hp' _hne)
    exact hOtherIdealIsPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by
      have e : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) - ((P : ℕ) : 𝓞 L) * ε 2 + ε 2 = 1 := by ring
      rw [← e]
      bound))

/-- A nonzero uniformizer avoiding the other primes has norm valuation equal to the chosen prime's residue degree. -/
theorem padic_val_uniformizer_norm_eq {P : Nat.Primes} 𝔓 {f}
    (hcard : Nat.card (𝓞 L ⧸ 𝔓) = (P : ℕ) ^ f) a (ha0 : a ≠ 0) (hFirstConstraint : a ∈ 𝔓) (hSecondConstraint : a ∉ 𝔓 ^ 2)
    (hUniformizerAvoidsOtherPrimes : ∀ otherPrimeIdeal : Ideal (𝓞 L), otherPrimeIdeal.IsPrime → ((P : ℕ) : 𝓞 L) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → a ∉ otherPrimeIdeal) :
    padicValInt P (Algebra.norm ℤ a) = f := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨I, hI⟩ : 𝔓 ∣ Ideal.span {a} := by simp_all
  have haI := hI ▸ Ideal.mem_span_singleton_self a
  have hI0 : I ≠ ⊥ := by
    aesop
  have hcop : I ⊔ Ideal.span {((P : ℕ) : 𝓞 L)} = ⊤ := by
    by_contra hSideCondition
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hSideCondition
    have hIm := le_sup_left.trans hle
    have ham := hIm (Ideal.mul_le_right haI)
    by_cases hCandidateIdealEqChosen : m = 𝔓
    · rw [hCandidateIdealEqChosen] at hIm
      exact hSecondConstraint (by rw [pow_two]
                                  exact Ideal.mul_mono_right hIm haI)
    simp_all
  have hResidualIdealNormNeZero := mt Ideal.absNorm_eq_zero_iff.1 hI0
  haveI := (Ideal.absNorm_ne_zero_iff I).1 hResidualIdealNormNeZero
  have hnorm : (Algebra.norm ℤ a).natAbs = (P : ℕ) ^ f * Ideal.absNorm I := by
    rw [← Ideal.absNorm_span_singleton, hI, map_mul, Ideal.absNorm_apply 𝔓, Submodule.cardQuot_apply, hcard]
  rw [padicValInt, hnorm, padicValNat.mul (pow_ne_zero _ P.2.ne_zero) hResidualIdealNormNeZero, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by
    intro hd
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hd
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 L ⧸ I) (P : ℕ) hd
    obtain ⟨i, hi, z, hz, hIdealSumRepresentation⟩ := Submodule.mem_sup.1 (hcop ▸ Submodule.mem_top)
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    have hu : Ideal.Quotient.mk I y * ((P : ℕ) : 𝓞 L ⧸ I) = 1 := by
      have e : Ideal.Quotient.mk I (i + y * ((P : ℕ) : 𝓞 L)) = 1 := by rw [hIdealSumRepresentation, map_one]
      rwa [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hi, zero_add, map_mul, map_natCast] at e
    have hPx : ((P : ℕ) : 𝓞 L ⧸ I) * x = 0 := by
      rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
    have hx0 : x = 0 := by
      grind
    rw [hx0, addOrderOf_zero] at hx
    exact P.2.one_lt.ne hx), add_zero]

end Norm

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : LiftedFiltration L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (primeBlockModel : PrimeBlockValuationModel (h.A.pl p.1.P).T h.ω p.1.P p.1.residueKernelIdeal f)

include primeBlockModel in
/-- The relative rank of the localized main block intersection against the shifted block equals the residue degree times the field subspace rank. -/
theorem rel_localized_block_eq_residue_rank (ε : ℕ → 𝓞 L) (hε : IsPadicIdempotentSequence p.1.P ε) (idempotent_sub_one_mem_prime_pow : ∀ N : ℕ, ε N - 1 ∈ p.1.residueKernelIdeal ^ N)
    (hε0 : ∀ (N : ℕ) (otherPrimeIdeal : Ideal (𝓞 L)), otherPrimeIdeal.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ p.1.residueKernelIdeal →
      ε N ∈ otherPrimeIdeal ^ N)
    (hu : IsIdempotentImageFamily (h.A.pl p.1.P).T h.ω ε u) (hu' : IsIdempotentImageFamily (h.A.pl p.1.P).T h.ω (fun N ↦ 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.residueKernelIdeal) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    (h.A.pl p.1.P).T.rel (h.A.localSubspaceOrderHom p.1.P (h.e κ S) ⊓ u κ) ((h.A.pl p.1.P).T.approx_tensor_pow 1 (u κ)) =
      ENNReal.ofReal ((f : ℝ) * RankedSubspaceSystem.subspaceRank S) := by
  classical
  haveI : p.1.residueKernelIdeal.IsPrime := RingHom.ker_isPrime p.1.ι
  have hT : (h.A.pl p.1.P).T.IsPadicScalingAt p.1.P := h.rational_place_has_padic_scaling p.1.P
  obtain ⟨a, ha0, hva, hFirstConstraint, hSecondConstraint, hUniformizerAvoidsOtherPrimes⟩ :=
    exists_uniformizer_avoiding_other_primes (P := p.1.P) p.1.residueKernelIdeal primeBlockModel.val primeBlockModel.mem_prime_pow_iff_le_valuation primeBlockModel.valuation_rational_prime_eq_one ε idempotent_sub_one_mem_prime_pow hε0
  have hnorm := padic_val_uniformizer_norm_eq (P := p.1.P) p.1.residueKernelIdeal hcard a ha0 hFirstConstraint hSecondConstraint hUniformizerAvoidsOtherPrimes
  have hCastOrWitnessNeZero : (a : L) ≠ 0 := fun h0 ↦ ha0 (by exact_mod_cast h0)
  have hDefectEstimate := h.ext_local_scalar_defect_norm_formula p.1.P S a ha0
  rw [hnorm] at hDefectEstimate
  unfold ArithmeticShukta.localMatrixDefectENNReal at hDefectEstimate
  rw [← h.embed_integral_matrix_image, Ext.to_field_scalar_matrix, h.extended_scalar_image_eq_self S hCastOrWitnessNeZero] at hDefectEstimate
  have hFirstWeightAdmissible := (h.A.local_image_pure_and_rank_eq p.1.P (h.e κ S)).1
  have hBs := h.localized_restriction_is_scalar_stable p.1.P S
  have hUniformUpperOrConvexity := local_idem_image_saturated_stable (h.A.pl p.1.P).T h.ω hT hε hu (κ := κ)
  have hImageFactorization := local_idem_image_saturated_stable (h.A.pl p.1.P).T h.ω hT (padic_idempotent_sequence_complement hε) hu' (κ := κ)
  have hcompl := idempotent_image_complementary (h.A.pl p.1.P).T h.ω hT hε hu hu' (κ := κ)
  generalize h.A.localSubspaceOrderHom p.1.P (h.e κ S) = B at hDefectEstimate hFirstWeightAdmissible hBs ⊢
  have hLocalScalarRelFormula : (h.A.pl p.1.P).T.rel B (integralScalarImage (h.A.pl p.1.P).T h.ω a B) =
      (f : ℝ≥0∞) * ENNReal.ofReal (RankedSubspaceSystem.subspaceRank S) := hDefectEstimate
  have hMainIntersectionClosed := Sublattice.inf_mem hFirstWeightAdmissible.1 hUniformUpperOrConvexity.1.1
  have hComplementIntersectionClosed := Sublattice.inf_mem hFirstWeightAdmissible.1 hImageFactorization.1.1
  have hMainIntersectionSaturated := hFirstWeightAdmissible.meet_closed hUniformUpperOrConvexity.1
  have hX : integralScalarImage (h.A.pl p.1.P).T h.ω a (B ⊓ u κ) = (h.A.pl p.1.P).T.approx_tensor_pow 1 (B ⊓ u κ) := by
    have e := scalar_image_eq_shift_on_prime_block (h.A.pl p.1.P).T h.ω hT hε p.1.residueKernelIdeal primeBlockModel.val primeBlockModel.mem_prime_pow_iff_le_valuation primeBlockModel.valuation_rational_prime_eq_one idempotent_sub_one_mem_prime_pow hε0 hu
      (B ⊓ u κ) hMainIntersectionClosed (scalar_stable_meet hBs hUniformUpperOrConvexity.2) 0
      (by rw [neg_zero, ClosedSubspaceSystem.shift_zero_closed hUniformUpperOrConvexity.1.1]; exact inf_le_right) a ha0
    rw [e, hva, Nat.cast_one]
  have hY :=
    scalar_image_eq_self_on_other_block (h.A.pl p.1.P).T h.ω hT hε p.1.residueKernelIdeal idempotent_sub_one_mem_prime_pow hε0 hu' (B ⊓ u' κ) hComplementIntersectionClosed
      (scalar_stable_meet hBs hImageFactorization.2) 0 (by rw [neg_zero, ClosedSubspaceSystem.shift_zero_closed hImageFactorization.1.1]; exact inf_le_right) a hUniformizerAvoidsOtherPrimes
  have hsplit := stable_subspace_eq_sup_block_infs (h.A.pl p.1.P).T h.ω hT hε hu hu' B hFirstWeightAdmissible.1 hBs hFirstWeightAdmissible.2.1
  have hActionCompatibility : integralScalarImage (h.A.pl p.1.P).T h.ω a B = (h.A.pl p.1.P).T.approx_tensor_pow 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ) := by
    have e : integralScalarImage (h.A.pl p.1.P).T h.ω a ((B ⊓ u κ) ⊔ (B ⊓ u' κ)) =
        integralScalarImage (h.A.pl p.1.P).T h.ω a (B ⊓ u κ) ⊔ integralScalarImage (h.A.pl p.1.P).T h.ω a (B ⊓ u' κ) :=
      SubspaceSystem.Sub.subspace_map_sup _ _ _
    rw [← hsplit, hX, hY] at e
    exact e
  rw [hActionCompatibility] at hLocalScalarRelFormula
  have hShiftMainIntersectionLeSelf :=
    (h.A.pl p.1.P).T.shift_le_self_of_nonneg 1 zero_le_one _ hMainIntersectionClosed
  have hShiftedBlockJoinClosed :=
    Sublattice.sup_mem ((h.A.pl p.1.P).T.shift_mem_closed 1 _ hMainIntersectionClosed) hComplementIntersectionClosed
  have hSecondSubspaceScalarStable : IsIntegralScalarStable (h.A.pl p.1.P).T h.ω ((h.A.pl p.1.P).T.approx_tensor_pow 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ)) := by
    rw [← hActionCompatibility]
    exact integral_scalar_stable_matrix_image _ hBs
  have hSecondSubspaceLeBase : (h.A.pl p.1.P).T.approx_tensor_pow 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ) ≤ (h.A.pl p.1.P).T.o.pow (κ × h.D) :=
    (sup_le (hShiftMainIntersectionLeSelf.trans inf_le_left) inf_le_left).trans hFirstWeightAdmissible.2.1
  have hrel := rel_eq_add_of_idempotent_blocks (h.A.pl p.1.P).T h.ω hT hε hu hu' B _ hFirstWeightAdmissible.1 hBs hFirstWeightAdmissible.2.1 hShiftedBlockJoinClosed hSecondSubspaceScalarStable hSecondSubspaceLeBase
  have hm1 : ((h.A.pl p.1.P).T.approx_tensor_pow 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ)) ⊓ u κ = (h.A.pl p.1.P).T.approx_tensor_pow 1 (B ⊓ u κ) := by
    rw [sup_inf_assoc_of_le _ (hShiftMainIntersectionLeSelf.trans inf_le_right)]
    have e : B ⊓ u' κ ⊓ u κ = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
    rw [e, sup_bot_eq]
  have hComparisonInequality : ((h.A.pl p.1.P).T.approx_tensor_pow 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ)) ⊓ u' κ = B ⊓ u' κ := by
    rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right]
    have e : (h.A.pl p.1.P).T.approx_tensor_pow 1 (B ⊓ u κ) ⊓ u' κ = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf (inf_le_left.trans (hShiftMainIntersectionLeSelf.trans inf_le_right)) inf_le_right
    rw [e, sup_bot_eq]
  rw [hm1, hComparisonInequality, RelativeRankTheory.rel_same_eq_zero, add_zero] at hrel
  have hcong : (h.A.pl p.1.P).T.rel (B ⊓ u κ) ((h.A.pl p.1.P).T.approx_tensor_pow 1 (u κ)) =
      (h.A.pl p.1.P).T.rel (B ⊓ u κ) ((h.A.pl p.1.P).T.approx_tensor_pow 1 (B ⊓ u κ)) := by
    apply RelativeRankTheory.rel_eq_of_inf_eq
    rw [inf_eq_right.2 hShiftMainIntersectionLeSelf]
    apply le_antisymm
    · rw [← hMainIntersectionSaturated.2.2 1 zero_le_one]
      exact inf_le_inf_left _ ((ClosedSubspaceSystem.shift_le_shift_iff_closed 1 hUniformUpperOrConvexity.1.1 ClosedSubspaceSystem.base_pow_mem_closed).2 hUniformUpperOrConvexity.1.2.1)
    · exact le_inf hShiftMainIntersectionLeSelf ((ClosedSubspaceSystem.shift_le_shift_iff_closed 1 hMainIntersectionClosed hUniformUpperOrConvexity.1.1).2 inf_le_right)
  rw [hcong, ← hrel, hLocalScalarRelFormula, ENNReal.ofReal_mul (Nat.cast_nonneg f), ENNReal.ofReal_natCast]

end ShuktaAnalysis.Field.PrimeBlockRank
namespace ShuktaAnalysis.Field
open Shukta

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

variable (p : LiftedFiltration L) {u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (primeBlockModel : PrimeBlockValuationModel (h.A.pl p.1.P).T h.ω p.1.P p.1.residueKernelIdeal f)

/-- Intersects the rational localization of a field subspace with the selected prime block and transports it into the block model. -/
def localizeFieldSubspaceInBlock {κ} [Fintype κ] S :=
  primeBlockModel.M.chooseStablePreimage ((h.A.localSubspaceOrderHom p.1.P (h.e κ S)) ⊓ primeBlockModel.B.u κ)

theorem embed_localized_subspace_eq_block_inf {ε : ℕ → 𝓞 L} (hε : IsPadicIdempotentSequence p.1.P ε) (hu : IsIdempotentImageFamily (h.A.pl p.1.P).T h.ω ε primeBlockModel.B.u)
    {κ : Type} [Fintype κ] [DecidableEq κ] S :
    primeBlockModel.J κ (h.localizeFieldSubspaceInBlock p primeBlockModel S) = h.A.localSubspaceOrderHom p.1.P (h.e κ S) ⊓ primeBlockModel.B.u κ :=
  primeBlockModel.M.embed_chosen_stable_preimage (scalar_stable_meet (h.localized_restriction_is_scalar_stable _ S) (local_idem_image_saturated_stable _ _ (h.rational_place_has_padic_scaling _) hε hu).2)

theorem block_localization_mem_closed {ε : ℕ → 𝓞 L} (hε : IsPadicIdempotentSequence p.1.P ε) (hu : IsIdempotentImageFamily (h.A.pl p.1.P).T h.ω ε primeBlockModel.B.u)
    {κ} [Fintype κ] [DecidableEq κ] S : h.localizeFieldSubspaceInBlock p primeBlockModel S ∈ primeBlockModel.T'.C κ := by
  refine ⟨?_, ?_⟩ <;> rw [h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu S]
  exacts [((h.A.pl p.1.P).T.C (κ × h.D)).inf_mem (h.A.local_image_pure_and_rank_eq _ _).1.1 (hu κ).1,
    ComplementaryIntegralBlocks.HasFiniteSupportBound.mono _ (ComplementaryIntegralBlocks.main_block_is_asymptotically_inside _) inf_le_right]

variable (ε : ℕ → 𝓞 L) (hε : IsPadicIdempotentSequence p.1.P ε) (idempotent_sub_one_mem_prime_pow : ∀ N : ℕ, ε N - 1 ∈ p.1.residueKernelIdeal ^ N)
    (hε0 : ∀ (N : ℕ) (otherPrimeIdeal : Ideal (𝓞 L)), otherPrimeIdeal.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ p.1.residueKernelIdeal →
      ε N ∈ otherPrimeIdeal ^ N)
    (hu : IsIdempotentImageFamily (h.A.pl p.1.P).T h.ω ε primeBlockModel.B.u) (hu' : IsIdempotentImageFamily (h.A.pl p.1.P).T h.ω (fun N ↦ 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.residueKernelIdeal) = (p.1.P : ℕ) ^ f)
include hε idempotent_sub_one_mem_prime_pow hε0 hu hu' hcard

theorem prime_block_localization_monotone {κ} [Fintype κ] : Monotone (h.localizeFieldSubspaceInBlock p primeBlockModel (κ := κ)) := by
  classical
  intro S S' hSourceSubspaceLe
  apply (primeBlockModel.J κ).le_iff_le.1
  rw [h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu, h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu]
  exact inf_le_inf_right _ ((h.A.localSubspaceOrderHom _).monotone (OrderHomClass.mono _ hSourceSubspaceLe))

/-- The localization of a field subspace in the prime block is saturated and has endomorphism rank equal to the original field rank. -/
theorem prime_block_localization_pure_and_rank {κ} [Fintype κ] (S : h.W.M.Sub κ) :
    primeBlockModel.T'.IsSaturatedSubspace (h.localizeFieldSubspaceInBlock p primeBlockModel S) ∧ primeBlockModel.T'.endomorphismRank (h.localizeFieldSubspaceInBlock p primeBlockModel S) = RankedSubspaceSystem.subspaceRank S := by
  classical
  have hT : (h.A.pl p.1.P).T.IsPadicScalingAt p.1.P := h.rational_place_has_padic_scaling p.1.P
  have hm := h.block_localization_mem_closed p primeBlockModel hε hu S
  have hUniformUpperOrConvexity : (h.A.pl p.1.P).T.IsSaturatedSubspace (primeBlockModel.B.u κ) := (local_idem_image_saturated_stable (h.A.pl p.1.P).T h.ω hT hε hu).1
  have hB := (h.A.local_image_pure_and_rank_eq p.1.P (h.e κ S)).1
  have hSelectedCardOrAdmissibility := hB.meet_closed hUniformUpperOrConvexity
  have hY : primeBlockModel.T'.IsSaturatedSubspace (h.localizeFieldSubspaceInBlock p primeBlockModel S) := by
    refine ⟨hm, ?_, fun r hr ↦ ?_⟩
    · apply (primeBlockModel.J κ).le_iff_le.1
      rw [h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu, primeBlockModel.embed_base_pow_eq_block]
      exact inf_le_right
    · apply (primeBlockModel.J κ).injective
      rw [primeBlockModel.M.stable_coordinate_embed_inf, primeBlockModel.embed_closed_block_shift r _ hm, primeBlockModel.embed_closed_block_shift r _ (ClosedSubspaceSystem.base_pow_mem_closed (T := primeBlockModel.T') (ι := κ)), primeBlockModel.embed_base_pow_eq_block,
        h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu, ← hUniformUpperOrConvexity.2.2 r hr, ← inf_assoc, inf_right_idem, hSelectedCardOrAdmissibility.2.2 r hr]
  refine ⟨hY, ?_⟩
  have hlg : 0 ≤ RankedSubspaceSystem.subspaceRank S := by
    have := RankedSubspaceSystem.strictMono_subspace_rank.monotone (bot_le : (⊥ : h.W.M.Sub κ) ≤ S)
    rwa [RankedSubspaceSystem.subspace_rank_bot] at this
  have hrel := primeBlockModel.embed_rel_eq_scale_mul (h.localizeFieldSubspaceInBlock p primeBlockModel S) (primeBlockModel.T'.approx_tensor_pow 1 (primeBlockModel.T'.o.pow κ))
  rw [h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu, primeBlockModel.embed_closed_block_shift 1 _ (ClosedSubspaceSystem.base_pow_mem_closed (T := primeBlockModel.T') (ι := κ)), primeBlockModel.embed_base_pow_eq_block,
    PrimeBlockRank.rel_localized_block_eq_residue_rank h p primeBlockModel ε hε idempotent_sub_one_mem_prime_pow hε0 hu hu' hcard S,
    ENNReal.ofReal_mul (Nat.cast_nonneg f), ENNReal.ofReal_natCast] at hrel
  have hY' := (ENNReal.mul_right_inj (by exact_mod_cast primeBlockModel.hf.ne') (ENNReal.natCast_ne_top f)).1 hrel
  show (primeBlockModel.T'.rel (h.localizeFieldSubspaceInBlock p primeBlockModel S) (primeBlockModel.T'.approx_tensor_pow 1 (primeBlockModel.T'.o.pow κ))).toReal = RankedSubspaceSystem.subspaceRank S
  rw [← hY', ENNReal.toReal_ofReal hlg]

/-- Prime-block localization commutes with intersecting a field subspace with the pullback of another along an integral matrix. -/
theorem prime_block_localization_inf_comap {κ κ' : Type} [Fintype κ] [Fintype κ'] t S
    S' :
    h.localizeFieldSubspaceInBlock p primeBlockModel (S ⊓ S'.pullbackTensorValuation (toF t)) =
      h.localizeFieldSubspaceInBlock p primeBlockModel S ⊓ primeBlockModel.M.iso κ (((primeBlockModel.M.iso κ').symm (h.localizeFieldSubspaceInBlock p primeBlockModel S')).pullbackTensorValuation t) := by
  classical
  apply (primeBlockModel.J κ).injective
  rw [primeBlockModel.M.stable_coordinate_embed_inf, ShiftedPrimeBlockConstruction.embed_iso_coefficient_comap, h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu, h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu, h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu,
    map_inf, h.embed_integral_matrix_comap, h.A.localization_inf_comap]
  unfold restrictedMatrixComap
  rw [SubspaceSystem.Sub.subspace_pullback_inf]
  have huc :=
    SubspaceSystem.Sub.subspace_map_le_iff_le_pullback.1 (restricted_matrix_image_le_idem_block _ _ (h.rational_place_has_padic_scaling _) hε hu t)
  exact le_antisymm
    (le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
      (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans huc)))
    (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right))

theorem prime_block_localization_direct_sum {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.localizeFieldSubspaceInBlock p primeBlockModel (S.degree_direct_sum_of_generated S' : h.W.M.Sub (κ ⊕ κ')) = (h.localizeFieldSubspaceInBlock p primeBlockModel S).degree_direct_sum_of_generated (h.localizeFieldSubspaceInBlock p primeBlockModel S') := by
  classical
  have htop : h.localizeFieldSubspaceInBlock p primeBlockModel (⊤ : h.W.M.Sub (κ ⊕ κ')) = primeBlockModel.T'.o.pow (κ ⊕ κ') := by
    apply (primeBlockModel.J _).injective
    rw [h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu, primeBlockModel.embed_base_pow_eq_block, map_top, h.A.local_subspace_map_top]
    exact inf_eq_right.2 (local_idem_image_saturated_stable (h.A.pl p.1.P).T h.ω (h.rational_place_has_padic_scaling p.1.P) hε hu).1.2.1
  have hsplit : (S.degree_direct_sum_of_generated S' : h.W.M.Sub (κ ⊕ κ')) =
      ⊤ ⊓ S.pullbackTensorValuation (toF (reindexMatrix (𝓞 L) (Sum.inl : κ → κ ⊕ κ'))) ⊓
        S'.pullbackTensorValuation (toF (reindexMatrix (𝓞 L) (Sum.inr : κ' → κ ⊕ κ'))) := by
    rw [top_inf_eq, SubspaceSystem.Sub.subspace_direct_sum_eq_inf_pullbacks, toF, toF, reindex_matrix_map, reindex_matrix_map]
  have hc {ι} [Fintype ι] (j : ι → κ ⊕ κ') X : primeBlockModel.M.iso (κ ⊕ κ') (((primeBlockModel.M.iso ι).symm (h.localizeFieldSubspaceInBlock p primeBlockModel X)).pullbackTensorValuation (reindexMatrix (𝓞 L) j)) =
      (h.localizeFieldSubspaceInBlock p primeBlockModel X).pullbackTensorValuation (reindexMatrix ℤ j) := by
    rw [← reindex_matrix_map (Int.castRingHom (𝓞 L)), ← toshiftedReference, primeBlockModel.M.iso_preserves_int_comap, OrderIso.apply_symm_apply]
  have hpo := ((h.prime_block_localization_pure_and_rank p primeBlockModel ε hε idempotent_sub_one_mem_prime_pow hε0 hu hu' hcard S).1.degree_direct_sum_of_generated
    (h.prime_block_localization_pure_and_rank p primeBlockModel ε hε idempotent_sub_one_mem_prime_pow hε0 hu hu' hcard S').1).1
  rw [hsplit, h.prime_block_localization_inf_comap p primeBlockModel ε hε idempotent_sub_one_mem_prime_pow hε0 hu hu' hcard, h.prime_block_localization_inf_comap p primeBlockModel ε hε idempotent_sub_one_mem_prime_pow hε0 hu hu' hcard,
    htop, hc, hc, inf_assoc, ← SubspaceSystem.Sub.subspace_direct_sum_eq_inf_pullbacks]
  exact inf_eq_right.2 hpo.2.1

/-- The integral matrix image of a prime-block localization lies below the localization of the corresponding field matrix image. -/
theorem prime_block_matrix_image_le_local {κ κ' : Type} [Fintype κ] [Fintype κ'] t S :
    primeBlockModel.M.iso κ' (((primeBlockModel.M.iso κ).symm (h.localizeFieldSubspaceInBlock p primeBlockModel S)).map t) ≤ h.localizeFieldSubspaceInBlock p primeBlockModel (S.map (toF t)) := by
  classical
  apply (primeBlockModel.J κ').le_iff_le.1
  rw [ShiftedPrimeBlockConstruction.embed_iso_coefficient_matrix_image, h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu, h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu, h.embed_integral_matrix_image]
  unfold restrictedMatrixImage
  exact le_inf ((SubspaceSystem.Sub.subspace_map_mono _ inf_le_left).trans (h.A.local_matrix_image_le _ _ _))
    ((SubspaceSystem.Sub.subspace_map_mono _ inf_le_right).trans (restricted_matrix_image_le_idem_block _ _ (h.rational_place_has_padic_scaling _) hε hu t))

theorem prime_block_localization_equivariant (a : primeBlockModel.T'.SubspaceSystemAction (finiteRenamingGroup RichIndex))
    (ha : ∀ (g : finiteRenamingGroup RichIndex) {κ : Type} [Fintype κ], ∀ S ∈ primeBlockModel.T'.C κ, primeBlockModel.J κ (a.app g S) = (h.A.localSubspaceAction p.1.P).app g (primeBlockModel.J κ S))
    (g : finiteRenamingGroup RichIndex) {κ} [Fintype κ] S :
    a.app g (h.localizeFieldSubspaceInBlock p primeBlockModel S) = h.localizeFieldSubspaceInBlock p primeBlockModel ((h.W.act.hom g).app κ S) := by
  classical
  have hm := h.block_localization_mem_closed p primeBlockModel hε hu S
  apply (primeBlockModel.J κ).injective
  rw [ha g _ hm, h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu, h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu,
    (h.A.localSubspaceAction p.1.P).meet_closed g (h.A.local_image_pure_and_rank_eq _ _).1.1 (hu κ).1, h.A.localization_equivariant, ← h.restriction_embedding_equivariant,
    local_action_fixes_idempotent_image _ _ (h.rational_place_has_padic_scaling _) hε hu]

theorem prime_block_localization_step_sup U U' (hU : U ∈ h.W.generatingFiltrationSteps) (hU' : U' ∈ h.W.generatingFiltrationSteps) :
    h.localizeFieldSubspaceInBlock p primeBlockModel (U ⊔ U') = h.localizeFieldSubspaceInBlock p primeBlockModel U ⊔ h.localizeFieldSubspaceInBlock p primeBlockModel U' := by
  classical
  apply (primeBlockModel.J Unit).injective
  rw [primeBlockModel.M.stable_coordinate_embed_sup, h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu, h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu, h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu, map_sup,
    h.localized_extended_step_join_eq p.1.P hU hU']
  exact sup_inf_idem_block_eq _ _ (h.rational_place_has_padic_scaling _) hε hu hu' _ _ (h.A.local_image_pure_and_rank_eq _ _).1.1 (h.localized_restriction_is_scalar_stable _ _)
    (h.A.local_image_pure_and_rank_eq _ _).1.2.1 (h.A.local_image_pure_and_rank_eq _ _).1.1 (h.localized_restriction_is_scalar_stable _ _) (h.A.local_image_pure_and_rank_eq _ _).1.2.1

/-- Builds the number field prime-local model using the closed prime block, its integral coordinate structure, and the localization map. -/
def buildLocalModel : PrimeLocalScalarExtension L (𝓞 L) h.W.M p.1.P p.1.residueKernelIdeal where
  inj := IsFractionRing.injective (𝓞 L) L
  total_valuation_eq_one := h.W.mass
  T := primeBlockModel.T'
  coefficientRankSystem := primeBlockModel.M.coefficientRankSystem
  iso := primeBlockModel.M.iso
  iso_preserves_relative_rank := primeBlockModel.M.iso_preserves_relative_rank
  iso_map := primeBlockModel.M.iso_map
  iso_preserves_int_comap := primeBlockModel.M.iso_preserves_int_comap
  iso_preserves_direct_sum := primeBlockModel.M.iso_preserves_direct_sum
  iso_matrix_image_mem_closed := ShiftedPrimeBlockConstruction.iso_matrix_image_mem_closed_block
  iso_inf_comap_mem_closed := ShiftedPrimeBlockConstruction.iso_inf_comap_mem_closed_block
  shift_iso_matrix_image := fun r ↦ fun t _ hS ↦ ShiftedPrimeBlockConstruction.block_shift_iso_matrix_image r t hS
  shift_iso_inf_comap := fun r ↦ fun t _ hS _ hS' ↦ ShiftedPrimeBlockConstruction.block_shift_iso_inf_comap r t hS hS'
  iso_matrix_image_base_pow_le := ShiftedPrimeBlockConstruction.iso_matrix_image_block_base_le
  val := primeBlockModel.val
  mem_prime_pow_iff_le_valuation := primeBlockModel.mem_prime_pow_iff_le_valuation
  valuation_rational_prime_eq_one := primeBlockModel.valuation_rational_prime_eq_one
  scalar a ha S hS := (primeBlockModel.J _).injective (by
    haveI : p.1.residueKernelIdeal.IsPrime := RingHom.ker_isPrime p.1.ι
    rw [ShiftedPrimeBlockConstruction.embed_iso_coefficient_matrix_image, primeBlockModel.embed_closed_block_shift _ _ hS]
    exact scalar_image_eq_shift_of_block_limit (h.rational_place_has_padic_scaling _) hε _ primeBlockModel.val primeBlockModel.mem_prime_pow_iff_le_valuation primeBlockModel.valuation_rational_prime_eq_one idempotent_sub_one_mem_prime_pow hε0 primeBlockModel.B hu hS.1 (primeBlockModel.M.stable_coordinate_image_is_stable S) hS.2 a ha)
  localSubspaceOrderHom {κ} _ := ⟨h.localizeFieldSubspaceInBlock p primeBlockModel, h.prime_block_localization_monotone p primeBlockModel ε hε idempotent_sub_one_mem_prime_pow hε0 hu hu' hcard⟩
  local_image_pure_and_rank_eq S := h.prime_block_localization_pure_and_rank p primeBlockModel ε hε idempotent_sub_one_mem_prime_pow hε0 hu hu' hcard S
  localization_preserves_direct_sum S S' := h.prime_block_localization_direct_sum p primeBlockModel ε hε idempotent_sub_one_mem_prime_pow hε0 hu hu' hcard S S'
  localization_inf_comap t S S' := h.prime_block_localization_inf_comap p primeBlockModel ε hε idempotent_sub_one_mem_prime_pow hε0 hu hu' hcard t S S'
  local_matrix_image_le t S := h.prime_block_matrix_image_le_local p primeBlockModel ε hε idempotent_sub_one_mem_prime_pow hε0 hu hu' hcard t S

end Ext

end ShuktaAnalysis.Field
end
open NumberField

namespace ShuktaAnalysis.Field

variable {L} [Field L] [NumberField L]

/-- A Chinese remainder selector is one modulo the chosen prime power and zero modulo the corresponding powers of the other primes above it. -/
theorem exists_prime_power_crt_selector {P : ℕ} (hP : P.Prime) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (hPrimeSupportCondition : (P : 𝓞 L) ∈ 𝔓) (N : ℕ) :
    ∃ ε : 𝓞 L, ε - 1 ∈ 𝔓 ^ N ∧
      ∀ otherPrimeIdeal : Ideal (𝓞 L), otherPrimeIdeal.IsPrime → (P : 𝓞 L) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → ε ∈ otherPrimeIdeal ^ N := by
  classical
  have hP0 : (P : 𝓞 L) ≠ 0 := by aesop
  let s := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(P : 𝓞 L)})).toFinset
  have hAllPrimesOverMemFinset : ∀ Q : Ideal (𝓞 L), Q.IsPrime → (P : 𝓞 L) ∈ Q → Q ∈ s := fun Q hQ hPQ ↦
    Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff (by simp_all)).mpr
      ⟨hQ, (Ideal.span_singleton_le_iff_mem _).mpr hPQ⟩)
  obtain ⟨ε, hε⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := s) id (fun _ ↦ N)
    (fun Q hQ ↦ UniqueFactorizationMonoid.prime_of_normalized_factor Q
      (Multiset.mem_toFinset.mp hQ))
    (fun _ _ _ _ hij ↦ hij) (fun Q ↦ if (Q : Ideal (𝓞 L)) = 𝔓 then 1 else 0)
  refine ⟨ε, by grind, fun Q hQ hPQ hSideCondition ↦ ?_⟩
  grind

end ShuktaAnalysis.Field
end
@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ShuktaAnalysis.Field
open Shukta

variable {L : Type} [Field L] [NumberField L] {P : Nat.Primes}

theorem nat_prime_cast_int_prime (P : Nat.Primes) : Prime ((P : ℕ) : ℤ) :=
  Nat.prime_iff_prime_int.mp P.2

/-- The integer ideal generated by a bundled rational prime is maximal. -/
instance instIsMaximalIntPrimeSpan (P : Nat.Primes) : (Ideal.span {((P : ℕ) : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (nat_prime_cast_int_prime P).irreducible

theorem lies_over_int_prime_iff_mem (𝔔 : Ideal (𝓞 L)) [𝔔.IsPrime] :
    𝔔.LiesOver (Ideal.span {((P : ℕ) : ℤ)}) ↔ ((P : ℕ) : 𝓞 L) ∈ 𝔔 := by
  rw [Ideal.liesOver_span_iff ‹𝔔.IsPrime›.ne_top (nat_prime_cast_int_prime P)]
  simp

theorem ramification_eq_one_of_coprime_discr (hP : IsDiscriminantCoprimePrime L P) (𝔔 : Ideal (𝓞 L)) [𝔔.IsPrime]
    (h : ((P : ℕ) : 𝓞 L) ∈ 𝔔) : 𝔔.ramificationIdx ℤ = 1 := by
  haveI :=
    (NumberField.not_dvd_discr_iff_forall_mem L (𝓞 L) (nat_prime_cast_int_prime P)).mp hP 𝔔 inferInstance
      (by simp_all)
  exact Ideal.ramificationIdx_eq_one 𝔔 ℤ

theorem is_maximal_of_prime_over_rational (𝔔 : Ideal (𝓞 L)) [hPrimeOverMembershipOrPrimality : 𝔔.IsPrime] (h : ((P : ℕ) : 𝓞 L) ∈ 𝔔) : 𝔔.IsMaximal :=
  hPrimeOverMembershipOrPrimality.isMaximal fun hb ↦ Nat.cast_ne_zero.mpr P.2.ne_zero (Ideal.mem_bot.mp (hb ▸ h))

theorem rational_prime_not_mem_prime_sq (hP : IsDiscriminantCoprimePrime L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (hPrimeSupportCondition : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    ((P : ℕ) : 𝓞 L) ∉ 𝔓 ^ 2 := by
  intro h2
  haveI := (lies_over_int_prime_iff_mem 𝔓).mpr hPrimeSupportCondition
  have he := Ideal.ramificationIdx'_eq_ramificationIdx (p := Ideal.span {((P : ℕ) : ℤ)}) (q := 𝔓) (by simpa using (nat_prime_cast_int_prime P).ne_zero)
  rw [ramification_eq_one_of_coprime_discr hP 𝔓 hPrimeSupportCondition] at he
  have hActionCompatibility : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 L)) = Ideal.span {((P : ℕ) : 𝓞 L)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact (Ideal.ramificationIdx'_ne_one_iff (by
    rw [hActionCompatibility, Ideal.span_le, Set.singleton_subset_iff]
    exact hPrimeSupportCondition)).mpr (by
    rw [hActionCompatibility, Ideal.span_le, Set.singleton_subset_iff]
    exact h2) he

/-- For an unramified prime, membership in the same power of every prime above it gives membership in the rational prime power ideal. -/
theorem mem_rational_prime_pow_of_mem_all (hP : IsDiscriminantCoprimePrime L P) (N : ℕ) a
    (ha : ∀ 𝔔 : Ideal (𝓞 L), 𝔔.IsPrime → ((P : ℕ) : 𝓞 L) ∈ 𝔔 → a ∈ 𝔔 ^ N) :
    a ∈ Ideal.span {((P : ℕ) : 𝓞 L) ^ N} := by
  have span_unramified_prime_eq_prod : Ideal.span {((P : ℕ) : 𝓞 L)} = ∏ 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L), 𝔔 := by
    have hSideCondition : Ideal.span {((P : ℕ) : ℤ)} ≠ 0 := by
      simpa using (nat_prime_cast_int_prime P).ne_zero
    have hActionCompatibility := Ideal.map_algebraMap_eq_finsetProd_pow (R := 𝓞 L) hSideCondition
    rw [Ideal.map_span, Set.image_singleton, map_natCast] at hActionCompatibility
    rw [hActionCompatibility]
    refine Finset.prod_congr rfl fun 𝔔 hPrimeOverMembershipOrPrimality ↦ ?_
    have hMemPrimesOver : 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simp_all
    haveI := hMemPrimesOver.1
    rw [ramification_eq_one_of_coprime_discr hP 𝔔 ((lies_over_int_prime_iff_mem 𝔔).mp hMemPrimesOver.2), pow_one]
  classical
  rw [← Ideal.span_singleton_pow, span_unramified_prime_eq_prod, ← Finset.prod_pow,
    Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · simp 
    intro 𝔔 hPrimeOverMembershipOrPrimality
    have hMemPrimesOver : 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simp_all
    haveI := hMemPrimesOver.1
    exact ha 𝔔 hMemPrimesOver.1 ((lies_over_int_prime_iff_mem 𝔔).mp hMemPrimesOver.2)
  · intro 𝔔 hPrimeOverMembershipOrPrimality primeOverIdeal hMemPrimesOver hSideCondition
    have h1 : 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simp_all
    have h2 : primeOverIdeal ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simp_all
    haveI := h1.1
    haveI := h2.1
    haveI := is_maximal_of_prime_over_rational 𝔔 ((lies_over_int_prime_iff_mem 𝔔).mp h1.2)
    haveI := is_maximal_of_prime_over_rational primeOverIdeal ((lies_over_int_prime_iff_mem primeOverIdeal).mp h2.2)
    exact (Ideal.isCoprime_of_isMaximal hSideCondition).pow

/-- An unramified prime has a compatible sequence of idempotent selectors isolating any chosen prime above it. -/
theorem exists_unramified_idempotent_sequence (hP : IsDiscriminantCoprimePrime L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (hPrimeSupportCondition : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    ∃ ε : ℕ → 𝓞 L, IsPadicIdempotentSequence P ε ∧ (∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N) ∧
      ∀ (N : ℕ) (𝔔 : Ideal (𝓞 L)), 𝔔.IsPrime → ((P : ℕ) : 𝓞 L) ∈ 𝔔 → 𝔔 ≠ 𝔓 → ε N ∈ 𝔔 ^ N := by
  choose ε idempotent_sub_one_mem_prime_pow hε0 using fun N ↦ exists_prime_power_crt_selector (L := L) P.2 𝔓 hPrimeSupportCondition N
  refine ⟨ε, fun N ↦ ⟨?_, ?_⟩, idempotent_sub_one_mem_prime_pow, hε0⟩
  · refine mem_rational_prime_pow_of_mem_all hP N _ fun 𝔔 hPrimeOverMembershipOrPrimality hRationalPrimeMemIdeal ↦ ?_
    rcases eq_or_ne 𝔔 𝔓 with rfl | hSideCondition
    · rw [show ε N * ε N - ε N = (ε N - 1) * ε N by ring]
      exact Ideal.mul_mem_right _ _ (idempotent_sub_one_mem_prime_pow N)
    aesop
  · refine mem_rational_prime_pow_of_mem_all hP N _ fun 𝔔 hPrimeOverMembershipOrPrimality hRationalPrimeMemIdeal ↦ ?_
    rcases eq_or_ne 𝔔 𝔓 with rfl | hSideCondition
    · rw [show ε (N + 1) - ε N = (ε (N + 1) - 1) - (ε N - 1) by ring]
      exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (Nat.le_succ N) (idempotent_sub_one_mem_prime_pow (N + 1))) (idempotent_sub_one_mem_prime_pow N)
    · exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (Nat.le_succ N) (hε0 (N + 1) 𝔔 hPrimeOverMembershipOrPrimality hRationalPrimeMemIdeal hSideCondition))
        (hε0 N 𝔔 hPrimeOverMembershipOrPrimality hRationalPrimeMemIdeal hSideCondition)

/-- At a prime above an unramified rational prime, the order function detects ideal power membership and assigns the rational prime order one. -/
theorem exists_unramified_prime_order (hP : IsDiscriminantCoprimePrime L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (hPrimeSupportCondition : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    ∃ val : 𝓞 L → ℕ, (∀ a : 𝓞 L, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) ∧ val ((P : ℕ) : 𝓞 L) = 1 := by
  classical
  have hex : ∀ a : 𝓞 L, a ≠ 0 → ∃ n, a ∉ 𝔓 ^ (n + 1) := by
    intro a ha
    by_contra hPointwiseSquaredBound
    push_neg at hPointwiseSquaredBound
    apply ha
    have hbot := Ideal.iInf_pow_eq_bot_of_isDomain (I := 𝔓) ‹𝔓.IsPrime›.ne_top
    exact Ideal.mem_bot.mp (hbot ▸ (by
      rw [Submodule.mem_iInf]
      intro i
      cases i with
      | zero => simp
      | succ n => simp_all))
  have key : ∀ (a : 𝓞 L) (ha : a ≠ 0) (n : ℕ), a ∈ 𝔓 ^ n ↔ n ≤ Nat.find (hex a ha) := by
    intro a ha n
    constructor
    · intro hn
      by_contra hlt
      push_neg at hlt
      exact Nat.find_spec (hex a ha) (Ideal.pow_le_pow_right (Nat.succ_le_of_lt hlt) hn)
    · cases n with
      | zero => simp
      | succ m => simp_all
  have hP0 : ((P : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr P.2.ne_zero
  refine ⟨fun a ↦ if ha : a ≠ 0 then Nat.find (hex a ha) else 0, fun a ha n ↦ ?_, ?_⟩
  · grind
  · dsimp only
    rw [dif_pos hP0]
    have h1 := (key _ hP0 1).mp (by simpa using hPrimeSupportCondition)
    have h2 := mt (key _ hP0 2).mpr (rational_prime_not_mem_prime_sq hP 𝔓 hPrimeSupportCondition)
    omega

/-- The residue degree defined from the ideal norm is positive, and the residue field cardinality is the rational prime to that degree. -/
theorem residue_degree_pos_and_card_eq (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (hPrimeSupportCondition : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    0 < idealNormPrimeLog L P 𝔓 ∧ Nat.card (𝓞 L ⧸ 𝔓) = (P : ℕ) ^ idealNormPrimeLog L P 𝔓 := by
  haveI := (lies_over_int_prime_iff_mem 𝔓).mpr hPrimeSupportCondition
  have hN := Ideal.natAbs_pow_inertiaDeg ((P : ℕ) : ℤ) 𝔓
  rw [Int.natAbs_natCast] at hN
  have hf : idealNormPrimeLog L P 𝔓 = 𝔓.inertiaDeg ℤ := by
    unfold idealNormPrimeLog
    rw [← hN, Nat.log_pow P.2.one_lt]
  have hcard : Nat.card (𝓞 L ⧸ 𝔓) = Ideal.absNorm 𝔓 := rfl
  refine ⟨?_, ?_⟩
  · rw [hf]
    exact Ideal.inertiaDeg_pos 𝔓 ℤ
  simp_all

end ShuktaAnalysis.Field
section LocalMatrixDefectCopy
/-! Private copies of the local matrix-defect lemmas formerly in `ShuktaDegree.Elimination.LocalMatrixDefects`
(deleted upstream): the local index of a nonsingular integer matrix on the base lattice is the `ℓ`-adic
valuation of its determinant. -/

open scoped ENNReal
namespace Shukta.LocalMatrixDefect
open SubspaceSystem SubspaceSystem.Sub
variable (T : ClosedSubspaceSystem) {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem base_pow_mem_closed : T.o.pow ι ∈ T.C ι := T.lattice_le_closed ι (T.base_pow_mem_lattice ι)
private theorem rel_o_pow_cutoff_eq_mul_card {φ : ℝ} (h : 0 ≤ φ) : T.rel (T.o.pow ι) (T.approx_tensor_pow φ (T.o.pow ι)) = ENNReal.ofReal (φ * Fintype.card ι) := by
  have ho := base_pow_mem_closed T (ι := ι)
  rw [← ClosedSubspaceSystem.rel_shift_closed_eq (-φ) ho (T.shift_mem_closed φ _ ho), ← ClosedSubspaceSystem.shift_add_closed _ _ ho, neg_add_cancel,
    ClosedSubspaceSystem.shift_zero_closed ho, T.shift_eq_lattice_shift_neg (-φ) ⟨_, T.base_pow_mem_lattice ι⟩, neg_neg]
  exact (T.base_pow_le_shift_and_rel φ ι h).2

variable {T}
private theorem approx_tensor_pow_le_iff (ϑ : ℝ) {X Y : T.toSubspaceSystem.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.approx_tensor_pow ϑ X ≤ T.approx_tensor_pow ϑ Y ↔ X ≤ Y := ClosedSubspaceSystem.shift_le_shift_iff_closed ϑ hX hY
private theorem shift_bot_eq_bot (ϑ : ℝ) : T.approx_tensor_pow ϑ (⊥ : T.toSubspaceSystem.Sub ι) = ⊥ := ClosedSubspaceSystem.shift_bot_eq_bot ϑ

end Shukta.LocalMatrixDefect

namespace Shukta
open Matrix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

/-- Every column-injective integer matrix admits a left integer quasi-inverse up to a nonzero scalar. -/
private theorem exists_left_int_quasi_inv [Fintype κ] {t : Matrix κ ι ℤ}
    (ht : Function.Injective t.mulVec) :
    ∃ (s : Matrix ι κ ℤ) (q : ℤ), q ≠ 0 ∧ s * t = q • (1 : Matrix ι ι ℤ) := by
  have hg : (tᵀ * t).det ≠ 0 := by
    intro h0
    obtain ⟨v, statusFlagWeight, hVectorImage⟩ := exists_mulVec_eq_zero_iff.mpr h0
    have h : t *ᵥ v ⬝ᵥ t *ᵥ v = 0 := calc
      _ = (v ᵥ* tᵀ) ⬝ᵥ t *ᵥ v := by rw [vecMul_transpose]
      _ = v ⬝ᵥ (tᵀ * t) *ᵥ v := by rw [← dotProduct_mulVec, mulVec_mulVec]
      _ = 0 := by rw [hVectorImage, dotProduct_zero]
    exact statusFlagWeight (ht (by rw [dotProduct_self_eq_zero.mp h, mulVec_zero]))
  exact ⟨adjugate (tᵀ * t) * tᵀ, _, hg, by rw [Matrix.mul_assoc, adjugate_mul]⟩

private theorem diagonal_matrix_induction {R : Type} [CommRing R] (Q : Matrix ι ι R → Prop) (one : Q 1)
    (mul : ∀ a b, Q a → Q b → Q (a * b)) (d : ι → R)
    (hDiagUpdateProp : ∀ i, Q (diagonal (Function.update 1 i (d i)))) : Q (diagonal d) := by
  have key : ∀ s : Finset ι, Q (diagonal fun k => if k ∈ s then d k else 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using one
    | insert a s ha ih =>
      convert mul _ _ (hDiagUpdateProp a) ih using 1
      rw [diagonal_mul_diagonal]
      congr 1; ext k
      by_cases hk : k = a <;> simp [hk, ha]
  simpa using key Finset.univ

/-- Induction principle for nonsingular integer matrices via diagonals, transvections, products, and scalar cancellation. -/
private theorem int_matrix_det_ne_zero_induction (P : Matrix ι ι ℤ → Prop) (one : P 1)
    (diag : ∀ i q, q ≠ 0 → P (diagonal (Function.update 1 i q)))
    (trans : ∀ i j c, i ≠ j → P (transvection i j c))
    (mul : ∀ a b, a.det ≠ 0 → b.det ≠ 0 → P a → P b → P (a * b))
    (cancel : ∀ (c : ℤ) a, c ≠ 0 → a.det ≠ 0 → P (c • 1) → P (c • a) → P a)
    {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : P p := by
  have hSideCondition : ∀ (a b : ℤ) (i k : ι), a ≠ 0 → b ≠ 0 → Function.update (fun _ => a) i b k ≠ 0 :=
    fun a b i k ha hb => by by_cases h : k = i <;> simp [h, ha, hb]
  have hDetAndMulProp : ∀ a b, a.det ≠ 0 ∧ P a → b.det ≠ 0 ∧ P b → (a * b).det ≠ 0 ∧ P (a * b) :=
    fun a b ha hb => ⟨by rw [det_mul]; exact mul_ne_zero ha.1 hb.1, mul a b ha.1 hb.1 ha.2 hb.2⟩
  have hD : ∀ d : ι → ℤ, (∀ k, d k ≠ 0) → (diagonal d).det ≠ 0 ∧ P (diagonal d) := fun d hd =>
    diagonal_matrix_induction _ ⟨by simp, one⟩ hDetAndMulProp d fun i => ⟨by
      rw [det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun k _ => hSideCondition 1 _ i k one_ne_zero (hd i),
      diag i (d i) (hd i)⟩
  let Q : Matrix ι ι ℚ → Prop := fun M => ∃ c : ℤ, c ≠ 0 ∧ ∃ A : Matrix ι ι ℤ,
    (A.det ≠ 0 ∧ P A) ∧ A.map (Int.castRingHom ℚ) = (c : ℚ) • M
  have hMulProp : ∀ a b, Q a → Q b → Q (a * b) := by
    rintro a b ⟨c, hc, A, hA, hScalarMatEq⟩ ⟨e, he, B, hB, hBe⟩
    refine ⟨c * e, mul_ne_zero hc he, A * B, hDetAndMulProp A B hA hB, ?_⟩
    rw [Matrix.map_mul, hScalarMatEq, hBe, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Int.cast_mul]
  have hDiagNonzeroDetProp : ∀ D : ι → ℚ, (diagonal D).det ≠ 0 → Q (diagonal D) := fun D hD0 => by
    rw [det_diagonal, Finset.prod_ne_zero_iff] at hD0
    refine diagonal_matrix_induction Q ⟨1, one_ne_zero, 1, ⟨by simp, one⟩, by simp⟩ hMulProp D fun i => ?_
    have h := fun k => hSideCondition (D i).den _ i k (by positivity) (Rat.num_ne_zero.mpr (hD0 i (by simp)))
    refine ⟨(D i).den, by positivity, _, hD _ h, ?_⟩
    rw [diagonal_map (map_zero _), ← diagonal_smul]
    congr 1; ext k
    by_cases h : k = i <;> simp [h]
  have hTransvectionProp : ∀ t : TransvectionStruct ι ℚ, Q t.toMatrix := by
    rintro ⟨i, j, hij, x⟩
    refine ⟨x.den, by positivity, _, hDetAndMulProp _ _ (hDetAndMulProp _ _ (hD _ fun k => hSideCondition x.den 1 i k
      (by positivity) one_ne_zero)
      ⟨by rw [det_transvection_of_ne _ _ hij]; simp, trans i j x.num hij⟩)
      (hD _ fun k => hSideCondition 1 x.den i k one_ne_zero (by positivity)), ?_⟩
    ext k l
    simp only [TransvectionStruct.toMatrix_mk, map_apply, mul_diagonal, diagonal_mul, transvection,
      Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply, one_apply]
    by_cases hk : k = i <;> by_cases hl : l = j <;> by_cases hIdxEq : k = l <;>
      simp_all [Function.update_apply, hij.symm, eq_comm (a := i) (b := k),
        eq_comm (a := i) (b := l), eq_comm (a := j) (b := l)]
  obtain ⟨c, hc, A, ⟨-, hIntermediateSubspaceLe⟩, hActionCompatibility⟩ := diagonal_transvection_induction_of_det_ne_zero Q
    (p.map (Int.castRingHom ℚ)) (fun h => hp (by simpa using (RingHom.map_det _ p).trans h))
    hDiagNonzeroDetProp hTransvectionProp fun a b _ _ => hMulProp a b
  obtain rfl : A = c • p :=
    map_injective (Int.castRingHom ℚ).injective_int (hActionCompatibility.trans (by ext; simp [-zsmul_eq_mul]))
  exact cancel c p hc hp (by rw [smul_one_eq_diagonal]; exact (hD _ fun _ => hc).2) hIntermediateSubspaceLe

end Shukta

namespace Shukta.LocalMatrixDefect
open SubspaceSystem SubspaceSystem.Sub
variable (A : ArithmeticShukta) {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

private theorem inf_comap_scalar_bot_eq_bot [DecidableEq ι] {q : ℤ} (hq : q ≠ 0) {X : (A.pl ℓ).T.toSubspaceSystem.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ pullbackTensorValuation (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  have h0 := (A.pl ℓ).T.bot_mem' ι
  have hK := (A.pl ℓ).T.inf_comap_mem_closed (q • (1 : Matrix ι ι ℤ)) X hX ⊥ h0
  refine le_bot_iff.1 ((approx_tensor_pow_le_iff (padicValInt ℓ q) hK h0).1 ?_)
  rw [← A.local_scalar_map_eq_valuation_shift ℓ _ hK q hq, shift_bot_eq_bot]
  exact (subspace_map_mono _ inf_le_right).trans (matrix_map_comap_le _ _)

private theorem inf_comap_inj_bot_eq_bot {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec)
    {X : (A.pl ℓ).T.toSubspaceSystem.Sub ι} (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ pullbackTensorValuation t ⊥ = ⊥ := by
  classical
  obtain ⟨s, q, hq, hst⟩ := exists_left_int_quasi_inv ht
  refine le_bot_iff.1 ((inf_le_inf_left X ?_).trans (inf_comap_scalar_bot_eq_bot A ℓ hq hX).le)
  rw [← hst, ← subspace_pullback_pullback_eq_mul]
  exact subspace_pullback_mono t bot_le

private theorem rel_map_eq_of_mulVec_injective {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec)
    {X Y : (A.pl ℓ).T.toSubspaceSystem.Sub ι} (hX : X ∈ (A.pl ℓ).T.C ι) (hY : Y ∈ (A.pl ℓ).T.C ι) :
    (A.pl ℓ).T.rel (X.map t) (Y.map t) = (A.pl ℓ).T.rel X Y :=
  (A.pl ℓ).T.rel_matrix_map_of_inf_kernel_bot t (inf_comap_inj_bot_eq_bot A ℓ ht (((A.pl ℓ).T.C ι).sup_mem hX hY))

variable [DecidableEq ι]
private theorem mulVec_injective_of_int_det_ne_zero {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : Function.Injective p.mulVec := by
  intro v w h
  by_contra hvw
  refine hp (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v - w, sub_ne_zero.2 hvw, ?_⟩)
  rw [Matrix.mulVec_sub, h, sub_self]


private theorem rel_o_unit_map_scalar_eq_padicVal {q : ℤ} (hq : q ≠ 0) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow Unit)
    (((A.pl ℓ).T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ))) = (padicValInt ℓ q : ℕ) := by
  rw [A.local_scalar_map_eq_valuation_shift ℓ _ (base_pow_mem_closed _) q hq, rel_o_pow_cutoff_eq_mul_card _ (Nat.cast_nonneg _)]
  simp

private theorem pow_map_diag_update_eq_inf_comap {R : Type} [CommRing R] {M : SubspaceSystem.{0} R} (U : M.Sub Unit) (i : ι)
    (q : R) :
    (pow ι U).map (Matrix.diagonal (Function.update 1 i q)) =
      pow ι U ⊓ ((pow Unit U).map (q • (1 : Matrix Unit Unit R))).pullbackTensorValuation (coordinateSelectorMatrix R fun _ => i) := by
  have hd : ∀ x : ι → M.W, generated_subspace_action M.W (Matrix.diagonal (Function.update 1 i q)) x =
      fun k => Function.update (1 : ι → R) i q k • x k := fun x => funext fun k => by
    simp [generated_subspace_action_apply, Matrix.diagonal_apply, ite_smul]
  refine subspace_eq_of_mem_iff fun y => ⟨?_, fun ⟨hy, u, hu, e⟩ => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨matrix_map_pow_le _ U ⟨x, hx, rfl⟩, fun _ => x i, mem_subspace_coordinate_power.2 fun _ => mem_subspace_coordinate_power.1 hx i, ?_⟩
    funext; simp [generated_subspace_action_smul_apply, selector_matrix_action_apply, hd]
  · refine ⟨Function.update y i (u ()), mem_subspace_coordinate_power.2 fun k => ?_, funext fun k => ?_⟩
    · by_cases hk : k = i
      · subst hk; simpa using mem_subspace_coordinate_power.1 hu ()
      · simpa [hk] using mem_subspace_coordinate_power.1 hy k
    · by_cases hk : k = i
      · subst hk; simpa [hd, generated_subspace_action_smul_apply, selector_matrix_action_apply] using congrFun e ()
      · simp [hd, hk]

/-- The local index of a nonsingular integer matrix on the base lattice equals the p-adic valuation of its determinant. -/
private theorem rel_o_pow_map_eq_padicVal_det {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) =
      (padicValInt ℓ p.det : ℕ) := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  let f (a : Matrix ι ι ℤ) := (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map a)
  have split (a b : Matrix ι ι ℤ) (ha : a.det ≠ 0) : f (a * b) = f a + f b := by
    simp only [f]
    rw [← subspace_map_map_eq_mul, (A.pl ℓ).T.rel_add (subspace_map_mono a (matrix_map_pow_le b _)) (matrix_map_pow_le a _),
      rel_map_eq_of_mulVec_injective A ℓ (mulVec_injective_of_int_det_ne_zero ha) (base_pow_mem_closed _)
        ((A.pl ℓ).T.map_mem_closed b _ (base_pow_mem_closed _))]
  refine int_matrix_det_ne_zero_induction (fun a => f a = (padicValInt ℓ a.det : ℕ)) ?_ (fun i q hq => ?_)
    (fun i j c hij => ?_) (fun a b ha hb hExpLogEquality hSecondWitness => ?_) (fun c a hc ha hCancelScalar hCancelScaledProp => ?_) hp
  · simp [f, (A.pl ℓ).T.rel_eq_zero_of_le]
  · simp only [f]
    rw [pow_map_diag_update_eq_inf_comap, (A.pl ℓ).T.rel_eq_rel_inf_right, ← (A.pl ℓ).T.rel_matrix_map_eq_comap,
      Sub.matrix_map_pow_of_right_inverse (selector_mul_transpose_of_injective fun _ _ _ => Subsingleton.elim _ _), rel_o_unit_map_scalar_eq_padicVal A ℓ hq]
    simp [Matrix.det_diagonal, Finset.prod_update_of_mem]
  · have e : Matrix.transvection i j c * Matrix.transvection i j (-c) = 1 := by
      simp [Matrix.transvection_mul_transvection_same, hij]
    simp [f, Sub.matrix_map_pow_of_right_inverse e, (A.pl ℓ).T.rel_eq_zero_of_le, Matrix.det_transvection_of_ne i j hij]
  · rw [split a b ha, hExpLogEquality, hSecondWitness, Matrix.det_mul, padicValInt.mul ha hb, Nat.cast_add]
  · have h1 : (c • (1 : Matrix ι ι ℤ)).det ≠ 0 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]; exact pow_ne_zero _ hc
    rw [← Matrix.one_mul a, ← Matrix.smul_mul, split _ _ h1, hCancelScalar, Matrix.det_mul,
      padicValInt.mul h1 ha, Nat.cast_add] at hCancelScaledProp
    exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top _)).1 hCancelScaledProp

end Shukta.LocalMatrixDefect
end LocalMatrixDefectCopy
namespace ShuktaAnalysis.Field
open Shukta

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

/-- Bundles compatible prime selectors, complementary blocks, residue cardinality, the prime-local model, and an equivariant action. -/
structure UnramifiedPrimeBlockData (P : Nat.Primes) (𝔓 : Ideal (𝓞 L)) where
  ε : ℕ → 𝓞 L
  hε : IsPadicIdempotentSequence P ε
  idempotent_sub_one_mem_prime_pow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N
  hε0 : ∀ (N : ℕ) (otherPrimeIdeal : Ideal (𝓞 L)), otherPrimeIdeal.IsPrime → ((P : ℕ) : 𝓞 L) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → ε N ∈ otherPrimeIdeal ^ N
  u' : ∀ (κ : Type) [Fintype κ], (h.A.pl P).T.Sub (κ × h.D)
  hu' : IsIdempotentImageFamily (h.A.pl P).T h.ω (fun N ↦ 1 - ε N) u'
  hcard : Nat.card (𝓞 L ⧸ 𝔓) = (P : ℕ) ^ idealNormPrimeLog L P 𝔓
  primeBlockModel : PrimeBlockValuationModel (h.A.pl P).T h.ω P 𝔓 (idealNormPrimeLog L P 𝔓)
  hu : IsIdempotentImageFamily (h.A.pl P).T h.ω ε primeBlockModel.B.u
  a : primeBlockModel.T'.SubspaceSystemAction (finiteRenamingGroup RichIndex)
  ha : ∀ (g : finiteRenamingGroup RichIndex) {κ : Type} [Fintype κ], ∀ S ∈ primeBlockModel.T'.C κ,
    primeBlockModel.J κ (a.app g S) = (h.A.localSubspaceAction P).app g (primeBlockModel.J κ S)

theorem UnramifiedPrimeBlockData.nonempty_of_construction {P : Nat.Primes} (hP : IsDiscriminantCoprimePrime L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (hPrimeSupportCondition : ((P : ℕ) : 𝓞 L) ∈ 𝔓) : Nonempty (h.UnramifiedPrimeBlockData P 𝔓) := by
  obtain ⟨ε, hε, idempotent_sub_one_mem_prime_pow, hε0⟩ := exists_unramified_idempotent_sequence hP 𝔓 hPrimeSupportCondition
  obtain ⟨val, rayClassCharacterData, hNormalizedValuationAtPrime⟩ := exists_unramified_prime_order hP 𝔓 hPrimeSupportCondition
  obtain ⟨hf, hcard⟩ := residue_degree_pos_and_card_eq (L := L) 𝔓 hPrimeSupportCondition
  obtain ⟨u, hu⟩ := exists_local_idempotent_images (h.A.pl P).T h.ω (h.A.has_prime_shift_action P) hε
  obtain ⟨u', hu'⟩ := exists_local_idempotent_images (h.A.pl P).T h.ω (h.A.has_prime_shift_action P) (padic_idempotent_sequence_complement hε)
  obtain ⟨M⟩ := exists_rescaled_block_digit_model (h.A.pl P).T h.ω _ hf
  obtain ⟨B, rfl⟩ := exists_complementary_integral_blocks (h.A.has_prime_shift_action P) hε 𝔓 val rayClassCharacterData hNormalizedValuationAtPrime idempotent_sub_one_mem_prime_pow hε0 hu
    _ hf hcard (fun p hp ↦ Shukta.LocalMatrixDefect.rel_o_pow_map_eq_padicVal_det h.A P hp)
  obtain ⟨a, ha⟩ := exists_compatible_closed_block_action (h.A.has_prime_shift_action P) hε ⟨hf, M, B⟩ hu (h.A.localSubspaceAction P)
  exact ⟨⟨ε, hε, idempotent_sub_one_mem_prime_pow, hε0, u', hu', hcard, ⟨⟨hf, M, B⟩, val, rayClassCharacterData, hNormalizedValuationAtPrime⟩, hu, a, ha⟩⟩

end Ext

end ShuktaAnalysis.Field
end
noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ShuktaAnalysis.Field
open Shukta

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

def reduceNumberFieldSubspace {P} (ι : 𝓞 L →+* primeFieldAlgClosure P) (S : h.W.M.Sub κ) : (h.A.res P).M.Sub κ :=
  (h.A.red P (h.e κ S)).map (blockResidueEvaluationMatrix h.ω ι κ)

variable {P} (ι : 𝓞 L →+* primeFieldAlgClosure P)

theorem ext_reduction_preserves_direct_sum (hP : IsDiscriminantCoprimePrime L P) (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.reduceNumberFieldSubspace ι (S.degree_direct_sum_of_generated S') = (h.reduceNumberFieldSubspace ι S).degree_direct_sum_of_generated (h.reduceNumberFieldSubspace ι S') :=
  h.reduction_preserves_direct_sum P hP ι S S'

theorem ext_unramified_reduction_map_le (hP : IsDiscriminantCoprimePrime L P) (t : Matrix κ' κ (𝓞 L)) S :
    (h.reduceNumberFieldSubspace ι S).map (t.map ι) ≤ h.reduceNumberFieldSubspace ι (S.map (toF t)) :=
  h.reduction_map_le_and_defect_le P hP ι t S

end Ext

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

variable {P} (ι : 𝓞 L →+* primeFieldAlgClosure P)

/-- The reduced coefficient-ring matrix times residue evaluation equals residue evaluation times the reduced restriction-of-scalars matrix. -/
theorem residue_matrix_mul_eval_eq (t : Matrix κ' κ (𝓞 L)) :
    t.map ι * blockResidueEvaluationMatrix h.ω ι κ = blockResidueEvaluationMatrix h.ω ι κ' * (restrictScalarsMatrix h.ω t).map (Int.castRingHom (primeFieldAlgClosure P)) := by
  ext k' ⟨i, c⟩
  simp only [Matrix.mul_apply, Matrix.map_apply, blockResidueEvaluationMatrix, restrictScalarsMatrix, Fintype.sum_prod_type, mul_ite, mul_zero, ite_mul, zero_mul]
  simpa using (by
    rw [← map_mul]
    conv_lhs => rw [← h.ω.sum_repr (t k' i * h.ω c)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm])

theorem ext_reduction_monotone {S S' : h.W.M.Sub κ} (hS : S ≤ S') : h.reduceNumberFieldSubspace ι S ≤ h.reduceNumberFieldSubspace ι S' :=
  SubspaceSystem.Sub.subspace_map_mono _ ((h.A.red P).mono (OrderHomClass.mono (h.e κ) hS))

theorem ext_reduction_unit_top : h.reduceNumberFieldSubspace ι (⊤ : h.W.M.Sub Unit) = ⊤ := by
  unfold reduceNumberFieldSubspace
  rw [map_top (h.e Unit), ArithmeticShukta.red_top_eq_top]
  refine top_unique ?_
  let s : Matrix (Unit × h.D) Unit (primeFieldAlgClosure P) := fun p _ ↦ ((h.ω.repr (1 : 𝓞 L) p.2 : ℤ) : primeFieldAlgClosure P)
  have hs : blockResidueEvaluationMatrix h.ω ι Unit * s = 1 := by
    ext ⟨⟩ ⟨⟩
    have h1 := congrArg ι (h.ω.sum_repr (1 : 𝓞 L))
    rw [map_sum, ι.map_one] at h1
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [blockResidueEvaluationMatrix, Finset.univ_unique, Finset.sum_singleton, Matrix.one_apply_eq, ↓reduceIte]
    rw [← h1]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  calc (⊤ : (h.A.res P).M.Sub Unit) = (⊤ : (h.A.res P).M.Sub Unit).map (blockResidueEvaluationMatrix h.ω ι Unit * s) := by
        simp_all
    _ = ((⊤ : (h.A.res P).M.Sub Unit).map s).map (blockResidueEvaluationMatrix h.ω ι Unit) := (SubspaceSystem.Sub.subspace_map_map_eq_mul _ _ _).symm
    _ ≤ (⊤ : (h.A.res P).M.Sub (Unit × h.D)).map (blockResidueEvaluationMatrix h.ω ι Unit) := SubspaceSystem.Sub.subspace_map_mono _ le_top

/-- Reduction of an intersection with a matrix pullback lies in the intersection of the reduced subspace with the reduced matrix pullback. -/
theorem ext_reduction_inf_comap_le (t : Matrix κ' κ (𝓞 L)) S S' :
    h.reduceNumberFieldSubspace ι (S ⊓ S'.pullbackTensorValuation (toF t)) ≤ h.reduceNumberFieldSubspace ι S ⊓ (h.reduceNumberFieldSubspace ι S').pullbackTensorValuation (t.map ι) := by
  have ext_reduced_matrix_image_le S : (h.reduceNumberFieldSubspace ι S).map (t.map ι) ≤ h.reduceNumberFieldSubspace ι (S.map (toF t)) := by
    unfold reduceNumberFieldSubspace
    rw [SubspaceSystem.Sub.subspace_map_map_eq_mul, residue_matrix_mul_eval_eq, ← SubspaceSystem.Sub.subspace_map_map_eq_mul]
    refine SubspaceSystem.Sub.subspace_map_mono _ (le_trans (h.A.reduction_map_le_and_defect_le P (restrictScalarsMatrix h.ω t) (h.e κ S)).1 ((h.A.red P).mono ?_))
    rw [h.e_map, restrict_scalars_matrix_integral_cast h.ω h.b h.b_eq]
  refine le_inf (h.ext_reduction_monotone ι inf_le_left) ?_
  rw [← SubspaceSystem.Sub.subspace_map_le_iff_le_pullback]
  exact le_trans (ext_reduced_matrix_image_le _) (h.ext_reduction_monotone ι (SubspaceSystem.Sub.subspace_map_le_iff_le_pullback.2 inf_le_right))

end Ext

end ShuktaAnalysis.Field
end
open NumberField

namespace ShuktaAnalysis.Field

variable {L : Type*} [Field L] [NumberField L] (P : ℕ) [hP : Fact P.Prime]

/-- The kernel of a residue homomorphism into the algebraic closure of the prime field is maximal and lies over the rational prime. -/
theorem residue_kernel_maximal_lies_over (ι : 𝓞 L →+* AlgebraicClosure (ZMod P)) :
    (RingHom.ker ι).IsMaximal ∧ (RingHom.ker ι).LiesOver (Ideal.span {(P : ℤ)}) := by
  have hRationalPrimeMemResidueKernel : ((P : ℤ) : 𝓞 L) ∈ RingHom.ker ι := by
    simp
  refine ⟨(RingHom.ker_isPrime ι).isMaximal (by
    intro h
    rw [h, Ideal.mem_bot] at hRationalPrimeMemResidueKernel
    exact hP.out.ne_zero (by simp_all)), ⟨?_⟩⟩
  ext m
  rw [Ideal.under, Ideal.mem_comap, RingHom.mem_ker, eq_intCast, map_intCast,
    CharP.intCast_eq_zero_iff (AlgebraicClosure (ZMod P)) P, Ideal.mem_span_singleton]

/-- A maximal ideal containing the rational prime is the kernel of a map to the algebraic closure of the prime field. -/
theorem exists_residue_hom_with_kernel (𝔓 : Ideal (𝓞 L)) [𝔓.IsMaximal] (hPrimeSupportCondition : (P : 𝓞 L) ∈ 𝔓) :
    ∃ ι : 𝓞 L →+* AlgebraicClosure (ZMod P), RingHom.ker ι = 𝔓 := by
  let := Ideal.Quotient.field 𝔓
  have := (CharP.charP_iff_prime_eq_zero hP.out).2 <| by
    rw [← map_natCast (Ideal.Quotient.mk 𝔓), Ideal.Quotient.eq_zero_iff_mem]
    simp_all
  let := ZMod.algebra (𝓞 L ⧸ 𝔓) P
  let g := IsAlgClosed.lift (M := AlgebraicClosure (ZMod P)) (R := ZMod P) (S := 𝓞 L ⧸ 𝔓)
  refine ⟨(g : 𝓞 L ⧸ 𝔓 →+* AlgebraicClosure (ZMod P)).comp (Ideal.Quotient.mk 𝔓), ?_⟩
  rw [RingHom.ker_comp_of_injective _ (g : 𝓞 L ⧸ 𝔓 →+* AlgebraicClosure (ZMod P)).injective,
    Ideal.mk_ker]

private lemma card_residue_quotient_eq_pow_inertia (ι₀ : 𝓞 L →+* AlgebraicClosure (ZMod P)) :
    Nat.card (𝓞 L ⧸ RingHom.ker ι₀) = P ^ (RingHom.ker ι₀).inertiaDeg ℤ := by
  have := (residue_kernel_maximal_lies_over P ι₀).2
  have := RingHom.ker_isPrime ι₀
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, ← Ideal.natAbs_pow_inertiaDeg (P : ℤ),
    Int.natAbs_natCast]

private lemma inertia_degree_le_of_frob_fixed (ι₀ : 𝓞 L →+* AlgebraicClosure (ZMod P)) {d} (hd : d ≠ 0)
    (h : ∀ x, ι₀ x ^ P ^ d = ι₀ x) : (RingHom.ker ι₀).inertiaDeg ℤ ≤ d := by
  classical
  have hP1 := hP.out.one_lt
  let q : Polynomial (AlgebraicClosure (ZMod P)) := Polynomial.X ^ P ^ d - Polynomial.X
  have hScalarSignOrAnnihilation : q ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero _ hd hP1
  have hcard : Nat.card ι₀.range ≤ P ^ d := by
    rw [← FiniteField.X_pow_card_pow_sub_X_natDegree_eq (AlgebraicClosure (ZMod P)) hd hP1]
    calc Nat.card (ι₀.range : Set (AlgebraicClosure (ZMod P)))
        ≤ Nat.card (q.roots.toFinset : Set (AlgebraicClosure (ZMod P))) :=
          Nat.card_mono (Finset.finite_toSet _) (by
    rintro _ ⟨x, rfl⟩
    simp [q, Polynomial.mem_roots hScalarSignOrAnnihilation, h x])
      _ = q.roots.toFinset.card := Nat.card_coe_set_eq _ |>.trans (Set.ncard_coe_finset _)
      _ ≤ q.roots.card := Multiset.toFinset_card_le _
      _ ≤ q.natDegree := Polynomial.card_roots' q
  rw [← Nat.card_congr (RingHom.quotientKerEquivRange ι₀).toEquiv, card_residue_quotient_eq_pow_inertia] at hcard
  exact (Nat.pow_le_pow_iff_right hP1).1 hcard

/-- Frobenius iterates of a residue map are distinct for exponents smaller than the inertia degree of its kernel. -/
theorem iterate_frobenius_residue_injective (ι₀ : 𝓞 L →+* AlgebraicClosure (ZMod P)) :
    Function.Injective (fun i : Fin ((RingHom.ker ι₀).inertiaDeg ℤ) ↦
      (iterateFrobenius (AlgebraicClosure (ZMod P)) P i).comp ι₀) := by
  have key : ∀ a b : ℕ, a < b → b < (RingHom.ker ι₀).inertiaDeg ℤ →
      (iterateFrobenius (AlgebraicClosure (ZMod P)) P a).comp ι₀ =
        (iterateFrobenius (AlgebraicClosure (ZMod P)) P b).comp ι₀ → False := by
    intro a b hab hb heq
    have := inertia_degree_le_of_frob_fixed P ι₀ (Nat.sub_ne_zero_of_lt hab) (fun x ↦ by
      have hx := RingHom.congr_fun heq x
      simp [RingHom.comp_apply, iterateFrobenius_def] at hx
      apply (iterateFrobenius (AlgebraicClosure (ZMod P)) P a).injective
      rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add,
        Nat.sub_add_cancel hab.le, hx])
    omega
  intro i j hij
  grind

/-- All residue homomorphisms with a given kernel are precisely the Frobenius iterates with exponent below its inertia degree. -/
theorem residue_homs_same_kernel_eq_frob_orbit (ι₀ : 𝓞 L →+* AlgebraicClosure (ZMod P)) :
    {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) | RingHom.ker ι = RingHom.ker ι₀} =
      Set.range (fun i : Fin ((RingHom.ker ι₀).inertiaDeg ℤ) ↦
        (iterateFrobenius (AlgebraicClosure (ZMod P)) P i).comp ι₀) := by
  set 𝔓 := RingHom.ker ι₀
  have := (residue_kernel_maximal_lies_over P ι₀).1
  have hPrimeCastMemResidueIdeal : (P : 𝓞 L) ∈ 𝔓 := by
    aesop
  have := (CharP.charP_iff_prime_eq_zero hP.out).2 <| by
    rw [← map_natCast (Ideal.Quotient.mk 𝔓), Ideal.Quotient.eq_zero_iff_mem]
    simp_all
  let := ZMod.algebra (𝓞 L ⧸ 𝔓) P
  have hrank : Module.finrank (ZMod P) (𝓞 L ⧸ 𝔓) = 𝔓.inertiaDeg ℤ := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod P) (V := 𝓞 L ⧸ 𝔓)
    rw [card_residue_quotient_eq_pow_inertia, Nat.card_zmod] at h
    exact (Nat.pow_right_injective hP.out.two_le h).symm
  let φ : {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) | RingHom.ker ι = 𝔓} →
      (𝓞 L ⧸ 𝔓) →ₐ[ZMod P] AlgebraicClosure (ZMod P) := fun ι ↦
    { Ideal.Quotient.lift 𝔓 ι.1 (fun a ha ↦ by rw [← RingHom.mem_ker, ι.2]
                                               simp_all) with
      commutes' := fun r ↦ RingHom.congr_fun
        (Subsingleton.elim ((Ideal.Quotient.lift 𝔓 ι.1 (fun a ha ↦ by
          rw [← RingHom.mem_ker, ι.2]
          simp_all)).comp (algebraMap (ZMod P) (𝓞 L ⧸ 𝔓)))
          (algebraMap (ZMod P) (AlgebraicClosure (ZMod P)))) r }
  have hφ : Function.Injective φ := by
    intro ι ι' h
    ext x
    exact congrArg (· (Ideal.Quotient.mk 𝔓 x)) h
  have hfin :=
    Finite.of_injective φ hφ
  symm
  refine Set.eq_of_subset_of_ncard_le (by
    rintro _ ⟨i, rfl⟩
    aesop) ?_ (Set.toFinite _)
  rw [Set.ncard_range_of_injective (iterate_frobenius_residue_injective P ι₀), Nat.card_fin,
    ← Nat.card_coe_set_eq, ← hrank]
  exact (Nat.card_le_card_of_injective φ hφ).trans (card_algHom_le_finrank _ _ _)

private lemma card_residue_maps_with_kernel (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] [𝔓.LiesOver (Ideal.span {(P : ℤ)})] :
    Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // RingHom.ker ι = 𝔓} = 𝔓.inertiaDeg ℤ := by
  have hPrimeCastMemResidueIdeal : ((P : ℤ) : 𝓞 L) ∈ 𝔓 := by
    have h : (P : ℤ) ∈ 𝔓.under ℤ := by
      rw [← Ideal.over_def 𝔓 (Ideal.span {(P : ℤ)})]
      simp
    simp_all
  have hSideCondition : 𝔓 ≠ ⊥ := by
    rintro rfl
    exact hP.out.ne_zero (by simp_all)
  have := Ideal.IsPrime.isMaximal inferInstance hSideCondition
  obtain ⟨ι₀, rfl⟩ := exists_residue_hom_with_kernel P 𝔓 (by simp_all)
  change Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) | RingHom.ker ι = RingHom.ker ι₀} = _
  rw [residue_homs_same_kernel_eq_frob_orbit, Nat.card_range_of_injective (iterate_frobenius_residue_injective P ι₀),
    Nat.card_fin]

/-- At a discriminant-coprime prime, the number of residue homomorphisms equals the degree of the number field. -/
theorem card_residue_homs_eq_finrank (hdisc : ¬ (P : ℤ) ∣ discr L) :
    Nat.card (𝓞 L →+* AlgebraicClosure (ZMod P)) = Module.finrank ℚ L := by
  let g : (𝓞 L →+* AlgebraicClosure (ZMod P)) → (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) :=
    fun ι ↦ ⟨RingHom.ker ι, RingHom.ker_isPrime ι, (residue_kernel_maximal_lies_over P ι).2⟩
  have hFiberCardOrComparison : ∀ q, {ι // g ι = q} ≃
      {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // RingHom.ker ι = q.1} :=
    fun q ↦ Equiv.subtypeEquivRight fun ι ↦ Subtype.ext_iff
  have : ∀ q, Finite {ι // g ι = q} := fun q ↦ by
    refine Nat.finite_of_card_ne_zero ?_
    rw [Nat.card_congr (hFiberCardOrComparison q), card_residue_maps_with_kernel]
    exact (Ideal.inertiaDeg_pos q.1 ℤ).ne'
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv g), Nat.card_sigma, ← RingOfIntegers.rank,
    ← Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(P : ℤ)}) (𝓞 L)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have := ((not_dvd_discr_iff_forall_mem L (𝓞 L) (Nat.prime_iff_prime_int.mp hP.out)).1 hdisc) q.1 inferInstance <| by
    have h : (P : ℤ) ∈ q.1.under ℤ := by
      rw [← Ideal.over_def q.1 (Ideal.span {(P : ℤ)})]
      simp
    simp_all
  rw [Ideal.ramificationIdx_eq_one q.1 ℤ, one_mul, ← card_residue_maps_with_kernel P q.1]
  exact Nat.card_congr (hFiberCardOrComparison q)

/-- At an unramified rational prime, the residue homomorphisms give linearly independent evaluation vectors on an integral basis. -/
theorem residue_basis_evaluations_independent (hdisc : ¬ (P : ℤ) ∣ discr L) {κ : Type*} (ω : Module.Basis κ ℤ (𝓞 L)) :
    LinearIndependent (AlgebraicClosure (ZMod P))
      (fun ι : 𝓞 L →+* AlgebraicClosure (ZMod P) ↦ fun j ↦ ι (ω j)) := by
  have h1 : LinearIndependent (AlgebraicClosure (ZMod P))
      (fun ι : 𝓞 L →+* AlgebraicClosure (ZMod P) ↦ (ι : 𝓞 L → AlgebraicClosure (ZMod P))) :=
    (linearIndependent_monoidHom (𝓞 L) (AlgebraicClosure (ZMod P))).comp
      (fun ι : 𝓞 L →+* AlgebraicClosure (ZMod P) ↦ (ι : 𝓞 L →* AlgebraicClosure (ZMod P)))
      (fun a b h ↦ RingHom.ext fun x ↦ DFunLike.congr_fun h x)
  let T : (κ → AlgebraicClosure (ZMod P)) →ₗ[AlgebraicClosure (ZMod P)]
      (𝓞 L → AlgebraicClosure (ZMod P)) :=
    { toFun := fun v x ↦ (ω.repr x).sum fun j c ↦ (c : AlgebraicClosure (ZMod P)) * v j
      map_add' := fun v w ↦ by ext x
                               simp [mul_add]
      map_smul' := fun a v ↦ by ext x
                                simp [Finsupp.mul_sum, mul_left_comm] }
  refine LinearIndependent.of_comp T ?_
  convert h1 with ι
  ext x
  conv_rhs => rw [← ω.linearCombination_repr x]
  simp [Finsupp.linearCombination_apply, Finsupp.sum, T]

/-- An automorphism acts by the prime power map on residue values exactly when it is arithmetic Frobenius at the kernel. -/
theorem residue_frob_iff_is_arith_frob (ι : 𝓞 L →+* AlgebraicClosure (ZMod P)) (σ : Gal(L/ℚ)) :
    (∀ x : 𝓞 L, ι (σ • x) = ι x ^ P) ↔ IsArithFrobAt ℤ σ (RingHom.ker ι) := by
  have card_int_prime_quotient : Nat.card (ℤ ⧸ Ideal.span {(P : ℤ)}) = P := by
    rw [Nat.card_congr (Int.quotientSpanNatEquivZMod P).toEquiv, Nat.card_zmod]
  have h := (residue_kernel_maximal_lies_over P ι).2
  have hc : Nat.card (ℤ ⧸ (RingHom.ker ι).under ℤ) = P := by
    rw [← h.over, card_int_prime_quotient]
  simp [AlgHom.IsArithFrobAt, hc, RingHom.mem_ker, map_sub, map_pow, MulSemiringAction.toAlgHom_apply, sub_eq_zero]

/-- For a Galois field at an unramified prime, each residue homomorphism determines a unique automorphism lifting prime-power Frobenius. -/
theorem exists_unique_residue_frobenius [IsGalois ℚ L] (hdisc : ¬ (P : ℤ) ∣ discr L)
    (ι : 𝓞 L →+* AlgebraicClosure (ZMod P)) :
    ∃! σ : Gal(L/ℚ), ∀ x : 𝓞 L, ι (σ • x) = ι x ^ P := by
  have hp := Nat.prime_iff_prime_int.mp hP.out
  have := RingHom.ker_isPrime ι
  have : Finite (𝓞 L ⧸ RingHom.ker ι) := Nat.finite_of_card_ne_zero <| by
    rw [card_residue_quotient_eq_pow_inertia]
    aesop
  have hmem : ((P : ℤ) : 𝓞 L) ∈ RingHom.ker ι := by
    simp
  have :=
    (not_dvd_discr_iff_forall_mem L (𝓞 L) hp).1 hdisc _ inferInstance hmem
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(L/ℚ) (RingHom.ker ι)
  refine ⟨σ, (residue_frob_iff_is_arith_frob P ι σ).2 hσ, fun τ hτ ↦ ?_⟩
  have := IsGaloisGroup.faithful (G := Gal(L/ℚ)) (A := ℤ) (B := 𝓞 L)
  exact eq_of_smul_eq_smul fun x ↦ by simpa using DFunLike.congr_fun (AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt ((residue_frob_iff_is_arith_frob P ι τ).1 hτ) hσ (fun x hx ↦
    mem_nonZeroDivisors_of_ne_zero fun h ↦ hx (h ▸ (RingHom.ker ι).zero_mem))) x

/-- A prime of inertia degree one above an unramified rational prime has prime-power quotients generated by integers with the expected kernel. -/
theorem int_map_prime_power_quotient (hdisc : ¬ (P : ℤ) ∣ discr L) (𝔓 : Ideal (𝓞 L)) [𝔓.IsMaximal]
    [𝔓.LiesOver (Ideal.span {(P : ℤ)})] (hf : 𝔓.inertiaDeg ℤ = 1) (n : ℕ) :
    Function.Surjective (algebraMap ℤ (𝓞 L ⧸ 𝔓 ^ n)) ∧
      RingHom.ker (algebraMap ℤ (𝓞 L ⧸ 𝔓 ^ n)) = Ideal.span {(P : ℤ) ^ n} := by
  classical
  have hp := Nat.prime_iff_prime_int.mp hP.out
  have hSpanningFamily : Ideal.span {(P : ℤ)} ≠ ⊥ := by
    aesop
  have hPrimeCastMemResidueIdeal : ((P : ℤ) : 𝓞 L) ∈ 𝔓 := by
    have h : (P : ℤ) ∈ 𝔓.under ℤ := by
      rw [← Ideal.over_def 𝔓 (Ideal.span {(P : ℤ)})]
      simp
    simp_all
  have hSideCondition : 𝔓 ≠ ⊥ := by
    aesop
  have :=
    (not_dvd_discr_iff_forall_mem L (𝓞 L) hp).1 hdisc 𝔓 inferInstance hPrimeCastMemResidueIdeal
  have he : (Ideal.span {(P : ℤ)}).ramificationIdx' 𝔓 = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ 𝔓 hSpanningFamily, Ideal.ramificationIdx_eq_one 𝔓 ℤ]
  have statusFlagWeight :=
    (Ideal.prime_of_isPrime hSpanningFamily ((Ideal.span_singleton_prime hp.ne_zero).2 hp)).irreducible
  have hw := (Ideal.prime_of_isPrime hSideCondition inferInstance).irreducible
  have hmem : ∀ m : ℤ, (m : 𝓞 L) ∈ 𝔓 ^ n ↔ (P : ℤ) ^ n ∣ m := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    have key := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul (by rwa [Ne, Ideal.span_singleton_eq_bot]) statusFlagWeight hw hSideCondition
    rw [he, Nat.cast_one, one_mul, Ideal.map_span, Set.image_singleton, eq_intCast] at key
    rw [← Ideal.dvd_span_singleton, pow_dvd_iff_le_emultiplicity, key,
      ← pow_dvd_iff_le_emultiplicity, Ideal.span_singleton_pow, Ideal.dvd_span_singleton,
      Ideal.mem_span_singleton]
  have hKernelCondition : RingHom.ker (algebraMap ℤ (𝓞 L ⧸ 𝔓 ^ n)) = Ideal.span {(P : ℤ) ^ n} := by
    ext m
    rw [RingHom.mem_ker, eq_intCast, ← map_intCast (Ideal.Quotient.mk (𝔓 ^ n)),
      Ideal.Quotient.eq_zero_iff_mem, hmem, Ideal.mem_span_singleton]
  refine ⟨?_, hKernelCondition⟩
  have hcard : Nat.card (𝓞 L ⧸ 𝔓 ^ n) = P ^ n := by
    have := Ideal.natAbs_pow_inertiaDeg (P : ℤ) 𝔓
    rw [hf, pow_one, Int.natAbs_natCast] at this
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, map_pow, ← this]
  have hCardinalityLowerBoundOrEq : Nat.card (ℤ ⧸ RingHom.ker (algebraMap ℤ (𝓞 L ⧸ 𝔓 ^ n))) = P ^ n := by
    rw [hKernelCondition, ← Nat.cast_pow, Nat.card_congr (Int.quotientSpanNatEquivZMod (P ^ n)).toEquiv,
      Nat.card_zmod]
  intro y
  obtain ⟨x, rfl⟩ := ((RingHom.kerLift_injective (algebraMap ℤ (𝓞 L ⧸ 𝔓 ^ n))).bijective_of_nat_card_le
    (by simp_all)).2 y
  obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp

end ShuktaAnalysis.Field
noncomputable section
open scoped BigOperators NumberField ENNReal Kronecker
namespace ShuktaAnalysis.Field
open Shukta

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

variable {P : Nat.Primes}

/-- Block residue evaluation intertwines a restricted integral matrix with its entrywise reduction. -/
theorem block_residue_eval_mul_restrict_scalars (ι : 𝓞 L →+* primeFieldAlgClosure P) (t : Matrix κ' κ (𝓞 L)) :
    t.map ι * blockResidueEvaluationMatrix h.ω ι κ = blockResidueEvaluationMatrix h.ω ι κ' * (restrictScalarsMatrix h.ω t).map (Int.castRingHom (primeFieldAlgClosure P)) := by
  ext k' ⟨i, c⟩
  simp only [Matrix.mul_apply, Matrix.map_apply, blockResidueEvaluationMatrix, restrictScalarsMatrix, Fintype.sum_prod_type, mul_ite, mul_zero, zero_mul, eq_intCast]
  simpa using (by
    rw [← map_mul]
    conv_lhs => rw [← h.ω.sum_repr (t k' i * h.ω c)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm])

theorem block_residue_eval_mul_scalar (ι : 𝓞 L →+* primeFieldAlgClosure P) (a : 𝓞 L) :
    blockResidueEvaluationMatrix h.ω ι κ * (restrictScalarsMatrix h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (primeFieldAlgClosure P)) =
      ι a • blockResidueEvaluationMatrix h.ω ι κ := by
  rw [← block_residue_eval_mul_restrict_scalars]
  have : (a • (1 : Matrix κ κ (𝓞 L))).map ι = ι a • (1 : Matrix κ κ (primeFieldAlgClosure P)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  simp_all

/-- The reduction of a restricted number field subspace is stable under integral scalar multiplication. -/
theorem red_map_restricted_scalar_le (S : h.W.M.Sub κ) (a : 𝓞 L) :
    (h.A.red P (h.e κ S)).map ((restrictScalarsMatrix h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (primeFieldAlgClosure P))) ≤
      h.A.red P (h.e κ S) := by
  have subspace_map_scalar_matrix_le {R} [CommRing R] {M : SubspaceSystem R} {ι} [Fintype ι] [DecidableEq ι] (c : R) (A : M.Sub ι) : A.map (c • (1 : Matrix ι ι R)) ≤ A := by
    rintro _ ⟨x, hx, rfl⟩
    rw [generated_subspace_action_smul_apply, generated_subspace_action_one_apply]
    aesop
  refine le_trans (h.A.reduction_map_le_and_defect_le P (restrictScalarsMatrix h.ω (a • (1 : Matrix κ κ (𝓞 L)))) (h.e κ S)).1 ((h.A.red P).mono ?_)
  have e0 : castIntMatrix ℚ (restrictScalarsMatrix h.ω (a • (1 : Matrix κ κ (𝓞 L)))) = restrictScalarsMatrix h.b (toF (a • (1 : Matrix κ κ (𝓞 L)))) :=
    (restrict_scalars_matrix_integral_cast h.ω h.b h.b_eq _).symm
  rw [e0, ← h.e_map]
  refine OrderHomClass.mono (h.e κ) ?_
  have : toF (𝔽 := L) (a • (1 : Matrix κ κ (𝓞 L))) = (a : L) • (1 : Matrix κ κ L) := by
    ext i j
    by_cases hij : i = j <;> simp [toF, hij]
  rw [this]
  exact subspace_map_scalar_matrix_le _ _

/-- The image under a restricted integral matrix is stable under restricted scalar multiplication whenever the source is stable. -/
theorem restrict_scalars_map_scalar_stable {X : (h.A.res P).M.Sub (κ × h.D)}
    (hX : ∀ a : 𝓞 L, X.map ((restrictScalarsMatrix h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (primeFieldAlgClosure P))) ≤ X)
    t (a : 𝓞 L) :
    (X.map ((restrictScalarsMatrix h.ω t).map (Int.castRingHom (primeFieldAlgClosure P)))).map
        ((restrictScalarsMatrix h.ω (a • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (primeFieldAlgClosure P))) ≤
      X.map ((restrictScalarsMatrix h.ω t).map (Int.castRingHom (primeFieldAlgClosure P))) := by
  have hc : (restrictScalarsMatrix h.ω (a • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (primeFieldAlgClosure P)) *
      (restrictScalarsMatrix h.ω t).map (Int.castRingHom (primeFieldAlgClosure P)) =
      (restrictScalarsMatrix h.ω t).map (Int.castRingHom (primeFieldAlgClosure P)) *
        (restrictScalarsMatrix h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (primeFieldAlgClosure P)) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← restrict_scalars_matrix_mul, ← restrict_scalars_matrix_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one]
  rw [SubspaceSystem.Sub.subspace_map_map_eq_mul, hc, ← SubspaceSystem.Sub.subspace_map_map_eq_mul]
  exact SubspaceSystem.Sub.subspace_map_mono _ (hX a)

open Classical in
/-- At a discriminant-coprime prime, the matrix evaluating an integral basis at all residue homomorphisms has a two-sided inverse. -/
theorem exists_residue_eval_matrix_inverse (hP : IsDiscriminantCoprimePrime L P) (s : Finset (𝓞 L →+* primeFieldAlgClosure P)) (hs : ∀ ι, ι ∈ s) :
    ∃ W : Matrix h.D s (primeFieldAlgClosure P),
      (Matrix.of fun (ι : s) j ↦ ι.1 (h.ω j)) * W = 1 ∧ W * (Matrix.of fun (ι : s) j ↦ ι.1 (h.ω j)) = 1 := by
  have hli :=
    (residue_basis_evaluations_independent (L := L) (P : ℕ) hP h.ω).comp (fun ι : s ↦ ι.1) Subtype.val_injective
  have hcard : Fintype.card s = Fintype.card h.D := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.subtypeUnivEquiv hs),
      card_residue_homs_eq_finrank (L := L) (P : ℕ) hP, Module.finrank_eq_card_basis h.b]
  let eqv : h.D ≃ s := Fintype.equivOfCardEq hcard.symm
  let combinedValuation : Matrix s s (primeFieldAlgClosure P) := (Matrix.of fun (ι : s) j ↦ ι.1 (h.ω j)).submatrix id eqv.symm
  have hMatrixDetNeZero := (Matrix.isUnit_iff_isUnit_det combinedValuation).mp (by
    rw [← Matrix.linearIndependent_rows_iff_isUnit]
    exact hli.map' (LinearEquiv.funCongrLeft (primeFieldAlgClosure P) (primeFieldAlgClosure P) eqv.symm).toLinearMap (LinearEquiv.ker _))
  have hV : (Matrix.of fun (ι : s) j ↦ ι.1 (h.ω j)) = combinedValuation.submatrix id eqv := by
    aesop
  refine ⟨combinedValuation⁻¹.submatrix eqv id, ?_, ?_⟩
  · simp_all
  · rw [hV, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.nonsing_inv_mul _ hMatrixDetNeZero,
      Matrix.submatrix_one_equiv]

/-- For an integrally stable subspace, the sum of its residue evaluation ranks equals its rank in restricted coordinates. -/
theorem sum_residue_eval_ranks_eq (hP : IsDiscriminantCoprimePrime L P) (s : Finset (𝓞 L →+* primeFieldAlgClosure P)) (hs : ∀ ι, ι ∈ s)
    (Y : (h.A.res P).M.Sub (κ' × h.D))
    (hY : ∀ a : 𝓞 L, Y.map ((restrictScalarsMatrix h.ω (a • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (primeFieldAlgClosure P))) ≤ Y) :
    ∑ ι ∈ s, RankedSubspaceSystem.subspaceRank (M := (h.A.res P).M) (Y.map (blockResidueEvaluationMatrix h.ω ι κ')) = RankedSubspaceSystem.subspaceRank (M := (h.A.res P).M) Y := by
  classical
  obtain ⟨W, hVW, hWV⟩ := h.exists_residue_eval_matrix_inverse hP s hs
  let blockEvaluation : Matrix (κ' × s) (κ' × h.D) (primeFieldAlgClosure P) :=
    (1 : Matrix κ' κ' (primeFieldAlgClosure P)) ⊗ₖ (Matrix.of fun (ι : s) j ↦ ι.1 (h.ω j))
  let reverseMap : Matrix (κ' × h.D) (κ' × s) (primeFieldAlgClosure P) := (1 : Matrix κ' κ' (primeFieldAlgClosure P)) ⊗ₖ W
  have hBlockEvalLeftInverse : reverseMap * blockEvaluation = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hWV, Matrix.one_kronecker_one]
  have hCoordinateFormula : ∀ (p : κ' × s) q, blockEvaluation p q = blockResidueEvaluationMatrix h.ω p.2.1 κ' p.1 q := by
    rintro ⟨k, ι⟩ ⟨k'', j⟩
    by_cases hk : k = k'' <;> simp [blockEvaluation, blockResidueEvaluationMatrix, hk]
  have hlg : RankedSubspaceSystem.subspaceRank (M := (h.A.res P).M) (Y.map blockEvaluation) = RankedSubspaceSystem.subspaceRank (M := (h.A.res P).M) Y := by
    refine le_antisymm (RankedSubspaceSystem.subspace_rank_matrix_map_le _ _) ?_
    calc RankedSubspaceSystem.subspaceRank (M := (h.A.res P).M) Y = RankedSubspaceSystem.subspaceRank (M := (h.A.res P).M) ((Y.map blockEvaluation).map reverseMap) := by
          rw [SubspaceSystem.Sub.subspace_map_map_eq_mul, hBlockEvalLeftInverse, SubspaceSystem.Sub.subspace_map_one]
      _ ≤ _ := RankedSubspaceSystem.subspace_rank_matrix_map_le _ _
  have hResidueEvalInverseEntries : ∀ ι' ι : s, ∑ j, W j ι * ι'.1 (h.ω j) = if ι' = ι then 1 else 0 := by
    intro ι' ι
    simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using (congrFun (congrFun hVW ι') ι)
  have hpi : Y.map blockEvaluation = SubspaceSystem.Sub.indexedSubspaceProduct fun ι : s ↦ Y.map (blockResidueEvaluationMatrix h.ω ι.1 κ') := by
    apply SubspaceSystem.Sub.ext
    intro y
    rw [SubspaceSystem.Sub.mem_subspace_map, SubspaceSystem.Sub.mem_indexed_subspace_product]
    constructor
    · rintro ⟨x, hx, rfl⟩ ι
      refine ⟨x, hx, ?_⟩
      funext k
      simp [generated_subspace_action_apply, hCoordinateFormula]
    · intro hy
      choose xs hxs hxy using fun ι : s ↦ SubspaceSystem.Sub.mem_subspace_map.mp (hy ι)
      let R : h.D → Matrix (κ' × h.D) (κ' × h.D) (primeFieldAlgClosure P) := fun j ↦
        (restrictScalarsMatrix h.ω (h.ω j • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (primeFieldAlgClosure P))
      refine ⟨∑ ι : s, ∑ j, W j ι • generated_subspace_action _ (R j) (xs ι), ?_, ?_⟩
      · refine Submodule.sum_mem _ fun ι _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
        exact SubspaceSystem.Sub.subspace_le_iff_coe_le.mp (hY (h.ω j)) (SubspaceSystem.Sub.mem_subspace_map.mpr ⟨xs ι, hxs ι, rfl⟩)
      · have hLiftCompatibility : ∀ j (p : κ' × s) q, (blockEvaluation * R j) p q = p.2.1 (h.ω j) * blockResidueEvaluationMatrix h.ω p.2.1 κ' p.1 q := by
          intro j p q
          have := congrFun (congrFun (h.block_residue_eval_mul_scalar (κ := κ') p.2.1 (h.ω j)) p.1) q
          rw [Matrix.smul_apply, smul_eq_mul] at this
          rw [← this, Matrix.mul_apply, Matrix.mul_apply]
          simp [hCoordinateFormula, R]
        funext ⟨k, ι'⟩
        have hA : ∀ (ι : s) j, generated_subspace_action _ blockEvaluation (generated_subspace_action _ (R j) (xs ι)) (k, ι') =
            ι'.1 (h.ω j) • generated_subspace_action _ (blockResidueEvaluationMatrix h.ω ι'.1 κ') (xs ι) k := by
          intro ι j
          rw [generated_action_apply_apply_eq_mul, generated_subspace_action_apply, generated_subspace_action_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [hLiftCompatibility, mul_smul]
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hA, smul_smul]
        simp [← Finset.sum_smul, hResidueEvalInverseEntries, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ]
        exact congrFun (hxy ι') k
  rw [← hlg, hpi, RankedSubspaceSystem.subspace_rank_product_eq_sum]
  exact (Finset.sum_coe_sort s fun ι ↦ RankedSubspaceSystem.subspaceRank (M := (h.A.res P).M) (Y.map (blockResidueEvaluationMatrix h.ω ι κ'))).symm

/-- Relates the sum of residue evaluation ranks after an integral matrix map to the corresponding restricted image rank. -/
theorem sum_residue_image_ranks_of_matrix_map (hP : IsDiscriminantCoprimePrime L P) (s : Finset (𝓞 L →+* primeFieldAlgClosure P)) (hs : ∀ ι, ι ∈ s)
    (t : Matrix κ' κ (𝓞 L)) S :
    ∑ ι ∈ s, RankedSubspaceSystem.subspaceRank (M := (h.A.res P).M) ((h.reduceNumberFieldSubspace ι S).map (t.map ι)) =
      RankedSubspaceSystem.subspaceRank (M := (h.A.res P).M) ((h.A.red P (h.e κ S)).map ((restrictScalarsMatrix h.ω t).map (Int.castRingHom (primeFieldAlgClosure P)))) := by
  rw [← h.sum_residue_eval_ranks_eq hP s hs _ (h.restrict_scalars_map_scalar_stable (P := P) (h.red_map_restricted_scalar_le (P := P) S) t)]
  refine Finset.sum_congr rfl fun ι _ ↦ ?_
  unfold reduceNumberFieldSubspace
  rw [SubspaceSystem.Sub.subspace_map_map_eq_mul, SubspaceSystem.Sub.subspace_map_map_eq_mul, block_residue_eval_mul_restrict_scalars]

/-- The rank of a residue matrix image is invariant under Frobenius on the residue homomorphism. -/
theorem residue_image_rank_frobenius_eq (ι ι' : 𝓞 L →+* primeFieldAlgClosure P) (hι : ∀ x, ι' x = ι x ^ (P : ℕ)) (t : Matrix κ' κ (𝓞 L))
    S :
    RankedSubspaceSystem.subspaceRank (M := (h.A.res P).M) ((h.reduceNumberFieldSubspace ι' S).map (t.map ι')) =
      RankedSubspaceSystem.subspaceRank (M := (h.A.res P).M) ((h.reduceNumberFieldSubspace ι S).map (t.map ι)) := by
  have hfr : ∀ x : primeFieldAlgClosure P, x ^ (P : ℕ) = frobenius (primeFieldAlgClosure P) (P : ℕ) x := by aesop
  have e1 : t.map ι' = (t.map ι).map (frobenius (primeFieldAlgClosure P) (P : ℕ)) := by
    aesop
  have e2 : blockResidueEvaluationMatrix h.ω ι' κ = (blockResidueEvaluationMatrix h.ω ι κ).map (frobenius (primeFieldAlgClosure P) (P : ℕ)) := by
    ext k p
    simp [blockResidueEvaluationMatrix]
    aesop
  have key : t.map ι' * blockResidueEvaluationMatrix h.ω ι' κ = (t.map ι * blockResidueEvaluationMatrix h.ω ι κ).map fun x ↦ x ^ (P : ℕ) := by
    simp_all
  unfold reduceNumberFieldSubspace
  rw [SubspaceSystem.Sub.subspace_map_map_eq_mul, SubspaceSystem.Sub.subspace_map_map_eq_mul, key]
  exact h.frob P _ _

end Ext

end ShuktaAnalysis.Field
open scoped BigOperators
namespace ShuktaAnalysis.Field.ResidueFrobeniusOrbits
open Shukta ShuktaAnalysis.Field

open Classical in
/-- Summing a Frobenius-invariant function over residue homomorphisms with the same kernel multiplies its value by the residue degree. -/
theorem sum_same_kernel_eq_residue_degree_mul {O : Type} [CommRing O] {P} (s : Finset (O →+* primeFieldAlgClosure P))
    (hs : ∀ ι, ι ∈ s) ι {f : ℕ} (hcard : Nat.card (O ⧸ RingHom.ker ι) = (P : ℕ) ^ f)
    (g : (O →+* primeFieldAlgClosure P) → ℝ)
    (hg : ∀ ι₁ ι₂ : O →+* primeFieldAlgClosure P, (∀ x, ι₂ x = ι₁ x ^ (P : ℕ)) → g ι₂ = g ι₁) :
    ∑ ι' ∈ s.filter (fun ι' ↦ RingHom.ker ι' = RingHom.ker ι), g ι' = f * g ι := by
  set p : ℕ := (P : ℕ) with hPrimeParameterDef
  haveI hpf : Fact p.Prime := ⟨P.2⟩
  haveI : NeZero p := ⟨hpf.out.ne_zero⟩
  haveI : ExpChar (primeFieldAlgClosure P) p := ExpChar.prime hpf.out
  set I := RingHom.ker ι with hI
  let h : ℕ → (O →+* primeFieldAlgClosure P) := fun j ↦ (iterateFrobenius (primeFieldAlgClosure P) p j).comp ι
  have hFrobeniusIterateEval : ∀ j x, h j x = ι x ^ p ^ j := by aesop
  have hKernelCondition : ∀ j, RingHom.ker (h j) = I := by
    intro j
    ext x
    exact pow_eq_zero_iff (pow_ne_zero _ hpf.out.ne_zero)
  have hg' : ∀ j, g (h j) = g ι := by
    intro j
    induction j with
    | zero => aesop
    | succ j ih =>
      rw [← ih]
      apply hg
      intro x
      rw [hFrobeniusIterateEval, hFrobeniusIterateEval, pow_succ, pow_mul]
  haveI : I.IsPrime := RingHom.ker_isPrime ι
  haveI hfin : Finite (O ⧸ I) := by
    apply Nat.finite_of_card_ne_zero
    rw [hcard]
    exact pow_ne_zero _ hpf.out.ne_zero
  haveI : IsDomain (O ⧸ I) := Ideal.Quotient.isDomain I
  haveI := Ideal.Quotient.maximal_of_isField I (Finite.isField_of_domain _)
  letI : Field (O ⧸ I) := Ideal.Quotient.field I
  letI : Fintype (O ⧸ I) := Fintype.ofFinite _
  have hFintypeCardFormula : Fintype.card (O ⧸ I) = p ^ f := by simp_all
  let ιb : (O ⧸ I) →+* primeFieldAlgClosure P := Ideal.Quotient.lift I ι (fun a ha ↦ (RingHom.mem_ker).1 ha)
  have hQuotientLiftEval : ∀ x, ιb (Ideal.Quotient.mk I x) = ι x := fun x ↦ Ideal.Quotient.lift_mk _ _ _
  haveI : CharP (O ⧸ I) p := RingHom.charP ιb ιb.injective p
  letI : Algebra (ZMod p) (O ⧸ I) := ZMod.algebra _ p
  haveI : FiniteDimensional (ZMod p) (O ⧸ I) := Module.Finite.of_finite
  have hfr : Module.finrank (ZMod p) (O ⧸ I) = f := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := O ⧸ I)
    rw [hFintypeCardFormula, ZMod.card] at h1
    exact (Nat.pow_right_injective hpf.out.two_le h1).symm
  have hdist : ∀ a b, a < b → b < f → h a ≠ h b := by
    intro a b hab hbf heq
    set m := b - a with hm
    have hm0 : m ≠ 0 := by omega
    have hmf : m < f := by omega
    have hfix : ∀ y : O ⧸ I, y ^ p ^ m = y := by
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      apply ιb.injective
      rw [map_pow, hQuotientLiftEval]
      have e1 : ι x ^ p ^ a = ι x ^ p ^ b := by rw [← hFrobeniusIterateEval, ← hFrobeniusIterateEval, heq]
      have e2 : ι x ^ p ^ b = iterateFrobenius (primeFieldAlgClosure P) p a (ι x ^ p ^ m) := by
        rw [iterateFrobenius_def, ← pow_mul, ← pow_add, show m + a = b by omega]
      rw [e2, ← iterateFrobenius_def (R := primeFieldAlgClosure P) (p := p) (n := a) (ι x)] at e1
      exact ((iterateFrobenius (primeFieldAlgClosure P) p a).injective e1).symm
    have hSideCondition :=
      FiniteField.X_pow_card_pow_sub_X_ne_zero (O ⧸ I) hm0 hpf.out.one_lt
    have hsub : (Finset.univ : Finset (O ⧸ I)).val ⊆
        (Polynomial.X ^ p ^ m - Polynomial.X : Polynomial (O ⧸ I)).roots := by
      intro y _
      simp_all
    have hle := Polynomial.card_le_degree_of_subset_roots hsub
    rw [FiniteField.X_pow_card_pow_sub_X_natDegree_eq (O ⧸ I) hm0 hpf.out.one_lt, Finset.card_univ,
      hFintypeCardFormula] at hle
    exact absurd hle (not_le.2 (Nat.pow_lt_pow_right hpf.out.one_lt hmf))
  have hinj : Set.InjOn h (Finset.range f : Set ℕ) := by
    intro a ha b hb hab
    grind
  let toPrimeFieldAlgHom : ((O ⧸ I) →+* primeFieldAlgClosure P) → ((O ⧸ I) →ₐ[ZMod p] primeFieldAlgClosure P) := fun φ ↦
    { φ with
      commutes' := fun r ↦ RingHom.congr_fun
        (Subsingleton.elim (φ.comp (algebraMap (ZMod p) (O ⧸ I))) (algebraMap (ZMod p) (primeFieldAlgClosure P))) r }
  let F : ((O ⧸ I) →ₐ[ZMod p] primeFieldAlgClosure P) → (O →+* primeFieldAlgClosure P) := fun ψ ↦
    ψ.toRingHom.comp (Ideal.Quotient.mk I)
  have hSameKernelSubset : s.filter (fun ι' ↦ RingHom.ker ι' = I) ⊆ Finset.image F Finset.univ := by
    intro ι' hι'
    rw [Finset.mem_filter] at hι'
    rw [Finset.mem_image]
    have hH : ∀ a ∈ I, ι' a = 0 := fun a ha ↦ by
      rw [← hι'.2] at ha; exact RingHom.mem_ker.1 ha
    refine ⟨toPrimeFieldAlgHom (Ideal.Quotient.lift I ι' hH), Finset.mem_univ _, ?_⟩
    rfl
  have hT : (Finset.range f).image h ⊆ s.filter (fun ι' ↦ RingHom.ker ι' = I) := by
    grind
  have hTcard : ((Finset.range f).image h).card = f := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hCoordinateRepresentation :=
    Finset.eq_of_subset_of_card_le hT (by rw [hTcard]
                                          exact (by
    refine (Finset.card_le_card hSameKernelSubset).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_univ, AlgHom.card, hfr]))
  rw [← hCoordinateRepresentation, Finset.sum_image hinj]
  simp_all

end ShuktaAnalysis.Field.ResidueFrobeniusOrbits
open scoped BigOperators NumberField ENNReal
namespace ShuktaAnalysis.Field.PrimeComponentRanks
open Shukta ShuktaAnalysis.Field

section Closed
variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O)

/-- Congruent scalars modulo a prime power have entrywise congruent restriction-of-scalars matrices. -/
theorem pow_dvd_restricted_scalar_entry_sub {κ} [Fintype κ] [DecidableEq κ] {P N : ℕ} {a b}
    (h : a - b ∈ Ideal.span {(P : O) ^ N}) k i :
    ((P : ℤ) ^ N) ∣ restrictScalarsMatrix ω (a • (1 : Matrix κ κ O)) k i - restrictScalarsMatrix ω (b • (1 : Matrix κ κ O)) k i := by
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h
  refine ⟨ω.repr (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) k.2, ?_⟩
  simp [restrictScalarsMatrix, smul_eq_mul]
  rw [← Finsupp.sub_apply, ← map_sub, ← sub_mul, ← sub_mul, ← hd]
  have e : d * (P : O) ^ N * (1 : Matrix κ κ O) k.1 i.1 * ω i.2
      = ((P : ℤ) ^ N) • (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [e, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

theorem restricted_zero_scalar_map_eq_bot {κ} [Fintype κ] [DecidableEq κ] (S : T.Sub (κ × D)) :
    integralScalarImage T ω (0 : O) S = ⊥ := by
  have e : restrictScalarsMatrix ω ((0 : O) • (1 : Matrix κ κ O)) = 0 := by
    ext p q
    simp [restrictScalarsMatrix]
  simp only [integralScalarImage, restrictedMatrixImage, e, SubspaceSystem.Sub.subspace_map_zero]

theorem restricted_scalar_map_comp {κ} [Fintype κ] [DecidableEq κ] a b (S : T.Sub (κ × D)) :
    integralScalarImage T ω a (integralScalarImage T ω b S) = integralScalarImage T ω (a * b) S := by
  classical
  have e : restrictScalarsMatrix ω (a • (1 : Matrix κ κ O)) * restrictScalarsMatrix ω (b • (1 : Matrix κ κ O)) =
      restrictScalarsMatrix ω ((a * b) • (1 : Matrix κ κ O)) := by
    rw [← restrict_scalars_matrix_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  simp [integralScalarImage, restrictedMatrixImage, SubspaceSystem.Sub.subspace_map_map_eq_mul, e]

/-- If the scalar times the approximating coefficient belongs to the prime power ideal, its image of the limit subspace lies in the corresponding base shift. -/
theorem scalar_map_limit_le_shift_of_mem {κ} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.IsPadicScalingAt P)
    {η : ℕ → O} {v : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (statusFlagWeight : IsIdempotentImageFamily T ω η v) a N
    (h : a * η N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    integralScalarImage T ω a (v κ) ≤ T.approx_tensor_pow N (T.o.pow (κ × D)) := by
  have padic_val_int_nat_prime_pow N : padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ N) = N := by
    simp [padicValInt]
  have h1 : v κ ≤ integralScalarImage T ω (η N) (T.o.pow (κ × D)) ⊔ T.approx_tensor_pow N (T.o.pow (κ × D)) := by
    rw [← ((statusFlagWeight κ).2 N)]
    simp
  refine (SubspaceSystem.Sub.subspace_map_mono _ h1).trans ?_
  rw [SubspaceSystem.Sub.subspace_map_sup]
  change integralScalarImage T ω a (integralScalarImage T ω (η N) (T.o.pow (κ × D))) ⊔ _ ≤ _
  rw [restricted_scalar_map_comp]
  refine sup_le ?_ (ClosedSystemBasic.map_shift_base_pow_le (T := T) (N : ℝ) (restrictScalarsMatrix ω (a • (1 : Matrix κ κ O))))
  have h2 := FiniteJetPairings.map_le_sup_shift_of_entry_congr (T := T) hT (c := ((P : ℕ) : ℤ) ^ N)
    (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero))
    (t := restrictScalarsMatrix ω ((a * η N) • (1 : Matrix κ κ O))) (t' := restrictScalarsMatrix ω ((0 : O) • (1 : Matrix κ κ O)))
    (fun k i ↦ pow_dvd_restricted_scalar_entry_sub ω (by simp_all) k i) (le_refl (T.o.pow (κ × D)))
  rw [padic_val_int_nat_prime_pow] at h2
  refine h2.trans (sup_le ?_ le_rfl)
  have h3 := restricted_zero_scalar_map_eq_bot T ω (T.o.pow (κ × D))
  simp [integralScalarImage, restrictedMatrixImage] at h3
  simp_all

/-- The relative rank of the weighted integral image equals the relative rank of the corresponding image inside the selected prime component. -/
theorem weighted_image_rel_eq_component_rel [IsDedekindDomain O] {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O}
    (hε : IsPadicIdempotentSequence P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (rayClassCharacterData : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (idempotent_sub_one_mem_prime_pow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (otherPrimeIdeal : Ideal O), otherPrimeIdeal.IsPrime → ((P : ℕ) : O) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → ε N ∈ otherPrimeIdeal ^ N)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u)
    (hu' : IsIdempotentImageFamily T ω (fun N ↦ 1 - ε N) u') {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ]
    [DecidableEq κ'] t (B : T.Sub (κ × D)) (hB : B ∈ T.C (κ × D)) (hBs : IsIntegralScalarStable T ω B)
    (hSubspaceLeBasePow : B ≤ T.o.pow (κ × D)) :
    T.rel (B.map (restrictScalarsMatrix ω (ε 1 • t))) (T.approx_tensor_pow 1 (T.o.pow (κ' × D))) =
      T.rel (restrictedMatrixImage T ω t (B ⊓ u κ)) (T.approx_tensor_pow 1 (u κ')) := by
  classical
  have hε' : IsPadicIdempotentSequence (P : ℕ) (fun N ↦ 1 - ε N) := by
    intro N
    refine ⟨?_, ?_⟩
    · convert (hε N).1 using 1
      ring
    · convert neg_mem (hε N).2 using 1
      ring
  have hSideCondition := fun h1 ↦ (inferInstance : 𝔓.IsPrime).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have hIdempotentNotMemSelectedPrime : ε 1 ∉ 𝔓 := fun hm ↦ hSideCondition (by have := 𝔓.sub_mem hm (by simpa using idempotent_sub_one_mem_prime_pow 1)
                                                                               rwa [sub_sub_cancel] at this)
  have hFirstIdempotentApproxNeZero : ε 1 ≠ 0 := by aesop
  have hComponentIdentity : val (ε 1) = 0 := by
    by_contra statusFlagWeight
    exact hIdempotentNotMemSelectedPrime (by simpa using (rayClassCharacterData _ hFirstIdempotentApproxNeZero 1).2 (Nat.one_le_iff_ne_zero.2 statusFlagWeight))
  have hUniformUpperOrConvexity := local_idem_image_saturated_stable T ω hT hε hu (κ := κ)
  have hvp := local_idem_image_saturated_stable T ω hT hε hu (κ := κ')
  have hcompl := idempotent_image_complementary T ω hT hε hu hu' (κ := κ')
  have hSelectedCardOrAdmissibility := Sublattice.inf_mem hB hUniformUpperOrConvexity.1.1
  have hs : integralScalarImage T ω (ε 1) (B ⊓ u κ) = B ⊓ u κ := by
    rw [scalar_image_eq_shift_on_prime_block T ω hT hε 𝔓 val rayClassCharacterData hP idempotent_sub_one_mem_prime_pow hε0 hu (B ⊓ u κ) hSelectedCardOrAdmissibility (scalar_stable_meet hBs hUniformUpperOrConvexity.2) 0
      (by rw [neg_zero, ClosedSubspaceSystem.shift_zero_closed hUniformUpperOrConvexity.1.1]
          simp) (ε 1) hFirstIdempotentApproxNeZero, hComponentIdentity, Nat.cast_zero,
      ClosedSubspaceSystem.shift_zero_closed hSelectedCardOrAdmissibility]
  have hX1 : (B ⊓ u κ).map (restrictScalarsMatrix ω (ε 1 • t)) = restrictedMatrixImage T ω t (B ⊓ u κ) := by
    have e1 : ε 1 • t = t * (ε 1 • (1 : Matrix κ κ O)) := by simp
    rw [e1, restrict_scalars_matrix_mul, ← SubspaceSystem.Sub.subspace_map_map_eq_mul]
    change restrictedMatrixImage T ω t (integralScalarImage T ω (ε 1) (B ⊓ u κ)) = _
    simp_all
  have hComponentImageLeComponent : restrictedMatrixImage T ω t (B ⊓ u κ) ≤ u κ' :=
    (SubspaceSystem.Sub.subspace_map_mono _ inf_le_right).trans (restricted_matrix_image_le_idem_block T ω hT hε hu t)
  have hComplementImageLeComplement : (B ⊓ u' κ).map (restrictScalarsMatrix ω (ε 1 • t)) ≤ u' κ' :=
    (SubspaceSystem.Sub.subspace_map_mono _ inf_le_right).trans (restricted_matrix_image_le_idem_block T ω hT hε' hu' (ε 1 • t))
  have hComplementImageLeShift : (B ⊓ u' κ).map (restrictScalarsMatrix ω (ε 1 • t)) ≤ T.approx_tensor_pow 1 (T.o.pow (κ' × D)) := by
    have e2 : ε 1 • t = (ε 1 • (1 : Matrix κ' κ' O)) * t := by simp
    rw [e2, restrict_scalars_matrix_mul, ← SubspaceSystem.Sub.subspace_map_map_eq_mul]
    refine (SubspaceSystem.Sub.subspace_map_mono _ ((SubspaceSystem.Sub.subspace_map_mono _ inf_le_right).trans
      (restricted_matrix_image_le_idem_block T ω hT hε' hu' t))).trans ?_
    have := scalar_map_limit_le_shift_of_mem T ω (κ := κ') hT hu' (ε 1) 1 (by
      convert neg_mem (hε 1).1 using 1
      ring)
    simpa
  have hX : B.map (restrictScalarsMatrix ω (ε 1 • t)) = restrictedMatrixImage T ω t (B ⊓ u κ) ⊔ (B ⊓ u' κ).map (restrictScalarsMatrix ω (ε 1 • t)) := by
    conv_lhs => rw [stable_subspace_eq_sup_block_infs T ω hT hε hu hu' B hB hBs hSubspaceLeBasePow]
    rw [SubspaceSystem.Sub.subspace_map_sup, hX1]
  have hWeightedImageClosed : B.map (restrictScalarsMatrix ω (ε 1 • t)) ∈ T.C (κ' × D) := T.map_mem_closed _ B hB
  have hXs := integral_scalar_stable_matrix_image (ε 1 • t) hBs
  have hLocalSourceLeBase : B.map (restrictScalarsMatrix ω (ε 1 • t)) ≤ T.o.pow (κ' × D) :=
    (SubspaceSystem.Sub.subspace_map_mono _ hSubspaceLeBasePow).trans (int_matrix_map_local_base_le _)
  have hPs : IsIntegralScalarStable T ω (T.approx_tensor_pow 1 (T.o.pow (κ' × D))) := fun a ↦
    ClosedSystemBasic.map_shift_base_pow_le (T := T) 1 _
  have hm1 : (restrictedMatrixImage T ω t (B ⊓ u κ) ⊔ (B ⊓ u' κ).map (restrictScalarsMatrix ω (ε 1 • t))) ⊓ u κ' = restrictedMatrixImage T ω t (B ⊓ u κ) := by
    rw [sup_inf_assoc_of_le _ hComponentImageLeComponent]
    have e : (B ⊓ u' κ).map (restrictScalarsMatrix ω (ε 1 • t)) ⊓ u κ' = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf inf_le_right (inf_le_left.trans hComplementImageLeComplement)
    rw [e, sup_bot_eq]
  have hComparisonInequality : (restrictedMatrixImage T ω t (B ⊓ u κ) ⊔ (B ⊓ u' κ).map (restrictScalarsMatrix ω (ε 1 • t))) ⊓ u' κ' =
      (B ⊓ u' κ).map (restrictScalarsMatrix ω (ε 1 • t)) := by
    rw [sup_comm, sup_inf_assoc_of_le _ hComplementImageLeComplement]
    have e : restrictedMatrixImage T ω t (B ⊓ u κ) ⊓ u' κ' = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf (inf_le_left.trans hComponentImageLeComponent) inf_le_right
    rw [e, sup_bot_eq]
  have hp1 : T.approx_tensor_pow 1 (T.o.pow (κ' × D)) ⊓ u κ' = T.approx_tensor_pow 1 (u κ') := by
    rw [inf_comm]
    exact hvp.1.2.2 1 zero_le_one
  have hVanishing : T.rel ((B ⊓ u' κ).map (restrictScalarsMatrix ω (ε 1 • t))) (T.approx_tensor_pow 1 (T.o.pow (κ' × D)) ⊓ u' κ') = 0 := by
    have hle := le_inf hComplementImageLeShift hComplementImageLeComplement
    rw [RelativeRankTheory.rel_eq_of_inf_eq _ (show (B ⊓ u' κ).map (restrictScalarsMatrix ω (ε 1 • t)) ⊓ (T.approx_tensor_pow 1 (T.o.pow (κ' × D)) ⊓ u' κ') =
      (B ⊓ u' κ).map (restrictScalarsMatrix ω (ε 1 • t)) ⊓ (B ⊓ u' κ).map (restrictScalarsMatrix ω (ε 1 • t)) by rw [inf_idem, inf_eq_left.2 hle]),
      RelativeRankTheory.rel_same_eq_zero]
  rw [rel_eq_add_of_idempotent_blocks T ω hT hε hu hu' _ _ hWeightedImageClosed hXs hLocalSourceLeBase (T.shift_mem_closed 1 _ ClosedSubspaceSystem.base_pow_mem_closed) hPs (T.shift_le_self_of_nonneg 1 zero_le_one _ ClosedSubspaceSystem.base_pow_mem_closed), hX, hm1, hComparisonInequality, hp1, hVanishing, add_zero]

end Closed

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : LiftedFiltration L) (d : h.UnramifiedPrimeBlockData p.1.P p.1.residueKernelIdeal)

/-- The endomorphism rank of the idempotent-weighted matrix image equals the prime-component image rank multiplied by the residue degree. -/
theorem weighted_map_rank_eq_residue_degree_mul {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) S :
    (h.A.pl p.1.P).T.endomorphismRank ((h.A.localSubspaceOrderHom p.1.P (h.e κ S)).map (restrictScalarsMatrix h.ω (d.ε 1 • t))) =
      (idealNormPrimeLog L p.1.P p.1.residueKernelIdeal : ℝ) * d.primeBlockModel.T'.endomorphismRank (d.primeBlockModel.M.iso κ' (((d.primeBlockModel.M.iso κ).symm (h.localizeFieldSubspaceInBlock p d.primeBlockModel S)).map t)) := by
  classical
  haveI : p.1.residueKernelIdeal.IsPrime := RingHom.ker_isPrime p.1.ι
  have hFirstWeightAdmissible := (h.A.local_image_pure_and_rank_eq p.1.P (h.e κ S)).1
  rw [ClosedSubspaceSystem.endomorphismRank, ClosedSubspaceSystem.endomorphismRank, weighted_image_rel_eq_component_rel (h.A.pl p.1.P).T h.ω (h.rational_place_has_padic_scaling p.1.P) d.hε p.1.residueKernelIdeal d.primeBlockModel.val
    d.primeBlockModel.mem_prime_pow_iff_le_valuation d.primeBlockModel.valuation_rational_prime_eq_one d.idempotent_sub_one_mem_prime_pow d.hε0 d.hu d.hu' t _ hFirstWeightAdmissible.1 (h.localized_restriction_is_scalar_stable p.1.P S) hFirstWeightAdmissible.2.1,
    ← h.embed_localized_subspace_eq_block_inf p d.primeBlockModel d.hε d.hu S, ← ShiftedPrimeBlockConstruction.embed_iso_coefficient_matrix_image, ← d.primeBlockModel.embed_base_pow_eq_block κ',
    ← d.primeBlockModel.embed_closed_block_shift 1 (d.primeBlockModel.T'.o.pow κ') ClosedSubspaceSystem.base_pow_mem_closed, d.primeBlockModel.embed_rel_eq_scale_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]

end ShuktaAnalysis.Field.PrimeComponentRanks
end
end
end
