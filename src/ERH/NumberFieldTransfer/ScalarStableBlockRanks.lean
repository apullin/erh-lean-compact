module

public import ERH.NumberFieldTransfer.IntegralNodeCoordinateMatrices
public import Mathlib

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

theorem le_of_stable_int_rel_eq_zero {f : ℕ} {A B : (stableIntCoordinateSystem ω T).Sub κ} (h : stableIntCoordinateRel ω T f A B = 0) : A ≤ B :=
  (embed_stable_int_subspace_le_iff ω T).1 (T.strict (by simpa [stableIntCoordinateRel] using h))

open ENNReal in
/-- The stable integer coordinate system is complete for relative rank normalized by a positive scale. -/
theorem stable_int_relative_rank_complete {f : ℕ} (hf : 0 < f) : (stableIntRelativeRankSystem ω T f).IsRelRankComplete := by
  constructor <;> intro κ _ A hA hb
  all_goals
    classical
    let E n := embedStableIntSubspace ω T κ (A n)
    have hm {m n} : E m ≤ E n ↔ A m ≤ A n := embed_stable_int_subspace_le_iff ω T
    have hr m n : T.rel (E m) (E n) = f * stableIntCoordinateRel ω T f (A m) (A n) :=
      (ENNReal.mul_div_cancel (by positivity) (ENNReal.natCast_ne_top f)).symm
  case' up =>
    obtain ⟨S, h0, hl⟩ := T.complete.up E (fun _ _ h ↦ hm.2 (hA h)) (by
        simp_rw [hr, ← mul_iSup]
        exact mul_ne_top (natCast_ne_top f) hb)
  case' down =>
    obtain ⟨S, h0, hl⟩ := T.complete.down E (fun _ _ h ↦ hm.2 (hA h)) (by
        simp_rw [hr, ← mul_iSup]
        exact mul_ne_top (natCast_ne_top f) hb)
  all_goals
    classical
    have hsym : Tendsto (fun n ↦ T.rel S (E n) + T.rel (E n) S) atTop (𝓝 0) := by simp_all [E]
    have hst : IsIntegralScalarStable T ω S := fun a ↦ T.strict (nonpos_iff_eq_zero.1
      (ge_of_tendsto' hsym fun n ↦ (T.rel_triangle_bound _ (integralScalarImage T ω a (E n)) _).trans
        (add_le_add (RelativeRankSubspaceSystem.rel_image_le_of_val_control _ _ _ _)
          (T.rel_le_rel_of_left_le (((mem_stable_int_embedding_range_iff ω T (E n)).mp ⟨A n, rfl⟩) a) S))))
    obtain ⟨B, rfl⟩ := (mem_stable_int_embedding_range_iff ω T S).mpr hst
    refine ⟨B, fun n ↦ ?_, ?_⟩
    · change T.rel _ _ / f = 0
      simp_all [E]
    · have := Tendsto.div_const hl (b := (f : ℝ≥0∞)) (Or.inr (by positivity))
      simpa [E]

/-- Equips stable integer coordinate subspaces with a complete and strict relative rank at a positive scale. -/
def completeStableIntRankSystem (f : ℕ) (hf : 0 < f) : CompleteRelativeRankSystem.{0} ℤ where
  toRelativeRankSubspaceSystem := stableIntRelativeRankSystem ω T f
  strict h := le_of_stable_int_rel_eq_zero ω T h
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
  sup_mem {ι} _ S S' hS hS' := by simpa [integralCoordinateSubmoduleFamily] using (is_stable_int_coordinate_family ω T).sup_mem hS hS'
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
  invFun A := ⟨stableIntSubspaceAsRingSubmodule ω T A, A.2⟩
  left_inv _ := Subtype.ext (Submodule.ext fun _ ↦ Iff.rfl)
  right_inv _ := Subtype.ext (Submodule.ext fun _ ↦ Iff.rfl)
  map_rel_iff' := Iff.rfl

/-- Computes relative rank over the coefficient ring through the corresponding stable integer subspaces. -/
def integralCoordinateRel (f : ℕ) {κ} [Fintype κ] A B :=
  stableIntCoordinateRel ω T f (integralCoordinateOrderIso ω T κ A) (integralCoordinateOrderIso ω T κ B)

/-- The rank transported along the order isomorphism with stable integer subspaces satisfies the coefficient-ring relative rank axioms. -/
theorem is_relative_rank_integral_coordinates (f : ℕ) : IsRelativeRank (integralCoordinateSubspaceSystem ω T) (integralCoordinateRel ω T f) where
  rel_eq_zero_of_le h := (is_relative_rank_stable_int_coords ω T f).rel_eq_zero_of_le ((integralCoordinateOrderIso ω T _).monotone h)
  rel_eq_rel_inf_right A B := by
    rw [integralCoordinateRel, integralCoordinateRel, map_inf]
    exact (is_relative_rank_stable_int_coords ω T f).rel_eq_rel_inf_right _ _
  rel_add hCB hBA := (is_relative_rank_stable_int_coords ω T f).rel_add ((integralCoordinateOrderIso ω T _).monotone hCB) ((integralCoordinateOrderIso ω T _).monotone hBA)
  rel_map t A B := by
    rw [integralCoordinateRel, integralCoordinateRel, stableIntCoordinateRel, stableIntCoordinateRel, map_sup, embed_stable_int_subspace_sup]
    congr 1
    refine Eq.trans ?_ ((T.rel_map (restrictScalarsMatrix ω t)
      (embedStableIntSubspace ω T _ (integralCoordinateOrderIso ω T _ A))
      (embedStableIntSubspace ω T _ (integralCoordinateOrderIso ω T _ B))).trans ?_)
    · congr 1
      congr 1
      exact Subtype.ext (restrict_integral_submodule_map ω T.W t A.1)
    · congr 1
      symm
      exact Subtype.ext (restrict_integral_submodule_comap ω T.W t B.1)

/-- Forms the coefficient-ring relative rank system with rank transported from the rescaled integer coordinate system. -/
def integralCoordinateRankSystem (f : ℕ) : RelativeRankSubspaceSystem O := RelativeRankSubspaceSystem.ofSubspaceFamily (integralCoordinateSubspaceSystem ω T) (integralCoordinateRel ω T f) (is_relative_rank_integral_coordinates ω T f)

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
  letI : Module ℤ T.W := T.mod
  exact ⟨{
    Q := completeStableIntRankSystem ω T f hf
    coefficientRankSystem := integralCoordinateRankSystem ω T f
    J := fun κ _ ↦ OrderEmbedding.ofMapLEIff (embedStableIntSubspace ω T κ) (fun _ _ ↦ embed_stable_int_subspace_le_iff ω T)
    iso := fun κ _ ↦ integralCoordinateOrderIso ω T κ
    embed_range_iff_scalar_stable := mem_stable_int_embedding_range_iff ω T
    embed_rel_eq_scale_mul := fun _ _ ↦ (ENNReal.mul_div_cancel (by positivity) (ENNReal.natCast_ne_top f)).symm
    iso_preserves_relative_rank := fun _ _ ↦ rfl
    embed_int_matrix_image := embed_stable_int_subspace_map ω T
    embed_int_matrix_comap := embed_stable_int_subspace_comap ω T
    embed_direct_sum_eq_reindex := embed_stable_int_direct_sum ω T
    embed_coefficient_matrix_image := fun t A ↦ Subtype.ext (restrict_integral_submodule_map ω T.W t A.1)
    embed_coefficient_comap := fun t B ↦ Subtype.ext (restrict_integral_submodule_comap ω T.W t B.1)
    iso_map := fun t A ↦ Subtype.ext (by
      let S : Submodule O (_ → IntegralCoordinateModule ω T.W) := A.1
      change (S.map (generated_subspace_action _ (toshiftedReference t : Matrix _ _ O))).restrictScalars ℤ =
        (S.restrictScalars ℤ).map (generated_subspace_action (IntegralCoordinateModule ω T.W) t)
      ext x
      simp [int_matrix_action_cast_eq])
    iso_preserves_int_comap := fun t B ↦ Subtype.ext (by
      let S : Submodule O (_ → IntegralCoordinateModule ω T.W) := B.1
      change (S.comap (generated_subspace_action _ (toshiftedReference t : Matrix _ _ O))).restrictScalars ℤ =
        (S.restrictScalars ℤ).comap (generated_subspace_action (IntegralCoordinateModule ω T.W) t)
      ext x
      simp [int_matrix_action_cast_eq])
    iso_preserves_direct_sum := fun _ _ ↦ rfl }⟩

end ShuktaAnalysis.Field
open Filter Topology
namespace ShuktaAnalysis.Field
open Shukta

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

section RelativeRankInequalities
variable {R : Type} [CommRing R] {M : RelativeRankSubspaceSystem.{0} R} {ι : Type} [Fintype ι]

theorem rel_antitone_target A {B B' : M.toSubspaceSystem.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B :=
  M.rel_le_rel_of_right_ge A h

theorem rel_sup_source_le_add (A A' B : M.toSubspaceSystem.Sub ι) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B := by
  simpa using M.rel_sup_sup_le_add A B A' B

theorem rel_inf_target_le_add (A B B' : M.toSubspaceSystem.Sub ι) : M.rel A (B ⊓ B') ≤ M.rel A B + M.rel A B' := by
  simpa using M.rel_inf_inf_le_add A B A B'

end RelativeRankInequalities


section Stable
variable (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ]

theorem integral_scalar_stable_sup {S S' : T.Sub (κ × D)} (h : IsIntegralScalarStable T ω S) (h' : IsIntegralScalarStable T ω S') :
    IsIntegralScalarStable T ω (S ⊔ S') := fun a ↦ by
  unfold integralScalarImage restrictedMatrixImage at *
  rw [SubspaceSystem.Sub.subspace_map_sup]
  exact sup_le_sup (h a) (h' a)

theorem integral_scalar_stable_inf {S S' : T.Sub (κ × D)} (h : IsIntegralScalarStable T ω S) (h' : IsIntegralScalarStable T ω S') :
    IsIntegralScalarStable T ω (S ⊓ S') := fun a ↦ le_inf ((SubspaceSystem.Sub.subspace_map_mono _ inf_le_left).trans (h a)) ((SubspaceSystem.Sub.subspace_map_mono _ inf_le_right).trans (h' a))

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
  simp

theorem stable_coordinate_embed_inf (A B : stableModel.Q.toSubspaceSystem.Sub κ) : stableModel.J κ (A ⊓ B) = stableModel.J κ A ⊓ stableModel.J κ B := by
  classical
  obtain ⟨X, hX⟩ := stableModel.exists_embed_preimage_of_stable (integral_scalar_stable_inf T ω (stableModel.stable_coordinate_image_is_stable A) (stableModel.stable_coordinate_image_is_stable B))
  apply le_antisymm
  · simp
  · rw [← hX]
    refine (stableModel.J κ).le_iff_le.2 (le_inf ((stableModel.J κ).le_iff_le.1 ?_) ((stableModel.J κ).le_iff_le.1 ?_)) <;> rw [hX]
    exacts [inf_le_left, inf_le_right]

theorem stable_coordinate_embed_bot : stableModel.J κ ⊥ = ⊥ := by
  classical
  obtain ⟨X, hX⟩ := stableModel.exists_embed_preimage_of_stable (κ := κ) (S := ⊥)
    (fun a ↦ by simp [integralScalarImage, restrictedMatrixImage])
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
  simpa [stableModel.isometric_pair_rel_eq hf] using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.inv_ne_top.2 (show (f : ℝ≥0∞) ≠ 0 by positivity)))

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


theorem HasFiniteSupportBound.mono {S S' : T.Sub (κ × D)} (h : B.HasFiniteSupportBound S) (le : S' ≤ S) : B.HasFiniteSupportBound S' :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ bot_le)
    (fun _ ↦ T.rel_le_rel_of_left_le le _)

theorem HasFiniteSupportBound.join_closed {S S' : T.Sub (κ × D)} (h : B.HasFiniteSupportBound S) (h' : B.HasFiniteSupportBound S') : B.HasFiniteSupportBound (S ⊔ S') := by
  have := h.add h'
  rw [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ ↦ bot_le)
    (fun _ ↦ rel_sup_source_le_add _ _ _)

theorem main_block_is_asymptotically_inside : B.HasFiniteSupportBound (B.u κ) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with φ hφ
  exact (T.rel_eq_zero_of_le ((ClosedSubspaceSystem.shift_zero_closed B.main_block_mem_closed).symm.trans_le (ClosedSubspaceSystem.shift_anti_closed (by linarith) B.main_block_mem_closed))).symm

theorem HasFiniteSupportBound.approx_tensor_pow {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) (h : B.HasFiniteSupportBound S) r : B.HasFiniteSupportBound (T.approx_tensor_pow r S) := by
  refine (h.comp (tendsto_atTop_add_const_right _ r tendsto_id)).congr (fun φ ↦ ?_)
  show T.rel S (T.approx_tensor_pow (-(φ + r)) (B.u κ)) = T.rel (T.approx_tensor_pow r S) (T.approx_tensor_pow (-φ) (B.u κ))
  rw [← ClosedSubspaceSystem.rel_shift_closed_eq r hS (T.shift_mem_closed _ _ B.main_block_mem_closed), ← ClosedSubspaceSystem.shift_add_closed r _ B.main_block_mem_closed, show r + -(φ + r) = -φ by ring]

open ClosedSubspaceSystem in
theorem inf_shifted_complement_eq_bot {S : T.Sub (κ × D)} (h : B.HasFiniteSupportBound S) ψ : S ⊓ T.approx_tensor_pow ψ (B.u' κ) = ⊥ := by
  refine le_bot_iff.1 (T.strict (le_antisymm (ge_of_tendsto' h fun φ ↦ ?_) bot_le))
  have : S ⊓ T.approx_tensor_pow ψ (B.u' κ) ⊓ T.approx_tensor_pow (-φ) (B.u κ) = ⊥ := le_bot_iff.1 ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans ((inf_le_inf (shift_anti_closed (min_le_left _ ψ) B.main_block_mem_closed) (shift_anti_closed (min_le_right (-φ) _) B.complement_block_mem_closed)).trans (by rw [← shift_inf_closed _ B.main_block_mem_closed B.complement_block_mem_closed, B.inf, shift_bot_eq_bot])))
  rw [← this, T.rel_eq_rel_inf_right]
  exact T.rel_le_rel_of_left_le inf_le_left _

/-- Adding a shifted complementary block to both subspaces preserves their relative rank when they are asymptotically inside the main block. -/
theorem rel_sup_shifted_complement_eq {S S' : T.Sub (κ × D)} (h : B.HasFiniteSupportBound S) (h' : B.HasFiniteSupportBound S') (ψ : ℝ) :
    T.rel (S ⊔ T.approx_tensor_pow ψ (B.u' κ)) (S' ⊔ T.approx_tensor_pow ψ (B.u' κ)) = T.rel S S' := by
  let Z := T.approx_tensor_pow ψ (B.u' κ)
  have hd : (S ⊔ S') ⊓ Z = ⊥ := B.inf_shifted_complement_eq_bot (HasFiniteSupportBound.join_closed B h h') ψ
  have e := T.rel_eq_sup_add_inf_fixed (le_sup_right : S' ≤ S ⊔ S') Z
  change T.rel (S ⊔ Z) (S' ⊔ Z) = _
  rw [sup_comm S Z, T.rel_sup_eq_of_le le_sup_right]
  simpa only [hd, T.rel_eq_zero_of_le bot_le, add_zero, sup_assoc, T.rel_sup_right_eq] using e.symm

theorem HasFiniteSupportBound.ofComparison {S : T.Sub (κ × D)} (h : B.HasFiniteSupportBound S) (t : Matrix κ' κ O) : B.HasFiniteSupportBound (restrictedMatrixImage T ω t S) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ bot_le) fun φ ↦ (rel_antitone_target _ (by
    rw [← ClosedSubspaceSystem.shift_map_closed _ _ B.main_block_mem_closed]
    exact (ClosedSubspaceSystem.shift_le_shift_iff_closed _ (T.map_mem_closed _ _ B.main_block_mem_closed) B.main_block_mem_closed).2 (B.op t))).trans (RelativeRankSubspaceSystem.rel_image_le_of_val_control _ _ _ _)

theorem action_fixes_shift_base_pow r : T.approx_tensor_pow r (T.o.pow (κ × D)) = T.approx_tensor_pow r (B.u κ) ⊔ T.approx_tensor_pow r (B.u' κ) := by
  rw [← ClosedSubspaceSystem.shift_sup_closed _ B.main_block_mem_closed B.complement_block_mem_closed, B.sup]

end ComplementaryIntegralBlocks

theorem integral_scalar_stable_shift {T : ClosedSubspaceSystem} {ω : Module.Basis D ℤ O} {κ} [Fintype κ] [DecidableEq κ]
    {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) (h : IsIntegralScalarStable T ω S) r : IsIntegralScalarStable T ω (T.approx_tensor_pow r S) := fun a ↦ by
  unfold integralScalarImage restrictedMatrixImage at *
  rw [← ClosedSubspaceSystem.shift_map_closed _ _ hS]
  exact (ClosedSubspaceSystem.shift_le_shift_iff_closed _ (T.map_mem_closed _ _ hS) hS).2 (h a)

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
  exact Submodule.sum_mem _ fun i hi ↦ SetLike.le_def.mp (Finset.le_sup hi) (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hx))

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

open ClosedSubspaceSystem in
theorem ComplementaryIntegralBlocks.rel_block_base_ne_top_of_inside {T : ClosedSubspaceSystem} {ω : Module.Basis D ℤ O} {f : ℕ} (B : ComplementaryIntegralBlocks T ω f) {κ}
    [Fintype κ] {X} (h : B.HasFiniteSupportBound X) : T.rel X (B.u κ) ≠ ∞ := by
  obtain ⟨φ, hφ, hFunctionalOnStep⟩ := ((h.eventually (gt_mem_nhds zero_lt_one)).and (eventually_ge_atTop (0 : ℝ))).exists
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_lt hφ, (by
    have e := rel_shift_closed_eq φ (T.shift_mem_closed (-φ) _ (B.main_block_mem_closed (κ := κ))) (B.main_block_mem_closed (κ := κ))
    rw [← shift_add_closed _ _ B.main_block_mem_closed, add_neg_cancel, shift_zero_closed B.main_block_mem_closed] at e
    rw [← e, (B.pure κ).rel_shift_closed_eq hFunctionalOnStep]
    simp)⟩) (T.rel_triangle_bound _ _ _)

namespace RelativeRankClosedness

/-- A relative-rank limit of a sequence of closed subspaces belongs to the closed sublattice. -/
theorem mem_closed_of_symmetric_rel_tendsto {T : ClosedSubspaceSystem} {ι : Type} [Fintype ι] (X : ℕ → T.Sub ι) (Y : T.Sub ι)
    (hX : ∀ n, X n ∈ T.C ι) (h : Tendsto (fun n ↦ T.rel (X n) Y + T.rel Y (X n)) atTop (𝓝 0)) :
    Y ∈ T.C ι := by
  have ho : T.o.pow ι ∈ T.C ι := ClosedSubspaceSystem.base_pow_mem_closed
  obtain ⟨Y', hY', hc⟩ := T.limit (fun n ↦ Y ⊔ T.approx_tensor_pow n (T.o.pow ι)) (fun N ↦ T.closed (fun n ↦ X n ⊔ T.approx_tensor_pow N (T.o.pow ι)) _ (fun n ↦ T.truncateAtLevel_mem_lattice N _ (hX n))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ bot_le) fun n ↦ add_le_add (T.rel_sup_sup_le _ _ _) (T.rel_sup_sup_le _ _ _))) fun n ↦ by
    rw [sup_assoc, sup_eq_right.2 (ClosedSubspaceSystem.shift_anti_closed (by exact_mod_cast Nat.le_succ n) ho)]
  have hb1 : ∀ n, T.rel Y' (X n) ≤ T.rel Y (X n) := fun n ↦ by
    rw [T.rel_eq_iSup_truncate Y' hY' (X n) (hX n)]
    refine iSup_le fun φ ↦ ?_
    rw [sup_right_comm, hc φ, sup_right_comm, sup_assoc, T.rel_sup_right_eq]
    exact rel_antitone_target Y le_sup_left
  have hb2 : ∀ n, T.rel (X n) Y' ≤ T.rel (X n) Y := fun n ↦ by
    rw [T.rel_eq_iSup_truncate (X n) (hX n) Y' hY', iSup_le_iff]
    intro φ
    rw [sup_assoc, hc φ, T.rel_sup_right_eq]
    exact rel_antitone_target (X n) le_sup_left
  have e := le_antisymm (T.strict (le_antisymm (ge_of_tendsto' h fun n ↦ (T.rel_triangle_bound _ (X n) _).trans ((add_le_add le_rfl (hb2 n)).trans (add_comm _ _).le)) bot_le)) (T.strict (le_antisymm (ge_of_tendsto' h fun n ↦ (T.rel_triangle_bound _ (X n) _).trans ((add_le_add (hb1 n) le_rfl).trans (add_comm _ _).le)) bot_le))
  exact e ▸ hY'

end RelativeRankClosedness

namespace BlockDirectSumCalculus

open Classical in
theorem main_block_direct_sum_eq_reindex {T : ClosedSubspaceSystem} {ω : Module.Basis D ℤ O} {f : ℕ} (stableModel : RescaledStableCoordinateModel T ω f) (B : ComplementaryIntegralBlocks T ω f)
    ι κ [Fintype ι] [Fintype κ] :
    B.u (ι ⊕ κ) = ((B.u ι).degree_direct_sum_of_generated (B.u κ)).map (intEquivPermutationMatrix (Equiv.sumProdDistrib ι κ D).symm) := by
  rw [← stableModel.embed_block_base_pow_eq_main B (ι ⊕ κ), RankedSubquotientCalculus.subspace_pow_sum, stableModel.embed_direct_sum_eq_reindex, stableModel.embed_block_base_pow_eq_main, stableModel.embed_block_base_pow_eq_main]

end BlockDirectSumCalculus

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

theorem embed_block_shift_eq_shift {κ} [Fintype κ] {A} (hA : stableModel.J κ A ∈ T.C (κ × D)) r :
    stableModel.J κ (transportedBlockShift stableModel r A) = T.approx_tensor_pow r (stableModel.J κ A) := by
  classical
  exact stableModel.embed_chosen_stable_preimage (integral_scalar_stable_shift hA (stableModel.stable_coordinate_image_is_stable A) r)

theorem block_shift_mem_closed_sublattice {κ} [Fintype κ] {A : stableModel.Q.toSubspaceSystem.Sub κ} (hA : A ∈ closedBlockSublattice stableModel B κ) r :
    transportedBlockShift stableModel r A ∈ closedBlockSublattice stableModel B κ := by
  refine ⟨?_, ?_⟩ <;> rw [embed_block_shift_eq_shift hA.1]
  exacts [T.shift_mem_closed _ _ hA.1, ComplementaryIntegralBlocks.HasFiniteSupportBound.approx_tensor_pow B hA.1 hA.2 r]

theorem block_base_pow_mem_closed_sublattice (κ : Type) [Fintype κ] : (stableModel.blockBaseSubspace B).pow κ ∈ closedBlockSublattice stableModel B κ := by
  refine ⟨?_, ?_⟩ <;> rw [stableModel.embed_block_base_pow_eq_main]
  exacts [B.main_block_mem_closed, ComplementaryIntegralBlocks.main_block_is_asymptotically_inside B]

theorem block_base_pow_mem_finite_lattice (κ : Type) [Fintype κ] : (stableModel.blockBaseSubspace B).pow κ ∈ finiteBlockLattice stableModel B κ :=
  ⟨block_base_pow_mem_closed_sublattice κ, by rw [stableModel.embed_block_base_pow_eq_main, T.rel_eq_zero_of_le le_rfl]
                                              simp⟩

theorem embed_shift_block_base_pow (κ : Type) [Fintype κ] r :
    stableModel.J κ (transportedBlockShift stableModel r ((stableModel.blockBaseSubspace B).pow κ)) = T.approx_tensor_pow r (B.u κ) := by
  rw [embed_block_shift_eq_shift (block_base_pow_mem_closed_sublattice κ).1, stableModel.embed_block_base_pow_eq_main]

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem transported_block_shift_add s t {A} (hA : A ∈ closedBlockSublattice stableModel B κ) :
    transportedBlockShift stableModel (s + t) A = transportedBlockShift stableModel s (transportedBlockShift stableModel t A) := by
  apply (stableModel.J κ).injective
  rw [embed_block_shift_eq_shift hA.1, embed_block_shift_eq_shift (block_shift_mem_closed_sublattice hA t).1, embed_block_shift_eq_shift hA.1, ClosedSubspaceSystem.shift_add_closed _ _ hA.1]

theorem transported_block_shift_zero {A} (hA : A ∈ closedBlockSublattice stableModel B κ) : transportedBlockShift stableModel 0 A = A := by
  apply (stableModel.J κ).injective
  rw [embed_block_shift_eq_shift hA.1, ClosedSubspaceSystem.shift_zero_closed hA.1]

theorem transported_block_shift_le_iff r {A A'} (hA : A ∈ closedBlockSublattice stableModel B κ) (hA' : A' ∈ closedBlockSublattice stableModel B κ) :
    transportedBlockShift stableModel r A ≤ transportedBlockShift stableModel r A' ↔ A ≤ A' := by
  rw [← (stableModel.J κ).le_iff_le, embed_block_shift_eq_shift hA.1, embed_block_shift_eq_shift hA'.1, ClosedSubspaceSystem.shift_le_shift_iff_closed _ hA.1 hA'.1, (stableModel.J κ).le_iff_le]

theorem rel_main_block_shift_ne_top r : T.rel (B.u κ) (T.approx_tensor_pow r (B.u κ)) ≠ ∞ := by
  rcases le_or_gt 0 r with hr | hr
  · rw [(B.pure κ).rel_shift_closed_eq hr]
    simp
  · rw [T.rel_eq_zero_of_le ((ClosedSubspaceSystem.shift_zero_closed B.main_block_mem_closed).symm.trans_le (ClosedSubspaceSystem.shift_anti_closed hr.le B.main_block_mem_closed))]
    simp

theorem block_shift_mem_finite_lattice {A} (hA : A ∈ finiteBlockLattice stableModel B κ) r : transportedBlockShift stableModel r A ∈ finiteBlockLattice stableModel B κ := by
  refine ⟨block_shift_mem_closed_sublattice hA.1 r, ?_⟩
  rw [embed_block_shift_eq_shift hA.1.1]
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

theorem bot_mem_closed_block_sublattice : (⊥ : stableModel.Q.toSubspaceSystem.Sub κ) ∈ closedBlockSublattice stableModel B κ := by
  refine ⟨?_, ?_⟩ <;> rw [stableModel.stable_coordinate_embed_bot]
  exacts [T.bot_mem' _, ComplementaryIntegralBlocks.HasFiniteSupportBound.mono B B.main_block_is_asymptotically_inside bot_le]

theorem matrix_image_mem_closed_block (t : Matrix κ ι ℤ) : ∀ S ∈ closedBlockSublattice stableModel B ι, S.map t ∈ closedBlockSublattice stableModel B κ := by
  intro S hS
  refine ⟨?_, ?_⟩ <;> rw [stableModel.embed_int_matrix_image]
  exacts [T.map_mem_closed _ _ hS.1, ComplementaryIntegralBlocks.HasFiniteSupportBound.ofComparison B hS.2 (toshiftedReference t)]

theorem inf_comap_mem_closed_block (t : Matrix κ ι ℤ) : ∀ S ∈ closedBlockSublattice stableModel B ι, ∀ S' ∈ closedBlockSublattice stableModel B κ, S ⊓ S'.pullbackTensorValuation t ∈ closedBlockSublattice stableModel B ι := by
  intro S hS S' hS'
  refine ⟨?_, ?_⟩ <;> rw [stableModel.stable_coordinate_embed_inf, stableModel.embed_int_matrix_comap]
  exacts [T.inf_comap_mem_closed _ _ hS.1 _ hS'.1, ComplementaryIntegralBlocks.HasFiniteSupportBound.mono B hS.2 inf_le_left]

open ENNReal in
theorem finite_block_rel_base_both_directions (hf : 0 < f) : ∀ A ∈ finiteBlockLattice stableModel B κ,
    stableModel.Q.rel A ((stableModel.blockBaseSubspace B).pow κ) ≠ ∞ ∧ stableModel.Q.rel ((stableModel.blockBaseSubspace B).pow κ) A ≠ ∞ := by
  intro A hA
  rw [stableModel.isometric_pair_rel_eq hf, stableModel.isometric_pair_rel_eq hf, stableModel.embed_block_base_pow_eq_main]
  exact ⟨mul_ne_top (inv_ne_top.2 (by positivity)) (B.rel_block_base_ne_top_of_inside hA.1.2), mul_ne_top (inv_ne_top.2 (by positivity)) hA.2⟩

theorem inf_comap_mem_finite_block (t : Matrix κ ι ℤ) : ∀ A ∈ finiteBlockLattice stableModel B ι, ∀ A' ∈ finiteBlockLattice stableModel B κ, A ⊓ A'.pullbackTensorValuation t ∈ finiteBlockLattice stableModel B ι := by
  intro A hA A' hA'
  refine ⟨inf_comap_mem_closed_block t A hA.1 A' hA'.1, ?_⟩
  rw [stableModel.stable_coordinate_embed_inf, stableModel.embed_int_matrix_comap]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA.2, ?_⟩) (rel_inf_target_le_add _ _ _)
  exact ne_top_of_le_ne_top hA'.2 ((T.rel_le_rel_of_left_le (SubspaceSystem.Sub.subspace_map_le_iff_le_pullback.1 (B.op (toshiftedReference t))) _).trans (RelativeRankSubspaceSystem.rel_matrix_comap_le _ _ _ _))

theorem map_sup_mem_finite_block (t : Matrix κ ι ℤ) : ∀ A ∈ finiteBlockLattice stableModel B ι, ∀ A' ∈ finiteBlockLattice stableModel B κ, A.map t ⊔ A' ∈ finiteBlockLattice stableModel B κ := by
  intro A hA A' hA'
  refine ⟨(closedBlockSublattice stableModel B κ).sup_mem (matrix_image_mem_closed_block t A hA.1) hA'.1, ?_⟩
  rw [stableModel.stable_coordinate_embed_sup]
  exact ne_top_of_le_ne_top hA'.2 (rel_antitone_target _ le_sup_right)

/-- Matrix images and pullbacks along a right inverse preserve membership in the finite block lattice. -/
theorem block_map_comap_mem_of_right_inv [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : t * s = 1) :
    (∀ A ∈ finiteBlockLattice stableModel B ι, A.map t ∈ finiteBlockLattice stableModel B κ) ∧ ∀ A ∈ finiteBlockLattice stableModel B ι, A.pullbackTensorValuation s ∈ finiteBlockLattice stableModel B κ := by
  refine ⟨fun A hA ↦ ⟨matrix_image_mem_closed_block t A hA.1, ?_⟩, fun A hA ↦ ⟨?_, ?_⟩⟩
  · have h1 := T.rel_le_rel_of_left_le ((stableModel.J κ).monotone (by
      calc (stableModel.blockBaseSubspace B).pow κ = ((stableModel.blockBaseSubspace B).pow κ).map (t * s) := by simp_all
        _ = (((stableModel.blockBaseSubspace B).pow κ).map s).map t := (SubspaceSystem.Sub.subspace_map_map_eq_mul _ _ _).symm
        _ ≤ ((stableModel.blockBaseSubspace B).pow ι).map t := SubspaceSystem.Sub.subspace_map_mono _ (by
          rw [← (stableModel.J ι).le_iff_le, stableModel.embed_int_matrix_image, stableModel.embed_block_base_pow_eq_main, stableModel.embed_block_base_pow_eq_main]
          exact B.op (toshiftedReference s)))) (stableModel.J κ (A.map t))
    rw [stableModel.embed_block_base_pow_eq_main, stableModel.embed_int_matrix_image, stableModel.embed_int_matrix_image, stableModel.embed_block_base_pow_eq_main] at h1
    rw [stableModel.embed_int_matrix_image]
    exact ne_top_of_le_ne_top hA.2 (h1.trans (RelativeRankSubspaceSystem.rel_image_le_of_val_control _ _ _ _))
  · rw [comap_right_inverse_eq_kernel_map h]
    exact matrix_image_mem_closed_block t _ (inf_comap_mem_closed_block _ A hA.1 ⊥ bot_mem_closed_block_sublattice)
  · rw [stableModel.embed_int_matrix_comap]
    exact ne_top_of_le_ne_top hA.2 ((T.rel_le_rel_of_left_le (SubspaceSystem.Sub.subspace_map_le_iff_le_pullback.1 (B.op (toshiftedReference s))) _).trans (RelativeRankSubspaceSystem.rel_matrix_comap_le _ _ _ _))

theorem finite_block_lattice_le_closed κ [Fintype κ] : finiteBlockLattice stableModel B κ ≤ closedBlockSublattice stableModel B κ := fun _ hA ↦ hA.1

theorem block_shift_le_self_of_nonneg t (ht : 0 ≤ t) : ∀ S ∈ closedBlockSublattice stableModel B κ, transportedBlockShift stableModel t S ≤ S := by
  intro S hS
  rw [← (stableModel.J κ).le_iff_le, embed_block_shift_eq_shift hS.1]
  exact T.shift_le_self_of_nonneg t ht _ hS.1

theorem block_shift_sup_shifted_base (t φ : ℝ) : ∀ S ∈ closedBlockSublattice stableModel B κ, transportedBlockShift stableModel t S ⊔ transportedBlockShift stableModel φ ((stableModel.blockBaseSubspace B).pow κ) =
    transportedBlockShift stableModel t (S ⊔ transportedBlockShift stableModel (φ - t) ((stableModel.blockBaseSubspace B).pow κ)) := by
  intro S hS
  have ho := block_base_pow_mem_closed_sublattice (stableModel := stableModel) (B := B) κ
  apply (stableModel.J κ).injective
  rw [stableModel.stable_coordinate_embed_sup, embed_block_shift_eq_shift hS.1, embed_shift_block_base_pow, embed_block_shift_eq_shift ((closedBlockSublattice stableModel B κ).sup_mem hS (block_shift_mem_closed_sublattice ho _)).1, stableModel.stable_coordinate_embed_sup, embed_shift_block_base_pow,

    ClosedSubspaceSystem.shift_sup_closed _ hS.1 (T.shift_mem_closed _ _ B.main_block_mem_closed), ← ClosedSubspaceSystem.shift_add_closed _ _ B.main_block_mem_closed, add_sub_cancel]

theorem sup_shift_base_mem_finite_block (φ : ℝ) : ∀ S ∈ closedBlockSublattice stableModel B κ, S ⊔ transportedBlockShift stableModel φ ((stableModel.blockBaseSubspace B).pow κ) ∈ finiteBlockLattice stableModel B κ := by
  intro S hS
  refine ⟨(closedBlockSublattice stableModel B κ).sup_mem hS (block_shift_mem_closed_sublattice (block_base_pow_mem_closed_sublattice κ) _), ?_⟩
  rw [stableModel.stable_coordinate_embed_sup, embed_shift_block_base_pow]
  exact ne_top_of_le_ne_top (rel_main_block_shift_ne_top φ) (rel_antitone_target _ le_sup_right)

theorem block_shift_sup r {A A'} (hA : A ∈ closedBlockSublattice stableModel B κ) (hA' : A' ∈ closedBlockSublattice stableModel B κ) :
    transportedBlockShift stableModel r (A ⊔ A') = transportedBlockShift stableModel r A ⊔ transportedBlockShift stableModel r A' := by
  apply (stableModel.J κ).injective
  rw [embed_block_shift_eq_shift ((closedBlockSublattice stableModel B κ).sup_mem hA hA').1, stableModel.stable_coordinate_embed_sup, stableModel.stable_coordinate_embed_sup, embed_block_shift_eq_shift hA.1, embed_block_shift_eq_shift hA'.1, ClosedSubspaceSystem.shift_sup_closed _ hA.1 hA'.1]

theorem block_shift_matrix_image r (t : Matrix κ ι ℤ) {A} (hA : A ∈ closedBlockSublattice stableModel B ι) :
    transportedBlockShift stableModel r (A.map t) = (transportedBlockShift stableModel r A).map t := by
  apply (stableModel.J κ).injective
  rw [embed_block_shift_eq_shift (matrix_image_mem_closed_block t A hA).1, stableModel.embed_int_matrix_image, stableModel.embed_int_matrix_image, embed_block_shift_eq_shift hA.1]
  exact ClosedSubspaceSystem.shift_map_closed _ _ hA.1

theorem block_shift_inf_comap r t {A} (hA : A ∈ closedBlockSublattice stableModel B ι)
    {A'} (hA' : A' ∈ closedBlockSublattice stableModel B κ) :
    transportedBlockShift stableModel r (A ⊓ A'.pullbackTensorValuation t) = transportedBlockShift stableModel r A ⊓ (transportedBlockShift stableModel r A').pullbackTensorValuation t := by
  apply (stableModel.J ι).injective
  rw [embed_block_shift_eq_shift (inf_comap_mem_closed_block t A hA A' hA').1, stableModel.stable_coordinate_embed_inf, stableModel.stable_coordinate_embed_inf, stableModel.embed_int_matrix_comap, stableModel.embed_int_matrix_comap, embed_block_shift_eq_shift hA.1, embed_block_shift_eq_shift hA'.1]
  exact ClosedSubspaceSystem.shift_inf_comap_closed _ _ hA.1 hA'.1

theorem transported_block_shift_bot (r : ℝ) : transportedBlockShift stableModel r (⊥ : stableModel.Q.toSubspaceSystem.Sub κ) = ⊥ := by
  apply (stableModel.J κ).injective
  rw [embed_block_shift_eq_shift (by
    rw [stableModel.stable_coordinate_embed_bot]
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
  rw [embed_block_shift_eq_shift (by
    rw [stableModel.embed_direct_sum_eq_reindex]
    exact T.map_mem_closed _ _ (T.directSum_mem_closed _ hA.1 _ hA'.1)), stableModel.embed_direct_sum_eq_reindex, stableModel.embed_direct_sum_eq_reindex, embed_block_shift_eq_shift hA.1, embed_block_shift_eq_shift hA'.1,
    ClosedSubspaceSystem.shift_map_closed _ _ (T.directSum_mem_closed _ hA.1 _ hA'.1), ClosedSubspaceSystem.shift_directSum_closed _ hA.1 hA'.1]

theorem block_shift_order_iso_add (s t : ℝ) κ [Fintype κ] (A : finiteBlockLattice stableModel B κ) :
    transportedShift stableModel B (s + t) κ A = transportedShift stableModel B s κ (transportedShift stableModel B t κ A) := by
  apply Subtype.ext
  rw [block_shift_order_iso_apply, block_shift_order_iso_apply, block_shift_order_iso_apply, neg_add, transported_block_shift_add _ _ A.2.1]

theorem block_shift_order_iso_preserves_rel (hf : 0 < f) (s : ℝ) κ [Fintype κ] A A' :
    stableModel.Q.rel (transportedShift stableModel B s κ A).1 (transportedShift stableModel B s κ A').1 = stableModel.Q.rel A.1 A'.1 := by
  rw [block_shift_order_iso_apply, block_shift_order_iso_apply, stableModel.isometric_pair_rel_eq hf, stableModel.isometric_pair_rel_eq hf, embed_block_shift_eq_shift A.2.1.1, embed_block_shift_eq_shift A'.2.1.1,
    ClosedSubspaceSystem.rel_shift_closed_eq _ A.2.1.1 A'.2.1.1]

/-- A nonnegative order shift enlarges the modeled base, with relative rank equal to the shift multiplied by the arity. -/
theorem block_base_le_shift_and_rel_eq (hf : 0 < f) (s : ℝ) κ [Fintype κ] (hs : 0 ≤ s) :
    (stableModel.blockBaseSubspace B).pow κ ≤ (transportedShift stableModel B s κ ⟨_, block_base_pow_mem_finite_lattice κ⟩).1 ∧
    stableModel.Q.rel (transportedShift stableModel B s κ ⟨_, block_base_pow_mem_finite_lattice κ⟩).1 ((stableModel.blockBaseSubspace B).pow κ) = ENNReal.ofReal (s * Fintype.card κ) := by
  have hm : T.approx_tensor_pow (-s) (B.u κ) ∈ T.C (κ × D) := T.shift_mem_closed _ _ B.main_block_mem_closed
  have e : B.u κ = T.approx_tensor_pow s (T.approx_tensor_pow (-s) (B.u κ)) := by
    rw [← ClosedSubspaceSystem.shift_add_closed _ _ B.main_block_mem_closed, add_neg_cancel, ClosedSubspaceSystem.shift_zero_closed B.main_block_mem_closed]
  rw [block_shift_order_iso_apply, ← (stableModel.J κ).le_iff_le, stableModel.isometric_pair_rel_eq hf, embed_shift_block_base_pow, stableModel.embed_block_base_pow_eq_main, ← ClosedSubspaceSystem.rel_shift_closed_eq s hm B.main_block_mem_closed, ← e, (B.pure κ).rel_shift_closed_eq hs, B.rk, mul_left_comm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top f), one_mul]
  exact ⟨e.trans_le (T.shift_le_self_of_nonneg s hs _ hm), rfl⟩


/-- The finite block lattice is closed under convergence in symmetric relative rank. -/
theorem finite_block_lattice_is_closed (hf : 0 < f) {ι : Type} [Fintype ι] (A : ℕ → stableModel.Q.toSubspaceSystem.Sub ι) (A' : stableModel.Q.toSubspaceSystem.Sub ι)
    (hA : ∀ n, A n ∈ finiteBlockLattice stableModel B ι)
    (h : Tendsto (fun n ↦ stableModel.Q.rel (A n) A' + stableModel.Q.rel A' (A n)) atTop (𝓝 0)) : A' ∈ finiteBlockLattice stableModel B ι := by
  have hT : Tendsto (fun n ↦ T.rel (stableModel.J ι (A n)) (stableModel.J ι A') + T.rel (stableModel.J ι A') (stableModel.J ι (A n)))
      atTop (𝓝 0) := by
    simp_rw [stableModel.embed_rel_eq_scale_mul, ← mul_add]
    simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.natCast_ne_top f))
  obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 hT) 1 zero_lt_one).exists
  refine ⟨⟨RelativeRankClosedness.mem_closed_of_symmetric_rel_tendsto _ _ (fun n ↦ (hA n).1.1) hT, ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_⟩, ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(hA n).2, by aesop⟩) (T.rel_triangle_bound _ (stableModel.J ι (A n)) _)⟩
  obtain ⟨m, hm⟩ := ((ENNReal.tendsto_nhds_zero.1 hT) (ε / 2) (ENNReal.half_pos hε.ne')).exists
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 (hA m).1.2) (ε / 2) (ENNReal.half_pos hε.ne')] with φ hφ
  exact (T.rel_triangle_bound _ _ _).trans ((add_le_add (le_add_self.trans hm) hφ).trans (ENNReal.add_halves ε).le)

open ClosedSubspaceSystem in
/-- A compatible sequence of finite block truncations has a closed block limit with exactly the prescribed truncations. -/
theorem exists_block_limit_of_truncations (hf : 0 < f) {ι : Type} [Fintype ι] (S : ℕ → stableModel.Q.toSubspaceSystem.Sub ι) (hS : ∀ n, S n ∈ finiteBlockLattice stableModel B ι)
    (h : ∀ n : ℕ, S n = S (n + 1) ⊔ transportedBlockShift stableModel (n : ℝ) ((stableModel.blockBaseSubspace B).pow ι)) :
    ∃ S' ∈ closedBlockSublattice stableModel B ι, ∀ n : ℕ, S' ⊔ transportedBlockShift stableModel (n : ℝ) ((stableModel.blockBaseSubspace B).pow ι) = S n := by
  classical
  have hu := B.main_block_mem_closed (κ := ι)
  have hu' := B.complement_block_mem_closed (κ := ι)
  have hXC := fun n ↦ (hS n).1.1
  have hI := fun n ↦ (hS n).1.2
  have hX : ∀ n : ℕ, stableModel.J ι (S n) = stableModel.J ι (S (n + 1)) ⊔ T.approx_tensor_pow n (B.u ι) := fun n ↦ by
    rw [h n, stableModel.stable_coordinate_embed_sup, embed_shift_block_base_pow]
  have hanti : Antitone fun n ↦ stableModel.J ι (S n) := antitone_nat_of_succ_le fun k ↦ le_sup_left.trans (hX k).ge
  obtain ⟨U, hUC, hU⟩ := T.limit (fun N ↦ stableModel.J ι (S N) ⊔ T.approx_tensor_pow N (B.u' ι)) (fun N ↦ by
    refine (mem_lattice_iff_rel_base_ne_top ((T.C _).sup_mem (hXC N) (T.shift_mem_closed _ _ hu'))).2 ?_
    rw [← B.sup ι]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top (hS N).2 (rel_antitone_target _ le_sup_left), ne_top_of_le_ne_top ?_ (rel_antitone_target _ le_sup_right)⟩) (rel_sup_source_le_add _ _ _)
    rw [(B.pure' ι).rel_shift_closed_eq (Nat.cast_nonneg N)]
    exact ENNReal.ofReal_ne_top) fun n ↦ by
    rw [B.action_fixes_shift_base_pow, hX n, sup_assoc, sup_assoc, sup_eq_right.2 ((shift_anti_closed (by exact_mod_cast Nat.le_succ n) hu').trans le_sup_right)]
  have hL := ComplementaryIntegralBlocks.HasFiniteSupportBound.mono B (hI 0) (le_of_forall_le_nat_truncate hUC (hXC 0) fun φ ↦ le_sup_left.trans ((hU φ).trans_le (sup_le_sup (hanti (Nat.zero_le φ)) (le_sup_right.trans (B.action_fixes_shift_base_pow _).ge))))
  have hBlockTruncationIdentity : ∀ n : ℕ, U ⊔ T.approx_tensor_pow n (B.u ι) = stableModel.J ι (S n) := by
    intro n
    have hJ : B.HasFiniteSupportBound (U ⊔ T.approx_tensor_pow n (B.u ι)) :=
      ComplementaryIntegralBlocks.HasFiniteSupportBound.join_closed B hL (ComplementaryIntegralBlocks.HasFiniteSupportBound.approx_tensor_pow B hu B.main_block_is_asymptotically_inside _)
    have he : U ⊔ T.approx_tensor_pow n (B.u ι) ⊔ T.approx_tensor_pow n (B.u' ι) = stableModel.J ι (S n) ⊔ T.approx_tensor_pow n (B.u' ι) := by
      rw [sup_assoc, ← B.action_fixes_shift_base_pow, hU]
    have h1 := B.rel_sup_shifted_complement_eq hJ (hI n) n
    have h2 := B.rel_sup_shifted_complement_eq (hI n) hJ n
    rw [he, T.rel_eq_zero_of_le le_rfl] at h1 h2
    exact le_antisymm (T.strict h1.symm) (T.strict h2.symm)
  have hc := stableModel.embed_chosen_stable_preimage fun a ↦ le_of_forall_le_nat_truncate (T.map_mem_closed _ _ hUC) hUC fun φ ↦
    (SubspaceSystem.Sub.subspace_map_mono _ (le_sup_left.trans (hU φ).le)).trans ((integral_scalar_stable_sup T ω (stableModel.stable_coordinate_image_is_stable _) (integral_scalar_stable_shift hu' (B.complement_scalar_stable ι) _) a).trans (hU φ).ge)
  refine ⟨stableModel.chooseStablePreimage U, ⟨by rw [hc]; exact hUC, by rw [hc]; exact hL⟩, fun n ↦ (stableModel.J ι).injective ?_⟩
  rw [stableModel.stable_coordinate_embed_sup, embed_shift_block_base_pow, hc, hBlockTruncationIdentity n]

open ComplementaryIntegralBlocks in
/-- The relative rank of two closed block subspaces
 is the supremum of the ranks computed after adjoining deeper base shifts. -/
theorem block_rel_eq_iSup_truncated_rel (hf : 0 < f) {ι : Type} [Fintype ι] : ∀ S ∈ closedBlockSublattice stableModel B ι, ∀ S' ∈ closedBlockSublattice stableModel B ι,
    stableModel.Q.rel S S' = ⨆ φ : ℕ, stableModel.Q.rel (S ⊔ S' ⊔ transportedBlockShift stableModel (φ : ℝ) ((stableModel.blockBaseSubspace B).pow ι))
      (S' ⊔ transportedBlockShift stableModel (φ : ℝ) ((stableModel.blockBaseSubspace B).pow ι)) := by
  intro S hS S' hS'
  rw [stableModel.isometric_pair_rel_eq hf S S', T.rel_eq_iSup_truncate _ hS.1 _ hS'.1, ENNReal.mul_iSup]
  refine iSup_congr fun φ ↦ ?_
  have hu : B.HasFiniteSupportBound (T.approx_tensor_pow (φ : ℝ) (B.u ι)) := HasFiniteSupportBound.approx_tensor_pow B B.main_block_mem_closed B.main_block_is_asymptotically_inside _
  rw [stableModel.isometric_pair_rel_eq hf, stableModel.stable_coordinate_embed_sup, stableModel.stable_coordinate_embed_sup, stableModel.stable_coordinate_embed_sup, embed_shift_block_base_pow, B.action_fixes_shift_base_pow]
  simp only [← sup_assoc]
  rw [B.rel_sup_shifted_complement_eq (HasFiniteSupportBound.join_closed B (HasFiniteSupportBound.join_closed B hS.2 hS'.2) hu) (HasFiniteSupportBound.join_closed B hS'.2 hu)]


/-- The sum of the two relative-rank tails against opposite base shifts tends to zero on the finite block lattice. -/
theorem tendsto_block_rel_shift_errors (hf : 0 < f) {ι : Type} [Fintype ι] : ∀ A ∈ finiteBlockLattice stableModel B ι, Tendsto (fun φ : ℝ ↦
    stableModel.Q.rel A (transportedBlockShift stableModel (-φ) ((stableModel.blockBaseSubspace B).pow ι)) + stableModel.Q.rel (transportedBlockShift stableModel φ ((stableModel.blockBaseSubspace B).pow ι)) A) atTop (𝓝 0) := by
  intro A hA
  have hL : stableModel.J ι A ⊔ B.u' ι ∈ T.L (ι × D) := by
    rw [ClosedSubspaceSystem.mem_lattice_iff_rel_base_ne_top ((T.C _).sup_mem hA.1.1 B.complement_block_mem_closed), ← B.sup ι]
    refine ne_top_of_le_ne_top ?_ (rel_sup_source_le_add _ _ _)
    rw [T.rel_eq_zero_of_le le_sup_right, add_zero]
    exact ne_top_of_le_ne_top hA.2 (rel_antitone_target _ le_sup_left)
  have e2 := stableModel.tendsto_rel_to_limit_rel hf (fun φ : ℝ ↦ transportedBlockShift stableModel φ ((stableModel.blockBaseSubspace B).pow ι)) (fun _ : ℝ ↦ A) (by
    simp only [embed_shift_block_base_pow]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails _ hL) (fun _ ↦ zero_le) fun φ ↦ ?_
    rw [← B.rel_sup_shifted_complement_eq (ComplementaryIntegralBlocks.HasFiniteSupportBound.approx_tensor_pow B B.main_block_mem_closed B.main_block_is_asymptotically_inside φ) hA.1.2 0, ClosedSubspaceSystem.shift_zero_closed B.complement_block_mem_closed, sup_comm _ (B.u' ι), T.rel_sup_eq_of_le le_sup_right]
    exact (T.rel_le_rel_of_left_le (le_sup_left.trans (B.action_fixes_shift_base_pow φ).ge) _).trans le_add_self)
  simpa using (stableModel.tendsto_rel_to_limit_rel hf (fun _ : ℝ ↦ A) (fun φ : ℝ ↦ transportedBlockShift stableModel (-φ) ((stableModel.blockBaseSubspace B).pow ι)) (by simpa only [embed_shift_block_base_pow, ComplementaryIntegralBlocks.HasFiniteSupportBound] using hA.1.2)).add e2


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
    exact (RelativeRankSubspaceSystem.rel_image_le_of_val_control _ _ _ _).trans_eq (T.rel_direct_sum_direct_sum _ _ _ _)

theorem direct_sum_mem_finite_block {ι κ : Type} [Fintype ι] [Fintype κ] : ∀ A ∈ finiteBlockLattice stableModel B ι, ∀ A' ∈ finiteBlockLattice stableModel B κ,
    A.degree_direct_sum_of_generated A' ∈ finiteBlockLattice stableModel B (ι ⊕ κ) := by
  intro A hA A' hA'
  refine ⟨direct_sum_mem_closed_block A hA.1 A' hA'.1, ?_⟩
  rw [stableModel.embed_direct_sum_eq_reindex, BlockDirectSumCalculus.main_block_direct_sum_eq_reindex stableModel B ι κ]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA.2, hA'.2⟩)
    ((RelativeRankSubspaceSystem.rel_image_le_of_val_control _ _ _ _).trans_eq (T.rel_direct_sum_direct_sum _ _ _ _))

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
  have e := fun φ ↦ scalar_image_eq_shift_on_prime_block T ω hT hε 𝔓 val rayClassCharacterData hP idempotent_sub_one_mem_prime_pow hε0 hu _ (hC φ) (integral_scalar_stable_inf _ _ hst (integral_scalar_stable_shift B.main_block_mem_closed (B.stable_of_generated_subspace κ) _)) φ inf_le_right a ha
  have hW : ∀ φ : ℝ, integralScalarImage T ω a (X ⊓ T.approx_tensor_pow (-φ) (B.u κ)) ≤ integralScalarImage T ω a X := fun φ ↦
    SubspaceSystem.Sub.subspace_map_mono _ inf_le_left
  have hlim := hIn.congr fun φ ↦ (T.rel_eq_rel_inf_right _ _).symm
  exact le_antisymm (T.strict (le_antisymm (ge_of_tendsto' hlim fun φ ↦ (rel_antitone_target _ ((e φ).trans_le ((ClosedSubspaceSystem.shift_le_shift_iff_closed _ (hC φ) hX).2 inf_le_left))).trans (RelativeRankSubspaceSystem.rel_image_le_of_val_control _ _ _ _)) bot_le))
    (T.strict (le_antisymm (ge_of_tendsto' hlim fun φ ↦ (rel_antitone_target _ (hW φ)).trans (by rw [e φ, ClosedSubspaceSystem.rel_shift_closed_eq _ hX (hC φ)])) bot_le))

end ShuktaAnalysis.Field
end
noncomputable section
namespace ShuktaAnalysis.Field.ScalarMatrixNorm

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

open Algebra in
theorem det_restrict_scalar_eq_norm_pow (ω : Module.Basis D ℤ O) {κ} [Fintype κ] [DecidableEq κ] (a : O) :
    (restrictScalarsMatrix ω (a • (1 : Matrix κ κ O))).det = norm ℤ a ^ Fintype.card κ := by
  have h : restrictScalarsMatrix ω (a • (1 : Matrix κ κ O)) =
      Matrix.kroneckerMap (· * ·) (1 : Matrix κ κ ℤ) (leftMulMatrix ω a) := by
    ext ⟨k, d⟩ ⟨i, c⟩
    rw [Matrix.kroneckerMap_apply, leftMulMatrix_eq_repr_mul]
    by_cases hki : k = i
    · subst hki
      simp [restrictScalarsMatrix]
    simp_all [restrictScalarsMatrix]
  rw [h, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul, norm_eq_matrix_det ω]

end ShuktaAnalysis.Field.ScalarMatrixNorm
namespace ShuktaAnalysis.Field.ScalarMatrixNorm

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

/-- An element of valuation one at the chosen prime and zero at the other primes has norm valuation equal to the residue degree. -/
theorem padic_val_norm_eq_residue_degree [IsDedekindDomain O] (ω : Module.Basis D ℤ O) (P : Nat.Primes)
    (𝔓 : Ideal O) [𝔓.IsPrime] f (hcard : Nat.card (O ⧸ 𝔓) = (P : ℕ) ^ f) a (hFirstConstraint : a ∈ 𝔓)
    (hSecondConstraint : a ∉ 𝔓 ^ 2) (ha : ∀ otherPrimeIdeal : Ideal O, otherPrimeIdeal.IsPrime → ((P : ℕ) : O) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → a ∉ otherPrimeIdeal) :
    padicValInt P (Algebra.norm ℤ a) = f := by
  haveI := Module.Free.of_basis ω
  haveI := Module.Finite.of_basis ω
  haveI : Infinite O := Module.Free.infinite ℤ O
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨I, hI⟩ : 𝔓 ∣ Ideal.span {a} := by simp_all
  have haI := hI ▸ Ideal.mem_span_singleton_self a
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    simp_all
  have hn : ¬ (P : ℕ) ∣ Ideal.absNorm I := by
    intro hd
    obtain ⟨Q, hQ, e, hQI⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' P.2 I hd
    have hpQ : ((P : ℕ) : O) ∈ Q := by
      have hp : ((P : ℕ) : ℤ) ∈ Q.under ℤ := e.symm ▸ Ideal.mem_span_singleton_self _
      simpa [Ideal.under, eq_intCast] using hp
    have hle := Ideal.dvd_iff_le.mp hQI
    by_cases he : Q = 𝔓
    · subst Q
      exact hSecondConstraint (by simpa [pow_two] using Ideal.mul_mono_right hle haI)
    · exact ha Q hQ.isPrime hpQ he (hle (Ideal.mul_le_right haI))
  have hnorm : (Algebra.norm ℤ a).natAbs = (P : ℕ) ^ f * Ideal.absNorm I := by
    rw [← Ideal.absNorm_span_singleton, hI, map_mul, Ideal.absNorm_apply 𝔓, Submodule.cardQuot_apply, hcard]
  rw [padicValInt, hnorm, padicValNat.mul (pow_ne_zero _ P.2.ne_zero)
    (mt Ideal.absNorm_eq_zero_iff.1 hI0), padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hn, add_zero]

end ShuktaAnalysis.Field.ScalarMatrixNorm
open scoped BigOperators ENNReal
open Filter Topology
namespace ShuktaAnalysis.Field
open Shukta

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem padic_idempotent_sequence_complement {P : ℕ} {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε) : IsPadicIdempotentSequence P (fun N ↦ 1 - ε N) := by
  intro N
  refine ⟨?_, ?_⟩
  · convert (hε N).1 using 1
    ring
  · convert neg_mem (hε N).2 using 1
    ring

open Ideal in
private theorem rB_exists_uniformizer {P : Nat.Primes} {𝔓 : Ideal O} {val : O → ℕ}
    (rayClassCharacterData : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (hp0 : ((P : ℕ) : O) ≠ 0) {ε : ℕ → O} (idempotent_sub_one_mem_prime_pow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (otherPrimeIdeal : Ideal O), otherPrimeIdeal.IsPrime → ((P : ℕ) : O) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → ε N ∈ otherPrimeIdeal ^ N) :
    ∃ a : O, a ≠ 0 ∧ val a = 1 ∧ a ∈ 𝔓 ∧ a ∉ 𝔓 ^ 2 ∧
      ∀ otherPrimeIdeal : Ideal O, otherPrimeIdeal.IsPrime → ((P : ℕ) : O) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → a ∉ otherPrimeIdeal := by
  let p := ((P : ℕ) : O)
  let a := p * ε 2 + (1 - ε 2)
  have hd : a - p ∈ 𝔓 ^ 2 := by
    convert mul_mem_left _ (p - 1) (idempotent_sub_one_mem_prime_pow 2) using 1
    dsimp [a]
    ring
  have h2 : a ∉ 𝔓 ^ 2 := fun h ↦ by
    have hh : val p = 1 := hP
    have := (rayClassCharacterData p hp0 2).1 (by simpa using (𝔓 ^ 2).sub_mem h hd)
    omega
  have hP1 : p ∈ 𝔓 := by simpa using (rayClassCharacterData p hp0 1).2 hP.ge
  have h1 : a ∈ 𝔓 := by simpa using 𝔓.add_mem (pow_le_self two_ne_zero hd) hP1
  have ha0 : a ≠ 0 := fun h ↦ h2 (h ▸ (𝔓 ^ 2).zero_mem)
  refine ⟨a, ha0, ?_, h1, h2, fun Q hQ hPQ hne hm ↦ hQ.ne_top ((eq_top_iff_one _).2 ?_)⟩
  · have := (rayClassCharacterData a ha0 1).1 (by simpa using h1)
    have := (rayClassCharacterData a ha0 2).not.1 h2
    omega
  · convert Q.sub_mem hm (Q.mul_mem_left (p - 1) (pow_le_self two_ne_zero (hε0 2 Q hQ hPQ hne))) using 1
    dsimp [a]
    ring

private theorem rB_sup_inf {α : Type*} [Lattice α] [OrderBot α] [IsModularLattice α] {X Y U U' : α} (h : U ⊓ U' = ⊥) (hX : X ≤ U) (hY : Y ≤ U') :
    (X ⊔ Y) ⊓ U = X := by
  rw [sup_inf_assoc_of_le _ hX, eq_bot_iff.2 ((inf_le_inf_right _ hY).trans ((inf_comm _ _).trans h).le), sup_bot_eq]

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
  shift_map_sup_eq s {ι κ} _ _ t A A' := by exact (block_shift_sup _ (matrix_image_mem_closed_block t _ A.2.1) A'.2.1).trans (congrArg (· ⊔ _) (block_shift_matrix_image _ t A.2.1))
  shift_inf_comap_eq s {ι κ} _ _ t A A' := by exact block_shift_inf_comap _ t A.2.1 A'.2.1
  shift_map_and_comap_of_right_inv r {ι κ} _ _ _ t s h A := by
    classical
    exact ⟨block_shift_matrix_image _ t A.2.1, block_shift_comap_of_right_inv _ h A.2.1⟩
  shift_directSum_eq r {ι κ} _ _ A A' := by exact block_shift_direct_sum _ A.2.1 A'.2.1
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
  rw [embed_block_shift_eq_shift (iso_matrix_image_mem_closed_block t S hS).1, embed_iso_coefficient_matrix_image, embed_iso_coefficient_matrix_image, embed_block_shift_eq_shift hS.1]
  exact ClosedSubspaceSystem.shift_map_closed _ _ hS.1

theorem block_shift_iso_inf_comap r t {S} (hS : S ∈ closedBlockSublattice stableModel B κ)
    {S'} (hS' : S' ∈ closedBlockSublattice stableModel B κ') :
    transportedBlockShift stableModel r (S ⊓ stableModel.iso κ (((stableModel.iso κ').symm S').pullbackTensorValuation t)) =
      transportedBlockShift stableModel r S ⊓ stableModel.iso κ (((stableModel.iso κ').symm (transportedBlockShift stableModel r S')).pullbackTensorValuation t) := by
  apply (stableModel.J κ).injective
  rw [embed_block_shift_eq_shift (iso_inf_comap_mem_closed_block t S hS S' hS').1, stableModel.stable_coordinate_embed_inf, stableModel.stable_coordinate_embed_inf, embed_iso_coefficient_comap, embed_iso_coefficient_comap, embed_block_shift_eq_shift hS.1, embed_block_shift_eq_shift hS'.1]
  exact ClosedSubspaceSystem.shift_inf_comap_closed _ _ hS.1 hS'.1

theorem iso_matrix_image_block_base_le (t : Matrix κ' κ O) :
    stableModel.iso κ' (((stableModel.iso κ).symm ((stableModel.blockBaseSubspace B).pow κ)).map t) ≤ (stableModel.blockBaseSubspace B).pow κ' := by
  rw [← (stableModel.J κ').le_iff_le, embed_iso_coefficient_matrix_image, stableModel.embed_block_base_pow_eq_main, stableModel.embed_block_base_pow_eq_main]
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
  haveI := Module.Free.of_basis ω
  have hε' := padic_idempotent_sequence_complement hε
  obtain ⟨u', hu'⟩ := exists_local_idempotent_images T ω hT hε'
  obtain ⟨a, ha0, hva, hFirstConstraint, hSecondConstraint, ha'⟩ := rB_exists_uniformizer rayClassCharacterData hP (by
    have e : ((P : ℕ) : O) = ((P : ℕ) : ℤ) • (1 : O) := by simp
    rw [e]
    exact smul_ne_zero (by exact_mod_cast P.2.ne_zero) one_ne_zero) idempotent_sub_one_mem_prime_pow hε0
  have statusFlagWeight := ScalarMatrixNorm.padic_val_norm_eq_residue_degree ω P 𝔓 f hcard a hFirstConstraint hSecondConstraint ha'
  have hN : Algebra.norm ℤ a ≠ 0 := fun h ↦ by simp_all
  refine ⟨{ u := u, u' := u'
            pure := fun κ _ ↦ (local_idem_image_saturated_stable T ω hT hε hu).1
            pure' := fun κ _ ↦ (local_idem_image_saturated_stable T ω hT hε' hu').1
            stable_of_generated_subspace := fun κ _ _ ↦ (local_idem_image_saturated_stable T ω hT hε hu).2
            complement_scalar_stable := fun κ _ _ ↦ (local_idem_image_saturated_stable T ω hT hε' hu').2
            op := fun t ↦ restricted_matrix_image_le_idem_block T ω hT hε hu t
            sup := fun κ _ ↦ (idempotent_image_complementary T ω hT hε hu hu').1
            inf := fun κ _ ↦ (idempotent_image_complementary T ω hT hε hu hu').2
            rk := fun κ _ ↦ ?_ }, rfl⟩
  have hmem := (hu κ).1
  have hpu := local_idem_image_saturated_stable T ω hT hε hu (κ := κ)
  have hA : integralScalarImage T ω a (u κ) = T.approx_tensor_pow 1 (u κ) := by
    rw [scalar_image_eq_shift_on_prime_block T ω hT hε 𝔓 val rayClassCharacterData hP idempotent_sub_one_mem_prime_pow hε0 hu (u κ) hmem hpu.2 0
      (le_of_eq (by rw [neg_zero, ClosedSubspaceSystem.shift_zero_closed hmem])) a ha0, hva, Nat.cast_one]
  obtain ⟨hsup, hinf⟩ := idempotent_image_complementary T ω hT hε hu hu' (κ := κ)
  have hImageComparison := T.shift_le_self_of_nonneg 1 zero_le_one _ hmem
  have hao : (T.o.pow (κ × D)).map (restrictScalarsMatrix ω (a • (1 : Matrix κ κ O))) = T.approx_tensor_pow 1 (u κ) ⊔ u' κ := by
    rw [← hsup, SubspaceSystem.Sub.subspace_map_sup]
    exact congrArg₂ (· ⊔ ·) hA (scalar_image_eq_self_on_other_block T ω hT hε 𝔓 idempotent_sub_one_mem_prime_pow hε0 hu' (u' κ) (hu' κ).1 (local_idem_image_saturated_stable T ω hT hε' hu' (κ := κ)).2 0
      (le_of_eq (by rw [neg_zero, ClosedSubspaceSystem.shift_zero_closed (hu' κ).1])) a ha')
  have hd := ScalarMatrixNorm.det_restrict_scalar_eq_norm_pow ω (κ := κ) a
  have hValidTagPairing : padicValInt P (restrictScalarsMatrix ω (a • (1 : Matrix κ κ O))).det = Fintype.card κ * f := by
    rw [hd, padicValInt, Int.natAbs_pow, padicValNat.pow]
    bound
  have key := hMatrixDetNeZero (restrictScalarsMatrix ω (a • (1 : Matrix κ κ O))) (by simp_all)
  have he := T.rel_eq_sup_add_inf_fixed hImageComparison (u' κ)
  rw [hinf, T.rel_eq_zero_of_le bot_le, add_zero] at he
  rw [hao, ← hsup, ← he, hValidTagPairing] at key
  rw [ClosedSubspaceSystem.endomorphismRank, SaturationCalculus.rel_saturated_shift_base_eq hpu.1 zero_le_one,
    key, ENNReal.toReal_natCast]
  grind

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
  closedBlockModel.M.embed_block_base_pow_eq_main closedBlockModel.B κ

theorem embed_closed_block_shift (r : ℝ) {κ} [Fintype κ] : ∀ S ∈ closedBlockModel.T'.C κ, closedBlockModel.J κ (closedBlockModel.T'.approx_tensor_pow r S) = T.approx_tensor_pow r (closedBlockModel.J κ S) :=
  fun _ hS ↦ ShiftedPrimeBlockConstruction.embed_block_shift_eq_shift hS.1 r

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
    rw [← a.map g _ _ hC]
    exact (a.app_le_app_iff_of_order_reflecting g (T.map_mem_closed _ _ hC) hC).2 h1
  have shift_scale_tendsto_atTop := closedBlockModel.M.embed_chosen_stable_preimage hst
  refine ⟨shift_scale_tendsto_atTop, ?_, ?_⟩ <;> rw [shift_scale_tendsto_atTop]
  · exact a.mem g _ hC
  · refine hlim.congr fun φ ↦ ?_
    rw [← a.rel g _ hC _ (T.shift_mem_closed (-φ) _ (hu κ).1), a.approx_tensor_pow g (-φ) _ (hu κ).1, local_action_fixes_idempotent_image T ω hT hε hu a g]

open Classical in
/-- Transports the ambient action to closed modeled subspaces and fixes subspaces outside the closed sublattice. -/
def transportClosedBlockAction (a : T.SubspaceSystemAction Γ) (g : Γ) {κ} [Fintype κ] (S : closedBlockModel.T'.Sub κ) :=
  if S ∈ closedBlockModel.T'.C κ then closedBlockModel.M.chooseStablePreimage (a.app g (closedBlockModel.J κ S)) else S

variable (hT : T.IsPadicScalingAt P) (hε : IsPadicIdempotentSequence P ε) (hu : IsIdempotentImageFamily T ω ε closedBlockModel.B.u) (a : T.SubspaceSystemAction Γ)
include hT hε hu

theorem embed_transported_block_action (g : Γ) {κ : Type} [Fintype κ] {S : closedBlockModel.T'.Sub κ} (hS : S ∈ closedBlockModel.T'.C κ) :
    closedBlockModel.J κ (closedBlockModel.transportClosedBlockAction a g S) = a.app g (closedBlockModel.J κ S) := by
  rw [transportClosedBlockAction, if_pos hS]
  exact (closedBlockModel.acted_image_has_closed_preimage hT hε hu a g hS).1

theorem block_action_mem_closed (g : Γ) {κ : Type} [Fintype κ] {S : closedBlockModel.T'.Sub κ} (hS : S ∈ closedBlockModel.T'.C κ) :
    closedBlockModel.transportClosedBlockAction a g S ∈ closedBlockModel.T'.C κ := by
  rw [transportClosedBlockAction, if_pos hS]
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
  exact a.map g _ _ hS.1

theorem block_action_inf_comap (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : closedBlockModel.T'.Sub ι}
    (hS : S ∈ closedBlockModel.T'.C ι) {B : closedBlockModel.T'.Sub κ} (hB : B ∈ closedBlockModel.T'.C κ) :
    closedBlockModel.transportClosedBlockAction a g (S ⊓ B.pullbackTensorValuation t) = closedBlockModel.transportClosedBlockAction a g S ⊓ (closedBlockModel.transportClosedBlockAction a g B).pullbackTensorValuation t := by
  apply (closedBlockModel.J ι).injective
  rw [closedBlockModel.embed_transported_block_action hT hε hu a g (closedBlockModel.T'.inf_comap_mem_closed t S hS B hB), closedBlockModel.M.stable_coordinate_embed_inf, closedBlockModel.M.stable_coordinate_embed_inf, closedBlockModel.M.embed_int_matrix_comap, closedBlockModel.M.embed_int_matrix_comap,
    closedBlockModel.embed_transported_block_action hT hε hu a g hS, closedBlockModel.embed_transported_block_action hT hε hu a g hB]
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
  mem g _ _ _ hS := closedBlockModel.block_action_mem_closed hT hε hu a g hS
  one _ hS := (closedBlockModel.J _).injective (by
    rw [closedBlockModel.embed_transported_block_action hT hε hu a 1 hS]
    exact a.one _ hS.1)
  mul g h _ _ _ hS := (closedBlockModel.J _).injective (by
    rw [closedBlockModel.embed_transported_block_action hT hε hu a (g * h) hS, closedBlockModel.embed_transported_block_action hT hε hu a g (closedBlockModel.block_action_mem_closed hT hε hu a h hS),
      closedBlockModel.embed_transported_block_action hT hε hu a h hS]
    exact a.mul g h _ hS.1)
  rel g _ _ _ hS _ hS' := closedBlockModel.block_action_preserves_rel hT hε hu a g hS hS'
  o g ι _ := (closedBlockModel.J ι).injective (by
    rw [closedBlockModel.embed_transported_block_action hT hε hu a g (ClosedSubspaceSystem.base_pow_mem_closed (ι := ι)), closedBlockModel.embed_base_pow_eq_block]
    classical
    exact local_action_fixes_idempotent_image T ω hT hε hu a g)
  sup g _ _ _ hS _ hS' := closedBlockModel.block_action_preserves_sup hT hε hu a g hS hS'
  map g _ _ _ _ t _ hS := closedBlockModel.block_action_matrix_image hT hε hu a g t hS
  inf_comap_mem_closed g _ _ _ _ t _ hS _ hB := closedBlockModel.block_action_inf_comap hT hε hu a g t hS hB
  degree_direct_sum_of_generated := by
    intro g ι κ _ _ S hS B hB
    classical
    have h1 : S.map (Matrix.fromRows (1 : Matrix ι ι ℤ) (0 : Matrix κ ι ℤ)) ∈ closedBlockModel.T'.C (ι ⊕ κ) :=
      closedBlockModel.T'.map_mem_closed _ S hS
    have h2 : B.map (Matrix.fromRows (0 : Matrix ι κ ℤ) (1 : Matrix κ κ ℤ)) ∈ closedBlockModel.T'.C (ι ⊕ κ) :=
      closedBlockModel.T'.map_mem_closed _ B hB
    rw [ShiftedLatticeCompletion.direct_sum_eq_sup_row_embeddings, ShiftedLatticeCompletion.direct_sum_eq_sup_row_embeddings, closedBlockModel.block_action_preserves_sup hT hε hu a g h1 h2, closedBlockModel.block_action_matrix_image hT hε hu a g _ hS,
      closedBlockModel.block_action_matrix_image hT hε hu a g _ hB]
  approx_tensor_pow g r _ _ _ hS := closedBlockModel.block_action_commutes_shift hT hε hu a g r hS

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

theorem integral_scalar_image_mono a {S S' : T.Sub (κ × D)} (h : S ≤ S') : integralScalarImage T ω a S ≤ integralScalarImage T ω a S' :=
  SubspaceSystem.Sub.subspace_map_mono _ h

theorem integral_scalar_image_sup a (S S' : T.Sub (κ × D)) :
    integralScalarImage T ω a (S ⊔ S') = integralScalarImage T ω a S ⊔ integralScalarImage T ω a S' :=
  SubspaceSystem.Sub.subspace_map_sup _ _ _

open SubspaceSystem in
theorem le_sup_scalar_images_of_add_eq_one a b (hab : a + b = 1) (X : T.Sub (κ × D)) :
    X ≤ integralScalarImage T ω a X ⊔ integralScalarImage T ω b X := by
  simpa only [hab, integral_scalar_image_one] using integral_scalar_add_image_le_sup T ω a b X

theorem scalar_idem_image_le_shift_of_mul_mem {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {η : ℕ → O}
    {v : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (statusFlagWeight : IsIdempotentImageFamily T ω η v) a N
    (h : a * η N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    integralScalarImage T ω a (v κ) ≤ T.approx_tensor_pow N (T.o.pow (κ × D)) := by
  refine (integral_scalar_image_mono T ω a (le_sup_left.trans ((statusFlagWeight κ).2 N).le)).trans ?_
  rw [integral_scalar_image_sup, integral_scalar_image_image_eq_mul]
  exact sup_le (scalar_image_le_of_prime_pow_ideal T ω hT N h) (ClosedSystemBasic.map_shift_base_pow_le _ _)

/-- Every closed stable subspace below the base is the join of its intersections with the two complementary idempotent blocks. -/
theorem stable_subspace_eq_sup_block_infs {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u)
    (hu' : IsIdempotentImageFamily T ω (fun N ↦ 1 - ε N) u')
    (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hSubspaceIntegralScalarStable : IsIntegralScalarStable T ω S) (hSo : S ≤ T.o.pow (κ × D)) :
    S = (S ⊓ u κ) ⊔ (S ⊓ u' κ) := by
  have p1 : ∀ N, ε N * (1 - ε N) ∈ Ideal.span {((P : ℕ) : O) ^ N} := fun N ↦ by
    convert neg_mem (hε N).1 using 1
    ring
  have hA : (S ⊔ u' κ) ⊓ u κ ≤ S := by
    refine ClosedSubspaceSystem.le_of_forall_le_nat_truncate ((T.C _).inf_mem ((T.C _).sup_mem hS (hu' κ).1) (hu κ).1) hS fun N ↦ ?_
    refine (le_sup_scalar_images_of_add_eq_one T ω (ε N) (1 - ε N) (add_sub_cancel _ _) _).trans (sup_le ?_ ?_)
    · refine (integral_scalar_image_mono T ω _ inf_le_left).trans ?_
      rw [integral_scalar_image_sup]
      exact sup_le_sup (hSubspaceIntegralScalarStable _) (scalar_idem_image_le_shift_of_mul_mem T ω hT hu' _ N (p1 N))
    · exact ((integral_scalar_image_mono T ω _ inf_le_right).trans
        (scalar_idem_image_le_shift_of_mul_mem T ω hT hu _ N (by rw [mul_comm]; exact p1 N))).trans le_sup_right
  have h1 := calc
    S ≤ (S ⊔ u' κ) ⊓ (u κ ⊔ u' κ) := le_inf le_sup_left (hSo.trans (idempotent_image_complementary T ω hT hε hu hu' (κ := κ)).1.ge)
    _ ≤ (S ⊔ u' κ) ⊓ u κ ⊔ u' κ := inf_sup_le_assoc_of_le _ le_sup_right
    _ ≤ _ := sup_le_sup_right (le_inf hA inf_le_right) _
  refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  calc S ≤ (S ⊓ u κ ⊔ u' κ) ⊓ S := le_inf h1 le_rfl
    _ = S ⊓ u κ ⊔ S ⊓ u' κ := by rw [sup_inf_assoc_of_le _ inf_le_left, inf_comm (u' κ)]

open SubspaceSystem in
/-- Matrix image of a closed stable subspace below the base commutes with taking its intersection with the main idempotent block. -/
theorem restricted_matrix_image_inf_block {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u)
    (hu' : IsIdempotentImageFamily T ω (fun N ↦ 1 - ε N) u')
    t (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hSubspaceIntegralScalarStable : IsIntegralScalarStable T ω S) (hSo : S ≤ T.o.pow (κ × D)) :
    restrictedMatrixImage T ω t S ⊓ u κ' = restrictedMatrixImage T ω t (S ⊓ u κ) := by
  have hX : restrictedMatrixImage T ω t (S ⊓ u κ) ≤ u κ' :=
    (Sub.subspace_map_mono _ inf_le_right).trans (restricted_matrix_image_le_idem_block T ω hT hε hu t)
  have hY : restrictedMatrixImage T ω t (S ⊓ u' κ) ≤ u' κ' :=
    (Sub.subspace_map_mono _ inf_le_right).trans (restricted_matrix_image_le_idem_block T ω hT (padic_idempotent_sequence_complement hε) hu' t)
  have e2 : restrictedMatrixImage T ω t S = restrictedMatrixImage T ω t (S ⊓ u κ) ⊔ restrictedMatrixImage T ω t (S ⊓ u' κ) := by
    conv_lhs => rw [(stable_subspace_eq_sup_block_infs T ω hT hε hu hu' S hS hSubspaceIntegralScalarStable hSo)]
    exact Sub.subspace_map_sup _ _ _
  rw [e2]
  exact rB_sup_inf (idempotent_image_complementary T ω hT hε hu hu' (κ := κ')).2 hX hY

/-- Relative rank between closed stable subspaces below the base is the sum of the relative ranks in the two complementary blocks. -/
theorem rel_eq_add_of_idempotent_blocks {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u)
    (hu' : IsIdempotentImageFamily T ω (fun N ↦ 1 - ε N) u')
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hSubspaceIntegralScalarStable : IsIntegralScalarStable T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (hSecondSubspaceScalarStable : IsIntegralScalarStable T ω S') (hSecondSubspaceLeBase : S' ≤ T.o.pow (κ × D)) :
    T.rel S S' = T.rel (S ⊓ u κ) (S' ⊓ u κ) + T.rel (S ⊓ u' κ) (S' ⊓ u' κ) := by
  let X := S ⊓ S'
  have hs := stable_subspace_eq_sup_block_infs T ω hT hε hu hu' S hS hSubspaceIntegralScalarStable hSo
  have hx := stable_subspace_eq_sup_block_infs T ω hT hε hu hu' X ((T.C _).inf_mem hS hS')
    (integral_scalar_stable_inf _ _ hSubspaceIntegralScalarStable hSecondSubspaceScalarStable) (inf_le_left.trans hSo)
  have hXS : X ≤ S := inf_le_left
  have hr := T.rel_add_eq_sup_add_inf (inf_le_inf_right (u κ) hXS) (inf_le_inf_right (u' κ) hXS)
  have hd : (S ⊓ u κ) ⊓ (S ⊓ u' κ) = ⊥ :=
    eq_bot_iff.2 ((inf_le_inf inf_le_right inf_le_right).trans
      (idempotent_image_complementary T ω hT hε hu hu' (κ := κ)).2.le)
  rw [← hs, ← hx, hd, T.rel_eq_zero_of_le bot_le, add_zero] at hr
  rw [← T.rel_eq_rel_inf_right S S', ← hr]
  congr 1 <;> apply T.rel_eq_of_inf_eq <;> dsimp [X] <;> grind

end ShuktaAnalysis.Field
end
noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ShuktaAnalysis.Field
open Shukta

section Stable
variable {O : Type} [CommRing O] {D : Type} [Fintype D] {T : ClosedSubspaceSystem}
  {ω : Module.Basis D ℤ O} {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

open SubspaceSystem in
theorem integral_scalar_stable_matrix_image [DecidableEq D] (t : Matrix κ' κ O) {A} (hA : IsIntegralScalarStable T ω A) :
    IsIntegralScalarStable T ω (restrictedMatrixImage T ω t A) := fun a ↦ by
  have hc : (a • (1 : Matrix κ' κ' O)) * t = t * (a • (1 : Matrix κ κ O)) := by
    simp
  unfold integralScalarImage restrictedMatrixImage
  rw [Sub.subspace_map_map_eq_mul, ← restrict_scalars_matrix_mul, hc, restrict_scalars_matrix_mul, ← Sub.subspace_map_map_eq_mul]
  exact Sub.subspace_map_mono _ (hA a)

end Stable

theorem int_matrix_map_local_base_le {T : ClosedSubspaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ] t :
    (T.o.pow ι).map t ≤ T.o.pow κ :=
  SubspaceSystem.Sub.matrix_map_pow_le _ _

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem rational_place_has_padic_scaling ℓ : (h.A.pl ℓ).T.IsPadicScalingAt ℓ := fun S hS q hq ↦ h.A.local_scalar_map_eq_valuation_shift ℓ S hS q hq

theorem to_field_scalar_matrix {κ} [Fintype κ] [DecidableEq κ] (a : 𝓞 L) :
    (toF (a • (1 : Matrix κ κ (𝓞 L))) : Matrix κ κ L) = (a : L) • (1 : Matrix κ κ L) := by
  ext i j
  by_cases hij : i = j <;> simp [toF, hij]

theorem matrix_map_smul_le {κ} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) (c : L) :
    S.map (c • (1 : Matrix κ κ L)) ≤ S := by
  simpa only [SubspaceSystem.Sub.subspace_map_one] using
    SubspaceSystem.Sub.matrix_map_smul_le c (1 : Matrix κ κ L) S

open SubspaceSystem in
theorem extended_scalar_image_eq_self {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) {c : L} (hc : c ≠ 0) :
    S.map (c • (1 : Matrix κ κ L)) = S := (Sub.matrix_map_unit_smul hc.isUnit 1 S).trans (Sub.subspace_map_one S)

theorem embed_integral_matrix_image {κ κ' : Type} [Fintype κ] [Fintype κ'] t S :
    h.e κ' (S.map (toF t)) = (h.e κ S).map (castIntMatrix ℚ (restrictScalarsMatrix h.ω t)) := by
  rw [h.e_map, restrict_scalars_matrix_integral_cast h.ω h.b h.b_eq]

theorem localized_restriction_is_scalar_stable ℓ {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    IsIntegralScalarStable (h.A.pl ℓ).T h.ω (h.A.localSubspaceOrderHom ℓ (h.e κ S)) := fun a ↦ by
  refine (h.A.local_matrix_image_le ℓ _ _).trans ((h.A.localSubspaceOrderHom ℓ).monotone ?_)
  rw [← h.embed_integral_matrix_image, to_field_scalar_matrix]
  exact OrderHomClass.mono (h.e κ) (h.matrix_map_smul_le S _)

theorem localized_extended_step_join_eq ℓ {U U'} (hU : U ∈ h.W.generatingFiltrationSteps) (hU' : U' ∈ h.W.generatingFiltrationSteps) :
    h.A.localSubspaceOrderHom ℓ (h.e Unit U ⊔ h.e Unit U') = h.A.localSubspaceOrderHom ℓ (h.e Unit U) ⊔ h.A.localSubspaceOrderHom ℓ (h.e Unit U') := by
  obtain ⟨x, a, hx, rfl⟩ := hU
  obtain ⟨x', a', hx', rfl⟩ := hU'
  rw [h.extended_realization_step x a hx, h.extended_realization_step x' a' hx', h.embed_scalar_extension_eq_copies, h.embed_scalar_extension_eq_copies, h.A.loc_pi_subspace_eq, h.A.loc_pi_subspace_eq]
  rw [← SubspaceSystem.Sub.indexed_subspace_product_sup, h.A.loc_pi_subspace_eq, h.exact ℓ _ ⟨x, a, hx, rfl⟩ _ ⟨x', a', hx', rfl⟩]
  exact SubspaceSystem.Sub.indexed_subspace_product_sup _ _

end Ext

end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field.PrimeBlockRank
open Shukta


variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : LiftedFiltration L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (primeBlockModel : PrimeBlockValuationModel (h.A.pl p.1.P).T h.ω p.1.P p.1.residueKernelIdeal f)

open ClosedSubspaceSystem in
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
    rB_exists_uniformizer primeBlockModel.mem_prime_pow_iff_le_valuation primeBlockModel.valuation_rational_prime_eq_one (Nat.cast_ne_zero.2 p.1.P.2.ne_zero) idempotent_sub_one_mem_prime_pow hε0
  have hDefectEstimate := h.scalar p.1.P S a ha0
  rw [ScalarMatrixNorm.padic_val_norm_eq_residue_degree h.ω p.1.P _ f hcard a hFirstConstraint hSecondConstraint hUniformizerAvoidsOtherPrimes] at hDefectEstimate
  unfold ArithmeticShukta.localMatrixDefectENNReal at hDefectEstimate
  rw [← h.embed_integral_matrix_image, Ext.to_field_scalar_matrix, h.extended_scalar_image_eq_self S (fun h0 ↦ ha0 (by exact_mod_cast h0))] at hDefectEstimate
  have hFirstWeightAdmissible := (h.A.local_image_pure_and_rank_eq p.1.P (h.e κ S)).1
  have hBs := h.localized_restriction_is_scalar_stable p.1.P S
  have hUniformUpperOrConvexity := local_idem_image_saturated_stable _ h.ω hT hε hu (κ := κ)
  have hImageFactorization := local_idem_image_saturated_stable _ h.ω hT (padic_idempotent_sequence_complement hε) hu' (κ := κ)
  generalize h.A.localSubspaceOrderHom p.1.P (h.e κ S) = B at hDefectEstimate hFirstWeightAdmissible hBs ⊢
  change ((h.A.pl p.1.P).T).rel B (integralScalarImage _ h.ω a B) = _ at hDefectEstimate
  have hMainIntersectionClosed := Sublattice.inf_mem hFirstWeightAdmissible.1 hUniformUpperOrConvexity.1.1
  have hComplementIntersectionClosed := Sublattice.inf_mem hFirstWeightAdmissible.1 hImageFactorization.1.1
  have hX : integralScalarImage _ h.ω a (B ⊓ u κ) = approx_tensor_pow _ 1 (B ⊓ u κ) := by
    rw [scalar_image_eq_shift_on_prime_block _ h.ω hT hε p.1.residueKernelIdeal primeBlockModel.val primeBlockModel.mem_prime_pow_iff_le_valuation primeBlockModel.valuation_rational_prime_eq_one idempotent_sub_one_mem_prime_pow hε0 hu
      _ hMainIntersectionClosed (integral_scalar_stable_inf _ _ hBs hUniformUpperOrConvexity.2) 0
      (by rw [neg_zero, shift_zero_closed hUniformUpperOrConvexity.1.1]; exact inf_le_right) a ha0, hva, Nat.cast_one]
  have hY :=
    scalar_image_eq_self_on_other_block _ h.ω hT hε p.1.residueKernelIdeal idempotent_sub_one_mem_prime_pow hε0 hu' (B ⊓ u' κ) hComplementIntersectionClosed
      (integral_scalar_stable_inf _ _ hBs hImageFactorization.2) 0 (by rw [neg_zero, shift_zero_closed hImageFactorization.1.1]; exact inf_le_right) a hUniformizerAvoidsOtherPrimes
  have hB := stable_subspace_eq_sup_block_infs _ h.ω hT hε hu hu' B hFirstWeightAdmissible.1 hBs hFirstWeightAdmissible.2.1
  have hShiftMainIntersectionLeSelf := shift_le_self_of_nonneg _ 1 zero_le_one _ hMainIntersectionClosed
  have hd : (B ⊓ u κ) ⊓ (B ⊓ u' κ) = ⊥ := by
    exact eq_bot_iff.2 ((inf_le_inf inf_le_right inf_le_right).trans
      (idempotent_image_complementary _ h.ω hT hε hu hu' (κ := κ)).2.le)
  conv_lhs at hDefectEstimate => rw [hB]
  have he := ((h.A.pl p.1.P).T).rel_eq_sup_add_inf_fixed hShiftMainIntersectionLeSelf (B ⊓ u' κ)
  rw [hd, ((h.A.pl p.1.P).T).rel_eq_zero_of_le bot_le, add_zero] at he
  rw [integral_scalar_image_sup, hX, hY, ← he] at hDefectEstimate
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg f), ENNReal.ofReal_natCast, ← hDefectEstimate]
  apply RelativeRankTheory.rel_eq_of_inf_eq
  rw [inf_eq_right.2 hShiftMainIntersectionLeSelf, ← hUniformUpperOrConvexity.1.2.2 1 zero_le_one,
    ← inf_assoc, inf_eq_left.2 (inf_le_right : B ⊓ u κ ≤ u κ),
    (hFirstWeightAdmissible.meet_closed hUniformUpperOrConvexity.1).2.2 1 zero_le_one]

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
  primeBlockModel.M.embed_chosen_stable_preimage (integral_scalar_stable_inf _ _ (h.localized_restriction_is_scalar_stable _ S) (local_idem_image_saturated_stable _ _ (h.rational_place_has_padic_scaling _) hε hu).2)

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
  simp only [h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu]
  exact inf_le_inf_right _ ((h.A.localSubspaceOrderHom _).monotone (OrderHomClass.mono _ hSourceSubspaceLe))

/-- The localization of a field subspace in the prime block is saturated and has endomorphism rank equal to the original field rank. -/
theorem prime_block_localization_pure_and_rank {κ} [Fintype κ] (S : h.W.M.Sub κ) :
    primeBlockModel.T'.IsSaturatedSubspace (h.localizeFieldSubspaceInBlock p primeBlockModel S) ∧ primeBlockModel.T'.endomorphismRank (h.localizeFieldSubspaceInBlock p primeBlockModel S) = RankedSubspaceSystem.subspaceRank S := by
  classical
  have hm := h.block_localization_mem_closed p primeBlockModel hε hu S
  have hUniformUpperOrConvexity := (local_idem_image_saturated_stable (h.A.pl p.1.P).T h.ω (h.rational_place_has_padic_scaling p.1.P) hε hu (κ := κ)).1
  refine ⟨⟨hm, ?_, fun r hr ↦ ?_⟩, ?_⟩
  · apply (primeBlockModel.J κ).le_iff_le.1
    rw [h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu, primeBlockModel.embed_base_pow_eq_block]
    exact inf_le_right
  · apply (primeBlockModel.J κ).injective
    rw [primeBlockModel.M.stable_coordinate_embed_inf, primeBlockModel.embed_closed_block_shift r _ hm, primeBlockModel.embed_closed_block_shift r _ (ClosedSubspaceSystem.base_pow_mem_closed (T := primeBlockModel.T') (ι := κ)), primeBlockModel.embed_base_pow_eq_block,
      h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu, ← hUniformUpperOrConvexity.2.2 r hr, ← inf_assoc, inf_right_idem, ((h.A.local_image_pure_and_rank_eq p.1.P (h.e κ S)).1.meet_closed hUniformUpperOrConvexity).2.2 r hr]
  have hrel := primeBlockModel.embed_rel_eq_scale_mul (h.localizeFieldSubspaceInBlock p primeBlockModel S) (primeBlockModel.T'.approx_tensor_pow 1 (primeBlockModel.T'.o.pow κ))
  rw [h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu, primeBlockModel.embed_closed_block_shift 1 _ (ClosedSubspaceSystem.base_pow_mem_closed (T := primeBlockModel.T') (ι := κ)), primeBlockModel.embed_base_pow_eq_block,
    PrimeBlockRank.rel_localized_block_eq_residue_rank h p primeBlockModel ε hε idempotent_sub_one_mem_prime_pow hε0 hu hu' hcard S,
    ENNReal.ofReal_mul (Nat.cast_nonneg f), ENNReal.ofReal_natCast] at hrel
  have hY' := (ENNReal.mul_right_inj (by exact_mod_cast primeBlockModel.hf.ne') (ENNReal.natCast_ne_top f)).1 hrel
  rw [ClosedSubspaceSystem.endomorphismRank, ← hY', ENNReal.toReal_ofReal (RankedSubspaceSystem.subspace_rank_nonneg S)]

/-- Prime-block localization commutes with intersecting a field subspace with the pullback of another along an integral matrix. -/
theorem prime_block_localization_inf_comap {κ κ' : Type} [Fintype κ] [Fintype κ'] t S
    S' :
    h.localizeFieldSubspaceInBlock p primeBlockModel (S ⊓ S'.pullbackTensorValuation (toF t)) =
      h.localizeFieldSubspaceInBlock p primeBlockModel S ⊓ primeBlockModel.M.iso κ (((primeBlockModel.M.iso κ').symm (h.localizeFieldSubspaceInBlock p primeBlockModel S')).pullbackTensorValuation t) := by
  classical
  apply (primeBlockModel.J κ).injective
  simp only [primeBlockModel.M.stable_coordinate_embed_inf, ShiftedPrimeBlockConstruction.embed_iso_coefficient_comap, h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu, map_inf, h.restriction_embedding_comap, restrict_scalars_matrix_integral_cast h.ω h.b h.b_eq, h.A.localization_inf_comap]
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
  simp only [ShiftedPrimeBlockConstruction.embed_iso_coefficient_matrix_image, h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu, h.embed_integral_matrix_image]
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
  simp only [primeBlockModel.M.stable_coordinate_embed_sup, h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu, map_sup, h.localized_extended_step_join_eq p.1.P hU hU']
  let q (S : h.W.M.Sub Unit) := h.A.localSubspaceOrderHom p.1.P (h.e Unit S)
  let v := primeBlockModel.B.u Unit
  let v' := u' Unit
  have hT : (h.A.pl p.1.P).T.IsPadicScalingAt p.1.P := h.rational_place_has_padic_scaling _
  have split (S : h.W.M.Sub Unit) : q S = (q S ⊓ v) ⊔ (q S ⊓ v') :=
    stable_subspace_eq_sup_block_infs (h.A.pl p.1.P).T h.ω hT hε hu hu' (q S)
      (h.A.local_image_pure_and_rank_eq _ (h.e Unit S)).1.1 (h.localized_restriction_is_scalar_stable _ S)
      (h.A.local_image_pure_and_rank_eq _ (h.e Unit S)).1.2.1
  change (q U ⊔ q U') ⊓ v = _
  have e1 := split U
  have e2 := split U'
  rw [show q U ⊔ q U' = ((q U ⊓ v) ⊔ (q U' ⊓ v)) ⊔ ((q U ⊓ v') ⊔ (q U' ⊓ v')) by grind]
  exact rB_sup_inf (idempotent_image_complementary _ _ hT hε hu hu' (κ := Unit)).2
    (sup_le inf_le_right inf_le_right) (sup_le inf_le_right inf_le_right)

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

open Ideal in
/-- A Chinese remainder selector is one modulo the chosen prime power and zero modulo the corresponding powers of the other primes above it. -/
theorem exists_prime_power_crt_selector {P : ℕ} (hP : P.Prime) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (hPrimeSupportCondition : (P : 𝓞 L) ∈ 𝔓) (N : ℕ) :
    ∃ ε : 𝓞 L, ε - 1 ∈ 𝔓 ^ N ∧
      ∀ otherPrimeIdeal : Ideal (𝓞 L), otherPrimeIdeal.IsPrime → (P : 𝓞 L) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → ε ∈ otherPrimeIdeal ^ N := by
  classical
  have hP0 : (P : 𝓞 L) ≠ 0 := by aesop
  let s := (UniqueFactorizationMonoid.normalizedFactors (span {(P : 𝓞 L)})).toFinset
  have hAllPrimesOverMemFinset : ∀ Q : Ideal (𝓞 L), Q.IsPrime → (P : 𝓞 L) ∈ Q → Q ∈ s := fun Q hQ hPQ ↦
    Multiset.mem_toFinset.mpr ((mem_normalizedFactors_iff (by simp_all)).mpr
      ⟨hQ, (span_singleton_le_iff_mem _).mpr hPQ⟩)
  obtain ⟨ε, hε⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := s) id (fun _ ↦ N)
    (fun Q hQ ↦ UniqueFactorizationMonoid.prime_of_normalized_factor Q
      (Multiset.mem_toFinset.mp hQ))
    (fun _ _ _ _ hij ↦ hij) (fun Q ↦ if (Q : Ideal (𝓞 L)) = 𝔓 then 1 else 0)
  exact ⟨ε, by grind, by grind⟩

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

theorem lies_over_int_prime_iff_mem {K : Type*} [Field K] [NumberField K] (𝔔 : Ideal (𝓞 K)) [𝔔.IsPrime] :
    𝔔.LiesOver (Ideal.span {((P : ℕ) : ℤ)}) ↔ ((P : ℕ) : 𝓞 K) ∈ 𝔔 := by
  simpa using Ideal.liesOver_span_iff ‹𝔔.IsPrime›.ne_top (nat_prime_cast_int_prime P)

theorem ramification_eq_one_of_coprime_discr {K : Type*} [Field K] [NumberField K] (hP : ¬ ((P : ℕ) : ℤ) ∣ NumberField.discr K)
    (𝔔 : Ideal (𝓞 K)) [𝔔.IsPrime] [𝔔.LiesOver (Ideal.span {((P : ℕ) : ℤ)})] : 𝔔.ramificationIdx ℤ = 1 := by
  have := (NumberField.not_dvd_discr_iff_forall_mem K (𝓞 K) (nat_prime_cast_int_prime P)).1 hP 𝔔 inferInstance
    (by simpa using (lies_over_int_prime_iff_mem (P := P) 𝔔).1 inferInstance)
  exact Ideal.ramificationIdx_eq_one 𝔔 ℤ

open Ideal in
private theorem int_prime_ramificationIdx'_eq_one {K : Type*} [Field K] [NumberField K] (hP : ¬ ((P : ℕ) : ℤ) ∣ NumberField.discr K)
    (𝔔 : Ideal (𝓞 K)) [𝔔.IsPrime] [𝔔.LiesOver (span {((P : ℕ) : ℤ)})] :
    (span {((P : ℕ) : ℤ)}).ramificationIdx' 𝔔 = 1 :=
  (ramificationIdx'_eq_ramificationIdx _ _ (by simpa using P.2.ne_zero)).trans (ramification_eq_one_of_coprime_discr hP 𝔔)

open Ideal in
/-- For an unramified prime, membership in the same power of every prime above it gives membership in the rational prime power ideal. -/
theorem mem_rational_prime_pow_of_mem_all (hP : IsDiscriminantCoprimePrime L P) (N : ℕ) a
    (ha : ∀ 𝔔 : Ideal (𝓞 L), 𝔔.IsPrime → ((P : ℕ) : 𝓞 L) ∈ 𝔔 → a ∈ 𝔔 ^ N) :
    a ∈ span {((P : ℕ) : 𝓞 L) ^ N} := by
  classical
  let p := span {((P : ℕ) : ℤ)}
  have hp : p ≠ ⊥ := by simpa [p] using P.2.ne_zero
  have he : span {((P : ℕ) : 𝓞 L)} = ∏ Q ∈ p.primesOver (𝓞 L), Q := by
    rw [← show p.map (algebraMap ℤ (𝓞 L)) = span {((P : ℕ) : 𝓞 L)} by simp [p, map_span],
      map_algebraMap_eq_finsetProd_pow (R := 𝓞 L) hp]
    refine Finset.prod_congr rfl fun Q hQ ↦ ?_
    have hQ' : Q ∈ p.primesOver (𝓞 L) := by simpa using hQ
    have := hQ'.1
    have := hQ'.2
    rw [ramification_eq_one_of_coprime_discr (P := P) hP Q, pow_one]
  rw [← span_singleton_pow, he, ← Finset.prod_pow, prod_eq_iInf_of_pairwise_isCoprime]
  · simp
    intro Q hQ
    have := hQ.1
    exact ha Q hQ.1 ((lies_over_int_prime_iff_mem Q).1 hQ.2)
  · intro Q hQ Q' hQ' hne
    have := isMaximal_of_mem_primesOver (Set.Finite.mem_toFinset _ |>.1 hQ)
    have := isMaximal_of_mem_primesOver (Set.Finite.mem_toFinset _ |>.1 hQ')
    exact (isCoprime_of_isMaximal hne).pow

/-- The residue degree defined from the ideal norm is positive, and the residue field cardinality is the rational prime to that degree. -/
theorem residue_degree_pos_and_card_eq (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (hPrimeSupportCondition : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    0 < idealNormPrimeLog L P 𝔓 ∧ Nat.card (𝓞 L ⧸ 𝔓) = (P : ℕ) ^ idealNormPrimeLog L P 𝔓 := by
  have := (lies_over_int_prime_iff_mem 𝔓).2 hPrimeSupportCondition
  have hN := Ideal.pow_inertiaDeg P 𝔓
  have hf : idealNormPrimeLog L P 𝔓 = 𝔓.inertiaDeg ℤ := by
    rw [idealNormPrimeLog, ← hN, Nat.log_pow P.2.one_lt]
  exact ⟨hf.symm ▸ Ideal.inertiaDeg_pos 𝔓 ℤ, hf.symm ▸ hN.symm⟩

end ShuktaAnalysis.Field
section LocalMatrixDefectCopy
/-! Private copies of the local matrix-defect lemmas formerly in `Shukta.ShuktaDegree.Elimination.LocalMatrixDefects`
(deleted upstream): the local index of a nonsingular integer matrix on the base lattice is the `ℓ`-adic
valuation of its determinant. -/

open scoped ENNReal

namespace Shukta
open Matrix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

open Int in
/-- Induct on nonsingular integer matrices using Smith normal form. -/
private theorem int_matrix_det_ne_zero_induction (P : Matrix ι ι ℤ → Prop)
    (unit : ∀ a, IsUnit a.det → P a)
    (diag : ∀ i q, q ≠ 0 → P (diagonal (Function.update 1 i q)))
    (mul : ∀ a b, a.det ≠ 0 → b.det ≠ 0 → P a → P b → P (a * b))
    {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : P p := by
  let b := Pi.basisFun ℤ ι
  let f := p.toLin'
  let e := LinearEquiv.ofInjective f (mulVec_injective_of_det_ne_zero hp)
  obtain ⟨c, d, v, hv⟩ := Submodule.exists_smith_normal_form_of_rank_eq b e.finrank_eq.symm
  let w := v.map e.symm
  have hd : f.toMatrix w c = diagonal d := by
    ext i j
    have h : f (w j) = d j • c j := by
      change (↑(e (e.symm (v j))) : ι → ℤ) = _
      simpa using hv j
    rw [LinearMap.toMatrix_apply, h, map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have he : b.toMatrix c * diagonal d * w.toMatrix b = p := by
    rw [← hd, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
    exact LinearMap.toMatrix'_toLin' p
  have h0 : (diagonal d).det ≠ 0 := by
    simp only [← he, det_mul, mul_ne_zero_iff] at hp
    exact hp.1.2
  have hd' : P (diagonal d) := by
    refine Pi.mulSingle_induction (fun x ↦ (diagonal x).det ≠ 0 → P (diagonal x)) d ?_ ?_ ?_ h0
    · simpa using fun _ : (1 : Matrix ι ι ℤ).det ≠ 0 ↦ unit 1 (by simp)
    · intro a b ha hb h
      change (diagonal fun i ↦ a i * b i).det ≠ 0 at h
      rw [← diagonal_mul_diagonal, det_mul, mul_ne_zero_iff] at h
      exact (diagonal_mul_diagonal a b) ▸ mul _ _ h.1 h.2 (ha h.1) (hb h.2)
    · intro i q h
      exact diag i q (by simpa [Pi.mulSingle, det_diagonal, Finset.prod_update_of_mem] using h)
  have hu (b c : Module.Basis ι ℤ (ι → ℤ)) : IsUnit (b.toMatrix c).det :=
    isUnit_det_of_right_inverse (b.toMatrix_mul_toMatrix_flip c)
  rw [← he]
  exact mul _ _ (by rw [det_mul]; exact mul_ne_zero (hu b c).ne_zero h0) (hu w b).ne_zero
    (mul _ _ (hu b c).ne_zero h0 (unit _ (hu b c)) hd') (unit _ (hu w b))

end Shukta

namespace Shukta.LocalMatrixDefect
open SubspaceSystem SubspaceSystem.Sub
variable (A : ArithmeticShukta) {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

variable [DecidableEq ι]
open Function in
private theorem pow_map_diag_update_eq_inf_comap {R : Type} [CommRing R] {M : SubspaceSystem.{0} R} (U : M.Sub Unit) (i : ι)
    (q : R) :
    (pow ι U).map (Matrix.diagonal (update 1 i q)) =
      pow ι U ⊓ ((pow Unit U).map (q • (1 : Matrix Unit Unit R))).pullbackTensorValuation (coordinateSelectorMatrix R fun _ ↦ i) := by
  have hd : ∀ x : ι → M.W, generated_subspace_action M.W (Matrix.diagonal (update 1 i q)) x =
      fun k ↦ update (1 : ι → R) i q k • x k := fun x ↦ funext fun k ↦ by
    simp [generated_subspace_action_apply, Matrix.diagonal_apply, ite_smul]
  refine subspace_eq_of_mem_iff fun y ↦ ⟨?_, fun ⟨hy, u, hu, e⟩ ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨matrix_map_pow_le _ U ⟨x, hx, rfl⟩, fun _ ↦ x i, mem_subspace_coordinate_power.2 fun _ ↦ mem_subspace_coordinate_power.1 hx i, ?_⟩
    funext; simp [generated_subspace_action_smul_apply, selector_matrix_action_apply, hd]
  · refine ⟨update y i (u ()), mem_subspace_coordinate_power.2 fun k ↦ ?_, funext fun k ↦ ?_⟩
    · have h₁ := mem_subspace_coordinate_power.1 hu ()
      have h₂ := mem_subspace_coordinate_power.1 hy k
      by_cases hk : k = i <;> simp_all
    · have h := congrFun e ()
      by_cases hk : k = i <;> simp_all [hd, generated_subspace_action_smul_apply, selector_matrix_action_apply]

open Matrix in
/-- The local index of a nonsingular integer matrix on the base lattice equals the p-adic valuation of its determinant. -/
private theorem rel_o_pow_map_eq_padicVal_det {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) =
      (padicValInt ℓ p.det : ℕ) := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  let T := (A.pl ℓ).T
  let U := T.o.pow ι
  let f (a : Matrix ι ι ℤ) := T.rel U (U.map a)
  have hU : U ∈ T.C ι := ClosedSubspaceSystem.base_pow_mem_closed
  have split (a b : Matrix ι ι ℤ) (ha : a.det ≠ 0) : f (a * b) = f a + f b := by
    simp only [f]
    rw [← subspace_map_map_eq_mul, T.rel_add (subspace_map_mono a (matrix_map_pow_le b _)) (matrix_map_pow_le a _)]
    congr 1
    have h0 := T.bot_mem' ι
    have hK := T.inf_comap_mem_closed (a.det • (1 : Matrix ι ι ℤ)) _ ((T.C ι).sup_mem hU (T.map_mem_closed b _ hU)) ⊥ h0
    refine T.rel_matrix_map_of_inf_kernel_bot a (le_bot_iff.1 ((inf_le_inf_left _ ?_).trans ((ClosedSubspaceSystem.shift_le_shift_iff_closed (padicValInt ℓ a.det) hK h0).1 ?_)))
    · rw [← Matrix.adjugate_mul, ← subspace_pullback_pullback_eq_mul]
      exact subspace_pullback_mono a bot_le
    · rw [← A.local_scalar_map_eq_valuation_shift ℓ _ hK _ ha, ClosedSubspaceSystem.shift_bot_eq_bot]
      exact (subspace_map_mono _ inf_le_right).trans (matrix_map_comap_le _ _)
  refine int_matrix_det_ne_zero_induction (fun a ↦ f a = (padicValInt ℓ a.det : ℕ)) ?_
    (fun i q hq ↦ ?_) (fun a b ha hb h1 h2 ↦ ?_) hp
  · intro a ha
    rw [show f a = 0 from T.rel_eq_zero_of_le (by rw [Sub.matrix_map_pow_of_right_inverse (mul_nonsing_inv a ha)])]
    simp [padicValInt, Int.isUnit_iff_natAbs_eq.1 ha]
  · simp only [f]
    rw [pow_map_diag_update_eq_inf_comap, T.rel_eq_rel_inf_right, ← T.rel_matrix_map_eq_comap,
      Sub.matrix_map_pow_of_right_inverse (selector_mul_transpose_of_injective fun _ _ _ ↦ Subsingleton.elim _ _), A.local_scalar_map_eq_valuation_shift ℓ _ ClosedSubspaceSystem.base_pow_mem_closed q hq,
      SaturationCalculus.rel_base_pow_shift_eq_ofReal (Nat.cast_nonneg _)]
    simp [det_diagonal, Finset.prod_update_of_mem]
  · rw [split a b ha, h1, h2, det_mul, padicValInt.mul ha hb, Nat.cast_add]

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
  classical
  choose ε he hε0 using exists_prime_power_crt_selector P.2 𝔓 hPrimeSupportCondition
  have hε : IsPadicIdempotentSequence P ε := by
    intro N
    constructor <;> apply mem_rational_prime_pow_of_mem_all hP <;> intro Q hQ hq <;> rcases eq_or_ne Q 𝔓 with rfl | hn
    · simpa only [mul_sub, mul_one] using Ideal.mul_mem_left _ (ε N) (he N)
    · aesop
    · simpa only [sub_sub_sub_cancel_right] using Ideal.sub_mem _ (Ideal.pow_le_pow_right (Nat.le_succ N) (he (N + 1))) (he N)
    · exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (Nat.le_succ N) (hε0 _ Q hQ hq hn)) (hε0 _ Q hQ hq hn)
  let val (a : 𝓞 L) := multiplicity 𝔓 (Ideal.span {a})
  have hp0 : ((P : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr P.2.ne_zero
  have hprime := Ideal.prime_of_isPrime (fun h ↦ hp0 (Ideal.mem_bot.mp (h ▸ hPrimeSupportCondition))) ‹𝔓.IsPrime›
  have hv (a : 𝓞 L) (ha : a ≠ 0) (n : ℕ) : a ∈ 𝔓 ^ n ↔ n ≤ val a := by
    rw [← Ideal.dvd_span_singleton]
    exact (FiniteMultiplicity.of_prime_left hprime (by simpa using ha)).pow_dvd_iff_le_multiplicity
  have hn : val ((P : ℕ) : 𝓞 L) = 1 := by
    have := (lies_over_int_prime_iff_mem 𝔓).2 hPrimeSupportCondition
    let p : Ideal ℤ := Ideal.span {((P : ℕ) : ℤ)}
    have h0 : p ≠ ⊥ := by simpa [p] using P.2.ne_zero
    have hm : p.map (algebraMap ℤ (𝓞 L)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot h0
    simpa [val, p, Ideal.map_span] using
      (Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity hm ‹𝔓.IsPrime›).symm.trans
        (int_prime_ramificationIdx'_eq_one (P := P) hP 𝔓)
  obtain ⟨hf, hcard⟩ := residue_degree_pos_and_card_eq (L := L) 𝔓 hPrimeSupportCondition
  let T := (h.A.pl P).T
  have hT : T.IsPadicScalingAt P := h.rational_place_has_padic_scaling _
  obtain ⟨u, hu⟩ := exists_local_idempotent_images T h.ω hT hε
  obtain ⟨u', hu'⟩ := exists_local_idempotent_images T h.ω hT (padic_idempotent_sequence_complement hε)
  obtain ⟨M⟩ := exists_rescaled_block_digit_model T h.ω _ hf
  obtain ⟨B, rfl⟩ := exists_complementary_integral_blocks hT hε 𝔓 val hv hn he hε0 hu
    _ hf hcard (fun p hp ↦ LocalMatrixDefect.rel_o_pow_map_eq_padicVal_det h.A P hp)
  obtain ⟨a, ha⟩ := exists_compatible_closed_block_action hT hε ⟨hf, M, B⟩ hu (h.A.localSubspaceAction P)
  exact ⟨⟨ε, hε, he, hε0, u', hu', hcard, ⟨⟨hf, M, B⟩, val, hv, hn⟩, hu, a, ha⟩⟩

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

theorem ext_reduction_monotone {S S' : h.W.M.Sub κ} (hS : S ≤ S') : h.reduceNumberFieldSubspace ι S ≤ h.reduceNumberFieldSubspace ι S' :=
  SubspaceSystem.Sub.subspace_map_mono _ ((h.A.red P).mono (OrderHomClass.mono (h.e κ) hS))

open Finset in
theorem ext_reduction_unit_top : h.reduceNumberFieldSubspace ι (⊤ : h.W.M.Sub Unit) = ⊤ := by
  rw [reduceNumberFieldSubspace, map_top (h.e Unit), ArithmeticShukta.red_top_eq_top]
  let s : Matrix (Unit × h.D) Unit (primeFieldAlgClosure P) := fun p _ ↦ (h.ω.repr 1 p.2 : ℤ)
  have hs : blockResidueEvaluationMatrix h.ω ι Unit * s = 1 := by
    ext ⟨⟩ ⟨⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simpa [s, blockResidueEvaluationMatrix, Matrix.one_apply_eq,
      map_zsmul, zsmul_eq_mul, mul_comm] using congrArg ι (h.ω.sum_repr 1)
  exact SubspaceSystem.Sub.matrix_map_top_of_mul_vec_surj (Matrix.mulVec_surjective_iff_exists_right_inverse.2 ⟨s, hs⟩)

end Ext

end ShuktaAnalysis.Field
end
open NumberField

namespace ShuktaAnalysis.Field

variable {L : Type*} [Field L] [NumberField L] (P : ℕ) [hP : Fact P.Prime]

open RingHom in
/-- The kernel of a residue homomorphism into the algebraic closure of the prime field is maximal and lies over the rational prime. -/
theorem residue_kernel_maximal_lies_over (ι : 𝓞 L →+* AlgebraicClosure (ZMod P)) :
    (ker ι).IsMaximal ∧ (ker ι).LiesOver (Ideal.span {(P : ℤ)}) := by
  have := ker_isPrime ι
  have h := (lies_over_int_prime_iff_mem (P := ⟨P, hP.out⟩) (ker ι)).2 (by simp)
  exact ⟨Ideal.IsMaximal.of_liesOver_isMaximal (ker ι) (Ideal.span {(P : ℤ)}), h⟩

/-- A maximal ideal containing the rational prime is the kernel of a map to the algebraic closure of the prime field. -/
theorem exists_residue_hom_with_kernel (𝔓 : Ideal (𝓞 L)) [𝔓.IsMaximal] (hPrimeSupportCondition : (P : 𝓞 L) ∈ 𝔓) :
    ∃ ι : 𝓞 L →+* AlgebraicClosure (ZMod P), RingHom.ker ι = 𝔓 := by
  let := Ideal.Quotient.field 𝔓
  have := (CharP.charP_iff_prime_eq_zero hP.out).2 (by
    simpa using (Ideal.Quotient.eq_zero_iff_mem.2 hPrimeSupportCondition))
  let := ZMod.algebra (𝓞 L ⧸ 𝔓) P
  let g : (𝓞 L ⧸ 𝔓) →ₐ[ZMod P] AlgebraicClosure (ZMod P) := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk 𝔓),
    (RingHom.ker_comp_of_injective _ g.injective).trans Ideal.mk_ker⟩

open RingHom in
private lemma card_residue_quotient_eq_pow_inertia (ι₀ : 𝓞 L →+* AlgebraicClosure (ZMod P)) :
    Nat.card (𝓞 L ⧸ ker ι₀) = P ^ (ker ι₀).inertiaDeg ℤ := by
  have := (residue_kernel_maximal_lies_over P ι₀).2
  have := ker_isPrime ι₀
  exact (Ideal.pow_inertiaDeg P (ker ι₀)).symm

private theorem residue_frobenius_orbit {O : Type*} [CommRing O]
    (ι : O →+* AlgebraicClosure (ZMod P)) {f : ℕ} (hc : Nat.card (O ⧸ RingHom.ker ι) = P ^ f) :
    let F := fun i : Fin f ↦ (iterateFrobenius (AlgebraicClosure (ZMod P)) P i).comp ι
    Function.Injective F ∧ {ψ | RingHom.ker ψ = RingHom.ker ι} = Set.range F := by
  classical
  let I := RingHom.ker ι
  let E := O ⧸ I
  have : I.IsPrime := RingHom.ker_isPrime ι
  have : Finite E := Nat.finite_of_card_ne_zero (hc ▸ pow_ne_zero _ hP.out.ne_zero)
  have := Ideal.Quotient.maximal_of_isField I (Finite.isField_of_domain E)
  let := Ideal.Quotient.field I
  let b := RingHom.kerLift ι
  have hb := RingHom.kerLift_injective ι
  have : CharP E P := RingHom.charP b hb P
  let := ZMod.algebra E P
  have hr : Module.finrank (ZMod P) E = f := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod P) (V := E)
    rw [hc, Nat.card_zmod] at h
    exact (Nat.pow_right_injective hP.out.two_le h).symm
  subst f
  intro F
  have hF : Function.Injective F := by
    intro i j hij
    apply (FiniteField.bijective_frobeniusAlgHom_pow (ZMod P) E).1
    ext x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply hb
    simpa [F, b, I, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate,
      ZMod.card, iterateFrobenius_def] using RingHom.congr_fun hij y
  let S := {ψ : O →+* AlgebraicClosure (ZMod P) | RingHom.ker ψ = I}
  let g (ψ : S) : E →ₐ[ZMod P] AlgebraicClosure (ZMod P) := by
    let q := Ideal.Quotient.lift I ψ.1 fun x hx ↦
      RingHom.mem_ker.1 ((show RingHom.ker ψ.1 = I from ψ.2).symm ▸ hx)
    exact { q with commutes' := RingHom.congr_fun (Subsingleton.elim (q.comp _) _) }
  have hg : Function.Injective g := by
    intro a b h
    ext x
    exact congrArg (· (Ideal.Quotient.mk I x)) h
  have := Finite.of_injective g hg
  refine ⟨hF, Eq.symm (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _))⟩
  · rintro _ ⟨i, rfl⟩
    exact RingHom.ker_comp_of_injective ι (iterateFrobenius (AlgebraicClosure (ZMod P)) P (i : ℕ)).injective
  · rw [Set.ncard_range_of_injective hF, Nat.card_fin, ← Nat.card_coe_set_eq]
    exact (Nat.card_le_card_of_injective g hg).trans (card_algHom_le_finrank _ _ _)

/-- Frobenius iterates of a residue map are distinct for exponents smaller than the inertia degree of its kernel. -/
theorem iterate_frobenius_residue_injective (ι₀ : 𝓞 L →+* AlgebraicClosure (ZMod P)) :
    Function.Injective (fun i : Fin ((RingHom.ker ι₀).inertiaDeg ℤ) ↦
      (iterateFrobenius (AlgebraicClosure (ZMod P)) P i).comp ι₀) :=
  (residue_frobenius_orbit P ι₀ (card_residue_quotient_eq_pow_inertia P ι₀)).1

/-- All residue homomorphisms with a given kernel are precisely the Frobenius iterates with exponent below its inertia degree. -/
theorem residue_homs_same_kernel_eq_frob_orbit (ι₀ : 𝓞 L →+* AlgebraicClosure (ZMod P)) :
    {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) | RingHom.ker ι = RingHom.ker ι₀} =
      Set.range (fun i : Fin ((RingHom.ker ι₀).inertiaDeg ℤ) ↦
        (iterateFrobenius (AlgebraicClosure (ZMod P)) P i).comp ι₀) :=
  (residue_frobenius_orbit P ι₀ (card_residue_quotient_eq_pow_inertia P ι₀)).2

open Ideal in
/-- At a discriminant-coprime prime, the number of residue homomorphisms equals the degree of the number field. -/
theorem card_residue_homs_eq_finrank (hdisc : ¬ (P : ℤ) ∣ discr L) :
    Nat.card (𝓞 L →+* AlgebraicClosure (ZMod P)) = Module.finrank ℚ L := by
  let p := Ideal.span {(P : ℤ)}
  let g (ι : 𝓞 L →+* AlgebraicClosure (ZMod P)) : p.primesOver (𝓞 L) :=
    ⟨RingHom.ker ι, RingHom.ker_isPrime ι, (residue_kernel_maximal_lies_over P ι).2⟩
  have hc (q : p.primesOver (𝓞 L)) : Nat.card {ι // g ι = q} = q.1.inertiaDeg ℤ := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff)]
    have := IsMaximal.of_liesOver_isMaximal q.1 p
    obtain ⟨ι, hi⟩ := exists_residue_hom_with_kernel P q.1 ((lies_over_int_prime_iff_mem (P := ⟨P, hP.out⟩) q.1).1 inferInstance)
    rw [← hi]
    change Nat.card {ψ : 𝓞 L →+* AlgebraicClosure (ZMod P) | RingHom.ker ψ = RingHom.ker ι} = _
    rw [residue_homs_same_kernel_eq_frob_orbit, Nat.card_range_of_injective (iterate_frobenius_residue_injective P ι), Nat.card_fin]
  have (q : p.primesOver (𝓞 L)) : Finite {ι // g ι = q} :=
    Nat.finite_of_card_ne_zero ((hc q).trans_ne (Ideal.inertiaDeg_pos q.1 ℤ).ne')
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv g), Nat.card_sigma, ← RingOfIntegers.rank,
    ← Ideal.sum_ramification_inertia_eq_finrank p (𝓞 L)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hc, ramification_eq_one_of_coprime_discr (P := ⟨P, hP.out⟩) hdisc q.1, one_mul]

open Finsupp in
/-- At an unramified rational prime, the residue homomorphisms give linearly independent evaluation vectors on an integral basis. -/
theorem residue_basis_evaluations_independent (hdisc : ¬ (P : ℤ) ∣ discr L) {κ : Type*} (ω : Module.Basis κ ℤ (𝓞 L)) :
    LinearIndependent (AlgebraicClosure (ZMod P))
      (fun ι : 𝓞 L →+* AlgebraicClosure (ZMod P) ↦ fun j ↦ ι (ω j)) := by
  let K := AlgebraicClosure (ZMod P)
  let e := (ω.constr (M' := K) K).symm
  exact ((linearIndependent_algHom_toLinearMap ℤ (𝓞 L) K).comp
    RingHom.toIntAlgHom RingHom.toIntAlgHom_injective).map' e.toLinearMap e.ker

open RingHom in
/-- An automorphism acts by the prime power map on residue values exactly when it is arithmetic Frobenius at the kernel. -/
theorem residue_frob_iff_is_arith_frob (ι : 𝓞 L →+* AlgebraicClosure (ZMod P)) (σ : Gal(L/ℚ)) :
    (∀ x : 𝓞 L, ι (σ • x) = ι x ^ P) ↔ IsArithFrobAt ℤ σ (ker ι) := by
  have hc : Nat.card (ℤ ⧸ (ker ι).under ℤ) = P := by
    rw [← (residue_kernel_maximal_lies_over P ι).2.over, Nat.card_congr (Int.quotientSpanNatEquivZMod P).toEquiv, Nat.card_zmod]
  simp [AlgHom.IsArithFrobAt, hc, mem_ker, map_sub, map_pow, MulSemiringAction.toAlgHom_apply, sub_eq_zero]

open RingHom in
/-- For a Galois field at an unramified prime, each residue homomorphism determines a unique automorphism lifting prime-power Frobenius. -/
theorem exists_unique_residue_frobenius [IsGalois ℚ L] (hdisc : ¬ (P : ℤ) ∣ discr L)
    (ι : 𝓞 L →+* AlgebraicClosure (ZMod P)) :
    ∃! σ : Gal(L/ℚ), ∀ x : 𝓞 L, ι (σ • x) = ι x ^ P := by
  have := (residue_kernel_maximal_lies_over P ι).1
  have := (not_dvd_discr_iff_forall_mem L (𝓞 L) (Nat.prime_iff_prime_int.mp hP.out)).1 hdisc _
    inferInstance (by simp : ((P : ℤ) : 𝓞 L) ∈ ker ι)
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(L/ℚ) (ker ι)
  refine ⟨σ, (residue_frob_iff_is_arith_frob P ι σ).2 hσ, fun τ hτ ↦ ?_⟩
  have := IsGaloisGroup.faithful (G := Gal(L/ℚ)) (A := ℤ) (B := 𝓞 L)
  exact eq_of_smul_eq_smul fun x ↦ DFunLike.congr_fun
    (AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt ((residue_frob_iff_is_arith_frob P ι τ).1 hτ) hσ
      (fun x hx ↦ mem_nonZeroDivisors_of_ne_zero (by aesop))) x

/-- A prime of inertia degree one above an unramified rational prime has prime-power quotients generated by integers with the expected kernel. -/
theorem int_map_prime_power_quotient (hdisc : ¬ (P : ℤ) ∣ discr L) (𝔓 : Ideal (𝓞 L)) [𝔓.IsMaximal]
    [𝔓.LiesOver (Ideal.span {(P : ℤ)})] (hf : 𝔓.inertiaDeg ℤ = 1) (n : ℕ) :
    Function.Surjective (algebraMap ℤ (𝓞 L ⧸ 𝔓 ^ n)) ∧
      RingHom.ker (algebraMap ℤ (𝓞 L ⧸ 𝔓 ^ n)) = Ideal.span {(P : ℤ) ^ n} := by
  classical
  let p := Ideal.span {(P : ℤ)}
  have hp := Nat.prime_iff_prime_int.mp hP.out
  have hp' : Prime p := Ideal.prime_of_isPrime (by simpa [p] using hp.ne_zero) ((Ideal.span_singleton_prime hp.ne_zero).2 hp)
  have hQ : 𝔓 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp'.ne_zero 𝔓
  let f := algebraMap ℤ (𝓞 L ⧸ 𝔓 ^ n)
  have hk : RingHom.ker f = Ideal.span {(P : ℤ) ^ n} := by
    rw [← Ideal.span_singleton_pow]
    ext m
    change f m = 0 ↔ m ∈ p ^ n
    rw [show f m = Ideal.Quotient.mk _ (m : 𝓞 L) by simp [f, eq_intCast], Ideal.Quotient.eq_zero_iff_mem]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    have e := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul (I := Ideal.span {m})
      (by simpa using hm) hp'.irreducible (Ideal.prime_of_isPrime hQ inferInstance).irreducible hQ
    rw [int_prime_ramificationIdx'_eq_one (P := ⟨P, hP.out⟩) hdisc 𝔓, Nat.cast_one, one_mul,
      Ideal.map_span, Set.image_singleton, eq_intCast] at e
    rw [← Ideal.dvd_span_singleton, ← Ideal.dvd_span_singleton]
    simp only [pow_dvd_iff_le_emultiplicity, e]
  refine ⟨?_, hk⟩
  have hcard : Nat.card (𝓞 L ⧸ 𝔓 ^ n) = P ^ n := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, map_pow, ← Ideal.pow_inertiaDeg P 𝔓, hf, pow_one]
  have hfcard : Nat.card (ℤ ⧸ RingHom.ker f) = P ^ n := by
    rw [hk, ← Nat.cast_pow, Nat.card_congr (Int.quotientSpanNatEquivZMod (P ^ n)).toEquiv, Nat.card_zmod]
  exact ((RingHom.kerLift_injective f).bijective_of_nat_card_le (hfcard.trans hcard.symm).ge).2.comp
    Ideal.Quotient.mk_surjective

end ShuktaAnalysis.Field
noncomputable section
open scoped BigOperators NumberField ENNReal Kronecker
namespace ShuktaAnalysis.Field
open Shukta

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

variable {P : Nat.Primes}

private theorem residue_eval_mul_restrict (ι : 𝓞 L →+* primeFieldAlgClosure P) (t : Matrix κ' κ (𝓞 L)) :
    blockResidueEvaluationMatrix h.ω ι κ' * castIntMatrix (primeFieldAlgClosure P) (restrictScalarsMatrix h.ω t) = t.map ι * blockResidueEvaluationMatrix h.ω ι κ := by
  ext k ⟨i, c⟩
  simpa [Matrix.mul_apply, blockResidueEvaluationMatrix, restrictScalarsMatrix, Fintype.sum_prod_type, mul_comm] using congrArg ι (h.ω.sum_repr (t k i * h.ω c))

open Int in
open Classical Matrix in
/-- Relates the sum of residue evaluation ranks after an integral matrix map to the corresponding restricted image rank. -/
theorem sum_residue_image_ranks_of_matrix_map (hP : IsDiscriminantCoprimePrime L P) (s : Finset (𝓞 L →+* primeFieldAlgClosure P)) (hs : ∀ ι, ι ∈ s)
    (t : Matrix κ' κ (𝓞 L)) S :
    ∑ ι ∈ s, RankedSubspaceSystem.subspaceRank (M := (h.A.res P).M) ((h.reduceNumberFieldSubspace ι S).map (t.map ι)) =
      RankedSubspaceSystem.subspaceRank (M := (h.A.res P).M) ((h.A.red P (h.e κ S)).map ((restrictScalarsMatrix h.ω t).map (Int.castRingHom (primeFieldAlgClosure P)))) := open SubspaceSystem.Sub RankedSubspaceSystem Matrix in by
  classical
  let Y := (h.A.red P (h.e κ S)).map ((restrictScalarsMatrix h.ω t).map (Int.castRingHom (primeFieldAlgClosure P)))
  have hY (a : 𝓞 L) : Y.map ((restrictScalarsMatrix h.ω (a • (1 : Matrix κ' κ' (𝓞 L)))).map
      (Int.castRingHom (primeFieldAlgClosure P))) ≤ Y := by
    rw [SubspaceSystem.Sub.subspace_map_map_eq_mul, ← Matrix.map_mul, ← restrict_scalars_matrix_mul,
      show a • (1 : Matrix κ' κ' (𝓞 L)) * t = t * (a • (1 : Matrix κ κ (𝓞 L))) by simp,
      restrict_scalars_matrix_mul, Matrix.map_mul, ← SubspaceSystem.Sub.subspace_map_map_eq_mul]
    refine SubspaceSystem.Sub.subspace_map_mono _ ((h.A.reduction_map_le_and_defect_le P _ _).1.trans ((h.A.red P).mono ?_))
    rw [← h.embed_integral_matrix_image, to_field_scalar_matrix]
    exact OrderHomClass.mono (h.e κ) (h.matrix_map_smul_le S _)
  trans ∑ ι ∈ s, subspaceRank (Y.map (blockResidueEvaluationMatrix h.ω ι κ'))
  · refine Finset.sum_congr rfl fun ι _ ↦ ?_
    simp only [Y, reduceNumberFieldSubspace, subspace_map_map_eq_mul]
    rw [← residue_eval_mul_restrict]
    rfl
  let K := primeFieldAlgClosure P
  let M := (h.A.res P).M
  let V : Matrix s h.D K := of fun i j ↦ i.1 (h.ω j)
  have hli := (residue_basis_evaluations_independent (L := L) (P : ℕ) hP h.ω).comp (fun ι : s ↦ ι.1) Subtype.val_injective
  let b := basisOfLinearIndependentOfCardEqFinrank' _ hli (by
    rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.subtypeUnivEquiv hs),
      card_residue_homs_eq_finrank (L := L) (P : ℕ) hP, Module.finrank_eq_card_basis h.b])
  let c := Pi.basisFun K h.D
  have e : V = (c.toMatrix b)ᵀ := by aesop
  let W := (b.toMatrix c)ᵀ
  have ⟨hVW, hWV⟩ : V * W = 1 ∧ W * V = 1 := by
    dsimp only [W]
    constructor <;> rw [e, ← transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip, transpose_one]
  let E (i : s) := blockResidueEvaluationMatrix h.ω i.1 κ'
  let A : Matrix (κ' × s) (κ' × h.D) K := (1 : Matrix κ' κ' K) ⊗ₖ V
  let B : Matrix (κ' × h.D) (κ' × s) K := (1 : Matrix κ' κ' K) ⊗ₖ W
  have hBA : B * A = 1 := by
    rw [← mul_kronecker_mul, one_mul, hWV, one_kronecker_one]
  have hA (i : s) (x : κ' × h.D → M.W) (k : κ') :
      generated_subspace_action M.W A x (k, i) = generated_subspace_action M.W (E i) x k := by
    simp [A, V, E, generated_subspace_action_apply, blockResidueEvaluationMatrix, one_apply,
      Fintype.sum_prod_type, ite_mul, ite_smul]
  have hW (i j : s) : ∑ l, W l j * i.1 (h.ω l) = if i = j then 1 else 0 := by
    simpa [V, mul_apply, one_apply, mul_comm] using congrFun (congrFun hVW i) j
  have hprod : Y.map A = indexedSubspaceProduct fun i : s ↦ Y.map (E i) := by
    refine subspace_eq_of_mem_iff fun y ↦ ⟨?_, ?_⟩
    · simp only [mem_subspace_map, mem_indexed_subspace_product]
      rintro ⟨x, hx, rfl⟩ i
      exact ⟨x, hx, funext fun k ↦ (hA i x k).symm⟩
    · simp only [mem_subspace_map, mem_indexed_subspace_product]
      intro hy
      choose x hx ex using hy
      let R (j : h.D) := castIntMatrix K (restrictScalarsMatrix h.ω (h.ω j • (1 : Matrix κ' κ' (𝓞 L))))
      refine ⟨∑ i : s, ∑ j, W j i • generated_subspace_action M.W (R j) (x i), ?_, ?_⟩
      · refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
        exact subspace_le_iff_coe_le.mp (hY (h.ω j)) ⟨x i, hx i, rfl⟩
      · have hR (i : s) (j : h.D) : E i * R j = i.1 (h.ω j) • E i := by
          dsimp only [E, R]
          rw [residue_eval_mul_restrict,
            Matrix.map_smul' i.1 _ _ (map_mul i.1), Matrix.map_one, smul_mul, Matrix.one_mul] <;> simp
        funext ⟨k, i⟩
        have e (l : s) (j : h.D) : generated_subspace_action M.W (A * R j) (x l) (k, i) =
            i.1 (h.ω j) • generated_subspace_action M.W (E i) (x l) k := by
          rw [← generated_action_apply_apply_eq_mul, hA, generated_action_apply_apply_eq_mul,
            hR, generated_subspace_action_smul_apply, Pi.smul_apply]
        change generated_subspace_action M.W A _ (k, i) = y (k, i)
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, generated_action_apply_apply_eq_mul, e, smul_smul]
        simpa [← Finset.sum_smul, hW, ite_smul, one_smul, zero_smul] using congrFun (ex i) k
  rw [← ScalarRestrictionCalculus.rank_matrix_map_of_left_inverse hBA Y, hprod, subspace_rank_product_eq_sum]
  exact (Finset.sum_coe_sort s _).symm

/-- The rank of a residue matrix image is invariant under Frobenius on the residue homomorphism. -/
theorem residue_image_rank_frobenius_eq (ι ι' : 𝓞 L →+* primeFieldAlgClosure P) (hι : ∀ x, ι' x = ι x ^ (P : ℕ)) (t : Matrix κ' κ (𝓞 L))
    S :
    RankedSubspaceSystem.subspaceRank (M := (h.A.res P).M) ((h.reduceNumberFieldSubspace ι' S).map (t.map ι')) =
      RankedSubspaceSystem.subspaceRank (M := (h.A.res P).M) ((h.reduceNumberFieldSubspace ι S).map (t.map ι)) := by
  let F := frobenius (primeFieldAlgClosure P) (P : ℕ)
  have et : t.map ι' = (t.map ι).map F := Matrix.ext fun _ _ ↦ hι _
  have ev : blockResidueEvaluationMatrix h.ω ι' κ = (blockResidueEvaluationMatrix h.ω ι κ).map F := by
    rw [show ι' = F.comp ι from RingHom.ext hι]
    ext i ⟨j, k⟩
    by_cases hij : i = j <;> simp [blockResidueEvaluationMatrix, hij]
  simp only [reduceNumberFieldSubspace, SubspaceSystem.Sub.subspace_map_map_eq_mul, et, ev, ← Matrix.map_mul]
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
  let F (i : ℕ) := (iterateFrobenius (primeFieldAlgClosure P) (P : ℕ) i).comp ι
  obtain ⟨hF, hker⟩ := residue_frobenius_orbit (P : ℕ) ι hcard
  have he : s.filter (fun ψ ↦ RingHom.ker ψ = RingHom.ker ι) = Finset.univ.map ⟨F ∘ Fin.val, hF⟩ := by
    ext ψ
    simpa [hs, F] using Set.ext_iff.mp hker ψ
  have hg' (n : ℕ) : g (F n) = g ι := by
    induction n with
    | zero => simp [F]
    | succ n ih =>
      rw [← ih]
      exact hg _ _ (by simp [F, iterateFrobenius_def, pow_succ, pow_mul])
  simp [he, hg', nsmul_eq_mul]

end ShuktaAnalysis.Field.ResidueFrobeniusOrbits
open scoped BigOperators NumberField ENNReal
namespace ShuktaAnalysis.Field.PrimeComponentRanks
open Shukta ShuktaAnalysis.Field

section Closed
variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O)

open SubspaceSystem in
/-- The relative rank of the weighted integral image equals the relative rank of the corresponding image inside the selected prime component. -/
theorem weighted_image_rel_eq_component_rel {P : Nat.Primes} (hT : T.IsPadicScalingAt P)
    {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u)
    (hu' : IsIdempotentImageFamily T ω (fun N ↦ 1 - ε N) u') {κ κ' : Type} [Fintype κ] [Fintype κ']
    [DecidableEq κ] [DecidableEq κ'] t (B : T.Sub (κ × D)) (hB : T.IsSaturatedSubspace B)
    (hBs : IsIntegralScalarStable T ω B) :
    T.rel (B.map (restrictScalarsMatrix ω (ε 1 • t))) (T.approx_tensor_pow 1 (T.o.pow (κ' × D))) =
      T.rel (restrictedMatrixImage T ω t (B ⊓ u κ)) (T.approx_tensor_pow 1 (u κ')) := by
  classical
  let q := restrictScalarsMatrix ω t
  let A := B ⊓ u κ
  let C := T.approx_tensor_pow 1 (T.o.pow (κ' × D))
  let X := (integralScalarImage T ω (ε 1) A).map q
  have hz : ε 1 * (1 - ε 1) ∈ Ideal.span {((P : ℕ) : O) ^ 1} := by
    convert neg_mem (hε 1).1 using 1
    ring
  have hsmall {a} {S U : T.Sub (κ × D)} (hS : S ≤ U)
      (hU : integralScalarImage T ω a U ≤ T.approx_tensor_pow (1 : ℕ) (T.o.pow (κ × D))) :
      (integralScalarImage T ω a S).map q ≤ C := by
    simpa only [Nat.cast_one] using
      (Sub.subspace_map_mono q ((integral_scalar_image_mono T ω a hS).trans hU)).trans
        (ClosedSystemBasic.map_shift_base_pow_le (T := T) (↑(1 : ℕ)) q)
  have he : T.rel X C = T.rel (A.map q) C := by
    have hle := Sub.subspace_map_mono q (le_sup_scalar_images_of_add_eq_one T ω (ε 1) (1 - ε 1) (add_sub_cancel _ _) A)
    rw [Sub.subspace_map_sup] at hle
    refine le_antisymm (T.rel_le_rel_of_left_le (Sub.subspace_map_mono q
      (integral_scalar_stable_inf _ _ hBs (local_idem_image_saturated_stable T ω hT hε hu (κ := κ)).2 _)) C) ?_
    rw [← T.rel_sup_right_eq X C]
    exact T.rel_le_rel_of_left_le (hle.trans (sup_le le_sup_left ((hsmall inf_le_right
      (scalar_idem_image_le_shift_of_mul_mem T ω hT hu _ 1 (by simpa [mul_comm] using hz))).trans le_sup_right))) C
  rw [show ε 1 • t = t * (ε 1 • (1 : Matrix κ κ O)) by simp, restrict_scalars_matrix_mul, ← Sub.subspace_map_map_eq_mul]
  change T.rel ((integralScalarImage T ω (ε 1) B).map q) C = _
  conv_lhs => rw [stable_subspace_eq_sup_block_infs T ω hT hε hu hu' B hB.1 hBs hB.2.1,
    integral_scalar_image_sup, Sub.subspace_map_sup]
  rw [sup_comm X, T.rel_sup_eq_of_le (hsmall inf_le_right (scalar_idem_image_le_shift_of_mul_mem T ω hT hu' _ 1 hz)) X, he]
  dsimp only [C]
  rw [← (local_idem_image_saturated_stable T ω hT hε hu (κ := κ')).1.2.2 1 zero_le_one]
  exact T.rel_eq_of_inf_eq (by
    rw [← inf_assoc, inf_eq_left.2 ((Sub.subspace_map_mono q inf_le_right).trans
      (restricted_matrix_image_le_idem_block T ω hT hε hu t))])

end Closed

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : LiftedFiltration L) (d : h.UnramifiedPrimeBlockData p.1.P p.1.residueKernelIdeal)

/-- The endomorphism rank of the idempotent-weighted matrix image equals the prime-component image rank multiplied by the residue degree. -/
theorem weighted_map_rank_eq_residue_degree_mul {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) S :
    (h.A.pl p.1.P).T.endomorphismRank ((h.A.localSubspaceOrderHom p.1.P (h.e κ S)).map (restrictScalarsMatrix h.ω (d.ε 1 • t))) =
      (idealNormPrimeLog L p.1.P p.1.residueKernelIdeal : ℝ) * d.primeBlockModel.T'.endomorphismRank (d.primeBlockModel.M.iso κ' (((d.primeBlockModel.M.iso κ).symm (h.localizeFieldSubspaceInBlock p d.primeBlockModel S)).map t)) := by
  classical
  let m := d.primeBlockModel
  simp only [ClosedSubspaceSystem.endomorphismRank]
  rw [weighted_image_rel_eq_component_rel _ _ (h.rational_place_has_padic_scaling _) d.hε d.hu d.hu' t _
    (h.A.local_image_pure_and_rank_eq _ _).1 (h.localized_restriction_is_scalar_stable _ S),
    ← h.embed_localized_subspace_eq_block_inf p m d.hε d.hu S, ← ShiftedPrimeBlockConstruction.embed_iso_coefficient_matrix_image,
    ← m.embed_base_pow_eq_block, ← m.embed_closed_block_shift _ _ ClosedSubspaceSystem.base_pow_mem_closed,
    m.embed_rel_eq_scale_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]

end ShuktaAnalysis.Field.PrimeComponentRanks
end
end
end
