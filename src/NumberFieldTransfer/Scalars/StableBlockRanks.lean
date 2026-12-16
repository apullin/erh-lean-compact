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
open Topology
open Filter hiding map_sup map_inf map_top
namespace ShuktaAnalysis.Field
open Shukta
open SubspaceSystem.Sub ClosedSubspaceSystem ShiftedLatticeCompletion
open RankedSubspaceSystem hiding endomorphismRank
open Ideal hiding map_top map_sup

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

/-! ### The scalar-stable range and its order isomorphism -/

section Stable
variable {T : ClosedSubspaceSystem} {ω : Module.Basis D ℤ O} {κ : Type} [Fintype κ]

theorem scalar_stable_sup [DecidableEq κ] {S S' : T.Sub (κ × D)}
    (h : IsIntegralScalarStable T ω S) (h' : IsIntegralScalarStable T ω S') :
    IsIntegralScalarStable T ω (S ⊔ S') := fun a => by
  rw [ScalarImageDivisibility.integral_scalar_image_sup]
  exact sup_le_sup (h a) (h' a)

theorem scalar_stable_meet [DecidableEq κ] {S S' : T.Sub (κ × D)}
    (h : IsIntegralScalarStable T ω S) (h' : IsIntegralScalarStable T ω S') :
    IsIntegralScalarStable T ω (S ⊓ S') := fun a =>
  (matrix_map_inf_le _ S S').trans (inf_le_inf (h a) (h' a))

variable {X : Type} [Lattice X] {J : X ↪o T.Sub (κ × D)}
  (h : ∀ [DecidableEq κ] (S : T.Sub (κ × D)), S ∈ Set.range J ↔ IsIntegralScalarStable T ω S)

/-- The range of a coordinate embedding, with the ambient lattice operations. -/
def stableRange : Sublattice (T.Sub (κ × D)) where
  carrier := Set.range J
  supClosed' := by
    classical
    exact fun _ a _ b => (h _).2 (scalar_stable_sup ((h _).1 a) ((h _).1 b))
  infClosed' := by
    classical
    exact fun _ a _ b => (h _).2 (scalar_stable_meet ((h _).1 a) ((h _).1 b))

def stableIso : X ≃o stableRange h := OrderEmbedding.orderIso (f := J)

include h

theorem embed_sup (A B : X) : J (A ⊔ B) = J A ⊔ J B :=
  congrArg Subtype.val (map_sup (stableIso h) A B)

theorem embed_inf (A B : X) : J (A ⊓ B) = J A ⊓ J B :=
  congrArg Subtype.val (map_inf (stableIso h) A B)

variable [OrderBot X]

open Classical in
/-- Extend the inverse by bottom outside the range. -/
def stablePreimage (S : T.Sub (κ × D)) : X :=
  if hs : S ∈ Set.range J then (stableIso h).symm ⟨S, hs⟩ else ⊥

theorem embed_preimage [DecidableEq κ] {S : T.Sub (κ × D)} (hs : IsIntegralScalarStable T ω S) :
    J (stablePreimage h S) = S := by
  rw [stablePreimage, dite_eq_left ((h S).2 hs)]
  exact congrArg Subtype.val ((stableIso h).apply_symm_apply ⟨S, (h S).2 hs⟩)

end Stable

/-! ### Relative rank in integer and coefficient coordinates -/

section
attribute [local instance 2000] Pi.Function.module SubspaceSystem.mod

variable [DecidableEq D] (ω : Module.Basis D ℤ O) (T : ClosedSubspaceSystem)
  {κ κ' : Type} [Fintype κ] [Fintype κ']

/-- Flatten scalar-stable coordinate subspaces into the ambient system. -/
def stableEmbedding (κ : Type) [Fintype κ] : (stableIntCoordinateSystem ω T).Sub κ ↪o T.Sub (κ × D) :=
  OrderEmbedding.ofMapLEIff (embedStableIntSubspace ω T κ) fun _ _ => embed_stable_int_subspace_le_iff ω T

variable {ω T} in
theorem stable_range [DecidableEq κ] (S : T.Sub (κ × D)) :
    S ∈ Set.range (stableEmbedding ω T κ) ↔ IsIntegralScalarStable T ω S :=
  mem_stable_int_embedding_range_iff ω T S

local notation "J" => stableEmbedding ω T
local notation "Coord" => SubspaceSystem.Sub (stableIntCoordinateSystem ω T)

section
variable {ω T}

theorem block_embedding_map_int (t : Matrix κ' κ ℤ) (A : Coord κ) :
    J κ' (A.map t) = (J κ A).map (restrictScalarsMatrix ω (toshiftedReference t)) :=
  embed_stable_int_subspace_map ω T t A

theorem block_embedding_comap_int (t : Matrix κ' κ ℤ) (A : Coord κ') :
    J κ (A.pullbackTensorValuation t) = (J κ' A).pullbackTensorValuation (restrictScalarsMatrix ω (toshiftedReference t)) :=
  embed_stable_int_subspace_comap ω T t A

end

/-- Normalizes the ambient relative rank of two embedded stable integer subspaces by the prescribed factor. -/
def stableIntCoordinateRel (f : ℕ) {κ : Type} [Fintype κ] (A B : Coord κ) : ℝ≥0∞ :=
  T.rel (J κ A) (J κ B) / f

/-- The ambient relative rank divided by the prescribed scale defines a relative rank on stable integer
coordinate subspaces. -/
theorem is_relative_rank_stable_int_coords (f : ℕ) :
    IsRelativeRank (stableIntCoordinateSystem ω T) (stableIntCoordinateRel ω T f) where
  rel_eq_zero_of_le h := by
    rw [stableIntCoordinateRel, T.rel_eq_zero_of_le ((J _).monotone h), ENNReal.zero_div]
  rel_eq_rel_inf_right A B := by
    simp only [stableIntCoordinateRel, embed_inf stable_range, T.rel_eq_rel_inf_right]
  rel_add hCB hBA := by
    simp only [stableIntCoordinateRel, T.rel_add ((J _).monotone hCB) ((J _).monotone hBA), ENNReal.add_div]
  rel_map t A B := by
    simp only [stableIntCoordinateRel, embed_sup stable_range, block_embedding_map_int, block_embedding_comap_int,
      T.rel_map]

omit [DecidableEq D] in
theorem scalar_stable_of_subspace_limit [DecidableEq κ] {S : T.Sub (κ × D)} (A : ℕ → T.Sub (κ × D))
    (hA : ∀ n, IsIntegralScalarStable T ω (A n))
    (h : Tendsto (fun n => T.rel S (A n) + T.rel (A n) S) atTop (𝓝 0)) : IsIntegralScalarStable T ω S := by
  intro a
  refine T.strict (le_antisymm (ge_of_tendsto' h fun n => ?_) zero_le)
  exact (T.rel_triangle_bound _ (integralScalarImage T ω a (A n)) _).trans
    (add_le_add (T.rel_image_le_of_val_control _ _ _) (T.rel_le_rel_of_left_le (hA n a) _))

theorem ambient_rel_eq_mul_stable_int_rel {f : ℕ} (hf : 0 < f) (A B : Coord κ) :
    T.rel (J κ A) (J κ B) = f * stableIntCoordinateRel ω T f A B :=
  (ENNReal.mul_div_cancel (by exact_mod_cast hf.ne') (ENNReal.natCast_ne_top f)).symm

/-- Equips stable integer coordinate subspaces with a complete and strict relative rank at a positive scale. -/
abbrev completeStableIntRankSystem (f : ℕ) (hf : 0 < f) : CompleteRelativeRankSystem.{0} ℤ where
  toRelativeRankSubspaceSystem :=
    RelativeRankSubspaceSystem.ofSubspaceFamily (stableIntCoordinateSystem ω T) (stableIntCoordinateRel ω T f)
      (is_relative_rank_stable_int_coords ω T f)
  strict h := (J _).le_iff_le.mp (T.strict
    ((ENNReal.div_eq_zero_iff.1 h).resolve_right (ENNReal.natCast_ne_top f)))
  complete := by
    classical
    constructor <;> intro κ _ A hA hb
    case' up =>
      obtain ⟨S, h0, hl⟩ := T.complete.up (fun n => J κ (A n))
        ((J κ).monotone.comp hA) (by
          rw [iSup_congr fun n => ambient_rel_eq_mul_stable_int_rel ω T hf (A n) (A 0), ← ENNReal.mul_iSup]
          exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top f) hb)
    case' down =>
      obtain ⟨S, h0, hl⟩ := T.complete.down (fun n => J κ (A n))
        ((J κ).monotone.comp_antitone hA) (by
          rw [iSup_congr fun n => ambient_rel_eq_mul_stable_int_rel ω T hf (A 0) (A n), ← ENNReal.mul_iSup]
          exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top f) hb)
    all_goals
      obtain ⟨B, rfl⟩ := (stable_range (ω := ω) S).mpr (scalar_stable_of_subspace_limit ω T _
        (fun n => (stable_range (ω := ω) _).mp ⟨A n, rfl⟩) (by simpa only [h0, zero_add, add_zero] using hl))
      refine ⟨B, fun n => ?_, ?_⟩
      · exact ENNReal.div_eq_zero_iff.2 (.inl (h0 n))
      · have := ENNReal.Tendsto.div_const hl (b := (f : ℝ≥0∞)) (Or.inr (by exact_mod_cast hf.ne'))
        rwa [ENNReal.zero_div] at this

/-- Coefficient submodules whose restriction to the integers has admissible coordinates. -/
def integralCoordinateSubspaceSystem : SubspaceSystem O :=
  SubspaceSystem.ofSubspaceFamily (IntegralCoordinateModule ω T.W)
    (fun κ => {S | S.restrictScalars ℤ ∈ stableIntCoordinateFamily ω T κ}) {
      bot_mem ι _ := (is_stable_int_coordinate_family ω T).bot_mem ι
      inf_mem h h' := (is_stable_int_coordinate_family ω T).inf_mem h h'
      sup_mem h h' := by
        simpa only [Set.mem_ofPred_eq,
          Submodule.restrictScalars_sup] using (is_stable_int_coordinate_family ω T).sup_mem h h'
      map_mem t S h := by
        refine ⟨?_, fun a _ hx => (S.map _).smul_mem a hx⟩
        rw [restrict_integral_submodule_map]
        exact T.map_mem _ h.1
      matrix_preimage_mem t S h := by
        refine ⟨?_, fun a _ hx => (S.comap _).smul_mem a hx⟩
        rw [restrict_integral_submodule_comap]
        exact T.matrix_preimage_mem _ h.1 }

/-- Identifies coefficient-ring subspaces with scalar-stable integer subspaces by restriction of scalars. -/
def integralCoordinateOrderIso (κ : Type) [Fintype κ] : (integralCoordinateSubspaceSystem ω T).Sub κ ≃o Coord κ where
  toFun S := ⟨S.1.restrictScalars ℤ, S.2⟩
  invFun A := ⟨{
    carrier := (A.1 : Set (κ → (stableIntCoordinateSystem ω T).W))
    add_mem' := A.1.add_mem
    zero_mem' := A.1.zero_mem
    smul_mem' := A.2.2 }, A.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Computes relative rank over the coefficient ring through the corresponding stable integer subspaces. -/
def integralCoordinateRel (f : ℕ) {κ : Type} [Fintype κ] (A B : (integralCoordinateSubspaceSystem ω T).Sub κ) :
    ℝ≥0∞ :=
  stableIntCoordinateRel ω T f (integralCoordinateOrderIso ω T κ A) (integralCoordinateOrderIso ω T κ B)

theorem integral_coordinate_embed_map (t : Matrix κ' κ O) (A : (integralCoordinateSubspaceSystem ω T).Sub κ) :
    J κ' (integralCoordinateOrderIso ω T κ' (A.map t)) =
      restrictedMatrixImage T ω t (J κ (integralCoordinateOrderIso ω T κ A)) :=
  Subtype.ext (restrict_integral_submodule_map ω T.W t A.1)

theorem integral_coordinate_embed_comap (t : Matrix κ' κ O) (B : (integralCoordinateSubspaceSystem ω T).Sub κ') :
    J κ (integralCoordinateOrderIso ω T κ (B.pullbackTensorValuation t)) =
      restrictedMatrixComap T ω t (J κ' (integralCoordinateOrderIso ω T κ' B)) :=
  Subtype.ext (restrict_integral_submodule_comap ω T.W t B.1)

/-- Transport the rescaled relative rank along restriction of scalars. -/
abbrev integralCoordinateRankSystem (f : ℕ) : RelativeRankSubspaceSystem O :=
  RelativeRankSubspaceSystem.ofSubspaceFamily (integralCoordinateSubspaceSystem ω T) (integralCoordinateRel ω T f) {
    rel_eq_zero_of_le h := (is_relative_rank_stable_int_coords ω T f).rel_eq_zero_of_le h
    rel_eq_rel_inf_right A B := (is_relative_rank_stable_int_coords ω T f).rel_eq_rel_inf_right
      (integralCoordinateOrderIso ω T _ A) (integralCoordinateOrderIso ω T _ B)
    rel_add h k := (is_relative_rank_stable_int_coords ω T f).rel_add h k
    rel_map t A B := by
      simp only [integralCoordinateRel, stableIntCoordinateRel, map_sup, embed_sup stable_range,
        integral_coordinate_embed_map, integral_coordinate_embed_comap, restrictedMatrixImage, restrictedMatrixComap, T.rel_map] }

variable {ω T} in
theorem stable_coordinate_embed_bot : stableEmbedding ω T κ ⊥ = ⊥ :=
  Subtype.ext (Submodule.map_bot _)

end

section
variable {T : ClosedSubspaceSystem} {ι : Type} [Fintype ι]

theorem rel_inf_target_le_add (A B B' : T.Sub ι) : T.rel A (B ⊓ B') ≤ T.rel A B + T.rel A B' := by
  simpa only [inf_idem] using RelativeRankTheory.rel_inf_inf_le_add T.toRelativeRankSubspaceSystem A B A B'

theorem rel_sup_eq_of_right_le_target (A : T.Sub ι) {B C : T.Sub ι} (h : B ≤ C) : T.rel (A ⊔ B) C = T.rel A C := by
  rw [← T.rel_sup_right_eq (A ⊔ B) C, sup_assoc, sup_eq_right.2 h, T.rel_sup_right_eq]

theorem sup_inf_eq_of_left_le {a c : T.Sub ι} (b : T.Sub ι)
    (h : a ≤ c) : (a ⊔ b) ⊓ c = a ⊔ b ⊓ c := by
  apply Subtype.ext
  simp only [coe_subspace_inf, coe_subspace_sup]
  exact sup_inf_assoc_of_le _ (subspace_le_iff_coe_le.1 h)

theorem rel_inf_of_le {X Y : T.Sub ι}
    (h : X ≤ Y) (Z : T.Sub ι) : T.rel X (Y ⊓ Z) = T.rel X Z :=
  T.rel_eq_of_inf_eq (by rw [← inf_assoc, inf_eq_left.2 h])

theorem rel_sup_disjoint {X Y V : T.Sub ι}
    (hd : (X ⊔ Y) ⊓ V = ⊥) : T.rel (X ⊔ V) (Y ⊔ V) = T.rel X Y := by
  rw [rel_sup_eq_of_right_le_target X le_sup_right,
    ← rel_inf_of_le (le_sup_left : X ≤ X ⊔ Y), inf_comm (X ⊔ Y),
    sup_inf_eq_of_left_le _ le_sup_right, inf_comm V, hd, sup_bot_eq]

end

/-- Pulling back along a right inverse equals projecting the intersection with the kernel of the complementary
idempotent. -/
theorem comap_right_inverse_eq_kernel_map {R : Type} [CommRing R] {M : SubspaceSystem.{0} R}
    {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) (A : M.Sub ι) :
    A.pullbackTensorValuation s = (A ⊓ (⊥ : M.Sub ι).pullbackTensorValuation (1 - s * t)).map t := by
  have e := matrix_map_eq_two_comaps h (⊤ : M.Sub κ)
  rw [subspace_pullback_top, inf_top_eq] at e
  rw [← e, inf_comm, ← subspace_inf_pullback_map, top_inf_eq, subspace_map_map_eq_mul, h, subspace_map_one]

/-- A relative-rank limit of a sequence of closed subspaces belongs to the closed sublattice. -/
theorem mem_closed_of_symmetric_rel_tendsto {T : ClosedSubspaceSystem} {ι : Type} [Fintype ι]
    (X : ℕ → T.Sub ι) (Y : T.Sub ι)
    (hX : ∀ n, X n ∈ T.C ι) (h : Tendsto (fun n => T.rel (X n) Y + T.rel Y (X n)) atTop (𝓝 0)) :
    Y ∈ T.C ι := by
  have hl (N : ℕ) : Y ⊔ T.approx_tensor_pow N (T.o.pow ι) ∈ T.L ι := by
    refine T.closed (fun n => X n ⊔ T.approx_tensor_pow N (T.o.pow ι)) _
      (fun n => T.truncateAtLevel_mem_lattice N _ (hX n)) ?_
    exact tendsto_nhds_bot_mono h (Eventually.of_forall fun n =>
      add_le_add (T.rel_sup_sup_le _ _ _) (T.rel_sup_sup_le _ _ _))
  obtain ⟨Z, hz, he⟩ := T.limit _ hl fun n => (ClosedSystemBasic.truncate_succ_sup_shift_eq n Y).symm
  suffices Y = Z from this.symm ▸ hz
  apply le_antisymm <;> apply T.strict <;> refine nonpos_iff_eq_zero.1 (ge_of_tendsto' h fun n => ?_) <;>
    rw [add_comm] <;> refine (T.rel_triangle_bound _ (X n) _).trans ?_
  · refine add_le_add le_rfl ?_
    rw [T.rel_eq_iSup_truncate _ (hX n) _ hz]
    refine iSup_le fun k => ?_
    rw [sup_assoc, he, T.rel_sup_right_eq]
    exact T.rel_le_rel_of_right_ge _ le_sup_left
  · refine add_le_add ?_ le_rfl
    rw [T.rel_eq_iSup_truncate _ hz _ (hX n)]
    refine iSup_le fun k => ?_
    rw [sup_right_comm, he, sup_right_comm, sup_assoc, T.rel_sup_right_eq]
    exact T.rel_le_rel_of_right_ge _ le_sup_left

theorem padic_idempotent_sequence_complement {P : ℕ} {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε) : IsPadicIdempotentSequence P (fun N => 1 - ε N) := by
  intro N
  refine ⟨?_, ?_⟩
  · convert (hε N).1 using 1; ring
  · convert neg_mem (hε N).2 using 1; ring

/-! ### Complementary blocks and their shifts -/

/-- Bundles two complementary saturated stable blocks, the matrix compatibility of the main block, and its
rank formula. -/
structure ComplementaryIntegralBlocks (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O) (f : ℕ) where
  u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)
  u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)
  pure : ∀ (κ : Type) [Fintype κ], T.IsSaturatedSubspace (u κ)
  complement_block_mem_closed : ∀ {κ : Type} [Fintype κ], u' κ ∈ T.C (κ × D)
  op : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), restrictedMatrixImage T ω t (u κ) ≤ u κ'
  sup : ∀ (κ : Type) [Fintype κ], u κ ⊔ u' κ = T.o.pow (κ × D)
  inf : ∀ (κ : Type) [Fintype κ], u κ ⊓ u' κ = ⊥
  rk : ∀ (κ : Type) [Fintype κ], T.endomorphismRank (u κ) = f * Fintype.card κ

namespace ComplementaryIntegralBlocks
variable {T : ClosedSubspaceSystem} {ω : Module.Basis D ℤ O} {f : ℕ}
    (B : ComplementaryIntegralBlocks T ω f) {κ κ' : Type} [Fintype κ]
  [Fintype κ']

def HasFiniteSupportBound (S : T.Sub (κ × D)) :
    Prop := Tendsto (fun φ : ℝ => T.rel S (T.approx_tensor_pow (-φ) (B.u κ))) atTop (𝓝 0)

theorem main_block_mem_closed : B.u κ ∈ T.C (κ × D) := (B.pure κ).1

theorem stable (κ : Type) [Fintype κ] [DecidableEq κ] : IsIntegralScalarStable T ω (B.u κ) := fun _ => B.op _

theorem rel_base_shift {s : ℝ} (hs : 0 ≤ s) :
    T.rel (T.approx_tensor_pow (-s) (B.u κ)) (B.u κ) = ENNReal.ofReal (s * (f * (Fintype.card κ : ℝ))) := by
  rw [← rel_shift_closed_eq s (T.shift_mem_closed _ _ B.main_block_mem_closed) B.main_block_mem_closed,
    ← shift_add_closed _ _ B.main_block_mem_closed, add_neg_cancel,
    shift_zero_closed B.main_block_mem_closed, (B.pure κ).rel_shift_closed_eq hs, B.rk]

theorem shifted_complementary_blocks_inf_bot (a b : ℝ) :
    T.approx_tensor_pow a (B.u κ) ⊓ T.approx_tensor_pow b (B.u' κ) = ⊥ := by
  refine le_antisymm ?_ bot_le
  refine (inf_le_inf (shift_anti_closed (min_le_left a b) B.main_block_mem_closed)
    (shift_anti_closed (min_le_right a b) B.complement_block_mem_closed)).trans ?_
  rw [← shift_inf_closed _ B.main_block_mem_closed B.complement_block_mem_closed, B.inf,
    shift_bot_eq_bot]

theorem HasFiniteSupportBound.mono {S S' : T.Sub (κ × D)} (h : B.HasFiniteSupportBound S) (le : S' ≤ S) :
    B.HasFiniteSupportBound S' :=
  tendsto_nhds_bot_mono h (Eventually.of_forall fun _ => T.rel_le_rel_of_left_le le _)

theorem HasFiniteSupportBound.join_closed {S S' : T.Sub (κ × D)} (h : B.HasFiniteSupportBound S)
    (h' : B.HasFiniteSupportBound S') :
    B.HasFiniteSupportBound (S ⊔ S') := by
  have := h.add h'
  rw [add_zero] at this
  refine tendsto_nhds_bot_mono this (Eventually.of_forall fun φ => ?_)
  simpa only [sup_idem] using RelativeRankTheory.rel_sup_sup_le_add T.toRelativeRankSubspaceSystem
    S (T.approx_tensor_pow (-φ) (B.u κ)) S' (T.approx_tensor_pow (-φ) (B.u κ))

theorem tendsto_shift_of_le {ι : Type} [Fintype ι] {S U : T.Sub ι} (h : S ≤ U) (hu : U ∈ T.C ι) :
    Tendsto (fun r : ℝ => T.rel S (T.approx_tensor_pow (-r) U)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun r hr => ?_)
  exact (T.rel_eq_zero_of_le (h.trans ((shift_zero_closed hu).ge.trans
    (shift_anti_closed (neg_nonpos.2 hr) hu)))).symm

theorem main_block_is_asymptotically_inside : B.HasFiniteSupportBound (B.u κ) :=
  tendsto_shift_of_le le_rfl B.main_block_mem_closed

theorem HasFiniteSupportBound.approx_tensor_pow {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D))
    (h : B.HasFiniteSupportBound S) (r : ℝ) :
    B.HasFiniteSupportBound (T.approx_tensor_pow r S) := by
  have h2 : Tendsto (fun φ : ℝ => φ + r) atTop atTop := tendsto_atTop_add_const_right _ r tendsto_id
  refine (h.comp h2).congr (fun φ => ?_)
  show T.rel S (T.approx_tensor_pow (-(φ + r)) (B.u κ)) = T.rel (T.approx_tensor_pow r S) (T.approx_tensor_pow (-φ) (B.u κ))
  rw [← rel_shift_closed_eq r hS (T.shift_mem_closed _ _ B.main_block_mem_closed),
    ← shift_add_closed r _ B.main_block_mem_closed, show r + -(φ + r) = -φ by ring]

theorem shifted_main_inside (r : ℝ) : B.HasFiniteSupportBound (T.approx_tensor_pow r (B.u κ)) :=
  HasFiniteSupportBound.approx_tensor_pow B B.main_block_mem_closed B.main_block_is_asymptotically_inside r

theorem inf_shifted_complement_eq_bot {S : T.Sub (κ × D)} (h : B.HasFiniteSupportBound S) (ψ : ℝ) :
    S ⊓ T.approx_tensor_pow ψ (B.u' κ) = ⊥ := by
  refine eq_bot_iff.2 (T.strict (nonpos_iff_eq_zero.1 (ge_of_tendsto' h fun φ => ?_)))
  have e : S ⊓ T.approx_tensor_pow ψ (B.u' κ) ⊓ T.approx_tensor_pow (-φ) (B.u κ) = ⊥ := by
    rw [inf_assoc, inf_comm (T.approx_tensor_pow ψ _), B.shifted_complementary_blocks_inf_bot, inf_bot_eq]
  rw [← e, T.rel_eq_rel_inf_right]
  exact T.rel_le_rel_of_left_le inf_le_left _

/-- Adding a shifted complementary block to both subspaces preserves their relative rank when they are
asymptotically inside the main block. -/
theorem rel_sup_shifted_complement_eq {S S' : T.Sub (κ × D)} (h : B.HasFiniteSupportBound S)
    (h' : B.HasFiniteSupportBound S') (ψ : ℝ) :
    T.rel (S ⊔ T.approx_tensor_pow ψ (B.u' κ)) (S' ⊔ T.approx_tensor_pow ψ (B.u' κ)) = T.rel S S' :=
  rel_sup_disjoint (B.inf_shifted_complement_eq_bot (HasFiniteSupportBound.join_closed B h h') ψ)

theorem HasFiniteSupportBound.ofComparison {S : T.Sub (κ × D)} (h : B.HasFiniteSupportBound S) (t : Matrix κ' κ O) :
    B.HasFiniteSupportBound (restrictedMatrixImage T ω t S) := by
  refine tendsto_nhds_bot_mono h (Eventually.of_forall fun φ => ?_)
  have hle : restrictedMatrixImage T ω t (T.approx_tensor_pow (-φ) (B.u κ)) ≤ T.approx_tensor_pow (-φ) (B.u κ') := by
    unfold restrictedMatrixImage
    rw [← shift_map_closed _ _ B.main_block_mem_closed]
    exact (shift_le_shift_iff_closed _ (T.map_mem_closed _ _ B.main_block_mem_closed) B.main_block_mem_closed).2 (B.op t)
  exact (T.rel_le_rel_of_right_ge _ hle).trans (T.rel_image_le_of_val_control _ _ _)

theorem action_fixes_shift_base_pow (r : ℝ) :
    T.approx_tensor_pow r (T.o.pow (κ × D)) = T.approx_tensor_pow r (B.u κ) ⊔ T.approx_tensor_pow r (B.u' κ) := by
  rw [← shift_sup_closed _ B.main_block_mem_closed B.complement_block_mem_closed, B.sup]

theorem rel_block_base_ne_top_of_inside {X : T.Sub (κ × D)} (h : B.HasFiniteSupportBound X) :
    T.rel X (B.u κ) ≠ ∞ := by
  obtain ⟨φ, hφ, hs⟩ := ((h.eventually (gt_mem_nhds zero_lt_one)).and (eventually_ge_atTop (0 : ℝ))).exists
  have h2 : T.rel (T.approx_tensor_pow (-φ) (B.u κ)) (B.u κ) ≠ ∞ := by
    rw [B.rel_base_shift hs]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_lt hφ, h2⟩) (T.rel_triangle_bound _ _ _)

end ComplementaryIntegralBlocks

open ComplementaryIntegralBlocks

theorem integral_scalar_stable_shift {T : ClosedSubspaceSystem} {ω : Module.Basis D ℤ O}
    {κ : Type} [Fintype κ] [DecidableEq κ]
    {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) (h : IsIntegralScalarStable T ω S)
    (r : ℝ) : IsIntegralScalarStable T ω (T.approx_tensor_pow r S) := fun a => by
  unfold integralScalarImage restrictedMatrixImage at *
  rw [← shift_map_closed _ _ hS]
  exact (shift_le_shift_iff_closed _ (T.map_mem_closed _ _ hS) hS).2 (h a)

/-! ### The closed subspace system on the main block -/

namespace ShiftedPrimeBlockConstruction
variable {T : ClosedSubspaceSystem} {ω : Module.Basis D ℤ O} {f : ℕ} [DecidableEq D]

local notation "Coord" => SubspaceSystem.Sub (stableIntCoordinateSystem ω T)
local notation "J" => stableEmbedding ω T
local notation "ρ" => stableIntCoordinateRel ω T f

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem stable_coordinate_image_is_stable [DecidableEq κ] (A : Coord κ) : IsIntegralScalarStable T ω (J κ A) :=
  (stable_range (ω := ω) _).1 ⟨A, rfl⟩

theorem coordinate_rel (A B : Coord κ) :
    ρ A B = (f : ℝ≥0∞)⁻¹ * T.rel (J κ A) (J κ B) :=
  ENNReal.div_eq_inv_mul

/-- Chooses the modeled subspace corresponding to the main block in unit arity. -/
def blockBaseSubspace (B : ComplementaryIntegralBlocks T ω f) :
    Coord Unit := stablePreimage (stable_range (ω := ω)) (B.u Unit)

theorem embed_block_base_eq_main_block (B : ComplementaryIntegralBlocks T ω f) :
    J Unit (blockBaseSubspace B) = B.u Unit :=
  embed_preimage stable_range (B.stable Unit)

theorem embed_block_base_pow_eq_main (B : ComplementaryIntegralBlocks T ω f) (κ : Type) [Fintype κ] :
    J κ ((blockBaseSubspace B).pow κ) = B.u κ := by
  classical
  apply le_antisymm
  · rw [← matrixSup_one_const_eq_pow, matrixSupSubspace,
      Finset.apply_sup_eq_sup_comp _ (embed_sup stable_range) stable_coordinate_embed_bot]
    refine Finset.sup_le fun i _ => ?_
    rw [Function.comp_apply, localFiltrationBoxDefect, block_embedding_map_int, embed_block_base_eq_main_block]
    exact B.op _
  · have hX := embed_preimage stable_range (B.stable κ)
    rw [← hX]
    refine (J κ).monotone ?_
    rw [subspace_pow_eq_inf_pullbacks]
    refine Finset.le_inf fun i _ => ?_
    rw [← subspace_map_le_iff_le_pullback, ← (J Unit).le_iff_le, block_embedding_map_int, hX,
      embed_block_base_eq_main_block]
    exact B.op _

variable (B : ComplementaryIntegralBlocks T ω f)

/-- Selects modeled subspaces whose images are closed and lie asymptotically inside the distinguished block. -/
def closedBlockSublattice (κ : Type) [Fintype κ] : Sublattice (Coord κ) where
  carrier := {A | J κ A ∈ T.C (κ × D) ∧ B.HasFiniteSupportBound (J κ A)}
  supClosed' := fun A hA A' hA' => by
    refine ⟨?_, ?_⟩ <;> rw [embed_sup stable_range]
    exacts [(T.C _).sup_mem hA.1 hA'.1, HasFiniteSupportBound.join_closed B hA.2 hA'.2]
  infClosed' := fun A hA A' hA' => by
    refine ⟨?_, ?_⟩ <;> rw [embed_inf stable_range]
    exacts [(T.C _).inf_mem hA.1 hA'.1, HasFiniteSupportBound.mono B hA.2 inf_le_left]

/-- Selects closed subspaces asymptotically in the block whose embedded images have finite relative
codimension in the block base. -/
def finiteBlockLattice (κ : Type) [Fintype κ] : Sublattice (Coord κ) where
  carrier := {A | A ∈ closedBlockSublattice B κ ∧ T.rel (B.u κ) (J κ A) ≠ ∞}
  supClosed' := fun A hA A' hA' => by
    refine ⟨(closedBlockSublattice B κ).sup_mem hA.1 hA'.1, ?_⟩
    rw [embed_sup stable_range]
    exact ne_top_of_le_ne_top hA.2 (T.rel_le_rel_of_right_ge _ le_sup_left)
  infClosed' := fun A hA A' hA' => by
    refine ⟨(closedBlockSublattice B κ).inf_mem hA.1 hA'.1, ?_⟩
    rw [embed_inf stable_range]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA.2, hA'.2⟩) (rel_inf_target_le_add _ _ _)

/-- Applies the ambient shift to a modeled subspace through its embedding and chooses a preimage. -/
def transportedBlockShift (r : ℝ) {κ : Type} [Fintype κ] (A : Coord κ) :
    Coord κ := stablePreimage (stable_range (ω := ω)) (T.approx_tensor_pow r (J κ A))

variable {B}

theorem embed_block_shift_eq_shift {A : Coord κ} (hA : A ∈ closedBlockSublattice B κ) (r : ℝ) :
    J κ (transportedBlockShift r A) = T.approx_tensor_pow r (J κ A) := by
  classical
  exact embed_preimage stable_range (integral_scalar_stable_shift hA.1 (stable_coordinate_image_is_stable A) r)

theorem block_shift_mem_closed_sublattice {A : Coord κ} (hA : A ∈ closedBlockSublattice B κ) (r : ℝ) :
    transportedBlockShift r A ∈ closedBlockSublattice B κ := by
  refine ⟨?_, ?_⟩ <;> rw [embed_block_shift_eq_shift hA]
  exacts [T.shift_mem_closed _ _ hA.1, HasFiniteSupportBound.approx_tensor_pow B hA.1 hA.2 r]

theorem block_base_pow_mem_closed_sublattice (κ : Type) [Fintype κ] :
    (blockBaseSubspace B).pow κ ∈ closedBlockSublattice B κ := by
  refine ⟨?_, ?_⟩ <;> rw [embed_block_base_pow_eq_main]
  exacts [B.main_block_mem_closed, main_block_is_asymptotically_inside B]

theorem embed_shift_block_base_pow (κ : Type) [Fintype κ] (r : ℝ) :
    J κ (transportedBlockShift r ((blockBaseSubspace B).pow κ)) = T.approx_tensor_pow r (B.u κ) := by
  rw [embed_block_shift_eq_shift (block_base_pow_mem_closed_sublattice κ), embed_block_base_pow_eq_main]

theorem transported_block_shift_add (s t : ℝ) {A : Coord κ} (hA : A ∈ closedBlockSublattice B κ) :
    transportedBlockShift (s + t) A = transportedBlockShift s (transportedBlockShift t A) := by
  apply (J κ).injective
  simp only [embed_block_shift_eq_shift hA, embed_block_shift_eq_shift (block_shift_mem_closed_sublattice hA t),
    shift_add_closed _ _ hA.1]

theorem transported_block_shift_zero {A : Coord κ} (hA : A ∈ closedBlockSublattice B κ) :
    transportedBlockShift 0 A = A := by
  apply (J κ).injective
  rw [embed_block_shift_eq_shift hA, shift_zero_closed hA.1]

omit [DecidableEq D] in
theorem rel_main_block_shift_ne_top (r : ℝ) : T.rel (B.u κ) (T.approx_tensor_pow r (B.u κ)) ≠ ∞ := by
  rcases le_total 0 r with hr | hr
  · rw [(B.pure κ).rel_shift_closed_eq hr]
    exact ENNReal.ofReal_ne_top
  · rw [T.rel_eq_zero_of_le ((shift_zero_closed B.main_block_mem_closed).ge.trans
      (shift_anti_closed hr B.main_block_mem_closed))]
    exact ENNReal.zero_ne_top

theorem block_shift_mem_finite_lattice {A : Coord κ} (hA : A ∈ finiteBlockLattice B κ) (r : ℝ) :
    transportedBlockShift r A ∈ finiteBlockLattice B κ := by
  refine ⟨block_shift_mem_closed_sublattice hA.1 r, ?_⟩
  rw [embed_block_shift_eq_shift hA.1]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨rel_main_block_shift_ne_top r, ?_⟩)
    (T.rel_triangle_bound _ (T.approx_tensor_pow r (B.u κ)) _)
  rw [rel_shift_closed_eq r B.main_block_mem_closed hA.1.1]
  exact hA.2

variable (B) in
def transportedShift (s : ℝ) (κ : Type) [Fintype κ] : finiteBlockLattice B κ ≃o finiteBlockLattice B κ where
  toFun A := ⟨transportedBlockShift (-s) A.1, block_shift_mem_finite_lattice A.2 _⟩
  invFun A := ⟨transportedBlockShift s A.1, block_shift_mem_finite_lattice A.2 _⟩
  left_inv A := Subtype.ext (by
    simpa only [add_neg_cancel, transported_block_shift_zero A.2.1] using (transported_block_shift_add s (-s) A.2.1).symm)
  right_inv A := Subtype.ext (by
    simpa only [neg_add_cancel, transported_block_shift_zero A.2.1] using (transported_block_shift_add (-s) s A.2.1).symm)
  map_rel_iff' {A A'} := by
    change transportedBlockShift (-s) A.1 ≤ transportedBlockShift (-s) A'.1 ↔ A.1 ≤ A'.1
    rw [← (J κ).le_iff_le, embed_block_shift_eq_shift A.2.1, embed_block_shift_eq_shift A'.2.1,
      shift_le_shift_iff_closed _ A.2.1.1 A'.2.1.1, (J κ).le_iff_le]

theorem block_shift_order_iso_apply (s : ℝ) (A : finiteBlockLattice B κ) :
    (transportedShift B s κ A).1 = transportedBlockShift (-s) A.1 := rfl

theorem bot_mem_closed_block_sublattice : (⊥ : Coord κ) ∈ closedBlockSublattice B κ := by
  refine ⟨?_, ?_⟩ <;> rw [stable_coordinate_embed_bot]
  exacts [T.bot_mem' _, tendsto_shift_of_le bot_le B.main_block_mem_closed]

theorem matrix_image_mem_closed_block (t : Matrix κ ι ℤ) :
    ∀ S ∈ closedBlockSublattice B ι, S.map t ∈ closedBlockSublattice B κ := by
  intro S hS
  refine ⟨?_, ?_⟩ <;> rw [block_embedding_map_int]
  exacts [T.map_mem_closed _ _ hS.1, HasFiniteSupportBound.ofComparison B hS.2 (toshiftedReference t)]

theorem inf_comap_mem_closed_block (t : Matrix κ ι ℤ) :
    ∀ S ∈ closedBlockSublattice B ι, ∀ S' ∈ closedBlockSublattice B κ, S ⊓ S'.pullbackTensorValuation t ∈ closedBlockSublattice B ι := by
  intro S hS S' hS'
  refine ⟨?_, ?_⟩ <;> rw [embed_inf stable_range, block_embedding_comap_int]
  exacts [T.inf_comap_mem_closed _ _ hS.1 _ hS'.1, HasFiniteSupportBound.mono B hS.2 inf_le_left]

theorem rel_base_comap_ne_top (t : Matrix κ ι ℤ) {A : Coord κ}
    (hA : A ∈ finiteBlockLattice B κ) :
    T.rel (B.u ι) (J ι (A.pullbackTensorValuation t)) ≠ ∞ := by
  rw [block_embedding_comap_int]
  exact ne_top_of_le_ne_top hA.2 ((T.rel_le_rel_of_left_le
    (subspace_map_le_iff_le_pullback.1 (B.op (toshiftedReference t))) _).trans (T.rel_matrix_comap_le _ _ _))

theorem block_shift_sup (r : ℝ) {A A' : Coord κ} (hA : A ∈ closedBlockSublattice B κ)
    (hA' : A' ∈ closedBlockSublattice B κ) :
    transportedBlockShift r (A ⊔ A') = transportedBlockShift r A ⊔ transportedBlockShift r A' := by
  apply (J κ).injective
  simp only [embed_block_shift_eq_shift ((closedBlockSublattice B κ).sup_mem hA hA'), embed_sup stable_range,
    embed_block_shift_eq_shift hA, embed_block_shift_eq_shift hA', shift_sup_closed _ hA.1 hA'.1]

theorem block_shift_matrix_image (r : ℝ) (t : Matrix κ ι ℤ) {A : Coord ι} (hA : A ∈ closedBlockSublattice B ι) :
    transportedBlockShift r (A.map t) = (transportedBlockShift r A).map t := by
  apply (J κ).injective
  simp only [embed_block_shift_eq_shift (matrix_image_mem_closed_block t A hA), block_embedding_map_int,
    embed_block_shift_eq_shift hA, shift_map_closed _ _ hA.1]

theorem block_shift_inf_comap (r : ℝ) (t : Matrix κ ι ℤ) {A : Coord ι} (hA : A ∈ closedBlockSublattice B ι)
    {A' : Coord κ} (hA' : A' ∈ closedBlockSublattice B κ) :
    transportedBlockShift r (A ⊓ A'.pullbackTensorValuation t) =
      transportedBlockShift r A ⊓ (transportedBlockShift r A').pullbackTensorValuation t := by
  apply (J ι).injective
  simp only [embed_block_shift_eq_shift (inf_comap_mem_closed_block t A hA A' hA'), embed_inf stable_range,
    block_embedding_comap_int, embed_block_shift_eq_shift hA, embed_block_shift_eq_shift hA',
    shift_inf_comap_closed _ _ hA.1 hA'.1]

include B in
theorem transported_block_shift_bot (r : ℝ) : transportedBlockShift r (⊥ : Coord κ) = ⊥ := by
  apply (J κ).injective
  rw [embed_block_shift_eq_shift (bot_mem_closed_block_sublattice (B := B)), stable_coordinate_embed_bot,
    shift_bot_eq_bot]

/-- The finite block lattice is closed under convergence in symmetric relative rank. -/
theorem finite_block_lattice_is_closed (hf : 0 < f) (A : ℕ → Coord ι) (A' : Coord ι)
    (hA : ∀ n, A n ∈ finiteBlockLattice B ι)
    (h : Tendsto (fun n => ρ (A n) A' + ρ A' (A n)) atTop (𝓝 0)) : A' ∈ finiteBlockLattice B ι := by
  have hT : Tendsto (fun n => T.rel (J ι (A n)) (J ι A') + T.rel (J ι A') (J ι (A n)))
      atTop (𝓝 0) := by
    simp_rw [ambient_rel_eq_mul_stable_int_rel ω T hf, ← mul_add]
    simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.natCast_ne_top f))
  have hC : J ι A' ∈ T.C (ι × D) := mem_closed_of_symmetric_rel_tendsto _ _ (fun n => (hA n).1.1) hT
  have hIn : B.HasFiniteSupportBound (J ι A') := by
    apply ENNReal.tendsto_nhds_zero.2
    intro ε hε
    obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 hT) (ε / 2) (ENNReal.half_pos hε.ne')).exists
    filter_upwards [(ENNReal.tendsto_nhds_zero.1 (hA n).1.2) (ε / 2) (ENNReal.half_pos hε.ne')] with φ hφ
    exact (T.rel_triangle_bound _ (J ι (A n)) _).trans
      ((add_le_add (le_add_self.trans hn) hφ).trans_eq (ENNReal.add_halves ε))
  obtain ⟨n, hn⟩ := (hT.eventually (gt_mem_nhds zero_lt_one)).exists
  exact ⟨⟨hC, hIn⟩, ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(hA n).2,
    ne_top_of_lt (lt_of_le_of_lt le_self_add hn)⟩) (T.rel_triangle_bound _ (J ι (A n)) _)⟩

/-- A compatible sequence of finite block truncations has a closed block limit with exactly the prescribed
truncations. -/
theorem exists_block_limit_of_truncations (S : ℕ → Coord ι) (hS : ∀ n, S n ∈ finiteBlockLattice B ι)
    (h : ∀ n : ℕ, S n = S (n + 1) ⊔ transportedBlockShift (n : ℝ) ((blockBaseSubspace B).pow ι)) :
    ∃ S' ∈ closedBlockSublattice B ι, ∀ n : ℕ, S' ⊔ transportedBlockShift (n : ℝ) ((blockBaseSubspace B).pow ι) =
      S n := by
  classical
  let X n := J ι (S n)
  have step (n : ℕ) : X n = X (n + 1) ⊔ T.approx_tensor_pow n (B.u ι) := by
    unfold X
    rw [h n, embed_sup stable_range, embed_shift_block_base_pow]
  have anti : Antitone X := antitone_nat_of_succ_le fun n => le_sup_left.trans (step n).ge
  -- Complete at each ambient precision. The added complementary summand disappears in the limit.
  have mem (n : ℕ) := T.truncateAtLevel_mem_lattice n (X n) (hS n).1.1
  have compat (n : ℕ) : T.truncateAtLevel n (X n) =
      T.truncateAtLevel (n + 1 : ℕ) (X (n + 1)) ⊔ T.approx_tensor_pow n (T.o.pow (ι × D)) := by
    rw [ClosedSystemBasic.truncate_succ_sup_shift_eq, step n]
    unfold truncateAtLevel
    rw [B.action_fixes_shift_base_pow, sup_assoc, sup_left_idem]
  obtain ⟨U, hU, he⟩ := T.limit _ mem compat
  have inside : B.HasFiniteSupportBound U := by
    refine HasFiniteSupportBound.mono B (hS 0).1.2
      (le_of_forall_le_nat_truncate hU (hS 0).1.1 fun n => ?_)
    exact le_sup_left.trans ((he n).le.trans (sup_le_sup_right (anti (Nat.zero_le n)) _))
  have stable : IsIntegralScalarStable T ω U := fun a => by
    refine le_of_forall_le_nat_truncate (T.map_mem_closed _ _ hU) hU fun n => ?_
    have hs := scalar_stable_sup (stable_coordinate_image_is_stable (S n))
      (S' := T.approx_tensor_pow n (T.o.pow (ι × D))) (fun _ => ClosedSystemBasic.map_shift_base_pow_le _ _)
    exact (subspace_map_mono _ (le_sup_left.trans (he n).le)).trans ((hs a).trans (he n).ge)
  obtain ⟨V, rfl⟩ := (stable_range (ω := ω) U).2 stable
  refine ⟨V, ⟨hU, inside⟩, fun n => (J ι).injective ?_⟩
  rw [embed_sup stable_range, embed_shift_block_base_pow]
  have e := he n
  rw [B.action_fixes_shift_base_pow, ← sup_assoc, ← sup_assoc,
    sup_eq_left.2 (show T.approx_tensor_pow n (B.u ι) ≤ X n from le_sup_right.trans (step n).ge)] at e
  have hd := B.inf_shifted_complement_eq_bot (HasFiniteSupportBound.join_closed B
    (HasFiniteSupportBound.join_closed B inside (B.shifted_main_inside n)) (hS n).1.2) n
  have heq := congrArg (· ⊓ (J ι V ⊔ T.approx_tensor_pow n (B.u ι) ⊔ X n)) e
  rw [sup_inf_eq_of_left_le _ le_sup_left, sup_inf_eq_of_left_le _ le_sup_right, inf_comm (T.approx_tensor_pow _ _),
    hd, sup_bot_eq, sup_bot_eq] at heq
  exact heq

theorem direct_sum_mem_closed_block : ∀ S ∈ closedBlockSublattice B ι, ∀ S' ∈ closedBlockSublattice B κ,
    S.degree_direct_sum_of_generated S' ∈ closedBlockSublattice B (ι ⊕ κ) := by
  intro S hS S' hS'
  classical
  rw [direct_sum_eq_sup_row_embeddings]
  exact Sublattice.sup_mem (matrix_image_mem_closed_block _ _ hS) (matrix_image_mem_closed_block _ _ hS')

/-- Constructs the closed shifted local subspace system from a positive rescaling and a pair of complementary
integral blocks. -/
abbrev closedPrimeBlockSystem (hf : 0 < f) (B : ComplementaryIntegralBlocks T ω f) : ClosedSubspaceSystem where
  toCompleteRelativeRankSystem := completeStableIntRankSystem ω T f hf
  o := blockBaseSubspace B
  L := finiteBlockLattice B
  base_pow_mem_lattice κ _ :=
    ⟨block_base_pow_mem_closed_sublattice κ, by rw [embed_block_base_pow_eq_main, T.rel_eq_zero_of_le le_rfl]; exact ENNReal.zero_ne_top⟩
  fin A hA := by
    change ρ _ _ ≠ ∞ ∧ ρ _ _ ≠ ∞
    rw [coordinate_rel, coordinate_rel, embed_block_base_pow_eq_main]
    have hn := ENNReal.inv_ne_top.2 (show (f : ℝ≥0∞) ≠ 0 by exact_mod_cast hf.ne')
    exact ⟨ENNReal.mul_ne_top hn (B.rel_block_base_ne_top_of_inside hA.1.2), ENNReal.mul_ne_top hn hA.2⟩
  inf_comap_mem_lattice t A hA A' hA' := by
    refine ⟨inf_comap_mem_closed_block t A hA.1 A' hA'.1, ?_⟩
    rw [embed_inf stable_range]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA.2, rel_base_comap_ne_top t hA'⟩) (rel_inf_target_le_add _ _ _)
  map_sup_mem_lattice {ι κ} _ _ t A hA A' hA' := by
    refine ⟨(closedBlockSublattice B κ).sup_mem (matrix_image_mem_closed_block t A hA.1) hA'.1, ?_⟩
    rw [embed_sup stable_range]
    exact ne_top_of_le_ne_top hA'.2 (T.rel_le_rel_of_right_ge _ le_sup_right)
  map_mem' {ι κ} _ _ _ t s h := by
    classical
    refine ⟨fun A hA => ⟨matrix_image_mem_closed_block t A hA.1, ?_⟩, fun A hA => ⟨?_, ?_⟩⟩
    · have hle : (blockBaseSubspace B).pow κ ≤ ((blockBaseSubspace B).pow ι).map t := by
        have le := subspace_map_mono t (matrix_map_pow_le s (blockBaseSubspace B))
        rwa [subspace_map_map_eq_mul, h, subspace_map_one] at le
      have h1 := T.rel_le_rel_of_left_le ((J κ).monotone hle) (J κ (A.map t))
      simp only [embed_block_base_pow_eq_main, block_embedding_map_int] at h1
      rw [block_embedding_map_int]
      exact ne_top_of_le_ne_top hA.2 (h1.trans (T.rel_image_le_of_val_control _ _ _))
    · rw [comap_right_inverse_eq_kernel_map h]
      exact matrix_image_mem_closed_block t _ (inf_comap_mem_closed_block _ A hA.1 ⊥ bot_mem_closed_block_sublattice)
    · exact rel_base_comap_ne_top s hA
  directSum_mem_lattice A hA A' hA' := by
    refine ⟨direct_sum_mem_closed_block A hA.1 A' hA'.1, ?_⟩
    rw [subspace_direct_sum_eq_inf_pullbacks, embed_inf stable_range]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨rel_base_comap_ne_top _ hA, rel_base_comap_ne_top _ hA'⟩)
      (rel_inf_target_le_add _ _ _)
  closed A A' hA h := finite_block_lattice_is_closed hf A A' hA h
  shift := transportedShift B
  shift_add s t κ _ A := by
    apply Subtype.ext
    simp only [block_shift_order_iso_apply, neg_add, transported_block_shift_add _ _ A.2.1]
  rel_shift_invariant s κ _ A A' := by
    change ρ _ _ = ρ _ _
    simp only [block_shift_order_iso_apply, coordinate_rel, embed_block_shift_eq_shift A.2.1,
      embed_block_shift_eq_shift A'.2.1, rel_shift_closed_eq _ A.2.1.1 A'.2.1.1]
  base_pow_le_shift_and_rel s κ _ hs := by
    rw [block_shift_order_iso_apply]
    refine ⟨?_, ?_⟩
    · rw [← (J κ).le_iff_le, embed_shift_block_base_pow, embed_block_base_pow_eq_main]
      exact (shift_zero_closed B.main_block_mem_closed).ge.trans
        (shift_anti_closed (neg_nonpos.2 hs) B.main_block_mem_closed)
    · change ρ _ _ = _
      rw [coordinate_rel, embed_shift_block_base_pow, embed_block_base_pow_eq_main, B.rel_base_shift hs,
        mul_left_comm s,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← mul_assoc,
        ENNReal.inv_mul_cancel (by exact_mod_cast hf.ne') (ENNReal.natCast_ne_top f), one_mul]
  shift_map_sup_eq s {ι κ} _ _ t A A' := by
    simp only [block_shift_order_iso_apply, block_shift_sup _ (matrix_image_mem_closed_block t _ A.2.1) A'.2.1,
      block_shift_matrix_image _ t A.2.1]
  shift_inf_comap_eq s {ι κ} _ _ t A A' := block_shift_inf_comap (-s) t A.2.1 A'.2.1
  shift_map_and_comap_of_right_inv r {ι κ} _ _ _ t s h A := by
    classical
    refine ⟨block_shift_matrix_image _ t A.2.1, ?_⟩
    simp only [block_shift_order_iso_apply]
    rw [comap_right_inverse_eq_kernel_map h, comap_right_inverse_eq_kernel_map h,
      block_shift_matrix_image _ t (inf_comap_mem_closed_block _ _ A.2.1 ⊥ bot_mem_closed_block_sublattice),
      block_shift_inf_comap _ _ A.2.1 bot_mem_closed_block_sublattice, transported_block_shift_bot (B := B)]
  shift_directSum_eq r {ι κ} _ _ A A' := by
    classical
    simp only [block_shift_order_iso_apply, direct_sum_eq_sup_row_embeddings]
    rw [block_shift_sup _ (matrix_image_mem_closed_block _ _ A.2.1) (matrix_image_mem_closed_block _ _ A'.2.1),
      block_shift_matrix_image _ _ A.2.1, block_shift_matrix_image _ _ A'.2.1]
  C := closedBlockSublattice B
  lattice_le_closed _ _ _ h := h.1
  bot_mem' _ _ := bot_mem_closed_block_sublattice
  map_mem_closed := matrix_image_mem_closed_block
  inf_comap_mem_closed := inf_comap_mem_closed_block
  directSum_mem_closed := direct_sum_mem_closed_block
  approx_tensor_pow r := fun A => transportedBlockShift r A
  shift_mem_closed r := fun S hS => block_shift_mem_closed_sublattice hS r
  shift_eq_lattice_shift_neg t := fun A => by rw [block_shift_order_iso_apply, neg_neg]
  shift_le_self_of_nonneg t ht {κ} _ S hS := by
    rw [← (J κ).le_iff_le, embed_block_shift_eq_shift hS]
    exact T.shift_le_self_of_nonneg t ht _ hS.1
  shift_sup_base_eq t φ {κ} _ S hS := by
    have ho := block_base_pow_mem_closed_sublattice (B := B) κ
    rw [block_shift_sup _ hS (block_shift_mem_closed_sublattice ho _), ← transported_block_shift_add _ _ ho,
      add_sub_cancel]
  truncateAtLevel_mem_lattice φ {κ} _ S hS := by
    refine ⟨(closedBlockSublattice B κ).sup_mem hS (block_shift_mem_closed_sublattice (block_base_pow_mem_closed_sublattice κ) _), ?_⟩
    rw [embed_sup stable_range, embed_shift_block_base_pow]
    exact ne_top_of_le_ne_top (rel_main_block_shift_ne_top φ) (T.rel_le_rel_of_right_ge _ le_sup_right)
  rel_eq_iSup_truncate S hS S' hS' := by
    change ρ S S' = ⨆ n : ℕ, ρ _ _
    rw [coordinate_rel, T.rel_eq_iSup_truncate _ hS.1 _ hS'.1, ENNReal.mul_iSup]
    refine iSup_congr fun φ => ?_
    simp only [coordinate_rel, embed_sup stable_range,
      embed_shift_block_base_pow, B.action_fixes_shift_base_pow, ← sup_assoc]
    congr 1
    open ComplementaryIntegralBlocks.HasFiniteSupportBound in
      exact B.rel_sup_shifted_complement_eq (join_closed B (join_closed B hS.2 hS'.2) (B.shifted_main_inside φ))
        (join_closed B hS'.2 (B.shifted_main_inside φ)) _
  limit S hS h := exists_block_limit_of_truncations S hS h
  tails {ι} _ A hA := by
    have hm : J ι A ⊔ B.u' ι ∈ T.L (ι × D) := by
      rw [mem_lattice_iff_rel_base_ne_top (Sublattice.sup_mem hA.1.1 B.complement_block_mem_closed),
        ← B.sup ι]
      exact ne_top_of_le_ne_top hA.2 (T.rel_sup_sup_le _ _ _)
    have h2 : Tendsto (fun φ : ℝ => T.rel (T.approx_tensor_pow φ (B.u ι)) (J ι A)) atTop (𝓝 0) := by
      refine tendsto_nhds_bot_mono (T.tails _ hm) (Eventually.of_forall fun φ => ?_)
      refine le_trans ?_ le_add_self
      dsimp only
      rw [← B.rel_sup_shifted_complement_eq (B.shifted_main_inside φ) hA.1.2 0,
        shift_zero_closed B.complement_block_mem_closed,
        rel_sup_eq_of_right_le_target _ le_sup_right, B.action_fixes_shift_base_pow]
      exact T.rel_le_rel_of_left_le le_sup_left _
    change Tendsto (fun φ : ℝ => ρ _ _ + ρ _ _) atTop (𝓝 0)
    simp_rw [coordinate_rel, embed_shift_block_base_pow, ← mul_add]
    have e := ENNReal.Tendsto.const_mul (hA.1.2.add h2)
      (Or.inr (ENNReal.inv_ne_top.2 (show (f : ℝ≥0∞) ≠ 0 by exact_mod_cast hf.ne')))
    simpa using e

variable {κ' : Type} [Fintype κ']

theorem iso_matrix_image_mem_closed_block (t : Matrix κ' κ O) :
    ∀ S ∈ closedBlockSublattice B κ, integralCoordinateOrderIso ω T κ' (((integralCoordinateOrderIso ω T κ).symm S).map t) ∈ closedBlockSublattice B κ' := by
  intro S hS
  refine ⟨?_, ?_⟩ <;> rw [integral_coordinate_embed_map, OrderIso.apply_symm_apply]
  exacts [T.map_mem_closed _ _ hS.1, HasFiniteSupportBound.ofComparison B hS.2 t]

theorem iso_inf_comap_mem_closed_block (t : Matrix κ' κ O) :
    ∀ S ∈ closedBlockSublattice B κ, ∀ S' ∈ closedBlockSublattice B κ',
    S ⊓ integralCoordinateOrderIso ω T κ (((integralCoordinateOrderIso ω T κ').symm S').pullbackTensorValuation t) ∈ closedBlockSublattice B κ := by
  intro S hS S' hS'
  refine ⟨?_, ?_⟩ <;> rw [embed_inf stable_range, integral_coordinate_embed_comap, OrderIso.apply_symm_apply]
  exacts [T.inf_comap_mem_closed _ _ hS.1 _ hS'.1, HasFiniteSupportBound.mono B hS.2 inf_le_left]

end ShiftedPrimeBlockConstruction

/-! ### Valuation and symmetry on the prime block -/

/-- Bundles a closed prime block, its ambient embedding and coefficient-ring model, and the scalar action
determined by the prime valuation. -/
structure PrimeBlockValuationModel (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O) (P : Nat.Primes) (𝔓 : Ideal O)
    (u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) (f : ℕ) where
  T' : ClosedSubspaceSystem
  coefficientRankSystem : RelativeRankSubspaceSystem.{0} O
  iso : ∀ (κ : Type) [Fintype κ], coefficientRankSystem.toSubspaceSystem.Sub κ ≃o T'.Sub κ
  J : ∀ (κ : Type) [Fintype κ], T'.Sub κ ↪o T.Sub (κ × D)
  embed_range_iff_scalar_stable : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : T.Sub (κ × D)),
    S ∈ Set.range (J κ) ↔ IsIntegralScalarStable T ω S
  embed_rel_eq_scale_mul : ∀ {κ : Type} [Fintype κ] (A B : T'.Sub κ), T.rel (J κ A) (J κ B) = (f : ℝ≥0∞) * T'.rel A B
  embed_base_pow_eq_block : ∀ (κ : Type) [Fintype κ], J κ (T'.o.pow κ) = u κ
  mem_closed_iff_embed_closed_inside : ∀ {κ : Type} [Fintype κ] (S : T'.Sub κ), S ∈ T'.C κ ↔ J κ S ∈ T.C (κ × D) ∧
    Tendsto (fun φ : ℝ => T.rel (J κ S) (T.approx_tensor_pow (-φ) (u κ))) atTop (𝓝 0)
  embed_closed_block_shift : ∀ (r : ℝ) {κ : Type} [Fintype κ], ∀ S ∈ T'.C κ, J κ (T'.approx_tensor_pow r S) = T.approx_tensor_pow r (J κ S)
  embed_int_matrix_image : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : T'.Sub κ),
    J κ' (S.map t) = restrictedMatrixImage T ω (toshiftedReference t) (J κ S)
  embed_int_matrix_comap : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : T'.Sub κ'),
    J κ (S.pullbackTensorValuation t) = restrictedMatrixComap T ω (toshiftedReference t) (J κ' S)
  embed_coefficient_matrix_image : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : T'.Sub κ),
    J κ' (iso κ' (((iso κ).symm S).map t)) = restrictedMatrixImage T ω t (J κ S)
  embed_coefficient_comap : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : T'.Sub κ'),
    J κ (iso κ (((iso κ').symm S).pullbackTensorValuation t)) = restrictedMatrixComap T ω t (J κ' S)
  iso_preserves_relative_rank : ∀ {κ : Type} [Fintype κ] (A B : coefficientRankSystem.toSubspaceSystem.Sub κ), T'.rel (iso κ A) (iso κ B) = coefficientRankSystem.rel A B
  iso_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : coefficientRankSystem.toSubspaceSystem.Sub κ),
    iso κ' (A.map (toshiftedReference t)) = (iso κ A).map t
  iso_preserves_int_comap : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : coefficientRankSystem.toSubspaceSystem.Sub κ'),
    iso κ (B.pullbackTensorValuation (toshiftedReference t)) = (iso κ' B).pullbackTensorValuation t
  iso_preserves_direct_sum : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : coefficientRankSystem.toSubspaceSystem.Sub κ) (B : coefficientRankSystem.toSubspaceSystem.Sub κ'),
    iso (κ ⊕ κ') (A.degree_direct_sum_of_generated B) = (iso κ A).degree_direct_sum_of_generated (iso κ' B)
  iso_matrix_image_mem_closed : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ,
    iso κ' (((iso κ).symm S).map t) ∈ T'.C κ'
  iso_inf_comap_mem_closed : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ, ∀ S' ∈ T'.C κ',
    S ⊓ iso κ (((iso κ').symm S').pullbackTensorValuation t) ∈ T'.C κ
  shift_iso_matrix_image : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ,
    T'.approx_tensor_pow r (iso κ' (((iso κ).symm S).map t)) = iso κ' (((iso κ).symm (T'.approx_tensor_pow r S)).map t)
  shift_iso_inf_comap : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ,
    ∀ S' ∈ T'.C κ', T'.approx_tensor_pow r (S ⊓ iso κ (((iso κ').symm S').pullbackTensorValuation t)) =
      T'.approx_tensor_pow r S ⊓ iso κ (((iso κ').symm (T'.approx_tensor_pow r S')).pullbackTensorValuation t)
  iso_matrix_image_base_pow_le : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
    iso κ' (((iso κ).symm (T'.o.pow κ)).map t) ≤ T'.o.pow κ'
  val : O → ℕ
  mem_prime_pow_iff_le_valuation : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a
  valuation_rational_prime_eq_one : val ((P : ℕ) : O) = 1
  scalar : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (a : O), a ≠ 0 → ∀ S ∈ T'.C κ,
    iso κ (((iso κ).symm S).map (a • (1 : Matrix κ κ O))) = T'.approx_tensor_pow (val a : ℝ) S

open ShiftedPrimeBlockConstruction

/-- Form the valuation model from complementary idempotent images of the required rank. -/
theorem exists_prime_block_valuation_model [IsDedekindDomain O] (T : ClosedSubspaceSystem)
    (ω : Module.Basis D ℤ O) {P : Nat.Primes}
    (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε)
    (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (hv : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (he : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (otherPrimeIdeal : Ideal O), otherPrimeIdeal.IsPrime → ((P : ℕ) : O) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → ε N ∈ otherPrimeIdeal ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u) (f : ℕ) (hf : 0 < f)
    {u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu' : IsIdempotentImageFamily T ω (fun N => 1 - ε N) u')
    (rk : ∀ (κ : Type) [Fintype κ], T.endomorphismRank (u κ) = f * Fintype.card κ) :
    Nonempty (PrimeBlockValuationModel T ω P 𝔓 u f) := by
  classical
  let B : ComplementaryIntegralBlocks T ω f := {
    u := u, u' := u'
    pure := fun _ _ => (local_idem_image_saturated_stable T ω hT hε hu).1
    complement_block_mem_closed := fun {_} _ => (hu' _).1
    op := restricted_matrix_image_le_idem_block T ω hT hε hu
    sup := fun _ _ => (idempotent_image_complementary T ω hT hε hu hu').1
    inf := fun _ _ => (idempotent_image_complementary T ω hT hε hu hu').2
    rk := rk }
  have scalar {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) (ha : a ≠ 0)
      (S : (stableIntCoordinateSystem ω T).Sub κ) (hS : S ∈ closedBlockSublattice B κ) :
      integralScalarImage T ω a (stableEmbedding ω T κ S) =
        T.approx_tensor_pow (val a : ℝ) (stableEmbedding ω T κ S) := by
    let X := stableEmbedding ω T κ S
    have hC (φ : ℝ) := Sublattice.inf_mem hS.1 (T.shift_mem_closed (-φ) _ (B.main_block_mem_closed (κ := κ)))
    have eq (φ : ℝ) := scalar_image_eq_shift_on_prime_block T ω hT hε 𝔓 val hv hP he hε0 hu _
      (hC φ) (scalar_stable_meet (stable_coordinate_image_is_stable S)
        (integral_scalar_stable_shift B.main_block_mem_closed (B.stable κ) _)) φ inf_le_right a ha
    have hlim : Tendsto (fun φ : ℝ => T.rel X (X ⊓ T.approx_tensor_pow (-φ) (B.u κ))) atTop (𝓝 0) :=
      hS.2.congr (fun φ => (T.rel_eq_rel_inf_right _ _).symm)
    apply le_antisymm <;> apply T.strict <;> refine nonpos_iff_eq_zero.1 (ge_of_tendsto' hlim fun φ => ?_)
    · have le := (shift_le_shift_iff_closed (val a : ℝ) (hC φ) hS.1).2 inf_le_left
      rw [← eq] at le
      exact (T.rel_le_rel_of_right_ge _ le).trans (T.rel_image_le_of_val_control _ _ _)
    · have le := (eq φ).ge.trans (subspace_map_mono _ (inf_le_left : X ⊓ _ ≤ X))
      exact (T.rel_le_rel_of_right_ge _ le).trans_eq (rel_shift_closed_eq _ hS.1 (hC φ))
  exact ⟨{ T' := closedPrimeBlockSystem hf B
           coefficientRankSystem := integralCoordinateRankSystem ω T f
           iso := fun κ _ => integralCoordinateOrderIso ω T κ
           J := fun κ _ => stableEmbedding ω T κ
           embed_range_iff_scalar_stable := stable_range
           embed_rel_eq_scale_mul := ambient_rel_eq_mul_stable_int_rel ω T hf
           embed_base_pow_eq_block := embed_block_base_pow_eq_main B
           mem_closed_iff_embed_closed_inside := fun _ => Iff.rfl
           embed_closed_block_shift := fun r => fun S hS => embed_block_shift_eq_shift hS r
           embed_int_matrix_image := embed_stable_int_subspace_map ω T
           embed_int_matrix_comap := embed_stable_int_subspace_comap ω T
           embed_coefficient_matrix_image := fun t S =>
             integral_coordinate_embed_map ω T t ((integralCoordinateOrderIso ω T _).symm S)
           embed_coefficient_comap := fun t S =>
             integral_coordinate_embed_comap ω T t ((integralCoordinateOrderIso ω T _).symm S)
           iso_preserves_relative_rank := fun _ _ => rfl
           iso_map := fun t A => (stableEmbedding ω T _).injective
             ((integral_coordinate_embed_map ω T _ A).trans (embed_stable_int_subspace_map ω T t _).symm)
           iso_preserves_int_comap := fun t A => (stableEmbedding ω T _).injective
             ((integral_coordinate_embed_comap ω T _ A).trans (embed_stable_int_subspace_comap ω T t _).symm)
           iso_preserves_direct_sum := fun _ _ => rfl
           iso_matrix_image_mem_closed := iso_matrix_image_mem_closed_block
           iso_inf_comap_mem_closed := iso_inf_comap_mem_closed_block
           shift_iso_matrix_image := fun r => fun t S hS => (stableEmbedding ω T _).injective (by
             rw [embed_block_shift_eq_shift (iso_matrix_image_mem_closed_block t S hS),
               integral_coordinate_embed_map, OrderIso.apply_symm_apply,
               integral_coordinate_embed_map, OrderIso.apply_symm_apply, embed_block_shift_eq_shift hS]
             exact shift_map_closed _ _ hS.1)
           shift_iso_inf_comap := fun r => fun t S hS S' hS' => (stableEmbedding ω T _).injective (by
             rw [embed_block_shift_eq_shift (iso_inf_comap_mem_closed_block t S hS S' hS'), embed_inf stable_range,
               embed_inf stable_range, integral_coordinate_embed_comap, OrderIso.apply_symm_apply, integral_coordinate_embed_comap, OrderIso.apply_symm_apply,
               embed_block_shift_eq_shift hS, embed_block_shift_eq_shift hS']
             exact shift_inf_comap_closed _ _ hS.1 hS'.1)
           iso_matrix_image_base_pow_le := fun t => (stableEmbedding ω T _).le_iff_le.1 (by
             rw [integral_coordinate_embed_map, OrderIso.apply_symm_apply, embed_block_base_pow_eq_main,
               embed_block_base_pow_eq_main]
             exact B.op t)
           val := val
           mem_prime_pow_iff_le_valuation := hv
           valuation_rational_prime_eq_one := hP
           scalar := fun a ha S hS => (stableEmbedding ω T _).injective
             ((integral_coordinate_embed_map ω T (a • (1 : Matrix _ _ O))
               ((integralCoordinateOrderIso ω T _).symm S)).trans
                 ((scalar a ha S hS).trans (embed_block_shift_eq_shift hS _).symm)) }⟩

/-- Lift the ambient action through the scalar-stable range of the prime block. -/
theorem exists_prime_block_equivariant_action {T : ClosedSubspaceSystem} {ω : Module.Basis D ℤ O}
    {P : Nat.Primes} (hT : T.IsPadicScalingAt P)
    {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε) {𝔓 : Ideal O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : IsIdempotentImageFamily T ω ε u) {f : ℕ} (hf : 0 < f) (M : PrimeBlockValuationModel T ω P 𝔓 u f)
    {Γ : Type} [Group Γ] (a : T.SubspaceSystemAction Γ) :
    ∃ a' : M.T'.SubspaceSystemAction Γ, ∀ (g : Γ) {κ : Type} [Fintype κ], ∀ S ∈ M.T'.C κ,
      M.J κ (a'.app g S) = a.app g (M.J κ S) := by
  classical
  let act (g : Γ) {κ : Type} [Fintype κ] (S : M.T'.Sub κ) :=
    stablePreimage M.embed_range_iff_scalar_stable (a.app g (M.J κ S))
  have closed {κ : Type} [Fintype κ] {S : M.T'.Sub κ} (hs : S ∈ M.T'.C κ) :=
    ((M.mem_closed_iff_embed_closed_inside S).1 hs).1
  have emb (g : Γ) {κ : Type} [Fintype κ] {S : M.T'.Sub κ} (hs : S ∈ M.T'.C κ) :
      M.J κ (act g S) = a.app g (M.J κ S) := by
    apply embed_preimage M.embed_range_iff_scalar_stable
    intro c
    unfold integralScalarImage restrictedMatrixImage
    rw [← a.map g _ _ (closed hs)]
    exact (a.app_le_app_iff_of_order_reflecting g (T.map_mem_closed _ _ (closed hs)) (closed hs)).2
      ((M.embed_range_iff_scalar_stable _).1 ⟨S, rfl⟩ c)
  have mem (g : Γ) {κ : Type} [Fintype κ] (S : M.T'.Sub κ) (hs : S ∈ M.T'.C κ) :
      act g S ∈ M.T'.C κ := by
    rw [M.mem_closed_iff_embed_closed_inside, emb g hs]
    refine ⟨a.mem g _ (closed hs), ((M.mem_closed_iff_embed_closed_inside S).1 hs).2.congr fun r => ?_⟩
    have e := a.rel g _ (closed hs) _ (T.shift_mem_closed (-r) _ (hu κ).1)
    rw [a.approx_tensor_pow g _ _ (hu κ).1, local_action_fixes_idempotent_image T ω hT hε hu a g] at e
    exact e.symm
  have join (g : Γ) {κ : Type} [Fintype κ] (S : M.T'.Sub κ) (hs : S ∈ M.T'.C κ)
      (B : M.T'.Sub κ) (hb : B ∈ M.T'.C κ) : act g (S ⊔ B) = act g S ⊔ act g B := by
    apply (M.J κ).injective
    rw [emb g (Sublattice.sup_mem hs hb), embed_sup M.embed_range_iff_scalar_stable,
      embed_sup M.embed_range_iff_scalar_stable, emb g hs, emb g hb, a.sup g _ (closed hs) _ (closed hb)]
  have image (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
      (S : M.T'.Sub ι) (hs : S ∈ M.T'.C ι) : act g (S.map t) = (act g S).map t := by
    apply (M.J κ).injective
    rw [emb g (M.T'.map_mem_closed t _ hs), M.embed_int_matrix_image, M.embed_int_matrix_image, emb g hs]
    exact a.map g _ _ (closed hs)
  refine ⟨{ app := act, mem := mem, one := ?_, mul := ?_, rel := ?_, o := ?_, sup := join, map := image,
            inf_comap_mem_closed := ?_, degree_direct_sum_of_generated := ?_, approx_tensor_pow := ?_ },
          fun g _ _ _ hs => emb g hs⟩
  · intro κ _ S hs
    exact (M.J κ).injective ((emb 1 hs).trans (a.one _ (closed hs)))
  · intro g h κ _ S hs
    apply (M.J κ).injective
    rw [emb _ hs, emb _ (mem h _ hs), emb h hs, a.mul g h _ (closed hs)]
  · intro g κ _ S hs B hb
    apply (ENNReal.mul_right_inj (by exact_mod_cast hf.ne') (ENNReal.natCast_ne_top f)).mp
    rw [← M.embed_rel_eq_scale_mul, ← M.embed_rel_eq_scale_mul, emb g hs, emb g hb]
    exact a.rel g _ (closed hs) _ (closed hb)
  · intro g κ _
    apply (M.J κ).injective
    rw [emb g base_pow_mem_closed, M.embed_base_pow_eq_block]
    exact local_action_fixes_idempotent_image T ω hT hε hu a g
  · intro g ι κ _ _ t S hs B hb
    apply (M.J ι).injective
    rw [emb g (M.T'.inf_comap_mem_closed t _ hs _ hb), embed_inf M.embed_range_iff_scalar_stable,
      embed_inf M.embed_range_iff_scalar_stable, M.embed_int_matrix_comap, M.embed_int_matrix_comap, emb g hs, emb g hb]
    exact a.inf_comap_mem_closed g _ _ (closed hs) _ (closed hb)
  · intro g ι κ _ _ S hs B hb
    rw [direct_sum_eq_sup_row_embeddings, direct_sum_eq_sup_row_embeddings,
      join g _ (M.T'.map_mem_closed _ _ hs) _ (M.T'.map_mem_closed _ _ hb), image g _ _ hs, image g _ _ hb]
  · intro g r κ _ S hs
    apply (M.J κ).injective
    rw [emb g (M.T'.shift_mem_closed r _ hs), M.embed_closed_block_shift r _ hs,
      M.embed_closed_block_shift r _ (mem g _ hs), emb g hs, a.approx_tensor_pow g r _ (closed hs)]

section
variable (T : ClosedSubspaceSystem) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem integral_scalar_image_mono (a : O) {S S' : T.Sub (κ × D)} (h : S ≤ S') : integralScalarImage T ω a S ≤ integralScalarImage T ω a S' :=
  subspace_map_mono _ h

theorem le_sup_scalar_images_of_add_eq_one (a b : O) (hab : a + b = 1) (X : T.Sub (κ × D)) :
    X ≤ integralScalarImage T ω a X ⊔ integralScalarImage T ω b X := by
  simpa only [hab, integral_scalar_image_one] using integral_scalar_add_image_le_sup T ω a b X

theorem scalar_idem_image_le_shift_of_mul_mem {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {η : ℕ → O}
    {v : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (statusFlagWeight : IsIdempotentImageFamily T ω η v) (a : O) (N : ℕ)
    (h : a * η N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    integralScalarImage T ω a (v κ) ≤ T.approx_tensor_pow N (T.o.pow (κ × D)) :=
  ScalarImageDivisibility.scalar_idem_image_le_shift_of_mul_mem T ω hT statusFlagWeight h

theorem stable_subspace_eq_sup_block_infs {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O}
    (hε : IsPadicIdempotentSequence P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u)
    (hu' : IsIdempotentImageFamily T ω (fun N => 1 - ε N) u')
    (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hs : IsIntegralScalarStable T ω S) (hSo : S ≤ T.o.pow (κ × D)) :
    S = (S ⊓ u κ) ⊔ (S ⊓ u' κ) := by
  have hA : (S ⊔ u' κ) ⊓ u κ ≤ S := by
    have hmem := Sublattice.inf_mem (Sublattice.sup_mem hS (hu' κ).1) (hu κ).1
    refine le_of_forall_le_nat_truncate hmem hS fun N => ?_
    have hp : ε N * (1 - ε N) ∈ span {((P : ℕ) : O) ^ N} := by
      convert neg_mem (hε N).1 using 1; ring
    refine (le_sup_scalar_images_of_add_eq_one T ω (ε N) _ (add_sub_cancel _ _) _).trans (sup_le ?_ ?_)
    · refine (integral_scalar_image_mono T ω _ inf_le_left).trans ?_
      rw [ScalarImageDivisibility.integral_scalar_image_sup]
      exact sup_le_sup (hs _) (scalar_idem_image_le_shift_of_mul_mem T ω hT hu' _ N hp)
    · exact ((integral_scalar_image_mono T ω _ inf_le_right).trans
        (scalar_idem_image_le_shift_of_mul_mem T ω hT hu _ N (by rw [mul_comm]; exact hp))).trans le_sup_right
  have hc := (idempotent_image_complementary T ω hT hε hu hu' (κ := κ)).1
  refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  rw [inf_comm S (u' κ), ← sup_inf_eq_of_left_le _ inf_le_left]
  refine le_inf ?_ le_rfl
  have he := sup_inf_eq_of_left_le (u κ) (le_sup_right : u' κ ≤ S ⊔ u' κ)
  rw [sup_comm (u' κ), hc, inf_comm (u κ), sup_comm (u' κ)] at he
  exact (le_inf hSo le_sup_left).trans (he.le.trans (sup_le_sup_right (le_inf hA inf_le_right) _))

theorem inf_block_of_sup {ι : Type} [Fintype ι] {X Y U V : T.Sub ι}
    (hd : U ⊓ V = ⊥) (hx : X ≤ U) (hy : Y ≤ V) : (X ⊔ Y) ⊓ U = X := by
  have e : Y ⊓ U = ⊥ := eq_bot_iff.2 ((le_inf inf_le_right (inf_le_left.trans hy)).trans hd.le)
  rw [sup_inf_eq_of_left_le _ hx, e, sup_bot_eq]

/-- Matrix image of a closed stable subspace below the base commutes with taking its intersection with the
main idempotent block. -/
theorem restricted_matrix_image_inf_block {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u)
    (hu' : IsIdempotentImageFamily T ω (fun N => 1 - ε N) u')
    (t : Matrix κ' κ O) (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hSubspaceIntegralScalarStable : IsIntegralScalarStable T ω S) (hSo : S ≤ T.o.pow (κ × D)) :
    restrictedMatrixImage T ω t S ⊓ u κ' = restrictedMatrixImage T ω t (S ⊓ u κ) := by
  conv_lhs =>
    rw [stable_subspace_eq_sup_block_infs T ω hT hε hu hu' S hS hSubspaceIntegralScalarStable hSo,
      restrictedMatrixImage, subspace_map_sup]
  exact inf_block_of_sup T (idempotent_image_complementary T ω hT hε hu hu').2
    ((subspace_map_mono _ inf_le_right).trans (restricted_matrix_image_le_idem_block T ω hT hε hu t))
    ((subspace_map_mono _ inf_le_right).trans
      (restricted_matrix_image_le_idem_block T ω hT (padic_idempotent_sequence_complement hε) hu' t))

/-- Relative rank between closed stable subspaces below the base is the sum of the relative ranks in the two
complementary blocks. -/
theorem rel_eq_add_of_idempotent_blocks {P : Nat.Primes} (hT : T.IsPadicScalingAt P) {ε : ℕ → O} (hε : IsPadicIdempotentSequence P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentImageFamily T ω ε u)
    (hu' : IsIdempotentImageFamily T ω (fun N => 1 - ε N) u')
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hSubspaceIntegralScalarStable : IsIntegralScalarStable T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (hSecondSubspaceScalarStable : IsIntegralScalarStable T ω S') (hSecondSubspaceLeBase : S' ≤ T.o.pow (κ × D)) :
    T.rel S S' = T.rel (S ⊓ u κ) (S' ⊓ u κ) + T.rel (S ⊓ u' κ) (S' ⊓ u' κ) := by
  have h := (idempotent_image_complementary T ω hT hε hu hu' (κ := κ)).2
  have d : ((S ⊓ u κ) ⊔ (S' ⊓ u κ)) ⊓ ((S ⊓ u' κ) ⊔ (S' ⊓ u' κ)) = ⊥ :=
    eq_bot_iff.2 ((inf_le_inf (sup_le inf_le_right inf_le_right) (sup_le inf_le_right inf_le_right)).trans h.le)
  conv_lhs =>
    rw [stable_subspace_eq_sup_block_infs T ω hT hε hu hu' S hS hSubspaceIntegralScalarStable hSo,
        stable_subspace_eq_sup_block_infs T ω hT hε hu hu' S' hS' hSecondSubspaceScalarStable hSecondSubspaceLeBase]
  rw [← T.rel_sup_right_eq, sup_sup_sup_comm,
      T.rel_add (sup_le_sup_left le_sup_right (S' ⊓ u κ)) (sup_le_sup_right le_sup_right _),
      rel_sup_disjoint (by rw [sup_assoc, sup_idem]; exact d), T.rel_sup_right_eq,
      sup_comm (S' ⊓ u κ), sup_comm (S' ⊓ u κ),
      rel_sup_disjoint (by rw [sup_assoc, sup_idem, inf_comm]; exact eq_bot_iff.2 ((inf_le_inf_right _ le_sup_right).trans d.le)),
      T.rel_sup_right_eq]

end

section Stable
variable {T : ClosedSubspaceSystem}
  {ω : Module.Basis D ℤ O} {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem integral_scalar_stable_matrix_image [DecidableEq D] (t : Matrix κ' κ O) {A : T.Sub (κ × D)} (hA : IsIntegralScalarStable T ω A) :
    IsIntegralScalarStable T ω (restrictedMatrixImage T ω t A) := fun a => by
  have hc : (a • (1 : Matrix κ' κ' O)) * t = t * (a • (1 : Matrix κ κ O)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  unfold integralScalarImage restrictedMatrixImage
  rw [subspace_map_map_eq_mul, ← restrict_scalars_matrix_mul, hc, restrict_scalars_matrix_mul,
    ← subspace_map_map_eq_mul]
  exact subspace_map_mono _ (hA a)

end Stable

theorem int_matrix_map_local_base_le {T : ClosedSubspaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) :
    (T.o.pow ι).map t ≤ T.o.pow κ :=
  matrix_map_pow_le t T.o

/-! ### Prime-block localization of field subspaces -/

open scoped NumberField

variable {L : Type} [Field L] [NumberField L]

namespace Ext
variable [IsGalois ℚ L] (h : Ext L)

theorem rational_place_has_padic_scaling (ℓ : Nat.Primes) : (h.A.pl ℓ).T.IsPadicScalingAt ℓ := fun S hS q hq => h.A.local_scalar_map_eq_valuation_shift ℓ S hS q hq

theorem map_scalar_matrix {R K ι : Type} [CommRing R] [CommRing K] [DecidableEq ι] (f : R →+* K) (a : R) :
    (a • (1 : Matrix ι ι R)).map f = f a • (1 : Matrix ι ι K) := by
  ext i j
  by_cases e : i = j <;> simp [e]

theorem embed_integral_matrix_image {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    h.e κ' (S.map (toF t)) = (h.e κ S).map (castIntMatrix ℚ (restrictScalarsMatrix h.ω t)) := by
  rw [h.e_map, restrict_scalars_matrix_integral_cast h.ω h.b h.b_eq]

theorem restricted_smul_le {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) (a : 𝓞 L) :
    (h.e κ S).map (castIntMatrix ℚ (restrictScalarsMatrix h.ω (a • (1 : Matrix κ κ (𝓞 L))))) ≤ h.e κ S := by
  rw [← h.embed_integral_matrix_image, toF, map_scalar_matrix]
  exact OrderHomClass.mono _ ((matrix_map_smul_le _ _ S).trans_eq (subspace_map_one S))

theorem localized_restriction_is_scalar_stable (ℓ : Nat.Primes) {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    IsIntegralScalarStable (h.A.pl ℓ).T h.ω (h.A.localSubspaceOrderHom ℓ (h.e κ S)) := fun a => by
  exact (h.A.local_matrix_image_le ℓ _ _).trans ((h.A.localSubspaceOrderHom ℓ).monotone (h.restricted_smul_le S a))

end Ext

namespace PrimeBlockRank

variable [IsGalois ℚ L] (h : Ext L)

/-- The defect of a uniformizer on a localization is concentrated in its prime block. -/
theorem rel_localized_block_eq_residue_rank {P : Nat.Primes} (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (val : 𝓞 L → ℕ) (hv : ∀ a : 𝓞 L, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a)
    (hP : val ((P : ℕ) : 𝓞 L) = 1)
    {ε : ℕ → 𝓞 L} (hε : IsPadicIdempotentSequence P ε) (he : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (he0 : ∀ (N : ℕ) (Q : Ideal (𝓞 L)), Q.IsPrime → ((P : ℕ) : 𝓞 L) ∈ Q → Q ≠ 𝔓 → ε N ∈ Q ^ N)
    {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl P).T.Sub (κ × h.D)} {f : ℕ}
    (hu : IsIdempotentImageFamily (h.A.pl P).T h.ω ε u)
    (hu' : IsIdempotentImageFamily (h.A.pl P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ 𝔓) = (P : ℕ) ^ f) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    (h.A.pl P).T.rel (h.A.localSubspaceOrderHom P (h.e κ S) ⊓ u κ) ((h.A.pl P).T.approx_tensor_pow 1 (u κ)) =
      (f : ℝ≥0∞) * ENNReal.ofReal (subspaceRank S) := by
  classical
  let T := (h.A.pl P).T
  have hT : (h.A.pl P).T.IsPadicScalingAt P := h.rational_place_has_padic_scaling P
  have hε' := padic_idempotent_sequence_complement hε
  -- This element agrees with p modulo the square of the selected prime and is a unit at the others.
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  let p : 𝓞 L := (P : ℕ)
  let a := 1 + (p - 1) * ε 2
  have hpval := hv p (Nat.cast_ne_zero.2 P.2.ne_zero)
  rw [hP] at hpval
  have hd : a - p ∈ 𝔓 ^ 2 := by
    rw [show a - p = (p - 1) * (ε 2 - 1) by unfold a; ring]
    exact Ideal.mul_mem_left _ _ (he 2)
  have h2 : a ∉ 𝔓 ^ 2 := fun ha =>
    absurd ((hpval 2).1 (by simpa using (𝔓 ^ 2).sub_mem ha hd)) (by decide)
  have h1 : a ∈ 𝔓 := by
    have hp : p ∈ 𝔓 := by simpa using (hpval 1).2 le_rfl
    simpa using 𝔓.add_mem (pow_le_self two_ne_zero hd) hp
  have ha : a ≠ 0 := fun e => h2 (e ▸ (𝔓 ^ 2).zero_mem)
  have hother : ∀ Q : Ideal (𝓞 L), Q.IsPrime → p ∈ Q → Q ≠ 𝔓 → a ∉ Q := by
    intro Q hq hp hn ha
    have hε := pow_le_self two_ne_zero (he0 2 Q hq hp hn)
    exact hq.ne_top ((eq_top_iff_one _).2 (by simpa [a] using Q.sub_mem ha (Q.mul_mem_left (p - 1) hε)))
  have hva : val a = 1 := by
    have hlo := (hv a ha 1).1 (by rwa [pow_one])
    have hhi := mt (hv a ha 2).2 h2
    omega
  have hnorm : padicValInt P (Algebra.norm ℤ a) = f := by
    obtain ⟨I, hi⟩ := Ideal.dvd_iff_le.2 ((span_singleton_le_iff_mem _).2 h1)
    have hai : a ∈ 𝔓 * I := hi ▸ mem_span_singleton_self a
    have hn : ¬ (P : ℕ) ∣ absNorm I := by
      intro hdvd
      obtain ⟨Q, hq, heq, hqi⟩ := exists_isMaximal_dvd_of_dvd_absNorm' P.2 I hdvd
      have hle := Ideal.dvd_iff_le.1 hqi
      by_cases e : Q = 𝔓
      · subst Q
        exact h2 (by rw [pow_two]; exact Ideal.mul_mono_right hle hai)
      have hp : (P : ℤ) ∈ Q.under ℤ := heq.symm ▸ mem_span_singleton_self _
      exact hother Q hq.isPrime (by simpa [p, Ideal.under, Ideal.mem_comap] using hp) e (hle (Ideal.mul_le_right hai))
    rw [padicValInt, ← absNorm_span_singleton, hi, map_mul, absNorm_apply 𝔓, Submodule.cardQuot_apply, hcard,
      padicValNat.mul (pow_ne_zero _ P.2.ne_zero) (fun e => hn (by rw [e]; exact dvd_zero _)), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hn, add_zero]
  -- Only the selected component contributes to the scalar defect.
  have hdef := h.scalar P S a ha
  unfold ArithmeticShukta.localMatrixDefectENNReal at hdef
  rw [hnorm, ← h.embed_integral_matrix_image, toF, Ext.map_scalar_matrix,
    matrix_map_unit_smul (isUnit_iff_ne_zero.2 (show (a : L) ≠ 0 by exact_mod_cast ha)), subspace_map_one] at hdef
  have hb := (h.A.local_image_pure_and_rank_eq P (h.e κ S)).1
  have hs := h.localized_restriction_is_scalar_stable P S
  generalize h.A.localSubspaceOrderHom P (h.e κ S) = B at hb hs hdef ⊢
  have hr : T.rel B (integralScalarImage T h.ω a B) = _ := hdef
  obtain ⟨hp, hps⟩ := local_idem_image_saturated_stable T h.ω hT hε hu (κ := κ)
  have hx := hb.meet_closed hp
  have hX := scalar_image_eq_shift_on_prime_block T h.ω hT hε 𝔓 val hv hP he he0 hu
    (B ⊓ u κ) hx.1 (scalar_stable_meet hs hps) 0
    (by rw [neg_zero, shift_zero_closed hp.1]; exact inf_le_right) a ha
  rw [hva, Nat.cast_one] at hX
  have hY := scalar_image_eq_self_on_other_block T h.ω hT hε 𝔓 he he0 hu' (B ⊓ u' κ)
    (Sublattice.inf_mem hb.1 (hu' κ).1)
    (scalar_stable_meet hs (local_idem_image_saturated_stable T h.ω hT hε' hu').2) 0
    (by rw [neg_zero, shift_zero_closed (hu' κ).1]; exact inf_le_right) a hother
  have e := stable_subspace_eq_sup_block_infs T h.ω hT hε hu hu' B hb.1 hs hb.2.1
  have heq := ScalarImageDivisibility.integral_scalar_image_sup T h.ω a (B ⊓ u κ) (B ⊓ u' κ)
  rw [← e, hX, hY] at heq
  have le := T.shift_le_self_of_nonneg 1 zero_le_one _ hx.1
  rw [heq] at hr
  nth_rw 1 [e] at hr
  rw [rel_sup_disjoint] at hr
  · rw [← hr]
    apply T.rel_eq_of_inf_eq
    rw [inf_eq_right.2 le, ← hp.2.2 1 zero_le_one, ← inf_assoc, inf_right_idem, hx.2.2 1 zero_le_one]
  · rw [sup_eq_left.2 le]
    exact eq_bot_iff.2 ((inf_le_inf inf_le_right inf_le_right).trans
      (idempotent_image_complementary T h.ω hT hε hu hu').2.le)

end PrimeBlockRank

namespace Ext
variable [IsGalois ℚ L] (h : Ext L)

variable (p : LiftedFiltration L) {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (primeBlockModel : PrimeBlockValuationModel (h.A.pl p.1.P).T h.ω p.1.P p.1.residueKernelIdeal u f)

/-- Intersects the rational localization of a field subspace with the selected prime block and transports it
into the block model. -/
def localizeFieldSubspaceInBlock {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) : primeBlockModel.T'.Sub κ :=
  stablePreimage primeBlockModel.embed_range_iff_scalar_stable ((h.A.localSubspaceOrderHom p.1.P (h.e κ S)) ⊓ u κ)

theorem embed_localized_subspace_eq_block_inf {ε : ℕ → 𝓞 L} (hε : IsPadicIdempotentSequence p.1.P ε)
    (hu : IsIdempotentImageFamily (h.A.pl p.1.P).T h.ω ε u)
    {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    primeBlockModel.J κ (h.localizeFieldSubspaceInBlock p primeBlockModel S) =
      h.A.localSubspaceOrderHom p.1.P (h.e κ S) ⊓ u κ :=
  embed_preimage primeBlockModel.embed_range_iff_scalar_stable
    (scalar_stable_meet (h.localized_restriction_is_scalar_stable _ S)
    (local_idem_image_saturated_stable _ _ (h.rational_place_has_padic_scaling _) hε hu).2)

theorem block_localization_mem_closed {ε : ℕ → 𝓞 L} (hε : IsPadicIdempotentSequence p.1.P ε)
    (hu : IsIdempotentImageFamily (h.A.pl p.1.P).T h.ω ε u)
    {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) : h.localizeFieldSubspaceInBlock p primeBlockModel S ∈ primeBlockModel.T'.C κ := by
  rw [primeBlockModel.mem_closed_iff_embed_closed_inside,
    h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu S]
  exact ⟨Sublattice.inf_mem (h.A.local_image_pure_and_rank_eq _ _).1.1 (hu κ).1,
    tendsto_shift_of_le inf_le_right (hu κ).1⟩

theorem prime_block_localization_embed_eq (ε : ℕ → 𝓞 L) (hε : IsPadicIdempotentSequence p.1.P ε) (idempotent_sub_one_mem_prime_pow : ∀ N : ℕ, ε N - 1 ∈ p.1.residueKernelIdeal ^ N)
    (hε0 : ∀ (N : ℕ) (otherPrimeIdeal : Ideal (𝓞 L)), otherPrimeIdeal.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ p.1.residueKernelIdeal →
      ε N ∈ otherPrimeIdeal ^ N)
    (hu : IsIdempotentImageFamily (h.A.pl p.1.P).T h.ω ε u) (hu' : IsIdempotentImageFamily (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.residueKernelIdeal) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    primeBlockModel.J κ (h.localizeFieldSubspaceInBlock p primeBlockModel S) = h.A.localSubspaceOrderHom p.1.P (h.e κ S) ⊓ u κ := by
  classical
  exact h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu S

section
variable (ε : ℕ → 𝓞 L) (hε : IsPadicIdempotentSequence p.1.P ε)
    (idempotent_sub_one_mem_prime_pow : ∀ N : ℕ, ε N - 1 ∈ p.1.residueKernelIdeal ^ N)
    (hε0 : ∀ (N : ℕ) (otherPrimeIdeal : Ideal (𝓞 L)), otherPrimeIdeal.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ p.1.residueKernelIdeal →
      ε N ∈ otherPrimeIdeal ^ N)
    (hu : IsIdempotentImageFamily (h.A.pl p.1.P).T h.ω ε u)
    (hu' : IsIdempotentImageFamily (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.residueKernelIdeal) = (p.1.P : ℕ) ^ f)
include hε idempotent_sub_one_mem_prime_pow hε0 hu hu' hcard
local notation "loc" => localizeFieldSubspaceInBlock h p primeBlockModel

theorem prime_block_localization_monotone {κ : Type} [Fintype κ] :
    Monotone (h.localizeFieldSubspaceInBlock p primeBlockModel (κ := κ)) := by
  classical
  intro S S' hSS
  apply (primeBlockModel.J κ).le_iff_le.1
  simp only [h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu]
  exact inf_le_inf_right _ ((h.A.localSubspaceOrderHom _).monotone (OrderHomClass.mono _ hSS))

/-- The localization of a field subspace in the prime block is saturated and has endomorphism rank equal to
the original field rank. -/
theorem prime_block_localization_pure_and_rank {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    primeBlockModel.T'.IsSaturatedSubspace (loc S) ∧ primeBlockModel.T'.endomorphismRank (loc S) =
      subspaceRank S := by
  classical
  have : p.1.residueKernelIdeal.IsPrime := RingHom.ker_isPrime p.1.ι
  have hT : (h.A.pl p.1.P).T.IsPadicScalingAt p.1.P := h.rational_place_has_padic_scaling p.1.P
  have hm := h.block_localization_mem_closed p primeBlockModel hε hu S
  have hp := (local_idem_image_saturated_stable _ _ hT hε hu (κ := κ)).1
  have hx := (h.A.local_image_pure_and_rank_eq p.1.P (h.e κ S)).1.meet_closed hp
  have hY : primeBlockModel.T'.IsSaturatedSubspace (loc S) := by
    refine ⟨hm, ?_, fun r hr => ?_⟩
    · apply (primeBlockModel.J κ).le_iff_le.1
      rw [h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu, primeBlockModel.embed_base_pow_eq_block]
      exact inf_le_right
    · apply (primeBlockModel.J κ).injective
      rw [embed_inf primeBlockModel.embed_range_iff_scalar_stable, primeBlockModel.embed_closed_block_shift r _ hm,
        primeBlockModel.embed_closed_block_shift r _ (base_pow_mem_closed (T := primeBlockModel.T') (ι := κ)),
        primeBlockModel.embed_base_pow_eq_block,
        h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu, ← hp.2.2 r hr, ← inf_assoc, inf_right_idem, hx.2.2 r hr]
  refine ⟨hY, ?_⟩
  have hf : f ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hcard
    exact not_subsingleton _ (Nat.card_eq_one_iff_unique.1 hcard).1
  have hlg := subspace_rank_nonneg S
  have hrel := primeBlockModel.embed_rel_eq_scale_mul (loc S) (primeBlockModel.T'.approx_tensor_pow 1 (primeBlockModel.T'.o.pow κ))
  rw [h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu,
    primeBlockModel.embed_closed_block_shift 1 _ (base_pow_mem_closed (T := primeBlockModel.T') (ι := κ)),
    primeBlockModel.embed_base_pow_eq_block,
    PrimeBlockRank.rel_localized_block_eq_residue_rank h p.1.residueKernelIdeal primeBlockModel.val
      primeBlockModel.mem_prime_pow_iff_le_valuation primeBlockModel.valuation_rational_prime_eq_one hε idempotent_sub_one_mem_prime_pow hε0 hu hu' hcard S] at hrel
  have he := (ENNReal.mul_right_inj (by exact_mod_cast hf) (ENNReal.natCast_ne_top f)).1 hrel
  rw [endomorphismRank, ← he, ENNReal.toReal_ofReal hlg]

/-- Prime-block localization commutes with intersecting a field subspace with the pullback of another along an
integral matrix. -/
theorem prime_block_localization_inf_comap {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L))
    (S : h.W.M.Sub κ)
    (S' : h.W.M.Sub κ') :
    loc (S ⊓ S'.pullbackTensorValuation (toF t)) =
      loc S ⊓ primeBlockModel.iso κ (((primeBlockModel.iso κ').symm (loc S')).pullbackTensorValuation t) := by
  classical
  apply (primeBlockModel.J κ).injective
  simp only [embed_inf primeBlockModel.embed_range_iff_scalar_stable, primeBlockModel.embed_coefficient_comap,
    h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu,
    map_inf, h.restriction_embedding_comap, restrict_scalars_matrix_integral_cast h.ω h.b h.b_eq, h.A.localization_inf_comap]
  unfold restrictedMatrixComap
  rw [subspace_pullback_inf]
  have huc : u κ ≤ (u κ').pullbackTensorValuation (restrictScalarsMatrix h.ω t) :=
    subspace_map_le_iff_le_pullback.1 (restricted_matrix_image_le_idem_block _ _ (h.rational_place_has_padic_scaling _) hε hu t)
  rw [inf_inf_inf_comm, inf_eq_left.2 huc]

theorem prime_block_localization_direct_sum {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : h.W.M.Sub κ)
    (S' : h.W.M.Sub κ') :
    loc (S.degree_direct_sum_of_generated S' : h.W.M.Sub (κ ⊕ κ')) =
      (loc S).degree_direct_sum_of_generated (loc S') := by
  classical
  have htop : loc (⊤ : h.W.M.Sub (κ ⊕ κ')) = primeBlockModel.T'.o.pow (κ ⊕ κ') := by
    apply (primeBlockModel.J _).injective
    rw [h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu, primeBlockModel.embed_base_pow_eq_block,
      map_top, h.A.local_subspace_map_top]
    exact inf_eq_right.2 (local_idem_image_saturated_stable (h.A.pl p.1.P).T h.ω (h.rational_place_has_padic_scaling p.1.P) hε hu).1.2.1
  have hsplit : (S.degree_direct_sum_of_generated S' : h.W.M.Sub (κ ⊕ κ')) =
      ⊤ ⊓ S.pullbackTensorValuation (toF (reindexMatrix (𝓞 L) (Sum.inl : κ → κ ⊕ κ'))) ⊓
        S'.pullbackTensorValuation (toF (reindexMatrix (𝓞 L) (Sum.inr : κ' → κ ⊕ κ'))) := by
    rw [top_inf_eq, subspace_direct_sum_eq_inf_pullbacks, toF, toF, reindex_matrix_map, reindex_matrix_map]
  have reindex {ι : Type} [Fintype ι] (i : ι → κ ⊕ κ') (X : primeBlockModel.T'.Sub ι) :
      primeBlockModel.iso (κ ⊕ κ') (((primeBlockModel.iso ι).symm X).pullbackTensorValuation (reindexMatrix (𝓞 L) i)) =
        X.pullbackTensorValuation (reindexMatrix ℤ i) := by
    rw [← reindex_matrix_map (Int.castRingHom (𝓞 L)), ← toshiftedReference,
      primeBlockModel.iso_preserves_int_comap, OrderIso.apply_symm_apply]
  have hpo := ((h.prime_block_localization_pure_and_rank p primeBlockModel ε hε idempotent_sub_one_mem_prime_pow hε0 hu hu' hcard S).1.degree_direct_sum_of_generated
    (h.prime_block_localization_pure_and_rank p primeBlockModel ε hε idempotent_sub_one_mem_prime_pow hε0 hu hu' hcard S').1).1
  rw [hsplit, h.prime_block_localization_inf_comap p primeBlockModel ε hε idempotent_sub_one_mem_prime_pow hε0 hu hu' hcard, h.prime_block_localization_inf_comap p primeBlockModel ε hε idempotent_sub_one_mem_prime_pow hε0 hu hu' hcard,
    htop, reindex, reindex, inf_assoc, ← subspace_direct_sum_eq_inf_pullbacks]
  exact inf_eq_right.2 hpo.2.1

/-- The integral matrix image of a prime-block localization lies below the localization of the corresponding
field matrix image. -/
theorem prime_block_matrix_image_le_local {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L))
    (S : h.W.M.Sub κ) :
    primeBlockModel.iso κ' (((primeBlockModel.iso κ).symm (loc S)).map t) ≤ loc (S.map (toF t)) := by
  rw [← OrderIso.le_symm_apply, subspace_map_le_iff_le_pullback,
    ← (primeBlockModel.iso κ).le_iff_le, OrderIso.apply_symm_apply, ← inf_eq_left,
    ← h.prime_block_localization_inf_comap p primeBlockModel ε hε idempotent_sub_one_mem_prime_pow hε0 hu hu' hcard,
    inf_eq_left.2 (le_matrix_comap_map _ _)]

end

theorem prime_block_localization_equivariant (ε : ℕ → 𝓞 L) (hε : IsPadicIdempotentSequence p.1.P ε) (idempotent_sub_one_mem_prime_pow : ∀ N : ℕ, ε N - 1 ∈ p.1.residueKernelIdeal ^ N)
    (hε0 : ∀ (N : ℕ) (otherPrimeIdeal : Ideal (𝓞 L)), otherPrimeIdeal.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ p.1.residueKernelIdeal →
      ε N ∈ otherPrimeIdeal ^ N)
    (hu : IsIdempotentImageFamily (h.A.pl p.1.P).T h.ω ε u) (hu' : IsIdempotentImageFamily (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.residueKernelIdeal) = (p.1.P : ℕ) ^ f) (a : primeBlockModel.T'.SubspaceSystemAction (finiteRenamingGroup RichIndex))
    (ha : ∀ (g : finiteRenamingGroup RichIndex) {κ : Type} [Fintype κ], ∀ S ∈ primeBlockModel.T'.C κ, primeBlockModel.J κ (a.app g S) = (h.A.localSubspaceAction p.1.P).app g (primeBlockModel.J κ S))
    (g : finiteRenamingGroup RichIndex) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    a.app g (h.localizeFieldSubspaceInBlock p primeBlockModel S) = h.localizeFieldSubspaceInBlock p primeBlockModel ((h.W.act.hom g).app κ S) := by
  classical
  have hm := h.block_localization_mem_closed p primeBlockModel hε hu S
  apply (primeBlockModel.J κ).injective
  simp only [ha g _ hm, h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu,
    (h.A.localSubspaceAction p.1.P).meet_closed g (h.A.local_image_pure_and_rank_eq _ _).1.1 (hu κ).1, h.A.localization_equivariant, ← h.restriction_embedding_equivariant,
    local_action_fixes_idempotent_image _ _ (h.rational_place_has_padic_scaling _) hε hu]

theorem prime_block_localization_step_sup (ε : ℕ → 𝓞 L) (hε : IsPadicIdempotentSequence p.1.P ε) (idempotent_sub_one_mem_prime_pow : ∀ N : ℕ, ε N - 1 ∈ p.1.residueKernelIdeal ^ N)
    (hε0 : ∀ (N : ℕ) (otherPrimeIdeal : Ideal (𝓞 L)), otherPrimeIdeal.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ p.1.residueKernelIdeal →
      ε N ∈ otherPrimeIdeal ^ N)
    (hu : IsIdempotentImageFamily (h.A.pl p.1.P).T h.ω ε u) (hu' : IsIdempotentImageFamily (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.residueKernelIdeal) = (p.1.P : ℕ) ^ f) (U U' : h.W.M.Sub Unit) (hU : U ∈ h.W.generatingFiltrationSteps) (hU' : U' ∈ h.W.generatingFiltrationSteps) :
    h.localizeFieldSubspaceInBlock p primeBlockModel (U ⊔ U') = h.localizeFieldSubspaceInBlock p primeBlockModel U ⊔ h.localizeFieldSubspaceInBlock p primeBlockModel U' := by
  classical
  apply (primeBlockModel.J Unit).injective
  simp only [embed_sup primeBlockModel.embed_range_iff_scalar_stable,
    h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu, map_sup]
  have ht : (h.A.pl p.1.P).T.IsPadicScalingAt p.1.P := h.rational_place_has_padic_scaling _
  have split (S : h.W.M.Sub Unit) := stable_subspace_eq_sup_block_infs _ _ ht hε hu hu' _
    (h.A.local_image_pure_and_rank_eq _ _).1.1 (h.localized_restriction_is_scalar_stable _ S)
    (h.A.local_image_pure_and_rank_eq _ _).1.2.1
  have join : h.A.localSubspaceOrderHom p.1.P (h.e Unit U ⊔ h.e Unit U') =
      h.A.localSubspaceOrderHom p.1.P (h.e Unit U) ⊔ h.A.localSubspaceOrderHom p.1.P (h.e Unit U') := by
    obtain ⟨x, a, hx, rfl⟩ := hU
    obtain ⟨x', a', hx', rfl⟩ := hU'
    rw [h.extended_realization_step x a hx, h.extended_realization_step x' a' hx',
      h.embed_scalar_extension_eq_copies, h.embed_scalar_extension_eq_copies, ← indexed_subspace_product_sup,
      h.A.loc_pi_subspace_eq, h.A.loc_pi_subspace_eq, h.A.loc_pi_subspace_eq, h.exact p.1.P _ ⟨x, a, hx, rfl⟩ _ ⟨x', a', hx', rfl⟩,
      indexed_subspace_product_sup]
  rw [join]
  conv_lhs => rw [split U, split U', sup_sup_sup_comm]
  exact inf_block_of_sup _ (idempotent_image_complementary _ _ ht hε hu hu').2
    (sup_le inf_le_right inf_le_right) (sup_le inf_le_right inf_le_right)

/-- Builds the number field prime-local model using the closed prime block, its integral coordinate structure,
and the localization map. -/
def buildLocalModel (ε : ℕ → 𝓞 L) (hε : IsPadicIdempotentSequence p.1.P ε) (idempotent_sub_one_mem_prime_pow : ∀ N : ℕ, ε N - 1 ∈ p.1.residueKernelIdeal ^ N)
    (hε0 : ∀ (N : ℕ) (otherPrimeIdeal : Ideal (𝓞 L)), otherPrimeIdeal.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ p.1.residueKernelIdeal →
      ε N ∈ otherPrimeIdeal ^ N)
    (hu : IsIdempotentImageFamily (h.A.pl p.1.P).T h.ω ε u) (hu' : IsIdempotentImageFamily (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.residueKernelIdeal) = (p.1.P : ℕ) ^ f) : PrimeLocalScalarExtension L (𝓞 L) h.W.M p.1.P p.1.residueKernelIdeal where
  inj := IsFractionRing.injective (𝓞 L) L
  total_valuation_eq_one := h.W.mass
  T := primeBlockModel.T'
  coefficientRankSystem := primeBlockModel.coefficientRankSystem
  iso := primeBlockModel.iso
  iso_preserves_relative_rank := primeBlockModel.iso_preserves_relative_rank
  iso_map := primeBlockModel.iso_map
  iso_preserves_int_comap := primeBlockModel.iso_preserves_int_comap
  iso_preserves_direct_sum := primeBlockModel.iso_preserves_direct_sum
  iso_matrix_image_mem_closed := primeBlockModel.iso_matrix_image_mem_closed
  iso_inf_comap_mem_closed := primeBlockModel.iso_inf_comap_mem_closed
  shift_iso_matrix_image := primeBlockModel.shift_iso_matrix_image
  shift_iso_inf_comap := primeBlockModel.shift_iso_inf_comap
  iso_matrix_image_base_pow_le := primeBlockModel.iso_matrix_image_base_pow_le
  val := primeBlockModel.val
  mem_prime_pow_iff_le_valuation := primeBlockModel.mem_prime_pow_iff_le_valuation
  valuation_rational_prime_eq_one := primeBlockModel.valuation_rational_prime_eq_one
  scalar := primeBlockModel.scalar
  localSubspaceOrderHom {κ} _ := ⟨h.localizeFieldSubspaceInBlock p primeBlockModel, h.prime_block_localization_monotone p primeBlockModel ε hε idempotent_sub_one_mem_prime_pow hε0 hu hu' hcard⟩
  local_image_pure_and_rank_eq S := h.prime_block_localization_pure_and_rank p primeBlockModel ε hε idempotent_sub_one_mem_prime_pow hε0 hu hu' hcard S
  localization_preserves_direct_sum S S' := h.prime_block_localization_direct_sum p primeBlockModel ε hε idempotent_sub_one_mem_prime_pow hε0 hu hu' hcard S S'
  localization_inf_comap t S S' := h.prime_block_localization_inf_comap p primeBlockModel ε hε idempotent_sub_one_mem_prime_pow hε0 hu hu' hcard t S S'
  local_matrix_image_le t S := h.prime_block_matrix_image_le_local p primeBlockModel ε hε idempotent_sub_one_mem_prime_pow hε0 hu hu' hcard t S

end Ext

/-! ### Unramified primes and complementary idempotents -/

section
open NumberField
variable {L : Type*} [Field L] [NumberField L] (P : ℕ) [hP : Fact P.Prime]

omit hP in
private theorem prime_mem_of_over (Q : Ideal (𝓞 L)) [Q.LiesOver (span {(P : ℤ)})] :
    ((P : ℤ) : 𝓞 L) ∈ Q := by
  simpa using (mem_of_liesOver Q (span {(P : ℤ)}) P).1 (mem_span_singleton_self _)

private theorem unramified_of_over (hd : ¬ (P : ℤ) ∣ discr L) (Q : Ideal (𝓞 L))
    [Q.IsPrime] [Q.LiesOver (span {(P : ℤ)})] : Algebra.IsUnramifiedAt ℤ Q :=
  (NumberField.not_dvd_discr_iff_forall_mem L (𝓞 L) (Nat.prime_iff_prime_int.mp hP.out)).1 hd Q
    inferInstance (prime_mem_of_over P Q)

private theorem span_prime_ne_bot : span {(P : ℤ)} ≠ ⊥ := by
  simpa using (Nat.prime_iff_prime_int.mp hP.out).ne_zero

end

section
variable {P : Nat.Primes}

/-- The integer ideal generated by a bundled rational prime is maximal. -/
instance instIsMaximalIntPrimeSpan (P : Nat.Primes) : (span {((P : ℕ) : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp P.2).irreducible

omit [NumberField L] in
theorem lies_over_int_prime_iff_mem (𝔔 : Ideal (𝓞 L)) [𝔔.IsPrime] :
    𝔔.LiesOver (span {((P : ℕ) : ℤ)}) ↔ ((P : ℕ) : 𝓞 L) ∈ 𝔔 := by
  rw [liesOver_span_iff ‹𝔔.IsPrime›.ne_top (Nat.prime_iff_prime_int.mp P.2)]
  simp

/-- The ideal generated by an unramified rational prime is the product of the distinct prime ideals above it. -/
theorem span_unramified_prime_eq_prod (hP : IsDiscriminantCoprimePrime L P) :
    span {((P : ℕ) : 𝓞 L)} = ∏ 𝔔 ∈ (span {((P : ℕ) : ℤ)}).primesOver (𝓞 L), 𝔔 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have e := map_algebraMap_eq_finsetProd_pow (R := 𝓞 L)
    (p := span {((P : ℕ) : ℤ)}) (span_prime_ne_bot P)
  rw [map_span, Set.image_singleton, map_natCast] at e
  refine e.trans (Finset.prod_congr rfl fun Q hQ => ?_)
  rw [Set.mem_toFinset] at hQ
  have := hQ.1
  have := hQ.2
  have := unramified_of_over P hP Q
  rw [ramificationIdx_eq_one Q ℤ, pow_one]

/-- For an unramified prime, membership in the same power of every prime above it gives membership in the
rational prime power ideal. -/
theorem mem_rational_prime_pow_of_mem_all (hP : IsDiscriminantCoprimePrime L P) (N : ℕ) (a : 𝓞 L)
    (ha : ∀ 𝔔 : Ideal (𝓞 L), 𝔔.IsPrime → ((P : ℕ) : 𝓞 L) ∈ 𝔔 → a ∈ 𝔔 ^ N) :
    a ∈ Ideal.span {((P : ℕ) : 𝓞 L) ^ N} := by
  classical
  rw [← span_singleton_pow, span_unramified_prime_eq_prod hP, ← Finset.prod_pow,
    prod_eq_iInf_of_pairwise_isCoprime]
  · simp only [Submodule.mem_iInf, Set.mem_toFinset]
    intro Q hQ
    have := hQ.1
    exact ha Q hQ.1 ((lies_over_int_prime_iff_mem Q).1 hQ.2)
  · have hm (Q) (hQ : Q ∈ (span {((P : ℕ) : ℤ)}).primesOver (𝓞 L)) : Q.IsMaximal := by
      have := hQ.1
      have := hQ.2
      exact Ideal.IsMaximal.of_liesOver_isMaximal Q (span {((P : ℕ) : ℤ)})
    intro Q hQ R hR h
    have := hm Q (Set.mem_toFinset.1 hQ)
    have := hm R (Set.mem_toFinset.1 hR)
    exact (isCoprime_of_isMaximal h).pow

/-- An unramified prime has a compatible sequence of idempotent selectors isolating any chosen prime above it. -/
theorem exists_unramified_idempotent_sequence (hP : IsDiscriminantCoprimePrime L P)
    (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (hp : ((P : ℕ) :
    𝓞 L) ∈ 𝔓) :
    ∃ ε : ℕ → 𝓞 L, IsPadicIdempotentSequence P ε ∧ (∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N) ∧
      ∀ (N : ℕ) (𝔔 : Ideal (𝓞 L)), 𝔔.IsPrime → ((P : ℕ) : 𝓞 L) ∈ 𝔔 → 𝔔 ≠ 𝔓 → ε N ∈ 𝔔 ^ N := by
  classical
  let I := span {((P : ℕ) : ℤ)}
  have hi : I ≠ ⊥ := by simpa [I] using (Nat.prime_iff_prime_int.mp P.2).ne_zero
  let s := (I.primesOver (𝓞 L)).toFinset
  have mem (Q : Ideal (𝓞 L)) [Q.IsPrime] (h : ((P : ℕ) : 𝓞 L) ∈ Q) : Q ∈ s :=
    Set.mem_toFinset.2 ⟨inferInstance, (lies_over_int_prime_iff_mem Q).2 h⟩
  choose ε he using fun n : ℕ => IsDedekindDomain.exists_forall_sub_mem_ideal (s := s) id (fun _ => n)
    (fun _ h => prime_of_mem_primesOver hi (Set.mem_toFinset.1 h))
    (fun _ _ _ _ h => h) (fun Q => if Q = 𝔓 then 1 else 0)
  refine ⟨ε, fun n => ⟨?_, ?_⟩, fun n => by simpa using he n 𝔓 (mem 𝔓 hp),
    fun n Q hq h hn => by simpa [hn] using he n Q (mem Q h)⟩ <;>
    refine mem_rational_prime_pow_of_mem_all hP n _ fun Q hq h => ?_
  · have hx := he n Q (mem Q h)
    rw [← mul_sub_one]
    split at hx
    · exact Ideal.mul_mem_left _ _ hx
    · exact Ideal.mul_mem_right _ _ (by simpa using hx)
  · simpa using (Q ^ n).sub_mem (pow_le_pow_right (Nat.le_succ n) (he (n + 1) Q (mem Q h))) (he n Q (mem Q h))

/-- The residue degree defined from the ideal norm is positive, and the residue field cardinality is the
rational prime to that degree. -/
theorem residue_degree_pos_and_card_eq (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (hPrimeSupportCondition : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    0 < idealNormPrimeLog L P 𝔓 ∧ Nat.card (𝓞 L ⧸ 𝔓) = (P : ℕ) ^ idealNormPrimeLog L P 𝔓 := by
  have : 𝔓.LiesOver (span {((P : ℕ) : ℤ)}) := (lies_over_int_prime_iff_mem 𝔓).mpr hPrimeSupportCondition
  have e := natAbs_pow_inertiaDeg ((P : ℕ) : ℤ) 𝔓
  rw [Int.natAbs_natCast] at e
  rw [idealNormPrimeLog, ← e, Nat.log_pow P.2.one_lt, ← Submodule.cardQuot_apply, ← absNorm_apply, e]
  exact ⟨inertiaDeg_pos 𝔓 ℤ, rfl⟩

end

namespace Ext
variable [IsGalois ℚ L] (h : Ext L)

/-- Bundles compatible prime selectors, complementary blocks, residue cardinality, the prime-local model, and
an equivariant action. -/
structure UnramifiedPrimeBlockData (P : Nat.Primes) (𝔓 : Ideal (𝓞 L)) where
  ε : ℕ → 𝓞 L
  hε : IsPadicIdempotentSequence P ε
  idempotent_sub_one_mem_prime_pow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N
  hε0 : ∀ (N : ℕ) (otherPrimeIdeal : Ideal (𝓞 L)), otherPrimeIdeal.IsPrime → ((P : ℕ) : 𝓞 L) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ 𝔓 → ε N ∈ otherPrimeIdeal ^ N
  u : ∀ (κ : Type) [Fintype κ], (h.A.pl P).T.Sub (κ × h.D)
  u' : ∀ (κ : Type) [Fintype κ], (h.A.pl P).T.Sub (κ × h.D)
  hu : IsIdempotentImageFamily (h.A.pl P).T h.ω ε u
  hu' : IsIdempotentImageFamily (h.A.pl P).T h.ω (fun N => 1 - ε N) u'
  hcard : Nat.card (𝓞 L ⧸ 𝔓) = (P : ℕ) ^ idealNormPrimeLog L P 𝔓
  primeBlockModel : PrimeBlockValuationModel (h.A.pl P).T h.ω P 𝔓 u (idealNormPrimeLog L P 𝔓)
  a : primeBlockModel.T'.SubspaceSystemAction (finiteRenamingGroup RichIndex)
  ha : ∀ (g : finiteRenamingGroup RichIndex) {κ : Type} [Fintype κ], ∀ S ∈ primeBlockModel.T'.C κ,
    primeBlockModel.J κ (a.app g S) = (h.A.localSubspaceAction P).app g (primeBlockModel.J κ S)

theorem UnramifiedPrimeBlockData.nonempty_of_construction {P : Nat.Primes} (hP : IsDiscriminantCoprimePrime L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (hPrimeSupportCondition : ((P : ℕ) : 𝓞 L) ∈ 𝔓) : Nonempty (h.UnramifiedPrimeBlockData P 𝔓) := by
  have hp := hPrimeSupportCondition
  obtain ⟨ε, hε, he, hε0⟩ := exists_unramified_idempotent_sequence hP 𝔓 hp
  have : 𝔓.LiesOver (span {((P : ℕ) : ℤ)}) := (lies_over_int_prime_iff_mem 𝔓).2 hp
  let val (a : 𝓞 L) := multiplicity 𝔓 (span {a})
  have hv (a : 𝓞 L) (ha : a ≠ 0) (n : ℕ) : a ∈ 𝔓 ^ n ↔ n ≤ val a := by
    rw [← dvd_span_singleton]
    exact (FiniteMultiplicity.of_not_isUnit (mt isUnit_iff.1 ‹𝔓.IsPrime›.ne_top)
      (by simpa [Ideal.zero_eq_bot] using ha)).pow_dvd_iff_le_multiplicity
  have hval : val ((P : ℕ) : 𝓞 L) = 1 := by
    have : Fact (P : ℕ).Prime := ⟨P.2⟩
    have := unramified_of_over P hP 𝔓
    have e := ramificationIdx_eq_one 𝔓 ℤ
    rwa [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (span {((P : ℕ) : ℤ)}) _
      (map_ne_bot_of_ne_bot (span_prime_ne_bot P)),
      map_span, Set.image_singleton, map_natCast] at e
  obtain ⟨hf, hcard⟩ := residue_degree_pos_and_card_eq (L := L) 𝔓 hp
  obtain ⟨u, hu⟩ := exists_local_idempotent_images (h.A.pl P).T h.ω (h.A.has_prime_shift_action P) hε
  obtain ⟨u', hu'⟩ := exists_local_idempotent_images (h.A.pl P).T h.ω (h.A.has_prime_shift_action P) (padic_idempotent_sequence_complement hε)
  have hT : (h.A.pl P).T.IsPadicScalingAt P := h.rational_place_has_padic_scaling P
  have rk (κ : Type) [Fintype κ] : (h.A.pl P).T.endomorphismRank (u κ) = (idealNormPrimeLog L P 𝔓 : ℝ) * Fintype.card κ := by
    classical
    have htop := PrimeBlockRank.rel_localized_block_eq_residue_rank h 𝔓 val hv hval
      hε he hε0 hu hu' hcard (⊤ : h.W.M.Sub κ)
    have hp := (local_idem_image_saturated_stable _ _ hT hε hu (κ := κ)).1
    rw [map_top, h.A.local_subspace_map_top, inf_eq_right.2 hp.2.1, rank_top_eq_card_mul_system_rank,
      h.W.mass, mul_one, ENNReal.ofReal_natCast, ← hp.2.2 1 zero_le_one, (h.A.pl P).T.rel_eq_rel_inf_right] at htop
    rw [endomorphismRank, htop, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  obtain ⟨primeBlockModel⟩ := exists_prime_block_valuation_model _ _ hT hε 𝔓 val hv hval
    he hε0 hu _ hf hu' rk
  obtain ⟨a, ha⟩ := exists_prime_block_equivariant_action (h.A.has_prime_shift_action P) hε hu hf primeBlockModel (h.A.localSubspaceAction P)
  exact ⟨⟨ε, hε, he, hε0, u, u', hu, hu', hcard, primeBlockModel, a, ha⟩⟩

variable {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

def reduceNumberFieldSubspace {P : Nat.Primes} (ι : 𝓞 L →+* primeFieldAlgClosure P) (S : h.W.M.Sub κ) : (h.A.res P).M.Sub κ :=
  (h.A.red P (h.e κ S)).map (blockResidueEvaluationMatrix h.ω ι κ)

variable {P : Nat.Primes} (ι : 𝓞 L →+* primeFieldAlgClosure P)

theorem ext_reduction_preserves_direct_sum (hP : IsDiscriminantCoprimePrime L P) (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.reduceNumberFieldSubspace ι (S.degree_direct_sum_of_generated S') = (h.reduceNumberFieldSubspace ι S).degree_direct_sum_of_generated (h.reduceNumberFieldSubspace ι S') :=
  h.reduction_preserves_direct_sum P hP ι S S'

theorem ext_unramified_reduction_map_le (hP : IsDiscriminantCoprimePrime L P) (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.reduceNumberFieldSubspace ι S).map (t.map ι) ≤ h.reduceNumberFieldSubspace ι (S.map (toF t)) :=
  h.reduction_map_le_and_defect_le P hP ι t S

theorem eval_repr (x : 𝓞 L) : ∑ j, ι (h.ω j) * ((h.ω.repr x j : ℤ) : primeFieldAlgClosure P) = ι x := by
  simpa [map_zsmul, zsmul_eq_mul, mul_comm] using congrArg ι (h.ω.sum_repr x)

/-- The reduced coefficient-ring matrix times residue evaluation equals residue evaluation times the reduced
restriction-of-scalars matrix. -/
theorem residue_matrix_mul_eval_eq (t : Matrix κ' κ (𝓞 L)) :
    t.map ι * blockResidueEvaluationMatrix h.ω ι κ =
      blockResidueEvaluationMatrix h.ω ι κ' * (restrictScalarsMatrix h.ω t).map (Int.castRingHom (primeFieldAlgClosure P)) := by
  ext k' ⟨i, c⟩
  simp [Matrix.mul_apply, blockResidueEvaluationMatrix, restrictScalarsMatrix, Fintype.sum_prod_type,
    mul_ite, ite_mul, Finset.sum_ite_irrel, h.eval_repr, ← map_mul]

theorem ext_reduction_monotone {S S' : h.W.M.Sub κ} (hS : S ≤ S') : h.reduceNumberFieldSubspace ι S ≤ h.reduceNumberFieldSubspace ι S' :=
  subspace_map_mono _ ((h.A.red P).mono (OrderHomClass.mono (h.e κ) hS))

theorem ext_reduction_unit_top : h.reduceNumberFieldSubspace ι (⊤ : h.W.M.Sub Unit) = ⊤ := by
  unfold reduceNumberFieldSubspace
  rw [map_top (h.e Unit), ArithmeticShukta.red_top_eq_top]
  refine top_unique ?_
  let s : Matrix (Unit × h.D) Unit (primeFieldAlgClosure P) := fun p _ => ((h.ω.repr (1 : 𝓞 L) p.2 : ℤ) : primeFieldAlgClosure P)
  have hs : blockResidueEvaluationMatrix h.ω ι Unit * s = 1 := by
    ext ⟨⟩ ⟨⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simpa [blockResidueEvaluationMatrix, s] using h.eval_repr ι 1
  have le := subspace_map_mono (blockResidueEvaluationMatrix h.ω ι Unit)
    (le_top : (⊤ : (h.A.res P).M.Sub Unit).map s ≤ ⊤)
  rwa [subspace_map_map_eq_mul, hs, subspace_map_one] at le

/-- Reduction of an intersection with a matrix pullback lies in the intersection of the reduced subspace with
the reduced matrix pullback. -/
theorem ext_reduction_inf_comap_le (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.reduceNumberFieldSubspace ι (S ⊓ S'.pullbackTensorValuation (toF t)) ≤ h.reduceNumberFieldSubspace ι S ⊓ (h.reduceNumberFieldSubspace ι S').pullbackTensorValuation (t.map ι) := by
  refine le_inf (h.ext_reduction_monotone ι inf_le_left) ?_
  rw [← subspace_map_le_iff_le_pullback]
  unfold reduceNumberFieldSubspace
  rw [subspace_map_map_eq_mul, residue_matrix_mul_eval_eq, ← subspace_map_map_eq_mul]
  refine subspace_map_mono _ ((h.A.reduction_map_le_and_defect_le P _ _).1.trans ((h.A.red P).mono ?_))
  rw [← h.embed_integral_matrix_image]
  exact OrderHomClass.mono _ (subspace_map_le_iff_le_pullback.2 inf_le_right)

end Ext

/-! ### Residue maps and Frobenius -/

section
open NumberField
variable {L : Type*} [Field L] [NumberField L] (P : ℕ) [hP : Fact P.Prime]

/-- The kernel of a residue homomorphism into the algebraic closure of the prime field is maximal and lies
over the rational prime. -/
theorem residue_kernel_maximal_lies_over (ι : 𝓞 L →+* AlgebraicClosure (ZMod P)) :
    (RingHom.ker ι).IsMaximal ∧ (RingHom.ker ι).LiesOver (Ideal.span {(P : ℤ)}) := by
  have ho : (RingHom.ker ι).LiesOver (span {(P : ℤ)}) := by
    rw [liesOver_span_iff (RingHom.ker_isPrime ι).ne_top (Nat.prime_iff_prime_int.mp hP.out),
      RingHom.mem_ker, eq_intCast, map_intCast, CharP.intCast_eq_zero_iff _ P]
  exact ⟨(RingHom.ker_isPrime ι).isMaximal (ne_bot_of_liesOver_of_ne_bot (span_prime_ne_bot P) _), ho⟩

private lemma card_residue_quotient_eq_pow_inertia (ι₀ : 𝓞 L →+* AlgebraicClosure (ZMod P)) :
    Nat.card (𝓞 L ⧸ RingHom.ker ι₀) = P ^ (RingHom.ker ι₀).inertiaDeg ℤ := by
  have := (residue_kernel_maximal_lies_over P ι₀).2
  have : (RingHom.ker ι₀).IsPrime := RingHom.ker_isPrime ι₀
  rw [← Submodule.cardQuot_apply, ← absNorm_apply, ← natAbs_pow_inertiaDeg (P : ℤ),
    Int.natAbs_natCast]

/-- Parametrize the homomorphisms with a fixed kernel by Frobenius on its finite quotient. -/
private theorem residue_orbit {O : Type*} [CommRing O] (ι : O →+* AlgebraicClosure (ZMod P))
    {f : ℕ} (hc : Nat.card (O ⧸ RingHom.ker ι) = P ^ f) :
    let F := fun i : Fin f => (iterateFrobenius (AlgebraicClosure (ZMod P)) P i).comp ι
    Function.Injective F ∧ {j | RingHom.ker j = RingHom.ker ι} = Set.range F := by
  classical
  let I := RingHom.ker ι
  have : I.IsPrime := RingHom.ker_isPrime ι
  have : Finite (O ⧸ I) := Nat.finite_of_card_ne_zero (hc.symm ▸ pow_ne_zero _ hP.out.ne_zero)
  have : I.IsMaximal := Ideal.Quotient.maximal_of_isField I (Finite.isField_of_domain _)
  let := Ideal.Quotient.field I
  have : CharP (O ⧸ I) P := RingHom.charP _ (RingHom.kerLift_injective ι) P
  let := ZMod.algebra (O ⧸ I) P
  have : Module.Finite (ZMod P) (O ⧸ I) := Module.Finite.of_finite
  have hr : Module.finrank (ZMod P) (O ⧸ I) = f := by
    have e := Module.natCard_eq_pow_finrank (K := ZMod P) (V := O ⧸ I)
    rw [Nat.card_zmod] at e
    exact Nat.pow_right_injective hP.out.two_le (e.symm.trans hc)
  subst f
  intro F
  have hinj : Function.Injective F := by
    intro i j e
    apply (FiniteField.bijective_frobeniusAlgHom_pow (ZMod P) (O ⧸ I)).1
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply RingHom.kerLift_injective ι
    simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card, map_pow]
    exact RingHom.congr_fun e x
  let lift (j : {j : O →+* AlgebraicClosure (ZMod P) // RingHom.ker j = I}) :
      O ⧸ I →ₐ[ZMod P] AlgebraicClosure (ZMod P) :=
    let g := Ideal.Quotient.lift I j.val fun x hx => RingHom.mem_ker.1 (j.property.symm ▸ hx)
    { g with commutes' := RingHom.congr_fun (Subsingleton.elim (g.comp (algebraMap (ZMod P) (O ⧸ I)))
    (algebraMap (ZMod P) (AlgebraicClosure (ZMod P)))) }
  have hl : Function.Injective lift := fun _ _ e =>
    Subtype.ext (RingHom.ext fun x => DFunLike.congr_fun e (Ideal.Quotient.mk I x))
  have : Finite {j : O →+* AlgebraicClosure (ZMod P) | RingHom.ker j = RingHom.ker ι} := Finite.of_injective _ hl
  refine ⟨hinj, Eq.symm (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _))⟩
  · rintro _ ⟨i, rfl⟩
    exact RingHom.ker_comp_of_injective ι (iterateFrobenius (AlgebraicClosure (ZMod P)) P i).injective
  · rw [Set.ncard_range_of_injective hinj, Nat.card_fin, ← Nat.card_coe_set_eq]
    exact (Nat.card_le_card_of_injective lift hl).trans (card_algHom_le_finrank _ _ _)

/-- Frobenius iterates of a residue map are distinct for exponents smaller than the inertia degree of its kernel. -/
theorem iterate_frobenius_residue_injective (ι₀ : 𝓞 L →+* AlgebraicClosure (ZMod P)) :
    Function.Injective (fun i : Fin ((RingHom.ker ι₀).inertiaDeg ℤ) =>
      (iterateFrobenius (AlgebraicClosure (ZMod P)) P i).comp ι₀) :=
  (residue_orbit P ι₀ (card_residue_quotient_eq_pow_inertia P ι₀)).1

/-- All residue homomorphisms with a given kernel are precisely the Frobenius iterates with exponent below its
inertia degree. -/
theorem residue_homs_same_kernel_eq_frob_orbit (ι₀ : 𝓞 L →+* AlgebraicClosure (ZMod P)) :
    {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) | RingHom.ker ι = RingHom.ker ι₀} =
      Set.range (fun i : Fin ((RingHom.ker ι₀).inertiaDeg ℤ) =>
        (iterateFrobenius (AlgebraicClosure (ZMod P)) P i).comp ι₀) :=
  (residue_orbit P ι₀ (card_residue_quotient_eq_pow_inertia P ι₀)).2

private lemma card_residue_maps_with_kernel (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] [𝔓.LiesOver (span {(P : ℤ)})] :
    Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // RingHom.ker ι = 𝔓} = 𝔓.inertiaDeg ℤ := by
  have hn := ne_bot_of_liesOver_of_ne_bot (span_prime_ne_bot P) 𝔓
  have : 𝔓.IsMaximal := ‹𝔓.IsPrime›.isMaximal hn
  let := Ideal.Quotient.field 𝔓
  have : CharP (𝓞 L ⧸ 𝔓) P := (CharP.charP_iff_prime_eq_zero hP.out).2 <| by
    rw [← map_natCast (Ideal.Quotient.mk 𝔓), Ideal.Quotient.eq_zero_iff_mem]
    exact_mod_cast prime_mem_of_over P 𝔓
  let := ZMod.algebra (𝓞 L ⧸ 𝔓) P
  have := finiteQuotientOfFreeOfNeBot 𝔓 hn
  have : Module.Finite (ZMod P) (𝓞 L ⧸ 𝔓) := Module.Finite.of_finite
  let g := IsAlgClosed.lift (M := AlgebraicClosure (ZMod P)) (R := ZMod P) (S := 𝓞 L ⧸ 𝔓)
  let ι₀ := g.toRingHom.comp (Ideal.Quotient.mk 𝔓)
  have e : RingHom.ker ι₀ = 𝔓 := by
    unfold ι₀
    rw [RingHom.ker_comp_of_injective _ g.toRingHom.injective, mk_ker]
  rw [← e]
  change Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) | RingHom.ker ι = RingHom.ker ι₀} = _
  rw [residue_homs_same_kernel_eq_frob_orbit, Nat.card_range_of_injective (iterate_frobenius_residue_injective P ι₀),
    Nat.card_fin]

/-- At a discriminant-coprime prime, the number of residue homomorphisms equals the degree of the number field. -/
theorem card_residue_homs_eq_finrank (hdisc : ¬ (P : ℤ) ∣ discr L) :
    Nat.card (𝓞 L →+* AlgebraicClosure (ZMod P)) = Module.finrank ℚ L := by
  let g : (𝓞 L →+* AlgebraicClosure (ZMod P)) → (span {(P : ℤ)}).primesOver (𝓞 L) :=
    fun ι => ⟨RingHom.ker ι, RingHom.ker_isPrime ι, (residue_kernel_maximal_lies_over P ι).2⟩
  have : Fintype ((span {(P : ℤ)}).primesOver (𝓞 L)) := Fintype.ofFinite _
  have fiber : ∀ q, {ι // g ι = q} ≃
      {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // RingHom.ker ι = q.1} :=
    fun q => Equiv.subtypeEquivRight fun ι => Subtype.ext_iff
  have : ∀ q, Finite {ι // g ι = q} := fun q => by
    have : q.1.IsPrime := q.2.1
    have : q.1.LiesOver (span {(P : ℤ)}) := q.2.2
    refine Nat.finite_of_card_ne_zero ?_
    rw [Nat.card_congr (fiber q), card_residue_maps_with_kernel]
    exact (inertiaDeg_pos q.1 ℤ).ne'
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv g), Nat.card_sigma, ← NumberField.RingOfIntegers.rank,
    ← sum_ramification_inertia_eq_finrank (span {(P : ℤ)}) (𝓞 L)]
  refine Finset.sum_congr rfl fun q _ => ?_
  have : q.1.IsPrime := q.2.1
  have : q.1.LiesOver (span {(P : ℤ)}) := q.2.2
  have := unramified_of_over P hdisc q.1
  rw [ramificationIdx_eq_one q.1 ℤ, one_mul, ← card_residue_maps_with_kernel P q.1]
  exact Nat.card_congr (fiber q)

/-- At an unramified rational prime, the residue homomorphisms give linearly independent evaluation vectors on
an integral basis. -/
theorem residue_basis_evaluations_independent (hdisc : ¬ (P : ℤ) ∣ discr L) {κ : Type*} (ω : Module.Basis κ ℤ (𝓞 L)) :
    LinearIndependent (AlgebraicClosure (ZMod P))
      (fun ι : 𝓞 L →+* AlgebraicClosure (ZMod P) => fun j => ι (ω j)) := by
  have h1 : LinearIndependent (AlgebraicClosure (ZMod P))
      (fun ι : 𝓞 L →+* AlgebraicClosure (ZMod P) => (ι : 𝓞 L → AlgebraicClosure (ZMod P))) :=
    (linearIndependent_monoidHom (𝓞 L) (AlgebraicClosure (ZMod P))).comp
      (fun ι : 𝓞 L →+* AlgebraicClosure (ZMod P) => (ι : 𝓞 L →* AlgebraicClosure (ZMod P)))
      (fun a b h => RingHom.ext fun x => DFunLike.congr_fun h x)
  let T : (κ → AlgebraicClosure (ZMod P)) →ₗ[AlgebraicClosure (ZMod P)]
      (𝓞 L → AlgebraicClosure (ZMod P)) :=
    { toFun := fun v x => (ω.repr x).sum fun j c => (c : AlgebraicClosure (ZMod P)) * v j
      map_add' := fun v w => by ext x; simp [Finsupp.sum_add, mul_add]
      map_smul' := fun a v => by ext x; simp [Finsupp.mul_sum, mul_left_comm] }
  refine LinearIndependent.of_comp T ?_
  convert h1 with ι
  ext x
  conv_rhs => rw [← ω.linearCombination_repr x]
  simp [Finsupp.linearCombination_apply, Finsupp.sum, T]

omit hP in
private lemma card_int_prime_quotient : Nat.card (ℤ ⧸ span {(P : ℤ)}) = P := by
  rw [Nat.card_congr (Int.quotientSpanNatEquivZMod P).toEquiv, Nat.card_zmod]

/-- An automorphism acts by the prime power map on residue values exactly when it is arithmetic Frobenius at
the kernel. -/
theorem residue_frob_iff_is_arith_frob (ι : 𝓞 L →+* AlgebraicClosure (ZMod P)) (σ : Gal(L/ℚ)) :
    (∀ x : 𝓞 L, ι (σ • x) = ι x ^ P) ↔ IsArithFrobAt ℤ σ (RingHom.ker ι) := by
  have h := (residue_kernel_maximal_lies_over P ι).2
  have hc : Nat.card (ℤ ⧸ (RingHom.ker ι).under ℤ) = P := by
    rw [← h.over, card_int_prime_quotient]
  simp only [IsArithFrobAt, AlgHom.IsArithFrobAt, hc, RingHom.mem_ker, map_sub, map_pow,
    MulSemiringAction.toAlgHom_apply, sub_eq_zero]

/-- For a Galois field at an unramified prime, each residue homomorphism determines a unique automorphism
lifting prime-power Frobenius. -/
theorem exists_unique_residue_frobenius [IsGalois ℚ L] (hdisc : ¬ (P : ℤ) ∣ discr L)
    (ι : 𝓞 L →+* AlgebraicClosure (ZMod P)) :
    ∃! σ : Gal(L/ℚ), ∀ x : 𝓞 L, ι (σ • x) = ι x ^ P := by
  have := (residue_kernel_maximal_lies_over P ι).2
  have : (RingHom.ker ι).IsPrime := RingHom.ker_isPrime ι
  have : Finite (𝓞 L ⧸ RingHom.ker ι) := Nat.finite_of_card_ne_zero <| by
    rw [card_residue_quotient_eq_pow_inertia]; exact pow_ne_zero _ hP.out.ne_zero
  have := unramified_of_over P hdisc (RingHom.ker ι)
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(L/ℚ) (RingHom.ker ι)
  refine ⟨σ, (residue_frob_iff_is_arith_frob P ι σ).2 hσ, fun τ hτ => ?_⟩
  have hQ : (RingHom.ker ι).primeCompl ≤ nonZeroDivisors (𝓞 L) := fun x hx =>
    mem_nonZeroDivisors_of_ne_zero fun h => hx (h ▸ (RingHom.ker ι).zero_mem)
  have heq := AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt ((residue_frob_iff_is_arith_frob P ι τ).1 hτ) hσ hQ
  have := IsGaloisGroup.faithful (G := Gal(L/ℚ)) (A := ℤ) (B := 𝓞 L)
  exact eq_of_smul_eq_smul fun x => by simpa using DFunLike.congr_fun heq x

/-- A prime of inertia degree one above an unramified rational prime has prime-power quotients generated by
integers with the expected kernel. -/
theorem int_map_prime_power_quotient (hdisc : ¬ (P : ℤ) ∣ discr L) (𝔓 : Ideal (𝓞 L)) [𝔓.IsMaximal]
    [𝔓.LiesOver (Ideal.span {(P : ℤ)})] (hf : 𝔓.inertiaDeg ℤ = 1) (n : ℕ) :
    Function.Surjective (algebraMap ℤ (𝓞 L ⧸ 𝔓 ^ n)) ∧
      RingHom.ker (algebraMap ℤ (𝓞 L ⧸ 𝔓 ^ n)) = Ideal.span {(P : ℤ) ^ n} := by
  classical
  have hp : Prime (P : ℤ) := Nat.prime_iff_prime_int.mp hP.out
  have hspan := span_prime_ne_bot P
  have hne := ne_bot_of_liesOver_of_ne_bot hspan 𝔓
  have := unramified_of_over P hdisc 𝔓
  have he : (span {(P : ℤ)}).ramificationIdx' 𝔓 = 1 := by
    rw [ramificationIdx'_eq_ramificationIdx _ 𝔓 hspan, ramificationIdx_eq_one 𝔓 ℤ]
  have hv : Irreducible (span {(P : ℤ)}) :=
    (prime_of_isPrime hspan ((span_singleton_prime hp.ne_zero).2 hp)).irreducible
  have hw : Irreducible 𝔓 := (prime_of_isPrime hne inferInstance).irreducible
  have hk : RingHom.ker (algebraMap ℤ (𝓞 L ⧸ 𝔓 ^ n)) = span {(P : ℤ) ^ n} := by
    ext m
    rw [RingHom.mem_ker, eq_intCast, ← map_intCast (Ideal.Quotient.mk (𝔓 ^ n)), Ideal.Quotient.eq_zero_iff_mem]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    have hI : span {m} ≠ ⊥ := by rwa [Ne, span_singleton_eq_bot]
    have key := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul hI hv hw hne
    rw [he, Nat.cast_one, one_mul, map_span, Set.image_singleton, eq_intCast] at key
    rw [← dvd_span_singleton, pow_dvd_iff_le_emultiplicity, key,
      ← pow_dvd_iff_le_emultiplicity, span_singleton_pow, dvd_span_singleton,
      mem_span_singleton]
  refine ⟨?_, hk⟩
  have hcard : Nat.card (𝓞 L ⧸ 𝔓 ^ n) = P ^ n := by
    have := natAbs_pow_inertiaDeg (P : ℤ) 𝔓
    rw [hf, pow_one, Int.natAbs_natCast] at this
    rw [← Submodule.cardQuot_apply, ← absNorm_apply, map_pow, ← this]
  have : Finite (𝓞 L ⧸ 𝔓 ^ n) := Nat.finite_of_card_ne_zero <| by
    rw [hcard]; exact pow_ne_zero _ hP.out.ne_zero
  have hbij := (RingHom.kerLift_injective (algebraMap ℤ (𝓞 L ⧸ 𝔓 ^ n))).bijective_of_nat_card_le
    (by rw [hcard, hk, ← Nat.cast_pow, card_int_prime_quotient])
  intro y
  obtain ⟨x, rfl⟩ := hbij.2 y
  obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨m, (RingHom.kerLift_mk _ m).symm⟩

end

/-! ### Ranks of residue evaluations and prime components -/

open scoped Kronecker
namespace Ext
variable [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

variable {P : Nat.Primes}

/-- For an integrally stable subspace, the sum of its residue evaluation ranks equals its rank in restricted
coordinates. -/
theorem sum_residue_eval_ranks_eq (hP : IsDiscriminantCoprimePrime L P)
    (s : Finset (𝓞 L →+* primeFieldAlgClosure P)) (hs : ∀ ι, ι ∈ s)
    (Y : (h.A.res P).M.Sub (κ' × h.D))
    (hY : ∀ a : 𝓞 L, Y.map ((restrictScalarsMatrix h.ω (a • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (primeFieldAlgClosure P))) ≤ Y) :
    ∑ ι ∈ s, subspaceRank (M := (h.A.res P).M) (Y.map (blockResidueEvaluationMatrix h.ω ι κ')) =
      subspaceRank (M := (h.A.res P).M) Y := by
  classical
  -- The residue evaluations form a basis, with inverse given by the reverse change of basis.
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hli : LinearIndependent (primeFieldAlgClosure P) (fun ι : s => fun j => ι.1 (h.ω j)) :=
    (residue_basis_evaluations_independent (L := L) (P : ℕ) hP h.ω).comp (fun ι : s => ι.1) Subtype.val_injective
  have hcard : Fintype.card s = Fintype.card h.D := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.subtypeUnivEquiv hs),
      card_residue_homs_eq_finrank (L := L) (P : ℕ) hP, Module.finrank_eq_card_basis h.b]
  let b := basisOfLinearIndependentOfCardEqFinrank' _ hli (by rwa [Module.finrank_fintype_fun_eq_card])
  let e := Pi.basisFun (primeFieldAlgClosure P) h.D
  have eq : (Matrix.of fun (ι : s) j => ι.1 (h.ω j)) = (e.toMatrix b).transpose := by
    ext
    simp [e, b, Module.Basis.toMatrix_apply]
  let W := (b.toMatrix e).transpose
  have hVW := congrArg Matrix.transpose (b.toMatrix_mul_toMatrix_flip e)
  have hWV := congrArg Matrix.transpose (e.toMatrix_mul_toMatrix_flip b)
  rw [Matrix.transpose_mul, Matrix.transpose_one, ← eq] at hVW hWV
  let V : Matrix (κ' × s) (κ' × h.D) (primeFieldAlgClosure P) :=
    (1 : Matrix κ' κ' (primeFieldAlgClosure P)) ⊗ₖ (Matrix.of fun (ι : s) j => ι.1 (h.ω j))
  have ev (x : κ' × h.D → (h.A.res P).M.W) (k : κ') (ι : s) :
      generated_subspace_action _ V x (k, ι) =
        generated_subspace_action _ (blockResidueEvaluationMatrix h.ω ι.1 κ') x k := by
    simp [generated_subspace_action_apply, V, blockResidueEvaluationMatrix, Matrix.one_apply, ite_mul]
  have hlg : subspaceRank (M := (h.A.res P).M) (Y.map V) = subspaceRank (M := (h.A.res P).M) Y := by
    refine le_antisymm (subspace_rank_matrix_map_le _ _) ?_
    have le := subspace_rank_matrix_map_le (M := (h.A.res P).M)
      ((1 : Matrix κ' κ' (primeFieldAlgClosure P)) ⊗ₖ W) (Y.map V)
    unfold V at *
    rwa [subspace_map_map_eq_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      hWV, Matrix.one_kronecker_one, subspace_map_one] at le
  have hw : ∀ ι' ι : s, ∑ j, W j ι * ι'.1 (h.ω j) = if ι' = ι then 1 else 0 := by
    intro ι' ι
    have := congrFun (congrFun hVW ι') ι
    simpa [W, Matrix.mul_apply, Matrix.one_apply, mul_comm] using this
  have hpi : Y.map V = indexedSubspaceProduct fun ι : s => Y.map (blockResidueEvaluationMatrix h.ω ι.1 κ') := by
    apply SubspaceSystem.Sub.ext
    intro y
    rw [mem_subspace_map, mem_indexed_subspace_product]
    constructor
    · rintro ⟨x, hx, rfl⟩ ι
      exact mem_subspace_map.2 ⟨x, hx, funext fun k => (ev x k ι).symm⟩
    · intro hy
      choose xs hxs hxy using fun ι : s => mem_subspace_map.mp (hy ι)
      let R : h.D → Matrix (κ' × h.D) (κ' × h.D) (primeFieldAlgClosure P) := fun j =>
        (restrictScalarsMatrix h.ω (h.ω j • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (primeFieldAlgClosure P))
      refine ⟨∑ ι : s, ∑ j, W j ι • generated_subspace_action _ (R j) (xs ι), ?_, ?_⟩
      · refine Submodule.sum_mem _ fun ι _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
        exact subspace_le_iff_coe_le.mp (hY (h.ω j)) (mem_subspace_map.mpr ⟨xs ι, hxs ι, rfl⟩)
      · funext ⟨k, ι'⟩
        rw [ev]
        simp only [map_sum, map_smul, R, generated_action_apply_apply_eq_mul, ← residue_matrix_mul_eval_eq,
          map_scalar_matrix, Matrix.smul_mul, Matrix.one_mul,
          generated_subspace_action_smul_apply, smul_smul, ← Finset.sum_smul, hw,
          ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hxy]
  rw [← hlg, hpi, subspace_rank_product_eq_sum]
  exact (Finset.sum_coe_sort s fun ι => subspaceRank (M := (h.A.res P).M) (Y.map (blockResidueEvaluationMatrix h.ω ι κ'))).symm

/-- Relates the sum of residue evaluation ranks after an integral matrix map to the corresponding restricted
image rank. -/
theorem sum_residue_image_ranks_of_matrix_map (hP : IsDiscriminantCoprimePrime L P) (s : Finset (𝓞 L →+* primeFieldAlgClosure P)) (hs : ∀ ι, ι ∈ s)
    (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    ∑ ι ∈ s, RankedSubspaceSystem.subspaceRank (M := (h.A.res P).M) ((h.reduceNumberFieldSubspace ι S).map (t.map ι)) =
      RankedSubspaceSystem.subspaceRank (M := (h.A.res P).M) ((h.A.red P (h.e κ S)).map ((restrictScalarsMatrix h.ω t).map (Int.castRingHom (primeFieldAlgClosure P)))) := by
  rw [← h.sum_residue_eval_ranks_eq hP s hs]
  · refine Finset.sum_congr rfl fun ι _ => ?_
    unfold reduceNumberFieldSubspace
    rw [subspace_map_map_eq_mul, subspace_map_map_eq_mul, residue_matrix_mul_eval_eq]
  · intro a
    have e : (a • (1 : Matrix κ' κ' (𝓞 L))) * t = t * (a • (1 : Matrix κ κ (𝓞 L))) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    rw [subspace_map_map_eq_mul, ← Matrix.map_mul, ← restrict_scalars_matrix_mul,
      e, restrict_scalars_matrix_mul, Matrix.map_mul, ← subspace_map_map_eq_mul]
    exact subspace_map_mono _ ((h.A.reduction_map_le_and_defect_le P _ _).1.trans
      ((h.A.red P).mono (h.restricted_smul_le S a)))

/-- The rank of a residue matrix image is invariant under Frobenius on the residue homomorphism. -/
theorem residue_image_rank_frobenius_eq (ι ι' : 𝓞 L →+* primeFieldAlgClosure P) (hι : ∀ x, ι' x = ι x ^ (P : ℕ)) (t : Matrix κ' κ (𝓞 L))
    (S : h.W.M.Sub κ) :
    RankedSubspaceSystem.subspaceRank (M := (h.A.res P).M) ((h.reduceNumberFieldSubspace ι' S).map (t.map ι')) =
      RankedSubspaceSystem.subspaceRank (M := (h.A.res P).M) ((h.reduceNumberFieldSubspace ι S).map (t.map ι)) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have : ExpChar (primeFieldAlgClosure P) (P : ℕ) := ExpChar.prime P.2
  have key : t.map ι' * blockResidueEvaluationMatrix h.ω ι' κ =
      (t.map ι * blockResidueEvaluationMatrix h.ω ι κ).map (frobenius (primeFieldAlgClosure P) (P : ℕ)) := by
    rw [Matrix.map_mul]
    congr 1
    · ext
      simp [hι, frobenius_def]
    · ext
      simp [blockResidueEvaluationMatrix, apply_ite (frobenius _ _), hι, frobenius_def, zero_pow P.2.ne_zero]
  unfold reduceNumberFieldSubspace
  rw [subspace_map_map_eq_mul, subspace_map_map_eq_mul, key]
  exact h.frob P _ _

end Ext

namespace ResidueFrobeniusOrbits

open Classical in
/-- Summing a Frobenius-invariant function over residue homomorphisms with the same kernel multiplies its
value by the residue degree. -/
theorem sum_same_kernel_eq_residue_degree_mul {O : Type} [CommRing O] {P : Nat.Primes} (s : Finset (O →+* primeFieldAlgClosure P))
    (hs : ∀ ι, ι ∈ s) (ι : O →+* primeFieldAlgClosure P) {f : ℕ} (hcard : Nat.card (O ⧸ RingHom.ker ι) = (P : ℕ) ^ f)
    (g : (O →+* primeFieldAlgClosure P) → ℝ)
    (hg : ∀ ι₁ ι₂ : O →+* primeFieldAlgClosure P, (∀ x, ι₂ x = ι₁ x ^ (P : ℕ)) → g ι₂ = g ι₁) :
    ∑ ι' ∈ s.filter (fun ι' => RingHom.ker ι' = RingHom.ker ι), g ι' = f * g ι := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  let F (i : ℕ) := (iterateFrobenius (primeFieldAlgClosure P) P i).comp ι
  obtain ⟨hi, he⟩ := residue_orbit P ι hcard
  have hF : ∀ i, g (F i) = g ι := by
    intro i
    induction i with
    | zero => congr 1; ext x; simp [F]
    | succ i ih =>
      refine (hg (F i) _ fun x => ?_).trans ih
      simp only [F, RingHom.comp_apply, iterateFrobenius_def, pow_succ, pow_mul]
  have e : s.filter (fun j => RingHom.ker j = RingHom.ker ι) =
      Finset.univ.image (fun i : Fin f => F i) := by
    ext j
    simp only [Finset.mem_filter, hs, true_and, Finset.mem_image, Finset.mem_univ]
    exact Set.ext_iff.1 he j
  change Function.Injective (fun i : Fin f => F i) at hi
  rw [e, Finset.sum_image hi.injOn]
  simp [hF]

end ResidueFrobeniusOrbits

namespace PrimeComponentRanks

variable [IsGalois ℚ L] (h : Ext L) (p : LiftedFiltration L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (primeBlockModel : PrimeBlockValuationModel (h.A.pl p.1.P).T h.ω p.1.P p.1.residueKernelIdeal u f)

/-- The endomorphism rank of the idempotent-weighted matrix image equals the prime-component image rank
multiplied by the residue degree. -/
theorem weighted_map_rank_eq_residue_degree_mul (ε : ℕ → 𝓞 L) (hε : IsPadicIdempotentSequence p.1.P ε) (idempotent_sub_one_mem_prime_pow : ∀ N : ℕ, ε N - 1 ∈ p.1.residueKernelIdeal ^ N)
    (hε0 : ∀ (N : ℕ) (otherPrimeIdeal : Ideal (𝓞 L)), otherPrimeIdeal.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ otherPrimeIdeal → otherPrimeIdeal ≠ p.1.residueKernelIdeal →
      ε N ∈ otherPrimeIdeal ^ N)
    (hu : IsIdempotentImageFamily (h.A.pl p.1.P).T h.ω ε u) (hu' : IsIdempotentImageFamily (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.residueKernelIdeal) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.A.pl p.1.P).T.endomorphismRank ((h.A.localSubspaceOrderHom p.1.P (h.e κ S)).map (restrictScalarsMatrix h.ω (ε 1 • t))) =
      (f : ℝ) * primeBlockModel.T'.endomorphismRank (primeBlockModel.iso κ' (((primeBlockModel.iso κ).symm (h.localizeFieldSubspaceInBlock p primeBlockModel S)).map t)) := by
  have hp := (h.A.local_image_pure_and_rank_eq p.1.P (h.e κ S)).1
  let T := (h.A.pl p.1.P).T
  let ω := h.ω
  let B := h.A.localSubspaceOrderHom p.1.P (h.e κ S)
  have hT : T.IsPadicScalingAt p.1.P := h.rational_place_has_padic_scaling p.1.P
  have hBs := h.localized_restriction_is_scalar_stable p.1.P S
  -- The idempotent selects the intersection with the main block modulo the first shift.
  let X := restrictedMatrixImage T ω t B
  let U := T.approx_tensor_pow 1 (T.o.pow (κ' × h.D))
  have hc : X ∈ T.C (κ' × h.D) := T.map_mem_closed _ _ hp.1
  have hs : IsIntegralScalarStable T ω X := integral_scalar_stable_matrix_image t hBs
  have ho : X ≤ T.o.pow (κ' × h.D) := map_le_pow_of_le_pow _ hp.2.1
  have hprod : ε 1 * (1 - ε 1) ∈ span {((p.1.P : ℕ) : 𝓞 L) ^ 1} := by
    convert neg_mem (hε 1).1 using 1; ring
  have h1 : integralScalarImage T ω (ε 1) (u' κ') ≤ U := by
    simpa [U] using scalar_idem_image_le_shift_of_mul_mem T ω (κ := κ') hT hu' _ 1 hprod
  have h2 : integralScalarImage T ω (1 - ε 1) (u κ') ≤ U := by
    rw [mul_comm] at hprod
    simpa [U] using scalar_idem_image_le_shift_of_mul_mem T ω (κ := κ') hT hu _ 1 hprod
  have hu1 := local_idem_image_saturated_stable T ω hT hε hu (κ := κ')
  have e : integralScalarImage T ω (ε 1) X ⊔ U = X ⊓ u κ' ⊔ U := by
    refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
    · conv_lhs => rw [stable_subspace_eq_sup_block_infs T ω hT hε hu hu' X hc hs ho]
      rw [ScalarImageDivisibility.integral_scalar_image_sup]
      exact sup_le_sup (scalar_stable_meet hs hu1.2 _) ((integral_scalar_image_mono T ω _ inf_le_right).trans h1)
    · exact (le_sup_scalar_images_of_add_eq_one T ω (ε 1) _ (add_sub_cancel _ _) _).trans
        (sup_le_sup (integral_scalar_image_mono T ω _ inf_le_left) ((integral_scalar_image_mono T ω _ inf_le_right).trans h2))
  rw [endomorphismRank,
    show ε 1 • t = (ε 1 • (1 : Matrix κ' κ' (𝓞 L))) * t by rw [Matrix.smul_mul, Matrix.one_mul],
    restrict_scalars_matrix_mul, ← subspace_map_map_eq_mul]
  change (T.rel (integralScalarImage T ω (ε 1) X) U).toReal = _
  rw [← T.rel_sup_right_eq, e, T.rel_sup_right_eq, ← rel_inf_of_le (inf_le_right : X ⊓ u κ' ≤ u κ'),
    hu1.1.2.2 1 zero_le_one]
  unfold X
  rw [restricted_matrix_image_inf_block T ω hT hε hu hu' t B hp.1 hBs hp.2.1,
    ← h.embed_localized_subspace_eq_block_inf p primeBlockModel hε hu,
    ← primeBlockModel.embed_coefficient_matrix_image,
    ← primeBlockModel.embed_base_pow_eq_block κ', ← primeBlockModel.embed_closed_block_shift 1 _ base_pow_mem_closed,
    primeBlockModel.embed_rel_eq_scale_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rfl

end PrimeComponentRanks

end ShuktaAnalysis.Field
end
end
end
