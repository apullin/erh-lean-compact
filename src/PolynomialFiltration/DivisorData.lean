module

public import PolynomialFiltration.OppositeProjectors
public import ShuktaDegree.LatticeDegrees
public import PolynomialFiltration.GradedSaturation

/-! Defines integral opposite gradings, finite graded family filtrations, jet pairings, and local filtration data on projective divisors. -/

section
@[expose] public section

noncomputable section
namespace Shukta
namespace PolynomialFiltrations
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

namespace OppositeFiltrationGrading
open scoped NNReal BigOperators
open MetricCone SubspaceSystem SubspaceSystem.Sub

section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def gradedSlice (z z' : M.F) (m : ℤ) (S : M.Sub ι) : M.Sub ι :=
  ((S ⊓ coordinateProduct fun _ ↦ z.step m) ⊔ coordinateProduct fun _ ↦ z.step (m + 1)) ⊓ coordinateProduct fun _ ↦ z'.step (-m)
def gradedTarget (z z' : M.F) (S : M.Sub ι) := ⨆ m : ℤ, gradedSlice z z' m S

variable {z z' : M.F} {R : ℕ} {e : ℤ → M.toSubspaceSystem.admissibleEndomorphismAlgebra}

theorem graded_slice_le_target (m : ℤ) (S : M.Sub ι) : gradedSlice z z' m S ≤ gradedTarget z z' S := le_iSup (gradedSlice z z' · S) m

theorem endomorphism_apply_apply_eq_of_mul {f g k : M.toSubspaceSystem.admissibleEndomorphismAlgebra} (h : f * g = k) w : f.1 (g.1 w) = k.1 w := by
  aesop

theorem grade_projector_apply_sub m w : (shiftedMeet e m).1 w = (e m).1 w - (e (m + 1)).1 w := rfl

namespace OppositeStepProjectors
variable (c : OppositeStepProjectors z z' R e)
include c

private theorem step_power_eq_projector_image (m : ℤ) : (coordinateProduct fun _ : ι ↦ z.step m) = (⊤ : M.Sub ι).endomorphismImage (e m) := by
  rw [GradedSaturation.coordinate_product_const_eq_pow, EndomorphismRankCalculus.endomorphism_image_top_eq_pow, c.integerMatrixSubspaceImage]

theorem mem_subspace_coordinate_power {m : ℤ} {x : ι → M.W} : x ∈ (coordinateProduct fun _ : ι ↦ z.step m).1 ↔ ∀ i, (e m).1 (x i) = x i := by
  rw [c.step_power_eq_projector_image, mem_idempotent_image_iff_fixed (c.idem m)]

theorem mem_opposite_step_power_iff_zero {m : ℤ} {x : ι → M.W} : x ∈ (coordinateProduct fun _ : ι ↦ z'.step (-m)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = 0 := by
  simp [mem_coordinate_product_iff, ← c.complement_projector_succ_image m,
    mem_idempotent_image_iff_fixed (c.complement_step_projector_idempotent (m + 1))]

theorem graded_slice_eq_projector_image (m : ℤ) (S : M.Sub ι) : gradedSlice z z' m S = (S ⊓ coordinateProduct fun _ ↦ z.step m).endomorphismImage (shiftedMeet e m) := by
  have idem := endomorphism_apply_apply_eq_of_mul (c.idem (m + 1))
  unfold gradedSlice
  rw [show (m : ℝ) + 1 = ↑(m + 1 : ℤ) by simp]
  refine ext fun x ↦ ?_
  simp only [mem_endomorphism_image_iff, mem_subspace_inf_iff, mem_subspace_sup_iff,
    c.mem_subspace_coordinate_power, c.mem_opposite_step_power_iff_zero]
  constructor
  · rintro ⟨⟨s, ⟨hs, fix⟩, d, hd, rfl⟩, kill⟩
    refine ⟨s, ⟨hs, fix⟩, funext fun i ↦ ?_⟩
    have := kill i
    rw [Pi.add_apply, map_add, hd i] at this
    rw [grade_projector_apply_sub, fix i, Pi.add_apply, eq_neg_of_add_eq_zero_left this, sub_eq_add_neg, neg_neg]
  · rintro ⟨s, ⟨hs, fix⟩, rfl⟩
    exact ⟨⟨s, ⟨hs, fix⟩, fun i ↦ -(e (m + 1)).1 (s i), fun i ↦ by simp [idem],
      funext fun i ↦ by simp [grade_projector_apply_sub, fix, sub_eq_add_neg]⟩, fun i ↦ by simp [grade_projector_apply_sub, fix, idem]⟩

theorem mem_graded_target_iff_grade_mem {S : M.Sub ι} {x : ι → M.W} :
    x ∈ (gradedTarget z z' S).1 ↔ ∀ m, (fun i ↦ (shiftedMeet e m).1 (x i)) ∈ (gradedSlice z z' m S).1 := by
  refine ⟨fun hx m ↦ endomorphism_image_le_iff.1 ?_ _ hx, fun h ↦ ?_⟩
  · rw [gradedTarget, RankedSubspaceSystem.endomorphism_image_iSup]
    refine iSup_le fun l ↦ ?_
    rw [c.graded_slice_eq_projector_image, ← endomorphism_image_mul]
    rcases eq_or_ne m l with rfl | h
    · rw [c.grade_projector_idempotent, ← c.graded_slice_eq_projector_image]
    · rw [c.grade_projectors_mul_eq_zero_of_ne h, endomorphism_image_zero]
      exact bot_le
  · convert (gradedTarget z z' S).1.sum_mem (t := Finset.Icc (-(R : ℤ)) R)
      (fun m _ ↦ graded_slice_le_target m S (h m)) using 1
    symm
    funext i
    rw [Finset.sum_apply, ← LinearMap.sum_apply, ← AddSubmonoidClass.coe_finsetSum, c.sum_grade_projectors_eq_one]
    rfl

theorem graded_slice_graded_target (m : ℤ) (S : M.Sub ι) : gradedSlice z z' m (gradedTarget z z' S) = gradedSlice z z' m S := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rw [c.graded_slice_eq_projector_image]
    exact endomorphism_image_le_iff.2 fun _ hx ↦ c.mem_graded_target_iff_grade_mem.1 hx.1 m
  · have h := graded_slice_le_target m S hx
    rw [c.graded_slice_eq_projector_image] at hx ⊢
    obtain ⟨s, -, rfl⟩ := hx
    exact ⟨_, ⟨h, c.mem_subspace_coordinate_power.2 fun i ↦
      endomorphism_apply_apply_eq_of_mul (c.projector_mul_grade_eq_of_le le_rfl) _⟩,
      funext fun i ↦ endomorphism_apply_apply_eq_of_mul (c.grade_projector_idempotent m) _⟩

open RankedSubspaceSystem in
theorem graded_slice_rank_eq_rank_difference (m : ℤ) (S : M.Sub ι) : subspaceRank (M := M) (S ⊓ coordinateProduct fun _ ↦ z.step m) =
    subspaceRank (gradedSlice z z' m S) + subspaceRank (M := M) (S ⊓ coordinateProduct fun _ ↦ z.step (m + 1 : ℤ)) := by
  have ker : (S ⊓ coordinateProduct fun _ ↦ z.step m) ⊓ Sub.endomorphismPreimage (shiftedMeet e m) ⊥ = S ⊓ coordinateProduct fun _ ↦ z.step (m + 1 : ℤ) := by
    refine ext fun x ↦ ?_
    simp only [mem_subspace_inf_iff, Sub.mem_endomorphism_preimage_iff, mem_subspace_bot_iff, c.mem_subspace_coordinate_power, funext_iff, Pi.zero_apply, grade_projector_apply_sub, sub_eq_zero]
    refine ⟨fun ⟨⟨hs, fix⟩, h⟩ ↦ ⟨hs, fun i ↦ (h i).symm.trans (fix i)⟩, fun ⟨hs, fix⟩ ↦ ?_⟩
    have fix' : ∀ i, (e m).1 (x i) = x i := fun i ↦ by
      rw [← fix i, endomorphism_apply_apply_eq_of_mul (c.projector_mul_of_le (le_add_of_nonneg_right zero_le_one))]
    simp_all
  rw [c.graded_slice_eq_projector_image, ← ker]
  exact rank_eq_endomorphism_image_add_kernel _ _

open RankedSubspaceSystem in
theorem sum_graded_slice_ranks_eq_rank (m : ℤ) (S : M.Sub ι) :
    subspaceRank (M := M) (gradedTarget z z' S ⊓ coordinateProduct fun _ ↦ z.step m) = subspaceRank (M := M) (S ⊓ coordinateProduct fun _ ↦ z.step m) := by
  have step_bot (n : ℤ) (h : (R : ℤ) < n) :
      (coordinateProduct fun _ : ι ↦ z.step n) = ⊥ := by
    rw [integral_step_eq_bot_of_lt c.int h, coordinate_product_bot]
  let k : ℤ := R + 1
  have hk : (R : ℤ) < k := lt_add_one _
  by_cases h : m ≤ k
  · induction m, h using Int.leInductionDown with
    | base => rw [step_bot k hk, inf_bot_eq, inf_bot_eq]
    | pred n _ ih =>
      rw [c.graded_slice_rank_eq_rank_difference, c.graded_slice_rank_eq_rank_difference (n - 1) S,
        c.graded_slice_graded_target, sub_add_cancel, ih]
  · rw [step_bot _ (by omega), inf_bot_eq, inf_bot_eq]

theorem rank_graded_target_inf_step (S : M.Sub Unit) (b : ℝ) :
    RankedSubspaceSystem.subspaceRank (M := M) (gradedTarget z z' S ⊓ z.step b) = RankedSubspaceSystem.subspaceRank (M := M) (S ⊓ z.step b) := by
  have := c.sum_graded_slice_ranks_eq_rank ⌈b⌉ S
  rwa [GradedSaturation.coordinate_product_const_eq_pow, subspace_pow_unit_eq, ← c.int.1 b] at this
end OppositeStepProjectors
end

/-- Rescales and translates a real parameter, clips it to the prescribed interval, and rounds down to an integer. -/
def clampedGrade (δ θ : ℝ) (R : ℕ) (a : ℝ) : ℝ := (⌊max (-R : ℝ) (min R (a / δ + θ))⌋ : ℤ)

variable {δ θ : ℝ} {R : ℕ}

theorem is_filtration_reparam_clamped_grade (hδ : 0 < δ) : ValuedFiltration.IsAdmissibleReindexing (clampedGrade δ θ R) := by
  refine ⟨fun a b h ↦ Int.cast_le.2 (Int.floor_mono (max_le_max le_rfl (min_le_min le_rfl (by gcongr)))),
    R, fun a ↦ le_trans (b := (R : ℝ)) ?_ (by bound)⟩
  rw [clampedGrade, abs_le]
  exact ⟨by exact_mod_cast Int.le_floor.2 (by simp),
    (Int.floor_le _).trans (max_le (by simp) (min_le_left _ _))⟩

/-- Reparameterizing by the clamped grade agrees with scaling, translating, and taking the bounded integral truncation. -/
theorem clamped_comp_eq_integral_truncate {δ : ℝ≥0} hδ (n : M.F) :
    ValuedFiltration.comp (clampedGrade δ θ R) (is_filtration_reparam_clamped_grade hδ) n = truncateToIntegralFiltration R ((δ⁻¹ • n).translateLevels θ) := by
  refine ValuedFiltration.ext (funext fun a ↦ ?_)
  have key (b : ℝ) : a ≤ clampedGrade δ θ R b ↔
      ⌈a⌉ ≤ -(R : ℤ) ∨ (⌈a⌉ ≤ R ∧ (⌈a⌉ - θ) * δ ≤ b) := by
    rw [clampedGrade, ← Int.ceil_le, Int.le_floor, le_max_iff, le_min_iff, ← sub_le_iff_le_add, le_div_iff₀ hδ]
    norm_cast
  simp [ValuedFiltration.step_comp_eq_threshold_sup, truncateToIntegralFiltration, ValuedFiltration.step_truncate_range, ValuedFiltration.smul_filtration_step (inv_ne_zero (NNReal.coe_pos.1 hδ).ne'), div_inv_eq_mul]
  norm_cast
  split_ifs with h₁ h₂
  · exact top_le_iff.1 (n.top.symm.le.trans (iSup_le fun b ↦
      le_biSup n.step ((key b).2 (.inl h₁))))
  · exact le_antisymm (iSup₂_le fun b hb ↦ n.anti (((key b).1 hb).resolve_left h₁).2)
      (le_biSup n.step ((key ((⌈a⌉ - θ) * δ)).2 (.inr ⟨h₂, le_rfl⟩)))
  simp_all

end OppositeFiltrationGrading

open MeasureTheory Filter Topology Polynomial MetricCone CompleteCAT0Space
open scoped NNReal ENNReal BigOperators

/-- A pair of opposite filtrations with a common bound for their integer steps. -/
structure IntegralOppositePair (M : RankedSubspaceSystem.{0} K) where
  z : M.F
  z' : M.F
  R : ℕ
  opposite_pairs : ValuedFiltration.IsOppositeFiltration z z'
  int : IsBoundedIntegralFiltration z R
namespace IntegralOppositePair
variable (c : IntegralOppositePair M)
open OppositeFiltrationGrading SubspaceSystem.Sub
private theorem chosen_opposite_step_projectors : OppositeStepProjectors c.z c.z' c.R (exists_opposite_step_projectors c.opposite_pairs c.int).choose :=
  by grind
theorem second_filtration_is_integral : IsBoundedIntegralFiltration c.z' c.R := OppositeFiltrationGrading.opposite_is_bounded_integral c.opposite_pairs c.int
theorem smul_box_eq_zero_of_box_eq_zero (n : ℕ) : ValuedFiltration.IsOppositeFiltration ((n : ℝ≥0) • c.z) ((n : ℝ≥0) • c.z') := c.opposite_pairs.smul n
def smul (n : ℕ) : IntegralOppositePair M := ⟨(n : ℝ≥0) • c.z, (n : ℝ≥0) • c.z', n * c.R, c.smul_box_eq_zero_of_box_eq_zero n, c.int.smul n⟩
/-- Joins the graded slices of a subspace relative to the two opposite filtrations. -/
def localAssociatedGradedSubspace ι [Fintype ι] (S : M.Sub ι) : M.Sub ι :=
  ⨆ m : ℤ, ((S ⊓ coordinateProduct fun _ ↦ c.z.step m) ⊔ coordinateProduct fun _ ↦ c.z.step (m + 1)) ⊓ coordinateProduct fun _ ↦ c.z'.step (-m)
theorem associated_graded_monotone (ι : Type) [Fintype ι] : Monotone (c.localAssociatedGradedSubspace ι) := fun _ _ h ↦
  iSup_mono fun _ ↦ inf_le_inf_right _ (sup_le_sup_right (inf_le_inf_right _ h) _)
theorem associated_graded_rank_eq (ι : Type) [Fintype ι] (S : M.Sub ι) : RankedSubspaceSystem.subspaceRank (c.localAssociatedGradedSubspace ι S) = RankedSubspaceSystem.subspaceRank S := by
  have := c.chosen_opposite_step_projectors.sum_graded_slice_ranks_eq_rank (-c.R) S
  rwa [integral_step_eq_top_of_le c.int le_rfl, coordinate_product_top, inf_top_eq, inf_top_eq] at this
theorem associated_graded_top (ι : Type) [Fintype ι] : c.localAssociatedGradedSubspace ι ⊤ = ⊤ :=
  RankedSubspaceSystem.eq_of_le_of_rank_ge le_top (c.associated_graded_rank_eq ι ⊤).ge
theorem associated_graded_bot (ι : Type) [Fintype ι] : c.localAssociatedGradedSubspace ι ⊥ = ⊥ :=
  (RankedSubspaceSystem.eq_of_le_of_rank_ge bot_le (c.associated_graded_rank_eq ι ⊥).le).symm
theorem associated_graded_map_le {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : M.Sub ι) :
    (c.localAssociatedGradedSubspace ι A).map t ≤ c.localAssociatedGradedSubspace κ (A.map t) := by
  let p := c.chosen_opposite_step_projectors
  change (gradedTarget c.z c.z' A).map t ≤ gradedTarget c.z c.z' (A.map t)
  rw [gradedTarget, gradedTarget, RankedSubspaceSystem.matrix_map_iSup]
  refine iSup_mono fun m ↦ ?_
  rw [p.graded_slice_eq_projector_image, p.graded_slice_eq_projector_image, ← endomorphism_image_matrix_map_comm]
  refine endomorphism_image_mono _ ((matrix_map_inf_le _ _ _).trans (inf_le_inf_left _ ?_))
  rw [p.step_power_eq_projector_image, p.step_power_eq_projector_image, ← endomorphism_image_matrix_map_comm]
  exact endomorphism_image_mono _ le_top
theorem associated_graded_comap_le {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (B : M.Sub κ) :
    c.localAssociatedGradedSubspace ι (B.pullbackTensorValuation t) ≤ (c.localAssociatedGradedSubspace κ B).pullbackTensorValuation t :=
  subspace_map_le_iff_le_pullback.1 ((c.associated_graded_map_le t _).trans
    (c.associated_graded_monotone _ (subspace_map_le_iff_le_pullback.2 le_rfl)))
theorem associated_graded_direct_sum {ι κ : Type} [Fintype ι] [Fintype κ] A B :
    c.localAssociatedGradedSubspace (ι ⊕ κ) (A.degree_direct_sum_of_generated B) = (c.localAssociatedGradedSubspace ι A).degree_direct_sum_of_generated (c.localAssociatedGradedSubspace κ B) := by
  let p := c.chosen_opposite_step_projectors
  change gradedTarget c.z c.z' (A.degree_direct_sum_of_generated B) =
    (gradedTarget c.z c.z' A).degree_direct_sum_of_generated (gradedTarget c.z c.z' B)
  refine SubspaceSystem.Sub.ext fun x ↦ ?_
  simp only [p.mem_graded_target_iff_grade_mem, gradedSlice, GradedSaturation.coordinate_product_const_eq_pow,
    subspace_pow_sum, generated_direct_sum_inf, ← generated_direct_sum_sup, mem_subspace_direct_sum, forall_and]
def inducedRankedMorphism : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M where
  gradedTarget ι _ := ⟨c.localAssociatedGradedSubspace ι, c.associated_graded_monotone ι⟩
  preserves_subspace_rank ι _ := c.associated_graded_rank_eq ι
  image_top_eq_top ι _ := c.associated_graded_top ι
  map_le := c.associated_graded_map_le
  le_comap := c.associated_graded_comap_le
  image_direct_sum_eq := c.associated_graded_direct_sum
theorem associated_graded_compatible (S : M.Sub Unit) : ValuedFiltration.IsSplitElement c.z c.z' (c.localAssociatedGradedSubspace Unit S) :=
  (c.chosen_opposite_step_projectors.is_split_element_iff_step_decomposition _).2 fun m ↦
    SubspaceSystem.Sub.endomorphism_image_le_iff.2 fun _ hx ↦ OppositeFiltrationGrading.graded_slice_le_target m S
      (c.chosen_opposite_step_projectors.mem_graded_target_iff_grade_mem.1 hx m)
theorem associated_graded_eq_of_compatible {S} (h : ValuedFiltration.IsSplitElement c.z c.z' S) : c.localAssociatedGradedSubspace Unit S = S := by
  have p := c.chosen_opposite_step_projectors
  refine RankedSubspaceSystem.eq_of_le_of_rank_ge (iSup_le fun m ↦ ?_) (c.associated_graded_rank_eq Unit S).ge
  change OppositeFiltrationGrading.gradedSlice c.z c.z' m S ≤ S
  rw [p.graded_slice_eq_projector_image]
  exact (SubspaceSystem.Sub.endomorphism_image_mono _ inf_le_left).trans ((p.is_split_element_iff_step_decomposition S).1 h m)
open ValuedFiltration OppositeFiltrationGrading in
theorem cone_pairing_associated_graded_eq (x : M.F) : conePairing (c.inducedRankedMorphism.actOnFiltration2 x) c.z = conePairing x c.z := by
  have p := c.chosen_opposite_step_projectors
  have key (S : M.Sub Unit) : conePairing (unitStep (gradedTarget c.z c.z' S)) c.z = conePairing (unitStep S) c.z := by
    have h := c.int.pairing_step_eq_sum_inf_rank (gradedTarget c.z c.z' S)
    have hr := c.associated_graded_rank_eq Unit S
    change RankedSubspaceSystem.subspaceRank (gradedTarget c.z c.z' S) = _ at hr
    simp only [hr, p.rank_graded_target_inf_step] at h
    exact add_right_cancel (h.trans (c.int.pairing_step_eq_sum_inf_rank S).symm)
  rw [pairing_eq_integral_centered_step, pairing_eq_integral_centered_step]
  simp only [show ∀ a, (c.inducedRankedMorphism.actOnFiltration2 x).step a = gradedTarget c.z c.z' (x.step a) from fun _ ↦ rfl, key]
end IntegralOppositePair

open OppositeFiltrationGrading
open SubspaceSystem in
theorem IntegralOppositePair.exists_idempotent_of_opposite_steps (c : IntegralOppositePair M) : ∃ π : ℤ → M.toSubspaceSystem.admissibleEndomorphismAlgebra, (∀ m, π m * π m = π m) ∧
    (∀ m m', m ≠ m' → π m * π m' = 0) ∧ ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1 ∧
    (∀ m, Sub.endomorphismImage (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) ∧
    (∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.endomorphismImage (π i) ⊤) ∧ (∀ m : ℤ, c.z'.step (-m) = ⨆ i ≤ m, Sub.endomorphismImage (π i) ⊤) ∧
    ∀ S : M.Sub Unit, ValuedFiltration.IsSplitElement c.z c.z' S ↔ ∀ m, S.endomorphismImage (π m) ≤ S := by
  have p := c.chosen_opposite_step_projectors
  exact ⟨_, p.grade_projector_idempotent, fun _ _ ↦ p.grade_projectors_mul_eq_zero_of_ne,
    p.sum_grade_projectors_eq_one, p.grade_projector_image_eq_step_inf, p.step_eq_iSup_grade_images,
    p.opposite_step_eq_iSup_grade_images, p.is_split_element_iff_step_decomposition⟩
open ValuedFiltration in
theorem exists_common_cell_realization {n n' : M.F} (h : IsOppositeFiltration n n') {δ : ℝ≥0} (hδ : δ ≠ 0) θ R :
    ∃ c : IntegralOppositePair M, c.R = R ∧ c.z = truncateToIntegralFiltration R ((δ⁻¹ • n).translateLevels θ) ∧
      ∀ S, IsSplitElement n n' S → IsSplitElement c.z c.z' S := by
  have hp : 0 < (δ : ℝ) := by positivity
  have hf := is_filtration_reparam_clamped_grade (θ := θ) (R := R) hp
  have hf' : ValuedFiltration.IsAdmissibleReindexing fun a ↦ -clampedGrade δ θ R (-a) := by
    obtain ⟨hm, C, hC⟩ := hf
    exact ⟨fun _ _ h ↦ neg_le_neg (hm (neg_le_neg h)), C, fun a ↦ by simpa using hC (-a)⟩
  have he := clamped_comp_eq_integral_truncate (θ := θ) (R := R) hp n
  exact ⟨⟨_, _, R, h.comp _ hf hf', he ▸ truncate_to_integral_is_bounded R _⟩, rfl, he,
    fun _ ↦ h.is_split_element_comp_reflect _ hf hf'⟩

/-- The product filtration with the shift in each coordinate given by its index. -/
def shiftedFiltrationProduct (z : M.F) q := coordinateFiltrationProduct fun i : Fin q ↦ z.translateLevels (i : ℕ)
/-- The coordinate product of a filtration's steps sampled at consecutive integers across the specified window. -/
def integralStepWindow (z : M.F) R := coordinateProduct fun i : Fin (2 * R) ↦ z.step (R - i)

namespace SaturatedGradedFamily
variable (𝔟 : SaturatedGradedFamily M)
/-- The intersection rank of a jet fiber with the integral step window minus the base contribution, integrated with centering for filtrations. -/
def finiteJetPairing (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) R :=
  RankedSubspaceSystem.subspaceRank (M := M) (𝔟.jetFiber g (2 * R) ⊓ integralStepWindow z R) - R * 𝔟.endomorphismRank
/-- The limiting normalized pairing with shifted jet filtrations, or its centered integral for a filtered family. -/
def asymptoticJetPairing (g : Matrix (Fin 2) (Fin 2) K) z := limUnder atTop fun q : ℕ ↦
  (conePairing (shiftedFiltrationProduct z q) (ValuedFiltration.unitStep (𝔟.jetFiber g q)) - conePairing (shiftedFiltrationProduct (0 : M.F) q) (ValuedFiltration.unitStep (𝔟.jetFiber g q))) / q
def shiftedMeet (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R j : ℕ) : M.Sub Unit :=
  (𝔟.jetFiber g (2 * R + 1) ⊓ coordinateProduct fun i ↦
    z.step (R - i + if (i : ℕ) < j then 1 else 0)).map (tensorFunctional K _ j) ⊔ z.step (R - j + 1)
end SaturatedGradedFamily

/-- Joins the coordinatewise jet evaluation slices cut out by the opposite filtration. -/
def SaturatedGradedFamily.gradedJetEvaluation (𝔟 : SaturatedGradedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (c : IntegralOppositePair M) : M.Sub Unit :=
  ⨆ j : Fin (2 * c.R + 1), 𝔟.shiftedMeet g c.z c.R j ⊓ c.z'.step (j - c.R)

/-- A finite-range left-constant filtration of saturated graded families with bounded degree defect at each level. -/
structure FiniteGradedFamilyFiltration (M : RankedSubspaceSystem.{0} K) where
  step : ℝ → SaturatedGradedFamily M
  fin : (Set.range step).Finite
  deg : ∀ a, (step a).HasBoundedDegreeDefect
  anti : Antitone step
  left : ∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, step s = step a
  low : ∃ a, step a = SaturatedGradedFamily.const ⊤
  high : ∃ a, step a = SaturatedGradedFamily.const ⊥

namespace FiniteGradedFamilyFiltration
variable (c c' : FiniteGradedFamilyFiltration M)
theorem is_filtration_of_monotone_family_image {L} [NormalizedCompleteValuedLattice L] (f : SaturatedGradedFamily M → L) (hf : Monotone f) (ht : f (SaturatedGradedFamily.const ⊤) = ⊤)
    (hb : f (SaturatedGradedFamily.const ⊥) = ⊥) : IsValuedFiltration fun a ↦ f (c.step a) := by
  obtain ⟨a₀, h₀⟩ := c.low
  obtain ⟨a₁, h₁⟩ := c.high
  refine IsValuedFiltration.of_truncation_eq_self (hf.comp_antitone c.anti) (fun a ↦ ?_) ⟨a₀, by simp_all⟩
    ⟨a₁, by simp_all⟩
  obtain ⟨ε, hε, h⟩ := c.left a
  aesop
open SaturatedGradedFamily in
theorem evaluation_fiber_steps_is_filtration (p : K × K) : IsValuedFiltration fun a ↦ (c.step a).evaluationFiber p :=
  c.is_filtration_of_monotone_family_image (evaluationFiber · p) (fun _ _ h ↦ evaluation_fiber_mono h p) (evaluation_fiber_const _ p) (evaluation_fiber_const _ p)
def evaluationFiber (p : K × K) : M.F := (c.evaluation_fiber_steps_is_filtration p).actOnFiltration2
open SaturatedGradedFamily in
theorem jet_fiber_steps_is_filtration g (hg : g.det ≠ 0) q : IsValuedFiltration fun a ↦ (c.step a).jetFiber g q :=
  c.is_filtration_of_monotone_family_image (jetFiber · g q) (fun _ _ h ↦ jet_fiber_mono h g q) (by rw [jet_fiber_const _ hg, coordinate_product_top])
    (by rw [jet_fiber_const _ hg, coordinate_product_bot])
def jetFiber (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) q := (c.jet_fiber_steps_is_filtration g hg q).actOnFiltration2
def degreeDefect := ∫ a, (c.step a).degreeDefect
/-- The limit along the cofinite filter of cone pairings between the two evaluation fiber filtrations. -/
def genericFiberPairing : ℝ := limUnder cofinite fun s : K ↦ conePairing (c.evaluationFiber (s, 1)) (c'.evaluationFiber (s, 1))
/-- The distance obtained from the two generic self-pairings and the generic pairing between the filtrations. -/
def genericFiberDistance := √(c.genericFiberPairing c + c'.genericFiberPairing c' - 2 * c.genericFiberPairing c')
def finiteJetPairing (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) R :=
  ∫ a, ((c.step a).finiteJetPairing g z R - if a < 0 then z.slopeMoment else 0)
def asymptoticJetPairing (g : Matrix (Fin 2) (Fin 2) K) z :=
  ∫ a, ((c.step a).asymptoticJetPairing g z - if a < 0 then z.slopeMoment else 0)
end FiniteGradedFamilyFiltration

/-- A finite collection of distinct projective charts equipped with bounded integral filtrations prescribing local conditions. -/
structure DivisorFiltrationData (M : RankedSubspaceSystem.{0} K) (k : ℕ) where
  g : Fin k → Matrix (Fin 2) (Fin 2) K
  det : ∀ v, (g v).det ≠ 0
  pairwise_distinct_directions : Pairwise fun v w ↦ g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0
  z : Fin k → M.F
  R : Fin k → ℕ
  int : ∀ v, IsBoundedIntegralFiltration (z v) (R v)

namespace DivisorFiltrationData
variable {k} (D : DivisorFiltrationData M k)
/-- The sum of the radii of the local filtration windows. -/
def totalWindowRadius := ∑ v, D.R v
def windowLogLinearForm (v : Fin k) (p : K × K) := D.g v 0 0 * p.1 + D.g v 0 1 * p.2
/-- A coordinate pair is off the divisor when it is nonzero and no specified first row vanishes on it. -/
def IsOffDivisor (p : K × K) : Prop := p ≠ 0 ∧ ∀ v, D.windowLogLinearForm v p ≠ 0
/-- The coefficient subspace cut out by all local filtration conditions in their respective charts. -/
def divisorConstrainedLevel e : M.Sub (Fin e) :=
  ⨅ v, (coordinateProduct fun j : Fin e ↦ (D.z v).step (D.R v - j)).map (homogeneousSubstitutionMatrix (D.g v) e)
/-- The join of the monomial shifts of one constrained level into a specified larger coefficient space. -/
def monomialGeneratedLevel (e e' : ℕ) : M.Sub (Fin e') := ⨆ i : Fin (e' - e + 1), (D.divisorConstrainedLevel e).map (polynomialMulMatrix (X ^ (i : ℕ)) e e')
/-- The product of the first row polynomials raised to twice the corresponding local window radii. -/
def divisorVanishingPolynomial : K[X] := ∏ v, rowLinearPolynomial (D.g v) 0 ^ (2 * D.R v)
/-- The graded family obtained by generating from a constrained level and pulling back by the divisor's vanishing polynomial. -/
def divisorGeneratedFamily (e : ℕ) : GradedSubspaceFamily M := fun e' ↦
  (D.monomialGeneratedLevel (min e (2 * D.totalWindowRadius + 1)) (e' + 2 * D.totalWindowRadius)).pullbackTensorValuation (polynomialMulMatrix D.divisorVanishingPolynomial e' (e' + 2 * D.totalWindowRadius))
def asymptoticSlope e := RankedSubspaceSystem.subspaceRank (D.divisorConstrainedLevel e) - RankedSubspaceSystem.subspaceRank (D.divisorConstrainedLevel (e - 1))
def signedRelRank (a : ℝ) := ((D.totalWindowRadius : ℤ) - ⌈a⌉ + 1).toNat

/-- The sum of the local finite jet pairings of a saturated family minus its degree defect. -/
def familyDivisorDegree (𝔟 : SaturatedGradedFamily M) := ∑ v, 𝔟.finiteJetPairing (D.g v) (D.z v) (D.R v) - 𝔟.degreeDefect
/-- The sum of a filtered family's local jet pairings less its integrated degree defect. -/
def divisorDegree (c : FiniteGradedFamilyFiltration M) := ∑ v, c.finiteJetPairing (D.g v) (D.z v) (D.R v) - c.degreeDefect
end DivisorFiltrationData

section
variable {n : ℕ} {U : Fin n → M.Sub Unit}
  {T : Matrix (Fin n) (Fin n) K}

private theorem map_coordinate_product_le_of_support {m : ℕ} {V : Fin m → M.Sub Unit} {A : Matrix (Fin m) (Fin n) K}
    (h : ∀ i j, A i j ≠ 0 → U j ≤ V i) : (coordinateProduct U).map A ≤ coordinateProduct V := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_coordinate_product_iff _ _).2 fun i ↦ ?_
  rw [show (fun _ : Unit ↦ generated_subspace_action M.W A x i) = ∑ j, A i j • fun _ : Unit ↦ x j by aesop]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases hz : A i j = 0
  · simp [hz]
  exact Submodule.smul_mem _ _ (h i j hz ((mem_coordinate_product_iff _ _).1 hx j))

theorem triangular_map_coordinate_product_le (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) :
    (coordinateProduct U).map T ≤ coordinateProduct U :=
  map_coordinate_product_le_of_support fun i j h ↦ hU (le_of_not_gt (h ∘ hT i j))

end

namespace PolynomialFamilyGeneration
open SubspaceSystem.Sub RankedSubspaceSystem GradedMatrixCalculus

variable {U : ℕ → M.Sub Unit}

/-- The graded family whose level of a given length is the product of that many initial coordinate subspaces. -/
def coordinateProductFamily (U : ℕ → M.Sub Unit) : GradedSubspaceFamily M := fun e ↦ coordinateProduct fun j : Fin e ↦ U j

theorem triangular_map_coordinate_family_le (hU : Monotone U) {e e'} {T : Matrix (Fin e') (Fin e) K}
    (hT : ∀ (i : Fin e') (j : Fin e), (i : ℕ) < j → T i j = 0) : (coordinateProductFamily U e).map T ≤ coordinateProductFamily U e' :=
  map_coordinate_product_le_of_support fun i j h ↦ hU (le_of_not_gt (h ∘ hT i j))

theorem trunc_map_coordinate_product_family_le (hU : Monotone U) (q e : ℕ) : (coordinateProductFamily U e).map (trunc K q e) ≤ coordinateProductFamily U q := 
  triangular_map_coordinate_family_le hU fun _ _ h ↦ by grind [trunc]

theorem coordinate_family_linear_mul_stable (hU : Monotone U) : (coordinateProductFamily U).IsLinearMulStable := fun _ _ _ ↦
  triangular_map_coordinate_family_le hU fun i j h ↦ by grind [linearPolynomialMulMatrix]

theorem coordinate_family_comap_of_beta_ne (hU : Monotone U) α {β} (hβ : β ≠ 0) e :
    (coordinateProductFamily U (e + 1)).pullbackTensorValuation (linearPolynomialMulMatrix α β e) = coordinateProductFamily U e := by
  refine le_antisymm (fun x hx ↦ ?_) (subspace_map_le_iff_le_pullback.1 (coordinate_family_linear_mul_stable hU α β e))
  have h := triangular_map_coordinate_family_le (T := betaScaledLeftInverse α β e) hU
    (fun _ _ hij ↦ by simp [betaScaledLeftInverse, hij.not_ge]) ⟨_, hx, rfl⟩
  rw [generated_action_apply_apply_eq_mul, linear_mul_beta_left_inverse_mul, generated_subspace_action_smul,
    LinearMap.smul_apply, generated_subspace_action_one_apply] at h
  simpa [hβ, smul_smul] using (coordinateProductFamily U e).1.smul_mem (β ^ e)⁻¹ h

theorem coordinate_family_eq_comap_trunc (hU : Monotone U) {q} (hq : U q = ⊤) e :
    coordinateProductFamily U e = (coordinateProductFamily U q).pullbackTensorValuation (trunc K q e) := by
  refine le_antisymm (subspace_map_le_iff_le_pullback.1 (trunc_map_coordinate_product_family_le hU q e)) fun x hx ↦ (mem_coordinate_product_iff _ _).2 fun j ↦ ?_
  by_cases h : (j : ℕ) < q
  · simpa [generated_subspace_action_apply, trunc, Fin.val_inj] using (mem_coordinate_product_iff _ _).1 hx ⟨j, h⟩
  aesop

private theorem matrix_map_eq_comap_inv_of_unit_det {n} {F} (hF : IsUnit F.det) (A : M.Sub (Fin n)) :
    A.map F = A.pullbackTensorValuation F⁻¹ := subspace_map_eq_pullback_inverse (F.mul_nonsing_inv hF) (F.nonsing_inv_mul hF) A

variable {g : Matrix (Fin 2) (Fin 2) K}

/-- The graded family obtained by applying the chart's homogeneous substitution to its coordinate subspaces. -/
def chartTransformedFamily (g : Matrix (Fin 2) (Fin 2) K) (U : ℕ → M.Sub Unit) : GradedSubspaceFamily M := fun e ↦ (coordinateProductFamily U e).map (homogeneousSubstitutionMatrix g e)

theorem chart_family_eq_jet_comap (hg : g.det ≠ 0) (hU : Monotone U) {q} (hq : U q = ⊤) e :
    chartTransformedFamily g U e = (coordinateProductFamily U q).pullbackTensorValuation (jetExtractionMatrix g q e) := by
  dsimp only [chartTransformedFamily]
  rw [matrix_map_eq_comap_inv_of_unit_det (isUnit_iff_ne_zero.2 (homogeneous_substitution_det_ne_zero hg e)), coordinate_family_eq_comap_trunc hU hq e, subspace_pullback_pullback_eq_mul]
  rfl

open Finset in
theorem linear_mul_matrix_mul_substitution (hg : g.det ≠ 0) α β e : linearPolynomialMulMatrix α β e * homogeneousSubstitutionMatrix g e = homogeneousSubstitutionMatrix g (e + 1) *
    linearPolynomialMulMatrix ((α * g 1 1 - β * g 1 0) / g.det) ((g 0 0 * β - g 0 1 * α) / g.det) e := by
  rw [GradedSaturation.substitution_mul_linear_matrix]
  congr 2 <;> field_simp <;> rw [Matrix.det_fin_two] <;> ring

theorem chart_family_linear_mul_stable (hg : g.det ≠ 0) (hU : Monotone U) : (chartTransformedFamily g U).IsLinearMulStable := fun α β e ↦ by
  rw [chartTransformedFamily, chartTransformedFamily, subspace_map_map_eq_mul, linear_mul_matrix_mul_substitution hg, ← subspace_map_map_eq_mul]
  exact subspace_map_mono _ (coordinate_family_linear_mul_stable hU _ _ e)

theorem chart_family_linear_comap_eq (hg : g.det ≠ 0) (hU : Monotone U) {α β} (h : g 0 0 * β - g 0 1 * α ≠ 0) e :
    (chartTransformedFamily g U (e + 1)).pullbackTensorValuation (linearPolynomialMulMatrix α β e) = chartTransformedFamily g U e := by
  have hu := fun n ↦ isUnit_iff_ne_zero.2 (homogeneous_substitution_det_ne_zero hg n)
  dsimp only [chartTransformedFamily]
  rw [matrix_map_eq_comap_inv_of_unit_det (hu _), matrix_map_eq_comap_inv_of_unit_det (hu _), subspace_pullback_pullback_eq_mul,
    ← Matrix.mul_nonsing_inv_cancel_right _ (linearPolynomialMulMatrix α β e) (hu e), linear_mul_matrix_mul_substitution hg, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul_cancel_left _ _ (hu _), ← subspace_pullback_pullback_eq_mul, coordinate_family_comap_of_beta_ne hU _ (div_ne_zero h hg)]

end PolynomialFamilyGeneration
end PolynomialFiltrations

namespace DigitFiltrations
export PolynomialFiltrations (IntegralOppositePair)
end DigitFiltrations
end Shukta
end
end
end
