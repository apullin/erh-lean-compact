module

public import PolynomialFiltration.OppositeProjectors
public import ShuktaDegree.LatticeDegrees
public import PolynomialFiltration.GradedSaturation

/-! Defines integral opposite gradings, finite graded family filtrations, jet pairings, and local filtration data on projective divisors. -/

section
@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone SubspaceSystem SubspaceSystem.Sub
namespace PolynomialFiltrations.OppositeFiltrationGrading
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

def gradedSlice (z z' : M.F) (m : ℤ) (S : M.Sub ι) : M.Sub ι :=
  ((S ⊓ coordinateProduct fun _ ↦ z.step m) ⊔ coordinateProduct fun _ ↦ z.step (m + 1)) ⊓ coordinateProduct fun _ ↦ z'.step (-m)
def gradedTarget (z z' : M.F) (S : M.Sub ι) := ⨆ m : ℤ, gradedSlice z z' m S

variable {z z' : M.F} {R : ℕ} {e : ℤ → M.toSubspaceSystem.admissibleEndomorphismAlgebra}

theorem graded_target_monotone : Monotone (gradedTarget z z' : M.Sub ι → M.Sub ι) := fun _ _ h ↦
  iSup_mono fun _ ↦ inf_le_inf_right _ (sup_le_sup_right (inf_le_inf_right _ h) _)

theorem graded_slice_le_target (m : ℤ) (S : M.Sub ι) : gradedSlice z z' m S ≤ gradedTarget z z' S := le_iSup (gradedSlice z z' · S) m

theorem coordinate_product_unit_const (U : M.Sub Unit) : (coordinateProduct fun _ : Unit ↦ U) = U :=
  ext fun x ↦ (mem_coordinate_product_iff _ x).trans ⟨fun h ↦ h (), fun h _ ↦ h⟩

theorem endomorphism_apply_apply_eq_of_mul {f g k : M.toSubspaceSystem.admissibleEndomorphismAlgebra} (h : f * g = k) w : f.1 (g.1 w) = k.1 w := by
  subst h; rfl

theorem grade_projector_apply_sub m w : (shiftedMeet e m).1 w = (e m).1 w - (e (m + 1)).1 w := rfl

namespace OppositeStepProjectors
variable (c : OppositeStepProjectors z z' R e)
include c

theorem mem_subspace_coordinate_power {m : ℤ} {x : ι → M.W} : x ∈ (coordinateProduct fun _ : ι ↦ z.step m).1 ↔ ∀ i, (e m).1 (x i) = x i := by
  simp only [mem_coordinate_product_iff, ← c.integerMatrixSubspaceImage m, mem_idempotent_image_iff_fixed (c.idem m)]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ h (), fun h _ ↦ h⟩

theorem mem_succ_step_power_iff_fixed {m : ℤ} {x : ι → M.W} :
    x ∈ (coordinateProduct fun _ : ι ↦ z.step (m + 1)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = x i := by
  simpa using c.mem_subspace_coordinate_power (m := m + 1)

theorem mem_opposite_step_power_iff_zero {m : ℤ} {x : ι → M.W} : x ∈ (coordinateProduct fun _ : ι ↦ z'.step (-m)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = 0 := by
  simp only [mem_coordinate_product_iff, ← c.complement_projector_succ_image m, mem_idempotent_image_iff_fixed (c.complement_step_projector_idempotent (m + 1))]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by simpa using h (), fun h _ ↦ by simp [h]⟩

private theorem step_power_eq_projector_image (m : ℤ) : (coordinateProduct fun _ : ι ↦ z.step m) = (⊤ : M.Sub ι).endomorphismImage (e m) :=
  ext fun _ ↦ c.mem_subspace_coordinate_power.trans (mem_idempotent_image_iff_fixed (c.idem m)).symm

omit [Fintype ι] in
theorem sum_grade_projector_apply_eq (x : ι → M.W) : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, (fun i ↦ (shiftedMeet e m).1 (x i)) = x := by
  funext i
  rw [Finset.sum_apply, ← LinearMap.sum_apply, ← AddSubmonoidClass.coe_finsetSum, c.sum_grade_projectors_eq_one]
  rfl

/-- A vector lies in a graded slice exactly when it is the grade projection of a source vector fixed by the corresponding step projector. -/
theorem mem_graded_slice_iff_projector_image {m : ℤ} {S} {x : ι → M.W} : x ∈ (gradedSlice z z' m S).1 ↔
    ∃ s ∈ S.1, (∀ i, (e m).1 (s i) = s i) ∧ (fun i ↦ (shiftedMeet e m).1 (s i)) = x := by
  have idem := endomorphism_apply_apply_eq_of_mul (c.idem (m + 1))
  simp only [gradedSlice, mem_subspace_inf_iff, mem_subspace_sup_iff, c.mem_subspace_coordinate_power, c.mem_succ_step_power_iff_fixed, c.mem_opposite_step_power_iff_zero]
  constructor
  · rintro ⟨⟨s, ⟨hs, fix⟩, d, hd, rfl⟩, kill⟩
    refine ⟨s, hs, fix, funext fun i ↦ ?_⟩
    have := kill i
    rw [Pi.add_apply, map_add, hd i] at this
    rw [grade_projector_apply_sub, fix i, Pi.add_apply, eq_neg_of_add_eq_zero_left this, sub_eq_add_neg, neg_neg]
  · rintro ⟨s, hs, fix, rfl⟩
    exact ⟨⟨s, ⟨hs, fix⟩, fun i ↦ -(e (m + 1)).1 (s i), fun i ↦ by simp [idem],
      funext fun i ↦ by simp [grade_projector_apply_sub, fix, sub_eq_add_neg]⟩, fun i ↦ by simp [grade_projector_apply_sub, fix, idem]⟩

theorem graded_slice_eq_projector_image (m : ℤ) (S : M.Sub ι) : gradedSlice z z' m S = (S ⊓ coordinateProduct fun _ ↦ z.step m).endomorphismImage (shiftedMeet e m) :=
  ext fun _ ↦ c.mem_graded_slice_iff_projector_image.trans (by simp only [Sub.mem_endomorphism_image_iff, mem_subspace_inf_iff, c.mem_subspace_coordinate_power, and_assoc])

theorem mem_graded_target_iff_grade_mem {S : M.Sub ι} {x : ι → M.W} :
    x ∈ (gradedTarget z z' S).1 ↔ ∀ m, (fun i ↦ (shiftedMeet e m).1 (x i)) ∈ (gradedSlice z z' m S).1 := by
  refine ⟨fun hx m ↦
    (iSup_le fun l ↦ ?_ : gradedTarget z z' S ≤ (gradedSlice z z' m S).endomorphismPreimage (shiftedMeet e m)) hx, fun h ↦ ?_⟩
  · intro _ hy
    obtain ⟨s, hs, fix, rfl⟩ := c.mem_graded_slice_iff_projector_image.1 hy
    obtain rfl | hl := eq_or_ne l m
    · exact c.mem_graded_slice_iff_projector_image.2 ⟨s, hs, fix, funext fun i ↦ (endomorphism_apply_apply_eq_of_mul (c.grade_projector_idempotent l) _).symm⟩
    · simp only [Sub.mem_endomorphism_preimage_iff, endomorphism_apply_apply_eq_of_mul (c.grade_projectors_mul_eq_zero_of_ne hl.symm)]
      exact zero_mem _
  · rw [← c.sum_grade_projector_apply_eq x]
    exact (gradedTarget z z' S).1.sum_mem fun m _ ↦ graded_slice_le_target m S (h m)

theorem graded_slice_graded_target (m : ℤ) (S : M.Sub ι) : gradedSlice z z' m (gradedTarget z z' S) = gradedSlice z z' m S := by
  refine ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩ <;> obtain ⟨s, hs, fix, rfl⟩ := c.mem_graded_slice_iff_projector_image.1 hx
  · exact c.mem_graded_target_iff_grade_mem.1 hs m
  · exact c.mem_graded_slice_iff_projector_image.2 ⟨_, graded_slice_le_target m S hx, fun i ↦ endomorphism_apply_apply_eq_of_mul (c.projector_mul_grade_eq_of_le le_rfl) _,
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
    exact ⟨⟨hs, fix'⟩, fun i ↦ (fix' i).trans (fix i).symm⟩
  rw [c.graded_slice_eq_projector_image, ← ker]
  exact rank_eq_endomorphism_image_add_kernel _ _

open RankedSubspaceSystem in
theorem sum_graded_slice_ranks_eq_rank (m : ℤ) (S : M.Sub ι) :
    subspaceRank (M := M) (gradedTarget z z' S ⊓ coordinateProduct fun _ ↦ z.step m) = subspaceRank (M := M) (S ⊓ coordinateProduct fun _ ↦ z.step m) := by
  have zero : ∀ (T : M.Sub ι) (n : ℤ), (R : ℤ) < n → subspaceRank (M := M) (T ⊓ coordinateProduct fun _ ↦ z.step n) = 0 :=
    fun T n h ↦ by rw [integral_step_eq_bot_of_lt c.int h, coordinate_product_bot, inf_bot_eq, subspace_rank_bot]
  obtain h | h := lt_or_ge (R : ℤ) m
  · rw [zero _ _ h, zero _ _ h]
  induction m, h using Int.leInductionDown with
  | base =>
    rw [c.graded_slice_rank_eq_rank_difference _ (gradedTarget z z' S), c.graded_slice_rank_eq_rank_difference _ S, c.graded_slice_graded_target, zero _ _ (lt_add_one _),
      zero _ _ (lt_add_one _)]
  | pred n _ ih => rw [c.graded_slice_rank_eq_rank_difference _ (gradedTarget z z' S), c.graded_slice_rank_eq_rank_difference _ S, c.graded_slice_graded_target, sub_add_cancel, ih]

theorem preserves_subspace_rank (S : M.Sub ι) : RankedSubspaceSystem.subspaceRank (gradedTarget z z' S) = RankedSubspaceSystem.subspaceRank S := by
  have := c.sum_graded_slice_ranks_eq_rank (-R) S
  rwa [integral_step_eq_top_of_le c.int le_rfl, coordinate_product_top, inf_top_eq, inf_top_eq] at this

theorem image_top_eq_top : gradedTarget z z' (⊤ : M.Sub ι) = ⊤ := RankedSubspaceSystem.eq_of_le_of_rank_ge le_top (c.preserves_subspace_rank ⊤).ge

theorem morphism_image_bot : gradedTarget z z' (⊥ : M.Sub ι) = ⊥ := (RankedSubspaceSystem.eq_of_le_of_rank_ge bot_le (c.preserves_subspace_rank ⊥).le).symm

open Sub in
theorem map_graded_target_le (t : Matrix κ ι K) (A : M.Sub ι) : (gradedTarget z z' A).map t ≤ gradedTarget z z' (A.map t) := by
  rw [gradedTarget, gradedTarget, RankedSubspaceSystem.matrix_map_iSup]
  refine iSup_mono fun m ↦ ?_
  rw [c.graded_slice_eq_projector_image, c.graded_slice_eq_projector_image, ← endomorphism_image_matrix_map_comm]
  refine endomorphism_image_mono _ ((matrix_map_inf_le _ _ _).trans (inf_le_inf_left _ ?_))
  rw [c.step_power_eq_projector_image, c.step_power_eq_projector_image, ← endomorphism_image_matrix_map_comm]
  exact endomorphism_image_mono _ le_top

theorem graded_target_comap_le (t : Matrix κ ι K) (B : M.Sub κ) : gradedTarget z z' (B.pullbackTensorValuation t) ≤ (gradedTarget z z' B).pullbackTensorValuation t :=
  subspace_map_le_iff_le_pullback.1 ((c.map_graded_target_le t _).trans (graded_target_monotone (subspace_map_le_iff_le_pullback.2 le_rfl)))

theorem direct_sum_clamp_eq_clamp_direct_sum (m : ℤ) (A : M.Sub ι) (B : M.Sub κ) :
    gradedSlice z z' m (A.degree_direct_sum_of_generated B) = (gradedSlice z z' m A).degree_direct_sum_of_generated (gradedSlice z z' m B) := by
  refine ext fun x ↦ ?_
  simp only [c.mem_graded_slice_iff_projector_image, Sub.mem_subspace_direct_sum]
  constructor
  · rintro ⟨s, ⟨ha, hb⟩, fix, rfl⟩
    exact ⟨⟨_, ha, fun _ ↦ fix _, rfl⟩, _, hb, fun _ ↦ fix _, rfl⟩
  · rintro ⟨⟨a, ha, fa, hExpLogEquality⟩, b, hb, fb, hSecondWitness⟩
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, fun j ↦ ?_, funext fun j ↦ ?_⟩ <;> rcases j with i | k
    exacts [fa i, fb k, congrFun hExpLogEquality i, congrFun hSecondWitness k]

theorem image_direct_sum_eq (A : M.Sub ι) (B : M.Sub κ) : gradedTarget z z' (A.degree_direct_sum_of_generated B) = (gradedTarget z z' A).degree_direct_sum_of_generated (gradedTarget z z' B) :=
  ext fun _ ↦ by simp only [c.mem_graded_target_iff_grade_mem, c.direct_sum_clamp_eq_clamp_direct_sum, Sub.mem_subspace_direct_sum, forall_and]

theorem graded_target_compatible (S : M.Sub Unit) : ValuedFiltration.IsSplitElement z z' (gradedTarget z z' S) :=
  (c.is_split_element_iff_step_decomposition _).2 fun m ↦ Sub.endomorphism_image_le_iff.2 fun _ hx ↦ graded_slice_le_target m S (c.mem_graded_target_iff_grade_mem.1 hx m)

theorem graded_target_eq_of_compatible {S : M.Sub Unit} (h : ValuedFiltration.IsSplitElement z z' S) : gradedTarget z z' S = S := by
  refine RankedSubspaceSystem.eq_of_le_of_rank_ge (iSup_le fun m ↦ ?_) (c.preserves_subspace_rank S).ge
  rw [c.graded_slice_eq_projector_image]
  exact (Sub.endomorphism_image_mono _ inf_le_left).trans ((c.is_split_element_iff_step_decomposition S).1 h m)

theorem rank_graded_target_inf_step (S : M.Sub Unit) (b : ℝ) :
    RankedSubspaceSystem.subspaceRank (M := M) (gradedTarget z z' S ⊓ z.step b) = RankedSubspaceSystem.subspaceRank (M := M) (S ⊓ z.step b) := by
  have := c.sum_graded_slice_ranks_eq_rank ⌈b⌉ S
  rwa [coordinate_product_unit_const, ← c.int.1 b] at this
end OppositeStepProjectors

end PolynomialFiltrations.OppositeFiltrationGrading
open MetricCone
namespace PolynomialFiltrations.OppositeFiltrationGrading
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

/-- Rescales and translates a real parameter, clips it to the prescribed interval, and rounds down to an integer. -/
def clampedGrade (δ θ : ℝ) (R : ℕ) (a : ℝ) : ℝ := (⌊max (-R : ℝ) (min R (a / δ + θ))⌋ : ℤ)

variable {δ θ : ℝ} {R : ℕ}

theorem le_clamped_grade_iff (hδ : 0 < δ) {m : ℤ} {a} : m ≤ clampedGrade δ θ R a ↔ m ≤ -(R : ℤ) ∨ (m ≤ R ∧ (m - θ) * δ ≤ a) := by
  rw [clampedGrade, Int.cast_le, Int.le_floor, le_max_iff, le_min_iff, ← sub_le_iff_le_add, le_div_iff₀ hδ]
  norm_cast

theorem clamped_grade_monotone (hδ : 0 < δ) : Monotone (clampedGrade δ θ R) := fun a b h ↦
  Int.cast_le.2 (Int.floor_mono (max_le_max le_rfl (min_le_min le_rfl (by gcongr))))

theorem abs_clamped_grade_le_radius (a : ℝ) : |clampedGrade δ θ R a| ≤ R := by
  rw [clampedGrade, abs_le]
  exact ⟨by exact_mod_cast Int.le_floor.2 (by push_cast; exact le_max_left _ _),
    (Int.floor_le _).trans (max_le (by simp) (min_le_left _ _))⟩

private theorem radius_le_mul_one_add_abs a : (R : ℝ) ≤ R * (1 + |a|) :=
  le_mul_of_one_le_right R.cast_nonneg (by linarith [abs_nonneg a])

theorem is_filtration_reparam_clamped_grade (hδ : 0 < δ) : ValuedFiltration.IsAdmissibleReindexing (clampedGrade δ θ R) :=
  ⟨clamped_grade_monotone hδ, R, fun a ↦ (abs_clamped_grade_le_radius a).trans (radius_le_mul_one_add_abs a)⟩

theorem is_filtration_reparam_dual_grade (hδ : 0 < δ) : ValuedFiltration.IsAdmissibleReindexing fun a ↦ -clampedGrade δ θ R (-a) :=
  ⟨((clamped_grade_monotone hδ).comp_antitone monotone_id.neg).neg, R,
    fun a ↦ by rw [abs_neg]; exact (abs_clamped_grade_le_radius _).trans (radius_le_mul_one_add_abs a)⟩

/-- Reparameterizing by the clamped grade agrees with scaling, translating, and taking the bounded integral truncation. -/
theorem clamped_comp_eq_integral_truncate {δ : ℝ≥0} hδ (n : M.F) :
    ValuedFiltration.comp (clampedGrade δ θ R) (is_filtration_reparam_clamped_grade hδ) n = truncateToIntegralFiltration R ((δ⁻¹ • n).translateLevels θ) := by
  refine ValuedFiltration.ext (funext fun a ↦ ?_)
  have key b : a ≤ clampedGrade δ θ R b ↔ _ := Int.ceil_le.symm.trans (Int.cast_le.symm.trans (le_clamped_grade_iff hδ))
  simp [ValuedFiltration.step_comp_eq_threshold_sup, truncateToIntegralFiltration, ValuedFiltration.step_discretize_levels, ValuedFiltration.step_truncate_range, ValuedFiltration.step_translate_levels,
    ValuedFiltration.smul_filtration_step (inv_ne_zero (NNReal.coe_pos.1 hδ).ne'), div_inv_eq_mul]
  norm_cast
  split_ifs with h₁ h₂
  · exact top_le_iff.1 (n.top.symm.le.trans (iSup_le fun b ↦
      le_biSup n.step ((key b).2 (.inl h₁))))
  · exact le_antisymm (iSup₂_le fun b hb ↦ n.anti (((key b).1 hb).resolve_left h₁).2)
      (le_biSup n.step ((key ((⌈a⌉ - θ) * δ)).2 (.inr ⟨h₂, le_rfl⟩)))
  · exact iSup₂_eq_bot.2 fun b hb ↦ (h₂ (((key b).1 hb).resolve_left h₁).1).elim

theorem dual_clamped_filtration_step (hδ : 0 < δ) (n' : M.F) {m : ℤ} (low : -(R : ℤ) < m) (high : m ≤ R) :
    (ValuedFiltration.comp _ (is_filtration_reparam_dual_grade (θ := θ) (R := R) hδ) n').step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  refine iSup_congr fun b ↦ iSup_congr_Prop ?_ fun _ ↦ rfl
  obtain ⟨k, hk⟩ : ∃ k : ℤ, clampedGrade δ θ R (-b) = k := ⟨_, rfl⟩
  have h := le_clamped_grade_iff (θ := θ) (R := R) hδ (m := m) (a := -b)
  rw [or_iff_right (by omega), and_iff_right high] at h
  simp only [Set.mem_ofPred_eq, gt_iff_lt]
  rw [neg_lt, ← not_le, ← h, not_le, hk]
  norm_cast
  omega

end PolynomialFiltrations.OppositeFiltrationGrading
end Shukta
end
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace PolynomialFiltrations
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

/-- A pair of opposite filtrations with a common bound for their integer steps. -/
structure IntegralOppositePair (M : RankedSubspaceSystem.{0} K) where
  z : M.F
  z' : M.F
  R : ℕ
  opposite_pairs : ValuedFiltration.IsOppositeFiltration z z'
  int : IsBoundedIntegralFiltration z R
namespace IntegralOppositePair
variable (c : IntegralOppositePair M)
open OppositeFiltrationGrading in
private theorem chosen_opposite_step_projectors : OppositeStepProjectors c.z c.z' c.R (exists_opposite_step_projectors c.opposite_pairs c.int).choose :=
  (exists_opposite_step_projectors c.opposite_pairs c.int).choose_spec
theorem second_filtration_is_integral : IsBoundedIntegralFiltration c.z' c.R := OppositeFiltrationGrading.opposite_is_bounded_integral c.opposite_pairs c.int
theorem smul_box_eq_zero_of_box_eq_zero (n : ℕ) : ValuedFiltration.IsOppositeFiltration ((n : ℝ≥0) • c.z) ((n : ℝ≥0) • c.z') := c.opposite_pairs.smul n
def smul (n : ℕ) : IntegralOppositePair M := ⟨(n : ℝ≥0) • c.z, (n : ℝ≥0) • c.z', n * c.R, c.smul_box_eq_zero_of_box_eq_zero n, c.int.smul n⟩
/-- Joins the graded slices of a subspace relative to the two opposite filtrations. -/
def localAssociatedGradedSubspace ι [Fintype ι] (S : M.Sub ι) : M.Sub ι :=
  ⨆ m : ℤ, ((S ⊓ coordinateProduct fun _ ↦ c.z.step m) ⊔ coordinateProduct fun _ ↦ c.z.step (m + 1)) ⊓ coordinateProduct fun _ ↦ c.z'.step (-m)
theorem associated_graded_monotone (ι : Type) [Fintype ι] : Monotone (c.localAssociatedGradedSubspace ι) := fun _ _ h ↦ OppositeFiltrationGrading.graded_target_monotone h
theorem associated_graded_rank_eq (ι : Type) [Fintype ι] (S : M.Sub ι) : RankedSubspaceSystem.subspaceRank (c.localAssociatedGradedSubspace ι S) = RankedSubspaceSystem.subspaceRank S := c.chosen_opposite_step_projectors.preserves_subspace_rank S
theorem associated_graded_top (ι : Type) [Fintype ι] : c.localAssociatedGradedSubspace ι ⊤ = ⊤ := c.chosen_opposite_step_projectors.image_top_eq_top
theorem associated_graded_bot (ι : Type) [Fintype ι] : c.localAssociatedGradedSubspace ι ⊥ = ⊥ := c.chosen_opposite_step_projectors.morphism_image_bot
theorem associated_graded_map_le {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : M.Sub ι) :
    (c.localAssociatedGradedSubspace ι A).map t ≤ c.localAssociatedGradedSubspace κ (A.map t) := c.chosen_opposite_step_projectors.map_graded_target_le t A
theorem associated_graded_comap_le {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (B : M.Sub κ) :
    c.localAssociatedGradedSubspace ι (B.pullbackTensorValuation t) ≤ (c.localAssociatedGradedSubspace κ B).pullbackTensorValuation t := c.chosen_opposite_step_projectors.graded_target_comap_le t B
theorem associated_graded_direct_sum {ι κ : Type} [Fintype ι] [Fintype κ] A B :
    c.localAssociatedGradedSubspace (ι ⊕ κ) (A.degree_direct_sum_of_generated B) = (c.localAssociatedGradedSubspace ι A).degree_direct_sum_of_generated (c.localAssociatedGradedSubspace κ B) := c.chosen_opposite_step_projectors.image_direct_sum_eq A B
def inducedRankedMorphism : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M where
  gradedTarget ι _ := ⟨c.localAssociatedGradedSubspace ι, c.associated_graded_monotone ι⟩
  preserves_subspace_rank ι _ := c.associated_graded_rank_eq ι
  image_top_eq_top ι _ := c.associated_graded_top ι
  map_le := c.associated_graded_map_le
  le_comap := c.associated_graded_comap_le
  image_direct_sum_eq := c.associated_graded_direct_sum
theorem associated_graded_compatible (S : M.Sub Unit) : ValuedFiltration.IsSplitElement c.z c.z' (c.localAssociatedGradedSubspace Unit S) := c.chosen_opposite_step_projectors.graded_target_compatible S
theorem associated_graded_eq_of_compatible {S} (h : ValuedFiltration.IsSplitElement c.z c.z' S) : c.localAssociatedGradedSubspace Unit S = S := c.chosen_opposite_step_projectors.graded_target_eq_of_compatible h
open ValuedFiltration OppositeFiltrationGrading in
theorem cone_pairing_associated_graded_eq (x : M.F) : conePairing (c.inducedRankedMorphism.actOnFiltration2 x) c.z = conePairing x c.z := by
  have key : ∀ S : M.Sub Unit, conePairing (unitStep (gradedTarget c.z c.z' S)) c.z = conePairing (unitStep S) c.z :=
      fun S ↦ by
    have h₁ := c.int.pairing_step_eq_sum_inf_rank (gradedTarget c.z c.z' S)
    rw [c.chosen_opposite_step_projectors.preserves_subspace_rank, Finset.sum_congr rfl fun i _ ↦ c.chosen_opposite_step_projectors.rank_graded_target_inf_step S _] at h₁
    linarith [c.int.pairing_step_eq_sum_inf_rank S]
  rw [pairing_eq_integral_centered_step, pairing_eq_integral_centered_step]
  simp only [show ∀ a, (c.inducedRankedMorphism.actOnFiltration2 x).step a = gradedTarget c.z c.z' (x.step a) from fun _ ↦ rfl,
    key]
end IntegralOppositePair

open SubspaceSystem in
theorem IntegralOppositePair.exists_idempotent_of_opposite_steps (c : IntegralOppositePair M) : ∃ π : ℤ → M.toSubspaceSystem.admissibleEndomorphismAlgebra, (∀ m, π m * π m = π m) ∧
    (∀ m m', m ≠ m' → π m * π m' = 0) ∧ ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1 ∧
    (∀ m, Sub.endomorphismImage (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) ∧
    (∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.endomorphismImage (π i) ⊤) ∧ (∀ m : ℤ, c.z'.step (-m) = ⨆ i ≤ m, Sub.endomorphismImage (π i) ⊤) ∧
    ∀ S : M.Sub Unit, ValuedFiltration.IsSplitElement c.z c.z' S ↔ ∀ m, S.endomorphismImage (π m) ≤ S :=
  ⟨OppositeFiltrationGrading.shiftedMeet _, c.chosen_opposite_step_projectors.grade_projector_idempotent, fun _ _ h ↦ c.chosen_opposite_step_projectors.grade_projectors_mul_eq_zero_of_ne h, c.chosen_opposite_step_projectors.sum_grade_projectors_eq_one,
    c.chosen_opposite_step_projectors.grade_projector_image_eq_step_inf, c.chosen_opposite_step_projectors.step_eq_iSup_grade_images, c.chosen_opposite_step_projectors.opposite_step_eq_iSup_grade_images, c.chosen_opposite_step_projectors.is_split_element_iff_step_decomposition⟩
open OppositeFiltrationGrading ValuedFiltration in
/-- An opposite pair admits an integral approximation that preserves compatibility and has the stated opposite steps inside the truncation radius. -/
theorem exists_integral_opposite_with_steps {n n' : M.F} (h : IsOppositeFiltration n n') {δ : ℝ≥0} (hδ : δ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c : IntegralOppositePair M, c.R = R ∧ c.z = truncateToIntegralFiltration R ((δ⁻¹ • n).translateLevels θ) ∧
      (∀ S, IsSplitElement n n' S → IsSplitElement c.z c.z' S) ∧
      ∀ m : ℤ, -(R : ℤ) < m → m ≤ R → c.z'.step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  have base_error_le_comparison_error := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hδ)
  have hφ := is_filtration_reparam_clamped_grade (θ := θ) (R := R) base_error_le_comparison_error
  have hφ' := is_filtration_reparam_dual_grade (θ := θ) (R := R) base_error_le_comparison_error
  rw [← clamped_comp_eq_integral_truncate base_error_le_comparison_error n]
  have int : IsBoundedIntegralFiltration (comp _ hφ n) R := clamped_comp_eq_integral_truncate base_error_le_comparison_error n ▸ truncate_to_integral_is_bounded R _
  exact ⟨⟨_, _, R, h.comp _ hφ hφ', int⟩, rfl, rfl, fun S hS ↦ h.is_split_element_comp_reflect _ hφ hφ' hS,
    fun m lo hi ↦ dual_clamped_filtration_step base_error_le_comparison_error n' lo hi⟩
open ValuedFiltration in
theorem exists_common_cell_realization {n n' : M.F} (h : IsOppositeFiltration n n') {δ : ℝ≥0} (hδ : δ ≠ 0) θ R :
    ∃ c : IntegralOppositePair M, c.R = R ∧ c.z = truncateToIntegralFiltration R ((δ⁻¹ • n).translateLevels θ) ∧
      ∀ S, IsSplitElement n n' S → IsSplitElement c.z c.z' S :=
  (exists_integral_opposite_with_steps h hδ θ R).imp fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩
end PolynomialFiltrations
namespace DigitFiltrations
export PolynomialFiltrations (IntegralOppositePair)
end DigitFiltrations
namespace PolynomialFiltrations
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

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
  (𝔟.jetFiber g (2 * R + 1) ⊓ coordinateProduct fun i : Fin (2 * R + 1) ↦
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
  refine IsValuedFiltration.of_truncation_eq_self (hf.comp_antitone c.anti) (fun a ↦ ?_) ⟨a₀, by simp only [h₀, ht]⟩
    ⟨a₁, by simp only [h₁, hb]⟩
  obtain ⟨ε, hε, h⟩ := c.left a
  exact ⟨ε, hε, fun s hs ↦ congrArg f (h s hs)⟩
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
end PolynomialFiltrations
end Shukta
end
namespace Shukta.PolynomialFiltrations
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {n : ℕ} {U : Fin n → M.Sub Unit}
  {T : Matrix (Fin n) (Fin n) K}

private theorem matrix_action_coord_as_sum (x : Fin n → M.W) (i : Fin n) :
    (fun _ : Unit ↦ generated_subspace_action M.W T x i) = ∑ j, T i j • fun _ : Unit ↦ x j := by
  ext; simp [generated_subspace_action_apply, Finset.sum_apply]

theorem triangular_map_coordinate_product_le (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) :
    (coordinateProduct U).map T ≤ coordinateProduct U := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_coordinate_product_iff U _).2 fun i ↦ ?_
  rw [matrix_action_coord_as_sum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rcases le_or_gt j i with hj | hj
  · exact Submodule.smul_mem _ _ (hU hj ((mem_coordinate_product_iff U x).1 hx j))
  · rw [hT i j hj, zero_smul]; exact Submodule.zero_mem _

theorem triangular_comap_coordinate_product (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) (hd : ∀ i, T i i ≠ 0) :
    (coordinateProduct U).pullbackTensorValuation T = coordinateProduct U := by
  refine le_antisymm (fun x hx ↦ (mem_coordinate_product_iff U x).2 fun i ↦ ?_)
    fun x hx ↦ triangular_map_coordinate_product_le hU hT ⟨x, hx, rfl⟩
  have hy := (mem_coordinate_product_iff U _).1 hx
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    have hi := hy i
    rw [matrix_action_coord_as_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hi
    have hr : ∑ j ∈ Finset.univ.erase i, T i j • (fun _ : Unit ↦ x j) ∈ (U i).1 := by
      refine Submodule.sum_mem _ fun j hj ↦ ?_
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
      · exact Submodule.smul_mem _ _ (hU h.le (ih j h))
      · rw [hT i j h, zero_smul]; exact Submodule.zero_mem _
    have hs := (Submodule.add_mem_iff_left _ hr).1 hi
    simpa [smul_smul, hd i] using Submodule.smul_mem _ (T i i)⁻¹ hs

end Shukta.PolynomialFiltrations
open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace Shukta
namespace PolynomialFiltrations
namespace PolynomialFamilyGeneration
open SubspaceSystem.Sub RankedSubspaceSystem GradedMatrixCalculus
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

variable {U : ℕ → M.Sub Unit}

/-- The graded family whose level of a given length is the product of that many initial coordinate subspaces. -/
def coordinateProductFamily (U : ℕ → M.Sub Unit) : GradedSubspaceFamily M := fun e ↦ coordinateProduct fun j : Fin e ↦ U j

theorem triangular_map_coordinate_family_le (hU : Monotone U) {e e'} {T : Matrix (Fin e') (Fin e) K}
    (hT : ∀ (i : Fin e') (j : Fin e), (i : ℕ) < j → T i j = 0) : (coordinateProductFamily U e).map T ≤ coordinateProductFamily U e' := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_coordinate_product_iff _ _).2 fun i ↦ ?_
  rw [show (fun _ : Unit ↦ generated_subspace_action M.W T x i) = ∑ j, T i j • fun _ : Unit ↦ x j by funext; simp [generated_subspace_action]]
  refine Submodule.sum_mem _ fun j _ ↦ (lt_or_ge (i : ℕ) j).elim (fun h ↦ by simp [hT i j h]) fun h ↦ ?_
  exact Submodule.smul_mem _ _ (hU h ((mem_coordinate_product_iff _ x).1 hx j))

theorem trunc_map_coordinate_product_family_le (hU : Monotone U) (q e : ℕ) : (coordinateProductFamily U e).map (trunc K q e) ≤ coordinateProductFamily U q := 
  triangular_map_coordinate_family_le hU fun _ _ h ↦ by simp [trunc, h.ne]

theorem coordinate_family_linear_mul_stable (hU : Monotone U) : (coordinateProductFamily U).IsLinearMulStable := fun _ _ _ ↦
  triangular_map_coordinate_family_le hU fun i j h ↦ by simp [linearPolynomialMulMatrix, h.ne, show (i : ℕ) ≠ j + 1 by omega]

theorem coordinate_family_comap_of_beta_ne (hU : Monotone U) α {β} (hβ : β ≠ 0) e :
    (coordinateProductFamily U (e + 1)).pullbackTensorValuation (linearPolynomialMulMatrix α β e) = coordinateProductFamily U e := by
  refine le_antisymm (fun x hx ↦ ?_) (subspace_map_le_iff_le_pullback.1 (coordinate_family_linear_mul_stable hU α β e))
  refine (triangular_comap_coordinate_product (T := .of fun i j : Fin e ↦ linearPolynomialMulMatrix α β e i.castSucc j) (fun _ _ h ↦ hU h)
    (fun i j h ↦ by simp [linearPolynomialMulMatrix, Fin.val_ne_of_ne h.ne, show (i : ℕ) ≠ j + 1 by omega])
      fun i ↦ by simp [linearPolynomialMulMatrix, hβ]).le <| (mem_coordinate_product_iff _ _).2 fun i ↦ (mem_coordinate_product_iff _ _).1 hx i.castSucc

theorem coordinate_family_eq_comap_trunc (hU : Monotone U) {q} (hq : U q = ⊤) e :
    coordinateProductFamily U e = (coordinateProductFamily U q).pullbackTensorValuation (trunc K q e) := by
  refine le_antisymm (subspace_map_le_iff_le_pullback.1 (trunc_map_coordinate_product_family_le hU q e)) fun x hx ↦ (mem_coordinate_product_iff _ _).2 fun j ↦ ?_
  by_cases h : (j : ℕ) < q
  · simpa [generated_subspace_action_apply, trunc, Fin.val_inj] using (mem_coordinate_product_iff _ _).1 hx ⟨j, h⟩
  · simp [top_le_iff.1 (hq ▸ hU (not_lt.1 h))]

private theorem matrix_map_eq_comap_inv_of_unit_det {n} {F} (hF : IsUnit F.det) (A : M.Sub (Fin n)) :
    A.map F = A.pullbackTensorValuation F⁻¹ := subspace_map_eq_pullback_inverse (F.mul_nonsing_inv hF) (F.nonsing_inv_mul hF) A

variable {g : Matrix (Fin 2) (Fin 2) K}

/-- The graded family obtained by applying the chart's homogeneous substitution to its coordinate subspaces. -/
def chartTransformedFamily (g : Matrix (Fin 2) (Fin 2) K) (U : ℕ → M.Sub Unit) : GradedSubspaceFamily M := fun e ↦ (coordinateProductFamily U e).map (homogeneousSubstitutionMatrix g e)

theorem chart_family_eq_jet_comap (hg : g.det ≠ 0) (hU : Monotone U) {q} (hq : U q = ⊤) e :
    chartTransformedFamily g U e = (coordinateProductFamily U q).pullbackTensorValuation (jetExtractionMatrix g q e) := by
  dsimp only [chartTransformedFamily]
  rw [matrix_map_eq_comap_inv_of_unit_det (isUnit_iff_ne_zero.2 (homogeneous_substitution_det_ne_zero hg e)), coordinate_family_eq_comap_trunc hU hq e, subspace_pullback_pullback_eq_mul]; rfl

open Finset in
theorem linear_mul_matrix_mul_substitution (hg : g.det ≠ 0) α β e : linearPolynomialMulMatrix α β e * homogeneousSubstitutionMatrix g e = homogeneousSubstitutionMatrix g (e + 1) *
    linearPolynomialMulMatrix ((α * g 1 1 - β * g 1 0) / g.det) ((g 0 0 * β - g 0 1 * α) / g.det) e := by
  set a := (α * g 1 1 - β * g 1 0) / g.det
  set b := (g 0 0 * β - g 0 1 * α) / g.det
  have hL : C α * X + C β = rowLinearPolynomial g 0 * C a + rowLinearPolynomial g 1 * C b := by
    obtain ⟨h1, h2⟩ : a * g 0 0 + b * g 1 0 = α ∧ a * g 0 1 + b * g 1 1 = β := by
      constructor <;> (simp only [a, b]; field_simp; rw [Matrix.det_fin_two]; ring)
    rw [← h1, ← h2]
    simp only [rowLinearPolynomial, map_add, map_mul]
    ring
  ext i j
  rw [linear_mul_matrix_eq_polynomial_mul, show homogeneousSubstitutionMatrix g e = componentwiseSubmodule _ e from rfl, polynomial_mul_matrix_mul_coeff_columns _ (nat_degree_row_basis_lt g)]
  have hm (k : Fin (e + 1)) : linearPolynomialMulMatrix a b e k j = (if k = j.succ then a else 0) + if k = j.castSucc then b else 0 := by
    simp [linearPolynomialMulMatrix, Fin.ext_iff]
  simp only [Matrix.mul_apply, hm, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq',
    mem_univ, ite_true, componentwiseSubmodule, homogeneousSubstitutionMatrix]
  rw [← coeff_mul_C, ← coeff_mul_C, ← coeff_add, Fin.val_succ, Fin.val_castSucc,
    show e + 1 - 1 - (j + 1 : ℕ) = e - 1 - j by omega, show e + 1 - 1 - (j : ℕ) = e - 1 - j + 1 by omega, hL]
  ring_nf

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
end Shukta
end
end
end
