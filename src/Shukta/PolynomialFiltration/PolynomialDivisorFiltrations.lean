module

public import Shukta.PolynomialFiltration.GradedSaturationPullbacks

/-! Constructs saturated polynomial filtrations from divisor constraints using coefficient pullbacks and opposite projectors, and proves asymptotic jet pairing formulas and Frobenius scaling. -/

section
@[expose] public section

open MeasureTheory
noncomputable section
namespace Shukta
open SubspaceSystem SubspaceSystem.Sub
namespace PolynomialFiltrations.OppositeFiltrationGrading
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {z z' : M.F} {R : ℕ}

theorem integral_step_eq_top_of_le (hz : IsBoundedIntegralFiltration z R) {m : ℤ} (hm : m ≤ -R) : z.step m = ⊤ :=
  top_unique (hz.2.1 ▸ z.anti (by exact_mod_cast hm))

theorem integral_step_eq_bot_of_lt (hz : IsBoundedIntegralFiltration z R) {m} (hm : (R : ℤ) < m) : z.step m = ⊥ :=
  le_bot_iff.1 (hz.2.2 ▸ z.anti (by exact_mod_cast hm))

/-- A family of idempotents whose images and complementary images realize the corresponding integer steps of an opposite filtration pair. -/
structure OppositeStepProjectors (z z' : M.F) (R : ℕ) (e : ℤ → M.toSubspaceSystem.admissibleEndomorphismAlgebra) : Prop where
  opposite_pairs : ValuedFiltration.IsOppositeFiltration z z'
  int : IsBoundedIntegralFiltration z R
  idem : ∀ m, e m * e m = e m
  integerMatrixSubspaceImage : ∀ m : ℤ, endomorphismImage (e m) ⊤ = z.step m
  ker : ∀ m : ℤ, endomorphismImage (1 - e m) ⊤ = z'.step (1 - m : ℤ)

section
variable (h : ValuedFiltration.IsOppositeFiltration z z') (hz : IsBoundedIntegralFiltration z R)
include h hz

theorem opposite_steps_is_compl (a : ℝ) : IsCompl (z'.step a) (z.step (1 - ⌈a⌉ : ℤ)) := by
  convert h.symm.isCompl_step_sup_opposite_strict a
  exact le_antisymm (le_iSup₂_of_le _ (by simp; linarith [Int.ceil_lt_add_one a]) le_rfl) (iSup₂_le fun b hb ↦ (hz.1 b).trans_le (z.anti (Int.cast_le.2 (Int.le_ceil_iff.2 (by push_cast; linarith [Int.le_ceil a, hb.out])))))

theorem opposite_is_bounded_integral : IsBoundedIntegralFiltration z' R :=
  ⟨fun a ↦ (eq_of_le_of_inf_le_of_le_sup (z'.anti (Int.le_ceil a)) ((opposite_steps_is_compl h hz a).inf_eq_bot.trans_le bot_le) (le_top.trans_eq (by simpa using (opposite_steps_is_compl h hz ⌈a⌉).sup_eq_top.symm))).symm, by simpa [hz.2.2, Int.ceil_neg, add_comm] using (opposite_steps_is_compl h hz (-R)).sup_eq_top, by simpa [hz.2.1] using (opposite_steps_is_compl h hz (R + 1)).inf_eq_bot⟩

/-- A bounded integral filtration and an opposite filtration admit step projectors onto their complementary subspaces. -/
theorem exists_opposite_step_projectors : ∃ e, OppositeStepProjectors z z' R e := by
  choose e he he' he'' using fun m ↦ exists_idempotent_of_isCompl (opposite_steps_is_compl h hz (1 - m : ℤ)).symm
  exact ⟨e, h, hz, he, by simpa using he', he''⟩

end
def shiftedMeet (e : ℤ → M.toSubspaceSystem.admissibleEndomorphismAlgebra) m := e m - e (m + 1)

open Finset in
private theorem sum_projector_diffs_telescopes (e : ℤ → M.toSubspaceSystem.admissibleEndomorphismAlgebra) (a : ℤ) :
    ∀ (n : ℕ) b, b = a + n → ∑ m ∈ Icc a b, shiftedMeet e m = e a - e (b + 1)
  | 0, _, rfl => by simp [shiftedMeet]
  | n + 1, _, rfl => by
    rw [Nat.cast_succ, ← add_assoc, ← insert_Icc_right_eq_Icc_add_one (by omega),
      sum_insert (by simp), sum_projector_diffs_telescopes e a n _ rfl, shiftedMeet]
    abel

namespace OppositeStepProjectors
variable {e : ℤ → M.toSubspaceSystem.admissibleEndomorphismAlgebra} (c : OppositeStepProjectors z z' R e)
include c

theorem complement_step_projector_idempotent m : (1 - e m) * (1 - e m) = 1 - e m := IsIdempotentElem.one_sub (c.idem m)

theorem complement_projector_succ_image m : endomorphismImage (1 - e (m + 1)) ⊤ = z'.step (-m) := by
  simp [c.ker]

theorem projector_mul_of_le {l m} (hl : l ≤ m) : e l * e m = e m :=
  (endomorphism_image_le_idempotent_iff (c.idem l)).1 (c.integerMatrixSubspaceImage l ▸ c.integerMatrixSubspaceImage m ▸ z.anti (by simpa using hl))

theorem projector_mul_of_ge {l m} (hl : l ≤ m) : e m * e l = e m := by
  rw [← sub_eq_zero, ← sub_eq_zero.2 ((endomorphism_image_le_idempotent_iff (f := 1 - e l) (c.complement_step_projector_idempotent m)).1
    (c.ker l ▸ c.ker m ▸ z'.anti (Int.cast_le.2 (by omega))))]
  simp only [mul_sub, sub_mul, one_mul, mul_one]
  abel

theorem projector_mul_grade_eq_of_le {l m : ℤ} (hl : l ≤ m) : e l * shiftedMeet e m = shiftedMeet e m := by
  rw [shiftedMeet, mul_sub, c.projector_mul_of_le hl, c.projector_mul_of_le]
  omega

theorem grade_projector_idempotent (m : ℤ) : shiftedMeet e m * shiftedMeet e m = shiftedMeet e m := by
  simp (disch := omega) [shiftedMeet, mul_sub, sub_mul, c.projector_mul_of_le, c.projector_mul_of_ge]

theorem grade_projectors_mul_eq_zero_of_ne {l m : ℤ} (hl : l ≠ m) : shiftedMeet e l * shiftedMeet e m = 0 := by
  rcases hl.lt_or_gt with hl | hl <;> simp (disch := omega) [shiftedMeet, mul_sub, sub_mul, c.projector_mul_of_le, c.projector_mul_of_ge]

theorem sum_grade_projectors_eq_one : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, shiftedMeet e m = 1 := by
  rw [sum_projector_diffs_telescopes e (-R) (2 * R) R (by omega), endomorphism_image_top_eq_bot_iff.1 ((c.integerMatrixSubspaceImage (R + 1)).trans (integral_step_eq_bot_of_lt c.int (by omega))), sub_zero, eq_comm, ← sub_eq_zero,
    endomorphism_image_top_eq_bot_iff.1 ((c.ker (-R)).trans (integral_step_eq_bot_of_lt (opposite_is_bounded_integral c.1 c.2) (by omega)))]

theorem grade_projector_image_eq_step_inf (m : ℤ) : endomorphismImage (shiftedMeet e m) ⊤ = z.step m ⊓ z'.step (-m) := by
  rw [← c.integerMatrixSubspaceImage, ← c.complement_projector_succ_image, endomorphism_image_inf_of_commute (c.idem m) (c.complement_step_projector_idempotent _)] <;>
    simp [shiftedMeet, mul_sub, sub_mul, c.projector_mul_of_le, c.projector_mul_of_ge]

/-- An endomorphism image lies in the join of the graded images on which its projections may be nonzero. -/
theorem image_le_iSup_of_grade_support {f} {p : ℤ → Prop} (hf : ∀ i, ¬ p i → shiftedMeet e i * f = 0) :
    endomorphismImage f (⊤ : M.Sub Unit) ≤ ⨆ i, ⨆ _ : p i, endomorphismImage (shiftedMeet e i) ⊤ := by
  rw [← one_mul f, ← c.sum_grade_projectors_eq_one, Finset.sum_mul]
  classical
  exact endomorphism_image_sum_le_of_forall fun i _ ↦ if hp : p i then le_iSup₂_of_le i hp (endomorphism_image_top_mul_le _ _) else by simp [hf i hp, endomorphism_image_zero]

theorem step_eq_iSup_grade_images (m : ℤ) : z.step m = ⨆ i ≥ m, (endomorphismImage (shiftedMeet e i) ⊤ : M.Sub Unit) :=
  c.integerMatrixSubspaceImage m ▸ le_antisymm (c.image_le_iSup_of_grade_support fun i hi ↦ by simp (disch := omega) [shiftedMeet, sub_mul, c.projector_mul_of_le])
    (iSup₂_le fun i hi ↦ (endomorphism_image_le_idempotent_iff (c.idem m)).2 (c.projector_mul_grade_eq_of_le hi))

theorem opposite_step_eq_iSup_grade_images (m : ℤ) : z'.step (-m) = ⨆ i ≤ m, (endomorphismImage (shiftedMeet e i) ⊤ : M.Sub Unit) :=
  le_antisymm (c.complement_projector_succ_image m ▸ c.image_le_iSup_of_grade_support fun i hi ↦ by simp (disch := omega) [shiftedMeet, mul_sub, sub_mul, c.projector_mul_of_ge])
    (iSup₂_le fun i hi ↦ c.grade_projector_image_eq_step_inf i ▸ inf_le_right.trans (z'.anti (by simpa using hi)))

theorem compatible_iff_step_projector_stable (S : M.Sub Unit) : ValuedFiltration.IsSplitElement z z' S ↔ ∀ m, S.endomorphismImage (e m) ≤ S := by
  simp only [endomorphism_stable_iff_idempotent_split (c.idem _), c.integerMatrixSubspaceImage, c.ker, c.1.is_split_element_iff_step_decomposition]
  refine ⟨fun H m ↦ ?_, fun H a _ ↦ le_antisymm ((H ⌈a⌉).le.trans (by gcongr; exacts [(c.int.1 a).ge, z'.anti (by push_cast; linarith [Int.ceil_lt_add_one a])])) (sup_le inf_le_left inf_le_left)⟩
  obtain ⟨a, ha, h1, h2⟩ := (Measure.dense_of_ae (ValuedFiltration.FiltrationPairingTheory.ae_slope_measure_singleton_eq_zero z)).exists_between (sub_one_lt (m : ℝ))
  specialize H a ha
  rwa [c.int.1, (opposite_is_bounded_integral c.1 c.2).1, Int.ceil_eq_iff.2 ⟨h1, h2.le⟩, show ⌈-a⌉ = 1 - m from Int.ceil_eq_iff.2 (by push_cast; constructor <;> linarith)] at H

theorem is_split_element_iff_step_decomposition (S : M.Sub Unit) : ValuedFiltration.IsSplitElement z z' S ↔ ∀ m, S.endomorphismImage (shiftedMeet e m) ≤ S := by
  rw [c.compatible_iff_step_projector_stable]
  refine ⟨fun H m ↦ (endomorphism_image_sub_le_sup _ _ _).trans (sup_le (H m) (H (m + 1))), fun H m ↦ ?_⟩
  rw [← mul_one (e m), ← c.sum_grade_projectors_eq_one, Finset.mul_sum]
  refine endomorphism_image_sum_le_of_forall fun i _ ↦ ?_
  by_cases hi : m ≤ i
  · simpa [c.projector_mul_grade_eq_of_le hi] using H i
  · simp (disch := omega) [shiftedMeet, mul_sub, c.projector_mul_of_ge, endomorphism_image_zero]
end OppositeStepProjectors

end PolynomialFiltrations.OppositeFiltrationGrading
end Shukta
end
end
end

section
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
end

section
section
@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace Shukta
namespace PolynomialFiltrations
namespace PolynomialFamilyGeneration
open SubspaceSystem.Sub RankedSubspaceSystem GradedMatrixCalculus
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}
open HomogeneousPolynomialMatrices

theorem polynomial_mul_matrix_add (p q : K[X]) e e' : polynomialMulMatrix (p + q) e e' = polynomialMulMatrix p e e' + polynomialMulMatrix q e e' := by
  ext r i
  simp [polynomialMulMatrix, add_mul]

theorem polynomial_mul_matrix_C_mul (c : K) (p : K[X]) e e' : polynomialMulMatrix (C c * p) e e' = c • polynomialMulMatrix p e e' := by
  ext r i
  simp [polynomialMulMatrix, mul_assoc]

theorem homogeneous_eval_X_pow (p : K × K) {d j} (h : j ≤ d) : HomogeneousPolynomialMatrices.val p d (X ^ j) = p.1 ^ j * p.2 ^ (d - j) := by
  rw [homogeneous_eval_eq_coeff_sum,
    Fin.sum_univ_eq_sum_range (fun i ↦ p.1 ^ i * p.2 ^ (d - i) * (X ^ j : K[X]).coeff i)]
  simp [coeff_X_pow, Nat.lt_succ_of_le h]

theorem evaluation_mul_polynomial_mul_matrix (p : K × K) {q : K[X]} {m e e'} (hq : q.natDegree ≤ m) (he : e' = e + m) :
    homogeneousEvaluationMatrix p e' * polynomialMulMatrix q e e' = HomogeneousPolynomialMatrices.val p m q • homogeneousEvaluationMatrix p e := by
  subst he
  ext u ⟨i, hi⟩
  have key := homogeneous_eval_mul p hq (f' := X ^ i) (d' := e - 1) (by rw [natDegree_X_pow]; omega)
  rw [homogeneous_eval_X_pow p (by omega : i ≤ e - 1), homogeneous_eval_eq_coeff_sum p (m + (e - 1)) (q * X ^ i),
    Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ p.1 ^ r * p.2 ^ (m + (e - 1) - r) * (q * X ^ i : K[X]).coeff r),
    show m + (e - 1) + 1 = e + m by omega] at key
  simp only [Matrix.mul_apply, homogeneousEvaluationMatrix, polynomialMulMatrix, Matrix.smul_apply, smul_eq_mul]
  rw [show e + m - 1 = m + (e - 1) by omega,
    Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ p.1 ^ r * p.2 ^ (m + (e - 1) - r) * (q * X ^ i : K[X]).coeff r), ← key]

theorem exists_nonzero_homogeneous_monomial {p : K × K} (hp : p ≠ 0) m : ∃ j ≤ m, HomogeneousPolynomialMatrices.val p m (X ^ j) ≠ 0 := by
  by_cases h2 : p.2 = 0
  · have h1 : p.1 ≠ 0 := fun h1 ↦ hp (Prod.ext h1 h2)
    exact ⟨m, le_rfl, by simp [homogeneous_eval_X_pow, h1]⟩
  · exact ⟨0, Nat.zero_le m, by rw [homogeneous_eval_X_pow p (Nat.zero_le m)]; simp [h2]⟩

/-- A polynomial of bounded degree decomposes into a multiple of the first row polynomial plus a scalar times the corresponding second row power. -/
theorem exists_row_linear_division_remainder {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {n} {p : K[X]}
    (hp : p.natDegree ≤ n + 1) :
    ∃ (u : K[X]) (c : K), u.natDegree ≤ n ∧ p = rowLinearPolynomial g 0 * u + C c * rowLinearPolynomial g 1 ^ (n + 1) := by
  obtain ⟨y, hy⟩ := exists_substitution_coeff_preimage hg (coefficientVector (n + 2) p)
  rw [homogeneous_substitution_mul_vec] at hy
  have hpd : p.degree < (n + 2 : ℕ) :=
    (degree_le_of_natDegree_le hp).trans_lt (by norm_cast; omega)
  have hp' := polynomial_eq_of_coeff_vector_eq hpd (degree_row_basis_sum_lt g y) hy
  refine ⟨∑ j : Fin (n + 1), C (y j.succ) * (rowLinearPolynomial g 0 ^ (j : ℕ) * rowLinearPolynomial g 1 ^ (n - j)), y 0, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun j _ ↦ (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have := row_linear_polynomial_pow_degree_le g 0 j
    have := row_linear_polynomial_pow_degree_le g 1 (n - j)
    omega
  · rw [hp', Fin.sum_univ_succ, Finset.mul_sum, add_comm (C (y 0) * _)]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.val_succ, show n + 2 - 1 - ((j : ℕ) + 1) = n - j by omega, pow_succ]
      ring
    · simp

theorem jet_kernel_eq_row_pow_image {g} (hg : g.det ≠ 0) q m :
    pullbackTensorValuation (jetExtractionMatrix g q (m + q)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (polynomialMulMatrix (rowLinearPolynomial g 0 ^ q) m (m + q)) := by
  refine pullback_bot_eq_map_top_of_exact ?_ fun x hx ↦ ?_
  · ext i j
    exact congrFun (jet_extract_row_pow_mul_eq_zero hg q (degree_X_pow_fin_lt j)) i
  · obtain ⟨f, hf, rfl⟩ := exists_polynomial_of_coeff_vector x
    obtain ⟨u, hu, rfl⟩ := exists_row_pow_factor_of_jet_zero hg hf hx
    exact ⟨_, polynomial_mul_matrix_mul_vec_coeff _ hu _⟩

section BalancedWindowWord
variable {𝒰 : Set (M.Sub Unit)} {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι}

theorem generated_subspace_iInf (h : ∀ j, SubspaceSystem.IsGeneratedSubspace 𝒰 ι (A j)) : SubspaceSystem.IsGeneratedSubspace 𝒰 ι (⨅ j, A j : M.Sub ι) := by
  rw [← Finset.inf_univ_eq_iInf]
  exact SubspaceSystem.IsGeneratedSubspace.generated_finset_inf _ fun j _ ↦ h j

theorem generated_subspace_iSup (h : ∀ j, SubspaceSystem.IsGeneratedSubspace 𝒰 ι (A j)) : SubspaceSystem.IsGeneratedSubspace 𝒰 ι (⨆ j, A j : M.Sub ι) := by
  rw [← Finset.sup_univ_eq_iSup]
  exact SubspaceSystem.IsGeneratedSubspace.generated_finset_sup _ fun j _ ↦ h j
end BalancedWindowWord


variable {e e' e'' : ℕ}

def matrixSupSubspace (A : M.Sub (Fin e)) e' : M.Sub (Fin e') :=
  ⨆ i : Fin (e' - e + 1), A.map (polynomialMulMatrix (X ^ (i : ℕ)) e e')

variable {A : M.Sub (Fin e)}

theorem monomial_span_le_of_forall_map_le (he : e ≤ e') {B : M.Sub (Fin e')}
    (h : ∀ i, i + e ≤ e' → A.map (polynomialMulMatrix (X ^ i) e e') ≤ B) : matrixSupSubspace A e' ≤ B :=
  iSup_le fun i ↦ h i (by omega)

theorem polynomial_map_le_monomial_span {p : K[X]} (hp : p.natDegree + e ≤ e') : A.map (polynomialMulMatrix p e e') ≤ matrixSupSubspace A e' := by
  have hmul : polynomialMulMatrix p e e' = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • polynomialMulMatrix (X ^ i) e e' := by
    ext r j
    conv_lhs => rw [polynomialMulMatrix, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp [Matrix.sum_apply, polynomialMulMatrix, mul_assoc]
  rw [hmul]
  refine matrix_map_sum_le_of_forall _ _ fun i hi ↦ (matrix_map_smul_le _ _ _).trans ?_
  exact le_iSup_of_le (⟨i, by simp at hi; omega⟩ : Fin (e' - e + 1)) le_rfl

theorem monomial_span_same_level (A : M.Sub (Fin e)) : matrixSupSubspace A e = A := by
  refine le_antisymm (monomial_span_le_of_forall_map_le le_rfl fun i hi ↦ ?_) ?_
  · obtain rfl : i = 0 := by omega
    rw [pow_zero, polynomial_mul_one_square, subspace_map_one]
  · simpa [polynomial_mul_one_square] using polynomial_map_le_monomial_span (A := A) (p := 1) (e' := e) (by simp)


theorem monomial_span_mono {A B : M.Sub (Fin e)} (h : A ≤ B) e' : matrixSupSubspace A e' ≤ matrixSupSubspace B e' :=
  iSup_mono fun _ ↦ subspace_map_mono _ h

theorem monomial_span_le_of_linear_mul_stable {a : GradedSubspaceFamily M} (ha : a.IsLinearMulStable) (he : e ≤ e') : matrixSupSubspace (a e) e' ≤ a e' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  exact monomial_span_le_of_forall_map_le he fun i hi ↦ map_X_pow_le_of_linear_mul_stable ha e d i (by omega)

theorem map_monomial_span_le_of_degree_add_le (he : e ≤ e') {q : K[X]} (hq : q.natDegree + e' ≤ e'') :
    (matrixSupSubspace A e').map (polynomialMulMatrix q e' e'') ≤ matrixSupSubspace A e'' := by
  rw [matrixSupSubspace, matrix_map_iSup]
  refine iSup_le fun i ↦ ?_
  have hi : (X ^ (i : ℕ) : K[X]).natDegree + e ≤ e' := by rw [natDegree_X_pow]; omega
  rw [subspace_map_map_eq_mul, polynomial_mul_matrix_mul q hi]
  have := natDegree_mul_le (p := q) (q := X ^ (i : ℕ))
  exact polynomial_map_le_monomial_span (by omega)

theorem monomial_span_le_iterated_span (he : e ≤ e') (hBasisEmbeddingOrPos : e' ≤ e'') : matrixSupSubspace A e'' ≤ matrixSupSubspace (matrixSupSubspace A e') e'' := by
  refine monomial_span_le_of_forall_map_le (he.trans hBasisEmbeddingOrPos) fun i hi ↦ ?_
  obtain ⟨i₁, i₂, rfl, h₁, h₂⟩ : ∃ i₁ i₂, i = i₂ + i₁ ∧ i₁ + e ≤ e' ∧ i₂ + e' ≤ e'' :=
    ⟨min i (e' - e), i - min i (e' - e), by omega, by omega, by omega⟩
  have h₁' : (X ^ i₁ : K[X]).natDegree + e ≤ e' := by rwa [natDegree_X_pow]
  have h₂' : (X ^ i₂ : K[X]).natDegree + e' ≤ e'' := by rwa [natDegree_X_pow]
  rw [pow_add, ← polynomial_mul_matrix_mul _ h₁', ← subspace_map_map_eq_mul]
  exact (subspace_map_mono _ (polynomial_map_le_monomial_span h₁')).trans (polynomial_map_le_monomial_span h₂')

theorem eval_monomial_span_eq {p : K × K} (hp : p ≠ 0) (he : e ≤ e') : (matrixSupSubspace A e').map (homogeneousEvaluationMatrix p e') = A.map (homogeneousEvaluationMatrix p e) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  have hWitnessQuantitativeBound : ∀ i ≤ d, (X ^ i : K[X]).natDegree ≤ d := fun i hi ↦ by rwa [natDegree_X_pow]
  refine le_antisymm ?_ ?_
  · rw [matrixSupSubspace, matrix_map_iSup]
    refine iSup_le fun i ↦ ?_
    rw [subspace_map_map_eq_mul, evaluation_mul_polynomial_mul_matrix p (hWitnessQuantitativeBound i (by omega)) rfl]
    exact matrix_map_smul_le _ _ _
  · obtain ⟨j, hj, hSideCondition⟩ := exists_nonzero_homogeneous_monomial hp d
    rw [← matrix_map_unit_smul hSideCondition.isUnit, ← evaluation_mul_polynomial_mul_matrix p (hWitnessQuantitativeBound j hj) rfl, ← subspace_map_map_eq_mul]
    exact subspace_map_mono _ (polynomial_map_le_monomial_span (by rw [natDegree_X_pow]; omega))

section Pair
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

/-- The next monomial span is bounded by the linear image of the current span joined with the image of the original space under the complementary power. -/
theorem monomial_span_succ_le_linear_join (j : ℕ) : matrixSupSubspace A (e + j + 1) ≤
    (matrixSupSubspace A (e + j)).map (linearPolynomialMulMatrix (g 0 0) (g 0 1) (e + j)) ⊔ A.map (polynomialMulMatrix (rowLinearPolynomial g 1 ^ (j + 1)) e (e + j + 1)) := by
  refine monomial_span_le_of_forall_map_le (by omega) fun i hi ↦ ?_
  obtain ⟨u, c, hu, hDecompositionIdentity⟩ := exists_row_linear_division_remainder hg (n := j) (p := X ^ i) (by rw [natDegree_X_pow]; omega)
  rw [hDecompositionIdentity, polynomial_mul_matrix_add, polynomial_mul_matrix_C_mul]
  refine (matrix_map_add_le_sup _ _ _).trans (sup_le_sup ?_ (matrix_map_smul_le _ _ _))
  have hu' : u.natDegree + e ≤ e + j := by omega
  rw [← polynomial_mul_matrix_mul _ hu' (e + j + 1), ← subspace_map_map_eq_mul, linear_mul_matrix_eq_polynomial_mul]
  exact subspace_map_mono _ (polynomial_map_le_monomial_span hu')

theorem comap_row_pow_le_linear_image (n : ℕ) :
    pullbackTensorValuation (polynomialMulMatrix (rowLinearPolynomial g 1 ^ n) (e + 1) (e + n + 1)) ((⊤ : M.Sub _).map (linearPolynomialMulMatrix (g 0 0) (g 0 1) (e + n))) ≤
      (⊤ : M.Sub _).map (linearPolynomialMulMatrix (g 0 0) (g 0 1) e) := by
  have hz : ((-g 0 1, g 0 0) : K × K) ≠ 0 := by
    intro h
    simp_all [Prod.ext_iff, Matrix.det_fin_two]
  have hr : ∀ k, (⊤ : M.Sub (Fin k)).map (linearPolynomialMulMatrix (g 0 0) (g 0 1) k) = pullbackTensorValuation (homogeneousEvaluationMatrix (-g 0 1, g 0 0) (k + 1)) ⊥ := by
    intro k
    rw [pullback_bot_homogeneous_evaluation hz]
    simp
  have statusFlagWeight : HomogeneousPolynomialMatrices.val (-g 0 1, g 0 0) n (rowLinearPolynomial g 1 ^ n) = g.det ^ n := by
    rw [homogeneous_eval_row_linear_pow, Matrix.det_fin_two]; dsimp only; ring
  rw [hr, hr, subspace_pullback_pullback_eq_mul, evaluation_mul_polynomial_mul_matrix _ (row_linear_polynomial_pow_degree_le g 1 n) (by omega), statusFlagWeight,
    matrix_comap_unit_smul (pow_ne_zero n hg).isUnit]

private theorem exists_linear_preimage_of_row_pow_eq {k n : ℕ} (hk : k = e + n) {f} {f₁ : Fin k → M.W}
    (h : generated_subspace_action M.W (polynomialMulMatrix (rowLinearPolynomial g 1 ^ n) (e + 1) (k + 1)) f = generated_subspace_action M.W (linearPolynomialMulMatrix (g 0 0) (g 0 1) k) f₁) :
    ∃ f₂, generated_subspace_action M.W (linearPolynomialMulMatrix (g 0 0) (g 0 1) e) f₂ = f := by
  subst hk
  obtain ⟨f₂, -, hf₂⟩ := comap_row_pow_le_linear_image hg n ⟨f₁, trivial, h.symm⟩
  exact ⟨f₂, hf₂⟩

/-- Under the given stability and pullback conditions, the linear image part of a generated next level comes from the preceding generated level. -/
theorem monomial_span_inf_linear_image_le {a : GradedSubspaceFamily M} (ha : a.IsLinearMulStable) (sat : HasPolynomialPullback a (rowLinearPolynomial g 1) 1) e j :
    matrixSupSubspace (a e) (e + j + 1) ⊓ (a (e + j)).map (linearPolynomialMulMatrix (g 0 0) (g 0 1) (e + j)) ≤
      (matrixSupSubspace (a e) (e + j)).map (linearPolynomialMulMatrix (g 0 0) (g 0 1) (e + j)) := by
  refine (inf_le_inf_right _ (monomial_span_succ_le_linear_join hg (A := a e) j)).trans ?_
  rw [sup_inf_assoc_of_le _ (subspace_map_mono _ (monomial_span_le_of_linear_mul_stable ha (Nat.le_add_right e j)))]
  refine sup_le le_rfl ?_
  rintro _ ⟨⟨f, -, rfl⟩, f₁, hmem, hy⟩
  refine ⟨f₁, ?_, hy⟩
  have hl : ((g 0 0, g 0 1) : K × K) ≠ 0 := by
    intro h
    simp_all [Prod.ext_iff, Matrix.det_fin_two]
  have inj {k} : Function.Injective (generated_subspace_action M.W (linearPolynomialMulMatrix (g 0 0) (g 0 1) k)) := fun x y h ↦ by
    have hm : x - y ∈ (pullbackTensorValuation (linearPolynomialMulMatrix (g 0 0) (g 0 1) k) (⊥ : M.Sub _)).1 := by
      rw [mem_subspace_pullback, map_sub, h, sub_self]; exact zero_mem _
    rwa [GradedSaturation.pullback_bot_linear_polynomial_matrix hl, mem_subspace_bot_iff, sub_eq_zero] at hm
  cases e with
  | zero =>
    obtain rfl : f₁ = 0 := inj (by rw [hy, Subsingleton.elim f 0, map_zero, map_zero])
    exact zero_mem _
  | succ e₀ =>
    obtain ⟨f₂, rfl⟩ := exists_linear_preimage_of_row_pow_eq hg (e := e₀) (k := e₀ + 1 + j) (n := j + 1) (by omega) hy.symm
    have h1 : (C (g 0 0) * X + C (g 0 1)).natDegree + e₀ ≤ e₀ + 1 := by
      have := nat_degree_linear_form_le_one (g 0 0) (g 0 1); omega
    have h2 : (rowLinearPolynomial g 1 ^ (j + 1)).natDegree + e₀ ≤ e₀ + 1 + j := by
      have := row_linear_polynomial_pow_degree_le g 1 (j + 1); omega
    have h3 : (rowLinearPolynomial g 1).natDegree + e₀ ≤ e₀ + 1 := by
      have := row_linear_polynomial_nat_degree_le g 1; omega
    have h4 : (rowLinearPolynomial g 1 ^ j).natDegree + (e₀ + 1) ≤ e₀ + 1 + j := by
      have := row_linear_polynomial_pow_degree_le g 1 j; omega
    have hf₁ : f₁ = generated_subspace_action M.W (polynomialMulMatrix (rowLinearPolynomial g 1 ^ j) (e₀ + 1) (e₀ + 1 + j))
        (generated_subspace_action M.W (polynomialMulMatrix (rowLinearPolynomial g 1) e₀ (e₀ + 1)) f₂) := by
      rw [generated_action_apply_apply_eq_mul, polynomial_mul_matrix_mul _ h3, ← pow_succ]
      exact inj (by rw [hy, generated_action_apply_apply_eq_mul, generated_action_apply_apply_eq_mul, linear_mul_matrix_eq_polynomial_mul,
        linear_mul_matrix_eq_polynomial_mul, polynomial_mul_matrix_mul _ h1, polynomial_mul_matrix_mul _ h2, mul_comm (rowLinearPolynomial g 1 ^ (j + 1))])
    rw [hf₁] at hmem ⊢
    exact polynomial_map_le_monomial_span (A := a (e₀ + 1)) h4 ⟨_, by rwa [← (sat.pow j).comap_eq (e₀ + 1) (e₀ + 1 + j) rfl], rfl⟩
end Pair

end PolynomialFamilyGeneration
open Filter
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

namespace DivisorFiltrationData
open SubspaceSystem.Sub RankedSubspaceSystem GradedMatrixCalculus PolynomialFamilyGeneration
  HomogeneousPolynomialMatrices GradedSaturation SaturatedGradedFamily Finset
open Nat (exists_eq_add_of_le le_add_right)
open Int (toNat_le_toNat ceil_mono ceil_neg)
variable {k : ℕ} (D : DivisorFiltrationData M k)

private theorem divisor_coordinate_steps_monotone v : Monotone fun j : ℕ ↦ (D.z v).step (D.R v - j) :=
  fun _ _ h ↦ (z D v).anti (by gcongr)

theorem divisor_level_eq_iInf_jet_comap e : D.divisorConstrainedLevel e = ⨅ v, (integralStepWindow (D.z v) (D.R v)).pullbackTensorValuation (jetExtractionMatrix (D.g v) (2 * D.R v) e) := by
  refine iInf_congr fun v ↦ chart_family_eq_jet_comap (det D v) (divisor_coordinate_steps_monotone D v) ?_ e
  convert (int D v).2.1 using 2
  push_cast
  ring

theorem divisor_levels_linear_mul_stable : GradedSubspaceFamily.IsLinearMulStable D.divisorConstrainedLevel :=
  fun _ _ _ ↦
    le_iInf fun v ↦ le_trans (subspace_map_mono _ (iInf_le _ v))
      (chart_family_linear_mul_stable (det D v) (divisor_coordinate_steps_monotone D v) ..)

theorem divisor_level_comap_off_divisor {α β} (h : D.IsOffDivisor (β, -α)) e : (D.divisorConstrainedLevel (e + 1)).pullbackTensorValuation (linearPolynomialMulMatrix α β e) = D.divisorConstrainedLevel e := by
  simp only [divisorConstrainedLevel, matrix_comap_iInf]
  exact iInf_congr fun v ↦ chart_family_linear_comap_eq (det D v)
    (divisor_coordinate_steps_monotone D v) (by simpa [windowLogLinearForm, sub_eq_add_neg] using h.2 v) e

private theorem divisor_level_comap_rotated_pair {p} (hp : D.IsOffDivisor p) e :
    (D.divisorConstrainedLevel (e + 1)).pullbackTensorValuation (linearPolynomialMulMatrix p.2 (-p.1) e) = D.divisorConstrainedLevel e :=
  divisor_level_comap_off_divisor D ⟨by simpa [Prod.ext_iff] using hp.1, fun v ↦ by
      simpa only [windowLogLinearForm, mul_neg, ← neg_add, neg_ne_zero] using hp.2 v⟩ e

private theorem two_mul_total_radius_eq_sum : 2 * D.totalWindowRadius = ∑ v, 2 * D.R v :=
  by rw [totalWindowRadius, mul_sum]

private theorem divisor_polynomial_nat_degree_le : D.divisorVanishingPolynomial.natDegree ≤ 2 * D.totalWindowRadius := by
  rw [two_mul_total_radius_eq_sum]
  exact (natDegree_prod_le _ _).trans (sum_le_sum fun v _ ↦ row_linear_polynomial_pow_degree_le ..)

theorem divisor_level_map_eq_jet_product e :
    map (M := M.toSubspaceSystem) (polynomialMulMatrix D.divisorVanishingPolynomial e (e + 2 * D.totalWindowRadius)) ⊤ ≤ D.divisorConstrainedLevel (e + 2 * D.totalWindowRadius) := by
  have H := simultaneous_jet_matrix_exact (M := M) D.g D.det D.pairwise_distinct_directions (fun v ↦ 2 * R D v) e
  rw [← D.two_mul_total_radius_eq_sum] at H
  refine le_trans H.2.ge ?_
  rw [divisor_level_eq_iInf_jet_comap, ← jet_block_product_comap_eq_iInf]
  exact subspace_pullback_mono _ bot_le

private theorem eval_zero_coeff p (A : M.Sub (Fin 0)) : A.map (homogeneousEvaluationMatrix p 0) = ⊥ := by
  rw [subspace_eq_of_isEmpty_index A ⊥, subspace_map_bot]

/-- Above the total window width, the rank of a divisor-constrained level is the free rank contribution plus the sum of the local window ranks. -/
theorem rank_divisor_level_above_width e :
    subspaceRank (D.divisorConstrainedLevel (e + 2 * D.totalWindowRadius)) = e * M.totalValuation + ∑ v, ((D.z v).slopeMoment + D.R v * M.totalValuation) := by
  have H := simultaneous_jet_matrix_exact (M := M) D.g D.det D.pairwise_distinct_directions (fun v ↦ 2 * R D v) e
  rw [← D.two_mul_total_radius_eq_sum] at H
  rw [rank_eq_kernel_part_add_image_rank (pullback_bot_polynomial_mul_matrix (q := D.divisorVanishingPolynomial)
      (row_polynomial_pow_product_ne_zero _ D.det) e _ D.divisor_polynomial_nat_degree_le) H.2,
    eq_top_iff.2 (subspace_map_le_iff_le_pullback.1 (divisor_level_map_eq_jet_product D _)),
    rank_top_eq_card_mul_system_rank, Fintype.card_fin,
    divisor_level_eq_iInf_jet_comap, ← jet_block_product_comap_eq_iInf]
  erw [map_pullback_eq_range_inf, H.1, top_inf_eq, add_comm]
  simp only [rank_jet_block_product, integralStepWindow, rank_coordinate_product_eq_sum,
    fun v ↦ (int D v).degree_realization_endpoint_identity, sum_range]

private theorem divisor_slope_eq_total_valuation {e} (he : 2 * D.totalWindowRadius < e) : D.asymptoticSlope e = M.totalValuation := by
  rcases Nat.exists_eq_add_of_le' he with ⟨n, rfl⟩
  rw [asymptoticSlope, Nat.add_succ, Nat.succ_sub_one, ← Nat.add_one, add_right_comm n _ 1,
    rank_divisor_level_above_width, rank_divisor_level_above_width]
  push_cast
  ring

theorem divisor_eval_rank_eq_increment {p} (hp : D.IsOffDivisor p) e :
    subspaceRank (M := M) ((D.divisorConstrainedLevel e).map (homogeneousEvaluationMatrix p e)) = D.asymptoticSlope e := by
  cases e with
  | zero => simp [eval_zero_coeff, asymptoticSlope, subspace_rank_bot]
  | succ e =>
    simp [asymptoticSlope, rank_eq_evaluation_add_linear_kernel hp.1 (divisorConstrainedLevel D (e + 1)),
      divisor_level_comap_rotated_pair D hp e]

theorem divisor_level_eval_monotone {p} (hp : p ≠ 0) : Monotone fun e ↦ (D.divisorConstrainedLevel e).map (homogeneousEvaluationMatrix p e) :=
  evaluation_images_monotone D.divisor_levels_linear_mul_stable hp

theorem divisor_level_eval_eq_top {p} (hp : D.IsOffDivisor p) {e} (he : 2 * D.totalWindowRadius < e) : (D.divisorConstrainedLevel e).map (homogeneousEvaluationMatrix p e) = ⊤ :=
  eq_of_le_of_rank_ge le_top (by
      simp [divisor_eval_rank_eq_increment D hp, divisor_slope_eq_total_valuation D he, rank_top_eq_card_mul_system_rank])

private theorem divisor_degree_index_left_const a : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.signedRelRank s = D.signedRelRank a :=
  ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs ↦ by
      simp only [signedRelRank]
      congr 3
      exact Int.ceil_eq_iff.2 ⟨by linarith [hs.1], hs.2.trans (Int.le_ceil a)⟩⟩

theorem evaluation_fiber_steps_is_filtration p (hp : D.IsOffDivisor p) : IsValuedFiltration fun a ↦ (D.divisorConstrainedLevel (D.signedRelRank a)).map (homogeneousEvaluationMatrix p _) :=
  IsValuedFiltration.of_truncation_eq_self
    (fun _ _ h ↦ divisor_level_eval_monotone D hp.1 (toNat_le_toNat (by gcongr)))
      (fun a ↦ (divisor_degree_index_left_const D a).imp fun _ ⟨hε, h⟩ ↦ ⟨hε, fun s hs ↦ by rw [h s hs]⟩)
      ⟨-totalWindowRadius D, divisor_level_eval_eq_top D hp (by simp [signedRelRank, ceil_neg]; omega)⟩
      ⟨totalWindowRadius D + 1,
        (show signedRelRank D (totalWindowRadius D + 1) = 0 by simp [signedRelRank]) ▸ eval_zero_coeff p _⟩
open Classical in
def evaluationFiber (p : K × K) : M.F := if hp : D.IsOffDivisor p then (D.evaluation_fiber_steps_is_filtration p hp).actOnFiltration2 else 0
theorem divisor_evaluation_filtration_step {p} (hp : D.IsOffDivisor p) a : (D.evaluationFiber p).step a = (D.divisorConstrainedLevel (D.signedRelRank a)).map (homogeneousEvaluationMatrix p _) := by
  simp [evaluationFiber, hp]

theorem divisor_span_same_level (e : ℕ) : D.monomialGeneratedLevel e e = D.divisorConstrainedLevel e :=
  monomial_span_same_level _
theorem divisor_span_le_constrained_level {e e' : ℕ} (h : e ≤ e') : D.monomialGeneratedLevel e e' ≤ D.divisorConstrainedLevel e' :=
  monomial_span_le_of_linear_mul_stable D.divisor_levels_linear_mul_stable h

variable [Infinite K]

theorem divisor_generated_monotone : Monotone D.divisorGeneratedFamily := fun e e₂ h e' ↦ by
  rcases eq_zero_or_pos e' with rfl | hn
  · exact (subspace_eq_of_isEmpty_index _ _).le
  have h₁ := min_le_min_right (2 * totalWindowRadius D + 1) h
  exact subspace_pullback_mono _ (le_trans (monomial_span_le_iterated_span h₁ (by omega))
    (monomial_span_mono (divisor_span_le_constrained_level D h₁) _))

theorem divisor_generated_zero_eq_bot e' : D.divisorGeneratedFamily 0 e' = ⊥ := by
  rw [divisorGeneratedFamily, zero_min, monomialGeneratedLevel,
    subspace_eq_of_isEmpty_index (divisorConstrainedLevel D 0) ⊥]
  simpa using pullback_bot_polynomial_mul_matrix (q := D.divisorVanishingPolynomial)
    (row_polynomial_pow_product_ne_zero _ D.det) _ _ D.divisor_polynomial_nat_degree_le

/-- When each local step is generated by the given subspaces, both the divisor levels and the generated family levels are generated by them. -/
theorem divisor_families_are_generated {𝒰 : Set (M.Sub Unit)} (h : ∀ v a, SubspaceSystem.IsGeneratedSubspace 𝒰 Unit ((D.z v).step a)) e e' :
    SubspaceSystem.IsGeneratedSubspace 𝒰 (Fin e') (D.divisorGeneratedFamily e e') ∧ SubspaceSystem.IsGeneratedSubspace 𝒰 (Fin e') (D.divisorConstrainedLevel e') := by
  have hG n : SubspaceSystem.IsGeneratedSubspace 𝒰 _ (divisorConstrainedLevel D n) :=
    generated_subspace_iInf fun v ↦ .map _ (generated_subspace_iInf fun j ↦ .comap _ (h v _))
  exact ⟨.comap _ (generated_subspace_iSup fun i ↦ .map _ (hG _)), hG e'⟩


private theorem exists_off_divisor_nonvanishing_form {α β} (h : (α, β) ≠ 0) : ∃ p, D.IsOffDivisor p ∧ α * p.1 + β * p.2 ≠ 0 := by
  rcases ((eventually_linear_form_eval_ne_zero h).and
    (eventually_all.2 fun v ↦ eventually_linear_form_eval_ne_zero
      (show (g D v 0 0, g D v 0 1) ≠ 0 from fun hz ↦ det D v (by simp_all [Matrix.det_fin_two])))).exists with ⟨s, hs, hs'⟩
  exact ⟨toRealCoordinates s, ⟨projective_coordinates_ne_zero s, hs'⟩, hs⟩

private theorem exists_off_divisor_pair : ∃ p, D.IsOffDivisor p :=
  (exists_off_divisor_nonvanishing_form D (α := 1) (β := 0) (by simp)).imp fun _ h ↦ h.1

/-- The intersection of the next generated level with the linear image of the current constrained level is the linear image of the current generated level. -/
theorem divisor_span_succ_inf_linear_image {α β : K} (h : (α, β) ≠ 0) {e e'} (he : e ≤ e') :
    D.monomialGeneratedLevel e (e' + 1) ⊓ (D.divisorConstrainedLevel e').map (linearPolynomialMulMatrix α β e') = (D.monomialGeneratedLevel e e').map (linearPolynomialMulMatrix α β e') := by
  rcases exists_eq_add_of_le he with ⟨j, rfl⟩
  rcases exists_off_divisor_nonvanishing_form D h with ⟨q, hq, hq'⟩
  have hg : (!![α, β; -q.2, q.1]).det ≠ 0 := by simpa [Matrix.det_fin_two_of] using hq'
  refine le_antisymm (monomial_span_inf_linear_image_le hg D.divisor_levels_linear_mul_stable
    ⟨row_linear_polynomial_nat_degree_le _ _, ?_⟩ e j)
    (le_inf ?_ (subspace_map_mono _ (divisor_span_le_constrained_level D he)))
  · rintro n _ rfl
    simpa [rowLinearPolynomial, linear_mul_matrix_eq_polynomial_mul] using
      divisor_level_comap_off_divisor D (α := -q.2) (β := q.1) (by simpa using hq) n
  · rw [linear_mul_matrix_eq_polynomial_mul]
    exact map_monomial_span_le_of_degree_add_le he (by have := nat_degree_linear_form_le_one α β; omega)

private theorem divisor_span_comap_inf_level {α β} (h : (α, β) ≠ 0) {e e'} (he : e ≤ e') :
    (D.monomialGeneratedLevel e (e' + 1)).pullbackTensorValuation (linearPolynomialMulMatrix α β e') ⊓ D.divisorConstrainedLevel e' = D.monomialGeneratedLevel e e' := by
  simpa only [subspace_pullback_inf, pullback_map_eq_sup_ker, pullback_bot_linear_polynomial_matrix h, sup_bot_eq] using
    (congrArg (pullbackTensorValuation (linearPolynomialMulMatrix α β e')) (divisor_span_succ_inf_linear_image D h he))

private theorem divisor_span_comap_off_divisor {p : K × K} (hp : D.IsOffDivisor p) {e e'} (he : e ≤ e') :
    (D.monomialGeneratedLevel e (e' + 1)).pullbackTensorValuation (linearPolynomialMulMatrix p.2 (-p.1) e') = D.monomialGeneratedLevel e e' := by
  rw [← divisor_span_comap_inf_level D (rotated_pair_ne_zero hp.1) he, left_eq_inf, ← divisor_level_comap_rotated_pair D hp e']
  exact subspace_pullback_mono _ (divisor_span_le_constrained_level D (Nat.le_succ_of_le he))

/-- The rank of a generated level grows linearly with the extension length, with slope equal to the rank increment of the source level. -/
theorem divisor_span_rank_eq_add_slope (e j : ℕ) : subspaceRank (D.monomialGeneratedLevel e (e + j)) = subspaceRank (D.divisorConstrainedLevel e) + j * D.asymptoticSlope e := by
  rcases exists_off_divisor_pair D with ⟨p, hp⟩
  induction j with
  | zero => simp [divisor_span_same_level]
  | succ j ih =>
    erw [← add_assoc, rank_eq_evaluation_add_linear_kernel hp.1, divisor_span_comap_off_divisor D hp (le_add_right e j), ih,
      eval_monomial_span_eq hp.1 (le_add_right e (j + 1)), divisor_eval_rank_eq_increment D hp]
    push_cast
    ring

theorem divisor_generated_is_saturated (e : ℕ) : (D.divisorGeneratedFamily e).IsSaturated := by
  intro α β n h
  rcases eq_zero_or_pos n with rfl | hn
  · exact subspace_eq_of_isEmpty_index _ _
  have := D.divisor_polynomial_nat_degree_le
  have := nat_degree_linear_form_le_one α β
  dsimp only [divisorGeneratedFamily]
  rw [add_right_comm n 1, ← divisor_span_comap_inf_level D h (e' := n + 2 * totalWindowRadius D) ?_,
    subspace_pullback_inf, eq_top_iff.2 (subspace_map_le_iff_le_pullback.1 (divisor_level_map_eq_jet_product D _)),
    inf_top_eq, subspace_pullback_pullback_eq_mul,
    subspace_pullback_pullback_eq_mul, linear_mul_matrix_eq_polynomial_mul, linear_mul_matrix_eq_polynomial_mul,
    polynomial_mul_matrix_mul, polynomial_mul_matrix_mul, mul_comm D.divisorVanishingPolynomial] <;> omega

theorem divisor_generated_eq_top_of_radius_lt {e} (he : 2 * D.totalWindowRadius < e) e' : D.divisorGeneratedFamily e e' = ⊤ := by
  cases e' with
  | zero => exact subspace_eq_of_isEmpty_index _ _
  | succ n =>
    refine eq_top_iff.2 (subspace_map_le_iff_le_pullback.1 (le_trans (divisor_level_map_eq_jet_product D _) ?_))
    rw [min_eq_right he]
    refine (eq_of_le_of_rank_ge (divisor_span_le_constrained_level D (by omega)) ?_).ge
    rw [rank_divisor_level_above_width, show n + 1 + 2 * totalWindowRadius D = 2 * totalWindowRadius D + 1 + n by omega,
      divisor_span_rank_eq_add_slope, divisor_slope_eq_total_valuation D (Nat.lt_succ_self _),
      add_comm (2 * totalWindowRadius D) 1, rank_divisor_level_above_width]
    push_cast
    linarith

theorem divisor_span_le_generated {e e' : ℕ} (h : e ≤ e') : D.monomialGeneratedLevel e e' ≤ D.divisorGeneratedFamily e e' := by
  rcases le_or_gt e (2 * totalWindowRadius D + 1) with h2 | h2
  · apply subspace_map_le_iff_le_pullback.1
    rw [min_eq_left h2]
    exact map_monomial_span_le_of_degree_add_le h (by have := D.divisor_polynomial_nat_degree_le; omega)
  · rw [divisor_generated_eq_top_of_radius_lt D (by omega)]
    exact le_top

theorem divisor_level_le_generated_of_le {e e'} (h : e' ≤ e) : D.divisorConstrainedLevel e' ≤ D.divisorGeneratedFamily e e' :=
  divisor_span_same_level D e' ▸ le_trans (divisor_span_le_generated D le_rfl) (divisor_generated_monotone D h e')

/-- The saturated graded subspace family generated from a divisor-constrained level. -/
def saturatedDivisorFamily (e : ℕ) : SaturatedGradedFamily M := ⟨D.divisorGeneratedFamily e, D.divisor_generated_is_saturated e⟩

theorem divisor_generated_eval_off_divisor (e : ℕ) {p} (hp : D.IsOffDivisor p) : (D.saturatedDivisorFamily e).evaluationFiber p = (D.divisorConstrainedLevel e).map (homogeneousEvaluationMatrix p e) := by
  refine le_antisymm (iSup_le ?_)
    (le_iSup_of_le e (subspace_map_mono _ (divisor_level_le_generated_of_le D le_rfl)))
  intro e'
  rcases eq_zero_or_pos e' with rfl | h
  · exact (eval_zero_coeff p _).trans_le bot_le
  have hP : HomogeneousPolynomialMatrices.val p (2 * totalWindowRadius D) D.divisorVanishingPolynomial ≠ 0 := by
    rw [two_mul_total_radius_eq_sum, divisorVanishingPolynomial]
    induction (univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp [homogeneous_eval_eq_coeff_sum]
    | insert a s ha ih =>
      rw [sum_insert ha, prod_insert ha, homogeneous_eval_mul p
        (row_linear_polynomial_pow_degree_le ..) ((natDegree_prod_le _ _).trans
          (sum_le_sum fun v _ ↦ row_linear_polynomial_pow_degree_le ..)),
        homogeneous_eval_row_linear_pow]
      exact mul_ne_zero (pow_ne_zero _ (hp.2 a)) ih
  dsimp only [saturatedDivisorFamily, divisorGeneratedFamily]
  rw [← matrix_map_unit_smul hP.isUnit _,
    ← evaluation_mul_polynomial_mul_matrix p D.divisor_polynomial_nat_degree_le rfl, ← subspace_map_map_eq_mul]
  exact le_trans (subspace_map_mono _ (matrix_map_comap_le _ _))
    ((eval_monomial_span_eq hp.1 (by omega)).trans_le
      (divisor_level_eval_monotone D hp.1 (min_le_left _ _)))

theorem divisor_generated_rank_eq_slope (e : ℕ) : (D.saturatedDivisorFamily e).endomorphismRank = D.asymptoticSlope e := by
  rcases exists_off_divisor_pair D with ⟨p, hp⟩
  rw [← rank_evaluation_fiber_eq_asymptotic _ hp.1,
    divisor_generated_eval_off_divisor D e hp, divisor_eval_rank_eq_increment D hp]

theorem divisor_generated_has_bounded_defect (e : ℕ) : (D.saturatedDivisorFamily e).HasBoundedDegreeDefect := by
  refine ⟨e * asymptoticSlope D e - subspaceRank (divisorConstrainedLevel D e), ?_⟩
  rintro _ ⟨n, rfl⟩
  refine le_trans (level_deficit_monotone _ (Nat.le_add_left n e)) ?_
  have h := subspace_rank_mono (divisor_span_le_generated D (le_add_right e n))
  rw [divisor_span_rank_eq_add_slope] at h
  rw [divisor_generated_rank_eq_slope]
  dsimp only [saturatedDivisorFamily]
  push_cast
  linarith

theorem divisor_generated_eval_eq_diagonal e {p} (hp : p ≠ 0) : (D.saturatedDivisorFamily e).evaluationFiber p = (D.divisorGeneratedFamily e e).map (homogeneousEvaluationMatrix p e) := by
  refine (eq_of_le_of_rank_ge (B := (saturatedDivisorFamily D e).evaluationFiber p) (le_iSup_of_le e le_rfl) ?_).symm
  rcases exists_off_divisor_pair D with ⟨q, hq⟩
  rw [rank_evaluation_fiber_eq_asymptotic _ hp, ← rank_evaluation_fiber_eq_asymptotic _ hq.1,
    divisor_generated_eval_off_divisor D e hq]
  refine le_trans (subspace_rank_mono (subspace_map_mono _ (divisor_level_le_generated_of_le D le_rfl))) ?_
  cases e with
  | zero => simp [eval_zero_coeff]
  | succ n =>
    exact ((rank_evaluation_step_eq_rank_increment (saturatedDivisorFamily D (n + 1)) hq.1 n).trans
      (rank_evaluation_step_eq_rank_increment _ hp n).symm).le

/-- Off the divisor, extracting a jet from a sufficiently extended generated level gives the corresponding jet of the saturated family. -/
theorem divisor_span_jet_eq_generated_jet {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hoff : D.IsOffDivisor (firstRowKernelVector g)) (e q j : ℕ) (hj : q ≤ j) :
    (D.monomialGeneratedLevel e (e + j)).map (jetExtractionMatrix g q _) = (D.saturatedDivisorFamily e).jetFiber g q := by
  refine eq_of_le_of_rank_ge ?_ ?_
  · rw [jet_extract_map_eq_trunc_comap hg]
    exact le_iSup_of_le (e + j)
      (subspace_map_mono _ (subspace_pullback_mono _ (divisor_span_le_generated D (le_add_right e j))))
  rcases exists_eq_add_of_le hj with ⟨j, rfl⟩
  rw [SaturatedGradedFamily.rank_jet_fiber _ hg, divisor_generated_rank_eq_slope, add_comm q j, ← add_assoc]
  have hpow (r : ℕ) :
      (monomialGeneratedLevel D e (e + j + r)).pullbackTensorValuation
        (polynomialMulMatrix (rowLinearPolynomial g 0 ^ r) (e + j) (e + j + r)) = monomialGeneratedLevel D e (e + j) := by
    induction r with
    | zero => simp [polynomial_mul_one_square, subspace_pullback_one]
    | succ r ih =>
      rw [← add_assoc, pow_succ', ← polynomial_mul_matrix_mul _
        ((Nat.add_le_add_right (row_linear_polynomial_pow_degree_le g 0 r) _).trans_eq (add_comm _ _)),
        ← subspace_pullback_pullback_eq_mul]
      have h := divisor_span_comap_off_divisor D hoff (show e ≤ e + j + r by omega)
      simp only [firstRowKernelVector, neg_neg, linear_mul_matrix_eq_polynomial_mul] at h
      erw [h, ih]
  have h := rank_eq_kernel_part_add_image_rank (pullback_bot_polynomial_mul_matrix
    (pow_ne_zero q (first_row_polynomial_ne_zero hg)) (e + j) q (row_linear_polynomial_pow_degree_le g 0 q))
    (jet_kernel_eq_row_pow_image hg q (e + j)) (monomialGeneratedLevel D e (e + j + q))
  rw [hpow q, add_assoc,
    divisor_span_rank_eq_add_slope, divisor_span_rank_eq_add_slope] at h
  rw [add_assoc]
  push_cast at h
  linarith

theorem divisor_generated_le_of_level_le {e : ℕ} {𝔟} (h : D.divisorConstrainedLevel e ≤ 𝔟.b e) : D.saturatedDivisorFamily e ≤ 𝔟 := by
  have key {E} (hE : E ≤ e) : divisorConstrainedLevel D E ≤ 𝔟.b E := by
    rcases exists_eq_add_of_le hE with ⟨i, rfl⟩
    rw [← (HasPolynomialPullback.polynomial_pullback_X_pow 𝔟.sat i).comap_eq E _ rfl]
    exact subspace_map_le_iff_le_pullback.1 (le_trans
      (map_X_pow_le_of_linear_mul_stable D.divisor_levels_linear_mul_stable E i i le_rfl) h)
  refine subspace_le_iff_coe_le.2 fun e' ↦ ?_
  rcases eq_zero_or_pos e' with rfl | hn
  · exact (subspace_eq_of_isEmpty_index _ _).le
  rw [← (has_polynomial_pullback_row_pow_prod 𝔟 _ D.det).comap_eq e' _
    (congrArg (e' + ·) D.two_mul_total_radius_eq_sum)]
  exact subspace_pullback_mono _ (le_trans (monomial_span_mono (key (min_le_left _ _)) _)
    (monomial_span_le_of_linear_mul_stable 𝔟.sat.mul (by omega)))

theorem divisor_step_range_finite : (Set.range fun a ↦ D.saturatedDivisorFamily (D.signedRelRank a)).Finite :=
  ((Set.finite_Iic (2 * totalWindowRadius D + 1)).image D.saturatedDivisorFamily).subset (by
      rintro _ ⟨a, rfl⟩
      refine ⟨min (signedRelRank D a) _, Set.mem_Iic.2 (min_le_right _ _), ?_⟩
      ext1
      funext
      simp [saturatedDivisorFamily, divisorGeneratedFamily])
theorem divisor_filtration_antitone : Antitone fun a ↦ D.saturatedDivisorFamily (D.signedRelRank a) :=
  fun _ _ h ↦ subspace_le_iff_coe_le.2 (divisor_generated_monotone D (toNat_le_toNat (by gcongr)))
theorem divisor_filtration_step_left_const (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.saturatedDivisorFamily (D.signedRelRank s) = D.saturatedDivisorFamily (D.signedRelRank a) :=
  (divisor_degree_index_left_const D a).imp fun _ ⟨hε, h⟩ ↦ ⟨hε, fun s hs ↦ congrArg _ (h s hs)⟩
theorem exists_divisor_step_eq_top : ∃ a, D.saturatedDivisorFamily (D.signedRelRank a) = const ⊤ :=
  ⟨-totalWindowRadius D, by
      ext1
      funext n
      rw [const_top_family_apply]
      exact divisor_generated_eq_top_of_radius_lt D (by simp [signedRelRank, ceil_neg]; omega) n⟩
theorem exists_divisor_step_eq_bot : ∃ a, D.saturatedDivisorFamily (D.signedRelRank a) = const ⊥ :=
  ⟨totalWindowRadius D + 1, by
      ext1
      funext n
      simpa [signedRelRank, saturatedDivisorFamily, const_bot_family_apply] using divisor_generated_zero_eq_bot D n⟩
/-- The finite filtration whose levels are the saturated graded families generated by the corresponding divisor-constrained coefficient spaces. -/
def divisorFiltration : FiniteGradedFamilyFiltration M :=
  ⟨fun a ↦ D.saturatedDivisorFamily (D.signedRelRank a), D.divisor_step_range_finite, fun _ ↦ D.divisor_generated_has_bounded_defect _, D.divisor_filtration_antitone, D.divisor_filtration_step_left_const, D.exists_divisor_step_eq_top, D.exists_divisor_step_eq_bot⟩
abbrev h (D : DivisorFiltrationData M k) (hTotalValuationOne : M.totalValuation = 1) := D.divisorFiltration
end DivisorFiltrationData
end PolynomialFiltrations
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
open SubspaceSystem SubspaceSystem.Sub

open RankedSubspaceSystem ValuedFiltration
open ValuedFiltration
theorem matrix_action_trunc_eq_ite q e x i :
    generated_subspace_action M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [generated_subspace_action_apply]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨i, h⟩ fun j hj ↦ ?_] <;> simp [trunc]
    exact fun e ↦ absurd (Fin.ext e.symm) hj
  · exact Finset.sum_eq_zero fun j _ ↦ by simp [trunc, show (i : ℕ) ≠ j by omega]

theorem matrix_action_X_pow_one_eq_cons q x :
    generated_subspace_action M.W (polynomialMulMatrix (X ^ 1 : K[X]) q (q + 1)) x = Fin.cons 0 x := by
  funext r
  refine Fin.cases ?_ (fun r ↦ ?_) r <;>
    simp [generated_subspace_action_apply, polynomialMulMatrix, coeff_X_pow, Fin.val_eq_val]

namespace SaturatedGradedFamily
variable (𝔟 : SaturatedGradedFamily M) {g : Matrix (Fin 2) (Fin 2) K}

/-- The rank of the intersection of a jet fiber with a prescribed coordinate product. -/
def jetIntersectionRank (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (X : ℕ → M.Sub Unit) :=
  subspaceRank (M := M) (𝔟.jetFiber g q ⊓ coordinateProduct fun i : Fin q ↦ X i)

theorem jet_intersection_rank_zero (X : ℕ → M.Sub Unit) : 𝔟.jetIntersectionRank g 0 X = 0 := by
  rw [jetIntersectionRank, subspace_eq_of_isEmpty_index (_ ⊓ _) ⊤, rank_top_eq_card_mul_system_rank]
  simp

theorem jet_intersection_rank_succ_of_top (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X q = ⊤) :
    𝔟.jetIntersectionRank g (q + 1) X = 𝔟.jetIntersectionRank g q X + 𝔟.endomorphismRank := by
  have hD : (coordinateProduct fun i : Fin (q + 1) ↦ X i) =
      (coordinateProduct fun i : Fin q ↦ X i).pullbackTensorValuation (trunc K q (q + 1)) := by
    refine subspace_eq_of_mem_iff fun x ↦ ?_
    rw [mem_subspace_pullback, mem_coordinate_product_iff, mem_coordinate_product_iff, Fin.forall_fin_succ']
    simp [matrix_action_trunc_eq_ite, h]
    rfl
  have shift_scale_tendsto_atTop := rank_eq_matrix_image_add_kernel (trunc K q (q + 1)) (𝔟.jetFiber g (q + 1))
  rw [𝔟.trunc_map_jet_fiber_eq hg q.le_succ, 𝔟.rank_jet_fiber hg, 𝔟.rank_jet_fiber hg] at shift_scale_tendsto_atTop
  unfold jetIntersectionRank
  rw [hD, rank_eq_matrix_image_add_kernel (trunc K q (q + 1)) (𝔟.jetFiber g (q + 1) ⊓ _), subspace_inf_pullback_map,
    𝔟.trunc_map_jet_fiber_eq hg q.le_succ, inf_assoc, ← subspace_pullback_inf, inf_bot_eq]
  push_cast at shift_scale_tendsto_atTop
  linarith

theorem jet_intersection_rank_succ_of_bot (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X 0 = ⊥) :
    𝔟.jetIntersectionRank g (q + 1) X = 𝔟.jetIntersectionRank g q fun i ↦ X (i + 1) := by
  have hD : (coordinateProduct fun i : Fin q ↦ X (i + 1)) =
      (coordinateProduct fun i : Fin (q + 1) ↦ X i).pullbackTensorValuation (polynomialMulMatrix (Polynomial.X ^ 1 : K[X]) q (q + 1)) := by
    refine subspace_eq_of_mem_iff fun x ↦ ?_
    rw [mem_subspace_pullback, mem_coordinate_product_iff, mem_coordinate_product_iff, matrix_action_X_pow_one_eq_cons, Fin.forall_fin_succ]
    simp
    exact fun _ ↦ (X 0).1.zero_mem
  have hle : (coordinateProduct fun i : Fin (q + 1) ↦ X i) ≤
      SubspaceSystem.Sub.map (polynomialMulMatrix (Polynomial.X ^ 1 : K[X]) q (q + 1)) ⊤ := fun y hy ↦ by
    have h0 : (fun _ : Unit ↦ y 0) = 0 := by simpa [h, mem_subspace_bot_iff] using (mem_coordinate_product_iff _ _).1 hy 0
    replace h0 : y 0 = 0 := congrFun h0 ()
    exact ⟨Fin.tail y, mem_subspace_top _, by rw [matrix_action_X_pow_one_eq_cons, ← h0, Fin.cons_self_tail]⟩
  unfold jetIntersectionRank
  rw [hD, ← 𝔟.jet_fiber_comap_X_pow hg q 1, ← subspace_pullback_inf, ← rank_matrix_map_of_trivial_kernel (GradedMatrixCalculus.pullback_bot_X_pow_matrix 1 q),
    map_pullback_eq_range_inf, inf_eq_right.2 (inf_le_right.trans hle)]

theorem jet_intersection_rank_add_of_top_tail (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i ≥ q, X i = ⊤) n :
    𝔟.jetIntersectionRank g (q + n) X = 𝔟.jetIntersectionRank g q X + n * 𝔟.endomorphismRank := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, 𝔟.jet_intersection_rank_succ_of_top hg (h _ (by omega)), ih]
    push_cast
    ring

theorem jet_intersection_rank_add_of_bot_prefix (hg : g.det ≠ 0) (q : ℕ) {n : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i < n, X i = ⊥) :
    𝔟.jetIntersectionRank g (q + n) X = 𝔟.jetIntersectionRank g q fun i ↦ X (i + n) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    rw [← add_assoc, 𝔟.jet_intersection_rank_succ_of_bot hg (h 0 (by omega)), ih fun i hi ↦ h _ (by omega)]
    simp only [add_assoc]


end SaturatedGradedFamily
end PolynomialFiltrations
namespace PolynomialFiltrations
open ValuedFiltration
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}
open RankedSubspaceSystem ValuedFiltration

private theorem integral_eq_add_of_shifted_tail {f f' : ℝ → ℝ} (hf : Integrable f) R (low : ∀ a ≤ R, f' a = f a)
    (high : ∀ a > R, f' a = f (a - 1)) : ∫ a, f' a = (∫ a, f a) + ∫ a in (R - 1)..R, f a := by
  have e : f' = fun a ↦ (Set.Iic R).indicator f a + (Set.Ioi (R - 1)).indicator f (a - 1) := by
    funext a
    rcases le_or_gt a R with h | h
    · simp [h, h.not_gt, low a h]
    · simp [h, h.not_ge, high a h]
  rw [e, integral_add (hf.indicator measurableSet_Iic) ((hf.indicator measurableSet_Ioi).comp_sub_right 1),
    integral_sub_right_eq_self (fun a ↦ (Set.Ioi (R - 1)).indicator f a), integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi, ← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn,
    ← intervalIntegral.integral_Iic_add_Ioi (b := R - 1) hf.integrableOn hf.integrableOn]
  ring

private theorem tendsto_div_nat_of_eventually_add {c : ℕ → ℝ} {N : ℕ} {m} (h : ∀ q ≥ N, c (q + 1) = c q + m) :
    Tendsto (fun q : ℕ ↦ c q / q) atTop (𝓝 m) := by
  have lin : ∀ q ≥ N, c q = c N + (q - N) * m := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => simp
    | succ q hq ih => rw [h q hq, ih]; push_cast; ring
  have lim := (tendsto_const_div_atTop_nhds_zero_nat (c N - N * m)).const_add m
  refine (add_zero m ▸ lim).congr' ((eventually_gt_atTop N).mono fun q hq ↦ ?_)
  have : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  dsimp only
  rw [lin q hq.le]
  field_simp
  ring

/-- Uniform approximation by convergent real sequences implies convergence of the approximated sequence. -/
private theorem exists_tendsto_of_uniform_approx {ι} {l : Filter ι} [l.NeBot] {c : ι → ℝ}
    (h : ∀ ε > 0, ∃ (c' : ι → ℝ) (m : ℝ), Tendsto c' l (𝓝 m) ∧ ∀ q, |c q - c' q| ≤ ε) :
    ∃ m, Tendsto c l (𝓝 m) := by
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩)
  obtain ⟨c', m, hm, hc⟩ := h (ε / 4) (by positivity)
  refine ⟨_, image_mem_map (hm.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))), ?_⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hs hs' ⊢
  have h₁ := abs_le.1 (hc s)
  have h₂ := abs_le.1 (hc s')
  rw [abs_lt] at hs hs' ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, hs.1, hs.2, hs'.1, hs'.2]

section
variable {J : Type} [Fintype J]
theorem dist_sq_coordinate_product (x y : J → M.F) : dist (coordinateFiltrationProduct x) (coordinateFiltrationProduct y) ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  simp only [dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, cone_pairing_coordinate_product]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

theorem product_subspace_filtration_eq (S : J → M.Sub Unit) : unitStep (coordinateProduct S) = coordinateFiltrationProduct fun j ↦ unitStep (S j) := by
  ext1; funext a
  show _ = coordinateProduct fun j ↦ (unitStep (S j)).step a
  by_cases h0 : a ≤ 0 <;> by_cases h1 : a ≤ 1 <;> simp [step_unit_step, h0, h1, coordinate_product_top, coordinate_product_bot]
end

theorem shifted_filtration_product_step (z : M.F) q a : (shiftedFiltrationProduct z q).step a = coordinateProduct fun i : Fin q ↦ z.step (a - (i : ℕ)) := by
  simp only [shiftedFiltrationProduct, ← step_translate_levels]
  rfl

theorem dist_shifted_product_eq_sqrt_mul (z z' : M.F) q : dist (shiftedFiltrationProduct z q) (shiftedFiltrationProduct z' q) = √q * dist z z' := by
  rw [← Real.sqrt_sq dist_nonneg, shiftedFiltrationProduct, shiftedFiltrationProduct, dist_sq_coordinate_product]
  simp only [dist_translate_translate_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sqrt_mul q.cast_nonneg, Real.sqrt_sq dist_nonneg]

theorem integral_filtration_has_support {z : M.F} {R} (h : IsBoundedIntegralFiltration z R) : z.HasPrimeSupportInClosedInterval R := by
  refine ⟨fun a ha ↦ eq_top_iff.2 (h.2.1 ▸ z.anti ha), fun a ha ↦ ?_⟩
  have c : (R : ℝ) + 1 ≤ ⌈a⌉ := by
    exact_mod_cast (Int.add_one_le_iff.2 (Int.lt_ceil.2 (by exact_mod_cast ha)) : (R : ℤ) + 1 ≤ ⌈a⌉)
  rw [h.1 a]
  exact eq_bot_iff.2 (h.2.2 ▸ z.anti c)

namespace SaturatedGradedFamily
variable (𝔟 : SaturatedGradedFamily M) {g : Matrix (Fin 2) (Fin 2) K}

/-- The difference of pairings of a fixed jet fiber with the shifted product of a filtration and that of the zero filtration. -/
def finiteShiftedJetPairing g z q :=
  conePairing (shiftedFiltrationProduct z q) (unitStep (𝔟.jetFiber g q)) - conePairing (shiftedFiltrationProduct (0 : M.F) q) (unitStep (𝔟.jetFiber g q))

/-- The rank of a jet fiber intersected with the coordinate product of the filtration's shifted steps. -/
def shiftedStepJetRank (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z : M.F) a := 𝔟.jetIntersectionRank g q fun i ↦ z.step (a - i)

theorem integrable_shifted_jet_rank_diff g (q : ℕ) z z' :
    Integrable fun a ↦ 𝔟.shiftedStepJetRank g q z a - 𝔟.shiftedStepJetRank g q z' a := by
  refine ((integrable_centered_val_inf_step (𝔟.jetFiber g q) (shiftedFiltrationProduct z q)).sub
    (integrable_centered_val_inf_step (𝔟.jetFiber g q) (shiftedFiltrationProduct z' q))).congr (.of_forall fun a ↦ ?_)
  simp only [Pi.sub_apply, shifted_filtration_product_step, sub_sub_sub_cancel_right] <;> rfl

theorem finite_pairing_sub_eq_integral_rank_sub g (z z' : M.F) q :
    𝔟.finiteShiftedJetPairing g z q - 𝔟.finiteShiftedJetPairing g z' q = ∫ a, (𝔟.shiftedStepJetRank g q z a - 𝔟.shiftedStepJetRank g q z' a) := by
  rw [finiteShiftedJetPairing, finiteShiftedJetPairing, sub_sub_sub_cancel_right, cone_pairing_comm, cone_pairing_comm (shiftedFiltrationProduct z' q), pairing_unit_step_eq_integral_val_inf,
    pairing_unit_step_eq_integral_val_inf, ← integral_sub (integrable_centered_val_inf_step _ _) (integrable_centered_val_inf_step _ _)]
  simp only [shifted_filtration_product_step, sub_sub_sub_cancel_right] <;> rfl

theorem finite_shifted_jet_pairing_zero g q : 𝔟.finiteShiftedJetPairing g 0 q = 0 := sub_self _

/-- The centered finite pairing equals the integral of the difference of the relevant rank profiles. -/
theorem finite_shifted_pairing_eq_integral g (z : M.F) q :
    𝔟.finiteShiftedJetPairing g z q = ∫ a, (𝔟.shiftedStepJetRank g q z a - 𝔟.shiftedStepJetRank g q 0 a) := by
  rw [← finite_pairing_sub_eq_integral_rank_sub, finite_shifted_jet_pairing_zero, sub_zero]

variable (hg : g.det ≠ 0)
include hg

theorem shifted_step_jet_rank_add_below {z : M.F} {R : ℝ} (hz : z.HasPrimeSupportInClosedInterval R) {q : ℕ} {a} (h : a ≤ q - R) n :
    𝔟.shiftedStepJetRank g (q + n) z a = 𝔟.shiftedStepJetRank g q z a + n * 𝔟.endomorphismRank :=
  𝔟.jet_intersection_rank_add_of_top_tail hg (fun i hi ↦ hz.low _ (by have : (q : ℝ) ≤ i := (by exact_mod_cast hi); linarith)) n

theorem shifted_step_jet_rank_succ_above {z : M.F} {R : ℝ} (hz : z.HasPrimeSupportInClosedInterval R) q {a} (h : R < a) :
    𝔟.shiftedStepJetRank g (q + 1) z a = 𝔟.shiftedStepJetRank g q z (a - 1) := by
  rw [shiftedStepJetRank, 𝔟.jet_intersection_rank_succ_of_bot hg (X := fun i : ℕ ↦ z.step (a - i)) (by simpa using hz.high a h)]
  simp [shiftedStepJetRank, sub_add_eq_sub_sub_swap]

theorem zero_step_jet_rank_eq_on_unit_interval {R : ℕ} {a : ℝ} (h : a ∈ Set.Ioc (R - 1 : ℝ) R) : 𝔟.shiftedStepJetRank g (2 * R) 0 a = R * 𝔟.endomorphismRank := by
  rw [two_mul, 𝔟.shifted_step_jet_rank_add_below hg zero_filtration_support_zero (q := R) (a := a) (by simpa using h.2) R]
  simpa [shiftedStepJetRank, 𝔟.jet_intersection_rank_zero] using 𝔟.jet_intersection_rank_add_of_bot_prefix hg 0 (n := R) (X := fun i : ℕ ↦ (0 : M.F).step (a - i)) fun i hi ↦ by
    rw [zero_filtration_step, ite_eq_right (not_le.2 (by linarith [h.1, show (i : ℝ) + 1 ≤ R by exact_mod_cast hi]))]

/-- Once the jet length covers the support width, increasing it by one adds a fixed integral of the intersection rank. -/
theorem finite_jet_pairing_succ_of_support {z : M.F} {R : ℕ} (hz : z.HasPrimeSupportInClosedInterval R) {q : ℕ} (hq : 2 * R ≤ q) : 𝔟.finiteShiftedJetPairing g z (q + 1) =
    𝔟.finiteShiftedJetPairing g z q + ∫ a in (R - 1 : ℝ)..R, (𝔟.shiftedStepJetRank g (2 * R) z a - R * 𝔟.endomorphismRank) := by
  have h0 : (0 : M.F).HasPrimeSupportInClosedInterval R := zero_filtration_support_zero.mono (Nat.cast_nonneg R)
  have hq' : (R : ℝ) ≤ q - R := by linarith [show (2 * R : ℝ) ≤ q by exact_mod_cast hq]
  rw [finite_shifted_pairing_eq_integral, finite_shifted_pairing_eq_integral]
  refine (integral_eq_add_of_shifted_tail (𝔟.integrable_shifted_jet_rank_diff g q z 0) R (fun a ha ↦ ?_) (fun a ha ↦ ?_)).trans
    (congrArg _ (intervalIntegral.integral_congr_ae (.of_forall fun a ha ↦ ?_)))
  · rw [𝔟.shifted_step_jet_rank_add_below hg hz (ha.trans hq') 1, 𝔟.shifted_step_jet_rank_add_below hg h0 (ha.trans hq') 1]
    ring
  · rw [𝔟.shifted_step_jet_rank_succ_above hg hz q ha, 𝔟.shifted_step_jet_rank_succ_above hg h0 q ha]
  rw [Set.uIoc_of_le (by linarith)] at ha
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
  have le : a ≤ ((2 * R : ℕ) : ℝ) - R := by push_cast; linarith [ha.2]
  rw [𝔟.shifted_step_jet_rank_add_below hg hz le, 𝔟.shifted_step_jet_rank_add_below hg h0 le, 𝔟.zero_step_jet_rank_eq_on_unit_interval hg ha]
  ring

theorem normalized_jet_pairing_dist_bound (z z' : M.F) q :
    |𝔟.finiteShiftedJetPairing g z q / q - 𝔟.finiteShiftedJetPairing g z' q / q| ≤ √𝔟.endomorphismRank * dist z z' := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp
    positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hn : radialNorm (unitStep (𝔟.jetFiber g q)) = √q * √𝔟.endomorphismRank := by
    rw [← Real.sqrt_mul hq'.le, ← 𝔟.rank_jet_fiber hg q, ← Real.sqrt_sq (radial_norm_nonneg (unitStep (𝔟.jetFiber g q))),
      radial_norm_unit_step_sq]
    rfl
  rw [← sub_div, abs_div, abs_of_pos hq', div_le_iff₀ hq', finiteShiftedJetPairing, finiteShiftedJetPairing, sub_sub_sub_cancel_right,
    cone_pairing_comm (shiftedFiltrationProduct z q), cone_pairing_comm (shiftedFiltrationProduct z' q)]
  refine (abs_pairing_sub_le_norm_mul_dist _ _ _).trans (le_of_eq ?_)
  rw [hn, dist_shifted_product_eq_sqrt_mul]
  linear_combination (√𝔟.endomorphismRank * dist z z') * Real.mul_self_sqrt hq'.le

/-- For a bounded filtration, the normalized finite pairing tends to a one-unit integral of the intersection rank with its base correction. -/
theorem tendsto_jet_pairing_of_bounded_support {z} {R : ℕ} (hz : z.HasPrimeSupportInClosedInterval R) : Tendsto (fun q : ℕ ↦ 𝔟.finiteShiftedJetPairing g z q / q)
    atTop (𝓝 (∫ a in (R - 1 : ℝ)..R, (𝔟.shiftedStepJetRank g (2 * R) z a - R * 𝔟.endomorphismRank))) :=
  tendsto_div_nat_of_eventually_add fun _ hq ↦ 𝔟.finite_jet_pairing_succ_of_support hg hz hq

/-- The normalized finite shifted pairings converge to the asymptotic jet pairing. -/
theorem tendsto_normalized_jet_pairing (z : M.F) : Tendsto (fun q : ℕ ↦ 𝔟.finiteShiftedJetPairing g z q / q) atTop (𝓝 (𝔟.asymptoticJetPairing g z)) := by
  refine tendsto_nhds_limUnder (exists_tendsto_of_uniform_approx fun ε hε ↦ ?_)
  obtain ⟨n, hn⟩ := (((tendsto_truncate_range_atTop z).comp tendsto_natCast_atTop_atTop).eventually
    (Metric.ball_mem_nhds z (by positivity : 0 < ε / (√𝔟.endomorphismRank + 1)))).exists
  refine ⟨_, _, 𝔟.tendsto_jet_pairing_of_bounded_support hg (R := n) (by simpa using bounded_support_truncate_range z n), fun q ↦ ?_⟩
  refine (𝔟.normalized_jet_pairing_dist_bound hg z _ q).trans
    ((mul_le_mul_of_nonneg_left (Metric.mem_ball'.1 hn).le (Real.sqrt_nonneg _)).trans ?_)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  linarith

/-- For a bounded filtration, the asymptotic pairing is the integral over the final unit interval of the corrected jet rank. -/
theorem asymptotic_jet_pairing_eq_interval_int {z} {R : ℕ} (hz : z.HasPrimeSupportInClosedInterval R) :
    𝔟.asymptoticJetPairing g z = ∫ a in (R - 1 : ℝ)..R, (𝔟.shiftedStepJetRank g (2 * R) z a - R * 𝔟.endomorphismRank) :=
  tendsto_nhds_unique (𝔟.tendsto_normalized_jet_pairing hg z) (𝔟.tendsto_jet_pairing_of_bounded_support hg hz)

theorem abs_asymptotic_jet_pairing_sub_le z z' : |𝔟.asymptoticJetPairing g z - 𝔟.asymptoticJetPairing g z'| ≤ √𝔟.endomorphismRank * dist z z' :=
  le_of_tendsto ((𝔟.tendsto_normalized_jet_pairing hg z).sub (𝔟.tendsto_normalized_jet_pairing hg z')).abs
    (.of_forall fun q ↦ 𝔟.normalized_jet_pairing_dist_bound hg z z' q)

end SaturatedGradedFamily
open SubspaceSystem SubspaceSystem.Sub

section WeightedRelation
variable {u : Matrix (Fin 2) (Fin 2) K}

private def pairedMeet (u : Matrix (Fin 2) (Fin 2) K) (q e : ℕ) : Matrix (Fin q) (Fin q) K := fun i j ↦
  (rowLinearPolynomial u 0 ^ (j : ℕ) * rowLinearPolynomial u 1 ^ (e - 1 - j)).coeff i

private theorem coeff_row_basis_of_upper_right_zero (hu : u 0 1 = 0) i j n : (rowLinearPolynomial u 0 ^ j * rowLinearPolynomial u 1 ^ n).coeff i =
    if j ≤ i then u 0 0 ^ j * (rowLinearPolynomial u 1 ^ n).coeff (i - j) else 0 := by
  rw [show rowLinearPolynomial u 0 ^ j = C (u 0 0 ^ j) * X ^ j by simp [rowLinearPolynomial, hu, mul_pow], mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

private theorem trunc_mul_substitution_matrix (hu : u 0 1 = 0) {q e : ℕ} (h : q ≤ e) :
    trunc K q e * homogeneousSubstitutionMatrix u e = pairedMeet u q e * trunc K q e := by
  ext i j
  simp only [Matrix.mul_apply, trunc, boole_mul, mul_boole]
  rw [Finset.sum_eq_single ⟨i, i.2.trans_le h⟩ (by grind) (by simp)]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (by grind) (by simp)]
    simp [homogeneousSubstitutionMatrix, pairedMeet]
  · rw [Finset.sum_eq_zero (by grind)]
    simp only [homogeneousSubstitutionMatrix, coeff_row_basis_of_upper_right_zero hu, ite_eq_right_iff]
    omega

private theorem truncated_substitution_det_ne_zero (hu : u 0 1 = 0) (hd : u.det ≠ 0) q e : (pairedMeet u q e).det ≠ 0 := by
  obtain ⟨hFirstComponentCondition, hSecondComponentCondition⟩ : u 0 0 ≠ 0 ∧ u 1 1 ≠ 0 := by simpa [Matrix.det_fin_two, hu] using hd
  rw [Matrix.det_of_isLowerTriangular]
  · refine Finset.prod_ne_zero_iff.2 fun i _ ↦ ?_
    simp [pairedMeet, coeff_row_basis_of_upper_right_zero hu, coeff_zero_eq_eval_zero]
    simp [rowLinearPolynomial, hFirstComponentCondition, hSecondComponentCondition]
  · intro i j hij
    simp only [pairedMeet, coeff_row_basis_of_upper_right_zero hu]
    exact if_neg (not_le.2 hij)

private theorem jet_intersection_rank_triangular_le (𝔟 : SaturatedGradedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hu : u 0 1 = 0)
    (hd : u.det ≠ 0) q {X} (hX : Monotone X) : 𝔟.jetIntersectionRank (u * g) q X ≤ 𝔟.jetIntersectionRank g q X := by
  classical
  set D : M.Sub (Fin q) := coordinateProduct fun i : Fin q ↦ X i
  set A : ℕ → M.Sub (Fin q) := fun e ↦ ((𝔟.b e).pullbackTensorValuation (homogeneousSubstitutionMatrix (u * g) e)).map (trunc K q e)
  have hA := 𝔟.chart_trunc_images_monotone (g := u * g) (by simp [hd, hg]) q
  set F : ℕ → M.Sub (Fin q) := fun e ↦ D ⊓ A e
  have hF : Monotone F := fun a b h ↦ inf_le_inf_left D (hA h)
  have hComparisonUpperBound : ∀ e, subspaceRank (F e) ≤ 𝔟.jetIntersectionRank g q X := fun e ↦ by
    refine (strictMono_subspace_rank.monotone (hF (Nat.le_add_right e q))).trans ?_
    rw [← rank_matrix_map_of_trivial_kernel (GradedMatrixCalculus.pullback_bot_of_det_ne (truncated_substitution_det_ne_zero hu hd q (e + q)))]
    refine strictMono_subspace_rank.monotone ((matrix_map_inf_le _ _ _).trans ?_)
    refine le_inf (inf_le_right.trans ?_) (inf_le_left.trans (PolynomialFamilyGeneration.triangular_map_coordinate_family_le hX fun i j h ↦ by
      simp only [pairedMeet, coeff_row_basis_of_upper_right_zero hu]; exact if_neg h.not_ge))
    simp only [A, subspace_map_map_eq_mul, homogeneous_substitution_matrix_mul, ← subspace_pullback_pullback_eq_mul]
    rw [← trunc_mul_substitution_matrix hu (Nat.le_add_left q e), ← subspace_map_map_eq_mul]
    exact (subspace_map_mono _ (matrix_map_comap_le _ _)).trans (le_iSup_of_le (e + q) le_rfl)
  obtain ⟨b, hb, hlim⟩ := rank_limit_of_monotone_subspaces F hF ⟨_, Set.forall_mem_range.2 hComparisonUpperBound⟩
  rw [SaturatedGradedFamily.jetIntersectionRank, inf_comm]
  erw [NormalizedCompleteValuedLattice.inf_iSup_eq_of_directed hA.directed_le D]
  exact (strictMono_subspace_rank.monotone (iSup_le hb)).trans (le_of_tendsto' hlim hComparisonUpperBound)

private theorem jet_intersection_rank_le_of_row_smul (𝔟 : SaturatedGradedFamily M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) q {X} (hX : Monotone X) :
    𝔟.jetIntersectionRank g' q X ≤ 𝔟.jetIntersectionRank g q X := by
  have hgu := hg.isUnit
  have hu : (g' * g⁻¹) 0 1 = 0 := by
    simp only [Matrix.mul_apply, h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv g hgu]; simp
  simpa [Matrix.mul_assoc, Matrix.nonsing_inv_mul g hgu] using jet_intersection_rank_triangular_le 𝔟 hg hu (by simp [hg, hg']) q hX

/-- For a monotone coordinate product, the jet intersection rank depends only on the projective class of the first chart row. -/
theorem SaturatedGradedFamily.jet_intersection_rank_eq_of_row_smul (𝔟 : SaturatedGradedFamily M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) q {X} (hX : Monotone X) :
    𝔟.jetIntersectionRank g' q X = 𝔟.jetIntersectionRank g q X := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp [Matrix.det_fin_two, congrFun h 0, congrFun h 1] at hg'
  refine le_antisymm (jet_intersection_rank_le_of_row_smul 𝔟 hg hg' h q hX) (jet_intersection_rank_le_of_row_smul 𝔟 hg' hg (a := a⁻¹) ?_ q hX)
  simp [h, smul_smul, ha]
end WeightedRelation

theorem hom_app_coordinate_product {N : RankedSubspaceSystem.{0} K} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem) {J} [Fintype J] A :
    φ.app J (coordinateProduct A) = coordinateProduct (M := N) fun j ↦ φ.app Unit (A j) := by
  simp only [coordinateProduct, ← Finset.inf_univ_eq_iInf, Hom.subspace_hom_app_finset_inf]
  congr 1; funext j; exact φ.app_pullback_eq _ _

theorem SaturatedGradedFamily.jet_intersection_rank_hom_eq (𝔟 : SaturatedGradedFamily M) {N} φ
    (hφ : ∀ A : M.Sub Unit, subspaceRank (M := N) (φ.app Unit A) = subspaceRank A) g q
    (X : ℕ → M.Sub Unit) : (𝔟.hom φ).jetIntersectionRank g q (fun i ↦ φ.app Unit (X i)) = 𝔟.jetIntersectionRank g q X := by
  simp only [jetIntersectionRank, hom_jet_fiber 𝔟 φ hφ, ← hom_app_coordinate_product φ fun i : Fin q ↦ X i, ← Hom.subspace_hom_app_inf]
  exact hom_preserves_all_subspace_ranks φ hφ _ _

private theorem residue_index_lt_mul {p m} (j : Fin m) (r : Fin p) : p * j + r < p * m := by
  nlinarith [j.2, r.2]

private theorem mem_coordinate_pullback_iff {p m} (a : GradedSubspaceFamily M) (x : Fin (p * m) → M.W) :
    x ∈ (a.pull p (p * m)).1 ↔ ∀ r : Fin p, (fun j : Fin m ↦ x ⟨p * j + r, residue_index_lt_mul j r⟩) ∈ (a m).1 := by
  simp only [GradedSubspaceFamily.pull, mem_subspace_iInf_of_finite, mem_subspace_pullback]
  refine forall_congr' fun r ↦ ?_
  have hn : (p * m + p - 1 - r) / p = m := Nat.div_eq_of_lt_le (by grind) (by grind)
  have hact : generated_subspace_action M.W (residueCoordinateMatrix K p r (p * m)) x =
      (fun j : Fin m ↦ x ⟨p * j + r, residue_index_lt_mul j r⟩) ∘ Fin.cast hn := by
    funext j
    rw [generated_subspace_action_apply, Finset.sum_eq_single ⟨p * (Fin.cast hn j) + r, residue_index_lt_mul _ r⟩]
    · simp [residueCoordinateMatrix]
    · intro i _ hi
      simp only [residueCoordinateMatrix, ite_smul, one_smul, zero_smul, ite_eq_right_iff]
      grind
    · simp
  rw [hact]
  clear hact
  generalize (p * m + p - 1 - r) / p = n at hn ⊢
  subst hn
  rfl

/-- Frobenius pullback splits the jet intersection rank into the sum of the corresponding intersection ranks along the residue classes. -/
theorem SaturatedGradedFamily.frobenius_jet_intersection_rank_eq_sum (𝔟 : SaturatedGradedFamily M) (Λ : IsAdmissibleReindexing K) s m X :
    (𝔟.pull Λ).jetIntersectionRank (projectiveChartMatrix s) (Λ.q * m) X =
      ∑ r : Fin Λ.q, 𝔟.jetIntersectionRank (projectiveChartMatrix (Λ.up 1 s)) m fun j ↦ X (Λ.q * j + r) := by
  set q := Λ.q
  set J := 𝔟.jetFiber (projectiveChartMatrix (Λ.up 1 s))
  let e : Fin m × Fin q ≃ Fin (q * m) := finProdFinEquiv.trans (finCongr (Nat.mul_comm m q))
  have he : ∀ y : Fin m × Fin q, ((e y : Fin (q * m)) : ℕ) = q * y.1 + y.2 := fun y ↦ by
    simp [e, finProdFinEquiv_apply_val, add_comm]
  have hS : pullbackTensorValuation (reindexMatrix K e.symm) (GradedSubspaceFamily.pull q J (q * m) ⊓ coordinateProduct fun i : Fin (q * m) ↦ X i) =
      indexedSubspaceProduct fun r : Fin q ↦ J m ⊓ coordinateProduct fun j : Fin m ↦ X (q * j + r) := by
    ext y
    simp only [mem_pullback_reindex_matrix, coe_subspace_inf, Submodule.mem_inf, mem_indexed_subspace_product, mem_coordinate_pullback_iff, mem_coordinate_product_iff,
      Function.comp_apply]
    have hy : ∀ (j : Fin m) (r : Fin q) (h), y (e.symm ⟨q * j + r, h⟩) = y (j, r) := fun j r h ↦ by
      congr 1; rw [Equiv.symm_apply_eq]; exact Fin.ext (by rw [he])
    simp only [hy]
    rw [forall_and, ← e.forall_congr_right]
    simp [he, forall_comm (α := Fin m)]
  simp only [jetIntersectionRank, frobenius_pull_jet_fiber]
  rw [← rank_reindex_subspace e.symm, hS, subspace_rank_product_eq_sum]

end PolynomialFiltrations
namespace PolynomialFiltrations
open ValuedFiltration
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

open RankedSubspaceSystem in
private theorem inf_rank_increment_mono_left {ι} [Fintype ι] {J J' X X' : M.Sub ι} (h : J' ≤ J) (hX : X ≤ X') :
    subspaceRank (J' ⊓ X') - subspaceRank (J' ⊓ X) ≤ subspaceRank (J ⊓ X') - subspaceRank (J ⊓ X) := by
  have hm := subspace_rank_modular (J ⊓ X) (J' ⊓ X')
  rw [inf_inf_inf_comm, inf_eq_right.2 h, inf_eq_left.2 hX] at hm
  linarith [strictMono_subspace_rank.monotone (sup_le (inf_le_inf_left J hX) (inf_le_inf_right X' h))]

theorem geodesic_coordinate_filtration_product {J} [Fintype J] (x y : J → M.F) {t} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    geodesicInterpolate (coordinateFiltrationProduct x) (coordinateFiltrationProduct y) t = coordinateFiltrationProduct fun j ↦ geodesicInterpolate (x j) (y j) t := by
  have hD (u v : J → M.F) : dist (coordinateFiltrationProduct u) (coordinateFiltrationProduct v) = √(∑ j, dist (u j) (v j) ^ 2) := by
    rw [← dist_sq_coordinate_product, Real.sqrt_sq dist_nonneg]
  refine (eq_geodesic_interpolate_of_dist_le ht (le_of_eq ?_) (le_of_eq ?_)).symm <;>
    simp only [hD, dist_left_geodesic_interpolate _ _ ht, dist_geodesic_interpolate_right _ _ ht, mul_pow, ← Finset.mul_sum,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht.1, Real.sqrt_sq (sub_nonneg.2 ht.2)]

theorem shifted_filtration_product_translate (z : M.F) a q : shiftedFiltrationProduct (z.translateLevels a) q = (shiftedFiltrationProduct z q).translateLevels a :=
  ValuedFiltration.ext (funext fun b ↦ by simp only [step_translate_levels, shifted_filtration_product_step, sub_right_comm])

namespace SaturatedGradedFamily
variable (𝔟 upperGradedFamily : SaturatedGradedFamily M) {g : Matrix (Fin 2) (Fin 2) K}

theorem finite_shifted_jet_pairing_const (hg : g.det ≠ 0) (S : M.Sub Unit) (z : M.F) q :
    (const S).finiteShiftedJetPairing g z q = conePairing (ValuedFiltration.unitStep S) z * q := by
  simp [finiteShiftedJetPairing, jet_fiber_const S hg, product_subspace_filtration_eq, shiftedFiltrationProduct, cone_pairing_coordinate_product, ← Finset.sum_sub_distrib, pairing_translate_left,
    cone_pairing_comm z]
  ring

/-- Frobenius pullback, with both filtration and jet length scaled by its exponent, multiplies the finite pairing by the square of that exponent. -/
theorem finite_jet_pairing_frobenius_scale Λ s (m : ℕ) z :
    (𝔟.pull Λ).finiteShiftedJetPairing (projectiveChartMatrix s) ((Λ.q : ℝ≥0) • z) (Λ.q * m) =
      Λ.q * (Λ.q * 𝔟.finiteShiftedJetPairing (projectiveChartMatrix (Λ.up 1 s)) z m) := by
  set g' := projectiveChartMatrix (Λ.up 1 s)
  set F : ℝ → ℝ := fun b ↦ 𝔟.shiftedStepJetRank g' m z b - 𝔟.shiftedStepJetRank g' m 0 b
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  have hq' := hq.ne'
  have hF := 𝔟.integrable_shifted_jet_rank_diff g' m z 0
  have e w a : (𝔟.pull Λ).shiftedStepJetRank (projectiveChartMatrix s) (Λ.q * m) ((Λ.q : ℝ≥0) • w) a =
      ∑ r : Fin Λ.q, 𝔟.shiftedStepJetRank (projectiveChartMatrix (Λ.up 1 s)) m w ((a - (r : ℕ)) / Λ.q) := by
    simp only [shiftedStepJetRank, 𝔟.frobenius_jet_intersection_rank_eq_sum Λ s m, smul_filtration_step (mod_cast hq' : (Λ.q : ℝ≥0) ≠ 0)]
    congr! 4 with r j
    push_cast
    field_simp
    ring
  have key : ∀ a, (𝔟.pull Λ).shiftedStepJetRank (projectiveChartMatrix s) (Λ.q * m) ((Λ.q : ℝ≥0) • z) a -
      (𝔟.pull Λ).shiftedStepJetRank (projectiveChartMatrix s) (Λ.q * m) 0 a = ∑ r : Fin Λ.q, F ((a - (r : ℕ)) / Λ.q) := fun a ↦ by
    simpa [F, smul_cone_origin] using congrArg₂ (· - ·) (e z a) (e 0 a)
  have hr : ∀ r : ℝ, ∫ a, F ((a - r) / Λ.q) = Λ.q * ∫ b, F b := fun r ↦ by
    rw [integral_sub_right_eq_self (fun a ↦ F (a / Λ.q)) r, Measure.integral_comp_div F, abs_of_pos hq,
      smul_eq_mul]
  rw [finite_shifted_pairing_eq_integral, finite_shifted_pairing_eq_integral]
  simp_rw [key]
  rw [integral_finsetSum _ fun r _ ↦ (hF.comp_div hq').comp_sub_right _]
  simp [hr, F]

/-- A linear difference between two finite pairing sequences becomes a constant difference between their normalized limits. -/
theorem asymptotic_jet_pairing_eq_add_of_linear {N} {𝔠 : SaturatedGradedFamily N} {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hg' : g'.det ≠ 0) {z z' m} (h : ∀ q, 𝔠.finiteShiftedJetPairing g' z' q = 𝔟.finiteShiftedJetPairing g z q + m * q) :
    𝔠.asymptoticJetPairing g' z' = 𝔟.asymptoticJetPairing g z + m := by
  refine tendsto_nhds_unique (𝔠.tendsto_normalized_jet_pairing hg' z') (((𝔟.tendsto_normalized_jet_pairing hg z).add_const m).congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with q hq
  rw [h q, add_div, mul_div_cancel_right₀ _ (mod_cast hq)]

end SaturatedGradedFamily
/-- Translates a filtration by a real offset and samples its steps at integer ceilings. -/
abbrev shiftedIntegralRounding (z : M.F) (θ : ℝ) : M.F := (z.translateLevels θ).discretizeLevels 1 0 one_pos

theorem shifted_rounding_step (z : M.F) θ a : (shiftedIntegralRounding z θ).step a = z.step (⌈a⌉ - θ) := by
  simp [shiftedIntegralRounding]

theorem truncate_shifted_rounding_is_integral (z : M.F) θ (n : ℕ) : IsBoundedIntegralFiltration ((shiftedIntegralRounding z θ).truncateRange n) n := by
  refine ⟨fun a ↦ ?_, ?_, ?_⟩ <;> simp only [step_truncate_range, shifted_rounding_step, Int.ceil_intCast, NNReal.coe_natCast]
  · have e (k : ℤ) : (a ≤ k) = (((⌈a⌉ : ℤ) : ℝ) ≤ k) := by rw [Int.cast_le, Int.ceil_le]
    simp only [← Int.cast_natCast (R := ℝ) n, ← Int.cast_neg, e]
  · simp
  · split_ifs <;> first | rfl | linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]


section FiniteJetPairings
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 upperGradedFamily : SaturatedGradedFamily M) (c c' : FiniteGradedFamilyFiltration M)
/-- Replicating a convolution gives the convolution of the replicated first filtration with the direct sum of the second filtration. -/
theorem replicate_box_eq (z z' : M.F) (q : ℕ) : shiftedFiltrationProduct (z ⊞₂ z') q = shiftedFiltrationProduct z q ⊞₂ coordinateFiltrationProduct fun _ ↦ z' := by
  rw [shiftedFiltrationProduct, shiftedFiltrationProduct, coordinate_filtration_product_box]; simp only [translate_levels_box]
theorem dist_sq_replicate_eq (z z' : M.F) q : dist (shiftedFiltrationProduct z q) (shiftedFiltrationProduct z' q) ^ 2 = q * dist z z' ^ 2 := by
  rw [dist_shifted_product_eq_sqrt_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
theorem replicate_segment_eq (z z' : M.F) (q : ℕ) {t} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    shiftedFiltrationProduct (geodesicInterpolate z z' t) q = geodesicInterpolate (shiftedFiltrationProduct z q) (shiftedFiltrationProduct z' q) t := by
  rw [shiftedFiltrationProduct, shiftedFiltrationProduct, shiftedFiltrationProduct, geodesic_coordinate_filtration_product _ _ ht]; congr 1; funext i
  exact isometry_map_geodesic_interpolate (isometry_translate_filtration ((i : ℕ) : ℝ)) z z' ht
theorem FiniteGradedFamilyFiltration.degree_defect_nonneg : 0 ≤ c.degreeDefect := integral_nonneg fun a ↦ (c.step a).degree_defect_nonneg
include hg
/-- The normalized difference of replicated jet pairings converges to the slope pairing. -/
theorem SaturatedGradedFamily.tendsto_normalized_cone_jet_pairing z : Tendsto (fun q : ℕ ↦ (conePairing (shiftedFiltrationProduct z q) (ValuedFiltration.unitStep (𝔟.jetFiber g q)) -
    conePairing (shiftedFiltrationProduct (0 : M.F) q) (ValuedFiltration.unitStep (𝔟.jetFiber g q))) / q) atTop (𝓝 (𝔟.asymptoticJetPairing g z)) := 𝔟.tendsto_normalized_jet_pairing hg z
/-- The asymptotic slope pairing agrees with the finite calculation at a cutoff for the input filtration. -/
theorem SaturatedGradedFamily.slope_pairing_eq_at_cutoff {z : M.F} {R} (hz : IsBoundedIntegralFiltration z R) : 𝔟.asymptoticJetPairing g z = 𝔟.finiteJetPairing g z R := by
  rw [𝔟.asymptotic_jet_pairing_eq_interval_int hg (integral_filtration_has_support hz), intervalIntegral.integral_congr_ae
    (g := fun _ ↦ 𝔟.finiteJetPairing g z R) (.of_forall fun a ha ↦ ?_)]
  · simp
  rw [Set.uIoc_of_le (by linarith)] at ha
  have key (i : Fin (2 * R)) : z.step (a - (i : ℕ)) = z.step (R - (i : ℕ)) := by
    have c : ⌈a - ((i : ℕ) : ℝ)⌉ = (R : ℤ) - (i : ℕ) := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith [ha.1, ha.2]
    rw [hz.1, c]; push_cast; rfl
  simp only [shiftedStepJetRank, jetIntersectionRank, finiteJetPairing, integralStepWindow, key]
theorem FiniteGradedFamilyFiltration.slope_pairing_eq_at_cutoff {z : M.F} {R} (hz : IsBoundedIntegralFiltration z R) : c.asymptoticJetPairing g z = c.finiteJetPairing g z R := by
  simp only [asymptoticJetPairing, finiteJetPairing, (c.step _).slope_pairing_eq_at_cutoff hg hz]
theorem SaturatedGradedFamily.slope_pairing_zero : 𝔟.asymptoticJetPairing g 0 = 0 :=
  tendsto_nhds_unique (𝔟.tendsto_normalized_jet_pairing hg 0) (by simp [finite_shifted_jet_pairing_zero])
theorem SaturatedGradedFamily.slope_pairing_mono {z z'} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.asymptoticJetPairing g z ≤ 𝔟.asymptoticJetPairing g z' :=
  le_of_tendsto_of_tendsto' (𝔟.tendsto_normalized_jet_pairing hg z) (𝔟.tendsto_normalized_jet_pairing hg z') fun q ↦ div_le_div_of_nonneg_right (by
    rw [← sub_nonneg, finite_pairing_sub_eq_integral_rank_sub]
    exact integral_nonneg fun a ↦ sub_nonneg.2 (RankedSubspaceSystem.strictMono_subspace_rank.monotone (inf_le_inf_left _ (coordinate_product_mono fun _ ↦ h _)))) q.cast_nonneg
/-- The slope pairing is the integral over a unit interval of the pairings with the corresponding shifted slices. -/
theorem SaturatedGradedFamily.slope_pairing_eq_integral_slices (z : M.F) :
    𝔟.asymptoticJetPairing g z = ∫ θ in (0 : ℝ)..1, 𝔟.asymptoticJetPairing g ((z.translateLevels θ).discretizeLevels 1 0 one_pos) := by
  have t (y : M.F) : Tendsto (fun n : ℕ ↦ 𝔟.asymptoticJetPairing g (y.truncateRange n)) atTop (𝓝 (𝔟.asymptoticJetPairing g y)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (by simpa only [mul_zero] using (tendsto_dist_truncate_nat y).const_mul √𝔟.endomorphismRank))
    rw [Real.dist_eq, dist_comm y]
    exact 𝔟.abs_asymptotic_jet_pairing_sub_le hg _ _
  have e (n : ℕ) : 𝔟.asymptoticJetPairing g (z.truncateRange n) = ∫ θ in (0 : ℝ)..1, 𝔟.asymptoticJetPairing g ((shiftedIntegralRounding z θ).truncateRange n) := by
    have hw := NNReal.coe_natCast n ▸ bounded_support_truncate_range z n
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (fun a ↦ 𝔟.shiftedStepJetRank g (2 * n) (z.truncateRange n) a - n * 𝔟.endomorphismRank) (n : ℝ)
    rw [sub_zero] at this
    rw [𝔟.asymptotic_jet_pairing_eq_interval_int hg hw, ← this]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with θ h₁ hθ
    rw [Set.uIoc_of_le zero_le_one] at hθ
    obtain ⟨hθ₀, hθ₁⟩ := hθ
    have hShiftUpper := lt_of_le_of_ne hθ₁ h₁
    have key (i : Fin (2 * n)) :
        (z.truncateRange n).step (n - θ - (i : ℕ)) = ((shiftedIntegralRounding z θ).truncateRange n).step (n - (i : ℕ)) := by
        have hi : ((i : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast i.2
        have hi₀ : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
        have c : ⌈(n : ℝ) - ((i : ℕ) : ℝ)⌉ = (n : ℤ) - (i : ℕ) := by exact_mod_cast Int.ceil_intCast ((n : ℤ) - (i : ℕ))
        simp only [step_truncate_range, shifted_rounding_step, NNReal.coe_natCast, c]
        split_ifs <;> first | (exfalso; linarith) | (push_cast; congr 1; ring)
    rw [𝔟.slope_pairing_eq_at_cutoff hg (truncate_shifted_rounding_is_integral z θ n), finiteJetPairing]
    simp only [shiftedStepJetRank, jetIntersectionRank, integralStepWindow, key]
  refine tendsto_nhds_unique (t z) ((tendsto_congr fun n ↦ (e n).symm).1 ?_)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ √𝔟.endomorphismRank * (√M.totalValuation + (radialNorm z + √M.totalValuation))) (.of_forall fun n ↦ ?_)
    (.of_forall fun n ↦ .of_forall fun θ hθ ↦ ?_) intervalIntegrable_const
    (.of_forall fun θ _ ↦ t _)
  · refine (Monotone.measurable fun θ θ' h ↦ 𝔟.slope_pairing_mono hg fun a ↦ ?_).aestronglyMeasurable
    simp only [step_truncate_range, shifted_rounding_step]
    split_ifs <;> simp [z.anti (by linarith : (⌈a⌉ : ℝ) - θ' ≤ ⌈a⌉ - θ)]
  · rw [Set.uIoc_of_le zero_le_one] at hθ
    have := 𝔟.abs_asymptotic_jet_pairing_sub_le hg ((shiftedIntegralRounding z θ).truncateRange n) 0
    rw [𝔟.slope_pairing_zero hg, sub_zero, ← Real.norm_eq_abs] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    have h₁ : dist ((shiftedIntegralRounding z θ).truncateRange n) 0 ≤ dist (shiftedIntegralRounding z θ) 0 := by
      have := (lipschitzWith_truncate_range (L := M.Sub Unit) n).dist_le_mul (shiftedIntegralRounding z θ) 0
      rwa [(zero_filtration_support_zero.mono (n : ℝ≥0).coe_nonneg).truncate_range_eq_self_of_bounded, NNReal.coe_one, one_mul] at this
    have h₂ : dist (shiftedIntegralRounding z θ) (z.translateLevels θ) ≤ 1 * √M.totalValuation := (dist_comm _ _).trans_le (dist_discretize_le_grid_mul_sqrt_val one_pos _)
    have h₃ : dist (z.translateLevels θ) z ≤ θ * √M.totalValuation :=
      dist_le_of_mutual_translate_le hθ.1.le le_rfl fun a ↦ z.anti (by linarith [hθ.1])
    show dist _ 0 ≤ √M.totalValuation + (dist z 0 + √M.totalValuation)
    linarith [mul_le_of_le_one_left (Real.sqrt_nonneg M.totalValuation) hθ.2, dist_triangle (shiftedIntegralRounding z θ) (z.translateLevels θ) 0,
      dist_triangle (z.translateLevels θ) z 0]
theorem SaturatedGradedFamily.slope_pairing_shift (z : M.F) a : 𝔟.asymptoticJetPairing g (z.translateLevels a) = 𝔟.asymptoticJetPairing g z + a * 𝔟.endomorphismRank :=
  𝔟.asymptotic_jet_pairing_eq_add_of_linear hg hg (m := a * 𝔟.endomorphismRank) fun q ↦ by
    simp only [finiteShiftedJetPairing, shifted_filtration_product_translate, pairing_translate_left, slope_moment_unit_step, RankedSubspaceSystem.lattice_val_eq_subspace_rank, 𝔟.rank_jet_fiber hg]
    ring
theorem SaturatedGradedFamily.const_slope_pairing_eq (S : M.Sub Unit) (z : M.F) : (SaturatedGradedFamily.const S).asymptoticJetPairing g z = conePairing (ValuedFiltration.unitStep S) z := by
  simpa [slope_pairing_zero hg] using (const S).asymptotic_jet_pairing_eq_add_of_linear (𝔠 := .const S) hg hg (z := 0) (z' := z)
    (m := conePairing (unitStep S) z) fun q ↦ by rw [finite_shifted_jet_pairing_const hg, finite_shifted_jet_pairing_zero, zero_add]
/-- The difference of slope pairings for nested bundles is monotone in the filtration. -/
theorem SaturatedGradedFamily.slope_pairing_sub_mono (hApproximationComparison : upperGradedFamily ≤ 𝔟) {z z'} (h : ∀ a, z.step a ≤ z'.step a) :
    𝔟.asymptoticJetPairing g z - upperGradedFamily.asymptoticJetPairing g z ≤ 𝔟.asymptoticJetPairing g z' - upperGradedFamily.asymptoticJetPairing g z' := by
  refine le_of_tendsto_of_tendsto' ((𝔟.tendsto_normalized_jet_pairing hg z).sub (upperGradedFamily.tendsto_normalized_jet_pairing hg z))
    ((𝔟.tendsto_normalized_jet_pairing hg z').sub (upperGradedFamily.tendsto_normalized_jet_pairing hg z')) fun q ↦ ?_
  have := integral_mono (upperGradedFamily.integrable_shifted_jet_rank_diff g q z' z) (𝔟.integrable_shifted_jet_rank_diff g q z' z) fun a ↦
    inf_rank_increment_mono_left (jet_fiber_mono hApproximationComparison g q) (coordinate_product_mono fun _ ↦ h _)
  rw [← finite_pairing_sub_eq_integral_rank_sub, ← finite_pairing_sub_eq_integral_rank_sub] at this
  rw [← sub_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) q.cast_nonneg
/-- The slope pairing is unchanged when the first row of its invertible matrix is rescaled. -/
theorem SaturatedGradedFamily.slope_pairing_eq_of_row_smul {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K} (h : g' 0 = a • g 0) (z : M.F) :
    𝔟.asymptoticJetPairing g' z = 𝔟.asymptoticJetPairing g z := by
  simpa using 𝔟.asymptotic_jet_pairing_eq_add_of_linear hg hg' (m := 0) fun q ↦ by
    have hX (w : M.F) (b : ℝ) : Monotone fun i : ℕ ↦ w.step (b - i) := fun i j hij ↦ w.anti (by gcongr)
    simp only [finite_shifted_pairing_eq_integral, shiftedStepJetRank, 𝔟.jet_intersection_rank_eq_of_row_smul hg hg' h q (hX _ _), zero_mul, add_zero]
/-- Simultaneously changing the basis of the bundle and the jet matrix preserves the slope pairing. -/
theorem SaturatedGradedFamily.slope_pairing_change_basis γ z : (𝔟.changeProjectiveCoordinates γ).asymptoticJetPairing (g * γ) z = 𝔟.asymptoticJetPairing g z := by
  simp only [asymptoticJetPairing, change_coordinates_jet_fiber]
/-- The slope pairing is preserved by the induced map of a rank-preserving system homomorphism. -/
theorem SaturatedGradedFamily.slope_pairing_map_eq {N : RankedSubspaceSystem.{0} K} φ
    (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A) z :
    (𝔟.hom φ).asymptoticJetPairing g (RankedSubspaceSystem.mapFiltration φ hφ z) = 𝔟.asymptoticJetPairing g z := by
  simpa using 𝔟.asymptotic_jet_pairing_eq_add_of_linear (𝔠 := 𝔟.hom φ) hg hg (m := 0) fun q ↦ by
    rw [zero_mul, add_zero, ← sub_zero ((𝔟.hom φ).finiteShiftedJetPairing g _ q), ← (𝔟.hom φ).finite_shifted_jet_pairing_zero g q, ← RankedSubspaceSystem.map_filtration_zero φ hφ,
      finite_pairing_sub_eq_integral_rank_sub, finite_shifted_pairing_eq_integral]
    congr 1 with b
    exact congrArg₂ _ (𝔟.jet_intersection_rank_hom_eq φ hφ g q _) (𝔟.jet_intersection_rank_hom_eq φ hφ g q _)
omit hg in
/-- The pulled-back bundle pairs with the rescaled filtration by multiplying the pairing at the Frobenius-transformed point by the Frobenius degree. -/
theorem SaturatedGradedFamily.slope_pairing_frobenius_pullback Λ s z :
    (𝔟.pull Λ).asymptoticJetPairing (projectiveChartMatrix s) ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.asymptoticJetPairing (projectiveChartMatrix (Λ.up 1 s)) z := by
  have hd (t : OnePoint K) : (projectiveChartMatrix t).det ≠ 0 := by simp [projective_chart_det_eq_one]
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  refine tendsto_nhds_unique (((𝔟.pull Λ).tendsto_normalized_jet_pairing (hd s) ((Λ.q : ℝ≥0) • z)).comp
    (tendsto_atTop_mono (fun m ↦ Nat.le_mul_of_pos_left m Λ.q_pos) tendsto_id))
    (((𝔟.tendsto_normalized_jet_pairing (hd (Λ.up 1 s)) z).const_mul (Λ.q : ℝ)).congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with m hm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  simp only [Function.comp_def, finite_jet_pairing_frobenius_scale]
  push_cast
  field_simp
end FiniteJetPairings
end PolynomialFiltrations
end Shukta
end
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta

section Chain
variable {α : Type*} [PartialOrder α] {s : ℝ → α} (anti : Antitone s) (fin : (range s).Finite)
include anti fin

/-- A finite antitone chain with constant tails gives an integrable adjusted step function when the bottom value vanishes. -/
theorem integrable_chain_step_sub_baseline {T B : α} {lo hi : ℝ} (low : ∀ a ≤ lo, s a = T)
    (high : ∀ a ≥ hi, s a = B)
    (χ : α → ℝ) (h₀ : χ B = 0) : Integrable fun a ↦ χ (s a) - if a ≤ 0 then χ T else 0 := by
  obtain ⟨C, hC⟩ := (fin.image fun v ↦ ‖χ v‖).bddAbove
  have hm : Measurable fun a ↦ χ (s a) := by
    intro t _
    rw [show (fun a ↦ χ (s a)) ⁻¹' t = ⋃ v ∈ range s ∩ χ ⁻¹' t, s ⁻¹' {v} by ext; simp]
    exact (fin.subset inter_subset_left).measurableSet_biUnion fun v _ ↦
      (ordConnected_preimage (⟨OrderDual.toDual ∘ s, anti⟩ : ℝ →o αᵒᵈ) (s := {OrderDual.toDual v})).measurableSet
  refine (Measure.integrableOn_of_bounded (M := C + ‖χ T‖) measure_Icc_lt_top.ne
    (hm.sub (Measurable.ite measurableSet_Iic measurable_const measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun a ↦ (norm_sub_le _ _).trans (add_le_add (hC (mem_image_of_mem _ (mem_range_self a)))
        (by dsimp only; split_ifs <;> simp))))
    |>.integrable_of_forall_notMem_eq_zero (s := Icc (min lo 0) (max hi 0)) fun a ha ↦ ?_
  have := low a
  have := high a
  grind [Pi.sub_apply]
end Chain

namespace ValuedFiltration
open MetricCone ContinuousValuedLattice
variable {L : Type*} [NormalizedCompleteValuedLattice L]

theorem integrated_degree_eq_centered_integral {deg : L → ℝ} {x}
    (int : Integrable fun a ↦ deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    integratedFiltrationDegree deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [integratedFiltrationDegree, ← integral_add_compl measurableSet_Iic int, compl_Iic, add_comm]
  congr 1 <;> exact setIntegral_congr_fun (by simp) fun a ha ↦ by grind

private theorem tendsto_adjusted_step_integral_zero {ι} {l : Filter ι} {x : ValuedFiltration L}
    (hx : (range x.step).Finite) (χ : ι → L → ℝ) (h₀ : ∀ i, χ i ⊥ = 0)
    (lim : ∀ S, Tendsto (χ · S) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ a, (χ i (x.step a) - if a ≤ 0 then χ i ⊤ else 0)) l (𝓝 0) := by
  obtain ⟨R, hR⟩ := exists_bounded_support_of_finite_range hx
  refine squeeze_zero_norm
    (a := fun i ↦ volume.real (Icc (-R : ℝ) R) • (2 * ∑ S ∈ hx.toFinset, ‖χ i S‖))
    (fun i ↦ (norm_integral_le_of_norm_le ((integrableOn_const measure_Icc_lt_top.ne)
      |>.integrable_indicator measurableSet_Icc) (ae_of_all _ fun a ↦ ?_)).trans_eq
      (integral_indicator_const _ measurableSet_Icc))
    (by simpa using ((tendsto_finsetSum hx.toFinset fun S _ ↦ (lim S).norm).const_mul 2)
          |>.const_smul (volume.real (Icc (-R : ℝ) R)))
  have hS {S} (h : S ∈ range x.step) : ‖χ i S‖ ≤ ∑ S ∈ hx.toFinset, ‖χ i S‖ :=
    Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (hx.mem_toFinset.2 h)
  have := hS (mem_range_self a)
  have := hS ⟨-R - 1, hR.low _ (by linarith [R.coe_nonneg])⟩
  have := hR.low a
  have := hR.high a
  have := norm_sub_le (χ i (x.step a)) (χ i ⊤)
  grind [indicator_apply, R.coe_nonneg, norm_nonneg, sub_zero, sub_self, norm_zero]

section ValuationPreservingMaps
variable {L' : Type*} [NormalizedCompleteValuedLattice L'] {ι} {l : Filter ι} (f : ι → L →o L')
  (statusFlagWeight : ∀ i a, val (f i a) = val a)
  (ht : ∀ i, f i ⊤ = ⊤) (lim : ∀ S T, Tendsto (fun i ↦ val (f i S ⊓ f i T)) l (𝓝 (val (S ⊓ T))))
include lim

/-- Pointwise convergence of meet values for valuation-preserving order maps gives convergence of the induced filtration pairings. -/
theorem tendsto_pairing_of_inf_val_tendsto (x y : ValuedFiltration L) :
    Tendsto (fun i ↦ conePairing (mapValuationPreserving (f i) (statusFlagWeight i) (ht i) x) (mapValuationPreserving (f i) (statusFlagWeight i) (ht i) y)) l
      (𝓝 (conePairing x y)) := by
  set F := fun i ↦ mapValuationPreserving (f i) (statusFlagWeight i) (ht i)
  have hn i z : radialNorm (F i z) = radialNorm z := (pairing_le_map_and_radial_norm_eq (f i) (statusFlagWeight i) (ht i) z z).2
  have hb i : f i ⊥ = ⊥ := map_bot_of_val_preserving (f i) (statusFlagWeight i)
  have hd : Tendsto (fun i ↦ dist (F i x) (F i y)) l (𝓝 (dist x y)) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    obtain ⟨z, -, hz, -, hxz⟩ := exists_bounded_finite_range_near x (by positivity : 0 < ε / 5)
    obtain ⟨w, -, hw, -, hyw⟩ := exists_bounded_finite_range_near y (by positivity : 0 < ε / 5)
    have A S : Tendsto (fun i ↦ conePairing (unitStep (f i S)) (F i w) - conePairing (unitStep S) w) l (𝓝 0) := by
      refine (tendsto_adjusted_step_integral_zero hw (fun i T ↦ val (f i S ⊓ f i T) - val (S ⊓ T))
        (by simp [hb, NormalizedCompleteValuedLattice.val_bot]) fun T ↦ by simpa using (lim S T).sub_const (val (S ⊓ T))).congr fun i ↦ ?_
      rw [pairing_unit_step_eq_integral_val_inf, pairing_unit_step_eq_integral_val_inf,
        ← integral_sub (integrable_centered_val_inf_step _ _) (integrable_centered_val_inf_step _ _)]
      congr 1; ext a; simp only [F, step_map_valuation_preserving, ht i, inf_top_eq, statusFlagWeight i S]; split_ifs <;> ring
    have B := (tendsto_adjusted_step_integral_zero hz _ (by simp [hb, pairing_unit_step_eq_integral_val_inf, NormalizedCompleteValuedLattice.val_bot]) A).congr
      fun i ↦ show _ = conePairing (F i z) (F i w) - conePairing z w by
        rw [pairing_eq_integral_centered_step (F i z), pairing_eq_integral_centered_step z w,
          ← integral_sub (integrable_centered_weighted_tail _ _) (integrable_centered_weighted_tail _ _)]
        congr 1; ext a; simp only [F, step_map_valuation_preserving, ht i, pairing_unit_step_top_eq_moment]; split_ifs <;> ring
    have C := ((((B.const_mul 2).const_sub (dist z w ^ 2)).congr fun i ↦ show _ = dist (F i z) (F i w) ^ 2 by
      simp only [conePairing, hn]; ring).sqrt).congr fun i ↦ Real.sqrt_sq dist_nonneg
    rw [mul_zero, sub_zero, Real.sqrt_sq dist_nonneg] at C
    filter_upwards [Metric.tendsto_nhds.1 C _ (by positivity : 0 < ε / 5)] with i hi
    have hF u v : dist (F i u) (F i v) ≤ dist u v := by
      simpa [F] using (lipschitzWith_map_valuation_preserving (f i) (statusFlagWeight i) (ht i)).dist_le_mul u v
    linarith [(dist_dist_dist_le (F i x) (F i y) (F i z) (F i w)).trans (add_le_add (hF x z) (hF y w)), dist_dist_dist_le x y z w,
      dist_comm (dist x y) (dist z w), dist_triangle4 (dist (F i x) (F i y)) (dist (F i z) (F i w)) (dist z w) (dist x y)]
  exact (((hd.pow 2).const_sub (radialNorm x ^ 2 + radialNorm y ^ 2)).div_const 2).congr fun i ↦
    show _ = conePairing (F i x) (F i y) by simp only [conePairing, hn]
end ValuationPreservingMaps

end ValuedFiltration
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

namespace SaturatedGradedFamily
theorem bundle_le_const_top (𝔟 : SaturatedGradedFamily M) : 𝔟 ≤ const ⊤ := subspace_le_iff_coe_le.2 fun e ↦ by rw [const_top_family_apply]; exact le_top
theorem const_bot_le_bundle (𝔟 : SaturatedGradedFamily M) : const ⊥ ≤ 𝔟 := subspace_le_iff_coe_le.2 fun e ↦ by rw [const_bot_family_apply]; exact bot_le
theorem bundle_inf_le_left (𝔟 upperGradedFamily : SaturatedGradedFamily M) : 𝔟.meet_closed upperGradedFamily ≤ 𝔟 := subspace_le_iff_coe_le.2 fun _ ↦ inf_le_left
theorem bundle_inf_le_right (𝔟 upperGradedFamily : SaturatedGradedFamily M) : 𝔟.meet_closed upperGradedFamily ≤ upperGradedFamily := subspace_le_iff_coe_le.2 fun _ ↦ inf_le_right
theorem bundle_inf_eq_left_of_le {𝔟 upperGradedFamily : SaturatedGradedFamily M} (h : 𝔟 ≤ upperGradedFamily) : 𝔟.meet_closed upperGradedFamily = 𝔟 :=
  le_antisymm (bundle_inf_le_left _ _) (subspace_le_iff_coe_le.2 fun e ↦ le_inf le_rfl (subspace_le_iff_coe_le.1 h e))
theorem bundle_inf_eq_right_of_le {𝔟 upperGradedFamily : SaturatedGradedFamily M} (h : upperGradedFamily ≤ 𝔟) : 𝔟.meet_closed upperGradedFamily = upperGradedFamily :=
  le_antisymm (bundle_inf_le_right _ _) (subspace_le_iff_coe_le.2 fun e ↦ le_inf (subspace_le_iff_coe_le.1 h e) le_rfl)
theorem const_bot_bundle_rank : (const (⊥ : M.Sub Unit)).endomorphismRank = 0 := by rw [asymptotic_rank_const_family, RankedSubspaceSystem.subspace_rank_bot]
end SaturatedGradedFamily

namespace FiniteGradedFamilyFiltration
variable (c c' : FiniteGradedFamilyFiltration M)
open SaturatedGradedFamily

def windowLogLinearForm (χ : SaturatedGradedFamily M → ℝ) := ∫ a, (χ (c.step a) - if a ≤ 0 then χ (const ⊤) else 0)

/-- A bundle step function with vanishing bottom value is integrable after subtracting its top baseline. -/
theorem integrable_bundle_step_sub_baseline {χ : SaturatedGradedFamily M → ℝ} (h₀ : χ (const ⊥) = 0) :
    Integrable fun a ↦ χ (c.step a) - if a ≤ 0 then χ (const ⊤) else 0 := by
  obtain ⟨⟨lo, hlo⟩, hi, hhi⟩ := And.intro c.low c.high
  exact integrable_chain_step_sub_baseline c.anti c.fin (lo := lo) (hi := hi) (fun a ha ↦ le_antisymm (bundle_le_const_top _) (hlo ▸ c.anti ha))
    (fun a ha ↦ le_antisymm (hhi ▸ c.anti ha) (const_bot_le_bundle _)) χ h₀

theorem bundle_step_integral_congr {χ χ' : SaturatedGradedFamily M → ℝ} (h : ∀ a, χ (c.step a) = χ' (c.step a)) : c.windowLogLinearForm χ = c.windowLogLinearForm χ' := by
  obtain ⟨a₀, h₀⟩ := c.low
  simp only [windowLogLinearForm, ← h₀, h]

theorem bundle_step_integral_eq_zero {χ : SaturatedGradedFamily M → ℝ} (h : ∀ 𝔟, χ 𝔟 = 0) : c.windowLogLinearForm χ = 0 := by simp [windowLogLinearForm, h]

/-- The baseline-adjusted step integral is monotone for pointwise ordered functions with common top value and vanishing bottom values. -/
theorem bundle_step_integral_mono {χ χ' : SaturatedGradedFamily M → ℝ} (h₀ : χ (const ⊥) = 0) (h₀' : χ' (const ⊥) = 0)
    (top : χ (const ⊤) = χ' (const ⊤)) (h : ∀ a, χ (c.step a) ≤ χ' (c.step a)) :
    c.windowLogLinearForm χ ≤ c.windowLogLinearForm χ' :=
  integral_mono (c.integrable_bundle_step_sub_baseline h₀) (c.integrable_bundle_step_sub_baseline h₀') fun a ↦ by
    rw [top]
    exact sub_le_sub_right (h a) _

theorem mul_bundle_step_integral (r : ℝ) χ : r * c.windowLogLinearForm χ = c.windowLogLinearForm fun 𝔟 ↦ r * χ 𝔟 := by
  simp only [windowLogLinearForm, ← integral_const_mul, mul_sub, mul_ite, mul_zero]

private theorem bundle_step_integral_finset_sum {ι} s {χ : ι → SaturatedGradedFamily M → ℝ}
    (h₀ : ∀ i, χ i (const ⊥) = 0) : c.windowLogLinearForm (fun 𝔟 ↦ ∑ i ∈ s, χ i 𝔟) = ∑ i ∈ s, c.windowLogLinearForm (χ i) := by
  simp only [windowLogLinearForm]
  rw [← integral_finsetSum s fun i _ ↦ c.integrable_bundle_step_sub_baseline (h₀ i)]
  congr 1; funext a
  split_ifs <;> simp [Finset.sum_sub_distrib]

open Classical in
/-- The adjusted step integral is a weighted sum over the finite range of the bundle filtration. -/
theorem bundle_step_integral_eq_weighted_sum {χ : SaturatedGradedFamily M → ℝ} (h₀ : χ (const ⊥) = 0) :
    c.windowLogLinearForm χ = ∑ S ∈ c.fin.toFinset, χ S * c.windowLogLinearForm fun 𝔟 ↦ if 𝔟 = S then 1 else 0 := by
  have z : ∀ S, (fun S 𝔟 ↦ χ S * if 𝔟 = S then (1 : ℝ) else 0) S (const ⊥) = 0 := fun S ↦ by
    obtain rfl | hS := eq_or_ne (const ⊥) S <;> simp [*]
  simp only [c.mul_bundle_step_integral]
  rw [← c.bundle_step_integral_finset_sum _ z]
  exact c.bundle_step_integral_congr fun a ↦ by simp [mul_ite, Finset.sum_ite_eq]

/-- Pointwise convergence on the steps of a bundle filtration implies convergence of the corresponding adjusted integrals. -/
theorem tendsto_bundle_step_integral {ι} {l : Filter ι} {χ : ι → SaturatedGradedFamily M → ℝ} {χ₀ : SaturatedGradedFamily M → ℝ}
    (h₀ : ∀ i, χ i (const ⊥) = 0) (h₀' : χ₀ (const ⊥) = 0)
    (lim : ∀ a, Tendsto (fun i ↦ χ i (c.step a)) l (𝓝 (χ₀ (c.step a)))) :
    Tendsto (fun i ↦ c.windowLogLinearForm (χ i)) l (𝓝 (c.windowLogLinearForm χ₀)) := by
  rw [c.bundle_step_integral_eq_weighted_sum h₀']
  refine (tendsto_finsetSum _ fun S hS ↦ ?_).congr fun i ↦ (c.bundle_step_integral_eq_weighted_sum (h₀ i)).symm
  obtain ⟨a, rfl⟩ := c.fin.mem_toFinset.1 hS
  exact (lim a).mul_const _

/-- The slope pairing of a bundle filtration is obtained by integrating the slope pairings of its steps under the stated top normalization. -/
theorem slope_pairing_eq_bundle_step_integral {g : Matrix (Fin 2) (Fin 2) K} {z : M.F} (top : (const ⊤).asymptoticJetPairing g z = z.slopeMoment) :
    c.asymptoticJetPairing g z = c.windowLogLinearForm (·.asymptoticJetPairing g z) := by
  simp only [FiniteGradedFamilyFiltration.asymptoticJetPairing, windowLogLinearForm, top]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  rcases lt_or_gt_of_ne ha with h | h <;> simp [h, h.le, h.not_gt, h.not_ge]

/-- Integrates the rank of the meet of the two bundle filtrations over their filtration steps. -/
def integratedMeetPairing : ℝ := c.windowLogLinearForm fun 𝔟 ↦ c'.windowLogLinearForm fun upperGradedFamily ↦ (𝔟.meet_closed upperGradedFamily).endomorphismRank
end FiniteGradedFamilyFiltration

/-- A monotone map of bundles takes the top bundle to top and scales the valuation by a fixed factor. -/
structure IsRankScaledBundleMap {L : Type*} [NormalizedCompleteValuedLattice L] (f : SaturatedGradedFamily M → L) (q : ℝ) : Prop where
  mono : Monotone f
  top : f (SaturatedGradedFamily.const ⊤) = ⊤
  val_eq : ∀ 𝔟, val (f 𝔟) = q * 𝔟.endomorphismRank

/-- A nonzero fiber evaluation is a rank-preserving monotone map taking top to top. -/
theorem is_rank_scaled_fiber_map {p} (hp : p ≠ 0) : IsRankScaledBundleMap (fun 𝔟 : SaturatedGradedFamily M ↦ 𝔟.evaluationFiber p) 1 where
  mono _ _ h := SaturatedGradedFamily.evaluation_fiber_mono h p
  top := SaturatedGradedFamily.evaluation_fiber_const ⊤ p
  val_eq 𝔟 := (𝔟.rank_evaluation_fiber_eq_asymptotic hp).trans (one_mul _).symm

/-- The order-one bundle valuation is scaled by the jet length under finite jet evaluation. -/
theorem is_rank_scaled_jet_map {g} (hg : g.det ≠ 0) q :
    IsRankScaledBundleMap (fun 𝔟 : SaturatedGradedFamily M ↦ 𝔟.jetFiber g q) q where
  mono _ _ h := SaturatedGradedFamily.jet_fiber_mono h g q
  top := by rw [SaturatedGradedFamily.jet_fiber_const ⊤ hg, coordinate_product_top]
  val_eq 𝔟 := 𝔟.rank_jet_fiber hg q

namespace IsRankScaledBundleMap
variable {L} [NormalizedCompleteValuedLattice L] {f : SaturatedGradedFamily M → L} {q} (h : IsRankScaledBundleMap f q) {c c' : FiniteGradedFamilyFiltration M} {x y : ValuedFiltration L}
include h
open SaturatedGradedFamily

theorem asymptotic_inf_rank_le_fiber_rank (𝔟 upperGradedFamily : SaturatedGradedFamily M) : q * (𝔟.meet_closed upperGradedFamily).endomorphismRank ≤ val (f 𝔟 ⊓ f upperGradedFamily) := by
  rw [← h.val_eq]
  exact ContinuousValuedLattice.val_le_val_of_le (le_inf (h.mono (bundle_inf_le_left _ _)) (h.mono (bundle_inf_le_right _ _)))
theorem scaled_inf_rank_eq_of_le {𝔟 upperGradedFamily : SaturatedGradedFamily M} (le : 𝔟 ≤ upperGradedFamily) :
    q * (𝔟.meet_closed upperGradedFamily).endomorphismRank = val (f 𝔟 ⊓ f upperGradedFamily) := by
  rw [bundle_inf_eq_left_of_le le, inf_eq_left.2 (h.mono le), h.val_eq]
theorem scaled_inf_rank_eq_of_ge {𝔟 upperGradedFamily : SaturatedGradedFamily M} (le : upperGradedFamily ≤ 𝔟) :
    q * (𝔟.meet_closed upperGradedFamily).endomorphismRank = val (f 𝔟 ⊓ f upperGradedFamily) := by
  rw [bundle_inf_eq_right_of_le le, inf_eq_right.2 (h.mono le), h.val_eq]
theorem bottomStep : f (const ⊥) = ⊥ :=
  NormalizedCompleteValuedLattice.eq_bot_of_val_nonpos (le_of_eq (by rw [h.val_eq, const_bot_bundle_rank, mul_zero]))

/-- The pairing with a mapped filtration can be integrated through its constant mapped steps. -/
theorem mapped_pairing_eq_step_integral (hx : ∀ a, x.step a = f (c.step a)) y :
    conePairing x y = c.windowLogLinearForm fun 𝔟 ↦ conePairing (ValuedFiltration.unitStep (f 𝔟)) y := by
  rw [ValuedFiltration.pairing_eq_integral_centered_step]
  simp only [FiniteGradedFamilyFiltration.windowLogLinearForm, hx, h.top, ValuedFiltration.pairing_unit_step_top_eq_moment]

/-- The pairing of two mapped filtrations is the iterated step integral of the meet valuation of their images. -/
theorem mapped_pairing_eq_double_integral (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    conePairing x y = c.windowLogLinearForm fun 𝔟 ↦ c'.windowLogLinearForm fun upperGradedFamily ↦ val (f 𝔟 ⊓ f upperGradedFamily) := by
  rw [h.mapped_pairing_eq_step_integral hx]
  congr 1; funext 𝔟
  rw [ValuedFiltration.pairing_unit_step_eq_integral_val_inf]
  simp only [FiniteGradedFamilyFiltration.windowLogLinearForm, hy, h.top, inf_top_eq]

/-- Scaling the bundle meet pairing gives a lower bound for the pairing of the mapped filtrations. -/
theorem scaled_bundle_pairing_le_mapped (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    q * c.integratedMeetPairing c' ≤ conePairing x y := by
  rw [h.mapped_pairing_eq_double_integral hx hy, FiniteGradedFamilyFiltration.integratedMeetPairing]
  simp only [c.mul_bundle_step_integral, c'.mul_bundle_step_integral]
  refine c.bundle_step_integral_mono (c'.bundle_step_integral_eq_zero fun _ ↦ ?_) (c'.bundle_step_integral_eq_zero fun _ ↦ ?_)
    (c'.bundle_step_integral_congr fun _ ↦ h.scaled_inf_rank_eq_of_ge (bundle_le_const_top _)) fun a ↦
    c'.bundle_step_integral_mono ?_ ?_ (h.scaled_inf_rank_eq_of_le (bundle_le_const_top _)) fun _ ↦ h.asymptotic_inf_rank_le_fiber_rank _ _
  all_goals simp [h.bottomStep, NormalizedCompleteValuedLattice.val_bot, bundle_inf_eq_left_of_le, bundle_inf_eq_right_of_le, const_bot_le_bundle, const_bot_bundle_rank]

/-- The scaled self-pairing of a bundle filtration is the squared norm of its mapped filtration. -/
theorem scaled_self_pairing_eq_mapped_norm_sq (hx : ∀ a, x.step a = f (c.step a)) : q * c.integratedMeetPairing c = radialNorm x ^ 2 := by
  rw [← cone_pairing_self, h.mapped_pairing_eq_double_integral hx hx, FiniteGradedFamilyFiltration.integratedMeetPairing]
  simp only [c.mul_bundle_step_integral]
  refine c.bundle_step_integral_congr fun a ↦ c.bundle_step_integral_congr fun b ↦ ?_
  exact (le_total a b).elim (h.scaled_inf_rank_eq_of_ge <| c.anti ·) (h.scaled_inf_rank_eq_of_le <| c.anti ·)
end IsRankScaledBundleMap

open SaturatedGradedFamily in
/-- Fiber pairings of two bundle filtrations converge cofinitely to the integrated meet rank. -/
theorem FiniteGradedFamilyFiltration.tendsto_fiber_pairing_cofinite [Infinite K] (c c' : FiniteGradedFamilyFiltration M) :
    Tendsto (fun s : OnePoint K ↦ conePairing (c.evaluationFiber (toRealCoordinates s)) (c'.evaluationFiber (toRealCoordinates s))) cofinite (𝓝 (c.integratedMeetPairing c')) := by
  have e : ∀ s : OnePoint K, conePairing (c.evaluationFiber (toRealCoordinates s)) (c'.evaluationFiber (toRealCoordinates s)) =
      c.windowLogLinearForm fun 𝔟 ↦ c'.windowLogLinearForm fun upperGradedFamily ↦ RankedSubspaceSystem.subspaceRank (M := M) (𝔟.evaluationFiber (toRealCoordinates s) ⊓ upperGradedFamily.evaluationFiber (toRealCoordinates s)) := fun s ↦
    (is_rank_scaled_fiber_map (projective_coordinates_ne_zero s)).mapped_pairing_eq_double_integral (fun _ ↦ rfl) (fun _ ↦ rfl)
  simp only [e, FiniteGradedFamilyFiltration.integratedMeetPairing]
  refine c.tendsto_bundle_step_integral (fun s ↦ c'.bundle_step_integral_eq_zero fun _ ↦ ?_) (c'.bundle_step_integral_eq_zero fun _ ↦ ?_) fun a ↦
    c'.tendsto_bundle_step_integral (fun s ↦ ?_) ?_ fun b ↦ SaturatedGradedFamily.tendsto_subspace_inf (c.deg a) (c'.deg b)
  all_goals simp [evaluation_fiber_const, bundle_inf_eq_left_of_le, bundle_inf_eq_right_of_le, const_bot_le_bundle, const_bot_bundle_rank, RankedSubspaceSystem.subspace_rank_bot]

/-- A cofinite limit on the projective line restricts to the same cofinite limit on the affine chart. -/
theorem tendsto_affine_chart_cofinite {F : K × K → ℝ} {r}
    (h : Tendsto (fun s : OnePoint K ↦ F (toRealCoordinates s)) cofinite (𝓝 r)) :
    Tendsto (fun s : K ↦ F (s, 1)) cofinite (𝓝 r) :=
  h.comp OnePoint.coe_injective.tendsto_cofinite

/-- The generic fiber pairing equals the double step integral of bundle meet ranks. -/
theorem FiniteGradedFamilyFiltration.generic_pairing_eq_integrated_meet [Infinite K] (c c' : FiniteGradedFamilyFiltration M) : c.genericFiberPairing c' = c.integratedMeetPairing c' :=
  (tendsto_affine_chart_cofinite (F := fun p ↦ conePairing (c.evaluationFiber p) (c'.evaluationFiber p)) (c.tendsto_fiber_pairing_cofinite c')).limUnder_eq

namespace FiniteGradedFamilyFiltration
open ValuedFiltration IsValuedFiltration

/-- Lifts a finite-step filtration to the bundle filtration that is constant in the projective coordinate. -/
def constBundleFiltration (y : M.F) (hy : (Set.range y.step).Finite) : FiniteGradedFamilyFiltration M where
  step a := SaturatedGradedFamily.const (y.step a)
  fin := (hy.image SaturatedGradedFamily.const).subset (Set.range_subset_iff.2 fun a ↦ ⟨_, ⟨a, rfl⟩, rfl⟩)
  deg _ := (SaturatedGradedFamily.const_family_bounded_zero_defect _).1
  anti _ _ h _ := coordinate_product_mono fun _ ↦ y.anti h
  left a := (exists_lt_step_eq_of_finite_range hy a).elim fun b ⟨hb, hba⟩ ↦
    ⟨a - b, sub_pos.2 hb, fun s hs ↦ congrArg _ (le_antisymm (hba ▸ y.anti (by linarith [hs.1])) (y.anti hs.2))⟩
  low := (exists_bounded_support_of_finite_range hy).elim fun R hR ↦ ⟨-(R : ℝ), by rw [hR.low _ le_rfl]⟩
  high := (exists_bounded_support_of_finite_range hy).elim fun R hR ↦ ⟨(R : ℝ) + 1, by rw [hR.high _ (by linarith)]⟩

theorem fiber_const_bundle_filtration (y : M.F) (hy) p : (constBundleFiltration y hy).evaluationFiber p = y :=
  ValuedFiltration.ext <| funext fun a ↦ (filtration_action_step2 _ a).trans (SaturatedGradedFamily.evaluation_fiber_const _ _)

variable (c : FiniteGradedFamilyFiltration M)

theorem fiber_norm_eq_sqrt_integrated_meet {p : K × K} (hp : p ≠ 0) : radialNorm (c.evaluationFiber p) = √(c.integratedMeetPairing c) := by
  have h := (is_rank_scaled_fiber_map (M := M) hp).scaled_self_pairing_eq_mapped_norm_sq (c := c) (x := c.evaluationFiber p) fun a ↦ filtration_action_step2 _ a
  rw [← one_mul (c.integratedMeetPairing c), h, Real.sqrt_sq (radial_norm_nonneg _)]

/-- The change in pairing with a fiber is bounded by the filtration distance times the square root of the bundle self-pairing. -/
theorem fiber_pairing_sub_le_dist (z z' : M.F) s :
    conePairing z (c.evaluationFiber (toRealCoordinates s)) - conePairing z' (c.evaluationFiber (toRealCoordinates s)) ≤ √(c.integratedMeetPairing c) * dist z z' := by
  rw [cone_pairing_comm z, cone_pairing_comm z', ← c.fiber_norm_eq_sqrt_integrated_meet (projective_coordinates_ne_zero s)]
  exact cone_pairing_sub_le_norm_mul_dist _ _ _

variable [Infinite K]

/-- The pairing of a finite-step filtration with the fibers converges cofinitely to the integrated meet pairing of its constant lift. -/
theorem tendsto_finite_pairing_with_fiber (y : M.F) (hy) : Tendsto (fun s : OnePoint K ↦ conePairing y (c.evaluationFiber (toRealCoordinates s))) cofinite
    (𝓝 ((constBundleFiltration y hy).integratedMeetPairing c)) :=
  (tendsto_fiber_pairing_cofinite (constBundleFiltration y hy) c).congr fun s ↦ by rw [fiber_const_bundle_filtration]

/-- The cofinite fiber pairing limit times the jet length bounds the pairing with the repeated filtration from below. -/
theorem generic_pairing_mul_le_jet_pairing {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K ↦ conePairing z (c.evaluationFiber (toRealCoordinates s))) cofinite (𝓝 r)) (q : ℕ) :
    q * r ≤ conePairing (c.jetFiber g hg q) (coordinateFiltrationProduct fun _ ↦ z) := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hC : 0 < (q : ℝ) * √(c.integratedMeetPairing c) + radialNorm (c.jetFiber g hg q) * √q + 1 :=
    add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hq (Real.sqrt_nonneg _)) (mul_nonneg (radial_norm_nonneg _) (Real.sqrt_nonneg _))) one_pos
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨y, -, hy, -, d⟩ := exists_bounded_finite_range_near z (div_pos hε hC)
  rw [lt_div_iff₀ hC] at d
  have e₀ := (is_rank_scaled_jet_map hg q).scaled_bundle_pairing_le_mapped (c := constBundleFiltration y hy) (c' := c)
    (x := coordinateFiltrationProduct fun _ : Fin q ↦ y) (y := c.jetFiber g hg q) (fun a ↦ (filtration_action_step2 (coordinate_product_is_filtration _) a).trans (SaturatedGradedFamily.jet_fiber_const _ hg q).symm)
    (fun a ↦ filtration_action_step2 _ a)
  rw [cone_pairing_comm] at e₀
  have e₁ := mul_le_mul_of_nonneg_left
    (le_of_tendsto' (hr.sub (c.tendsto_finite_pairing_with_fiber y hy)) fun s ↦ c.fiber_pairing_sub_le_dist z y s) hq
  have busemannDistanceIntegrand : dist (coordinateFiltrationProduct fun _ : Fin q ↦ y) (coordinateFiltrationProduct fun _ ↦ z) = √q * dist z y := by
    rw [← Real.sqrt_sq dist_nonneg, dist_sq_coordinate_product, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul hq, Real.sqrt_sq dist_nonneg, dist_comm]
  have e₂ := cone_pairing_sub_le_norm_mul_dist (c.jetFiber g hg q) (coordinateFiltrationProduct fun _ : Fin q ↦ y) (coordinateFiltrationProduct fun _ ↦ z)
  rw [busemannDistanceIntegrand] at e₂
  nlinarith [dist_nonneg (x := z) (y := y)]

end FiniteGradedFamilyFiltration
open SubspaceSystem SubspaceSystem.Sub

private theorem eval_zero_matrix_action (q : ℕ) (x : Fin (q + 1) → M.W) :
    generated_subspace_action M.W (tensorFunctional K (q + 1) 0) x = fun _ ↦ x 0 := by
  funext u
  simp [generated_subspace_action_apply, tensorFunctional]
private theorem eval_zero_matrix_eq_mul_trunc q : tensorFunctional K (q + 1) 0 = tensorFunctional K 1 0 * trunc K 1 (q + 1) := by
  ext u j
  simp [tensorFunctional, trunc, Matrix.mul_apply, eq_comm]

namespace SaturatedGradedFamily
variable (𝔟 : SaturatedGradedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg
open RankedSubspaceSystem

/-- The rank of the jet space at successor length is bounded by the contributions from its distinguished fiber and the shorter jet space. -/
theorem jet_rank_succ_le q (X : ℕ → M.Sub Unit) : 𝔟.jetIntersectionRank g (q + 1) X ≤
    subspaceRank (M := M) (𝔟.evaluationFiber (firstRowKernelVector g) ⊓ X 0) + 𝔟.jetIntersectionRank g q fun i ↦ X (i + 1) := by
  set Y : ℕ → M.Sub Unit := fun i ↦ if i = 0 then ⊥ else X i
  have hKernelCondition : 𝔟.jetFiber g (q + 1) ⊓ coordinateProduct (fun i : Fin (q + 1) ↦ X i) ⊓ (⊥ : M.Sub Unit).pullbackTensorValuation (tensorFunctional K (q + 1) 0) =
      𝔟.jetFiber g (q + 1) ⊓ coordinateProduct fun i : Fin (q + 1) ↦ Y i := by
    refine Sub.ext fun x ↦ ?_
    simp only [coe_subspace_inf, Submodule.mem_inf, mem_subspace_pullback, eval_zero_matrix_action, mem_subspace_bot_iff, mem_coordinate_product_iff,
      Fin.forall_fin_succ, Y]
    aesop
  rw [jetIntersectionRank, rank_eq_matrix_image_add_kernel (tensorFunctional K (q + 1) 0), hKernelCondition]
  refine add_le_add (strictMono_subspace_rank.monotone (le_inf ((Sub.subspace_map_mono _ inf_le_left).trans_eq ?_) ?_))
    ((𝔟.jet_intersection_rank_succ_of_bot hg (X := Y) (by simp [Y])).trans (by simp [Y])).le
  · rw [eval_zero_matrix_eq_mul_trunc, ← Sub.subspace_map_map_eq_mul, 𝔟.trunc_map_jet_fiber_eq hg (by omega), 𝔟.jet_one_coordinate_eq_evaluation hg]
  · rintro _ ⟨x, hx, rfl⟩
    rw [eval_zero_matrix_action]
    exact (mem_coordinate_product_iff _ x).1 hx.2 0

/-- The rank of the constrained jet subspace is at most the sum of the corresponding fiber ranks. -/
theorem jet_rank_le_sum_fiber_ranks q (X : ℕ → M.Sub Unit) :
    𝔟.jetIntersectionRank g q X ≤ ∑ i : Fin q, subspaceRank (M := M) (𝔟.evaluationFiber (firstRowKernelVector g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [jet_intersection_rank_zero]
  | succ q ih =>
    rw [Fin.sum_univ_succ]
    exact (𝔟.jet_rank_succ_le hg q X).trans (by simpa using ih _)

/-- The jet rank equals the sum of the component ranks for a chain that switches from bottom to top. -/
theorem jet_rank_eq_sum_of_bot_top_chain q {X : ℕ → M.Sub Unit} (hX : ∀ i, X i = ⊥ ∨ ∀ j ≥ i, X j = ⊤) :
    𝔟.jetIntersectionRank g q X = ∑ i : Fin q, subspaceRank (M := M) (𝔟.evaluationFiber (firstRowKernelVector g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [𝔟.jet_intersection_rank_zero]
  | succ q ih =>
    rcases hX 0 with h0 | htop
    · rw [𝔟.jet_intersection_rank_succ_of_bot hg h0, ih fun i ↦ (hX (i + 1)).imp id fun h j hj ↦ h (j + 1) (by omega),
        Fin.sum_univ_succ]
      simp [h0, subspace_rank_bot]
    · obtain rfl : X = fun _ ↦ ⊤ := funext fun j ↦ htop j j.zero_le
      simpa [𝔟.jet_intersection_rank_zero, 𝔟.rank_evaluation_fiber_eq_asymptotic (p := firstRowKernelVector g) fun h ↦ hg (by simp_all [firstRowKernelVector, Matrix.det_fin_two])] using
        𝔟.jet_intersection_rank_add_of_top_tail hg (q := 0) (X := fun _ ↦ ⊤) (fun _ _ ↦ rfl) (q + 1)

/-- The finite jet pairing is bounded above by the corresponding fiber pairing times the jet length. -/
theorem jet_pairing_le_fiber_pairing_mul z (q : ℕ) : 𝔟.finiteShiftedJetPairing g z q ≤ conePairing (ValuedFiltration.unitStep (𝔟.evaluationFiber (firstRowKernelVector g))) z * q := by
  set S := 𝔟.evaluationFiber (firstRowKernelVector g)
  have hc (y : M.F) (a : ℝ) : (const S).shiftedStepJetRank g q y a = ∑ i : Fin q, subspaceRank (M := M) (S ⊓ y.step (a - i)) := by
    rw [shiftedStepJetRank, jetIntersectionRank, jet_fiber_const S hg, coordinate_product_inf, rank_coordinate_product_eq_sum]
  have h0 (a : ℝ) : 𝔟.shiftedStepJetRank g q 0 a = (const S).shiftedStepJetRank g q 0 a := by
    rw [hc, shiftedStepJetRank, 𝔟.jet_rank_eq_sum_of_bot_top_chain hg]
    intro i
    simp only [ValuedFiltration.zero_filtration_step]
    by_cases h : a - i ≤ 0
    · exact .inr fun j hj ↦ ite_eq_left (by linarith [(Nat.cast_le (α := ℝ)).2 hj])
    · exact .inl (ite_eq_right h)
  rw [← finite_shifted_jet_pairing_const hg S, finite_shifted_pairing_eq_integral, finite_shifted_pairing_eq_integral]
  refine integral_mono (𝔟.integrable_shifted_jet_rank_diff g q z 0) ((const S).integrable_shifted_jet_rank_diff g q z 0) fun a ↦ ?_
  rw [h0, hc z]
  gcongr
  exact 𝔟.jet_rank_le_sum_fiber_ranks hg q _

/-- The asymptotic slope pairing is bounded above by the pairing in the fiber selected by the matrix. -/
theorem slope_pairing_le_fiber_pairing z : 𝔟.asymptoticJetPairing g z ≤ conePairing (ValuedFiltration.unitStep (𝔟.evaluationFiber (firstRowKernelVector g))) z :=
  le_of_tendsto (𝔟.tendsto_normalized_jet_pairing hg z) (eventually_atTop.2 ⟨1, fun q hq ↦
    (div_le_iff₀ (by exact_mod_cast hq)).2 (𝔟.jet_pairing_le_fiber_pairing_mul hg z q)⟩)

end SaturatedGradedFamily
end PolynomialFiltrations
namespace PolynomialFiltrations
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

/-- A difference of pairings has a lower bound given by a second pairing and a square-root error involving the distance of the base points. -/
theorem PairingLemmas.pairing_sub_sqrt_bound {X} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] (p p' y y' : X) :
    conePairing y y' - √(dist p p' ^ 2 + radialNorm y ^ 2 - 2 * (conePairing p' y - conePairing p y)) * radialNorm y' ≤ conePairing p' y' - conePairing p y' := by
  have eventually_preserved_condition : dist (p ⊞₂ y) p' ^ 2 ≤ dist p p' ^ 2 + radialNorm y ^ 2 - 2 * (conePairing p' y - conePairing p y) := by
    rw [dist_sq_eq_norm_sq_sub_pairing, radial_norm_sq_box, dist_sq_eq_norm_sq_sub_pairing p p', cone_pairing_comm (p ⊞₂ y) p', cone_pairing_comm p p']; linarith [pairing_sum_le_pairing_box p' p y]
  have hm := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le eventually_preserved_condition) (radial_norm_nonneg y')
  linarith [pairing_sum_le_pairing_box y' p y, cone_pairing_sub_le_norm_mul_dist y' (p ⊞₂ y) p', cone_pairing_comm y y', cone_pairing_comm p y', cone_pairing_comm p' y']

namespace FiniteGradedFamilyFiltration
variable (c : FiniteGradedFamilyFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

/-- Subtracts the pairings of two replicated filtrations with the same evaluated jet filtration. -/
def jetPairingDifference z z' q := conePairing (shiftedFiltrationProduct z' q) (c.jetFiber g hg q) - conePairing (shiftedFiltrationProduct z q) (c.jetFiber g hg q)
end FiniteGradedFamilyFiltration

theorem PairingLemmas.le_of_normalized_tendsto_of_le {u v : ℕ → ℝ} {a b} (hu : Tendsto (fun q : ℕ ↦ u q / q) atTop (𝓝 a))
    (statusFlagWeight : Tendsto (fun q : ℕ ↦ v q / q) atTop (𝓝 b)) (h : ∀ q, u q ≤ v q) : a ≤ b :=
  le_of_tendsto_of_tendsto' hu statusFlagWeight fun q ↦ div_le_div_of_nonneg_right (h q) (Nat.cast_nonneg q)

theorem PairingLemmas.tendsto_of_secant_bounds_of_affine_lim (a : ℝ) : Tendsto (fun q : ℕ ↦ q * a / q) atTop (𝓝 a) :=
  tendsto_const_nhds.congr' <| (eventually_ne_atTop 0).mono fun _ hq ↦
    (mul_div_cancel_left₀ a (Nat.cast_ne_zero.2 hq)).symm

theorem PairingLemmas.sqrt_mul_mul_sqrt_mul (q : ℕ) a b : √q * a * (√q * b) = q * (a * b) := by
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]

section FiniteJetPairings
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 upperGradedFamily : SaturatedGradedFamily M) (c c' : FiniteGradedFamilyFiltration M)
open PairingLemmas ValuedFiltration
private theorem fiber_bundle_filtration_step p a : (c.evaluationFiber p).step a = (c.step a).evaluationFiber p := IsValuedFiltration.filtration_action_step2 _ a
private theorem jet_bundle_filtration_step q a : (c.jetFiber g hg q).step a = (c.step a).jetFiber g q := IsValuedFiltration.filtration_action_step2 _ a
theorem FiniteGradedFamilyFiltration.tendsto_normalized_cone_jet_pairing (z : M.F) : Tendsto (fun q : ℕ ↦ (conePairing (shiftedFiltrationProduct z q) (c.jetFiber g hg q) -
    conePairing (shiftedFiltrationProduct (0 : M.F) q) (c.jetFiber g hg q)) / q) atTop (𝓝 (c.asymptoticJetPairing g z)) := by
  rw [c.slope_pairing_eq_bundle_step_integral (z := z) (by rw [SaturatedGradedFamily.const_slope_pairing_eq hg, pairing_unit_step_top_eq_moment])]
  refine (c.tendsto_bundle_step_integral (χ := fun q 𝔟 ↦ 𝔟.finiteShiftedJetPairing g z q / q) (χ₀ := (·.asymptoticJetPairing g z)) (fun q ↦ ?_) ?_
    fun a ↦ (c.step a).tendsto_normalized_jet_pairing hg z).congr fun q ↦ ?_
  · simp [SaturatedGradedFamily.finite_shifted_jet_pairing_const hg, unit_step_bot_eq_zero, cone_pairing_zero_left]
  · simp [SaturatedGradedFamily.const_slope_pairing_eq hg, unit_step_bot_eq_zero, cone_pairing_zero_left]
  have R := is_rank_scaled_jet_map (M := M) hg q
  have i y := c.integrable_bundle_step_sub_baseline (χ := fun 𝔟 ↦ conePairing (ValuedFiltration.unitStep (𝔟.jetFiber g q)) (shiftedFiltrationProduct y q))
    (by simp [R.bottomStep, unit_step_bot_eq_zero, cone_pairing_zero_left])
  rw [cone_pairing_comm, cone_pairing_comm _ (c.jetFiber g hg q), R.mapped_pairing_eq_step_integral (jet_bundle_filtration_step hg c q),
    R.mapped_pairing_eq_step_integral (jet_bundle_filtration_step hg c q)]
  simp only [FiniteGradedFamilyFiltration.windowLogLinearForm, SaturatedGradedFamily.finiteShiftedJetPairing]
  rw [← integral_sub (i z) (i 0), ← integral_div]
  congr 1 with a
  simp only [cone_pairing_comm (shiftedFiltrationProduct _ _)]
  split_ifs <;> ring
theorem FiniteGradedFamilyFiltration.tendsto_jet_pairing_difference_div z z' :
    Tendsto (fun q : ℕ ↦ c.jetPairingDifference hg z z' q / q) atTop (𝓝 (c.asymptoticJetPairing g z' - c.asymptoticJetPairing g z)) :=
  ((c.tendsto_normalized_cone_jet_pairing hg z').sub (c.tendsto_normalized_cone_jet_pairing hg z)).congr fun q ↦ by
    rw [FiniteGradedFamilyFiltration.jetPairingDifference, ← sub_div]; ring_nf
variable [Infinite K]
/-- Pairings of fibers converge cofinitely to the generic pairing of their bundle filtrations. -/
theorem FiniteGradedFamilyFiltration.tendsto_fiber_pairing_generic :
    Tendsto (fun s : OnePoint K ↦ conePairing (c.evaluationFiber (toRealCoordinates s)) (c'.evaluationFiber (toRealCoordinates s))) cofinite (𝓝 (c.genericFiberPairing c')) :=
  c.generic_pairing_eq_integrated_meet c' ▸ c.tendsto_fiber_pairing_cofinite c'
/-- The generic pairing is a lower bound for the pairing at every nonzero fiber. -/
theorem FiniteGradedFamilyFiltration.generic_pairing_le_fiber_pairing {p : K × K} (hp : p ≠ 0) : c.genericFiberPairing c' ≤ conePairing (c.evaluationFiber p) (c'.evaluationFiber p) := by
  simpa [← c.generic_pairing_eq_integrated_meet] using (is_rank_scaled_fiber_map (M := M) hp).scaled_bundle_pairing_le_mapped (fiber_bundle_filtration_step c p) (fiber_bundle_filtration_step c' p)
theorem FiniteGradedFamilyFiltration.generic_self_pairing_eq_fiber_norm_sq {p} (hp : p ≠ 0) : c.genericFiberPairing c = radialNorm (c.evaluationFiber p) ^ 2 := by
  simpa [← c.generic_pairing_eq_integrated_meet] using (is_rank_scaled_fiber_map (M := M) hp).scaled_self_pairing_eq_mapped_norm_sq (fiber_bundle_filtration_step c p)
/-- Pairing a fixed filtration with the fibers of a bundle filtration has a cofinite limit. -/
theorem FiniteGradedFamilyFiltration.exists_generic_pairing_limit z :
    ∃ r, Tendsto (fun s : OnePoint K ↦ conePairing z (c.evaluationFiber (toRealCoordinates s))) cofinite (𝓝 r) := by
  refine exists_tendsto_of_uniform_approx fun ε hε ↦ ?_
  have hC : 0 < √(c.integratedMeetPairing c) + 1 := by positivity
  obtain ⟨y, -, hy, -, d⟩ := exists_bounded_finite_range_near z (div_pos hε hC)
  rw [lt_div_iff₀ hC] at d
  exact ⟨_, _, c.tendsto_finite_pairing_with_fiber y hy, fun s ↦ (abs_sub_le_iff.2 ⟨c.fiber_pairing_sub_le_dist z y s,
    dist_comm z y ▸ c.fiber_pairing_sub_le_dist y z s⟩).trans (by nlinarith [dist_nonneg (x := z) (y := y), Real.sqrt_nonneg (c.integratedMeetPairing c)])⟩
include hg
/-- The generic pairing times the jet length is a lower bound for the pairing of the jet filtrations. -/
theorem FiniteGradedFamilyFiltration.scaled_generic_pairing_le_jet_pairing (q : ℕ) : q * c.genericFiberPairing c' ≤ conePairing (c.jetFiber g hg q) (c'.jetFiber g hg q) :=
  c.generic_pairing_eq_integrated_meet c' ▸ (is_rank_scaled_jet_map hg q).scaled_bundle_pairing_le_mapped (jet_bundle_filtration_step hg c q) (jet_bundle_filtration_step hg c' q)
theorem FiniteGradedFamilyFiltration.jet_norm_sq_eq_mul_self_pairing (q : ℕ) : radialNorm (c.jetFiber g hg q) ^ 2 = q * c.genericFiberPairing c :=
  c.generic_pairing_eq_integrated_meet c ▸ ((is_rank_scaled_jet_map hg q).scaled_self_pairing_eq_mapped_norm_sq (jet_bundle_filtration_step hg c q)).symm
private theorem FiniteGradedFamilyFiltration.jet_norm_eq_sqrt_mul q : radialNorm (c.jetFiber g hg q) = √q * √(c.genericFiberPairing c) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg q), ← c.jet_norm_sq_eq_mul_self_pairing hg q, Real.sqrt_sq (radial_norm_nonneg _)]
private theorem FiniteGradedFamilyFiltration.dist_jet_le_sqrt_mul_bundle_dist q : dist (c.jetFiber g hg q) (c'.jetFiber g hg q) ≤ √q * c.genericFiberDistance c' := by
  rw [FiniteGradedFamilyFiltration.genericFiberDistance, ← Real.sqrt_mul q.cast_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_sq_eq_norm_sq_sub_pairing, c.jet_norm_sq_eq_mul_self_pairing hg, c'.jet_norm_sq_eq_mul_self_pairing hg]
  nlinarith [c.scaled_generic_pairing_le_jet_pairing hg c' q]
/-- The slope pairing of a convolution bounds the sum of the first slope pairing and the generic pairing of the second filtration. -/
theorem FiniteGradedFamilyFiltration.slope_pairing_add_le_box (z z' : M.F) {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K ↦ conePairing z' (c.evaluationFiber (toRealCoordinates s))) cofinite (𝓝 r)) :
    c.asymptoticJetPairing g z + r ≤ c.asymptoticJetPairing g (z ⊞₂ z') := by
  refine le_of_normalized_tendsto_of_le (((c.tendsto_normalized_cone_jet_pairing hg z).add (tendsto_of_secant_bounds_of_affine_lim r)).congr
    fun q ↦ (add_div _ _ _).symm) (c.tendsto_normalized_cone_jet_pairing hg (z ⊞₂ z')) fun q ↦ ?_
  simp only [replicate_box_eq, cone_pairing_comm _ (c.jetFiber g hg q)]
  linarith [c.generic_pairing_mul_le_jet_pairing hg hr q, pairing_sum_le_pairing_box (c.jetFiber g hg q) (shiftedFiltrationProduct z q) (coordinateFiltrationProduct fun _ ↦ z')]
theorem FiniteGradedFamilyFiltration.slope_pairing_le_fiber_pairing (z : M.F) : c.asymptoticJetPairing g z ≤ conePairing z (c.evaluationFiber (firstRowKernelVector g)) := by
  have R := is_rank_scaled_fiber_map (M := M) (p := firstRowKernelVector g) fun h ↦ hg <| by
    simp_all [firstRowKernelVector, Prod.ext_iff, Matrix.det_fin_two]
  rw [c.slope_pairing_eq_bundle_step_integral (z := z) (by rw [SaturatedGradedFamily.const_slope_pairing_eq hg, pairing_unit_step_top_eq_moment]), cone_pairing_comm, R.mapped_pairing_eq_step_integral (fiber_bundle_filtration_step c _)]
  refine c.bundle_step_integral_mono ?_ ?_ ?_ fun a ↦ SaturatedGradedFamily.slope_pairing_le_fiber_pairing _ hg z <;>
    simp [SaturatedGradedFamily.const_slope_pairing_eq hg, unit_step_bot_eq_zero, conePairing, radialNorm, dist_comm,
      R.bottomStep, R.top]
/-- The mixed difference of two slope pairings is bounded by the product of the input distance and the bundle filtration distance. -/
theorem FiniteGradedFamilyFiltration.slope_pairing_mixed_sub_le_dist (z z' : M.F) :
    (c.asymptoticJetPairing g z - c.asymptoticJetPairing g z') - (c'.asymptoticJetPairing g z - c'.asymptoticJetPairing g z') ≤ dist z z' * c.genericFiberDistance c' := by
  refine le_of_normalized_tendsto_of_le (((c.tendsto_jet_pairing_difference_div hg z' z).sub (c'.tendsto_jet_pairing_difference_div hg z' z)).congr
    fun q ↦ (sub_div _ _ _).symm) (tendsto_of_secant_bounds_of_affine_lim _) fun q ↦ ?_
  have hq := cone_pairing_four_point_bound (shiftedFiltrationProduct z q) (shiftedFiltrationProduct z' q) (c.jetFiber g hg q) (c'.jetFiber g hg q)
  rw [dist_shifted_product_eq_sqrt_mul] at hq
  have := mul_le_mul_of_nonneg_left (c.dist_jet_le_sqrt_mul_bundle_dist hg c' q) (by positivity : 0 ≤ √q * dist z z')
  simp only [FiniteGradedFamilyFiltration.jetPairingDifference]
  linarith [sqrt_mul_mul_sqrt_mul q (dist z z') (c.genericFiberDistance c')]
/-- A change in slope pairing is bounded above by the input distance times the generic norm of the bundle filtration. -/
theorem FiniteGradedFamilyFiltration.slope_pairing_sub_le_dist_mul_norm (z z' : M.F) : c.asymptoticJetPairing g z - c.asymptoticJetPairing g z' ≤ dist z z' * √(c.genericFiberPairing c) := by
  refine le_of_normalized_tendsto_of_le (c.tendsto_jet_pairing_difference_div hg z' z) (tendsto_of_secant_bounds_of_affine_lim _) fun q ↦ ?_
  have h := cone_pairing_sub_le_norm_mul_dist (c.jetFiber g hg q) (shiftedFiltrationProduct z q) (shiftedFiltrationProduct z' q)
  rw [c.jet_norm_eq_sqrt_mul hg, dist_shifted_product_eq_sqrt_mul] at h
  simp only [FiniteGradedFamilyFiltration.jetPairingDifference, cone_pairing_comm _ (c.jetFiber g hg q)]
  linarith [sqrt_mul_mul_sqrt_mul q (dist z z') √(c.genericFiberPairing c)]
/-- The slope pairing satisfies the filtration pairing conditions. -/
theorem FiniteGradedFamilyFiltration.slope_pairing_has_pairing_properties : IsGeodesicConcave (c.asymptoticJetPairing g) := fun x y t ht ↦ by
  refine le_of_normalized_tendsto_of_le (u := fun q ↦ (1 - t) * c.jetPairingDifference hg 0 x q + t * c.jetPairingDifference hg 0 y q)
    ((((c.tendsto_normalized_cone_jet_pairing hg x).const_mul (1 - t)).add ((c.tendsto_normalized_cone_jet_pairing hg y).const_mul t)).congr fun q ↦ by
      unfold FiniteGradedFamilyFiltration.jetPairingDifference; ring)
    (c.tendsto_normalized_cone_jet_pairing hg (geodesicInterpolate x y t)) fun q ↦ ?_
  have h := geodesic_concave_cone_pairing (c.jetFiber g hg q) (shiftedFiltrationProduct x q) (shiftedFiltrationProduct y q) t ht
  rw [← replicate_segment_eq x y q ht] at h
  simp only [FiniteGradedFamilyFiltration.jetPairingDifference, cone_pairing_comm _ (c.jetFiber g hg q)]
  linarith
/-- A generic bundle pairing and one slope pairing difference give a square-root lower bound for the other slope pairing difference. -/
theorem FiniteGradedFamilyFiltration.slope_pairing_difference_sqrt_bound (z z' : M.F) :
    c.genericFiberPairing c' - √(dist z z' ^ 2 + c.genericFiberPairing c - 2 * (c.asymptoticJetPairing g z' - c.asymptoticJetPairing g z)) * √(c'.genericFiberPairing c') ≤
      c'.asymptoticJetPairing g z' - c'.asymptoticJetPairing g z := by
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (((tendsto_const_nhds.sub
      ((c.tendsto_jet_pairing_difference_div hg z z').const_mul 2)).sqrt).mul_const _)) (c'.tendsto_jet_pairing_difference_div hg z z') ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have key := pairing_sub_sqrt_bound (shiftedFiltrationProduct z q) (shiftedFiltrationProduct z' q) (c.jetFiber g hg q) (c'.jetFiber g hg q)
  have e : dist (shiftedFiltrationProduct z q) (shiftedFiltrationProduct z' q) ^ 2 + radialNorm (c.jetFiber g hg q) ^ 2 -
      2 * (conePairing (shiftedFiltrationProduct z' q) (c.jetFiber g hg q) - conePairing (shiftedFiltrationProduct z q) (c.jetFiber g hg q)) =
      q * (dist z z' ^ 2 + c.genericFiberPairing c - 2 * (c.jetPairingDifference hg z z' q / q)) := by
    rw [dist_sq_replicate_eq, c.jet_norm_sq_eq_mul_self_pairing hg, FiniteGradedFamilyFiltration.jetPairingDifference]; field_simp
  rw [e, Real.sqrt_mul hq'.le, c'.jet_norm_eq_sqrt_mul hg, sqrt_mul_mul_sqrt_mul] at key
  rw [le_div_iff₀ hq']
  simp only [FiniteGradedFamilyFiltration.jetPairingDifference] at key ⊢
  nlinarith [c.scaled_generic_pairing_le_jet_pairing hg c' q]
/-- The difference of bundle slope pairings is bounded by the input norm times the square root of the rank defect of their meet. -/
theorem SaturatedGradedFamily.bundle_slope_pairing_sub_le (h : 𝔟.HasBoundedDegreeDefect) (h' : upperGradedFamily.HasBoundedDegreeDefect) (z : M.F) :
    𝔟.asymptoticJetPairing g z - upperGradedFamily.asymptoticJetPairing g z ≤ radialNorm z * √(𝔟.endomorphismRank + upperGradedFamily.endomorphismRank - 2 * (𝔟.meet_closed upperGradedFamily).endomorphismRank) := by
  refine le_of_normalized_tendsto_of_le (((𝔟.tendsto_normalized_cone_jet_pairing hg z).sub (upperGradedFamily.tendsto_normalized_cone_jet_pairing hg z)).congr
    fun q ↦ (sub_div _ _ _).symm) (tendsto_of_secant_bounds_of_affine_lim _) fun q ↦ ?_
  have R := is_rank_scaled_jet_map (M := M) hg q
  have shift_scale_tendsto_atTop : dist (ValuedFiltration.unitStep (𝔟.jetFiber g q)) (ValuedFiltration.unitStep (upperGradedFamily.jetFiber g q)) ≤
      √q * √(𝔟.endomorphismRank + upperGradedFamily.endomorphismRank - 2 * (𝔟.meet_closed upperGradedFamily).endomorphismRank) := by
    rw [← Real.sqrt_mul q.cast_nonneg]
    refine Real.le_sqrt_of_sq_le ?_
    rw [dist_sq_eq_norm_sq_sub_pairing, radial_norm_unit_step_sq, radial_norm_unit_step_sq, pairing_unit_step_unit_step]
    nlinarith [R.val_eq 𝔟, R.val_eq upperGradedFamily, R.asymptotic_inf_rank_le_fiber_rank 𝔟 upperGradedFamily]
  have hq := cone_pairing_four_point_bound (shiftedFiltrationProduct z q) (shiftedFiltrationProduct 0 q) (ValuedFiltration.unitStep (𝔟.jetFiber g q)) (ValuedFiltration.unitStep (upperGradedFamily.jetFiber g q))
  rw [show dist (shiftedFiltrationProduct z q) (shiftedFiltrationProduct (0 : M.F) q) = √q * radialNorm z from dist_shifted_product_eq_sqrt_mul z 0 q] at hq
  have := mul_le_mul_of_nonneg_left shift_scale_tendsto_atTop (mul_nonneg (Real.sqrt_nonneg (q : ℝ)) (radial_norm_nonneg z))
  linarith [sqrt_mul_mul_sqrt_mul q (radialNorm z) √(𝔟.endomorphismRank + upperGradedFamily.endomorphismRank - 2 * (𝔟.meet_closed upperGradedFamily).endomorphismRank)]
/-- The finite slope pairing lies between the generic fiber pairing and the pairing at the point determined by the first matrix row. -/
theorem slope_pairing_cutoff_bounds (c : FiniteGradedFamilyFiltration M) (z : M.F) R (hz : IsBoundedIntegralFiltration z R) :
    limUnder cofinite (fun s : K ↦ conePairing z (c.evaluationFiber (s, 1))) ≤ c.finiteJetPairing g z R ∧
      c.finiteJetPairing g z R ≤ conePairing z (c.evaluationFiber (-g 0 1, g 0 0)) := by
  rw [← c.slope_pairing_eq_at_cutoff hg hz]
  obtain ⟨r, hr⟩ := c.exists_generic_pairing_limit z
  have h0 : c.asymptoticJetPairing g 0 = 0 := tendsto_nhds_unique (c.tendsto_normalized_cone_jet_pairing hg 0) (by simp)
  refine ⟨((tendsto_affine_chart_cofinite (F := fun p ↦ conePairing z (c.evaluationFiber p)) hr).limUnder_eq).trans_le ?_, c.slope_pairing_le_fiber_pairing hg z⟩
  have := c.slope_pairing_add_le_box hg 0 z hr
  rwa [h0, zero_add, cone_box_comm, ultralimit_cone_smul_compat, box_const_eq_translate_levels, translate_levels_zero] at this
end FiniteJetPairings
namespace PolynomialBundleEstimates

/-- A finite sum of step intersection ranks is the constant-filtration pairing plus the contribution from the top tail. -/
theorem sum_step_ranks_eq_pairing_add {z : M.F} {R} (h : IsBoundedIntegralFiltration z R) S {n} (hn : 2 * R ≤ n) :
    conePairing (ValuedFiltration.unitStep S) z + (n - R) * RankedSubspaceSystem.subspaceRank S = ∑ i ∈ Finset.range n, RankedSubspaceSystem.subspaceRank (M := M) (S ⊓ z.step (R - i)) := by
  have top : ∀ i ∈ Finset.Ico (2 * R) n, RankedSubspaceSystem.subspaceRank (M := M) (S ⊓ z.step (R - i)) = RankedSubspaceSystem.subspaceRank S := fun i hi ↦ by
    have hi : (2 * R : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Ico.1 hi).1
    have le := z.anti (show (R : ℝ) - i ≤ -R by linarith)
    rw [h.2.1] at le
    rw [top_unique le, inf_top_eq]
  rw [← Finset.sum_range_add_sum_Ico _ hn, Finset.sum_congr rfl top, Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul, ← h.pairing_step_eq_sum_inf_rank S, Nat.cast_sub hn]
  push_cast; ring

/-- A triangular sum of initial partial sums equals the sum with weights given by the number of occurrences of each term. -/
theorem sum_range_sum_range_succ_eq_weighted (a : ℕ → ℝ) n :
    ∑ e ∈ Finset.range n, ∑ j ∈ Finset.range (e + 1), a j = ∑ j ∈ Finset.range n, (n - j : ℝ) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Finset.sum_range_succ, Nat.cast_succ, add_sub_right_comm, add_mul, one_mul,
      Finset.sum_add_distrib]
    ring

private theorem step_le_zero_ae_eq_step_lt_zero (r : ℝ) : (fun a : ℝ ↦ if a ≤ 0 then r else 0) =ᵐ[volume] fun a ↦ if a < 0 then r else 0 := by
  filter_upwards [show ∀ᵐ a : ℝ, a ≠ 0 by rw [ae_iff]; simp] with a ha
  simp only [le_iff_lt_or_eq, ha, or_false]

/-- Subtracting the strict top baseline gives an integrable step function when its bottom value is zero. -/
theorem integrable_step_sub_strict_baseline (c : FiniteGradedFamilyFiltration M) (χ : SaturatedGradedFamily M → ℝ) (h₀ : χ (SaturatedGradedFamily.const ⊥) = 0) {r}
    (h₁ : χ (SaturatedGradedFamily.const ⊤) = r) : Integrable fun a ↦ χ (c.step a) - if a < 0 then r else 0 :=
  h₁ ▸ (c.integrable_bundle_step_sub_baseline h₀).congr (EventuallyEq.rfl.sub (step_le_zero_ae_eq_step_lt_zero _))

theorem pairing_eq_integral_centered_step {L} [NormalizedCompleteValuedLattice L] (x y : ValuedFiltration L) :
    Integrable (fun a ↦ conePairing (ValuedFiltration.unitStep (x.step a)) y - if a < 0 then y.slopeMoment else 0) ∧
      conePairing x y = ∫ a, (conePairing (ValuedFiltration.unitStep (x.step a)) y - if a < 0 then y.slopeMoment else 0) := by
  have e := EventuallyEq.rfl.sub (step_le_zero_ae_eq_step_lt_zero y.slopeMoment) (f := fun a ↦ conePairing (ValuedFiltration.unitStep (x.step a)) y)
  exact ⟨(ValuedFiltration.integrable_centered_weighted_tail x y).congr e, (ValuedFiltration.pairing_eq_integral_centered_step x y).trans (integral_congr_ae e)⟩

theorem const_bundle_cutoff_pairing_eq {g} (hg : g.det ≠ 0) {z : M.F} {R} (hz : IsBoundedIntegralFiltration z R)
    S : (SaturatedGradedFamily.const S).finiteJetPairing g z R = conePairing (ValuedFiltration.unitStep S) z := by
  rw [SaturatedGradedFamily.finiteJetPairing, SaturatedGradedFamily.jet_fiber_const S hg, integralStepWindow, coordinate_product_inf, rank_coordinate_product_eq_sum, SaturatedGradedFamily.asymptotic_rank_const_family,
    Fin.sum_univ_eq_sum_range (fun i ↦ RankedSubspaceSystem.subspaceRank (M := M) (S ⊓ z.step (R - i)))]
  linarith [hz.pairing_step_eq_sum_inf_rank S]

theorem generic_bundle_pairing_comm (c c' : FiniteGradedFamilyFiltration M) : c.genericFiberPairing c' = c'.genericFiberPairing c := by
  simp only [FiniteGradedFamilyFiltration.genericFiberPairing, cone_pairing_comm]

theorem sqrt_le_of_le_mul_sqrt {x C} (hC : 0 ≤ C) (h : x ≤ C * √x) : √x ≤ C := by
  by_contra! hlt
  nlinarith [Real.mul_self_sqrt (Real.sqrt_pos.1 (hC.trans_lt hlt)).le]

end PolynomialBundleEstimates
namespace HasMatrixSplitGain
open SubspaceSystem.Sub

theorem degree_lt_of_natDegree_lt {f : K[X]} {e} (h : f.natDegree < e) : f.degree < e :=
  degree_le_natDegree.trans_lt (by exact_mod_cast h)

theorem degree_lt_of_nonzero_natDegree_lt {f : K[X]} {e} (h : f ≠ 0 → f.natDegree < e) : f.degree < e := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · exact degree_lt_of_natDegree_lt (h hf)

theorem polynomial_mul_degree_lt_of_bound {u f : K[X]} {e m e' : ℕ} (hu : u.natDegree ≤ m) (hf : f.degree < e)
    (h : e + m ≤ e') :
    (u * f).degree < e' :=
  (HomogeneousPolynomialMatrices.degree_mul_lt_add_of_nat_degree_le hu hf).trans_le (by exact_mod_cast h)

theorem polynomial_X_pow_degree_lt {i e : ℕ} (h : i < e) : (X ^ i : K[X]).degree < e :=
  HomogeneousPolynomialMatrices.degree_X_pow_fin_lt ⟨i, h⟩

theorem row_linear_polynomial_nat_degree_le (g : Matrix (Fin 2) (Fin 2) K) i : (rowLinearPolynomial g i).natDegree ≤ 1 :=
  natDegree_linear_le

theorem row_linear_polynomial_pow_degree_le (g : Matrix (Fin 2) (Fin 2) K) i n :
    (rowLinearPolynomial g i ^ n).natDegree ≤ n :=
  by simpa using natDegree_pow_le_of_le n (row_linear_polynomial_nat_degree_le g i)

/-- Multiplies the two row polynomials with complementary exponents at the specified index. -/
def binaryFormBasisPolynomial (g : Matrix (Fin 2) (Fin 2) K) (e j : ℕ) : K[X] := rowLinearPolynomial g 0 ^ j * rowLinearPolynomial g 1 ^ (e - 1 - j)

theorem second_row_poly_pow_degree_lt (g : Matrix (Fin 2) (Fin 2) K) {e j} (h : j < e) :
    (rowLinearPolynomial g 1 ^ (e - 1 - j)).degree < (e - j : ℕ) :=
  degree_lt_of_natDegree_lt ((row_linear_polynomial_pow_degree_le g 1 _).trans_lt (by omega))

theorem binary_form_basis_degree_lt (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) : (binaryFormBasisPolynomial g e j).degree < e :=
  degree_lt_of_natDegree_lt (GradedMatrixCalculus.nat_degree_row_basis_lt g ⟨j, h⟩)

open HomogeneousPolynomialMatrices in
/-- An invertible change of variables gives a binary-form basis expansion for every polynomial in the degree window. -/
theorem exists_binary_form_basis_expansion {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {f : K[X]}
    (hf : f.degree < e) :
    ∃ c : Fin e → K, f = ∑ j, c j • binaryFormBasisPolynomial g e j := by
  obtain ⟨y, hy⟩ := exists_substitution_coeff_preimage hg (coefficientVector e f)
  rw [homogeneous_substitution_mul_vec] at hy
  exact ⟨y, (polynomial_eq_of_coeff_vector_eq hf (degree_row_basis_sum_lt g y) hy).trans
    (by simp [binaryFormBasisPolynomial, smul_eq_C_mul])⟩

/-- Forms a vector by multiplying the given module element by the initial coefficients of a polynomial. -/
def coeffVectorOfScalarMultiples e (f : K[X]) (w : M.W) : Fin e → M.W := fun r ↦ f.coeff r • w
/-- Represents a polynomial linear map by the coefficients of its images of the initial monomials. -/
def polynomialLinearMapMatrix (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) : Matrix (Fin e') (Fin e) K :=
  fun r i ↦ (T (X ^ (i : ℕ))).coeff r

theorem coeff_vector_smul_polynomial e (c : K) (f : K[X]) (w : M.W) : coeffVectorOfScalarMultiples e (c • f) w = c • coeffVectorOfScalarMultiples e f w := by
  funext r
  simp [coeffVectorOfScalarMultiples, mul_smul]

theorem coeff_vector_finset_sum {J} (s : Finset J) (e : ℕ) (f : J → K[X]) (w : M.W) :
    coeffVectorOfScalarMultiples e (∑ j ∈ s, f j) w = ∑ j ∈ s, coeffVectorOfScalarMultiples e (f j) w := by
  funext r
  simp [coeffVectorOfScalarMultiples, finsetSum_coeff, Finset.sum_smul]

theorem polynomial_mul_matrix_eq_linear_map (u : K[X]) (e e' : ℕ) : polynomialMulMatrix u e e' = polynomialLinearMapMatrix (LinearMap.mulLeft K u) e e' := rfl

/-- A coefficient of a linear image is the sum of the monomial image coefficients weighted by the input polynomial coefficients. -/
theorem sum_monomial_image_coeff_eq (T : K[X] →ₗ[K] K[X]) {e : ℕ} {f : K[X]} (hf : f.degree < e) r :
    ∑ i : Fin e, (T (X ^ (i : ℕ))).coeff r * f.coeff i = (T f).coeff r := by
  by_cases h0 : f = 0
  · simp [h0]
  have hn := (natDegree_lt_iff_degree_lt h0).2 hf
  conv_rhs => rw [as_sum_range' f e hn]
  simp [finsetSum_coeff, Finset.sum_range, ← smul_X_eq_monomial, mul_comm]

/-- The matrix of a polynomial linear map sends the coefficient vector of a bounded-degree polynomial to the coefficient vector of its image. -/
theorem polynomial_matrix_action_coeff_vector (T : K[X] →ₗ[K] K[X]) {e : ℕ} (e' : ℕ) {f : K[X]} (hf : f.degree < e)
    w :
    generated_subspace_action M.W (polynomialLinearMapMatrix T e e') (coeffVectorOfScalarMultiples e f w) = coeffVectorOfScalarMultiples e' (T f) w := by
  funext r
  simp only [generated_subspace_action_apply, polynomialLinearMapMatrix, coeffVectorOfScalarMultiples, smul_smul, ← Finset.sum_smul, sum_monomial_image_coeff_eq T hf]

/-- Truncated matrices compose when the image of every input monomial lies inside the intermediate degree window. -/
theorem polynomial_matrix_mul_eq_comp (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ)
    (h : ∀ i < e, (T (X ^ i)).degree < e') :
    polynomialLinearMapMatrix S e' e'' * polynomialLinearMapMatrix T e e' = polynomialLinearMapMatrix (S ∘ₗ T) e e'' := by
  ext r i
  simp only [Matrix.mul_apply, polynomialLinearMapMatrix, LinearMap.comp_apply]
  exact sum_monomial_image_coeff_eq S (h i i.2) r

theorem subspace_map_polynomial_matrix_comp (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ)
    (h : ∀ i < e, (T (X ^ i)).degree < e')
    (A : M.Sub (Fin e)) :
    (A.map (polynomialLinearMapMatrix T e e')).map (polynomialLinearMapMatrix S e' e'') = A.map (polynomialLinearMapMatrix (S ∘ₗ T) e e'') := by
  rw [subspace_map_map_eq_mul, polynomial_matrix_mul_eq_comp S T e'' h]

theorem polynomial_linear_map_matrix_id (e : ℕ) : polynomialLinearMapMatrix (LinearMap.id : K[X] →ₗ[K] K[X]) e e = 1 := by
  ext r i
  simp [polynomialLinearMapMatrix, Matrix.one_apply, coeff_X_pow, Fin.val_inj]

theorem polynomial_linear_map_matrix_sum {J : Type*} (s : Finset J) (T : J → K[X] →ₗ[K] K[X]) e e' :
    polynomialLinearMapMatrix (∑ j ∈ s, T j) e e' = ∑ j ∈ s, polynomialLinearMapMatrix (T j) e e' := by
  ext r i
  simp [polynomialLinearMapMatrix, Matrix.sum_apply, LinearMap.sum_apply, finsetSum_coeff]

theorem generated_subspace_action_finset_sum {ι κ J : Type} [Fintype ι] s (t : J → Matrix κ ι K) x :
    generated_subspace_action M.W (∑ j ∈ s, t j) x = ∑ j ∈ s, generated_subspace_action M.W (t j) x := by
  ext k
  simp only [generated_subspace_action_apply, Finset.sum_apply, Matrix.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

/-- The change-of-basis matrix acts by summing the module-valued coefficient vectors of the binary-form basis polynomials. -/
theorem binary_basis_matrix_action_eq_sum (g : Matrix (Fin 2) (Fin 2) K) e x :
    generated_subspace_action M.W (homogeneousSubstitutionMatrix g e) x = ∑ i : Fin e, coeffVectorOfScalarMultiples e (binaryFormBasisPolynomial g e i) (x i) := by
  funext r
  rw [generated_subspace_action_apply, Finset.sum_apply]
  rfl

def coordinateProductFamily (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) e : M.Sub (Fin e) :=
  (coordinateProduct fun j : Fin e ↦ A j).map (homogeneousSubstitutionMatrix g e)


/-- A basis polynomial times a vector in its indexed subspace yields a coefficient vector in the transformed product. -/
theorem binary_basis_coeff_vector_mem (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) {e j : ℕ} (hj : j < e)
    {w}
    (hw : (fun _ ↦ w) ∈ (A j).1) : coeffVectorOfScalarMultiples e (binaryFormBasisPolynomial g e j) w ∈ (coordinateProductFamily g A e).1 := by
  classical
  rw [coordinateProductFamily, mem_subspace_map]
  refine ⟨Pi.single (⟨j, hj⟩ : Fin e) w, (mem_coordinate_product_iff _ _).2 fun i ↦ ?_, ?_⟩
  · rcases eq_or_ne i ⟨j, hj⟩ with rfl | hi
    · simpa using hw
    · convert (A i).1.zero_mem using 1
      exact funext fun _ ↦ by simp [Pi.single_eq_of_ne hi]
  · rw [binary_basis_matrix_action_eq_sum, Fintype.sum_eq_single (⟨j, hj⟩ : Fin e)]
    · simp
    exact fun i hi ↦ funext fun r ↦ by simp [coeffVectorOfScalarMultiples, Pi.single_eq_of_ne hi]

/-- A polynomial divisible by the prescribed row power contributes to the transformed product when its vector belongs to every relevant component. -/
theorem row_pow_mul_coeff_vector_mem {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit)
    {e i : ℕ} {w : M.W}
    (hw : ∀ r, i ≤ r → (fun _ ↦ w) ∈ (A r).1) {f : K[X]} (hf : f.degree < (e - i : ℕ)) :
    coeffVectorOfScalarMultiples e (rowLinearPolynomial g 0 ^ i * f) w ∈ (coordinateProductFamily g A e).1 := by
  obtain ⟨c, rfl⟩ := exists_binary_form_basis_expansion hg hf
  rw [Finset.mul_sum, coeff_vector_finset_sum]
  refine (coordinateProductFamily g A e).1.sum_mem fun k _ ↦ ?_
  have hk : i + k < e := by have := k.2; omega
  have hb : rowLinearPolynomial g 0 ^ i * (c k • binaryFormBasisPolynomial g (e - i) k) = c k • binaryFormBasisPolynomial g e (i + k) := by
    simp only [mul_smul_comm, binaryFormBasisPolynomial, ← mul_assoc, ← pow_add,
      show e - i - 1 - (k : ℕ) = e - 1 - (i + k) by omega]
  rw [hb, coeff_vector_smul_polynomial]
  exact (coordinateProductFamily g A e).1.smul_mem _ (binary_basis_coeff_vector_mem g A hk (hw _ (Nat.le_add_right i k)))

/-- A linear map sends one transformed product into another when its basis images have the specified divisibility and their component subspaces are ordered. -/
theorem map_binary_basis_le_of_divisibility (g : Matrix (Fin 2) (Fin 2) K) {g' : Matrix (Fin 2) (Fin 2) K}
    (hg' : g'.det ≠ 0)
    {A A' : ℕ → M.Sub Unit} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (σ : ℕ → ℕ)
    (hA : ∀ i r, σ i ≤ r → A i ≤ A' r)
    (h : ∀ i < e, ∃ f : K[X], f.degree < (e' - σ i : ℕ) ∧ T (binaryFormBasisPolynomial g e i) = rowLinearPolynomial g' 0 ^ σ i * f) :
    (coordinateProductFamily g A e).map (polynomialLinearMapMatrix T e e') ≤ coordinateProductFamily g' A' e' := by
  rw [coordinateProductFamily, subspace_map_map_eq_mul, subspace_map_le_iff_le_pullback, subspace_le_iff_coe_le]
  intro x hx
  rw [mem_subspace_pullback, generated_subspace_action_mul, binary_basis_matrix_action_eq_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  obtain ⟨f, hf, hT⟩ := h i i.2
  rw [polynomial_matrix_action_coeff_vector T e' (binary_form_basis_degree_lt g i.2), hT]
  exact row_pow_mul_coeff_vector_mem hg' A' (fun r hr ↦ subspace_le_iff_coe_le.1 (hA i r hr) ((mem_coordinate_product_iff _ x).1 hx i)) hf

/-- Adding at least the multiplier degree to the window ensures its multiplication matrix maps the family into the larger level. -/
theorem map_polynomial_mul_le_of_degree {a : GradedSubspaceFamily M} (h : a.IsLinearMulStable) {u : K[X]} {e e'} (he : e + u.natDegree ≤ e') :
    (a e).map (polynomialMulMatrix u e e') ≤ a e' :=
  GradedMatrixCalculus.map_polynomial_le_of_linear_mul_stable h fun _ _ ↦ by omega

end HasMatrixSplitGain
end PolynomialFiltrations
end Shukta
end
end
end
end
