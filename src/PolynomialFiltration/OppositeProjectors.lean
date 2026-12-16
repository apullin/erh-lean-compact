module

public import ShuktaDegree.LatticeDegrees
public import PolynomialFiltration.GradedSaturation

/-! Builds complementary idempotents for opposite integral filtration steps and bounds endomorphism images by their graded support. -/

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone SubspaceSystem SubspaceSystem.Sub
namespace PolynomialFiltrations.OppositeFiltrationGrading
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {z z' : M.F} {R : ℕ}

theorem integral_step_eq_top_of_le (hz : IsBoundedIntegralFiltration z R) {m : ℤ} (hm : m ≤ -R) : z.step m = ⊤ :=
  top_unique (by rw [← hz.2.1]; exact z.anti (by exact_mod_cast hm))

theorem integral_step_eq_bot_of_lt (hz : IsBoundedIntegralFiltration z R) {m} (hm : (R : ℤ) < m) : z.step m = ⊥ :=
  eq_bot_iff.2 (by rw [← hz.2.2]; exact z.anti (by exact_mod_cast Int.add_one_le_iff.2 hm))

open Int Set in
theorem iSup_step_above_eq_integer_step (hz : IsBoundedIntegralFiltration z R) (a : ℝ) : ⨆ b ∈ Ioi (-a), z.step b = z.step (1 - ⌈a⌉ : ℤ) := by
  refine le_antisymm (iSup₂_le fun b hb ↦ ?_) (le_iSup₂_of_le ((1 - ⌈a⌉ : ℤ) : ℝ) ?_ le_rfl)
  · rw [hz.1 b]
    exact z.anti (cast_le.2 (le_ceil_iff.2 (by push_cast; linarith [le_ceil a, mem_Ioi.1 hb])))
  · exact mem_Ioi.2 (by push_cast; linarith [ceil_lt_add_one a])

open Set in
theorem half_integer_mass_zero_and_step_eq (hz : IsBoundedIntegralFiltration z R) (m : ℤ) : z.slopeMeasure {(m : ℝ) - 1 / 2} = 0 ∧ z.step (m - 1 / 2) = z.step m := by
  have hs : z.step (m - 1 / 2) = z.step m := by
    rw [hz.1]; congr 2; exact Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
  refine ⟨?_, hs⟩
  have h0 : z.slopeMeasure.real (Ico ((m : ℝ) - 1 / 2) m) = 0 := by
    rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 (by linarith)) measurableSet_Ici,
      ValuedFiltration.slope_measure_real_Ici, ValuedFiltration.slope_measure_real_Ici, hs, sub_self]
  rw [measureReal_eq_zero_iff] at h0
  exact measure_mono_null (singleton_subset_iff.2
    (show (m : ℝ) - 1 / 2 ∈ Ico ((m : ℝ) - 1 / 2) m from ⟨le_rfl, by linarith⟩)) h0

open ContinuousValuedLattice in
private theorem eq_of_le_of_common_complement {x y c : M.Sub Unit} (hxy : x ≤ y) (hx : IsCompl x c) (hy : IsCompl y c) : x = y := by
  have v := val_sup_add_val_inf x c
  have w := val_sup_add_val_inf y c
  rw [hx.sup_eq_top, hx.inf_eq_bot] at v
  rw [hy.sup_eq_top, hy.inf_eq_bot] at w
  exact hxy.eq_of_not_lt fun hlt ↦ (strict hlt).ne (by linarith)

variable (h : ValuedFiltration.IsOppositeFiltration z z') (hz : IsBoundedIntegralFiltration z R)
include h hz

theorem opposite_steps_is_compl (a : ℝ) : IsCompl (z'.step a) (z.step (1 - ⌈a⌉ : ℤ)) := by
  rw [← iSup_step_above_eq_integer_step hz a]; exact h.symm.isCompl_step_sup_opposite_strict a

theorem opposite_integer_steps_is_compl (m : ℤ) : IsCompl (z.step m) (z'.step (1 - m : ℤ)) := by
  have := opposite_steps_is_compl h hz ((1 - m : ℤ) : ℝ)
  rw [Int.ceil_intCast, sub_sub_cancel] at this
  exact this.symm

theorem opposite_is_bounded_integral : IsBoundedIntegralFiltration z' R := by
  refine ⟨fun a ↦ (eq_of_le_of_common_complement (z'.anti (Int.le_ceil a))
    (by simpa using opposite_steps_is_compl h hz (⌈a⌉ : ℤ)) (opposite_steps_is_compl h hz a)).symm, ?_, ?_⟩
  · simpa [hz.2.2] using (opposite_integer_steps_is_compl h hz (R + 1)).sup_eq_top
  · simpa [hz.2.1, add_comm] using (opposite_integer_steps_is_compl h hz (-R)).inf_eq_bot

omit h hz in
/-- A family of idempotents whose images and complementary images realize the corresponding integer steps of an opposite filtration pair. -/
structure OppositeStepProjectors (z z' : M.F) (R : ℕ) (e : ℤ → M.toSubspaceSystem.admissibleEndomorphismAlgebra) : Prop where
  opposite_pairs : ValuedFiltration.IsOppositeFiltration z z'
  int : IsBoundedIntegralFiltration z R
  idem : ∀ m, e m * e m = e m
  integerMatrixSubspaceImage : ∀ m : ℤ, endomorphismImage (e m) ⊤ = z.step m
  ker : ∀ m : ℤ, endomorphismImage (1 - e m) ⊤ = z'.step (1 - m : ℤ)

/-- A bounded integral filtration and an opposite filtration admit step projectors onto their complementary subspaces. -/
theorem exists_opposite_step_projectors : ∃ e, OppositeStepProjectors z z' R e := by
  choose e he using fun m : ℤ ↦ exists_idempotent_of_isCompl (opposite_integer_steps_is_compl h hz m)
  exact ⟨e, h, hz, fun m ↦ (he m).1, fun m ↦ (he m).2.1, fun m ↦ (he m).2.2⟩

omit h hz
def shiftedMeet (e : ℤ → M.toSubspaceSystem.admissibleEndomorphismAlgebra) m := e m - e (m + 1)

open Finset in
private theorem sum_projector_diffs_telescopes (e : ℤ → M.toSubspaceSystem.admissibleEndomorphismAlgebra) (a : ℤ) :
    ∀ n : ℕ, ∑ m ∈ Icc a (a + n), shiftedMeet e m = e a - e (a + n + 1)
  | 0 => by simp [shiftedMeet]
  | n + 1 => by
    rw [Nat.cast_succ, ← add_assoc, ← insert_Icc_right_eq_Icc_add_one (by omega),
      sum_insert (by simp), sum_projector_diffs_telescopes e a n, shiftedMeet]
    abel

namespace OppositeStepProjectors
variable {e : ℤ → M.toSubspaceSystem.admissibleEndomorphismAlgebra} (c : OppositeStepProjectors z z' R e)
include c

theorem complement_step_projector_idempotent m : (1 - e m) * (1 - e m) = 1 - e m := IsIdempotentElem.one_sub (c.idem m)

theorem complement_projector_succ_image m : endomorphismImage (1 - e (m + 1)) ⊤ = z'.step (-m) := by
  rw [c.ker]; congr 1; push_cast; ring

theorem projector_mul_of_le {l m} (hl : l ≤ m) : e l * e m = e m :=
  (endomorphism_image_le_idempotent_iff (c.idem l)).1 (by rw [c.integerMatrixSubspaceImage, c.integerMatrixSubspaceImage]; exact z.anti (Int.cast_le.2 hl))

theorem projector_mul_of_ge {l m} (hl : l ≤ m) : e m * e l = e m := by
  have H := (endomorphism_image_le_idempotent_iff (f := 1 - e l) (c.complement_step_projector_idempotent m)).1
    (by rw [c.ker, c.ker]; exact z'.anti (Int.cast_le.2 (by omega)))
  calc
    _ = (1 - e m) * (1 - e l) - (1 - e m - e l) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one]
      abel
    _ = e m := by rw [H]; abel

theorem projector_eq_zero_of_upper_lt {m} (hm : (R : ℤ) < m) : e m = 0 :=
  endomorphism_image_top_eq_bot_iff.1 (by rw [c.integerMatrixSubspaceImage]; exact integral_step_eq_bot_of_lt c.int hm)

theorem projector_eq_one_of_le_lower {m : ℤ} (hm : m ≤ -R) : e m = 1 :=
  (sub_eq_zero.1 (endomorphism_image_top_eq_bot_iff.1
    (by rw [c.ker]; exact integral_step_eq_bot_of_lt (opposite_is_bounded_integral c.opposite_pairs c.int) (by omega)))).symm

theorem projector_mul_grade_eq_of_le {l m : ℤ} (hl : l ≤ m) : e l * shiftedMeet e m = shiftedMeet e m := by
  rw [shiftedMeet, mul_sub, c.projector_mul_of_le hl, c.projector_mul_of_le (by omega : l ≤ m + 1)]

theorem projector_mul_grade_eq_zero_of_lt {l m : ℤ} (hl : m < l) : e l * shiftedMeet e m = 0 := by
  rw [shiftedMeet, mul_sub, c.projector_mul_of_ge hl.le, c.projector_mul_of_ge (by omega : m + 1 ≤ l), sub_self]

theorem grade_mul_projector_eq_of_le {l m : ℤ} (hl : l ≤ m) : shiftedMeet e m * e l = shiftedMeet e m := by
  rw [shiftedMeet, sub_mul, c.projector_mul_of_ge hl, c.projector_mul_of_ge (by omega : l ≤ m + 1)]

theorem grade_mul_projector_eq_zero_of_lt {l m : ℤ} (hl : m < l) : shiftedMeet e m * e l = 0 := by
  rw [shiftedMeet, sub_mul, c.projector_mul_of_le hl.le, c.projector_mul_of_le (by omega : m + 1 ≤ l), sub_self]

theorem grade_projector_idempotent (m : ℤ) : shiftedMeet e m * shiftedMeet e m = shiftedMeet e m := by
  nth_rw 1 [shiftedMeet]
  rw [sub_mul, c.projector_mul_grade_eq_of_le le_rfl, c.projector_mul_grade_eq_zero_of_lt (lt_add_one m), sub_zero]

theorem grade_projectors_mul_eq_zero_of_ne {l m : ℤ} (hl : l ≠ m) : shiftedMeet e l * shiftedMeet e m = 0 := by
  rw [shiftedMeet, sub_mul]
  rcases hl.lt_or_gt with hl | hl
  · rw [c.projector_mul_grade_eq_of_le hl.le, c.projector_mul_grade_eq_of_le (by omega), sub_self]
  · rw [c.projector_mul_grade_eq_zero_of_lt hl, c.projector_mul_grade_eq_zero_of_lt (by omega), sub_zero]

theorem sum_grade_projectors_eq_one : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, shiftedMeet e m = 1 := by
  have := sum_projector_diffs_telescopes e (-R) (2 * R)
  rw [show -(R : ℤ) + ((2 * R : ℕ) : ℤ) = R by push_cast; ring] at this
  rw [this, c.projector_eq_one_of_le_lower le_rfl, c.projector_eq_zero_of_upper_lt (by omega), sub_zero]

theorem grade_projector_image_eq_step_inf (m : ℤ) : endomorphismImage (shiftedMeet e m) ⊤ = z.step m ⊓ z'.step (-m) := by
  have h1 : shiftedMeet e m = e m * (1 - e (m + 1)) := by
    rw [shiftedMeet, mul_sub, mul_one, c.projector_mul_of_le (by omega)]
  rw [← c.integerMatrixSubspaceImage m, ← c.complement_projector_succ_image m, endomorphism_image_inf_of_commute (c.idem m) (c.complement_step_projector_idempotent (m + 1)) ?_, ← h1]
  rw [mul_sub, sub_mul, mul_one, one_mul, c.projector_mul_of_le (by omega : m ≤ m + 1), c.projector_mul_of_ge (by omega : m ≤ m + 1)]

/-- An endomorphism image lies in the join of the graded images on which its projections may be nonzero. -/
theorem image_le_iSup_of_grade_support {f : M.toSubspaceSystem.admissibleEndomorphismAlgebra} {p : ℤ → Prop} (hf : ∀ i, ¬ p i → shiftedMeet e i * f = 0) :
    endomorphismImage f (⊤ : M.Sub Unit) ≤ ⨆ i, ⨆ _ : p i, (endomorphismImage (shiftedMeet e i) ⊤ : M.Sub Unit) := by
  rw [← one_mul f, ← c.sum_grade_projectors_eq_one, Finset.sum_mul]
  refine endomorphism_image_sum_le_of_forall fun i _ ↦ ?_
  by_cases hp : p i
  · exact le_iSup₂_of_le i hp (endomorphism_image_top_mul_le _ _)
  · rw [hf i hp, endomorphism_image_zero]; exact bot_le

theorem step_eq_iSup_grade_images (m : ℤ) : z.step m = ⨆ i ≥ m, (endomorphismImage (shiftedMeet e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi ↦ ?_)
  · rw [← c.integerMatrixSubspaceImage m]; exact c.image_le_iSup_of_grade_support fun i hi ↦ c.grade_mul_projector_eq_zero_of_lt (not_le.1 hi)
  · rw [c.grade_projector_image_eq_step_inf]; exact inf_le_left.trans (z.anti (Int.cast_le.2 hi))

theorem opposite_step_eq_iSup_grade_images (m : ℤ) : z'.step (-m) = ⨆ i ≤ m, (endomorphismImage (shiftedMeet e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi ↦ ?_)
  · rw [← c.complement_projector_succ_image m]
    exact c.image_le_iSup_of_grade_support fun i hi ↦ by rw [mul_sub, mul_one, c.grade_mul_projector_eq_of_le (by omega), sub_self]
  · rw [c.grade_projector_image_eq_step_inf]; exact inf_le_right.trans (z'.anti (neg_le_neg (Int.cast_le.2 hi)))

theorem compatible_iff_step_projector_stable (S : M.Sub Unit) : ValuedFiltration.IsSplitElement z z' S ↔ ∀ m, S.endomorphismImage (e m) ≤ S := by
  have h' := opposite_is_bounded_integral c.opposite_pairs c.int
  have key : ∀ m : ℤ, S.endomorphismImage (e m) ≤ S ↔ S = S ⊓ z.step m ⊔ S ⊓ z'.step (1 - m : ℤ) := fun m ↦ by
    rw [endomorphism_stable_iff_idempotent_split (c.idem m), c.integerMatrixSubspaceImage, c.ker]
  simp only [key, c.opposite_pairs.is_split_element_iff_step_decomposition]
  refine ⟨fun H m ↦ ?_, fun H a _ ↦ le_antisymm ?_ (sup_le inf_le_left inf_le_left)⟩
  · obtain ⟨h0, hs⟩ := half_integer_mass_zero_and_step_eq c.int m
    have := H _ h0
    rwa [hs, h'.1, show ⌈-((m : ℝ) - 1 / 2)⌉ = 1 - m from
      Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩] at this
  · have := (H (1 - ⌈-a⌉)).le
    rw [sub_sub_cancel, ← h'.1] at this
    exact this.trans (sup_le_sup_right (inf_le_inf_left _
      (z.anti (by push_cast; linarith [Int.ceil_lt_add_one (-a)]))) _)

theorem is_split_element_iff_step_decomposition (S : M.Sub Unit) : ValuedFiltration.IsSplitElement z z' S ↔ ∀ m, S.endomorphismImage (shiftedMeet e m) ≤ S := by
  rw [c.compatible_iff_step_projector_stable]
  refine ⟨fun H m ↦ (endomorphism_image_sub_le_sup (e m) (e (m + 1)) S).trans (sup_le (H m) (H (m + 1))), fun H m ↦ ?_⟩
  rw [← mul_one (e m), ← c.sum_grade_projectors_eq_one, Finset.mul_sum]
  refine endomorphism_image_sum_le_of_forall fun i _ ↦ ?_
  rcases le_or_gt m i with hi | hi
  · rw [c.projector_mul_grade_eq_of_le hi]; exact H i
  · rw [c.projector_mul_grade_eq_zero_of_lt hi, endomorphism_image_zero]; exact bot_le
end OppositeStepProjectors

end PolynomialFiltrations.OppositeFiltrationGrading
end Shukta
