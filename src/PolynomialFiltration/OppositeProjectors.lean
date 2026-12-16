module

public import ShuktaDegree.LatticeDegrees
public import PolynomialFiltration.GradedSaturation

/-! Builds complementary idempotents for opposite integral filtration steps and bounds endomorphism images by their graded support. -/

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
  noncomm_ring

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
