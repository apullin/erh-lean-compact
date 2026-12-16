module

public import ERH.Amplification.Theta.QuadraticContraction

/-! Compares supported entropy integrals with discrete box profiles using shifted quadratic bounds for the theta iterates. -/

@[expose] public section

noncomputable section
namespace ShuktaAnalysis.StepBoxUnion

open AdjacentProfileAveraging MeasureTheory Set

private theorem box_scale_pos B₁ : (0 : ℝ) < boxScale B₁ := by
  simp [boxScale]; positivity

/-- The weighted box profile is the sum over the boxes of the lintegrals of the scaled theta iterates divided by the box variable. -/
theorem box_lintegral_le_log_mul_sq {B₁ μ} (hμ : 0 < μ) i :
    ENNReal.ofReal (weightedBoxProfile B₁ μ i) = ∑ B ∈ Finset.Icc 2 B₁,
      ∫⁻ u in Ioo (2 * B * μ / boxScale B₁) ((2 * B + 2) * μ / boxScale B₁), .ofReal
        (8 * boxStep B * geometricIteration (boxGamma B₁ B μ) (boxStep B) (core_existence_of_weak_reduction B) i / u) := by
  have hm := box_scale_pos B₁
  rw [weightedBoxProfile, ENNReal.ofReal_sum_of_nonneg fun B _ ↦
    mul_nonneg (mul_nonneg (Real.log_nonneg (by simp)) (by rw [boxStep]; positivity))
      (geometric_iteration_nonneg _ _ _ i)]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hB := (Finset.mem_Icc.1 hB).1
  have hpos : 0 < 2 * B * μ / boxScale B₁ := by positivity
  rw [mul_assoc, ← integral_inv_box_interval_eq_log hm hμ (by omega), ← integral_mul_const,
    ofReal_integral_eq_lintegral_ofReal]
  · simp_rw [inv_mul_eq_div]
  · exact ((continuousOn_inv₀.mono fun u hu ↦ (hpos.trans_le hu.1).ne').integrableOn_Icc.mono_set
      Ioo_subset_Icc_self).mul_const _
  · exact ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ mul_nonneg
      (inv_nonneg.2 (hpos.trans hu.1).le) (mul_nonneg (by rw [boxStep]; positivity) (geometric_iteration_nonneg _ _ _ i))

/-- The supported entropy at a positive integer multiple of the input is bounded by the corresponding weighted box profile value. -/
theorem entropy_le_box_profile_same_index {B₁} (hB₁ : 2 ≤ B₁) {μ} (hμ : 0 < μ) {i : ℕ} (hi : 1 ≤ i) :
    supportedEntropyProfile (boxScale B₁) (i * μ) μ ≤ ENNReal.ofReal (weightedBoxProfile B₁ μ i) := by
  have hm := box_scale_pos B₁
  rw [supported_entropy_eq_sum_intervals (by simp [boxScale]; rfl) hμ hi, box_lintegral_le_log_mul_sq hμ]
  refine Finset.sum_le_sum fun B hB ↦ setLIntegral_mono' measurableSet_Ioo fun u ⟨h1, h2⟩ ↦ ?_
  have hB := (Finset.mem_Icc.1 hB).1
  have : 0 < u := h1.trans' (by positivity)
  unfold digitKernelEnergy
  gcongr
  have hB' : (2 : ℝ) ≤ B := mod_cast hB
  have hle : boxGamma B₁ B μ ≤ (B + 5) / (B + 1) := max_le (sub_le_self _ (by positivity)) (by positivity)
  refine le_trans ?_ (theta_iterate_quadratic_bounds hB rfl (le_max_right _ _) (hle.trans (by field_simp; linarith))
    ((div_le_iff₀ (by positivity)).2 (hle.trans (by field_simp; linarith))) le_rfl i).1
  gcongr max ?_ 0 ^ 2
  refine le_trans ?_ (sub_le_sub_right (sub_le_sub_right (le_max_left _ _) _) _)
  rw [boxIntercept]; field_simp at *; nlinarith [mul_pos this (sub_pos.2 h1), mul_nonneg i.cast_nonneg (sub_pos.2 h2).le]

/-- The weighted box profile at an index of at least six is bounded by supported entropy evaluated five indices earlier. -/
theorem box_profile_le_entropy_sub_five {B₁} (hB₁ : 2 ≤ B₁) {μ} (hμ : 0 < μ) {i : ℕ} (hi : 6 ≤ i) :
    ENNReal.ofReal (weightedBoxProfile B₁ μ i) ≤ supportedEntropyProfile (boxScale B₁) (((i : ℝ) - 5) * μ) μ := by
  have hm := box_scale_pos B₁
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_succ_le hi)
  push_cast [add_sub_cancel_right]
  rw [supported_entropy_eq_sum_intervals (by simp [boxScale]; rfl) hμ (by omega), box_lintegral_le_log_mul_sq hμ]
  refine Finset.sum_le_sum fun B hB ↦ setLIntegral_mono' measurableSet_Ioo fun u ⟨h1, h2⟩ ↦ ?_
  have hB' : (2 : ℝ) ≤ B := mod_cast (Finset.mem_Icc.1 hB).1
  have : 0 < u := h1.trans' (by positivity)
  unfold digitKernelEnergy
  gcongr
  have he : 0 < boxStep B := by rw [boxStep]; positivity
  refine (mul_le_mul_of_nonneg_left (theta_iterate_le_fixed_profile (le_max_right _ _) he _ _) (by positivity)).trans
    ((scaled_fixed_profile_le_sq (le_max_right _ _) he _).2.trans
      (pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (le_max_right _ _)) 2))
  push_cast
  rw [sub_le_iff_le_add, max_le_iff, ← sub_le_iff_le_add, le_max_iff, or_iff_not_imp_right]
  refine ⟨fun ha ↦ ?_, by positivity⟩
  calc _ ≤ 1 - 2 * ((2 * B + 2) * μ / boxScale B₁) - 4 * (j * μ) / (boxScale B₁ * (2 * B * μ / boxScale B₁)) := by
        rw [boxIntercept, boxStep] at *; field_simp at *; nlinarith
    _ ≤ _ := by gcongr

end ShuktaAnalysis.StepBoxUnion
