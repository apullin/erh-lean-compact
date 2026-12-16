module

public import Amplification.Theta.QuadraticContraction

/-! Compares supported entropy integrals with discrete box profiles using shifted quadratic bounds for the theta iterates. -/

@[expose] public section

noncomputable section
namespace ShuktaAnalysis.StepBoxUnion

open ShuktaAnalysis.AdjacentProfileAveraging MeasureTheory Set
open scoped ENNReal

/-- The affine box expression bounds the entropy integrand's quadratic argument from above throughout the interval. -/
theorem entropy_argument_le_box_upper {m μ u : ℝ} (hm : 0 < m) (hμ : 0 < μ) (B j : ℕ)
    (hu : u ∈ Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m)) :
    1 - 2 * u - 4 * ((j : ℝ) * μ) / (m * u) ≤ 1 - 4 * B * μ / m - 4 * j * boxStep B := by
  obtain ⟨hu1, hu2⟩ := hu
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hu0 := lt_of_le_of_lt (by positivity) hu1
  rw [div_lt_iff₀ hm] at hu1
  rw [lt_div_iff₀ hm] at hu2
  have h1 : 4 * B * μ / m ≤ 2 * u := by
    rw [div_le_iff₀ hm]; linarith
  have h2 : 4 * j * boxStep B ≤ 4 * ((j : ℝ) * μ) / (m * u) := by
    unfold boxStep
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hu2.le hj0]
  linarith

/-- The positive shifted lower expression bounds the entropy integrand's quadratic argument from below throughout the box interval. -/
theorem shifted_lower_le_entropy_argument {m μ u : ℝ} (hm : 0 < m) (hμ : 0 < μ) {B : ℕ} (hB : 2 ≤ B) (j : ℕ)
    (hu : u ∈ Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m))
    (ha : 0 < 1 + 8 * boxStep B - 4 * B * μ / m - 4 * boxStep B * (j + 5)) :
    1 + 8 * boxStep B - 4 * B * μ / m - 4 * boxStep B * (j + 5) ≤
      1 - 2 * u - 4 * ((j : ℝ) * μ) / (m * u) := by
  obtain ⟨hu1, hu2⟩ := hu
  have hRelTendstoZero : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hu0 := lt_of_le_of_lt (by positivity) hu1
  rw [div_lt_iff₀ hm] at hu1
  rw [lt_div_iff₀ hm] at hu2
  set S := 4 * B * μ / m with hS
  have hSB : 4 * μ / m = S / B := by
    rw [hS]; field_simp
  have h1 : 2 * u ≤ S + S / B := by
    rw [← hSB, hS, ← add_div, le_div_iff₀ hm]; linarith
  have h2 : 4 * ((j : ℝ) * μ) / (m * u) ≤ 2 * j / B := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hu1.le hj0]
  have he : boxStep B * (2 * B + 2) = 1 := by
    unfold boxStep; field_simp
  have he0 : 0 < boxStep B := by unfold boxStep; positivity
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have key : S / B + 2 * j / B ≤ 4 * boxStep B * j + 12 * boxStep B := by
    rw [← add_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hRelTendstoZero he0.le, mul_nonneg hj0 he0.le]
  linarith

theorem box_step_pos B : 0 < boxStep B := by
  unfold boxStep; positivity

theorem box_intercept_eq_one_add_eight_step B : boxIntercept B = 1 + 8 * boxStep B := by
  unfold boxIntercept boxStep
  field_simp
  ring

theorem box_scale_cast B₁ : (boxScale B₁ : ℝ) = 4 * ((B₁ : ℝ) + 1) := by
  unfold boxScale; push_cast; ring

private theorem box_scale_pos B₁ : (0 : ℝ) < boxScale B₁ := by
  rw [box_scale_cast]; positivity

/-- An upper bound on the entropy argument gives a squared positive part times the logarithmic measure as a box integral bound. -/
theorem box_lintegral_le_log_mul_sq {m μ c : ℝ} (hm : 0 < m) (hμ : 0 < μ) {B : ℕ} (hB : 1 ≤ B) (j : ℕ)
    (hc : ∀ u ∈ Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m),
      1 - 2 * u - 4 * ((j : ℝ) * μ) / (m * u) ≤ c) :
    ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), digitKernelEnergy m (j * μ) u ≤
      ENNReal.ofReal (Real.log (1 + 1 / B) * (max c 0) ^ 2) := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hpos : 0 < 2 * B * μ / m := by positivity
  have hint : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m)) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
    exact continuousOn_inv₀.mono fun x hx ↦ (lt_of_lt_of_le hpos hx.1).ne'
  calc ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), digitKernelEnergy m (j * μ) u
      ≤ ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), ENNReal.ofReal ((max c 0) ^ 2 * u⁻¹) := by
        refine setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ?_
        have hu0 := lt_trans hpos hu.1
        unfold digitKernelEnergy
        rw [← div_eq_mul_inv]
        gcongr
        exact hc u hu
    _ = ENNReal.ofReal (∫ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), (max c 0) ^ 2 * u⁻¹) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have := lt_trans hpos hu.1
        positivity
    _ = ENNReal.ofReal (Real.log (1 + 1 / B) * (max c 0) ^ 2) := by
        rw [integral_const_mul, integral_inv_box_interval_eq_log hm hμ hB, mul_comm]

/-- A nonnegative lower bound on the clipped entropy argument gives a squared logarithmic lower bound on its box integral. -/
theorem log_mul_sq_le_box_lintegral {m μ a : ℝ} (hm : 0 < m) (hμ : 0 < μ) {B : ℕ} (hB : 1 ≤ B) (j : ℕ)
    (ha0 : 0 ≤ a) (ha : ∀ u ∈ Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m),
      a ≤ max (1 - 2 * u - 4 * ((j : ℝ) * μ) / (m * u)) 0) :
    ENNReal.ofReal (Real.log (1 + 1 / B) * a ^ 2) ≤
      ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), digitKernelEnergy m (j * μ) u := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hpos : 0 < 2 * B * μ / m := by positivity
  have hint : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m)) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
    exact continuousOn_inv₀.mono fun x hx ↦ (lt_of_lt_of_le hpos hx.1).ne'
  calc ENNReal.ofReal (Real.log (1 + 1 / B) * a ^ 2)
      = ENNReal.ofReal (∫ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), a ^ 2 * u⁻¹) := by
        rw [integral_const_mul, integral_inv_box_interval_eq_log hm hμ hB, mul_comm]
    _ = ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), ENNReal.ofReal (a ^ 2 * u⁻¹) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have := lt_trans hpos hu.1
        positivity
    _ ≤ ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), digitKernelEnergy m (j * μ) u := by
        refine setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ?_
        have hu0 := lt_trans hpos hu.1
        unfold digitKernelEnergy
        rw [← div_eq_mul_inv]
        gcongr
        exact ha u hu

/-- The scaled theta iterate at each box parameter lies between the prescribed shifted and unshifted truncated quadratic expressions. -/
theorem box_iterate_quadratic_bounds B₁ {B} (hB : 2 ≤ B) {μ} (hμ : 0 < μ) (i : ℕ) :
    (max (boxGamma B₁ B μ - 4 * boxStep B * (i + 1 / 2) - boxStep B) 0) ^ 2 ≤
        8 * boxStep B * geometricIteration (boxGamma B₁ B μ) (boxStep B) (core_existence_of_weak_reduction B) i ∧
      8 * boxStep B * geometricIteration (boxGamma B₁ B μ) (boxStep B) (core_existence_of_weak_reduction B) i ≤
        (max (boxGamma B₁ B μ - 4 * boxStep B * i) 0) ^ 2 := by
  have hRelTendstoZero : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hS : 0 ≤ 4 * B * μ / boxScale B₁ := by
    have := box_scale_pos B₁
    positivity
  have hle : boxGamma B₁ B μ ≤ boxIntercept B := by
    unfold boxGamma
    exact max_le (by linarith) (by unfold boxIntercept; positivity)
  have hτ : boxIntercept B ≤ 7 / 3 := by
    unfold boxIntercept
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine theta_iterate_quadratic_bounds hB rfl (le_max_right _ _) (hle.trans hτ) ?_ le_rfl i
  rw [div_le_iff₀ (by have := box_step_pos B; positivity)]
  calc boxGamma B₁ B μ ≤ boxIntercept B := hle
    _ = ((B : ℝ) + 5) / 2 * (4 * boxStep B) := by
      unfold boxIntercept boxStep
      field_simp
      ring

theorem log_one_add_inv_nat_nonneg (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) := by
  have h1 : 0 ≤ 1 / (B : ℝ) := by positivity
  exact Real.log_nonneg (by linarith)

theorem box_summand_nonneg (B₁ B : ℕ) μ i :
    0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * boxStep B) *
      geometricIteration (boxGamma B₁ B μ) (boxStep B) (core_existence_of_weak_reduction B) i := by
  have := box_step_pos B
  exact mul_nonneg (mul_nonneg (log_one_add_inv_nat_nonneg B) (by positivity))
    (geometric_iteration_nonneg _ _ _ i)

/-- The supported entropy at a positive integer multiple is bounded by the box profile at any index through its successor. -/
theorem entropy_le_box_profile_of_le_succ {B₁ : ℕ} {μ : ℝ} (hμ : 0 < μ) {i j : ℕ} (hj : 1 ≤ j)
    (hij : i ≤ j + 1) :
    supportedEntropyProfile (boxScale B₁) (j * μ) μ ≤ ENNReal.ofReal (weightedBoxProfile B₁ μ i) := by
  have hm := box_scale_pos B₁
  rw [supported_entropy_eq_sum_intervals (box_scale_cast B₁) hμ hj, weightedBoxProfile,
    ENNReal.ofReal_sum_of_nonneg fun B _ ↦ box_summand_nonneg B₁ B μ i]
  refine Finset.sum_le_sum fun B hB ↦ ?_
  have hRelTendstoZero := (Finset.mem_Icc.1 hB).1
  refine (box_lintegral_le_log_mul_sq hm hμ (by omega) j
    fun u hu ↦ entropy_argument_le_box_upper hm hμ B j hu).trans ?_
  have he := box_step_pos B
  have hij' : (i : ℝ) ≤ j + 1 := by exact_mod_cast hij
  have hc : 1 - 4 * B * μ / boxScale B₁ - 4 * j * boxStep B ≤
      boxGamma B₁ B μ - 4 * boxStep B * (i + 1 / 2) - boxStep B := by
    have h1 : boxIntercept B - 4 * B * μ / boxScale B₁ ≤ boxGamma B₁ B μ := le_max_left _ _
    rw [box_intercept_eq_one_add_eight_step] at h1
    nlinarith [mul_le_mul_of_nonneg_left hij' he.le]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc (Real.log (1 + 1 / (B : ℝ))) (8 * boxStep B)]
  refine mul_le_mul_of_nonneg_left ?_ (log_one_add_inv_nat_nonneg B)
  exact (pow_le_pow_left₀ (le_max_right _ _) (max_le_max hc le_rfl) 2).trans
    (box_iterate_quadratic_bounds B₁ hRelTendstoZero hμ i).1

/-- The box profile five indices later is bounded by the supported entropy at the original positive integer multiple. -/
theorem box_profile_at_add_five_le_entropy {B₁ : ℕ} {μ : ℝ} (hμ : 0 < μ) {i j : ℕ} (hj : 1 ≤ j)
    (hij : i = j + 5) :
    ENNReal.ofReal (weightedBoxProfile B₁ μ i) ≤ supportedEntropyProfile (boxScale B₁) (j * μ) μ := by
  have hm := box_scale_pos B₁
  rw [supported_entropy_eq_sum_intervals (box_scale_cast B₁) hμ hj, weightedBoxProfile,
    ENNReal.ofReal_sum_of_nonneg fun B _ ↦ box_summand_nonneg B₁ B μ i]
  refine Finset.sum_le_sum fun B hB ↦ ?_
  have hRelTendstoZero := (Finset.mem_Icc.1 hB).1
  have he := box_step_pos B
  refine le_trans ?_ (log_mul_sq_le_box_lintegral hm hμ (by omega) j
    (a := max (boxGamma B₁ B μ - 4 * boxStep B * i) 0) (le_max_right _ _) ?_)
  · apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc (Real.log (1 + 1 / (B : ℝ))) (8 * boxStep B)]
    exact mul_le_mul_of_nonneg_left (box_iterate_quadratic_bounds B₁ hRelTendstoZero hμ i).2 (log_one_add_inv_nat_nonneg B)
  · intro u hu
    rcases le_or_gt (boxGamma B₁ B μ - 4 * boxStep B * i) 0 with h | h
    · rw [max_eq_right h]; exact le_max_right _ _
    · rw [max_eq_left h.le]
      refine le_max_of_le_left ?_
      have hGradedIndep : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hBoxGammaPos : 0 < boxGamma B₁ B μ := by nlinarith
      have hx : 0 < boxIntercept B - 4 * B * μ / boxScale B₁ := by
        by_contra hc
        push_neg at hc
        have : boxGamma B₁ B μ = 0 := max_eq_right hc
        linarith
      have hγ : boxGamma B₁ B μ = 1 + 8 * boxStep B - 4 * B * μ / boxScale B₁ := by
        rw [← box_intercept_eq_one_add_eight_step]; exact max_eq_left hx.le
      subst hij
      push_cast at h ⊢
      rw [hγ] at h ⊢
      have key := shifted_lower_le_entropy_argument hm hμ hRelTendstoZero j hu (by linarith)
      linarith

/-- The supported entropy at a positive integer multiple of the input is bounded by the corresponding weighted box profile value. -/
theorem entropy_le_box_profile_same_index {B₁} (hB₁ : 2 ≤ B₁) {μ} (hμ : 0 < μ) {i : ℕ} (hi : 1 ≤ i) :
    supportedEntropyProfile (boxScale B₁) (i * μ) μ ≤ ENNReal.ofReal (weightedBoxProfile B₁ μ i) :=
  entropy_le_box_profile_of_le_succ hμ hi (by omega)

/-- The weighted box profile at an index of at least six is bounded by supported entropy evaluated five indices earlier. -/
theorem box_profile_le_entropy_sub_five {B₁} (hB₁ : 2 ≤ B₁) {μ} (hμ : 0 < μ) {i : ℕ} (hi : 6 ≤ i) :
    ENNReal.ofReal (weightedBoxProfile B₁ μ i) ≤ supportedEntropyProfile (boxScale B₁) (((i : ℝ) - 5) * μ) μ := by
  have := box_profile_at_add_five_le_entropy (B₁ := B₁) hμ (i := i) (j := i - 5) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : 5 ≤ i)] at this
  push_cast at this
  exact this

end ShuktaAnalysis.StepBoxUnion
