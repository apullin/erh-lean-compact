module

public import PrimeEstimate.QuarticSmoothing
public import Mathlib

/-! Bounds quartic kernel increments by truncated depth integrals and controls the small-prime and logarithmic cutoff errors. -/

@[expose] public section

namespace ShuktaAnalysis

open Real MeasureTheory Set

private theorem quartic_kernel_eq_cubic {y} (hy : 0 < y) (hy1 : y ≤ 1) :
    quarticSmoothingKernel y = 4 - 6 * y + 4 * y ^ 2 - y ^ 3 := by
  have h : max (1 - y) 0 = 1 - y := max_eq_left (by linarith)
  rw [quarticSmoothingKernel, h, div_eq_iff hy.ne']
  ring

private theorem quartic_kernel_eq_inv {y} (hy : 1 ≤ y) : quarticSmoothingKernel y = 1 / y := by
  have h : max (1 - y) 0 = 0 := max_eq_right (by linarith)
  rw [quarticSmoothingKernel, h]
  norm_num

theorem one_le_quartic_cubic {y : ℝ} (hy1 : y ≤ 1) : 1 ≤ 4 - 6 * y + 4 * y ^ 2 - y ^ 3 := by
  have h : 0 ≤ (1 - y) * (3 - 3 * y + y ^ 2) :=
    mul_nonneg (by linarith) (by nlinarith [sq_nonneg (y - 3 / 2)])
  nlinarith [h]

theorem quartic_smoothing_kernel_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ quarticSmoothingKernel y := by
  rcases le_total y 1 with h | h
  · rw [quartic_kernel_eq_cubic hy h]
    linarith [one_le_quartic_cubic h]
  · rw [quartic_kernel_eq_inv h]
    positivity

theorem quartic_smoothing_kernel_le_four {y} (hy : 0 < y) : quarticSmoothingKernel y ≤ 4 := by
  rcases le_total y 1 with h | h
  · rw [quartic_kernel_eq_cubic hy h]
    have := mul_nonneg hy.le (by nlinarith [sq_nonneg (y - 2)])
    nlinarith [this]
  · rw [quartic_kernel_eq_inv h, div_le_iff₀ (by linarith)]
    linarith

theorem linear_lower_le_quartic_kernel {y} (hy : 0 < y) : 4 - 6 * y ≤ quarticSmoothingKernel y := by
  rcases le_total y 1 with h | h
  · rw [quartic_kernel_eq_cubic hy h]
    nlinarith [mul_nonneg (sq_nonneg y) (by linarith : (0 : ℝ) ≤ 4 - y)]
  · rw [quartic_kernel_eq_inv h]
    have : (0 : ℝ) ≤ 1 / y := by positivity
    linarith

theorem quartic_kernel_nonneg {y} (hy : 0 ≤ y) : 0 ≤ quarticSmoothingKernel y := by
  rcases hy.lt_or_eq with h | h
  · exact quartic_smoothing_kernel_nonneg h
  · subst h
    simp [quarticSmoothingKernel]

theorem quartic_kernel_le_four {y} (hy : 0 ≤ y) : quarticSmoothingKernel y ≤ 4 := by
  rcases hy.lt_or_eq with h | h
  · exact quartic_smoothing_kernel_le_four h
  · subst h
    simp [quarticSmoothingKernel]

theorem measurable_quartic_kernel : Measurable quarticSmoothingKernel := by
  show Measurable fun y : ℝ ↦ (1 - (max (1 - y) 0) ^ 4) / y
  exact (measurable_const.sub (((measurable_const.sub measurable_id).max measurable_const).pow_const 4)).div
    measurable_id

theorem intervalIntegrable_quartic_kernel {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable quarticSmoothingKernel volume a b := by
  refine (intervalIntegrable_const (c := (4 : ℝ))).mono_fun' measurable_quartic_kernel.aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_uIoc).mono fun x hx ↦ ?_
  have hx0 := le_trans (le_min ha hb) hx.1.le
  show ‖quarticSmoothingKernel x‖ ≤ 4
  rw [norm_eq_abs, abs_of_nonneg (quartic_kernel_nonneg hx0)]
  exact quartic_kernel_le_four hx0

private theorem integrated_quartic_eq_polynomial {y} (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    integratedQuarticKernel y = 4 * y - 3 * y ^ 2 + 4 / 3 * y ^ 3 - y ^ 4 / 4 := by
  have hc : ∫ u in (0 : ℝ)..y, quarticSmoothingKernel u = ∫ u in (0 : ℝ)..y, (4 - 6 * u + 4 * u ^ 2 - u ^ 3) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu ↦ ?_)
    rw [uIoc_of_le hy] at hu
    exact quartic_kernel_eq_cubic hu.1 (hu.2.trans hy1)
  rw [integratedQuarticKernel, hc]
  have hd : ∀ u ∈ uIcc (0 : ℝ) y, HasDerivAt (fun v : ℝ ↦ 4 * v - 3 * v ^ 2 + 4 / 3 * v ^ 3 - v ^ 4 / 4)
      (4 - 6 * u + 4 * u ^ 2 - u ^ 3) u := by
    intro u _
    have h := ((((hasDerivAt_id u).const_mul 4).sub ((hasDerivAt_pow 2 u).const_mul 3)).add
      ((hasDerivAt_pow 3 u).const_mul (4 / 3))).sub ((hasDerivAt_pow 4 u).div_const 4)
    exact h.congr_deriv (by norm_num <;> ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

private theorem integrated_quartic_eq_log_add {y} (hy : 1 ≤ y) :
    integratedQuarticKernel y = 25 / 12 + log y := by
  have hWitnessSideConditions := intervalIntegrable_quartic_kernel (le_refl (0 : ℝ)) zero_le_one
  have hOneSubFractionNonneg := intervalIntegrable_quartic_kernel zero_le_one (by linarith : (0 : ℝ) ≤ y)
  rw [integratedQuarticKernel, ← intervalIntegral.integral_add_adjacent_intervals hWitnessSideConditions hOneSubFractionNonneg]
  have e1 : ∫ u in (0 : ℝ)..1, quarticSmoothingKernel u = 25 / 12 := by
    have h := integrated_quartic_eq_polynomial (y := 1) zero_le_one le_rfl
    rw [integratedQuarticKernel] at h
    rw [h]
    norm_num
  have hCoordinateRepresentation : EqOn quarticSmoothingKernel (fun u ↦ 1 / u) (uIcc 1 y) := fun u hu ↦ by
    rw [uIcc_of_le hy] at hu
    exact quartic_kernel_eq_inv hu.1
  rw [e1, intervalIntegral.integral_congr hCoordinateRepresentation, integral_one_div_of_pos zero_lt_one (by linarith), div_one]

theorem integrated_quartic_nonneg {y} (hy : 0 ≤ y) : 0 ≤ integratedQuarticKernel y :=
  intervalIntegral.integral_nonneg hy fun u hu ↦ quartic_kernel_nonneg hu.1

theorem integrated_quartic_le_four_mul {y} (hy : 0 ≤ y) : integratedQuarticKernel y ≤ 4 * y := by
  have h := intervalIntegral.integral_mono_on hy (intervalIntegrable_quartic_kernel le_rfl hy)
    (intervalIntegrable_const (c := (4 : ℝ))) fun u hu ↦ quartic_kernel_le_four hu.1
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  rw [integratedQuarticKernel]
  linarith

theorem integrated_quartic_le_four_add_log {y} (hy : 0 < y) : integratedQuarticKernel y ≤ 4 + max (log y) 0 := by
  rcases le_total y 1 with h | h
  · rw [integrated_quartic_eq_polynomial hy.le h]
    have := mul_nonneg (sq_nonneg y) (by nlinarith)
    nlinarith [le_max_right (log y) 0, this]
  · rw [integrated_quartic_eq_log_add h]
    linarith [le_max_left (log y) 0]

theorem hasDerivAt_integrated_quartic {y} (hy : 0 < y) :
    HasDerivAt integratedQuarticKernel (quarticSmoothingKernel y) y := by
  have hc : ContinuousAt quarticSmoothingKernel y := by
    show ContinuousAt (fun y : ℝ ↦ (1 - (max (1 - y) 0) ^ 4) / y) y
    exact ((continuous_const.sub (((continuous_const.sub continuous_id).max continuous_const).pow 4))).continuousAt.div
      continuousAt_id hy.ne'
  exact intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_quartic_kernel le_rfl hy.le)
    measurable_quartic_kernel.aestronglyMeasurable.stronglyMeasurableAtFilter hc

/-- The integrated quartic kernel divided by its argument is Lipschitz in the logarithm of the argument, with constant eight. -/
theorem normalized_quartic_log_lipschitz {y₀ y₁} (hy₀ : 0 < y₀) (hy₁ : 0 < y₁) :
    |integratedQuarticKernel y₁ / y₁ - integratedQuarticKernel y₀ / y₀| ≤ 8 * |log (y₁ / y₀)| := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ integratedQuarticKernel (exp s) * exp (-s))
      (quarticSmoothingKernel (exp t) - integratedQuarticKernel (exp t) * exp (-t)) t := by
    intro t
    have h1 := (hasDerivAt_integrated_quartic (exp_pos t)).comp t (hasDerivAt_exp t)
    have h2 := (hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have e : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
    have d : quarticSmoothingKernel (exp t) * exp t * exp (-t) + integratedQuarticKernel (exp t) * (exp (-t) * -1) =
        quarticSmoothingKernel (exp t) - integratedQuarticKernel (exp t) * exp (-t) := by
      linear_combination quarticSmoothingKernel (exp t) * e
    exact (h1.mul h2).congr_deriv d
  have hb : ∀ t : ℝ, ‖quarticSmoothingKernel (exp t) - integratedQuarticKernel (exp t) * exp (-t)‖ ≤ 4 := by
    intro t
    have hNonnegativeOrCompatible := quartic_smoothing_kernel_nonneg (exp_pos t)
    have hSpecializedComparison := quartic_smoothing_kernel_le_four (exp_pos t)
    have hZeroIndexInstance : 0 ≤ integratedQuarticKernel (exp t) * exp (-t) :=
      mul_nonneg (integrated_quartic_nonneg (exp_pos t).le) (exp_pos _).le
    have hFourthComparison : integratedQuarticKernel (exp t) * exp (-t) ≤ 4 := by
      have e : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
      calc integratedQuarticKernel (exp t) * exp (-t) ≤ 4 * exp t * exp (-t) :=
            mul_le_mul_of_nonneg_right (integrated_quartic_le_four_mul (exp_pos t).le) (exp_pos _).le
        _ = 4 := by rw [mul_assoc, e, mul_one]
    rw [norm_eq_abs, abs_le]
    constructor <;> linarith
  have key := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hd t).hasDerivWithinAt) (fun t _ ↦ hb t) (mem_univ (log y₀)) (mem_univ (log y₁))
  simp only [exp_neg, exp_log hy₀, exp_log hy₁, norm_eq_abs] at key
  rw [log_div hy₁.ne' hy₀.ne', div_eq_mul_inv, div_eq_mul_inv]
  linarith [abs_nonneg (log y₁ - log y₀)]

open Real MeasureTheory

noncomputable def depth (F t : ℝ → ℝ) j₀ vr μ := μ * max (F (max μ j₀) - t (vr * μ)) 0

variable {σ : Type} [Fintype σ] {r n : σ → ℝ} {F t : σ → ℝ → ℝ} {m c M j₀ vr w a idxType B top : ℝ}

private theorem integrableOn_Ioc_of_abs_bound {f : ℝ → ℝ} {b C : ℝ} (hf : Measurable f)
    (hC : ∀ x ∈ Ioc 0 b, |f x| ≤ C) : IntegrableOn f (Ioc 0 b) := by
  refine Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simpa [norm_eq_abs] using hC x hx

private theorem measurable_quartic_kernel_for_depth : Measurable quarticSmoothingKernel := by
  unfold quarticSmoothingKernel
  exact (measurable_const.sub (((measurable_const.sub measurable_id).max measurable_const).pow_const 4)).div
    measurable_id

private theorem measurable_depth_profile {F t} (hF : Measurable F) (ht : Antitone t) j₀ vr :
    Measurable (depth F t j₀ vr) := by
  unfold depth
  exact measurable_id.mul (((hF.comp (measurable_id.max measurable_const)).sub
    (ht.measurable.comp (measurable_const.mul measurable_id))).max measurable_const)

private theorem integral_rescaled_quartic_kernel {b c} (hc : 0 < c) :
    ∫ ν in (0 : ℝ)..b, quarticSmoothingKernel (ν / c) = c * integratedQuarticKernel (b / c) := by
  rw [intervalIntegral.integral_comp_div (f := quarticSmoothingKernel) hc.ne', zero_div, smul_eq_mul]
  rfl

/-- Collects the rank profile, threshold, and scale conditions needed to control depth. -/
structure DepthProfileBounds (r n : ℝ) (F t : ℝ → ℝ) (m c M j₀ vr a top : ℝ) : Prop where
  half_le_component_weight : 1 / 2 ≤ r
  r_le : r ≤ 2
  profile_nonneg_above_start : ∀ μ, j₀ ≤ μ → 0 ≤ F μ
  profile_le_rank_bound : ∀ μ, j₀ ≤ μ → F μ ≤ m
  mul_profile_le_depth_budget : ∀ μ, j₀ ≤ μ → μ * F μ ≤ c * M
  profile_later_le_add_ten : ∀ μ μ', j₀ ≤ μ → μ ≤ μ' → F μ' ≤ F μ + 10
  mul_profile_monotoneOn : MonotoneOn (fun μ ↦ μ * F μ) (Ici j₀)
  depth_profile_measurable : Measurable F
  threshold_antitone : Antitone t
  threshold_nonneg : ∀ μ, 0 ≤ t μ
  threshold_le_rank : ∀ μ, t μ ≤ n
  threshold_eq_zero_above_top : ∀ μ, top ≤ μ → t μ = 0
  profile_le_threshold_on_core : ∀ μ ∈ Icc j₀ (r * a), F μ ≤ t μ
  start_scale_pos : 0 < j₀
  start_le_weighted_height : j₀ ≤ r * a
  arity_mul_mesh_sq_le_grid_span : 1 ≤ vr
  top_le : top ≤ vr * j₀

theorem depth_monotoneOn_pos {r n m c M j₀ vr a top : ℝ} {F t : ℝ → ℝ} (h : DepthProfileBounds r n F t m c M j₀ vr a top) :
    MonotoneOn (depth F t j₀ vr) (Ioi 0) := by
  intro μ hμ μ' hμ' hle
  simp only [mem_Ioi] at hμ hμ'
  have hThresholdDilationPos := lt_of_lt_of_le one_pos h.arity_mul_mesh_sq_le_grid_span
  unfold depth
  by_cases h' : j₀ ≤ μ'
  · have ht' := h.threshold_eq_zero_above_top _ (le_trans h.top_le (mul_le_mul_of_nonneg_left h' hThresholdDilationPos.le))
    rw [ht', max_eq_left h', sub_zero, max_eq_left (h.profile_nonneg_above_start _ h')]
    by_cases h'' : j₀ ≤ μ
    · have ht'' :=
        h.threshold_eq_zero_above_top _ (le_trans h.top_le (mul_le_mul_of_nonneg_left h'' hThresholdDilationPos.le))
      rw [ht'', max_eq_left h'', sub_zero, max_eq_left (h.profile_nonneg_above_start _ h'')]
      exact h.mul_profile_monotoneOn (mem_Ici.2 h'') (mem_Ici.2 h') hle
    · push_neg at h''
      rw [max_eq_right h''.le]
      calc μ * max (F j₀ - t (vr * μ)) 0 ≤ μ * F j₀ := by
            apply mul_le_mul_of_nonneg_left _ hμ.le
            exact max_le (by linarith [h.threshold_nonneg (vr * μ)]) (h.profile_nonneg_above_start _ le_rfl)
        _ ≤ j₀ * F j₀ := mul_le_mul_of_nonneg_right h''.le (h.profile_nonneg_above_start _ le_rfl)
        _ ≤ μ' * F μ' := h.mul_profile_monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 h') h'
  · push_neg at h'
    have h'' := lt_of_le_of_lt hle h'
    rw [max_eq_right h'.le, max_eq_right h''.le]
    apply mul_le_mul hle _ (le_max_right _ _) hμ'.le
    apply max_le_max _ le_rfl
    have := h.threshold_antitone (mul_le_mul_of_nonneg_left hle hThresholdDilationPos.le)
    linarith

/-- On the core interval, depth is bounded by the argument times the threshold drop under dilation. -/
theorem depth_le_mul_threshold_sub {r n m c M j₀ vr a top : ℝ} {F t : ℝ → ℝ} (h : DepthProfileBounds r n F t m c M j₀ vr a top)
    {μ} (hμ : μ ∈ Ioc 0 (r * a)) : depth F t j₀ vr μ ≤ μ * (t μ - t (vr * μ)) := by
  obtain ⟨hμ0, hMainCoeffLe⟩ := hμ
  have hProfileBelowThreshold : F (max μ j₀) ≤ t μ := by
    rcases le_total j₀ μ with hj | hj
    · rw [max_eq_left hj]
      exact h.profile_le_threshold_on_core _ ⟨hj, hMainCoeffLe⟩
    · rw [max_eq_right hj]
      exact le_trans (h.profile_le_threshold_on_core _ ⟨le_rfl, h.start_le_weighted_height⟩) (h.threshold_antitone hj)
  have htv := h.threshold_antitone (le_mul_of_one_le_left hμ0.le h.arity_mul_mesh_sq_le_grid_span)
  unfold depth
  apply mul_le_mul_of_nonneg_left _ hμ0.le
  exact max_le (by linarith) (by linarith)

/-- At positive arguments, depth is nonnegative and bounded by the minimum of the linear rank bound and the depth budget. -/
theorem depth_nonneg_and_le_min {r n m c M j₀ vr a top : ℝ} {F t : ℝ → ℝ} (h : DepthProfileBounds r n F t m c M j₀ vr a top)
    {μ} (hμ : 0 < μ) : 0 ≤ depth F t j₀ vr μ ∧ depth F t j₀ vr μ ≤ min (m * μ) (c * M) := by
  have hmax : j₀ ≤ max μ j₀ := le_max_right _ _
  have hF0 := h.profile_nonneg_above_start _ hmax
  have hPositiveProfileGapLe : max (F (max μ j₀) - t (vr * μ)) 0 ≤ F (max μ j₀) :=
    max_le (by linarith [h.threshold_nonneg (vr * μ)]) hF0
  unfold depth
  refine ⟨mul_nonneg hμ.le (le_max_right _ _), le_min ?_ ?_⟩
  · calc μ * max (F (max μ j₀) - t (vr * μ)) 0 ≤ μ * F (max μ j₀) :=
          mul_le_mul_of_nonneg_left hPositiveProfileGapLe hμ.le
      _ ≤ μ * m := mul_le_mul_of_nonneg_left (h.profile_le_rank_bound _ hmax) hμ.le
      _ = m * μ := mul_comm _ _
  · calc μ * max (F (max μ j₀) - t (vr * μ)) 0 ≤ μ * F (max μ j₀) :=
          mul_le_mul_of_nonneg_left hPositiveProfileGapLe hμ.le
      _ ≤ max μ j₀ * F (max μ j₀) := mul_le_mul_of_nonneg_right (le_max_left _ _) hF0
      _ ≤ c * M := h.mul_profile_le_depth_budget _ hmax

open Fintype in
/-- Weighted quartic kernel differences are bounded by a sum of normalized depths plus the rank approximation error. -/
theorem kernel_diff_le_sum_normalized_depth (h : ∀ α, DepthProfileBounds (r α) (n α) (F α) (t α) m c M j₀ vr a top) (hw : 0 < w)
    (hKappaSubLe : 0 ≤ idxType) (hIndexTimesStartDivWidthLe : idxType * j₀ / w ≤ 1) (hB : 0 ≤ B)
    (hF : ∀ μ, 2 * j₀ ≤ μ → (∑ α, r α) * idxType * quarticSmoothingKernel (μ / w) - card σ * B ≤
      ∑ α, r α * F α (r α * μ))
    (ht : ∀ μ, 2 * j₀ ≤ μ → ∑ α, r α * t α (r α * μ) ≤
      (∑ α, r α) * idxType * quarticSmoothingKernel (μ / w) + card σ * B)
    (hn : ∑ α, r α * n α ≤ 4 * (∑ α, r α) * idxType + card σ * B) {μ} (hμ : 0 < μ) :
    (∑ α, r α) * idxType * (quarticSmoothingKernel (μ / w) - quarticSmoothingKernel (vr * μ / w)) - card σ * (2 * B + 100) ≤
      ∑ α, r α * (depth (F α) (t α) j₀ vr (r α * μ) / (r α * μ)) := by
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · simp
  have hBeyondThreshold := (h α₀).start_scale_pos
  have hThresholdDilationPos := lt_of_lt_of_le one_pos (h α₀).arity_mul_mesh_sq_le_grid_span
  have hr0 : ∀ α, 0 < r α := fun α ↦ lt_of_lt_of_le (by norm_num) (h α).half_le_component_weight
  set S := ∑ α, r α with hS
  set N : ℝ := (card σ : ℝ) with hN
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ ↦ (hr0 α).le
  have hScalarNeZero : 0 ≤ N := Nat.cast_nonneg _
  have hS2 : S ≤ 2 * N := by
    calc S = ∑ α, r α := rfl
      _ ≤ ∑ _α : σ, (2 : ℝ) := Finset.sum_le_sum fun α _ ↦ (h α).r_le
      _ = 2 * N := by simp [hN, mul_comm]
  have hScalePowerLeK := mul_nonneg hS0 hKappaSubLe
  have hKernelStartErrorBound : S * idxType * (12 * (j₀ / w)) ≤ 12 * S := by
    have : idxType * (j₀ / w) ≤ 1 := by rw [← mul_div_assoc]; exact hIndexTimesStartDivWidthLe
    nlinarith
  set μ' := max μ (2 * j₀) with hμ'
  have hper : ∀ α, r α * F α (r α * μ') - 10 * r α - r α * t α (r α * (vr * μ)) ≤
      r α * (depth (F α) (t α) j₀ vr (r α * μ) / (r α * μ)) := by
    intro α
    have hCellWeightProductBound := mul_pos (hr0 α) hμ
    have hd : depth (F α) (t α) j₀ vr (r α * μ) / (r α * μ) =
        max (F α (max (r α * μ) j₀) - t α (vr * (r α * μ))) 0 := by
      unfold depth
      exact mul_div_cancel_left₀ _ hCellWeightProductBound.ne'
    rw [hd, show vr * (r α * μ) = r α * (vr * μ) by ring]
    have h1 : F α (r α * μ') ≤ F α (max (r α * μ) j₀) + 10 := by
      apply (h α).profile_later_le_add_ten _ _ (le_max_right _ _)
      apply max_le
      · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hr0 α).le
      · calc j₀ ≤ r α * (2 * j₀) := by nlinarith [(h α).half_le_component_weight]
          _ ≤ r α * μ' := mul_le_mul_of_nonneg_left (le_max_right _ _) (hr0 α).le
    have h2 := mul_le_mul_of_nonneg_left h1 (hr0 α).le
    calc r α * F α (r α * μ') - 10 * r α - r α * t α (r α * (vr * μ)) ≤
          r α * (F α (max (r α * μ) j₀) - t α (r α * (vr * μ))) := by linarith
      _ ≤ r α * max (F α (max (r α * μ) j₀) - t α (r α * (vr * μ))) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (hr0 α).le
  have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) ↦ hper α
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hProfileLowerAtRaisedArgument := hF μ' (le_max_right _ _)
  have hT : ∑ α, r α * t α (r α * (vr * μ)) ≤ S * idxType * quarticSmoothingKernel (vr * μ / w) + N * B + 12 * S := by
    by_cases hc : 2 * j₀ ≤ vr * μ
    · have := ht (vr * μ) hc
      linarith
    · push_neg at hc
      have hsn : ∑ α, r α * t α (r α * (vr * μ)) ≤ ∑ α, r α * n α :=
        Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left ((h α).threshold_le_rank _) (hr0 α).le
      have hG := linear_lower_le_quartic_kernel (div_pos (mul_pos hThresholdDilationPos hμ) hw)
      have hTerminalRelation : vr * μ / w ≤ 2 * j₀ / w := by gcongr
      have h7 : S * idxType * (6 * (vr * μ / w)) ≤ 12 * S := by
        calc S * idxType * (6 * (vr * μ / w)) ≤ S * idxType * (6 * (2 * j₀ / w)) := by gcongr
          _ = S * idxType * (12 * (j₀ / w)) := by ring
          _ ≤ 12 * S := hKernelStartErrorBound
      have hPositiveMargin := mul_le_mul_of_nonneg_left hG hScalePowerLeK
      linarith
  have hG' : S * idxType * quarticSmoothingKernel (μ / w) - 12 * S ≤ S * idxType * quarticSmoothingKernel (μ' / w) := by
    by_cases hSecondaryRatePos : 2 * j₀ ≤ μ
    · rw [hμ', max_eq_left hSecondaryRatePos]
      linarith
    · push_neg at hSecondaryRatePos
      rw [hμ', max_eq_right hSecondaryRatePos.le]
      have hIntegrandFormula := linear_lower_le_quartic_kernel (div_pos (mul_pos two_pos hBeyondThreshold) hw)
      have hGroupVolumeUpper := quartic_smoothing_kernel_le_four (div_pos hμ hw)
      have hPositiveMargin := mul_le_mul_of_nonneg_left hIntegrandFormula hScalePowerLeK
      have hArithmeticRewrite := mul_le_mul_of_nonneg_left hGroupVolumeUpper hScalePowerLeK
      have hAuxiliaryNumericBound : S * idxType * (6 * (2 * j₀ / w)) ≤ 12 * S := by
        calc S * idxType * (6 * (2 * j₀ / w)) = S * idxType * (12 * (j₀ / w)) := by ring
          _ ≤ 12 * S := hKernelStartErrorBound
      linarith
  nlinarith

open Fintype in
/-- A weighted difference of integrated quartic kernels is bounded by the sum of normalized depth integrals with an explicit error. -/
theorem kernel_integral_le_sum_depth (h : ∀ α, DepthProfileBounds (r α) (n α) (F α) (t α) m c M j₀ vr a top) (hw : 0 < w)
    (hm : 0 < m) (ha : a = m ^ 2 * w) (hKappaSubLe : 0 ≤ idxType) (hIndexTimesStartDivWidthLe : idxType * j₀ / w ≤ 1) (hB : 0 ≤ B)
    (hF : ∀ μ, 2 * j₀ ≤ μ → (∑ α, r α) * idxType * quarticSmoothingKernel (μ / w) - card σ * B ≤
      ∑ α, r α * F α (r α * μ))
    (ht : ∀ μ, 2 * j₀ ≤ μ → ∑ α, r α * t α (r α * μ) ≤
      (∑ α, r α) * idxType * quarticSmoothingKernel (μ / w) + card σ * B)
    (hn : ∑ α, r α * n α ≤ 4 * (∑ α, r α) * idxType + card σ * B) {P} (hP : 0 < P) :
    (∑ α, r α) * idxType * a * (integratedQuarticKernel (m ^ 2 / P) / m ^ 2 -
        integratedQuarticKernel (vr * m ^ 2 / P) / (vr * m ^ 2)) - card σ * (2 * B + 100) * a / P ≤
      ∑ α, ∫ μ in Ioc 0 (r α * a / P), depth (F α) (t α) j₀ vr μ / μ := by
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · simp
  have hThresholdDilationPos := lt_of_lt_of_le one_pos (h α₀).arity_mul_mesh_sq_le_grid_span
  have hr0 : ∀ α, 0 < r α := fun α ↦ lt_of_lt_of_le (by norm_num) (h α).half_le_component_weight
  have ha0 : 0 < a := by rw [ha]; positivity
  have hWitnessSecondCondition := div_pos ha0 hP
  have hS0 : 0 ≤ ∑ α, r α := Finset.sum_nonneg fun α _ ↦ (hr0 α).le
  have hScalePowerLeK := mul_nonneg hS0 hKappaSubLe
  have hsub : ∀ α, ∫ μ in Ioc 0 (r α * a / P), depth (F α) (t α) j₀ vr μ / μ =
      ∫ ν in Ioc 0 (a / P), r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)) := by
    intro α
    rw [← intervalIntegral.integral_of_le (div_pos (mul_pos (hr0 α) ha0) hP).le,
      ← intervalIntegral.integral_of_le hWitnessSecondCondition.le]
    have key := intervalIntegral.integral_comp_mul_left (a := 0) (b := a / P)
      (f := fun μ ↦ depth (F α) (t α) j₀ vr μ / μ) (hr0 α).ne'
    simp only [mul_zero, smul_eq_mul] at key
    rw [intervalIntegral.integral_const_mul, key, ← mul_assoc, mul_inv_cancel₀ (hr0 α).ne', one_mul,
      mul_div_assoc]
  have hgm : ∀ α, Measurable fun ν ↦ r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)) := fun α ↦
    measurable_const.mul (((measurable_depth_profile (h α).depth_profile_measurable (h α).threshold_antitone j₀ vr).comp
      (measurable_const.mul measurable_id)).div (measurable_const.mul measurable_id))
  have hgi : ∀ α, IntegrableOn (fun ν ↦ r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)))
      (Ioc 0 (a / P)) := by
    intro α
    refine integrableOn_Ioc_of_abs_bound (C := r α * m) (hgm α) fun ν hν ↦ ?_
    have hPositivePowerConstraint := mul_pos (hr0 α) hν.1
    obtain ⟨h0, h1⟩ := depth_nonneg_and_le_min (h α) hPositivePowerConstraint
    have hScalarSignOrAnnihilation := div_nonneg h0 hPositivePowerConstraint.le
    have hLowerEndpoint : depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν) ≤ m := by
      rw [div_le_iff₀ hPositivePowerConstraint]
      exact le_trans h1 (min_le_left _ _)
    rw [abs_of_nonneg (mul_nonneg (hr0 α).le hScalarSignOrAnnihilation)]
    exact mul_le_mul_of_nonneg_left hLowerEndpoint (hr0 α).le
  have hQuarticOrFourBound : ∀ (k : ℝ), 0 < k → ∀ ν ∈ Ioc 0 (a / P), |quarticSmoothingKernel (k * ν / w)| ≤ 4 := by
    intro k hk ν hν
    have hpos := div_pos (mul_pos hk hν.1) hw
    rw [abs_of_nonneg (quartic_smoothing_kernel_nonneg hpos)]
    exact quartic_smoothing_kernel_le_four hpos
  have hIntegrability : ∀ (k : ℝ), 0 < k → IntervalIntegrable (fun ν ↦ quarticSmoothingKernel (k * ν / w)) volume 0 (a / P) :=
    fun k hk ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hWitnessSecondCondition.le).2
      (integrableOn_Ioc_of_abs_bound (measurable_quartic_kernel_for_depth.comp
        ((measurable_const.mul measurable_id).div_const w)) (hQuarticOrFourBound k hk))
  set L : ℝ → ℝ := fun ν ↦ (∑ α, r α) * idxType * (quarticSmoothingKernel (1 * ν / w) - quarticSmoothingKernel (vr * ν / w)) -
    card σ * (2 * B + 100) with hL
  have hIndependentInputFamilies : IntervalIntegrable L volume 0 (a / P) :=
    (((hIntegrability 1 one_pos).sub (hIntegrability vr hThresholdDilationPos)).const_mul _).sub intervalIntegrable_const
  have hKernelDifferenceIntegralEq : ∫ ν in (0 : ℝ)..(a / P), L ν = (∑ α, r α) * idxType * (w * integratedQuarticKernel (a / P / w) -
      (w / vr) * integratedQuarticKernel (a / P / (w / vr))) - card σ * (2 * B + 100) * (a / P) := by
    have e1 : ∀ ν : ℝ, 1 * ν / w = ν / w := fun ν ↦ by ring
    have e2 : ∀ ν : ℝ, vr * ν / w = ν / (w / vr) := fun ν ↦ by field_simp
    rw [hL, intervalIntegral.integral_sub (((hIntegrability 1 one_pos).sub (hIntegrability vr hThresholdDilationPos)).const_mul _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hIntegrability 1 one_pos) (hIntegrability vr hThresholdDilationPos), intervalIntegral.integral_const]
    simp only [e1, e2, integral_rescaled_quartic_kernel hw, integral_rescaled_quartic_kernel (div_pos hw hThresholdDilationPos),
      sub_zero, smul_eq_mul]
    ring
  have hmono : ∫ ν in Ioc 0 (a / P), L ν ≤
      ∫ ν in Ioc 0 (a / P), ∑ α, r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)) := by
    refine setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le hWitnessSecondCondition.le).1 hIndependentInputFamilies)
      (integrable_finset_sum _ fun α _ ↦ hgi α) measurableSet_Ioc fun ν hν ↦ ?_
    have := kernel_diff_le_sum_normalized_depth h hw hKappaSubLe hIndexTimesStartDivWidthLe hB hF ht hn hν.1
    simpa [hL] using this
  rw [← intervalIntegral.integral_of_le hWitnessSecondCondition.le, hKernelDifferenceIntegralEq, integral_finset_sum _ fun α _ ↦ hgi α] at hmono
  rw [Finset.sum_congr rfl fun α _ ↦ hsub α]
  have hFirstDerivedBound : a / P / w = m ^ 2 / P := by rw [ha]; field_simp
  have hSecondDerivedBound : a / P / (w / vr) = vr * m ^ 2 / P := by rw [ha]; field_simp
  rw [hFirstDerivedBound, hSecondDerivedBound] at hmono
  have hOutputRelation : (∑ α, r α) * idxType * a * (integratedQuarticKernel (m ^ 2 / P) / m ^ 2 -
        integratedQuarticKernel (vr * m ^ 2 / P) / (vr * m ^ 2)) - card σ * (2 * B + 100) * a / P =
      (∑ α, r α) * idxType * (w * integratedQuarticKernel (m ^ 2 / P) -
        (w / vr) * integratedQuarticKernel (vr * m ^ 2 / P)) - card σ * (2 * B + 100) * (a / P) := by
    rw [ha]; field_simp
  rw [hOutputRelation]
  exact hmono

open MeasureTheory

open Filter in
/-- Bounds a normalized depth integral by two truncated integrals after subtracting explicit small argument and threshold errors. -/
theorem depth_integral_le_truncated_integrals {f de : ℝ → ℝ} {n β h H P s ϑ : ℝ} (hNonnegOrNonzero : ∀ μ, 0 ≤ f μ) (hCompatibleFiltrationPair : ∀ μ, f μ ≤ n)
    (hfm : Measurable f) (hProfileZeroBelowBase : ∀ μ < β, f μ = 0) (hf1 : ∀ μ ∈ Ioc h H, f μ = 1)
    (hde : MonotoneOn de (Ioi 0)) (hDepthBoundOnInitialInterval : ∀ μ ∈ Ioc 0 H, 0 ≤ de μ ∧ de μ ≤ μ * f μ) (hβ : 0 < β)
    (hBaseHeightLeTop : β ≤ H) (hh : 0 < h) (hIntermediateHeightLeTop : h ≤ H) (hP : 2 ≤ P) (hSamplingBoxNormLtPrime : 4 * H / P ≤ h) (hStepNonneg : 0 ≤ ϑ)
    (hs : s = de (H / P) ∨ (s = 0 ∧ de (H / P) ≤ ϑ)) :
    (∫ μ in Ioc 0 (H / P), de μ / μ) - 4 * n * h / P - ϑ * log (H / β) ≤
      (∫ μ in Ioc (4 * h / P) h, min (μ * f μ) s / μ) + (∫ μ in Ioc h H, min μ s / μ) -
        s * log P := by
  have hP0 : 0 < P := by linarith
  have hOriginOrSign := lt_of_lt_of_le hh hIntermediateHeightLeTop
  have hCardNatPos := (hNonnegOrNonzero 0).trans (hCompatibleFiltrationPair 0)
  have hThresholdLogErrorNonneg := mul_nonneg hStepNonneg (log_nonneg ((one_le_div hβ).2 hBaseHeightLeTop))
  set a := H / P with hBaseTermDef
  set b := 4 * h / P with hSecondaryTermDef
  have ha0 : 0 < a := div_pos hOriginOrSign hP0
  have hWitnessSecondCondition : 0 < b := div_pos (by linarith) hP0
  have hLinearLeQuad : 4 * a ≤ h := by
    have := hSamplingBoxNormLtPrime
    rw [mul_div_assoc] at this
    exact this
  have hFirstElementHouseLe : a ≤ h := by linarith
  have hClearingFactorBound := le_trans hFirstElementHouseLe hIntermediateHeightLeTop
  have hPolynomialLower : 4 ≤ P := by
    have h1 := (div_le_iff₀ hP0).1 hSamplingBoxNormLtPrime
    nlinarith [mul_le_mul_of_nonneg_right hIntermediateHeightLeTop hP0.le]
  have hRemainingWitnessProperty : b ≤ h := by
    rw [hSecondaryTermDef, div_le_iff₀ hP0]
    nlinarith
  have hnb : 4 * n * h / P = n * b := by rw [hSecondaryTermDef]; ring
  have hDepthBoundAtPositiveArgument := fun μ h1 h2 ↦ hDepthBoundOnInitialInterval μ ⟨h1, h2⟩
  have hmono : ∀ μ ν, 0 < μ → μ ≤ ν → de μ ≤ de ν := fun μ ν h1 h2 ↦
    hde (mem_Ioi.2 h1) (mem_Ioi.2 (h1.trans_le h2)) h2
  have hNormalizedDepthLeRank : ∀ μ, 0 < μ → μ ≤ H → de μ / μ ≤ n := by
    intro μ h1 h2
    rw [div_le_iff₀ h1]
    nlinarith [(hDepthBoundAtPositiveArgument μ h1 h2).2, hCompatibleFiltrationPair μ]
  have hNormalizedDepthNonneg : ∀ μ, 0 < μ → μ ≤ H → 0 ≤ de μ / μ := fun μ h1 h2 ↦
    div_nonneg (hDepthBoundAtPositiveArgument μ h1 h2).1 h1.le
  have hs0 : 0 ≤ s := by
    rcases hs with h1 | h1
    · rw [h1]; exact (hDepthBoundAtPositiveArgument a ha0 hClearingFactorBound).1
    · rw [h1.1]
  have hIq : IntegrableOn (fun μ ↦ de μ / μ) (Ioc 0 H) := by
    refine Integrable.mono' (continuous_const : Continuous fun _ : ℝ ↦ n).integrableOn_Ioc ?_ ?_
    · exact ((aemeasurable_restrict_of_monotoneOn measurableSet_Ioc
        (hde.mono Ioc_subset_Ioi_self)).div aemeasurable_id).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun μ hμ ↦ ?_)
      rw [norm_eq_abs, abs_of_nonneg (hNormalizedDepthNonneg μ hμ.1 hμ.2)]
      exact hNormalizedDepthLeRank μ hμ.1 hμ.2
  have hNormalizedDepthIntervalIntegrable : ∀ u v, 0 ≤ u → u ≤ v → v ≤ H → IntervalIntegrable (fun μ ↦ de μ / μ) volume u v :=
    fun u v hu huv statusFlagWeight ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).2
      (hIq.mono_set (Ioc_subset_Ioc hu statusFlagWeight))
  have hIm : IntegrableOn (fun μ ↦ min (μ * f μ) s / μ) (Ioc b h) := by
    refine Measure.integrableOn_of_bounded (M := n) measure_Ioc_lt_top.ne ?_ ?_
    · exact (((measurable_id.mul hfm).min measurable_const).div measurable_id).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun μ hμ ↦ ?_)
      have h0 : 0 < μ := hWitnessSecondCondition.trans hμ.1
      rw [norm_eq_abs, abs_of_nonneg (div_nonneg (le_min (mul_nonneg h0.le (hNonnegOrNonzero μ)) hs0) h0.le),
        div_le_iff₀ h0]
      nlinarith [min_le_left (μ * f μ) s, hCompatibleFiltrationPair μ]
  have hExplicitDigitIntervalMeasurable : ∀ u v, b ≤ u → u ≤ v → v ≤ h →
      IntervalIntegrable (fun μ ↦ min (μ * f μ) s / μ) volume u v :=
    fun u v hu huv statusFlagWeight ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).2
      (hIm.mono_set (Ioc_subset_Ioc hu statusFlagWeight))
  have hConstDivIntervalIntegrable : ∀ c u v : ℝ, 0 < u → u ≤ v → IntervalIntegrable (fun μ ↦ c / μ) volume u v := by
    intro c u v hu huv
    refine ContinuousOn.intervalIntegrable (continuousOn_const.div continuousOn_id fun x hx ↦ ?_)
    rw [uIcc_of_le huv] at hx
    exact (hu.trans_le hx.1).ne'
  have hIntegralConstDivEqLogRatio : ∀ c u v : ℝ, 0 < u → u ≤ v → ∫ μ in u..v, c / μ = c * log (v / u) := by
    intro c u v hu huv
    rw [show (fun μ : ℝ ↦ c / μ) = fun μ ↦ c * μ⁻¹ from funext fun μ ↦ div_eq_mul_inv c μ,
      intervalIntegral.integral_const_mul, integral_inv_of_pos hu (hu.trans_le huv)]
  rw [← intervalIntegral.integral_of_le ha0.le, ← intervalIntegral.integral_of_le hRemainingWitnessProperty,
    ← intervalIntegral.integral_of_le hIntermediateHeightLeTop]
  rcases hs with hsB | ⟨hLeftInverseOrBranchCondition, hDepthBelowDiscardThreshold⟩
  ·
    have hsμ : ∀ μ, a ≤ μ → μ ≤ H → s ≤ μ * f μ := fun μ h1 h2 ↦ by
      rw [hsB]; exact (hmono a μ ha0 h1).trans (hDepthBoundAtPositiveArgument μ (ha0.trans_le h1) h2).2
    have h3 : ∫ μ in h..H, min μ s / μ = s * log (H / h) := by
      rw [← hIntegralConstDivEqLogRatio s h H hh hIntermediateHeightLeTop]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun μ hμ ↦ ?_)
      rw [uIoc_of_le hIntermediateHeightLeTop] at hμ
      have h1 := hsμ μ (hFirstElementHouseLe.trans hμ.1.le) hμ.2
      rw [hf1 μ hμ, mul_one] at h1
      rw [min_eq_right h1]
    rcases le_or_gt b a with hba | hab
    · have hDepthIntegralAdjacentIntervals := intervalIntegral.integral_add_adjacent_intervals
        (hNormalizedDepthIntervalIntegrable 0 b le_rfl hWitnessSecondCondition.le (hba.trans hClearingFactorBound)) (hNormalizedDepthIntervalIntegrable b a hWitnessSecondCondition.le hba hClearingFactorBound)
      have presentation_gated_bit_lookup := intervalIntegral.integral_add_adjacent_intervals
        (hExplicitDigitIntervalMeasurable b a le_rfl hba hFirstElementHouseLe) (hExplicitDigitIntervalMeasurable a h hba hFirstElementHouseLe le_rfl)
      have hInitialDepthIntegralLeRankIntegral : ∫ μ in (0 : ℝ)..b, de μ / μ ≤ ∫ μ in (0 : ℝ)..b, n :=
        intervalIntegral.integral_mono_on_of_le_Ioo hWitnessSecondCondition.le (hNormalizedDepthIntervalIntegrable 0 b le_rfl hWitnessSecondCondition.le (hba.trans hClearingFactorBound))
          intervalIntegrable_const fun μ hμ ↦ hNormalizedDepthLeRank μ hμ.1 (hμ.2.le.trans (hba.trans hClearingFactorBound))
      have hDepthIntegralLeTruncatedProfile : ∫ μ in b..a, de μ / μ ≤ ∫ μ in b..a, min (μ * f μ) s / μ :=
        intervalIntegral.integral_mono_on_of_le_Ioo hba (hNormalizedDepthIntervalIntegrable b a hWitnessSecondCondition.le hba hClearingFactorBound) (hExplicitDigitIntervalMeasurable b a le_rfl hba hFirstElementHouseLe)
          fun μ hμ ↦ by
            have h0 : 0 < μ := hWitnessSecondCondition.trans hμ.1
            refine div_le_div_of_nonneg_right (le_min (hDepthBoundAtPositiveArgument μ h0 (hμ.2.le.trans hClearingFactorBound)).2 ?_) h0.le
            rw [hsB]; exact hmono μ a h0 hμ.2.le
      have hConstDivIntegralLeTruncated : ∫ μ in a..h, s / μ ≤ ∫ μ in a..h, min (μ * f μ) s / μ :=
        intervalIntegral.integral_mono_on_of_le_Ioo hFirstElementHouseLe (hConstDivIntervalIntegrable s a h ha0 hFirstElementHouseLe) (hExplicitDigitIntervalMeasurable a h hba hFirstElementHouseLe le_rfl)
          fun μ hμ ↦ div_le_div_of_nonneg_right
            (le_min (hsμ μ hμ.1.le (hμ.2.le.trans hIntermediateHeightLeTop)) le_rfl) (ha0.trans hμ.1).le
      have log_node_abs_le_sq : log (h / a) + log (H / h) = log P := by
        rw [← log_mul (div_pos hh ha0).ne' (div_pos hOriginOrSign hh).ne']
        congr 1
        rw [hBaseTermDef]
        field_simp
      have hc : ∫ μ in (0 : ℝ)..b, n = b * n := by simp
      rw [hIntegralConstDivEqLogRatio s a h ha0 hFirstElementHouseLe] at hConstDivIntegralLeTruncated
      nlinarith [hDepthIntegralAdjacentIntervals, presentation_gated_bit_lookup, hInitialDepthIntegralLeRankIntegral, hDepthIntegralLeTruncatedProfile, hConstDivIntegralLeTruncated, h3, log_node_abs_le_sq, hc, hnb, hThresholdLogErrorNonneg]
    · have hInitialDepthIntegralLeRankIntegral : ∫ μ in (0 : ℝ)..a, de μ / μ ≤ ∫ μ in (0 : ℝ)..a, n :=
        intervalIntegral.integral_mono_on_of_le_Ioo ha0.le (hNormalizedDepthIntervalIntegrable 0 a le_rfl ha0.le hClearingFactorBound)
          intervalIntegrable_const fun μ hμ ↦ hNormalizedDepthLeRank μ hμ.1 (hμ.2.le.trans hClearingFactorBound)
      have hConstDivIntegralLeTruncated : ∫ μ in b..h, s / μ ≤ ∫ μ in b..h, min (μ * f μ) s / μ :=
        intervalIntegral.integral_mono_on_of_le_Ioo hRemainingWitnessProperty (hConstDivIntervalIntegrable s b h hWitnessSecondCondition hRemainingWitnessProperty) (hExplicitDigitIntervalMeasurable b h le_rfl hRemainingWitnessProperty le_rfl)
          fun μ hμ ↦ div_le_div_of_nonneg_right
            (le_min (hsμ μ (hab.le.trans hμ.1.le) (hμ.2.le.trans hIntermediateHeightLeTop)) le_rfl) (hWitnessSecondCondition.trans hμ.1).le
      rw [hIntegralConstDivEqLogRatio s b h hWitnessSecondCondition hRemainingWitnessProperty] at hConstDivIntegralLeTruncated
      have hc : ∫ μ in (0 : ℝ)..a, n = a * n := by simp
      have hSelectedDepthLeRankTimesCut : s ≤ n * a := by
        rw [hsB]; nlinarith [(hDepthBoundAtPositiveArgument a ha0 hClearingFactorBound).2, hCompatibleFiltrationPair a]
      have log_node_abs_le_sq : log (h / b) + log (H / h) = log P - log (b / a) := by
        rw [← log_mul (div_pos hh hWitnessSecondCondition).ne' (div_pos hOriginOrSign hh).ne',
          ← log_div hP0.ne' (div_pos hWitnessSecondCondition ha0).ne']
        congr 1
        rw [hBaseTermDef, hSecondaryTermDef]
        field_simp
      have hlb : 0 ≤ log (b / a) := log_nonneg ((one_le_div ha0).2 hab.le)
      have hIntersectionComparison : s * log (b / a) ≤ (n * a) * log (b / a) := mul_le_mul_of_nonneg_right hSelectedDepthLeRankTimesCut hlb
      have hComplementaryIdentity : (n * a) * log (b / a) ≤ (n * a) * (b / a - 1) :=
        mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hWitnessSecondCondition ha0)) (mul_nonneg hCardNatPos ha0.le)
      have hDerivedCompatibility : (n * a) * (b / a - 1) = n * b - n * a := by field_simp
      have hCrossBlockCase : s * log (h / b) + s * log (H / h) = s * log P - s * log (b / a) := by
        rw [← mul_add, log_node_abs_le_sq, mul_sub]
      nlinarith [hInitialDepthIntegralLeRankIntegral, hConstDivIntegralLeTruncated, h3, hc, hnb, hThresholdLogErrorNonneg, hIntersectionComparison, hComplementaryIdentity, hDerivedCompatibility, hCrossBlockCase]
  ·
    have hR1 : 0 ≤ ∫ μ in b..h, min (μ * f μ) s / μ :=
      intervalIntegral.integral_nonneg hRemainingWitnessProperty fun μ hμ ↦ by
        have h0 : 0 < μ := hWitnessSecondCondition.trans_le hμ.1
        exact div_nonneg (le_min (mul_nonneg h0.le (hNonnegOrNonzero μ)) hs0) h0.le
    have hRescaledBudget : 0 ≤ ∫ μ in h..H, min μ s / μ :=
      intervalIntegral.integral_nonneg hIntermediateHeightLeTop fun μ hμ ↦ by
        have h0 : 0 < μ := hh.trans_le hμ.1
        exact div_nonneg (le_min h0.le hs0) h0.le
    have hVanishing : ∀ u, 0 ≤ u → u ≤ a → u ≤ β → ∫ μ in (0 : ℝ)..u, de μ / μ ≤ 0 := by
      intro u hu hua hIntervalEndLeBase
      calc ∫ μ in (0 : ℝ)..u, de μ / μ ≤ ∫ μ in (0 : ℝ)..u, (0 : ℝ) :=
            intervalIntegral.integral_mono_on_of_le_Ioo hu (hNormalizedDepthIntervalIntegrable 0 u le_rfl hu (hua.trans hClearingFactorBound))
              intervalIntegrable_const fun μ hμ ↦ by
                have h0 : 0 < μ := hμ.1
                have := (hDepthBoundAtPositiveArgument μ h0 (hμ.2.le.trans (hua.trans hClearingFactorBound))).2
                rw [hProfileZeroBelowBase μ (hμ.2.trans_le hIntervalEndLeBase), mul_zero] at this
                exact div_nonpos_of_nonpos_of_nonneg this h0.le
        _ = 0 := by simp
    have hL : ∫ μ in (0 : ℝ)..a, de μ / μ ≤ ϑ * log (H / β) := by
      rcases le_or_gt a β with hPrimeCutLeBase | hBetaLeNormalizationScale
      · exact (hVanishing a ha0.le le_rfl hPrimeCutLeBase).trans hThresholdLogErrorNonneg
      · have split := intervalIntegral.integral_add_adjacent_intervals
          (hNormalizedDepthIntervalIntegrable 0 β le_rfl hβ.le (hBetaLeNormalizationScale.le.trans hClearingFactorBound)) (hNormalizedDepthIntervalIntegrable β a hβ.le hBetaLeNormalizationScale.le hClearingFactorBound)
        have two_mul_denom_lt_pow : ∫ μ in β..a, de μ / μ ≤ ∫ μ in β..a, ϑ / μ :=
          intervalIntegral.integral_mono_on_of_le_Ioo hBetaLeNormalizationScale.le (hNormalizedDepthIntervalIntegrable β a hβ.le hBetaLeNormalizationScale.le hClearingFactorBound)
            (hConstDivIntervalIntegrable ϑ β a hβ hBetaLeNormalizationScale.le) fun μ hμ ↦ div_le_div_of_nonneg_right
              ((hmono μ a (hβ.trans hμ.1) hμ.2.le).trans hDepthBelowDiscardThreshold) (hβ.trans hμ.1).le
        rw [hIntegralConstDivEqLogRatio ϑ β a hβ hBetaLeNormalizationScale.le] at two_mul_denom_lt_pow
        have log_node_abs_le_sq : log (a / β) ≤ log (H / β) :=
          log_le_log (div_pos ha0 hβ) (div_le_div_of_nonneg_right hClearingFactorBound hβ.le)
        nlinarith [hVanishing β hβ.le hBetaLeNormalizationScale.le le_rfl, split, two_mul_denom_lt_pow, mul_le_mul_of_nonneg_left log_node_abs_le_sq hStepNonneg]
    have h4 : 0 ≤ 4 * n * h / P := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCardNatPos) hh.le) hP0.le
    rw [hLeftInverseOrBranchCondition, zero_mul, sub_zero]
    rw [hLeftInverseOrBranchCondition] at hR1 hRescaledBudget
    linarith

open Real

theorem log_nat_eq_sum_factorization_mul_log {n : ℕ} (hn : n ≠ 0) :
    log (n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * log p := by
  conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hn]
  simp only [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
  rw [log_prod]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Nat.cast_pow, log_pow]
  · intro p hp
    have hp0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
    exact_mod_cast pow_ne_zero _ hp0

/-- The prime contribution from first power divisibility is bounded by the logarithm of the factorial. -/
theorem sum_prime_div_mul_log_le_log_factorial (N : ℕ) :
    ∑ p ∈ Finset.Ioc 0 N with p.Prime, ((N / p : ℕ) : ℝ) * log p ≤ log (N.factorial : ℝ) := by
  rw [log_nat_eq_sum_factorization_mul_log (Nat.factorial_ne_zero N)]
  have hsub : N.factorial.primeFactors ⊆ {p ∈ Finset.Ioc 0 N | p.Prime} := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨hpp.pos, (Nat.Prime.dvd_factorial hpp).mp hdvd⟩, hpp⟩
  rw [Finset.sum_subset hsub (f := fun p ↦ (N.factorial.factorization p : ℝ) * log p) ?_]
  · refine Finset.sum_le_sum fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨_, hDensityOrProjectionEq⟩, hpp⟩ := hp
    have log_node_abs_le_sq : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast hpp.one_lt.le)
    refine mul_le_mul_of_nonneg_right ?_ log_node_abs_le_sq
    rw [Nat.factorization_factorial hpp (Nat.lt_succ_self (Nat.log p N))]
    have h1 : 1 ∈ Finset.Ico 1 (Nat.log p N + 1) := by
      simp only [Finset.mem_Ico, le_refl, true_and]
      exact Nat.succ_lt_succ (Nat.log_pos hpp.one_lt hDensityOrProjectionEq)
    have h := Finset.single_le_sum (f := fun i ↦ N / p ^ i) (fun i _ ↦ Nat.zero_le _) h1
    simp only [pow_one] at h
    exact_mod_cast h
  · intro p _ hnot
    have h0 : N.factorial.factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    simp [h0]

theorem log_four_lt_two : log (4 : ℝ) < 2 := by
  have h : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  rw [h]
  linarith [log_two_lt_d9]

theorem sum_log_prime_le_twice_cutoff {Z} (integerNodeProjectiveConv : 0 ≤ Z) : ∑ p ∈ Finset.Ioc 0 ⌊Z⌋₊ with p.Prime, log p ≤ 2 * Z := by
  have h := Chebyshev.theta_le_log4_mul_x integerNodeProjectiveConv
  calc ∑ p ∈ Finset.Ioc 0 ⌊Z⌋₊ with p.Prime, log (p : ℝ) = Chebyshev.theta Z := rfl
    _ ≤ log 4 * Z := h
    _ ≤ 2 * Z := mul_le_mul_of_nonneg_right log_four_lt_two.le integerNodeProjectiveConv

theorem sum_log_prime_div_le_two_log_add_two {Z} (integerNodeProjectiveConv : 1 ≤ Z) :
    ∑ p ∈ Finset.Ioc 0 ⌊Z⌋₊ with p.Prime, log p / p ≤ 2 * log Z + 2 := by
  set N := ⌊Z⌋₊ with hDiscretizationSizeDef
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using integerNodeProjectiveConv)
  have hPositiveNormOrScale : (0 : ℝ) < N := by exact_mod_cast hN1
  have hFirstTopLabelNormBound : (N : ℝ) ≤ Z := Nat.floor_le (by linarith)
  have hPrimeFactOrLogFact : log (N.factorial : ℝ) ≤ N * log N := by
    have h : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    calc log (N.factorial : ℝ) ≤ log ((N : ℝ) ^ N) :=
          log_le_log (by exact_mod_cast Nat.factorial_pos N) h
      _ = N * log N := log_pow N _
  have hLogCardOrPrimeSumBound : ∑ p ∈ Finset.Ioc 0 N with p.Prime, log (p : ℝ) ≤ log 4 * N := by
    have h := Chebyshev.theta_le_log4_mul_x hPositiveNormOrScale.le
    simpa [Chebyshev.theta, Nat.floor_natCast] using h
  have hNormOrOrbitWitness := sum_prime_div_mul_log_le_log_factorial N
  have hUniformPointwiseBound : ∑ p ∈ Finset.Ioc 0 N with p.Prime, ((N : ℝ) * (log p / p) - log p) ≤
      ∑ p ∈ Finset.Ioc 0 N with p.Prime, ((N / p : ℕ) : ℝ) * log p := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.1.1
    have log_node_abs_le_sq : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast hp.2.one_lt.le)
    have hLocalDivisibility : (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
      have h' : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast Nat.lt_div_mul_add hp.1.1
      rw [div_sub_one hp0.ne', div_le_iff₀ hp0]
      linarith
    calc (N : ℝ) * (log p / p) - log p = ((N : ℝ) / p - 1) * log p := by field_simp
      _ ≤ ((N / p : ℕ) : ℝ) * log p := mul_le_mul_of_nonneg_right hLocalDivisibility log_node_abs_le_sq
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hUniformPointwiseBound
  have hS : ∑ p ∈ Finset.Ioc 0 N with p.Prime, log (p : ℝ) / p ≤ log N + log 4 := by
    refine le_of_mul_le_mul_left ?_ hPositiveNormOrScale
    rw [mul_add]
    linarith
  have hLogPowerProductExpansion := log_le_log hPositiveNormOrScale hFirstTopLabelNormBound
  have hLogCutoffBound := log_nonneg integerNodeProjectiveConv
  linarith [log_four_lt_two]

/-- Bounds the small prime contribution of a kernel with logarithmic growth by a constant times the logarithm divided by the base scale. -/
theorem sum_small_prime_kernel_le {κ : ℝ → ℝ} (hκ : ∀ y, 0 < y → 0 ≤ κ y ∧ κ y ≤ 4 + max (log y) 0)
    {c m} (hc : 0 < c) (hm : 1 ≤ m) :
    ∑ p ∈ Finset.Ioo 0 ⌈8 * c * m⌉₊ with p.Prime, log p * (κ (m ^ 2 / p) / m ^ 2) ≤
      16 * c * (4 + 2 * log m) / m := by
  have hm0 : 0 < m := by linarith
  have hLogMultiplicityUpper := log_nonneg hm
  have hA : 0 ≤ (4 + 2 * log m) / m ^ 2 := div_nonneg (by linarith) (by positivity)
  have hPointwiseTermControl : ∀ p ∈ {p ∈ Finset.Ioo 0 ⌈8 * c * m⌉₊ | p.Prime},
      log p * (κ (m ^ 2 / p) / m ^ 2) ≤ log p * ((4 + 2 * log m) / m ^ 2) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.2.one_lt.le
    have hp0 : (0 : ℝ) < p := by linarith
    have hPrimeLogLowerBound := log_nonneg hp1
    obtain ⟨_, h1⟩ := hκ (m ^ 2 / p) (by positivity)
    have hPositiveLogScaleRatioLe : max (log (m ^ 2 / p)) 0 ≤ 2 * log m := by
      refine max_le ?_ (by linarith)
      rw [log_div (by positivity) hp0.ne', log_pow]
      have := log_nonneg hp1
      push_cast
      linarith
    refine mul_le_mul_of_nonneg_left ?_ hPrimeLogLowerBound
    gcongr
    linarith
  have hsub : ∑ p ∈ Finset.Ioo 0 ⌈8 * c * m⌉₊ with p.Prime, log (p : ℝ) ≤
      ∑ p ∈ Finset.Ioc 0 ⌊8 * c * m⌋₊ with p.Prime, log (p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ioc] at hp ⊢
      exact ⟨⟨hp.1.1, Nat.le_floor (Nat.lt_ceil.mp hp.1.2).le⟩, hp.2⟩
    · intro p _ _
      exact log_natCast_nonneg p
  calc _ ≤ ∑ p ∈ Finset.Ioo 0 ⌈8 * c * m⌉₊ with p.Prime, log (p : ℝ) * ((4 + 2 * log m) / m ^ 2) :=
        Finset.sum_le_sum hPointwiseTermControl
    _ = (∑ p ∈ Finset.Ioo 0 ⌈8 * c * m⌉₊ with p.Prime, log (p : ℝ)) * ((4 + 2 * log m) / m ^ 2) := by
        rw [Finset.sum_mul]
    _ ≤ (2 * (8 * c * m)) * ((4 + 2 * log m) / m ^ 2) :=
        mul_le_mul_of_nonneg_right (hsub.trans (sum_log_prime_le_twice_cutoff (by positivity))) hA
    _ = 16 * c * (4 + 2 * log m) / m := by
        field_simp
        ring

/-- Logarithmic Lipschitz control of a normalized kernel bounds the weighted prime sum error from a small relative scale perturbation. -/
theorem sum_prime_normalized_kernel_diff_le {κ : ℝ → ℝ}
    (hκ : ∀ y₀ y₁, 0 < y₀ → 0 < y₁ → |κ y₁ / y₁ - κ y₀ / y₀| ≤ 8 * |log (y₁ / y₀)|) {x x₀ Z}
    (hx₀ : 0 < x₀) (hx : x₀ ≤ x) (hx' : x ≤ x₀ * (1 + 3 / √x₀)) (integerNodeProjectiveConv : 1 ≤ Z) :
    ∑ p ∈ Finset.Ioc 0 ⌊Z⌋₊ with p.Prime, log p * |κ (x / p) / x - κ (x₀ / p) / x₀| ≤
      24 * (2 * log Z + 2) / √x₀ := by
  have hxpos := lt_of_lt_of_le hx₀ hx
  have hsq := sqrt_pos.mpr hx₀
  have hScaledWidthPowerLeLo : log (x / x₀) ≤ 3 / √x₀ := by
    have h1 : x / x₀ ≤ 1 + 3 / √x₀ := by
      rw [div_le_iff₀ hx₀]
      linarith
    calc log (x / x₀) ≤ log (1 + 3 / √x₀) := log_le_log (div_pos hxpos hx₀) h1
      _ ≤ 3 / √x₀ := by
          have h2 := log_le_sub_one_of_pos (show 0 < 1 + 3 / √x₀ by positivity)
          linarith
  have hLogArgumentGeOne : 0 ≤ log (x / x₀) := log_nonneg (by rw [le_div_iff₀ hx₀]; linarith)
  have hPointwiseTermControl : ∀ p ∈ {p ∈ Finset.Ioc 0 ⌊Z⌋₊ | p.Prime},
      log p * |κ (x / p) / x - κ (x₀ / p) / x₀| ≤ 24 / √x₀ * (log p / p) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.1.1
    have hpne := hp0.ne'
    have hComparisonScaleNeZero := hxpos.ne'
    have hBaseComparisonScaleNeZero := hx₀.ne'
    have hPrimeLogLowerBound : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast hp.2.one_lt.le)
    have hk := hκ (x₀ / p) (x / p) (div_pos hx₀ hp0) (div_pos hxpos hp0)
    have he1 : κ (x / p) / x = κ (x / p) / (x / p) / p := by field_simp
    have he0 : κ (x₀ / p) / x₀ = κ (x₀ / p) / (x₀ / p) / p := by field_simp
    have hq : x / p / (x₀ / p) = x / x₀ := by field_simp
    rw [he1, he0, ← sub_div, abs_div, abs_of_pos hp0]
    rw [hq, abs_of_nonneg hLogArgumentGeOne] at hk
    calc log (p : ℝ) * (|κ (x / p) / (x / p) - κ (x₀ / p) / (x₀ / p)| / p) ≤
          log (p : ℝ) * (8 * (3 / √x₀) / p) := by
          gcongr
          linarith
      _ = 24 / √x₀ * (log p / p) := by ring
  calc _ ≤ ∑ p ∈ Finset.Ioc 0 ⌊Z⌋₊ with p.Prime, 24 / √x₀ * (log (p : ℝ) / p) := Finset.sum_le_sum hPointwiseTermControl
    _ = 24 / √x₀ * ∑ p ∈ Finset.Ioc 0 ⌊Z⌋₊ with p.Prime, log (p : ℝ) / p := by rw [Finset.mul_sum]
    _ ≤ 24 / √x₀ * (2 * log Z + 2) := by
        gcongr
        exact sum_log_prime_div_le_two_log_add_two integerNodeProjectiveConv
    _ = 24 * (2 * log Z + 2) / √x₀ := by ring

open Real MeasureTheory Filter Topology Set

/-- Gives four times the cube of the positive part of one minus the exponential of the shift minus the argument. -/
noncomputable def logQuarticCutoff T v :=
  4 * max (1 - rexp (T - v)) 0 ^ 3

/-- Gives the derivative in the log argument of the shifted quartic cutoff. -/
noncomputable def logQuarticCutoffDeriv T v :=
  12 * max (1 - rexp (T - v)) 0 ^ 2 * rexp (T - v)

theorem hasDerivAt_pos_part_cube z :
    HasDerivAt (fun z : ℝ ↦ max z 0 ^ 3) (3 * max z 0 ^ 2) z := by
  have hSideCondition : ∀ y ≠ (0 : ℝ), HasDerivAt (fun z : ℝ ↦ max z 0 ^ 3) (3 * max y 0 ^ 2) y := by
    intro y hy
    rcases lt_or_gt_of_ne hy with h | h
    · have hEventuallyLocal : (fun z : ℝ ↦ max z 0 ^ 3) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [eventually_lt_nhds h] with z hz
        simp [max_eq_right hz.le]
      rw [max_eq_right h.le]
      simpa using (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hEventuallyLocal
    · have hEventuallyLocal : (fun z : ℝ ↦ max z 0 ^ 3) =ᶠ[𝓝 y] fun z ↦ z ^ 3 := by
        filter_upwards [eventually_gt_nhds h] with z hz
        simp [max_eq_left hz.le]
      rw [max_eq_left h.le]
      convert (hasDerivAt_pow 3 y).congr_of_eventuallyEq hEventuallyLocal using 1
  rcases eq_or_ne z 0 with rfl | hz
  · exact hasDerivAt_of_hasDerivAt_of_ne hSideCondition (by fun_prop) (by fun_prop)
  · exact hSideCondition z hz

theorem hasDerivAt_log_quartic_cutoff T v : HasDerivAt (logQuarticCutoff T) (logQuarticCutoffDeriv T v) v := by
  have hTorsionOrPointwiseSum : HasDerivAt (fun v ↦ 1 - rexp (T - v)) (rexp (T - v)) v := by
    simpa using (((hasDerivAt_id v).const_sub T).exp).const_sub 1
  convert ((hasDerivAt_pos_part_cube _).comp v hTorsionOrPointwiseSum).const_mul 4 using 1
  · ext w
    simp [logQuarticCutoff, Function.comp]
  · simp only [logQuarticCutoffDeriv]
    ring

theorem continuous_log_quartic_cutoff T : Continuous (logQuarticCutoff T) := by
  unfold logQuarticCutoff
  fun_prop

theorem continuous_log_quartic_cutoff_deriv T : Continuous (logQuarticCutoffDeriv T) := by
  unfold logQuarticCutoffDeriv
  fun_prop

theorem log_quartic_cutoff_eq_zero_of_le {T v} (h : v ≤ T) : logQuarticCutoff T v = 0 := by
  have h1 : 1 - rexp (T - v) ≤ 0 := by
    have := one_le_exp (sub_nonneg.2 h)
    linarith
  simp [logQuarticCutoff, max_eq_right h1]

theorem log_quartic_deriv_eq_zero_of_le {T v} (h : v ≤ T) : logQuarticCutoffDeriv T v = 0 := by
  have h1 : 1 - rexp (T - v) ≤ 0 := by
    have := one_le_exp (sub_nonneg.2 h)
    linarith
  simp [logQuarticCutoffDeriv, max_eq_right h1]

theorem one_sub_exp_pos_part_bounds T v :
    0 ≤ max (1 - rexp (T - v)) 0 ∧ max (1 - rexp (T - v)) 0 ≤ 1 :=
  ⟨le_max_right _ _, max_le (by linarith [exp_pos (T - v)]) zero_le_one⟩

theorem log_quartic_cutoff_bounds T v : 0 ≤ logQuarticCutoff T v ∧ logQuarticCutoff T v ≤ 4 := by
  obtain ⟨h0, h1⟩ := one_sub_exp_pos_part_bounds T v
  have h3 : max (1 - rexp (T - v)) 0 ^ 3 ≤ 1 := pow_le_one₀ h0 h1
  exact ⟨by unfold logQuarticCutoff; positivity, by unfold logQuarticCutoff; linarith⟩

theorem log_quartic_derivative_bounds T v :
    0 ≤ logQuarticCutoffDeriv T v ∧ logQuarticCutoffDeriv T v ≤ 12 * rexp (T - v) := by
  obtain ⟨h0, h1⟩ := one_sub_exp_pos_part_bounds T v
  have h2 : max (1 - rexp (T - v)) 0 ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have he := exp_pos (T - v)
  refine ⟨by unfold logQuarticCutoffDeriv; positivity, ?_⟩
  unfold logQuarticCutoffDeriv
  nlinarith

/-- The difference of two ordered log quartic cutoffs is nonnegative and bounded by an exponential tail term. -/
theorem log_quartic_cutoff_sub_bounds {t t'} (h : t ≤ t') v :
    0 ≤ logQuarticCutoff t v - logQuarticCutoff t' v ∧ logQuarticCutoff t v - logQuarticCutoff t' v ≤ 12 * rexp (t' - v) := by
  set α := rexp (t - v)
  set β := rexp (t' - v)
  have hαβ : α ≤ β := exp_le_exp.2 (by linarith)
  have hα : 0 < α := exp_pos _
  set a := max (1 - α) 0
  set b := max (1 - β) 0
  have ha0 : 0 ≤ a := le_max_right _ _
  have hWitnessSecondCondition : 0 ≤ b := le_max_right _ _
  have hFirstConstraint : a ≤ 1 := max_le (by linarith) zero_le_one
  have hba : b ≤ a := max_le_max (by linarith) le_rfl
  have hab : a - b ≤ β - α := by
    rcases le_or_gt 0 (1 - β) with h1 | h1
    · have := max_eq_left h1
      have : a = 1 - α := max_eq_left (by linarith)
      linarith
    · have := max_eq_right h1.le
      have : a ≤ max (β - α) 0 := max_le_max (by linarith) le_rfl
      have : max (β - α) 0 = β - α := max_eq_left (by linarith)
      linarith
  have hsq : a ^ 2 + a * b + b ^ 2 ≤ 3 := by nlinarith
  have hPositiveScaleFactor : a ^ 3 - b ^ 3 ≤ 3 * (a - b) := by
    have he : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hsq (sub_nonneg.2 hba)]
  have hmono := pow_le_pow_left₀ hWitnessSecondCondition hba 3
  simp only [logQuarticCutoff]
  constructor <;> nlinarith

theorem log_quartic_cutoff_translate T u : logQuarticCutoff T (u + T) = logQuarticCutoff 0 u := by
  simp only [logQuarticCutoff]
  ring_nf

theorem log_quartic_cutoff_deriv_translate T u : logQuarticCutoffDeriv T (u + T) = logQuarticCutoffDeriv 0 u := by
  simp only [logQuarticCutoffDeriv]
  ring_nf

open Real MeasureTheory Filter Topology

theorem norm_cexp_neg_mul_eq_exp_re z (t : ℝ) : ‖Complex.exp (-z * t)‖ = rexp (-(z.re * t)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

theorem integrable_pos_mul_exp_decay {σ} (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ ↦ t * rexp (-(σ * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := σ) (by norm_num)
    one_pos hσ
  simpa [rpow_one] using h

theorem integrableOn_complex_ramp_exp {a} {z} (ha : 0 ≤ a) (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ ((max (t - a) 0 : ℝ) : ℂ) * Complex.exp (-z * t)) (Ioi 0) := by
  refine Integrable.mono' (integrable_pos_mul_exp_decay hz) ?_ ?_
  · exact (Continuous.mul (Complex.continuous_ofReal.comp
      ((continuous_id.sub continuous_const).max continuous_const))
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' := ht
    rw [norm_mul, norm_cexp_neg_mul_eq_exp_re, Complex.norm_real, norm_of_nonneg (le_max_right _ _)]
    exact mul_le_mul_of_nonneg_right (max_le (by linarith) ht'.le) (exp_pos _).le

/-- Both a decaying complex exponential and its product with the real argument tend to zero at infinity. -/
theorem tendsto_cexp_neg_and_mul_atTop {z} (hz : 0 < z.re) :
    Tendsto (fun t : ℝ ↦ Complex.exp (-z * t)) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ Complex.exp (-z * t) * t) atTop (𝓝 0) := by
  constructor
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_cexp_neg_mul_eq_exp_re]
    exact tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hz)
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 z.re hz
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [norm_mul, norm_cexp_neg_mul_eq_exp_re, Complex.norm_real, norm_of_nonneg ht, rpow_one,
      neg_mul, mul_comm]

/-- The Laplace integral of a shifted positive part ramp equals the exponential of the negative shift times the parameter divided by its square. -/
theorem integral_complex_ramp_exp {a} {z} (ha : 0 ≤ a) (hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), ((max (t - a) 0 : ℝ) : ℂ) * Complex.exp (-z * t) =
      Complex.exp (-z * a) / z ^ 2 := by
  have hNormNonneg : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioi_subset_Ioi ha)
    fun t ht ↦ by
      have h1 := not_lt.mp ht.2
      rw [max_eq_right (by linarith), Complex.ofReal_zero, zero_mul]]
  rw [setIntegral_congr_fun measurableSet_Ioi
    (g := fun t : ℝ ↦ ((t : ℂ) - a) * Complex.exp (-z * t)) fun t ht ↦ by
      have h1 : a < t := ht
      simp only
      rw [max_eq_left (by linarith)]
      push_cast
      ring]
  set F : ℝ → ℂ := fun t ↦ -Complex.exp (-z * t) * (((t : ℂ) - a) / z + 1 / z ^ 2) with hF
  have hderiv : ∀ t : ℝ, HasDerivAt F (((t : ℂ) - a) * Complex.exp (-z * t)) t := by
    intro t
    have he : HasDerivAt (fun w : ℂ ↦ Complex.exp (-z * w)) (Complex.exp (-z * t) * (-z))
        (t : ℂ) := by
      have h := ((hasDerivAt_id (t : ℂ)).const_mul (-z)).cexp
      simpa using h
    have hl : HasDerivAt (fun w : ℂ ↦ (w - a) / z + 1 / z ^ 2) (1 / z) (t : ℂ) := by
      have h := (((hasDerivAt_id (t : ℂ)).sub_const (a : ℂ)).div_const z).add_const (1 / z ^ 2)
      simpa using h
    have h := (he.neg.mul hl).comp_ofReal
    convert h using 1
    simp only [Pi.neg_apply]
    field_simp
    ring
  have hint : IntegrableOn (fun t : ℝ ↦ ((t : ℂ) - a) * Complex.exp (-z * t)) (Ioi a) := by
    refine ((integrableOn_complex_ramp_exp ha hz).mono_set (Ioi_subset_Ioi ha)).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioi
    have h1 : a < t := ht
    simp only
    rw [max_eq_left (by linarith)]
    push_cast
    ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    obtain ⟨h1, h2⟩ := tendsto_cexp_neg_and_mul_atTop hz
    have h3 := (h2.div_const z).neg.add (h1.mul_const ((a : ℂ) / z - 1 / z ^ 2))
    rw [zero_div, neg_zero, zero_mul, add_zero] at h3
    refine h3.congr fun t ↦ ?_
    simp only [hF]
    ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hderiv a).continuousAt.continuousWithinAt
    (fun t _ ↦ hderiv t) hint hlim]
  simp only [hF, sub_self, zero_div, zero_add]
  ring

theorem integral_real_ramp_exp {a σ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    ∫ t in Ioi (0 : ℝ), max (t - a) 0 * rexp (-(σ * t)) = rexp (-(σ * a)) / σ ^ 2 := by
  have h := integral_complex_ramp_exp (z := (σ : ℂ)) ha (by simpa using hσ)
  have h' : ∫ t in Ioi (0 : ℝ), ((max (t - a) 0 * rexp (-(σ * t)) : ℝ) : ℂ) =
      ((rexp (-(σ * a)) / σ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simpa [neg_mul] using h
  have h3 := integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioi (0 : ℝ)))
    (f := fun t : ℝ ↦ max (t - a) 0 * rexp (-(σ * t)))
  exact Complex.ofReal_injective (h3.symm.trans h')

theorem summable_log_mul_nat_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable fun n : ℕ ↦ log n * (n : ℝ) ^ (-σ) := by
  have hε : 0 < (σ - 1) / 2 := by linarith
  have hs : Summable fun n : ℕ ↦ (n : ℝ) ^ ((σ - 1) / 2 - σ) / ((σ - 1) / 2) :=
    (summable_nat_rpow.mpr (by linarith)).div_const _
  refine hs.of_nonneg_of_le
    (fun n ↦ mul_nonneg (log_natCast_nonneg n) (rpow_nonneg (Nat.cast_nonneg n) _)) fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, log_zero, zero_mul]
    exact div_nonneg (rpow_nonneg le_rfl _) hε.le
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    calc log n * (n : ℝ) ^ (-σ) ≤ (n : ℝ) ^ ((σ - 1) / 2) / ((σ - 1) / 2) * (n : ℝ) ^ (-σ) :=
          mul_le_mul_of_nonneg_right (log_le_rpow_div (Nat.cast_nonneg n) hε)
            (rpow_nonneg hn'.le _)
      _ = (n : ℝ) ^ ((σ - 1) / 2 - σ) / ((σ - 1) / 2) := by
          rw [sub_eq_add_neg ((σ - 1) / 2) σ, rpow_add hn']
          ring

theorem tsum_primes_eq_tsum_ite_complex (f : ℕ → ℂ) :
    ∑' p : Nat.Primes, f p = ∑' n : ℕ, if n.Prime then f n else 0 := by
  rw [show (∑' n : ℕ, if n.Prime then f n else 0) = ∑' n : ℕ, {p : ℕ | p.Prime}.indicator f n from
    tsum_congr fun n ↦ by simp [indicator_apply]]
  exact tsum_subtype {p : ℕ | p.Prime} f

end ShuktaAnalysis
end
