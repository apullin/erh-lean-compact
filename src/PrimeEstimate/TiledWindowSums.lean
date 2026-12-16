module

public import PrimeEstimate.StepBoxEntropy
public import Amplification.Theta.QuadraticContraction
public import PrimeEstimate.QuarticSmoothing
public import Mathlib
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Approximates the quartic kernel by depth Riemann sums and padded counts, and constructs discretized tiled windows with controlled errors. -/

@[expose] public section

noncomputable section
namespace ShuktaAnalysis.StepBoxUnion

open ShuktaAnalysis.AdjacentProfileAveraging MeasureTheory Set
open scoped ENNReal

/-- The count records indices below the box scale at which the weighted profile strictly exceeds the threshold. -/
def boxSuperlevelCount (B₁ : ℕ) (c μ : ℝ) : ℕ := ((Finset.range (boxScale B₁)).filter fun i => c < weightedBoxProfile B₁ μ i).card

def exists_level_extension_gadget (B₁ : ℕ) (c μ : ℝ) : ℕ := max 1 (boxSuperlevelCount B₁ c μ)

theorem lt_profile_of_lt_box_count {B₁ : ℕ} {c μ : ℝ} {i : ℕ} (h : i < boxSuperlevelCount B₁ c μ) :
    c < weightedBoxProfile B₁ μ i := by
  by_contra hle
  simpa using h.trans_le (Finset.card_le_card (t := Finset.range i) fun j hj => Finset.mem_range.2
    (not_le.1 fun hji => hle ((Finset.mem_filter.1 hj).2.trans_le (box_profile_antitone_index B₁ μ hji))))

theorem box_profile_le_of_count_le {B₁ : ℕ} {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) {j : ℕ}
    (hj : boxSuperlevelCount B₁ c μ ≤ j) : weightedBoxProfile B₁ μ j ≤ c := by
  by_contra! hlt
  rcases lt_or_ge j (boxScale B₁) with hjm | hjm
  · have := Finset.card_le_card (s := Finset.range (j + 1)) (t := (Finset.range (boxScale B₁)).filter
      fun i => c < weightedBoxProfile B₁ μ i) fun i hi => by
      simp at hi ⊢
      exact ⟨by omega, hlt.trans_le (box_profile_antitone_index B₁ μ (by omega))⟩
    exact absurd hj (by simpa)
  · have : (boxScale B₁ : ℝ) ≤ j := by simp_all
    rw [box_profile_eq_zero_of_index_ge hμ (by simp [boxScale] at this ⊢
                                               grind)] at hlt
    linarith

theorem box_scale_pos (B₁ : ℕ) : (0 : ℝ) < boxScale B₁ := by
  bound

/-- The continuous depth is bounded above by the input times the superlevel count padded to at least one. -/
theorem depth_le_mul_padded_count {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    depth (boxScale B₁) c μ ≤ μ * exists_level_extension_gadget B₁ c μ := by
  have hL : 1 ≤ exists_level_extension_gadget B₁ c μ := le_max_left _ _
  by_contra! hlt
  exact lt_irrefl _ ((lt_supported_entropy_of_lt_depth (box_scale_pos B₁) (mul_pos (Nat.cast_pos.2 hL) hμ) (by linarith)).trans_le
    ((entropy_le_box_profile_same_index hB₁ hμ hL).trans
      (ENNReal.ofReal_le_ofReal (box_profile_le_of_count_le hc hμ (le_max_right _ _)))))

/-- The input times the padded superlevel count exceeds the continuous depth by at most six times the input. -/
theorem mul_padded_count_le_depth_add_six {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    μ * exists_level_extension_gadget B₁ c μ ≤ depth (boxScale B₁) c μ + 6 * μ := by
  have hd : 0 ≤ depth (boxScale B₁) c μ := ENNReal.toReal_nonneg
  rcases le_or_gt (boxSuperlevelCount B₁ c μ) 6 with hk | hk
  · have : (exists_level_extension_gadget B₁ c μ : ℝ) ≤ 6 := by exact_mod_cast max_le (by norm_num : 1 ≤ 6) hk
    nlinarith
  · have hW := lt_profile_of_lt_box_count (show boxSuperlevelCount B₁ c μ - 1 < boxSuperlevelCount B₁ c μ by omega)
    have h6 : (6 : ℝ) ≤ ((boxSuperlevelCount B₁ c μ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 6 ≤ boxSuperlevelCount B₁ c μ - 1 by omega)
    have h3 := le_depth_of_lt_supported_entropy (box_scale_pos B₁) (mul_pos (by linarith : (0 : ℝ) < ((boxSuperlevelCount B₁ c μ - 1 : ℕ) : ℝ) - 5) hμ)
      (((ENNReal.ofReal_lt_ofReal_iff (hc.trans_lt hW)).2 hW).trans_le (box_profile_le_entropy_sub_five hB₁ hμ (show 6 ≤ boxSuperlevelCount B₁ c μ - 1 by omega)))
    rw [show exists_level_extension_gadget B₁ c μ = boxSuperlevelCount B₁ c μ from max_eq_right (by omega)]
    rw [Nat.cast_sub (by omega)] at h3
    grind

theorem padded_count_antitone_mu (B₁ : ℕ) (c : ℝ) : Antitone fun μ : ℝ => exists_level_extension_gadget B₁ c μ := by
  intro μ μ' h
  refine max_le_max le_rfl (Finset.card_le_card fun i hi => ?_)
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.trans_le (box_profile_antitone_mu B₁ i h)⟩

theorem padded_count_eq_one_of_mu_ge {B₁ : ℕ} {c μ : ℝ} (hc : 0 ≤ c) (hμ : (boxScale B₁ : ℝ) / 3 ≤ μ) :
    exists_level_extension_gadget B₁ c μ = 1 := by
  simp [exists_level_extension_gadget, boxSuperlevelCount, box_profile_eq_zero_of_mu_ge hμ, not_lt.2 hc]

theorem fiber_step_budget_le_node_budget {B₁ : ℕ} {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    (exists_level_extension_gadget B₁ c μ : ℝ) ≤ (boxScale B₁ : ℝ) / 8 + 3 := by
  have := Finset.card_le_card (t := Finset.range ((B₁ + 6) / 2)) fun i
      (hi : i ∈ (Finset.range (boxScale B₁)).filter fun i => c < weightedBoxProfile B₁ μ i) => by
    have : (i : ℝ) < (boxScale B₁ : ℝ) / 8 + 2 := by
      by_contra! h
      linarith [(Finset.mem_filter.1 hi).2, box_profile_eq_zero_of_index_ge hμ h]
    simp [boxScale] at this ⊢
    have : 2 * i < B₁ + 5 := by exact_mod_cast (by linarith : (2 * i : ℝ) < B₁ + 5)
    omega
  have h2 := (Nat.cast_le (α := ℝ)).2 (max_le (by omega) (this.trans_eq (Finset.card_range _)) :
    exists_level_extension_gadget B₁ c μ ≤ (B₁ + 6) / 2) |>.trans Nat.cast_div_le
  simp only [boxScale, exists_level_extension_gadget]
  grind

theorem mul_quartic_kernel_eq_one_sub_pow (y : ℝ) : y * quarticSmoothingKernel y = 1 - (max (1 - y) 0) ^ 4 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · rw [quarticSmoothingKernel, mul_div_assoc']
    simp_all

theorem quartic_smoothing_kernel_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ quarticSmoothingKernel y :=
  div_nonneg (by bound) hy.le

theorem quartic_smoothing_kernel_le_four {y : ℝ} (hy : 0 < y) : quarticSmoothingKernel y ≤ 4 := by
  rw [quarticSmoothingKernel, div_le_iff₀ hy]
  rcases le_or_gt 1 y with h | h
  · rw [max_eq_right (by linarith)]
    linarith
  · rw [max_eq_left (by linarith)]
    nlinarith [sq_nonneg y]

theorem monotone_mul_quartic_kernel : Monotone fun y : ℝ => y * quarticSmoothingKernel y := by
  intro a b hab
  simp only [mul_quartic_kernel_eq_one_sub_pow]
  bound

end ShuktaAnalysis.StepBoxUnion
end
end

@[expose] public section

noncomputable section
namespace ShuktaAnalysis.DepthRiemannSums

open ShuktaAnalysis.StepBoxUnion MeasureTheory Set

theorem twelve_le_box_scale {B₁ : ℕ} (hB₁ : 2 ≤ B₁) : (12 : ℝ) ≤ boxScale B₁ := by
  have : (2 : ℝ) ≤ B₁ := by simp_all
  simp [boxScale]
  grind

theorem profile_height_bound_pos {B₁ : ℕ} (hB₁ : 2 ≤ B₁) : 0 < profileHeightBound B₁ := by
  have := Real.log_pos (by linarith [twelve_le_box_scale hB₁] : (1 : ℝ) < boxScale B₁)
  unfold profileHeightBound
  linarith

/-- The right and left endpoint sums on a uniform grid bound the integral of an antitone function. -/
theorem riemann_sum_bounds_of_antitone {f : ℝ → ℝ} (hf : Antitone f) {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    h * ∑ a ∈ Finset.Icc 1 n, f (a * h) ≤ ∫ c in (0 : ℝ)..n * h, f c ∧
      ∫ c in (0 : ℝ)..n * h, f c ≤ h * ∑ a ∈ Finset.Icc 1 n, f (a * h) + h * (f 0 - f (n * h)) := by
  have hI : ∀ a b, IntervalIntegrable f volume a b := fun a b => hf.intervalIntegrable
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hI _ _)
      fun c (hc : c ∈ Icc (n * h) (n * h + h)) => hf hc.2
    have h2 := intervalIntegral.integral_mono_on (by linarith) (hI _ _) intervalIntegrable_const
      fun c (hc : c ∈ Icc (n * h) (n * h + h)) => hf hc.1
    rw [Finset.sum_Icc_succ_top (by omega), show ((n + 1 : ℕ) : ℝ) * h = n * h + h by grind,
      ← intervalIntegral.integral_add_adjacent_intervals (b := n * h) (hI _ _) (hI _ _)]
    simp at h1 h2
    grind

end ShuktaAnalysis.DepthRiemannSums
end
end

@[expose] public section

noncomputable section
namespace ShuktaAnalysis.StepBoxUnion

open ShuktaAnalysis.AdjacentProfileAveraging MeasureTheory Set ShuktaAnalysis.DepthRiemannSums
open scoped ENNReal

/-- The threshold at a grid index is the corresponding uniform subdivision point of the profile height interval. -/
def depthGridThreshold (B₁ A a : ℕ) : ℝ := a * profileHeightBound B₁ / A

/-- The normalized Riemann sum of continuous depths approximates the scaled quartic smoothing kernel with explicit mesh and tail errors. -/
theorem depth_sum_approx_quartic_kernel {B₁ A : ℕ} (hB₁ : 2 ≤ B₁) (hA : 0 < A) {μ : ℝ} (hμ : 0 < μ) :
    |profileHeightBound B₁ / A * ∑ a ∈ Finset.Icc 1 A, depth (boxScale B₁) (depthGridThreshold B₁ A a) μ / μ -
        boxScale B₁ / 96 * quarticSmoothingKernel μ| ≤
      (1 + boxScale B₁ * profileHeightBound B₁ / A) * min 1 (1 / μ) := by
  have h12 := twelve_le_box_scale hB₁
  have hm : (0 : ℝ) < boxScale B₁ := by linarith
  have hΩ := profile_height_bound_pos hB₁
  have hint := integrable_on_depth_ioi hm hμ
  have hh : 0 ≤ profileHeightBound B₁ / A := by positivity
  obtain ⟨h1, h2⟩ := riemann_sum_bounds_of_antitone (depth_antitone_threshold hm μ) hh A
  rw [show (A : ℝ) * (profileHeightBound B₁ / A) = profileHeightBound B₁ by field_simp,
    intervalIntegral.integral_of_le hΩ.le] at h1 h2
  simp [mul_div_assoc', ← depthGridThreshold.eq_1] at h1 h2
  have hsplit := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hΩ.le))
  rw [Ioc_union_Ioi_eq_Ioi hΩ.le, integral_depth_eq_quartic hm hμ] at hsplit
  have hF0 := mul_le_mul_of_nonneg_left (depth_le_scaled_min_div_eight (c := 0) hm hμ) hh
  have hFA : 0 ≤ depth (boxScale B₁) (profileHeightBound B₁) μ := ENNReal.toReal_nonneg
  have hT := integral_depth_tail_le_min (Ω := profileHeightBound B₁) (by linarith : (1 : ℝ) ≤ boxScale B₁) hμ
    (by grind [profileHeightBound])
  have hT0 : 0 ≤ ∫ c in Ioi (profileHeightBound B₁), depth (boxScale B₁) c μ :=
    setIntegral_nonneg measurableSet_Ioi fun c _ => ENNReal.toReal_nonneg
  rw [← Finset.sum_div, quarticSmoothingKernel, mul_div_assoc', mul_div_assoc',
    div_sub_div_same, abs_div, abs_of_pos hμ, show min 1 (1 / μ) = min μ 1 / μ by
      rw [← min_div_div_right hμ.le, div_self hμ.ne'], ← mul_div_assoc, div_le_div_iff_of_pos_right hμ, abs_le,
    mul_div_assoc (boxScale B₁ : ℝ)]
  constructor <;> linarith [mul_nonneg (mul_nonneg hm.le hh) (le_min hμ.le zero_le_one), mul_nonneg hh hFA]

/-- The weighted sum of padded discrete counts approximates the scaled quartic smoothing kernel with error bounded by seven profile heights plus one. -/
theorem padded_count_sum_approx_quartic_kernel {B₁ A : ℕ} (hB₁ : 2 ≤ B₁) (hA : boxScale B₁ ≤ A) {μ : ℝ}
    (hμ : 0 < μ) :
    |profileHeightBound B₁ / A * ∑ a ∈ Finset.Icc 1 A, (exists_level_extension_gadget B₁ (depthGridThreshold B₁ A a) μ : ℝ) -
        boxScale B₁ / 96 * quarticSmoothingKernel μ| ≤ 7 * profileHeightBound B₁ + 1 := by
  have hm := twelve_le_box_scale hB₁
  have hA'' : (boxScale B₁ : ℝ) ≤ A := by simp_all
  have hA' : (0 : ℝ) < A := by linarith
  have hΩ := profile_height_bound_pos hB₁
  have key := depth_sum_approx_quartic_kernel hB₁ (by exact_mod_cast hA') hμ
  have hs : ∀ c ≥ 0, depth (boxScale B₁) c μ / μ ≤ exists_level_extension_gadget B₁ c μ ∧
      (exists_level_extension_gadget B₁ c μ : ℝ) ≤ depth (boxScale B₁) c μ / μ + 6 := fun c hc => by
    have := depth_le_mul_padded_count hB₁ hc hμ
    have := mul_padded_count_le_depth_add_six hB₁ hc hμ
    constructor
    · rw [div_le_iff₀ hμ]
      linarith
    · rw [div_add' _ _ _ hμ.ne', le_div_iff₀ hμ]
      linarith
  have hd : ∀ a, 0 ≤ depthGridThreshold B₁ A a := fun a => by unfold depthGridThreshold
                                                              positivity
  have hs1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a (_ : a ∈ Finset.Icc 1 A) => (hs _ (hd a)).1)
    (by positivity : 0 ≤ profileHeightBound B₁ / A)
  have hs2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.Icc 1 A) => (hs _ (hd a)).2
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hs2
  have := mul_le_mul_of_nonneg_left hs2 (by positivity : 0 ≤ profileHeightBound B₁ / A)
  rw [mul_add, show profileHeightBound B₁ / A * (A * 6) = 6 * profileHeightBound B₁ by field_simp] at this
  have : (boxScale B₁ : ℝ) * profileHeightBound B₁ / A ≤ profileHeightBound B₁ := by rw [div_le_iff₀ hA']
                                                                                     nlinarith
  have : (1 + (boxScale B₁ : ℝ) * profileHeightBound B₁ / A) * min 1 (1 / μ) ≤ 1 + profileHeightBound B₁ := by
    nlinarith [min_le_left 1 (1 / μ), le_min zero_le_one (by positivity : (0 : ℝ) ≤ 1 / μ)]
  grind

end ShuktaAnalysis.StepBoxUnion
end
end

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ShuktaAnalysis

def basePoint (A α : ℕ) (x : ℝ) : ℝ := min 1 (max (A * x - α) 0)

private theorem sum_unit_ramp (n : ℕ) (y : ℝ) : ∑ α ∈ Finset.range n, min 1 (max (y - α) 0) = min (n : ℝ) (max y 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    grind

/-- Shows that the A linear ramp slices sum identically to A * x on [0, 1]. -/
theorem sum_ramp_slice_eq_mul (A : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ α ∈ Finset.range A, basePoint A α x = A * x := by
  simp [basePoint, sum_unit_ramp, max_eq_left (mul_nonneg A.cast_nonneg hx.1),
  min_eq_right (mul_le_of_le_one_right A.cast_nonneg hx.2)]

theorem ramp_slice_add_complement {A α : ℕ} (hα : α < A) (x : ℝ) :
    basePoint A α x + basePoint A (A - 1 - α) (1 - x) = 1 := by
  unfold basePoint
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  grind

theorem step_indicator_le_ramp_slice (A α : ℕ) (x : ℝ) :
    (if (α : ℝ) + 1 ≤ A * x then (1 : ℝ) else 0) ≤ basePoint A α x := by
  unfold basePoint
  grind

private theorem sum_unit_ramp_sub_step (n : ℕ) (y : ℝ) :
    ∑ α ∈ Finset.range n, (min 1 (max (y - α) 0) - if (α : ℝ) + 1 ≤ y then 1 else 0) ≤
      if 0 < y then if y < n then 1 else 0 else 0 := by
  induction n with
  | zero => positivity
  | succ n ih =>
    rw [Finset.sum_range_succ]
    grind

/-- Bounds the total excess of ramp slices over step indicators by 1 on (0, 1) and 0 at endpoints. -/
theorem sum_ramp_slice_sub_step_le_interior (A : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ α ∈ Finset.range A, (basePoint A α x - if (α : ℝ) + 1 ≤ A * x then 1 else 0) ≤
      if 0 < x ∧ x < 1 then 1 else 0 := by
  refine (sum_unit_ramp_sub_step A (A * x)).trans ?_
  split_ifs <;> norm_num
  exact ‹¬(0 < x ∧ x < 1)› ⟨by nlinarith, by nlinarith⟩

end ShuktaAnalysis
end
end

@[expose] public section

noncomputable section
namespace ShuktaAnalysis

/-- Characterizes a localized, Lipschitz, nonnegative bump kernel used to form smooth tiled windows. -/
structure IsTiledWindowKernel (η : ℝ) (e : ℝ → ℝ) : Prop where
  supp : ∀ x, e x ≠ 0 → x ∈ Set.Ioo (1 - η / 4) (1 + η / 2)
  nonneg : ∀ x, 0 ≤ e x
  val_le_half : ∀ x, e x ≤ 1 / 2
  nonexpansive : ∀ x y, |e x - e y| ≤ (2 / η + 1) * |x - y|
  low : ∀ x ∈ Set.Icc (1 - η / 8) (1 + η / 8), 1 / 8 ≤ e x

/-- Samples a bump kernel e at the exponential grid point exp(r * h). -/
def expGridKernelSample (e : ℝ → ℝ) (h : ℝ) (r : ℤ) : ℝ := e (Real.exp (r * h))

/-- Returns the integer support radius ceil(eta / h) of the tiled-window kernel on the log grid. -/
def kernelSupportRadius (η h : ℝ) : ℕ := ⌈η / h⌉₊

/-- Computes the normalization sum of exponential-grid kernel samples over the support radius. -/
def kernelGridNorm (e : ℝ → ℝ) (η h : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc (-(kernelSupportRadius η h : ℤ)) (kernelSupportRadius η h), expGridKernelSample e h r

/-- Defines the normalized discrete convolution of the kernel samples over the integer interval [j1, j2). -/
def discreteTiledWindow (e : ℝ → ℝ) (η h : ℝ) (j₁ j₂ t : ℤ) : ℝ :=
  (∑ j ∈ Finset.Ico j₁ j₂, expGridKernelSample e h (t - j)) / kernelGridNorm e η h

/-- Evaluates the continuous piecewise-constant tiled window function on the positive real line. -/
def tiledWindowProfile (e : ℝ → ℝ) (η h β : ℝ) (j₁ j₂ : ℤ) (μ : ℝ) : ℝ :=
  if 0 < μ then discreteTiledWindow e η h j₁ j₂ ⌊Real.log (μ / β) / h⌋ else 0

/-- Defines the explicit asymmetric tent bump function supported on (1 - eta/4, 1 + eta/2). -/
def asymmetricTentBump (η x : ℝ) : ℝ := max 0 (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) / η

end ShuktaAnalysis
end
end

section
@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ShuktaAnalysis

variable {e : ℝ → ℝ} {η h : ℝ}

namespace TiledWindowIntegral

theorem measurable_tiled_window_profile (β : ℝ) (j₁ j₂ : ℤ) : Measurable (tiledWindowProfile e η h β j₁ j₂) := by
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  fun_prop

end TiledWindowIntegral

theorem grid_kernel_sample_eq_zero_of_gt (he : IsTiledWindowKernel η e) (hη : 0 < η) (hContEps : η ≤ 1 / 5) (hh : 0 < h) {r : ℤ}
    (hr : (kernelSupportRadius η h : ℤ) < |r|) : expGridKernelSample e h r = 0 := by
  by_contra hs
  have hs := he.supp _ hs
  have hρ : η / h ≤ (kernelSupportRadius η h : ℝ) := Nat.le_ceil _
  rcases lt_abs.mp hr with h0 | h0
  · have : η < r * h := by rw [← div_lt_iff₀ hh]
                           exact hρ.trans_lt (by exact_mod_cast h0)
    linarith [hs.2, Real.add_one_le_exp (r * h)]
  · have : η < -r * h := by rw [← div_lt_iff₀ hh]
                            exact hρ.trans_lt (by exact_mod_cast h0)
    have h2 := Real.exp_add (r * h) (-r * h)
    rw [← add_mul, add_neg_cancel, zero_mul, Real.exp_zero] at h2
    nlinarith [hs.1, Real.add_one_le_exp (-r * h)]

theorem eta_div_fifty_le_kernel_norm (he : IsTiledWindowKernel η e) (hη : 0 < η) (hContEps : η ≤ 1 / 5) (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) :
    η / (50 * h) ≤ kernelGridNorm e η h := by
  set M := ⌊η / (9 * h)⌋₊ with hM
  have hX : 500 ≤ η / h := by rw [le_div_iff₀ hh]
                              nlinarith
  have hArithmeticRewrite : η / (9 * h) = η / h / 9 := by field_simp
  have hRoutedLoadUpper : (M : ℝ) * h ≤ η / 9 := by
    have := Nat.floor_le (show 0 ≤ η / (9 * h) by positivity)
    calc (M : ℝ) * h ≤ η / (9 * h) * h := by gcongr
      _ = η / 9 := by field_simp
  have hNinthRadiusLtSucc : η / h / 9 < (M : ℝ) + 1 := by rw [← hArithmeticRewrite, hM]
                                                          bound
  have hCoreRadiusLeSupport : M ≤ kernelSupportRadius η h := by
    refine (Nat.floor_le_floor ?_).trans (Nat.floor_le_ceil _)
    linarith
  have hcard : ((Finset.Icc (-(M : ℤ)) M).card : ℝ) = 2 * M + 1 := by
    rw [Int.card_Icc]
    have : (M + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
    rw [this]
    push_cast
    ring
  calc η / (50 * h) = η / h / 50 := by field_simp
    _ ≤ (2 * M + 1) * (1 / 8) := by nlinarith
    _ = ((Finset.Icc (-(M : ℤ)) M).card : ℝ) * (1 / 8) := by rw [hcard]
    _ ≤ ∑ r ∈ Finset.Icc (-(M : ℤ)) M, expGridKernelSample e h r := by
        rw [← nsmul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ (by
    intro r hr
    simp only [Finset.mem_Icc] at hr
    have hr' : |(r : ℝ)| ≤ M := by
      rw [abs_le]
      constructor <;> [exact_mod_cast (show -(M : ℤ) ≤ r from hr.1); exact_mod_cast hr.2]
    have hGridStepBound : |(r : ℝ) * h| ≤ η / 9 := by
      rw [abs_mul, abs_of_pos hh]
      exact (mul_le_mul_of_nonneg_right hr' hh.le).trans hRoutedLoadUpper
    rw [abs_le] at hGridStepBound
    apply he.low
    constructor
    · linarith [Real.add_one_le_exp ((r : ℝ) * h)]
    · have h1 : Real.exp ((r : ℝ) * h) ≤ Real.exp (η / 9) := Real.exp_le_exp.mpr hGridStepBound.2
      have h2 : Real.exp (η / 9) < 1 / (1 - η / 9) :=
        Real.exp_bound_div_one_sub_of_interval' (by positivity) (by linarith)
      have h3 : 1 / (1 - η / 9) ≤ 1 + η / 8 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      linarith)
    _ ≤ kernelGridNorm e η h :=
        Finset.sum_le_sum_of_subset_of_nonneg (by
    intro r hr
    simp only [Finset.mem_Icc] at hr ⊢
    omega) fun _ _ _ => he.nonneg _

theorem discrete_window_eq_filter_sum_c2 (he : IsTiledWindowKernel η e) (hη : 0 < η) (hContEps : η ≤ 1 / 5) (hh : 0 < h) (j₁ j₂ t : ℤ) :
    discreteTiledWindow e η h j₁ j₂ t = (∑ r ∈ (Finset.Ioc (t - j₂) (t - j₁)).filter
      (fun r => -(kernelSupportRadius η h : ℤ) ≤ r ∧ r ≤ kernelSupportRadius η h), expGridKernelSample e h r) / kernelGridNorm e η h := by
  rw [discreteTiledWindow, Finset.sum_filter]
  congr 1
  apply Finset.sum_nbij' (t - ·) (t - ·) <;> intro j hj <;> simp only [Finset.mem_Ico, Finset.mem_Ioc, sub_sub_cancel] at hj ⊢ <;> try omega
  split_ifs
  · rfl
  · first
    | (rw [grid_kernel_sample_eq_zero_of_gt he hη hContEps hh]
       grind)
    | exact grid_kernel_sample_eq_zero_of_gt he hη hContEps hh (by rw [lt_abs]
                                                                   omega)

theorem discrete_window_add_adjacent {j₁ j₂ j₃ : ℤ} (h₁₂ : j₁ ≤ j₂) (h₂₃ : j₂ ≤ j₃) (t : ℤ) :
    discreteTiledWindow e η h j₁ j₂ t + discreteTiledWindow e η h j₂ j₃ t = discreteTiledWindow e η h j₁ j₃ t := by
  unfold discreteTiledWindow
  rw [← add_div, ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive j₁ j₂ j₃), Finset.Ico_union_Ico_eq_Ico h₁₂ h₂₃]

theorem discrete_window_mem_Icc (he : IsTiledWindowKernel η e) (hη : 0 < η) (hContEps : η ≤ 1 / 5) (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100)
    (j₁ j₂ t : ℤ) : discreteTiledWindow e η h j₁ j₂ t ∈ Set.Icc 0 1 := by
  have hS := lt_of_lt_of_le (by positivity) (eta_div_fifty_le_kernel_norm he hη hContEps hh hh')
  rw [discrete_window_eq_filter_sum_c2 he hη hContEps hh]
  exact ⟨div_nonneg (Finset.sum_nonneg fun _ _ => he.nonneg _) hS.le, (div_le_one hS).2
    (Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => Finset.mem_Icc.2 (Finset.mem_filter.1 hr).2) fun _ _ _ => he.nonneg _)⟩

theorem discrete_window_eq_zero_outside (he : IsTiledWindowKernel η e) (hη : 0 < η) (hContEps : η ≤ 1 / 5) (hh : 0 < h) {j₁ j₂ t : ℤ}
    (ht : t ∉ Set.Ico (j₁ - kernelSupportRadius η h) (j₂ + kernelSupportRadius η h)) : discreteTiledWindow e η h j₁ j₂ t = 0 := by
  rw [discrete_window_eq_filter_sum_c2 he hη hContEps hh, Finset.sum_eq_zero, zero_div]
  grind

/-- Shows that the discrete tiled window equals 1 throughout the interior plateau. -/
theorem discrete_window_eq_one_on_core (he : IsTiledWindowKernel η e) (hη : 0 < η) (hContEps : η ≤ 1 / 5) (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100)
    {j₁ j₂ t : ℤ} (ht : t ∈ Set.Ico (j₁ + kernelSupportRadius η h) (j₂ - kernelSupportRadius η h)) :
    discreteTiledWindow e η h j₁ j₂ t = 1 := by
  rw [discrete_window_eq_filter_sum_c2 he hη hContEps hh, div_eq_one_iff_eq
    (lt_of_lt_of_le (by positivity) (eta_div_fifty_le_kernel_norm he hη hContEps hh hh')).ne', kernelGridNorm]
  congr 1
  grind

/-- Shows that the discrete tiled window is monotone on the left transition region. -/
theorem discrete_window_monotoneOn (he : IsTiledWindowKernel η e) (hη : 0 < η) (hContEps : η ≤ 1 / 5) (hh : 0 < h) (j₁ j₂ : ℤ) :
    MonotoneOn (discreteTiledWindow e η h j₁ j₂) (Set.Iic (j₂ - kernelSupportRadius η h - 1)) := by
  intro t _ t' ht' htt'
  simp [discrete_window_eq_filter_sum_c2 he hη hContEps hh]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => by
    grind) fun _ _ _ => he.nonneg _)
    (Finset.sum_nonneg fun _ _ => he.nonneg _)

/-- Shows that the discrete tiled window is antitone on the right transition region. -/
theorem discrete_window_antitoneOn (he : IsTiledWindowKernel η e) (hη : 0 < η) (hContEps : η ≤ 1 / 5) (hh : 0 < h) (j₁ j₂ : ℤ) :
    AntitoneOn (discreteTiledWindow e η h j₁ j₂) (Set.Ici (j₁ + kernelSupportRadius η h)) := by
  intro t ht t' _ htt'
  simp [discrete_window_eq_filter_sum_c2 he hη hContEps hh]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => by
    grind) fun _ _ _ => he.nonneg _)
    (Finset.sum_nonneg fun _ _ => he.nonneg _)

theorem kernel_diff_le_c2 (he : IsTiledWindowKernel η e) (hη : 0 < η) (hContEps : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) (hyx : x ≤ y * Real.exp h) :
    |e x - e y| ≤ 5 * h / η * (Set.Icc (19 / 20 : ℝ) (6 / 5)).indicator 1 x := by
  have h1 : h ≤ 1 / 2500 := by nlinarith
  have h2 := (abs_le.1 (Real.abs_exp_sub_one_le (x := h) (by grind))).2
  rw [abs_of_pos hh] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hy.le
  by_cases hs : e x = 0 ∧ e y = 0
  · rw [hs.1, hs.2, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  obtain ⟨H1, H2, H3⟩ : 19 / 20 ≤ x ∧ x ≤ 6 / 5 ∧ y ≤ 11 / 10 := by
    rcases not_and_or.1 hs with hs | hs <;> have := he.supp _ hs <;> simp only [Set.mem_Ioo] at this <;>
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  refine (he.nonexpansive x y).trans ?_
  rw [Set.indicator_of_mem (Set.mem_Icc.2 ⟨H1, H2⟩), Pi.one_apply, mul_one, abs_of_nonneg (sub_nonneg.2 hxy), div_add_one hη.ne',
    div_mul_eq_mul_div, div_le_div_iff_of_pos_right hη]
  nlinarith

theorem abs_kernel_sub_grid_sample_le (he : IsTiledWindowKernel η e) (hη : 0 < η) (hContEps : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β μ : ℝ} (hβ : 0 < β) {t j : ℤ}
    (hμ : μ ∈ Set.Icc (β * Real.exp (t * h)) (β * Real.exp ((t + 1) * h))) :
    |e (μ / (β * Real.exp (j * h))) - expGridKernelSample e h (t - j)| ≤ 5 * h / η := by
  have hc : 0 < β * Real.exp (j * h) := by positivity
  refine (kernel_diff_le_c2 he hη hContEps hh hh' (Real.exp_pos (((t - j : ℤ) : ℝ) * h)) ((le_div_iff₀ hc).2
    (Eq.trans_le ?_ hμ.1)) ((div_le_iff₀ hc).2 (hμ.2.trans_eq ?_))).trans
    (mul_le_of_le_one_right (by positivity) (Set.indicator_le_self' (fun _ _ => zero_le_one) _))
  · rw [mul_left_comm, ← Real.exp_add]
    grind
  · rw [← Real.exp_add, mul_left_comm, ← Real.exp_add]
    grind

theorem sum_exp_Ico_le_div_c2 (hh : 0 < h) (j₁ j₂ : ℤ) :
    ∑ j ∈ Finset.Ico j₁ j₂, Real.exp (j * h) ≤ Real.exp (j₂ * h) / h := by
  rcases le_or_gt j₂ j₁ with hj | hj
  · rw [Finset.Ico_eq_empty_of_le hj, Finset.sum_empty]
    positivity
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j₂ = j₁ + n := ⟨(j₂ - j₁).toNat, by omega⟩
  have hP : ∀ i : ℕ, Real.exp (((j₁ + (i : ℤ) : ℤ) : ℝ) * h) = Real.exp (j₁ * h) * Real.exp h ^ i := fun i => by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    aesop
  have hI : Finset.Ico j₁ (j₁ + n) = (Finset.range n).image fun i : ℕ => j₁ + (i : ℤ) := by
    ext j
    simp 
    exact ⟨fun h => ⟨(j - j₁).toNat, by omega, by omega⟩, by omega⟩
  have hr : 1 + h ≤ Real.exp h := by linarith [Real.add_one_le_exp h]
  rw [hI, Finset.sum_image (fun a _ b _ hab => by simp_all)]
  simp_rw [hP, ← Finset.mul_sum]
  rw [geom_sum_eq (by linarith), mul_div_assoc]
  bound

theorem sum_exp_div_kernel_grid_norm_le (he : IsTiledWindowKernel η e) (hη : 0 < η) (hContEps : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β : ℝ} (hβ : 0 < β) (j₁ j₂ : ℤ) :
    ∑ j ∈ Finset.Ico j₁ j₂, β * Real.exp (j * h) / kernelGridNorm e η h ≤
      100 * (β * Real.exp ((j₂ + kernelSupportRadius η h) * h)) / η := by
  rw [← Finset.sum_div, ← Finset.mul_sum]
  calc (β * ∑ j ∈ Finset.Ico j₁ j₂, Real.exp (j * h)) / kernelGridNorm e η h
      ≤ β * (Real.exp (j₂ * h) / h) / (η / (50 * h)) := div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (sum_exp_Ico_le_div_c2 hh j₁ j₂) hβ.le) (by positivity)
        (eta_div_fifty_le_kernel_norm he hη hContEps hh hh')
    _ = 50 * (β * Real.exp (j₂ * h)) / η := by field_simp
    _ ≤ _ := by bound

/-- Bounds the sum of rescaled kernel integrals by the tiled window integral plus the grid error. -/
theorem sum_scaled_kernel_le_tiled_window (he : IsTiledWindowKernel η e) (hη : 0 < η) (hContEps : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β : ℝ} (hβ : 0 < β) (j₁ j₂ : ℤ) :
    ∑ j ∈ Finset.Ico j₁ j₂, β * Real.exp (j * h) * (∫ x, e x) / kernelGridNorm e η h ≤
      (∫ μ, tiledWindowProfile e η h β j₁ j₂ μ) + 500 * (β * Real.exp ((j₂ + kernelSupportRadius η h) * h)) * h / η ^ 2 := by
  have hS0 := lt_of_lt_of_le (by positivity) (eta_div_fifty_le_kernel_norm he hη hContEps hh hh')
  have hsum := sum_exp_div_kernel_grid_norm_le he hη hContEps hh hh' hβ j₁ j₂
  set S := kernelGridNorm e η h with hSdef
  have hc0 : ∀ j : ℤ, 0 < β * Real.exp (j * h) := by bound
  have hG : ∀ g : ℝ → ℝ, Integrable g → Integrable (fun μ => ∑ j ∈ Finset.Ico j₁ j₂, g (μ / (β * Real.exp (j * h))) / S) ∧
      ∫ μ, ∑ j ∈ Finset.Ico j₁ j₂, g (μ / (β * Real.exp (j * h))) / S = ∑ j ∈ Finset.Ico j₁ j₂, β * Real.exp (j * h) * (∫ x, g x) / S :=
    fun g hg => ⟨integrable_finset_sum _ fun j _ => (hg.comp_div (hc0 j).ne').div_const S, by
      rw [integral_finset_sum _ fun j _ => (hg.comp_div (hc0 j).ne').div_const S]
      exact Finset.sum_congr rfl fun j _ => by rw [integral_div, Measure.integral_comp_div, abs_of_pos (hc0 j), smul_eq_mul]⟩
  obtain ⟨hFi, hF⟩ := hG e ((LipschitzWith.of_dist_le' (f := e) he.nonexpansive).continuous.integrable_of_hasCompactSupport
    (.intro isCompact_Icc fun x hx => not_not.1 fun h => hx (Set.Ioo_subset_Icc_self (he.supp x h))))
  have hI : Integrable ((Set.Icc (19 / 20 : ℝ) (6 / 5)).indicator (1 : ℝ → ℝ)) :=
    continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
  obtain ⟨hEi, hE⟩ := hG _ (hI.const_mul (5 * h / η))
  have hP : ∀ μ, |∑ j ∈ Finset.Ico j₁ j₂, e (μ / (β * Real.exp (j * h))) / S - tiledWindowProfile e η h β j₁ j₂ μ| ≤
      ∑ j ∈ Finset.Ico j₁ j₂, 5 * h / η * (Set.Icc (19 / 20 : ℝ) (6 / 5)).indicator 1 (μ / (β * Real.exp (j * h))) / S := by
    intro μ
    by_cases hμ : 0 < μ
    · have h1 := (le_div_iff₀ hh).1 (Int.floor_le (Real.log (μ / β) / h))
      have h2 := (div_lt_iff₀ hh).1 (Int.lt_floor_add_one (Real.log (μ / β) / h))
      simp [tiledWindowProfile, if_pos hμ, discreteTiledWindow, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [← sub_div, abs_div, abs_of_pos hS0, expGridKernelSample, show μ / (β * Real.exp (j * h)) =
        Real.exp (Real.log (μ / β) - j * h) by rw [Real.exp_sub, Real.exp_log (div_pos hμ hβ), div_div]]
      exact div_le_div_of_nonneg_right (kernel_diff_le_c2 he hη hContEps hh hh' (Real.exp_pos _)
        (Real.exp_le_exp.2 (by grind)) (by rw [← Real.exp_add]
                                           exact Real.exp_le_exp.2 (by grind))) hS0.le
    · have : ∀ j : ℤ, e (μ / (β * Real.exp (j * h))) = 0 := fun j => not_not.1 fun hc => by
        linarith [(he.supp _ hc).1, div_nonpos_of_nonpos_of_nonneg (not_lt.1 hμ) (hc0 j).le]
      simp [tiledWindowProfile, if_neg hμ, this, zero_div, sub_zero, abs_zero]
      exact Finset.sum_nonneg fun j _ => div_nonneg (mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) hS0.le
  have hPi := (hFi.norm.add hEi).mono'
    (TiledWindowIntegral.measurable_tiled_window_profile β j₁ j₂).aestronglyMeasurable
    (.of_forall fun μ => by
      have := (abs_sub_abs_le_abs_sub _ _).trans ((abs_sub_comm _ _).trans_le (hP μ))
      simp at this ⊢
      linarith)
  rw [← hF]
  refine (integral_mono hFi (hPi.add hEi) fun μ => by simp 
                                                      linarith [(abs_le.1 (hP μ)).2]).trans ?_
  rw [integral_add' hPi hEi, hE, integral_const_mul, integral_indicator_one measurableSet_Icc, Real.volume_real_Icc_of_le (by norm_num)]
  gcongr
  calc ∑ j ∈ Finset.Ico j₁ j₂, β * Real.exp (j * h) * (5 * h / η * (6 / 5 - 19 / 20)) / S
      = 5 / 4 * h / η * ∑ j ∈ Finset.Ico j₁ j₂, β * Real.exp (j * h) / S := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ 5 / 4 * h / η * (100 * (β * Real.exp ((j₂ + kernelSupportRadius η h) * h)) / η) := by gcongr
    _ = 125 * (β * Real.exp ((j₂ + kernelSupportRadius η h) * h)) * h / η ^ 2 := by ring
    _ ≤ _ := by bound

end ShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis

/-- Bounds the normalized step-degree overhead term by l * L^40 in the rational prime-window regime. -/
theorem step_degree_overhead_le {S L l a lq k R : ℝ} (hS : 100 ≤ S) (hL : 2 ≤ L) (hDualCompSum : L ^ 40 ≤ S) (hl : S ^ 60 ≤ l)
    (hLogLLeL : Real.log l ≤ L) (ha0 : 0 ≤ a) (ha : a ≤ 4 * S ^ (-(1 / 2) : ℝ)) (hScalarSignOrAnnihilation : 0 ≤ lq)
    (hq : lq ≤ S ^ (1 / 4 : ℝ)) (three_le_node_count : 3 ≤ k) (hEncodedKeyBoundOrFormula : k ≤ L ^ 2) (hR1 : 1 ≤ R) (hR : R ≤ 100 * l * L ^ 2 + 4) :
    (lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) + 2000 * k ^ 3 * R ^ 2 * Real.log (4 * k ^ 2 * R)) /
      (k * l) ≤ l * L ^ 40 := by
  have hSl : S ≤ l := (le_self_pow₀ (by linarith) (by norm_num)).trans hl
  have hl0 : 0 < l := by linarith
  have hL0 : 0 < L := by linarith
  have hk0 : 0 < k := by linarith
  have hR0 : 0 < R := by linarith
  have ha4 : a ≤ 4 := by
    nlinarith [Real.rpow_le_one_of_one_le_of_nonpos (by linarith : (1 : ℝ) ≤ S) (by norm_num : (-(1 / 2) : ℝ) ≤ 0)]
  have hN : lq * (l * a + 4) ≤ 8 * l := by
    have : S ^ (1 / 4 : ℝ) * S ^ (-(1 / 2) : ℝ) ≤ 1 := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    nlinarith [mul_le_mul hq ha ha0 (Real.rpow_nonneg (by linarith) _),
      Real.rpow_le_self_of_one_le (by linarith : (1 : ℝ) ≤ S) (by norm_num : (1 / 4 : ℝ) ≤ 1)]
  have hk2 : k ^ 2 ≤ L ^ 4 := by nlinarith
  have hR' : R ≤ 104 * l * L ^ 2 := by
    nlinarith
  have hX : 4 * k ^ 2 * R ≤ l ^ 2 := by
    have : (416 : ℝ) ≤ L ^ 34 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 34)
    have : 416 * L ^ 6 ≤ l := by nlinarith
    nlinarith
  have hlog : Real.log (4 * k ^ 2 * R) ≤ 2 * L := by
    have := Real.log_le_log (by positivity) hX
    rw [Real.log_pow, Nat.cast_ofNat] at this
    linarith
  have : 0 ≤ Real.log (4 * k ^ 2 * R) := by bound
  have h31 : (43264960 : ℝ) ≤ L ^ 31 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 31)
  have hL9 : k ≤ L ^ 9 := hEncodedKeyBoundOrFormula.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ 20 * k ^ 2 * (8 * l) * (6 * l) + k * L ^ 4 * (104 * l * L ^ 2) ^ 2 * (2000 * (2 * L)) := by
        gcongr ?_ + ?_
        · rw [show lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) =
            20 * k ^ 2 * (lq * (l * a + 4)) * (l + l * a + 4) by ring]
          gcongr
          nlinarith
        · rw [show 2000 * k ^ 3 * R ^ 2 * Real.log (4 * k ^ 2 * R) =
            k * k ^ 2 * R ^ 2 * (2000 * Real.log (4 * k ^ 2 * R)) by ring]
          gcongr
    _ ≤ l * L ^ 40 * (k * l) := by
        nlinarith [mul_le_mul_of_nonneg_left h31 (by positivity : (0 : ℝ) ≤ k * l ^ 2 * L ^ 9),
          mul_le_mul_of_nonneg_left hL9 (by positivity : (0 : ℝ) ≤ k * l ^ 2)]

/-- Derives five numeric parameter bounds needed for the local prime-fiber step estimate. -/
theorem prime_step_parameter_bounds {S L l P k : ℝ} (hS : 100 ≤ S) (hL : 2 ≤ L) (hDualCompSum : L ^ 40 ≤ S) (hl : S ^ 60 ≤ l)
    (hPrimeLowerByL : l ^ 2 ≤ P) (hDigitLogNonneg : Real.log P ≤ L) (three_le_node_count : 3 ≤ k) (hEncodedKeyBoundOrFormula : k ≤ L ^ 2) :
    k ≤ P ∧ 2 * l < P ∧ 4 * k * l * √(Real.log P) / P ≤ 1 ∧ 4 / l ≤ (S ^ 2)⁻¹ ∧ 100 * L ^ 2 + 6 ≤ S ^ 7 := by
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h2 : L ^ 2 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hDualCompSum
  have h3 : L ^ 3 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hDualCompSum
  have hSl : S ≤ l := (le_self_pow₀ hS1 (by norm_num)).trans hl
  have hl4 : 4 * S ^ 2 ≤ l := by
    nlinarith [pow_le_pow_right₀ hS1 (show 1 ≤ 58 by norm_num)]
  have hP : l ≤ P := by nlinarith
  have hsq : √(Real.log P) ≤ L := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hk : 4 * k * √(Real.log P) ≤ l := by
    nlinarith
  refine ⟨by linarith, by nlinarith, ?_, ?_, ?_⟩
  · rw [div_le_one (by linarith)]
    nlinarith
  · rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  · have := pow_le_pow_right₀ hS1 (show 2 ≤ 6 by norm_num)
    nlinarith

namespace StepArithmetic

theorem sqrt_log_degree_radius_le {S L : ℝ} (hS : 100 ≤ S) (hL : 2 ≤ L) (log_node_abs_le_sq : Real.log S ≤ L) :
    20 * Real.sqrt L * Real.sqrt (1 + Real.log (Real.sqrt L * S)) + 2 ≤ 100 * L ^ 2 := by
  have hL0 : 0 < L := by linarith
  have hE : Real.log (Real.sqrt L * S) = Real.log L / 2 + Real.log S := by
    rw [Real.log_mul (Real.sqrt_pos.2 hL0).ne' (by linarith), Real.log_sqrt hL0.le]
  have := Real.log_le_sub_one_of_pos hL0
  have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ L)
  have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ S)
  nlinarith [Real.sq_sqrt hL0.le, Real.sq_sqrt (by linarith : 0 ≤ 1 + Real.log (Real.sqrt L * S)),
    sq_nonneg (Real.sqrt L - Real.sqrt (1 + Real.log (Real.sqrt L * S)))]

theorem inv_scale_le_rpow_neg_half {S : ℝ} (hS : 1 ≤ S) : 1 / S ≤ S ^ (-(1 / 2) : ℝ) := by
  rw [one_div, ← Real.rpow_neg_one]
  bound

theorem pow_le_scale_of_pow_succ_le {L S : ℝ} (hL : 1 ≤ L) {c : ℕ} (h : L ^ (c + 1) ≤ S) : L ^ c ≤ S :=
  le_trans (pow_le_pow_right₀ hL (Nat.le_succ c)) h


theorem two_mul_scale_rpow_quarter_le {S : ℝ} (hS : 16 ≤ S) : 2 * S ^ (1 / 4 : ℝ) ≤ S := by
  have h4 : (S ^ (1 / 4 : ℝ)) ^ 4 = S := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have h2 : 2 ≤ S ^ (1 / 4 : ℝ) :=
    le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (Real.rpow_nonneg (by linarith) _) (by linarith)
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 3]

end StepArithmetic

namespace ShiftedLatticeFiltration

/-- Iterates the modulus reduction map x -> Nat.sqrt x * b starting from q. -/
def sqrtModulusIter (b q : ℕ) (j : ℕ) : ℕ := (fun x => Nat.sqrt x * b)^[j] q

theorem sqrt_modulus_iter_succ (b q j : ℕ) : sqrtModulusIter b q (j + 1) = Nat.sqrt (sqrtModulusIter b q j) * b :=
  Function.iterate_succ_apply' _ _ _

theorem one_le_sqrt_modulus_iter {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) (j : ℕ) : 1 ≤ sqrtModulusIter b q j := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [sqrt_modulus_iter_succ]
    exact Nat.mul_le_mul (Nat.sqrt_pos.2 ih) hb

theorem two_mul_log_nat_sqrt_le (x : ℕ) : 2 * Real.log (Nat.sqrt x) ≤ Real.log x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  have := Real.log_le_log (by positivity) (by exact_mod_cast Nat.sqrt_le' x : ((Nat.sqrt x : ℝ)) ^ 2 ≤ x)
  simp_all

end ShiftedLatticeFiltration

namespace SmoothedDigitProfiles

private theorem exp_floor_log_grid_bounds {β h μ : ℝ} (hβ : 0 < β) (hh : 0 < h) (hμ : 0 < μ) :
    β * Real.exp ((⌊Real.log (μ / β) / h⌋ : ℝ) * h) ≤ μ ∧
      μ < β * Real.exp (((⌊Real.log (μ / β) / h⌋ : ℝ) + 1) * h) := by
  have hμβ := Real.exp_log (div_pos hμ hβ)
  exact ⟨(le_div_iff₀' hβ).1 ((Real.exp_le_exp.2 ((le_div_iff₀ hh).1 (Int.floor_le _))).trans_eq hμβ),
    (div_lt_iff₀' hβ).1 (hμβ.symm.trans_lt (Real.exp_lt_exp.2 ((div_lt_iff₀ hh).1 (Int.lt_floor_add_one _))))⟩

private theorem support_radius_mul_step_bounds {η h : ℝ} (hη : 0 < η) (hh : 0 < h) :
    η ≤ (kernelSupportRadius η h : ℝ) * h ∧ (kernelSupportRadius η h : ℝ) * h ≤ η + h := by
  have h1 : η / h ≤ (kernelSupportRadius η h : ℝ) := Nat.le_ceil _
  have h2 := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ η / h)) hh
  rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at h2
  exact ⟨(div_le_iff₀ hh).1 h1, h2.le⟩

private theorem kernel_sub_sample_eq_zero_outside {e : ℝ → ℝ} {η h β μ : ℝ} (he : IsTiledWindowKernel η e) (hη : 0 < η) (hContEps : η ≤ 1 / 5)
    (hh : 0 < h) (hβ : 0 < β) (hμ : 0 < μ) {j : ℤ}
    (hj : j ∉ Finset.Icc (⌊Real.log (μ / β) / h⌋ - kernelSupportRadius η h) (⌊Real.log (μ / β) / h⌋ + kernelSupportRadius η h)) :
    e (μ / (β * Real.exp ((j : ℝ) * h))) - expGridKernelSample e h (⌊Real.log (μ / β) / h⌋ - j) = 0 := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
  have hx : 0 < μ / (β * Real.exp ((j : ℝ) * h)) := by positivity
  have hL : Real.log (μ / (β * Real.exp ((j : ℝ) * h))) = Real.log (μ / β) - j * h := by
    rw [← div_div, Real.log_div (by positivity) (by positivity), Real.log_exp]
  have h1 := (le_div_iff₀ hh).1 (Int.floor_le (Real.log (μ / β) / h))
  have h2 := (div_lt_iff₀ hh).1 (Int.lt_floor_add_one (Real.log (μ / β) / h))
  obtain ⟨hρ, -⟩ := support_radius_mul_step_bounds hη hh
  set t := ⌊Real.log (μ / β) / h⌋
  rw [grid_kernel_sample_eq_zero_of_gt he hη hContEps hh (by grind : (kernelSupportRadius η h : ℤ) < |t - j|),
    sub_zero]
  by_contra hne
  obtain ⟨hx1, hx2⟩ := he.supp _ hne
  rcases hj with hj | hj
  · have h3 : (kernelSupportRadius η h : ℝ) + 1 ≤ t - j := by
      exact_mod_cast (by omega : (kernelSupportRadius η h : ℤ) + 1 ≤ t - j)
    nlinarith [Real.log_le_sub_one_of_pos hx]
  · have h3 : (t : ℝ) - j + 1 ≤ -(kernelSupportRadius η h : ℝ) := by
      exact_mod_cast (by omega : t - j + 1 ≤ -(kernelSupportRadius η h : ℤ))
    have h4 : Real.exp (-η) * Real.exp η = 1 := by rw [← Real.exp_add]
                                                   simp
    have h5 : Real.exp (-η) < 1 - η / 4 := by nlinarith [Real.add_one_le_exp η]
    nlinarith [(Real.lt_log_iff_exp_lt hx).2 (h5.trans hx1)]

private theorem scaled_kernel_eq_zero_of_nonpos {e : ℝ → ℝ} {η h β μ : ℝ} (he : IsTiledWindowKernel η e) (hContEps : η ≤ 1 / 5)
    (hβ : 0 < β) (hμ : μ ≤ 0) (j : ℤ) : e (μ / (β * Real.exp ((j : ℝ) * h))) = 0 := by
  by_contra hne
  linarith [(he.supp _ hne).1, div_nonpos_of_nonpos_of_nonneg hμ (by positivity : 0 ≤ β * Real.exp ((j : ℝ) * h))]

/-- Bounds the pointwise discrepancy between the sum of shifted kernels and the tiled window profile by 550 * h / eta. -/
theorem abs_sum_kernel_sub_tiled_window_le {e : ℝ → ℝ} {η h β : ℝ} (he : IsTiledWindowKernel η e) (hη : 0 < η) (hContEps : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (hβ : 0 < β) (j₁ j₂ : ℤ) (μ : ℝ) :
    |∑ j ∈ Finset.Ico j₁ j₂, e (μ / (β * Real.exp ((j : ℝ) * h))) / kernelGridNorm e η h - tiledWindowProfile e η h β j₁ j₂ μ| ≤
      550 * h / η := by
  have hS0 := eta_div_fifty_le_kernel_norm he hη hContEps hh hh'
  have hT := lt_of_lt_of_le (by positivity) hS0
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [tiledWindowProfile, not_lt.mpr hμ, scaled_kernel_eq_zero_of_nonpos he hContEps hβ hμ]
    positivity
  · rw [tiledWindowProfile, if_pos hμ, discreteTiledWindow, ← Finset.sum_div, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
      abs_of_pos hT, div_le_iff₀ hT]
    obtain ⟨hlo, hhi⟩ := exp_floor_log_grid_bounds hβ hh hμ
    obtain ⟨-, h2⟩ := support_radius_mul_step_bounds hη hh
    set s := Finset.Icc (⌊Real.log (μ / β) / h⌋ - kernelSupportRadius η h) (⌊Real.log (μ / β) / h⌋ + kernelSupportRadius η h)
    rw [← Finset.sum_filter_of_ne (p := (· ∈ s)) fun j _ hj =>
      Classical.byContradiction (hj ∘ kernel_sub_sample_eq_zero_outside he hη hContEps hh hβ hμ)]
    calc _ ≤ (2 * (kernelSupportRadius η h : ℝ) + 1) * (5 * h / η) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ =>
            abs_kernel_sub_grid_sample_le he hη hContEps hh hh' hβ ⟨hlo, hhi.le⟩).trans ?_)
          rw [nsmul_eq_mul]
          gcongr
          exact_mod_cast ((Finset.card_le_card fun j hj => (Finset.mem_filter.1 hj).2).trans (by rw [Int.card_Icc]
                                                                                                 omega))
      _ ≤ 11 := by
          rw [mul_div_assoc', div_le_iff₀ hη]
          nlinarith
      _ = 550 * h / η * (η / (50 * h)) := by grind
      _ ≤ 550 * h / η * kernelGridNorm e η h := by gcongr

/-- Locates every point where the kernel sum differs from the tiled window inside the expanded support interval. -/
theorem mem_support_of_sum_kernel_ne_tiled {e : ℝ → ℝ} {η h β : ℝ} (he : IsTiledWindowKernel η e) (hη : 0 < η) (hContEps : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (hβ : 0 < β) (j₁ j₂ : ℤ) (μ : ℝ)
    (hSideCondition : ∑ j ∈ Finset.Ico j₁ j₂, e (μ / (β * Real.exp ((j : ℝ) * h))) / kernelGridNorm e η h ≠ tiledWindowProfile e η h β j₁ j₂ μ) :
    μ ∈ Set.Icc (β * Real.exp (((j₁ : ℝ) - kernelSupportRadius η h) * h)) (β * Real.exp (((j₂ : ℝ) + kernelSupportRadius η h) * h)) := by
  by_contra hc
  apply hSideCondition
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [tiledWindowProfile, not_lt.mpr hμ, scaled_kernel_eq_zero_of_nonpos he hContEps hβ hμ]
  · rw [tiledWindowProfile, if_pos hμ, discreteTiledWindow, ← Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j hj =>
      sub_eq_zero.1 (kernel_sub_sample_eq_zero_outside he hη hContEps hh hβ hμ fun hj' => hc ?_)
    obtain ⟨hlo, hhi⟩ := exp_floor_log_grid_bounds hβ hh hμ
    rw [Finset.mem_Icc] at hj'
    rw [Finset.mem_Ico] at hj
    constructor
    · refine le_trans ?_ hlo
      gcongr β * Real.exp (?_ * h)
      exact_mod_cast (by omega : j₁ - (kernelSupportRadius η h : ℤ) ≤ ⌊Real.log (μ / β) / h⌋)
    · refine hhi.le.trans ?_
      gcongr β * Real.exp (?_ * h)
      exact_mod_cast (by omega : ⌊Real.log (μ / β) / h⌋ + 1 ≤ j₂ + (kernelSupportRadius η h : ℤ))

end SmoothedDigitProfiles
end ShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.SplitWindowArithmetic

theorem le_rpow_quarter_of_pow_four {X S : ℝ} (hX : 0 ≤ X) (h : X ^ 4 ≤ S) : X ≤ S ^ ((1 : ℝ) / 4) := by
  rw [one_div, Real.le_rpow_inv_iff_of_pos hX ((pow_nonneg hX 4).trans h) (by norm_num)]
  simp_all

theorem channels_le_ten_mul_log_bound {m ℓ : ℝ} {h : ℕ} (hm0 : 0 < m) (hℓ : 1 ≤ ℓ) (hA : (2 : ℝ) ^ h ≤ 2 * m ^ 6)
    (hLogMultiplicityUpper : Real.log m ≤ ℓ) : (h : ℝ) ≤ 10 * ℓ := by
  have := Real.log_le_log (by positivity) hA
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
  push_cast at this
  nlinarith [Real.log_two_gt_d9]

/-- Constructs an integer base modulus b in the interval [16 Y S^21, 2^25 Y S^21] with controlled logarithm. -/
theorem exists_bootstrap_base_modulus {Y : ℕ} {S ℓ : ℝ} (hLocalComponentIdentity : (1 : ℝ) ≤ Y) (hS : 100 ≤ S) (hℓ : 200 ≤ ℓ)
    (hLogYUpper : Real.log Y ≤ ℓ) (hLogScaleComparison : Real.log S ≤ ℓ) :
    ∃ b : ℕ, 0 < b ∧ 16 * (Y : ℝ) * S ^ 21 ≤ b ∧ (b : ℝ) ≤ 2 ^ 25 * Y * S ^ 21 ∧
      Real.log b ≤ 30 * (200 * ℓ) := by
  have hc : (⌈S⌉₊ : ℝ) ≤ 2 * S := by linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ S)]
  have hb : ((16 * Y * ⌈S⌉₊ ^ 21 : ℕ) : ℝ) ≤ 2 ^ 25 * Y * S ^ 21 := by
    push_cast
    rw [show (2 : ℝ) ^ 25 * Y * S ^ 21 = 16 * Y * (2 * S) ^ 21 by ring]
    gcongr
  have h16 : 16 * (Y : ℝ) * S ^ 21 ≤ ((16 * Y * ⌈S⌉₊ ^ 21 : ℕ) : ℝ) := by push_cast
                                                                          bound
  have hpos := (by positivity : (0 : ℝ) < 16 * Y * S ^ 21).trans_le h16
  refine ⟨_, by exact_mod_cast hpos, h16, hb, ?_⟩
  have h1 := Real.log_le_log hpos hb
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by linarith),
    Real.log_pow, Real.log_pow] at h1
  have := Real.log_two_lt_d9
  grind

/-- Expresses the logarithm of the inflated modulus q * ceil(S^20)^(2h) as log q plus a bounded shift. -/
theorem exists_log_inflated_modulus_shift {q h : ℕ} {S ℓ : ℝ} (hLowerEndpoint : (1 : ℝ) ≤ q) (hS : 1 ≤ S) (hℓ : 1 ≤ ℓ)
    (hLogScaleComparison : Real.log S ≤ ℓ) (hChannelsLeTenL : (h : ℝ) ≤ 10 * ℓ) :
    (q : ℝ) ≤ ((q * ⌈S ^ 20⌉₊ ^ (2 * h) : ℕ) : ℝ) ∧ ∃ D₁ : ℝ, 0 ≤ D₁ ∧ D₁ ≤ 420 * ℓ ^ 2 ∧
      Real.log ((q * ⌈S ^ 20⌉₊ ^ (2 * h) : ℕ) : ℝ) = Real.log q + D₁ := by
  have h1 : (1 : ℝ) ≤ (⌈S ^ 20⌉₊ : ℝ) := (one_le_pow₀ hS).trans (Nat.le_ceil _)
  have h0 := Real.log_nonneg h1
  refine ⟨by push_cast
             bound, 2 * h * Real.log (⌈S ^ 20⌉₊ : ℝ), by positivity, ?_, by push_cast
                                                                            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
                                                                            simp⟩
  have := Real.log_le_log (by linarith) (show (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 by linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ S ^ 20), one_le_pow₀ hS (n := 20)])
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
  push_cast at this
  nlinarith [mul_le_mul hChannelsLeTenL (show Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ 1 + 20 * ℓ by linarith [Real.log_two_lt_d9]) h0 (by positivity)]

/-- Bounds the total split-channel approximation error by m^(-30). -/
theorem split_window_err_le_inv_mesh30 {m ℓ S D Λ : ℝ} {h : ℕ} (hm : 10 ^ 6 ≤ m) (hS : m ^ 400 ≤ S) (hLogBoundLeMesh : ℓ ≤ m) (hPenaltyNonneg : 0 ≤ Λ) (hΛ : Λ ≤ m) (hD0 : 0 ≤ D) (hD : D ≤ ℓ * m ^ 40)
    (hh : (2 : ℝ) ^ h ≤ 2 * m ^ 6) (hChannelsLeTenL : (h : ℝ) ≤ 10 * ℓ) :
    (2 : ℝ) ^ h / 1 * (Λ * (D / S + (m ^ 40)⁻¹ / (1 / 20) * √(D * (m ^ 40)⁻¹ + 1)) + 3 * h / S) + 1 / S ≤
      (m ^ 30)⁻¹ := by
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  set x : ℝ := (m ^ 40)⁻¹ with hx
  have hxm : x * m ^ 40 = 1 := inv_mul_cancel₀ (by positivity)
  have hxS : m ^ 41 ≤ x * S := by
    calc m ^ 41 ≤ x * m ^ 40 * m ^ 360 := by rw [hxm, one_mul]
                                             exact pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ x * S := by rw [mul_assoc, ← pow_add]
                      gcongr
  have hdiv : ∀ a, a ≤ m ^ 41 → a / S ≤ x := fun a ha => (div_le_iff₀ hS0).2 (ha.trans hxS)
  have h41 : m ^ 2 ≤ m ^ 41 := by bound
  have hDx : D * x ≤ m := by nlinarith [mul_le_mul_of_nonneg_right hD (inv_nonneg.2 (pow_nonneg hm0.le 40))]
  have h2 : √(D * x + 1) ≤ 2 * m := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  calc _ ≤ 2 * m ^ 6 / 1 * (m * (x + x / (1 / 20) * (2 * m)) + x) + x := by
        gcongr <;> exact hdiv _ (by nlinarith [mul_le_mul_of_nonneg_right hLogBoundLeMesh (pow_nonneg hm0.le 40)])
    _ = (2 * m ^ 7 + 80 * m ^ 8 + 2 * m ^ 6 + 1) * x := by ring
    _ ≤ m ^ 10 * x := by gcongr
                         nlinarith [pow_le_pow_right₀ hm1 (show 6 ≤ 8 by norm_num), pow_le_pow_right₀ hm1 (show 7 ≤ 8 by norm_num), one_le_pow₀ hm1 (n := 8)]
    _ = (m ^ 30)⁻¹ := by grind

theorem q_le_one_c4 {m z : ℝ} (hm : 10 ^ 6 ≤ m) (hz : z ≤ 2 * m ^ 3) : 500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 ≤ 1 := by
  rw [show 500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 = 200000 * z / m ^ 40 by ring, div_le_one (by positivity)]
  nlinarith [pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ m) (show 4 ≤ 40 by norm_num), pow_nonneg (by linarith : (0:ℝ) ≤ m) 3]

/-- Verifies that the tiled-window degree budget after channel splitting remains below G. -/
theorem split_window_budget_le_G {m ℓ S G T t z I Λ : ℝ} {h : ℕ} (hm : 10 ^ 6 ≤ m) (hProfileSumOrScaleBound : m ≤ S)
    (hS : 100 ≤ S) (hFirstWitnessProperty : S ^ 50 ≤ G) (hT : 2 ≤ T) (hTopPowFourLeG : T ^ 4 ≤ G) (hI0 : 0 ≤ I) (hCoordinateCardBudget : I ≤ t)
    (htT : t ≤ T) (hNormNonneg : 0 ≤ z) (hz : z ≤ 2 * m ^ 3) (hPenaltyNonneg : 0 ≤ Λ) (hΛ : Λ ≤ m) (hLogBoundLeMesh : ℓ ≤ m)
    (hChannelsLeTenL : (h : ℝ) ≤ 10 * ℓ) :
    z * I + t * (500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 + Λ) + h * S ^ 46 ≤ G := by
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hT0 : (0 : ℝ) ≤ T := by linarith
  nlinarith [mul_le_mul hz (hCoordinateCardBudget.trans htT) hI0 (by positivity),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hProfileSumOrScaleBound 3) hT0,
    mul_le_mul htT (add_le_add (q_le_one_c4 hm hz) hΛ) (by positivity) hT0,
    mul_le_mul_of_nonneg_left (show 1 + m ≤ 2 * S ^ 3 by nlinarith [pow_le_pow_right₀ hS1 (show 1 ≤ 3 by norm_num)]) hT0,
    mul_le_mul_of_nonneg_right (show (h : ℝ) ≤ S ^ 2 by nlinarith) (pow_nonneg (by linarith : (0:ℝ) ≤ S) 46),
    sq_nonneg (S ^ 3 - T), pow_le_pow_right₀ hS1 (show 6 ≤ 48 by norm_num),
    mul_le_mul_of_nonneg_right (show 6 ≤ S ^ 2 by nlinarith) (pow_nonneg (by linarith : (0:ℝ) ≤ S) 48),
    mul_le_mul_of_nonneg_right (show 4 ≤ T ^ 2 by nlinarith) (sq_nonneg T)]

/-- Absorbs the channel-splitting overhead into the main log-modulus integral plus error factor. -/
theorem split_window_budget_le_main_err {m ℓ S t z lq D₁ I Λ M : ℝ} {h : ℕ} (hm : 10 ^ 6 ≤ m) (hProfileSumOrScaleBound : m ≤ S)
    (hS : 100 ≤ S) (hℓ : 200 ≤ ℓ) (hLogBoundLeMesh : ℓ ≤ m) (ht : S ^ 50 / 2 ≤ t) (hI0 : 0 ≤ I) (hCoordinateCardBudget : I ≤ t)
    (hNewDetNeZero : z = lq + D₁) (hFirstGrowthConstantNonneg : D₁ ≤ 420 * ℓ ^ 2) (hz : z ≤ 2 * m ^ 3)
    (hΛ : 1 ≤ Λ) (hM : (200 * ℓ) ^ 2 ≤ M) (hChannelsLeTenL : (h : ℝ) ≤ 10 * ℓ) :
    z * I + t * (500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 + Λ) + h * S ^ 46 ≤ lq * I + t * (Λ * M) := by
  have t0 : 0 ≤ t := by linarith
  subst hNewDetNeZero
  nlinarith [mul_le_mul hFirstGrowthConstantNonneg hCoordinateCardBudget hI0 (by positivity), mul_le_mul_of_nonneg_left (q_le_one_c4 hm hz) t0, mul_le_mul_of_nonneg_left hΛ t0, mul_le_mul_of_nonneg_left (show 420 * ℓ ^ 2 + 3 ≤ M by nlinarith) (mul_nonneg t0 (by linarith : (0:ℝ) ≤ Λ)), mul_le_mul_of_nonneg_right (show (h : ℝ) ≤ S ^ 2 / 2 by nlinarith) (by positivity : (0 : ℝ) ≤ S ^ 46), pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ S) (show 48 ≤ 50 by norm_num)]

end ShuktaAnalysis.SplitWindowArithmetic

namespace ShuktaAnalysis

/-- Absorbs linear error terms into a square-root quadratic perturbation bound. -/
theorem add_error_le_sqrt_sq_add_quad {r r₁ N z e e' : ℝ} (hr₁ : 0 ≤ r₁) (hr1LeR : r₁ ≤ r) (hr1LeSqrtNZ : r₁ ≤ Real.sqrt (N * z))
    (hN : 1 ≤ N) (hz : 1 ≤ z) (he : 0 < e) (he1 : e ≤ 1 / 100) (hNe : N * e ≤ 1 / 10) (he'0 : 0 ≤ e')
    (hBasisEmbeddingOrPos : e' ≤ 1) : r₁ + (2 * e' + 63 * N * e) ≤ Real.sqrt (r ^ 2 + 10 ^ 4 * N ^ 2 * (e' + e) * z) := by
  have h1 : 1 ≤ N * z := by nlinarith
  have hNz : r₁ ≤ N * z := hr1LeSqrtNZ.trans (Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩)
  rw [Real.le_sqrt (by positivity) (by positivity)]
  nlinarith [pow_le_pow_left₀ hr₁ hr1LeR 2, mul_le_mul_of_nonneg_right (show N ≤ N ^ 2 by nlinarith) (show 0 ≤ z * e' by positivity), show 0 ≤ N ^ 2 * z * e by positivity, show 0 ≤ N ^ 2 * z * e' by positivity]

namespace TiledWindowApprox

/-- Shows that each level set of a discrete unimodal plateau function is a bounded half-open integer interval. -/
theorem exists_level_set_interval_of_plateau {F : ℤ → ℝ} {lo b c hi : ℤ} (hbc : b < c) (hEndpointSquareBound : c ≤ hi)
    (hZeroBelowLo : ∀ t, t < lo → F t = 0) (hZeroAboveHi : ∀ t, hi ≤ t → F t = 0) (h1 : ∀ t, b ≤ t → t < c → F t = 1)
    (hmono : MonotoneOn F (Set.Iic (c - 1))) (hanti : AntitoneOn F (Set.Ici b)) {y : ℝ} (hy : 0 < y)
    (hy1 : y ≤ 1) :
    ∃ p q : ℤ, lo ≤ p ∧ p ≤ b ∧ c ≤ q ∧ q ≤ hi ∧ ∀ t, (y ≤ F t ↔ p ≤ t ∧ t < q) := by
  have hb : y ≤ F b := by simp_all
  have hhi : F hi < y := by simp_all
  obtain ⟨p, hp, hpmin⟩ := Int.exists_least_of_bdd (P := fun z => y ≤ F z)
    ⟨lo, fun z hz => not_lt.1 fun hh => by grind⟩ ⟨b, hb⟩
  obtain ⟨q, hq, hqmin⟩ := Int.exists_least_of_bdd (P := fun z => b ≤ z ∧ F z < y)
    ⟨b, fun z hz => hz.1⟩ ⟨hi, by omega, hhi⟩
  refine ⟨p, q, not_lt.1 fun hh => by grind, (hpmin b hb), not_lt.1 fun hh => by grind,
    hqmin hi ⟨by omega, hhi⟩, fun t => ⟨fun ht => ⟨hpmin t ht, not_le.1 fun hh => ?_⟩, fun ht => ?_⟩⟩
  · linarith [hanti hq.1 (hq.1.trans hh) hh]
  · by_cases htb : t ≤ b
    · linarith [hmono (show p ≤ c - 1 by omega) (show t ≤ c - 1 by omega) ht.1]
    grind

theorem exp_ceil_log_grid_bounds {β u η : ℝ} (hβ : 0 < β) (hu : β ≤ u) (hη : 0 < η) :
    u ≤ β * Real.exp (⌈Real.log (u / β) / η⌉₊ * η) ∧
      β * Real.exp (⌈Real.log (u / β) / η⌉₊ * η) < u * Real.exp η := by
  have e : u = β * Real.exp (Real.log (u / β)) := by rw [Real.exp_log (div_pos (hβ.trans_le hu) hβ)]
                                                     field_simp
  have h2 := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg ((one_le_div hβ).2 hu)) hη.le)) hη
  rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h2
  exact ⟨e.trans_le (by gcongr
                        exact (div_le_iff₀ hη).1 (Nat.le_ceil _)),
    (by gcongr : _ < β * Real.exp (Real.log (u / β) + η)).trans_eq (by rw [Real.exp_add, ← mul_assoc, ← e])⟩

theorem ceil_log_div_le_of_le_exp {β v η : ℝ} {K : ℕ} (hβ : 0 < β) (statusFlagWeight : 0 < v) (hη : 0 < η)
    (hK : v ≤ β * Real.exp (K * η)) : ⌈Real.log (v / β) / η⌉₊ ≤ K :=
  Nat.ceil_le.2 <| by rw [div_le_iff₀ hη, Real.log_le_iff_le_exp (div_pos statusFlagWeight hβ), div_le_iff₀ hβ]
                      linarith

theorem ceil_log_div_mono {β u v η : ℝ} (hβ : 0 < β) (hu : 0 < u) (huv : u ≤ v) (hη : 0 < η) :
    ⌈Real.log (u / β) / η⌉₊ ≤ ⌈Real.log (v / β) / η⌉₊ :=
  by bound

theorem measurable_tiled_window (e : ℝ → ℝ) (η h β : ℝ) (j₁ j₂ : ℤ) :
    Measurable (tiledWindowProfile e η h β j₁ j₂) :=
  TiledWindowIntegral.measurable_tiled_window_profile β j₁ j₂

theorem continuous_ramp_slice (A α : ℕ) : Continuous (basePoint A α) := by
  unfold basePoint
  fun_prop

theorem ramp_slice_le_one (A α : ℕ) (x : ℝ) : basePoint A α x ≤ 1 := min_le_left _ _

theorem ramp_slice_zero (A k : ℕ) : basePoint A k 0 = 0 := by simp [basePoint]

theorem single_digit_eq_moved_base_F (P Q μ : ℝ) : (Set.Icc P Q).indicator (fun μ : ℝ => 1 / μ) μ =
    (if P ≤ μ ∧ μ ≤ Q then (1 : ℝ) else 0) / μ := by
  aesop

end TiledWindowApprox

namespace TiledWindowSupport

variable {e : ℝ → ℝ} {η h : ℝ}

theorem grid_kernel_sample_eq_zero_of_gt (he : IsTiledWindowKernel η e) (hη : 0 < η) (hContEps : η ≤ 1 / 5) (hh : 0 < h) {r : ℤ}
    (hr : (kernelSupportRadius η h : ℤ) < |r|) : expGridKernelSample e h r = 0 :=
  ShuktaAnalysis.grid_kernel_sample_eq_zero_of_gt he hη hContEps hh hr

theorem discrete_window_nonneg (he : IsTiledWindowKernel η e) (hη : 0 < η) (j₁ j₂ t : ℤ) : 0 ≤ discreteTiledWindow e η h j₁ j₂ t :=
  div_nonneg (Finset.sum_nonneg fun _ _ => he.nonneg _) (Finset.sum_nonneg fun _ _ => he.nonneg _)

theorem tiled_window_eq_zero_of_outside (he : IsTiledWindowKernel η e) (hη : 0 < η) (hContEps : η ≤ 1 / 5) (hh : 0 < h) {j₁ j₂ t : ℤ}
    (ht : t < j₁ - kernelSupportRadius η h ∨ j₂ + kernelSupportRadius η h ≤ t) : discreteTiledWindow e η h j₁ j₂ t = 0 :=
  discrete_window_eq_zero_outside he hη hContEps hh (by grind)

theorem ramp_slice_le_one (A α : ℕ) (x : ℝ) : basePoint A α x ≤ 1 := min_le_left _ _

theorem ramp_slice_zero (A α : ℕ) : basePoint A α 0 = 0 := TiledWindowApprox.ramp_slice_zero A α

theorem measurable_comp_linearSliceRamp (A α : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) : Measurable fun μ => basePoint A α (φ μ) :=
  (TiledWindowApprox.continuous_ramp_slice A α).measurable.comp hφ

end TiledWindowSupport

/-- The digit profile bounds give the corresponding projective comparison. -/
theorem projective_comparison_of_profile_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.binEntropy x ≤ 3 * √x := by
  rcases h0.eq_or_lt with rfl | hx
  · simp
  have hA := Real.log_le_sub_one_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hx))
  have hB := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 - x))
  rw [Real.log_inv, Real.log_sqrt h0] at hA
  rw [Real.log_inv] at hB
  simp [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  nlinarith [mul_le_mul_of_nonneg_left hA h0, Real.sqrt_nonneg x, show x * (√x)⁻¹ = √x by grind, mul_inv_cancel₀ (by linarith : 0 < 1 - x).ne']

end ShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis



theorem inv_pow_190_eq_pow_10_mul_inv_200 {T : ℝ} (hT : 0 < T) : (T ^ 190)⁻¹ = T ^ 10 * (T ^ 200)⁻¹ := by
  field_simp

theorem mul_quarter_defect_le_inv_pow_nineteen {T modulusFactor : ℝ} (hT : 100 ≤ T) (hFactorLeScale : modulusFactor ≤ T) :
    modulusFactor * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ ≤ (T ^ 190)⁻¹ ∧ (T ^ 190)⁻¹ < 1 := by
  refine ⟨?_, inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by norm_num))⟩
  rw [inv_pow_190_eq_pow_10_mul_inv_200 (by linarith), ← add_one_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ T) (by norm_num : 2 ≤ 10)]) (by positivity)

theorem truncation_dist_budget_le {T β MatchesOrbitActivity modulusFactor : ℝ} (hT : 100 ≤ T) (hScalarNeZero : 0 ≤ modulusFactor) (hFactorLeScale : modulusFactor ≤ T) (hβ : T ^ 200 ≤ β)
    (hWitnessEstimate : MatchesOrbitActivity ≤ β * T ^ 2) :
    41 * modulusFactor * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ ≤ 1 ∧
    4 * (MatchesOrbitActivity * (41 * modulusFactor * (T ^ 200)⁻¹ + (T ^ 200)⁻¹)) + 2 * MatchesOrbitActivity / T ^ 200 + 4 +
      MatchesOrbitActivity * (41 * modulusFactor * (T ^ 200)⁻¹ + (T ^ 200)⁻¹) ≤ β * (T ^ 190)⁻¹ := by
  have h1 : (1:ℝ) ≤ T := by linarith
  have hu : 0 ≤ (T ^ 200)⁻¹ := by positivity
  have hS : (T ^ 200)⁻¹ * T ^ 200 = 1 := by field_simp
  have hβ0 : 0 ≤ β := by nlinarith
  rw [inv_pow_190_eq_pow_10_mul_inv_200 (by linarith), div_eq_mul_inv]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right (show 41 * modulusFactor + 1 ≤ T ^ 200 by nlinarith [pow_le_pow_right₀ h1 (by norm_num : 2 ≤ 200)]) hu]
  · nlinarith [mul_le_mul_of_nonneg_right hWitnessEstimate hu, mul_le_mul_of_nonneg_right hβ hu, mul_le_mul_of_nonneg_left hFactorLeScale (by positivity : 0 ≤ β * T ^ 2 * (T ^ 200)⁻¹), mul_le_mul_of_nonneg_left (show 205 * T ^ 3 + 7 * T ^ 2 + 4 ≤ T ^ 10 by
        nlinarith [pow_le_pow_left₀ (by norm_num) hT 7, pow_le_pow_right₀ h1 (by norm_num : 2 ≤ 3), one_le_pow₀ h1 (n := 3)]) (by positivity : 0 ≤ β * (T ^ 200)⁻¹)]

theorem tau_le_inv_pow_thousand {T e τ : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1000 ≤ c) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹)
    (hτ : τ ≤ (e / T) ^ 4) : τ ≤ (T ^ 1000)⁻¹ := by
  have h1 : (1:ℝ) ≤ T := by linarith
  have h2 := inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 hc)
  nlinarith [pow_le_pow_left₀ (by positivity) (div_le_self he0.le h1) 4, pow_le_of_le_one he0.le (by linarith [inv_le_one_of_one_le₀ (one_le_pow₀ h1 (n := 1000))] : e ≤ 1) (by norm_num : 4 ≠ 0)]

theorem shear_modulus_ratio_le_inv_pow {T k coordinateModuli denomMod : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1000 ≤ c) (hk : k ≤ T ^ 61)
    (hWeightNonnegative : 0 < coordinateModuli) (hModulusRatioBound : coordinateModuli * T ^ c ≤ denomMod) : (k + 2) * coordinateModuli / denomMod ≤ 3 * (T ^ 939)⁻¹ := by
  have h1 : (1:ℝ) ≤ T := by linarith
  have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hc) hWeightNonnegative.le
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by nlinarith [pow_pos (by linarith : (0:ℝ) < T) 1000]) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (show k + 2 ≤ 3 * T ^ 61 by linarith [one_le_pow₀ h1 (n := 61)]) (by positivity : 0 ≤ coordinateModuli * T ^ 939)]

theorem combined_shear_error_le_inv_pow {T τ w : ℝ} (hT : 100 ≤ T) (hWeightNonneg : 0 ≤ τ) (hτ : τ ≤ (T ^ 1000)⁻¹) (hw : w ≤ 3 * (T ^ 939)⁻¹) :
    τ / 4 + (τ / 4 + w) ≤ (T ^ (4 * 200 + 4))⁻¹ := by
  have h1 : (1:ℝ) ≤ T := by linarith
  rw [show (T ^ (4 * 200 + 4))⁻¹ = T ^ 135 * (T ^ 939)⁻¹ by field_simp]
  nlinarith [inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by norm_num : 939 ≤ 1000)), pow_le_pow_right₀ h1 (by norm_num : 1 ≤ 135)]





open NumberField Ideal

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]

theorem int_span_nat_prime_is_maximal {p : ℕ} (hp : p.Prime) : (span {(p : ℤ)}).IsMaximal :=
  @Int.ideal_span_isMaximal_of_prime p ⟨hp⟩

omit [IsGalois ℚ L] in
theorem ne_bot_of_mem_primes_over_prime {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) : P ≠ ⊥ := by
  have := hP.2
  exact ne_bot_of_liesOver_of_ne_bot (p := span {(p : ℤ)}) (by aesop) P

omit [IsGalois ℚ L] in
theorem is_maximal_of_mem_primes_over_prime {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) : P.IsMaximal :=
  hP.1.isMaximal (ne_bot_of_mem_primes_over_prime hp hP)

omit [IsGalois ℚ L] in
theorem finite_quotient_of_mem_primes_over {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) : Finite (𝓞 L ⧸ P) :=
  P.finiteQuotientOfFreeOfNeBot (ne_bot_of_mem_primes_over_prime hp hP)

omit [NumberField L] in
theorem card_int_quotient_under_eq {p : ℕ} {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) : Nat.card (ℤ ⧸ P.under ℤ) = p := by
  rw [← hP.2.over, Int.card_ideal_quot]

omit [IsGalois ℚ L] in
theorem finite_primes_over_int_span (p : ℕ) : ((span {(p : ℤ)}).primesOver (𝓞 L)).Finite :=
  Algebra.QuasiFinite.finite_primesOver _

/-- Every prime above a rational prime admits an arithmetic Frobenius automorphism. -/
theorem exists_arith_frob_of_mem_primes_over {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) : ∃ σ : L ≃ₐ[ℚ] L, IsArithFrobAt ℤ σ P := by
  have := hP.1
  have := finite_quotient_of_mem_primes_over hp hP
  exact IsArithFrobAt.exists_of_isInvariant ℤ (L ≃ₐ[ℚ] L) P

/-- Arithmetic Frobenius is unique at primes above a rational prime avoiding the discriminant. -/
theorem arith_frob_unique_of_not_dvd_discr {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr L) {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) {σ τ : L ≃ₐ[ℚ] L}
    (hσ : IsArithFrobAt ℤ σ P) (hτ : IsArithFrobAt ℤ τ P) : σ = τ := by
  have := hP.2
  have := is_maximal_of_mem_primes_over_prime hp hP
  have :=
    (not_dvd_discr_iff_forall_liesOver L (𝓞 L) (Nat.prime_iff_prime_int.mp hp)).mp hd P this inferInstance
  have := IsGaloisGroup.faithful ℤ (G := L ≃ₐ[ℚ] L) (B := 𝓞 L)
  exact eq_of_smul_eq_smul (DFunLike.congr_fun (AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt hσ hτ P.primeCompl_le_nonZeroDivisors))

/-- The inertia subgroup is trivial at a prime above a rational prime avoiding the discriminant. -/
theorem inertia_eq_bot_of_not_dvd_discr {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr L) {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) : P.inertia (L ≃ₐ[ℚ] L) = ⊥ := by
  obtain ⟨σ, hσ⟩ := exists_arith_frob_of_mem_primes_over hp hP
  exact (Subgroup.eq_bot_iff_forall _).mpr fun τ hτ => mul_eq_right.mp (arith_frob_unique_of_not_dvd_discr hp hd hP
    (fun x => by simpa [mul_smul] using add_mem (Ideal.mem_inertia.mp hτ (σ • x)) (hσ x)) hσ)

omit [IsGalois ℚ L] in
theorem card_primes_over_prime_ne_zero {p : ℕ} (hp : p.Prime) :
    Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} ≠ 0 := by
  have := int_span_nat_prime_is_maximal hp
  exact Nat.card_pos.ne'

/-- At an unramified prime the number of primes above it times their common inertia degree equals the field degree. -/
theorem card_primes_mul_inertia_deg_eq_finrank {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr L)
    {P : Ideal (𝓞 L)} (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) :
    Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} * P.inertiaDeg ℤ =
      Module.finrank ℚ L := by
  have := int_span_nat_prime_is_maximal hp
  have := hP.1
  have := hP.2
  have h := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := L ≃ₐ[ℚ] L)
    (span {(p : ℤ)}) P
  rw [inertia_eq_bot_of_not_dvd_discr hp hd hP, Subgroup.card_bot, mul_one, IsGalois.card_aut_eq_finrank] at h
  simp_all

omit [IsGalois ℚ L] in
/-- The absolute norm of a prime above p is p raised to its inertia degree. -/
theorem abs_norm_eq_pow_inertia_deg {p : ℕ} {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) : absNorm P = p ^ P.inertiaDeg ℤ := by
  have := hP.1
  have := hP.2
  rw [← Ideal.natAbs_pow_inertiaDeg (p : ℤ) P, Int.natAbs_natCast]

omit [IsGalois ℚ L] in
/-- A prime above p has norm p exactly when every residue is fixed by the pth power map. -/
theorem abs_norm_eq_iff_sub_pow_mem {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) :
    absNorm P = p ↔ ∀ x : 𝓞 L, x - x ^ p ∈ P := by
  have := is_maximal_of_mem_primes_over_prime hp hP
  let := Ideal.Quotient.field P
  have := Fintype.ofFinite (𝓞 L ⧸ P)
  have hcard : absNorm P = Fintype.card (𝓞 L ⧸ P) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have key : (∀ x : 𝓞 L, x - x ^ p ∈ P) ↔ ∀ y : 𝓞 L ⧸ P, y ^ p = y :=
    ⟨fun h y => by obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
                   rw [← map_pow, eq_comm]
                   exact Ideal.Quotient.eq.mpr (h x),
      fun h x => Ideal.Quotient.eq.mp (by simp_all)⟩
  rw [key]
  refine ⟨fun h y => by rw [← h, hcard]
                        exact FiniteField.pow_card y, fun h => ?_⟩
  · have e := (abs_norm_eq_pow_inertia_deg hP).symm.trans hcard
    have hle : Fintype.card (𝓞 L ⧸ P) ≤ p := by
      have hp1 := hp.one_lt
      have h0 := FiniteField.X_pow_card_sub_X_ne_zero (𝓞 L ⧸ P) hp1
      rw [← FiniteField.X_pow_card_sub_X_natDegree_eq (𝓞 L ⧸ P) hp1]
      refine Polynomial.card_le_degree_of_subset_roots fun y _ => ?_
      simp_all
    rw [← e] at hle
    rw [hcard, ← e]
    exact le_antisymm hle (Nat.le_self_pow (Ideal.inertiaDeg_pos P ℤ).ne' p)

omit [IsGalois ℚ L] in
/-- The identity is an arithmetic Frobenius at a prime above p exactly when its absolute norm equals p. -/
theorem is_arith_frob_one_iff_abs_norm_eq {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) :
    IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P ↔ absNorm P = p := by
  rw [abs_norm_eq_iff_sub_pow_mem hp hP]
  refine forall_congr' fun x => ?_
  rw [MulSemiringAction.toAlgHom_apply, one_smul, card_int_quotient_under_eq hP]

omit [IsGalois ℚ L] in
/-- A prime ideal of absolute norm p lies above the rational prime p. -/
theorem mem_primes_over_of_abs_norm_eq_prime {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)} (hPp : P.IsPrime)
    (hn : absNorm P = p) : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) := by
  refine ⟨hPp, ⟨?_⟩⟩
  exact (int_span_nat_prime_is_maximal hp).eq_of_le (IsPrime.under ℤ P).ne_top
    ((span_singleton_le_iff_mem _).mpr (by
    rw [Ideal.under, Ideal.mem_comap, map_natCast, ← hn]
    exact Ideal.absNorm_mem P))

/-- Counts primes whose Frobenius satisfies a predicate by summing the corresponding Frobenius fiber cardinalities. -/
theorem card_primes_over_frob_pred_eq_sum {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr L)
    (q : (L ≃ₐ[ℚ] L) → Prop) [DecidablePred q] :
    Nat.card {P // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
        ∃ c, q c ∧ IsArithFrobAt ℤ c P} =
      ∑ c ∈ Finset.univ.filter q, Nat.card {P //
        P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧ IsArithFrobAt ℤ c P} := by
  have := (finite_primes_over_int_span (L := L) p).to_subtype
  have : Finite {P // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
      ∃ c, q c ∧ IsArithFrobAt ℤ c P} := Finite.Set.subset _ fun P h => h.1
  choose f hf using fun P : {P // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
      ∃ c, q c ∧ IsArithFrobAt ℤ c P} => P.2.2
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with hc
  · exact Nat.card_congr
      { toFun := fun P => ⟨P.1.1, P.1.2.1, by grind⟩
        invFun := fun P => ⟨⟨P.1, P.2.1, c, hc, P.2.2⟩,
          arith_frob_unique_of_not_dvd_discr hp hd P.2.1 (hf _).2 P.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · exact Nat.card_eq_zero.mpr (.inl ⟨fun P => hc (P.2 ▸ (hf P.1).1)⟩)

variable (K : IntermediateField ℚ L)

/-- The fixing subgroup acts as a Galois group on the corresponding rings of integers. -/
theorem fixing_subgroup_galois_integers : IsGaloisGroup K.fixingSubgroup (𝓞 K) (𝓞 L) := by
  have : IsGaloisGroup K.fixingSubgroup K L := IsGaloisGroup.intermediateField (L ≃ₐ[ℚ] L) ℚ L K
  exact IsGaloisGroup.of_isFractionRing K.fixingSubgroup (𝓞 K) (𝓞 L) K L

omit [IsGalois ℚ L] in
theorem under_mem_primes_over_intermediate {p : ℕ} {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) :
    P.under (𝓞 K) ∈ (span {(p : ℤ)}).primesOver (𝓞 K) := by
  have := hP.1
  have := hP.2
  exact ⟨IsPrime.under _ P, ⟨Ideal.over_def P _⟩⟩

/-- A Frobenius automorphism fixing the intermediate field implies that the contracted prime has absolute norm p. -/
theorem abs_norm_under_eq_of_fixing_frob {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L))
    (h : ∃ c ∈ K.fixingSubgroup, IsArithFrobAt ℤ c P) : absNorm (P.under (𝓞 K)) = p := by
  obtain ⟨c, hc, hF⟩ := h
  refine (abs_norm_eq_iff_sub_pow_mem hp (under_mem_primes_over_intermediate K hP)).2 fun y => ?_
  have h1 := hF (algebraMap (𝓞 K) (𝓞 L) y)
  rw [MulSemiringAction.toAlgHom_apply, card_int_quotient_under_eq hP] at h1
  have e : c • algebraMap (𝓞 K) (𝓞 L) y = algebraMap (𝓞 K) (𝓞 L) y :=
    by bound
  simp_all

/-- A contracted prime of norm p yields an arithmetic Frobenius in the fixing subgroup. -/
theorem exists_fixing_frob_of_abs_norm_under {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) (hn : absNorm (P.under (𝓞 K)) = p) :
    ∃ c ∈ K.fixingSubgroup, IsArithFrobAt ℤ c P := by
  have := hP.1
  have := finite_quotient_of_mem_primes_over hp hP
  have := fixing_subgroup_galois_integers K
  obtain ⟨τ, hτ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) K.fixingSubgroup P
  refine ⟨τ, τ.2, fun x => ?_⟩
  have h := hτ x
  rw [MulSemiringAction.toAlgHom_apply, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hn] at h
  rwa [MulSemiringAction.toAlgHom_apply, card_int_quotient_under_eq hP]

/-- Above a degree one intermediate prime, the fiber cardinality times the inertia degree equals the fixing subgroup order. -/
theorem card_fiber_mul_inertia_deg_eq_card_fix {p : ℕ} (hp : p.Prime)
    (hd : ¬ (p : ℤ) ∣ discr L) {𝔭 : Ideal (𝓞 K)} (hIntermediatePrimeOverP : 𝔭 ∈ (span {(p : ℤ)}).primesOver (𝓞 K))
    (hn : absNorm 𝔭 = p) {P : Ideal (𝓞 L)} (hP : P ∈ 𝔭.primesOver (𝓞 L)) :
    Nat.card {Q : Ideal (𝓞 L) // Q ∈ 𝔭.primesOver (𝓞 L)} * P.inertiaDeg ℤ =
      Nat.card K.fixingSubgroup := by
  have := hIntermediatePrimeOverP.1
  have := hIntermediatePrimeOverP.2
  have := hP.1
  have := hP.2
  have := fixing_subgroup_galois_integers K
  have h := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := K.fixingSubgroup) 𝔭 P
  have hI : P.inertia K.fixingSubgroup = ⊥ := (Subgroup.eq_bot_iff_forall _).mpr fun τ hτ => Subtype.ext <| by
    have h1 : (τ : L ≃ₐ[ℚ] L) ∈ P.inertia (L ≃ₐ[ℚ] L) := by simpa
    rwa [inertia_eq_bot_of_not_dvd_discr hp hd (⟨hP.1, (.trans P 𝔭 _)⟩), Subgroup.mem_bot] at h1
  have e := Ideal.pow_inertiaDeg p 𝔭
  rw [hn] at e
  rw [hI, Subgroup.card_bot, mul_one] at h
  rw [Ideal.inertiaDeg_tower (R := ℤ) 𝔭 P, Nat.pow_right_injective hp.two_le (e.trans (pow_one p).symm), one_mul, ← h, ← Nat.card_coe_set_eq]

/-- Relates the number of primes with Frobenius fixing an intermediate field to its degree one prime count. -/
theorem card_fixing_frob_mul_inertia_deg {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr L)
    {P₀ : Ideal (𝓞 L)} (hP₀ : P₀ ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) :
    Nat.card {P // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
        ∃ c ∈ K.fixingSubgroup, IsArithFrobAt ℤ c P} * P₀.inertiaDeg ℤ =
      degreeOnePrimeCount K p * Nat.card K.fixingSubgroup := by
  have := int_span_nat_prime_is_maximal hp
  have := hP₀.1
  have := hP₀.2
  have : Finite {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ absNorm 𝔭 = p} :=
    Finite.Set.subset _ fun 𝔭 h => mem_primes_over_of_abs_norm_eq_prime hp h.1 h.2
  have := Fintype.ofFinite {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ absNorm 𝔭 = p}
  have : Finite {P // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
      ∃ c ∈ K.fixingSubgroup, IsArithFrobAt ℤ c P} := Finite.Set.subset _ fun P h => h.1
  let g : {P // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
      ∃ c ∈ K.fixingSubgroup, IsArithFrobAt ℤ c P} →
      {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ absNorm 𝔭 = p} := fun P =>
    ⟨P.1.under (𝓞 K), (under_mem_primes_over_intermediate K P.2.1).1,
      abs_norm_under_eq_of_fixing_frob K hp P.2.1 P.2.2⟩
  have key : ∀ 𝔮 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ absNorm 𝔭 = p},
      Nat.card {x // g x = 𝔮} * P₀.inertiaDeg ℤ = Nat.card K.fixingSubgroup := by
    intro 𝔮
    have h𝔮 := mem_primes_over_of_abs_norm_eq_prime hp 𝔮.2.1 𝔮.2.2
    have := h𝔮.1
    have := h𝔮.2
    obtain ⟨Q, hQ⟩ := (inferInstance : Nonempty (𝔮.1.primesOver (𝓞 L)))
    have := hQ.1
    have := hQ.2
    have : Q.LiesOver (span {(p : ℤ)}) := .trans Q 𝔮.1 _
    rw [Ideal.inertiaDeg_eq_of_isGaloisGroup (span {(p : ℤ)}) P₀ Q (L ≃ₐ[ℚ] L),
      ← card_fiber_mul_inertia_deg_eq_card_fix K hp hd h𝔮 𝔮.2.2 hQ]
    congr 1
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.1.2.1.1, ⟨(congrArg Subtype.val x.2).symm⟩⟩
        invFun := fun Q => ⟨⟨Q.1, ?_, ?_⟩, ?_⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    · exact ⟨Q.2.1, .trans Q.1 𝔮.1 _⟩
    · exact exists_fixing_frob_of_abs_norm_under K hp ⟨Q.2.1, .trans Q.1 𝔮.1 _⟩ (by rw [← Ideal.over_def Q.1 𝔮.1]
                                                                                    omega)
    · exact Subtype.ext (Ideal.over_def Q.1 𝔮.1).symm
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv g), Nat.card_sigma, Finset.sum_mul]
  simp_rw [key]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, degreeOnePrimeCount, ← Nat.card_eq_fintype_card]

variable (L)

/-- Arithmetic Frobenius shares sum to one at every rational prime avoiding the discriminant. -/
theorem sum_arith_frob_share_eq_one {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr L) :
    ∑ c : L ≃ₐ[ℚ] L, arithmeticFrobeniusShare L c p = 1 := by
  simp only [arithmeticFrobeniusShare, hp, hd, not_false_eq_true, and_self, ↓reduceIte]
  rw [← Finset.sum_div, ← Nat.cast_sum, ← Finset.filter_true_of_mem fun c (_ : c ∈ Finset.univ) => trivial,
    ← card_primes_over_frob_pred_eq_sum hp hd, Nat.card_congr (Equiv.subtypeEquivRight fun P => ⟨And.left,
      fun h => ⟨h, (exists_arith_frob_of_mem_primes_over hp h).imp fun _ => And.intro trivial⟩⟩),
    div_self (Nat.cast_ne_zero.mpr (card_primes_over_prime_ne_zero hp))]

/-- Arithmetic Frobenius shares form a prime share distribution. -/
theorem arith_frob_share_distribution : IsPrimeShareDistribution (arithmeticFrobeniusShare L) := by
  refine ⟨fun c p => ?_, fun p => ?_, (Nat.divisors (discr L).natAbs).finite_toSet.subset fun p hp =>
    Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (not_not.mp fun hd => hp.2 (sum_arith_frob_share_eq_one L hp.1 hd)),
      Int.natAbs_ne_zero.mpr (discr_ne_zero L)⟩⟩
  · unfold arithmeticFrobeniusShare
    positivity
  · by_cases h : p.Prime ∧ ¬ (p : ℤ) ∣ discr L
    · exact (sum_arith_frob_share_eq_one L h.1 h.2).le
    · simp [arithmeticFrobeniusShare, h]

open scoped Classical in
/-- Expresses the degree one prime count of an intermediate field through the Frobenius shares of its fixing subgroup. -/
theorem degree_one_count_eq_sum_frob_shares (K : IntermediateField ℚ L) {p : ℕ} (hp : p.Prime)
    (hd : ¬ (p : ℤ) ∣ discr L) :
    (degreeOnePrimeCount K p : ℝ) = Module.finrank ℚ L / Nat.card K.fixingSubgroup *
      ∑ c ∈ (Finset.univ.filter (· ∈ K.fixingSubgroup)), arithmeticFrobeniusShare L c p := by
  have := int_span_nat_prime_is_maximal hp
  obtain ⟨⟨P₀, hP₀⟩⟩ : Nonempty ((span {(p : ℤ)}).primesOver (𝓞 L)) := inferInstance
  have h2 := congrArg (Nat.cast : ℕ → ℝ) (card_fixing_frob_mul_inertia_deg K hp hd hP₀)
  have := (Nat.cast_ne_zero (R := ℝ)).mpr (Nat.card_pos (α := K.fixingSubgroup)).ne'
  have := (Nat.cast_ne_zero (R := ℝ)).mpr (card_primes_over_prime_ne_zero (L := L) hp)
  simp only [arithmeticFrobeniusShare, hp, hd, not_false_eq_true, and_self, ↓reduceIte]
  rw [← Finset.sum_div, ← Nat.cast_sum, ← card_primes_over_frob_pred_eq_sum hp hd (· ∈ K.fixingSubgroup),
    ← card_primes_mul_inertia_deg_eq_finrank hp hd hP₀, Nat.cast_mul]
  grind

open scoped Classical in
/-- The degree one prime count in a Galois field equals its degree at completely split primes and zero at other unramified primes. -/
theorem degree_one_count_eq_ite_split {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr L) :
    (degreeOnePrimeCount L p : ℝ) = if p ∈ completelySplitPrimeSet L then (Module.finrank ℚ L : ℝ) else 0 := by
  have hg := card_primes_over_prime_ne_zero (L := L) hp
  have hr : degreeOnePrimeCount L p = Nat.card {P //
      P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧ IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun P =>
      ⟨fun h => have h' := mem_primes_over_of_abs_norm_eq_prime hp h.1 h.2
        ⟨h', (is_arith_frob_one_iff_abs_norm_eq hp h').mpr h.2⟩,
       fun h => ⟨h.1.1, (is_arith_frob_one_iff_abs_norm_eq hp h.1).mp h.2⟩⟩)
  simp only [completelySplitPrimeSet, arithmeticFrobeniusShare, Set.mem_setOf_eq, hp, hd, true_and, not_false_eq_true, ↓reduceIte, hr, div_eq_one_iff_eq ((Nat.cast_ne_zero (R := ℝ)).mpr hg), Nat.cast_inj]
  by_cases hex : ∃ P ∈ (span {(p : ℤ)}).primesOver (𝓞 L), IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P
  · obtain ⟨P₀, hP₀, h1⟩ := hex
    have e : Nat.card {P // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧ IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P} =
        Nat.card {P // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun P => ⟨And.left, fun hP => ⟨hP, by
        have := hP.1
        have := hP.2
        have := hP₀.1
        have := hP₀.2
        obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (span {(p : ℤ)}) P₀ P (L ≃ₐ[ℚ] L)
        simpa [hτ] using h1.conj τ⟩⟩)
    have hn := card_primes_mul_inertia_deg_eq_finrank hp hd hP₀
    rw [Nat.pow_right_injective hp.two_le (((abs_norm_eq_pow_inertia_deg hP₀).symm.trans
        ((is_arith_frob_one_iff_abs_norm_eq hp hP₀).mp h1)).trans (pow_one p).symm), mul_one] at hn
    simp_all
  · rw [Nat.card_eq_zero.mpr (Or.inl (Subtype.isEmpty_of_false fun P h => hex ⟨P, h⟩)), if_neg (Ne.symm hg),
      Nat.cast_zero]

end ShuktaAnalysis
end
end
end

section
@[expose] public section

namespace ShuktaAnalysis

open Real Filter

/-- The logarithmic prime mass in the interval from a scale to four times that scale equals the corresponding difference of Chebyshev theta. -/
theorem sum_log_primes_quad_window_eq_theta (Z : ℝ) (integerNodeProjectiveConv : 0 ≤ Z) :
    ∑ p ∈ (Finset.Ioc ⌊Z⌋₊ ⌊4 * Z⌋₊).filter Nat.Prime, Real.log p =
      Chebyshev.theta (4 * Z) - Chebyshev.theta Z := by
  rw [Chebyshev.theta, Chebyshev.theta, eq_sub_iff_add_eq, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_filter, add_comm, Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_le_floor (by linarith))]

/-- Eventually the Chebyshev theta increment from a scale to four times that scale is at least the scale. -/
theorem eventually_le_theta_quad_sub_theta : ∀ᶠ Z : ℝ in atTop,
    Z ≤ Chebyshev.theta (4 * Z) - Chebyshev.theta Z := by
  have h1 : (fun Z : ℝ => log (4 * Z + 2)) =o[atTop] id :=
    (isLittleO_log_id_atTop.comp_tendsto (tendsto_atTop_add_const_right _ 2
      (tendsto_id.const_mul_atTop four_pos))).trans_isBigO (.of_bound 6 (by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with Z hZ
        simp 
        grind))
  have hl : (fun Z : ℝ => log (4 * Z)) =o[atTop] fun Z => Z ^ (1 / 2 : ℝ) :=
    ((Asymptotics.isLittleO_const_left (c := log 4).2 (.inr (tendsto_norm_atTop_atTop.comp
      (tendsto_rpow_atTop (by norm_num))))).add (isLittleO_log_rpow_atTop (by norm_num))).congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with Z hZ
          rw [Real.log_mul (by norm_num) hZ.ne'])
      .rfl
  have h2 : (fun Z : ℝ => √Z * log (4 * Z)) =o[atTop] id :=
    ((Asymptotics.isBigO_refl (fun Z : ℝ => √Z) atTop).mul_isLittleO hl).congr' .rfl (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with Z hZ
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add' hZ (by norm_num)]
      norm_num)
  filter_upwards [(h1.add (h2.const_mul_left 4)).def (c := 1 / 4) (by norm_num),
    eventually_ge_atTop (6 : ℝ)] with Z h hZ
  have h4 := Chebyshev.theta_ge' (x := 4 * Z) (by linarith)
  have h5 := Chebyshev.theta_le_log4_mul_x (x := Z) (by linarith)
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h5
  rw [show √(4 * Z) = 2 * √Z by
    norm_num] at h4
  simp at h
  rw [abs_of_nonneg (add_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by norm_num)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by linarith))))), abs_of_nonneg (by linarith)] at h
  push_cast at h5
  nlinarith [Real.log_two_gt_d9]

end ShuktaAnalysis
end
end

section
@[expose] public section

namespace ShuktaAnalysis

open Real MeasureTheory Filter Topology

/-- Gives the logarithm of a prime as a complex coefficient and vanishes at other integers. -/
noncomputable def primeLogCoeff (n : ℕ) : ℂ := if n.Prime then (Real.log n : ℂ) else 0

/-- Subtracts the prime supported logarithmic coefficient from the von Mangoldt coefficient. -/
noncomputable def higherPrimePowerLogCoeff : ℕ → ℂ :=
  (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) - primeLogCoeff

lemma lseries_summable_prime_log_coeff {s : ℂ} (hs : 1 < s.re) : LSeriesSummable primeLogCoeff s :=
  Summable.of_norm_bounded (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm
    fun n => LSeries.norm_term_le s (by
      unfold primeLogCoeff
      split_ifs with hn <;> simp [ArithmeticFunction.vonMangoldt_apply_prime, hn])

lemma tsum_prime_log_eq_lseries (s : ℂ) :
    ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-s) = LSeries primeLogCoeff s := by
  rw [LSeries, ← tsum_subtype_eq_of_support_subset (s := {n : ℕ | n.Prime}) fun n hn => by
    by_contra h
    simp at h
    exact hn (by simp [LSeries.term_def, primeLogCoeff, h])]
  exact tsum_congr fun p => by
    simp [primeLogCoeff, p.2, p.2.ne_zero, Complex.cpow_neg, div_eq_mul_inv]

lemma higher_prime_power_log_coeff_apply (p : Nat.Primes) (k : ℕ) :
    higherPrimePowerLogCoeff ((p : ℕ) ^ (k + 2)) = (Real.log p : ℂ) := by
  have hnp : ¬ ((p : ℕ) ^ (k + 2)).Prime := Nat.Prime.not_prime_pow (by omega)
  simp [higherPrimePowerLogCoeff, primeLogCoeff, hnp, ArithmeticFunction.vonMangoldt_apply_pow,
    ArithmeticFunction.vonMangoldt_apply_prime p.prop]

lemma prime_power_log_coeff_eq_zero {n : ℕ}
    (hn : n ∉ Set.range fun x : Nat.Primes × ℕ => (x.1 : ℕ) ^ (x.2 + 2)) :
    higherPrimePowerLogCoeff n = 0 := by
  by_cases hΛ : ArithmeticFunction.vonMangoldt n = 0
  · have hnp : ¬ n.Prime := fun hp => by
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp] at hΛ
      exact (Real.log_pos (by exact_mod_cast hp.one_lt)).ne' hΛ
    simp [higherPrimePowerLogCoeff, primeLogCoeff, hΛ, hnp]
  · obtain ⟨p, k, hp, hk, rfl⟩ :=
      (isPrimePow_nat_iff _).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
    rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hCastUpper
    · simp [higherPrimePowerLogCoeff, primeLogCoeff, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · exact absurd ⟨(⟨p, hp⟩, k - 2), by simp_all⟩ hn

/-- The Dirichlet series supported on proper prime powers converges absolutely for real arguments greater than one half. -/
lemma lseries_summable_higher_prime_powers {y : ℝ} (hy : 1 / 2 < y) :
    LSeriesSummable higherPrimePowerLogCoeff y := by
  refine Summable.of_norm ?_
  set g : Nat.Primes × ℕ → ℕ := fun x => (x.1 : ℕ) ^ (x.2 + 2) with hg
  have hginj : Function.Injective g := by
    rintro ⟨p, k⟩ ⟨q, j⟩ h
    obtain ⟨h1, h2⟩ := Nat.Prime.pow_inj (m := k + 1) (n := j + 1) p.prop q.prop h
    simp 
    exact ⟨Subtype.ext h1, by omega⟩
  refine (hginj.summable_iff fun n hn => ?_).mp ?_
  · rcases eq_or_ne n 0 with rfl | h0
    · simp
    · rw [LSeries.term_of_ne_zero h0, prime_power_log_coeff_eq_zero hn, zero_div, norm_zero]
  set a : Nat.Primes → ℝ := fun p => ‖LSeries.term primeLogCoeff ((2 * y : ℝ) : ℂ) p‖
  set r : ℝ := (2 : ℝ) ^ y
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by linarith)
  have ha : Summable a :=
    (lseries_summable_prime_log_coeff (by simp
                                          linarith)).norm.comp_injective Subtype.val_injective
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_)
    (ha.mul_of_nonneg (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr)) (fun _ => norm_nonneg _) (fun _ => by positivity))
  obtain ⟨p, k⟩ := x
  have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.two_le
  set q : ℝ := ((p : ℕ) : ℝ) ^ y
  have hq : r ≤ q := by bound
  have hr0 : 0 < r := by linarith
  simp only [Function.comp, g, a, LSeries.norm_term_eq, ite_eq_right (pow_ne_zero _ p.prop.ne_zero), ite_eq_right p.prop.ne_zero,
    higher_prime_power_log_coeff_apply, primeLogCoeff, ite_eq_left p.prop, Complex.ofReal_re, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have e1 : (((p : ℕ) ^ (k + 2) : ℕ) : ℝ) ^ y = q ^ 2 * q ^ k := by
    rw [Nat.cast_pow, ← Real.rpow_pow_comm (by positivity), ← pow_add, add_comm]
  have e2 : ((p : ℕ) : ℝ) ^ (2 * y) = q ^ 2 := by
    rw [mul_comm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_mul_natCast (by positivity)]
  rw [e1, e2, inv_pow, ← div_eq_mul_inv, div_div]
  gcongr

/-- The logarithmic prime series equals the negative zeta logarithmic derivative minus a remainder analytic to the right of one half. -/
theorem exists_analytic_prime_power_remainder :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re} ∧
      ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
        -deriv riemannZeta w / riemannZeta w - h w := by
  have habs :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
      lseries_summable_higher_prime_powers hy
  refine ⟨LSeries higherPrimePowerLogCoeff, (LSeries_analyticOnNhd _).mono fun w hw => ?_, fun w hw => ?_⟩
  · exact habs.trans_lt (by simp_all)
  · rw [tsum_prime_log_eq_lseries, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hw,
      higherPrimePowerLogCoeff, LSeries_sub (ArithmeticFunction.LSeriesSummable_vonMangoldt hw)
        (lseries_summable_prime_log_coeff hw)]
    ring

theorem analyticAt_zeta_log_deriv {w : ℂ} (hw : w ≠ 1) (h0 : riemannZeta w ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ => deriv riemannZeta z / riemannZeta z) w := by
  have hζ :=
    (DifferentiableOn.analyticOnNhd (fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt)
      isOpen_compl_singleton) w hw
  fun_prop

/-- The negative logarithmic derivative of the Riemann zeta function is a simple pole term plus an analytic remainder near one. -/
theorem exists_zeta_log_deriv_pole_remainder :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 1 ∧
      ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w := by
  set Z : ℂ → ℂ := Function.update (fun w => (w - 1) * riemannZeta w) 1 1 with hZ
  have hE : ∀ w : ℂ, w ≠ 1 → Z =ᶠ[𝓝 w] fun u => (u - 1) * riemannZeta u := fun w hw => by
    filter_upwards [isOpen_compl_singleton.mem_nhds hw] with u hu
    simp_all
  have hZc : ContinuousAt Z 1 := by
    rw [hZ, continuousAt_update_same]
    exact riemannZeta_residue_one
  have hA : AnalyticAt ℂ Z 1 := by
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hZc
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hw)).congr_of_eventuallyEq
      (hE w hw)
  have h1 : Z 1 ≠ 0 := by simp_all
  refine ⟨fun w => -(deriv Z w / Z w), (hA.deriv.div hA h1).neg, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (hZc.eventually_ne h1), self_mem_nhdsWithin] with w hz hw
  have hd : deriv Z w = riemannZeta w + (w - 1) * deriv riemannZeta w := by
    rw [(hE w hw).deriv_eq]
    have h1 := (hasDerivAt_id w).sub_const 1
    have h2 : HasDerivAt (fun u : ℂ => (u - 1) * riemannZeta u)
        (1 * riemannZeta w + (w - 1) * deriv riemannZeta w) w :=
      h1.mul (differentiableAt_riemannZeta hw).hasDerivAt
    rw [h2.deriv]
    ring
  grind

end ShuktaAnalysis
end
end

section
@[expose] public section

namespace ShuktaAnalysis

open Real Filter Topology

/-- Gives each prime its logarithm times the prime raised to the negative shifted exponent. -/
noncomputable def shiftedPrimeLogWeight (ε : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then Real.log n * (n : ℝ) ^ (-(1 + ε)) else 0

theorem shifted_prime_log_weight_nonneg (ε : ℝ) (n : ℕ) : 0 ≤ shiftedPrimeLogWeight ε n := by
  unfold shiftedPrimeLogWeight
  positivity

theorem summable_shifted_prime_log_weight {ε : ℝ} (hε : 0 < ε) : Summable (shiftedPrimeLogWeight ε) := by
  refine .of_nonneg_of_le (shifted_prime_log_weight_nonneg ε) (fun n => ?_)
    ((Real.summable_nat_rpow.mpr (by linarith : -(1 + ε / 2) < -1)).mul_left (2 / ε))
  unfold shiftedPrimeLogWeight
  split_ifs with hn
  · have h0 : (0 : ℝ) < n := by exact_mod_cast hn.pos
    calc log n * (n : ℝ) ^ (-(1 + ε)) ≤ (n : ℝ) ^ (ε / 2) / (ε / 2) * (n : ℝ) ^ (-(1 + ε)) := by
          gcongr
          exact Real.log_le_rpow_div h0.le (by linarith)
      _ = 2 / ε * (n : ℝ) ^ (-(1 + ε / 2)) := by
          rw [show -(1 + ε / 2) = ε / 2 + -(1 + ε) by ring, Real.rpow_add h0]
          ring
  positivity

theorem ofReal_tsum_prime_weight_c6 (a : ℕ → ℝ) (ε : ℝ) :
    ((∑' n : ℕ, if n.Prime then a n * (n : ℝ) ^ (-(1 + ε)) else 0 : ℝ) : ℂ) =
      ∑' p : Nat.Primes, (a p : ℂ) * (p : ℂ) ^ (-((1 + ε : ℝ) : ℂ)) := by
  rw [Complex.ofReal_tsum, ← tsum_subtype_eq_of_support_subset (s := {n : ℕ | n.Prime}) fun n hn => by
    simp_all]
  refine tsum_congr fun p => ?_
  simp only [show Nat.Prime (p : ℕ) from p.2, ↓reduceIte]
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (Nat.cast_nonneg _)]
  simp

/-- The real sum of shifted prime logarithmic weights agrees with the complex prime series at the same real exponent. -/
theorem ofReal_tsum_shifted_prime_log_weight (ε : ℝ) :
    ((∑' n, shiftedPrimeLogWeight ε n : ℝ) : ℂ) =
      ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-((1 + ε : ℝ) : ℂ)) :=
  ofReal_tsum_prime_weight_c6 (fun n => Real.log n) ε

/-- As the positive shift tends to zero, the sum of prime logarithmic weights is bounded by a constant times its reciprocal. -/
theorem eventually_tsum_prime_log_weight_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∑' n, shiftedPrimeLogWeight ε n ≤ C / ε := by
  obtain ⟨h, hh, hsum⟩ := exists_analytic_prime_power_remainder
  obtain ⟨R, hR, hR'⟩ := exists_zeta_log_deriv_pole_remainder
  have hw : Tendsto (fun ε : ℝ => ((1 + ε : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).tendsto' 0 1
      (by simp)).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        aesop⟩
  refine ⟨1 + (‖R 1 - h 1‖ + 1), by positivity, ?_⟩
  filter_upwards [hw.eventually (hR'.and (((hR.continuousAt.sub (hh 1 (by norm_num)).continuousAt).norm.eventually
    (eventually_lt_nhds (lt_add_one _))).filter_mono nhdsWithin_le_nhds)), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with ε ⟨heq, hb⟩ hε h1
  have key : ((∑' n, shiftedPrimeLogWeight ε n : ℝ) : ℂ) =
      1 / (ε : ℂ) + (R ((1 + ε : ℝ) : ℂ) - h ((1 + ε : ℝ) : ℂ)) := by
    rw [ofReal_tsum_shifted_prime_log_weight, hsum _ (by simp_all), heq]
    push_cast
    ring
  have h2 : ‖1 / (ε : ℂ)‖ = 1 / ε := by simp [hε.le]
  calc _ ≤ ‖((∑' n, shiftedPrimeLogWeight ε n : ℝ) : ℂ)‖ :=
        (Real.le_norm_self _).trans_eq (Complex.norm_real _).symm
    _ ≤ ‖1 / (ε : ℂ)‖ + ‖R ((1 + ε : ℝ) : ℂ) - h ((1 + ε : ℝ) : ℂ)‖ := by rw [key]
                                                                          exact norm_add_le _ _
    _ ≤ 1 / ε + (‖R 1 - h 1‖ + 1) := by bound
    _ ≤ _ := by
      rw [add_div, add_le_add_iff_left, le_div_iff₀ hε]
      nlinarith [norm_nonneg (R 1 - h 1), (show ε < 1 from h1)]

end ShuktaAnalysis
end
end

section
@[expose] public section

namespace ShuktaAnalysis

open Filter Ideal NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- Gives the inverse complex power of the absolute norm when that norm is prime and zero otherwise. -/
noncomputable def primeNormIdealTerm (P : Ideal (𝓞 K)) (w : ℂ) : ℂ :=
  if (absNorm P).Prime then (absNorm P : ℂ) ^ (-w) else 0

/-- Inverse powers of the absolute norms of nonzero prime ideals are summable for real exponents greater than one. -/
theorem summable_prime_ideal_norm_rpow {s : ℝ} (hs : 1 < s) :
    Summable fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦ (absNorm P.1 : ℝ) ^ (-s) :=
  (summable_ideal_absNorm_rpow K hs).comp_injective
    (i := fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      (⟨P.1, P.2.2⟩ : {I : Ideal (𝓞 K) // I ≠ ⊥}))
    fun P Q h ↦ by
      aesop

/-- The prime norm ideal terms are summable in the half plane of absolute convergence. -/
theorem summable_prime_norm_ideal_terms {w : ℂ} (hw : 1 < w.re) :
    Summable fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦ primeNormIdealTerm K P.1 w := by
  refine (summable_prime_ideal_norm_rpow K hw).of_norm_bounded fun P ↦ ?_
  unfold primeNormIdealTerm
  split_ifs
  · rw [Complex.norm_natCast_cpow_of_pos (absNorm_nonzero_ideal_pos K ⟨P.1, P.2.2⟩), Complex.neg_re]
  · rw [norm_zero]
    positivity
/-- Represents a nonzero prime ideal whose absolute norm is a rational prime. -/
abbrev PrimeNormIdeal : Type _ :=
  {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} // (absNorm P.1).Prime}

/-- Returns the rational prime given by the absolute norm of a prime norm ideal. -/
noncomputable def primeNormIdealPrime (x : PrimeNormIdeal K) : Nat.Primes := ⟨absNorm x.1.1, x.2⟩

/-- Identifies the fiber over a rational prime with the prime ideals of that absolute norm. -/
noncomputable def primeNormIdealFiberEquiv (p : Nat.Primes) :
    {x : PrimeNormIdeal K // primeNormIdealPrime K x = p} ≃
      {P : Ideal (𝓞 K) // P.IsPrime ∧ absNorm P = p} where
  toFun x := ⟨x.1.1.1, x.1.1.2.1, congrArg Subtype.val x.2⟩
  invFun P := ⟨⟨⟨P.1, P.2.1, ideal_ne_bot_of_absNorm_ne_zero K P.2.2 p.2.ne_zero⟩, by rw [P.2.2]; exact p.2⟩,
    Subtype.ext P.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance finite_prime_norm_ideal_fiber (p : Nat.Primes) :
    Finite {x : PrimeNormIdeal K // primeNormIdealPrime K x = p} := by
  have : Finite {P : Ideal (𝓞 K) // P.IsPrime ∧ absNorm P = p} :=
    Finite.of_injective (fun P ↦ (⟨P.1, P.2.2⟩ : {I : Ideal (𝓞 K) // absNorm I = p}))
      fun P Q h ↦ Subtype.ext (by simp_all)
  exact Finite.of_equiv _ (primeNormIdealFiberEquiv K p).symm

/-- Grouping nonzero prime ideal terms by their prime norms gives a rational prime series weighted by degree one prime counts. -/
theorem tsum_prime_norm_ideal_eq_prime_count {w : ℂ} (hw : 1 < w.re) :
    ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, primeNormIdealTerm K P.1 w =
      ∑' p : Nat.Primes, (degreeOnePrimeCount K p : ℂ) * (p : ℂ) ^ (-w) := by
  have h1 : ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, primeNormIdealTerm K P.1 w =
      ∑' x : PrimeNormIdeal K, (absNorm x.1.1 : ℂ) ^ (-w) := by
    rw [← Subtype.val_injective.tsum_eq (f := fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      primeNormIdealTerm K P.1 w) fun P hP ↦ ?_]
    · exact tsum_congr fun x ↦ by grind [primeNormIdealTerm]
    · by_contra h
      apply hP
      have hn : ¬ (absNorm P.1).Prime := by simp_all
      simp [primeNormIdealTerm, hn]
  have hs : Summable fun x : PrimeNormIdeal K ↦ (absNorm x.1.1 : ℂ) ^ (-w) := by
    refine ((summable_prime_ideal_norm_rpow K hw).comp_injective Subtype.val_injective).of_norm_bounded
      fun x ↦ ?_
    rw [Complex.norm_natCast_cpow_of_pos (absNorm_nonzero_ideal_pos K ⟨x.1.1, x.1.2.2⟩), Complex.neg_re]
    rfl
  have h2 := ((Equiv.sigmaFiberEquiv (primeNormIdealPrime K)).hasSum_iff.mpr hs.hasSum).sigma
    fun p ↦ Summable.of_finite.hasSum
  rw [h1, ← h2.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  refine (tsum_congr (fun y ↦ by
    have h3 : absNorm y.1.1.1 = (p : ℕ) := congrArg Subtype.val y.2
    show (absNorm y.1.1.1 : ℂ) ^ (-w) = _
    rw [h3])).trans ?_
  rw [tsum_const, nsmul_eq_mul, Nat.card_congr (primeNormIdealFiberEquiv K p)]
  rfl

end ShuktaAnalysis
end
end

section
@[expose] public section

namespace ShuktaAnalysis

open Real MeasureTheory Filter Topology NumberField


/-- The Dedekind zeta function is the exponential of the degree one prime series plus a holomorphic remainder on the stated half planes. -/
theorem exists_dedekind_zeta_prime_log (K : Type*) [Field K] [NumberField K] :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      dedekindZeta K w =
        Complex.exp (∑' p : Nat.Primes, (degreeOnePrimeCount K p : ℂ) * (p : ℂ) ^ (-w) + h w) := by
  refine ⟨fun w ↦ ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, eulerLogRemainder K P.1 w,
    differentiableOn_euler_log_remainder K, fun w hw ↦ ?_⟩
  rw [← exp_tsum_prime_logs_eq_dedekind_zeta K hw, ← tsum_prime_norm_ideal_eq_prime_count K hw,
    ← (summable_prime_norm_ideal_terms K hw).tsum_add (summable_euler_log_remainder K (by linarith))]
  simp only [eulerLogRemainder, primeNormIdealTerm]
  ring

end ShuktaAnalysis
end
end


section
@[expose] public section

namespace ShuktaAnalysis

open Real Filter Topology NumberField

variable (L : Type*) [Field L] [NumberField L]

open scoped Classical in
/-- Gives the inverse shifted power on completely split primes and zero elsewhere. -/
noncomputable def shiftedSplitPrimeWeight (ε : ℝ) (n : ℕ) : ℝ :=
  if n ∈ completelySplitPrimeSet L then (n : ℝ) ^ (-(1 + ε)) else 0

/-- Weights a rational prime by its degree one prime count times its inverse shifted power. -/
noncomputable def shiftedDegreeOnePrimeWeight (ε : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then (degreeOnePrimeCount L n : ℝ) * (n : ℝ) ^ (-(1 + ε)) else 0

theorem summable_shifted_split_prime_weight {ε : ℝ} (hε : 0 < ε) : Summable (shiftedSplitPrimeWeight L ε) :=
  .of_nonneg_of_le (fun n => by unfold shiftedSplitPrimeWeight
                                positivity)
    (fun n => by unfold shiftedSplitPrimeWeight
                 bound)
    (Real.summable_nat_rpow.mpr (by linarith : -(1 + ε) < -1))

/-- The real sum of shifted degree one prime weights agrees with its complex prime series. -/
theorem ofReal_tsum_degree_one_prime_weight (ε : ℝ) :
    ((∑' n, shiftedDegreeOnePrimeWeight L ε n : ℝ) : ℂ) =
      ∑' p : Nat.Primes, (degreeOnePrimeCount L p : ℂ) * (p : ℂ) ^ (-((1 + ε : ℝ) : ℂ)) := by
  exact_mod_cast ofReal_tsum_prime_weight_c6 (fun n => (degreeOnePrimeCount L n : ℝ)) ε

/-- Lists the rational prime factors of the absolute discriminant of the number field. -/
noncomputable def discriminantPrimeFactors : Finset ℕ :=
  (discr L).natAbs.primeFactors

theorem mem_discriminant_prime_factors {n : ℕ} : n ∈ discriminantPrimeFactors L ↔ n.Prime ∧ (n : ℤ) ∣ discr L := by
  simp [discriminantPrimeFactors, Int.ofNat_dvd_left, discr_ne_zero]

open scoped Classical in
/-- For a Galois field, the degree one prime weight decomposes into the field degree times the split weight and a discriminant supported term. -/
theorem degree_one_weight_eq_split_add_ramified [IsGalois ℚ L] (ε : ℝ) (n : ℕ) :
    shiftedDegreeOnePrimeWeight L ε n = Module.finrank ℚ L * shiftedSplitPrimeWeight L ε n +
      if n ∈ discriminantPrimeFactors L then shiftedDegreeOnePrimeWeight L ε n else 0 := by
  by_cases hD : n ∈ discriminantPrimeFactors L
  · have hs : n ∉ completelySplitPrimeSet L := by
      rintro ⟨_, h⟩
      simp [arithmeticFrobeniusShare, ((mem_discriminant_prime_factors L).1 hD).2] at h
    simp [shiftedSplitPrimeWeight, hs, hD]
  · simp only [hD, add_zero]
    by_cases hp : n.Prime
    · simp only [shiftedDegreeOnePrimeWeight, hp, degree_one_count_eq_ite_split L hp
        fun h => hD ((mem_discriminant_prime_factors L).2 ⟨hp, h⟩), shiftedSplitPrimeWeight]
      simp
    · have hs : n ∉ completelySplitPrimeSet L := fun h => hp h.1
      simp [shiftedDegreeOnePrimeWeight, shiftedSplitPrimeWeight, hp, hs]

open scoped Classical in
/-- For a Galois field, the total degree one prime weight splits into a degree scaled split prime sum and a finite discriminant contribution. -/
theorem tsum_degree_one_weight_eq_split_add [IsGalois ℚ L] {ε : ℝ} (hε : 0 < ε) :
    ∑' n, shiftedDegreeOnePrimeWeight L ε n =
      Module.finrank ℚ L * ∑' n, shiftedSplitPrimeWeight L ε n + ∑ n ∈ discriminantPrimeFactors L, shiftedDegreeOnePrimeWeight L ε n := by
  have hfin : ∀ n ∉ discriminantPrimeFactors L,
      (if n ∈ discriminantPrimeFactors L then shiftedDegreeOnePrimeWeight L ε n else 0) = 0 := by simp_all
  rw [tsum_congr (degree_one_weight_eq_split_add_ramified L ε), Summable.tsum_add ((summable_shifted_split_prime_weight L hε).mul_left _)
    (summable_of_ne_finset_zero hfin), tsum_mul_left, tsum_eq_sum hfin]
  simp

/-- The field degree times the split prime sum differs from the logarithm of the reciprocal shift by a bounded amount near zero. -/
theorem split_prime_tsum_log_inv_asymptotic [IsGalois ℚ L] :
    ∃ K : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |Module.finrank ℚ L * ∑' n, shiftedSplitPrimeWeight L ε n - Real.log (1 / ε)| ≤ K := by
  obtain ⟨h, hh, heq⟩ := exists_dedekind_zeta_prime_log L
  set ρ : ℝ := ‖((dedekindZeta_residue L : ℝ) : ℂ)‖
  have hρ : ρ ≠ 0 := by simp [ρ, dedekindZeta_residue_ne_zero L]
  have hw1 : Tendsto (fun ε : ℝ => 1 + ε) (𝓝[>] 0) (𝓝[>] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto' 0 1 (by simp)).mono_left
      nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with ε hε
                             simp_all⟩
  have hb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖h ((1 + ε : ℝ) : ℂ)‖ < ‖h 1‖ + 1 :=
    (((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).tendsto' 0 1
      (by simp)).mono_left nhdsWithin_le_nhds).eventually
      ((hh.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num))).continuousAt.norm.eventually (eventually_lt_nhds (lt_add_one _)))
  refine ⟨(|Real.log ρ| + 1) + (‖h 1‖ + 1) + ∑ n ∈ discriminantPrimeFactors L, (degreeOnePrimeCount L n : ℝ), ?_⟩
  filter_upwards [(Metric.tendsto_nhds.mp ((Real.continuousAt_log hρ).tendsto.comp
    ((tendsto_sub_one_mul_dedekindZeta_nhdsGT L).comp hw1).norm)) 1 one_pos, hb, self_mem_nhdsWithin] with ε hl hb hε
  have hε : (0 : ℝ) < ε := hε
  have hnorm : ‖dedekindZeta L ((1 + ε : ℝ) : ℂ)‖ =
      Real.exp (∑' n, shiftedDegreeOnePrimeWeight L ε n + (h ((1 + ε : ℝ) : ℂ)).re) := by
    rw [heq _ (by simp_all), ← ofReal_tsum_degree_one_prime_weight, Complex.norm_exp, Complex.add_re,
      Complex.ofReal_re]
  have hl' : |Real.log ε + Real.log ‖dedekindZeta L ((1 + ε : ℝ) : ℂ)‖ - Real.log ρ| < 1 := by
    rw [← Real.log_mul hε.ne' (by simp_all), ← Real.dist_eq]
    simpa [abs_of_pos hε] using hl
  rw [hnorm, Real.log_exp] at hl'
  have hD0 := Finset.sum_nonneg fun n (_ : n ∈ discriminantPrimeFactors L) => (show 0 ≤ shiftedDegreeOnePrimeWeight L ε n by
    unfold shiftedDegreeOnePrimeWeight
    positivity)
  have hD1 := Finset.sum_le_sum fun n (_ : n ∈ discriminantPrimeFactors L) => (show shiftedDegreeOnePrimeWeight L ε n ≤ degreeOnePrimeCount L n by
    unfold shiftedDegreeOnePrimeWeight
    split_ifs with hp
    · exact mul_le_of_le_one_right (Nat.cast_nonneg _)
        (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le) (by linarith))
    simp)
  have hre := abs_le.1 ((Complex.abs_re_le_norm (h ((1 + ε : ℝ) : ℂ))).trans hb.le)
  rw [one_div, Real.log_inv, abs_le]
  have hD := tsum_degree_one_weight_eq_split_add L hε
  grind

end ShuktaAnalysis
end
end
section
@[expose] public section

namespace ShuktaAnalysis

open Real Filter Topology NumberField

variable (L : Type*) [Field L] [NumberField L]

open scoped Classical in
/-- Gives the reciprocal of a completely split prime in the specified power window and zero elsewhere. -/
noncomputable def splitPrimeWindowReciprocal (x A B : ℝ) (m : ℕ) : ℝ :=
  if m ∈ Finset.Icc ⌈x ^ A⌉₊ ⌊x ^ B⌋₊ then (if m ∈ completelySplitPrimeSet L then (1 : ℝ) / m else 0) else 0

/-- Error from changing the exponent of the split prime weights is bounded by the reciprocal window weight and two logarithmic prime tails. -/
theorem split_prime_weight_sub_le_window {x A B ε M : ℝ} (hx : 1 < x) (hA : 0 < A) (hB : 0 < B) (he : 0 < ε)
    (hM : 1 ≤ M) (m : ℕ) :
    shiftedSplitPrimeWeight L ε m - shiftedSplitPrimeWeight L (M * ε) m ≤
      M * ε * rexp 1 * shiftedPrimeLogWeight (1 / (A * log x)) m + splitPrimeWindowReciprocal L x A B m +
        1 / (B * log x) * shiftedPrimeLogWeight ε m := by
  classical
  have hl := Real.log_pos hx
  have h2 : 0 ≤ splitPrimeWindowReciprocal L x A B m := by
    unfold splitPrimeWindowReciprocal
    positivity
  have h1 := mul_nonneg (by positivity : (0 : ℝ) ≤ M * ε * rexp 1)
    (shifted_prime_log_weight_nonneg (1 / (A * log x)) m)
  have h3 := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (B * log x)) (shifted_prime_log_weight_nonneg ε m)
  by_cases hs : m ∈ completelySplitPrimeSet L
  swap
  · simp only [shiftedSplitPrimeWeight, hs, ↓reduceIte]
    linarith
  have hp := hs.1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hp.pos
  have hlm : 0 < log m := Real.log_pos (by exact_mod_cast hp.one_lt)
  simp only [shiftedSplitPrimeWeight, shiftedPrimeLogWeight, hs, hp, ↓reduceIte, Real.rpow_def_of_pos hm0] at h1 h3 ⊢
  have hE : rexp (-log m) = 1 / m := by rw [Real.exp_neg, Real.exp_log hm0, one_div]
  have e1 : rexp (log m * -(1 + ε)) ≤ rexp (-log m) := Real.exp_le_exp.2 (by nlinarith)
  have h0 := Real.exp_pos (log m * -(1 + M * ε))
  rcases lt_or_ge (m : ℝ) (x ^ A) with hlt | hge
  · have hq : log m * (1 / (A * log x)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity), ← Real.log_rpow (by linarith)]
      bound
    have e2 : rexp (-log m) * (1 - log m * (M * ε)) ≤ rexp (log m * -(1 + M * ε)) := by
      rw [show log m * -(1 + M * ε) = -log m + -(log m * (M * ε)) by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(log m * (M * ε)))])
        (Real.exp_pos _).le
    have e3 : rexp (-log m) ≤ rexp 1 * rexp (log m * -(1 + 1 / (A * log x))) := by
      rw [← Real.exp_add]
      bound
    nlinarith
  rcases le_or_gt (m : ℝ) (x ^ B) with hle | hgt
  · have : splitPrimeWindowReciprocal L x A B m = 1 / m := by
      simp [splitPrimeWindowReciprocal, hs, Finset.mem_Icc, Nat.ceil_le.mpr hge, Nat.le_floor hle,
    and_self, ↓reduceIte]
    linarith
  · have hq : B * log x < log m := by
      rw [← Real.log_rpow (by linarith)]
      bound
    have : rexp (log m * -(1 + ε)) ≤ 1 / (B * log x) * (log m * rexp (log m * -(1 + ε))) := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      nlinarith [Real.exp_pos (log m * -(1 + ε))]
    linarith

theorem pow_floor_logb_two_le_lt_twice {r : ℝ} (hr : 1 ≤ r) :
    (2 : ℝ) ^ ⌊logb 2 r⌋₊ ≤ r ∧ r < 2 * (2 : ℝ) ^ ⌊logb 2 r⌋₊ := by
  have hr0 : 0 < r := by linarith
  refine ⟨by simpa using (Real.le_logb_iff_rpow_le one_lt_two hr0).1 (Nat.floor_le (Real.logb_nonneg one_lt_two hr)), ?_⟩
  have := (Real.logb_lt_iff_lt_rpow one_lt_two hr0).1 (Nat.lt_floor_add_one (logb 2 r))
  rwa [← Nat.cast_succ, Real.rpow_natCast, pow_succ'] at this

open scoped Classical in
/-- A dyadic subwindow carries at least the total reciprocal mass lower bound divided by the number of dyadic windows. -/
theorem exists_dyadic_window_reciprocal_mass (P : Set ℕ) {y X c : ℝ} (hy : 1 ≤ y) (hX : y ≤ X)
    (hc : c ≤ ∑ q ∈ Finset.Icc ⌈y⌉₊ ⌊X⌋₊ with q ∈ P, (1 : ℝ) / q) :
    ∃ Y, y ≤ Y ∧ Y ≤ X ∧ c / (⌊logb 2 (X / y)⌋₊ + 1) ≤ ∑ q ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊ with q ∈ P, (1 : ℝ) / q := by
  set J := ⌊logb 2 (X / y)⌋₊
  have h0 : 0 < y := by linarith
  have hmem : ∀ q ∈ (Finset.Icc ⌈y⌉₊ ⌊X⌋₊).filter (· ∈ P), y ≤ q ∧ (q : ℝ) ≤ X := fun q hq => by
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    exact ⟨Nat.ceil_le.mp hq.1.1, (Nat.le_floor_iff (by linarith)).mp hq.1.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : ℕ => ⌊logb 2 (q / y)⌋₊) (t := Finset.range (J + 1))
    fun q hq => Finset.mem_range_succ_iff.2 (Nat.floor_le_floor (Real.logb_le_logb_of_le one_lt_two
      (div_pos (by grind) h0) (div_le_div_of_nonneg_right (hmem q hq).2 h0.le)))] at hc
  have hJ : ∑ _j ∈ Finset.range (J + 1), c / ((J : ℝ) + 1) = c := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    grind
  obtain ⟨j, hj, hle⟩ := Finset.exists_le_of_sum_le Finset.nonempty_range_add_one (hJ.trans_le (hc.trans
    (Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Icc ⌈(2 : ℝ) ^ j * y⌉₊
      ⌊2 * ((2 : ℝ) ^ j * y)⌋₊ |>.filter (· ∈ P)) (fun q hq => by
        simp only [Finset.mem_filter] at hq ⊢
        obtain ⟨hlo, hhi⟩ := pow_floor_logb_two_le_lt_twice ((one_le_div h0).mpr (hmem q (Finset.mem_filter.2 hq.1)).1)
        rw [hq.2, le_div_iff₀ h0] at hlo
        rw [hq.2, div_lt_iff₀ h0] at hhi
        exact ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.mpr hlo, Nat.le_floor (by linarith)⟩, hq.1.2⟩)
      fun q _ _ => by positivity)))
  have hjJ := Finset.mem_range_succ_iff.1 hj
  refine ⟨_, le_mul_of_one_le_left h0.le (one_le_pow₀ one_le_two), ?_, hle⟩
  calc (2 : ℝ) ^ j * y ≤ 2 ^ J * y := by bound
    _ ≤ X := (le_div_iff₀ h0).1 (pow_floor_logb_two_le_lt_twice ((one_le_div h0).2 hX)).1

variable [IsGalois ℚ L]

theorem tendsto_div_log_nhdsWithin_zero {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => b / log x) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa [div_eq_mul_inv] using Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul b
  · filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_pos hb (Real.log_pos hx)

/-- Completely split primes in a Galois number field have reciprocal mass bounded below in suitable power windows. -/
theorem split_primes_have_power_window_mass : HasReciprocalMassInPowerWindows (completelySplitPrimeSet L) := by
  classical
  intro A hA
  obtain ⟨K, hK⟩ := split_prime_tsum_log_inv_asymptotic L
  obtain ⟨C, hC, hCe⟩ := eventually_tsum_prime_log_weight_le
  have hn1 : (1 : ℝ) ≤ Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  set M := rexp (3 * Module.finrank ℚ L + 2 * max K 0)
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  set a := 1 / (M * rexp 1 * C * A) with ha
  have ha0 : 0 < a := by positivity
  set B := C / a + 1 with hB
  refine ⟨B, 1, one_pos, ?_⟩
  have t1 := tendsto_div_log_nhdsWithin_zero ha0
  filter_upwards [t1.eventually hK, (tendsto_div_log_nhdsWithin_zero (by positivity : 0 < M * a)).eventually hK,
    t1.eventually hCe, (tendsto_div_log_nhdsWithin_zero (by positivity : (0 : ℝ) < 1 / A)).eventually hCe,
    eventually_gt_atTop 1] with x h1 h2 h3 h4 hx
  have hl := Real.log_pos hx
  rw [mul_div_assoc] at h2
  rw [div_div] at h4
  set ε := a / log x with he
  have he0 : 0 < ε := div_pos ha0 hl
  have hs1 := summable_shifted_split_prime_weight L he0
  have hs2 := summable_shifted_split_prime_weight L (mul_pos (by positivity : 0 < M) he0)
  have hZ : ∀ m ∉ Finset.Icc ⌈x ^ A⌉₊ ⌊x ^ B⌋₊, splitPrimeWindowReciprocal L x A B m = 0 := fun m hm => by
    grind [splitPrimeWindowReciprocal]
  have hR : Summable (splitPrimeWindowReciprocal L x A B) := summable_of_ne_finset_zero hZ
  have hsa := (summable_shifted_prime_log_weight (by positivity : (0 : ℝ) < 1 / (A * log x))).mul_left
    (M * ε * rexp 1)
  have hsb := (summable_shifted_prime_log_weight he0).mul_left (1 / (B * log x))
  have hsum := Summable.tsum_le_tsum (fun m => split_prime_weight_sub_le_window L hx hA (by positivity) he0 hM1 m)
    (hs1.sub hs2) ((hsa.add hR).add hsb)
  rw [Summable.tsum_sub hs1 hs2, Summable.tsum_add (hsa.add hR) hsb, Summable.tsum_add hsa hR, tsum_mul_left,
    tsum_mul_left, tsum_eq_sum hZ] at hsum
  have hmid : ∑ m ∈ Finset.Icc ⌈x ^ A⌉₊ ⌊x ^ B⌋₊, splitPrimeWindowReciprocal L x A B m =
      ∑ q ∈ Finset.Icc ⌈x ^ A⌉₊ ⌊x ^ B⌋₊ with q ∈ completelySplitPrimeSet L, (1 : ℝ) / q := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun m hm => if_pos hm
  have b1 : M * ε * rexp 1 * ∑' m, shiftedPrimeLogWeight (1 / (A * log x)) m ≤ 1 := by
    calc _ ≤ M * ε * rexp 1 * (C / (1 / (A * log x))) := by gcongr
      _ = 1 := by grind
  have b2 : 1 / (B * log x) * ∑' m, shiftedPrimeLogWeight ε m ≤ 1 := by
    calc _ ≤ 1 / (B * log x) * (C / ε) := by gcongr
      _ = C / (a * B) := by grind
      _ ≤ 1 := by
          rw [div_le_one (by positivity), hB, mul_add, mul_div_cancel₀ _ ha0.ne']
          linarith
  have a2 := (abs_le.mp h2).2
  rw [show 1 / (M * ε) = (1 / ε) / M by field_simp, Real.log_div (by positivity) (by positivity),
    (Real.log_exp _ : log M = _)] at a2
  have : 3 ≤ ∑' m, shiftedSplitPrimeWeight L ε m - ∑' m, shiftedSplitPrimeWeight L (M * ε) m := by
    nlinarith [(abs_le.mp h1).1, le_max_left K 0]
  linarith

open scoped Classical in
/-- Inside eventual power bounds there is a dyadic split prime window with logarithmic mass at least a fixed multiple of its start. -/
theorem exists_split_prime_dyadic_log_mass {A : ℝ} (hA : 0 < A) :
    ∃ B c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, ∃ Y : ℝ, x ^ A ≤ Y ∧ Y ≤ x ^ B ∧
      c * Y ≤ ∑ p ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊ with p ∈ completelySplitPrimeSet L, Real.log p := by
  obtain ⟨B', c', hc', hE⟩ := split_primes_have_power_window_mass L A hA
  set D := max (B' - A) 0 / log 2 with hD
  refine ⟨B', A * c' / (D + 1), by positivity, ?_⟩
  filter_upwards [hE, eventually_ge_atTop (rexp 1)] with x hx hxe
  have hx1 : 1 < x := by linarith [Real.add_one_le_exp 1]
  have hl := (Real.le_log_iff_exp_le (by linarith)).2 hxe
  have hx0 := Real.one_le_rpow hx1.le hA.le
  have hAB : x ^ A ≤ x ^ B' := by
    obtain ⟨q, hq⟩ := Finset.nonempty_of_sum_ne_zero (by linarith : (∑ q ∈ Finset.Icc ⌈x ^ A⌉₊
      ⌊x ^ B'⌋₊ with q ∈ completelySplitPrimeSet L, (1 : ℝ) / q) ≠ 0)
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    exact (Nat.ceil_le.mp hq.1.1).trans ((Nat.le_floor_iff (by positivity)).mp hq.1.2)
  obtain ⟨Y, hAY, hYB, hm⟩ := exists_dyadic_window_reciprocal_mass _ hx0 hAB hx
  have hY : 1 ≤ Y := by linarith
  refine ⟨Y, hAY, hYB, ?_⟩
  have hLY : A * log x ≤ log Y := by
    rw [← Real.log_rpow (by linarith)]
    bound
  have hJ : (⌊logb 2 (x ^ B' / x ^ A)⌋₊ : ℝ) + 1 ≤ (D + 1) * log x := by
    have : (⌊logb 2 (x ^ B' / x ^ A)⌋₊ : ℝ) ≤ D * log x := by
      calc _ ≤ logb 2 (x ^ B' / x ^ A) :=
            Nat.floor_le (Real.logb_nonneg one_lt_two ((one_le_div (by positivity)).mpr hAB))
        _ = (B' - A) * log x / log 2 := by
            rw [logb, Real.log_div (by positivity) (by positivity), Real.log_rpow (by linarith),
              Real.log_rpow (by linarith)]
            ring
        _ ≤ D * log x := by
            rw [hD, div_mul_eq_mul_div]
            simp_all
    nlinarith
  have hYl := mul_nonneg (by positivity : 0 ≤ Y) (Real.log_nonneg hY)
  calc A * c' / (D + 1) * Y = Y * (A * log x) * (c' / ((D + 1) * log x)) := by
        field_simp
    _ ≤ Y * log Y * (c' / ((⌊logb 2 (x ^ B' / x ^ A)⌋₊ : ℝ) + 1)) := by gcongr
    _ ≤ Y * log Y * ∑ q ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊ with q ∈ completelySplitPrimeSet L, (1 : ℝ) / q := by
        gcongr
    _ ≤ _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun q hq => ?_
        have h : Y ≤ q := by simp_all
        rw [mul_one_div, div_le_iff₀ (by linarith)]
        nlinarith [Real.log_nonneg hY, Real.log_le_log (by linarith) h]

theorem eventually_log_mul_pow_le_nat (D : ℝ) (c : ℕ) :
    ∀ᶠ m : ℕ in Filter.atTop, (D * Real.log m) ^ c ≤ m := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (((Real.isLittleO_pow_log_id_atTop (n := c)).const_mul_left (D ^ c)).bound one_pos)] with m h
  simpa [mul_pow] using (Real.le_norm_self _).trans h

end ShuktaAnalysis

namespace ShuktaAnalysis.HasShortIntervalPrimeSupport

open Filter Real

/-- The number of coordinate boxes times the number of short interval bins is bounded by a constant times the inverse width to dimension plus one. -/
theorem short_interval_box_count_le {d m₀ : ℕ} (hd : 0 < d) (hm : 0 < m₀) {C ζ Y₀ : ℝ} (hC : 0 ≤ C)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hY : 0 < Y₀) :
    (((2 * ⌈C * (2 * Y₀) ^ ((1 : ℝ) / d) / (m₀ * ζ * Y₀ ^ ((1 : ℝ) / d) / 2)⌉₊ + 1) ^ d *
      (⌊2 / ζ⌋₊ + 1) : ℕ) : ℝ) ≤ 3 * (8 * C / m₀ + 3) ^ d / ζ ^ (d + 1) := by
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / d) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two ((div_le_one (by positivity)).2 (Nat.one_le_cast.2 hd))
  have hx : C * (2 * Y₀) ^ ((1 : ℝ) / d) / (m₀ * ζ * Y₀ ^ ((1 : ℝ) / d) / 2) ≤ 4 * C / (m₀ * ζ) := by
    rw [Real.mul_rpow zero_le_two hY.le, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C * Y₀ ^ ((1 : ℝ) / d) * (m₀ * ζ))]
  have hN := Nat.ceil_lt_add_one (by positivity : 0 ≤ C * (2 * Y₀) ^ ((1 : ℝ) / d) / (m₀ * ζ * Y₀ ^ ((1 : ℝ) / d) / 2))
  have hF : ((⌊2 / ζ⌋₊ : ℕ) : ℝ) ≤ 2 / ζ := Nat.floor_le (by positivity)
  have hinv : (1 : ℝ) ≤ 1 / ζ := by bound
  push_cast
  calc _ ≤ ((8 * C / m₀ + 3) / ζ) ^ d * (3 / ζ) := by
        gcongr
        · linarith [show (8 * C / m₀ + 3) / ζ = 2 * (4 * C / (m₀ * ζ)) + 3 * (1 / ζ) by ring]
        grind
    _ = 3 * (8 * C / m₀ + 3) ^ d / ζ ^ (d + 1) := by
      rw [div_pow, pow_succ, div_mul_div_comm, mul_comm ((8 * C / m₀ + 3) ^ d) 3]

/-- A lower bound on the window width makes the logarithmic endpoint negligible compared with the width power times the endpoint. -/
theorem eventually_log_le_short_window_mass {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) {d : ℕ} (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop, ∀ Y₀ ζ : ℝ, x ^ A ≤ Y₀ → x ^ (-(A / (3 * d))) ≤ ζ →
      Real.log (2 * Y₀) ≤ ε * Y₀ * ζ ^ (d + 1) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).bound
    (half_pos hε)).and (eventually_ge_atTop 2))
  filter_upwards [(tendsto_rpow_atTop hA).eventually_ge_atTop T, eventually_ge_atTop 1] with x hT' hx1 Y ζ hY hζ
  obtain ⟨h, hY2⟩ := hT Y (hT'.trans hY)
  have hx0 : 0 < x := by linarith
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)), Real.norm_of_nonneg (by positivity)] at h
  have hl : log (2 * Y) ≤ log Y + log Y := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    bound
  have e1 : A / (3 * d) * d = A / 3 := by field_simp
  have hd1 : (1 : ℝ) ≤ d := by simpa
  have e2 : A / (3 * d) ≤ A / 3 := by nlinarith
  have hP : Y ^ ((1 : ℝ) / 3) ≤ Y * x ^ (-(2 * A / 3)) := by
    rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), show 2 * A / 3 = A * (2 / 3) by ring,
      Real.rpow_mul hx0.le]
    calc Y ^ ((1 : ℝ) / 3) * (x ^ A) ^ ((2 : ℝ) / 3) ≤ Y ^ ((1 : ℝ) / 3) * Y ^ ((2 : ℝ) / 3) := by gcongr
      _ = Y := by rw [← Real.rpow_add (by linarith)]
                  norm_num
  nlinarith [mul_le_mul_of_nonneg_left (by
    calc x ^ (-(2 * A / 3)) ≤ x ^ (-(A / (3 * d)) * ((d : ℝ) + 1)) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = (x ^ (-(A / (3 * d)))) ^ (d + 1) := by rw [Real.rpow_mul hx0.le, ← Real.rpow_natCast, Nat.cast_succ]
      _ ≤ ζ ^ (d + 1) := by gcongr) (by positivity : 0 ≤ ε * Y), mul_le_mul_of_nonneg_left hP hε.le]

end ShuktaAnalysis.HasShortIntervalPrimeSupport
end
end
