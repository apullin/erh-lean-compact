module

public import ERH.Amplification.ThetaQuadraticContraction
public import Mathlib
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Constructs node interpolation bases, compares supported entropy integrals with box profiles, and approximates quartic depth integrals by padded counts with controlled tiled-window errors. -/

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.StepBoxUnion

open AdjacentProfileAveraging MeasureTheory Set

private theorem box_scale_pos B₁ : (0 : ℝ) < boxScale B₁ := by
  simp [boxScale]; positivity

open Finset in
/-- The weighted box profile is the sum over the boxes of the lintegrals of the scaled theta iterates divided by the box variable. -/
theorem box_lintegral_le_log_mul_sq {B₁ μ} (hμ : 0 < μ) i :
    ENNReal.ofReal (weightedBoxProfile B₁ μ i) = ∑ B ∈ Icc 2 B₁,
      ∫⁻ u in Ioo (2 * B * μ / boxScale B₁) ((2 * B + 2) * μ / boxScale B₁), .ofReal
        (8 * boxStep B * geometricIteration (boxGamma B₁ B μ) (boxStep B) (core_existence_of_weak_reduction B) i / u) := by
  have hm := box_scale_pos B₁
  rw [weightedBoxProfile, ENNReal.ofReal_sum_of_nonneg fun B _ ↦
    mul_nonneg (mul_nonneg (Real.log_nonneg (by simp)) (by rw [boxStep]; positivity))
      (geometric_iteration_nonneg _ _ _ i)]
  refine sum_congr rfl fun B hB ↦ ?_
  have hB := (mem_Icc.1 hB).1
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
  have := h1.trans' (by positivity)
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
  have hB' := mod_cast (Finset.mem_Icc.1 hB).1
  have := h1.trans' (by positivity)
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

open ShuktaAnalysis.AdjacentProfileAveraging MeasureTheory Set
open scoped ENNReal

/-- The count records indices below the box scale at which the weighted profile strictly exceeds the threshold. -/
def boxSuperlevelCount (B₁ : ℕ) (c μ : ℝ) : ℕ := ((Finset.range (boxScale B₁)).filter fun i ↦ c < weightedBoxProfile B₁ μ i).card

def exists_level_extension_gadget (B₁ : ℕ) (c μ : ℝ) : ℕ := max 1 (boxSuperlevelCount B₁ c μ)

open Finset in
theorem lt_profile_of_lt_box_count {B₁ : ℕ} {c μ : ℝ} {i : ℕ} (h : i < boxSuperlevelCount B₁ c μ) :
    c < weightedBoxProfile B₁ μ i := by
  by_contra hle
  simpa using h.trans_le (card_le_card (t := range i) fun j hj ↦ mem_range.2
    (not_le.1 fun hji ↦ hle ((mem_filter.1 hj).2.trans_le (box_profile_antitone_index B₁ μ hji))))

open Finset in
theorem box_profile_le_of_count_le {B₁ : ℕ} {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) {j : ℕ}
    (hj : boxSuperlevelCount B₁ c μ ≤ j) : weightedBoxProfile B₁ μ j ≤ c := by
  by_contra! hlt
  rcases lt_or_ge j (boxScale B₁) with hjm | hjm
  · have := card_le_card (s := range (j + 1)) (t := (range (boxScale B₁)).filter
      fun i ↦ c < weightedBoxProfile B₁ μ i) fun i hi ↦ by
      simp at hi ⊢
      exact ⟨by omega, hlt.trans_le (box_profile_antitone_index B₁ μ (by omega))⟩
    exact absurd hj (by simpa)
  · have : (boxScale B₁ : ℝ) ≤ j := by simp_all
    rw [box_profile_eq_zero_of_index_ge hμ (by simp [boxScale] at this ⊢
                                               grind)] at hlt
    linarith

/-- The continuous depth is bounded above by the input times the superlevel count padded to at least one. -/
theorem depth_le_mul_padded_count {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    depth (boxScale B₁) c μ ≤ μ * exists_level_extension_gadget B₁ c μ := by
  have hL : 1 ≤ exists_level_extension_gadget B₁ c μ := le_max_left _ _
  by_contra! hlt
  exact lt_irrefl _ ((lt_supported_entropy_of_lt_depth (by bound) (mul_pos (Nat.cast_pos.2 hL) hμ) (by linarith)).trans_le
    ((entropy_le_box_profile_same_index hB₁ hμ hL).trans
      (ENNReal.ofReal_le_ofReal (box_profile_le_of_count_le hc hμ (le_max_right _ _)))))

/-- The input times the padded superlevel count exceeds the continuous depth by at most six times the input. -/
theorem mul_padded_count_le_depth_add_six {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    μ * exists_level_extension_gadget B₁ c μ ≤ depth (boxScale B₁) c μ + 6 * μ := by
  have hd : 0 ≤ depth (boxScale B₁) c μ := ENNReal.toReal_nonneg
  unfold exists_level_extension_gadget
  generalize hk : boxSuperlevelCount B₁ c μ = k
  cases k with
  | zero => simp; linarith
  | succ k =>
    simp
    by_cases h : 6 ≤ k
    · have hw := lt_profile_of_lt_box_count (hk ▸ Nat.lt_succ_self k : k < boxSuperlevelCount B₁ c μ)
      have := le_depth_of_lt_supported_entropy (by bound) (mul_pos (by linarith [show (6 : ℝ) ≤ k by exact_mod_cast h] : (0 : ℝ) < k - 5) hμ)
        (((ENNReal.ofReal_lt_ofReal_iff (hc.trans_lt hw)).2 hw).trans_le (box_profile_le_entropy_sub_five hB₁ hμ h))
      linarith
    · have : (k : ℝ) ≤ 5 := by exact_mod_cast (by omega : k ≤ 5)
      nlinarith

theorem padded_count_antitone_mu (B₁ : ℕ) (c : ℝ) : Antitone fun μ : ℝ ↦ exists_level_extension_gadget B₁ c μ := by
  intro μ μ' h
  refine max_le_max le_rfl (Finset.card_le_card fun i hi ↦ ?_)
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.trans_le (box_profile_antitone_mu B₁ i h)⟩

theorem padded_count_eq_one_of_mu_ge {B₁ : ℕ} {c μ : ℝ} (hc : 0 ≤ c) (hμ : (boxScale B₁ : ℝ) / 3 ≤ μ) :
    exists_level_extension_gadget B₁ c μ = 1 := by
  simp [exists_level_extension_gadget, boxSuperlevelCount, box_profile_eq_zero_of_mu_ge hμ, not_lt.2 hc]

open Finset in
theorem fiber_step_budget_le_node_budget {B₁ : ℕ} {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    (exists_level_extension_gadget B₁ c μ : ℝ) ≤ (boxScale B₁ : ℝ) / 8 + 3 := by
  unfold exists_level_extension_gadget
  generalize hk : boxSuperlevelCount B₁ c μ = k
  cases k with
  | zero => simp; linarith [box_scale_pos B₁]
  | succ k =>
    have hw := lt_profile_of_lt_box_count (show k < boxSuperlevelCount B₁ c μ by omega)
    simp
    by_contra! h
    rw [box_profile_eq_zero_of_index_ge hμ (by linarith)] at hw
    linarith

theorem mul_quartic_kernel_eq_one_sub_pow (y : ℝ) : y * quarticSmoothingKernel y = 1 - (max (1 - y) 0) ^ 4 := by
  by_cases hy : y = 0 <;> simp [quarticSmoothingKernel, mul_div_assoc', hy]

theorem quartic_smoothing_kernel_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ quarticSmoothingKernel y :=
  div_nonneg (by bound) hy.le

theorem quartic_smoothing_kernel_le_four {y : ℝ} (hy : 0 < y) : quarticSmoothingKernel y ≤ 4 := by
  rw [quarticSmoothingKernel, div_le_iff₀ hy]
  rcases le_or_gt 1 y with h | h
  · rw [max_eq_right (by linarith)]
    linarith
  · rw [max_eq_left (by linarith)]
    nlinarith [sq_nonneg y]

theorem monotone_mul_quartic_kernel : Monotone fun y : ℝ ↦ y * quarticSmoothingKernel y := by
  intro a b hab
  simp only [mul_quartic_kernel_eq_one_sub_pow]
  bound

end ShuktaAnalysis.StepBoxUnion

namespace ShuktaAnalysis.DepthRiemannSums

open ShuktaAnalysis.StepBoxUnion MeasureTheory Set

theorem profile_height_bound_pos {B₁ : ℕ} (hB₁ : 2 ≤ B₁) : 0 < profileHeightBound B₁ := by
  unfold profileHeightBound
  have : (1 : ℝ) < boxScale B₁ := by unfold boxScale; norm_cast; omega
  have := Real.log_pos this
  positivity

open Finset in
/-- The right and left endpoint sums on a uniform grid bound the integral of an antitone function. -/
theorem riemann_sum_bounds_of_antitone {f : ℝ → ℝ} (hf : Antitone f) {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    h * ∑ a ∈ Icc 1 n, f (a * h) ≤ ∫ c in (0 : ℝ)..n * h, f c ∧
      ∫ c in (0 : ℝ)..n * h, f c ≤ h * ∑ a ∈ Icc 1 n, f (a * h) + h * (f 0 - f (n * h)) := by
  have hI : ∀ a b, IntervalIntegrable f volume a b := fun a b ↦ hf.intervalIntegrable
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hI _ _)
      fun c (hc : c ∈ Icc (n * h) (n * h + h)) ↦ hf hc.2
    have h2 := intervalIntegral.integral_mono_on (by linarith) (hI _ _) intervalIntegrable_const
      fun c (hc : c ∈ Icc (n * h) (n * h + h)) ↦ hf hc.1
    rw [sum_Icc_succ_top (by omega), show ((n + 1 : ℕ) : ℝ) * h = n * h + h by grind,
      ← intervalIntegral.integral_add_adjacent_intervals (b := n * h) (hI _ _) (hI _ _)]
    simp at h1 h2
    grind

end ShuktaAnalysis.DepthRiemannSums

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
  have hm := box_scale_pos B₁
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
  have hT := integral_depth_tail_le_min (Ω := profileHeightBound B₁) (by unfold boxScale; bound : (1 : ℝ) ≤ boxScale B₁) hμ
    (by grind [profileHeightBound])
  have hT0 : 0 ≤ ∫ c in Ioi (profileHeightBound B₁), depth (boxScale B₁) c μ :=
    setIntegral_nonneg measurableSet_Ioi fun c _ ↦ ENNReal.toReal_nonneg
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
  have ha : 0 < A := lt_of_lt_of_le (by unfold boxScale; positivity) hA
  have hΩ := profile_height_bound_pos hB₁
  have key := depth_sum_approx_quartic_kernel hB₁ ha hμ
  refine (abs_sub_le _ _ _).trans (add_le_add (b := profileHeightBound B₁ / A * ((Finset.Icc 1 A).card • (6 : ℝ))) ?_ key |>.trans ?_)
  · rw [← mul_sub, abs_mul, abs_of_pos (by positivity), ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_card_nsmul _ _ 6 fun a _ ↦ ?_)) (by positivity)
    have hc : 0 ≤ depthGridThreshold B₁ A a := by unfold depthGridThreshold; positivity
    rw [abs_of_nonneg (sub_nonneg.2 ((div_le_iff₀' hμ).2 (depth_le_mul_padded_count hB₁ hc hμ))),
      sub_le_iff_le_add', div_add' _ _ _ hμ.ne', le_div_iff₀' hμ]
    exact mul_padded_count_le_depth_add_six hB₁ hc hμ
  · rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    have : (boxScale B₁ : ℝ) * profileHeightBound B₁ / A ≤ profileHeightBound B₁ := by
      rw [div_le_iff₀ (by positivity), mul_comm]
      gcongr
    nlinarith [min_le_left 1 (1 / μ), le_min zero_le_one (by positivity : (0 : ℝ) ≤ 1 / μ)]

end ShuktaAnalysis.StepBoxUnion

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

open MeasureTheory
open scoped Real

variable {e : ℝ → ℝ} {η h : ℝ}

namespace TiledWindowIntegral

theorem measurable_tiled_window_profile (β : ℝ) (j₁ j₂ : ℤ) : Measurable (tiledWindowProfile e η h β j₁ j₂) := by
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  fun_prop

end TiledWindowIntegral

open Real in
theorem grid_kernel_sample_eq_zero_of_gt (he : IsTiledWindowKernel η e) (hContEps : η ≤ 1 / 5) (hh : 0 < h) {s : ℝ}
    (hr : (kernelSupportRadius η h : ℤ) < |⌊s / h⌋|) : e (rexp s) = 0 := by
  have hs : η ≤ |s| := by
    rw [← div_le_div_iff_of_pos_right hh, show |s| / h = |s / h| by rw [abs_div, abs_of_pos hh]]
    refine (Nat.le_ceil _).trans (le_abs.mpr ?_)
    rcases lt_abs.mp hr with ht | ht
    · left
      exact (by exact_mod_cast ht.le : (⌈η / h⌉₊ : ℝ) ≤ (⌊s / h⌋ : ℤ)).trans (Int.floor_le _)
    · right
      rw [le_neg, ← Int.cast_natCast, ← Int.cast_neg]
      exact (Int.floor_lt.mp (by unfold kernelSupportRadius at *; omega)).le
  by_contra hc
  have := he.supp _ hc
  have h2 := exp_add s (-s)
  rw [add_neg_cancel, exp_zero] at h2
  rcases le_abs.1 hs with h | h
  · linarith [this.1, this.2, add_one_le_exp s]
  · nlinarith [this.1, this.2, add_one_le_exp (-s)]

open Finset in
theorem eta_div_fifty_le_kernel_norm (he : IsTiledWindowKernel η e) (hη : 0 < η) (hContEps : η ≤ 1 / 5) (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) :
    η / (50 * h) ≤ kernelGridNorm e η h := by
  set M := ⌊η / h / 10⌋₊
  have hx : 500 ≤ η / h := by rw [le_div_iff₀ hh]; nlinarith
  have hm : (M : ℝ) ≤ η / h / 10 := Nat.floor_le (by positivity)
  have hr : M ≤ kernelSupportRadius η h := by
    exact_mod_cast (show (M : ℝ) ≤ ⌈η / h⌉₊ by linarith [Nat.le_ceil (η / h)])
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := Icc (-(M : ℤ)) M)
    (by grind) fun _ _ _ ↦ he.nonneg _)
  refine le_trans ?_ (card_nsmul_le_sum _ _ (1 / 8) ?_)
  · rw [Int.card_Icc, show (M + 1 - -(M : ℤ)).toNat = 2 * M + 1 by omega, nsmul_eq_mul,
      mul_comm 50, ← div_div]
    push_cast
    linarith [Nat.lt_floor_add_one (η / h / 10)]
  · intro r hr
    have hgrid : |(r : ℝ) * h| ≤ η / 10 := by
      rw [abs_mul, abs_of_pos hh, ← le_div_iff₀ hh, div_right_comm]
      exact le_trans (by exact_mod_cast abs_le.mpr (mem_Icc.mp hr)) hm
    apply he.low
    have := abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hgrid.trans (by linarith)))
    constructor <;> nlinarith [abs_le.mp hgrid, abs_nonneg ((r : ℝ) * h)]

open Finset in
theorem discrete_window_eq_filter_sum_c2 (he : IsTiledWindowKernel η e) (hContEps : η ≤ 1 / 5) (hh : 0 < h) (j₁ j₂ t : ℤ) :
    discreteTiledWindow e η h j₁ j₂ t = (∑ r ∈ (Ioc (t - j₂) (t - j₁)).filter
      (fun r ↦ -(kernelSupportRadius η h : ℤ) ≤ r ∧ r ≤ kernelSupportRadius η h), expGridKernelSample e h r) / kernelGridNorm e η h := by
  rw [discreteTiledWindow, sum_filter]
  congr 1
  apply sum_nbij' (t - ·) (t - ·) <;> intro j hj <;> simp only [mem_Ico, mem_Ioc, sub_sub_cancel] at hj ⊢ <;> try omega
  split_ifs
  · rfl
  · apply grid_kernel_sample_eq_zero_of_gt he hContEps hh
    rw [mul_div_cancel_right₀ _ hh.ne', Int.floor_intCast]
    grind

open Finset in
theorem discrete_window_add_adjacent {j₁ j₂ j₃ : ℤ} (h₁₂ : j₁ ≤ j₂) (h₂₃ : j₂ ≤ j₃) (t : ℤ) :
    discreteTiledWindow e η h j₁ j₂ t + discreteTiledWindow e η h j₂ j₃ t = discreteTiledWindow e η h j₁ j₃ t := by
  unfold discreteTiledWindow
  rw [← add_div, ← sum_union (Ico_disjoint_Ico_consecutive j₁ j₂ j₃), Ico_union_Ico_eq_Ico h₁₂ h₂₃]

open Finset in
theorem discrete_window_mem_Icc (he : IsTiledWindowKernel η e) (hη : 0 < η) (hContEps : η ≤ 1 / 5) (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100)
    (j₁ j₂ t : ℤ) : discreteTiledWindow e η h j₁ j₂ t ∈ Set.Icc 0 1 := by
  have hS := lt_of_lt_of_le (by positivity) (eta_div_fifty_le_kernel_norm he hη hContEps hh hh')
  rw [discrete_window_eq_filter_sum_c2 he hContEps hh]
  exact ⟨div_nonneg (sum_nonneg fun _ _ ↦ he.nonneg _) hS.le, (div_le_one hS).2
    (sum_le_sum_of_subset_of_nonneg (fun r hr ↦ mem_Icc.2 (mem_filter.1 hr).2) fun _ _ _ ↦ he.nonneg _)⟩

theorem discrete_window_eq_zero_outside (he : IsTiledWindowKernel η e) (hη : 0 < η) (hContEps : η ≤ 1 / 5) (hh : 0 < h) {j₁ j₂ t : ℤ}
    (ht : t ∉ Set.Ico (j₁ - kernelSupportRadius η h) (j₂ + kernelSupportRadius η h)) : discreteTiledWindow e η h j₁ j₂ t = 0 := by
  rw [discrete_window_eq_filter_sum_c2 he hContEps hh, Finset.sum_eq_zero, zero_div]
  grind

/-- Shows that the discrete tiled window equals 1 throughout the interior plateau. -/
theorem discrete_window_eq_one_on_core (he : IsTiledWindowKernel η e) (hη : 0 < η) (hContEps : η ≤ 1 / 5) (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100)
    {j₁ j₂ t : ℤ} (ht : t ∈ Set.Ico (j₁ + kernelSupportRadius η h) (j₂ - kernelSupportRadius η h)) :
    discreteTiledWindow e η h j₁ j₂ t = 1 := by
  rw [discrete_window_eq_filter_sum_c2 he hContEps hh, div_eq_one_iff_eq
    (lt_of_lt_of_le (by positivity) (eta_div_fifty_le_kernel_norm he hη hContEps hh hh')).ne', kernelGridNorm]
  congr 1
  grind

/-- Shows that the discrete tiled window is monotone on the left transition region. -/
theorem discrete_window_monotoneOn (he : IsTiledWindowKernel η e) (hη : 0 < η) (hContEps : η ≤ 1 / 5) (hh : 0 < h) (j₁ j₂ : ℤ) :
    MonotoneOn (discreteTiledWindow e η h j₁ j₂) (Set.Iic (j₂ - kernelSupportRadius η h - 1)) := by
  intro t _ t' ht' htt'
  simp [discrete_window_eq_filter_sum_c2 he hContEps hh]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ by
    grind) fun _ _ _ ↦ he.nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ he.nonneg _)

/-- Shows that the discrete tiled window is antitone on the right transition region. -/
theorem discrete_window_antitoneOn (he : IsTiledWindowKernel η e) (hη : 0 < η) (hContEps : η ≤ 1 / 5) (hh : 0 < h) (j₁ j₂ : ℤ) :
    AntitoneOn (discreteTiledWindow e η h j₁ j₂) (Set.Ici (j₁ + kernelSupportRadius η h)) := by
  intro t ht t' _ htt'
  simp [discrete_window_eq_filter_sum_c2 he hContEps hh]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ by
    grind) fun _ _ _ ↦ he.nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ he.nonneg _)

open Finset in
theorem sum_exp_div_kernel_grid_norm_le (he : IsTiledWindowKernel η e) (hη : 0 < η) (hContEps : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β : ℝ} (hβ : 0 < β) (j₁ j₂ : ℤ) :
    ∑ j ∈ Ico j₁ j₂, β * Real.exp (j * h) / kernelGridNorm e η h ≤
      100 * (β * Real.exp ((j₂ + kernelSupportRadius η h) * h)) / η := by
  rw [← sum_div, ← mul_sum]
  calc _ ≤ β * (rexp (j₂ * h) / h) / (η / (50 * h)) := div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (by
        rcases le_or_gt j₂ j₁ with hj | hj
        · rw [Ico_eq_empty_of_le hj, sum_empty]
          positivity
        obtain ⟨n, rfl⟩ : ∃ n : ℕ, j₂ = j₁ + n := ⟨(j₂ - j₁).toNat, by omega⟩
        have hr : 1 + h ≤ rexp h := by linarith [Real.add_one_le_exp h]
        rw [Int.Ico_eq_finset_map, sum_map]
        simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply, Int.cast_add, Int.cast_natCast, add_mul, Real.exp_add, Real.exp_nat_mul, ← mul_sum]
        rw [geom_sum_eq (by linarith), mul_div_assoc]
        bound) hβ.le) (by positivity)
        (eta_div_fifty_le_kernel_norm he hη hContEps hh hh')
    _ = 50 * (β * rexp (j₂ * h)) / η := by field_simp
    _ ≤ _ := by bound

open scoped Real

open Real in
/-- Bounds the normalized step-degree overhead term by l * L^40 in the rational prime-window regime. -/
theorem step_degree_overhead_le {S L l a lq k R : ℝ} (hS : 100 ≤ S) (hL : 2 ≤ L) (hDualCompSum : L ^ 40 ≤ S) (hl : S ^ 60 ≤ l)
    (hLogLLeL : log l ≤ L) (ha0 : 0 ≤ a) (ha : a ≤ 4 * S ^ (-(1 / 2) : ℝ)) (hScalarSignOrAnnihilation : 0 ≤ lq)
    (hq : lq ≤ S ^ (1 / 4 : ℝ)) (three_le_node_count : 3 ≤ k) (hEncodedKeyBoundOrFormula : k ≤ L ^ 2) (hR1 : 1 ≤ R) (hR : R ≤ 100 * l * L ^ 2 + 4) :
    (lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) + 2000 * k ^ 3 * R ^ 2 * log (4 * k ^ 2 * R)) /
      (k * l) ≤ l * L ^ 40 := by
  have hSl := (le_self_pow₀ (by linarith) (by norm_num)).trans hl
  have hl0 : 0 < l := by linarith
  have hL0 : 0 < L := by linarith
  have ha4 : a ≤ 4 := by
    nlinarith [rpow_le_one_of_one_le_of_nonpos (by linarith : (1 : ℝ) ≤ S) (by norm_num : (-(1 / 2) : ℝ) ≤ 0)]
  have hN : lq * (l * a + 4) ≤ 8 * l := by
    have : S ^ (1 / 4 : ℝ) * S ^ (-(1 / 2) : ℝ) ≤ 1 := by
      rw [← rpow_add (by linarith)]
      exact rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    nlinarith [mul_le_mul hq ha ha0 (rpow_nonneg (by linarith) _),
      rpow_le_self_of_one_le (by linarith : (1 : ℝ) ≤ S) (by norm_num : (1 / 4 : ℝ) ≤ 1)]
  have hk2 : k ^ 2 ≤ L ^ 4 := by nlinarith
  have hR' : R ≤ 104 * l * L ^ 2 := by
    nlinarith
  have hX : 4 * k ^ 2 * R ≤ l ^ 2 := by
    have : (416 : ℝ) ≤ L ^ 34 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 34)
    have : 416 * L ^ 6 ≤ l := by nlinarith
    nlinarith
  have hlog : log (4 * k ^ 2 * R) ≤ 2 * L := by
    grw [hX, log_pow]
    push_cast
    linarith
  have h31 : (43264960 : ℝ) ≤ L ^ 31 := by grw [← hL]; norm_num
  have hL9 : k ≤ L ^ 9 := by grw [hEncodedKeyBoundOrFormula]; bound
  rw [div_le_iff₀ (by positivity), ← mul_assoc lq, mul_left_comm lq]
  grw [hN, show l + l * a + 4 ≤ 6 * l by nlinarith, hlog, hR',
    show k ^ 3 ≤ k * L ^ 4 by nlinarith]
  nlinarith [mul_le_mul_of_nonneg_left h31 (by positivity : (0 : ℝ) ≤ k * l ^ 2 * L ^ 9),
    mul_le_mul_of_nonneg_left hL9 (by positivity : (0 : ℝ) ≤ k * l ^ 2)]

open Real in
/-- Derives five numeric parameter bounds needed for the local prime-fiber step estimate. -/
theorem prime_step_parameter_bounds {S L l P k : ℝ} (hS : 100 ≤ S) (hL : 2 ≤ L) (hDualCompSum : L ^ 40 ≤ S) (hl : S ^ 60 ≤ l)
    (hPrimeLowerByL : l ^ 2 ≤ P) (hDigitLogNonneg : log P ≤ L) (three_le_node_count : 3 ≤ k) (hEncodedKeyBoundOrFormula : k ≤ L ^ 2) :
    k ≤ P ∧ 2 * l < P ∧ 4 * k * l * √(log P) / P ≤ 1 ∧ 4 / l ≤ (S ^ 2)⁻¹ ∧ 100 * L ^ 2 + 6 ≤ S ^ 7 := by
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h2 : L ^ 2 ≤ S := by grw [← hDualCompSum]; bound
  have h3 : L ^ 3 ≤ S := by grw [← hDualCompSum]; bound
  have hSl := (le_self_pow₀ hS1 (by norm_num)).trans hl
  have hl4 : 4 * S ^ 2 ≤ l := by
    nlinarith [pow_le_pow_right₀ hS1 (show 1 ≤ 58 by norm_num)]
  have hP : l ≤ P := by nlinarith
  have hsq : √(log P) ≤ L := sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hk : 4 * k * √(log P) ≤ l := by nlinarith
  refine ⟨by linarith, by nlinarith, ?_, ?_, ?_⟩
  · rw [div_le_one (by linarith)]
    nlinarith
  · rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  · have := pow_le_pow_right₀ hS1 (show 2 ≤ 6 by norm_num)
    nlinarith

namespace StepArithmetic

open Real in
theorem sqrt_log_degree_radius_le {S L : ℝ} (hS : 100 ≤ S) (hL : 2 ≤ L) (log_node_abs_le_sq : log S ≤ L) :
    20 * sqrt L * sqrt (1 + log (sqrt L * S)) + 2 ≤ 100 * L ^ 2 := by
  have hL0 : 0 < L := by linarith
  have hE : log (sqrt L * S) = log L / 2 + log S := by
    rw [log_mul (sqrt_pos.2 hL0).ne' (by linarith), log_sqrt hL0.le]
  have := log_le_sub_one_of_pos hL0
  have := log_nonneg (by linarith : (1 : ℝ) ≤ L)
  have := log_nonneg (by linarith : (1 : ℝ) ≤ S)
  nlinarith [sq_sqrt hL0.le, sq_sqrt (by linarith : 0 ≤ 1 + log (sqrt L * S)),
    sq_nonneg (sqrt L - sqrt (1 + log (sqrt L * S)))]

theorem inv_scale_le_rpow_neg_half {S : ℝ} (hS : 1 ≤ S) : 1 / S ≤ S ^ (-(1 / 2) : ℝ) := by
  rw [one_div, ← Real.rpow_neg_one]
  bound



open Real in
theorem two_mul_scale_rpow_quarter_le {S : ℝ} (hS : 16 ≤ S) : 2 * S ^ (1 / 4 : ℝ) ≤ S := by
  have h4 : (S ^ (1 / 4 : ℝ)) ^ 4 = S := by
    rw [← rpow_natCast, ← rpow_mul (by linarith)]
    norm_num
  have h2 : 2 ≤ S ^ (1 / 4 : ℝ) :=
    le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (rpow_nonneg (by linarith) _) (by linarith)
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 3]

end StepArithmetic

namespace ShiftedLatticeFiltration

theorem two_mul_log_nat_sqrt_le (x : ℕ) : 2 * Real.log (Nat.sqrt x) ≤ Real.log x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  have := Real.log_le_log (by positivity) (by exact_mod_cast Nat.sqrt_le' x : (Nat.sqrt x : ℝ) ^ 2 ≤ x)
  simp_all

end ShiftedLatticeFiltration

namespace SmoothedDigitProfiles

open Real in
private theorem div_mul_exp_eq_exp {β μ h : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (j : ℝ) :
    μ / (β * exp (j * h)) = exp (log (μ / β) - j * h) := by
  rw [exp_sub, exp_log (div_pos hμ hβ), div_div]

open Real in
private theorem kernel_sub_sample_eq_zero_outside {e : ℝ → ℝ} {η h β μ : ℝ} (he : IsTiledWindowKernel η e) (hContEps : η ≤ 1 / 5)
    (hh : 0 < h) (hβ : 0 < β) (hμ : 0 < μ) {j : ℤ}
    (hj : j ∉ Finset.Icc (⌊log (μ / β) / h⌋ - kernelSupportRadius η h) (⌊log (μ / β) / h⌋ + kernelSupportRadius η h)) :
    e (μ / (β * exp ((j : ℝ) * h))) - expGridKernelSample e h (⌊log (μ / β) / h⌋ - j) = 0 := by
  have hr : (kernelSupportRadius η h : ℤ) < |⌊log (μ / β) / h⌋ - j| := by grind
  rw [div_mul_exp_eq_exp hβ hμ, expGridKernelSample, sub_eq_zero]
  refine Eq.trans (b := 0) ?_ (Eq.symm ?_)
  · apply grid_kernel_sample_eq_zero_of_gt he hContEps hh
    rwa [sub_div, mul_div_cancel_right₀ _ hh.ne', Int.floor_sub_intCast]
  · apply grid_kernel_sample_eq_zero_of_gt he hContEps hh
    rwa [mul_div_cancel_right₀ _ hh.ne', Int.floor_intCast]

private theorem scaled_kernel_eq_zero_of_nonpos {e : ℝ → ℝ} {η h β μ : ℝ} (he : IsTiledWindowKernel η e) (hContEps : η ≤ 1 / 5)
    (hβ : 0 < β) (hμ : μ ≤ 0) (j : ℤ) : e (μ / (β * Real.exp ((j : ℝ) * h))) = 0 := by
  by_contra hne
  linarith [(he.supp _ hne).1, div_nonpos_of_nonpos_of_nonneg hμ (by positivity : 0 ≤ β * rexp ((j : ℝ) * h))]

/-- Bounds the pointwise discrepancy between the sum of shifted kernels and the tiled window profile by 550 * h / eta. -/
theorem abs_sum_kernel_sub_tiled_window_le {e : ℝ → ℝ} {η h β : ℝ} (he : IsTiledWindowKernel η e) (hη : 0 < η) (hContEps : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (hβ : 0 < β) (j₁ j₂ : ℤ) (μ : ℝ) :
    |∑ j ∈ Finset.Ico j₁ j₂, e (μ / (β * Real.exp ((j : ℝ) * h))) / kernelGridNorm e η h - tiledWindowProfile e η h β j₁ j₂ μ| ≤
      550 * h / η := by
  have hS0 := eta_div_fifty_le_kernel_norm he hη hContEps hh hh'
  have hdiff {s u : ℝ} (h1 : u ≤ s) (h2 : s ≤ u + h) : |e (rexp s) - e (rexp u)| ≤ 5 * h / η := by
    have hxy := Real.exp_le_exp.2 h1
    have hyx := Real.exp_le_exp.2 h2
    rw [Real.exp_add] at hyx
    have h4 := (abs_le.1 (Real.abs_exp_sub_one_le (x := h) (by rw [abs_of_pos hh]
                                                               nlinarith))).2
    rw [abs_of_pos hh] at h4
    have h3 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos u).le
    by_cases hs : e (rexp s) = 0 ∧ e (rexp u) = 0
    · rw [hs.1, hs.2, sub_self, abs_zero]
      positivity
    have : rexp u ≤ 11 / 10 := by
      rcases not_and_or.1 hs with hs | hs <;> have := he.supp _ hs <;> simp only [Set.mem_Ioo] at this <;> nlinarith
    refine (he.nonexpansive _ _).trans ?_
    rw [abs_of_nonneg (sub_nonneg.2 hxy), div_add_one hη.ne', div_mul_eq_mul_div, div_le_div_iff_of_pos_right hη]
    nlinarith
  have hT := lt_of_lt_of_le (by positivity) hS0
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [tiledWindowProfile, not_lt.mpr hμ, scaled_kernel_eq_zero_of_nonpos he hContEps hβ hμ]
    positivity
  · rw [tiledWindowProfile, if_pos hμ, discreteTiledWindow, ← Finset.sum_div, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
      abs_of_pos hT, div_le_iff₀ hT]
    have h1 := (le_div_iff₀ hh).1 (Int.floor_le (Real.log (μ / β) / h))
    have h3 := (div_lt_iff₀ hh).1 (Int.lt_floor_add_one (Real.log (μ / β) / h))
    have h2 := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ η / h)) hh
    rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at h2
    change (kernelSupportRadius η h : ℝ) * h < η + h at h2
    set s := Finset.Icc (⌊Real.log (μ / β) / h⌋ - kernelSupportRadius η h) (⌊Real.log (μ / β) / h⌋ + kernelSupportRadius η h)
    rw [← Finset.sum_filter_of_ne (p := (· ∈ s)) fun j _ hj ↦
      Classical.byContradiction (hj ∘ kernel_sub_sample_eq_zero_outside he hContEps hh hβ hμ)]
    calc _ ≤ (2 * (kernelSupportRadius η h : ℝ) + 1) * (5 * h / η) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ by
            rw [div_mul_exp_eq_exp hβ hμ]
            exact hdiff (by grind) (by grind)).trans ?_)
          rw [nsmul_eq_mul]
          gcongr
          exact_mod_cast ((Finset.card_le_card fun j hj ↦ (Finset.mem_filter.1 hj).2).trans (by rw [Int.card_Icc]
                                                                                                omega))
      _ ≤ 11 := by
          rw [mul_div_assoc', div_le_iff₀ hη]
          nlinarith
      _ = 550 * h / η * (η / (50 * h)) := by grind
      _ ≤ 550 * h / η * kernelGridNorm e η h := by gcongr

open Real in
/-- Locates every point where the kernel sum differs from the tiled window inside the expanded support interval. -/
theorem mem_support_of_sum_kernel_ne_tiled {e : ℝ → ℝ} {η h β : ℝ} (he : IsTiledWindowKernel η e) (hη : 0 < η) (hContEps : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (hβ : 0 < β) (j₁ j₂ : ℤ) (μ : ℝ)
    (hSideCondition : ∑ j ∈ Finset.Ico j₁ j₂, e (μ / (β * exp ((j : ℝ) * h))) / kernelGridNorm e η h ≠ tiledWindowProfile e η h β j₁ j₂ μ) :
    μ ∈ Set.Icc (β * exp (((j₁ : ℝ) - kernelSupportRadius η h) * h)) (β * exp (((j₂ : ℝ) + kernelSupportRadius η h) * h)) := by
  by_contra hc
  apply hSideCondition
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [tiledWindowProfile, not_lt.mpr hμ, scaled_kernel_eq_zero_of_nonpos he hContEps hβ hμ]
  · rw [tiledWindowProfile, if_pos hμ, discreteTiledWindow, ← Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦
      sub_eq_zero.1 (kernel_sub_sample_eq_zero_outside he hContEps hh hβ hμ fun hj' ↦ hc ?_)
    rw [Set.mem_Icc, ← le_div_iff₀' hβ, ← div_le_iff₀' hβ,
      ← le_log_iff_exp_le (by positivity), ← log_le_iff_le_exp (by positivity),
      ← le_div_iff₀ hh, ← div_le_iff₀ hh]
    constructor
    · refine le_trans ?_ (Int.floor_le _)
      exact_mod_cast (by grind : j₁ - (kernelSupportRadius η h : ℤ) ≤ ⌊log (μ / β) / h⌋)
    · refine (Int.lt_floor_add_one _).le.trans ?_
      exact_mod_cast (by grind : ⌊log (μ / β) / h⌋ + 1 ≤ j₂ + (kernelSupportRadius η h : ℤ))

end SmoothedDigitProfiles

variable {e : ℝ → ℝ} {η h : ℝ}

open MeasureTheory Finset in
/-- Bounds the sum of rescaled kernel integrals by the tiled window integral plus the grid error. -/
theorem sum_scaled_kernel_le_tiled_window (he : IsTiledWindowKernel η e) (hη : 0 < η) (hContEps : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β : ℝ} (hβ : 0 < β) (j₁ j₂ : ℤ) :
    ∑ j ∈ Ico j₁ j₂, β * Real.exp (j * h) * (∫ x, e x) / kernelGridNorm e η h ≤
      (∫ μ, tiledWindowProfile e η h β j₁ j₂ μ) + 500 * (β * Real.exp ((j₂ + kernelSupportRadius η h) * h)) * h / η ^ 2 := by
  have hc0 : ∀ j : ℤ, 0 < β * rexp (j * h) := by bound
  have he' : Integrable e := (LipschitzWith.of_dist_le' he.nonexpansive).continuous.integrable_of_hasCompactSupport
    (.intro isCompact_Icc fun x hx ↦ not_not.1 fun h ↦ hx (Set.Ioo_subset_Icc_self (he.supp x h)))
  set F := fun μ ↦ ∑ j ∈ Ico j₁ j₂, e (μ / (β * rexp (j * h))) / kernelGridNorm e η h
  set T := tiledWindowProfile e η h β j₁ j₂
  have hFi : Integrable F := integrable_finset_sum _ fun j _ ↦ (he'.comp_div (hc0 j).ne').div_const _
  set I := Set.Icc 0 (β * rexp ((j₂ + kernelSupportRadius η h) * h))
  have hI : Integrable (I.indicator fun _ ↦ 500 * h / η ^ 2) :=
    continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hP : ∀ μ, |F μ - T μ| ≤ I.indicator (fun _ ↦ 500 * h / η ^ 2) μ := fun μ ↦ by
    by_cases hμ : F μ = T μ
    · rw [hμ, sub_self, abs_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ by positivity) _
    obtain ⟨h1, h2⟩ := SmoothedDigitProfiles.mem_support_of_sum_kernel_ne_tiled he hη hContEps hh hh' hβ j₁ j₂ μ hμ
    rw [Set.indicator_of_mem (show μ ∈ I from ⟨le_trans (by positivity) h1, h2⟩)]
    refine (SmoothedDigitProfiles.abs_sum_kernel_sub_tiled_window_le he hη hContEps hh hh' hβ j₁ j₂ μ).trans ?_
    rw [div_le_div_iff₀ hη (by positivity)]
    nlinarith [mul_pos hh hη]
  have hG : Integrable (F - T) := hI.mono'
    (hFi.aestronglyMeasurable.sub (TiledWindowIntegral.measurable_tiled_window_profile β j₁ j₂).aestronglyMeasurable)
    (.of_forall hP)
  have hTi : Integrable T := by simpa using hFi.sub hG
  calc _ = ∫ μ, F μ := by
        unfold F
        rw [integral_finset_sum _ fun j _ ↦ (he'.comp_div (hc0 j).ne').div_const _]
        exact sum_congr rfl fun j _ ↦ by rw [integral_div, Measure.integral_comp_div, abs_of_pos (hc0 j), smul_eq_mul]
    _ ≤ ∫ μ, (T μ + I.indicator (fun _ ↦ 500 * h / η ^ 2) μ) :=
        integral_mono hFi (hTi.add hI) fun μ ↦ by grind
    _ ≤ _ := by
        rw [integral_add hTi hI, integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by positivity),
          sub_zero, smul_eq_mul]
        grind

end ShuktaAnalysis

namespace ShuktaAnalysis.SplitWindowArithmetic

theorem le_rpow_quarter_of_pow_four {X S : ℝ} (hX : 0 ≤ X) (h : X ^ 4 ≤ S) : X ≤ S ^ ((1 : ℝ) / 4) := by
  rw [one_div, Real.le_rpow_inv_iff_of_pos hX ((pow_nonneg hX 4).trans h) (by norm_num)]
  simp_all

open Real in
theorem channels_le_ten_mul_log_bound {m ℓ : ℝ} {h : ℕ} (hm0 : 0 < m) (hℓ : 1 ≤ ℓ) (hA : (2 : ℝ) ^ h ≤ 2 * m ^ 6)
    (hLogMultiplicityUpper : log m ≤ ℓ) : (h : ℝ) ≤ 10 * ℓ := by
  have := log_le_log (by positivity) hA
  rw [log_pow, log_mul (by norm_num) (by positivity), log_pow] at this
  push_cast at this
  nlinarith [log_two_gt_d9]

open Real in
/-- Constructs an integer base modulus b in the interval [16 Y S^21, 2^25 Y S^21] with controlled logarithm. -/
theorem exists_bootstrap_base_modulus {Y : ℕ} {S ℓ : ℝ} (hLocalComponentIdentity : (1 : ℝ) ≤ Y) (hS : 100 ≤ S) (hℓ : 200 ≤ ℓ)
    (hLogYUpper : log Y ≤ ℓ) (hLogScaleComparison : log S ≤ ℓ) :
    ∃ b : ℕ, 0 < b ∧ 16 * (Y : ℝ) * S ^ 21 ≤ b ∧ (b : ℝ) ≤ 2 ^ 25 * Y * S ^ 21 ∧
      log b ≤ 30 * (200 * ℓ) := by
  have h : (1 : ℝ) ≤ Y * S ^ 21 := by bound
  have h16 := Nat.le_ceil (16 * (Y : ℝ) * S ^ 21)
  have hpos := lt_of_lt_of_le (by positivity : (0 : ℝ) < _) h16
  have hb : (⌈16 * (Y : ℝ) * S ^ 21⌉₊ : ℝ) ≤ 2 ^ 25 * Y * S ^ 21 := by
    grw [Nat.ceil_lt_add_one (by positivity)]
    linarith
  refine ⟨_, by exact_mod_cast hpos, h16, hb, ?_⟩
  have h1 := log_le_log hpos hb
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by linarith),
    log_pow, log_pow] at h1
  have := log_two_lt_d9
  grind

/-- Expresses the logarithm of the inflated modulus q * ceil(S^20)^(2h) as log q plus a bounded shift. -/
theorem exists_log_inflated_modulus_shift {q h : ℕ} {S ℓ : ℝ} (hLowerEndpoint : (1 : ℝ) ≤ q) (hS : 1 ≤ S) (hℓ : 1 ≤ ℓ)
    (hLogScaleComparison : Real.log S ≤ ℓ) (hChannelsLeTenL : (h : ℝ) ≤ 10 * ℓ) :
    (q : ℝ) ≤ ((q * ⌈S ^ 20⌉₊ ^ (2 * h) : ℕ) : ℝ) ∧ ∃ D₁ : ℝ, 0 ≤ D₁ ∧ D₁ ≤ 420 * ℓ ^ 2 ∧
      Real.log ((q * ⌈S ^ 20⌉₊ ^ (2 * h) : ℕ) : ℝ) = Real.log q + D₁ := by
  have h1 : (1 : ℝ) ≤ (⌈S ^ 20⌉₊ : ℝ) := (one_le_pow₀ hS).trans (Nat.le_ceil _)
  have h0 := Real.log_nonneg h1
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  refine ⟨by bound, _, by positivity, ?_, rfl⟩
  have h : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    grw [Nat.ceil_lt_add_one (by positivity)]
    linarith [one_le_pow₀ hS (n := 20)]
  grw [hChannelsLeTenL, h, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast
  nlinarith [Real.log_two_lt_d9]

/-- Bounds the total split-channel approximation error by m^(-30). -/
theorem split_window_err_le_inv_mesh30 {m ℓ S D Λ : ℝ} {h : ℕ} (hm : 10 ^ 6 ≤ m) (hS : m ^ 400 ≤ S) (hLogBoundLeMesh : ℓ ≤ m) (hPenaltyNonneg : 0 ≤ Λ) (hΛ : Λ ≤ m) (hD0 : 0 ≤ D) (hD : D ≤ ℓ * m ^ 40)
    (hh : (2 : ℝ) ^ h ≤ 2 * m ^ 6) (hChannelsLeTenL : (h : ℝ) ≤ 10 * ℓ) :
    (2 : ℝ) ^ h / 1 * (Λ * (D / S + (m ^ 40)⁻¹ / (1 / 20) * √(D * (m ^ 40)⁻¹ + 1)) + 3 * h / S) + 1 / S ≤
      (m ^ 30)⁻¹ := by
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hS0 := lt_of_lt_of_le (by positivity) hS
  set x := (m ^ 40)⁻¹
  have hdiv (a : ℝ) (ha : a ≤ m ^ 41) : a / S ≤ x := by
    rw [div_le_iff₀ hS0]
    grw [ha, ← hS]
    unfold x
    field_simp
    bound
  have h41 : m ^ 2 ≤ m ^ 41 := by bound
  have hDx : D * x ≤ m := by
    grw [hD, hLogBoundLeMesh]
    unfold x
    field_simp <;> linarith
  have h2 : √(D * x + 1) ≤ 2 * m := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  calc _ ≤ 2 * m ^ 6 / 1 * (m * (x + x / (1 / 20) * (2 * m)) + x) + x := by
        gcongr <;> exact hdiv _ (by nlinarith)
    _ = (2 * m ^ 7 + 80 * m ^ 8 + 2 * m ^ 6 + 1) * x := by ring
    _ ≤ m ^ 10 * x := by gcongr
                         nlinarith [pow_le_pow_right₀ hm1 (show 6 ≤ 8 by norm_num), pow_le_pow_right₀ hm1 (show 7 ≤ 8 by norm_num), one_le_pow₀ hm1 (n := 8)]
    _ = (m ^ 30)⁻¹ := by grind

theorem q_le_one_c4 {m z : ℝ} (hm : 10 ^ 6 ≤ m) (hz : z ≤ 2 * m ^ 3) : 500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 ≤ 1 := by
  grw [hz]
  field_simp
  linarith [le_self_pow₀ (by linarith : 1 ≤ m) (show 37 ≠ 0 by decide)]

/-- Verifies that the tiled-window degree budget after channel splitting remains below G. -/
theorem split_window_budget_le_G {m ℓ S G T t z I Λ : ℝ} {h : ℕ} (hm : 10 ^ 6 ≤ m) (hProfileSumOrScaleBound : m ≤ S)
    (hS : 100 ≤ S) (hFirstWitnessProperty : S ^ 50 ≤ G) (hT : 2 ≤ T) (hTopPowFourLeG : T ^ 4 ≤ G) (hI0 : 0 ≤ I) (hCoordinateCardBudget : I ≤ t)
    (htT : t ≤ T) (hNormNonneg : 0 ≤ z) (hz : z ≤ 2 * m ^ 3) (hPenaltyNonneg : 0 ≤ Λ) (hΛ : Λ ≤ m) (hLogBoundLeMesh : ℓ ≤ m)
    (hChannelsLeTenL : (h : ℝ) ≤ 10 * ℓ) :
    z * I + t * (500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 + Λ) + h * S ^ 46 ≤ G := by
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have : 0 ≤ t := by linarith
  have hs : (h : ℝ) ≤ S ^ 2 := by nlinarith
  have hm' : 1 + S ≤ 2 * S ^ 3 := by nlinarith [le_self_pow₀ hS1 (show 3 ≠ 0 by decide)]
  grw [q_le_one_c4 hm hz, hΛ, hz, hProfileSumOrScaleBound, hCoordinateCardBudget, htT, hm', hs]
  nlinarith [sq_nonneg (S ^ 3 - T), pow_le_pow_right₀ hS1 (show 6 ≤ 48 by decide),
    mul_le_mul_of_nonneg_right (show 6 ≤ S ^ 2 by nlinarith) (by positivity : (0 : ℝ) ≤ S ^ 48),
    mul_le_mul_of_nonneg_right (show 4 ≤ T ^ 2 by nlinarith) (sq_nonneg T)]

/-- Absorbs the channel-splitting overhead into the main log-modulus integral plus error factor. -/
theorem split_window_budget_le_main_err {m ℓ S t z lq D₁ I Λ M : ℝ} {h : ℕ} (hm : 10 ^ 6 ≤ m) (hProfileSumOrScaleBound : m ≤ S)
    (hS : 100 ≤ S) (hℓ : 200 ≤ ℓ) (hLogBoundLeMesh : ℓ ≤ m) (ht : S ^ 50 / 2 ≤ t) (hI0 : 0 ≤ I) (hCoordinateCardBudget : I ≤ t)
    (hNewDetNeZero : z = lq + D₁) (hFirstGrowthConstantNonneg : D₁ ≤ 420 * ℓ ^ 2) (hz : z ≤ 2 * m ^ 3)
    (hΛ : 1 ≤ Λ) (hM : (200 * ℓ) ^ 2 ≤ M) (hChannelsLeTenL : (h : ℝ) ≤ 10 * ℓ) :
    z * I + t * (500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 + Λ) + h * S ^ 46 ≤ lq * I + t * (Λ * M) := by
  have t0 : 0 ≤ t := by linarith
  subst hNewDetNeZero
  nlinarith [mul_le_mul_of_nonneg_left (q_le_one_c4 hm hz) t0, mul_le_mul_of_nonneg_left hΛ t0, mul_le_mul_of_nonneg_left (show 420 * ℓ ^ 2 + 3 ≤ M by nlinarith) (mul_nonneg t0 (by linarith : (0:ℝ) ≤ Λ)), mul_le_mul_of_nonneg_right (show (h : ℝ) ≤ S ^ 2 / 2 by nlinarith) (by positivity : (0 : ℝ) ≤ S ^ 46), pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ S) (show 48 ≤ 50 by norm_num)]

end ShuktaAnalysis.SplitWindowArithmetic

namespace ShuktaAnalysis

open Real in
/-- Absorbs linear error terms into a square-root quadratic perturbation bound. -/
theorem add_error_le_sqrt_sq_add_quad {r r₁ N z e e' : ℝ} (hr₁ : 0 ≤ r₁) (hr1LeR : r₁ ≤ r) (hr1LeSqrtNZ : r₁ ≤ sqrt (N * z))
    (hN : 1 ≤ N) (hz : 1 ≤ z) (he : 0 < e) (he1 : e ≤ 1 / 100) (hNe : N * e ≤ 1 / 10) (he'0 : 0 ≤ e')
    (hBasisEmbeddingOrPos : e' ≤ 1) : r₁ + (2 * e' + 63 * N * e) ≤ sqrt (r ^ 2 + 10 ^ 4 * N ^ 2 * (e' + e) * z) := by
  have h1 : 1 ≤ N * z := by nlinarith
  have hNz : r₁ ≤ N * z := hr1LeSqrtNZ.trans (sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩)
  rw [le_sqrt (by positivity) (by positivity)]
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
  obtain ⟨p, hp, hpmin⟩ := Int.exists_least_of_bdd (P := fun z ↦ y ≤ F z)
    ⟨lo, fun z hz ↦ not_lt.1 fun hh ↦ by grind⟩ ⟨b, hb⟩
  obtain ⟨q, hq, hqmin⟩ := Int.exists_least_of_bdd (P := fun z ↦ b ≤ z ∧ F z < y)
    ⟨b, fun z hz ↦ hz.1⟩ ⟨hi, by omega, hhi⟩
  refine ⟨p, q, ?_⟩
  unfold MonotoneOn at hmono
  unfold AntitoneOn at hanti
  grind

theorem exp_ceil_log_grid_bounds {β u η : ℝ} (hβ : 0 < β) (hu : β ≤ u) (hη : 0 < η) :
    u ≤ β * Real.exp (⌈Real.log (u / β) / η⌉₊ * η) ∧
      β * Real.exp (⌈Real.log (u / β) / η⌉₊ * η) < u * Real.exp η := by
  have h := div_pos (hβ.trans_le hu) hβ
  constructor
  · rw [← div_le_iff₀' hβ, ← Real.log_le_iff_le_exp h, ← div_le_iff₀ hη]
    exact Nat.le_ceil _
  · grw [Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg ((one_le_div hβ).2 hu)) hη.le)]
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul, Real.exp_add, Real.exp_log h]
    field_simp <;> linarith

open Real in
theorem ceil_log_div_le_of_le_exp {β v η : ℝ} {K : ℕ} (hβ : 0 < β) (statusFlagWeight : 0 < v) (hη : 0 < η)
    (hK : v ≤ β * exp (K * η)) : ⌈log (v / β) / η⌉₊ ≤ K :=
  Nat.ceil_le.2 <| by rwa [div_le_iff₀ hη, log_le_iff_le_exp (by positivity), div_le_iff₀' hβ]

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

theorem single_digit_eq_moved_base_F (P Q μ : ℝ) : (Set.Icc P Q).indicator (fun μ : ℝ ↦ 1 / μ) μ =
    (if P ≤ μ ∧ μ ≤ Q then (1 : ℝ) else 0) / μ := by
  aesop

end TiledWindowApprox

namespace TiledWindowSupport

variable {e : ℝ → ℝ} {η h : ℝ}

theorem discrete_window_nonneg (he : IsTiledWindowKernel η e) (hη : 0 < η) (j₁ j₂ t : ℤ) : 0 ≤ discreteTiledWindow e η h j₁ j₂ t :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ he.nonneg _) (Finset.sum_nonneg fun _ _ ↦ he.nonneg _)

theorem tiled_window_eq_zero_of_outside (he : IsTiledWindowKernel η e) (hη : 0 < η) (hContEps : η ≤ 1 / 5) (hh : 0 < h) {j₁ j₂ t : ℤ}
    (ht : t < j₁ - kernelSupportRadius η h ∨ j₂ + kernelSupportRadius η h ≤ t) : discreteTiledWindow e η h j₁ j₂ t = 0 :=
  discrete_window_eq_zero_outside he hη hContEps hh (by grind)

theorem ramp_slice_le_one (A α : ℕ) (x : ℝ) : basePoint A α x ≤ 1 := min_le_left _ _

theorem ramp_slice_zero (A α : ℕ) : basePoint A α 0 = 0 := TiledWindowApprox.ramp_slice_zero A α

theorem measurable_comp_linearSliceRamp (A α : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) : Measurable fun μ ↦ basePoint A α (φ μ) :=
  (TiledWindowApprox.continuous_ramp_slice A α).measurable.comp hφ

end TiledWindowSupport

open Real in
/-- The digit profile bounds give the corresponding projective comparison. -/
theorem projective_comparison_of_profile_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : binEntropy x ≤ 3 * √x := by
  rcases h0.eq_or_lt with rfl | hx
  · simp
  have hA := log_le_sub_one_of_pos (inv_pos.mpr (sqrt_pos.mpr hx))
  have hB := log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 - x))
  rw [log_inv, log_sqrt h0] at hA
  rw [log_inv] at hB
  simp [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  nlinarith [sqrt_nonneg x, show x * (√x)⁻¹ = √x by grind, mul_inv_cancel₀ (by linarith : 0 < 1 - x).ne']




theorem mul_quarter_defect_le_inv_pow_nineteen {T modulusFactor : ℝ} (hT : 100 ≤ T) (hFactorLeScale : modulusFactor ≤ T) :
    modulusFactor * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ ≤ (T ^ 190)⁻¹ ∧ (T ^ 190)⁻¹ < 1 := by
  refine ⟨?_, inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by decide))⟩
  field_simp
  nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ T) (show 2 ≤ 10 by decide)]

theorem truncation_dist_budget_le {T β MatchesOrbitActivity modulusFactor : ℝ} (hT : 100 ≤ T) (hScalarNeZero : 0 ≤ modulusFactor) (hFactorLeScale : modulusFactor ≤ T) (hβ : T ^ 200 ≤ β)
    (hWitnessEstimate : MatchesOrbitActivity ≤ β * T ^ 2) :
    41 * modulusFactor * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ ≤ 1 ∧
    4 * (MatchesOrbitActivity * (41 * modulusFactor * (T ^ 200)⁻¹ + (T ^ 200)⁻¹)) + 2 * MatchesOrbitActivity / T ^ 200 + 4 +
      MatchesOrbitActivity * (41 * modulusFactor * (T ^ 200)⁻¹ + (T ^ 200)⁻¹) ≤ β * (T ^ 190)⁻¹ := by
  have h1 : 1 ≤ T := by linarith
  constructor
  · field_simp
    nlinarith [pow_le_pow_right₀ h1 (show 2 ≤ 200 by decide)]
  · have : 0 < β := lt_of_lt_of_le (by positivity) hβ
    grw [hWitnessEstimate, hFactorLeScale]
    rw [← add_one_mul, div_eq_mul_inv, show (T ^ 190)⁻¹ = T ^ 10 * (T ^ 200)⁻¹ by field_simp]
    have h4 : 4 ≤ 4 * β * (T ^ 200)⁻¹ := by field_simp; linarith
    have h : 205 * T ^ 3 + 7 * T ^ 2 + 4 ≤ T ^ 10 := by
      nlinarith [pow_le_pow_left₀ (by norm_num) hT 7, one_le_pow₀ h1 (n := 3)]
    linarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ β * (T ^ 200)⁻¹)]

theorem tau_le_inv_pow_thousand {T e τ : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1000 ≤ c) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹)
    (hτ : τ ≤ (e / T) ^ 4) : τ ≤ (T ^ 1000)⁻¹ := by
  have h1 : 1 ≤ T := by linarith
  grw [hτ, div_le_self he0.le h1, he, ← hc]
  exact pow_le_of_le_one (by positivity) (by bound) (by decide)

theorem shear_modulus_ratio_le_inv_pow {T k coordinateModuli denomMod : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1000 ≤ c) (hk : k ≤ T ^ 61)
    (hWeightNonnegative : 0 < coordinateModuli) (hModulusRatioBound : coordinateModuli * T ^ c ≤ denomMod) : (k + 2) * coordinateModuli / denomMod ≤ 3 * (T ^ 939)⁻¹ := by
  have : 1 ≤ T := by linarith
  have hd := lt_of_lt_of_le (by positivity) hModulusRatioBound
  grw [hk, ← hModulusRatioBound, ← hc] <;> try positivity
  field_simp
  linarith [one_le_pow₀ this (n := 61)]

theorem combined_shear_error_le_inv_pow {T τ w : ℝ} (hT : 100 ≤ T) (hWeightNonneg : 0 ≤ τ) (hτ : τ ≤ (T ^ 1000)⁻¹) (hw : w ≤ 3 * (T ^ 939)⁻¹) :
    τ / 4 + (τ / 4 + w) ≤ (T ^ (4 * 200 + 4))⁻¹ := by
  have h1 : 1 ≤ T := by linarith
  rw [show (T ^ (4 * 200 + 4))⁻¹ = T ^ 135 * (T ^ 939)⁻¹ by field_simp]
  nlinarith [inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by norm_num : 939 ≤ 1000)), pow_le_pow_right₀ h1 (by norm_num : 1 ≤ 135)]





open NumberField Ideal

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]

theorem int_span_nat_prime_is_maximal {p : ℕ} (hp : p.Prime) : (span {(p : ℤ)}).IsMaximal :=
  @Int.ideal_span_isMaximal_of_prime p ⟨hp⟩

omit [IsGalois ℚ L] in
theorem ne_bot_of_mem_primes_over_prime {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) : P ≠ ⊥ :=
  ne_bot_of_mem_primesOver (by aesop) hP

omit [IsGalois ℚ L] in
theorem is_maximal_of_mem_primes_over_prime {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) : P.IsMaximal :=
  hP.1.isMaximal (ne_bot_of_mem_primes_over_prime hp hP)

omit [IsGalois ℚ L] in
theorem finite_primes_over_int_span (p : ℕ) : ((span {(p : ℤ)}).primesOver (𝓞 L)).Finite :=
  Algebra.QuasiFinite.finite_primesOver _

/-- Every prime above a rational prime admits an arithmetic Frobenius automorphism. -/
theorem exists_arith_frob_of_mem_primes_over {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) : ∃ σ : L ≃ₐ[ℚ] L, IsArithFrobAt ℤ σ P := by
  have := hP.1
  have := P.finiteQuotientOfFreeOfNeBot (ne_bot_of_mem_primes_over_prime hp hP)
  exact IsArithFrobAt.exists_of_isInvariant ℤ _ P

/-- Arithmetic Frobenius is unique at primes above a rational prime avoiding the discriminant. -/
theorem arith_frob_unique_of_not_dvd_discr {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr L) {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) {σ τ : L ≃ₐ[ℚ] L}
    (hσ : IsArithFrobAt ℤ σ P) (hτ : IsArithFrobAt ℤ τ P) : σ = τ := by
  have := is_maximal_of_mem_primes_over_prime hp hP
  have := (not_dvd_discr_iff_forall_liesOver L (𝓞 L) (Nat.prime_iff_prime_int.mp hp)).mp hd P this hP.2
  have := IsGaloisGroup.faithful ℤ (G := L ≃ₐ[ℚ] L) (B := 𝓞 L)
  exact eq_of_smul_eq_smul (DFunLike.congr_fun (AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt hσ hτ P.primeCompl_le_nonZeroDivisors))

/-- The inertia subgroup is trivial at a prime above a rational prime avoiding the discriminant. -/
theorem inertia_eq_bot_of_not_dvd_discr {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr L) {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) : P.inertia (L ≃ₐ[ℚ] L) = ⊥ := by
  obtain ⟨σ, hσ⟩ := exists_arith_frob_of_mem_primes_over hp hP
  exact (Subgroup.eq_bot_iff_forall _).mpr fun τ hτ ↦ mul_eq_right.mp (arith_frob_unique_of_not_dvd_discr hp hd hP
    (fun x ↦ by simpa [mul_smul] using add_mem (mem_inertia.mp hτ (σ • x)) (hσ x)) hσ)

omit [IsGalois ℚ L] in
theorem card_primes_over_prime_ne_zero {p : ℕ} (hp : p.Prime) :
    Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} ≠ 0 :=
  haveI := int_span_nat_prime_is_maximal hp; Nat.card_pos.ne'

/-- At an unramified prime the number of primes above it times their common inertia degree equals the field degree. -/
theorem card_primes_mul_inertia_deg_eq_finrank {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr L)
    {P : Ideal (𝓞 L)} (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) :
    Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} * P.inertiaDeg ℤ =
      Module.finrank ℚ L := by
  have := int_span_nat_prime_is_maximal hp
  have ⟨_, _⟩ := hP
  have h := ncard_primesOver_mul_card_inertia_mul_finrank (G := L ≃ₐ[ℚ] L)
    (span {(p : ℤ)}) P
  rw [inertia_eq_bot_of_not_dvd_discr hp hd hP, Subgroup.card_bot, mul_one, IsGalois.card_aut_eq_finrank] at h
  simp_all

omit [IsGalois ℚ L] in
/-- The absolute norm of a prime above p is p raised to its inertia degree. -/
theorem abs_norm_eq_pow_inertia_deg {p : ℕ} {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) : absNorm P = p ^ P.inertiaDeg ℤ := by
  have ⟨_, _⟩ := hP
  exact (pow_inertiaDeg p P).symm

open Fintype in
omit [IsGalois ℚ L] in
/-- A prime above p has norm p exactly when every residue is fixed by the pth power map. -/
theorem abs_norm_eq_iff_sub_pow_mem {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) :
    absNorm P = p ↔ ∀ x : 𝓞 L, x - x ^ p ∈ P := by
  have := is_maximal_of_mem_primes_over_prime hp hP
  let := Quotient.field P
  have := ofFinite (𝓞 L ⧸ P)
  have hcard : absNorm P = card (𝓞 L ⧸ P) := by
    rw [absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  rw [show (∀ x : 𝓞 L, x - x ^ p ∈ P) ↔ ∀ y : 𝓞 L ⧸ P, y ^ p = y by
    simp [Ideal.Quotient.mk_surjective.forall, ← Ideal.Quotient.eq, eq_comm]]
  refine ⟨fun h y ↦ by rw [← h, hcard, FiniteField.pow_card], fun h ↦ ?_⟩
  have e := abs_norm_eq_pow_inertia_deg hP
  have hle : card (𝓞 L ⧸ P) ≤ p := by
    have h0 := FiniteField.X_pow_card_sub_X_ne_zero (𝓞 L ⧸ P) hp.one_lt
    rw [← FiniteField.X_pow_card_sub_X_natDegree_eq (𝓞 L ⧸ P) hp.one_lt]
    refine Polynomial.card_le_degree_of_subset_roots fun y _ ↦ ?_
    simp_all
  have := Nat.le_self_pow (inertiaDeg_pos P ℤ).ne' p
  omega

omit [IsGalois ℚ L] in
/-- The identity is an arithmetic Frobenius at a prime above p exactly when its absolute norm equals p. -/
theorem is_arith_frob_one_iff_abs_norm_eq {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) :
    IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P ↔ absNorm P = p := by
  rw [abs_norm_eq_iff_sub_pow_mem hp hP, IsArithFrobAt, AlgHom.IsArithFrobAt, ← hP.2.over, Int.card_ideal_quot]
  simp

omit [IsGalois ℚ L] in
/-- A prime ideal of absolute norm p lies above the rational prime p. -/
theorem mem_primes_over_of_abs_norm_eq_prime {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)} (hPp : P.IsPrime)
    (hn : absNorm P = p) : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) := by
  refine ⟨hPp, ⟨(int_span_nat_prime_is_maximal hp).eq_of_le (IsPrime.under ℤ P).ne_top
    ((span_singleton_le_iff_mem _).mpr ?_)⟩⟩
  rw [under, mem_comap, map_natCast, ← hn]
  exact absNorm_mem P

/-- Counts primes whose Frobenius satisfies a predicate by summing the corresponding Frobenius fiber cardinalities. -/
theorem card_primes_over_frob_pred_eq_sum {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr L)
    (q : (L ≃ₐ[ℚ] L) → Prop) [DecidablePred q] :
    Nat.card {P // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
        ∃ c, q c ∧ IsArithFrobAt ℤ c P} =
      ∑ c ∈ Finset.univ.filter q, Nat.card {P //
        P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧ IsArithFrobAt ℤ c P} := by
  let s := fun c : L ≃ₐ[ℚ] L ↦ {P | P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧ IsArithFrobAt ℤ c P}
  have h := (Finset.univ.filter q).finite_toSet.ncard_biUnion (s := s)
    (fun _ _ ↦ (finite_primes_over_int_span p).subset fun _ h ↦ h.1)
    (fun _ _ _ _ h ↦ Set.disjoint_left.mpr fun _ ha hb ↦
      h (arith_frob_unique_of_not_dvd_discr hp hd ha.1 ha.2 hb.2))
  simp only [finsum_mem_eq_finite_toFinset_sum _ (Finset.finite_toSet _), Finset.finite_toSet_toFinset, ← Nat.card_coe_set_eq] at h
  refine Eq.trans ?_ h
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight fun P ↦ ?_
  simp [s]


variable (K : IntermediateField ℚ L)

variable (L)

/-- Arithmetic Frobenius shares sum to one at every rational prime avoiding the discriminant. -/
theorem sum_arith_frob_share_eq_one {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr L) :
    ∑ c : L ≃ₐ[ℚ] L, arithmeticFrobeniusShare L c p = 1 := by
  simp only [arithmeticFrobeniusShare, hp, hd, not_false_eq_true, and_self, ↓reduceIte]
  rw [← Finset.sum_div, ← Nat.cast_sum, ← Finset.filter_true_of_mem fun c (_ : c ∈ Finset.univ) ↦ trivial,
    ← card_primes_over_frob_pred_eq_sum hp hd, Nat.card_congr (Equiv.subtypeEquivRight fun P ↦ ⟨And.left,
      fun h ↦ ⟨h, (exists_arith_frob_of_mem_primes_over hp h).imp fun _ ↦ And.intro trivial⟩⟩),
    div_self (Nat.cast_ne_zero.mpr (card_primes_over_prime_ne_zero hp))]

/-- Arithmetic Frobenius shares form a prime share distribution. -/
theorem arith_frob_share_distribution : IsPrimeShareDistribution (arithmeticFrobeniusShare L) := by
  refine ⟨fun c p ↦ ?_, fun p ↦ ?_, (Nat.divisors (discr L).natAbs).finite_toSet.subset fun p hp ↦
    Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (not_not.mp fun hd ↦ hp.2 (sum_arith_frob_share_eq_one L hp.1 hd)),
      Int.natAbs_ne_zero.mpr (discr_ne_zero L)⟩⟩
  · unfold arithmeticFrobeniusShare
    positivity
  · by_cases h : p.Prime ∧ ¬ (p : ℤ) ∣ discr L
    · exact (sum_arith_frob_share_eq_one L h.1 h.2).le
    simp [arithmeticFrobeniusShare, h]

open scoped Classical in
/-- Expresses the degree one prime count of an intermediate field through the Frobenius shares of its fixing subgroup. -/
theorem degree_one_count_eq_sum_frob_shares (K : IntermediateField ℚ L) {p : ℕ} (hp : p.Prime)
    (hd : ¬ (p : ℤ) ∣ discr L) :
    (degreeOnePrimeCount K p : ℝ) = Module.finrank ℚ L / Nat.card K.fixingSubgroup *
      ∑ c ∈ (Finset.univ.filter (· ∈ K.fixingSubgroup)), arithmeticFrobeniusShare L c p := by
  have := int_span_nat_prime_is_maximal hp
  obtain ⟨⟨P₀, hP₀⟩⟩ : Nonempty ((span {(p : ℤ)}).primesOver (𝓞 L)) := inferInstance
  have ⟨_, _⟩ := hP₀
  let S := {P | P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
      ∃ c ∈ K.fixingSubgroup, IsArithFrobAt ℤ c P}
  let T := {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ absNorm 𝔭 = p}
  have : Fintype T := @Fintype.ofFinite T
    (Finite.Set.subset _ fun 𝔭 h ↦ mem_primes_over_of_abs_norm_eq_prime hp h.1 h.2)
  have : Finite S := Finite.Set.subset _ fun P h ↦ h.1
  let g : S → T := fun P ↦
    ⟨P.1.under (𝓞 K), by have := P.2.1.1
                         infer_instance, by
      have ⟨_, _⟩ := P.2.1
      obtain ⟨c, hc, hF⟩ := P.2.2
      refine (abs_norm_eq_iff_sub_pow_mem hp ⟨IsPrime.under (𝓞 K) P.1, ⟨over_def P.1 _⟩⟩).2 fun y ↦ ?_
      have h1 := hF (algebraMap (𝓞 K) (𝓞 L) y)
      rw [MulSemiringAction.toAlgHom_apply, ← P.2.1.2.over, Int.card_ideal_quot] at h1
      have e : c • algebraMap (𝓞 K) (𝓞 L) y = algebraMap (𝓞 K) (𝓞 L) y := by bound
      simp_all⟩
  have key : ∀ 𝔮, Nat.card {x // g x = 𝔮} * P₀.inertiaDeg ℤ = Nat.card K.fixingSubgroup := by
    intro 𝔮
    have ⟨_, _⟩ := mem_primes_over_of_abs_norm_eq_prime hp 𝔮.2.1 𝔮.2.2
    obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (𝔮.1.primesOver (𝓞 L)))
    have : IsGaloisGroup K.fixingSubgroup K L := IsGaloisGroup.intermediateField (L ≃ₐ[ℚ] L) ℚ L K
    have := IsGaloisGroup.of_isFractionRing K.fixingSubgroup (𝓞 K) (𝓞 L) K L
    have : Q.LiesOver (span {(p : ℤ)}) := .trans Q 𝔮.1 _
    have h := ncard_primesOver_mul_card_inertia_mul_finrank (G := K.fixingSubgroup) 𝔮.1 Q
    rw [(Subgroup.eq_bot_iff_forall (Q.inertia K.fixingSubgroup)).mpr fun τ hτ ↦ Subtype.ext <| by
      have h1 : (τ : L ≃ₐ[ℚ] L) ∈ Q.inertia (L ≃ₐ[ℚ] L) := by simpa
      rwa [inertia_eq_bot_of_not_dvd_discr hp hd ⟨‹_›, this⟩, Subgroup.mem_bot] at h1, Subgroup.card_bot, mul_one] at h
    rw [inertiaDeg_eq_of_isGaloisGroup (span {(p : ℤ)}) P₀ Q (L ≃ₐ[ℚ] L), inertiaDeg_tower (R := ℤ) 𝔮.1 Q,
      Nat.pow_right_injective hp.two_le ((pow_inertiaDeg p 𝔮.1).trans (𝔮.2.2.trans (pow_one p).symm)), one_mul, ← h,
      ← Nat.card_coe_set_eq]
    congr 1
    refine Nat.card_congr ⟨fun x ↦ ⟨x.1.1, x.1.2.1.1, ⟨(congrArg Subtype.val x.2).symm⟩⟩,
      fun Q ↦ have hP := ⟨Q.2.1, .trans Q.1 𝔮.1 _⟩
        ⟨⟨Q.1, hP, ?_⟩, ?_⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    · have := Q.1.finiteQuotientOfFreeOfNeBot (ne_bot_of_mem_primes_over_prime hp hP)
      obtain ⟨τ, hτ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) K.fixingSubgroup Q.1
      refine ⟨τ, τ.2, fun x ↦ ?_⟩
      have h := hτ x
      rw [MulSemiringAction.toAlgHom_apply, ← Submodule.cardQuot_apply, ← absNorm_apply, ← over_def Q.1 𝔮.1,
        𝔮.2.2] at h
      rwa [MulSemiringAction.toAlgHom_apply, ← hP.2.over, Int.card_ideal_quot]
    · exact Subtype.ext (over_def Q.1 𝔮.1).symm
  have h : Nat.card S * P₀.inertiaDeg ℤ = Nat.card T * Nat.card K.fixingSubgroup := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv g), Nat.card_sigma, Finset.sum_mul]
    simp_rw [key]
    simp [Nat.card_eq_fintype_card]
  change _ = degreeOnePrimeCount K p * _ at h
  have h2 := congrArg (Nat.cast : ℕ → ℝ) h
  push_cast at h2
  have := (Nat.cast_ne_zero (R := ℝ)).mpr (Nat.card_pos (α := K.fixingSubgroup)).ne'
  have := (Nat.cast_ne_zero (R := ℝ)).mpr (card_primes_over_prime_ne_zero (L := L) hp)
  simp only [arithmeticFrobeniusShare, hp, hd, not_false_eq_true, and_self, ↓reduceIte]
  rw [← Finset.sum_div, ← Nat.cast_sum, ← card_primes_over_frob_pred_eq_sum hp hd (· ∈ K.fixingSubgroup),
    ← card_primes_mul_inertia_deg_eq_finrank hp hd hP₀, Nat.cast_mul]
  change (degreeOnePrimeCount K p : ℝ) = _ * ((Nat.card S : ℝ) / _)
  field_simp
  grind

open scoped Classical in
/-- The degree one prime count in a Galois field equals its degree at completely split primes and zero at other unramified primes. -/
theorem degree_one_count_eq_ite_split {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr L) :
    (degreeOnePrimeCount L p : ℝ) = if p ∈ completelySplitPrimeSet L then (Module.finrank ℚ L : ℝ) else 0 := by
  have hg := card_primes_over_prime_ne_zero (L := L) hp
  have hr : degreeOnePrimeCount L p = Nat.card {P // P ∈ _ ∧ _} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun P ↦
      ⟨fun h ↦ have h' := mem_primes_over_of_abs_norm_eq_prime hp h.1 h.2
        ⟨h', (is_arith_frob_one_iff_abs_norm_eq hp h').mpr h.2⟩,
       fun h ↦ ⟨h.1.1, (is_arith_frob_one_iff_abs_norm_eq hp h.1).mp h.2⟩⟩)
  simp only [completelySplitPrimeSet, arithmeticFrobeniusShare, Set.mem_setOf_eq, hp, hd, true_and, not_false_eq_true, ↓reduceIte, hr, div_eq_one_iff_eq ((Nat.cast_ne_zero (R := ℝ)).mpr hg), Nat.cast_inj]
  by_cases hex : ∃ P ∈ (span {(p : ℤ)}).primesOver (𝓞 L), IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P
  · obtain ⟨P₀, hP₀, h1⟩ := hex
    have e : Nat.card {P // P ∈ _ ∧ IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P} =
        Nat.card {P // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun P ↦ ⟨And.left, fun hP ↦ ⟨hP, by
        have ⟨_, _⟩ := hP
        have ⟨_, _⟩ := hP₀
        obtain ⟨τ, hτ⟩ := exists_smul_eq_of_isGaloisGroup (span {(p : ℤ)}) P₀ P (L ≃ₐ[ℚ] L)
        simpa [hτ] using h1.conj τ⟩⟩)
    have hn := card_primes_mul_inertia_deg_eq_finrank hp hd hP₀
    rw [Nat.pow_right_injective hp.two_le (((abs_norm_eq_pow_inertia_deg hP₀).symm.trans
        ((is_arith_frob_one_iff_abs_norm_eq hp hP₀).mp h1)).trans (pow_one p).symm), mul_one] at hn
    simp_all
  · rw [Nat.card_eq_zero.mpr (Or.inl (Subtype.isEmpty_of_false fun P h ↦ hex ⟨P, h⟩)), if_neg hg.symm,
      Nat.cast_zero]

end ShuktaAnalysis
end

noncomputable section

namespace ShuktaAnalysis

open Real MeasureTheory Filter Topology

open Finset in
/-- The logarithmic prime mass in the interval from a scale to four times that scale equals the corresponding difference of Chebyshev theta. -/
theorem sum_log_primes_quad_window_eq_theta (Z : ℝ) (integerNodeProjectiveConv : 0 ≤ Z) :
    ∑ p ∈ (Ioc ⌊Z⌋₊ ⌊4 * Z⌋₊).filter Nat.Prime, log p =
      Chebyshev.theta (4 * Z) - Chebyshev.theta Z := by
  simp [Chebyshev.theta, sum_filter]
  rw [eq_sub_iff_add_eq, add_comm, sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_le_floor (by linarith))]

open Chebyshev in
/-- Eventually the Chebyshev theta increment from a scale to four times that scale is at least the scale. -/
theorem eventually_le_theta_quad_sub_theta : ∀ᶠ Z : ℝ in atTop,
    Z ≤ theta (4 * Z) - theta Z := by
  filter_upwards [(isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1 / 100), eventually_ge_atTop (10 : ℝ)] with Z h hZ
  have h4 := theta_ge' (x := 4 * Z) (by linarith)
  have h5 := theta_le_log4_mul_x (x := Z) (by linarith)
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, Nat.cast_ofNat] at h5
  replace h := (le_norm_self _).trans h
  rw [← sqrt_eq_rpow, norm_of_nonneg (sqrt_nonneg _)] at h
  have hl := log_le_log (by positivity : 0 < 4 * Z + 2) (show 4 * Z + 2 ≤ Z ^ 2 by nlinarith)
  rw [log_pow, Nat.cast_ofNat] at hl
  rw [show √(4 * Z) = 2 * √Z by norm_num] at h4
  have hm : log (4 * Z) ≤ √Z / 50 := by
    linarith [log_le_log (by positivity : 0 < 4 * Z) (le_add_of_nonneg_right zero_le_two)]
  nlinarith [mul_le_mul_of_nonneg_left hm (sqrt_nonneg Z), log_two_gt_d9,
    sq_sqrt (by positivity : 0 ≤ Z), sq_nonneg (√Z - 1)]


/-- Gives the logarithm of a prime as a complex coefficient and vanishes at other integers. -/
def primeLogCoeff (n : ℕ) : ℂ := if n.Prime then (log n : ℂ) else 0

/-- Subtracts the prime supported logarithmic coefficient from the von Mangoldt coefficient. -/
def higherPrimePowerLogCoeff : ℕ → ℂ :=
  (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) - primeLogCoeff

lemma lseries_summable_prime_log_coeff {s : ℂ} (hs : 1 < s.re) : LSeriesSummable primeLogCoeff s :=
  Summable.of_norm_bounded (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm
    fun n ↦ LSeries.norm_term_le s (by
      unfold primeLogCoeff
      split_ifs with hn <;> simp [ArithmeticFunction.vonMangoldt_apply_prime, hn])

open ArithmeticFunction in
open Nat in
/-- The Dirichlet series supported on proper prime powers converges absolutely for real arguments greater than one half. -/
lemma lseries_summable_higher_prime_powers {y : ℝ} (hy : 1 / 2 < y) :
    LSeriesSummable higherPrimePowerLogCoeff y := by
  refine ((Subtype.val_injective (p := IsPrimePow)).summable_iff fun n hn ↦ ?_).mp
    (Primes.prodNatEquiv.summable_iff.mp ?_)
  · have h : ¬ IsPrimePow n := fun h ↦ hn ⟨⟨n, h⟩, rfl⟩
    simp [LSeries.term_def, higherPrimePowerLogCoeff, primeLogCoeff, vonMangoldt_eq_zero_iff.mpr h,
      show ¬ n.Prime from fun hp ↦ h hp.isPrimePow]
  set a : Primes → ℝ := fun p ↦ ‖LSeries.term primeLogCoeff ((2 * y : ℝ) : ℂ) p‖
  set r : ℝ := (2 : ℝ) ^ y
  have hr : 1 < r := one_lt_rpow (by norm_num) (by linarith)
  have ha : Summable a :=
    (lseries_summable_prime_log_coeff (by simp
                                          linarith)).norm.comp_injective Subtype.val_injective
  have hg : Summable fun k : ℕ ↦ r⁻¹ ^ (k - 1) := by
    rw [← summable_nat_add_iff 1]
    simpa using summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr)
  refine (ha.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) (fun _ ↦ by positivity)).of_norm_bounded ?_
  rintro ⟨p, _ | k⟩
  · simp [LSeries.term_def, higherPrimePowerLogCoeff, primeLogCoeff, p.prop, vonMangoldt_apply_prime p.prop, a]
  have hp2 : (2 : ℝ) ≤ (p : ℕ) := mod_cast p.prop.two_le
  set q : ℝ := ((p : ℕ) : ℝ) ^ y
  have hq : r ≤ q := by bound
  have h : ((p : ℕ) : ℝ) ^ (2 * y) = q ^ 2 := by
    rw [mul_comm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_mul_natCast (by positivity)]
  simp [a, LSeries.norm_term_eq, p.prop.ne_zero, higherPrimePowerLogCoeff, primeLogCoeff,
    Prime.not_prime_pow, vonMangoldt_apply_pow, vonMangoldt_apply_prime p.prop, p.prop, h]
  rw [← rpow_pow_comm (by positivity), show k + 1 + 1 = 2 + k by omega, pow_add]
  try rw [inv_pow]
  rw [← div_eq_mul_inv, div_div]
  gcongr

/-- The logarithmic prime series equals the negative zeta logarithmic derivative minus a remainder analytic to the right of one half. -/
theorem exists_analytic_prime_power_remainder :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re} ∧
      ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (log p : ℂ) * (p : ℂ) ^ (-w) =
        -deriv riemannZeta w / riemannZeta w - h w := by
  refine ⟨LSeries higherPrimePowerLogCoeff, (LSeries_analyticOnNhd _).mono fun w hw ↦ (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ ↦ lseries_summable_higher_prime_powers).trans_lt (by simp_all), fun w hw ↦ ?_⟩
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hw,
    higherPrimePowerLogCoeff, LSeries_sub (ArithmeticFunction.LSeriesSummable_vonMangoldt hw)
      (lseries_summable_prime_log_coeff hw), sub_sub_cancel, LSeries,
    ← tsum_subtype_eq_of_support_subset (s := {n : ℕ | n.Prime}) fun n hn ↦ by
      by_contra h
      exact hn (by simp_all [LSeries.term_def, primeLogCoeff])]
  exact tsum_congr fun p ↦ by
    simp [primeLogCoeff, p.2, p.2.ne_zero, Complex.cpow_neg, div_eq_mul_inv]

theorem analyticAt_zeta_log_deriv {w : ℂ} (hw : w ≠ 1) (h0 : riemannZeta w ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ ↦ deriv riemannZeta z / riemannZeta z) w := by
  have hζ :=
    (DifferentiableOn.analyticOnNhd (fun z hz ↦ (differentiableAt_riemannZeta hz).differentiableWithinAt)
      isOpen_compl_singleton) w hw
  fun_prop

/-- The negative logarithmic derivative of the Riemann zeta function is a simple pole term plus an analytic remainder near one. -/
theorem exists_zeta_log_deriv_pole_remainder :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 1 ∧
      ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w := by
  set Z : ℂ → ℂ := Function.update (fun w ↦ (w - 1) * riemannZeta w) 1 1 with hZ
  have hE : ∀ w : ℂ, w ≠ 1 → Z =ᶠ[𝓝 w] fun u ↦ (u - 1) * riemannZeta u := fun w hw ↦ by
    filter_upwards [isOpen_compl_singleton.mem_nhds hw] with u hu
    simp_all
  have hZc := continuousAt_update_same.2 riemannZeta_residue_one
  have hA := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt (by
    filter_upwards [self_mem_nhdsWithin] with w hw using
      ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hw)).congr_of_eventuallyEq (hE w hw)) hZc
  have h1 : Z 1 ≠ 0 := by simp_all
  refine ⟨fun w ↦ -(deriv Z w / Z w), (hA.deriv.div hA h1).neg, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (hZc.eventually_ne h1), self_mem_nhdsWithin] with w hz hw
  have hd : deriv Z w = riemannZeta w + (w - 1) * deriv riemannZeta w := by
    rw [(hE w hw).deriv_eq, (show HasDerivAt (fun u : ℂ ↦ (u - 1) * riemannZeta u)
        (1 * riemannZeta w + (w - 1) * deriv riemannZeta w) w from
      ((hasDerivAt_id w).sub_const 1).mul (differentiableAt_riemannZeta hw).hasDerivAt).deriv, one_mul]
  grind


open Filter Ideal NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- Gives the inverse complex power of the absolute norm when that norm is prime and zero otherwise. -/
def primeNormIdealTerm (P : Ideal (𝓞 K)) (w : ℂ) : ℂ :=
  if (absNorm P).Prime then (absNorm P : ℂ) ^ (-w) else 0

/-- The prime norm ideal terms are summable in the half plane of absolute convergence. -/
theorem summable_prime_norm_ideal_terms {w : ℂ} (hw : 1 < w.re) :
    Summable fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦ primeNormIdealTerm K P.1 w := by
  refine Summable.of_norm_bounded ((summable_ideal_absNorm_rpow K hw).comp_injective
    (i := fun P ↦ ⟨P.1, P.2.2⟩) (by intro P Q h; aesop)) fun P ↦ ?_
  simp only [Function.comp_apply, primeNormIdealTerm]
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
def primeNormIdealFiberEquiv (p : Nat.Primes) :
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
  have hs := (summable_prime_norm_ideal_terms K hw).comp_injective
    (Subtype.val_injective (p := fun P ↦ (absNorm P.1).Prime))
  have h := ((Equiv.sigmaFiberEquiv (primeNormIdealPrime K)).hasSum_iff.mpr hs.hasSum).sigma
    fun p ↦ Summable.of_finite.hasSum
  rw [← Subtype.val_injective.tsum_eq (g := (@Subtype.val {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} (fun P ↦ (absNorm P.1).Prime)))
    (fun P hP ↦ by simp [primeNormIdealTerm] at *; grind)]
  refine h.tsum_eq.symm.trans ?_
  refine tsum_congr fun p ↦ ?_
  simp [Function.comp_def, primeNormIdealTerm, show ∀ x : {x // primeNormIdealPrime K x = p},
    absNorm x.1.1.1 = p from fun x ↦ congrArg Subtype.val x.2, p.prop, tsum_const, nsmul_eq_mul,
    Nat.card_congr (primeNormIdealFiberEquiv K p), degreeOnePrimeCount]

end ShuktaAnalysis

namespace ShuktaAnalysis

open Real Filter Topology NumberField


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

variable (L : Type*) [Field L] [NumberField L]

open scoped Classical in
/-- Gives the inverse shifted power on completely split primes and zero elsewhere. -/
def shiftedSplitPrimeWeight (ε : ℝ) (n : ℕ) : ℝ :=
  if n ∈ completelySplitPrimeSet L then (n : ℝ) ^ (-(1 + ε)) else 0

/-- Weights a rational prime by its degree one prime count times its inverse shifted power. -/
def shiftedDegreeOnePrimeWeight (ε : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then (degreeOnePrimeCount L n : ℝ) * (n : ℝ) ^ (-(1 + ε)) else 0

theorem summable_shifted_split_prime_weight {ε : ℝ} (hε : 0 < ε) : Summable (shiftedSplitPrimeWeight L ε) :=
  (summable_nat_rpow.mpr (by linarith : -(1 + ε) < -1)).indicator _

/-- Lists the rational prime factors of the absolute discriminant of the number field. -/
def discriminantPrimeFactors : Finset ℕ :=
  (discr L).natAbs.primeFactors

/-- For a Galois field, the total degree one prime weight splits into a degree scaled split prime sum and a finite discriminant contribution. -/
theorem tsum_degree_one_weight_eq_split_add [IsGalois ℚ L] {ε : ℝ} (hε : 0 < ε) :
    ∑' n, shiftedDegreeOnePrimeWeight L ε n =
      Module.finrank ℚ L * ∑' n, shiftedSplitPrimeWeight L ε n + ∑ n ∈ discriminantPrimeFactors L, shiftedDegreeOnePrimeWeight L ε n := by
  have hfin : ∀ n ∉ discriminantPrimeFactors L,
      (if n ∈ discriminantPrimeFactors L then shiftedDegreeOnePrimeWeight L ε n else 0) = 0 := by simp_all
  have H := ((summable_shifted_split_prime_weight L hε).hasSum.mul_left (Module.finrank ℚ L : ℝ)).add
    (hasSum_sum_of_ne_finset_zero hfin)
  simp at H
  refine (tsum_congr fun n ↦ ?_).trans H.tsum_eq
  have hd : n ∈ discriminantPrimeFactors L ↔ n.Prime ∧ (n : ℤ) ∣ discr L := by
    simp [discriminantPrimeFactors, Int.ofNat_dvd_left, discr_ne_zero]
  by_cases hp : n.Prime ∧ ¬ (n : ℤ) ∣ discr L
  · simp [shiftedSplitPrimeWeight, shiftedDegreeOnePrimeWeight, hd, hp.1, hp.2,
      degree_one_count_eq_ite_split L hp.1 hp.2]
  · simp [shiftedSplitPrimeWeight, shiftedDegreeOnePrimeWeight, completelySplitPrimeSet,
      arithmeticFrobeniusShare, hp, hd]
    grind

/-- The field degree times the split prime sum differs from the logarithm of the reciprocal shift by a bounded amount near zero. -/
theorem split_prime_tsum_log_inv_asymptotic [IsGalois ℚ L] :
    ∃ K : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |Module.finrank ℚ L * ∑' n, shiftedSplitPrimeWeight L ε n - log (1 / ε)| ≤ K := by
  obtain ⟨h, hh, heq⟩ := exists_dedekind_zeta_prime_log L
  set ρ : ℝ := ‖((dedekindZeta_residue L : ℝ) : ℂ)‖
  have hρ : ρ ≠ 0 := by simp [ρ, dedekindZeta_residue_ne_zero L]
  have hw1 : Tendsto (fun ε : ℝ ↦ 1 + ε) (𝓝[>] 0) (𝓝[>] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto' 0 1 (by simp)).mono_left
      nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with ε hε
                             simp_all⟩
  have hb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖h ((1 + ε : ℝ) : ℂ)‖ < ‖h 1‖ + 1 :=
    (((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).tendsto' 0 1
      (by simp)).mono_left nhdsWithin_le_nhds).eventually
      ((hh.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num))).continuousAt.norm.eventually (eventually_lt_nhds (lt_add_one _)))
  refine ⟨|log ρ| + 1 + ‖h 1‖ + 1 + ∑ n ∈ discriminantPrimeFactors L, (degreeOnePrimeCount L n : ℝ), ?_⟩
  filter_upwards [(Metric.tendsto_nhds.mp ((continuousAt_log hρ).tendsto.comp
    ((tendsto_sub_one_mul_dedekindZeta_nhdsGT L).comp hw1).norm)) 1 one_pos, hb, self_mem_nhdsWithin] with ε hl hb hε
  have hε : (0 : ℝ) < ε := hε
  have hnorm : ‖dedekindZeta L ((1 + ε : ℝ) : ℂ)‖ =
      rexp (∑' n, shiftedDegreeOnePrimeWeight L ε n + (h ((1 + ε : ℝ) : ℂ)).re) := by
    rw [heq _ (by simp_all), Complex.norm_exp, Complex.add_re]
    congr 2
    rw [← Complex.ofReal_re (∑' n, shiftedDegreeOnePrimeWeight L ε n), Complex.ofReal_tsum,
      ← tsum_subtype_eq_of_support_subset (s := {n : ℕ | n.Prime}) (f := fun n ↦ (shiftedDegreeOnePrimeWeight L ε n : ℂ))
        (by simp [Function.support, shiftedDegreeOnePrimeWeight]; grind)]
    exact congrArg Complex.re (tsum_congr fun p ↦ by
      simp [shiftedDegreeOnePrimeWeight, p.2, Complex.ofReal_cpow])
  have hl' : |log ε + log ‖dedekindZeta L ((1 + ε : ℝ) : ℂ)‖ - log ρ| < 1 := by
    rw [← log_mul hε.ne' (by simp_all), ← dist_eq]
    simpa [abs_of_pos hε] using hl
  rw [hnorm, Real.log_exp] at hl'
  have hD0 := Finset.sum_nonneg fun n (_ : n ∈ discriminantPrimeFactors L) ↦ (show 0 ≤ shiftedDegreeOnePrimeWeight L ε n by
    unfold shiftedDegreeOnePrimeWeight
    positivity)
  have hD1 := Finset.sum_le_sum fun n (_ : n ∈ discriminantPrimeFactors L) ↦ (show shiftedDegreeOnePrimeWeight L ε n ≤ degreeOnePrimeCount L n by
    unfold shiftedDegreeOnePrimeWeight
    split_ifs with hp
    · exact mul_le_of_le_one_right (Nat.cast_nonneg _)
        (rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le) (by linarith))
    simp)
  have hre := abs_le.1 ((Complex.abs_re_le_norm _).trans hb.le)
  rw [one_div, log_inv, abs_le]
  have hD := tsum_degree_one_weight_eq_split_add L hε
  grind


open scoped Classical in
/-- Gives the reciprocal of a completely split prime in the specified power window and zero elsewhere. -/
def splitPrimeWindowReciprocal (x A B : ℝ) (m : ℕ) : ℝ :=
  if m ∈ Finset.Icc ⌈x ^ A⌉₊ ⌊x ^ B⌋₊ then (if m ∈ completelySplitPrimeSet L then (1 : ℝ) / m else 0) else 0

open Finset in
open scoped Classical in
theorem pow_floor_logb_two_le_lt_twice {r : ℝ} (hr : 1 ≤ r) :
    (2 : ℝ) ^ ⌊logb 2 r⌋₊ ≤ r ∧ r < 2 * (2 : ℝ) ^ ⌊logb 2 r⌋₊ := by
  have hr0 : 0 < r := by linarith
  refine ⟨by simpa using (le_logb_iff_rpow_le one_lt_two hr0).1 (Nat.floor_le (logb_nonneg one_lt_two hr)), ?_⟩
  have := (logb_lt_iff_lt_rpow one_lt_two hr0).1 (Nat.lt_floor_add_one (logb 2 r))
  rwa [← Nat.cast_succ, rpow_natCast, pow_succ'] at this

variable [IsGalois ℚ L]

open Finset in
/-- Completely split primes in a Galois number field have reciprocal mass bounded below in suitable power windows. -/
theorem split_primes_have_power_window_mass : HasReciprocalMassInPowerWindows (completelySplitPrimeSet L) := by
  classical
  intro A hA
  obtain ⟨K, hK⟩ := split_prime_tsum_log_inv_asymptotic L
  have hn : (1 : ℝ) ≤ Module.finrank ℚ L := mod_cast Module.finrank_pos
  set a := 1 / A
  set b := a / rexp (20 * (Module.finrank ℚ L + |K|))
  set B := 1 / b
  refine ⟨B, 1, one_pos, ?_⟩
  have H (u : ℝ) (hu : 0 < u) :=
    (show Tendsto (fun x : ℝ ↦ u / log x) atTop (𝓝[>] 0) from
      tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop tendsto_log_atTop, by
        filter_upwards [eventually_gt_atTop 1] with x hx using div_pos hu (log_pos hx)⟩).eventually hK
  filter_upwards [H a (by positivity), H (2*a) (by positivity), H b (by positivity),
    H (2*b) (by positivity), eventually_gt_atTop 1] with x h1 h2 h3 h4 hx
  have hl := log_pos hx
  rw [mul_div_assoc] at h2 h4
  set s := b / log x
  set t := a / log x
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hs : 0 < s := by positivity
  have ht : 0 < t := by positivity
  have hZ : ∀ m ∉ Icc ⌈x ^ A⌉₊ ⌊x ^ B⌋₊, splitPrimeWindowReciprocal L x A B m = 0 := fun m hm ↦ by
    grind [splitPrimeWindowReciprocal]
  have S {u : ℝ} (hu : 0 < u) := (summable_shifted_split_prime_weight L hu).hasSum
  have hsum := hasSum_le (fun m ↦ by
      have ha : A * log x * t = 1 := by unfold t a; field_simp
      have hb : B * log x * s = 1 := by unfold s B; field_simp
      clear * - hx ht hs ha hb m
      have hw : 0 ≤ splitPrimeWindowReciprocal L x A B m := by unfold splitPrimeWindowReciprocal; positivity
      by_cases hp : m ∈ completelySplitPrimeSet L
      swap
      · simpa [shiftedSplitPrimeWeight, hp] using hw
      have hm : (0 : ℝ) < m := mod_cast hp.1.pos
      have hl : 0 < log m := log_pos (mod_cast hp.1.one_lt)
      simp only [shiftedSplitPrimeWeight, hp, ↓reduceIte, rpow_def_of_pos hm]
      have h (a : ℝ) (ha : 0 < a) : rexp (log m * -(1 + 2*a)) ≤ rexp (log m * -(1 + a)) :=
        exp_le_exp.mpr (by nlinarith)
      have h0 : rexp (log m * -(1 + 2*s)) ≤ rexp (-log m) := exp_le_exp.mpr (by nlinarith)
      have h1 := h s hs
      have h2 := h t ht
      have h3 := exp_pos (log m * -(1 + t))
      rcases lt_or_ge (m : ℝ) (x ^ A) with hlt | hlo
      · have hl := log_le_log hm hlt.le
        rw [log_rpow (by linarith)] at hl
        have h4 : rexp (log m * t) ≤ 3 := (exp_le_exp.mpr
          ((mul_le_mul_of_nonneg_right hl ht.le).trans_eq ha)).trans (by linarith [exp_one_lt_d9])
        have h5 := mul_le_mul_of_nonneg_right h4 (sub_nonneg.mpr h2)
        rw [mul_sub, ← exp_add, ← exp_add,
          show log m * t + log m * -(1 + t) = -log m by ring,
          show log m * t + log m * -(1 + 2*t) = log m * -(1 + t) by ring] at h5
        linarith
      rcases le_or_gt (m : ℝ) (x ^ B) with hhi | hgt
      · rw [splitPrimeWindowReciprocal, if_pos (Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hlo, Nat.le_floor hhi⟩),
          if_pos hp, one_div]
        rw [exp_neg, exp_log hm] at h0
        linarith
      · have hl := log_le_log (by positivity) hgt.le
        rw [log_rpow (by linarith)] at hl
        have h4 := mul_le_mul_of_nonneg_right (add_one_le_exp (log m * s))
          (exp_pos (log m * -(1 + 2*s))).le
        rw [← exp_add, show log m * s + log m * -(1 + 2*s) = log m * -(1 + s) by ring] at h4
        have hq : 2 ≤ log m * s + 1 := by nlinarith
        linarith [mul_le_mul_of_nonneg_right hq (exp_pos (log m * -(1 + 2*s))).le]
    )
    ((S (u := 2*s) (by positivity)).sub (S ht))
    ((((S hs).sub (S (u := 2*s) (by positivity))).add
      (((S ht).sub (S (u := 2*t) (by positivity))).mul_left 3)).add (hasSum_sum_of_ne_finset_zero hZ))
  have hmid : ∑ m ∈ Icc ⌈x ^ A⌉₊ ⌊x ^ B⌋₊, splitPrimeWindowReciprocal L x A B m =
      ∑ q ∈ Icc ⌈x ^ A⌉₊ ⌊x ^ B⌋₊ with q ∈ completelySplitPrimeSet L, (1 : ℝ) / q := by
    rw [sum_filter]
    exact sum_congr rfl fun m hm ↦ if_pos hm
  have hst : log s = log t - 20 * (Module.finrank ℚ L + |K|) := by
    rw [show log s = log b - log (log x) from log_div hb.ne' hl.ne',
      show log t = log a - log (log x) from log_div ha.ne' hl.ne']
    unfold b
    rw [log_div ha.ne' (exp_pos _).ne', log_exp]
    ring
  simp only [abs_le, one_div, log_inv, log_mul (by norm_num : (2 : ℝ) ≠ 0) hs.ne',
    log_mul (by norm_num : (2 : ℝ) ≠ 0) ht.ne'] at h1 h2 h3 h4
  rw [← hmid]
  apply (mul_le_mul_iff_right₀ (by linarith : (0 : ℝ) < Module.finrank ℚ L)).mp
  linarith [mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ Module.finrank ℚ L),
    log_two_lt_d9, le_abs_self K, abs_nonneg K]

open Finset in
open scoped Classical in
/-- Inside eventual power bounds there is a dyadic split prime window with logarithmic mass at least a fixed multiple of its start. -/
theorem exists_split_prime_dyadic_log_mass {A : ℝ} (hA : 0 < A) :
    ∃ B c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, ∃ Y : ℝ, x ^ A ≤ Y ∧ Y ≤ x ^ B ∧
      c * Y ≤ ∑ p ∈ Icc ⌈Y⌉₊ ⌊2 * Y⌋₊ with p ∈ completelySplitPrimeSet L, log p := by
  obtain ⟨B', c', hc', hE⟩ := split_primes_have_power_window_mass L A hA
  set D := max (B' - A) 0 / log 2 with hD
  refine ⟨B', A * c' / (D + 1), by positivity, ?_⟩
  filter_upwards [hE, eventually_ge_atTop (rexp 1)] with x hx hxe
  have hx1 : 1 < x := by linarith [add_one_le_exp 1]
  have hl := (le_log_iff_exp_le (by linarith)).2 hxe
  have hx0 := one_le_rpow hx1.le hA.le
  have hAB : x ^ A ≤ x ^ B' := not_lt.1 fun h ↦ by
    simp [Icc_eq_empty_of_lt (Nat.floor_lt_ceil_of_lt_of_pos h (by positivity))] at hx
    linarith
  set y := x ^ A
  set X := x ^ B'
  set P := completelySplitPrimeSet L
  set J := ⌊logb 2 (X / y)⌋₊
  have h0 : 0 < y := by linarith
  have hmem : ∀ q ∈ (Icc ⌈y⌉₊ ⌊X⌋₊).filter (· ∈ P), y ≤ q ∧ (q : ℝ) ≤ X := fun q hq ↦ by
    rw [mem_filter, mem_Icc] at hq
    exact ⟨Nat.ceil_le.mp hq.1.1, (Nat.le_floor_iff (by linarith)).mp hq.1.2⟩
  rw [← sum_fiberwise_of_maps_to (g := fun q : ℕ ↦ ⌊logb 2 (q / y)⌋₊) (t := range (J + 1))
    fun q hq ↦ mem_range_succ_iff.2 (Nat.floor_le_floor (logb_le_logb_of_le one_lt_two
      (div_pos (by grind) h0) (div_le_div_of_nonneg_right (hmem q hq).2 h0.le)))] at hx
  have hJ : ∑ _j ∈ range (J + 1), c' / ((J : ℝ) + 1) = c' := by
    rw [sum_const, card_range, nsmul_eq_mul]
    grind
  obtain ⟨j, hj, hm⟩ := exists_le_of_sum_le nonempty_range_add_one (hJ.trans_le (hx.trans
    (sum_le_sum fun j _ ↦ sum_le_sum_of_subset_of_nonneg (t := Icc ⌈(2 : ℝ) ^ j * y⌉₊
      ⌊2 * ((2 : ℝ) ^ j * y)⌋₊ |>.filter (· ∈ P)) (fun q hq ↦ by
        simp only [mem_filter] at hq ⊢
        obtain ⟨hlo, hhi⟩ := pow_floor_logb_two_le_lt_twice ((one_le_div h0).mpr (hmem q (mem_filter.2 hq.1)).1)
        rw [hq.2, le_div_iff₀ h0] at hlo
        rw [hq.2, div_lt_iff₀ h0] at hhi
        exact ⟨mem_Icc.2 ⟨Nat.ceil_le.mpr hlo, Nat.le_floor (by linarith)⟩, hq.1.2⟩)
      fun q _ _ ↦ by positivity)))
  have hjJ := mem_range_succ_iff.1 hj
  set Y := (2 : ℝ) ^ j * y
  have hAY : y ≤ Y := le_mul_of_one_le_left h0.le (one_le_pow₀ one_le_two)
  have hY : 1 ≤ Y := by linarith
  have hYB : Y ≤ X := by
    calc _ ≤ 2 ^ J * y := by unfold Y; bound
      _ ≤ X := (le_div_iff₀ h0).1 (pow_floor_logb_two_le_lt_twice ((one_le_div h0).2 hAB)).1
  refine ⟨Y, hAY, hYB, ?_⟩
  have hJ : (⌊logb 2 (x ^ B' / x ^ A)⌋₊ : ℝ) + 1 ≤ (D + 1) * log x := by
    grw [Nat.floor_le (logb_nonneg one_lt_two ((one_le_div (by positivity)).mpr hAB))]
    rw [logb, log_div (by positivity) (by positivity), log_rpow (by linarith),
      log_rpow (by linarith), ← sub_mul, hD, add_mul, one_mul, div_mul_eq_mul_div]
    bound
  calc _ = Y * (A * log x) * (c' / ((D + 1) * log x)) := by field_simp
    _ ≤ Y * (A * log x) * ∑ q ∈ Icc ⌈Y⌉₊ ⌊2 * Y⌋₊ with q ∈ completelySplitPrimeSet L, (1 : ℝ) / q := by
      grw [← hm, ← hJ]
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun q hq ↦ ?_
      have h : Y ≤ q := by simp_all
      rw [mul_one_div, div_le_iff₀ (by linarith), ← log_rpow (by linarith), mul_comm (log _)]
      bound

theorem eventually_log_mul_pow_le_nat (D : ℝ) (c : ℕ) :
    ∀ᶠ m : ℕ in atTop, (D * log m) ^ c ≤ m := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (((isLittleO_pow_log_id_atTop (n := c)).const_mul_left (D ^ c)).bound one_pos)] with m h
  simpa [mul_pow] using (le_norm_self _).trans h

end ShuktaAnalysis

namespace ShuktaAnalysis.HasShortIntervalPrimeSupport

open Filter Real

/-- The number of coordinate boxes times the number of short interval bins is bounded by a constant times the inverse width to dimension plus one. -/
theorem short_interval_box_count_le {d m₀ : ℕ} (hd : 0 < d) (hm : 0 < m₀) {C ζ Y₀ : ℝ} (hC : 0 ≤ C)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hY : 0 < Y₀) :
    (((2 * ⌈C * (2 * Y₀) ^ ((1 : ℝ) / d) / (m₀ * ζ * Y₀ ^ ((1 : ℝ) / d) / 2)⌉₊ + 1) ^ d *
      (⌊2 / ζ⌋₊ + 1) : ℕ) : ℝ) ≤ 3 * (8 * C / m₀ + 3) ^ d / ζ ^ (d + 1) := by
  have hd' : (1 : ℝ) ≤ d := by simpa
  push_cast
  rw [mul_rpow zero_le_two hY.le, pow_succ, mul_comm 3, ← div_mul_div_comm, ← div_pow]
  gcongr
  · grw [Nat.ceil_lt_add_one (by positivity)]
    grw [rpow_le_self_of_one_le one_le_two ((div_le_one (by positivity)).2 hd')]
    field_simp
    nlinarith
  · grw [Nat.floor_le (by positivity)]
    field_simp
    linarith

/-- A lower bound on the window width makes the logarithmic endpoint negligible compared with the width power times the endpoint. -/
theorem eventually_log_le_short_window_mass {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) {d : ℕ} (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop, ∀ Y₀ ζ : ℝ, x ^ A ≤ Y₀ → x ^ (-(A / (3 * d))) ≤ ζ →
      log (2 * Y₀) ≤ ε * Y₀ * ζ ^ (d + 1) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).bound
    (half_pos hε)).and (eventually_ge_atTop 2))
  filter_upwards [(tendsto_rpow_atTop hA).eventually_ge_atTop T, eventually_ge_atTop 1] with x hT' hx1 Y ζ hY hζ
  obtain ⟨h, hY2⟩ := hT Y (hT'.trans hY)
  rw [norm_of_nonneg (log_nonneg (by linarith)), norm_of_nonneg (by positivity)] at h
  have hx : 0 < x := by linarith
  calc log (2 * Y) ≤ log (Y * Y) := by bound
    _ ≤ ε * Y ^ ((1 : ℝ) / 3) := by rw [log_mul (by positivity) (by positivity)]; linarith
    _ = ε * Y * Y ^ (-(2 / 3) : ℝ) := by
      rw [mul_assoc, mul_comm Y, ← rpow_add_one (by positivity)]
      congr 2
      norm_num
    _ ≤ ε * Y * (x ^ (-(A / (3 * d)))) ^ (d + 1) := by
      gcongr
      grw [rpow_le_rpow_of_nonpos (by positivity) hY (by norm_num)]
      rw [← rpow_natCast, ← rpow_mul hx.le, ← rpow_mul hx.le, Nat.cast_succ]
      apply rpow_le_rpow_of_exponent_le hx1
      field_simp
      nlinarith [show (1 : ℝ) ≤ d by simpa]
    _ ≤ _ := by gcongr

end ShuktaAnalysis.HasShortIntervalPrimeSupport
end
end
end
