module

public import ShuktaDegree.Nodes.RationalMatrixBounds
public import TensorValuation.Obstructions.CycleAndPermutationBounds
public import TensorRestriction.Spectral.ValuationFoundations
public import TensorValuation.Geometry.HomogeneousTangentFlats
public import Mathlib
public import Filtration.Partition.EntropyInputs

/-! Defines planar support integrals and parameterized tensor valuations with specialization, label attachment, and fiber contraction. -/

section
@[expose] public section

noncomputable section
namespace Shukta.TensorValuations
section
variable {V : Type} [Fintype V]

/-- Projects a planar point onto the unit vector at the given angle. -/
def directionalProjection (θ : ℝ) (p : EuclideanPlane) : ℝ := p 0 * Real.cos θ + p 1 * Real.sin θ

def fixedPart (K : Set EuclideanPlane) (θ : ℝ) : ℝ := sSup (directionalProjection θ '' K)

/-- Returns half the full-circle integral of the planar support function. -/
def supportSemiperimeter (K : Set EuclideanPlane) : ℝ := (∫ θ in (0 : ℝ)..2 * Real.pi, fixedPart K θ) / 2

/-- Returns half the angular support integral of the point family over the upper semicircle. -/
def upperSupportIntegral (y : V → EuclideanPlane) : ℝ := (∫ θ in (0 : ℝ)..Real.pi, fixedPart (Set.range y) θ) / 2

/-- Returns half the angular support integral of the point family over the lower semicircle. -/
def lowerSupportIntegral (y : V → EuclideanPlane) : ℝ := (∫ θ in Real.pi..2 * Real.pi, fixedPart (Set.range y) θ) / 2
end
namespace PlanarSupport
open Bornology Real

theorem projection_add (θ : ℝ) (p q : EuclideanPlane) : directionalProjection θ (p + q) = directionalProjection θ p + directionalProjection θ q := by
  simp [directionalProjection]
  ring

theorem projection_sub (θ : ℝ) (p q : EuclideanPlane) : directionalProjection θ (p - q) = directionalProjection θ p - directionalProjection θ q := by
  simp [directionalProjection]
  ring

theorem projection_smul (θ t : ℝ) (p : EuclideanPlane) : directionalProjection θ (t • p) = t * directionalProjection θ p := by
  simp [directionalProjection]
  ring

theorem projection_zero (θ : ℝ) : directionalProjection θ 0 = 0 := by
  simp [directionalProjection]

theorem projection_apply_pair (θ a b : ℝ) : directionalProjection θ !₂[a, b] = a * cos θ + b * sin θ := rfl

theorem projection_add_pi (θ : ℝ) (p : EuclideanPlane) : directionalProjection (θ + π) p = -directionalProjection θ p := by
  simp [directionalProjection]
  ring

theorem plane_norm_sq_eq_sum_sq (p : EuclideanPlane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem plane_norm_eq_sqrt_sum_sq (p : EuclideanPlane) : ‖p‖ = √(p 0 ^ 2 + p 1 ^ 2) := by
  rw [← plane_norm_sq_eq_sum_sq, sqrt_sq (norm_nonneg p)]

theorem abs_projection_le_norm (θ : ℝ) (p : EuclideanPlane) : |directionalProjection θ p| ≤ ‖p‖ :=
  abs_le_of_sq_le_sq (by rw [plane_norm_sq_eq_sum_sq, directionalProjection]
                         nlinarith [sin_sq_add_cos_sq θ, sq_nonneg (p 0 * sin θ - p 1 * cos θ)]) (norm_nonneg p)

theorem projection_le_add_dist (θ : ℝ) (p q : EuclideanPlane) : directionalProjection θ p ≤ directionalProjection θ q + dist p q := by
  linarith [(abs_le.1 (abs_projection_le_norm θ (p - q))).2, projection_sub θ p q, dist_eq_norm p q]

theorem continuous_directional_projection (p : EuclideanPlane) : Continuous fun θ => directionalProjection θ p := by
  unfold directionalProjection
  fun_prop


theorem projection_le_angle_lipschitz (θ θ' : ℝ) (p : EuclideanPlane) :
    directionalProjection θ p ≤ directionalProjection θ' p + 2 * ‖p‖ * dist θ θ' := by
  have a := mul_le_mul (PiLp.norm_apply_le p 0) (abs_cos_sub_cos_le θ θ') (abs_nonneg _) (norm_nonneg p)
  have b := mul_le_mul (PiLp.norm_apply_le p 1) (abs_sin_sub_sin_le θ θ') (abs_nonneg _) (norm_nonneg p)
  rw [Real.norm_eq_abs, ← abs_mul] at a b
  rw [Real.dist_eq, directionalProjection, directionalProjection]
  grind

section sets
variable {K K' : Set EuclideanPlane} {θ : ℝ}

theorem bdd_above_projection_image (hK : IsBounded K) (θ : ℝ) : BddAbove (directionalProjection θ '' K) := by
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  exact ⟨R, Set.forall_mem_image.2 fun p hp =>
    (le_abs_self _).trans ((abs_projection_le_norm θ p).trans (hR p hp))⟩

theorem projection_le_support_of_mem (hK : IsBounded K) {p : EuclideanPlane} (hp : p ∈ K) (θ : ℝ) : directionalProjection θ p ≤ fixedPart K θ :=
  le_csSup (bdd_above_projection_image hK θ) (Set.mem_image_of_mem _ hp)

theorem support_le_of_projection_le (hSideCondition : K.Nonempty) {c : ℝ} (h : ∀ p ∈ K, directionalProjection θ p ≤ c) : fixedPart K θ ≤ c :=
  csSup_le (hSideCondition.image _) (Set.forall_mem_image.2 h)

theorem support_empty_set : fixedPart ∅ = fun _ => 0 := by
  funext θ
  simp [fixedPart]

theorem support_mono_of_nonempty (h : K ⊆ K') (hSideCondition : K.Nonempty) (hK' : IsBounded K') (θ : ℝ) :
    fixedPart K θ ≤ fixedPart K' θ :=
  support_le_of_projection_le hSideCondition fun p hp => projection_le_support_of_mem hK' (h hp) θ

theorem support_singleton (p : EuclideanPlane) (θ : ℝ) : fixedPart {p} θ = directionalProjection θ p := by
  simp [fixedPart]

theorem support_periodic_two_pi (K : Set EuclideanPlane) : Function.Periodic (fixedPart K) (2 * π) := fun θ =>
  congrArg (sSup <| · '' K) (funext fun p => by simp [directionalProjection])

theorem continuous_planar_support (hK : IsBounded K) : Continuous (fixedPart K) := by
  rcases K.eq_empty_or_nonempty with rfl | hSideCondition
  · exact support_empty_set ▸ continuous_const
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine (LipschitzWith.of_le_add_mul' (2 * R) fun θ θ' =>
    support_le_of_projection_le hSideCondition fun p hp => ?_).continuous
  nlinarith [projection_le_angle_lipschitz θ θ' p, projection_le_support_of_mem hK hp θ', hR p hp, dist_nonneg (x := θ) (y := θ')]

open Pointwise in
theorem support_minkowski_add (hK : IsBounded K) (hK' : IsBounded K') (h : K.Nonempty) (h' : K'.Nonempty)
    (θ : ℝ) : fixedPart (K + K') θ = fixedPart K θ + fixedPart K' θ := by
  unfold fixedPart
  rw [← Set.image2_add, Set.image_image2_distrib (projection_add θ), Set.image2_add]
  exact csSup_add (h.image _) (bdd_above_projection_image hK θ) (h'.image _) (bdd_above_projection_image hK' θ)

open Pointwise in
theorem support_smul_nonneg (K : Set EuclideanPlane) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) : fixedPart (t • K) θ = t * fixedPart K θ := by
  rw [fixedPart, fixedPart, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg ht, ← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
  simp [projection_smul]

theorem support_convex_hull_eq (hK : IsBounded K) : fixedPart (convexHull ℝ K) = fixedPart K := by
  funext θ
  rcases K.eq_empty_or_nonempty with rfl | hSideCondition
  · simp
  refine le_antisymm (support_le_of_projection_le (hSideCondition.mono (subset_convexHull ℝ K)) fun p hp => convexHull_min (fun q hq => projection_le_support_of_mem hK hq θ) (convex_halfSpace_le ⟨projection_add θ, projection_smul θ⟩ _) hp)
    (support_mono_of_nonempty (subset_convexHull ℝ K) hSideCondition (isBounded_convexHull.2 hK) θ)

end sets

section families
variable {V : Type} [Fintype V] {θ : ℝ}

theorem is_bounded_finite_point_range (y : V → EuclideanPlane) : IsBounded (Set.range y) :=
  (Set.finite_range y).isBounded

theorem projection_le_support_range (y : V → EuclideanPlane) (v : V) (θ : ℝ) : directionalProjection θ (y v) ≤ fixedPart (Set.range y) θ :=
  projection_le_support_of_mem (is_bounded_finite_point_range y) (Set.mem_range_self v) θ

omit [Fintype V] in
theorem support_range_le_of_forall [Nonempty V] {y : V → EuclideanPlane} {c : ℝ} (h : ∀ v, directionalProjection θ (y v) ≤ c) :
    fixedPart (Set.range y) θ ≤ c :=
  support_le_of_projection_le (Set.range_nonempty y) (Set.forall_mem_range.2 h)

theorem continuous_support_finite_range (y : V → EuclideanPlane) : Continuous (fixedPart (Set.range y)) :=
  continuous_planar_support (is_bounded_finite_point_range y)

omit [Fintype V] in
theorem support_range_eq_iSup (y : V → EuclideanPlane) (θ : ℝ) :
    fixedPart (Set.range y) θ = ⨆ v, (y v 0 * cos θ + y v 1 * sin θ) := by
  rw [fixedPart, ← Set.range_comp]
  rfl

theorem support_range_translate [Nonempty V] (y : V → EuclideanPlane) (c : EuclideanPlane) (θ : ℝ) :
    fixedPart (Set.range fun v => y v + c) θ = fixedPart (Set.range y) θ + directionalProjection θ c :=
  le_antisymm (support_range_le_of_forall fun v => by rw [projection_add]
                                                      linarith [projection_le_support_range y v θ])
    (le_sub_iff_add_le.1 (support_range_le_of_forall fun v => by linarith [projection_le_support_range (fun v => y v + c) v θ, projection_add θ (y v) c]))

theorem projection_le_support_of_mem_range {y : V → EuclideanPlane} {p : EuclideanPlane} (hp : p ∈ Set.range y) : directionalProjection θ p ≤ fixedPart (Set.range y) θ :=
  projection_le_support_of_mem (is_bounded_finite_point_range y) hp θ

theorem support_option_range_eq_max [Nonempty V] (y : V → EuclideanPlane) (b : EuclideanPlane) (θ : ℝ) :
    fixedPart (Set.range fun o : Option V => o.elim b y) θ
      = max (directionalProjection θ b) (fixedPart (Set.range y) θ) :=
  le_antisymm (support_range_le_of_forall fun o => by cases o <;> simp [projection_le_support_range]) (max_le (projection_le_support_of_mem_range ⟨none, rfl⟩) (support_range_le_of_forall fun v => projection_le_support_of_mem_range ⟨some v, rfl⟩))

theorem support_range_eq_max_of_mem [Nonempty V] {y : V → EuclideanPlane} {p q : EuclideanPlane} (hp : p ∈ Set.range y) (hq : q ∈ Set.range y)
    (h : ∀ k, directionalProjection θ (y k) ≤ max (directionalProjection θ p) (directionalProjection θ q)) :
    fixedPart (Set.range y) θ = max (directionalProjection θ p) (directionalProjection θ q) :=
  le_antisymm (support_range_le_of_forall h) (max_le (projection_le_support_of_mem_range hp) (projection_le_support_of_mem_range hq))

theorem support_two_points_eq_max (p q : EuclideanPlane) (θ : ℝ) :
    fixedPart (Set.range ![p, q]) θ = max (directionalProjection θ p) (directionalProjection θ q) :=
  support_range_eq_max_of_mem (by simp) (by simp) fun i => by fin_cases i <;> simp

theorem support_three_points_eq_max (p q r : EuclideanPlane) (θ : ℝ) :
    fixedPart (Set.range ![p, q, r]) θ = max (directionalProjection θ p) (max (directionalProjection θ q) (directionalProjection θ r)) :=
  le_antisymm (support_range_le_of_forall fun i => by fin_cases i <;> simp)
    (max_le (projection_le_support_of_mem_range (by simp)) (max_le (projection_le_support_of_mem_range (by simp)) (projection_le_support_of_mem_range (by simp))))

end families

open intervalIntegral

private theorem interval_integrable_planar_support {K : Set EuclideanPlane} (hK : IsBounded K) (a b : ℝ) :
    IntervalIntegrable (fixedPart K) MeasureTheory.volume a b :=
  (continuous_planar_support hK).intervalIntegrable a b

theorem interval_integral_mono_continuous {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ θ ∈ Set.Icc a b, f θ ≤ g θ) :
    ∫ θ in a..b, f θ ≤ ∫ θ in a..b, g θ :=
  integral_mono_on hab (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h

theorem interval_integral_congr_Icc {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ θ ∈ Set.Icc a b, f θ = g θ) :
    ∫ θ in a..b, f θ = ∫ θ in a..b, g θ :=
  integral_congr (Set.uIcc_of_le hab ▸ h)

theorem const_mul_le_integral_of_le {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (h : ∀ θ ∈ Set.Icc a b, c ≤ f θ) : (b - a) * c ≤ ∫ θ in a..b, f θ := by
  simpa using interval_integral_mono_continuous hab continuous_const hf h

theorem integral_projection_eq (p : EuclideanPlane) (a b : ℝ) :
    ∫ θ in a..b, directionalProjection θ p = p 0 * (sin b - sin a) + p 1 * (cos a - cos b) := by
  simp [directionalProjection, integral_add]

theorem integral_projection_full_circle (p : EuclideanPlane) : ∫ θ in (0 : ℝ)..2 * π, directionalProjection θ p = 0 := by
  simp [integral_projection_eq]

theorem integral_projection_zero_pi (p : EuclideanPlane) : ∫ θ in (0 : ℝ)..π, directionalProjection θ p = 2 * p 1 := by
  simp [integral_projection_eq]
  ring

theorem integral_projection_pi_two_pi (p : EuclideanPlane) : ∫ θ in π..2 * π, directionalProjection θ p = -(2 * p 1) := by
  simp [integral_projection_eq]
  ring

theorem exists_projection_sine_phase (d : EuclideanPlane) : ∃ φ : ℝ, ∀ θ, directionalProjection θ d = ‖d‖ * sin (θ - φ) := by
  have hz : ‖(⟨d 1, -d 0⟩ : ℂ)‖ = ‖d‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, plane_norm_eq_sqrt_sum_sq]
    ring_nf
  refine ⟨Complex.arg ⟨d 1, -d 0⟩, fun θ => ?_⟩
  rw [sin_sub, directionalProjection, ← hz]
  linear_combination -(sin θ) * Complex.norm_mul_cos_arg ⟨d 1, -d 0⟩ + cos θ * Complex.norm_mul_sin_arg ⟨d 1, -d 0⟩

theorem integral_abs_projection_half_circle (d : EuclideanPlane) (a : ℝ) : ∫ θ in a..a + π, |directionalProjection θ d| = 2 * ‖d‖ := by
  obtain ⟨φ, z1⟩ := exists_projection_sine_phase d
  have hper : Function.Periodic (fun θ => |directionalProjection θ d|) π := fun θ => by simp [projection_add_pi]
  rw [hper.intervalIntegral_add_eq a φ, interval_integral_congr_Icc (le_add_of_nonneg_right pi_pos.le)
    (g := fun θ => ‖d‖ * sin (θ - φ)) fun θ hθ => by
      rw [z1, abs_of_nonneg (mul_nonneg (norm_nonneg _)
        (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hθ.1) (by grind)))],
    integral_const_mul, integral_comp_sub_right sin]
  simp
  ring

theorem integral_max_projection_half_circle (p q : EuclideanPlane) (a : ℝ) :
    ∫ θ in a..a + π, max (directionalProjection θ p) (directionalProjection θ q) =
      -((p 0 + q 0) * sin a) + (p 1 + q 1) * cos a + dist p q := by
  have h : ∀ θ, max (directionalProjection θ p) (directionalProjection θ q) =
      (directionalProjection θ (p + q) + |directionalProjection θ (p - q)|) / 2 := fun θ => by
    rw [projection_add, projection_sub]
    grind
  simp only [h]
  rw [integral_div, integral_add ((continuous_directional_projection _).intervalIntegrable _ _)
    ((continuous_directional_projection _).abs.intervalIntegrable _ _), integral_projection_eq, integral_abs_projection_half_circle,
    dist_eq_norm]
  simp
  ring

theorem integral_max_projection_full_circle (p q : EuclideanPlane) :
    ∫ θ in (0 : ℝ)..2 * π, max (directionalProjection θ p) (directionalProjection θ q) = 2 * dist p q := by
  have hc := ((continuous_directional_projection p).max (continuous_directional_projection q)).intervalIntegrable
    (μ := MeasureTheory.volume)
  have h1 := integral_max_projection_half_circle p q π
  rw [← two_mul] at h1
  rw [← integral_add_adjacent_intervals (hc 0 π) (hc π (2 * π)), h1, ← zero_add π, integral_max_projection_half_circle]
  simp
  ring

theorem two_mul_semiperimeter_eq_half_sums {K : Set EuclideanPlane} (hK : IsBounded K) (a : ℝ) :
    2 * supportSemiperimeter K = (∫ θ in a..a + π, fixedPart K θ) + ∫ θ in a + π..a + π + π, fixedPart K θ := by
  rw [integral_add_adjacent_intervals (interval_integrable_planar_support hK _ _) (interval_integrable_planar_support hK _ _),
    add_assoc, ← two_mul, ← (support_periodic_two_pi K).intervalIntegral_add_eq 0 a, zero_add, supportSemiperimeter]
  ring

theorem two_mul_semiperimeter_eq_width_int {K : Set EuclideanPlane} (hK : IsBounded K) :
    2 * supportSemiperimeter K = ∫ θ in (0 : ℝ)..0 + π, (fixedPart K θ + fixedPart K (θ + π)) := by
  rw [integral_add (g := fun θ => fixedPart K (θ + π)) (interval_integrable_planar_support hK _ _)
    (((continuous_planar_support hK).comp (continuous_add_const π)).intervalIntegrable _ _),
    integral_comp_add_right (fixedPart K), two_mul_semiperimeter_eq_half_sums hK 0]

/-- A directional support bound with a translation and uniform slack bounds the semiperimeter increase by pi times the slack. -/
theorem semiperimeter_le_of_support_offset {K K' : Set EuclideanPlane} (hK : IsBounded K) (hK' : IsBounded K') (p : EuclideanPlane)
    (δ : ℝ) (h : ∀ θ, fixedPart K θ ≤ fixedPart K' θ + directionalProjection θ p + δ) : supportSemiperimeter K ≤ supportSemiperimeter K' + π * δ := by
  have hd := (continuous_directional_projection p).intervalIntegrable (μ := MeasureTheory.volume)
  have := interval_integral_mono_continuous (a := 0) (b := 2 * π) (by positivity) (continuous_planar_support hK)
    (((continuous_planar_support hK').add (continuous_directional_projection p)).add continuous_const) fun θ _ => h θ
  simp at this
  rw [integral_add ((interval_integrable_planar_support hK' _ _).add (hd _ _)) intervalIntegrable_const,
    integral_add (interval_integrable_planar_support hK' _ _) (hd _ _), integral_projection_full_circle, integral_const] at this
  simp [supportSemiperimeter] at this ⊢
  linarith

/-- A pointwise comparison of support-function differences gives the same comparison of semiperimeter differences. -/
theorem semiperimeter_sub_le_of_support {A B C D : Set EuclideanPlane} (hA : IsBounded A) (hB : IsBounded B)
    (hC : IsBounded C) (hD : IsBounded D) (h : ∀ θ, fixedPart A θ - fixedPart B θ ≤ fixedPart C θ - fixedPart D θ) :
    supportSemiperimeter A - supportSemiperimeter B ≤ supportSemiperimeter C - supportSemiperimeter D := by
  have := interval_integral_mono_continuous (a := 0) (b := 2 * π) (by positivity)
    ((continuous_planar_support hA).sub (continuous_planar_support hB)) ((continuous_planar_support hC).sub (continuous_planar_support hD))
    fun θ _ => h θ
  simp at this
  rw [integral_sub, integral_sub] at this
  · simp [supportSemiperimeter]
    linarith
  all_goals exact interval_integrable_planar_support ‹_› _ _

variable {V V' : Type} [Fintype V] [Fintype V'] {θ : ℝ}

theorem triangle_width_eq_half_proj_variation (p q r : EuclideanPlane) (θ : ℝ) :
    fixedPart (Set.range ![p, q, r]) θ + fixedPart (Set.range ![p, q, r]) (θ + π) =
      (|directionalProjection θ (p - q)| + |directionalProjection θ (q - r)| + |directionalProjection θ (r - p)|) / 2 := by
  simp only [support_three_points_eq_max, projection_add_pi, projection_sub]
  grind

theorem trapezoid_support_of_cos_nonneg {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : 0 ≤ cos θ) :
    fixedPart (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (directionalProjection θ !₂[a', 0]) (directionalProjection θ !₂[c', L]) :=
  support_range_eq_max_of_mem (by simp) (by simp) fun i => by fin_cases i <;> simp [projection_apply_pair, le_max_iff, mul_le_mul_of_nonneg_right ha h, mul_le_mul_of_nonneg_right hc h]

theorem trapezoid_support_of_cos_nonpos {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : cos θ ≤ 0) :
    fixedPart (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (directionalProjection θ !₂[a, 0]) (directionalProjection θ !₂[c, L]) :=
  support_range_eq_max_of_mem (by simp) (by simp) fun i => by fin_cases i <;> simp [projection_apply_pair, le_max_iff, mul_le_mul_of_nonpos_right ha h, mul_le_mul_of_nonpos_right hc h]

theorem support_add_bottom_pair_of_sin_nonneg (k : V → EuclideanPlane) {a a' d : ℝ} (h : ∀ i, -d ≤ k i 1) (ha : ∃ i, k i 0 = a)
    (ha' : ∃ i, k i 0 = a') (hθ : 0 ≤ sin θ) :
    fixedPart (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ = fixedPart (Set.range k) θ := by
  have key : ∀ c, (∃ i, k i 0 = c) → directionalProjection θ !₂[c, -d] ≤ fixedPart (Set.range k) θ := fun c ⟨i, hi⟩ =>
    le_trans (by simp [directionalProjection, ← hi]
                 nlinarith [mul_le_mul_of_nonneg_right (h i) hθ]) (projection_le_support_range k i θ)
  have : Nonempty V := ⟨ha.choose⟩
  refine le_antisymm (support_range_le_of_forall ?_) (support_range_le_of_forall fun v => projection_le_support_of_mem_range (by simp))
  rintro (v | j)
  · exact projection_le_support_range k v θ
  · fin_cases j
    exacts [key a ha, key a' ha']

theorem bottom_pair_support_of_sin_nonpos (k : V → EuclideanPlane) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1)
    (hθ : sin θ ≤ 0) :
    fixedPart (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ =
      max (directionalProjection θ !₂[a, -d]) (directionalProjection θ !₂[a', -d]) := by
  refine support_range_eq_max_of_mem (by simp) (by simp) ?_
  rintro (v | j)
  · obtain ⟨h1, h2, h3⟩ := h v
    rw [Sum.elim_inl, projection_apply_pair, projection_apply_pair, directionalProjection, le_max_iff]
    have := mul_le_mul_of_nonpos_right h3 hθ
    rcases le_total 0 (cos θ) with hc | hc
    · bound
    · left
      nlinarith
  · fin_cases j <;> simp

theorem projection_le_vertical_segment_support {p : EuclideanPlane} {H : ℝ} (h0 : p 0 * cos θ ≤ 0) (h1 : 0 ≤ p 1) (h2 : p 1 ≤ H) :
    directionalProjection θ p ≤ max (directionalProjection θ 0) (directionalProjection θ !₂[0, H]) := by
  rw [projection_zero, projection_apply_pair, directionalProjection, le_max_iff]
  rcases le_total 0 (sin θ) with hs | hs
  · right
    nlinarith
  · left
    nlinarith

/-- Under the quadrant and height bounds, inserting the point changes support by the same amount as adding it to the vertical segment. -/
theorem support_insert_diff_eq_triangle_diff (y : V → EuclideanPlane) {u v : V} {H : ℝ} (hu : y u = 0) (statusFlagWeight : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : EuclideanPlane)
    (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) (θ : ℝ) :
    fixedPart (Set.range fun o : Option V => o.elim b y) θ - fixedPart (Set.range y) θ =
      fixedPart (Set.range ![0, !₂[0, H], b]) θ - fixedPart (Set.range ![0, !₂[0, H]]) θ := by
  have : Nonempty V := ⟨u⟩
  have hM : max (directionalProjection θ 0) (directionalProjection θ !₂[0, H]) ≤ fixedPart (Set.range y) θ :=
    max_le (projection_le_support_of_mem_range ⟨u, hu⟩) (projection_le_support_of_mem_range ⟨v, statusFlagWeight⟩)
  rw [support_option_range_eq_max, support_three_points_eq_max, support_two_points_eq_max]
  rcases le_total 0 (cos θ) with hc | hc
  · have hb' := projection_le_vertical_segment_support (θ := θ) (by nlinarith) hb.2.1 hb.2.2
    grind
  · rw [support_range_eq_max_of_mem (y := y) (θ := θ) ⟨u, hu⟩ ⟨v, statusFlagWeight⟩ fun w => projection_le_vertical_segment_support (by nlinarith [(hy w).1]) (hy w).2.1 (hy w).2.2]
    grind

theorem mul_cos_le_sin_of_min_le {s : ℝ} (hs : 0 ≤ s) (h1 : min s (π / 2) ≤ θ) (h2 : θ ≤ π / 2) :
    s * cos θ ≤ sin θ := by
  rcases h2.eq_or_lt with rfl | h2
  · simp
  have hSlopeLeAngle : s ≤ θ := by grind
  have := hSlopeLeAngle.trans (le_tan ((le_min hs pi_div_two_pos.le).trans h1) h2)
  rwa [tan_eq_sin_div_cos, le_div_iff₀ (cos_pos_of_mem_Ioo ⟨by linarith, h2⟩)] at this

theorem horizontal_projection_le_apex {p : EuclideanPlane} {ϖ Y H : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ) (hY : 0 ≤ Y)
    (hp : p 1 = 0 ∧ -ϖ ≤ p 0 ∧ p 0 ≤ Y) (h1 : min (Y / H) (π / 2) ≤ θ)
    (h2 : θ ≤ π - min (ϖ / H) (π / 2)) :
    directionalProjection θ p ≤ directionalProjection θ !₂[0, H] := by
  have hY' := le_min (div_nonneg hY hH.le) pi_div_two_pos.le
  have hAngleCutoffNonneg := le_min (div_nonneg hϖ hH.le) pi_div_two_pos.le
  rw [directionalProjection, projection_apply_pair, hp.1]
  rcases le_total θ (π / 2) with h | h
  · have := mul_cos_le_sin_of_min_le (div_nonneg hY hH.le) h1 h
    rw [div_mul_eq_mul_div, div_le_iff₀ hH] at this
    nlinarith [mul_le_mul_of_nonneg_right hp.2.2 (cos_nonneg_of_mem_Icc ⟨by linarith, h⟩)]
  · have := mul_cos_le_sin_of_min_le (θ := π - θ) (div_nonneg hϖ hH.le) (by linarith) (by linarith)
    rw [cos_pi_sub, sin_pi_sub, div_mul_eq_mul_div, div_le_iff₀ hH] at this
    nlinarith [mul_le_mul_of_nonpos_right hp.2.1 (cos_nonpos_of_pi_div_two_le_of_le h (by linarith))]

theorem support_insert_le_translated_union (base : V → EuclideanPlane) (k : V' → EuclideanPlane) (t : EuclideanPlane) (h0 : ∃ i, k i = 0) (θ : ℝ) :
    fixedPart (Set.range fun o : Option V => o.elim t base) θ ≤
      fixedPart (Set.range (Sum.elim base fun i => t + k i)) θ :=
  support_range_le_of_forall fun o => projection_le_support_of_mem_range (by cases o <;> simp [h0])

theorem support_insert_add_le_translate_union [Nonempty V'] (base : V → EuclideanPlane) (k : V' → EuclideanPlane) (t : EuclideanPlane)
    (h : ∀ v, directionalProjection θ (base v) ≤ directionalProjection θ t) :
    fixedPart (Set.range fun o : Option V => o.elim t base) θ + fixedPart (Set.range k) θ ≤
      fixedPart (Set.range (Sum.elim base fun i => t + k i)) θ := by
  have h1 : fixedPart (Set.range fun o : Option V => o.elim t base) θ ≤ directionalProjection θ t :=
    support_range_le_of_forall fun o => by cases o
                                           exacts [le_rfl, h _]
  have h2 : fixedPart (Set.range k) θ ≤
      fixedPart (Set.range (Sum.elim base fun i => t + k i)) θ - directionalProjection θ t :=
    support_range_le_of_forall fun i => le_sub_iff_add_le'.2 (projection_add θ t (k i) ▸ projection_le_support_of_mem_range (by simp))
  linarith

omit [Fintype V'] in
theorem support_range_le_of_norm_le [Nonempty V'] {k : V' → EuclideanPlane} {δ : ℝ} (hk : ∀ i, ‖k i‖ ≤ δ) (θ : ℝ) :
    fixedPart (Set.range k) θ ≤ δ :=
  support_range_le_of_forall fun i => (le_abs_self _).trans ((abs_projection_le_norm θ (k i)).trans (hk i))

omit [Fintype V'] in
theorem support_perturbation_le_of_small_angle [Nonempty V'] {k : V' → EuclideanPlane} {δ s : ℝ} (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ)
    (h0 : 0 ≤ θ)
    (h1 : θ ≤ s) (h2 : θ ≤ π / 2) : fixedPart (Set.range k) θ ≤ δ * s := by
  refine support_range_le_of_forall fun i => ?_
  obtain ⟨hPerturbationXNonpos, hi⟩ := hk i
  have hNormalizationStep := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (k i) 1).trans hi
  rw [directionalProjection]
  nlinarith [mul_le_mul_of_nonneg_right hPerturbationXNonpos (cos_nonneg_of_mem_Icc ⟨by linarith, h2⟩), mul_le_mul_of_nonneg_right ((le_abs_self _).trans hNormalizationStep) (sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)), mul_le_mul_of_nonneg_left ((sin_le h0).trans h1) ((abs_nonneg _).trans hNormalizationStep)]

end PlanarSupport

open Finset Filter Topology
variable {B Z W V Z' W' V' A M P : Type} {X X' : V → Type}

@[reducible] def projectiveFiberConstruction (X : V → Type) (Y : A → Type) : V ⊕ A → Type
  | .inl v => X v
  | .inr a => Y a

instance (X : V → Type) (Y : A → Type) [∀ v, Fintype (X v)] [∀ a, Fintype (Y a)] : ∀ p, Fintype (projectiveFiberConstruction X Y p)
  | .inl v => inferInstanceAs (Fintype (X v))
  | .inr a => inferInstanceAs (Fintype (Y a))

abbrev GradedSubspaceFamily (B Z W V : Type) (X : V → Type) : Type := (B → Z) → (B → W) → (∀ v, X v) → ℚ

namespace GradedSubspaceFamily

/-- Embeds an ordinary tensor by giving both parameter families trivial unit types. -/
def ofOrdinaryTensor (B : Type) (T : (∀ v, X v) → ℚ) : GradedSubspaceFamily B Unit Unit V X := fun _ _ => T

def tensorProductLocalFactorization (S : GradedSubspaceFamily B Z W V X) (T : GradedSubspaceFamily B Z' W' V X') : GradedSubspaceFamily B (Z × Z') (W × W') V fun v => X v × X' v := fun z w =>
  Shukta.tensorProductLocalFactorization (S (fun b => (z b).1) fun b => (w b).1) (T (fun b => (z b).2) fun b => (w b).2)

def approx_tensor_pow (n : ℕ) (T : GradedSubspaceFamily B Z W V X) : GradedSubspaceFamily B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
  fun z w x =>
  ∏ i, T (fun b => z b i) (fun b => w b i) fun v => x v i

def push (h : V → V') (T : GradedSubspaceFamily B Z W V X) : GradedSubspaceFamily B Z W V' fun _ => ∀ v, X v :=
  fun z w => Shukta.push h (T z w)

def SpectralResolution [Fintype V] [DecidableEq V] [∀ v, Fintype (X' v)] (S : GradedSubspaceFamily B Z W V X) (T : GradedSubspaceFamily B Z W V X') : Prop :=
  ∃ L : ∀ v, X v → X' v → ℚ, ∀ z w x, S z w x = applyLocalMatrices L (T z w) x

def IsGridStep [Fintype B] [DecidableEq B] [Fintype Z] (S : GradedSubspaceFamily B Z' W' V X) (T : GradedSubspaceFamily B Z W V X) : Prop :=
  ∃ (f : B → Z → Z') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ), ∀ z' w' x, S z' w' x = open Classical in
    ∑ z : B → Z, if ∀ b, f b (z b) = z' b then
      (∏ b, c b (z b) (w' b)) * T z (fun b => κ b (z b) (w' b)) x else 0

/-- Sums over the first parameter assignments after choosing the second assignments and a product of weights. -/
def specializeParameters [Fintype B] [DecidableEq B] [Fintype Z] (T : GradedSubspaceFamily B Z W V X) (u : B → Z → W) (θ : B → Z → ℚ)
    (x : ∀ v, X v) : ℚ :=
  ∑ z : B → Z, (∏ b, θ b (z b)) * T z (fun b => u b (z b)) x

/-- Exposes parameter pairs as tensor coordinates at the nodes and sums over assignments compatible with those coordinates. -/
def parameterNodeTensor [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] (T : GradedSubspaceFamily B Z W V X) (node : A → B)
    (x : ∀ p, projectiveFiberConstruction X (fun _ : A => Z × W) p) : ℚ :=
  open Classical in
  ∑ z : B → Z, ∑ w : B → W,
    if ∀ a, x (.inr a) = (z (node a), w (node a)) then T z w fun v => x (.inl v) else 0

/-- Copies one block's binary parameter to all tensor coordinates with every other block fixed to false. -/
def binaryBlockCopyTensor (b : B) (A : Type) : GradedSubspaceFamily B Bool Unit A fun _ => Bool := fun z _ x =>
  open Classical in if (∀ b', b' ≠ b → z b' = false) ∧ ∀ a, x a = z b then 1 else 0

/-- Copies admissible auxiliary labels from parameter blocks to their assigned tensor nodes. -/
def attachIndexedLabels (T : GradedSubspaceFamily B Z W V X) (node : A → B) (allowedLabels : B → Finset M) :
    GradedSubspaceFamily B (Z × M) W (V ⊕ A) (projectiveFiberConstruction X fun _ => M) :=
  fun z w x => open Classical in
    if (∀ b, (z b).2 ∈ allowedLabels b) ∧ ∀ a, x (.inr a) = (z (node a)).2 then
      T (fun b => (z b).1) w fun v => x (.inl v) else 0

end GradedSubspaceFamily

/-- Sums over coordinates at added sites with their prescribed local weights while retaining the base coordinates. -/
def contractAddedFibers {P₀ J : Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype J] (y : V → P₀ ⊕ J)
    (φ : J → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) (x : ∀ v, X v) : ℚ :=
  open Classical in
  ∑ x' : ∀ v, X v, if ∀ v, (y v).isLeft → x' v = x v then (∏ j, φ j x') * S x' else 0

/-- Each coefficient function depends only on the tensor coordinates over its corresponding added site. -/
def DependsOnAddedFibers {P₀ J : Type} (y : V → P₀ ⊕ J) (φ : J → (∀ v, X v) → ℚ) : Prop :=
  ∀ j x x', (∀ v, y v = .inr j → x v = x' v) → φ j x = φ j x'

/-- A valuation on parameterized tensors with laws for local reductions, parameter changes, products, relabeling, and exponential addition. -/
structure ParameterizedTensorValuation (P B : Type) [Fintype B] [DecidableEq B] (G : ℝ) where
  val : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)],
    GradedSubspaceFamily B Z W V X → (V → P) → ℝ
  zero : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (y : V → P),
    val (0 : GradedSubspaceFamily B Z W V X) y = 0
  res : ∀ {Z W V : Type} {X X' : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
    {S : GradedSubspaceFamily B Z W V X} {T : GradedSubspaceFamily B Z W V X'} (y : V → P), S.SpectralResolution T → S ≠ 0 → val S y ≤ val T y
  step : ∀ {Z W Z' W' V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype Z'] [Fintype W'] [Fintype V]
    [DecidableEq V] [∀ v, Fintype (X v)]
    {S : GradedSubspaceFamily B Z' W' V X} {T : GradedSubspaceFamily B Z W V X} (y : V → P), S.IsGridStep T → S ≠ 0 → val S y ≤ val T y
  mul : ∀ {Z W Z' W' V : Type} {X X' : V → Type} [Fintype Z] [Fintype W] [Fintype Z'] [Fintype W'] [Fintype V]
    [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
    {S : GradedSubspaceFamily B Z W V X} {T : GradedSubspaceFamily B Z' W' V X'} (y : V → P), S ≠ 0 → T ≠ 0 →
    val (S.tensorProductLocalFactorization T) y = val S y + val T y
  push : ∀ {Z W V V' : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [Fintype V']
    [DecidableEq V'] [∀ v, Fintype (X v)]
    (h : V → V') {T : GradedSubspaceFamily B Z W V X} (y : V' → P), T ≠ 0 → val (T.push h) y = val T (y ∘ h)
  val_eq_zero_of_constant_placement : ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (y : V → P), (∀ u v, y u = y v) → val (GradedSubspaceFamily.ofOrdinaryTensor B T) y = 0
  add : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)]
    {S T : GradedSubspaceFamily B Z W V X} (y : V → P), S ≠ 0 → T ≠ 0 → S + T ≠ 0 →
    Real.exp (val (S + T) y / G) ≤ Real.exp (val S y / G) + Real.exp (val T y / G)

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype A] [DecidableEq A] [Fintype M] {G : ℝ}

namespace ParameterizedTensorValuation
variable (ψ : ParameterizedTensorValuation P B G)

def I (b : B) (pos : A → P) : ℝ := ψ.val (GradedSubspaceFamily.binaryBlockCopyTensor b A) pos / Real.log 2

/-- Agreement on ordinary tensors identifies the restriction of the parameterized valuation with the specified tensor valuation along the site maps. -/
def ExtendsTensorValuation {P₀ Q : Type} (F : TensorValuation Q) (ι : P₀ → Q) (e : P₀ → P) : Prop :=
  ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (y : V → P₀),
    ψ.val (GradedSubspaceFamily.ofOrdinaryTensor B T) (e ∘ y) = F.val (placeTensor T (ι ∘ y))

def pullbackTensorValuation {P' : Type} (f : P' → P) : ParameterizedTensorValuation P' B G where
  val T y := ψ.val T (f ∘ y)
  zero _ := ψ.zero _
  res _ := ψ.res _
  step _ := ψ.step _
  mul _ := ψ.mul _
  push h _ _ := ψ.push h _
  val_eq_zero_of_constant_placement T _ h := ψ.val_eq_zero_of_constant_placement T _ fun u v => congrArg f (h u v)
  add _ := ψ.add _

end ParameterizedTensorValuation

def HasTensorSpecializationUpperBound {Q : Type} (F : TensorValuation Q) (T : GradedSubspaceFamily B Z W V X) (y : V → Q) (node : A → B) (pos : A → Q) (s : ℝ)
    (r : B → ℝ) : Prop :=
  ∀ (M : Type) [Fintype M] (allowedLabels : B → Finset M) (u : B → Z × M → W) (θ : B → Z × M → ℚ),
    (T.attachIndexedLabels node allowedLabels).specializeParameters u θ ≠ 0 →
    F.val (placeTensor ((T.attachIndexedLabels node allowedLabels).specializeParameters u θ) (Sum.elim y pos)) ≤ s + ∑ b, r b * Real.log (allowedLabels b).card

end Shukta.TensorValuations
end
end
end


section
@[expose] public section

open Finset
noncomputable section
namespace Shukta.TensorValuations.ParameterizedTensorReduction
variable {P V V' V'' : Type} {X : V → Type} {X' : V' → Type} {X'' : V'' → Type}

/-- The relation or kernel is determined by its data at the specified site. -/
def IsLocalAtSite (y' : V' → P) (y : V → P) (p : P) (k : (∀ v, X' v) → (∀ v, X v) → ℚ) : Prop :=
  ∀ a a' b b', (∀ v, y' v = p → a v = a' v) → (∀ v, y v = p → b v = b' v) → k a b = k a' b'

def Loc (y' : V' → P) (y : V → P) (K : (∀ v, X' v) → (∀ v, X v) → ℚ) : Prop :=
  ∃ (s : Finset P) (k : P → (∀ v, X' v) → (∀ v, X v) → ℚ), (∀ p, IsLocalAtSite y' y p (k p)) ∧
    ∀ a b, K a b = ∏ p ∈ s, k p a b

/-- Contracts the kernel with the input tensor by summing over all input assignments. -/
def applyTensorKernel [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (K : (∀ v, X' v) → (∀ v, X v) → ℚ)
    (T : (∀ v, X v) → ℚ) (a : ∀ v, X' v) : ℚ :=
  ∑ b, K a b * T b

section closure
variable {y' : V' → P} {y : V → P} {K K' : (∀ v, X' v) → (∀ v, X v) → ℚ}


theorem IsLocalAtSite.localExpansion {p : P} (h : IsLocalAtSite y' y p K) : Loc y' y K := by
  classical
  refine ⟨{p}, fun q => if q = p then K else 1, fun q => ?_, by simp⟩
  dsimp only
  split_ifs with hq
  exacts [hq ▸ h, fun _ _ _ _ _ _ => rfl]

/-- Local kernel factors can be chosen to include any prescribed finite sites and padded by units on larger finite sets. -/
theorem Loc.exists_kernel_factors_over_superset (h : Loc y' y K) (t : Finset P) :
    ∃ (s : Finset P) (k : P → (∀ v, X' v) → (∀ v, X v) → ℚ), t ⊆ s ∧ (∀ p, IsLocalAtSite y' y p (k p)) ∧
      ∀ u, s ⊆ u → ∀ a b, K a b = ∏ p ∈ u, k p a b := by
  classical
  obtain ⟨s, k, hk, hK⟩ := h
  refine ⟨t ∪ s, fun p a b => if p ∈ s then k p a b else 1, subset_union_left,
    fun p a a' b b' ha hb => by aesop, fun u hu a b => ?_⟩
  rw [hK, prod_ite_mem, inter_eq_right.2 (union_subset_right hu)]

theorem Loc.mul (h : Loc y' y K) (h' : Loc y' y K') : Loc y' y fun a b => K a b * K' a b := by
  obtain ⟨s, k, -, hk, hK⟩ := h.exists_kernel_factors_over_superset ∅
  obtain ⟨s', k', hs, hk', hK'⟩ := h'.exists_kernel_factors_over_superset s
  exact ⟨s', fun p a b => k p a b * k' p a b, fun p a a' b b' ha hb => by simp [hk p a a' b b' ha hb, hk' p a a' b b' ha hb],
    fun a b => by simp [hK s' hs, hK' s' subset_rfl, ← prod_mul_distrib]⟩

theorem Loc.congr (h : Loc y' y K) (e : ∀ a b, K' a b = K a b) : Loc y' y K' :=
  by simp_all [Loc]

theorem Loc.finiteProduct {ι : Type} (t : Finset ι) {L : ι → (∀ v, X' v) → (∀ v, X v) → ℚ}
    (h : ∀ i ∈ t, Loc y' y (L i)) :
    Loc y' y fun a b => ∏ i ∈ t, L i a b :=
  (prod_induction L (Loc y' y) (fun _ _ => Loc.mul) ⟨∅, fun _ _ _ => 1, fun _ _ _ _ _ _ _ => rfl, by simp⟩ h).congr
    fun a b => by simp


def HasValuationEncoding (y' : V' → P) (y : V → P) (g : (∀ v, X' v) → ∀ v, X v) : Prop :=
  ∀ v a a', (∀ u, y' u = y v → a u = a' u) → g a v = g a' v

open Classical in
theorem Loc.subst [Fintype V] {g : (∀ v, X' v) → ∀ v, X v} (hg : HasValuationEncoding y' y g) :
    Loc y' y fun a b => if b = g a then (1 : ℚ) else 0 :=
  (Loc.finiteProduct univ fun v _ =>
    IsLocalAtSite.localExpansion (p := y v) (K := fun a b => if b v = g a v then 1 else 0)
      fun a a' b b' ha hb => by simp [hb v rfl, hg v a a' ha]).congr fun a b => by simp [Fintype.prod_boole, funext_iff]


theorem HasValuationEncoding.ultralimit_map_constant_family {h : V → V'} (hy : ∀ v, y' (h v) = y v) (r : ∀ v, X' (h v) → X v) :
    HasValuationEncoding y' y fun a v => r v (a (h v)) :=
  by grind [HasValuationEncoding]

theorem Loc.local_kernel_comp_substitutions {U : Type} {Y : U → Type} {w w'}
    (h : Loc y' y K) {g : (∀ u, Y u) → _} {g' : (∀ u, X'' u) → _}
    (hg : HasValuationEncoding w y g := by exact fun _ _ _ H => H _ rfl) (hg' : HasValuationEncoding w' y' g' := by exact fun _ _ _ H => H _ rfl) :
    Loc w' w fun a b => K (g' a) (g b) :=
  let ⟨s, k, hk, hK⟩ := h
  ⟨s, fun p a b => k p (g' a) (g b), fun p a a' b b' ha hb =>
    hk p _ _ _ _ (fun v e => hg' v a a' fun u hu => ha u (hu.trans e))
      fun v e => hg v b b' fun u hu => hb u (hu.trans e), fun _ _ => hK _ _⟩

end closure

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]


theorem apply_kernel_zero (K : (∀ v, X' v) → (∀ v, X v) → ℚ) : applyTensorKernel K (0 : (∀ v, X v) → ℚ) = 0 := by
  funext a
  simp [applyTensorKernel]

open Classical in
theorem apply_weighted_subst_kernel (c : (∀ v, X' v) → ℚ) (g : (∀ v, X' v) → ∀ v, X v) (T : (∀ v, X v) → ℚ)
    (a : ∀ v, X' v) :
    applyTensorKernel (fun a b => c a * if b = g a then (1 : ℚ) else 0) T a = c a * T (g a) := by
  simp [applyTensorKernel]

def stepRankOscillation {ι : Type} [DecidableEq ι] (β : V → ι) (x₀ m : ∀ v, X v) (i : ι) (v : V) : X v :=
  if β v = i then m v else x₀ v

open Classical in
/-- A sum restricted to assignments supported on separate blocks is the sum over assignments obtained by patching those blocks into the base point. -/
theorem sum_block_supported_eq_sum_patching {ι : Type} [Fintype ι] [DecidableEq ι] (β : V → ι) x₀
    (H : _ → ℚ) :
    ∑ μ : ι → ∀ v, X v, (∏ i, if ∀ v, β v ≠ i → μ i v = x₀ v then 1 else 0) * H μ =
      ∑ m, H (stepRankOscillation β x₀ m) := by
  simp [Fintype.prod_boole, ← sum_filter]
  exact (sum_nbij' (stepRankOscillation β x₀) (fun μ v => μ (β v) v)
    (fun m _ => by simp +contextual [stepRankOscillation]) (fun _ _ => mem_univ _)
    (fun m _ => funext fun v => if_pos rfl) (fun μ h => funext₂ fun i v => by grind [stepRankOscillation])
    fun _ _ => rfl).symm


theorem Loc.comp {y'' : V'' → P} {y : V → P} {y' : V' → P} {K : (∀ v, X'' v) → (∀ v, X v) → ℚ}
    {K' : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : Loc y'' y K) (h' : Loc y y' K') (z42 : ∀ v, X v) :
    Loc y'' y' fun a c => ∑ b, K a b * K' b c := by
  classical
  obtain ⟨s, k, hs, hk, hK⟩ := h.exists_kernel_factors_over_superset (univ.image y)
  obtain ⟨u, k', hu, hk', hK'⟩ := h'.exists_kernel_factors_over_superset s
  let β : V → u := fun v => ⟨y v, hu (hs (by simp))⟩
  refine ⟨u, fun p a c =>
      ∑ m, (if ∀ v, y v ≠ p → m v = z42 v then 1 else 0) * (k p a m * k' p m c),
    fun p a a' c c' ha hc => sum_congr rfl fun m _ => by
      simp [hk p a a' m m ha fun _ _ => rfl, hk' p m m c c' (fun _ _ => rfl) hc],
    fun a c => (sum_congr rfl fun m _ => ?_).trans
      ((sum_block_supported_eq_sum_patching β z42 fun μ => ∏ i : u, k i a (μ i) * k' i (μ i) c).symm.trans ?_)⟩
  · rw [hK u hu, hK' u subset_rfl, ← prod_mul_distrib, ← prod_coe_sort (s := u)]
    exact prod_congr rfl fun i _ => congrArg₂ (· * ·)
      (hk i a a m _ (fun _ _ => rfl) fun v e => (if_pos (Subtype.ext e)).symm)
      (hk' i m _ c c (fun v e => (if_pos (Subtype.ext e)).symm) fun _ _ => rfl)
  · simp only [← prod_coe_sort (s := u), Fintype.prod_sum, ← prod_mul_distrib]
    grind



theorem Loc.exists_dual_oracle_funcs [Fintype V'] {y' : V' → P} {y : V → P}
    {K : (∀ v, X' v) → (∀ v, X v) → ℚ} (h : Loc y' y K) (x₀ : ∀ v, X v) :
    ∃ (s : Finset P) (α : V' → s) (β : V → s) (L : s → (∀ v, X' v) → (∀ v, X v) → ℚ),
      Subtype.val ∘ α = y' ∧ Subtype.val ∘ β = y ∧ open Classical in
      ∀ T x, push α (applyTensorKernel K T) x =
        applyLocalMatrices (X := fun _ => ∀ v, X' v) (Y := fun _ => ∀ v, X v) L (push β T) x := by
  classical
  obtain ⟨s, k, hs, hk, hK⟩ := h.exists_kernel_factors_over_superset (univ.image y ∪ univ.image y')
  let β : V → s := by aesop
  refine ⟨s, fun v => ⟨y' v, hs (by simp)⟩, β, fun i a m => (if ∀ v, β v ≠ i → m v = x₀ v then 1 else 0) * k i a m,
    rfl, rfl, fun T x => ?_⟩
  have e := sum_block_supported_eq_sum_patching β x₀ fun μ => (∏ i : s, k i (x i) (μ i)) * push β T μ
  simp only [applyLocalMatrices, mul_assoc, prod_mul_distrib] at e ⊢
  refine (sum_congr rfl fun m _ => ?_).trans e.symm
  rw [hK s subset_rfl, ← prod_coe_sort (s := s)]
  exact congrArg₂ (· * ·) (prod_congr rfl fun i _ =>
    hk i _ _ _ _ (fun v e => congrFun (congrArg x (Subtype.ext e)) v)
      fun v e => (if_pos (Subtype.ext e)).symm)
    (congrArg T (funext fun v => (if_pos rfl).symm))

/-- A sitewise factored kernel induces a tensor map that cannot increase the valuation. -/
theorem val_apply_local_kernel_le [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] (F : TensorValuation P)
    {y' : V' → P} {y : V → P} {K : (∀ v, X' v) → (∀ v, X v) → ℚ} (h : Loc y' y K)
    (T : (∀ v, X v) → ℚ) :
    F.val (placeTensor (applyTensorKernel K T) y') ≤ F.val (placeTensor T y) := by
  classical
  obtain rfl | hT := eq_or_ne T 0
  · rw [apply_kernel_zero, F.zero]

    exact F.entropyProfile_nonneg _

  obtain ⟨z2, -⟩ := Function.ne_iff.1 hT
  obtain ⟨s, α, β, L, z3, z4, hL⟩ := h.exists_dual_oracle_funcs z2
  rw [← z3, ← F.push' α, ← z4, ← F.push' β]
  exact F.transportData ⟨L, hL T⟩ _

end Shukta.TensorValuations.ParameterizedTensorReduction
end
end
end

section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations.ParameterizedTensorReduction
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' Z'' W'' V'' : Type} {X : V → Type} {X' : V' → Type} {X'' : V'' → Type}

def exists_tensor_power_slice_ge (a : ∀ v, X v) (b : ∀ v, X' v) : ∀ p, projectiveFiberConstruction X X' p
  | .inl v => a v
  | .inr v => b v

@[simp] theorem sum_tensor_input_inl (a : ∀ v, X v) (b : ∀ v, X' v) (v : V) : exists_tensor_power_slice_ge a b (.inl v) = a v := rfl
@[simp] theorem sum_tensor_input_inr (a : ∀ v, X v) (b : ∀ v, X' v) (v : V') : exists_tensor_power_slice_ge a b (.inr v) = b v := rfl


theorem sum_over_sum_inputs {R : Type} [AddCommMonoid R] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] (H : (∀ p, projectiveFiberConstruction X X' p) → R) :
    ∑ x, H x = ∑ a, ∑ b, H (exists_tensor_power_slice_ge a b) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (.sumPiEquivProdPi _) _ _ fun x => congrArg H (by aesop)

def subspaceTensorBox (S : (∀ v, X v) → ℚ) (T : (∀ v, X' v) → ℚ) (x : ∀ p, projectiveFiberConstruction X X' p) : ℚ :=
  S (fun v => x (.inl v)) * T fun v => x (.inr v)

/-- Forms the product of parameter slices on disjoint coordinate families using paired parameters. -/
def parameterTensorBox (S : GradedSubspaceFamily B Z W V X) (T : GradedSubspaceFamily B Z' W' V' X') : GradedSubspaceFamily B (Z × Z') (W × W') (V ⊕ V')
    (projectiveFiberConstruction X X') :=
  fun z w => subspaceTensorBox (S (fun b => (z b).1) fun b => (w b).1) (T (fun b => (z b).2) fun b => (w b).2)

theorem parameter_tensor_ne_zero_iff {T : GradedSubspaceFamily B Z W V X} : T ≠ 0 ↔ ∃ z w x, T z w x ≠ 0 := by
  simp [funext_iff]


theorem tensor_box_ne_zero {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    subspaceTensorBox S T ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hS
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨exists_tensor_power_slice_ge a b, mul_ne_zero ha hb⟩

theorem parameter_tensor_box_ne_zero {S : GradedSubspaceFamily B Z W V X} {T : GradedSubspaceFamily B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0) :
    parameterTensorBox S T ≠ 0 := by
  obtain ⟨z, w, x, h⟩ := parameter_tensor_ne_zero_iff.1 hS
  obtain ⟨z', w', x', h'⟩ := parameter_tensor_ne_zero_iff.1 hT
  exact parameter_tensor_ne_zero_iff.2 ⟨fun b => (z b, z' b), fun b => (w b, w' b), exists_tensor_power_slice_ge x x', mul_ne_zero h h'⟩

theorem of_ordinary_tensor_ne_zero_iff {T : (∀ v, X v) → ℚ} : GradedSubspaceFamily.ofOrdinaryTensor B T ≠ 0 ↔ T ≠ 0 := by
  simp [GradedSubspaceFamily.ofOrdinaryTensor, funext_iff]

theorem of_ordinary_tensor_zero : GradedSubspaceFamily.ofOrdinaryTensor B (0 : (∀ v, X v) → ℚ) = 0 := rfl

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype Z'] [Fintype Z'']

/-- Pushes the first parameters forward while choosing and weighting the second parameters blockwise. -/
def applyParameterStep (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : GradedSubspaceFamily B Z W V X) :
    GradedSubspaceFamily B Z'' W' V X := fun z' w' x => open Classical in
  ∑ z : B → Z, if ∀ b, f b (z b) = z' b then
    (∏ b, c b (z b) (w' b)) * T z (fun b => κ b (z b) (w' b)) x else 0

omit [Fintype Z''] in
theorem apply_parameter_step_reduces (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (T : GradedSubspaceFamily B Z W V X) :
    (applyParameterStep f κ c T).IsGridStep T :=
  ⟨f, κ, c, fun _ _ _ => rfl⟩


omit [Fintype Z''] in
/-- The composition of two parameter steps combines the first parameter maps, the second parameter choices, and their weights. -/
theorem parameter_step_comp (f' : B → Z' → Z'') (κ' : B → Z' → W'' → W') {c' f κ c} (T : GradedSubspaceFamily B Z W V X) :
    applyParameterStep f' κ' c' (applyParameterStep f κ c T) = applyParameterStep (fun b z => f' b (f b z))
      (fun b z w => κ b z (κ' b (f b z) w))
      (fun b z w => c' b (f b z) w * c b z (κ' b (f b z) w)) T := by
  funext reindexedParamAssignment w'' x
  simp only [applyParameterStep, mul_sum, mul_zero, ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_eq_single fun b => f b (z b)]
  · simp [prod_mul_distrib, mul_assoc]
  aesop

omit [Fintype Z''] in
theorem parameter_step_add (f : B → Z → Z'') (κ : B → Z → W' → W) c
    (S T : GradedSubspaceFamily B Z W V X) :
    applyParameterStep f κ c (S + T) = applyParameterStep f κ c S + applyParameterStep f κ c T := by
  funext z' w' x
  simp [applyParameterStep, ← sum_add_distrib, mul_add, ite_add_zero]


omit [Fintype Z''] in
theorem parameter_step_zero (f : B → Z → Z'') (κ : B → Z → W' → W) c :
    applyParameterStep f κ c (0 : GradedSubspaceFamily B Z W V X) = 0 := by
  funext z w x
  simp [applyParameterStep]

theorem parameter_step_to_unit_eq_specialize (f : B → Z → Unit) (κ : B → Z → Unit → W) (c : B → Z → Unit → ℚ)
    (T : GradedSubspaceFamily B Z W V X) :
    applyParameterStep f κ c T = GradedSubspaceFamily.ofOrdinaryTensor B (T.specializeParameters (fun b z => κ b z ()) fun b z => c b z ()) := by
  funext z' w' x
  simp [applyParameterStep, GradedSubspaceFamily.ofOrdinaryTensor, GradedSubspaceFamily.specializeParameters]

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V'] [DecidableEq V']
    [∀ v, Fintype (X' v)]

/-- Applies a kernel separately to each parameter slice of the tensor. -/
def applyFiberKernel (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : GradedSubspaceFamily B Z W V X) : GradedSubspaceFamily B Z W V'' X'' := fun z w =>
    applyTensorKernel K (T z w)

omit [Fintype Z''] in
theorem parameter_step_comm_apply_kernel (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : GradedSubspaceFamily B Z W V X) :
    applyParameterStep f κ c (applyFiberKernel K T) = applyFiberKernel K (applyParameterStep f κ c T) := by
  funext z' w' a
  simp [applyParameterStep, applyFiberKernel, applyTensorKernel, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => by split_ifs <;> simp [mul_left_comm]

/-- The source is zero or obtained from the target by a parameter step followed by a site-local kernel. -/
def IsTensorReducible (S : GradedSubspaceFamily B Z'' W' V'' X'') (y' : V'' → P) (T : GradedSubspaceFamily B Z W V X) (y : V → P) : Prop :=
  S = 0 ∨ ∃ (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (K : (∀ v, X'' v) → (∀ v, X v) → ℚ),
    Loc y' y K ∧ S = applyFiberKernel K (applyParameterStep f κ c T)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem apply_fiber_kernel_zero (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) : applyFiberKernel K (0 : GradedSubspaceFamily B Z W V X) = 0 := by
  funext z w
  exact apply_kernel_zero K

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem apply_fiber_kernel_add (K : (∀ v, X'' v) → _) (S T : GradedSubspaceFamily B Z W V X) :
    applyFiberKernel K (S + T) = applyFiberKernel K S + applyFiberKernel K T := by
  funext z w a
  simp [applyFiberKernel, applyTensorKernel, mul_add, sum_add_distrib]


omit [Fintype Z''] in
theorem tensor_box_parameter_step_right {U : GradedSubspaceFamily B Z' W'' V'' X''} (f : B → Z → Z'') (κ : B → Z → W' → W) c
    (T : GradedSubspaceFamily B Z W V X) : parameterTensorBox U (applyParameterStep f κ c T) = applyParameterStep (fun b z => (z.1, f b z.2))
      (fun b z w => (w.1, κ b z.2 w.2)) (fun b z w => c b z.2 w.2) (parameterTensorBox U T) := by
  funext firstParamAssignment ww x
  simp [parameterTensorBox, subspaceTensorBox, applyParameterStep, mul_sum, mul_ite]
  rw [← (Equiv.arrowProdEquivProdArrow _ _ _).symm.sum_comp,
    Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_eq_single fun b => (firstParamAssignment b).1]
  · congr 1 <;> simp [Prod.ext_iff, mul_left_comm]
  · exact fun z₁ h => if_neg fun H => h (funext fun b => congrArg Prod.fst (H b))

open Classical in
/-- A kernel acting on the right factor of a tensor box is equivalent to a kernel on the full box that fixes the left coordinates. -/
theorem tensor_box_apply_kernel_right (U : (∀ v, X' v) → ℚ) (K : (∀ v, X'' v) → _) (T : (∀ v, X v) → ℚ) :
    subspaceTensorBox U (applyTensorKernel K T) = applyTensorKernel (fun (a : ∀ p, projectiveFiberConstruction X' X'' p) (b : ∀ p, projectiveFiberConstruction X' X p) =>
      (if (fun v => b (.inl v)) = fun v => a (.inl v) then 1 else 0) * K
        (fun v => a (.inr v)) fun v => b (.inr v))
      (subspaceTensorBox U T) := by
  funext a
  simp [subspaceTensorBox, applyTensorKernel, mul_sum]
  rw [sum_over_sum_inputs, sum_comm]
  · simp [mul_left_comm]


namespace IsTensorReducible
variable {S : GradedSubspaceFamily B Z'' W'' V'' X''} {T : GradedSubspaceFamily B Z W V X} {U : GradedSubspaceFamily B Z' W' V' X'} {y'' : V'' → P}
    {y : V → P}
  {y' : V' → P}
omit [Fintype Z'']

theorem inducedConstruction : IsTensorReducible (0 : GradedSubspaceFamily B Z'' W'' V'' X'') y'' T y :=
  Or.inl rfl

theorem target_ne_zero (h : IsTensorReducible S y'' T y) (h0 : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  rcases h with h | ⟨f, κ, c, K, -, rfl⟩
  exacts [h0 h, h0 (by rw [parameter_step_zero, apply_fiber_kernel_zero])]

theorem trans (h : IsTensorReducible S y'' T y) (h' : IsTensorReducible T y U y') : IsTensorReducible S y'' U y' := by
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact inducedConstruction
  obtain rfl | hT := eq_or_ne T 0
  · exact Or.inl (by rw [parameter_step_zero, apply_fiber_kernel_zero])
  obtain ⟨-, -, z5, -⟩ := parameter_tensor_ne_zero_iff.1 hT
  rcases h' with rfl | ⟨f', κ', c', K', hK', rfl⟩
  · simp_all
  exact Or.inr ⟨_, _, _, _, hK.comp hK' z5, by
    rw [parameter_step_comm_apply_kernel, parameter_step_comp]
    funext z w a
    simp [applyFiberKernel, applyTensorKernel, mul_sum, sum_mul, mul_assoc]
    exact sum_comm⟩

/-- A blockwise parameter equivalence and a local coordinate kernel give a reduction of the resulting tensor. -/
theorem reduces_of_equiv_and_local_kernel (e : B → Z'' ≃ Z) (κ : B → Z → W'' → W) (c : B → Z → W'' → ℚ) {K} (hK : Loc y'' y K)
    (h : ∀ z w x, S z w x = (∏ b, c b (e b (z b)) (w b)) *
      applyTensorKernel K (T (fun b => e b (z b)) fun b => κ b (e b (z b)) (w b)) x) : IsTensorReducible S y'' T y := by
  refine Or.inr ⟨fun b => (e b).symm, κ, c, K, hK, funext₃ fun z w x => ?_⟩
  simp [h, applyFiberKernel, applyTensorKernel, applyParameterStep, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_eq_single fun b => e b (z b)]
  · grind
  grind


theorem coordinateSubstitution (e : Z'' ≃ Z) (κ : W'' → W) {g : (∀ v, X'' v) → ∀ v, X v} (hg : HasValuationEncoding y'' y g)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => κ (w b)) (g x)) : IsTensorReducible S y'' T y :=
  reduces_of_equiv_and_local_kernel (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1) (Loc.subst hg) fun z w x => by
    simp [h, applyTensorKernel]

theorem reduces_apply_local_kernel {K : (∀ v, X'' v) → (∀ v, X v) → ℚ} (hK : Loc y'' y K) : IsTensorReducible (applyFiberKernel K T) y'' T y :=
  reduces_of_equiv_and_local_kernel (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) hK fun z w x => by
    aesop

theorem ultralimit_of_raw_step_eq {S : GradedSubspaceFamily B Z'' W'' V X} (h : S.IsGridStep T) : IsTensorReducible S y T y := by
  obtain ⟨f, κ, c, h⟩ := h
  exact Or.inr ⟨f, κ, c, _, Loc.subst (g := id) fun v a a' H => H v rfl, funext₃ fun z w x => by
    simp [h, applyFiberKernel, applyTensorKernel, applyParameterStep]⟩

theorem of_tensor_restriction {Y : V → Type} {S : GradedSubspaceFamily B Z W V Y} (h : S.SpectralResolution T) : IsTensorReducible S y T y := by
  obtain ⟨L, hL⟩ := h
  exact reduces_of_equiv_and_local_kernel (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1)
    (Loc.finiteProduct univ fun v _ => IsLocalAtSite.localExpansion (p := y v) (K := fun a b => L v (a v) (b v))
      fun a a' b b' ha hb => by simp_all)
    fun z w x => by aesop

theorem reduces_of_ordinary_resolution {Y : V → Type} {S : (∀ v, Y v) → ℚ} {T : (∀ v, X v) → ℚ} (h : Shukta.SpectralResolution S T) :
    IsTensorReducible (GradedSubspaceFamily.ofOrdinaryTensor B S) y (GradedSubspaceFamily.ofOrdinaryTensor B T) y :=
  of_tensor_restriction (h.imp fun A hA _ _ => hA)

theorem specializeParameters (u : B → Z → W) (θ : B → Z → ℚ) : IsTensorReducible (GradedSubspaceFamily.ofOrdinaryTensor B (T.specializeParameters u θ)) y T y := by
  rw [← parameter_step_to_unit_eq_specialize (fun _ _ => ()) (fun b z _ => u b z) fun b z _ => θ b z]
  exact ultralimit_of_raw_step_eq (apply_parameter_step_reduces _ _ _ T)


/-- A reduction from a sum splits into reductions from the separate summands. -/
theorem exists_reduction_add_decomposition {T' : GradedSubspaceFamily B Z W V X} (h : IsTensorReducible S y'' (T + T') y) :
    ∃ R R', S = R + R' ∧ IsTensorReducible R y'' T y ∧ IsTensorReducible R' y'' T' y := by
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact ⟨0, 0, by simp, inducedConstruction, inducedConstruction⟩
  exact ⟨_, _, by rw [parameter_step_add, apply_fiber_kernel_add], Or.inr ⟨f, κ, c, K, hK, rfl⟩,
    Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩

theorem split_dyadic_sum_by_exponent {ι : Type} (s : Finset ι) {T : ι → GradedSubspaceFamily B Z W V X}
    (h : IsTensorReducible S y'' (∑ i ∈ s, T i) y) :
    ∃ R : ι → GradedSubspaceFamily B Z'' W'' V'' X'', S = ∑ i ∈ s, R i ∧ ∀ i, IsTensorReducible (R i) y'' (T i) y := by
  classical
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact ⟨0, by simp, fun _ => inducedConstruction⟩
  refine ⟨_, ?_, fun i => Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩
  induction s using Finset.induction_on <;> simp_all [parameter_step_zero, parameter_step_add, apply_fiber_kernel_zero,
    apply_fiber_kernel_add]


theorem reduces_tensor_box_left (h : IsTensorReducible S y'' T y) : IsTensorReducible (parameterTensorBox U S) (Sum.elim y' y'') (parameterTensorBox U T)
    (Sum.elim y' y) := by
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact Or.inl (by funext z w x
                     simp [parameterTensorBox, subspaceTensorBox])
  rw [show parameterTensorBox U (applyFiberKernel K (applyParameterStep f κ c T)) = applyFiberKernel _ (parameterTensorBox U (applyParameterStep f κ c T)) from
    funext₂ fun z w => tensor_box_apply_kernel_right _ K _, tensor_box_parameter_step_right]
  exact Or.inr ⟨_, _, _, _, (Loc.subst (g := id) fun v a a' H => H v rfl).local_kernel_comp_substitutions.mul
    hK.local_kernel_comp_substitutions, rfl⟩

theorem reduces_tensor_box_swap : IsTensorReducible (parameterTensorBox T U) (Sum.elim y y') (parameterTensorBox U T) (Sum.elim y' y) :=
  coordinateSubstitution (Equiv.prodComm _ _) Prod.swap
    (g := fun x => exists_tensor_power_slice_ge (fun v => x (.inr v)) fun v => x (.inl v))
    (by simp_all [HasValuationEncoding]) fun _ _ _ => mul_comm _ _

theorem reduces_tensor_box_right [Fintype W'] (h : IsTensorReducible S y'' T y) [Fintype Z''] [Fintype V''] [DecidableEq V'']
    [∀ v, Fintype (X'' v)] : IsTensorReducible (parameterTensorBox S U) (Sum.elim y'' y') (parameterTensorBox T U) (Sum.elim y y') :=
  reduces_tensor_box_swap.trans ((reduces_tensor_box_left h).trans reduces_tensor_box_swap)

end IsTensorReducible

end Shukta.TensorValuations.ParameterizedTensorReduction
namespace Shukta.TensorValuations.ParameterizedTensorReduction
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : ParameterizedTensorValuation P B G)


private theorem tensor_push_ne_zero {T : GradedSubspaceFamily B Z W V X} (h : V → V') (hT : T ≠ 0) : T.push h ≠ 0 :=
  let ⟨z, w, x, hx⟩ := parameter_tensor_ne_zero_iff.1 hT
  parameter_tensor_ne_zero_iff.2 ⟨z, w, fun _ => x, hx⟩

/-- A nonzero tensor obtained by a parameter step and a local kernel has valuation at most that of the original tensor. -/
theorem val_le_of_nonzero_reduction {S : GradedSubspaceFamily B Z' W' V' X'} {T : GradedSubspaceFamily B Z W V X} {y' y}
    (h : IsTensorReducible S y' T y) (h0 : S ≠ 0) : ψ.val S y' ≤ ψ.val T y := by
  classical
  rcases h with h | ⟨f, κ, c, K, hK, rfl⟩
  · simp_all
  have hs : applyParameterStep f κ c T ≠ 0 := fun e => h0 (by rw [e, apply_fiber_kernel_zero])
  obtain ⟨-, -, z7, -⟩ := parameter_tensor_ne_zero_iff.1 hs
  obtain ⟨s, α, β, L, rfl, rfl, hL⟩ := hK.exists_dual_oracle_funcs z7
  exact (ψ.push α _ h0).symm.trans_le
    ((ψ.res _ (by exact ⟨L, fun _ _ x => hL _ x⟩) (tensor_push_ne_zero α h0)).trans
    ((ψ.push β _ hs).trans_le (ψ.step _ (apply_parameter_step_reduces f κ c T) hs)))

/-- Represents a rational scalar as a parameterized tensor on the empty coordinate family with trivial parameter types. -/
def scalarParameterTensor (B : Type) (c : ℚ) : GradedSubspaceFamily B Unit Unit Empty fun _ => Unit := GradedSubspaceFamily.ofOrdinaryTensor B fun _ => c

theorem val_scalar_parameter_tensor (c : ℚ) (y : Empty → P) : ψ.val (scalarParameterTensor B c) y = 0 :=
  ψ.val_eq_zero_of_constant_placement _ y fun u => u.elim

theorem scalar_entry_reduces_to_tensor (T : GradedSubspaceFamily B Z W V X) (y : V → P) (z43 : Empty → P) (z w x) :
    IsTensorReducible (scalarParameterTensor B (T z w x)) z43 T y := by
  classical
  refine (IsTensorReducible.coordinateSubstitution (Equiv.refl _) id (g := fun _ => x) (fun _ _ _ _ => rfl)
    fun _ _ _ => ?_).trans
    (.specializeParameters (fun b _ => w b) fun b a => if a = z b then 1 else 0)
  simp [scalarParameterTensor, GradedSubspaceFamily.ofOrdinaryTensor, GradedSubspaceFamily.specializeParameters, prod_ite_zero, ← funext_iff]

open Classical in
/-- Builds a tensor from indicator constraints, including a single supported coefficient or a family of slot constraints. -/
def indicatorTensor (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) : GradedSubspaceFamily B Z W V X :=
  fun z w x => if (z, w, x) = i then c else 0

theorem eq_sum_indicator_tensors (T : GradedSubspaceFamily B Z W V X) : T = ∑ i, indicatorTensor i (T i.1 i.2.1 i.2.2) := by
  ext
  simp [indicatorTensor]

theorem indicator_tensor_reduces_to_scalar (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) (y : V → P) (z44 : Empty → P) :
    IsTensorReducible (indicatorTensor i c) y (scalarParameterTensor B c) z44 := by
  classical
  refine Or.inr ⟨fun b _ => i.1 b, fun _ _ _ => (), fun b _ a => if a = i.2.1 b then 1 else 0,
    fun a _ => ∏ v, if a v = i.2.2 v then 1 else 0,
    Loc.finiteProduct univ fun v _ => IsLocalAtSite.localExpansion (p := y v) fun a a' _ _ ha _ => by simp_all, ?_⟩
  ext
  simp [indicatorTensor, applyFiberKernel, applyTensorKernel, applyParameterStep, scalarParameterTensor, prod_ite_zero, ← funext_iff]
  aesop

theorem entropyProfile_nonneg (T : GradedSubspaceFamily B Z W V X) (y : V → P) : 0 ≤ ψ.val T y := by
  by_cases hT : T = 0
  · rw [hT, ψ.zero]
  obtain ⟨z, w, x, hx⟩ := parameter_tensor_ne_zero_iff.1 hT
  simpa [val_scalar_parameter_tensor] using val_le_of_nonzero_reduction ψ (scalar_entry_reduces_to_tensor T y Empty.elim z w x)
    (of_ordinary_tensor_ne_zero_iff.2 (Function.ne_iff.2 ⟨Empty.elim, hx⟩))

theorem parameter_val_mono_reduction {S : GradedSubspaceFamily B Z' W' V' X'} {T : GradedSubspaceFamily B Z W V X} {y' : V' → P} {y : V → P}
    (h : IsTensorReducible S y' T y) :
    ψ.val S y' ≤ ψ.val T y := by
  by_cases hS : S = 0
  · exact hS ▸ (ψ.zero y').trans_le (entropyProfile_nonneg ψ T y)
  exact val_le_of_nonzero_reduction ψ h hS

theorem int_image_eq_map_of_cast_smul {S : GradedSubspaceFamily B Z' W' V' X'} {T : GradedSubspaceFamily B Z W V X} {y' : V' → P} {y : V → P}
    (h : IsTensorReducible S y' T y) (h' : IsTensorReducible T y S y') : ψ.val S y' = ψ.val T y :=
  le_antisymm (parameter_val_mono_reduction ψ h) (parameter_val_mono_reduction ψ h')

theorem val_specialize_parameters_le (T : GradedSubspaceFamily B Z W V X) (y : V → P) (u : B → Z → W) (θ : B → Z → ℚ) :
    ψ.val (GradedSubspaceFamily.ofOrdinaryTensor B (T.specializeParameters u θ)) y ≤ ψ.val T y :=
  parameter_val_mono_reduction ψ (.specializeParameters u θ)

theorem exp_val_sum_le_sum_exp_val {ι} (t : Finset ι) (T : ι → GradedSubspaceFamily B Z W V X) y {e : ℝ}
    (he : 0 ≤ e)
    (h : ∀ i, T i ≠ 0 → Real.exp (ψ.val (T i) y / G) ≤ e) (h0 : ∑ i ∈ t, T i ≠ 0) :
    Real.exp (ψ.val (∑ i ∈ t, T i) y / G) ≤ t.card * e := by
  classical
  induction t using Finset.induction_on with
  | empty => simp_all
  | insert a s ha ih =>
    simp [sum_insert ha, card_insert_of_notMem ha] at h0 ⊢
    by_cases hA : T a = 0
    · grind
    have := h a hA
    by_cases hR : ∑ i ∈ s, T i = 0
    · rw [hR, add_zero]
      nlinarith
    linarith [ψ.add y hA hR h0, ih hR]

theorem comparison_bound_of_compatibility (hG : 0 < G) {ι : Type} [Fintype ι] (T : ι → GradedSubspaceFamily B Z W V X) (y : V → P) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → ψ.val (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    ψ.val (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  obtain ⟨i, -, -⟩ := exists_ne_zero_of_sum_ne_zero h0
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have := exp_val_sum_le_sum_exp_val ψ univ T y (Real.exp_pos (s / G)).le
    (fun i hi => Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h i hi) hG.le)) h0
  rw [card_univ, ← Real.exp_log hc, ← Real.exp_add, Real.exp_le_exp, div_le_iff₀ hG, add_mul,
    div_mul_cancel₀ s hG.ne'] at this
  linarith

theorem val_le_log_card_assignments (hG : 0 < G) (T : GradedSubspaceFamily B Z W V X) y :
    ψ.val T y ≤ G * Real.log (Fintype.card ((B → Z) × (B → W) × (∀ v, X v))) := by
  by_cases hT : T = 0
  · rw [hT, ψ.zero]
    positivity
  rw [eq_sum_indicator_tensors T] at *
  simpa using comparison_bound_of_compatibility ψ hG _ y
    (fun i _ => (parameter_val_mono_reduction ψ (indicator_tensor_reduces_to_scalar i _ y Empty.elim)).trans_eq (val_scalar_parameter_tensor ψ _ _)) hT


theorem tensor_mul_reduces_to_box {Y : V → Type} [∀ v, Fintype (Y v)] (S : GradedSubspaceFamily B Z W V X) (T : GradedSubspaceFamily B Z' W' V Y)
    (y : V → P) :
    IsTensorReducible (S.tensorProductLocalFactorization T) y (parameterTensorBox S T) (Sum.elim y y) :=
  .coordinateSubstitution (Equiv.refl _) id (g := fun a => exists_tensor_power_slice_ge (fun v => (a v).1) fun v => (a v).2)
    (by rintro (v | v) a a' H <;> simp only [exists_tensor_power_slice_ge, H v rfl]) fun _ _ _ => rfl

theorem tensor_box_reduces_to_mul {Y : V → Type} [∀ v, Fintype (Y v)] (S : GradedSubspaceFamily B Z W V X) (T : GradedSubspaceFamily B Z' W' V Y)
    (y : V → P) :
    IsTensorReducible (parameterTensorBox S T) (Sum.elim y y) (S.tensorProductLocalFactorization T) y :=
  .coordinateSubstitution (Equiv.refl _) id (g := fun a v => (a (.inl v), a (.inr v)))
    (fun v _ _ H => Prod.ext (H (.inl v) rfl) (H (.inr v) rfl)) fun _ _ _ => rfl

theorem push_reduces_to_original (h : V → V') (T : GradedSubspaceFamily B Z W V X) (y : V' → P) : IsTensorReducible (T.push h) y T (y ∘ h) :=
  .coordinateSubstitution (Equiv.refl _) id (HasValuationEncoding.ultralimit_map_constant_family (fun _ => rfl) fun v a => a v)
    fun _ _ _ => rfl

theorem reduces_to_push (h : V → V') (T : GradedSubspaceFamily B Z W V X) (y : V' → P) : IsTensorReducible T (y ∘ h) (T.push h) y := by
  by_cases hT : T = 0
  · grind [IsTensorReducible]
  obtain ⟨-, -, z11, -⟩ := parameter_tensor_ne_zero_iff.1 hT
  refine .coordinateSubstitution (Equiv.refl _) id (g := stepRankOscillation h z11) (fun v a a' H => funext fun u => ?_)
    fun _ _ x => ?_
  · unfold stepRankOscillation
    simp_all
  · simp [GradedSubspaceFamily.push, Shukta.push, stepRankOscillation]

theorem val_parameter_tensor_box_eq_add {S : GradedSubspaceFamily B Z W V X} {T : GradedSubspaceFamily B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0)
    (y : V → P) (y' : V' → P) : ψ.val (parameterTensorBox S T) (Sum.elim y y') = ψ.val S y + ψ.val T y' := by
  have := ψ.mul (Sum.elim y y') (tensor_push_ne_zero Sum.inl hS) (tensor_push_ne_zero Sum.inr hT)
  rw [ψ.push _ _ hS, ψ.push _ _ hT] at this
  exact (int_image_eq_map_of_cast_smul ψ (((reduces_to_push Sum.inl S _).reduces_tensor_box_right.trans
    (reduces_to_push Sum.inr T _).reduces_tensor_box_left).trans
    (tensor_box_reduces_to_mul _ _ _)) ((tensor_mul_reduces_to_box _ _ _).trans ((push_reduces_to_original Sum.inr T _).reduces_tensor_box_left.trans
    (push_reduces_to_original Sum.inl S _).reduces_tensor_box_right))).trans this

/-- Multiplies a finite family of parameterized tensors after grouping each coordinate and parameter by factor. -/
def parameterTensorProd {n} (T : Fin n → GradedSubspaceFamily B Z W V X) :
    GradedSubspaceFamily B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
  fun z w x => ∏ i, T i (fun b => z b i) (fun b => w b i) fun v => x v i

theorem parameter_tensor_prod_ne_zero {n} {T : Fin n → GradedSubspaceFamily B Z W V X} (h : ∀ i, T i ≠ 0) : parameterTensorProd T ≠ 0 := by
  choose z w x hx using fun i => parameter_tensor_ne_zero_iff.1 (h i)
  exact parameter_tensor_ne_zero_iff.2 ⟨fun b i => z i b, fun b i => w i b, fun v i => x i v,
    prod_ne_zero_iff.2 fun i _ => hx i⟩

theorem val_parameter_tensor_prod_eq_sum {n} (T : Fin n → GradedSubspaceFamily B Z W V X) (h : ∀ i, T i ≠ 0) y :
    ψ.val (parameterTensorProd T) y = ∑ i, ψ.val (T i) y := by
  induction n with
  | zero =>
    refine le_antisymm ((parameter_val_mono_reduction ψ (.coordinateSubstitution (.ofUnique _ _) (fun _ => ())
      (g := fun _ e => e.elim) (fun v => v.elim) fun _ _ _ => ?_
      : IsTensorReducible _ _ (scalarParameterTensor B 1) Empty.elim)).trans_eq
      (val_scalar_parameter_tensor ψ 1 _)) (entropyProfile_nonneg ψ _ y)
    rfl
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih _ fun i => h _, ← ψ.mul y (h 0) (parameter_tensor_prod_ne_zero fun i => h _)]
    refine int_image_eq_map_of_cast_smul ψ (.coordinateSubstitution (Fin.consEquiv fun _ => Z).symm (fun a => (a 0, Fin.tail a))
      (HasValuationEncoding.ultralimit_map_constant_family (h := id) (fun _ => rfl) fun v (a : Fin (n + 1) → X v) => (a 0, Fin.tail a))
      fun _ _ _ => ?_)
      (.coordinateSubstitution (Fin.consEquiv fun _ => Z) (fun a => Fin.cons a.1 a.2)
      (HasValuationEncoding.ultralimit_map_constant_family (h := id) (fun _ => rfl) fun v a =>
        (Fin.cons a.1 a.2 : Fin (n + 1) → X v)) fun _ _ _ => ?_) <;>
    simp [parameterTensorProd, GradedSubspaceFamily.tensorProductLocalFactorization, tensorProductLocalFactorization, Fin.prod_univ_succ, Fin.consEquiv, Fin.tail]

theorem pow (T : GradedSubspaceFamily B Z W V X) (y : V → P) (n : ℕ) : ψ.val (T.approx_tensor_pow n) y = n * ψ.val T y := by
  rcases n with _ | n
  · exact (val_parameter_tensor_prod_eq_sum ψ _ Fin.elim0 y).trans (by simp)
  by_cases hT : T = 0
  · have : T.approx_tensor_pow (n + 1) = 0 := by
      ext
      simp_all [GradedSubspaceFamily.approx_tensor_pow]
    rw [this, hT]
    simp [ψ.zero]
  exact (val_parameter_tensor_prod_eq_sum ψ _ (fun _ => hT) y).trans (by simp)

theorem exists_limit_of_valuation_cauchy {ι : Type} (hG : 0 < G) (𝒰 : Ultrafilter ι) (Ψ : ι → ParameterizedTensorValuation P B G) :
    ∃ ψ : ParameterizedTensorValuation P B G,
    ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : GradedSubspaceFamily B Z W V X)
      (y : V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) := by
  have key {Z W V} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
      [∀ v, Fintype (X v)] (T : GradedSubspaceFamily B Z W V X) y :
      Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (limUnder 𝒰 fun i => (Ψ i).val T y)) := by
    obtain ⟨L, -, hL⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝒰.map fun i => (Ψ i).val T y)
      (Ultrafilter.mem_map.2 (univ_mem' fun i => ⟨entropyProfile_nonneg _ T y, val_le_log_card_assignments _ hG T y⟩))
    exact tendsto_nhds_limUnder ⟨L, by simpa⟩
  refine ⟨⟨fun T y => limUnder 𝒰 fun i => (Ψ i).val T y, fun y => ?_, fun y hr h0 => ?_,
    fun y hr h0 => ?_, fun y hS hT => ?_, fun h T y hT => ?_, fun T y hy => ?_,
    fun y hS hT h0 => ?_⟩, key⟩
  · exact tendsto_nhds_unique (key 0 y) (by simp [ParameterizedTensorValuation.zero])
  · exact le_of_tendsto_of_tendsto' (key _ y) (key _ y) fun i => (Ψ i).res y hr h0
  · exact le_of_tendsto_of_tendsto' (key _ y) (key _ y) fun i => (Ψ i).step y hr h0
  · exact tendsto_nhds_unique (key _ y)
      (((key _ y).add (key _ y)).congr fun i => ((Ψ i).mul y hS hT).symm)
  · exact tendsto_nhds_unique (key _ y)
      ((key _ (y ∘ h)).congr fun i => ((Ψ i).push h y hT).symm)
  · exact tendsto_nhds_unique (key _ y)
      (by simp [ParameterizedTensorValuation.val_eq_zero_of_constant_placement _ T y hy])
  · exact le_of_tendsto_of_tendsto' ((key _ y).div_const G).rexp
      (((key _ y).div_const G).rexp.add ((key _ y).div_const G).rexp)
      fun i => (Ψ i).add y hS hT h0

theorem le_of_mul_le_add_log_linear {a b C : ℝ} (D : ℕ) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, n * a ≤ n * b + C * Real.log (D * n + 1 : ℕ)) :
    a ≤ b := by
  refine sub_nonpos.1 (ge_of_tendsto (by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (C * Real.log (D + 1))).add
      ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul C)) (eventually_atTop.2 ⟨1, fun n hn => ?_⟩))
  have h1 : (1 : ℝ) ≤ n := by simp_all
  have hn : (0 : ℝ) < n := by linarith
  have hl : Real.log (D * n + 1 : ℕ) ≤ Real.log (D + 1) + Real.log n := by
    rw [← Real.log_mul (by positivity : (D + 1 : ℝ) ≠ 0) hn.ne']
    exact Real.log_le_log (by positivity) (by grind)
  rw [← mul_div_assoc, ← add_div, le_div_iff₀ hn]
  nlinarith [h n]

theorem hasValuationEncoding_id {y : V → P} : HasValuationEncoding y y (@id (∀ v, X v)) := by simp_all [HasValuationEncoding]

abbrev ordVal (T : (∀ v, X v) → ℚ) y := ψ.val (GradedSubspaceFamily.ofOrdinaryTensor B T) y

theorem val_ordinary_tensor_mul_eq_add {Y : V → Type} [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ)
    (T : (∀ v, Y v) → ℚ) y (hS : S ≠ 0)
    (hT : T ≠ 0) :
    ordVal ψ (tensorProductLocalFactorization S T) y = ordVal ψ S y + ordVal ψ T y := by
  rw [← ψ.mul y (of_ordinary_tensor_ne_zero_iff.2 hS) (of_ordinary_tensor_ne_zero_iff.2 hT)]
  exact int_image_eq_map_of_cast_smul ψ (.coordinateSubstitution (Equiv.prodPUnit _).symm (fun _ => ((), ())) hasValuationEncoding_id
    fun _ _ _ => rfl) (.coordinateSubstitution (Equiv.prodPUnit _) (fun _ => ()) hasValuationEncoding_id fun _ _ _ => rfl)

theorem val_ordinary_tensor_prod_eq_sum {n} {T : Fin n → (∀ v, X v) → ℚ} (h : ∀ i, T i ≠ 0) y :
    ordVal ψ (tensorFamilyProd T) y = ∑ i, ordVal ψ (T i) y := by
  rw [← val_parameter_tensor_prod_eq_sum ψ _ (fun i => of_ordinary_tensor_ne_zero_iff.2 (h i))]
  exact int_image_eq_map_of_cast_smul ψ (.coordinateSubstitution (.ofUnique _ _) (fun _ _ => ()) hasValuationEncoding_id
    fun _ _ _ => rfl) (.coordinateSubstitution (.ofUnique _ _) (fun _ => ()) hasValuationEncoding_id fun _ _ _ => rfl)

def sumRowMatrix {n} (σ : Fin n → Bool) : Fin (n + 1) :=
  ⟨Fintype.card {i // σ i = true},
    Nat.lt_succ_of_le ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))⟩

theorem exists_bool_word_equiv_of_count_eq {n} {σ τ : Fin n → Bool} (h : sumRowMatrix σ = sumRowMatrix τ) :
    ∃ e : Fin n ≃ Fin n, ∀ i, σ (e i) = τ i := by
  have hc c : Fintype.card {i // τ i = c} = Fintype.card {i // σ i = c} := by
    cases c
    · simpa using Fintype.card_compl_eq_card_compl (τ · = true) (σ · = true)
        (Fin.val_eq_of_eq h).symm
    · exact (Fin.val_eq_of_eq h).symm
  exact ⟨.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), Equiv.ofFiberEquiv_map _⟩

/-- A nonzero sum of ordinary tensors has valuation at most the larger summand valuation plus the cost of a binary copy tensor. -/
theorem val_ordinary_add_le_max_add_growth (hG : 0 < G) (S T : (∀ v, X v) → ℚ) y (hS : S ≠ 0) (hT : T ≠ 0)
    (h : S + T ≠ 0) :
    ordVal ψ (S + T) y ≤ max (ordVal ψ S y) (ordVal ψ T y) + ordVal ψ (equalityTensor (A := Bool) univ) y := by
  cases isEmpty_or_nonempty V
  · simp [ψ.val_eq_zero_of_constant_placement _ y fun u => isEmptyElim u]
  refine le_of_mul_le_add_log_linear 1 hG.le fun n => ?_
  set m := max (ordVal ψ S y) (ordVal ψ T y)
  set t := fun σ : Fin n → Bool => tensorFamilyProd fun i => cond (σ i) S T
  have hc (σ : Fin n → Bool) i : cond (σ i) S T ≠ 0 := by
    aesop
  set U := fun k => ∑ σ : {σ // sumRowMatrix σ = k}, t σ.1
  have hk k (hk : GradedSubspaceFamily.ofOrdinaryTensor B (U k) ≠ 0) :
      ordVal ψ (U k) y ≤ n * ordVal ψ (equalityTensor (A := Bool) univ) y + n * m := by
    obtain ⟨z12, -⟩ := exists_ne_zero_of_sum_ne_zero (of_ordinary_tensor_ne_zero_iff.1 hk)
    have := Nonempty.intro z12
    calc _ ≤ _ := parameter_val_mono_reduction ψ (.reduces_of_ordinary_resolution (SpectralResolution.joinVal fun σ => by
        obtain ⟨e, he⟩ := exists_bool_word_equiv_of_count_eq (z12.2.trans σ.2.symm)
        refine SpectralResolution.sub' (fun v a j => a (e.symm j)) fun z => ?_
        simp [t, tensorFamilyProd]
        refine Eq.trans ?_ (e.prod_comp _)
        simp_all))
      _ = _ := val_ordinary_tensor_mul_eq_add ψ _ _ y (equality_tensor_ne_zero _) (tensor_family_prod_ne_zero (hc z12.1))
      _ ≤ ordVal ψ (approx_tensor_pow n (equalityTensor (A := Bool) univ)) y + n * m := by
        refine add_le_add ((parameter_val_mono_reduction ψ (.reduces_of_ordinary_resolution ((equality_restriction_of_card_le univ
          (Fintype.card_subtype_le _)).transportData))).trans
          (parameter_val_mono_reduction ψ (.reduces_of_ordinary_resolution (equality_tensor_pow_equiv univ n).2.transportData))) ?_
        rw [val_ordinary_tensor_prod_eq_sum ψ (hc z12.1)]
        refine (sum_le_sum fun i _ => (?_ : _ ≤ m)).trans (by simp)
        cases (z12 : Fin n → Bool) i <;> simp [m]
      _ = _ := by rw [tensor_pow_eq_family_prod, val_ordinary_tensor_prod_eq_sum ψ fun _ => equality_tensor_ne_zero univ]
                  simp
  have hF : GradedSubspaceFamily.ofOrdinaryTensor B (tensorFamilyProd fun _ : Fin n => S + T) =
      ∑ k, GradedSubspaceFamily.ofOrdinaryTensor B (U k) := by
    funext z w x
    simp [GradedSubspaceFamily.ofOrdinaryTensor, U]
    rw [Fintype.sum_fiberwise sumRowMatrix fun σ => t σ x]
    exact (prod_congr rfl fun i _ => by simp).trans
      (Fintype.prod_sum fun i c => cond c S T fun v => x v i)
  have := comparison_bound_of_compatibility ψ hG _ y hk (hF ▸ of_ordinary_tensor_ne_zero_iff.2 (tensor_family_prod_ne_zero fun _ => h))
  simp [← hF, val_ordinary_tensor_prod_eq_sum ψ fun _ => h] at this
  grind

theorem exists_realizing_log_valuation (hG : 0 < G) : ∃ F : TensorValuation P, ψ.ExtendsTensorValuation F id id :=
  ⟨⟨fun x => ordVal ψ x.T x.y, ψ.zero, fun _ _ _ h _ => parameter_val_mono_reduction ψ (.reduces_of_ordinary_resolution h),
    val_ordinary_tensor_mul_eq_add ψ, fun h _ y hT => ψ.push h y (of_ordinary_tensor_ne_zero_iff.2 hT),
    val_ordinary_add_le_max_add_growth ψ hG, ψ.val_eq_zero_of_constant_placement⟩, fun _ _ => rfl⟩

omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
/-- Products of binary-weight specializations of a tensor power can be realized as one binary-weight specialization of the multiplied power. -/
theorem exists_binary_specialization_prod (T : GradedSubspaceFamily B Z W V X) (m ν : ℕ)
    (u : Fin m → B → (Fin ν → Z) → Fin ν → W) (θ : Fin m → B → (Fin ν → Z) → ℚ)
    (hθ : ∀ s b z, θ s b z = 0 ∨ θ s b z = 1) :
    ∃ u' θ', (∀ b z, θ' b z = 0 ∨ θ' b z = 1) ∧ ∀ x : ∀ v, Fin (m * ν) → X v,
      (T.approx_tensor_pow (m * ν)).specializeParameters u' θ' x =
        ∏ s, (T.approx_tensor_pow ν).specializeParameters (u s) (θ s) fun v i => x v (finProdFinEquiv (s, i)) := by
  set e := @finProdFinEquiv m ν
  refine ⟨fun b z k => u (e.symm k).1 b (fun i => z (e ((e.symm k).1, i))) (e.symm k).2,
    fun b z => ∏ s, θ s b fun i => z (e (s, i)), fun b z => ?_, fun x => ?_⟩
  · exact prod_induction _ (fun a => a = 0 ∨ a = 1) (by aesop) (.inr rfl) fun s _ => hθ _ _ _
  simp [GradedSubspaceFamily.specializeParameters, GradedSubspaceFamily.approx_tensor_pow, Fintype.prod_sum]
  refine Fintype.sum_equiv ⟨fun z s b i => z b (e (s, i)),
    fun z b k => z (e.symm k).1 b (e.symm k).2,
    fun z => by simp, fun z => by simp⟩ _ _ fun z => ?_
  rw [prod_mul_distrib]
  congr 1
  · exact prod_comm
  · rw [← e.prod_comp, ← univ_product_univ, prod_product]
    simp

set_option linter.unusedSectionVars false

theorem ite_eq_of_prop_iff {α : Type} {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q)
    {a b : α} :
    @ite α p hp a b = @ite α q hq a b := by
  simp_all

theorem ite_indicator_and_eq_mul {p q r : Prop} {hp : Decidable p} {hq : Decidable q} {hr : Decidable r}
    (h : r ↔ p ∧ q) :
    @ite ℚ r hr 1 0 = @ite ℚ p hp 1 0 * @ite ℚ q hq 1 0 := by
  aesop

theorem ite_eq_coeff_mul_indicator {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q) {a : ℚ} :
    @ite ℚ p hp a 0 = a * @ite ℚ q hq 1 0 := by
  simp_all

open Classical in
/-- A constrained injective parameter substitution followed by a local kernel gives a tensor reduction. -/
theorem IsTensorReducible.reduces_of_inj_on_parameter_subset [Nonempty Z'] {S : GradedSubspaceFamily B Z' W' V' X'} {T : GradedSubspaceFamily B Z W V X} {y' : V' → P}
    {y : V → P} (j : B → Z' → Z) (D : B → Set Z') (hj : ∀ b, (D b).InjOn (j b)) (κ : W' → W) {K}
    (hK : Loc y' y K) (h : ∀ z w x, S z w x =
      if ∀ b, z b ∈ D b then applyTensorKernel K (T (fun b => j b (z b)) fun b => κ (w b)) x else 0) :
    IsTensorReducible S y' T y := by
  refine Or.inr ⟨fun b => (j b).invFunOn (D b), fun _ _ => κ,
    fun b u _ => if u ∈ j b '' D b then 1 else 0, K, hK, ?_⟩
  rw [← parameter_step_comm_apply_kernel]
  funext z' w' x
  simp only [applyParameterStep, applyFiberKernel, Fintype.prod_ite_zero, prod_const_one, h]
  split_ifs with hD
  · rw [Fintype.sum_eq_single (fun b => j b (z' b)),
      if_pos fun b => (hj b).leftInvOn_invFunOn (hD b),
      if_pos fun b => Set.mem_image_of_mem _ (hD b), one_mul]
    intro z hz
    refine ite_eq_right_iff.2 fun hf => ?_
    rw [if_neg fun hi => hz (funext fun b => by rw [← hf b, Function.invFunOn_eq (hi b)]), zero_mul]
  · refine (Fintype.sum_eq_zero _ fun z => ite_eq_right_iff.2 fun hf => ?_).symm
    rw [if_neg fun hi => hD fun b => hf b ▸ Function.invFunOn_mem (hi b), zero_mul]

def indexedStep (node : A → B) (allowedLabels : B → Finset M) : GradedSubspaceFamily B M Unit A fun _ => M :=
  fun z _ x => open Classical in
  if (∀ b, z b ∈ allowedLabels b) ∧ ∀ a, x a = z (node a) then 1 else 0

theorem indexed_step_ne_zero (node : A → B) {allowedLabels : B → Finset M} (h : ∀ b, (allowedLabels b).Nonempty) :
    indexedStep node allowedLabels ≠ 0 := by
  choose m hm using h
  intro h0
  simpa [indexedStep, hm] using congr_fun₃ h0 m (fun _ => ()) fun a => m (node a)

theorem attach_labels_reduces_to_box (T : GradedSubspaceFamily B Z W V X) (node : A → B) (allowedLabels : B → Finset M) (y : V ⊕ A → P) :
    IsTensorReducible (T.attachIndexedLabels node allowedLabels) y (parameterTensorBox T (indexedStep node allowedLabels)) y :=
  .coordinateSubstitution (.refl _) (·, ()) (g := id) (fun _ _ _ h => h _ rfl) fun _ _ _ =>
    ite_eq_coeff_mul_indicator Iff.rfl

theorem tensor_box_indexed_step_reduces (T : GradedSubspaceFamily B Z W V X) (node : A → B) (allowedLabels : B → Finset M) (y : V ⊕ A → P) :
    IsTensorReducible (parameterTensorBox T (indexedStep node allowedLabels)) y (T.attachIndexedLabels node allowedLabels) y :=
  .coordinateSubstitution (.refl _) Prod.fst (g := id) (fun _ _ _ h => h _ rfl) fun _ _ _ =>
    (ite_eq_coeff_mul_indicator Iff.rfl).symm

/-- Pointwise cardinality bounds on admissible labels give a reduction between the corresponding indexed step tensors. -/
theorem indexed_step_reduces_of_card_le {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] {node : A → B}
    {pos : A → P}
    {allowedLabels : B → Finset M} {comparisonLabels : B → Finset M'} (h : ∀ b, (allowedLabels b).card ≤ (comparisonLabels b).card) :
    IsTensorReducible (indexedStep node allowedLabels) pos (indexedStep node comparisonLabels) pos := by
  classical
  choose j hjm hji using fun b => (allowedLabels b).finite_toSet.exists_injOn_of_encard_le
    (t := (comparisonLabels b : Set M')) (by simp_all)
  refine .reduces_of_inj_on_parameter_subset j (allowedLabels ·) hji id
    ((Loc.finiteProduct (L := fun a x' _ => if x' a ∈ allowedLabels (node a) then (1 : ℚ) else 0)
      univ fun a _ => IsLocalAtSite.localExpansion (p := pos a) fun _ _ _ _ h1 _ => by simp_all).mul
      (Loc.subst (g := fun x a => j (node a) (x a)) fun v _ _ h => by
        simp_all)) fun z w x => ?_
  rw [apply_weighted_subst_kernel]
  simp only [indexedStep, Fintype.prod_ite_zero, prod_const_one, mem_coe]
  by_cases hz : ∀ b, z b ∈ allowedLabels b
  · rw [if_pos hz]
    exact ite_indicator_and_eq_mul ⟨fun ⟨_, hx⟩ => ⟨fun a => hx a ▸ hz _, fun b => hjm b (hz b),
      fun a => by simp_all⟩, fun ⟨hx, _, he⟩ => ⟨hz, fun a => hji _ (hx a) (hz _) (he a)⟩⟩
  aesop

/-- An indexed step with product labels is mutually reducible with the product of the two indexed steps. -/
theorem indexed_step_product_reduction_equiv {M' : Type} [Fintype M'] (node : A → B) (pos : A → P) (allowedLabels : B → Finset M)
    (comparisonLabels : B → Finset M') :
    IsTensorReducible (indexedStep node fun b => allowedLabels b ×ˢ comparisonLabels b) pos ((indexedStep node allowedLabels).tensorProductLocalFactorization (indexedStep node comparisonLabels)) pos ∧
      IsTensorReducible ((indexedStep node allowedLabels).tensorProductLocalFactorization (indexedStep node comparisonLabels)) pos (indexedStep node fun b => allowedLabels b ×ˢ comparisonLabels b) pos :=
  by
  refine ⟨.coordinateSubstitution (.refl _) (fun _ => default) (g := id) (fun _ _ _ h => h _ rfl) fun z w x => ?_,
    .coordinateSubstitution (.refl _) (fun _ => ()) (g := id) (fun _ _ _ h => h _ rfl) fun z w x => .symm ?_⟩ <;>
  simp only [GradedSubspaceFamily.tensorProductLocalFactorization, Shukta.tensorProductLocalFactorization, indexedStep, Equiv.refl_apply, id] <;>
  exact ite_indicator_and_eq_mul (by simp only [mem_product, Prod.ext_iff, forall_and]
                                     tauto)

/-- Allows both binary labels at the distinguished block and only false elsewhere. -/
def binaryBlockLabels (b b' : B) : Finset Bool := if b' = b then univ else {false}

theorem mem_binary_block_labels_iff {b : B} {z : B → Bool} :
    (∀ b', z b' ∈ binaryBlockLabels b b') ↔ ∀ b', b' ≠ b → z b' = false :=
  forall_congr' fun b' => by by_cases h : b' = b <;> simp [binaryBlockLabels, h]

theorem binary_copy_reduces_to_indexed_step (node : A → B) (pos : A → P) (b : B) :
    IsTensorReducible (GradedSubspaceFamily.binaryBlockCopyTensor b {a // node a = b}) (fun a => pos a) (indexedStep node (binaryBlockLabels b)) pos := by
  refine .coordinateSubstitution (.refl _) id (g := fun x a => if h : node a = b then x ⟨a, h⟩ else false)
    (fun a x x' hx => by
      simp_all) fun z w x => ?_
  simp only [GradedSubspaceFamily.binaryBlockCopyTensor, indexedStep, id, mem_binary_block_labels_iff]
  grind

theorem indexed_binary_step_reduces_to_copy {node : A → B} {pos : A → P} {b : B} :
    IsTensorReducible (indexedStep node (binaryBlockLabels b)) pos (GradedSubspaceFamily.binaryBlockCopyTensor b {a // node a = b}) fun a => pos a := by
  refine .reduces_of_equiv_and_local_kernel (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1)
    ((Loc.finiteProduct (L := fun v x' _ => if node v ≠ b → x' v = false then (1 : ℚ) else 0) univ
      fun v _ => IsLocalAtSite.localExpansion (p := pos v) fun _ _ _ _ h1 _ => by simp_all).mul
      (Loc.subst (g := fun x a => x a.1) fun v _ _ h => h v.1 rfl)) fun z w x => ?_
  rw [apply_weighted_subst_kernel]
  simp only [indexedStep, Fintype.prod_ite_zero, prod_const_one, id, mem_binary_block_labels_iff, one_mul]
  refine ite_indicator_and_eq_mul ⟨fun ⟨h1, h2⟩ => ⟨fun a ha => (h2 a).trans (h1 _ ha), h1,
    fun a => (h2 a).trans (by aesop)⟩, fun ⟨h0, h1, h2⟩ => ⟨h1, fun a => ?_⟩⟩
  by_cases ha : node a = b
  · simp_all
  simp_all

theorem le_of_mul_le_add_const {a b C : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + C) : a ≤ b := by
  by_contra! hab
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (a - b))
  rw [div_lt_iff₀ (sub_pos.2 hab)] at hn
  linarith [h n]

/-- A monotone function on positive natural numbers that takes products to sums is proportional to the logarithm. -/
theorem eq_log_of_mul_add_and_mono (μ : ℕ → ℝ) (mul : ∀ a b, 0 < a → 0 < b → μ (a * b) = μ a + μ b)
    (mono : ∀ a b, 0 < a → a ≤ b → μ a ≤ μ b) {k : ℕ} (hk : 0 < k) :
    μ k = μ 2 / Real.log 2 * Real.log k := by
  have h1 : μ 1 = 0 := by simpa using mul 1 1 one_pos one_pos
  have hp (a n : ℕ) (ha : 0 < a) : μ (a ^ n) = n * μ a := by
    induction n with
    | zero => simp_all
    | succ n ih => grind
  have hl := Real.log_pos one_lt_two
  have h2 : 0 ≤ μ 2 := by grind
  rw [div_mul_eq_mul_div, eq_div_iff hl.ne']
  refine le_antisymm ?_ ?_ <;> refine le_of_mul_le_add_const (C := μ 2 * Real.log 2) fun n => ?_
  all_goals
    have hIndexBound := pow_pos hk n
    have hlo := Nat.pow_log_le_self 2 hIndexBound.ne'
    have hhi := (Nat.lt_pow_succ_log_self one_lt_two (k ^ n)).le
    have a1 := mono _ _ (pow_pos two_pos _) hlo
    have a2 := mono _ _ hIndexBound hhi
    have val_table_size_le_pow := Real.log_le_log (by positivity) (Nat.cast_le.2 hlo)
    have two_mul_denom_lt_pow := Real.log_le_log (by positivity) (Nat.cast_le.2 hhi)
    push_cast [hp _ _ hk, hp _ _ two_pos, Real.log_pow] at *
    nlinarith [mul_le_mul_of_nonneg_right a1 hl.le, mul_le_mul_of_nonneg_right a2 hl.le,
      mul_le_mul_of_nonneg_left val_table_size_le_pow h2, mul_le_mul_of_nonneg_left two_mul_denom_lt_pow h2]

/-- Embeds the initial segment of a block's prescribed size into a common finite index type. -/
def blockInitialSegment (m : B → ℕ) (b : B) : Finset (Fin (univ.sup m + 1)) :=
  univ.map (Fin.castLEEmb (Nat.le_succ_of_le (le_sup (f := m) (mem_univ b))))

theorem card_block_initial_segment (m : B → ℕ) (b : B) : (blockInitialSegment m b).card = m b := by
  simp [blockInitialSegment]

/-- The value of an indexed step is the sum of block information coefficients times the logarithms of the allowed label counts. -/
theorem val_indexed_step_eq_sum_info (node : A → B) (pos : A → P) {allowedLabels : B → Finset M} (hM : ∀ b, (allowedLabels b).Nonempty) :
    ψ.val (indexedStep node allowedLabels) pos =
      ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (allowedLabels b).card := by
  rcases isEmpty_or_nonempty B with hB | ⟨⟨z13⟩⟩
  · have := node.isEmpty
    rw [show indexedStep node allowedLabels = indicatorTensor default 1 by ext
                                                                           simp [indexedStep, indicatorTensor]
                                                                           exact Subsingleton.elim _ _,
      univ_eq_empty, sum_empty]
    exact le_antisymm ((parameter_val_mono_reduction ψ (indicator_tensor_reduces_to_scalar _ 1 pos Empty.elim)).trans_eq (val_scalar_parameter_tensor ψ 1 _))
      (entropyProfile_nonneg ψ _ _)
  haveI : Nonempty M := ⟨(hM z13).choose⟩
  set lam := fun m => ψ.val (indexedStep node (blockInitialSegment m)) pos
  have hIndexedComparison {M' : Type} [Fintype M'] [Nonempty M'] (comparisonLabels : B → Finset M') :
      ψ.val (indexedStep node comparisonLabels) pos = lam fun b => (comparisonLabels b).card :=
    int_image_eq_map_of_cast_smul ψ (indexed_step_reduces_of_card_le (by simp [card_block_initial_segment])) (indexed_step_reduces_of_card_le (by simp [card_block_initial_segment]))
  have hAdditivityLaw (m m' : B → ℕ) (hm : ∀ b, 0 < m b) (hm' : ∀ b, 0 < m' b) :
      lam (m * m') = lam m + lam m' := by
    rw [show m * m' = fun b => (blockInitialSegment m b ×ˢ blockInitialSegment m' b).card by ext
                                                                                             simp [card_block_initial_segment],
      ← hIndexedComparison, (indexed_step_product_reduction_equiv node pos _ _).elim (int_image_eq_map_of_cast_smul ψ),
      ψ.mul pos (indexed_step_ne_zero node fun b => by simpa [← card_pos, card_block_initial_segment] using hm b) (indexed_step_ne_zero node fun b => by simpa [← card_pos, card_block_initial_segment] using hm' b)]
  have hms (b : B) (k : ℕ) (hk : 0 < k) b' : 0 < (Pi.mulSingle b k : B → ℕ) b' := by grind
  have hSingleBlockLogLaw b (k : ℕ) (hk : 0 < k) :
      lam (Pi.mulSingle b k) = ψ.I b (fun a : {a // node a = b} => pos a) * Real.log k := by
    rw [eq_log_of_mul_add_and_mono (fun k => lam (Pi.mulSingle b k)) (fun a a' ha ha' => by
        rw [← hAdditivityLaw _ _ (hms b a ha) (hms b a' ha'), Pi.mulSingle_mul])
      (fun a a' _ h => parameter_val_mono_reduction ψ (indexed_step_reduces_of_card_le fun b' => by simpa [card_block_initial_segment] using Pi.mulSingle_mono b h b')) hk, show Pi.mulSingle b 2 = fun b' => (binaryBlockLabels b b').card by ext b'
                                                                                                                                                                                                                                               by_cases h : b' = b <;> simp [binaryBlockLabels, h],
      ← hIndexedComparison, int_image_eq_map_of_cast_smul ψ indexed_binary_step_reduces_to_copy (binary_copy_reduces_to_indexed_step node pos b), ParameterizedTensorValuation.I]
  rw [hIndexedComparison allowedLabels, ← univ_prod_mulSingle fun b => (allowedLabels b).card]
  generalize (univ : Finset B) = s
  induction s using Finset.induction_on with
  | empty => simpa using hAdditivityLaw 1 1 (fun _ => one_pos) fun _ => one_pos
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, hAdditivityLaw _ _ (hms a _ (card_pos.2 (hM a))) ?_, hSingleBlockLogLaw a _ (card_pos.2 (hM a)), ih]
    aesop

/-- Attaching nonempty label sets adds the sum of the block information coefficients times the logarithms of their cardinalities. -/
theorem val_attach_labels_eq_add_info {T : GradedSubspaceFamily B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (allowedLabels : B → Finset M) (hM : ∀ b, (allowedLabels b).Nonempty) :
    ψ.val (T.attachIndexedLabels node allowedLabels) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (allowedLabels b).card := by
  rw [int_image_eq_map_of_cast_smul ψ (attach_labels_reduces_to_box ..) (tensor_box_indexed_step_reduces ..),
    val_parameter_tensor_box_eq_add ψ h0 (indexed_step_ne_zero node hM), val_indexed_step_eq_sum_info ψ node pos hM]

theorem block_info_le_of_precomp {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos := by
  refine div_le_div_of_nonneg_right (parameter_val_mono_reduction ψ (.reduces_of_equiv_and_local_kernel (fun _ => .refl _) (fun _ _ => id)
    (fun _ _ _ => 1) (Loc.finiteProduct (L := fun a x' x =>
      if x' a = x (f a) then (1 : ℚ) else 0) univ fun a _ => IsLocalAtSite.localExpansion (p := pos (f a))
        fun _ _ _ _ h1 h2 => by simp_all)
      fun z w x' => ?_))
    (Real.log_pos one_lt_two).le
  simp only [id, prod_const_one, one_mul, applyTensorKernel, GradedSubspaceFamily.binaryBlockCopyTensor]
  rw [Fintype.sum_eq_single (fun _ => z b) fun x hx =>
    mul_eq_zero_of_right _ (if_neg fun h => hx (funext h.2))]
  simp only [Fintype.prod_ite_zero]
  aesop

theorem subset_growth_le_block_info {F : TensorValuation P} (hF : ψ.ExtendsTensorValuation F id id) (b : B) (pos : A → P) :
    F.g pos ≤ ψ.I b pos := by
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  rcases isEmpty_or_nonempty A with hA | ⟨⟨z14⟩⟩
  · rw [F.val_eq_zero_of_constant_placement (equalityTensor (A := Bool) (univ : Finset A)) pos isEmptyElim]
    exact entropyProfile_nonneg ψ _ _
  have he : equalityTensor (A := Bool) (univ : Finset A) =
      (GradedSubspaceFamily.binaryBlockCopyTensor b A).specializeParameters (fun _ _ => ()) fun _ _ => 1 := by
    funext x
    simp only [GradedSubspaceFamily.specializeParameters, prod_const_one, GradedSubspaceFamily.binaryBlockCopyTensor]
    rw [Fintype.sum_eq_single (Function.update (fun _ => false) b (x z14)) fun z hz => ?_]
    · grind [equalityTensor]
    grind
  exact (hF _ pos).symm.trans_le (by rw [he]
                                     exact val_specialize_parameters_le ψ _ pos _ _)


def projectiveExtension {E : V ⊕ Unit → Type} (y : ∀ v, E (.inl v)) (c : E (.inr ())) : ∀ p, E p
  | .inl v => y v
  | .inr () => c

/-- A unit-weight selector on the extra coordinate removes that coordinate from the weighted sum. -/
theorem sum_prod_with_fixed_extra_coordinate {R : Type} [CommSemiring R] {E : V ⊕ Unit → Type} [∀ p, Fintype (E p)]
    (L : ∀ p, E p → R) (c : E (.inr ())) (h1 : L (.inr ()) c = 1)
    (h0 : ∀ b, b ≠ c → L (.inr ()) b = 0) (H : (∀ p, E p) → R) :
    ∑ y : ∀ p, E p, (∏ p, L p (y p)) * H y =
      ∑ y : ∀ v, E (.inl v), (∏ v, L (.inl v) (y v)) * H (projectiveExtension y c) := by
  rw [← (Equiv.sumPiEquivProdPi E).symm.sum_comp, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun y => (Fintype.sum_eq_single (fun _ => c) fun z hz => ?_).trans ?_
  · obtain ⟨u, hu⟩ := Function.ne_iff.1 hz
    simp_all
  · rw [Fintype.prod_sum_type,
      show (Equiv.sumPiEquivProdPi E).symm (y, fun _ => c) = projectiveExtension y c from
        funext fun p => by aesop]
    simp [projectiveExtension, h1]

def flat (T : GradedSubspaceFamily B Z W V X) (x : ∀ p, projectiveFiberConstruction X (fun _ : Unit => (B → Z) × (B → W)) p) : ℚ :=
  T (x (.inr ())).1 (x (.inr ())).2 fun v => x (.inl v)

open Classical in
/-- Extends each coordinate matrix by an identity matrix on the single extra parameter coordinate. -/
def padPolynomialAction {Y : V → Type} (Λ : Type) (A : ∀ v, X v → Y v → Polynomial ℚ) :
    ∀ p, projectiveFiberConstruction X (fun _ : Unit => Λ) p → projectiveFiberConstruction Y (fun _ : Unit => Λ) p → Polynomial ℚ
  | .inl v => A v
  | .inr _ => fun a b => Polynomial.C (if b = a then 1 else 0)

theorem inducedRankedMorphism (hG : 0 < G) [Nonempty V] {Y : V → Type} [∀ v, Fintype (Y v)]
    {A : ∀ v, X v → Y v → Polynomial ℚ} {e : ℕ} {S : GradedSubspaceFamily B Z W V X} {T : GradedSubspaceFamily B Z W V Y}
    (h : ∀ z w, IsTensorDegeneration A e (S z w) (T z w)) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  obtain ⟨D, hD⟩ := IsTensorDegeneration.exists_power_sum_local_actions (padPolynomialAction ((B → Z) × (B → W)) A) e (.inl (Classical.arbitrary _))
  refine le_of_mul_le_add_log_linear D hG.le fun n => ?_
  obtain ⟨L, hFirstWitness, hL2⟩ := hD n
  have hL := fun j => hFirstWitness j (.inr ()) (by simp) (fun a b => if b = a then 1 else 0)
    fun _ _ => by simp [padPolynomialAction]
  let R := fun j z w => applyLocalMatrices (fun v => L j (.inl v)) (T.approx_tensor_pow n z w)
  have hR : S.approx_tensor_pow n = ∑ j, R j := by
    funext z w x
    simp 
    refine (congrFun (hL2 (flat S) (flat T) fun x i hi => by
      rw [sum_prod_with_fixed_extra_coordinate (fun p => padPolynomialAction _ A p (x p)) (x (.inr ())) (by simp [padPolynomialAction])
        (fun b hb => by grind [padPolynomialAction]) fun y => Polynomial.C (flat T y)]
      exact h (x (.inr ())).1 (x (.inr ())).2 (fun v => x (.inl v)) i hi) (projectiveExtension x fun i => (fun b => z b i, fun b => w b i))).trans ?_
    rw [Finset.sum_apply]
    refine Fintype.sum_congr _ _ fun j =>
      sum_prod_with_fixed_extra_coordinate (E := fun p => Fin n → projectiveFiberConstruction Y (fun _ : Unit => _) p) _
        (fun i => (fun b => z b i, fun b => w b i)) ?_ ?_ _
    · simp [hL j, projectiveExtension]
    · intro b hb
      simp [hL j]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  rw [← pow ψ S y n, ← pow ψ T y n, hR]
  by_cases h0 : ∑ j, R j = 0
  · rw [h0, ψ.zero]
    exact add_nonneg (entropyProfile_nonneg ψ _ _) (mul_nonneg hG.le (Real.log_natCast_nonneg _))
  · simpa using
      comparison_bound_of_compatibility ψ hG R y (fun j hj => ψ.res y ⟨fun v => L j (.inl v), fun _ _ _ => rfl⟩ hj) h0

variable {F : TensorValuation P}

/-- A pointwise tensor product with a nonzero ordinary tensor adds the ordinary tensor valuation. -/
theorem val_tensor_mul_ordinary_eq_add (hF : ψ.ExtendsTensorValuation F id id) {Y : V → Type} [∀ v, Fintype (Y v)] {T : GradedSubspaceFamily B Z W V X}
    (hT : T ≠ 0) {U : (∀ v, Y v) → ℚ} (hU : U ≠ 0) (y : V → P) :
    ψ.val (fun z w => tensorProductLocalFactorization (T z w) U : GradedSubspaceFamily B Z W V _) y = ψ.val T y + F.val (placeTensor U y) := by
  refine (int_image_eq_map_of_cast_smul ψ (T := T.tensorProductLocalFactorization (GradedSubspaceFamily.ofOrdinaryTensor B U)) (y := y) ?_ ?_).trans ?_
  · exact .coordinateSubstitution (Equiv.prodPUnit Z).symm (·, ()) (g := id) (fun v _ _ h => h v rfl)
      fun _ _ _ => rfl
  · exact .coordinateSubstitution (Equiv.prodPUnit Z) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl
  · rw [ψ.mul y hT (of_ordinary_tensor_ne_zero_iff.2 hU)]
    aesop

/-- Allows every label at one block and only zero at the other blocks. -/
def singleBlockLabels (m : ℕ) [NeZero m] (b b' : B) : Finset (Fin m) := if b' = b then univ else {0}

theorem single_block_labels_nonempty (m : ℕ) [NeZero m] (b b' : B) : (singleBlockLabels m b b').Nonempty := by
  unfold singleBlockLabels
  aesop

theorem val_single_block_step_eq (m : ℕ) [NeZero m] (b : B) (pos : A → P) :
    ψ.val (indexedStep (fun _ : A => b) (singleBlockLabels m b)) pos = ψ.I b pos * Real.log m := by
  rw [val_indexed_step_eq_sum_info ψ _ pos (single_block_labels_nonempty m b),
    Fintype.sum_eq_single b fun b' hb => by simp [singleBlockLabels, hb],
    singleBlockLabels, if_pos rfl, card_fin]
  congr 1
  exact le_antisymm (block_info_le_of_precomp ψ b pos Subtype.val) (block_info_le_of_precomp ψ b (fun a : {a // b = b} => pos a.1) (⟨·, rfl⟩))

/-- The information of a block after inserting a point obeys a finite logarithmic estimate against the original information and ordinary growth. -/
theorem block_info_insert_mul_log_le (hG : 0 < G) (hF : ψ.ExtendsTensorValuation F id id) [Nonempty A] (b : B) (pos : A → P)
    (q : P) (m : ℕ)
    [NeZero m] : ψ.I b (fun o : Option A => o.elim q pos) * Real.log m + F.g pos * Real.log m ≤
      ψ.I b pos * Real.log m +
        F.g (fun o : Option A => o.elim q pos) * Real.log (2 * Fintype.card A * m + 1 : ℕ) := by
  set yo := fun o : Option A => o.elim q pos
  set S := (univ : Finset A).map Function.Embedding.some
  have hq : none ∉ S := by aesop
  let T' : GradedSubspaceFamily B (Fin m) Unit (Option A) fun _ => Fin m :=
    fun z w x => indexedStep (fun _ : A => b) (singleBlockLabels m b) z w fun a => x (some a)
  have hT' : T' ≠ 0 := by
    obtain ⟨z, w, x, hx⟩ := parameter_tensor_ne_zero_iff.1 (indexed_step_ne_zero (fun _ : A => b) (single_block_labels_nonempty m b))
    exact parameter_tensor_ne_zero_iff.2 ⟨z, w, fun o => o.elim 0 x, hx⟩
  obtain ⟨L, e, -, hrel⟩ := exists_copy_label_degeneration m S (by aesop) none hq fun _ => id
  have h1 := inducedRankedMorphism ψ hG
    (fun z w => hrel (T' z w) fun x hx u hu v statusFlagWeight => by
      simp [T', indexedStep] at hx
      aesop) yo
  have h2 := parameter_val_mono_reduction ψ (y' := yo) (y := yo) (S := fun z w =>
      tensorProductLocalFactorization (indexedStep (fun _ : Option A => b) (singleBlockLabels m b) z w) (equalityTensor (A := Fin m) S))
    (.coordinateSubstitution (T := fun z w => copyLabelWithEquality S none (fun _ => id) (T' z w)) (.refl _) id
    (HasValuationEncoding.ultralimit_map_constant_family (h := id) (fun _ => rfl)
      fun o a => (a.1, if o = none then a.1 else a.2))
    fun z w hCoordinateOrNormIdentity => by
      have hS {p : Option A → Prop} : (∀ u ∈ S, p u) ↔ ∀ a, p (some a) := by aesop
      obtain ⟨z15⟩ := ‹Nonempty A›
      simp only [tensorProductLocalFactorization, copyLabelWithEquality, T', indexedStep, equalityTensor, hS, Option.forall, id, ← ite_and, reduceCtorEq]
      refine (ite_indicator_and_eq_mul ?_).symm
      exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h3, (h1 z15).symm.trans (h4 z15), h4⟩, h2⟩,
        fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨fun a => (h3 a).trans h2.symm, h4⟩, h1, h3⟩⟩)
  have h3 := parameter_val_mono_reduction ψ (y' := yo) (y := pos)
    (.coordinateSubstitution (S := T') (T := indexedStep (fun _ : A => b) (singleBlockLabels m b)) (.refl _) id
    (HasValuationEncoding.ultralimit_map_constant_family (h := some) (fun _ => rfl) fun _ => id)
    fun _ _ _ => rfl)
  rw [val_tensor_mul_ordinary_eq_add ψ hF hT' (equality_tensor_ne_zero _), F.val_equality_tensor_finset, Fintype.card_fin,
    show S.card = Fintype.card A by aesop,
    F.g_eq_of_range_eq (y' := yo) (by ext
                                      simp [S, Option.exists])] at h1
  rw [val_tensor_mul_ordinary_eq_add ψ hF (indexed_step_ne_zero _ (single_block_labels_nonempty m b)) (equality_tensor_ne_zero _),
    val_single_block_step_eq, F.val_equality_tensor_finset,
    Fintype.card_fin, F.g_eq_of_range_eq (y' := pos) (by aesop)] at h2
  rw [val_single_block_step_eq] at h3
  linarith

/-- Adding one site raises block information by at most the corresponding increase in ordinary growth. -/
theorem block_info_insert_le_growth_diff (hG : 0 < G) (hF : ψ.ExtendsTensorValuation F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) := by
  refine le_of_mul_le_mul_right (le_of_mul_le_add_const (C := F.g (fun o : Option A => o.elim q pos) *
    Real.log (2 * Fintype.card A + 1)) fun n => ?_) (Real.log_pos one_lt_two)
  have h := block_info_insert_mul_log_le ψ hG hF b pos q (2 ^ n)
  have hl : Real.log (2 * Fintype.card A * 2 ^ n + 1 : ℕ) ≤
      Real.log ((2 * Fintype.card A + 1) * 2 ^ n) :=
    Real.log_le_log (by positivity)
      (by push_cast
          nlinarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := n)])
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
  push_cast [Real.log_pow] at h hl
  nlinarith [mul_le_mul_of_nonneg_left hl (F.triple_valuation_exponent_nonneg (fun o : Option A => o.elim q pos))]

theorem move (hF : ψ.ExtendsTensorValuation F id id) [Nonempty M] (T : GradedSubspaceFamily B Z W V fun _ => M) (y : V → P)
    (v : V) (q : P) :
    ψ.val T (Function.update y v q) ≤ ψ.val T y + F.d (y v) q * Real.log (Fintype.card M) := by
  classical
  rcases eq_or_ne T 0 with rfl | hT
  · simp [ψ.zero]
    exact mul_nonneg (F.tensor_distance_nonneg _ _) (Real.log_natCast_nonneg _)
  obtain ⟨z16⟩ := ‹Nonempty M›
  let yo := fun o : Option V => o.elim q y
  let H z w a (x : Option V → M) := T z w (Function.update (fun u => x (some u)) v a)
  obtain ⟨EncodedSlotCoordinate, -, hBt⟩ := exists_binary_maps_move_selector (X := fun _ : Option V => M) (some v) none (by simp) z16
  have finite_alphabet_instance := parameter_val_mono_reduction ψ (y' := Function.update y v q) (y := yo) (S := T)
    (T := fun z w => siteIndexedTensor none (H z w)) (.coordinateSubstitution (.refl Z) id
    (g := fun x o => o.elim (x v, x v) fun u => (if u = v then z16 else x u, z16)) (fun o x x' h => by
      obtain _ | u := o
      · aesop
      aesop) fun z w x =>
    congrArg (T z w) (funext fun u => by grind))
  have alphabet_auxiliary_instance := parameter_val_mono_reduction ψ (.of_tensor_restriction (y := yo) (S := fun z w => siteIndexedTensor none (H z w))
    ⟨_, fun z w x => congrFun (hBt (H z w)) x⟩)
  rw [val_tensor_mul_ordinary_eq_add ψ hF (by
    obtain ⟨z, w, x, hx⟩ := parameter_tensor_ne_zero_iff.1 hT
    exact parameter_tensor_ne_zero_iff.2
      ⟨z, w, fun o => o.elim (z16, z16) fun u => (x u, x u), by simpa [H, siteIndexedTensor] using hx⟩) (equality_tensor_ne_zero _), F.equality_tensor_pair] at alphabet_auxiliary_instance
  exact finite_alphabet_instance.trans (alphabet_auxiliary_instance.trans (add_le_add (parameter_val_mono_reduction ψ (S := fun z w => siteIndexedTensor (some v) (H z w)) (.coordinateSubstitution (.refl Z) id
    (g := fun x => Function.update (fun u => (x (some u)).1) v (x (some v)).2) (fun u x x' h => by
      grind) fun _ _ _ => rfl) (T := T) (y' := yo) (y := y)) le_rfl))

theorem val_le_add_sum_log_card_mul_dist (hF : ψ.ExtendsTensorValuation F id id) [Nonempty M] (T : GradedSubspaceFamily B Z W V fun _ => M) (y y' : V → P) (s : Finset V) :
    ψ.val T (s.piecewise y' y) ≤ ψ.val T y + (∑ v ∈ s, F.d (y v) (y' v)) * Real.log (Fintype.card M) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [piecewise_insert, sum_insert ha]
    have := move ψ hF T (s.piecewise y' y) a (y' a)
    rw [piecewise_eq_of_notMem _ _ _ ha] at this
    linarith

/-- Moving the sites of a block raises its information by at most the sum of the displacement distances. -/
theorem block_info_le_add_total_dist (hF : ψ.ExtendsTensorValuation F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) := by
  have h2 := Real.log_pos one_lt_two
  unfold ParameterizedTensorValuation.I
  rw [div_le_iff₀ h2, add_mul, div_mul_cancel₀ _ h2.ne']
  simpa using val_le_add_sum_log_card_mul_dist ψ hF (GradedSubspaceFamily.binaryBlockCopyTensor b A) pos pos' univ

end Shukta.TensorValuations.ParameterizedTensorReduction
namespace Shukta.TensorValuations.ParameterizedTensorReduction

structure EquivariantRankedObject (P B : Type) : Type 1 where
  Z : Type
  W : Type
  V : Type
  X : V → Type
  [finZModEquiv : Fintype Z]
  [fintypeSecondParam : Fintype W]
  [vertexFintype : Fintype V]
  [vertexDecidableEq : DecidableEq V]
  [fiberFintype : ∀ v, Fintype (X v)]
  T : GradedSubspaceFamily B Z W V X
  y : V → P

attribute [instance] EquivariantRankedObject.finZModEquiv EquivariantRankedObject.fintypeSecondParam EquivariantRankedObject.vertexFintype EquivariantRankedObject.vertexDecidableEq EquivariantRankedObject.fiberFintype

set_option linter.unusedSectionVars false
variable {B P : Type} [Fintype B] [DecidableEq B]

theorem scalar_reduces_to_nonzero_scalar [Nonempty P] (c : ℚ) {c'} (h : c' ≠ 0) {y : Empty → P} :
    IsTensorReducible (scalarParameterTensor B c) y (scalarParameterTensor B c') y :=
  IsTensorReducible.reduces_of_equiv_and_local_kernel (fun _ => .refl _) (fun _ _ w => w) (fun _ _ _ => 1) (K := fun _ _ => c / c')
    (IsLocalAtSite.localExpansion (p := Classical.arbitrary P) fun _ _ _ _ _ _ => rfl) fun _ _ _ => by
  simp [scalarParameterTensor, GradedSubspaceFamily.ofOrdinaryTensor, applyTensorKernel, h]

namespace EquivariantRankedObject

instance : Mul (EquivariantRankedObject P B) :=
  ⟨fun S T => ⟨S.Z × T.Z, S.W × T.W, S.V ⊕ T.V, projectiveFiberConstruction S.X T.X, parameterTensorBox S.T T.T, Sum.elim S.y T.y⟩⟩

instance : One (EquivariantRankedObject P B) := ⟨⟨Unit, Unit, Empty, fun _ => Unit, scalarParameterTensor B 1, Empty.elim⟩⟩

abbrev reindexEquality (S : EquivariantRankedObject P B) (T : GradedSubspaceFamily B S.Z S.W S.V S.X) : EquivariantRankedObject P B := ⟨S.Z, S.W, S.V, S.X, T, S.y⟩

def Le (S T : EquivariantRankedObject P B) : Prop := IsTensorReducible S.T S.y T.T T.y

def size (S : EquivariantRankedObject P B) : ℕ := Fintype.card ((B → S.Z) × (B → S.W) × ∀ v, S.X v)

variable {S T U : EquivariantRankedObject P B}

theorem Le.trans (h : S.Le T) (h' : T.Le U) : S.Le U := IsTensorReducible.trans h h'
variable (U) in
theorem Le.ranked_reduction_mul_left (h : S.Le T) : (U * S).Le (U * T) := IsTensorReducible.reduces_tensor_box_left h
variable (U) in
theorem Le.mul_right_preserves_separation_bound (h : S.Le T) : (S * U).Le (T * U) := IsTensorReducible.reduces_tensor_box_right h

theorem one_le_of_nonzero_evaluation [Nonempty P] (h : S.T ≠ 0) : Le 1 S := by
  obtain ⟨z, w, x, hx⟩ := parameter_tensor_ne_zero_iff.1 h
  exact (scalar_reduces_to_nonzero_scalar 1 hx).trans (scalar_entry_reduces_to_tensor _ _ _ z w x)

variable (S T U)

theorem ranked_mul_swap_reduces : (S * T).Le (T * S) := IsTensorReducible.reduces_tensor_box_swap
theorem ranked_mul_assoc_reduces : (S * T * U).Le (S * (T * U)) :=
  IsTensorReducible.coordinateSubstitution (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
    (g := fun a => exists_tensor_power_slice_ge (fun v => a (.inl (.inl v)))
      (exists_tensor_power_slice_ge (fun v => a (.inl (.inr v))) fun v => a (.inr v)))
    (fun v a a' H => by
      rcases v with v | v | v
      exacts [H (.inl (.inl v)) rfl, H (.inl (.inr v)) rfl, H (.inr v) rfl])
    fun _ _ _ => mul_assoc ..

theorem ranked_mul_assoc_reverse_reduces : (S * (T * U)).Le (S * T * U) :=
  (ranked_mul_swap_reduces S _).trans <| (ranked_mul_assoc_reduces T U S).trans <| (ranked_mul_swap_reduces T _).trans <|
    (ranked_mul_assoc_reduces U S T).trans (ranked_mul_swap_reduces U _)

theorem ranked_mul_left_swap_reduces : (S * (T * U)).Le (T * (S * U)) :=
  (ranked_mul_assoc_reverse_reduces S T U).trans <| ((ranked_mul_swap_reduces S T).mul_right_preserves_separation_bound U).trans (ranked_mul_assoc_reduces T S U)

theorem ranked_mul_one_reduces : (S * 1).Le S :=
  IsTensorReducible.coordinateSubstitution (Equiv.prodPUnit _) Prod.fst (g := fun a v => a (.inl v))
    (fun v _ _ H => H (.inl v) rfl)
    fun _ _ _ => mul_one _

theorem ranked_reduces_to_mul_one : S.Le (S * 1) :=
  IsTensorReducible.coordinateSubstitution (Equiv.prodPUnit _).symm (·, ()) (g := fun a => exists_tensor_power_slice_ge a fun _ => ())
    (fun v _ _ H => by rcases v with v | v
                       exacts [H v rfl, v.elim]) fun _ _ _ => (mul_one _).symm

theorem ranked_one_mul_reduces : (1 * S).Le S := (ranked_mul_swap_reduces 1 S).trans (ranked_mul_one_reduces S)
theorem ranked_reduces_to_one_mul : S.Le (1 * S) := (ranked_reduces_to_mul_one S).trans (ranked_mul_swap_reduces S 1)

theorem ranked_indicator_reduces_to_one [Nonempty P] (i c) : (S.reindexEquality (indicatorTensor i c)).Le 1 :=
  (indicator_tensor_reduces_to_scalar i c S.y Empty.elim).trans (scalar_reduces_to_nonzero_scalar c one_ne_zero)

end EquivariantRankedObject
open EquivariantRankedObject

/-- A nonnegative real function that is monotone for ranked tensor reduction and subadditive on tensors over common data. -/
structure IsRankedTensorGauge (f : EquivariantRankedObject P B → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ f S
  mono : ∀ S T, S.Le T → f S ≤ f T
  add : ∀ (S : EquivariantRankedObject P B) (T T' : GradedSubspaceFamily B S.Z S.W S.V S.X),
    f (S.reindexEquality (T + T')) ≤ f (S.reindexEquality T) + f (S.reindexEquality T')

theorem IsRankedTensorGauge.congr {f} (h : IsRankedTensorGauge f) {S T : EquivariantRankedObject P B} (h1 : S.Le T) (h2 : T.Le S) :
    f S = f T := le_antisymm (h.2 _ _ h1) (h.2 _ _ h2)

/-- The ranked tensor gauges form a closed cone with a size-controlled bound in terms of the unit evaluation. -/
theorem is_cone_ranked_tensor_gauges [Nonempty P] :
    TensorRestrictionTheory.Cone (fun S : EquivariantRankedObject P B => (S.size + 1 : ℝ)) {f | IsRankedTensorGauge f} where
  closed := isClosed_of_closure_subset fun f hf =>
    ⟨fun S => (isClosed_le continuous_const (continuous_apply S)).closure_subset_iff.2
        (fun g (hg : IsRankedTensorGauge g) => hg.1 S) hf,
      fun S T h => (isClosed_le (continuous_apply S) (continuous_apply T)).closure_subset_iff.2
        (fun g (hg : IsRankedTensorGauge g) => hg.2 S T h) hf,
      fun S T T' => (isClosed_le (α := ℝ) (by fun_prop) (by fun_prop)).closure_subset_iff.2
        (fun g (hg : IsRankedTensorGauge g) => hg.3 S T T') hf⟩
  add f (hf : IsRankedTensorGauge f) g (hg : IsRankedTensorGauge g) := ⟨fun S => add_nonneg (hf.nonneg S) (hg.nonneg S),
    fun S T h => add_le_add (hf.mono S T h) (hg.mono S T h),
    fun S T T' => (add_le_add (hf.add S T T') (hg.add S T T')).trans_eq (add_add_add_comm ..)⟩
  smul f (hf : IsRankedTensorGauge f) a ha := ⟨fun S => mul_nonneg ha (hf.nonneg S),
    fun S T h => mul_le_mul_of_nonneg_left (hf.mono S T h) ha,
    fun S T T' => (mul_le_mul_of_nonneg_left (hf.add S T T') ha).trans_eq (mul_add ..)⟩
  tr f (hf : IsRankedTensorGauge f) S := ⟨fun _ => hf.nonneg _, fun _ _ h => hf.mono _ _ (h.ranked_reduction_mul_left S),
    fun U T T' => by
      have := hf.3 (S * U) (parameterTensorBox S.T T) (parameterTensorBox S.T T')
      rwa [← show parameterTensorBox S.T (T + T') = parameterTensorBox S.T T + parameterTensorBox S.T T' by
        ext
        simp [parameterTensorBox, subspaceTensorBox, mul_add]] at this⟩
  comm f (hf : IsRankedTensorGauge f) S T U := hf.congr (ranked_mul_left_swap_reduces ..) (ranked_mul_left_swap_reduces ..)
  one f (hf : IsRankedTensorGauge f) S := hf.congr (ranked_mul_one_reduces S) (ranked_reduces_to_mul_one S)
  pointwise_bound f (h : IsRankedTensorGauge f) S := ⟨h.1 S, by
    classical
    have key (s : Finset ((B → S.Z) × (B → S.W) × ∀ v, S.X v)) (c : _ → ℚ) :
        f (S.reindexEquality (∑ i ∈ s, indicatorTensor i (c i))) ≤ (s.card + 1) * f 1 := by
      induction s using Finset.induction_on with
      | empty => simpa using h.2 (S.reindexEquality 0) 1 IsTensorReducible.inducedConstruction
      | insert a s ha ih =>
        rw [sum_insert ha, card_insert_of_notMem ha]
        push_cast
        linarith [h.3 S (indicatorTensor a (c a)) (∑ i ∈ s, indicatorTensor i (c i)), h.2 _ _ (ranked_indicator_reduces_to_one S a (c a))]
    have := key univ fun i => S.T i.1 i.2.1 i.2.2
    rwa [← eq_sum_indicator_tensors S.T, card_univ] at this⟩

/-- A normalized multiplicative ranked tensor gauge gives a parameterized valuation through its scaled logarithm. -/
theorem exists_val_of_multiplicative_gauge [Nonempty P] {G} (hG : 0 < G) {g} (h : IsRankedTensorGauge g)
    (h1 : g 1 = 1) (hm : ∀ S U, g (S * U) = g S * g U) :
    ∃ ψ : ParameterizedTensorValuation P B G, ∀ S : EquivariantRankedObject P B, S.T ≠ 0 → ψ.val S.T S.y = G * Real.log (g S) := by
  classical
  have h1' : ∀ S, S.T ≠ 0 → 1 ≤ g S := fun S hS => h1 ▸ h.2 _ _ (one_le_of_nonzero_evaluation hS)
  obtain ⟨v, hv⟩ : ∃ v : EquivariantRankedObject P B → ℝ, ∀ S, v S = if S.T = 0 then 0 else G * Real.log (g S) :=
    ⟨_, fun _ => rfl⟩
  have vS : ∀ S, S.T ≠ 0 → v S = G * Real.log (g S) := by simp_all
  have mono : ∀ S T, S.Le T → S.T ≠ 0 → v S ≤ v T := fun S T hST hS => by
    rw [vS S hS, vS T (hST.target_ne_zero hS)]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (one_pos.trans_le (h1' S hS)) (h.2 _ _ hST)) hG.le
  have hMC : ∀ S U R : EquivariantRankedObject P B, R.Le (S * U) → (S * U).Le R → S.T ≠ 0 → U.T ≠ 0 →
      v R = v S + v U := fun S U R h2 h3 hS hU => by
    rw [vS R (h3.target_ne_zero (parameter_tensor_box_ne_zero hS hU)), vS S hS, vS U hU, h.congr h2 h3, hm,
      Real.log_mul (one_pos.trans_le (h1' S hS)).ne' (one_pos.trans_le (h1' U hU)).ne', mul_add]
  have ex : ∀ S, S.T ≠ 0 → Real.exp (v S / G) = g S := fun S hS => by
    rw [vS S hS, mul_div_cancel_left₀ _ hG.ne', Real.exp_log (one_pos.trans_le (h1' S hS))]
  refine ⟨⟨fun T y => v ⟨_, _, _, _, T, y⟩, fun _ => by simp_all,
    fun _ hST hS => mono _ _ (IsTensorReducible.of_tensor_restriction hST) hS,
    fun _ hST hS => mono _ _ (IsTensorReducible.ultralimit_of_raw_step_eq hST) hS,
    fun y hS hT => hMC _ _ _ (tensor_mul_reduces_to_box _ _ y) (tensor_box_reduces_to_mul _ _ y) hS hT,
    fun f T y hT => le_antisymm (mono _ _ (push_reduces_to_original f T y) ((reduces_to_push f T y).target_ne_zero hT)) (mono _ _ (reduces_to_push f T y) hT),
    ?_, ?_⟩, vS⟩
  · intro V X _ _ _ T y hy
    rw [hv]
    split_ifs with h0
    · rfl
    obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := (isEmpty_or_nonempty V).elim
      (fun _ => ⟨Classical.arbitrary P, isEmptyElim⟩) fun ⟨z17⟩ => ⟨y z17, (hy · z17)⟩
    rw [le_antisymm ((h.2 ⟨_, _, _, _, GradedSubspaceFamily.ofOrdinaryTensor B T, y⟩ 1 (IsTensorReducible.reduces_of_equiv_and_local_kernel (fun _ => .refl _)
      (fun _ _ w => w) (fun _ _ _ => 1) (K := fun a _ => T a)
      (IsLocalAtSite.localExpansion (p := p) fun a a' _ _ ha _ => congrArg T (funext fun v => ha v (hp v)))
      fun _ _ x => show T x = _ * ∑ _ : (∀ v : Empty, Unit), T x * 1 by
        simp)).trans_eq h1) (h1' _ h0), Real.log_one, mul_zero]
  · intro Z W V X _ _ _ _ _ S T y hS hT hST
    rw [ex _ hST, ex _ hS, ex _ hT]
    exact h.3 ⟨_, _, _, _, S, y⟩ S T

end Shukta.TensorValuations.ParameterizedTensorReduction
namespace Shukta.TensorValuations.ParameterizedTensorReduction
set_option linter.unusedSectionVars false
variable {B P Z W V V' : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)]
variable {P₀ J : Type} [Fintype J]

def exists_source_of_active_row (p₀ : P₀) (y : V → P₀ ⊕ J) (v : V) : P₀ := (y v).elim id fun _ => p₀

/-- Contracting fiber-local coefficients gives a reduction from the original ordinary tensor to its base-coordinate contraction. -/
theorem contract_added_fibers_reduces (p₀ : P₀) {y : V → P₀ ⊕ J} {φ} (z45 : DependsOnAddedFibers y φ)
    (S : (∀ v, X v) → ℚ) :
    IsTensorReducible (GradedSubspaceFamily.ofOrdinaryTensor B (contractAddedFibers y φ S)) (Sum.inl ∘ exists_source_of_active_row p₀ y) (GradedSubspaceFamily.ofOrdinaryTensor B S) y := by
  classical
  rw [show contractAddedFibers y φ S = applyTensorKernel (fun x x' => (∏ v, if (y v).isLeft → x' v = x v then 1 else 0) * ∏ j, φ j x') S by
    funext x
    simp only [contractAddedFibers, applyTensorKernel, prod_ite_zero, prod_const_one, forall_const]
    simp]
  refine IsTensorReducible.reduces_apply_local_kernel (Loc.mul (Loc.finiteProduct univ fun v _ =>
    IsLocalAtSite.localExpansion (p := y v) fun a a' b b' ha hb => ?_) (Loc.finiteProduct univ fun j _ =>
    IsLocalAtSite.localExpansion (p := .inr j) fun _ _ b b' _ => z45 j b b'))
  rcases statusFlagWeight : y v with p | j
  · simp [ha v (by simp [exists_source_of_active_row, statusFlagWeight]), hb v rfl]
  simp

/-- A nonzero ordinary reduction into the base space is bounded by the valuation of some specialized and contracted tensor. -/
theorem exists_specialization_val_ge_reduction (F : TensorValuation P₀) (p₀ : P₀) {R : (∀ v, X' v) → ℚ} {y' : V' → P₀} {T : GradedSubspaceFamily B Z W V X}
    {y : V → P₀ ⊕ J} (h : IsTensorReducible (GradedSubspaceFamily.ofOrdinaryTensor B R) (Sum.inl ∘ y') T y) (h0 : R ≠ 0) :
    ∃ u θ φ, DependsOnAddedFibers y φ ∧ contractAddedFibers y φ (T.specializeParameters u θ) ≠ 0 ∧
      F.val (placeTensor R y') ≤ F.val (placeTensor (contractAddedFibers y φ (T.specializeParameters u θ)) (exists_source_of_active_row p₀ y)) := by
  obtain ⟨f, κ, c, K, hK, hR⟩ := h.resolve_left (of_ordinary_tensor_ne_zero_iff.2 h0)
  have hR' := congr_fun₂ hR 1 1
  simp only [GradedSubspaceFamily.ofOrdinaryTensor, applyFiberKernel, parameter_step_to_unit_eq_specialize] at hR'
  subst hR'
  obtain ⟨z18, ha⟩ := Function.ne_iff.1 h0
  obtain ⟨z19, -⟩ := exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨φ, K', z20, hK', hConstructionComparison⟩ : ∃ φ K', DependsOnAddedFibers y φ ∧ Loc y' (exists_source_of_active_row p₀ y) K' ∧ ∀ S, applyTensorKernel K S = applyTensorKernel K' (contractAddedFibers y φ S) := by
    classical
    obtain ⟨s, k, scalarExtensionGaloisAction, hk, hK'⟩ := hK.exists_kernel_factors_over_superset (univ.image Sum.inr)
    refine ⟨fun j => k (.inr j) z18, fun a b => (∏ p ∈ s.toLeft, k (.inl p) a b) *
      if ∀ v, (y v).isRight → b v = z19 v then 1 else 0, fun j b b' => hk _ z18 z18 b b' fun _ _ => rfl,
      Loc.mul (Loc.finiteProduct _ fun p _ => IsLocalAtSite.localExpansion (p := p) fun a a' b b' ha hb =>
        hk _ a a' b b' (fun u hu => ha u (Sum.inl_injective hu)) fun v statusFlagWeight => hb v (by simp [exists_source_of_active_row, statusFlagWeight]))
      (IsLocalAtSite.localExpansion (p := p₀) fun a a' b b' _ hb => if_congr (forall_congr' fun v =>
        imp_congr_right fun statusFlagWeight => by
          obtain ⟨j, hj⟩ := Sum.isRight_iff.1 statusFlagWeight; rw [hb v (by simp [exists_source_of_active_row, hj])]) rfl rfl),
      fun S => funext fun a => ?_⟩
    simp only [applyTensorKernel, contractAddedFibers, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x' _ => ?_
    obtain ⟨z21, z22⟩ : ∃ z21 : ∀ v, X v, ∀ v, z21 v = if (y v).isLeft then x' v else z19 v :=
      ⟨_, fun _ => rfl⟩
    rw [Fintype.sum_eq_single z21 fun b hb => ?_]
    · have hc : ∀ v, (y v).isLeft → x' v = z21 v := by simp_all
      rw [if_pos hc, if_pos (fun v statusFlagWeight => by
        simp [z22, Sum.not_isLeft.2 statusFlagWeight]), hK' s subset_rfl, prod_sum_eq_prod_toLeft_mul_prod_toRight,
        eq_univ_of_forall fun j => mem_toRight.2 (scalarExtensionGaloisAction (by simp))]
      simp only [fun p => hk (.inl p) a a z21 x' (fun _ _ => rfl) fun v statusFlagWeight => by simp_all,
        fun j => hk (.inr j) z18 a x' x' (fun u hu => by simp_all) fun _ _ => rfl]
      ring
    grind
  rw [hConstructionComparison] at h0 ⊢
  exact ⟨_, _, φ, z20, fun h => h0 (by rw [h, apply_kernel_zero]), val_apply_local_kernel_le F hK' _⟩

/-- Contracting added fibers on the right of a tensor box factors out the ordinary left tensor. -/
theorem contract_added_fibers_tensor_box {leftTensorPositions : V' → P₀} {y : V → P₀ ⊕ J} {φ}
    (z46 : DependsOnAddedFibers (Sum.elim (Sum.inl ∘ leftTensorPositions) y) φ) (z47 : ∀ v, X' v) (U : (∀ v, X' v) → ℚ)
    (S : (∀ v, X v) → ℚ) : contractAddedFibers (Sum.elim (Sum.inl ∘ leftTensorPositions) y) φ (subspaceTensorBox U S) =
      subspaceTensorBox U (contractAddedFibers y (fun j x => φ j (exists_tensor_power_slice_ge z47 x)) S) := by
  funext x
  simp [contractAddedFibers, subspaceTensorBox]
  rw [sum_over_sum_inputs, Fintype.sum_eq_single (fun v => x (.inl v)) fun a ha => ?_, mul_sum]
  · refine sum_congr rfl fun b _ => ?_
    have z25 : ∀ j, φ j (exists_tensor_power_slice_ge (fun v => x (.inl v)) b) = φ j (exists_tensor_power_slice_ge z47 b) := by aesop
    split_ifs with z26 z27 z27
    · simp [sum_tensor_input_inl, z25]
      ring
    · simp_all
    · simp_all
    simp
  · exact sum_eq_zero fun b _ => if_neg fun h => ha (funext fun v => h (.inl v) rfl)

theorem val_ordinary_tensor_box_eq_add (F : TensorValuation P) {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0)
    (y : V → P) (y' : V' → P) :
    F.val (placeTensor (subspaceTensorBox S T) (Sum.elim y y')) = F.val (placeTensor S y) + F.val (placeTensor T y') :=
  F.val_product_disjoint_vertices (W := projectiveFiberConstruction X X') S T hS hT (fun _ => .refl _) (fun _ => .refl _) _

/-- An ordinary tensor reducible from a box with an ordinary left factor has a reduced right factor controlling the remaining value. -/
theorem exists_reduced_factor_of_box (F : TensorValuation P₀) (p₀ : P₀) {E : Type} {Y : E → Type} [Fintype E] [DecidableEq E]
    [∀ v, Fintype (Y v)] {R : (∀ v, Y v) → ℚ} {yR : E → P₀} {U : (∀ v, X' v) → ℚ} {leftTensorPositions : V' → P₀}
    {T : GradedSubspaceFamily B Z W V X} {y : V → P₀ ⊕ J}
    (h : IsTensorReducible (GradedSubspaceFamily.ofOrdinaryTensor B R) (Sum.inl ∘ yR) (parameterTensorBox (GradedSubspaceFamily.ofOrdinaryTensor B U) T) (Sum.elim (Sum.inl ∘ leftTensorPositions) y))
    (h0 : R ≠ 0) :
    ∃ R' : (∀ v, X v) → ℚ, R' ≠ 0 ∧ IsTensorReducible (GradedSubspaceFamily.ofOrdinaryTensor B R') (Sum.inl ∘ exists_source_of_active_row p₀ y) T y ∧
      F.val (placeTensor R yR) ≤ F.val (placeTensor U leftTensorPositions) + F.val (placeTensor R' (exists_source_of_active_row p₀ y)) := by
  have h1 := h.trans (IsTensorReducible.coordinateSubstitution (T := fun z w => subspaceTensorBox U (T z w)) (Equiv.punitProd Z) Prod.snd
    (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)
  obtain ⟨z, w, x, hx⟩ := parameter_tensor_ne_zero_iff.1 (h1.target_ne_zero (of_ordinary_tensor_ne_zero_iff.2 h0))
  obtain ⟨u, θ, φ, z28, hE, hle⟩ := exists_specialization_val_ge_reduction F p₀ h1 h0
  rw [show GradedSubspaceFamily.specializeParameters (fun z w => subspaceTensorBox U (T z w)) u θ = subspaceTensorBox U (T.specializeParameters u θ) by
    funext x
    simp only [GradedSubspaceFamily.specializeParameters, subspaceTensorBox, mul_sum, mul_left_comm],
    contract_added_fibers_tensor_box z28 (fun v => x (.inl v))] at hE hle
  have hR : contractAddedFibers y _ (T.specializeParameters u θ) ≠ 0 :=
    fun h => hE (by rw [h]
                    funext
                    simp [subspaceTensorBox])
  refine ⟨_, hR, (contract_added_fibers_reduces p₀ (fun j a b hab => z28 j _ _ fun
    | .inl _, _ => rfl | .inr v, hp => hab v hp) _).trans (IsTensorReducible.specializeParameters u θ), ?_⟩
  rw [← val_ordinary_tensor_box_eq_add F (by rintro rfl
                                             simp [subspaceTensorBox] at hx) hR]
  convert hle using 3
  aesop

end Shukta.TensorValuations.ParameterizedTensorReduction
namespace Shukta.TensorValuations.ParameterizedTensorReduction
set_option linter.unusedSectionVars false
variable {B P₀ J : Type} [Fintype B] [DecidableEq B] [Fintype J] {G : ℝ}
open EquivariantRankedObject

def pairCopyEmbed (R : HasInjectiveSlotPlacement P₀) : EquivariantRankedObject (P₀ ⊕ J) B :=
  ⟨Unit, Unit, R.V, R.X, GradedSubspaceFamily.ofOrdinaryTensor B R.T, Sum.inl ∘ R.y⟩

structure IsAdmissibleWeightFamily (F : TensorValuation P₀) (𝒲 : Set (EquivariantRankedObject (P₀ ⊕ J) B × ℝ)) : Prop where
  one : ∃ w ∈ 𝒲, w.1.T ≠ 0 ∧ w.2 ≤ 0
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, ∃ w'' ∈ 𝒲, (w.1 * w'.1).Le w''.1 ∧ w''.2 ≤ w.2 + w'.2
  bound : ∀ w ∈ 𝒲, ∀ R : HasInjectiveSlotPlacement P₀, R.T ≠ 0 → (pairCopyEmbed R).Le w.1 → F.val R ≤ w.2

def heightMonomial (F : TensorValuation P₀) (G : ℝ) (𝒲 : Set (EquivariantRankedObject (P₀ ⊕ J) B × ℝ)) (U : EquivariantRankedObject (P₀ ⊕ J) B) : ℝ :=
  sSup {r | ∃ R : HasInjectiveSlotPlacement P₀, ∃ w ∈ 𝒲, R.T ≠ 0 ∧ (pairCopyEmbed R).Le (U * w.1) ∧
    r = Real.exp (F.val R / G) * Real.exp (-w.2 / G)}

theorem eq_of_ordinary_tensor_unit_apply {V X} (T : GradedSubspaceFamily B Unit Unit V X) :
    T = GradedSubspaceFamily.ofOrdinaryTensor B (T default default) :=
  rfl

theorem parameter_tensor_box_sum_left {Z W V Z' W' V' ι X X'} (s : Finset ι)
    (T : ι → GradedSubspaceFamily B Z W V X) (U : GradedSubspaceFamily B Z' W' V' X') :
    parameterTensorBox (∑ i ∈ s, T i) U = ∑ i ∈ s, parameterTensorBox (T i) U := by
  ext
  simp [parameterTensorBox, subspaceTensorBox, sum_mul]

variable {F : TensorValuation P₀} {𝒲 : Set (EquivariantRankedObject (P₀ ⊕ J) B × ℝ)} (p₀ : P₀) (hRequiredSideCondition : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G) (hAdmissibleTensorConstraints : IsAdmissibleWeightFamily F 𝒲)

theorem extension_gauge_nonneg (U) : 0 ≤ heightMonomial F G 𝒲 U :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, h⟩ => h ▸ by positivity

theorem extension_gauge_le_of_uniform_bound {U a} (ha : 0 ≤ a) (h : ∀ R : HasInjectiveSlotPlacement P₀, ∀ w ∈ 𝒲, R.T ≠ 0 →
    (pairCopyEmbed R).Le (U * w.1) → Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ a) :
    heightMonomial F G 𝒲 U ≤ a :=
  Real.sSup_le (by aesop) ha

include p₀ hRequiredSideCondition hG hAdmissibleTensorConstraints

theorem exists_sl2_rep_base_change : ∃ ψ : ParameterizedTensorValuation (P₀ ⊕ J) B G, ψ.ExtendsTensorValuation F id Sum.inl ∧ ∀ w ∈ 𝒲, w.1.T ≠ 0 →
    ψ.val w.1.T w.1.y ≤ w.2 := by
  haveI : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  have D (U) (R : HasInjectiveSlotPlacement P₀) {w} (hw : w ∈ 𝒲) (h0 : R.T ≠ 0) (H : (pairCopyEmbed R).Le (U * w.1)) :
      Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ heightMonomial F G 𝒲 U := by
    refine le_csSup ?_ ⟨R, w, hw, h0, H, rfl⟩
    use Real.exp (Real.log U.size)
    rintro _ ⟨R, w, hw, h0, H, rfl⟩
    have H' : IsTensorReducible (GradedSubspaceFamily.ofOrdinaryTensor B R.T) (Sum.inl ∘ R.y) (parameterTensorBox U.T w.1.T) (Sum.elim U.y w.1.y) := H
    rw [eq_sum_indicator_tensors U.T, parameter_tensor_box_sum_left] at H'
    obtain ⟨R', hR, hR'⟩ := H'.split_dyadic_sum_by_exponent _
    have hs : R.T = ∑ i, R' i default default := by
      simpa [GradedSubspaceFamily.ofOrdinaryTensor] using congrFun (congrFun hR default) default
    have key := F.comparison_bound_of_compatibility (fun i => R' i default default) R.y (s := w.2) (fun i hi =>
        hAdmissibleTensorConstraints.bound w hw _ hi
          ((show (pairCopyEmbed (placeTensor (R' i default default) R.y)).Le (U.reindexEquality (indicatorTensor i _) * w.1) from hR' i).trans
          (((U.ranked_indicator_reduces_to_one i _).mul_right_preserves_separation_bound _).trans (ranked_one_mul_reduces _)))) (hs ▸ h0)
    rw [← hs] at key
    rw [← Real.exp_add, Real.exp_le_exp, ← add_div, div_le_iff₀ hRequiredSideCondition]
    change F.val R ≤ w.2 + F.g R.y * Real.log U.size at key
    linarith [mul_le_mul_of_nonneg_right (hG _ R.y) (Real.log_natCast_nonneg U.size)]
  have hm : IsRankedTensorGauge (heightMonomial F G 𝒲) := ⟨extension_gauge_nonneg, fun S T h => extension_gauge_le_of_uniform_bound (extension_gauge_nonneg _) fun R w hw h0 H =>
    D _ R hw h0 (H.trans (h.mul_right_preserves_separation_bound w.1)), fun S T T' => extension_gauge_le_of_uniform_bound (add_nonneg (extension_gauge_nonneg _) (extension_gauge_nonneg _)) fun R w hw h0 H => by
    have H' : IsTensorReducible (GradedSubspaceFamily.ofOrdinaryTensor B R.T) (Sum.inl ∘ R.y) (parameterTensorBox T w.1.T + parameterTensorBox T' w.1.T)
        (Sum.elim S.y w.1.y) := by rw [← show parameterTensorBox (T + T') w.1.T = parameterTensorBox T w.1.T + parameterTensorBox T' w.1.T by ext
                                                                                                                                              simp [parameterTensorBox, subspaceTensorBox, add_mul]]
                                   simpa
    obtain ⟨z29, z30, hR, z31, z32⟩ := H'.exists_reduction_add_decomposition
    rw [eq_of_ordinary_tensor_unit_apply z29] at z31
    rw [eq_of_ordinary_tensor_unit_apply z30] at z32
    have hs : R.T = z29 default default + z30 default default :=
      congrFun (congrFun hR default) default
    rcases eq_or_ne (z29 default default) 0 with z33 | z33
    · rw [z33, zero_add] at hs
      rw [← hs] at z32
      exact (D (S.reindexEquality T') R hw h0 z32).trans
        (le_add_of_nonneg_left (extension_gauge_nonneg _))
    rcases eq_or_ne (z30 default default) 0 with z34 | z34
    · rw [z34, add_zero] at hs
      rw [← hs] at z31
      exact (D (S.reindexEquality T) R hw h0 z31).trans
        (le_add_of_nonneg_right (extension_gauge_nonneg _))
    have h := F.exp_val_add_le_add_exp_val _ _ R.y (hG _ R.y) hRequiredSideCondition z33 z34
    rw [← hs] at h
    exact (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)).trans
      ((add_mul ..).le.trans (add_le_add (D (S.reindexEquality T) (placeTensor _ R.y) hw z33 z31)
      (D (S.reindexEquality T') (placeTensor _ R.y) hw z34 z32)))⟩
  obtain ⟨g, ⟨hg, hR⟩, g1, hMeasurableWitness⟩ := (is_cone_ranked_tensor_gauges.restrictToDigitInterval {r |
      (∃ A, r = (1, pairCopyEmbed A, Real.exp (F.val A / G), 1) ∨ A.T ≠ 0 ∧ r = (Real.exp (F.val A / G), 1, 1, pairCopyEmbed A)) ∨
      ∃ w ∈ 𝒲, r = (1, w.1, Real.exp (w.2 / G), 1)}).invariantPart (f := heightMonomial F G 𝒲) ⟨hm, by
    rintro r (⟨A, rfl | ⟨hA, rfl⟩⟩ | ⟨w, hw, rfl⟩) U <;>
      simp only [one_mul, hm.congr (ranked_one_mul_reduces _) (ranked_reduces_to_one_mul _)]
    · exact extension_gauge_le_of_uniform_bound (mul_nonneg (Real.exp_nonneg _) (extension_gauge_nonneg _)) fun R w hw h0 H => by
            obtain ⟨R', hReindexedWeightCondition, hR', hle⟩ := exists_reduced_factor_of_box F p₀ (H.trans (ranked_mul_assoc_reduces ..)) h0
            have e := Real.exp_le_exp.2 (div_le_div_of_nonneg_right hle hRequiredSideCondition.le)
            rw [add_div, Real.exp_add] at e
            exact (mul_le_mul_of_nonneg_right e (Real.exp_nonneg _)).trans ((mul_assoc ..).le.trans
              (mul_le_mul_of_nonneg_left (D _ _ hw hReindexedWeightCondition hR') (Real.exp_nonneg _)))
    · rw [← le_div_iff₀' (Real.exp_pos _)]
      refine extension_gauge_le_of_uniform_bound (div_nonneg (extension_gauge_nonneg _) (Real.exp_nonneg _)) fun R w hw h0 H => ?_
      rw [le_div_iff₀' (Real.exp_pos _)]
      have hEmbeddedBoxReduction : (pairCopyEmbed (placeTensor (subspaceTensorBox A.T R.T) (Sum.elim A.y R.y))).Le (pairCopyEmbed A * pairCopyEmbed R : EquivariantRankedObject (P₀ ⊕ J) B) :=
        IsTensorReducible.coordinateSubstitution (Equiv.punitProd _).symm (fun _ => ((), ())) (g := id)
          (fun v _ _ h => h v (by cases v <;> rfl)) fun _ _ _ => rfl
      have h := D (pairCopyEmbed A * U) _ hw (tensor_box_ne_zero hA h0)
        (hEmbeddedBoxReduction.trans ((H.ranked_reduction_mul_left _).trans (ranked_mul_assoc_reverse_reduces ..)))
      rwa [val_ordinary_tensor_box_eq_add F hA h0, add_div, Real.exp_add, mul_assoc] at h
    · exact extension_gauge_le_of_uniform_bound (mul_nonneg (Real.exp_nonneg _) (extension_gauge_nonneg _)) fun R w' hw' h0 H => by
            obtain ⟨w'', hw'', hle, h2⟩ := hAdmissibleTensorConstraints.mul w hw w' hw'
            refine le_trans ?_ (mul_le_mul_of_nonneg_left (D _ R hw'' h0
              (((H.trans (ranked_mul_assoc_reduces ..)).trans (ranked_mul_left_swap_reduces ..)).trans (hle.ranked_reduction_mul_left U))) (Real.exp_nonneg _))
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, ← add_div, ← add_div, ← add_div, div_le_div_iff_of_pos_right hRequiredSideCondition]
            linarith⟩ (by
    refine le_antisymm (extension_gauge_le_of_uniform_bound zero_le_one fun R w hw h0 H => ?_) ?_
    · rw [← Real.exp_add, Real.exp_le_one_iff, ← add_div, div_le_iff₀ hRequiredSideCondition, zero_mul]
      linarith [hAdmissibleTensorConstraints.bound w hw R h0 (H.trans (ranked_one_mul_reduces _))]
    obtain ⟨w, hw, h0, h2⟩ := hAdmissibleTensorConstraints.one
    let R := placeTensor (fun _ : (∀ _ : Empty, Unit) => (1 : ℚ)) (Empty.elim : Empty → P₀)
    exact (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (div_nonneg (F.entropyProfile_nonneg _) hRequiredSideCondition.le))
      (Real.one_le_exp (div_nonneg (by linarith) hRequiredSideCondition.le))).trans
      (D _ R hw (fun h => one_ne_zero (congrFun h fun e => e.elim))
        ((show (pairCopyEmbed R).Le 1 from scalar_entry_reduces_to_tensor (scalarParameterTensor B 1) Empty.elim _ default default
        fun e => e.elim).trans ((one_le_of_nonzero_evaluation h0).trans (ranked_reduces_to_one_mul w.1)))))
  obtain ⟨ψ, z35⟩ := exists_val_of_multiplicative_gauge hRequiredSideCondition hg g1 hMeasurableWitness
  refine ⟨ψ, fun T y => ?_, fun w hw hT => ?_⟩
  · rcases eq_or_ne T 0 with rfl | hT
    · rw [of_ordinary_tensor_zero, ψ.zero, F.zero]
    have hUniformUpperOrConvexity := hR _ (Or.inl ⟨placeTensor T y, .inl rfl⟩) 1
    have hlo := hR _ (Or.inl ⟨placeTensor T y, .inr ⟨hT, rfl⟩⟩) 1
    simp [hMeasurableWitness, g1, mul_one] at hUniformUpperOrConvexity hlo
    refine (z35 (pairCopyEmbed (placeTensor T y)) (of_ordinary_tensor_ne_zero_iff.2 hT)).trans ?_
    rw [le_antisymm hUniformUpperOrConvexity hlo, Real.log_exp, mul_div_cancel₀ _ hRequiredSideCondition.ne']
    rfl
  · have h := hR _ (Or.inr ⟨w, hw, rfl⟩) 1
    simp [hMeasurableWitness, g1, one_mul] at h
    rwa [z35 w.1 hT, ← le_div_iff₀' hRequiredSideCondition, Real.log_le_iff_le_exp
      (zero_lt_one.trans_le (g1 ▸ hg.mono _ _ (one_le_of_nonzero_evaluation hT)))]

end Shukta.TensorValuations.ParameterizedTensorReduction
namespace Shukta.TensorValuations.ParameterizedTensorReduction
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A]

theorem tensor_pow_box_reduces_to_pow_add (T : GradedSubspaceFamily B Z W V X) (y : V → P) (n m : ℕ) :
    IsTensorReducible (parameterTensorBox (T.approx_tensor_pow n) (T.approx_tensor_pow m)) (Sum.elim y y) (T.approx_tensor_pow (n + m)) y :=
  (tensor_box_reduces_to_mul _ _ y).trans <| .coordinateSubstitution (Fin.appendEquiv n m) (Fin.appendEquiv n m)
    (g := fun a v => Fin.append (a v).1 (a v).2) (fun v a a' H => by simp_all)
    fun z w x => by
      simp [GradedSubspaceFamily.tensorProductLocalFactorization, Shukta.tensorProductLocalFactorization, GradedSubspaceFamily.approx_tensor_pow, Fin.prod_univ_add]

theorem reduces_to_tensor_pow_one (T : GradedSubspaceFamily B Z W V X) (y : V → P) : IsTensorReducible T y (T.approx_tensor_pow 1) y :=
  .coordinateSubstitution (Equiv.funUnique (Fin 1) Z).symm (fun w _ => w) (g := fun a v _ => a v)
    (fun v a a' H => by simp_all) fun z w x => by simp [GradedSubspaceFamily.approx_tensor_pow]

theorem tensor_power_ne_zero {T : GradedSubspaceFamily B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.approx_tensor_pow n ≠ 0 := by
  obtain ⟨z, w, x, hx⟩ := parameter_tensor_ne_zero_iff.1 h0
  exact parameter_tensor_ne_zero_iff.2 ⟨fun b _ => z b, fun b _ => w b, fun v _ => x v,
    by simp_all [GradedSubspaceFamily.approx_tensor_pow]⟩

variable {P₀ : Type} {F : TensorValuation P₀} (hRequiredSideCondition : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G)
include hRequiredSideCondition hG

/-- Uniform bounds on contracted tensor power specializations give an extending valuation on the enlarged space with the stated tensor bound. -/
theorem exists_val_of_contraction_bounds {J : Type} [Fintype J] (p₀ : P₀) {T : GradedSubspaceFamily B Z W V X} (h0 : T ≠ 0)
    (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → DependsOnAddedFibers y φ → contractAddedFibers y φ ((T.approx_tensor_pow n).specializeParameters u θ) ≠ 0 →
      F.val (placeTensor (contractAddedFibers y φ ((T.approx_tensor_pow n).specializeParameters u θ)) (exists_source_of_active_row p₀ y)) ≤ n * s) :
    ∃ ψ : ParameterizedTensorValuation (P₀ ⊕ J) B G, ψ.ExtendsTensorValuation F id Sum.inl ∧ ψ.val T y ≤ s := by
  have hB : IsAdmissibleWeightFamily F (Set.range fun n : ℕ => (⟨_, _, _, _, T.approx_tensor_pow n, y⟩, n * s)) := by
    refine ⟨⟨_, ⟨0, rfl⟩, tensor_power_ne_zero h0 0, by simp⟩, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
      exact ⟨_, ⟨n + m, rfl⟩, tensor_pow_box_reduces_to_pow_add T y n m, by grind⟩
    · rintro _ ⟨n, rfl⟩ R hR hle
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have h1 : IsTensorReducible (T.approx_tensor_pow 0) y (scalarParameterTensor B 1) Empty.elim :=
          .coordinateSubstitution (Equiv.ofUnique _ _) (fun _ => ()) (g := fun _ e => e.elim)
            (fun v => v.elim) fun _ _ _ => rfl
        obtain ⟨u, θ, φ, -, -, hR'⟩ := exists_specialization_val_ge_reduction F p₀ (IsTensorReducible.trans hle h1) hR
        exact hR'.trans ((F.val_eq_zero_of_constant_placement _ _ fun u => u.elim).le.trans (by simp))
      · obtain ⟨u, θ, φ, z36, hSideCondition, hR'⟩ := exists_specialization_val_ge_reduction F p₀ hle hR
        exact hR'.trans (h n u θ φ hn z36 hSideCondition)
  obtain ⟨ψ, z37, hb⟩ := exists_sl2_rep_base_change p₀ hRequiredSideCondition hG hB
  exact ⟨ψ, z37, (parameter_val_mono_reduction ψ (reduces_to_tensor_pow_one T y)).trans (by simpa using hb _ ⟨1, rfl⟩ (tensor_power_ne_zero h0 1))⟩

omit hRequiredSideCondition hG in
theorem contract_no_added_fibers (y : V → P₀) (φ : Empty → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    contractAddedFibers (Sum.inl ∘ y) φ S = S := by
  funext x
  rw [contractAddedFibers, Fintype.sum_eq_single x fun x' hx' => if_neg fun H => hx' (funext fun v => H v rfl),
    if_pos fun _ _ => rfl]
  simp

/-- Uniform bounds on power specializations yield an extending valuation with the prescribed tensor value and block information bounds. -/
theorem exists_val_of_specialization_bounds [Nonempty V] {T : GradedSubspaceFamily B Z W V X} (h0 : T ≠ 0) (y : V → P₀)
    (node : A → B) (pos : A → P₀) (s : ℝ) (r : B → ℝ)
    (h : ∀ n : ℕ, HasTensorSpecializationUpperBound F (T.approx_tensor_pow n) y node pos (n * s) r) :
    ∃ ψ : ParameterizedTensorValuation P₀ B G, ψ.ExtendsTensorValuation F id id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b := by
  have p₀ := y (Classical.arbitrary V)
  have hSideCondition n (M : Type) [Fintype M] (allowedLabels : B → Finset M) (hM : ∀ b, (allowedLabels b).Nonempty) :=
    (tensor_box_indexed_step_reduces _ _ _ (Sum.elim y pos)).target_ne_zero
      (parameter_tensor_box_ne_zero (tensor_power_ne_zero h0 n) (indexed_step_ne_zero node hM))
  have hB : IsAdmissibleWeightFamily (J := Empty) F {w | ∃ (n : ℕ) (M : Type) (_ : Fintype M)
    (allowedLabels : B → Finset M), (∀ b, (allowedLabels b).Nonempty) ∧ w = (⟨_, _, _, _, (T.approx_tensor_pow n).attachIndexedLabels node allowedLabels,
      Sum.elim (Sum.inl ∘ y) (Sum.inl ∘ pos)⟩, n * s + ∑ b, r b * Real.log (allowedLabels b).card)} := by
    refine ⟨⟨_, ⟨0, Unit, inferInstance, fun _ => univ, fun _ => univ_nonempty, rfl⟩,
      hSideCondition 0 Unit _ fun _ => univ_nonempty, by simp⟩, ?_, ?_⟩
    · rintro _ ⟨n, M, _, allowedLabels, hM, rfl⟩ _ ⟨m, M', _, comparisonLabels, hM', rfl⟩
      refine ⟨_, ⟨n + m, M × M', inferInstance, fun b => allowedLabels b ×ˢ comparisonLabels b,
        fun b => (hM b).product (hM' b), rfl⟩, ?_, le_of_eq ?_⟩
      · refine (((attach_labels_reduces_to_box _ node allowedLabels _).reduces_tensor_box_right.trans
          (attach_labels_reduces_to_box _ node comparisonLabels _).reduces_tensor_box_left).trans
          (IsTensorReducible.coordinateSubstitution (.prodProdProdComm ..) (Equiv.prodProdProdComm ..)
            (g := fun x => exists_tensor_power_slice_ge (exists_tensor_power_slice_ge (fun v => x (.inl (.inl v))) fun v => x (.inr (.inl v)))
              (exists_tensor_power_slice_ge (fun a => x (.inl (.inr a))) fun a => x (.inr (.inr a)))) (fun p x x' H => ?_)
            fun z w x => ?_)).trans ((tensor_pow_box_reduces_to_pow_add T _ n m).reduces_tensor_box_right.trans
            ((((tensor_box_reduces_to_mul _ _ _).trans (indexed_step_product_reduction_equiv node _ allowedLabels comparisonLabels).2).reduces_tensor_box_left).trans
              (tensor_box_indexed_step_reduces _ node _ _)))
        · bound
        · simp [parameterTensorBox, subspaceTensorBox, sum_tensor_input_inl, sum_tensor_input_inr]
          ring
      simp [Real.log_mul, (hM _).ne_empty, (hM' _).ne_empty, mul_add, sum_add_distrib] <;> ring
    · rintro _ ⟨n, M, _, allowedLabels, hM, rfl⟩ R hR hle
      rw [← Sum.comp_elim] at hle
      obtain ⟨u, θ, φ, -, hne', hR'⟩ := exists_specialization_val_ge_reduction F p₀ hle hR
      rw [contract_no_added_fibers] at hne' hR'
      exact hR'.trans (h n M allowedLabels u θ hne')
  obtain ⟨ψ, z38, hb⟩ := exists_sl2_rep_base_change p₀ hRequiredSideCondition hG hB
  have key (n : ℕ) (M : Type) [Fintype M] (allowedLabels : B → Finset M) (hM : ∀ b, (allowedLabels b).Nonempty) :=
    (val_attach_labels_eq_add_info ψ (tensor_power_ne_zero h0 n) _ node _ allowedLabels hM).symm.trans_le
      (hb _ ⟨n, M, inferInstance, allowedLabels, hM, rfl⟩ (hSideCondition n M allowedLabels hM))
  refine ⟨ψ.pullbackTensorValuation Sum.inl, z38, ?_, fun b => ?_⟩
  · have := key 1 Unit (fun _ => univ) fun _ => univ_nonempty
    rw [pow ψ] at this
    simpa
  · have := key 0 Bool (binaryBlockLabels b) fun b' => by by_cases hb : b' = b <;> simp [binaryBlockLabels, hb]
    rw [Fintype.sum_eq_single b fun b' hb' => by simp [binaryBlockLabels, hb'], Fintype.sum_eq_single b fun b' hb' => by simp [binaryBlockLabels, hb']] at this
    simp [binaryBlockLabels, pow ψ] at this
    first | exact this | exact le_of_mul_le_mul_right this (Real.log_pos one_lt_two)

end Shukta.TensorValuations.ParameterizedTensorReduction
namespace Shukta.TensorValuations.TransportSpecializationBounds

/-- A lower bound on the first leg weight and a sufficient common weight absorb the interpolation error into the weighted leg lengths. -/
theorem weighted_interp_error_le_legs {α β L t δ ρ a M c lam η : ℝ} (z48 : 0 ≤ α) (z49 : 0 ≤ β) (hL : 0 < L)
    (hs : L ≤ α + β) (hPositiveOrNonneg : 0 ≤ t) (ht : t * (α + β) = α) (hρ : 0 < ρ)
    (z50 : δ ^ 2 ≤ (1 - t) * α ^ 2 + t * β ^ 2 - t * (1 - t) * L ^ 2) (ha : M + c / L - η ≤ a)
    (hc : 0 ≤ c) (z51 : 0 ≤ η) (hConstructionWitness : 0 ≤ lam) (hM : η + lam * (L / (4 * ρ) + 1 / 2) ≤ M) :
    M * L + t * c - (η * L + lam * ρ) + lam * δ ≤ α * a + β * M := by
  have htc : t * c ≤ α * (c / L) := by
    have h : t * L * (c / L) ≤ α * (c / L) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    rwa [mul_assoc, mul_div_cancel₀ _ hL.ne'] at h
  have hI : δ ≤ ρ + (L / (4 * ρ) + 1 / 2) * (α + β - L) := by
    clear ha hM htc
    obtain ⟨k, rfl⟩ : ∃ k, L = 4 * ρ * k := ⟨L / (4 * ρ), by field_simp⟩
    rw [mul_div_cancel_left₀ _ (by positivity)]
    have hIndexPos : 0 ≤ k := by nlinarith
    have z39 : 0 ≤ α + β - 4 * ρ * k := by linarith
    have h1 : (1 - t) * α ^ 2 + t * β ^ 2 - t * (1 - t) * (4 * ρ * k) ^ 2
        = t * (1 - t) * ((α + β) ^ 2 - (4 * ρ * k) ^ 2) := by
      nlinarith
    have h2 := mul_le_mul_of_nonneg_right
      (show t * (1 - t) ≤ 1 / 4 by nlinarith [sq_nonneg (2 * t - 1)])
      (show 0 ≤ (α + β) ^ 2 - (4 * ρ * k) ^ 2 by nlinarith)
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    nlinarith [mul_nonneg hρ.le z39,
      mul_nonneg (mul_nonneg hIndexPos (by linarith : (0 : ℝ) ≤ k + 1)) (sq_nonneg (α + β - 4 * ρ * k))]
  nlinarith

theorem exists_common_covering_system {P : Type} (F : TensorValuation P) (k w x : P) (pt : Set.Icc (0 : ℝ) 1 → P)
    {L ρ a M c lam η : ℝ} (hL : 0 < L) (hkx : F.d k x = L)
    (hPointwiseRewrite : ∀ t, F.d k (pt t) = t * L ∧ F.d (pt t) x = (1 - t) * L) (hρ : 0 < ρ)
    (ha : M + c / L - η ≤ a) (hc : 0 ≤ c) (hη : 0 ≤ η) (hConstructionWitness : 0 ≤ lam)
    (hM : η + lam * (L / (4 * ρ) + 1 / 2) ≤ M) :
    ∃ t : Set.Icc (0 : ℝ) 1,
      M * L + t * c - (η * L + lam * ρ) + lam * F.d w (pt t) ≤ F.d k w * a + F.d w x * M := by
  have hs := hkx ▸ F.valuation_dist_triangle k w x
  have hr : F.d k w / (F.d k w + F.d w x) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (F.tensor_distance_nonneg k w) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [F.tensor_distance_nonneg w x])⟩
  obtain ⟨h1, h2⟩ := hPointwiseRewrite ⟨_, hr⟩
  have hGeodesicComparison := F.selectedCard (x := k) (v := x) (c := pt ⟨_, hr⟩) hr (by simp_all) (by simp_all) w
  rw [F.tensor_distance_comm x w, hkx] at hGeodesicComparison
  refine ⟨⟨_, hr⟩, ?_⟩
  rw [F.tensor_distance_comm w (pt _)]
  exact weighted_interp_error_le_legs (F.tensor_distance_nonneg k w) (F.tensor_distance_nonneg w x) hL hs hr.1 (div_mul_cancel₀ _ (by linarith))
    hρ hGeodesicComparison ha hc hη hConstructionWitness hM

/-- Every nonnegative shift of a sufficiently large natural logarithm has a natural logarithm within the given tolerance below it. -/
theorem eventually_exists_log_in_shift_window {η : ℝ} (hη : 0 < η) : ∀ᶠ m : ℕ in atTop, ∀ s : ℝ, 0 ≤ s → ∃ d : ℕ, 0 < d ∧
    Real.log m + s - η ≤ Real.log d ∧ Real.log d ≤ Real.log m + s := by
  open Real in
  have hq : 0 < 1 - Real.exp (-η) := by simp_all
  filter_upwards [eventually_ge_atTop (max 1 ⌈1 / (1 - Real.exp (-η))⌉₊)] with m hm s hs
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (le_max_left _ _).trans hm
  have hThresholdBelowBudget : 1 ≤ (m : ℝ) * (1 - Real.exp (-η)) := by
    rw [← div_le_iff₀ hq]
    simp_all
  have hAuxiliaryNumericEstimate := Real.one_le_exp hs
  have hy : 1 ≤ (m : ℝ) * Real.exp s := by nlinarith
  have log_node_abs_le_sq : log m + s = log ((m : ℝ) * Real.exp s) := by
    rw [log_mul (by positivity) (Real.exp_pos s).ne', log_exp]
  refine ⟨_, Nat.floor_pos.2 hy, ?_, log_node_abs_le_sq ▸ log_le_log (by exact_mod_cast Nat.floor_pos.2 hy) (Nat.floor_le (by linarith))⟩
  calc log m + s - η = log ((m : ℝ) * Real.exp s * Real.exp (-η)) := by
        rw [log_mul (by positivity) (Real.exp_pos _).ne', ← log_node_abs_le_sq, log_exp]
        ring
    _ ≤ _ := log_le_log (by positivity) (by
        nlinarith [Nat.lt_floor_add_one ((m : ℝ) * Real.exp s)])

end Shukta.TensorValuations.TransportSpecializationBounds
end
end
end

section
@[expose] public section

open Finset
namespace Shukta.TensorValuations.FiniteWordCombinatorics

variable {K A B : Type*} [Fintype K] [Fintype A] [DecidableEq A] {k : ℕ}

/-- Every letter occurs with the same multiplicity, specified by the scaled length parameter. -/
def IsBalancedWord (k : ℕ) (ω : K → A) : Prop := ∀ a, #{i | ω i = a} * Fintype.card A = k

theorem IsBalancedWord.precomp_index_perm {ω : K → A} (h : IsBalancedWord k ω) (σ : Equiv.Perm K) :
    IsBalancedWord k fun i => ω (σ i) := by
  intro a
  rw [← h a, card_equiv (s := {i | ω (σ i) = a}) σ (t := {i | ω i = a}) (by simp)]

theorem IsBalancedWord.postcomp_alphabet_perm {ω : K → A} (h : IsBalancedWord k ω) (τ : Equiv.Perm A) :
    IsBalancedWord k fun i => τ (ω i) := by
  intro a
  simpa only [Equiv.apply_eq_iff_eq_symm_apply] using h (τ.symm a)

theorem IsBalancedWord.exists_finitary_perm_agrees_on_prefix {ω ω' : K → A} (h : IsBalancedWord k ω) (h' : IsBalancedWord k ω') :
    ∃ σ : Equiv.Perm K, ∀ i, ω (σ i) = ω' i := by
  have hc a :=
    Nat.eq_of_mul_eq_mul_right (Fintype.card_pos_iff.2 ⟨a⟩) ((h' a).trans (h a).symm)
  exact ⟨Equiv.ofFiberEquiv (f := ω') (g := ω) fun a =>
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype, hc]), Equiv.ofFiberEquiv_map _⟩

/-- A finite index set whose cardinality is divisible by the alphabet size admits a balanced word. -/
theorem exists_balanced_word_of_card_mul {m : ℕ} (hk : Fintype.card K = m * Fintype.card A) :
    ∃ ω : K → A, IsBalancedWord (Fintype.card K) ω := by
  obtain ⟨e⟩ := Fintype.card_eq.1 (by simp_all : Fintype.card K = Fintype.card (Fin m × A))
  refine ⟨fun i => (e i).2, fun a => ?_⟩
  rw [card_equiv (s := {i | (e i).2 = a}) e (t := univ ×ˢ {a})
      (fun i => by grind),
    card_product, card_univ, Fintype.card_fin, card_singleton, mul_one, hk]

/-- Summing over a balanced word gives the alphabet sum multiplied by its common multiplicity. -/
theorem IsBalancedWord.sum_over_balanced_word {R : Type*} [CommSemiring R] {ω : K → A} (h : IsBalancedWord k ω) (f : A → R) :
    (∑ i, f (ω i)) * Fintype.card A = k * ∑ a, f a := by
  rw [← sum_fiberwise univ ω fun i => f (ω i), Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_card_nsmul (b := f a) fun i hi => congrArg f (mem_filter.1 hi).2, nsmul_eq_mul, ← h a]
  grind

theorem IsBalancedWord.map [Nonempty A] [Fintype B] [DecidableEq B] {ω : K → A} (h : IsBalancedWord k ω)
    {r : A → B}
    (hr : IsBalancedWord (Fintype.card A) r) : IsBalancedWord k fun i => r (ω i) := by
  intro b
  have e := h.sum_over_balanced_word fun a => if r a = b then (1 : ℕ) else 0
  simp at e
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := A))
  rw [mul_right_comm, e, mul_assoc, hr b]

theorem balanced_of_equal_fiber_cards {r : K → A} (h : ∀ a a', #{i | r i = a} = #{i | r i = a'}) :
    IsBalancedWord (Fintype.card K) r := by
  intro a
  have hK := card_eq_sum_card_fiberwise (f := r) (s := univ) (t := univ) (by simp)
  rw [card_univ] at hK
  rw [hK, sum_congr rfl fun a' _ => (h a a').symm, sum_const, card_univ, smul_eq_mul, mul_comm]

/-- Restriction between finite coordinate products has fibers of equal size. -/
theorem balanced_coordinate_restriction {N : Type*} [DecidableEq N] {I J : Finset N} (h : I ⊆ J) (X : N → Type*)
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] :
    IsBalancedWord (Fintype.card ((n : J) → X n)) fun (b : (n : J) → X n) (n : I) => b ⟨n, h n.2⟩ := by
  refine balanced_of_equal_fiber_cards fun a a' => ?_
  let g (c : (n : I) → X n) (b : (n : J) → X n) (n : J) : X n :=
    if hn : (n : N) ∈ I then c ⟨n, hn⟩ else b n
  refine card_nbij' (g a') (g a) ?_ ?_ ?_ ?_ <;> intro b hb <;> simp only [mem_coe, mem_filter,
    mem_univ, true_and] at hb ⊢ <;> subst hb <;> funext n <;> by_cases hn : (n : N) ∈ I <;> simp_all [g]

end Shukta.TensorValuations.FiniteWordCombinatorics
end
end

section
@[expose] public section

open Finset
open scoped Nat BigOperators
namespace Shukta.TensorValuations.FiniteWordCombinatorics

variable {K A B : Type*} [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A] [DecidableEq B]
  {k m : ℕ}

instance : DecidablePred (IsBalancedWord k : (K → A) → Prop) := fun _ => Fintype.decidableForallFintype

def supportSubspaceClass (K A : Type*) [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A] (k : ℕ) :
    Finset (K → A) :=
  {ω | IsBalancedWord k ω}

theorem mem_word_class_iff_balanced {ω : K → A} : ω ∈ supportSubspaceClass K A k ↔ IsBalancedWord k ω := by
  simp [supportSubspaceClass]

open Real Stirling in
theorem log_factorial_le_stirling_upper (hm : m ≠ 0) : log m ! ≤ m * log m - m + (1 + log m) := by
  have e : m - 1 + 1 = m := by omega
  have h1 : stirlingSeq m ≤ stirlingSeq 1 := by
    simpa [e] using stirlingSeq'_antitone (Nat.zero_le (m - 1))
  have hm0 : (0 : ℝ) < m := by positivity
  have h2 := log_le_log (by simpa [e] using stirlingSeq'_pos (m - 1)) h1
  rw [log_stirlingSeq_formula, stirlingSeq_one, log_div (x := Real.exp 1)
    (by positivity) (by positivity), log_sqrt (by norm_num),
    log_mul (by norm_num) hm0.ne', log_div hm0.ne' (by positivity), log_exp] at h2
  linarith [log_natCast_nonneg m]

theorem factorial_le_balanced_word_count (hk : Fintype.card K = m * Fintype.card A) :
    (Fintype.card K)! ≤ m ! ^ Fintype.card A * #(supportSubspaceClass K A (Fintype.card K)) := by
  obtain ⟨ω, hω⟩ := exists_balanced_word_of_card_mul hk
  have hFiberCardOrComparison (a : A) : Fintype.card {i // ω i = a} = m := by
    rw [Fintype.card_subtype]
    exact Nat.eq_of_mul_eq_mul_right (Fintype.card_pos_iff.2 ⟨a⟩) (hk ▸ hω a)
  rw [← Fintype.card_perm, ← card_univ]
  refine card_le_mul_card_image_of_maps_to (f := fun g i => ω (g i))
    (fun g _ => mem_word_class_iff_balanced.2 (hω.precomp_index_perm g)) _ fun ω' hFiberCondition => le_of_eq ?_
  obtain ⟨σ, z40⟩ := hω.exists_finitary_perm_agrees_on_prefix (mem_word_class_iff_balanced.1 hFiberCondition)
  rw [← Fintype.card_subtype, ← (by simp [DomMulAct.stabilizer_card ω, hFiberCardOrComparison] :
    Fintype.card {g : Equiv.Perm K // ω ∘ g = ω} = m ! ^ Fintype.card A)]
  refine Fintype.card_congr ((Equiv.mulRight σ⁻¹).subtypeEquiv fun g => ?_)
  simp only [funext_iff, Function.comp_apply, ← z40]
  exact ⟨fun h j => by simpa using h (σ⁻¹ j), fun h i => by simpa using h (σ i)⟩

/-- The log image size of a balanced word class differs from the scaled image entropy by at most a logarithmic error. -/
theorem log_balanced_image_entropy_error [Nonempty A] (hm : m ≠ 0) (hk : Fintype.card K = m * Fintype.card A)
    (c : A → B) :
    |Real.log #((supportSubspaceClass K A (Fintype.card K)).image (c ∘ ·)) -
      Fintype.card K * 𝔼 a, -Real.log (dens {b | c b = c a} : ℝ)| ≤
        Fintype.card A * (1 + Real.log m) := by
  open Real in
  have hA : (0 : ℝ) < Fintype.card A := by positivity
  obtain ⟨ω, hω⟩ := exists_balanced_word_of_card_mul hk
  have hn : (supportSubspaceClass K A _).Nonempty := ⟨ω, mem_word_class_iff_balanced.2 hω⟩
  have hlow : Fintype.card K * log (Fintype.card A) - Fintype.card A * (1 + log m) ≤
      log #(supportSubspaceClass K A (Fintype.card K)) := by
    have h1 := log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 (factorial_le_balanced_word_count hk))
    push_cast at h1
    rw [log_mul (by positivity) (by positivity), log_pow] at h1
    have hScaleProductBound : (Fintype.card K : ℝ) = m * Fintype.card A := by simp_all
    have h2 := Stirling.le_log_factorial_stirling (n := Fintype.card K)
      (by simp_all)
    have h4 : 0 ≤ log (Fintype.card K) := log_natCast_nonneg _
    rw [hScaleProductBound, log_mul (Nat.cast_ne_zero.2 hm) hA.ne'] at h2 h4
    have h3 := mul_le_mul_of_nonneg_left (log_factorial_le_stirling_upper hm) hA.le
    have h5 : 0 ≤ log (2 * π) := log_nonneg (by linarith [pi_gt_three])
    rw [hScaleProductBound]
    linarith
  have hF : ∀ l ∈ (supportSubspaceClass K A (Fintype.card K)).image (c ∘ ·), #{η : K → A | c ∘ η = l} = ∏ i, #{b | c b = c (ω i)} :=
    forall_mem_image.2 fun ω' h => by
    obtain ⟨σ, z41⟩ := hω.exists_finitary_perm_agrees_on_prefix (mem_word_class_iff_balanced.1 h)
    rw [show ({η : K → A | c ∘ η = c ∘ ω'} : Finset _) =
      Fintype.piFinset fun i => {b | c b = c (ω' i)} by ext
                                                        simp [funext_iff], Fintype.card_piFinset]
    simp_rw [← z41]
    exact Equiv.prod_comp σ fun i => #{b | c b = c (ω i)}
  have hW : #(supportSubspaceClass K A (Fintype.card K)) ≤ (∏ i, #{b | c b = c (ω i)}) * #((supportSubspaceClass K A (Fintype.card K)).image (c ∘ ·)) :=
    card_le_mul_card_image _ _ fun l hl => (card_le_card (filter_subset_filter _ (subset_univ _))).trans_eq (hF l hl)
  have hS : (∏ i, #{b | c b = c (ω i)}) * #((supportSubspaceClass K A (Fintype.card K)).image (c ∘ ·)) ≤
      Fintype.card A ^ Fintype.card K := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const, ← sum_congr rfl hF, ← Fintype.card_fun, ← card_univ (α := K → A),
      card_eq_sum_card_image (c ∘ ·)]
    exact sum_le_sum_of_subset (image_subset_image (subset_univ _))
  have hP : log (∏ i, #{b | c b = c (ω i)} : ℕ) =
      Fintype.card K * (log (Fintype.card A) - 𝔼 a, -log (dens {b | c b = c a} : ℝ)) := by
    have hpos (a : A) : (0 : ℝ) < #{b | c b = c a} := by exact_mod_cast card_pos.2 ⟨a, by simp⟩
    have hs := hω.sum_over_balanced_word fun a => log (#{b | c b = c a} : ℝ)
    rw [Nat.cast_prod, log_prod fun i _ => (hpos _).ne']
    simp only [Fintype.expect_eq_sum_div_card, nnratCast_dens, log_div (hpos _).ne' hA.ne', neg_sub, sum_sub_distrib,
      sum_const, card_univ, nsmul_eq_mul]
    grind
  have hs0 := (hn.image (c ∘ ·)).card_pos
  have hNonnegOrNonzero := Nat.pos_of_mul_pos_right (hn.card_pos.trans_le hW)
  have h1 := log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 hW)
  have h2 := log_le_log (Nat.cast_pos.2 (Nat.mul_pos hNonnegOrNonzero hs0)) (Nat.cast_le (α := ℝ).2 hS)
  rw [Nat.cast_mul, log_mul (Nat.cast_ne_zero.2 hNonnegOrNonzero.ne') (Nat.cast_ne_zero.2 hs0.ne')] at h1 h2
  rw [Nat.cast_pow, log_pow] at h2
  grind

end Shukta.TensorValuations.FiniteWordCombinatorics
end
end

section
@[expose] public section

open Finset
namespace Shukta.TensorValuations.FiniteWordCombinatorics

variable {X X' Z Z' G : Type*} [DecidableEq Z] [DecidableEq Z']

private theorem card_image_le_of_fiber_refinement [Nonempty X] {s : Finset X} {f : X → Z} {f' : X → Z'}
    (h : ∀ a b, f' a = f' b → f a = f b) : #(s.image f) ≤ #(s.image f') :=
  card_le_card_of_surjOn (f ∘ Function.invFunOn f' s) <| by
    simp 
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨f' a, ⟨a, ha, rfl⟩, h _ a (Function.invFunOn_eq ⟨a, ha, rfl⟩)⟩

variable [Fintype X] [Group G] [MulAction G X]

/-- The fibers of a map define an equivalence relation preserved by the group action. -/
def HasInvariantFibers (G : Type*) [Group G] [MulAction G X] (L : X → Z) : Prop :=
  ∀ (g : G) ω ω', L (g • ω) = L (g • ω') ↔ L ω = L ω'

def leadingFiber (L L' : X → Z) (z : Z) : Finset Z := image L {ω | L' ω = z}

theorem card_image_eq_sum_refinement_fibers {L L' : X → Z} (h : ∀ ω ω', L ω = L ω' → L' ω = L' ω') :
    #(univ.image L) = ∑ z ∈ univ.image L', #(leadingFiber L L' z) := by
  rw [← card_biUnion]
  · congr 1
    ext x
    simp only [leadingFiber, mem_image, mem_biUnion, mem_univ, true_and]
    aesop
  · intro z _ z' _ hz
    simp only [leadingFiber, disjoint_left, mem_image, mem_filter, mem_univ]
    grind

variable [MulAction.IsPretransitive G X] [Nonempty X]

/-- A transitive invariant quotient admits a complementary labeling with a cardinality bound and joint separation. -/
theorem exists_fiber_complement {L L' : X → Z} (hL : HasInvariantFibers G L) (hL' : HasInvariantFibers G L')
    (h : ∀ ω ω', L ω = L ω' → L' ω = L' ω') :
    ∃ (n : ℕ) (f : X → Fin n), #(univ.image L) = n * #(univ.image L') ∧
      ∀ ω ω', L ω = L ω' ↔ L' ω = L' ω' ∧ f ω = f ω' := by
  inhabit X
  have hn ω : #(leadingFiber L L' (L' ω)) = #(leadingFiber L L' (L' default)) := by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G default ω
    classical
    have : ({η | L' η = L' (g • default)} : Finset X) = image (g • ·) {η | L' η = L' default} := by
      ext η
      simp 
      exact ⟨fun e => ⟨g⁻¹ • η, by rwa [← hL' g, smul_inv_smul], smul_inv_smul g η⟩, fun ⟨η, e, h⟩ => h ▸ (hL' g η default).2 e⟩
    unfold leadingFiber
    rw [this, image_image]
    exact (card_image_le_of_fiber_refinement fun a b => (hL g a b).2).antisymm
      (card_image_le_of_fiber_refinement fun a b => (hL g a b).1)
  have mem ω ω' (e : L' ω = L' ω') : L ω ∈ (leadingFiber L L' (L' ω')).toList :=
    mem_toList.2 (mem_image_of_mem L (by simp_all))
  refine ⟨_, fun ω => ⟨(leadingFiber L L' (L' ω)).toList.idxOf (L ω),
    (List.idxOf_lt_length_of_mem (mem ω ω rfl)).trans_eq ((length_toList _).trans (hn ω))⟩,
    (card_image_eq_sum_refinement_fibers h).trans ((sum_const_nat fun z hz => ?_).trans (mul_comm _ _)),
    fun ω ω' => ?_⟩
  · aesop
  simp 
  refine ⟨fun e => ⟨h _ _ e, by grind⟩, fun ⟨e', e⟩ => ?_⟩
  rw [e'] at e
  exact (List.idxOf_inj (mem ω ω' e')).1 e

theorem exists_finitary_map_standard_frame {q : ℕ} (L : Fin (q + 1) → X → Z) (hL : ∀ m, HasInvariantFibers G (L m))
    (h : ∀ (i : Fin q) ω ω', L i.castSucc ω = L i.castSucc ω' → L i.succ ω = L i.succ ω')
    (h0 : Function.Injective (L 0)) (hq : ∀ ω ω', L (Fin.last q) ω = L (Fin.last q) ω') :
    ∃ (n : Fin q → ℕ) (e : X ≃ ∀ i, Fin (n i)),
      (∀ i, #(univ.image (L i.castSucc)) = n i * #(univ.image (L i.succ))) ∧
      ∀ m ω ω', L m ω = L m ω' ↔ ∀ i : Fin q, m ≤ i.castSucc → e ω i = e ω' i := by
  choose n f hcard hiff using fun i : Fin q => exists_fiber_complement (hL i.castSucc) (hL i.succ) (h i)
  have key {i j : Fin q} : i.castSucc ≤ j.castSucc ↔ j = i ∨ i.succ ≤ j.castSucc := by
    grind
  have node_prime_approx m ω ω' : L m ω = L m ω' ↔ ∀ i : Fin q, m ≤ i.castSucc → f i ω = f i ω' := by
    induction m using Fin.reverseInduction generalizing ω ω' with
    | last => aesop
    | cast i ih =>
      aesop
  have hc m : #(univ.image (L m)) = ∏ i ∈ univ.filter (fun i : Fin q => m ≤ i.castSucc), n i := by
    induction m using Fin.reverseInduction with
    | last =>
      inhabit X
      rw [filter_false_of_mem fun i _ => (Fin.castSucc_lt_last i).not_ge, prod_empty, card_eq_one]
      exact ⟨_, eq_singleton_iff_unique_mem.2
        ⟨mem_image_of_mem _ (mem_univ default), by simp_all⟩⟩
    | cast i ih =>
      rw [hcard, ih, show univ.filter (fun j : Fin q => i.castSucc ≤ j.castSucc) =
        insert i (univ.filter fun j => i.succ ≤ j.castSucc) by aesop,
        prod_insert (by simp)]
  exact ⟨n, Equiv.ofBijective (fun ω i => f i ω) ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun ω ω' e =>
    h0 ((node_prime_approx 0 ω ω').2 fun i _ => congrFun e i), by
    rw [← card_univ, ← card_image_of_injective univ h0, hc 0,
      filter_true_of_mem fun i _ => Fin.zero_le _, Fintype.card_pi]
    simp⟩), hcard, node_prime_approx⟩

end Shukta.TensorValuations.FiniteWordCombinatorics
end
end

section
@[expose] public section

open Set MeasureTheory
namespace Shukta.TensorValuations.FiniteWordCombinatorics

/-- A function constant on finitely many successive half-open intervals and zero above them is integrable with the expected weighted sum. -/
theorem integrable_step_tail_integral {f : ℝ → ℝ} {n : ℕ} (e : Fin (n + 1) → ℝ) (he : Monotone e)
    (c : Fin n → ℝ) (hc : ∀ α : Fin n, ∀ t ∈ Ioc (e α.castSucc) (e α.succ), f t = c α)
    (h0 : ∀ t, e (Fin.last n) < t → f t = 0) : IntegrableOn f (Ioi (e 0)) ∧
      ∫ t in Ioi (e 0), f t = ∑ α : Fin n, (e α.succ - e α.castSucc) * c α := by
  induction n with
  | zero =>
    have hf : EqOn f 0 (Ioi (e 0)) := h0
    exact ⟨integrableOn_zero.congr_fun hf.symm measurableSet_Ioi,
      by simp [setIntegral_congr_fun measurableSet_Ioi hf]⟩
  | succ n ih =>
    have hWitnessSideConditions : e 0 ≤ (e ∘ .succ) 0 := by bound
    have hI : EqOn f (fun _ => c 0) (Ioc (e 0) ((e ∘ .succ) 0)) := hc 0
    obtain ⟨hint, rayClassCharacterData⟩ := ih (e ∘ .succ) (he.comp Fin.strictMono_succ.monotone) (c ∘ .succ)
      (fun α => by grind) (by simp_all)
    have hIntegralEstimate := (integrableOn_const (μ := volume) (by simp)).congr_fun hI.symm measurableSet_Ioc
    rw [← Ioc_union_Ioi_eq_Ioi hWitnessSideConditions, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      hIntegralEstimate hint, rayClassCharacterData, setIntegral_congr_fun measurableSet_Ioc hI, setIntegral_const,
      Real.volume_real_Ioc_of_le hWitnessSideConditions, Fin.sum_univ_succ]
    exact ⟨hIntegralEstimate.union hint, by simp⟩

end Shukta.TensorValuations.FiniteWordCombinatorics
end
end

section
@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Shukta.TensorValuations

/-- The configurations on a finite binary-index window choose one alphabet symbol at each coordinate. -/
abbrev WindowConfiguration (I : Finset BinaryIndex) : Type := (n : I) → Fin (AlphabetFamily.size (n : BinaryIndex))

/-- A word of length a power of two uses every configuration on its window equally often. -/
def BalancedWindowWord (I : Finset BinaryIndex) (j : ℕ) : Type :=
  {ω : Fin (2 ^ j) → WindowConfiguration I // ∀ a, #{i | ω i = a} * Fintype.card (WindowConfiguration I) = 2 ^ j}

instance (I : Finset BinaryIndex) (j : ℕ) : Fintype (BalancedWindowWord I j) := inferInstanceAs (Fintype {_ω // _})
instance (I : Finset BinaryIndex) (j : ℕ) : DecidableEq (BalancedWindowWord I j) :=
  inferInstanceAs (DecidableEq {_ω // _})

abbrev IsFrameOrthogonal (I : Finset BinaryIndex) (j : ℕ) : Type := Fin (2 ^ j) → Finset (WindowConfiguration I)

variable {I J : Finset BinaryIndex} {j : ℕ}

open Classical in
def inducedValuation (Y : ConstraintTerm BinaryIndex) (a : WindowConfiguration I) : Finset (WindowConfiguration I) :=
  univ.filter fun b => Y (extendFromDenseImage I a) (extendFromDenseImage I b)

def BalancedWindowWord.indexedStep (Y : ConstraintTerm BinaryIndex) (ω : BalancedWindowWord I j) : IsFrameOrthogonal I j := fun i => inducedValuation Y (ω.1 i)

/-- This is the logarithm of the number of distinct partition labelings of balanced window words. -/
def partitionWordLogCount (Y : ConstraintTerm BinaryIndex) (I : Finset BinaryIndex) (j : ℕ) : ℝ :=
  Real.log #(univ.image (BalancedWindowWord.indexedStep Y : BalancedWindowWord I j → IsFrameOrthogonal I j))

def filteredLattice (I : Finset BinaryIndex) (j : ℕ) : ℝ := Real.log (Fintype.card (BalancedWindowWord I j))

def windowLogWidth (j : ℕ) : ℝ := √(2 / 2 ^ j)

/-- The positive-axis integral of partition word log counts is scaled by half the window width. -/
def integratedWordEntropy (x : IndexedPartitionFiltration BinaryIndex) (I : Finset BinaryIndex) (j : ℕ) : ℝ :=
  windowLogWidth j / 2 * ∫ t in Set.Ioi (0 : ℝ), partitionWordLogCount (x t) I j

/-- Positive breakpoints delimit intervals on which the partition filtration is constant. -/
def HasFiltrationBreakpoints (x : IndexedPartitionFiltration BinaryIndex) (E : Finset ℝ) : Prop :=
  (∀ e ∈ E, 0 < e) ∧ ∀ s t, 0 < s → s ≤ t → (∀ e ∈ E, e < s ∨ t ≤ e) → x s = x t

theorem BalancedWindowWord.card_letter_fiber_inv_perm (g : Equiv.Perm (Fin (2 ^ j))) (ω : BalancedWindowWord I j) (a : WindowConfiguration I) :
    #{i | ω.1 (g⁻¹ i) = a} * Fintype.card (WindowConfiguration I) = 2 ^ j :=
  FiniteWordCombinatorics.IsBalancedWord.precomp_index_perm ω.2 g⁻¹ a

instance : MulAction (Equiv.Perm (Fin (2 ^ j))) (BalancedWindowWord I j) where
  smul g ω := ⟨fun i => ω.1 (g⁻¹ i), ω.card_letter_fiber_inv_perm g⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem BalancedWindowWord.indexed_step_smul (Y : ConstraintTerm BinaryIndex) (g : Equiv.Perm (Fin (2 ^ j))) (ω : BalancedWindowWord I j) :
    (g • ω).indexedStep Y = fun i => ω.indexedStep Y (g⁻¹ i) := rfl

theorem BalancedWindowWord.card_letter_fiber_restrict (h : I ⊆ J) (ω : BalancedWindowWord J j) (a : WindowConfiguration I) :
    #{i | (fun n : I => ω.1 i ⟨n, h n.2⟩) = a} * Fintype.card (WindowConfiguration I) = 2 ^ j :=
  FiniteWordCombinatorics.IsBalancedWord.map (r := fun b (n : I) => b ⟨n, h n.2⟩)
    ω.2 (FiniteWordCombinatorics.balanced_coordinate_restriction (X := fun n : BinaryIndex => Fin (AlphabetFamily.size n)) h) a

def BalancedWindowWord.transportData (h : I ⊆ J) (ω : BalancedWindowWord J j) : BalancedWindowWord I j :=
  ⟨fun i n => ω.1 i ⟨n, h n.2⟩, ω.card_letter_fiber_restrict h⟩

private theorem card_binary_words_factor (h : #I ≤ j) :
    Fintype.card (Fin (2 ^ j)) = 2 ^ (j - #I) * Fintype.card (WindowConfiguration I) := by
  have : ∀ n : I, Fintype.card (Fin (AlphabetFamily.size (n : BinaryIndex))) = 2 := by aesop
  rw [Fintype.card_fin, Fintype.card_pi, prod_congr rfl fun n _ => this n, prod_const,
    card_univ, Fintype.card_coe, ← pow_add, Nat.sub_add_cancel h]

private theorem extend_config_injective : Function.Injective (extendFromDenseImage I : WindowConfiguration I → ConfigSpace BinaryIndex) :=
  fun a b h => funext fun n => by simpa [extendFromDenseImage] using congrFun h n

private theorem qp {Y : ConstraintTerm BinaryIndex} {a b : WindowConfiguration I} :
    inducedValuation Y a = inducedValuation Y b ↔ Y (extendFromDenseImage I a) (extendFromDenseImage I b) := by
  simp [inducedValuation, Finset.ext_iff, mem_filter, mem_univ]
  exact ⟨fun h => (h b).2 (Y.refl' _), fun h c => ⟨Y.trans' (Y.symm' h), Y.trans' h⟩⟩

private theorem iep {Y : ConstraintTerm BinaryIndex} {u v : BalancedWindowWord I j} :
    u.indexedStep Y = v.indexedStep Y ↔ ∀ i, Y (extendFromDenseImage I (u.1 i)) (extendFromDenseImage I (v.1 i)) := by
  simp [BalancedWindowWord.indexedStep, funext_iff, qp]

theorem BalancedWindowWord.nonempty_of_construction (h : #I ≤ j) : Nonempty (BalancedWindowWord I j) := by
  obtain ⟨w, h⟩ := FiniteWordCombinatorics.exists_balanced_word_of_card_mul (card_binary_words_factor h)
  exact ⟨⟨w, fun a => (h a).trans (Fintype.card_fin _)⟩⟩

instance : MulAction.IsPretransitive (Equiv.Perm (Fin (2 ^ j))) (BalancedWindowWord I j) where
  exists_smul_eq ω ω' := by
    obtain ⟨σ, hσ⟩ := FiniteWordCombinatorics.IsBalancedWord.exists_finitary_perm_agrees_on_prefix ω.2 ω'.2
    exact ⟨σ⁻¹, Subtype.ext (funext hσ)⟩

/-- A finitely supported partition filtration admits a finite positive breakpoint set. -/
theorem exists_breakpoints_of_finite_support {x : IndexedPartitionFiltration BinaryIndex} (hx : x.HasFiniteFiltrationSupport) : ∃ E, HasFiltrationBreakpoints x E := by
  obtain ⟨I, hI⟩ := hx
  classical
  refine ⟨(hI.finite.toFinset.image fun Y => sSup {u | x u = Y}).filter (0 < ·),
    fun e he => (mem_filter.1 he).2, fun s t hs hst hE => by_contra fun hSideCondition => ?_⟩
  obtain ⟨ε, hε, hc⟩ := hI.left t
  have hPathHasLinearGrowth : ∀ u, x u = x s → u ≤ t - ε := fun u hu => by
    by_contra hlt
    rcases le_or_gt u t with hut | htu
    · simp_all
    · exact hSideCondition (le_antisymm (hI.mono hst) ((hI.mono htu.le).trans hu.le))
  have h1 : s ≤ sSup {u | x u = x s} := le_csSup ⟨t - ε, hPathHasLinearGrowth⟩ rfl
  have h2 : sSup {u | x u = x s} ≤ t - ε := csSup_le ⟨s, rfl⟩ hPathHasLinearGrowth
  rcases hE _ (mem_filter.2 ⟨mem_image.2 ⟨x s, by simp, rfl⟩, hs.trans_le h1⟩) with h | h <;>
    linarith

theorem HasFiltrationBreakpoints.mono {x : IndexedPartitionFiltration BinaryIndex} {E E' : Finset ℝ} (h : HasFiltrationBreakpoints x E) (hE : E ⊆ E')
    (h' : ∀ e ∈ E', 0 < e) : HasFiltrationBreakpoints x E' :=
  by grind [HasFiltrationBreakpoints]

theorem BalancedWindowWord.indexed_step_bot_injective : Function.Injective (BalancedWindowWord.indexedStep ⊥ : BalancedWindowWord I j → IsFrameOrthogonal I j) :=
  fun _ _ h => Subtype.ext (funext fun i => extend_config_injective (iep.1 h i))

theorem BalancedWindowWord.indexed_step_eq_of_partition_le {Y Y' : ConstraintTerm BinaryIndex} (h : Y ≤ Y') {ω ω' : BalancedWindowWord I j}
    (e : ω.indexedStep Y = ω'.indexedStep Y) : ω.indexedStep Y' = ω'.indexedStep Y' :=
  iep.2 fun i => h (iep.1 e i)

theorem BalancedWindowWord.indexed_step_eq_iff_restrict (h : I ⊆ J) {Y : ConstraintTerm BinaryIndex} (hY : Y.IsFinitelySupportedSubspace I) (ω ω' : BalancedWindowWord J j) :
    ω.indexedStep Y = ω'.indexedStep Y ↔ (ω.transportData h).indexedStep Y = (ω'.transportData h).indexedStep Y := by
  have k (b : WindowConfiguration J) : Y (extendFromDenseImage J b) (extendFromDenseImage I fun n : I => b ⟨n, h n.2⟩) :=
    hY (HasSpliceSupportBounds.coordPartition_iff.2 fun n hn => by grind [extendFromDenseImage])
  simp [iep]
  exact forall_congr' fun i => ⟨fun e => Y.trans' (Y.symm' (k _)) (Y.trans' e (k _)),
    fun e => Y.trans' (k _) (Y.trans' e (Y.symm' (k _)))⟩

theorem partition_word_log_count_top : partitionWordLogCount ⊤ I j = 0 :=
  le_antisymm (Real.log_nonpos (Nat.cast_nonneg _) (Nat.cast_le_one.2 (card_le_one.2 (by aesop)))) (Real.log_natCast_nonneg _)

/-- The partition word log count approximates the scaled partition entropy with error linear in the exponent. -/
theorem partition_word_log_count_error (I : Finset BinaryIndex) : ∃ C : ℝ, ∀ (Y : ConstraintTerm BinaryIndex) (j : ℕ), #I ≤ j →
    |partitionWordLogCount Y I j - 2 ^ j * partitionEntropy I Y| ≤ C * (j + 1) := by
  refine ⟨Fintype.card (WindowConfiguration I), fun Y j h => ?_⟩
  have key := FiniteWordCombinatorics.log_balanced_image_entropy_error (by positivity) (card_binary_words_factor h) (inducedValuation Y)
  have e2 (a : WindowConfiguration I) : ({b | inducedValuation Y b = inducedValuation Y a} : Finset _) = inducedValuation Y a := by
    ext b
    rw [mem_filter, qp]
    simp [inducedValuation, Y.comm']
  simp only [e2, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at key
  have e1 : univ.image (BalancedWindowWord.indexedStep Y : BalancedWindowWord I j → IsFrameOrthogonal I j) =
      (FiniteWordCombinatorics.supportSubspaceClass _ _ (2 ^ j)).image (inducedValuation Y ∘ ·) := by
    ext L
    simp [mem_image, true_and, FiniteWordCombinatorics.mem_word_class_iff_balanced]
    exact ⟨fun ⟨w, h⟩ => ⟨w.1, w.2, h⟩, fun ⟨w, p, h⟩ => ⟨⟨w, p⟩, h⟩⟩
  rw [partitionWordLogCount, e1]
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Real.log_pow]
  nlinarith [Real.log_le_sub_one_of_pos (two_pos (α := ℝ)), (by simp : ((j - #I : ℕ) : ℝ) ≤ j)]

/-- The integrated word entropy is a sum of interval lengths times their constant partition log counts. -/
theorem integrated_word_entropy_eq_step_sum {x : IndexedPartitionFiltration BinaryIndex} (hx : x.HasFiniteFiltrationSupport) {n : ℕ} (e : Fin (n + 1) → ℝ)
    (he : StrictMono e) (h0 : e 0 = 0)
    (hE : HasFiltrationBreakpoints x (univ.image fun α : Fin n => e α.succ)) (I : Finset BinaryIndex) (j : ℕ) :
    integratedWordEntropy x I j =
      windowLogWidth j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * partitionWordLogCount (x (e α.succ)) I j := by
  obtain ⟨I', hI⟩ := hx
  simp [HasFiltrationBreakpoints] at hE
  have m := he.monotone
  unfold integratedWordEntropy
  rw [← h0, (FiniteWordCombinatorics.integrable_step_tail_integral e m _ (fun α t ht => ?_)
    fun t ht => ?_).2]
  · rw [hE.2 t _ (by linarith [ht.1, m (Fin.zero_le α.castSucc)]) ht.2 fun β => (lt_or_ge β α).imp
      (fun h => (m (Fin.succ_le_castSucc_iff.2 h)).trans_lt ht.1) fun h => m (Fin.succ_le_succ_iff.2 h)]
  · obtain ⟨t0, hPositiveOrNonneg⟩ := hI.high
    rw [hE.2 t (max t t0) (by linarith [m (Fin.zero_le (Fin.last n))]) (le_max_left _ _)
      fun β => Or.inl ((m (Fin.le_last _)).trans_lt ht),
      top_unique (hPositiveOrNonneg.ge.trans (hI.mono (le_max_right _ _))), partition_word_log_count_top]

theorem exists_finitary_map_standard_frame (hj : #I ≤ j) {q : ℕ} (Y : Fin (q + 1) → ConstraintTerm BinaryIndex) (hY : Monotone Y)
    (h0 : Y 0 ≤ coordPartition I) (hq : Y (Fin.last q) = ⊤) :
    ∃ (n : Fin q → ℕ) (e : BalancedWindowWord I j ≃ ∀ i, Fin (n i)),
      (∀ i, Real.log (n i) = partitionWordLogCount (Y i.castSucc) I j - partitionWordLogCount (Y i.succ) I j) ∧
      ∀ m ω ω', ω.indexedStep (Y m) = ω'.indexedStep (Y m) ↔ ∀ i : Fin q, m ≤ i.castSucc → e ω i = e ω' i := by
  have := BalancedWindowWord.nonempty_of_construction hj
  obtain ⟨n, e, hn, he⟩ := FiniteWordCombinatorics.exists_finitary_map_standard_frame (X := BalancedWindowWord I j)
    (G := Equiv.Perm (Fin (2 ^ j))) (fun m => BalancedWindowWord.indexedStep (Y m))
    (fun m g _ _ => by
      simp [BalancedWindowWord.indexed_step_smul, funext_iff]
      exact ⟨fun h i => by simpa using h (g i), fun h i => h _⟩)
    (fun _ _ _ => BalancedWindowWord.indexed_step_eq_of_partition_le (hY Fin.castSucc_lt_succ.le))
    (fun _ _ h => Subtype.ext (funext₂ fun i a => by
      simpa [extendFromDenseImage] using HasSpliceSupportBounds.coordPartition_iff.1 (h0 (iep.1 h i)) a a.2))
    (by aesop)
  refine ⟨n, e, fun i => ?_, he⟩
  have : n i ≠ 0 := by rintro h'
                       simpa [h', univ_eq_empty_iff] using hn i
  simp [partitionWordLogCount, hn i, Real.log_mul, this, univ_eq_empty_iff]

/-- A renaming of a finite window induces a balanced-word equivalence preserving equality of partition labels. -/
theorem exists_balanced_renaming_equiv {g : Equiv.Perm (ConfigSpace BinaryIndex)} (hg : Renaming g I) (j : ℕ) :
    ∃ e : BalancedWindowWord I j ≃ BalancedWindowWord I j, ∀ (Y : ConstraintTerm BinaryIndex) ω ω',
      (e ω).indexedStep (Y.move g) = (e ω').indexedStep (Y.move g) ↔ ω.indexedStep Y = ω'.indexedStep Y := by
  have key (a : WindowConfiguration I) : extendFromDenseImage I (fun n : I => g (extendFromDenseImage I a) n) = g (extendFromDenseImage I a) :=
    funext fun n => by
      by_cases hn : n ∈ I <;> simp [extendFromDenseImage, hn, HasSpliceSupportBounds.complCoordPartition_iff.1 (hg.1 (extendFromDenseImage I a)) n]
  have inj : Function.Injective fun a : WindowConfiguration I => fun n : I => g (extendFromDenseImage I a) n :=
    fun a b h => extend_config_injective (g.injective (by grind))
  let τ := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj)
  let f (τ : Equiv.Perm _) (ω : BalancedWindowWord I j) : BalancedWindowWord I j :=
    ⟨fun i => τ (ω.1 i), FiniteWordCombinatorics.IsBalancedWord.postcomp_alphabet_perm ω.2 τ⟩
  exact ⟨⟨f τ, f τ.symm, fun _ => Subtype.ext (by aesop), fun _ => Subtype.ext (by aesop)⟩, fun Y a b => by
    show (f τ a).indexedStep _ = (f τ b).indexedStep _ ↔ _
    simp [iep]
    simp [f, τ, Equiv.ofBijective_apply, key, HasSpliceSupportBounds.partition_move_iff]⟩

theorem renaming_mono_finset {g : Equiv.Perm (ConfigSpace BinaryIndex)} (hg : Renaming g I) (h : I ⊆ J) :
    Renaming g J :=
  HasSpliceSupportBounds.renaming_mono_finset hg h

end Shukta.TensorValuations
namespace Shukta.TensorValuations.EquivariantTensorLabels

/-- A real number is nonpositive if its positive integer multiples have a logarithmic upper bound. -/
theorem nonpos_of_nat_mul_le_log {a C D : ℝ}
    (h : ∀ k : ℕ, 1 ≤ k → k * a ≤ C + D * Real.log k) : a ≤ 0 := by
  refine ge_of_tendsto (by simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).const_mul D |>.add (tendsto_const_div_atTop_nhds_zero_nat C)) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [mul_div_assoc', ← add_div, le_div_iff₀ (by simpa)]
  grind

theorem isFinitelyGeneratedFiltration_of_subset {𝔲 h : ℝ → ℝ} (hUpperCurveContinuous : Continuous 𝔲) (hh : Continuous h)
    (step : ∀ η r, 0 < η → η ≤ r → r + η ≤ 1 → h r - h (r - η) ≤ 𝔲 (r + η) - 𝔲 r) :
    h 1 - h 0 ≤ 𝔲 1 - 𝔲 0 := by
  have key (n : ℕ) : h (n * (1 / (n + 1))) - h 0 ≤ 𝔲 1 - 𝔲 (1 / (n + 1)) := by
    set η : ℝ := 1 / (n + 1)
    have hn : ((n : ℝ) + 1) * η = 1 := by grind
    have hs := sum_le_sum fun k (hk : k ∈ range n) => by
      have : (k : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hk
      exact step η ((k + 1) * η) (by positivity) (by nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]) (by nlinarith)
    have e1 := sum_range_sub (fun k : ℕ => h (k * η)) n
    have e2 := sum_range_sub (fun k : ℕ => 𝔲 ((k + 1) * η)) n
    push_cast at e1 e2
    have r1 (k : ℝ) : (k + 1) * η - η = k * η := by ring
    have r2 (k : ℝ) : (k + 1) * η + η = (k + 1 + 1) * η := by ring
    simp_all
  exact le_of_tendsto_of_tendsto' (((hh.tendsto 1).comp ((tendsto_natCast_div_add_atTop (1 : ℝ)).congr fun n => (mul_one_div _ _).symm)).sub_const _)
    (tendsto_const_nhds.sub ((hUpperCurveContinuous.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)) key

end Shukta.TensorValuations.EquivariantTensorLabels
end
end

section
@[expose] public section

open Finset Function
namespace Shukta.TensorValuations.EquivariantTensorLabels

theorem card_mul_sum_smul_eq {G X M : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    [MulAction.IsPretransitive G X] [CommSemiring M] (f : X → M) (x : X) :
    Fintype.card X * ∑ g : G, f (g • x) = Fintype.card G * ∑ y, f y := by
  have key (y : X) : ∑ g : G, f (g • y) = ∑ g : G, f (g • x) := by
    obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G x y
    simpa [mul_smul] using Equiv.sum_comp (Equiv.mulRight h) (fun g => f (g • x))
  calc _ = ∑ y, ∑ g : G, f (g • y) := by simp_all
    _ = ∑ g : G, ∑ y, f (g • y) := sum_comm
    _ = ∑ _g : G, ∑ y, f y := sum_congr rfl fun g _ => Equiv.sum_comp (MulAction.toPerm g) f
    _ = _ := by simp

variable {G I : Type} [Group G] [Fintype I] [DecidableEq I] [MulAction G I]
  [MulAction.IsPretransitive G I]

/-- On a finite transitive action, some group element hits at most the average number of prescribed targets. -/
theorem exists_smul_hit_count_le (B : I → Finset I) :
    ∃ g : G, Fintype.card I * #{i | g • i ∈ B i} ≤ ∑ i, #(B i) := by
  let H := (MulAction.toPermHom G I).range
  have : MulAction.IsPretransitive H I := ⟨fun x y =>
    let ⟨g, h⟩ := MulAction.exists_smul_eq G x y; ⟨⟨_, MonoidHom.mem_range.2 ⟨g, rfl⟩⟩, h⟩⟩
  have := Fintype.ofFinite H
  have swap : ∑ g : H, #{i | g • i ∈ B i} = ∑ i, #{g : H | g • i ∈ B i} := by
    simp only [card_filter]
    exact sum_comm
  obtain ⟨⟨_, g, rfl⟩, -, hg⟩ := exists_le_of_sum_le univ_nonempty
    (f := fun g : H => Fintype.card I * #{i | g • i ∈ B i}) (g := fun _ => ∑ i, #(B i)) (by
      rw [← mul_sum, swap, mul_sum]
      simp [(fun i => by
    simpa using card_mul_sum_smul_eq (G := H) (fun y => if y ∈ B i then (1 : ℕ) else 0) i), mul_sum])
  aesop

variable (G I) in
/-- A transitive action admits a sequence in which each new translate agrees with earlier translates at at most its index many points. -/
theorem exists_smul_sequence_few_collisions [Nonempty I] (m : ℕ) :
    ∃ w : ℕ → G, ∀ j < m, #{i : I | ∃ k < j, w k • i = w j • i} ≤ j := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨g, hg⟩ := exists_smul_hit_count_le (G := G) fun i : I => (range m).image fun j => w j • i
    have hm : #{i : I | g • i ∈ (range m).image fun j => w j • i} ≤ m :=
      le_of_mul_le_mul_left (hg.trans ((sum_le_sum fun i _ => card_image_le.trans (card_range m).le).trans_eq
        (by simp))) Fintype.card_pos
    have e : ∀ k < m, update w m g k = w k := by grind
    refine ⟨update w m g, fun j hj => ?_⟩
    obtain hj | rfl := (Nat.lt_succ_iff.1 hj).lt_or_eq
    · convert hw j hj using 2
      grind
    · convert hm using 2
      grind

variable (G I) in
/-- A transitive action admits a large family of group elements with pairwise distinct outputs on their retained domains. -/
theorem exists_large_collision_free_family [Nonempty I] : ∃ (m : ℕ) (w : Fin m → G) (A : Fin m → Finset I),
    Fintype.card I ≤ 2 * m ∧ m ≤ Fintype.card I ∧ (∀ j, 2 * #(A j)ᶜ ≤ Fintype.card I) ∧
      ∀ j j' i, i ∈ A j → i ∈ A j' → w j • i = w j' • i → j = j' := by
  classical
  obtain ⟨w, hw⟩ := exists_smul_sequence_few_collisions G I ((Fintype.card I + 1) / 2)
  refine ⟨(Fintype.card I + 1) / 2, (w ·),
    fun j => ({i | ∃ k < (j : ℕ), w k • i = w j • i} : Finset I)ᶜ, by omega, by omega,
    fun j => by have := hw j j.2
                simp 
                omega, fun j j' i hj hj' h => ?_⟩
  simp at hj hj'
  grind

variable (G) in
/-- Translates of a subset covering at least half the space can shrink the uncovered count geometrically. -/
theorem exists_translates_uncovered_bound [Nonempty I] {A : Finset I} (hA : 2 * #Aᶜ ≤ Fintype.card I) (R : ℕ) :
    ∃ g : Fin R → G, 2 ^ R * #{i : I | ∀ k, g k • i ∉ A} ≤ Fintype.card I := by
  classical
  induction R with
  | zero => simp
  | succ R ih =>
    obtain ⟨g, hg⟩ := ih
    set C : Finset I := {i | ∀ k, g k • i ∉ A}
    obtain ⟨h, hh⟩ := exists_smul_hit_count_le (G := G) fun i : I => if i ∈ C then Aᶜ else ∅
    refine ⟨Fin.cons h g, ?_⟩
    have e : #{i : I | ∀ k, (Fin.cons h g : Fin (R + 1) → G) k • i ∉ A} =
        #{i | h • i ∈ if i ∈ C then Aᶜ else ∅} := by
      congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and, Fin.forall_fin_succ, C]
      aesop
    rw [← e, show ∑ i, #(if i ∈ C then Aᶜ else ∅) = #C * #Aᶜ by simp [apply_ite Finset.card]] at hh
    rw [pow_succ, mul_assoc]
    exact (Nat.mul_le_mul_left _ (le_of_mul_le_mul_left (by nlinarith)
      Fintype.card_pos)).trans hg

variable (G) in
theorem exists_compact_cover_grid_slices [Nonempty I] {A : Finset I} (hA : 2 * #Aᶜ ≤ Fintype.card I) {R : ℕ}
    (hR : Fintype.card I < 2 ^ R) : ∃ (g : Fin R → G) (κ : I → Fin R), ∀ i, g (κ i) • i ∈ A := by
  obtain ⟨g, hg⟩ := exists_translates_uncovered_bound G hA R
  have h0 : _ = 0 := Nat.lt_one_iff.1 (Nat.lt_of_mul_lt_mul_left (hg.trans_lt (hR.trans_eq (mul_one _).symm)))
  simp at h0
  exact ⟨g, Classical.axiomOfChoice h0⟩

end Shukta.TensorValuations.EquivariantTensorLabels
end
end

section
@[expose] public section

open Finset Function
noncomputable section
namespace Shukta.TensorValuations
variable {V : Type} {primaryAlphabet Wo secondPrimaryAlphabet secondAuxAlphabet : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (primaryAlphabet v)]
  [∀ v, Fintype (Wo v)] [∀ v, Fintype (secondPrimaryAlphabet v)] [∀ v, Fintype (secondAuxAlphabet v)]

/-- The tensor entries are dominated by an exponential factor times subprobability weights depending only on earlier coordinates and the current primary letter. -/
def HasOrderedProductBound (T : (∀ v, primaryAlphabet v × Wo v) → ℚ) (ord : V → ℕ) (h : ℝ) : Prop :=
  ∃ p : V → (∀ v, primaryAlphabet v × Wo v) → ℝ, (∀ v x, 0 ≤ p v x) ∧
    (∀ v x x', (x v).1 = (x' v).1 → (∀ u, ord u < ord v → x u = x' u) → p v x = p v x') ∧
    (∀ v x, ∑ a : primaryAlphabet v, p v (Function.update x v (a, (x v).2)) ≤ 1) ∧
    ∀ x, |(T x : ℝ)| ≤ Real.exp h * ∏ v, p v x

/-- This multiplies tensors while grouping their primary alphabets together and their auxiliary alphabets together. -/
def pairedTensorProduct (S : (∀ v, primaryAlphabet v × Wo v) → ℚ) (T : (∀ v, secondPrimaryAlphabet v × secondAuxAlphabet v) → ℚ)
    (x : ∀ v, (primaryAlphabet v × secondPrimaryAlphabet v) × (Wo v × secondAuxAlphabet v)) : ℚ :=
  S (fun v => ((x v).1.1, (x v).2.1)) * T fun v => ((x v).1.2, (x v).2.2)

/-- This takes a tensor power with the primary and auxiliary letter arrays grouped separately. -/
def pairedTensorPower (n : ℕ) (T : (∀ v, primaryAlphabet v × Wo v) → ℚ) (x : ∀ v, (Fin n → primaryAlphabet v) × (Fin n → Wo v)) : ℚ :=
  ∏ i, T fun v => ((x v).1 i, (x v).2 i)

namespace GridTensorBounds
set_option linter.unusedSectionVars false

theorem ordered_product_bound_mul {S : (∀ v, primaryAlphabet v × Wo v) → ℚ} {T : (∀ v, secondPrimaryAlphabet v × secondAuxAlphabet v) → ℚ} {ord : V → ℕ}
    {h h' : ℝ} (hS : HasOrderedProductBound S ord h) (hT : HasOrderedProductBound T ord h') : HasOrderedProductBound (pairedTensorProduct S T) ord (h + h') := by
  obtain ⟨p, hp0, hpd, hps, hpT⟩ := hS
  obtain ⟨q, hq0, hqd, hqs, hqT⟩ := hT
  refine ⟨fun v x => p v (fun w => ((x w).1.1, (x w).2.1)) * q v fun w => ((x w).1.2, (x w).2.2),
    fun v x => mul_nonneg (hp0 _ _) (hq0 _ _), fun v x x' h1 h2 => congrArg₂ (· * ·) (hpd v _ _ (h1 ▸ rfl) fun u hu => h2 u hu ▸ rfl)
      (hqd v _ _ (h1 ▸ rfl) fun u hu => h2 u hu ▸ rfl), fun v x => ?_, fun x => ?_⟩
  · refine le_of_eq_of_le ?_ (mul_le_one₀ (hps v fun w => ((x w).1.1, (x w).2.1))
      (sum_nonneg fun _ _ => hq0 _ _) (hqs v fun w => ((x w).1.2, (x w).2.2)))
    rw [Fintype.sum_prod_type, sum_mul_sum]
    grind
  rw [pairedTensorProduct, Rat.cast_mul, abs_mul, Real.exp_add, prod_mul_distrib, mul_mul_mul_comm]
  exact mul_le_mul (hpT _) (hqT _) (abs_nonneg _) ((abs_nonneg _).trans (hpT _))

theorem ordered_product_bound_pow {T : (∀ v, primaryAlphabet v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ} (hT : HasOrderedProductBound T ord h)
    (n : ℕ) :
    HasOrderedProductBound (pairedTensorPower n T) ord (n * h) := by
  obtain ⟨p, hp0, hpd, hps, hpT⟩ := hT
  refine ⟨fun v x => ∏ i, p v fun w => ((x w).1 i, (x w).2 i),
    fun v x => prod_nonneg fun i _ => hp0 _ _, fun v x x' h1 h2 => prod_congr rfl fun i _ => hpd v _ _ (h1 ▸ rfl) fun u hu => h2 u hu ▸ rfl, fun v x => ?_, fun x => ?_⟩
  · refine le_of_eq_of_le ?_ (prod_le_one₀ (s := univ) (fun i _ => sum_nonneg fun _ _ => hp0 _ _)
      fun i _ => hps v fun w => ((x w).1 i, (x w).2 i))
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun a _ => prod_congr rfl fun i _ => congrArg (p v)
      (funext fun w => apply_update (fun _ y => (y.1 i, y.2 i)) x v _ w)
  rw [pairedTensorPower, Rat.cast_prod, abs_prod, Real.exp_nat_mul, prod_comm, ← Fin.prod_const, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hpT _

section replicateSubspace
variable (T : (∀ v, primaryAlphabet v × Wo v) → ℚ) (ord : V → ℕ)

open Classical in
private def totalValuation (k : ℕ) (x : ∀ v, primaryAlphabet v × Wo v) : ℝ :=
  ∑ x' with ∀ u, ord u < k → x' u = x u, |(T x' : ℝ)|

variable {T ord}

private theorem total_valuation_nonneg {k : ℕ} {x : ∀ v, primaryAlphabet v × Wo v} : 0 ≤ totalValuation T ord k x :=
  sum_nonneg fun _ _ => abs_nonneg _

private theorem prefix_mass_eq_of_agree {k k' : ℕ} {x y : ∀ v, primaryAlphabet v × Wo v}
    (h : ∀ u, ord u < k → x u = y u) (hk : ∀ u, ord u < k ↔ ord u < k' := by exact fun _ => Iff.rfl) :
    totalValuation T ord k x = totalValuation T ord k' y := by
  unfold totalValuation
  congr 1
  grind

private theorem prefix_mass_succ_le {k : ℕ} {x : ∀ v, primaryAlphabet v × Wo v} :
    totalValuation T ord (k + 1) x ≤ totalValuation T ord k x := by
  refine sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_) fun _ _ _ => abs_nonneg _
  grind

private theorem sum_updated_prefix_bound {v : V} {x : ∀ v, primaryAlphabet v × Wo v} :
    ∑ a : primaryAlphabet v, totalValuation T ord (ord v + 1) (update x v (a, (x v).2)) ≤
      totalValuation T ord (ord v) x := by
  classical
  unfold totalValuation
  conv_rhs => rw [← sum_fiberwise _ fun x' => (x' v).1]
  refine sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_)
    fun _ _ _ => abs_nonneg _
  grind

/-- A first-coordinate fiber mass bound gives ordered product domination when the specified complementary alphabets are singletons. -/
theorem ordered_product_bound_of_first_fibers (hCoordinateOrder : Function.Injective ord) (t : V)
    (ht : ∀ v ≠ t, ord t < ord v) [Subsingleton (primaryAlphabet t)] (hW : ∀ v ≠ t, Subsingleton (Wo v)) {h : ℝ}
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h) : HasOrderedProductBound T ord h := by
  have hInitialCoordinateUnique : ∀ u, ord u < ord t + 1 → u = t := by grind
  refine ⟨fun v x => if v = t then 1 else totalValuation T ord (ord v + 1) x / totalValuation T ord (ord v) x,
    fun v x => ite_nonneg zero_le_one (div_nonneg total_valuation_nonneg total_valuation_nonneg), fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · dsimp only
    split_ifs with statusFlagWeight
    rfl
    rw [prefix_mass_eq_of_agree fun u hu => ?_, prefix_mass_eq_of_agree h2]
    rcases eq_or_ne u v with rfl | huv
    exacts [Prod.ext h1 (@Subsingleton.elim _ (hW u statusFlagWeight) _ _),
      h2 u (by grind)]
  · by_cases statusFlagWeight : v = t
    · subst statusFlagWeight
      simpa using Fintype.card_le_one_iff_subsingleton.2 ‹_›
    have hd (a : primaryAlphabet v) : totalValuation T ord (ord v) (update x v (a, (x v).2)) =
        totalValuation T ord (ord v) x := prefix_mass_eq_of_agree fun u hu =>
      update_of_ne (by grind) _ _
    simp [if_neg statusFlagWeight, hd, ← sum_div]
    exact div_le_one_of_le₀ sum_updated_prefix_bound total_valuation_nonneg
  · have key : ∀ k, ord t + 1 ≤ k → totalValuation T ord k x ≤ Real.exp h *
        ∏ v with ord v < k,
          if v = t then 1 else totalValuation T ord (ord v + 1) x / totalValuation T ord (ord v) x := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        rw [eq_singleton_iff_unique_mem.2 ⟨by simp, fun u hu => hInitialCoordinateUnique u (mem_filter.1 hu).2⟩,
          prod_singleton, if_pos rfl, mul_one]
        convert hh (x t) using 1
        unfold totalValuation
        congr 1
        grind
      | succ k hk ih =>
        by_cases statusFlagWeight : ∃ v, ord v = k
        · obtain ⟨v, rfl⟩ := statusFlagWeight
          have hf : univ.filter (ord · < ord v + 1) = insert v (univ.filter (ord · < ord v)) := by
            grind
          rw [hf, prod_insert (by simp), if_neg (by grind), mul_left_comm]
          exact le_of_eq_of_le (div_mul_cancel_of_imp fun h0 => le_antisymm
            (h0 ▸ prefix_mass_succ_le) total_valuation_nonneg).symm
            (mul_le_mul_of_nonneg_left ih (div_nonneg total_valuation_nonneg total_valuation_nonneg))
        · have hk' : ∀ u, ord u < k + 1 ↔ ord u < k :=
            by grind
          rw [prefix_mass_eq_of_agree (fun _ _ => rfl) hk', filter_congr fun u _ => hk' u]
          simpa
    have hK := key (univ.sup ord + 1) (by have := le_sup (f := ord) (mem_univ t)
                                          omega)
    rw [filter_true_of_mem fun v _ => Nat.lt_succ_of_le (le_sup (mem_univ v))] at hK
    exact (single_le_sum (f := fun x' => |(T x' : ℝ)|) (fun _ _ => abs_nonneg _) (by simp)).trans hK

end replicateSubspace
end GridTensorBounds
end Shukta.TensorValuations
namespace Shukta.TensorValuations.GridTensorBounds
variable {Q A : Type} [Fintype Q] [DecidableEq Q] [Fintype A]

theorem sum_sum_update_eq_card_mul (q : Q) (f : (Q → A) → ℝ) :
    ∑ z : Q → A, ∑ a, f (update z q a) = Fintype.card A * ∑ z, f z := by
  simpa [Fintype.sum_prod_type, mul_sum, Involutive.toPerm] using Fintype.sum_equiv (Involutive.toPerm
    (fun p => (update p.1 q p.2, p.1 q)) fun _ => by simp) _
    (fun p => f p.1) fun _ => rfl

/-- Nonnegative factors with ordered dependence and bounded coordinate sums have product sum bounded by a power of the common bound. -/
theorem sum_prod_le_of_ordered_update (realizeFiltration : Q → ℕ) (P : Q → (Q → A) → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h0 : ∀ q z, 0 ≤ P q z)
    (hRenamedCoordinateSupport : ∀ q q' z a, q' ≠ q → realizeFiltration q ≤ realizeFiltration q' → P q (Function.update z q' a) = P q z)
    (hsum : ∀ q z, ∑ a, P q (Function.update z q a) ≤ c) :
    ∑ z, ∏ q, P q z ≤ c ^ Fintype.card Q := by
  have key (s : Finset Q) :
      (Fintype.card A : ℝ) ^ #s * ∑ z, ∏ q ∈ s, P q z ≤ c ^ #s * Fintype.card (Q → A) := by
    refine induction_on_max_value realizeFiltration s (by simp) fun a s ha hmax ih => ?_
    have hinv (z : Q → A) (b : A) :=
      prod_congr rfl fun q hq => hRenamedCoordinateSupport q a z b (ne_of_mem_of_not_mem hq ha).symm (hmax q hq)
    have hA : (Fintype.card A : ℝ) * ∑ z, ∏ q ∈ insert a s, P q z ≤ c * ∑ z, ∏ q ∈ s, P q z := by
      rw [← sum_sum_update_eq_card_mul a, mul_sum]
      simp_rw [prod_insert ha, hinv, ← sum_mul]
      exact sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_right (hsum a z) (prod_nonneg fun q _ => h0 q z)
    rw [card_insert_of_notMem ha, pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ Fintype.card A ^ #s)]
  cases isEmpty_or_nonempty (Q → A)
  · simp_all
  have h := key univ
  rw [card_univ, ← Nat.cast_pow, ← Fintype.card_fun] at h
  nlinarith [(by positivity : (0 : ℝ) < Fintype.card (Q → A))]

end Shukta.TensorValuations.GridTensorBounds
end
end

section
@[expose] public section

open Finset Function
namespace Shukta.TensorValuations.FiniteActionSampling

/-- Uniform bounds on the mean of nonnegative functions yield a common sequence of samples with bounded products. -/
theorem exists_samples_prod_le {G Y : Type*} [Fintype G] [Nonempty G] [Fintype Y] (f : Y → G → ℝ)
    (hf : ∀ y a, 0 ≤ f y a) {B : ℝ} (hB : ∀ y, ∑ a, f y a ≤ Fintype.card G * B) (m : ℕ) :
    ∃ g : Fin m → G, ∀ y, ∏ c, f y (g c) ≤ Fintype.card Y * B ^ m := by
  have hs : ∑ g : Fin m → G, ∑ y, ∏ c, f y (g c) ≤ ∑ _g : Fin m → G, Fintype.card Y * B ^ m := by
    rw [sum_comm]
    simp_rw [← Fintype.prod_sum, prod_const, card_univ, Fintype.card_fin]
    refine (sum_le_sum fun y _ => pow_le_pow_left₀ (sum_nonneg fun a _ => hf y a) (hB y) m).trans ?_
    simp [mul_pow]
    linarith
  obtain ⟨g, -, hg⟩ := exists_le_of_sum_le univ_nonempty hs
  exact ⟨g, fun y => (single_le_sum (fun y _ => prod_nonneg fun c _ => hf y (g c))
    (mem_univ y)).trans hg⟩

variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
  [MulAction.IsPretransitive G X]

variable [DecidableEq X]

/-- The exponential sum for membership in a translated set is bounded in terms of its density and the tilt. -/
theorem sum_exp_smul_mem_le {S : Finset X} {p t : ℝ} (hp : p * Fintype.card X = #S) (ht : |t| ≤ 1) (x : X) :
    ∑ g : G, Real.exp (if g • x ∈ S then t else 0) ≤
      Fintype.card G * Real.exp (p * (t + t ^ 2)) := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos_iff.2 ⟨x⟩
  have hp0 : 0 ≤ p := by nlinarith
  have hc : ∑ g : G, (if g • x ∈ S then (1 : ℝ) else 0) = Fintype.card G * p :=
    mul_left_cancel₀ hX.ne' (by
      rw [EquivariantTensorLabels.card_mul_sum_smul_eq (G := G) (fun y => if y ∈ S then (1 : ℝ) else 0) x]
      simp [← hp]
      ring)
  calc _ = ∑ g : G, (1 + (Real.exp t - 1) * if g • x ∈ S then 1 else 0) :=
          sum_congr rfl fun g _ => by aesop
    _ = Fintype.card G * (1 + p * (Real.exp t - 1)) := by
          rw [sum_add_distrib, ← mul_sum, hc]
          simp
          ring
    _ ≤ Fintype.card G * Real.exp (p * (t + t ^ 2)) := by
          nlinarith [mul_le_mul_of_nonneg_left (abs_le.1 (Real.abs_exp_sub_one_sub_id_le ht)).2 hp0, Real.add_one_le_exp (p * (t + t ^ 2))]

variable (G) in
/-- Two transitive actions admit a family of product translates whose covering multiplicities lie in the stated integer interval. -/
theorem exists_product_translates_hit_interval {X' : Type*} [Fintype X'] [DecidableEq X'] [MulAction G X']
    [MulAction.IsPretransitive G X'] {S : Finset (X × X')} {p ε : ℝ}
    (hp : p * (Fintype.card X * Fintype.card X') = #S) (hε : 0 < ε) (hε' : ε ≤ 1) {m : ℕ}
    (hm : 4 * Real.log (2 * (Fintype.card X * Fintype.card X')) ≤ m * p * ε ^ 2) :
    ∃ g : Fin m → G × G, ∀ x : X × X', #{c | ∃ s ∈ S, ((g c).1 • s.1, (g c).2 • s.2) = x} ∈
      Set.Icc ⌈(1 - ε) * (m * p)⌉₊ ⌊(1 + ε) * (m * p)⌋₊ := by
  let _ := MulAction.compHom X (MonoidHom.fst G G)
  let _ := MulAction.compHom X' (MonoidHom.snd G G)
  have : MulAction.IsPretransitive (G × G) (X × X') := ⟨fun x y => (MulAction.exists_smul_eq G x.1 y.1).elim fun a ha =>
    (MulAction.exists_smul_eq G x.2 y.2).elim fun b hb => ⟨(a, b), Prod.ext ha hb⟩⟩
  rw [← Nat.cast_mul, ← Fintype.card_prod] at hp hm
  let T : Bool → ℝ := fun b => if b then ε / 2 else -(ε / 2)
  let f : (X × X') × Bool → G × G → ℝ := fun y a => Real.exp ((if a • y.1 ∈ S then T y.2 else 0) - p * T y.2)
  have hB : ∀ y, ∑ a, f y a ≤ Fintype.card (G × G) * Real.exp (p * (ε / 2) ^ 2) := by
    rintro ⟨x, b⟩
    calc _ = (∑ a : G × G, Real.exp (if a • x ∈ S then T b else 0)) * Real.exp (-(p * T b)) := by
            simp [f, sum_mul, ← Real.exp_add, sub_eq_add_neg]
      _ ≤ Fintype.card (G × G) * Real.exp (p * (T b + T b ^ 2)) * Real.exp (-(p * T b)) := by
            gcongr
            exact sum_exp_smul_mem_le hp (by grind) x
      _ = _ := by rw [mul_assoc, ← Real.exp_add, show T b ^ 2 = (ε / 2) ^ 2 by aesop]
                  ring_nf
  obtain ⟨g, hg⟩ := exists_samples_prod_le f (fun _ _ => (Real.exp_pos _).le) hB m
  refine ⟨fun c => (g c)⁻¹, fun x => ?_⟩
  have hX : (0 : ℝ) < Fintype.card (X × X') := by exact_mod_cast Fintype.card_pos_iff.2 ⟨x⟩
  have key (b) : T b * (#{c | g c • x ∈ S} - m * p) ≤
      Real.log (2 * Fintype.card (X × X')) + m * (p * (ε / 2) ^ 2) := by
    rw [← Real.exp_le_exp]
    convert hg (x, b) using 1
    · rw [← Real.exp_sum]
      simp [sum_ite]
      ring
    · rw [Real.exp_add, Real.exp_log (by positivity), ← Real.exp_nat_mul, Fintype.card_prod _ Bool,
        Fintype.card_bool]
      grind
  rw [show #{c | ∃ s ∈ S, (((g c)⁻¹).1 • s.1, ((g c)⁻¹).2 • s.2) = x} = #{c | g c • x ∈ S} by
    congr 1
    refine filter_congr fun c _ => ⟨?_, fun h =>
      ⟨((g c).1 • x.1, (g c).2 • x.2), h, by simp⟩⟩
    rintro ⟨s, hs, rfl⟩
    show ((g c).1 • ((g c)⁻¹).1 • s.1, (g c).2 • ((g c)⁻¹).2 • s.2) ∈ S
    simp_all]
  simp [T] at key hm
  exact ⟨Nat.ceil_le.2 (by nlinarith), Nat.le_floor (by nlinarith)⟩

/-- A polynomial number of samples suffices under the stated power bounds on space size and inverse density. -/
theorem log_sample_bound_le_power {k D c : ℕ} (hk : 2 ≤ k) {N p : ℝ} (hN : 0 < N) (hCardLePower : N ≤ (D : ℝ) ^ k)
    (hp : 1 ≤ (k : ℝ) ^ c * p) :
    4 * Real.log (2 * N) ≤ (k ^ (c + D + 5) : ℕ) * p * (1 / k) ^ 2 := by
  have hk' : (2 : ℝ) ≤ k := by simp_all
  have : ((D : ℝ) + 1) ≤ (k : ℝ) ^ D := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hk D))
  calc 4 * Real.log (2 * N) ≤ 4 * (k * (D + 1)) := by
        rw [Real.log_mul two_ne_zero hN.ne']
        nlinarith [Real.log_le_sub_one_of_pos two_pos, Real.log_le_self D.cast_nonneg,
          (Real.log_le_log hN hCardLePower).trans_eq (Real.log_pow _ _)]
    _ ≤ (k : ℝ) ^ 2 * (k * k ^ D) := by gcongr
                                        nlinarith
    _ ≤ (k : ℝ) ^ c * p * ((k : ℝ) ^ 2 * (k * k ^ D)) := le_mul_of_one_le_left (by positivity) hp
    _ = _ := by grind

end Shukta.TensorValuations.FiniteActionSampling
end
end

