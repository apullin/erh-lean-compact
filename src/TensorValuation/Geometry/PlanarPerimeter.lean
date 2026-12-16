module

public import TensorValuation.Convex.ParameterizedValuations
public import ShuktaDegree.Nodes.RationalMatrixBounds
public import TensorValuation.Geometry.HomogeneousTangentFlats
public import TensorValuation.Grid.MirrorAmplification
public import TensorValuation.Obstructions.CycleAndPermutationBounds

/-! Approximates planar support functions by enclosing polygons and identifies flat growth with support semiperimeter to obtain an extremal flat. -/

section
@[expose] public section

open Finset Real
noncomputable section
namespace Shukta.FourPointObstruction.PlanarPerimeterGeometry
open TensorValuations TensorValuations.PlanarSupport

open EuclideanSpace in
private theorem exists_directional_cosine (f : EuclideanPlane →L[ℝ] ℝ) : ∃ r θ : ℝ, 0 ≤ r ∧ ∀ p, f p = r * directionalProjection θ p := by
  set z : ℂ := ⟨f (single 0 1), f (single 1 1)⟩
  refine ⟨‖z‖, z.arg, norm_nonneg _, fun p ↦ ?_⟩
  have hp : p = p 0 • single 0 1 + p 1 • single 1 1 := by
    ext i; fin_cases i <;> simp
  have h0 : ‖z‖ * cos z.arg = f (single 0 1) := Complex.norm_mul_cos_arg z
  have h1 : ‖z‖ * sin z.arg = f (single 1 1) := Complex.norm_mul_sin_arg z
  conv_lhs => rw [hp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, directionalProjection, ← h0, ← h1]
  ring

/-- A point belongs to the convex hull of a finite set if each directional projection is bounded by that of some point in the set. -/
theorem mem_convex_hull_of_projection_le {K} (hK : K.Finite) {p}
    (h : ∀ θ, ∃ q ∈ K, directionalProjection θ p ≤ directionalProjection θ q) : p ∈ convexHull ℝ K := by
  by_contra hp
  obtain ⟨f, u, hfu, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ K)
    (hK.isCompact_convexHull ℝ).isClosed hp
  obtain ⟨r, θ, hr, hf⟩ := exists_directional_cosine f
  obtain ⟨q, hq, hpq⟩ := h θ
  have hq' := hfu q (subset_convexHull ℝ K hq)
  rw [hf] at hq' hu
  nlinarith [mul_le_mul_of_nonneg_left hpq hr]

theorem continuous_sum_abs_projection n (e : ℕ → EuclideanPlane) :
    Continuous fun θ ↦ ∑ i ∈ range n, |directionalProjection θ (e i)| :=
  continuous_finsetSum _ fun i _ ↦ (continuous_directional_projection (e i)).abs

theorem integral_sum_abs_projection n (e : ℕ → EuclideanPlane) :
    ∫ θ in (0 : ℝ)..0 + π, ∑ i ∈ range n, |directionalProjection θ (e i)| = 2 * ∑ i ∈ range n, ‖e i‖ := by
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
    (continuous_directional_projection (e i)).abs.intervalIntegrable _ _, mul_sum]
  exact sum_congr rfl fun i _ ↦ integral_abs_projection_half_circle (e i) 0

theorem continuous_angular_width {K} (hK : Bornology.IsBounded K) :
    Continuous fun θ ↦ fixedPart K θ + fixedPart K (θ + π) :=
  (continuous_planar_support hK).add ((continuous_planar_support hK).comp (continuous_id.add continuous_const))

/-- A pointwise bound on projected edge variation by twice the width bounds total edge length by twice the semiperimeter. -/
theorem sum_norm_le_of_projected_variation {K : Set EuclideanPlane} (hK : Bornology.IsBounded K) {n}
    {e : ℕ → EuclideanPlane} (h : ∀ φ, ∑ i ∈ range n, |directionalProjection φ (e i)| ≤ 2 * (fixedPart K φ + fixedPart K (φ + π))) :
    ∑ i ∈ range n, ‖e i‖ ≤ 2 * supportSemiperimeter K := by
  have hi := interval_integral_mono_continuous (by positivity : (0 : ℝ) ≤ 0 + π) (continuous_sum_abs_projection n e)
    (continuous_const.mul (continuous_angular_width hK)) fun φ _ ↦ h φ
  simp only [Pi.mul_apply] at hi
  rw [integral_sum_abs_projection, intervalIntegral.integral_const_mul, ← two_mul_semiperimeter_eq_width_int hK] at hi
  linarith

/-- A lower bound on projected variation up to uniform slack yields the corresponding lower bound on total edge length. -/
theorem two_semiperimeter_le_of_width_bound {K : Set EuclideanPlane} (hK : Bornology.IsBounded K) {n}
    {e : ℕ → EuclideanPlane} {δ}
    (h : ∀ φ, 2 * (fixedPart K φ + fixedPart K (φ + π)) ≤ ∑ i ∈ range n, |directionalProjection φ (e i)| + δ) :
    2 * supportSemiperimeter K ≤ ∑ i ∈ range n, ‖e i‖ + π * δ / 2 := by
  have hi := interval_integral_mono_continuous (by positivity : (0 : ℝ) ≤ 0 + π)
    (continuous_const.mul (continuous_angular_width hK))
    ((continuous_sum_abs_projection n e).add continuous_const) fun φ _ ↦ h φ
  simp only [Pi.mul_apply, Pi.add_apply] at hi
  rw [intervalIntegral.integral_const_mul, ← two_mul_semiperimeter_eq_width_int hK, intervalIntegral.integral_add
    ((continuous_sum_abs_projection n e).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_sum_abs_projection, intervalIntegral.integral_const, smul_eq_mul] at hi
  linarith

variable {V : Type} [Fintype V] [Nonempty V]

private theorem abs_sub_le_variation_sub (g : ℕ → ℝ) {a b} (h : a ≤ b) :
    |g b - g a| ≤ ∑ k ∈ range b, |g (k + 1) - g k| - ∑ k ∈ range a, |g (k + 1) - g k| := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    rw [sum_range_succ]
    linarith [abs_sub_le (g (b + 1)) (g b) (g a)]

theorem two_mul_abs_sub_le_closed_variation (g : ℕ → ℝ) {n i j : ℕ} (hn : g n = g 0) (hi : i ≤ n)
    (hj : j ≤ n) :
    2 * |g i - g j| ≤ ∑ k ∈ range n, |g (k + 1) - g k| := by
  wlog hij : i ≤ j generalizing i j
  · rw [abs_sub_comm]; exact this hj hi (by omega)
  have h1 := abs_sub_le_variation_sub g (Nat.zero_le i)
  have h2 := abs_sub_le_variation_sub g hij
  have h3 := abs_sub_le_variation_sub g hj
  rw [range_zero, sum_empty, sub_zero] at h1
  rw [hn] at h3
  linarith [abs_sub_le (g i) (g 0) (g j), abs_sub_comm (g i) (g j)]

def HasNonpositivePairingOnFixedTail (y : V → EuclideanPlane) θ p := p ∈ Set.range y ∧ ∀ v, directionalProjection θ (y v) ≤ directionalProjection θ p

omit [Fintype V] [Nonempty V] in
theorem HasNonpositivePairingOnFixedTail.le {y : V → EuclideanPlane} {θ θ' : ℝ} {p q} (hp : HasNonpositivePairingOnFixedTail y θ p) (hq : HasNonpositivePairingOnFixedTail y θ' q) :
    directionalProjection θ q ≤ directionalProjection θ p := by
  obtain ⟨v, rfl⟩ := hq.1
  exact hp.2 v

theorem HasNonpositivePairingOnFixedTail.support_eq_projection_of_maximizer {y : V → EuclideanPlane} {θ : ℝ} {p} (hp : HasNonpositivePairingOnFixedTail y θ p) :
    fixedPart (Set.range y) θ = directionalProjection θ p := by
  obtain ⟨v, rfl⟩ := hp.1
  exact le_antisymm (support_range_le_of_forall hp.2) (projection_le_support_range y v θ)

theorem exists_translate_dist_sq_eq_two_norm_sq (y : V → EuclideanPlane) : ∃ P : ℝ → EuclideanPlane, (∀ θ, HasNonpositivePairingOnFixedTail y θ (P θ)) ∧ P (2 * π) = P 0 := by
  choose v statusFlagWeight using fun f : EuclideanPlane → ℝ ↦ Finite.exists_max (f ∘ y)
  have h : directionalProjection (2 * π) = directionalProjection 0 := by funext p; simp [directionalProjection]
  exact ⟨fun θ ↦ y (v (directionalProjection θ)), fun θ ↦ ⟨⟨_, rfl⟩, statusFlagWeight (directionalProjection θ)⟩, congrArg (y ∘ v) h⟩

omit [Fintype V] [Nonempty V] in
theorem HasNonpositivePairingOnFixedTail.complement_le_of_element_le {y : V → EuclideanPlane} {φ a b : ℝ} {p q} (hp : HasNonpositivePairingOnFixedTail y a p) (hq : HasNonpositivePairingOnFixedTail y b q) (ha : φ ≤ a)
    (hab : a < b)
    (hb : b ≤ φ + π) : directionalProjection φ q ≤ directionalProjection φ p := by
  rcases ha.eq_or_lt with rfl | ha
  · exact hp.le hq
  have h1 := hp.le hq
  have h2 := hq.le hp
  have s1 := sin_pos_of_pos_of_lt_pi (sub_pos.2 hab) (by linarith)
  have s2 : 0 ≤ sin (b - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hInstantiatedEstimate : 0 ≤ sin (a - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have key : sin (b - a) * (directionalProjection φ q - directionalProjection φ p) =
      sin (b - φ) * (directionalProjection a q - directionalProjection a p) - sin (a - φ) * (directionalProjection b q - directionalProjection b p) := by
    simp only [directionalProjection, sin_sub]; ring
  nlinarith [mul_nonneg s2 (sub_nonneg.2 h1), mul_nonneg hInstantiatedEstimate (sub_nonneg.2 h2)]

/-- Unfolds the directional projection across successive angular intervals to control its total variation. -/
private def unfoldedProjection (f : ℝ → ℝ) φ M m θ :=
  if θ ≤ φ then f θ else if θ ≤ φ + π then 2 * M - f θ else 2 * M + 2 * m + f θ

open Set HasNonpositivePairingOnFixedTail in
omit [Nonempty V] in
/-- The absolute projection change between sampled maximizers is bounded by the increment of the unfolded projection function. -/
private theorem projection_step_le_unfolded_sub {y : V → EuclideanPlane} {P : ℝ → EuclideanPlane} (hP : ∀ θ, HasNonpositivePairingOnFixedTail y θ (P θ)) {φ a b}
    (hφ : φ ∈ Ico 0 π) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * π) :
    |directionalProjection φ (P b) - directionalProjection φ (P a)| ≤
      unfoldedProjection (fun θ ↦ directionalProjection φ (P θ)) φ (fixedPart (range y) φ) (fixedPart (range y) (φ + π)) b -
      unfoldedProjection (fun θ ↦ directionalProjection φ (P θ)) φ (fixedPart (range y) φ) (fixedPart (range y) (φ + π)) a := by
  have hM : ∀ θ, directionalProjection φ (P θ) ≤ fixedPart (range y) φ ∧
      -directionalProjection φ (P θ) ≤ fixedPart (range y) (φ + π) := fun θ ↦ by
    obtain ⟨v, statusFlagWeight⟩ := (hP θ).1
    rw [← statusFlagWeight, ← projection_add_pi]; exact ⟨projection_le_support_range y v φ, projection_le_support_range y v _⟩
  have hsub : ∀ p, directionalProjection (φ - π) p = -directionalProjection φ p := fun p ↦ by
    have := projection_add_pi (φ - π) p; rw [sub_add_cancel] at this; linarith
  have hProjectionMonoBeforeTurn : b ≤ φ → directionalProjection φ (P a) ≤ directionalProjection φ (P b) := fun h ↦ by
    have := complement_le_of_element_le (φ := φ - π) (hP a) (hP b) (by linarith [hφ.2]) hab (by linarith)
    rw [hsub, hsub] at this; linarith
  have down : φ < a → b ≤ φ + π → directionalProjection φ (P b) ≤ directionalProjection φ (P a) := fun h h' ↦
    complement_le_of_element_le (hP a) (hP b) h.le hab h'
  have hProjectionMonoAfterHalfTurn : φ + π < a → directionalProjection φ (P a) ≤ directionalProjection φ (P b) := fun h ↦ by
    have := complement_le_of_element_le (φ := φ + π) (hP a) (hP b) h.le hab (by linarith [hφ.1])
    rw [projection_add_pi, projection_add_pi] at this; linarith
  obtain ⟨hFirstConstraint, hSecondConstraint⟩ := hM a
  obtain ⟨hb1, hb2⟩ := hM b
  simp only [unfoldedProjection]
  rw [abs_le]
  rcases le_or_gt b φ with h1 | h1
  · rw [if_pos h1, if_pos (hab.le.trans h1)]; constructor <;> linarith [hProjectionMonoBeforeTurn h1]
  rcases le_or_gt a φ with h2 | h2
  · rw [if_neg (not_le.2 h1), if_pos h2]; split_ifs <;> constructor <;> linarith
  rw [if_neg (not_le.2 h1), if_neg (not_le.2 h2)]
  rcases le_or_gt b (φ + π) with h3 | h3
  · rw [if_pos h3, if_pos (hab.le.trans h3)]; constructor <;> linarith [down h2 h3]
  rw [if_neg (not_le.2 h3)]
  rcases le_or_gt a (φ + π) with h4 | h4
  · rw [if_pos h4]; constructor <;> linarith
  · rw [if_neg (not_le.2 h4)]; constructor <;> linarith [hProjectionMonoAfterHalfTurn h4]

open Set in
omit [Nonempty V] in
/-- An increasing angular sampling of a closed support-maximizer path has directional variation at most twice the width. -/
theorem sampled_projection_variation_le {y : V → EuclideanPlane} {P : ℝ → EuclideanPlane} (hP : ∀ θ, HasNonpositivePairingOnFixedTail y θ (P θ))
    (hP0 : P (2 * π) = P 0) {n : ℕ}
    {t : ℕ → ℝ} (ht : StrictMono t) (h0 : t 0 = 0) (hn : t n = 2 * π) (φ : ℝ) :
    ∑ i ∈ range n, |directionalProjection φ (P (t (i + 1)) - P (t i))| ≤
      2 * (fixedPart (range y) φ + fixedPart (range y) (φ + π)) := by
  have hper : Function.Periodic (fun φ ↦ ∑ i ∈ range n, |directionalProjection φ (P (t (i + 1)) - P (t i))| -
      2 * (fixedPart (range y) φ + fixedPart (range y) (φ + π))) π := fun φ ↦ by
    simp only [projection_add_pi, abs_neg, add_assoc, ← two_mul, support_periodic_two_pi (range y) φ]; ring
  rw [← sub_nonpos]
  obtain ⟨φ, hφ, e⟩ := hper.exists_mem_Ico₀ pi_pos φ
  refine e.trans_le (sub_nonpos.2 ?_)
  set C := unfoldedProjection (fun θ ↦ directionalProjection φ (P θ)) φ (fixedPart (range y) φ) (fixedPart (range y) (φ + π))
    with hC
  calc _ ≤ ∑ i ∈ range n, (C (t (i + 1)) - C (t i)) := sum_le_sum fun i hi ↦ by
        rw [projection_sub]
        exact projection_step_le_unfolded_sub hP hφ (h0 ▸ ht.monotone i.zero_le) (ht i.lt_succ_self)
          (hn ▸ ht.monotone (mem_range.1 hi))
    _ = C (t n) - C (t 0) := sum_range_sub (fun i ↦ C (t i)) n
    _ = _ := by
        rw [hn, h0, hC]
        simp only [unfoldedProjection]
        rw [if_neg (show ¬ 2 * π ≤ φ by linarith [hφ.2, pi_pos]),
          if_neg (show ¬ 2 * π ≤ φ + π by linarith [hφ.2]), if_pos hφ.1, hP0]
        ring

private theorem valuation_limit_comparison {n : ℕ} (hn : 0 < n) {θ} (hθ : θ ∈ Set.Ico 0 (2 * π)) :
    ∃ i ≤ n, dist θ (i * (2 * π / n)) ≤ 2 * π / n := by
  have hα := div_pos two_pi_pos (Nat.cast_pos.2 hn)
  refine ⟨⌊θ / (2 * π / n)⌋₊, Nat.floor_le_of_le ?_, ?_⟩
  · rw [div_le_iff₀ hα]
    have : (n : ℝ) * (2 * π / n) = 2 * π := by field_simp
    linarith [hθ.2]
  have h1 := Nat.floor_le (div_nonneg hθ.1 hα.le)
  have h2 := Nat.lt_floor_add_one (θ / (2 * π / n))
  rw [le_div_iff₀ hα] at h1
  rw [div_lt_iff₀ hα] at h2
  rw [dist_eq, abs_le]; constructor <;> nlinarith

open Set in
/-- A sampled closed polygon approximates the support uniformly with directional variation bounded by twice the width. -/
theorem exists_closed_support_approx_polygon (y : V → EuclideanPlane) {η : ℝ} (hη : 0 < η) : ∃ (n : ℕ) (p : ℕ → EuclideanPlane), p n = p 0 ∧
    (∀ φ, ∑ i ∈ range n, |directionalProjection φ (p (i + 1) - p i)| ≤
      2 * (fixedPart (range y) φ + fixedPart (range y) (φ + π))) ∧
    ∀ θ, ∃ i ≤ n, fixedPart (range y) θ ≤ directionalProjection θ (p i) + η := by
  obtain ⟨R, hR, hy⟩ := (is_bounded_finite_point_range y).exists_pos_norm_le
  obtain ⟨P, hP, hP0⟩ := exists_translate_dist_sq_eq_two_norm_sq y
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * R * (2 * π) / η)
  have hCardNatPos := (div_pos (by positivity) hη).trans hn
  set α := 2 * π / n with hAngularStepFormula
  have hα := div_pos two_pi_pos hCardNatPos
  have hnα : (n : ℝ) * α = 2 * π := by rw [hAngularStepFormula]; field_simp
  have hR' : 4 * R * α < η := by
    rw [div_lt_iff₀ hη] at hn
    have := congrArg (4 * R * ·) hnα
    nlinarith
  refine ⟨n, fun i ↦ P (i * α), by simp [hnα, hP0], fun φ ↦ ?_, fun θ ↦ ?_⟩
  · exact sampled_projection_variation_le hP hP0 (t := fun i ↦ i * α)
      (fun a b h ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.2 h) hα) (by simp) hnα φ
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos θ 0
  rw [zero_add] at hk
  obtain ⟨i, hi, hd⟩ := valuation_limit_comparison (Nat.cast_pos.1 hCardNatPos) hk
  rw [← hAngularStepFormula] at hd
  have e : ∀ q, directionalProjection θ q = directionalProjection (θ - k • (2 * π)) q := fun q ↦ by
    simp [directionalProjection, zsmul_eq_mul, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  refine ⟨i, hi, support_range_le_of_forall fun v ↦ ?_⟩
  simp only [e]
  have h1 := projection_le_angle_lipschitz (θ - k • (2 * π)) (i * α) (y v)
  have h2 := projection_le_angle_lipschitz (i * α) (θ - k • (2 * π)) (P (i * α))
  rw [dist_comm] at h2
  have h3 := (hP (i * α)).2 v
  have hDenominatorCondition := dist_nonneg (x := θ - k • (2 * π)) (y := (i : ℝ) * α)
  linarith [mul_le_mul (hy _ ⟨v, rfl⟩) hd hDenominatorCondition hR.le, mul_le_mul (hy _ (hP (i * α)).1) hd hDenominatorCondition hR.le]

end Shukta.FourPointObstruction.PlanarPerimeterGeometry
end
end
@[expose] public section

open Finset Filter Topology

namespace Shukta

namespace Flat
open TensorValuations TensorValuations.PlanarSupport FourPointObstruction.PlanarPerimeterGeometry Real
variable {V : Type} [Fintype V] [Nonempty V]

omit [Nonempty V] in
private theorem flat_perimeter_eq_range_semiperimeter (y : V → EuclideanPlane) : halfSupportIntegral y = supportSemiperimeter (Set.range y) := by
  simp [halfSupportIntegral, supportSemiperimeter, support_range_eq_iSup]

open Set in
theorem flat_perimeter_neg (y : V → EuclideanPlane) : halfSupportIntegral (fun v ↦ -y v) = halfSupportIntegral y := by
  have h θ : fixedPart (range fun v ↦ -y v) θ = fixedPart (range y) (θ + π) := by
    simp [support_range_eq_iSup, cos_add_pi, sin_add_pi]
  rw [flat_perimeter_eq_range_semiperimeter, flat_perimeter_eq_range_semiperimeter, supportSemiperimeter, supportSemiperimeter]
  simp_rw [h]
  rw [intervalIntegral.integral_comp_add_right (fixedPart (range y)), zero_add, add_comm (2 * π),
    (support_periodic_two_pi _).intervalIntegral_add_eq π 0, zero_add]

private noncomputable def primeReductionLift (y : V → EuclideanPlane) (δ : ℝ) (q : V × Bool × Bool) :=
  y q.1 + !₂[if q.2.1 then δ else -δ, if q.2.2 then δ else -δ]

omit [Nonempty V] in
private theorem projection_add_le_box_support (y : V → EuclideanPlane) {δ : ℝ} (hδ : 0 ≤ δ) v θ :
    directionalProjection θ (y v) + δ ≤ fixedPart (Set.range (primeReductionLift y δ)) θ := by
  have key (x : ℝ) : (if decide (0 ≤ x) then δ else -δ) * x = δ * |x| := by
    by_cases h : 0 ≤ x
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (not_le.mp h)]
  have h1 : 1 ≤ |cos θ| + |sin θ| := by
    nlinarith [sq_abs (cos θ), sq_abs (sin θ), sin_sq_add_cos_sq θ, abs_nonneg (cos θ),
      abs_nonneg (sin θ)]
  have := projection_le_support_range (primeReductionLift y δ) (v, decide (0 ≤ cos θ), decide (0 ≤ sin θ)) θ
  simp only [primeReductionLift, projection_add, projection_apply_pair, key] at this
  nlinarith

private theorem box_thickening_semiperimeter_le (y : V → EuclideanPlane) {δ : ℝ} (hδ : 0 ≤ δ) :
    supportSemiperimeter (Set.range (primeReductionLift y δ)) ≤ supportSemiperimeter (Set.range y) + π * (2 * δ) := by
  refine semiperimeter_le_of_support_offset (is_bounded_finite_point_range _) (is_bounded_finite_point_range y) 0 (2 * δ) fun θ ↦ ?_
  have hb (b : Bool) (x : ℝ) (hx : |x| ≤ 1) : (if b then δ else -δ) * x ≤ δ := by
    cases b <;> simp <;> nlinarith [(abs_le.mp hx).1, (abs_le.mp hx).2]
  refine support_range_le_of_forall fun q ↦ ?_
  simp only [primeReductionLift, projection_add, projection_apply_pair, projection_zero]
  linarith [projection_le_support_range y q.1 θ, hb q.2.1 _ (abs_cos_le_one θ), hb q.2.2 _ (abs_sin_le_one θ)]

/-- A closed polygon contains the point family in its convex hull and has length arbitrarily close to twice its semiperimeter from above. -/
theorem exists_enclosing_polygon_length_le (y : V → EuclideanPlane) {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (v : ℕ → EuclideanPlane),
    Set.range y ⊆ convexHull ℝ (v '' Set.Iic n) ∧
    ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) ≤ 2 * (halfSupportIntegral y + ε) := by
  have hδ : 0 ≤ ε / (2 * π) := by positivity
  obtain ⟨n, p, hpn, hVarBound, hLocalPairingEstimate⟩ :=
    exists_closed_support_approx_polygon (primeReductionLift y (ε / (2 * π))) (by positivity : 0 < ε / (2 * π))
  refine ⟨n, p, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine mem_convex_hull_of_projection_le ((Set.finite_Iic n).image p) fun θ ↦ ?_
    obtain ⟨i, hi, h⟩ := hLocalPairingEstimate θ
    exact ⟨p i, ⟨i, hi, rfl⟩, by linarith [projection_add_le_box_support y hδ v θ]⟩
  · have hs : ∑ i ∈ range n, dist (p i) (p (i + 1)) = ∑ i ∈ range n, ‖p (i + 1) - p i‖ :=
      sum_congr rfl fun i _ ↦ by rw [dist_comm, dist_eq_norm]
    have e : π * (2 * (ε / (2 * π))) = ε := by field_simp
    rw [hpn, dist_self, add_zero, flat_perimeter_eq_range_semiperimeter, hs]
    linarith [box_thickening_semiperimeter_le y hδ, sum_norm_le_of_projected_variation (is_bounded_finite_point_range _) hVarBound]

private theorem exists_width_eq_midpoint_projection y θ : ∃ q : V × V,
    fixedPart (Set.range y) θ + fixedPart (Set.range y) (θ + π) =
      2 * directionalProjection θ (midpoint ℝ (y q.1) (-y q.2)) := by
  obtain ⟨P, hP, -⟩ := exists_translate_dist_sq_eq_two_norm_sq y
  obtain ⟨⟨u, hu⟩, -⟩ := hP θ
  obtain ⟨⟨w, hw⟩, -⟩ := hP (θ + π)
  refine ⟨(u, w), ?_⟩
  rw [(hP θ).support_eq_projection_of_maximizer, (hP (θ + π)).support_eq_projection_of_maximizer, ← hu, ← hw, projection_add_pi]
  simp [directionalProjection, midpoint_eq_smul_add]
  ring

omit [Fintype V] [Nonempty V] in
private theorem four_mul_projection_signed_sum_le {n} (e : Fin n → EuclideanPlane) (b : Fin n → Bool) θ :
    4 * directionalProjection θ (-(∑ i, (1 / 4 : ℝ) • e i) + ∑ i, (if b i then (1 / 2 : ℝ) • e i else 0)) ≤
      ∑ i, |directionalProjection θ (e i)| := by
  let L : EuclideanPlane →+ ℝ := AddMonoidHom.mk' (directionalProjection θ) (projection_add θ)
  have hL (p : EuclideanPlane) : directionalProjection θ p = L p := rfl
  have h (i : Fin n) : 4 * directionalProjection θ (if b i then (1 / 2 : ℝ) • e i else 0) -
      4 * directionalProjection θ ((1 / 4 : ℝ) • e i) ≤ |directionalProjection θ (e i)| := by
    split_ifs <;> simp only [projection_smul, projection_zero] <;>
      linarith [le_abs_self (directionalProjection θ (e i)), neg_le_abs (directionalProjection θ (e i))]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ ↦ h i)
  simp only [hL, map_add, map_neg, map_sum]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  ring

open Set in
/-- The convex hull of the midpoint differences contains a translated zonotope with total generator length arbitrarily close to the original semiperimeter. -/
theorem exists_zonotope_inside_symmetrization y {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : EuclideanPlane) (s : Fin n → EuclideanPlane),
    (∀ b : Fin n → Bool, c + ∑ i, (if b i then s i else 0) ∈
      convexHull ℝ (range fun p : V × V ↦ midpoint ℝ (y p.1) (-y p.2))) ∧
      halfSupportIntegral y - ε ≤ ∑ i, ‖s i‖ := by
  obtain ⟨n, p, hpn, hVarBound, hLocalPairingEstimate⟩ := exists_closed_support_approx_polygon y (by positivity : 0 < ε / π)
  set e : Fin n → EuclideanPlane := fun i ↦ p (i + 1) - p i
  have hsum (f : EuclideanPlane → ℝ) : ∑ i, f (e i) = ∑ i ∈ range n, f (p (i + 1) - p i) :=
    Fin.sum_univ_eq_sum_range (fun i ↦ f (p (i + 1) - p i)) n
  refine ⟨n, -(∑ i, (1 / 4 : ℝ) • e i), fun i ↦ (1 / 2 : ℝ) • e i, fun b ↦ ?_, ?_⟩
  · refine mem_convex_hull_of_projection_le (finite_range _) fun θ ↦ ?_
    obtain ⟨q, hq⟩ := exists_width_eq_midpoint_projection y θ
    refine ⟨_, ⟨q, rfl⟩, ?_⟩
    have := four_mul_projection_signed_sum_le e b θ
    rw [hsum fun x ↦ |directionalProjection θ x|] at this
    linarith [hVarBound θ]
  · have hw (φ : ℝ) : 2 * (fixedPart (range y) φ + fixedPart (range y) (φ + π)) ≤
        ∑ i ∈ range n, |directionalProjection φ (p (i + 1) - p i)| + 4 * (ε / π) := by
      obtain ⟨i, hi, h1⟩ := hLocalPairingEstimate φ
      obtain ⟨j, hj, h2⟩ := hLocalPairingEstimate (φ + π)
      have := two_mul_abs_sub_le_closed_variation (fun k ↦ directionalProjection φ (p k)) (congrArg (directionalProjection φ) hpn) hi hj
      simp only [← projection_sub, projection_add_pi] at this h2
      linarith [le_abs_self (directionalProjection φ (p i - p j)), projection_sub φ (p i) (p j)]
    have e2 : π * (4 * (ε / π)) / 2 = 2 * ε := by field_simp; ring
    simp only [norm_smul, ← mul_sum, hsum (‖·‖), flat_perimeter_eq_range_semiperimeter]
    norm_num
    linarith [two_semiperimeter_le_of_width_bound (is_bounded_finite_point_range y) hw]

end Flat

namespace Flat
variable (F : Flat) {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

private theorem convex_flat_growth : ConvexOn ℝ Set.univ fun y : V → EuclideanPlane ↦ F.g y := by
  convert (F.convex_on_val_placement (equalityTensor (A := Bool) (univ : Finset V))).smul
    (inv_nonneg.2 (Real.log_nonneg one_le_two)) using 2 with y
  simp [TensorValuation.g, div_eq_inv_mul]

private theorem flat_growth_translate (y : V → EuclideanPlane) c : F.g (fun v ↦ y v + c) = F.g y :=
  congrArg (· / Real.log 2) (F.val_translate_eq (placeTensor (equalityTensor (A := Bool) (univ : Finset V)) y) c)

/-- Flat growth on a family supported in the union plus growth on one supported in the intersection is at most the original sum. -/
private theorem flat_growth_submodular_ranges {W Z} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z]
    [Nonempty Z] {y : V → EuclideanPlane} {y' : V' → EuclideanPlane} {w : W → EuclideanPlane} {z : Z → EuclideanPlane}
    (hw : Set.range w ⊆ Set.range y ∪ Set.range y')
    (hz : Set.range z ⊆ Set.range y ∩ Set.range y') : F.g w + F.g z ≤ F.g y + F.g y' := by
  classical
  let u := Sum.elim y y'
  let S := univ.filter fun a ↦ u a ∈ Set.range y
  let T := univ.filter fun a ↦ u a ∈ Set.range y'
  obtain ⟨i⟩ := ‹Nonempty Z›
  obtain ⟨⟨v, statusFlagWeight⟩, hv'⟩ := hz (Set.mem_range_self i)
  refine le_trans (add_le_add (F.g_le_of_range_subset ?_) (F.g_le_of_range_subset ?_))
    ((F.g_union_add_inter_le u S T ⟨Sum.inl v, ?_⟩).trans (add_le_add (F.g_le_of_range_subset ?_) (F.g_le_of_range_subset ?_)))
  · rintro _ ⟨j, rfl⟩
    rcases hw (Set.mem_range_self j) with ⟨v, statusFlagWeight⟩ | ⟨v, statusFlagWeight⟩
    · exact ⟨⟨Sum.inl v, by simp [S, T, u]⟩, statusFlagWeight⟩
    · exact ⟨⟨Sum.inr v, by simp [S, T, u]⟩, statusFlagWeight⟩
  · rintro _ ⟨j, rfl⟩
    obtain ⟨⟨v, statusFlagWeight⟩, hv'⟩ := hz (Set.mem_range_self j)
    refine ⟨⟨Sum.inl v, ?_⟩, statusFlagWeight⟩
    simp only [S, T, u, mem_inter, mem_filter, mem_univ, true_and, Sum.elim_inl]
    exact ⟨Set.mem_range_self v, statusFlagWeight ▸ hv'⟩
  · simp only [S, T, u, mem_inter, mem_filter, mem_univ, true_and, Sum.elim_inl]
    exact ⟨Set.mem_range_self v, statusFlagWeight ▸ hv'⟩
  · rintro _ ⟨⟨a, ha⟩, rfl⟩
    exact (mem_filter.1 ha).2
  · rintro _ ⟨⟨a, ha⟩, rfl⟩
    exact (mem_filter.1 ha).2

open Set in
theorem flat_growth_le_of_convex_hull {y : V → EuclideanPlane} {y' : V' → EuclideanPlane} (h : range y ⊆ convexHull ℝ (range y')) :
    F.g y ≤ F.g y' := by
  refine (convexHull_min (s := univ.pi fun _ : V ↦ range y') (fun x hx ↦ ?_)
    ((F.convex_flat_growth).convex_le (F.g y')) (mem_convexHull_pi fun v _ ↦ h (mem_range_self v))).2
  exact ⟨trivial, F.g_le_of_range_subset (range_subset_iff.2 fun v ↦ hx v trivial)⟩

theorem two_growth_le_closed_polygon_length (n : ℕ) (v : ℕ → EuclideanPlane) :
    2 * F.g (fun i : Fin (n + 1) ↦ v i) ≤
      ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) := by
  induction n with
  | zero =>
    have h : F.g (fun i : Fin (0 + 1) ↦ v i) ≤ F.d (v 0) (v 0) :=
      F.g_le_of_range_subset (by rintro _ ⟨i, rfl⟩; exact ⟨0, by fin_cases i; rfl⟩)
    rw [F.tensor_distance_self] at h
    simp only [range_zero, sum_empty, dist_self, zero_add]
    linarith
  | succ n ih =>
    have h3 := F.two_mul_g_le_perimeter (v 0) (v n) (v (n + 1))
    have hz : F.g ![v 0, v n] = dist (v 0) (v n) := F.d_eq_euclidean_dist _ _
    rw [F.d_eq_euclidean_dist, F.d_eq_euclidean_dist, F.d_eq_euclidean_dist] at h3
    have hs : F.g (fun i : Fin (n + 1 + 1) ↦ v i) + F.g ![v 0, v n] ≤
        F.g (fun i : Fin (n + 1) ↦ v i) + F.g ![v 0, v n, v (n + 1)] := by
      refine F.flat_growth_submodular_ranges ?_ ?_
      · rintro _ ⟨i, rfl⟩
        cases i using Fin.lastCases with
        | last => exact Or.inr ⟨2, by simp⟩
        | cast j => exact Or.inl ⟨j, by simp⟩
      · rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact ⟨⟨0, by simp⟩, 0, by simp⟩
        · exact ⟨⟨Fin.last n, by simp⟩, 1, by simp⟩
    rw [sum_range_succ]
    linarith [dist_comm (v n) (v 0)]

/-- Evaluates growth on the family formed by successive translates along the chosen vector. -/
private noncomputable def translatedFamilyGrowth (y : V → EuclideanPlane) (s : EuclideanPlane) n :=
  F.g fun p : V × Fin (n + 1) ↦ y p.1 + (p.2 : ℝ) • s

private theorem translated_family_growth_concave [Nonempty V] (y : V → EuclideanPlane) s (n : ℕ) :
    F.translatedFamilyGrowth y s (n + 2) + F.translatedFamilyGrowth y s n ≤ 2 * F.translatedFamilyGrowth y s (n + 1) := by
  have h : F.translatedFamilyGrowth y s (n + 2) + F.g (fun p : V × Fin (n + 1) ↦ y p.1 + (p.2 : ℝ) • s + s) ≤
      F.translatedFamilyGrowth y s (n + 1) + F.g (fun p : V × Fin (n + 1 + 1) ↦ y p.1 + (p.2 : ℝ) • s + s) := by
    refine F.flat_growth_submodular_ranges (y := fun p : V × Fin (n + 1 + 1) ↦ y p.1 + (p.2 : ℝ) • s)
      (w := fun p : V × Fin (n + 2 + 1) ↦ y p.1 + (p.2 : ℝ) • s) ?_ ?_
    · rintro _ ⟨⟨v, j⟩, rfl⟩
      cases j using Fin.cases with
      | zero => exact Or.inl ⟨(v, 0), by simp⟩
      | succ k => exact Or.inr ⟨(v, k), by simp [add_smul, add_assoc]⟩
    · rintro _ ⟨⟨v, j⟩, rfl⟩
      exact ⟨⟨(v, j.succ), by simp [add_smul, add_assoc]⟩, (v, j.castSucc), by simp⟩
  have e1 : F.g (fun p : V × Fin (n + 1 + 1) ↦ y p.1 + (p.2 : ℝ) • s + s) = F.translatedFamilyGrowth y s (n + 1) :=
    F.flat_growth_translate _ s
  have e2 : F.g (fun p : V × Fin (n + 1) ↦ y p.1 + (p.2 : ℝ) • s + s) = F.translatedFamilyGrowth y s n :=
    F.flat_growth_translate _ s
  linarith

private theorem translated_family_growth_le_linear [Nonempty V] (y : V → EuclideanPlane) s n :
    F.translatedFamilyGrowth y s n ≤ F.translatedFamilyGrowth y s 0 + n * (F.translatedFamilyGrowth y s 1 - F.translatedFamilyGrowth y s 0) := by
  suffices h : F.translatedFamilyGrowth y s (n + 1) - F.translatedFamilyGrowth y s n ≤ F.translatedFamilyGrowth y s 1 - F.translatedFamilyGrowth y s 0 ∧
      F.translatedFamilyGrowth y s n ≤ F.translatedFamilyGrowth y s 0 + n * (F.translatedFamilyGrowth y s 1 - F.translatedFamilyGrowth y s 0) from h.2
  induction n with
  | zero => simp
  | succ n ih =>
    have h := F.translated_family_growth_concave y s n
    push_cast
    constructor <;> linarith [ih.1, ih.2]

private theorem mul_norm_le_translated_family_growth [Nonempty V] (y : V → EuclideanPlane) s n :
    n * ‖s‖ ≤ F.translatedFamilyGrowth y s n := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h := F.pair_dist_le_g (fun p : V × Fin (n + 1) ↦ y p.1 + (p.2 : ℝ) • s) (v, Fin.last n) (v, 0)
  rw [F.d_eq_euclidean_dist] at h
  simp [dist_eq_norm, norm_smul] at h
  exact h

theorem growth_add_norm_le_translate_union [Nonempty V] (y : V → EuclideanPlane) s :
    F.g y + ‖s‖ ≤ F.g fun p : V × Bool ↦ y p.1 + if p.2 then s else 0 := by
  have h0 : F.g y ≤ F.translatedFamilyGrowth y s 0 := F.g_le_of_range_subset (by rintro _ ⟨v, rfl⟩; exact ⟨(v, 0), by simp⟩)
  have h1 : F.translatedFamilyGrowth y s 1 ≤ F.g fun p : V × Bool ↦ y p.1 + if p.2 then s else 0 := by
    refine F.g_le_of_range_subset ?_
    rintro _ ⟨⟨v, j⟩, rfl⟩
    fin_cases j
    · exact ⟨(v, false), by simp⟩
    · exact ⟨(v, true), by simp⟩
  have hs : ‖s‖ ≤ F.translatedFamilyGrowth y s 1 - F.translatedFamilyGrowth y s 0 := by
    by_contra! hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (F.translatedFamilyGrowth y s 0 / (‖s‖ - (F.translatedFamilyGrowth y s 1 - F.translatedFamilyGrowth y s 0)))
    rw [div_lt_iff₀ (by linarith)] at hn
    nlinarith [F.mul_norm_le_translated_family_growth y s n, F.translated_family_growth_le_linear y s n]
  linarith

open Fin in
theorem sum_norm_le_zonotope_growth {n} c (s : Fin n → EuclideanPlane) :
    ∑ i, ‖s i‖ ≤ F.g fun b : Fin n → Bool ↦ c + ∑ i, (if b i then s i else 0) := by
  induction n with
  | zero => rw [univ_eq_empty, sum_empty]; exact F.triple_valuation_exponent_nonneg _
  | succ n ih =>
    calc ∑ i, ‖s i‖ = ‖s 0‖ + ∑ i : Fin n, ‖s i.succ‖ := sum_univ_succ _
      _ ≤ F.g (fun b : Fin n → Bool ↦ c + ∑ i, (if b i then s i.succ else 0)) + ‖s 0‖ := by
        linarith [ih fun i ↦ s i.succ]
      _ ≤ _ := F.growth_add_norm_le_translate_union _ (s 0)
      _ ≤ _ := F.g_le_of_range_subset (by
        rintro _ ⟨⟨b, t⟩, rfl⟩
        refine ⟨(cons t b : Fin (n + 1) → Bool), ?_⟩
        simp only [sum_univ_succ, cons_zero, cons_succ]
        abel)

open Set in
theorem flat_growth_midpoint_le [Nonempty V] [Nonempty V'] y y' :
    F.g (fun p : V × V' ↦ midpoint ℝ (y p.1) (y' p.2)) ≤ (F.g y + F.g y') / 2 := by
  have h := (F.convex_flat_growth (V := V × V')).2 (mem_univ fun p ↦ y p.1)
    (mem_univ fun p ↦ y' p.2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have e : ((1 / 2 : ℝ) • (fun p : V × V' ↦ y p.1) + (1 / 2 : ℝ) • fun p : V × V' ↦ y' p.2) =
      fun p ↦ midpoint ℝ (y p.1) (y' p.2) := by
    funext p
    simp [midpoint_eq_smul_add, smul_add]
  have h1 : F.g (fun p : V × V' ↦ y p.1) ≤ F.g y :=
    F.g_le_of_range_subset (range_subset_iff.2 fun p ↦ ⟨p.1, rfl⟩)
  have h2 : F.g (fun p : V × V' ↦ y' p.2) ≤ F.g y' :=
    F.g_le_of_range_subset (range_subset_iff.2 fun p ↦ ⟨p.2, rfl⟩)
  simp only [e, smul_eq_mul] at h
  linarith

theorem flat_growth_le_perimeter [Nonempty V] (y : V → EuclideanPlane) : F.g y ≤ halfSupportIntegral y := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, v, hy, statusFlagWeight⟩ := exists_enclosing_polygon_length_le y hε
  have e : v '' Set.Iic n = Set.range fun i : Fin (n + 1) ↦ v i := by
    ext p
    simp [Fin.exists_iff]
  rw [e] at hy
  linarith [F.flat_growth_le_of_convex_hull hy, F.two_growth_le_closed_polygon_length n v]

/-- Flat growth of a finite nonempty planar family equals its support semiperimeter. -/
theorem flat_growth_eq_perimeter [Nonempty V] (y : V → EuclideanPlane) : F.g y = halfSupportIntegral y := by
  refine le_antisymm (F.flat_growth_le_perimeter y) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨n, c, s, hs, hV⟩ := exists_zonotope_inside_symmetrization y (half_pos hε)
  have h2 := F.flat_growth_le_of_convex_hull (Set.range_subset_iff.2 hs)
  have h4 := F.flat_growth_le_perimeter fun v ↦ -y v
  rw [flat_perimeter_neg] at h4
  linarith [F.sum_norm_le_zonotope_growth c s, F.flat_growth_midpoint_le y fun v ↦ -y v]

end Flat

/-- Derives the existence of an extremal flat package from the flat-existence hypothesis. -/
theorem HasTensorApproximationObstruction.nonempty_extremal_flat_package (h : HasTensorApproximationObstruction) : Nonempty MinimalFlatValuationData :=
  HasRealizingFlatValuation.nonempty_extremal_flat_package h.implies_four_point_violation.proj_plane_conv_norm_sq_le

end Shukta
end
end
