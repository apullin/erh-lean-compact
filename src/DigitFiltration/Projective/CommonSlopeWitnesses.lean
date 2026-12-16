module

public import DigitFiltration.Projective.RationalSupportLimits
public import DigitFiltration.Projective.StarNormBounds
import DigitFiltration.Projective.OffDiagonalConvolution
import DigitFiltration.Projective.MixedLineConvolution

/-! Constructs common slope witnesses from extremal norm bounds and derives mixed line pairing and three-point degree comparisons. -/

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.ProjectiveComparison
open MetricCone CompleteCAT0Space PolynomialFiltrations
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {N : Finset (OnePoint K)} {x y z₀ : OnePoint K → DigitFiltration M} {d m : ℝ} {φ w η : FrobeniusFamilyFiltration p M}

open CompletedFamilyFiltration in
theorem inner_prod_le_slope_sub_of_dist_sq {s : OnePoint K} {z z' : DigitFiltration M} {ξ : FrobeniusFamilyFiltration p M}
    (h : dist z z' ^ 2 + radialNorm ξ ^ 2 ≤ 2 * (asymptoticJetPairing s z' ξ - asymptoticJetPairing s z ξ)) (η : FrobeniusFamilyFiltration p M) :
    conePairing ξ η ≤ asymptoticJetPairing s z' η - asymptoticJetPairing s z η := by
  have e : √(dist z z' ^ 2 + radialNorm ξ ^ 2 - 2 * (asymptoticJetPairing s z' ξ - asymptoticJetPairing s z ξ)) = 0 :=
    Real.sqrt_eq_zero'.2 (by linarith)
  simpa [e] using pairing_sub_ge_inner_sub_error ξ η s z z'

theorem degree_le_zero_of_conv_eq_zero (h₀ : radialNorm (complexPlaceFourierKernel p N z₀) = 0) (hη : η.HasFiniteFiltrationDegree) : CompletedFamilyFiltration.divisorDegree N z₀ η ≤ 0 := by
  have := abs_cone_pairing_le_mul_norm η (complexPlaceFourierKernel p N z₀)
  rw [h₀, mul_zero] at this
  linarith [(projective_limit_is_objective_support p N z₀).le η hη, le_abs_self (conePairing η (complexPlaceFourierKernel p N z₀))]

open CompletedFamilyFiltration in
theorem degree_sub_eq_sum_slope_sub N (x y : OnePoint K → DigitFiltration M) (η : FrobeniusFamilyFiltration p M) :
    divisorDegree N x η - divisorDegree N y η = ∑ v ∈ N, (asymptoticJetPairing v (x v) η - asymptoticJetPairing v (y v) η) := by
  rw [divisorDegree, divisorDegree, Finset.sum_sub_distrib]
  ring

theorem norm_sq_sub_dist_mul_le_slope (hw : IsOppositeFamilyExtremizer N y m w) {v} (statusFlagWeight : v ∈ N) z :
    m ^ 2 - dist (y v) z * m ≤ CompletedFamilyFiltration.asymptoticJetPairing v z w := by
  have := CompletedFamilyFiltration.slope_pairing_sub_le_dist_mul_norm w v (y v) z
  rw [hw.con v statusFlagWeight, hw.norm] at this
  linarith

open CompletedFamilyFiltration in
theorem smul_witness_inner_prod_le_slope (hw : IsOppositeFamilyExtremizer N y m w) {v} (statusFlagWeight : v ∈ N) (hn : radialNorm (y v) = m) {θ : ℝ≥0}
    (hθ : θ ≤ 1) η : θ * conePairing w η ≤ asymptoticJetPairing v (θ • y v) η := by
  have hc := slope_pairing_has_pairing_properties w v 0 (y v) θ ⟨θ.coe_nonneg, hθ⟩
  simp only [geodesic_interpolate_eq_box _ _ ⟨θ.coe_nonneg, hθ⟩, smul_cone_origin, box_zero_left,
    Real.toNNReal_coe, completed_filtration_pairing_zero, hw.con v statusFlagWeight, mul_zero, zero_add] at hc
  have := inner_prod_le_slope_sub_of_dist_sq (s := v) (z := 0) (z' := θ • y v) (ξ := θ • w) (by
    rw [dist_comm, show dist (θ • y v) 0 = θ * m from (radial_norm_smul θ (y v)).trans (by rw [hn]),
      radial_norm_smul, hw.norm,
      completed_filtration_pairing_smul, completed_filtration_pairing_smul, completed_filtration_pairing_zero]
    nlinarith [mul_le_mul_of_nonneg_left hc θ.2]) η
  rwa [cone_pairing_smul_left, completed_filtration_pairing_zero, sub_zero] at this

open CompletedFamilyFiltration in
/-- Records a witness for equal length perturbations of a zero convolution whose slopes all attain the same value. -/
structure HasCommonSlopeWitness (N : Finset (OnePoint K)) (z₀ x : OnePoint K → DigitFiltration M) (d : ℝ) (φ : FrobeniusFamilyFiltration p M) :
    Prop where
  base_convolution_norm_eq_zero : radialNorm (complexPlaceFourierKernel p N z₀) = 0
  eventually_preserved_condition : ∀ v ∈ N, dist (z₀ v) (x v) = d
  fin : φ.HasFiniteFiltrationDegree
  norm : radialNorm φ = d
  deg : divisorDegree N z₀ φ = 0
  slope : ∀ v ∈ N, asymptoticJetPairing v (x v) φ - asymptoticJetPairing v (z₀ v) φ = d ^ 2

open Finset CompletedFamilyFiltration in
/-- A configuration with zero initial convolution and maximal perturbed norm has a common slope witness. -/
theorem exists_common_slope_witness_of_norm (hN : 0 < N.card) (h₀ : radialNorm (complexPlaceFourierKernel p N z₀) = 0)
    (hd : ∀ v ∈ N, dist (z₀ v) (x v) = d) (hS : radialNorm (complexPlaceFourierKernel p N x) = N.card * d) :
    ∃ φ : FrobeniusFamilyFiltration p M, HasCommonSlopeWitness N z₀ x d φ := by
  have hk : (0 : ℝ) < N.card := by exact_mod_cast hN
  have H := projective_limit_is_objective_support p N x
  set φ := ((N.card : ℝ≥0)⁻¹) • complexPlaceFourierKernel p N x with hφ
  have hn : radialNorm φ = d := by rw [hφ, radial_norm_smul, hS]; push_cast; field_simp
  have hx : divisorDegree N x φ = N.card * d ^ 2 := by
    rw [hφ, filtration_objective_smul, H.eq, hS]; push_cast; field_simp
  have hle := fun v statusFlagWeight ↦ by
    have := slope_pairing_sub_le_dist_mul_norm φ v (x v) (z₀ v)
    rwa [dist_comm, hd v statusFlagWeight, hn, ← sq] at this
  have e := degree_sub_eq_sum_slope_sub N x z₀ φ
  have h0 := degree_le_zero_of_conv_eq_zero h₀ (H.fin.smul ((N.card : ℝ≥0)⁻¹))
  have hs := sum_le_sum hle
  rw [sum_const, nsmul_eq_mul] at hs
  refine ⟨φ, h₀, hd, H.fin.smul _, hn, by linarith, (sum_eq_sum_iff_of_le hle).1 ?_⟩
  rw [sum_const, nsmul_eq_mul]
  linarith

namespace HasCommonSlopeWitness
variable (h : HasCommonSlopeWitness N z₀ x d φ)
include h

theorem upperRayWithBot {v} (statusFlagWeight : v ∈ N) η :
    conePairing φ η ≤ CompletedFamilyFiltration.asymptoticJetPairing v (x v) η - CompletedFamilyFiltration.asymptoticJetPairing v (z₀ v) η :=
  inner_prod_le_slope_sub_of_dist_sq (by rw [h.eventually_preserved_condition v statusFlagWeight, h.norm, h.slope v statusFlagWeight]; linarith) η

open CompletedFamilyFiltration Finset in
private theorem projective_support_eq_smul_extremizer {z : OnePoint K → DigitFiltration M} {θ : ℝ≥0} (hz : ∀ v ∈ N, dist (z v) (z₀ v) ≤ θ * d ∧
    θ * d ^ 2 ≤ asymptoticJetPairing v (z v) φ - asymptoticJetPairing v (z₀ v) φ) : complexPlaceFourierKernel p N z = (N.card * θ) • φ := by
  have H := projective_limit_is_objective_support p N z
  have hn := radial_norm_nonneg (complexPlaceFourierKernel p N z)
  have hk : (0 : ℝ) ≤ N.card * θ := by positivity
  have s1 := sum_le_sum fun v statusFlagWeight ↦ (slope_pairing_sub_le_dist_mul_norm (complexPlaceFourierKernel p N z) v (z v) (z₀ v)).trans
    (mul_le_mul_of_nonneg_right (hz v statusFlagWeight).1 hn)
  have s2 := sum_le_sum fun v statusFlagWeight ↦ (hz v statusFlagWeight).2
  rw [sum_const, nsmul_eq_mul] at s1 s2
  have ha : radialNorm (complexPlaceFourierKernel p N z) ≤ N.card * θ * d := by
    nlinarith [H.eq, mul_nonneg hk (h.norm ▸ radial_norm_nonneg φ), degree_sub_eq_sum_slope_sub N z z₀ (complexPlaceFourierKernel p N z),
      degree_le_zero_of_conv_eq_zero h.base_convolution_norm_eq_zero H.fin]
  refine (H.saturated_eq_of_le_of_rank_le (h.fin.smul _) ?_).symm
  rw [filtration_objective_smul, radial_norm_smul, h.norm]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left (show N.card * (θ * d ^ 2) ≤ divisorDegree N z φ by
    linarith [h.deg, degree_sub_eq_sum_slope_sub N z z₀ φ]) hk, pow_le_pow_left₀ hn ha 2]

open CompletedFamilyFiltration in
/-- Convolving the pointwise interpolants produces the common slope witness scaled by the interpolation parameter and the number of points. -/
theorem conv_interpolation_eq_smul_witness {θ : ℝ≥0} (hθ : θ ≤ 1) :
    complexPlaceFourierKernel p N (fun v ↦ geodesicInterpolate (z₀ v) (x v) θ) = (N.card * θ) • φ := by
  refine h.projective_support_eq_smul_extremizer fun v statusFlagWeight ↦ ⟨?_, ?_⟩
  · have := dist_sq_geodesic_interpolate_le (z₀ v) (x v) (z₀ v) ⟨θ.coe_nonneg, hθ⟩
    rw [dist_self, h.eventually_preserved_condition v statusFlagWeight] at this
    rw [dist_comm]
    exact (pow_le_pow_iff_left₀ dist_nonneg
      (mul_nonneg θ.coe_nonneg (h.norm ▸ radial_norm_nonneg φ)) two_ne_zero).1 (by linarith)
  · have := slope_pairing_has_pairing_properties φ v (z₀ v) (x v) θ ⟨θ.coe_nonneg, hθ⟩
    have e : (θ : ℝ) * (asymptoticJetPairing v (x v) φ - asymptoticJetPairing v (z₀ v) φ) = θ * d ^ 2 := by
      rw [h.slope v statusFlagWeight]
    simp only at this
    linarith

open Finset in
/-- Bounds the uniform distance defect in terms of the pairing of the witnesses and the interpolation error. -/
theorem dist_defect_le_witness_with_error (hN : 0 < N.card) (hw : IsOppositeFamilyExtremizer N y m w) {α r : ℝ} (hα : 0 < α)
    (hk : N.card * α = N.card - 2) (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m)
    (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) {θ : ℝ≥0} (h0 : 0 < θ) (hθ : θ ≤ 1) :
    α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * conePairing w φ + θ * d ^ 2 := by
  have H := (projective_limit_is_objective_support p N fun v ↦ geodesicInterpolate (z₀ v) (x v) θ).le w hw.fin
  rw [h.conv_interpolation_eq_smul_witness hθ, cone_pairing_smul_right, CompletedFamilyFiltration.divisorDegree, hw.dg] at H
  push_cast at H
  have s : ∀ v ∈ N, θ * (α ^ 2 * m ^ 2 - r + (1 - θ) * d ^ 2) / 2 + α * m ^ 2 - α ^ 2 * m ^ 2
      ≤ α * CompletedFamilyFiltration.asymptoticJetPairing v (geodesicInterpolate (z₀ v) (x v) θ) w := fun v statusFlagWeight ↦ by
    have h1 := dist_sq_geodesic_interpolate_le (z₀ v) (x v) (y v) ⟨θ.coe_nonneg, hθ⟩
    rw [hy v statusFlagWeight, hr v statusFlagWeight, h.eventually_preserved_condition v statusFlagWeight] at h1
    nlinarith [norm_sq_sub_dist_mul_le_slope hw statusFlagWeight (geodesicInterpolate (z₀ v) (x v) θ),
      sq_nonneg (α * m - dist (y v) (geodesicInterpolate (z₀ v) (x v) θ))]
  have := sum_le_sum s
  rw [← mul_sum, sum_const, nsmul_eq_mul] at this
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < N.card * θ)
  linarith [mul_le_mul_of_nonneg_left H hα.le, congrArg (· * (α * m ^ 2)) hk]

theorem lower_bound_le_inner_prod (hN : 0 < N.card) (hw : IsOppositeFamilyExtremizer N y m w) {α r : ℝ} (hα : 0 < α)
    (hk : N.card * α = N.card - 2) (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m)
    (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) : α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * conePairing w φ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have e : ((ε / (ε + d ^ 2)).toNNReal : ℝ) = ε / (ε + d ^ 2) :=
    Real.coe_toNNReal _ (by positivity)
  have := h.dist_defect_le_witness_with_error hN hw hα hk hy hr (θ := (ε / (ε + d ^ 2)).toNNReal)
    (Real.toNNReal_pos.2 (by positivity))
    (by rw [← NNReal.coe_le_coe, e, NNReal.coe_one, div_le_one (by positivity)]; nlinarith)
  rw [e, div_mul_eq_mul_div] at this
  linarith [(div_le_iff₀ (by positivity)).2 (by nlinarith : ε * d ^ 2 ≤ ε * (ε + d ^ 2))]

end HasCommonSlopeWitness

open CompletedFamilyFiltration in
theorem two_slopes_sub_defect_le_conv_pairing {a b} (hab : a ≠ b) (u u' : DigitFiltration M) (hη : η.HasFiniteFiltrationDegree)
    c : asymptoticJetPairing a u η + asymptoticJetPairing b u' η - η.degreeDefect ≤ conePairing (η.evaluationFiber c) (u ⊞₂ u') := by
  have := inner_le_eval_inner η (constantLift _ (u ⊞₂ u')) c
  rw [eval_const_filtration] at this
  linarith [two_pairings_sub_degree_le_inner p hab u u' hη]

section Order
variable {f t} {β : ℝ≥0} (h : HasCommonSlopeWitness N (fun v ↦ β • y v) x d φ) (hw : IsOppositeFamilyExtremizer N y m w)
  (hy : ∀ v ∈ N, radialNorm (y v) = m) (hx : ∀ v ∈ N, radialNorm (x v) ^ 2 = f)
  (ht : ∀ v ∈ N, conePairing (y v) (x v) = t)
include hy in
omit [Infinite K] in
private theorem dist_self_smul_eq_abs_mul_norm {v} (statusFlagWeight : v ∈ N) : dist (y v) (β • y v) = |1 - (β : ℝ)| * m := by
  have := dist_smul_same_eq_abs_sub_mul 1 β (y v)
  rw [one_smul, NNReal.coe_one] at this
  rw [this]
  exact congrArg (|1 - (β : ℝ)| * ·) (hy v statusFlagWeight)

include h hy hx ht
private theorem HasCommonSlopeWitness.dist_sq_eq_of_scaled_base {v} (statusFlagWeight : v ∈ N) : d ^ 2 = β ^ 2 * m ^ 2 + f - 2 * β * t := by
  have := dist_sq_eq_norm_sq_sub_pairing (β • y v) (x v)
  rw [show dist (β • y v) (x v) = d from h.eventually_preserved_condition v statusFlagWeight, radial_norm_smul, cone_pairing_smul_left, hy v statusFlagWeight,
    hx v statusFlagWeight, ht v statusFlagWeight] at this
  linarith

include hw
private theorem HasCommonSlopeWitness.scaled_pairing_sub_le_witness_pairing {v} (statusFlagWeight : v ∈ N) {s : ℝ} (hs : 0 < s) (hk : N.card * s = N.card - 2)
    (he : |1 - (β : ℝ)| = s) : (1 - β) * (t - β * m ^ 2) ≤ s * conePairing w φ := by
  have := h.lower_bound_le_inner_prod (Finset.card_pos.2 ⟨v, statusFlagWeight⟩) hw hs hk (fun _ ↦ he ▸ dist_self_smul_eq_abs_mul_norm hy)
    fun u hu ↦ by rw [dist_sq_eq_norm_sq_sub_pairing, hy u hu, hx u hu, ht u hu]
  subst he
  rw [sq_abs] at this
  linarith [h.dist_sq_eq_of_scaled_base hy hx ht statusFlagWeight]

theorem HasCommonSlopeWitness.eventually_le_rank_bound (hk : N.card * (β : ℝ) = 2 * N.card - 2) (hβ : 1 < β) {a b c} (ha : a ∈ N)
    (hb : b ∈ N) (hc : c ∈ N) (hab : a ≠ b) : m ^ 2 - t ≤ conePairing (y c) (x a ⊞₂ y b) := by
  have hβ' : (1 : ℝ) < β := by exact_mod_cast hβ
  have e : |1 - (β : ℝ)| = β - 1 := by rw [abs_sub_comm]; exact abs_of_pos (by linarith)
  have hip := h.scaled_pairing_sub_le_witness_pairing hw hy hx ht ha (by linarith) (by linarith) e
  have hca := norm_sq_sub_dist_mul_le_slope hw ha (β • y a)
  rw [dist_self_smul_eq_abs_mul_norm hy ha, e] at hca
  have h3 := two_slopes_sub_defect_le_conv_pairing hab (x a) (y b) hw.fin c
  rw [hw.evaluationFiber hc (hy c hc), hw.con b hb, hw.dg] at h3
  linarith [h.upperRayWithBot ha w, cone_pairing_comm φ w,
    le_of_mul_le_mul_left (by linarith : (β - 1) * (β * m ^ 2 - t) ≤ (β - 1) * conePairing w φ)
      (sub_pos.2 hβ')]

open CompletedFamilyFiltration Finset in
theorem HasCommonSlopeWitness.isSplitSurjective_fromRows_left (hk : N.card * (β : ℝ) = 2) (hβ : β < 1) {a b c} (ha : a ∈ N) (hb : b ∈ N)
    (hc : c ∈ N) (hab : a ≠ b) : f - t ≤ conePairing (x c) (y a ⊞₂ x b) := by
  have hβ' : (β : ℝ) < 1 := by exact_mod_cast hβ
  have hip := h.scaled_pairing_sub_le_witness_pairing hw hy hx ht ha (by linarith) (by linarith) (abs_of_pos (by linarith))
  have hww : conePairing w w = m ^ 2 := by rw [cone_pairing_self, hw.norm]
  have hs := smul_witness_inner_prod_le_slope hw ha (hy a ha) hβ.le w
  have hf := slope_pairing_le_fiber_pairing w a (x a)
  rw [hww] at hs
  rw [hw.evaluationFiber ha (hy a ha), cone_pairing_comm, ht a ha] at hf
  have hφw : conePairing φ w = t - β * m ^ 2 := le_antisymm (by linarith [h.upperRayWithBot ha w])
    (by rw [cone_pairing_comm]; exact le_of_mul_le_mul_left hip (sub_pos.2 hβ'))
  have hΦ : radialNorm (φ ⊞₂ β • w) ^ 2 = f := by
    rw [radial_norm_sq_box, radial_norm_smul, h.norm, hw.norm, cone_pairing_smul_right, hφw,
      h.dist_sq_eq_of_scaled_base hy hx ht ha]
    ring
  have hConvolutionPairingLowerBound := pairing_sum_le_pairing_box w φ (β • w)
  have hResidualConvPairing := pairing_sum_le_pairing_box φ φ (β • w)
  rw [cone_pairing_smul_right, hww] at hConvolutionPairingLowerBound
  rw [cone_pairing_smul_right, cone_pairing_self, h.norm, hφw, h.dist_sq_eq_of_scaled_base hy hx ht ha] at hResidualConvPairing
  have hPairingGe : t ≤ conePairing w (φ ⊞₂ β • w) := by linarith [cone_pairing_comm φ w]
  have hcon : ∀ v ∈ N, f ≤ asymptoticJetPairing v (x v) (φ ⊞₂ β • w) := fun v statusFlagWeight ↦ by
    linarith [h.upperRayWithBot statusFlagWeight (φ ⊞₂ β • w), smul_witness_inner_prod_le_slope hw statusFlagWeight (hy v statusFlagWeight) hβ.le (φ ⊞₂ β • w),
      mul_le_mul_of_nonneg_left hPairingGe β.coe_nonneg]
  have hFiberCardOrComparison := fun v statusFlagWeight ↦ by
    have h1 := slope_pairing_le_fiber_pairing (φ ⊞₂ β • w) v (x v)
    have h2 := dist_sq_eq_norm_sq_sub_pairing ((φ ⊞₂ β • w).evaluationFiber v) (x v)
    rw [norm_completed_filtration_eval, hx v statusFlagWeight, hΦ, cone_pairing_comm] at h2
    exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
      (le_antisymm (by linarith [hcon v statusFlagWeight]) (sq_nonneg _)))
  have s1 :=
    sum_le_sum fun v statusFlagWeight ↦ hww ▸ smul_witness_inner_prod_le_slope hw statusFlagWeight (hy v statusFlagWeight) hβ.le w
  have s2 : ∑ v ∈ N, asymptoticJetPairing v (β • y v) (φ ⊞₂ β • w) ≤ ∑ v ∈ N, (β : ℝ) * t :=
    sum_le_sum fun v statusFlagWeight ↦ by
      have := slope_pairing_le_fiber_pairing (φ ⊞₂ β • w) v (x v)
      rw [hFiberCardOrComparison v statusFlagWeight, cone_pairing_self, hx v statusFlagWeight] at this
      linarith [h.upperRayWithBot statusFlagWeight (φ ⊞₂ β • w)]
  rw [sum_const, nsmul_eq_mul] at s1 s2
  have hD := objective_add_le_box N (fun v ↦ β • y v) h.fin (hw.fin.smul β)
  rw [filtration_objective_smul, h.deg] at hD
  simp only [divisorDegree, hw.dg] at hD
  have h3 := two_slopes_sub_defect_le_conv_pairing hab (y a) (x b) (h.fin.box (hw.fin.smul β)) c
  have h4 := smul_witness_inner_prod_le_slope hw ha (hy a ha) le_rfl (φ ⊞₂ β • w)
  rw [hFiberCardOrComparison c hc] at h3
  rw [one_smul, NNReal.coe_one, one_mul] at h4
  have hDegreeOrRankCondition : 0 ≤ ∑ v ∈ N, asymptoticJetPairing v (β • y v) w - 2 * m ^ 2 := by
    linarith [congrArg (· * m ^ 2) hk]
  linarith [hcon b hb, mul_nonneg β.coe_nonneg hDegreeOrRankCondition, congrArg (· * t) hk]

end Order

end Shukta.DigitFiltrations.ProjectiveComparison
namespace Shukta.DigitFiltrations.ProjectiveComparison
open MetricCone CompleteCAT0Space PolynomialFiltrations ProjectiveDigitRealization
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {X P L : ProjectiveDigitRealization a}
private abbrev standardTriple K [Field K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] :
    Finset (OnePoint K) :=
  Finset.univ.map (primePointEmbedding p)
private abbrev indexedStep (X : ProjectiveDigitRealization a) (v : OnePoint K) := X.projectivePointFiltration (Function.invFun (primePointEmbedding p) v)
section
omit [Infinite K] [CharP K p] [PerfectRing K p]
private theorem embedded_direction_mem_prime_grid (s : OnePoint (ZMod p)) : primePointEmbedding p s ∈ standardTriple K p :=
  Finset.mem_map_of_mem _ (Finset.mem_univ s)
private theorem coe_card_mapped_prime_field_points : ((standardTriple K p).card : ℝ) = p + 1 := by
  simp only [standardTriple, map_univ_prime_field_points, Nat.cast_add, Nat.cast_one]
private theorem norm_extended_line_eq_infty (X : ProjectiveDigitRealization a) :
    ∀ v ∈ standardTriple K p, radialNorm (indexedStep X v) = radialNorm (X.projectivePointFiltration OnePoint.infty) :=
  Finset.forall_mem_map.2 fun s _ ↦ by simp only [indexedStep, invFun_prime_field_point_apply]; exact norm_midpoint_eq_of_points X s _
private theorem inner_prod_extended_lines_eq_half (h : AreCompatibleRealizations L X) :
    ∀ v ∈ standardTriple K p, conePairing (indexedStep L v) (indexedStep X v) = basisVectorPairing L X / 2 :=
  Finset.forall_mem_map.2 fun s _ ↦ by simp only [indexedStep, invFun_prime_field_point_apply]; exact h.inner_midpoint_eq_half_of_compatible s
end
private theorem energy_eq_norm_projective_convolution (X : ProjectiveDigitRealization a) : X.S = radialNorm (complexPlaceFourierKernel p (standardTriple K p) (indexedStep X)) := by
  rw [star_norm_eq_projective_line_norm, projective_norm_eq_support_norm]
private theorem exists_extremizer_of_support_bound (h : L.IsSharpStar) :
    ∃ w : FrobeniusFamilyFiltration p M, IsOppositeFamilyExtremizer (standardTriple K p) (indexedStep L) (radialNorm (L.projectivePointFiltration OnePoint.infty)) w := by
  refine IsEqualNormOppositeFamily.exists_extremizer_of_support_bound ⟨Finset.forall_mem_map.2 fun s _ ↦
    Finset.forall_mem_map.2 fun t _ hst ↦ ?_, norm_extended_line_eq_infty L⟩
    (by simp only [standardTriple, map_univ_prime_field_points]; exact Nat.succ_le_succ (Fact.out : p.Prime).two_le) ?_
  · simp only [indexedStep, invFun_prime_field_point_apply]
    exact L.projective_point_filtrations_opposite (ne_of_apply_ne _ hst)
  · rw [coe_card_mapped_prime_field_points, ← energy_eq_norm_projective_convolution, (is_sharp_star_iff_star_norm_eq L).1 h]
    linarith

variable [IsAlgClosed K] (hM : M.totalValuation = 1)
include hM
open OnePoint in
/-- Produces a common slope witness comparing the scaled output of a projective step with its input. -/
private theorem exists_slope_witness_of_projective_step (h : HasSharpStarComparison X P) : ∃ (d : ℝ) (φ : FrobeniusFamilyFiltration p M),
    HasCommonSlopeWitness (standardTriple K p) (fun v ↦ (2 / ((p : ℝ≥0) + 1)) • indexedStep P v) (indexedStep X) d φ := by
  have e : ((p : ℝ≥0) + 1) • (2 / ((p : ℝ≥0) + 1)) • P.projectivePointFiltration infty =
      (2 : ℝ≥0) • P.projectivePointFiltration infty := by
    rw [← mul_smul, mul_div_cancel₀ _ (by positivity)]
  refine ⟨_, exists_common_slope_witness_of_norm (Finset.card_pos.2 ⟨_, embedded_direction_mem_prime_grid infty⟩) ?_
    (Finset.forall_mem_map.2 fun s _ ↦ ?_)
    (d := dist ((2 / ((p : ℝ≥0) + 1)) • P.projectivePointFiltration infty) (X.projectivePointFiltration infty)) ?_⟩
  · simp only [indexedStep, ← projective_point_filtration_smul]
    exact (energy_eq_norm_projective_convolution _).symm.trans (h.conv_triple_eq_self.rescaled_sharp_star_norm_zero hM)
  · simp only [indexedStep, invFun_prime_field_point_apply, ← projective_point_filtration_smul]
    exact dist_midpoint_eq_of_points _ _ _ _
  · rw [← energy_eq_norm_projective_convolution, h.eq, scaledMidpointDistance, ← e, dist_scale_cone_points, coe_card_mapped_prime_field_points, dist_comm]
    push_cast
    ring
/-- A projective step bounds the negative pairing with a mixed convolution of two distinct directions. -/
theorem neg_pairing_conv_le_of_projective_step (h : HasSharpStarComparison X P) {s t : OnePoint (ZMod p)} (hst : s ≠ t) (u) :
    -conePairing (X.projectivePointFiltration u) (P.projectivePointFiltration s ⊞₂ X.projectivePointFiltration t) ≤ (basisVectorPairing P X - basisVectorPairing X X) / 2 := by
  obtain ⟨d, φ, hφ⟩ := exists_slope_witness_of_projective_step hM h
  obtain ⟨w, hw⟩ := exists_extremizer_of_support_bound h.conv_triple_eq_self
  have key := hφ.isSplitSurjective_fromRows_left hw (norm_extended_line_eq_infty P)
    (fun v statusFlagWeight ↦ by rw [norm_extended_line_eq_infty X v statusFlagWeight]) (inner_prod_extended_lines_eq_half h.compat.symm)
    (by rw [coe_card_mapped_prime_field_points]; push_cast; field_simp)
    (by rw [div_lt_one (by positivity)]
        exact_mod_cast (Fact.out : p.Prime).two_le.trans_lt (lt_add_one p))
    (embedded_direction_mem_prime_grid s) (embedded_direction_mem_prime_grid t) (embedded_direction_mem_prime_grid u) ((primePointEmbedding p).injective.ne hst)
  simp only [indexedStep, invFun_prime_field_point_apply] at key
  linarith [midpoint_norm_sq X OnePoint.infty, cone_pairing_self (X.f 0)]
theorem neg_pairing_conv_le_of_scaled_step (h : HasSharpStarComparison X ((p : ℝ≥0) • L)) (hc : AreCompatibleRealizations L X) {s t : OnePoint (ZMod p)}
    (hst : s ≠ t) (u) : -conePairing (L.projectivePointFiltration u) (X.projectivePointFiltration s ⊞₂ L.projectivePointFiltration t) ≤ (basisVectorPairing X L - basisVectorPairing L L) / 2 := by
  obtain ⟨d, φ, hφ⟩ := exists_slope_witness_of_projective_step hM h
  obtain ⟨w, hw⟩ := exists_extremizer_of_support_bound ((is_sharp_star_prime_smul_iff hM).1 h.conv_triple_eq_self)
  simp only [indexedStep, projective_point_filtration_smul, ← mul_smul] at hφ
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have key := hφ.eventually_le_rank_bound hw (norm_extended_line_eq_infty L) (fun v statusFlagWeight ↦ by rw [norm_extended_line_eq_infty X v statusFlagWeight]) (inner_prod_extended_lines_eq_half hc)
    (by rw [coe_card_mapped_prime_field_points]; push_cast; field_simp; ring)
    (by rw [← NNReal.coe_lt_coe]; push_cast; rw [div_mul_eq_mul_div, one_lt_div (by positivity)]
        linarith)
    (embedded_direction_mem_prime_grid s) (embedded_direction_mem_prime_grid t) (embedded_direction_mem_prime_grid u) ((primePointEmbedding p).injective.ne hst)
  simp only [indexedStep, invFun_prime_field_point_apply] at key
  linarith [midpoint_norm_sq L OnePoint.infty, cone_pairing_self (L.f 0), cone_pairing_comm (X.f 0) (L.f 0)]

end Shukta.DigitFiltrations.ProjectiveComparison
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space ProjectiveComparison

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
namespace ProjectiveDigitRealization
/-- Takes the negative pairing of the unit direction of the third configuration with the convolution at zero and infinity of the first two. -/
def mixedLinePairing (A B Y : ProjectiveDigitRealization a) :=
  -conePairing (Y.projectivePointFiltration (1 : ZMod p)) (A.projectivePointFiltration (0 : ZMod p) ⊞₂ B.projectivePointFiltration OnePoint.infty)
variable {X Y Z L A B : ProjectiveDigitRealization a}
theorem AreCompatibleRealizations.configuration_pairing_nonneg (h : AreCompatibleRealizations X Y) : 0 ≤ basisVectorPairing X Y := by
  linarith [inner_prod_projective_lines_of_ne h (zero_ne_one' (p := p)).symm, inner_prod_projective_lines_of_ne h onePoint_infty_ne_one.symm,
    pairing_sum_nonpos_of_box_eq_zero (Y.projective_point_filtrations_opposite onePoint_zero_ne_infty) (X.projectivePointFiltration ((1 : ZMod p) : OnePoint (ZMod p)))]

theorem Le.configuration_pairing_mono_left (h : Le X Y) (hX : AreCompatibleRealizations X Z) (hY : AreCompatibleRealizations Y Z) : basisVectorPairing X Z ≤ basisVectorPairing Y Z := by
  obtain ⟨W, hW⟩ := h
  linarith [hW.basisVectorPairing hX (hW.compatible_complement_of_box hX hY), (hW.compatible_complement_of_box hX hY).configuration_pairing_nonneg]

theorem mixed_line_pairing_eq_of_distinct (A B Y : ProjectiveDigitRealization a) {s t u} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    mixedLinePairing A B Y = -conePairing (Y.projectivePointFiltration u) (A.projectivePointFiltration s ⊞₂ B.projectivePointFiltration t) := by
  obtain ⟨g, hg⟩ := exists_act_projective_triple (a := a) onePoint_zero_ne_infty
    zero_ne_one' onePoint_infty_ne_one h₁ h₂ h₃
  rw [mixedLinePairing, ← action_preserves_filtration_pairing g, filtration_action_convolution, (hg Y).2.2, (hg A).1, (hg B).2.1]

theorem mixed_line_pairing_swap (A B Y : ProjectiveDigitRealization a) : mixedLinePairing A B Y = mixedLinePairing B A Y := by
  rw [mixed_line_pairing_eq_of_distinct B A Y onePoint_zero_ne_infty.symm onePoint_infty_ne_one zero_ne_one', cone_box_comm]
  rfl

/-- Appending the same summand to both compatible configurations leaves their mixed line pairing with a third configuration unchanged. -/
theorem mixed_line_pairing_add_common {A' B' C : ProjectiveDigitRealization a} (hA : IsRealizationBox A C A') (hB : IsRealizationBox B C B')
    (hAB : AreCompatibleRealizations A B) (Y) : mixedLinePairing A' B' Y = mixedLinePairing A B Y := by
  simp only [mixedLinePairing]
  rw [hA.projectivePointFiltration, hB.projectivePointFiltration, FlatLocus.box_translate_cancel_opposites (C.projective_point_filtrations_opposite onePoint_zero_ne_infty) (line_compatible_with_first_of_ne hA.1 onePoint_zero_ne_infty)
    (line_compatible_with_second_of_ne hB.1 onePoint_zero_ne_infty)]

theorem mixed_line_pairing_smul_smul (s t : ℝ≥0) (A B Y : ProjectiveDigitRealization a) : mixedLinePairing (s • A) (s • B) (t • Y) = s * t * mixedLinePairing A B Y := by
  simp only [mixedLinePairing, projective_point_filtration_smul, ← smul_box_distrib, cone_pairing_smul_smul]
  ring

theorem mixed_line_pairing_of_sum (h : IsRealizationBox B Z A) (integerNodeProjectiveConv : AreCompatibleRealizations Z Y) : mixedLinePairing A B Y = basisVectorPairing Z Y / 2 := by
  rw [mixedLinePairing, h.projectivePointFiltration, cone_box_comm (B.projectivePointFiltration _), FlatLocus.box_cancel_opposite_translation (B.projective_point_filtrations_opposite onePoint_zero_ne_infty)
    (line_compatible_with_first_of_ne h.1.symm onePoint_zero_ne_infty), cone_pairing_comm, inner_prod_projective_lines_of_ne integerNodeProjectiveConv zero_ne_one']
  ring

/-- Summing compatible configurations in the first two arguments gives a mixed line pairing bounded by the sum of the component pairings. -/
theorem mixed_line_pairing_sum_le {A₁ A₂ B₁ B₂} (hA : IsRealizationBox A₁ A₂ A) (hB : IsRealizationBox B₁ B₂ B)
    (h₁₁ : AreCompatibleRealizations A₁ B₁) (h₁₂ : AreCompatibleRealizations A₁ B₂) (h₂₁ : AreCompatibleRealizations A₂ B₁) (h₂₂ : AreCompatibleRealizations A₂ B₂) (Y) :
    mixedLinePairing A B Y ≤ mixedLinePairing A₁ B₁ Y + mixedLinePairing A₂ B₂ Y := by
  simp only [mixedLinePairing]
  rw [hA.projectivePointFiltration, hB.projectivePointFiltration, FlatLocus.box_translate_swap_middle (A₂.projective_point_filtrations_opposite onePoint_zero_ne_infty) (B₂.projective_point_filtrations_opposite onePoint_zero_ne_infty.symm)
    (line_compatible_with_first_of_ne hA.1 onePoint_zero_ne_infty) (line_compatible_with_second_of_ne h₂₁.symm onePoint_zero_ne_infty) (line_compatible_with_second_of_ne h₁₂ onePoint_zero_ne_infty.symm)
    (line_compatible_with_first_of_ne hB.1 onePoint_zero_ne_infty.symm) (line_compatible_with_second_of_ne h₂₂ onePoint_zero_ne_infty.symm)]
  exact (neg_le_neg (pairing_sum_le_pairing_box _ _ _)).trans_eq (neg_add _ _)

theorem mixed_line_pairing_add_right_le {Y₁ Y₂} (h : IsRealizationBox Y₁ Y₂ Y) (A B) : mixedLinePairing A B Y ≤ mixedLinePairing A B Y₁ + mixedLinePairing A B Y₂ := by
  simp only [mixedLinePairing, h.projectivePointFiltration, cone_pairing_comm _ (A.projectivePointFiltration _ ⊞₂ _)]
  exact (neg_le_neg (pairing_sum_le_pairing_box _ _ _)).trans_eq (neg_add _ _)

/-- A mixed line pairing bounded by half the pairing difference gives an order relation between the compatible configurations. -/
theorem le_of_mixed_line_pairing_le (h : AreCompatibleRealizations X Z) (hN : mixedLinePairing Z X X ≤ (basisVectorPairing Z X - basisVectorPairing X X) / 2) : Le X Z := by
  refine IsOffDiagonalConvConstant.le (fun s t u hst hThirdDirectionNe ↦ ?_) h.symm
  by_cases htu : t = u
  · rw [htu]
  exact off_diagonal_conv_eq_of_pairing_le h.symm hst hThirdDirectionNe (mixed_line_pairing_eq_of_distinct Z X X hst hThirdDirectionNe htu ▸ hN)

variable [IsAlgClosed K] (hM : M.totalValuation = 1)
include hM
theorem HasSharpStarComparison.le {P} (h : HasSharpStarComparison X P) : Le X P ∧ Le P ((p : ℝ≥0) • X) := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hP : (p : ℝ≥0) • (p : ℝ≥0)⁻¹ • P = P := by rw [digit_realization_smul_smul, mul_inv_cancel₀ hp, digit_realization_one_smul]
  have hc : AreCompatibleRealizations ((p : ℝ≥0)⁻¹ • P) X := by simpa [digit_realization_one_smul] using h.compat.symm.smul _ 1
  refine ⟨le_of_mixed_line_pairing_le h.compat (neg_pairing_conv_le_of_projective_step hM h onePoint_zero_ne_infty _), ?_⟩
  simpa only [hP] using
    (le_of_mixed_line_pairing_le hc (neg_pairing_conv_le_of_scaled_step hM (hP.symm ▸ h) hc onePoint_zero_ne_infty _)).smul (p : ℝ≥0)

end ProjectiveDigitRealization

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations.IsQuadraticallyExposed
open MetricCone CompleteCAT0Space PolynomialFiltrations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
variable {M : RankedSubspaceSystem.{0} K}

theorem eq_of_norm_sq_sum_le_pairing {X} [MetricSpace X] [MetricCone X] {x y : X}
    (h : radialNorm x ^ 2 + radialNorm y ^ 2 ≤ 2 * conePairing x y) : x = y :=
  dist_le_zero.1 (by nlinarith [dist_sq_eq_norm_sq_sub_pairing x y])

theorem twice_pairing_le_add_norm_sq {X} [MetricSpace X] [MetricCone X] (x y : X) :
    2 * conePairing x y ≤ radialNorm x ^ 2 + radialNorm y ^ 2 := by
  nlinarith [dist_sq_eq_norm_sq_sub_pairing x y]

open CompletedFamilyFiltration in
theorem lifted_point_is_finite (u : DigitFiltration M) : (constantLift (IsAdmissibleReindexing.frobeniusAction K p) u).HasFiniteFiltrationDegree := by
  simp [HasFiniteFiltrationDegree, extended_degree_const_filtration]

private theorem slope_witness_eq_of_agree_on_grid {N : Finset (OnePoint K)} {y y' : OnePoint K → DigitFiltration M} {h h' : FrobeniusFamilyFiltration p M}
    (H : CompletedFamilyFiltration.IsDegreeRealizingFiltration N y h) (H' : CompletedFamilyFiltration.IsDegreeRealizingFiltration N y' h') (e : ∀ v ∈ N, y v = y' v) : h = h' :=
  dist_le_zero.1 ((H.dist_le_of_near_minimizers H').trans (Finset.sum_nonpos fun v statusFlagWeight ↦ by rw [e v statusFlagWeight, dist_self]))

open CompletedFamilyFiltration in
private theorem opposite_triple_conv_eq_lift [DecidableEq (OnePoint K)] {a b c} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) {n n' z : DigitFiltration M} (hn : ValuedFiltration.IsOppositeFiltration n n') (hz : FlatLocus n n' z)
    {y : OnePoint K → DigitFiltration M} (ha : y a = n) (hb : y b = n') (hc : y c = z) :
    complexPlaceFourierKernel p {a, b, c} y = constantLift _ z := by
  let w₀ : OnePoint K → DigitFiltration M := fun v ↦ if v = c then z else 0
  let α : OnePoint K → ℝ≥0 := fun v ↦ if v = a then 1 else 0
  let β : OnePoint K → ℝ≥0 := fun v ↦ if v = b then 1 else 0
  let w₁ : OnePoint K → DigitFiltration M := fun v ↦ w₀ v ⊞₂ α v • n
  let w₂ : OnePoint K → DigitFiltration M := fun v ↦ w₁ v ⊞₂ β v • n'
  have p₀ : ∀ v, FlatLocus n n' (w₀ v) := fun v ↦ by
    by_cases h : v = c <;> simp [w₀, h, hz, zero_mem_flat_locus]
  have p₁ : ∀ v, FlatLocus n n' (w₁ v) := fun v ↦ (p₀ v).box hn ((mem_flat_locus_of_box_eq_zero hn).smul _)
  have H₀ : IsDegreeRealizingFiltration {a, b, c} w₀ (constantLift (IsAdmissibleReindexing.frobeniusAction K p) z) := by
    refine ⟨lifted_point_is_finite z, fun ξ hξ ↦ ?_, ?_⟩
    · simpa [divisorDegree, hab, hac, hbc, w₀, completed_filtration_pairing_zero] using two_pairings_sub_degree_le_inner p hbc 0 z hξ
    · rw [filtration_objective_const, ← cone_pairing_self, inner_const_filtration_eq]
      simp [w₀, hab, hac, hbc, cone_pairing_self]
  have e₀ := slope_witness_eq_of_agree_on_grid (projective_limit_is_objective_support p _ w₀) H₀ fun _ _ ↦ rfl
  refine (slope_witness_eq_of_agree_on_grid (projective_limit_is_objective_support p _ y) (projective_limit_is_objective_support p _ w₂) fun v statusFlagWeight ↦ ?_).trans
    (completed_filtration_ext_eval _ _ fun s ↦ ?_)
  · simp at statusFlagWeight
    rcases statusFlagWeight with rfl | rfl | rfl <;>
      simp [w₂, w₁, w₀, α, β, ha, hb, hc, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  · rw [eval_projective_support_eq_section, eval_const_filtration, projective_conv_box_smul_common p _ w₁ s hn.symm
      (fun v _ ↦ (hn.symm.is_split_along_iff_pairing_sum_zero _).mpr (p₁ v).symm) β,
      projective_conv_box_smul_common p _ w₀ s hn (fun v _ ↦ (hn.is_split_along_iff_pairing_sum_zero _).mpr (p₀ v)) α,
      ← eval_projective_support_eq_section, e₀, eval_const_filtration]
    simpa [α, β, hab, hac, hbc] using hz.box_cancel_opposite_translation hn


open CompletedFamilyFiltration in
theorem exists_pos_nat_log_between [DecidableEq (OnePoint K)] {a b c} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) x y z : ∃ l : OnePoint K → DigitFiltration M, l a = x ∧ l b = y ∧ l c = z ∧
      ∀ ξ : FrobeniusFamilyFiltration p M,
        divisorDegree {a, b, c} l ξ = asymptoticJetPairing a x ξ + asymptoticJetPairing b y ξ + asymptoticJetPairing c z ξ - ξ.degreeDefect := by
  refine ⟨fun v ↦ if v = a then x else if v = b then y else z, by simp, by simp [hab.symm],
    by simp [hac.symm, hbc.symm], fun ξ ↦ ?_⟩
  simp [divisorDegree, hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc]

open CompletedFamilyFiltration in
/-- For an opposite pair and a compatible third point, the combined slope with degree correction is bounded by the pairing with the lifted third point. -/
theorem three_slopes_sub_degree_le_pairing {a b c} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {n n' z : DigitFiltration M}
    (hn : ValuedFiltration.IsOppositeFiltration n n') (hz : FlatLocus n n' z) {ξ : FrobeniusFamilyFiltration p M} (hξ : ξ.HasFiniteFiltrationDegree) :
    asymptoticJetPairing a n ξ + asymptoticJetPairing b n' ξ + asymptoticJetPairing c z ξ - ξ.degreeDefect ≤ conePairing ξ (constantLift _ z) := by
  classical
  obtain ⟨l, ha, hb, hc, hl⟩ := exists_pos_nat_log_between (p := p) hab hac hbc n n' z
  have h := (projective_limit_is_objective_support p {a, b, c} l).le ξ hξ
  rwa [hl, opposite_triple_conv_eq_lift hab hac hbc hn hz ha hb hc] at h

open CompletedFamilyFiltration in
/-- Bounds the gain in three point degree after convolution with a lifted filtration by the sum of pairings with that filtration. -/
theorem three_point_degree_add_pairing_le {a b c} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y z u : DigitFiltration M)
    {ξ : FrobeniusFamilyFiltration p M} (hξ : ξ.HasFiniteFiltrationDegree) :
    asymptoticJetPairing a x ξ + asymptoticJetPairing b y ξ + asymptoticJetPairing c z ξ - ξ.degreeDefect + (conePairing x u + conePairing y u + conePairing z u) ≤
      asymptoticJetPairing a x (ξ ⊞₂ constantLift _ u) + asymptoticJetPairing b y (ξ ⊞₂ constantLift _ u) +
        asymptoticJetPairing c z (ξ ⊞₂ constantLift _ u) - degreeDefect (ξ ⊞₂ constantLift _ u) := by
  classical
  obtain ⟨l, -, -, -, hl⟩ := exists_pos_nat_log_between (p := p) hab hac hbc x y z
  have h := objective_add_le_box {a, b, c} l hξ (lifted_point_is_finite (p := p) u)
  simp only [hl, pairing_const_family_eq_inner] at h
  linarith [show (constantLift (IsAdmissibleReindexing.frobeniusAction K p) u).degreeDefect = 0 by simp [degreeDefect, extended_degree_const_filtration]]

open CompletedFamilyFiltration in
theorem two_opposite_slopes_le_degree {a b} (hab : a ≠ b) {n n' : DigitFiltration M} (hn : ValuedFiltration.IsOppositeFiltration n n')
    {ξ : FrobeniusFamilyFiltration p M} (hξ : ξ.HasFiniteFiltrationDegree) : asymptoticJetPairing a n ξ + asymptoticJetPairing b n' ξ ≤ ξ.degreeDefect := by
  have h := (two_pairings_sub_degree_le_inner p hab n n' hξ).trans (inner_le_eval_inner _ _ a)
  rw [eval_const_filtration, hn, cone_pairing_zero_right] at h
  linarith

open CompletedFamilyFiltration in
theorem twice_slope_le_add_norm_sq s (z : DigitFiltration M) (ξ : FrobeniusFamilyFiltration p M) :
    2 * asymptoticJetPairing s z ξ ≤ radialNorm z ^ 2 + radialNorm ξ ^ 2 := by
  have h := twice_pairing_le_add_norm_sq z (ξ.evaluationFiber s)
  rw [norm_completed_filtration_eval] at h
  linarith [slope_pairing_le_fiber_pairing (ξ := ξ) (s := s) (z := z)]

open CompletedFamilyFiltration in
theorem fiber_eq_of_norm_sq_le_twice_slope {s : OnePoint K} {z : DigitFiltration M} {ξ : FrobeniusFamilyFiltration p M}
    (h : radialNorm z ^ 2 + radialNorm ξ ^ 2 ≤ 2 * asymptoticJetPairing s z ξ) : ξ.evaluationFiber s = z :=
  (eq_of_norm_sq_sum_le_pairing (by rw [norm_completed_filtration_eval]; linarith [slope_pairing_le_fiber_pairing (ξ := ξ) (s := s) (z := z)])).symm

open CompletedFamilyFiltration in
structure Frame (η : FrobeniusFamilyFiltration p M) (a b c : OnePoint K) (n n' y : DigitFiltration M) : Prop where
  first_second_ne : a ≠ b
  ac : a ≠ c
  baseChangeSubmodule : b ≠ c
  opposite_pairs : ValuedFiltration.IsOppositeFiltration n n'
  fin : η.HasFiniteFiltrationDegree
  dg : η.degreeDefect ≤ asymptoticJetPairing a n η + asymptoticJetPairing b n' η
  full : radialNorm y ^ 2 + radialNorm η ^ 2 ≤ 2 * asymptoticJetPairing c y η

namespace Frame
variable {η : FrobeniusFamilyFiltration p M} {a b c : OnePoint K} {n n' y z : DigitFiltration M}

open CompletedFamilyFiltration in
theorem frame_pairing_le_with_error (h : Frame η a b c n n' y) (hz : FlatLocus n n' z) {ε : ℝ≥0} (hε : 0 < ε) :
    conePairing y z ≤ conePairing η (constantLift _ z) + ε * radialNorm z ^ 2 / 2 := by
  have hy : radialNorm η = radialNorm y := by rw [← norm_completed_filtration_eval (s := c), fiber_eq_of_norm_sq_le_twice_slope h.full]
  have h₁ := three_slopes_sub_degree_le_pairing h.first_second_ne h.ac h.baseChangeSubmodule h.opposite_pairs (hz.smul ε) h.fin
  have h₂ := slope_pairing_sub_le_dist_mul_norm (ξ := η) (s := c) (z := y) (z' := ε • z)
  have h₃ := dist_sq_eq_norm_sq_sub_pairing y (ε • z)
  have hf := h.full
  rw [const_filtration_smul, ← one_smul ℝ≥0 η, cone_pairing_smul_smul, one_smul] at h₁
  rw [← one_smul ℝ≥0 y, cone_pairing_smul_smul, one_smul, radial_norm_smul] at h₃
  rw [hy] at h₂ hf
  simp only [NNReal.coe_one, one_mul] at h₁ h₃
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < ε from hε)
  nlinarith [sq_nonneg (radialNorm y - dist y (ε • z)), h.dg]

open CompletedFamilyFiltration in
theorem inner_const_filtration_eq (h : Frame η a b c n n' y) (hz : FlatLocus n n' z) : conePairing η (constantLift _ z) = conePairing y z := by
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun e he ↦ ?_)
  · simpa [eval_const_filtration, fiber_eq_of_norm_sq_le_twice_slope h.full] using
      inner_le_eval_inner (ξ := η) (η := constantLift (IsAdmissibleReindexing.frobeniusAction K p) z) (s := c)
  · have hq : 0 < radialNorm z ^ 2 + 1 := by positivity
    have h₁ : conePairing y z ≤ conePairing η (constantLift _ z) + e / (radialNorm z ^ 2 + 1) * radialNorm z ^ 2 / 2 :=
      h.frame_pairing_le_with_error hz (ε := ⟨_, (div_pos      he hq).le⟩) (NNReal.coe_pos.1 (div_pos he hq))
    have h₂ : e / (radialNorm z ^ 2 + 1) * radialNorm z ^ 2 ≤ e := by
      rw [div_mul_eq_mul_div, div_le_iff₀  hq]
      nlinarith
    linarith

open CompletedFamilyFiltration in
theorem level_pairing_eq_scaled_value (h : Frame η a b c n n' y) (hz : FlatLocus n n' z) :
    asymptoticJetPairing a z η = asymptoticJetPairing a n η + conePairing y (z ⊞₂ n') := by
  have hip := h.inner_const_filtration_eq (hz.box h.opposite_pairs (mem_flat_locus_of_box_eq_zero h.opposite_pairs.symm).symm)
  refine le_antisymm ?_ ?_
  · linarith [hip ▸ two_pairings_sub_degree_le_inner p h.first_second_ne z n' h.fin, h.dg]
  · have h₁ := slope_pairing_add_le_box (ξ := η) (s := a) (z := n) (z' := z ⊞₂ n')
    rw [cone_box_comm n, hz.symm.box_cancel_opposite_translation h.opposite_pairs.symm, cone_pairing_comm, hip] at h₁
    linarith

end Frame

end Shukta.DigitFiltrations.IsQuadraticallyExposed
end
end
end
