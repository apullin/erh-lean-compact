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
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space PolynomialFiltrations CompletedFamilyFiltration

namespace IsQuadraticallyExposed
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
variable {M : RankedSubspaceSystem.{0} K}

theorem eq_of_norm_sq_sum_le_pairing {X} [MetricSpace X] [MetricCone X] {x y : X}
    (h : radialNorm x ^ 2 + radialNorm y ^ 2 ≤ 2 * conePairing x y) : x = y :=
  ConeCalculus.eq_of_norm_sq_sum_le_pairing h

theorem lifted_point_is_finite (u : DigitFiltration M) : (constantLift (IsAdmissibleReindexing.frobeniusAction K p) u).HasFiniteFiltrationDegree := by
  simp [HasFiniteFiltrationDegree, extended_degree_const_filtration]

/-- Bounds the gain in three point degree after convolution with a lifted filtration by the sum of pairings with that filtration. -/
theorem three_point_degree_add_pairing_le {a b c} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y z u : DigitFiltration M)
    {ξ : FrobeniusFamilyFiltration p M} (hξ : ξ.HasFiniteFiltrationDegree) :
    asymptoticJetPairing a x ξ + asymptoticJetPairing b y ξ + asymptoticJetPairing c z ξ - ξ.degreeDefect + (conePairing x u + conePairing y u + conePairing z u) ≤
      asymptoticJetPairing a x (ξ ⊞₂ constantLift _ u) + asymptoticJetPairing b y (ξ ⊞₂ constantLift _ u) +
        asymptoticJetPairing c z (ξ ⊞₂ constantLift _ u) - degreeDefect (ξ ⊞₂ constantLift _ u) := by
  classical
  let l : OnePoint K → DigitFiltration M := fun v ↦ if v = a then x else if v = b then y else z
  have e := objective_add_le_box {a, b, c} l hξ (lifted_point_is_finite (p := p) u)
  rw [filtration_objective_const] at e
  simpa [divisorDegree, Finset.sum_insert, l, hab, hac, hbc, hab.symm, hac.symm, hbc.symm, ← add_assoc] using e

theorem two_opposite_slopes_le_degree {a b} (hab : a ≠ b) {n n' : DigitFiltration M} (hn : ValuedFiltration.IsOppositeFiltration n n')
    {ξ : FrobeniusFamilyFiltration p M} (hξ : ξ.HasFiniteFiltrationDegree) : asymptoticJetPairing a n ξ + asymptoticJetPairing b n' ξ ≤ ξ.degreeDefect := by
  have h := (two_pairings_sub_degree_le_inner p hab n n' hξ).trans (inner_le_eval_inner _ _ a)
  rw [eval_const_filtration, hn, cone_pairing_zero_right] at h
  linarith

theorem twice_slope_le_add_norm_sq s (z : DigitFiltration M) (ξ : FrobeniusFamilyFiltration p M) :
    2 * asymptoticJetPairing s z ξ ≤ radialNorm z ^ 2 + radialNorm ξ ^ 2 := by
  rw [← norm_completed_filtration_eval ξ s]
  nlinarith [dist_sq_eq_norm_sq_sub_pairing z (ξ.evaluationFiber s), slope_pairing_le_fiber_pairing ξ s z]

theorem fiber_eq_of_norm_sq_le_twice_slope {s : OnePoint K} {z : DigitFiltration M} {ξ : FrobeniusFamilyFiltration p M}
    (h : radialNorm z ^ 2 + radialNorm ξ ^ 2 ≤ 2 * asymptoticJetPairing s z ξ) : ξ.evaluationFiber s = z :=
  eq_of_norm_sq_sum_le_pairing (by
    rw [norm_completed_filtration_eval ξ s, cone_pairing_comm]
    linarith [slope_pairing_le_fiber_pairing ξ s z])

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

theorem inner_const_filtration_eq (h : Frame η a b c n n' y) (hz : FlatLocus n n' z) : conePairing η (constantLift _ z) = conePairing y z := by
  have hfiber := fiber_eq_of_norm_sq_le_twice_slope h.full
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun e he ↦ ?_)
  · simpa [eval_const_filtration, hfiber] using inner_le_eval_inner η (constantLift _ z) c
  obtain ⟨ε, hε, he'⟩ := exists_pos_mul_lt he (radialNorm z ^ 2 / 2)
  let t : ℝ≥0 := ⟨ε, hε.le⟩
  classical
  have hu := hz.smul t
  let w (v : OnePoint K) := if v = c then t • z else 0
  let weight (s v : OnePoint K) : ℝ≥0 := if v = s then 1 else 0
  let l := fun v ↦ w v ⊞₂ weight a v • n ⊞₂ weight b v • n'
  have hw v : FlatLocus n n' (w v) := by
    by_cases hv : v = c
    · simpa only [w, hv, if_true] using hu
    · simp [w, hv, zero_mem_flat_locus]
  -- The two opposite translations cancel after convolution of the singleton test.
  have e : complexPlaceFourierKernel p {a, b, c} l = constantLift _ (t • z) := by
    refine completed_filtration_ext_eval _ _ fun s ↦ ?_
    rw [eval_projective_support_eq_section, eval_const_filtration,
      projective_conv_box_smul_common p _ _ s h.opposite_pairs.symm
        (fun v _ ↦ (h.opposite_pairs.symm.is_split_along_iff_pairing_sum_zero _).2
          ((hw v).box h.opposite_pairs ((mem_flat_locus_of_box_eq_zero h.opposite_pairs).smul _)).symm) (weight b),
      projective_conv_box_smul_common p _ _ s h.opposite_pairs (fun v _ ↦ (h.opposite_pairs.is_split_along_iff_pairing_sum_zero _).2 (hw v)) (weight a),
      projective_conv_eq_of_zero_extension p w s (N := {c}) (by simp) (by simp_all [w]),
      projective_conv_singleton]
    simpa [w, weight, h.first_second_ne, h.ac, h.baseChangeSubmodule] using hu.box_cancel_opposite_translation h.opposite_pairs
  have h₁ := (projective_limit_is_objective_support p {a, b, c} l).le η h.fin
  rw [e] at h₁
  simp [divisorDegree, Finset.sum_insert, l, w, weight, h.first_second_ne, h.ac,
    h.baseChangeSubmodule, h.first_second_ne.symm, h.ac.symm, h.baseChangeSubmodule.symm] at h₁
  have h₂ := slope_pairing_sub_le_dist_mul_norm η c y (t • z)
  have h₃ := dist_sq_eq_norm_sq_sub_pairing y (t • z)
  have hf := h.full
  have hy : radialNorm η = radialNorm y := by rw [← norm_completed_filtration_eval η c, hfiber]
  rw [const_filtration_smul, cone_pairing_smul_right] at h₁
  rw [cone_pairing_smul_right, radial_norm_smul] at h₃
  rw [hy] at h₂ hf
  change _ ≤ ε * _ + _ at h₁
  change _ = _ + (ε * _) ^ 2 - 2 * (ε * _) at h₃
  by_contra! hbad
  nlinarith [mul_lt_mul_of_pos_left hbad hε, mul_lt_mul_of_pos_left he' hε,
    sq_nonneg (radialNorm y - dist y (t • z)), h.dg]

theorem level_pairing_eq_scaled_value (h : Frame η a b c n n' y) (hz : FlatLocus n n' z) :
    asymptoticJetPairing a z η = asymptoticJetPairing a n η + conePairing y (z ⊞₂ n') := by
  have hip := h.inner_const_filtration_eq (hz.box h.opposite_pairs (mem_flat_locus_of_box_eq_zero h.opposite_pairs.symm).symm)
  refine le_antisymm ?_ ?_
  · linarith [hip ▸ two_pairings_sub_degree_le_inner p h.first_second_ne z n' h.fin, h.dg]
  · have h₁ := slope_pairing_add_le_box (ξ := η) (s := a) (z := n) (z' := z ⊞₂ n')
    rw [cone_box_comm n, hz.symm.box_cancel_opposite_translation h.opposite_pairs.symm, cone_pairing_comm, hip] at h₁
    linarith

end Frame

end IsQuadraticallyExposed

namespace ProjectiveComparison
section
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {N : Finset (OnePoint K)} {x y z₀ : OnePoint K → DigitFiltration M} {d m : ℝ} {φ w η : FrobeniusFamilyFiltration p M}

theorem inner_prod_le_slope_sub_of_dist_sq {s : OnePoint K} {z z' : DigitFiltration M} {ξ : FrobeniusFamilyFiltration p M}
    (h : dist z z' ^ 2 + radialNorm ξ ^ 2 ≤ 2 * (asymptoticJetPairing s z' ξ - asymptoticJetPairing s z ξ)) (η : FrobeniusFamilyFiltration p M) :
    conePairing ξ η ≤ asymptoticJetPairing s z' η - asymptoticJetPairing s z η := by
  simpa [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 h)] using pairing_sub_ge_inner_sub_error ξ η s z z'

/-- Records a witness for equal length perturbations of a zero convolution whose slopes all attain the same value. -/
structure HasCommonSlopeWitness (N : Finset (OnePoint K)) (z₀ x : OnePoint K → DigitFiltration M) (d : ℝ) (φ : FrobeniusFamilyFiltration p M) :
    Prop where
  eventually_preserved_condition : ∀ v ∈ N, dist (z₀ v) (x v) = d
  fin : φ.HasFiniteFiltrationDegree
  norm : radialNorm φ = d
  deg : divisorDegree N z₀ φ = 0
  slope : ∀ v ∈ N, asymptoticJetPairing v (x v) φ - asymptoticJetPairing v (z₀ v) φ = d ^ 2
  conv_interpolation_eq_smul_witness {θ : ℝ≥0} (hθ : θ ≤ 1) :
    complexPlaceFourierKernel p N (fun v ↦ geodesicInterpolate (z₀ v) (x v) θ) = (N.card * θ) • φ

open Finset in
/-- A configuration with zero initial convolution and maximal perturbed norm has a common slope witness. -/
theorem exists_common_slope_witness_of_norm (hN : 0 < N.card) (h₀ : radialNorm (complexPlaceFourierKernel p N z₀) = 0)
    (hd : ∀ v ∈ N, dist (z₀ v) (x v) = d) (hS : radialNorm (complexPlaceFourierKernel p N x) = N.card * d) :
    ∃ φ : FrobeniusFamilyFiltration p M, HasCommonSlopeWitness N z₀ x d φ := by
  have H := projective_limit_is_objective_support p N x
  set φ := ((N.card : ℝ≥0)⁻¹) • complexPlaceFourierKernel p N x with hφ
  have hn : radialNorm φ = d := by
    rw [hφ, radial_norm_smul, hS]
    push_cast
    field_simp
  have hx : divisorDegree N x φ = N.card * d ^ 2 := by
    rw [hφ, filtration_objective_smul, H.eq, hS]
    push_cast
    field_simp
  have hle := fun v hv ↦ by
    have := slope_pairing_sub_le_dist_mul_norm φ v (x v) (z₀ v)
    rwa [dist_comm, hd v hv, hn, ← sq] at this
  have hfin := H.fin.smul ((N.card : ℝ≥0)⁻¹)
  have h0 := (projective_limit_is_objective_support p N z₀).le φ hfin
  rw [radial_norm_eq_zero_iff.1 h₀, cone_pairing_zero_right] at h0
  simp only [divisorDegree] at h0 hx
  have hs := sum_le_sum hle
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at hs
  refine ⟨φ, hd, hfin, hn, by unfold divisorDegree; linarith, (sum_eq_sum_iff_of_le hle).1 ?_, ?_⟩
  · simp only [sum_sub_distrib, sum_const, nsmul_eq_mul]
    linarith
  -- Equality in the endpoint distance bound forces the supports onto the same geodesic.
  intro θ hθ
  let z := fun v ↦ geodesicInterpolate (z₀ v) (x v) θ
  have ht : (θ : ℝ) ∈ Set.Icc 0 1 := ⟨θ.coe_nonneg, hθ⟩
  have hfull : dist (complexPlaceFourierKernel p N z₀) (complexPlaceFourierKernel p N x) = N.card * d := by
    rw [radial_norm_eq_zero_iff.1 h₀, dist_comm, ← radialNorm, hS]
  let support := projective_limit_is_objective_support (M := M) p N
  have hsum (r : ℝ) : ∑ v ∈ N, r * dist (z₀ v) (x v) = r * (N.card * d) := by
    rw [← mul_sum, sum_congr rfl hd, sum_const, nsmul_eq_mul]
  have e := eq_geodesic_interpolate_of_dist_le ht
    ((support z₀).dist_le_of_near_minimizers (support z) |>.trans_eq (by
      simpa [z, dist_left_geodesic_interpolate _ _ ht, hfull] using hsum θ))
    ((support z).dist_le_of_near_minimizers H |>.trans_eq (by
      simpa [z, dist_geodesic_interpolate_right _ _ ht, hfull] using hsum (1 - θ)))
  rw [radial_norm_eq_zero_iff.1 h₀, ConeCalculus.geodesic_interpolate_zero_left _ hθ] at e
  have hc : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast hN.ne'
  change complexPlaceFourierKernel p N z = _
  rw [e, hφ, smul_smul, mul_right_comm (N.card : ℝ≥0), mul_inv_cancel₀ hc, one_mul]

section Order
variable {f t} {β : ℝ≥0} (h : HasCommonSlopeWitness N (fun v ↦ β • y v) x d φ) (hw : IsOppositeFamilyExtremizer N y m w)
  (hy : ∀ v ∈ N, radialNorm (y v) = m) (hx : ∀ v ∈ N, radialNorm (x v) ^ 2 = f)
  (ht : ∀ v ∈ N, conePairing (y v) (x v) = t)
include h hw hy hx ht in
open Finset in
theorem HasCommonSlopeWitness.eventually_le_rank_bound {a b c} (ha : a ∈ N) (hb : b ∈ N) (hc : c ∈ N) (hab : a ≠ b) :
    ((N.card : ℝ) * β = 2 * N.card - 2 → 1 < β → m ^ 2 - t ≤ conePairing (y c) (x a ⊞₂ y b)) ∧
    ((N.card : ℝ) * β = 2 → β < 1 → f - t ≤ conePairing (x c) (y a ⊞₂ x b)) := by
  have pairBound u u' (ξ : FrobeniusFamilyFiltration p M) (hξ : ξ.HasFiniteFiltrationDegree) :=
    (two_pairings_sub_degree_le_inner p hab u u' hξ).trans (inner_le_eval_inner ξ _ c)
  have hdiff v (hv : v ∈ N) ξ := inner_prod_le_slope_sub_of_dist_sq (s := v) (ξ := φ) (z := β • y v) (z' := x v)
    (by rw [h.eventually_preserved_condition v hv, h.norm, h.slope v hv]; linarith) ξ
  have hdist v (hv : v ∈ N) : dist (y v) (β • y v) = |1 - (β : ℝ)| * m := by
    have e := dist_smul_same_eq_abs_sub_mul 1 β (y v)
    rwa [one_smul, NNReal.coe_one, ← radialNorm, hy v hv] at e
  have hd : d ^ 2 = β ^ 2 * m ^ 2 + f - 2 * β * t := by
    have e := dist_sq_eq_norm_sq_sub_pairing (β • y a) (x a)
    rw [h.eventually_preserved_condition a ha, radial_norm_smul, cone_pairing_smul_left, hy a ha, hx a ha, ht a ha] at e
    linarith
  have hsl v (hv : v ∈ N) z := by
    have e := slope_pairing_sub_le_dist_mul_norm w v (y v) z
    rw [hw.con v hv, hw.norm] at e
    exact e
  have bound {s : ℝ} (hs : 0 < s) (hk : N.card * s = N.card - 2) (e : |1 - (β : ℝ)| = s) :
      (1 - β) * (t - β * m ^ 2) ≤ s * conePairing w φ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨q, hq, hq'⟩ := exists_pos_mul_lt hε (d ^ 2)
    let θ : ℝ≥0 := ⟨min q 1, (lt_min hq zero_lt_one).le⟩
    have hθ : θ ≤ 1 := min_le_right _ _
    have hp : (0 : ℝ) < N.card * θ := mul_pos (by exact_mod_cast card_pos.2 ⟨a, ha⟩) (lt_min hq zero_lt_one)
    let z := fun v ↦ geodesicInterpolate (β • y v) (x v) θ
    have H := (projective_limit_is_objective_support p N z).le w hw.fin
    rw [show complexPlaceFourierKernel p N z = (N.card * θ) • φ from h.conv_interpolation_eq_smul_witness hθ,
      cone_pairing_smul_right, divisorDegree, hw.dg] at H
    push_cast at H
    let r := m ^ 2 + f - 2 * t
    have hdv v (hv : v ∈ N) : dist (y v) (x v) ^ 2 = r := by
      rw [dist_sq_eq_norm_sq_sub_pairing, hy v hv, hx v hv, ht v hv]
    have htest v (hv : v ∈ N) :
        θ * (s ^ 2 * m ^ 2 - r + (1 - θ) * d ^ 2) / 2 + s * m ^ 2 - s ^ 2 * m ^ 2 ≤
          s * asymptoticJetPairing v (z v) w := by
      have h1 := dist_sq_geodesic_interpolate_le (β • y v) (x v) (y v) ⟨θ.coe_nonneg, hθ⟩
      rw [hdist v hv, e, hdv v hv, h.eventually_preserved_condition v hv] at h1
      change dist (y v) (z v) ^ 2 ≤ _ at h1
      nlinarith [hsl v hv (z v), sq_nonneg (s * m - dist (y v) (z v))]
    have hsum := sum_le_sum htest
    rw [← mul_sum, sum_const, nsmul_eq_mul] at hsum
    have hb : s ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * s * conePairing w φ + θ * d ^ 2 := by
      refine le_of_mul_le_mul_left ?_ hp
      linarith [mul_le_mul_of_nonneg_left H hs.le, congrArg (· * (s * m ^ 2)) hk]
    dsimp only [r] at hb
    rw [← e, sq_abs, e] at hb
    have hq'' : (θ : ℝ) * d ^ 2 ≤ ε :=
      (mul_le_mul_of_nonneg_right (min_le_left q 1) (sq_nonneg d)).trans (by simpa [mul_comm] using hq'.le)
    linarith
  constructor
  · intro hk hβ
    have hβ' : (1 : ℝ) < β := by exact_mod_cast hβ
    have e : |1 - (β : ℝ)| = β - 1 := by grind
    have hip := bound (sub_pos.2 hβ') (by linarith) e
    have hca := hsl a ha (β • y a)
    rw [hdist a ha, e] at hca
    have h3 := pairBound (x a) (y b) w hw.fin
    rw [eval_const_filtration, hw.evaluationFiber hc (hy c hc), hw.con b hb, hw.dg] at h3
    linarith [hdiff a ha w, cone_pairing_comm φ w,
      le_of_mul_le_mul_left (by linarith : (β - 1) * (β * m ^ 2 - t) ≤ (β - 1) * conePairing w φ) (sub_pos.2 hβ')]
  · intro hk hβ
    have hip := bound (by linarith) (by linarith) (abs_of_pos (by linarith))
    have hslope {v} (hv : v ∈ N) {θ : ℝ≥0} (hθ : θ ≤ 1) ξ := by
      have h := inner_prod_le_slope_sub_of_dist_sq (ξ := w) (z := 0) (z' := y v) (s := v)
        (by rw [dist_comm, ← radialNorm, hy v hv, hw.norm, completed_filtration_pairing_zero, hw.con v hv]
            linarith) ξ
      have hi := slope_pairing_has_pairing_properties ξ v 0 (y v) θ ⟨θ.coe_nonneg, hθ⟩
      simp [ConeCalculus.geodesic_interpolate_zero_left _ hθ, completed_filtration_pairing_zero] at hi h
      exact (mul_le_mul_of_nonneg_left h θ.coe_nonneg).trans hi
    have hww : conePairing w w = m ^ 2 := by rw [cone_pairing_self, hw.norm]
    have hs := hslope ha hβ.le w
    have hf := slope_pairing_le_fiber_pairing w a (x a)
    rw [hww] at hs
    rw [hw.evaluationFiber ha (hy a ha), cone_pairing_comm, ht a ha] at hf
    have hφw : conePairing φ w = t - β * m ^ 2 := le_antisymm (by linarith [hdiff a ha w])
      (by rw [cone_pairing_comm]
          simp_all)
    have hΦ : radialNorm (φ ⊞₂ β • w) ^ 2 = f := by
      rw [radial_norm_sq_box, radial_norm_smul, h.norm, hw.norm, cone_pairing_smul_right, hφw,
        hd]
      ring
    have hwBox := pairing_sum_le_pairing_box w φ (β • w)
    have hφBox := pairing_sum_le_pairing_box φ φ (β • w)
    rw [cone_pairing_smul_right, hww] at hwBox
    rw [cone_pairing_smul_right, cone_pairing_self, h.norm, hφw, hd] at hφBox
    set ξ := φ ⊞₂ β • w with hξ
    have hpair : t ≤ conePairing w ξ := by nlinarith
    have hcon v (hv : v ∈ N) : f ≤ asymptoticJetPairing v (x v) ξ := by
      linarith [hdiff v hv ξ, hslope hv hβ.le ξ, mul_le_mul_of_nonneg_left hpair β.coe_nonneg]
    have hfiber v (hv : v ∈ N) := IsQuadraticallyExposed.fiber_eq_of_norm_sq_le_twice_slope
      (s := v) (z := x v) (ξ := ξ) (by rw [hx v hv, hΦ]; linarith [hcon v hv])
    have s1 := sum_le_sum fun v hv ↦ hww ▸ hslope hv hβ.le w
    have hupper v (hv : v ∈ N) : asymptoticJetPairing v (β • y v) ξ ≤ β * t := by
      have e := slope_pairing_le_fiber_pairing ξ v (x v)
      rw [hfiber v hv, cone_pairing_self, hx v hv] at e
      linarith [hdiff v hv ξ]
    have s2 := sum_le_sum hupper
    rw [sum_const, nsmul_eq_mul] at s1 s2
    have hD := objective_add_le_box N (fun v ↦ β • y v) h.fin (hw.fin.smul β)
    rw [filtration_objective_smul, h.deg, ← hξ] at hD
    simp [divisorDegree, hw.dg] at hD
    have h3 := pairBound (y a) (x b) ξ (h.fin.box (hw.fin.smul β))
    have h4 := hslope ha le_rfl ξ
    rw [eval_const_filtration, hfiber c hc] at h3
    rw [one_smul, NNReal.coe_one, one_mul] at h4
    have hdegree : 0 ≤ ∑ v ∈ N, asymptoticJetPairing v (β • y v) w - 2 * m ^ 2 := by nlinarith
    linarith [hcon b hb, mul_nonneg β.coe_nonneg hdegree, congrArg (· * t) hk]

end Order

end

open ProjectiveDigitRealization ProjectivePlaneEnergy
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {X P L : ProjectiveDigitRealization a}
private abbrev indexedStep (X : ProjectiveDigitRealization a) (v : OnePoint K) :=
  X.projectivePointFiltration (Function.invFun (primePointEmbedding p) v)
section
omit [Infinite K] [CharP K p] [PerfectRing K p]
private theorem embedded_direction_mem_prime_grid s : primePointEmbedding p s ∈ primeFieldProjectivePoints p K :=
  by simp [primeFieldProjectivePoints]
private theorem coe_card_mapped_prime_field_points : ((primeFieldProjectivePoints p K).card : ℝ) = p + 1 := by
  simp only [primeFieldProjectivePoints, map_univ_prime_field_points, Nat.cast_add, Nat.cast_one]
private theorem norm_extended_line_eq_infty (X : ProjectiveDigitRealization a) :
    ∀ v ∈ primeFieldProjectivePoints p K, radialNorm (indexedStep X v) = radialNorm (X.projectivePointFiltration OnePoint.infty) :=
  forall_prime_field_projective_points fun s ↦ by
    simpa [indexedStep, invFun_prime_field_point_apply] using X.norm_midpoint_eq_of_points s OnePoint.infty
private theorem inner_prod_extended_lines_eq_half (h : AreCompatibleRealizations L X) :
    ∀ v ∈ primeFieldProjectivePoints p K, conePairing (indexedStep L v) (indexedStep X v) = basisVectorPairing L X / 2 :=
  forall_prime_field_projective_points fun s ↦ by
    simpa [indexedStep, invFun_prime_field_point_apply] using h.inner_midpoint_eq_half_of_compatible s
end
private theorem energy_eq_norm_projective_convolution (X : ProjectiveDigitRealization a) : X.S = radialNorm (complexPlaceFourierKernel p (primeFieldProjectivePoints p K) (indexedStep X)) := by
  rw [star_norm_eq_projective_line_norm, projective_norm_eq_support_norm]
  rfl
private theorem exists_extremizer_of_support_bound (h : L.IsSharpStar) :
    ∃ w : FrobeniusFamilyFiltration p M, IsOppositeFamilyExtremizer (primeFieldProjectivePoints p K) (indexedStep L) (radialNorm (L.projectivePointFiltration OnePoint.infty)) w := by
  refine IsEqualNormOppositeFamily.exists_extremizer_of_support_bound ⟨forall_prime_field_projective_points fun s ↦
    forall_prime_field_projective_points fun t hst ↦ ?_, norm_extended_line_eq_infty L⟩
    (by simp only [primeFieldProjectivePoints, map_univ_prime_field_points]
        exact Nat.succ_le_succ (Fact.out : p.Prime).two_le) ?_
  · simp [indexedStep, invFun_prime_field_point_apply]
    exact L.projective_point_filtrations_opposite (ne_of_apply_ne _ hst)
  · rw [coe_card_mapped_prime_field_points, ← energy_eq_norm_projective_convolution, (is_sharp_star_iff_star_norm_eq L).1 h]
    linarith

end ProjectiveComparison

open ProjectiveComparison ProjectivePlaneEnergy

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
namespace ProjectiveDigitRealization
/-- Takes the negative pairing of the unit direction of the third configuration with the convolution at zero and infinity of the first two. -/
def mixedLinePairing (A B Y : ProjectiveDigitRealization a) :=
  -conePairing (Y.projectivePointFiltration (1 : ZMod p)) (A.projectivePointFiltration (0 : ZMod p) ⊞₂ B.projectivePointFiltration OnePoint.infty)
variable {X Y Z A B : ProjectiveDigitRealization a}
theorem AreCompatibleRealizations.configuration_pairing_nonneg (h : AreCompatibleRealizations X Y) : 0 ≤ basisVectorPairing X Y := by
  linarith [inner_prod_projective_lines_of_ne h (zero_ne_one' (p := p)).symm, inner_prod_projective_lines_of_ne h onePoint_infty_ne_one.symm,
    pairing_sum_nonpos_of_box_eq_zero (Y.projective_point_filtrations_opposite onePoint_zero_ne_infty) (X.projectivePointFiltration ((1 : ZMod p) : OnePoint (ZMod p)))]

theorem Le.configuration_pairing_mono_left (h : Le X Y) (hX : AreCompatibleRealizations X Z) (hY : AreCompatibleRealizations Y Z) : basisVectorPairing X Z ≤ basisVectorPairing Y Z := by
  obtain ⟨W, hW⟩ := h
  have hWZ := hW.compatible_complement_of_box hX hY
  linarith [hW.basisVectorPairing hX hWZ, hWZ.configuration_pairing_nonneg]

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
  simp [mixedLinePairing]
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
  simpa only [neg_add] using neg_le_neg (pairing_sum_le_pairing_box _ _ _)

theorem mixed_line_pairing_add_right_le {Y₁ Y₂} (h : IsRealizationBox Y₁ Y₂ Y) (A B) : mixedLinePairing A B Y ≤ mixedLinePairing A B Y₁ + mixedLinePairing A B Y₂ := by
  simp only [mixedLinePairing, h.projectivePointFiltration, cone_pairing_comm _ (A.projectivePointFiltration _ ⊞₂ _)]
  simpa only [neg_add] using neg_le_neg (pairing_sum_le_pairing_box _ _ _)

/-- A mixed line pairing bounded by half the pairing difference gives an order relation between the compatible configurations. -/
theorem le_of_mixed_line_pairing_le (h : AreCompatibleRealizations X Z) (hN : mixedLinePairing Z X X ≤ (basisVectorPairing Z X - basisVectorPairing X X) / 2) : Le X Z := by
  refine IsOffDiagonalConvConstant.le (fun s t u hst hThirdDirectionNe ↦ ?_) h.symm
  by_cases htu : t = u
  · simp_all
  exact off_diagonal_conv_eq_of_pairing_le h.symm hst hThirdDirectionNe (mixed_line_pairing_eq_of_distinct Z X X hst hThirdDirectionNe htu ▸ hN)

variable [IsAlgClosed K] (hM : M.totalValuation = 1)
include hM
theorem HasSharpStarComparison.le {P} (h : HasSharpStarComparison X P) : Le X P ∧ Le P ((p : ℝ≥0) • X) := by
  let L := (p : ℝ≥0)⁻¹ • P
  have hP : (p : ℝ≥0) • L = P := by
    change (p : ℝ≥0) • ((p : ℝ≥0)⁻¹ • P) = P
    rw [digit_realization_smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero), digit_realization_one_smul]
  have hc : AreCompatibleRealizations L X := by simpa [digit_realization_one_smul, L] using h.compat.symm.smul _ 1
  have hx v (hv : v ∈ primeFieldProjectivePoints p K) := norm_extended_line_eq_infty X v hv
  have h0 := embedded_direction_mem_prime_grid (K := K) (p := p) (0 : ZMod p)
  have hi := embedded_direction_mem_prime_grid (K := K) (p := p) OnePoint.infty
  have h1 := embedded_direction_mem_prime_grid (K := K) (p := p) (1 : ZMod p)
  have hne := (primePointEmbedding (K := K) p).injective.ne onePoint_zero_ne_infty
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hscale : ((p : ℝ≥0) + 1) * (2 / ((p : ℝ≥0) + 1)) = 2 := mul_div_cancel₀ _ (by positivity)
  obtain ⟨φ, hφ⟩ := exists_common_slope_witness_of_norm (Finset.card_pos.2 ⟨_, hi⟩)
    (z₀ := fun v ↦ (2 / ((p : ℝ≥0) + 1)) • indexedStep P v) (x := indexedStep X)
    (d := dist ((2 / ((p : ℝ≥0) + 1)) • P.projectivePointFiltration OnePoint.infty) (X.projectivePointFiltration OnePoint.infty))
    (by simpa [← projective_point_filtration_smul, ← energy_eq_norm_projective_convolution] using
      h.conv_triple_eq_self.rescaled_sharp_star_norm_zero hM)
    (forall_prime_field_projective_points fun s ↦ by
      simp only [indexedStep, invFun_prime_field_point_apply, ← projective_point_filtration_smul]
      exact dist_midpoint_eq_of_points _ _ _ _)
    (by rw [← energy_eq_norm_projective_convolution, h.eq, scaledMidpointDistance, ← hscale, mul_smul, dist_scale_cone_points,
          coe_card_mapped_prime_field_points, dist_comm]; simp)
  refine ⟨le_of_mixed_line_pairing_le h.compat ?_, ?_⟩
  · obtain ⟨w, hw⟩ := exists_extremizer_of_support_bound h.conv_triple_eq_self
    have key := (hφ.eventually_le_rank_bound hw (norm_extended_line_eq_infty P)
      (fun v hv ↦ by rw [hx v hv]) (inner_prod_extended_lines_eq_half h.compat.symm) h0 hi h1 hne).2
      (by rw [coe_card_mapped_prime_field_points]; push_cast; field_simp)
      (by rw [div_lt_one (by positivity)]; exact_mod_cast (Fact.out : p.Prime).two_le.trans_lt (lt_add_one p))
    simp only [indexedStep, invFun_prime_field_point_apply] at key
    unfold mixedLinePairing
    rw [midpoint_norm_sq] at key
    linarith [cone_pairing_self (X.f 0)]
  have hLP : L.IsSharpStar := (is_sharp_star_prime_smul_iff hM).1 (hP.symm ▸ h.conv_triple_eq_self)
  obtain ⟨w, hw⟩ := exists_extremizer_of_support_bound hLP
  rw [← hP] at hφ
  simp [projective_point_filtration_smul, ← mul_smul] at hφ
  have key := (hφ.eventually_le_rank_bound hw (norm_extended_line_eq_infty L)
    (fun v hv ↦ by rw [hx v hv]) (inner_prod_extended_lines_eq_half hc) h0 hi h1 hne).1
    (by rw [coe_card_mapped_prime_field_points]; push_cast; grind)
    (by rw [div_mul_eq_mul_div, one_lt_div (by positivity)]; linarith)
  have hLX : Le L X := le_of_mixed_line_pairing_le hc (by
    simp only [indexedStep, invFun_prime_field_point_apply] at key
    unfold mixedLinePairing
    rw [midpoint_norm_sq, show basisVectorPairing L X = basisVectorPairing X L from cone_pairing_comm _ _] at key
    linarith [cone_pairing_self (L.f 0)])
  simpa only [hP] using hLX.smul (p : ℝ≥0)

end ProjectiveDigitRealization

end Shukta.DigitFiltrations
end
end
end
