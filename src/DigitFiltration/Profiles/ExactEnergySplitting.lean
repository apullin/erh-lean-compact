module

public import DigitFiltration.Profiles.RoundingEnergy
public import DigitFiltration.Projective.PlaneNormLimits
import Filtration.Valued.StepComparisons
public import DigitFiltration.Projective.FlatConfigurationOrder
public import DigitFiltration.Projective.StarNormBounds

/-! Bounds centered profile pairings using frame orthogonality and proves exact orthogonal splitting when the projective energy defect vanishes. -/

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.ProfilePairingBounds
open Set MetricCone BoundedMeasurableProfile ProjectiveDigitRealization

section
open NNReal ConfigurationSpectrum ProfileRepresentation HasUniformPairingBound

section GradedFiltrationAssembly
variable {p : ℕ}
open Classical in
def spliceConfig {A : Set ℝ} (hA : MeasurableSet A) (γ δ : BoundedMeasurableProfile (p := p)) : BoundedMeasurableProfile (p := p) :=
  ⟨A.piecewise γ.1 δ.1, γ.2.1.piecewise hA δ.2.1, (γ.2.2.union δ.2.2).mono (by grind [piecewise])⟩

theorem unit_smul_apply (t : ℝ≥0) (γ : BoundedMeasurableProfile (p := p)) (μ) : (γ.smul t).1 μ = t * γ.1 μ := rfl

theorem profileQuantile_bounded_on_Ioc (γ : BoundedMeasurableProfile (p := p)) : ∃ R : ℝ≥0, ∀ μ ∈ Ico (1 : ℝ) p, γ.1 μ ≤ R :=
  γ.2.2.imp fun _ ↦ forall_mem_image.mp

end GradedFiltrationAssembly

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {X : ProjectiveDigitRealization a} (B : ProfileRepresentation X)

theorem dist_le_of_bounded_steps_rel_le {ψ ψ' : BoundedMeasurableProfile (p := p)} {A : Set ℝ} (hA : MeasurableSet A) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - ψ'.1 μ| ≤ ε)
    (h' : ∀ μ ∈ Ico (1 : ℝ) p, μ ∉ A → ψ.1 μ = ψ'.1 μ) :
    dist ((B.filtrationEntropyProfile ψ).f 0) ((B.filtrationEntropyProfile ψ').f 0) ≤ ε * √(B.m.real A) := by
  have := fin B
  apply le_of_sq_le_sq
  rw [(dist_sq_eq_slope_difference_moment B ..).1, mul_pow, Real.sq_sqrt measureReal_nonneg,
    mul_comm, ← smul_eq_mul, ← integral_indicator_const _ hA]
  apply integral_mono_of_nonneg _
  · fun_prop
  · filter_upwards [B.ae_mem_fundamental_interval]
    grind [indicator, sq_le_sq, sq_nonpos_iff]
  filter_upwards
  intros
  all_goals positivity

/-- Subtracts the reference profile contribution from half the difference between the weighted point norm sum and the squared line norm. -/
def profilePairingBudget (z : OnePoint (ZMod p) → M.F) (c : BoundedMeasurableProfile (p := p)) : ℝ :=
  ((p + 1) * ∑ s, radialNorm (z s) ^ 2 - primeFieldSectionNorm z ^ 2) / 2 - p * radialNorm ((B.filtrationEntropyProfile c).f 0) ^ 2
/-- Requires each value on the fundamental interval to be zero or an integer power of p times the argument. -/
def IsGeometricGridProfile (c : BoundedMeasurableProfile (p := p)) : Prop :=
  ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ = 0 ∨ ∃ n : ℤ, c.1 μ = μ * (p : ℝ) ^ n
variable {B} [IsAlgClosed K] (hM : M.totalValuation = 1) {z : OnePoint (ZMod p) → M.F} (hz : IsFrameOrthogonal B z)
  {c : BoundedMeasurableProfile (p := p)} (hc : IsGeometricGridProfile c)
include hM hz hc

/-- A geometric grid profile scaled by p on a measurable set satisfies the uniform centered pairing bound. -/
theorem uniform_bound_for_piecewise_prime_scale {A : Set ℝ} (hA : MeasurableSet A) :
    HasUniformPairingBound B z c (spliceConfig hA (c.smul p) c) (profilePairingBudget B z c) := by
  let q := spliceConfig hA (c.smul p) c
  have eq : radialNorm ((B.filtrationEntropyProfile q).f 0) ^ 2 + p * radialNorm ((B.filtrationEntropyProfile c).f 0) ^ 2 =
      (p + 1) * basisVectorPairing (B.filtrationEntropyProfile q) (B.filtrationEntropyProfile c) := by
    simp [← configuration_pairing_self, cone_pairing_eq_joint_moment B, ← integral_const_mul,
      ← integral_add (integrable_slope_product B _ _) ((integrable_slope_product B _ _).const_mul _)]
    congr
    simp [q, spliceConfig, piecewise, unit_smul_apply, apply_ite toReal]
    grind
  have flat := image_is_flat_of_geometric_profile hM B q fun x hx => by
    unfold q spliceConfig piecewise
    dsimp [unit_smul_apply]
    split
    · rcases hc x hx with h | ⟨n, hn⟩
      · grind
      · right
        use n + 1
        push_cast
        grind [zpow_add_one₀]
    exact hc x hx
  intro σ
  unfold centeredProfilePairing profilePairingBudget
  linarith [hz.line_norm_sq_le_sum_sq_sub_pairings hM σ flat]

/-- Provides a single bound for the sequence of profile estimates in the centered pairing argument. -/
theorem exists_uniform_profile_bound : ∃ D : ℝ, ∀ (n : ℕ) (ψ : BoundedMeasurableProfile (p := p)),
    (∀ μ ∈ Ico (1 : ℝ) p, (n + 1) * c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ (n + 1) * (p * c.1 μ)) →
      HasUniformPairingBound B z c ψ ((n + 1) * profilePairingBudget B z c + D) := by
  rcases profileQuantile_bounded_on_Ioc c with ⟨R, hr⟩
  -- The base case determines a single error bound for the entire induction.
  econstructor
  intro n
  induction n
  all_goals intro ψ h
  · simp
    refine' ultralimit_of_tendsto_dist_zero (uniform_bound_for_piecewise_prime_scale hM hz hc .empty)
      (dist_le_of_bounded_steps_rel_le B .univ (p * R).2 ..)
    all_goals
      intro x hx
      simp [spliceConfig, abs_le]
    constructor
    all_goals nlinarith [h x hx, hr x hx]
  · rename_i n ih
    push_cast
    rw [add_one_mul, add_right_comm]
    -- Subtract p * c where that leaves at least (n + 1) * c, and c elsewhere.
    refine' add
      (ih (subNonnegativeProfile ψ _)
        fun x hx ↦ ⟨le_tsub_of_add_le_right _, tsub_le_iff_right.mpr _⟩)
      (uniform_bound_for_piecewise_prime_scale hM hz hc
        (measurableSet_le (c.2.1.const_mul (n + 1 + p)) ψ.2.1))
      (B.is_profile_sum_of_eq_add_on fun x hx ↦ (tsub_add_cancel_of_le _).symm)
    all_goals
      unfold spliceConfig piecewise
      dsimp [unit_smul_apply]
      split
      all_goals nlinarith [h x hx]

theorem uniform_pairing_bound_of_grid_profile {ψ : BoundedMeasurableProfile (p := p)}
    (hψ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ ψ.1 μ ∧ ψ.1 μ ≤ p * c.1 μ) :
    HasUniformPairingBound B z c ψ (profilePairingBudget B z c) := by
  rcases exists_uniform_profile_bound hM hz hc with ⟨D, hd⟩
  intro σ
  by_contra! e
  rcases exists_lt_nsmul (sub_pos.mpr e) D with ⟨n, hn⟩
  specialize hd n (smul (n + 1) ψ) (fun x hx ↦ mul_right_mono.mapsTo_Icc (hψ x hx)) σ
  simp_all [centered_profile_pairing_smul]
  linarith

omit [IsAlgClosed K] hM hz hc in
theorem uniform_pairing_bound_of_profile_le {ψ : BoundedMeasurableProfile (p := p)}
    (h : ∀ᵐ μ ∂B.m, c.1 μ < ψ.1 μ ∧ ψ.1 μ < p * c.1 μ) :
    let A := fun ε : ℝ => {μ | (ψ.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ ψ.1 μ + ε}
    (∀ ε, MeasurableSet (A ε)) ∧ Tendsto (fun ε => √(B.m.real (A ε))) (𝓝[>] 0) (𝓝 0) := by
  have := fin B
  intro A
  have hm (ε) : MeasurableSet (A ε) := by
    have hψ := ψ.2.1.coe_nnreal_real
    have hc := c.2.1.coe_nnreal_real
    exact (measurableSet_le hψ (hc.add_const ε)).union
      (measurableSet_le (hc.const_mul (p : ℝ)) (hψ.add_const ε))
  refine ⟨hm, ?_⟩
  rw [← Real.sqrt_zero]
  apply Tendsto.sqrt
  erw [ENNReal.tendsto_toReal_zero_iff, ← OuterMeasureClass.measure_empty B.m]
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ .empty hm (h.mono ?_)
  intros
  rify at *
  apply eventually_nhdsWithin_of_eventually_nhds
  simp [A, ← lt_sub_iff_add_lt', eventually_and]
  exact ⟨eventually_lt_nhds (by linarith), eventually_lt_nhds (by linarith)⟩

theorem centered_pairing_bound_of_restriction {firstSummandProfile : BoundedMeasurableProfile (p := p)}
    (h₀ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ firstSummandProfile.1 μ ∧ firstSummandProfile.1 μ ≤ p * c.1 μ)
    (h : ∀ᵐ μ ∂B.m, c.1 μ < firstSummandProfile.1 μ ∧ firstSummandProfile.1 μ < p * c.1 μ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ ψ : BoundedMeasurableProfile (p := p), (∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - firstSummandProfile.1 μ| ≤ ε) →
      HasUniformPairingBound B z c ψ (profilePairingBudget B z c + η * ε) := by
  obtain ⟨hm, ht⟩ := uniform_pairing_bound_of_profile_le h
  filter_upwards [(ht.const_smul_zero (nonexpansive B z c)).eventually_lt_const hη,
    self_mem_nhdsWithin] with ε hl he ψ k σ
  grw [← hl, smul_eq_mul, mul_right_comm, mul_assoc]
  -- Splice on the exceptional set from the measure estimate.
  refine' ultralimit_of_tendsto_dist_zero
    (uniform_pairing_bound_of_grid_profile hM hz hc (ψ := spliceConfig (hm ε) firstSummandProfile ψ) _)
    (dist_le_of_bounded_steps_rel_le B (hm ε) ..) σ
  all_goals
    try unfold spliceConfig piecewise
    rify at *
    grind

end

section
open CompleteCAT0Space EquivariantFiltrationGeometry
section ProfileRoundingBounds
variable {p : ℕ} [Fact p.Prime]
theorem rounded_profile_pointwise_comparison (γ : BoundedMeasurableProfile (p := p)) (μ : ℝ) (hμ : μ ∈ Ico (1 : ℝ) p) :
    γ.roundProfileUp.1 μ ≤ (γ.smul p).1 μ ∧ (γ.smul p).1 μ ≤ p * γ.roundProfileUp.1 μ :=
  ⟨γ.rounded_profile_le_prime_mul hμ, mul_le_mul' le_rfl (γ.profile_le_rounded_profile hμ)⟩
end ProfileRoundingBounds
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {X : ProjectiveDigitRealization a} {B : ProfileRepresentation X}
theorem ae_strict_rounding_at_regular_level {l : ℝ≥0} (hl : IsRegularRoundingLevel p B.m l) : ∀ᵐ μ ∂B.m,
    let r := (BoundedMeasurableProfile.const (p := p) l).roundProfileUp.1 μ
    r < (p : ℝ≥0) * l ∧ (p : ℝ≥0) * l < p * r := by
  filter_upwards [B.ae_mem_fundamental_interval, measure_eq_zero_iff_ae_notMem.1 hl.2] with μ hμ hne
  have h := round_up_mem_Ico_mul_prime (p := p) (NNReal.coe_pos.2 hl.1) (one_pos.trans_le hμ.1)
  change roundUpGeometric p l μ ≠ l at hne
  dsimp only
  simp only [← NNReal.coe_lt_coe, NNReal.coe_mul, coe_rounded_profile_apply _ hμ, NNReal.coe_natCast]
  exact ⟨h.2, mul_lt_mul_of_pos_left (h.1.lt_of_ne hne.symm) (zero_lt_one.trans (one_lt_prime_real (p := p)))⟩
/-- Applies the chosen projective frame change at each direction to a fixed base filtration. -/
def frameOrbitFiltration (a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M) (z₀ : M.F) (s : OnePoint (ZMod p)) : M.F := a.actOnFiltration2 (projectiveFrameChange s) z₀
variable {z₀ : M.F}
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- The frame orbit preserves the pairings with the first primal coordinate, the complementary primal coordinate, and the complementary dual coordinate. -/
theorem frame_orbit_inner_prod_coordinates (W : ProjectiveDigitRealization a) (s) : conePairing (frameOrbitFiltration a z₀ s) (W.F (projectiveDigitVector s)) = conePairing z₀ (W.f 0) ∧
    conePairing (frameOrbitFiltration a z₀ s) (W.F (projectiveFrameComplement s)) = conePairing z₀ (W.f 1) ∧
      conePairing (frameOrbitFiltration a z₀ s) (W.H (projectiveDigitCovector s)) = conePairing z₀ (W.h 1) := by
  simp only [frameOrbitFiltration, ← frame_change_first_basis s, ← frame_change_second_basis s, ← frame_change_second_dual s,
    ← W.vector_equivariant _ _ (digit_basis_vector_ne_zero 0), ← W.vector_equivariant _ _ (digit_basis_vector_ne_zero 1),
    ← W.covector_equivariant _ _ (coordinate_covector_is_finite 1), inner_group_act_eq, and_self]
/-- States that the base filtration pairs to zero with the second primal and dual coordinates of every represented profile. -/
def IsBaseFrameOrthogonal (B : ProfileRepresentation X) (z₀ : M.F) : Prop :=
  ∀ δ, conePairing z₀ ((B.filtrationEntropyProfile δ).f 1) = 0 ∧ conePairing z₀ ((B.filtrationEntropyProfile δ).h 1) = 0
/-- Provides the frame orthogonality relation induced from the base compatibility data. -/
theorem IsBaseFrameOrthogonal.frameOrthogonality (h : IsBaseFrameOrthogonal B z₀) : IsFrameOrthogonal B (frameOrbitFiltration a z₀) := fun δ s =>
  ⟨(frame_orbit_inner_prod_coordinates _ s).2.1.trans (h δ).1, (frame_orbit_inner_prod_coordinates _ s).2.2.trans (h δ).2⟩
theorem IsBaseFrameOrthogonal.centered_pairing_frame_orbit_init (h : IsBaseFrameOrthogonal B z₀) (c ψ) : centeredProfilePairing (frameOrbitFiltration a z₀) c (OppositePairExtension.init (preserved_profile_pairs_are_opposite B)) ψ =
    (p + 1) * (conePairing z₀ ((B.filtrationEntropyProfile ψ).f 0) - basisVectorPairing (B.filtrationEntropyProfile ψ) (B.filtrationEntropyProfile c)) := by
  have hs : ∀ s, conePairing ((OppositePairExtension.init (preserved_profile_pairs_are_opposite B)).d.actOnFiltration2 (frameOrbitFiltration a z₀ s))
      ((OppositePairExtension.init (preserved_profile_pairs_are_opposite B)).d.actOnFiltration2 (B.filtrationEntropyProfile ψ).V) = conePairing z₀ ((B.filtrationEntropyProfile ψ).f 0) := fun s =>
    (h.frameOrthogonality.line_pairing_direction_and_compat _ ψ s).trans (frame_orbit_inner_prod_coordinates _ s).1
  rw [centeredProfilePairing, sumExtendedSpanPairings, Finset.sum_congr rfl fun s _ => hs s, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, standard_triple_card, mul_sub]
variable [IsAlgClosed K] (hM : M.totalValuation = 1) (h : IsBaseFrameOrthogonal B z₀)
include hM h
/-- Uses base frame orthogonality to control the pairings of profile images with the base filtration. -/
theorem IsBaseFrameOrthogonal.base_frame_profile_pairing_bound (γ : BoundedMeasurableProfile (p := p)) : p * ((p + 1) * (conePairing z₀ ((B.filtrationEntropyProfile γ).f 0) -
    basisVectorPairing (B.filtrationEntropyProfile γ) (B.filtrationEntropyProfile γ.roundProfileUp))) ≤ profilePairingBudget B (frameOrbitFiltration a z₀) γ.roundProfileUp := by
  have hb := uniform_pairing_bound_of_grid_profile hM h.frameOrthogonality (fun _ hμ => γ.rounded_profile_eq_zero_or_geom_level hμ) (ψ := γ.smul p) (fun μ hμ => rounded_profile_pointwise_comparison γ μ hμ)
    (OppositePairExtension.init (preserved_profile_pairs_are_opposite B))
  rwa [centered_profile_pairing_smul, h.centered_pairing_frame_orbit_init, NNReal.coe_natCast] at hb
variable {l : ℝ≥0} (hl : IsRegularRoundingLevel p B.m l) {E : ℝ}
  (hE : E ≤ conePairing z₀ ((B.filtrationEntropyProfile (.const l)).f 0) - basisVectorPairing (B.filtrationEntropyProfile (.const l)) (B.filtrationEntropyProfile (BoundedMeasurableProfile.const l).roundProfileUp))
  (hcap : profilePairingBudget B (frameOrbitFiltration a z₀) (BoundedMeasurableProfile.const l).roundProfileUp ≤ p * ((p + 1) * E))
include hl hE hcap
omit hE in
private theorem IsBaseFrameOrthogonal.tendsto_of_approximation {η : ℝ} (hη : 0 < η) :
    ∃ t : ℝ≥0, 0 < t ∧ t ≤ 1 ∧ ∀ ψ : BoundedMeasurableProfile (p := p),
      (∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - p * l| ≤ t * (p * l)) →
      HasUniformPairingBound B (frameOrbitFiltration a z₀) (BoundedMeasurableProfile.const l).roundProfileUp ψ
        (p * ((p + 1) * E) + η * t) := by
  have hp : (0 : ℝ) < p * l := mul_pos (zero_lt_one.trans (one_lt_prime_real (p := p))) hl.1
  have hb := centered_pairing_bound_of_restriction hM h.frameOrthogonality
    (fun _ hm => rounded_profile_eq_zero_or_geom_level _ hm)
    (firstSummandProfile := (BoundedMeasurableProfile.const l).smul p)
    (rounded_profile_pointwise_comparison _) (ae_strict_rounding_at_regular_level hl) (div_pos hη hp)
  obtain ⟨ε, hb, he⟩ := (hb.and (Ioo_mem_nhdsGT hp)).exists
  let t : ℝ≥0 := ⟨ε / (p * l), (div_pos he.1 hp).le⟩
  have ht : (t : ℝ) * (p * l) = ε := div_mul_cancel₀ _ hp.ne'
  have e : η / (p * l) * ε = η * t := by change η / (p * l) * ε = η * (ε / (p * l)); ring
  refine ⟨t, div_pos he.1 hp, (div_le_iff₀ hp).2 (by simpa using he.2.le),
    fun ψ hψ σ => (hb ψ (fun μ hm => ?_) σ).trans ?_⟩
  · rw [unit_smul_apply, NNReal.coe_mul, NNReal.coe_natCast]
    exact ht ▸ hψ μ hm
  · rw [e]
    linarith

/-- Bounds the rounded constant image norm squared by its pairing with the base and shows that the error term vanishes. -/
theorem IsBaseFrameOrthogonal.rounded_const_norm_sq_le_base_pairing :
    radialNorm ((B.filtrationEntropyProfile (BoundedMeasurableProfile.const l).roundProfileUp).f 0) ^ 2 ≤
    conePairing z₀ ((B.filtrationEntropyProfile (BoundedMeasurableProfile.const l).roundProfileUp).f 0) ∧ E = 0 := by
  let c := (BoundedMeasurableProfile.const (p := p) l).roundProfileUp
  let q := (BoundedMeasurableProfile.const (p := p) l).smul p
  let σ := OppositePairExtension.init (preserved_profile_pairs_are_opposite B)
  let P := centeredProfilePairing (frameOrbitFiltration a z₀) c σ
  have smul_P (ψ) (t : ℝ≥0) : P (ψ.smul t) = t * P ψ := centered_profile_pairing_smul σ t ψ
  have eq : P q = p * ((p + 1) * E) := by
    refine le_antisymm ((uniform_pairing_bound_of_grid_profile hM h.frameOrthogonality
      (fun _ hm => rounded_profile_eq_zero_or_geom_level _ hm) (rounded_profile_pointwise_comparison _) σ).trans hcap) ?_
    dsimp only [q]
    rw [smul_P, show P (.const l) = _ from h.centered_pairing_frame_orbit_init c (.const l), NNReal.coe_natCast]
    gcongr
  -- Subtract a small multiple of any profile bounded by q and add it back using the uniform bound.
  have lower (ψ) (hψ : ∀ μ ∈ Ico (1 : ℝ) p, ψ.1 μ ≤ q.1 μ) : 0 ≤ P ψ := by
    by_contra! hn
    obtain ⟨t, ht, ht₁, hb⟩ := h.tendsto_of_approximation hM hl hcap (half_pos (neg_pos.2 hn))
    let v := ψ.smul t
    let w := q.subNonnegativeProfile v
    have hv μ (hm : μ ∈ Ico (1 : ℝ) p) : v.1 μ ≤ q.1 μ :=
      (mul_le_mul' ht₁ (hψ μ hm)).trans_eq (one_mul _)
    have hs := B.is_profile_sum_of_eq_add_on (γ := w) (γ' := v) (sumProfile := q)
      fun μ hm => (tsub_add_cancel_of_le (hv μ hm)).symm
    have hclose μ (hm : μ ∈ Ico (1 : ℝ) p) : |(w.1 μ : ℝ) - p * l| ≤ t * (p * l) := by
      change |((q.1 μ - v.1 μ : ℝ≥0) : ℝ) - _| ≤ _
      rw [NNReal.coe_sub (hv μ hm)]
      change |(p : ℝ) * l - (t : ℝ) * ψ.1 μ - p * l| ≤ _
      rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (hψ μ hm)) t.coe_nonneg
    have e := (hb w hclose).add_common_summand_preserves_bound hs σ
    change P q ≤ _ + P (ψ.smul t) at e
    rw [eq, smul_P] at e
    nlinarith [mul_pos (show (0 : ℝ) < t from ht) (neg_pos.2 hn)]
  -- Increasing the scale of q gives the opposite inequality.
  have upper : P q ≤ 0 := by
    by_contra! hp
    obtain ⟨t, ht, -, hb⟩ := h.tendsto_of_approximation hM hl hcap (half_pos hp)
    have e := hb (q.smul (1 + t)) (fun μ _ => by
      change |((1 + t : ℝ≥0) : ℝ) * (p * l) - p * l| ≤ _
      rw [NNReal.coe_add, NNReal.coe_one, add_mul, one_mul, add_sub_cancel_left, abs_of_nonneg (by positivity)]) σ
    change P (q.smul (1 + t)) ≤ _ at e
    rw [smul_P, NNReal.coe_add, NNReal.coe_one, ← eq] at e
    nlinarith [mul_pos (show (0 : ℝ) < t from ht) hp]
  have hc := lower c fun μ hm => rounded_profile_le_prime_mul _ hm
  change 0 ≤ centeredProfilePairing _ _ _ _ at hc
  rw [h.centered_pairing_frame_orbit_init, basisVectorPairing, cone_pairing_self] at hc
  have he := eq.symm.trans (upper.antisymm (lower q fun _ _ => le_rfl))
  have hp : (0 : ℝ) < p := zero_lt_one.trans (one_lt_prime_real (p := p))
  exact ⟨by nlinarith, ((mul_eq_zero.1 he).resolve_left hp.ne' |> mul_eq_zero.1).resolve_left (by positivity)⟩
end

section
open CompleteCAT0Space EquivariantFiltrationGeometry

private theorem map_box_smul_of_parallel {K : Type} [Field K] {M N : RankedSubspaceSystem.{0} K}
    (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) {x x' z : M.F}
    (o : ValuedFiltration.IsOppositeFiltration (d.actOnFiltration2 x) (d.actOnFiltration2 x'))
    (hz : ValuedFiltration.IsSplitAlongFiltration x x' z) (t : ℝ≥0) :
    d.actOnFiltration2 (z ⊞₂ t • x) = d.actOnFiltration2 z ⊞₂ t • d.actOnFiltration2 x := by
  rw [d.filtration_action_convolution (by rw [rank_morphism_map_smul, cone_pairing_smul_right,
    cone_pairing_smul_right, (map_parallel_and_pairing_eq d o hz).2.1]), rank_morphism_map_smul]

/-- A filtration orthogonal to all steps of another with zero mean has zero inner product with it. -/
theorem inner_eq_zero_of_step_inner_zero {L : Type*} [NormalizedCompleteValuedLattice L] {x y : ValuedFiltration L}
    (h : ∀ t, conePairing (ValuedFiltration.unitStep (x.step t)) y = 0) (hy : y.slopeMoment = 0) : conePairing x y = 0 := by
  rw [ValuedFiltration.pairing_eq_integral_centered_step]; simp [h, hy]

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N} {Y : ProjectiveDigitRealization a} (Φ : ApproximateProjectiveFiltration Y 0)
def hat : M.F := Φ.H₀ ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0
theorem base_filtration_aligned_at_zero : FlatLocus (Y.f 0) (Y.h 0) Φ.H₀ := by
  exact Y.opposite_pairs.is_split_along_iff_flat_locus.1
    (compatible_of_pair_defect_nonpos (Φ.pairCompatibility 0 (by norm_num)))

/-- Expresses the squared norm of the hat filtration in terms of energy, gap, and base norm. -/
theorem hat_norm_sq_formula : ((p : ℝ) + 1) ^ 2 * radialNorm (hat Φ) ^ 2 = (p + 1) ^ 2 * Y.thetaSeries -
    2 * p * (p + 1) * ((p + 1) * radialNorm (Y.f 0) ^ 2 / 2 + Φ.g) + p ^ 2 * radialNorm (Y.f 0) ^ 2 := by
  have h : conePairing Φ.H₀ (Y.f 0) + conePairing Φ.H₀ (Y.h 0) = 0 := base_filtration_aligned_at_zero Φ
  rw [hat, radial_norm_sq_box, radial_norm_smul, cone_pairing_smul_right, Φ.reference_line_norm_sq_eq_energy, Y.covector_realization_norm_eq (coordinate_covector_is_finite 0),
    eq_neg_of_add_eq_zero_right h, ApproximateProjectiveFiltration.g]
  push_cast; field_simp; ring

variable {d : EquivariantRankMorphism a b} {Y' : ProjectiveDigitRealization b} (hY : d.RelatesRealizations Y Y')
include hY
theorem inner_hat_eq_inner_H0_of_orth {u : N.F} (hu : ValuedFiltration.IsSplitAlongFiltration (Y'.f 0) (Y'.h 0) u) (h0 : conePairing u (Y'.h 0) = 0) :
    conePairing (d.actOnFiltration2 (hat Φ)) u = conePairing (d.actOnFiltration2 Φ.H₀) u := by
  have hz := Y.opposite_pairs.is_split_along_iff_flat_locus.2 (base_filtration_aligned_at_zero Φ)
  have hm := (map_parallel_and_pairing_eq d.toRankPreservingSubspaceMorphism hY.pairwise_split hz).1
  change ValuedFiltration.IsSplitAlongFiltration (d.actOnFiltration2 (Y.f 0)) (d.actOnFiltration2 (Y.h 0)) _ at hm
  rw [← hY.1, ← hY.2] at hm
  have hb : d.actOnFiltration2 (hat Φ) = d.actOnFiltration2 Φ.H₀ ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y'.h 0 := by
    rw [hY.2]
    exact map_box_smul_of_parallel _ hY.pairwise_split.symm hz.symm _
  rw [hb, cone_pairing_comm _ u]
  have e := Y'.opposite_pairs.symm.pairing_box_smul_of_parallel hm.symm hu.symm ((p : ℝ≥0) / (p + 1))
  change conePairing u (_ ⊞₂ _ • Y'.h 0) = _ + _ * conePairing u (Y'.h 0) at e
  exact e.trans (by
    rw [h0, mul_zero, add_zero]
    exact cone_pairing_comm u (d.actOnFiltration2 Φ.H₀))

theorem inner_hat_f_succ_eq_inner_H0 {W : ProjectiveDigitRealization b} (hW : AreCompatibleRealizations W Y') (i : ℕ) :
    conePairing (d.actOnFiltration2 (hat Φ)) (W.f (i + 1)) = conePairing (d.actOnFiltration2 Φ.H₀) (W.f (i + 1)) := by
  exact inner_hat_eq_inner_H0_of_orth Φ hY
    (DigitRealizationLemmas.basis_vector_mem_other_parallel_set hW 0 _)
    (DigitRealizationLemmas.basis_mixed_pairing_eq_zero_of_ne hW (Nat.succ_ne_zero i))

theorem inner_hat_h_succ_eq_inner_H0 {W : ProjectiveDigitRealization b} (hW : AreCompatibleRealizations W Y') (i : ℕ) :
    conePairing (d.actOnFiltration2 (hat Φ)) (W.h (i + 1)) = conePairing (d.actOnFiltration2 Φ.H₀) (W.h (i + 1)) := by
  have hk := DigitRealizationLemmas.basis_dual_mem_other_parallel_set hW 0 (i + 1)
  refine inner_hat_eq_inner_H0_of_orth Φ hY hk ?_
  rw [Y'.opposite_pairs.pairing_opposite_eq_neg hk, cone_pairing_comm,
    DigitRealizationLemmas.basis_mixed_pairing_eq_zero_of_ne hW.symm (Nat.succ_ne_zero i).symm, neg_zero]

/-- Bounds the inner product of the pushed hat filtration with the level-one base element from below. -/
theorem base_gap_le_inner_hat_f_one : (p + 1) * radialNorm (Y.f 0) ^ 2 / 2 - Φ.g ≤ conePairing (d.actOnFiltration2 (hat Φ)) (Y'.f 1) := by
  rw [inner_hat_f_succ_eq_inner_H0 Φ hY Y'.realizations_compatible_self 0, show Y'.f (0 + 1) = d.actOnFiltration2 (Y.f 1) from hY.F (digit_basis_vector_ne_zero 1),
    ← Φ.specialized_line_inner_second_eq_add]
  exact pairing_le_rank_morphism_pairing d.toRankPreservingSubspaceMorphism _ _

omit hY
variable [IsAlgClosed K] (hM : M.totalValuation = 1) (hN : N.totalValuation = 1)
include hN in
/-- Tail compatibility persists under the rank map and forces both shifted table pairings to vanish. -/
private theorem shifted_profile_pairings_eq_zero {X : ProjectiveDigitRealization a} {X' : ProjectiveDigitRealization b}
    (hX : d.RelatesRealizations X X') (B : ProfileRepresentation X') {z : M.F} (n : ℕ)
    (hz : ∀ v φ, IsFiniteNonzeroCovector p φ → (∀ j < n, φ (e p j) = 0) → φ v ≠ 0 →
      ValuedFiltration.IsSplitAlongFiltration (X.F (embedDigitVector succIndexEmbedding v))
        (X.H (embedDigitCovector succIndexEmbedding φ)) z)
    (δ) (i : ℕ) (hi : n ≤ i) :
    conePairing (d.actOnFiltration2 z) ((B.filtrationEntropyProfile δ).f (i + 1)) = 0 ∧
    conePairing (d.actOnFiltration2 z) ((B.filtrationEntropyProfile δ).h (i + 1)) = 0 := by
  let B' := B.transportData hN succIndexEmbedding
  have step t := B'.profile_coords_orthogonal_of_tail_compat hN n ((d.actOnFiltration2 z).step t)
    (fun v φ hφ hn hv => by
      have hv' : embedDigitVector succIndexEmbedding v ≠ 0 := fun e =>
        hv (by rw [← embed_covector_apply_embed_vector succIndexEmbedding, e, map_zero])
      have o := shifted_filtrations_opposite_of_eval_ne X' hφ hv
      change ValuedFiltration.IsSplitElement (X'.F (embedDigitVector succIndexEmbedding v))
        (X'.H (embedDigitCovector succIndexEmbedding φ)) _
      rw [hX.F hv', hX.H (hφ.embedDigitCovector succIndexEmbedding)] at o ⊢
      exact (map_parallel_and_pairing_eq d.toRankPreservingSubspaceMorphism o (hz v φ hφ hn hv)).1 t)
    δ (e p i) (coordinateCovector p i) (coordinate_covector_is_finite i)
    (fun j hj => by simp [show i ≠ j by omega]) (by simp)
  have hf := inner_eq_zero_of_step_inner_zero (fun t => (step t).1) (realization_mean_zero_and_norm _ (digit_basis_vector_ne_zero i))
  have hh := inner_eq_zero_of_step_inner_zero (fun t => (step t).2) (dual_realization_mean_zero _ (coordinate_covector_is_finite i))
  change conePairing _ ((B'.filtrationEntropyProfile δ).f i) = 0 at hf
  change conePairing _ ((B'.filtrationEntropyProfile δ).h i) = 0 at hh
  simpa only [B', ProfileRepresentation.profile_reindex_apply, reindex_realization_vector_basis,
    reindex_realization_dual_basis, succ_index_embedding_apply] using And.intro hf hh

variable {X : ProjectiveDigitRealization a} {X' : ProjectiveDigitRealization b} (hX : d.RelatesRealizations X X') (B : ProfileRepresentation X')
  (hK : integratedDegreeDefect (X.f 2) (X.h 2) Φ.H₀ ≤ 0)

include hM in
/-- Bounds the shifted valuation table defect of the pushed hat filtration in terms of energy and gap. -/
theorem shifted_table_defect_le_gap_bound (d : EquivariantRankMorphism a b) (B₁ : ProfileRepresentation (X'.transportData succIndexEmbedding)) (c) :
    profilePairingBudget B₁ (frameOrbitFiltration (b.comp (reindexFinitaryAutomorphism p succIndexEmbedding)) (d.actOnFiltration2 (hat Φ))) c ≤
      p * ((p + 1) ^ 2 * radialNorm (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g -
        radialNorm ((B₁.filtrationEntropyProfile c).f 0) ^ 2) := by
  let z := frameOrbitFiltration (b.comp (reindexFinitaryAutomorphism p succIndexEmbedding)) (d.actOnFiltration2 (hat Φ))
  have hz : z = fun s => d.actOnFiltration2 (Φ.H (projectiveDigitVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0) := by
    funext s
    dsimp only [z, frameOrbitFiltration]
    rw [SubspaceSystemAction.filtration_action_comp, ← EquivariantRankMorphism.filtration_map_commutes_with_action,
      hat, group_act_box, EquivariantFiltrationGeometry.generated_subspace_action_smul_apply,
      Φ.covector_equivariant _ _ (digit_basis_vector_ne_zero 0), frame_change_first_basis,
      shifted_action_fixes_first_dual_step]
  have hline := (Φ.proj_plane_conv_norm_sq_le.trans_eq (add_zero _)).trans
    (pow_le_pow_left₀ (radial_norm_nonneg _) ((projective_line_norm_le_reduction hM d.toRankPreservingSubspaceMorphism _).trans_eq
      (congrArg primeFieldSectionNorm hz.symm)) 2)
  have hn s : radialNorm (z s) = radialNorm (hat Φ) :=
    (norm_group_act_eq _ _ _).trans (rank_morphism_filtration_norm d.toRankPreservingSubspaceMorphism _)
  change profilePairingBudget B₁ z c ≤ _
  simp only [profilePairingBudget, hn, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, standard_triple_card]
  nlinarith [hat_norm_sq_formula Φ, vector_line_norm_sq_eq_star_add hM Y]

variable {γ : BoundedMeasurableProfile (p := p)} (hγ : d.RelatesRealizations Y (B.filtrationEntropyProfile γ))
include hX hK hγ in
/-- The pushed hat filtration satisfies the alignment condition for the shifted valuation table. -/
theorem hat_push_is_table_aligned : IsBaseFrameOrthogonal (B.transportData hN succIndexEmbedding) (d.actOnFiltration2 (hat Φ)) := by
  intro δ
  have h₀ := shifted_profile_pairings_eq_zero hN hX B 1
    (fun _ _ hφ hn hv => (Φ.reference_line_compatible_incidence hK hφ (hn 0 one_pos) hv).1) δ 1 le_rfl
  simpa only [ProfileRepresentation.profile_reindex_apply, reindex_realization_vector_basis, reindex_realization_dual_basis,
    succ_index_embedding_apply] using
    And.intro ((inner_hat_f_succ_eq_inner_H0 Φ hγ (B.compat_of_isDominated δ γ) 1).trans h₀.1)
      ((inner_hat_h_succ_eq_inner_H0 Φ hγ (B.compat_of_isDominated δ γ) 1).trans h₀.2)

theorem shifted_table_f_zero_eq_f_one (δ) : ((B.transportData hN succIndexEmbedding).filtrationEntropyProfile δ).f 0 = (B.filtrationEntropyProfile δ).f 1 := by
  rw [ProfileRepresentation.profile_reindex_apply, reindex_realization_vector_basis]; rfl

include hγ in
/-- Expresses the table weight functional via shifted table pairings and the shifted entry norm squared. -/
theorem weight_integral_eq_shifted_terms : γ.profileRoundingEnergy B.m = (p + 1) ^ 2 * radialNorm (Y.f 0) ^ 2 / 2 -
    2 * (p + 1) * basisVectorPairing ((B.transportData hN succIndexEmbedding).filtrationEntropyProfile γ) ((B.transportData hN succIndexEmbedding).filtrationEntropyProfile γ.roundProfileUp) +
      2 * radialNorm (((B.transportData hN succIndexEmbedding).filtrationEntropyProfile γ.roundProfileUp).f 0) ^ 2 := by
  have hf : radialNorm (((B.transportData hN succIndexEmbedding).filtrationEntropyProfile γ).f 0) = radialNorm (Y.f 0) := by
    rw [shifted_table_f_zero_eq_f_one, vector_realization_norm_eq _ (digit_basis_vector_ne_zero 1), hγ.1]
    exact rank_morphism_filtration_norm d.toRankPreservingSubspaceMorphism _
  have h := (B.transportData hN succIndexEmbedding).profile_integral_comparison ((p + 1) / 2) 1 γ γ.roundProfileUp
  rw [ProfileRepresentation.profile_reindex_measure] at h
  erw [BoundedMeasurableProfile.profileRoundingEnergy, integral_const_mul,
    B.profile_integral_congr_on_interval (g := fun μ => (((p : ℝ) + 1) / 2 * γ.1 μ - 1 * γ.roundProfileUp.1 μ) ^ 2)
      (fun μ hμ => by rw [γ.coe_rounded_profile_apply hμ]; ring), h]
  simp only [basisVectorPairing, cone_pairing_self, hf]
  ring

include hM hN hX hK hγ
/-- The squared energy of a projective family equals the weight functional on the table measure. -/
theorem energy_sq_eq_weight_integral : Y.S ^ 2 = γ.profileRoundingEnergy B.m := by
  have hp : (0 : ℝ) < p := zero_lt_one.trans (one_lt_prime_real (p := p))
  have hUniformUpperOrConvexity : Y.S ^ 2 ≤ γ.profileRoundingEnergy B.m := by
    rw [← B.energy_sq_eq_profile_rounding_energy hN γ]
    exact pow_le_pow_left₀ (radial_norm_nonneg _) (star_norm_le_of_reduction hM hγ) 2
  have h₁ := ((hat_push_is_table_aligned Φ hN hX B hK hγ).base_frame_profile_pairing_bound hN γ).trans
    (shifted_table_defect_le_gap_bound Φ hM d (B.transportData hN succIndexEmbedding) γ.roundProfileUp)
  have h₃ := mul_le_mul_of_nonneg_left (base_gap_le_inner_hat_f_one Φ hγ) (by positivity : (0 : ℝ) ≤ p + 1)
  have h₄ := weight_integral_eq_shifted_terms hN B hγ
  rw [shifted_table_f_zero_eq_f_one hN B γ] at h₁
  exact le_antisymm hUniformUpperOrConvexity (by linarith [le_of_mul_le_mul_left h₁ hp])

omit hγ in
/-- Gives the inner-product lower bound and exact formula for the shifted constant-weight table entry norm squared. -/
theorem const_shifted_entry_norm_sq_bounds {l : ℝ≥0} (hl : IsRegularRoundingLevel p B.m l) (hγ : d.RelatesRealizations Y (B.filtrationEntropyProfile (.const l))) :
    radialNorm ((B.filtrationEntropyProfile (BoundedMeasurableProfile.const l).roundProfileUp).f 1) ^ 2 ≤
            conePairing (d.actOnFiltration2 Φ.H₀) ((B.filtrationEntropyProfile (BoundedMeasurableProfile.const l).roundProfileUp).f 1) ∧
      radialNorm ((B.filtrationEntropyProfile (BoundedMeasurableProfile.const l).roundProfileUp).f 1) ^ 2 =
        (p + 1) ^ 2 * radialNorm (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g := by
  let B' := B.transportData hN succIndexEmbedding
  let c := (BoundedMeasurableProfile.const (p := p) l).roundProfileUp
  have hS := energy_sq_eq_weight_integral Φ hM hN hX B hK hγ
  have hx := weight_integral_eq_shifted_terms hN B hγ
  have hI := base_gap_le_inner_hat_f_one Φ hγ
  rw [← shifted_table_f_zero_eq_f_one hN B] at hI
  have hl' : IsRegularRoundingLevel p B'.m l := by rwa [ProfileRepresentation.profile_reindex_measure]
  have hcap := shifted_table_defect_le_gap_bound Φ hM d B' c
  have e := ((hat_push_is_table_aligned Φ hN hX B hK hγ).rounded_const_norm_sq_le_base_pairing hN hl'
    (E := (p + 1) * radialNorm (Y.f 0) ^ 2 / 2 - Φ.g -
      basisVectorPairing (B'.filtrationEntropyProfile (.const l)) (B'.filtrationEntropyProfile c)) (by linarith)
    (hcap.trans_eq (by rw [hS, hx]; ring)))
  rw [shifted_table_f_zero_eq_f_one hN B, inner_hat_f_succ_eq_inner_H0 Φ hγ (B.compat_of_isDominated c _) 0] at e
  rw [shifted_table_f_zero_eq_f_one hN B] at hx
  exact ⟨e.1, by rw [hS, hx]; linear_combination (-(p : ℝ) - 1) * e.2⟩

end
end Shukta.DigitFiltrations.ProfilePairingBounds

namespace Shukta.DigitFiltrations.ProjectiveFiltrationSplitting
open MetricCone CompleteCAT0Space ProjectiveDigitRealization EquivariantFiltrationGeometry EquivariantEmbeddingLemmas

section
theorem eq_of_norm_sq_sum_le_pairing {E : Type*} [MetricSpace E] [MetricCone E] {x y : E} (h : radialNorm x ^ 2 ≤ radialNorm y ^ 2)
    (h' : radialNorm y ^ 2 ≤ conePairing x y) : x = y := by
  rw [conePairing] at h'
  exact dist_eq_zero.1 (by nlinarith [dist_nonneg (x := x) (y := y)])

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
  {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
section CoordinatePairs
variable {X Y A A' C D T : ProjectiveDigitRealization a}
theorem compat_orth_f_all_levels (h : AreCompatibleRealizations X Y) (i j : ℕ) : Y.IsParallelToDigitBasis i (X.f j) :=
  DigitRealizationLemmas.basis_vector_mem_other_parallel_set h i j
theorem compat_orth_h_all_levels (h : AreCompatibleRealizations X Y) (i j : ℕ) : Y.IsParallelToDigitBasis i (X.h j) :=
  DigitRealizationLemmas.basis_dual_mem_other_parallel_set h i j
/-- Combines two filtration sums by cancelling their common summand in the lattice convolution. -/
theorem comb_box_h_eq_box_sources (hC : IsRealizationBox A D C) (hT : IsRealizationBox A' D T) (i : ℕ) :
    C.f i ⊞₂ T.h i = A.f i ⊞₂ A'.h i := by
  rw [show C.f i = _ from hC.F (digit_basis_vector_ne_zero i), show T.h i = _ from hT.H (coordinate_covector_is_finite i)]
  have o := is_opposite_basis_filtrations D i
  exact FlatLocus.box_translate_cancel_opposites o (o.to_param_constraints (compat_orth_f_all_levels hC.1 i i))
    (o.to_param_constraints (compat_orth_h_all_levels hT.1 i i))
theorem push_comb_relation (h : IsRealizationBox X Y C) (i : EquivariantRankEmbedding a b) : IsRealizationBox (X.mapAlongEmbedding i) (Y.mapAlongEmbedding i) (C.mapAlongEmbedding i) :=
  ⟨(map_embedding_compatible_iff i).2 h.1, (congrArg i.actOnFiltration2 h.2.1).trans (embedding_filtration_box i _ _),
    (congrArg i.actOnFiltration2 h.2.2).trans (embedding_filtration_box i _ _)⟩
theorem push_proj_family_V_V_prime (X : ProjectiveDigitRealization a) (i : EquivariantRankEmbedding a b) :
    (X.mapAlongEmbedding i).V = i.actOnFiltration2 X.V ∧ (X.mapAlongEmbedding i).V' = i.actOnFiltration2 X.V' :=
  ⟨(embedding_filtration_box i _ _).symm, (embedding_filtration_box i _ _).symm⟩
theorem push_compat_V_V_prime_eq {d : EquivariantRankMorphism a b} {X' : ProjectiveDigitRealization b} (h : d.RelatesRealizations X X') :
    d.actOnFiltration2 X.V = X'.V ∧ d.actOnFiltration2 X.V' = X'.V' := by
  have box {x y : M.F} {x' y' : N.F} (hx : x' = d.actOnFiltration2 x) (hy : y' = d.actOnFiltration2 y)
      (e : conePairing x' y' = conePairing x y) : d.actOnFiltration2 (x ⊞₂ y) = x' ⊞₂ y' := by
    subst x' y'
    exact map_box_eq_of_pairing_le d.toRankPreservingSubspaceMorphism e.le
  exact ⟨box h.1 (h.F (digit_basis_vector_ne_zero 1)) (X'.basis_vector_pairing_zero.trans X.basis_vector_pairing_zero.symm),
    box h.2 (h.H (coordinate_covector_is_finite 1)) (X'.basis_dual_pairing_zero.trans X.basis_dual_pairing_zero.symm)⟩

end CoordinatePairs

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : ProjectiveDigitRealization a}
  (B : ProfileRepresentation X)
/-- Predicate that a filtration is orthogonal to all table entries at a given level. -/
def IsTableOrthogonal (i : ℕ) (u : M.F) : Prop := ∀ δ, (B.filtrationEntropyProfile δ).IsParallelToDigitBasis i u ∧ conePairing u ((B.filtrationEntropyProfile δ).f i) = 0
variable {B} {i j : ℕ} {u v : M.F}
theorem IsTableOrthogonal.box (h : IsTableOrthogonal B i u) (h' : IsTableOrthogonal B i v) : IsTableOrthogonal B i (u ⊞₂ v) := fun δ => by
  have o := is_opposite_basis_filtrations (B.filtrationEntropyProfile δ) i
  refine ⟨o.is_split_along_box (h δ).1 (h' δ).1, ?_⟩
  rw [cone_pairing_comm, o.pairing_box_eq_add_of_flat_locus (h δ).1 (h' δ).1, cone_pairing_comm, (h δ).2, cone_pairing_comm, (h' δ).2, add_zero]
theorem IsTableOrthogonal.smul (h : IsTableOrthogonal B i u) (t : ℝ≥0) : IsTableOrthogonal B i (t • u) := fun δ =>
  ⟨(is_opposite_basis_filtrations (B.filtrationEntropyProfile δ) i).is_split_along_smul (h δ).1 t, by rw [cone_pairing_smul_left, (h δ).2, mul_zero]⟩
theorem isTableOrthogonal_h_of_ne (B : ProfileRepresentation X) (γ) (h : j ≠ i) : IsTableOrthogonal B i ((B.filtrationEntropyProfile γ).h j) := fun δ =>
  ⟨compat_orth_h_all_levels (B.compat_of_isDominated γ δ) i j, by
    rw [cone_pairing_comm]
    exact DigitRealizationLemmas.basis_mixed_pairing_eq_zero_of_ne (B.compat_of_isDominated δ γ) h.symm⟩
theorem isTableOrthogonal_table_pair_of_ne (B : ProfileRepresentation X) (γ γ') (h : j ≠ i) : IsTableOrthogonal B i (B.realizeFiltration γ γ' j) :=
  IsTableOrthogonal.box (fun δ => ⟨compat_orth_f_all_levels (B.compat_of_isDominated γ δ) i j,
    DigitRealizationLemmas.basis_vector_pairing_eq_zero_of_ne (B.compat_of_isDominated γ δ) h⟩) (isTableOrthogonal_h_of_ne B γ' h)
theorem IsTableOrthogonal.realizeFiltration (h : IsTableOrthogonal B i u) (γ γ') :
    ValuedFiltration.IsSplitAlongFiltration (B.realizeFiltration γ γ' i) (B.realizeFiltration γ' γ i) u ∧ conePairing u (B.realizeFiltration γ γ' i) = 0 := by
  have hz δ δ' : conePairing u (B.realizeFiltration δ δ' i) = 0 := by
    have o := (is_opposite_basis_filtrations (B.filtrationEntropyProfile δ') i).symm
    rw [ProfileRepresentation.realizeFiltration, o.pairing_sum_le_pairing_box
      (compat_orth_f_all_levels (B.compat_of_isDominated δ δ') i i).symm (h δ').1.symm,
      o.symm.pairing_opposite_eq_neg (h δ').1, (h δ).2, (h δ').2, neg_zero, add_zero]
  exact ⟨(B.mixed_profile_coords_are_opposite γ γ' i).is_split_along_iff_pairing_sum_zero u
    |>.2 (by rw [hz, hz, add_zero]), hz γ γ'⟩
theorem rounded_profile_pointwise_comparison (B : ProfileRepresentation X) (γ : BoundedMeasurableProfile (p := p)) (i : ℕ) :
    (B.filtrationEntropyProfile γ.roundProfileUp).f i ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.filtrationEntropyProfile γ).h i = B.realizeFiltration γ.roundingExcess γ.roundingShortfall i := by
  let m := γ.roundProfileUp.subNonnegativeProfile γ.roundingExcess
  have hC := B.add γ.roundingExcess m γ.roundProfileUp fun _ =>
    (add_tsub_cancel_of_le tsub_le_self).symm
  have hT := B.add γ.roundingShortfall m (γ.smul ((p + 1) / 2)) fun μ => by
    change _ = _ - _ + (_ - (_ - _))
    rw [tsub_tsub_eq_min, min_comm, tsub_add_min]
  rw [← smul_realization_covector_apply, ← (B.smul _ γ (γ.smul _) fun _ => rfl).H (coordinate_covector_is_finite i), comb_box_h_eq_box_sources hC hT i]
  rfl
theorem act_shift_table_pair_one_eq_zero (B : ProfileRepresentation X) (γ γ') :
    a.actOnFiltration2 (finitaryBasisSwap p 0 1) (B.realizeFiltration γ γ' 1) = B.realizeFiltration γ γ' 0 := by
  simp only [ProfileRepresentation.realizeFiltration, group_act_box,
    (B.filtrationEntropyProfile γ).vector_equivariant _ _ (digit_basis_vector_ne_zero 1),
    (B.filtrationEntropyProfile γ').covector_equivariant _ _ (coordinate_covector_is_finite 1),
    act_swap_basis_vector, dual_act_swap_coord, Equiv.swap_apply_right]

end

section
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N} {d : EquivariantRankMorphism a b}
  {X Y : ProjectiveDigitRealization a} {X' : ProjectiveDigitRealization b} (Φ : ApproximateProjectiveFiltration Y 0) {B : ProfileRepresentation X'} {γ : BoundedMeasurableProfile (p := p)}
theorem push_split_part_eq_box_h_zero {Y' : ProjectiveDigitRealization b} (hY : d.RelatesRealizations Y Y') :
    d.actOnFiltration2 Φ.adjustedBasisAverage = d.actOnFiltration2 Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.h 0 := by
  rw [ApproximateProjectiveFiltration.adjustedBasisAverage, hY.2]
  exact ProfilePairingBounds.map_box_smul_of_parallel _ hY.pairwise_split.symm
    (base_compatible_of_line_compatible Φ (compatible_of_pair_defect_nonpos (Φ.pairCompatibility 0 (by norm_num)))).symm _
theorem push_sig_eq_box_V_prime {Y' : ProjectiveDigitRealization b} (hY : d.RelatesRealizations Y Y') :
    d.actOnFiltration2 Φ.sig = d.actOnFiltration2 Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.V' := by
  have hV := push_compat_V_V_prime_eq hY
  have o : ValuedFiltration.IsOppositeFiltration (d.actOnFiltration2 Y.V') (d.actOnFiltration2 Y.V) := by
    rw [hV.1, hV.2]
    exact Y'.plane_filtrations_are_opposite.symm
  rw [ApproximateProjectiveFiltration.sig, ← hV.2]
  exact ProfilePairingBounds.map_box_smul_of_parallel _ o Φ.reference_line_compatible_span_pair.1.symm _
variable [IsAlgClosed K] (hM : M.totalValuation = 1) (hN : N.totalValuation = 1)
include hN in
theorem push_base_is_table_orth_succ (hX : d.RelatesRealizations X X') (hK : Φ.IsParallelCompatible X 0) (B : ProfileRepresentation X') (i : ℕ) :
    IsTableOrthogonal B (i + 1) (d.actOnFiltration2 Φ.b) := by
  intro δ
  obtain ⟨hf, hh⟩ := ProfilePairingBounds.shifted_profile_pairings_eq_zero hN hX B 0
    (fun v φ hφ _ hv => ((hK.base_compatible_and_orthogonal_of_exact Φ).2 v φ hφ hv).1) δ i (Nat.zero_le i)
  exact ⟨(is_opposite_basis_filtrations _ (i + 1)).is_split_along_iff_pairing_sum_zero _
    |>.2 (by rw [hf, hh, add_zero]), hf⟩
omit [IsAlgClosed K] in
/-- Exchanges a shifted table entry and V' for the base h-component and a table pair element. -/
theorem box_pair_exchange_identity {u : N.F} (h₁ : IsTableOrthogonal B 1 u) :
    u ⊞₂ (B.filtrationEntropyProfile γ.roundProfileUp).f 1 ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.filtrationEntropyProfile γ).V' =
      u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.filtrationEntropyProfile γ).h 0 ⊞₂ B.realizeFiltration γ.roundingExcess γ.roundingShortfall 1 := by
  rw [← rounded_profile_pointwise_comparison B γ 1, V', smul_box_distrib]
  generalize ((p : ℝ≥0) + 1) / 2 = t
  let A := B.filtrationEntropyProfile γ.roundProfileUp
  let C := B.filtrationEntropyProfile γ
  have o := is_opposite_basis_filtrations C 1
  have o' := is_opposite_basis_filtrations A 1
  have c := B.compat_of_isDominated γ.roundProfileUp γ
  have l := o.is_split_along_smul (compat_orth_h_all_levels C.realizations_compatible_self 1 0) t
  have e := DigitRealizationLemmas.box_box_interchange_of_parallel_pairs o' (o.symm.smul t)
    (o.symm.is_split_along_scale_pair (compat_orth_f_all_levels c 1 1).symm t)
    (h₁ γ.roundProfileUp).1 (o'.is_split_along_smul (compat_orth_h_all_levels c.symm 1 0) t)
    (o.symm.is_split_along_scale_pair (h₁ γ).1.symm t) (o.symm.is_split_along_scale_pair l.symm t)
  simpa only [A, C, cone_box_comm] using e.symm
include hM hN in
/-- Identifies the exact signature splitting and orthogonality of a zero-error projective filtration. -/
theorem exact_split_of_norm_sq_eq (hX : d.RelatesRealizations X X') (hK : Φ.IsParallelCompatible X 0) (hγ : d.RelatesRealizations Y (B.filtrationEntropyProfile γ))
    (h₁ : radialNorm ((B.filtrationEntropyProfile γ.roundProfileUp).f 1) ^ 2 ≤ conePairing (d.actOnFiltration2 Φ.H₀) ((B.filtrationEntropyProfile γ.roundProfileUp).f 1))
    (h₂ : radialNorm ((B.filtrationEntropyProfile γ.roundProfileUp).f 1) ^ 2 =
      (p + 1) ^ 2 * radialNorm (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    radialNorm Φ.adjustedBasisAverage ^ 2 = Y.S ^ 2 / 2 ∧ d.actOnFiltration2 Φ.H₀ = d.actOnFiltration2 Φ.b ⊞₂ (B.filtrationEntropyProfile γ.roundProfileUp).f 1 ∧
      conePairing (d.actOnFiltration2 Φ.H₀) (d.actOnFiltration2 Φ.b) = conePairing Φ.H₀ Φ.b ∧
      d.actOnFiltration2 Φ.sig = d.actOnFiltration2 Φ.adjustedBasisAverage ⊞₂ B.realizeFiltration γ.roundingExcess γ.roundingShortfall 1 ∧
      ∀ δ i, 1 ≤ i → (B.filtrationEntropyProfile δ).IsParallelToDigitBasis i (d.actOnFiltration2 Φ.adjustedBasisAverage) ∧ conePairing (d.actOnFiltration2 Φ.adjustedBasisAverage) ((B.filtrationEntropyProfile δ).f i) = 0 := by
  have hb := push_base_is_table_orth_succ Φ hN hX hK B
  let P := (B.filtrationEntropyProfile γ.roundProfileUp).f 1
  change radialNorm P ^ 2 ≤ _ at h₁
  change radialNorm P ^ 2 = _ at h₂
  have h0 : conePairing (d.actOnFiltration2 Φ.b) P = 0 := (hb 0 γ.roundProfileUp).2
  have hn z : radialNorm (d.actOnFiltration2 z) = radialNorm z := rank_morphism_filtration_norm _ _
  have hQ : radialNorm (d.actOnFiltration2 Φ.b ⊞₂ P) ^ 2 = radialNorm Φ.b ^ 2 + radialNorm P ^ 2 := by
    rw [radial_norm_sq_box, h0, hn]
    ring
  have hx : radialNorm (d.actOnFiltration2 Φ.H₀) ^ 2 = Y.thetaSeries := by
    rw [hn, Φ.reference_line_norm_sq_eq_energy]
  have lb : conePairing Φ.H₀ Φ.b ≤ conePairing (d.actOnFiltration2 Φ.H₀) (d.actOnFiltration2 Φ.b) :=
    pairing_le_rank_morphism_pairing d.toRankPreservingSubspaceMorphism _ _
  have := inner_prod_line_base_eq_norm_sq Φ (digit_basis_vector_ne_zero 0)
  have := vector_line_norm_sq_eq_star_add hM Y
  have := Φ.base_norm_sq_eq_gap_add_residual
  have := Φ.half_energy_le_residual_norm_sq hM
  have up := pairing_sum_le_pairing_box (d.actOnFiltration2 Φ.H₀) (d.actOnFiltration2 Φ.b) P
  have eq := eq_of_norm_sq_sum_le_pairing (x := d.actOnFiltration2 Φ.H₀) (y := d.actOnFiltration2 Φ.b ⊞₂ P)
    (by linarith) (by linarith)
  have n := congrArg (fun z => radialNorm z ^ 2) eq
  rw [← eq, cone_pairing_self] at up
  refine ⟨by linarith, eq, by linarith, ?_, fun δ i hi => ?_⟩
  · dsimp only [P] at eq
    rw [push_sig_eq_box_V_prime Φ hγ, eq, box_pair_exchange_identity (hb 0), ← push_split_part_eq_box_h_zero Φ hγ]
  rcases i with _ | j; · omega
  rw [push_split_part_eq_box_h_zero Φ hγ]
  exact ((hb j).box ((isTableOrthogonal_h_of_ne B γ (Nat.succ_ne_zero j).symm).smul _)) δ
end
end Shukta.DigitFiltrations.ProjectiveFiltrationSplitting
end
end
end
