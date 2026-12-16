module

public import Shukta.DigitFiltration.ProjectiveRoundingEnergy
public import Shukta.DigitFiltration.ProjectiveLineNorms

/-! Proves exact orthogonal splitting at zero energy defect, constructs independent digit samplers, and establishes barycenter convergence and stabilizer projection identities. -/

section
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
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space ProjectiveDigitRealization

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
section
variable [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]
structure ProjectiveFiltrationModel (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Infinite K] [CharP K p]
    [PerfectRing K p] [Algebra (ZMod p) K] : Type 1 where
  S : EquivariantRankArrow K (finitaryDigitAutomorphisms p)
  X : ProjectiveDigitRealization S.src.a
  X' : ProjectiveDigitRealization S.tgt.a
  modelTransfer : S.d.RelatesRealizations X X'
  B : ProfileRepresentation X'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] in
theorem Ext.preserves_extremality {S T : EquivariantRankArrow K (finitaryDigitAutomorphisms p)} (E : Ext S T) {X : ProjectiveDigitRealization S.src.a}
    {X'} (h : S.d.RelatesRealizations X X') : T.d.RelatesRealizations (X.mapAlongEmbedding E.i) (X'.mapAlongEmbedding E.i') :=
  ⟨(congrArg E.i'.actOnFiltration2 h.1).trans (E.comm _).symm, (congrArg E.i'.actOnFiltration2 h.2).trans (E.comm _).symm⟩

namespace ProjectiveFiltrationModel
open ConfigurationSpectrum
variable (σ : ProjectiveFiltrationModel K p)
@[reducible] def push {T : EquivariantRankArrow K (finitaryDigitAutomorphisms p)} (E : Ext σ.S T) : ProjectiveFiltrationModel K p :=
  ⟨T, σ.X.mapAlongEmbedding E.i, σ.X'.mapAlongEmbedding E.i', E.preserves_extremality σ.modelTransfer, σ.B.map σ.S.tgt.one E.i'⟩
@[reducible] def dual_isDominated : ProjectiveFiltrationModel K p :=
  ⟨σ.S.transportData (matrixDefectLogSum p), σ.X.dual_isDominated, σ.X'.dual_isDominated, σ.modelTransfer.dual_isDominated, σ.B.dual_isDominated σ.S.tgt.one⟩
structure HasValuationTableEntry (Y : ProjectiveDigitRealization σ.S.src.a) (γ : BoundedMeasurableProfile (p := p)) : Prop where
  compat : AreCompatibleRealizations σ.X Y
  modelTransfer : σ.S.d.RelatesRealizations Y (σ.B.filtrationEntropyProfile γ)
theorem hasValuationTableEntry_const_smul l : σ.HasValuationTableEntry (l • σ.X) (.const l) where
  compat := compatible_smul_right σ.X.realizations_compatible_self l
  modelTransfer := (σ.modelTransfer.smul l).congr ⟨rfl, rfl⟩
    (configuration_eqv_symm (σ.B.profile_image_const_eqv_smul l))

theorem HasValuationTableEntry.push {σ : ProjectiveFiltrationModel K p} {Y γ} (h : σ.HasValuationTableEntry Y γ) {T} (E : Ext σ.S T) :
    (σ.push E).HasValuationTableEntry (Y.mapAlongEmbedding E.i) γ :=
  ⟨(map_embedding_compatible_iff E.i).2 h.compat, σ.B.profile_map_apply σ.S.tgt.one E.i' γ ▸ E.preserves_extremality h.modelTransfer⟩

theorem HasValuationTableEntry.dual_isDominated {σ : ProjectiveFiltrationModel K p} {Y γ} (h : σ.HasValuationTableEntry Y γ) : σ.dual_isDominated.HasValuationTableEntry Y.dual_isDominated γ :=
  ⟨h.compat.dual_isDominated, σ.B.dual_profile_apply σ.S.tgt.one γ ▸ h.modelTransfer.dual_isDominated⟩

theorem energy_sq_eq_weight_integral {Y γ} (h : σ.HasValuationTableEntry Y γ) (Φ : ApproximateProjectiveFiltration Y 0)
    (hK : integratedDegreeDefect (σ.X.f 2) (σ.X.h 2) Φ.H₀ ≤ 0) : Y.S ^ 2 = γ.profileRoundingEnergy σ.B.m :=
  ProfilePairingBounds.energy_sq_eq_weight_integral Φ σ.S.src.one σ.S.tgt.one σ.modelTransfer σ.B hK h.modelTransfer

theorem exact_split_of_norm_sq_eq {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) (Φ : ApproximateProjectiveFiltration (l • σ.X) 0) :
    let γ : BoundedMeasurableProfile (p := p) := .const l
    radialNorm Φ.adjustedBasisAverage ^ 2 = (l • σ.X).S ^ 2 / 2 ∧
      σ.S.d.actOnFiltration2 Φ.H₀ = σ.S.d.actOnFiltration2 Φ.b ⊞₂ (σ.B.filtrationEntropyProfile γ.roundProfileUp).f 1 ∧
      conePairing (σ.S.d.actOnFiltration2 Φ.H₀) (σ.S.d.actOnFiltration2 Φ.b) = conePairing Φ.H₀ Φ.b ∧
      σ.S.d.actOnFiltration2 Φ.sig = σ.S.d.actOnFiltration2 Φ.adjustedBasisAverage ⊞₂ σ.B.realizeFiltration γ.roundingExcess γ.roundingShortfall 1 ∧
      ∀ δ i, 1 ≤ i → (σ.B.filtrationEntropyProfile δ).IsParallelToDigitBasis i (σ.S.d.actOnFiltration2 Φ.adjustedBasisAverage) ∧
        conePairing (σ.S.d.actOnFiltration2 Φ.adjustedBasisAverage) ((σ.B.filtrationEntropyProfile δ).f i) = 0 := by
  have hK : Φ.IsParallelCompatible σ.X 0 := by
    intro i hi
    refine nonpos_of_mul_nonpos_right ?_ (NNReal.coe_pos.2 hl.1)
    simpa only [integratedDegreeDefect, smul_realization_vector_apply, smul_realization_covector_apply,
      cone_pairing_smul_right, ← mul_add, ← mul_neg] using Φ.pairCompatibility i hi
  have table := (σ.hasValuationTableEntry_const_smul l).modelTransfer
  obtain ⟨normLe, normEq⟩ := ProfilePairingBounds.const_shifted_entry_norm_sq_bounds Φ σ.S.src.one σ.S.tgt.one
    σ.modelTransfer σ.B (hK 2 le_rfl) hl table
  exact ProjectiveFiltrationSplitting.exact_split_of_norm_sq_eq Φ σ.S.src.one σ.S.tgt.one σ.modelTransfer hK table normLe normEq

end ProjectiveFiltrationModel
end

namespace ProjectiveFiltrationSplitting
open EquivariantFiltrationGeometry

variable [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {Y G W Y₁ Y₂ : ProjectiveDigitRealization a} {Φ : ApproximateProjectiveFiltration Y 0}
theorem exists_approx_filt_eq_sig_of_eq {ε} (h : Y₁ = Y₂) (Φ : ApproximateProjectiveFiltration Y₁ ε) :
    ∃ Ψ : ApproximateProjectiveFiltration Y₂ ε, Ψ.sig = Φ.sig ∧ Ψ.adjustedBasisAverage = Φ.adjustedBasisAverage :=
  h ▸ ⟨Φ, rfl, rfl⟩
open ValuedFiltration in
theorem orth_pair_H0_of_aligned_steps {n n' : M.F} (h : IsOppositeFiltration n n') (hn : Y.IsParallelToDigitBasis 0 n) (hn' : Y.IsParallelToDigitBasis 0 n')
    (hs : ∀ s, IsSplitAlongFiltration n n' (Y.F (projectiveDigitVector s))) (h₁ : Φ.HasApproximatePairingLowerBound 0 n) (h₂ : Φ.HasApproximatePairingLowerBound 0 n') :
    IsSplitAlongFiltration n n' Φ.H₀ := by
  have e := Finset.sum_eq_zero (s := .univ) fun s _ ↦ (h.is_split_along_iff_pairing_sum_zero _).1 (hs s)
  rw [Finset.sum_add_distrib] at e
  exact h.mem_parallel_set_of_pairing_add_nonneg (by linarith [h₁ hn, h₂ hn'])
theorem orth_level_two_H0_of_compat (hc : AreCompatibleRealizations G Y) (h₁ : Φ.HasApproximatePairingLowerBound 0 (G.f 2)) (h₂ : Φ.HasApproximatePairingLowerBound 0 (G.h 2)) :
    G.IsParallelToDigitBasis 2 Φ.H₀ :=
  orth_pair_H0_of_aligned_steps (is_opposite_basis_filtrations G 2) (compat_orth_f_all_levels hc 0 2) (compat_orth_h_all_levels hc 0 2)
    (fun s ↦ hc.symm.vector_parallel_of_kernel_or_line (coordinate_covector_is_finite 2) (by simp) (projective_vector_ne_zero s)
      (.inl (by cases s <;> simp [projectiveDigitVector]))) h₁ h₂
theorem span_pair_compatible_of_two_coords (hc : AreCompatibleRealizations G Y) (h₁ : Φ.HasApproximatePairingLowerBound 0 G.V) (h₂ : Φ.HasApproximatePairingLowerBound 0 G.V') :
    ValuedFiltration.IsSplitAlongFiltration G.V G.V' Φ.H₀ :=
  orth_pair_H0_of_aligned_steps G.plane_filtrations_are_opposite (Y.opposite_pairs.is_split_along_box hc.1 hc.2.2.1)
    (Y.opposite_pairs.is_split_along_box hc.2.1 hc.2.2.2)
    (fun s ↦ (hc.symm.plane_parallel_set_contains_point_data s).2.1) h₁ h₂
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem orth_level_one_of_zero_and_V {z} (h₀ : G.IsParallelToDigitBasis 0 z) (hV : ValuedFiltration.IsSplitAlongFiltration G.V G.V' z) :
    G.IsParallelToDigitBasis 1 z := by
  apply (is_opposite_basis_filtrations G 1).mem_parallel_set_of_pairing_add_nonneg
  rw [ProjectivePlaneEnergy.second_basis_eq_first_dual_box_direction,
    ProjectivePlaneEnergy.second_dual_eq_first_box_opp_direction]
  linarith [(G.plane_filtrations_are_opposite.is_split_along_iff_pairing_sum_zero z).1 hV,
    (G.opposite_pairs.is_split_along_iff_pairing_sum_zero z).1 h₀,
    pairing_sum_le_pairing_box z (G.h 0) G.V, pairing_sum_le_pairing_box z (G.f 0) G.V']
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem pairing_defect_nonpos_of_orth {i : ℕ} {z} (h : G.IsParallelToDigitBasis i z) :
    integratedDegreeDefect (G.f i) (G.h i) z ≤ 0 :=
  neg_nonpos.2 (((is_opposite_basis_filtrations G i).is_split_along_iff_pairing_sum_zero z).1 h).ge
/-- Bounds the second difference of squared energies by the pairing defect and base norm squared. -/
theorem second_diff_energy_le_defect [IsAlgClosed K] (hM : M.totalValuation = 1) (h₁ : IsRealizationBox Y W Y₁)
    (h₂ : IsRealizationBox W Y₂ Y) (v₁ : Φ.ConstraintTerm 0 Y₁) (v₂ : Φ.ConstraintTerm 0 Y₂) : Y₁.S ^ 2 + Y₂.S ^ 2 - 2 * Y.S ^ 2 ≤
      -(2 * (p + 1)) * integratedDegreeDefect (W.f 0) (W.h 0) Φ.H₀ + 4 * ((p + 1) * radialNorm (W.f 0)) ^ 2 := by
  have o := Y.opposite_pairs
  have ow := W.opposite_pairs
  have hc := h₁.1.symm
  have bound {Z w} (e : Z.f 0 = Y.f 0 ⊞₂ w) hw
      (v : Φ.ConstraintTerm 0 Z) := v (e ▸ o.is_split_along_box o.is_split_along_opposite_left hw)
  have plus := bound h₁.2.1 hc.1 v₁
  have minus := bound h₂.box_complement_eq.1 hc.2.1 v₂
  simp only [h₁.2.1, h₂.box_complement_eq.1, cone_box_comm (Y.f 0), o.box_box_opposite_cancel hc.1,
    o.box_box_opposite_cancel hc.2.1, vector_line_norm_sq_eq_star_add hM, radial_norm_sq_box,
    cone_pairing_comm _ (Y.f 0), ow.pairing_opposite_eq_neg h₁.1.1, ow.realization_norm_eq, zero_mul, add_zero] at plus minus
  unfold integratedDegreeDefect
  nlinarith
/-- Deduces c ≤ 0 from a small-parameter bound u ε ≤ -ε c + ε² D with u ε / ε → 0. -/
theorem nonpos_of_sublinear_upper_bound {u : ℝ≥0 → ℝ} {c D : ℝ}
    (hu : Tendsto (fun ε ↦ u ε / ε) (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), u ε ≤ -(ε * c) + ε ^ 2 * D) : c ≤ 0 := by
  refine neg_nonneg.mp (le_of_tendsto_of_tendsto (g := fun ε : ℝ≥0 ↦ (ε : ℝ) * D - c) hu ?_ ?_)
  · simpa using (((NNReal.continuous_coe.tendsto 0).mul_const D).sub_const c).mono_left nhdsWithin_le_nhds
  · filter_upwards [eventually_mem_nhdsWithin, h] with ε hε he
    rw [div_le_iff₀ (NNReal.coe_pos.2 hε)]
    nlinarith only [he]

end ProjectiveFiltrationSplitting
namespace LiftedLineExtension
open EquivariantFiltrationGeometry

variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
  {a₂ : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}

open ValuedFiltration in
theorem step_orth_F_and_H_of_coord_zero (X : ProjectiveDigitRealization a) {A}
    (hA : ∀ v ψ, coordinateCovector p 2 v = 0 → IsFiniteNonzeroCovector p ψ → ψ v ≠ 0 → IsSplitElement (X.F v) (X.H ψ) A)
    {v} (statusFlagWeight : v ≠ 0) (h : coordinateCovector p 2 v = 0) :
    conePairing (unitStep A) (X.F v) = 0 ∧ conePairing (unitStep A) (X.H (coordinateDualCovector v)) = 0 := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 statusFlagWeight
  have hj2 : (2 : ℕ) ≠ j := by rintro rfl; exact hj h
  have pairs {u ψ} :=
    X.const_pairings_zero_of_stabilized_pairs (.inr (coordinate_covector_is_finite 2)) hA (v := u) (ψ := ψ)
  exact ⟨(pairs h (coordinate_covector_is_finite j) hj).1,
    (pairs (u := e p j) (by simp [hj2]) (coordinate_dual_is_finite_of_ne_zero statusFlagWeight)
      (by rwa [coordinate_dual_apply_comm, coordinate_dual_basis])).2⟩
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : ProjectiveDigitRealization a₂}
  (Φ : ApproximateProjectiveFiltration X 0)
variable {i : EquivariantRankEmbedding a a₂} (hΦ : Φ.IsDiscriminantCoprimePrime i) {z : M.F} (h₀ : conePairing (i.actOnFiltration2 z) (X.h 0) = 0)
  (hz : ∀ v ≠ 0, coordinateCovector p 2 v = 0 → conePairing (i.actOnFiltration2 z) (X.F v) = 0)
include hΦ h₀ hz
theorem nonneg_inner_H_basis_of_orth {n} (hn : n ≠ 1) : 0 ≤ conePairing (i.actOnFiltration2 z) (Φ.H (e p n)) := by
  let s := finitaryBasisSwap p 0 n
  let g := reindexFinitaryAutomorphism p succIndexEmbedding s
  let w := i.actOnFiltration2 (a.actOnFiltration2 g⁻¹ z)
  have pair x : conePairing w x = conePairing (i.actOnFiltration2 z) (a₂.actOnFiltration2 g x) := by
    dsimp only [w]
    rw [i.filtration_map_commutes_with_action, ← inner_group_act_eq a₂ g, ← a₂.filtration_action_mul2,
      mul_inv_cancel, a₂.filtration_action_one2]
  have pos := hΦ.1 _ (X.opposite_pairs.mem_parallel_set_of_pairing_add_nonneg (by
    rw [pair, pair, shifted_action_fixes_first_vector_step, shifted_action_fixes_first_dual_step,
      hz _ (digit_basis_vector_ne_zero 0) (by simp), h₀, add_zero]))
  have shiftOne : g.1 (e p 1) = e p (n + 1) := by
    simpa [s] using reindex_finitary_apply_embed succIndexEmbedding s (e p 0)
  rw [Finset.sum_eq_zero fun t _ ↦ by
    rw [cone_pairing_comm, pair, X.vector_equivariant _ _ (projective_vector_ne_zero t)]
    apply hz _ ((LinearEquiv.map_ne_zero_iff _).2 (projective_vector_ne_zero t))
    dsimp only [g] at shiftOne ⊢
    cases t <;>
      simp [projectiveDigitVector, shiftOne, reindex_finitary_fixes_basis_off_range _ _ zero_not_mem_shift_range,
        show (2 : ℕ) ≠ n + 1 by omega],
    cone_pairing_comm, pair, Φ.covector_equivariant s _ (digit_basis_vector_ne_zero 0)] at pos
  simpa [s] using pos
/-- The inner product of an orthogonal element with the split component of a zero-error filtration is nonnegative. -/
theorem nonneg_inner_split_part_of_orth : 0 ≤ conePairing (i.actOnFiltration2 z) Φ.adjustedBasisAverage := by
  unfold ApproximateProjectiveFiltration.adjustedBasisAverage
  refine le_trans ?_ (pairing_sum_le_pairing_box _ _ _)
  rw [cone_pairing_smul_right, h₀, mul_zero, add_zero, cone_pairing_comm]
  exact Φ.is_convergent_basis_average.le_pairing_sequence_center ((eventually_gt_atTop 1).mono fun n hn ↦
    cone_pairing_comm (i.actOnFiltration2 z) _ ▸ nonneg_inner_H_basis_of_orth Φ hΦ h₀ hz hn.ne')

end LiftedLineExtension
end Shukta.DigitFiltrations
end
end
section
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.LiftedLineExtension
open MetricCone CompleteCAT0Space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open ProjectiveDigitRealization EquivariantFiltrationGeometry

open EquivariantRankMorphism in
theorem push_box_smul_of_complementary {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N} (d : EquivariantRankMorphism a b)
    {x x' z : M.F} (h : ValuedFiltration.IsOppositeFiltration (d.actOnFiltration2 x) (d.actOnFiltration2 x')) (hz : ValuedFiltration.IsSplitAlongFiltration x x' z) (t : ℝ≥0) :
    d.actOnFiltration2 (z ⊞₂ t • x) = d.actOnFiltration2 z ⊞₂ t • d.actOnFiltration2 x := by
  have hle : conePairing (d.actOnFiltration2 z) (d.actOnFiltration2 (t • x)) ≤ conePairing z (t • x) := by
    rw [actOnFiltration2, actOnFiltration2, rank_morphism_map_smul, cone_pairing_smul_right, cone_pairing_smul_right, (map_parallel_and_pairing_eq d.toRankPreservingSubspaceMorphism h hz).2.1]
  rw [actOnFiltration2, map_box_eq_of_pairing_le d.toRankPreservingSubspaceMorphism hle, rank_morphism_map_smul]
  rfl

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
open BoundedMeasurableProfile in
/-- Packages a projective filtration and an invariant element realizing opposite table pair elements. -/
structure InvariantSplitWitness (σ : ProjectiveFiltrationModel K p) (l : ℝ≥0) (Φ : ApproximateProjectiveFiltration (l • σ.X) 0) (u : σ.S.src.M.F) : Prop where
  scale_admissible : IsRegularRoundingLevel p σ.B.m l
  adjustedBasisAverage : σ.S.d.actOnFiltration2 Φ.adjustedBasisAverage = σ.B.realizeFiltration (const l).roundingShortfall (const l).roundingExcess 0
  push_invariant_eq : σ.S.d.actOnFiltration2 u = σ.B.realizeFiltration (const l).roundingExcess (const l).roundingShortfall 0
  fixed : ∀ g, σ.S.src.a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) u = u
  pairCompatibility : σ.X.IsParallelToDigitBasis 0 u
/-- Adds the half-scaled base h-component to an invariant element u via lattice convolution. -/
def shiftedInvariantElem {σ : ProjectiveFiltrationModel K p} (l : ℝ≥0) u :=
  u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0

namespace InvariantSplitWitness
variable {σ : ProjectiveFiltrationModel K p} {l : ℝ≥0} {Φ : ApproximateProjectiveFiltration (l • σ.X) 0} {u} (h : InvariantSplitWitness σ l Φ u)
include h
theorem push_split_u_complementary : ValuedFiltration.IsOppositeFiltration (σ.S.d.actOnFiltration2 Φ.adjustedBasisAverage) (σ.S.d.actOnFiltration2 u) := by
  rw [h.adjustedBasisAverage, h.push_invariant_eq]
  exact σ.B.mixed_profile_coords_are_opposite _ _ 0

theorem scaled_X_orth_zero_u : (l • σ.X).IsParallelToDigitBasis 0 u :=
  (is_opposite_basis_filtrations σ.X 0).is_split_along_scale_pair h.pairCompatibility l

omit h in
theorem scaled_X_orth_zero_split_part (Φ : ApproximateProjectiveFiltration (l • σ.X) 0) : (l • σ.X).IsParallelToDigitBasis 0 Φ.adjustedBasisAverage := by
  have ho := is_opposite_basis_filtrations (l • σ.X) 0
  exact ho.is_split_along_box (ApproximateProjectiveFiltration.IsParallelCompatible.base_compatible_and_orthogonal_of_exact Φ Φ.pairCompatibility).1 (ho.is_split_along_smul ho.is_split_along_opposite_right _)

omit h in
private theorem push_orth_zero_of_orth_zero {z} (hz : (l • σ.X).IsParallelToDigitBasis 0 z) :
    (l • σ.X').IsParallelToDigitBasis 0 (σ.S.d.actOnFiltration2 z) := by
  have hc := σ.modelTransfer.smul l
  show ValuedFiltration.IsSplitAlongFiltration ((l • σ.X').f 0) ((l • σ.X').h 0) (σ.S.d.actOnFiltration2 z)
  rw [hc.1, hc.2]
  exact (map_parallel_and_pairing_eq σ.S.d.toRankPreservingSubspaceMorphism hc.pairwise_split hz).1

private theorem push_base_and_shifted_inv_eq :
    σ.S.d.actOnFiltration2 Φ.b = σ.S.d.actOnFiltration2 Φ.adjustedBasisAverage ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X').f 0 ∧
    σ.S.d.actOnFiltration2 (shiftedInvariantElem l u) = σ.S.d.actOnFiltration2 u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X').h 0 := by
  have hc := σ.modelTransfer.smul l
  have hb := (ApproximateProjectiveFiltration.IsParallelCompatible.base_compatible_and_orthogonal_of_exact Φ Φ.pairCompatibility).1
  have ho := is_opposite_basis_filtrations (l • σ.X') 0
  rw [ApproximateProjectiveFiltration.adjustedBasisAverage, shiftedInvariantElem, push_box_smul_of_complementary σ.S.d hc.pairwise_split.symm hb.symm, ← hc.2,
    push_box_smul_of_complementary σ.S.d hc.pairwise_split.symm h.scaled_X_orth_zero_u.symm, ← hc.2,
    (ho.symm.smul _).box_box_opposite_cancel (ho.is_split_along_scale_pair (push_orth_zero_of_orth_zero hb) _).symm]
  simp

theorem shifted_inv_fixed_by_shift_group (g : finitaryDigitAutomorphisms p) : σ.S.src.a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) (shiftedInvariantElem l u) = shiftedInvariantElem l u := by
  rw [shiftedInvariantElem, group_act_box, EquivariantFiltrationGeometry.generated_subspace_action_smul_apply, h.fixed, shifted_action_fixes_first_dual_step]

theorem push_base_shifted_inv_complementary : ValuedFiltration.IsOppositeFiltration (σ.S.d.actOnFiltration2 Φ.b) (σ.S.d.actOnFiltration2 (shiftedInvariantElem l u)) := by
  have ho := is_opposite_basis_filtrations (l • σ.X') 0
  rw [h.push_base_and_shifted_inv_eq.1, h.push_base_and_shifted_inv_eq.2]
  exact (ho.smul _).box h.push_split_u_complementary (ho.is_split_along_scale_pair (push_orth_zero_of_orth_zero (scaled_X_orth_zero_split_part Φ)) _)
    (ho.is_split_along_scale_pair (push_orth_zero_of_orth_zero h.scaled_X_orth_zero_u) _)

theorem base_shifted_inv_complementary : ValuedFiltration.IsOppositeFiltration Φ.b (shiftedInvariantElem l u) := is_opposite_of_map_is_opposite σ.S.d.toRankPreservingSubspaceMorphism h.push_base_shifted_inv_complementary

open BoundedMeasurableProfile in
theorem push_orth_pair_table_f_one (δ : BoundedMeasurableProfile) :
    ValuedFiltration.IsSplitAlongFiltration (σ.S.d.actOnFiltration2 Φ.b) (σ.S.d.actOnFiltration2 (shiftedInvariantElem l u)) ((σ.B.filtrationEntropyProfile δ).f 1) := by
  have hP := is_opposite_basis_filtrations (σ.B.filtrationEntropyProfile δ) 1
  have kf : ∀ γ, (σ.B.filtrationEntropyProfile δ).IsParallelToDigitBasis 1 ((σ.B.filtrationEntropyProfile γ).f 0) := fun γ ↦
    (σ.B.compat_of_isDominated γ δ).vector_parallel_of_kernel_or_line (coordinate_covector_is_finite 1) (by simp) (digit_basis_vector_ne_zero 0) (.inl (by simp))
  have hDualBasisParallel : ∀ γ, (σ.B.filtrationEntropyProfile δ).IsParallelToDigitBasis 1 ((σ.B.filtrationEntropyProfile γ).h 0) := fun γ ↦
    (σ.B.compat_of_isDominated γ δ).dual_filtration_compatible_off_index _ (by norm_num)
  have el := σ.B.profile_image_const_eqv_smul l
  exact (mutual_filtration_parallelism h.push_base_shifted_inv_complementary hP (by
    rw [h.push_base_and_shifted_inv_eq.1, ← el.1]
    exact hP.is_split_along_box (((σ.exact_split_of_norm_sq_eq h.scale_admissible Φ).2.2.2.2 δ 1 le_rfl).1) (hP.is_split_along_smul (kf (const l)) _)) (by
    rw [h.push_base_and_shifted_inv_eq.2, ← el.2, h.push_invariant_eq, ProfileRepresentation.realizeFiltration]
    exact hP.is_split_along_box (hP.is_split_along_box (kf (const l).roundingExcess) (hDualBasisParallel (const l).roundingShortfall))
      (hP.is_split_along_smul (hDualBasisParallel (const l)) _))).1

theorem orth_pair_level_one_f_h {G : ProjectiveDigitRealization σ.S.src.a} (hc : AreCompatibleRealizations σ.X G) (hG : Φ.IsParallelCompatible G 0)
    (hu : G.IsParallelToDigitBasis 1 u) :
    ValuedFiltration.IsSplitAlongFiltration Φ.b (shiftedInvariantElem l u) (G.f 1) ∧ ValuedFiltration.IsSplitAlongFiltration Φ.b (shiftedInvariantElem l u) (G.h 1) := by
  have ho := is_opposite_basis_filtrations G 1
  exact mutual_filtration_parallelism h.base_shifted_inv_complementary ho (by
    simpa using ((ApproximateProjectiveFiltration.IsParallelCompatible.base_compatible_and_orthogonal_of_exact Φ hG).2 (e p 0) (coordinateCovector p 0) (coordinate_covector_is_finite 0) (by simp)).1) (ho.is_split_along_box hu (ho.is_split_along_smul (ho.is_split_along_smul (hc.dual_filtration_compatible_off_index G zero_ne_one) l) _))

theorem orth_pair_and_nonneg_shifted_inv {z : σ.S.src.M.F} (hf : conePairing z ((l • σ.X).f 0) = 0)
    (hh : conePairing z ((l • σ.X).h 0) = 0)
    (h₁ : 0 ≤ conePairing z Φ.adjustedBasisAverage) (h₂ : 0 ≤ conePairing z u) : ValuedFiltration.IsSplitAlongFiltration Φ.b (shiftedInvariantElem l u) z ∧ 0 ≤ conePairing z (shiftedInvariantElem l u) := by
  have ho := is_opposite_basis_filtrations (l • σ.X) 0
  have i₁ := pairing_sum_le_pairing_box z Φ.adjustedBasisAverage ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).f 0)
  have i₂ := pairing_sum_le_pairing_box z u ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0)
  rw [ApproximateProjectiveFiltration.adjustedBasisAverage] at h₁ i₁
  rw [((ho.symm.smul (((p : ℝ≥0) + 1) / 2)).box_box_opposite_cancel
    (ho.is_split_along_scale_pair (ApproximateProjectiveFiltration.IsParallelCompatible.base_compatible_and_orthogonal_of_exact Φ Φ.pairCompatibility).1 _).symm), cone_pairing_smul_right, hf] at i₁
  rw [cone_pairing_smul_right, hh, ← shiftedInvariantElem] at i₂
  exact ⟨h.base_shifted_inv_complementary.mem_parallel_set_of_pairing_add_nonneg (by linarith), by linarith⟩

open EquivariantRankEmbedding in
/-- Identifies the pushed glued filtration with the level-one entry of the shifted valuation table. -/
theorem push_glued_H0_eq_shifted_table_f_one {T : EquivariantRankArrow K (finitaryDigitAutomorphisms p)} (E : Ext (σ.S.transportData (reindexFinitaryAutomorphism p succIndexEmbedding)) T)
    {c : EquivariantRankMorphism (σ.S.src.a.comp (reindexFinitaryAutomorphism p succIndexEmbedding)) T.src.a}
    (hc : RankedSubspaceSystem.IsAsymptoticFiltrationModel c.toRankPreservingSubspaceMorphism Φ.b (E.i.actOnFiltration2 (shiftedInvariantElem l u)))
    (hd : ∀ x, conePairing (σ.S.d.actOnFiltration2 x) (σ.S.d.actOnFiltration2 Φ.b) ≤ conePairing x Φ.b →
      ValuedFiltration.IsSplitAlongFiltration (σ.S.d.actOnFiltration2 Φ.b) (σ.S.d.actOnFiltration2 (shiftedInvariantElem l u)) (σ.S.d.actOnFiltration2 x) →
        T.d.actOnFiltration2 (c.actOnFiltration2 x) = E.i'.actOnFiltration2 (σ.S.d.actOnFiltration2 x)) :
    T.d.actOnFiltration2 (c.actOnFiltration2 Φ.H₀ ⊞₂ E.i.actOnFiltration2 (shiftedInvariantElem l u)) = E.i'.actOnFiltration2 ((σ.B.filtrationEntropyProfile (BoundedMeasurableProfile.const l).roundProfileUp).f 1) := by
  obtain ⟨-, hH, hip, -, -⟩ := σ.exact_split_of_norm_sq_eq h.scale_admissible Φ
  have ho := h.push_base_shifted_inv_complementary
  have hPairOrthShifted := h.push_orth_pair_table_f_one (BoundedMeasurableProfile.const l).roundProfileUp
  have hDualComponentCompatibility := ho.is_split_along_box ho.is_split_along_opposite_left hPairOrthShifted
  rw [← hH] at hDualComponentCompatibility
  have e₁ := hd Φ.H₀ hip.le hDualComponentCompatibility
  have e₂ : T.d.actOnFiltration2 (E.i.actOnFiltration2 (shiftedInvariantElem l u)) = E.i'.actOnFiltration2 (σ.S.d.actOnFiltration2 (shiftedInvariantElem l u)) := E.comm _
  have a₁ := hc.opposite_pairs.pairing_opposite_eq_neg (hc.pairwise_split Φ.H₀)
  rw [hc.cone_pairing_eq_joint_moment] at a₁
  have hle : conePairing (T.d.actOnFiltration2 (c.actOnFiltration2 Φ.H₀)) (T.d.actOnFiltration2 (E.i.actOnFiltration2 (shiftedInvariantElem l u))) ≤
      conePairing (c.actOnFiltration2 Φ.H₀) (E.i.actOnFiltration2 (shiftedInvariantElem l u)) := by
    rw [e₁, e₂, actOnFiltration2, actOnFiltration2, isometric_hom_map_innerProd_eq, ho.pairing_opposite_eq_neg hDualComponentCompatibility, hip]
    exact a₁.ge
  refine (map_box_eq_of_pairing_le T.d.toRankPreservingSubspaceMorphism hle).trans ?_
  show T.d.actOnFiltration2 _ ⊞₂ T.d.actOnFiltration2 _ = _
  rw [e₁, e₂, actOnFiltration2, actOnFiltration2, actOnFiltration2, ← map_filtration_convolution, hH, cone_box_comm (σ.S.d.actOnFiltration2 Φ.b),
    ho.box_box_opposite_cancel hPairOrthShifted]

theorem exists_ext_lifted_lines :
    ∃ (T : EquivariantRankArrow K (finitaryDigitAutomorphisms p)) (E : Ext (σ.S.transportData (reindexFinitaryAutomorphism p succIndexEmbedding)) T) (Q : PrimalDigitRealization T.src.a),
    (∀ v ≠ 0, T.d.actOnFiltration2 (Q.F v) = E.i'.actOnFiltration2 ((σ.B.filtrationEntropyProfile (BoundedMeasurableProfile.const l).roundProfileUp).F (embedDigitVector succIndexEmbedding v))) ∧
    (p ^ 2 + 1) * radialNorm (Q.F (e p 0)) ^ 2 ≤ primeFieldSectionNorm (fun s ↦ Q.F (projectiveDigitVector s)) ^ 2 ∧
    (∀ G, AreCompatibleRealizations σ.X G → Φ.IsParallelCompatible G 0 → G.IsParallelToDigitBasis 1 u → Q.IsParallelCompatible ((G.transportData succIndexEmbedding).mapAlongEmbedding E.i)) ∧
    ∀ z, conePairing z ((l • σ.X).f 0) = 0 → conePairing z ((l • σ.X).h 0) = 0 → 0 ≤ conePairing z Φ.H₀ → 0 ≤ conePairing z Φ.adjustedBasisAverage →
      0 ≤ conePairing z u → 0 ≤ conePairing (E.i.actOnFiltration2 z) (Q.F (e p 0)) := by
  obtain ⟨T, E, c, hc, hci, hd⟩ :=
    exists_extension_with_opposite_retract (σ.S.transportData (reindexFinitaryAutomorphism p succIndexEmbedding)) Φ.b (shiftedInvariantElem l u) h.push_base_shifted_inv_complementary Φ.shifted_action_fixes_basis_average h.shifted_inv_fixed_by_shift_group
  obtain ⟨Q, hQ, -, hLineNormSqIneq, -, hApproximationCompatible⟩ := ApproximateProjectiveFiltration.exists_ext_lifted_lines Φ σ.S.src.one (σ.exact_split_of_norm_sq_eq h.scale_admissible Φ).1.le
    c hc fun g ↦ (E.i.filtration_map_commutes_with_action g _).symm.trans (congrArg E.i.actOnFiltration2 (h.shifted_inv_fixed_by_shift_group g))
  have h0 : T.d.actOnFiltration2 (Q.F (e p 0)) = E.i'.actOnFiltration2 ((σ.B.filtrationEntropyProfile (BoundedMeasurableProfile.const l).roundProfileUp).f 1) := by
    rw [hQ]
    exact h.push_glued_H0_eq_shifted_table_f_one E hc hd
  refine ⟨T, E, Q, fun v statusFlagWeight ↦ ?_, hLineNormSqIneq, fun G hCompatX hG hu ↦ ?_, fun z hf hh hH hbl hu ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := exists_renaming_weightedCopies_move statusFlagWeight
    rw [← Q.vector_equivariant g _ (digit_basis_vector_ne_zero 0), EquivariantRankMorphism.filtration_map_commutes_with_action, h0, ← EquivariantRankEmbedding.filtration_map_commutes_with_action]
    congr 1
    exact act_shifted_basis_filtration _ g 0
  · obtain ⟨G', hConfigurationTransport, hLiftedLineCompat⟩ := hApproximationCompatible G hG
    obtain ⟨k₁, k₂⟩ := h.orth_pair_level_one_f_h hCompatX hG hu
    rw [PrimalDigitRealization.IsParallelCompatible, IsParallelToDigitBasis, IsParallelToDigitBasis, hConfigurationTransport.1, hConfigurationTransport.2,
      hci ((G.transportData succIndexEmbedding).f 0) (by simp_all),
      hci ((G.transportData succIndexEmbedding).h 0) (by simp_all)] at hLiftedLineCompat
    simpa
  · obtain ⟨hRoundedCompatible, nz⟩ := h.orth_pair_and_nonneg_shifted_inv hf hh hbl hu
    rw [hQ, ← hci z hRoundedCompatible]
    have i₁ := pairing_sum_le_pairing_box (c.actOnFiltration2 z) (c.actOnFiltration2 Φ.H₀) (E.i.actOnFiltration2 (shiftedInvariantElem l u))
    have i₂ : conePairing z Φ.H₀ ≤ conePairing (c.actOnFiltration2 z) (c.actOnFiltration2 Φ.H₀) := pairing_le_rank_morphism_pairing c.toRankPreservingSubspaceMorphism z Φ.H₀
    have i₃ : conePairing (c.actOnFiltration2 z) (E.i.actOnFiltration2 (shiftedInvariantElem l u)) = conePairing z (shiftedInvariantElem l u) := by
      rw [hci z hRoundedCompatible]
      exact isometric_hom_map_innerProd_eq _ _ _ _
    linarith

end InvariantSplitWitness

end Shukta.DigitFiltrations.LiftedLineExtension
namespace Shukta.DigitFiltrations.LiftedLineExtension
open MetricCone CompleteCAT0Space
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : RankedSubspaceSystem.{0} K}
  {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
open ProjectiveDigitRealization EquivariantFiltrationGeometry
theorem nonneg_inner_of_step_nonneg {L} [NormalizedCompleteValuedLattice L] {x y : ValuedFiltration L} (hx : x.slopeMoment = 0)
    (h : ∀ t, 0 ≤ conePairing (ValuedFiltration.unitStep (y.step t)) x) : 0 ≤ conePairing y x := by
  rw [ValuedFiltration.pairing_eq_integral_centered_step]
  exact integral_nonneg fun t ↦ by simp_all
/-- Pushes a projective line configuration forward along an equivariant morphism. -/
theorem exists_push_line_config (Q : PrimalDigitRealization a) (i : EquivariantRankEmbedding a b) :
    ∃ Q' : PrimalDigitRealization b, ∀ v, Q'.F v = i.actOnFiltration2 (Q.F v) :=
  ⟨⟨fun v ↦ i.actOnFiltration2 (Q.F v), fun g d hd ↦ by rw [← i.filtration_map_commutes_with_action, Q.vector_equivariant g d hd],
    fun c d hc ↦ congrArg i.actOnFiltration2 (Q.vector_smul_invariant c d hc), (isometric_hom_map_mean_eq _ _ _).trans Q.mean,
    (isometric_hom_map_innerProd_eq _ _ _ _).trans Q.basis_vector_pairing_zero, by simp [EquivariantRankEmbedding.actOnFiltration2, ← map_filtration_convolution, Q.vector_basis_shear_box]⟩, fun _ ↦ rfl⟩
theorem exists_group_elem_mapping_basis_zero {v} {ψ : DigitCovector p} (statusFlagWeight : coordinateCovector p 1 v = 0) (hψ : IsFiniteNonzeroCovector p ψ)
    (h : ψ v = 1) :
    ∃ g : finitaryDigitAutomorphisms p, g.1 (e p 0) = v ∧ contragredientAction g (coordinateCovector p 0) = ψ ∧ contragredientAction g (coordinateCovector p 1) = coordinateCovector p 1 := by
  set u := e p 1 - ψ (e p 1) • v
  have h₁ : coordinateCovector p 1 u = 1 := by
    aesop
  have h₀ : ψ u = 0 := by aesop
  obtain ⟨g, hg⟩ := finitaryDigitAutomorphisms.exists_finitary_map_standard_frame ![v, u] ![ψ, coordinateCovector p 1]
    (Fin.forall_fin_two.2 ⟨hψ, coordinate_covector_is_finite 1⟩) (by simp_all)
  aesop
theorem orth_pair_F_H_of_stabilizer_fixed (X : ProjectiveDigitRealization a) {z}
    (hz : ∀ g, contragredientAction g (coordinateCovector p 1) = coordinateCovector p 1 → a.actOnFiltration2 g z = z)
    (h : X.IsParallelToDigitBasis 0 z) {v ψ} (statusFlagWeight : coordinateCovector p 1 v = 0) (hψ : IsFiniteNonzeroCovector p ψ) (h' : ψ v ≠ 0) :
    ValuedFiltration.IsSplitAlongFiltration (X.F v) (X.H ψ) z := by
  obtain ⟨g, hg₀, hg₁, hg⟩ :=
    exists_group_elem_mapping_basis_zero statusFlagWeight (hψ.smul (inv_ne_zero h')) (inv_mul_cancel₀ h')
  rw [← X.covector_smul_invariant _ ψ (inv_ne_zero h'), ← hg₁, ← hg₀, ← X.vector_equivariant g _ (digit_basis_vector_ne_zero 0),
    ← X.covector_equivariant g _ (coordinate_covector_is_finite 0), ← hz g hg]
  exact (isometric_hom_preserves_convolution (a.hom g) (a.subspaceRank g Unit)).2 h
theorem dual_stabilizer_fixes_line_one (Q : PrimalDigitRealization a) (g : finitaryDigitAutomorphisms p) (hg : contragredientAction g (coordinateCovector p 1) = coordinateCovector p 1) :
    (a.comp (matrixDefectLogSum p)).actOnFiltration2 g (Q.F (e p 1)) = Q.F (e p 1) := by
  rw [SubspaceSystemAction.filtration_action_comp, Q.vector_equivariant _ _ (digit_basis_vector_ne_zero 1), ← coeff_vector_coordinate_covector, transpose_apply_covector_coeff_vector g (coordinate_covector_is_finite 1), hg]

end Shukta.DigitFiltrations.LiftedLineExtension
end
set_option warn.classDefReducibility false
noncomputable section
namespace Shukta.DigitFiltrations

/-- The product space of digit assignments with an alphabet fixed at each coordinate. -/
abbrev DigitSampleSpace := ConfigSpace RichIndex
/-- The group of admissible permutations of the digit sample space. -/
abbrev DigitRenamingGroup := finiteRenamingGroup RichIndex
/-- The product probability measure of independent uniform digits in their respective alphabets. -/
def digitProductMeasure : Measure DigitSampleSpace :=
  Measure.infinitePi fun m ↦ (PMF.uniformOfFintype (Fin (AlphabetFamily.size m))).toMeasure
instance instIsProbabilityMeasureDigitSampleSpaceDigitProductMeasure : IsProbabilityMeasure digitProductMeasure := by unfold digitProductMeasure
                                                                                                                      infer_instance
def uniformEventProb (A : DigitSampleSpace → Prop) := digitProductMeasure.real {ω | A ω}
open Classical in
def cylProb (I : Finset RichIndex) (A : DigitSampleSpace → Prop) :=
  SharedLabelAssignment.uniformEventProb fun x ↦ A (extendFromDenseImage I x)

section Defs
variable {Γ Δ Θ : Type}
def Loc (Z : DigitSampleSpace → Γ) := ∃ I : Finset RichIndex, DependsOn Z (I : Set RichIndex)
abbrev commonRefinement (Z : DigitSampleSpace → Γ) (Z' : DigitSampleSpace → Δ) : DigitSampleSpace → Γ × Δ := fun ω ↦ (Z ω, Z' ω)
/-- Acts on digit random variables by precomposition with the inverse sample-space permutation. -/
abbrev renameDigits (g : DigitRenamingGroup) (Z : DigitSampleSpace → Γ) : DigitSampleSpace → Γ := Z ∘ g.1.symm
/-- Restricts a digit assignment to the coordinates in a finite set. -/
def restrictDigitCoordinates (I : Finset RichIndex) : DigitSampleSpace → ((n : I) → Fin (AlphabetFamily.size (n : RichIndex))) := fun ω n ↦ ω n
/-- A local random variable takes each value in its finite target with equal probability. -/
def IsLocallyUniform [Fintype Γ] (E : DigitSampleSpace → Γ) := Loc E ∧ ∀ c, uniformEventProb (fun ω ↦ E ω = c) = 1 / Fintype.card Γ
def Indep (Z : DigitSampleSpace → Γ) (Z' : DigitSampleSpace → Δ) :=
  Loc Z ∧ Loc Z' ∧ ∀ c z, uniformEventProb (fun ω ↦ Z ω = c ∧ Z' ω = z) = uniformEventProb (fun ω ↦ Z ω = c) * uniformEventProb (fun ω ↦ Z' ω = z)
/-- A family of local random variables has joint atom probabilities equal to the products of its marginal atom probabilities. -/
def IsIndependentDigitFamily {σ : Type} [Fintype σ] {Γ : σ → Type} (Z : ∀ α, DigitSampleSpace → Γ α) :=
  (∀ α, Loc (Z α)) ∧ ∀ c : ∀ α, Γ α, uniformEventProb (fun ω ↦ ∀ α, Z α ω = c α) = ∏ α, uniformEventProb (fun ω ↦ Z α ω = c α)
/-- Three local random variables satisfy the cross-multiplied conditional independence identity on all atoms. -/
def IsConditionallyIndependent (Z : DigitSampleSpace → Γ) (Z' : DigitSampleSpace → Δ) (E : DigitSampleSpace → Θ) :=
  Loc Z ∧ Loc Z' ∧ Loc E ∧ ∀ c z e, uniformEventProb (fun ω ↦ Z ω = c ∧ Z' ω = z ∧ E ω = e) * uniformEventProb (fun ω ↦ E ω = e) =
    uniformEventProb (fun ω ↦ Z ω = c ∧ E ω = e) * uniformEventProb (fun ω ↦ Z' ω = z ∧ E ω = e)
/-- Two random variables have the same probabilities for every singleton outcome. -/
def HasSameLaw (Z Z' : DigitSampleSpace → Γ) := ∀ c, uniformEventProb (fun ω ↦ Z ω = c) = uniformEventProb (fun ω ↦ Z' ω = c)
/-- The first random variable is constant on the fibers of the second. -/
def IsDeterminedBy (Z' : DigitSampleSpace → Δ) (Z : DigitSampleSpace → Γ) := ∀ ω ω', Z ω = Z ω' → Z' ω = Z' ω'
def H (Z : DigitSampleSpace → Γ) := ∑ᶠ c, Real.negMulLog (uniformEventProb fun ω ↦ Z ω = c)
/-- Every fiber has cardinality equal to the domain size divided by the target size, expressed without division. -/
def HasEqualFiberSizes [Fintype Γ] [Fintype Δ] (f : Γ → Δ) : Prop :=
  ∀ c, Nat.card {a // f a = c} * Fintype.card Δ = Fintype.card Γ
end Defs

/-- Uses the permutation for a digit's alphabet size to change its copy index. -/
def permuteDigitIndex (τ : ℕ → Equiv.Perm ℕ) (n : RichIndex) : RichIndex := (n.1, τ n.1 n.2)
/-- Reindexes digit assignments by a separate copy-index permutation for each alphabet size. -/
def digitCoordinatePermutation (τ : ℕ → Equiv.Perm ℕ) : Equiv.Perm DigitSampleSpace where
  toFun ω n := ω (n.1, (τ n.1).symm n.2)
  invFun ω n := ω (n.1, τ n.1 n.2)
  left_inv ω := funext fun n ↦
    congrArg (fun m : ℕ ↦ (show Fin (n.1 + 2) from ω (n.1, m))) ((τ n.1).symm_apply_apply n.2)
  right_inv ω := funext fun n ↦
    congrArg (fun m : ℕ ↦ (show Fin (n.1 + 2) from ω (n.1, m))) ((τ n.1).apply_symm_apply n.2)
/-- An involutive coordinate permutation carries one finite block to another and fixes indices outside their union. -/
def IsDigitBlockSwap (g : DigitRenamingGroup) (I I' : Finset RichIndex) : Prop :=
  ∃ τ : ℕ → Equiv.Perm ℕ, g.1 = digitCoordinatePermutation τ ∧ (∀ n, permuteDigitIndex τ (permuteDigitIndex τ n) = n) ∧ I.image (permuteDigitIndex τ) = I' ∧
    ∀ n, n ∉ I → n ∉ I' → permuteDigitIndex τ n = n

/-- Represents a finite coordinate block transported by a permutation of the digit space. -/
structure DigitBlock where
  g : DigitRenamingGroup
  I : Finset RichIndex
namespace DigitBlock
def quadraticEnergyBound (B : DigitBlock) := ConstraintTerm.move B.g.1 (coordPartition B.I)
/-- The transported equivalence relation of agreement outside a digit block. -/
def offBlockSetoid (B : DigitBlock) := ConstraintTerm.move B.g.1 (complCoordPartition B.I)
def Is {Γ : Type} (B : DigitBlock) (Z : DigitSampleSpace → Γ) := Setoid.ker Z = B.quadraticEnergyBound
/-- A random variable is constant on the equivalence classes determined by a transported digit block. -/
def IsDeterminedOnBlock {Γ : Type} (B : DigitBlock) (Z : DigitSampleSpace → Γ) := B.quadraticEnergyBound ≤ Setoid.ker Z
/-- A local random variable is determined by the transported coordinates outside the block. -/
def IsLocalOffBlock {Γ} (B : DigitBlock) (Z : DigitSampleSpace → Γ) := Loc Z ∧ B.offBlockSetoid ≤ Setoid.ker Z
def move (g : DigitRenamingGroup) (B : DigitBlock) : DigitBlock := ⟨g * B.g, B.I⟩
def replicatedSupport (I : Finset RichIndex) : DigitBlock := ⟨1, I⟩
def IsSplitCodimOne (B B₁ B₂ : DigitBlock) :=
  ∃ (g : DigitRenamingGroup) (I₁ I₂ : Finset RichIndex), Disjoint I₁ I₂ ∧ B₁.quadraticEnergyBound = (mk g I₁).quadraticEnergyBound ∧ B₁.offBlockSetoid = (mk g I₁).offBlockSetoid ∧
    B₂.quadraticEnergyBound = (mk g I₂).quadraticEnergyBound ∧ B₂.offBlockSetoid = (mk g I₂).offBlockSetoid ∧
    B.quadraticEnergyBound = (mk g (I₁ ∪ I₂)).quadraticEnergyBound ∧ B.offBlockSetoid = (mk g (I₁ ∪ I₂)).offBlockSetoid
end DigitBlock

/-- Selects the coordinate for a given alphabet size and copy index. -/
def digitCoordinate (q l : ℕ) : RichIndex := (q - 2, l)
def tensorFunctional (q l : ℕ) : DigitSampleSpace → ZMod q := fun ω ↦ ((ω (digitCoordinate q l) : ℕ) : ZMod q)

end Shukta.DigitFiltrations
end
open MeasureTheory

open scoped BigOperators

noncomputable section

namespace Shukta.DigitFiltrations

variable {Γ Δ Θ : Type}

namespace DigitProbabilityLemmas

/-- Consists of assignments of a digit to every coordinate in a given finite set. -/
abbrev FiniteDigitAssignments (I : Finset RichIndex) := (n : I) → Fin (AlphabetFamily.size (n : RichIndex))

theorem restrict_digits_fill_eq (I : Finset RichIndex) (x : FiniteDigitAssignments I) : restrictDigitCoordinates I (extendFromDenseImage I x) = x :=
  funext fun n ↦ by simp [restrictDigitCoordinates, extendFromDenseImage]

theorem apply_fill_restrict_of_depends_on {Z : DigitSampleSpace → Γ} {I : Finset RichIndex} (h : DependsOn Z (I : Set RichIndex)) ω :
    Z (extendFromDenseImage I (restrictDigitCoordinates I ω)) = Z ω :=
  h fun i hi ↦ by simp [restrictDigitCoordinates, extendFromDenseImage, Finset.mem_coe.mp hi]

theorem depends_on_restrict_digit_coordinates (I : Finset RichIndex) : DependsOn (restrictDigitCoordinates I) (I : Set RichIndex) :=
  fun _ _ h ↦ funext fun n ↦ h n n.2

theorem local_restrict_digit_coordinates (I : Finset RichIndex) : Loc (restrictDigitCoordinates I) := ⟨I, depends_on_restrict_digit_coordinates I⟩

theorem depends_on_of_determined_by {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} {S : Set RichIndex} (h : DependsOn Z S)
    (h' : IsDeterminedBy Z' Z) : DependsOn Z' S :=
  fun _ _ e ↦ h' _ _ (h e)

theorem depends_on_pair_union {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} {I I' : Finset RichIndex}
    (h : DependsOn Z (I : Set RichIndex)) (h' : DependsOn Z' (I' : Set RichIndex)) :
    DependsOn (commonRefinement Z Z') ((I ∪ I' : Finset RichIndex) : Set RichIndex) :=
  fun _ _ e ↦ Prod.ext (h fun i hi ↦ e i (by simp_all)) (h' fun i hi ↦ e i (by simp_all))

theorem determined_by_of_comp (Z : DigitSampleSpace → Γ) (f : Γ → Δ) : IsDeterminedBy (fun ω ↦ f (Z ω)) Z :=
  by grind [IsDeterminedBy]

theorem exists_event_pred_of_determined {Z : DigitSampleSpace → Γ} {A : DigitSampleSpace → Prop} (h : IsDeterminedBy A Z) :
    ∃ P : Γ → Prop, A = fun ω ↦ P (Z ω) :=
  ⟨fun c ↦ ∃ ω, Z ω = c ∧ A ω, funext fun ω ↦ propext
    ⟨fun hA ↦ ⟨ω, rfl, hA⟩, fun ⟨ω', h₁, h₂⟩ ↦ (h ω' ω h₁).mp h₂⟩⟩

theorem rename_digits_mul (g h : DigitRenamingGroup) (Z : DigitSampleSpace → Γ) : renameDigits (g * h) Z = renameDigits g (renameDigits h Z) := rfl

theorem rename_digits_mul_inv_cancel (g : DigitRenamingGroup) (Z : DigitSampleSpace → Γ) : renameDigits g (renameDigits g⁻¹ Z) = Z := by
  rw [← rename_digits_mul, mul_inv_cancel]
  rfl

private theorem restrict_subtype_eq_iff {p : RichIndex → Prop} {x y : DigitSampleSpace} :
    (fun n : {n // p n} ↦ x n) = (fun n : {n // p n} ↦ y n) ↔ ∀ n, p n → x n = y n :=
  ⟨fun h n hn ↦ congrFun h ⟨n, hn⟩, fun h ↦ funext fun n ↦ h n n.2⟩

theorem depends_on_rename_of_renaming {g : DigitRenamingGroup} {I} (hg : Renaming g.1 I) {Z : DigitSampleSpace → Γ}
    (h : DependsOn Z (I : Set RichIndex)) : DependsOn (renameDigits g Z) (I : Set RichIndex) :=
  fun x y hxy ↦ h (restrict_subtype_eq_iff.1 (hg.renaming_inv.2 x y (restrict_subtype_eq_iff.2 hxy)))

theorem tight_of_eventual_support_bound {Z : DigitSampleSpace → Γ} (h : Loc Z) (g : DigitRenamingGroup) :
    ∃ I : Finset RichIndex, DependsOn Z (I : Set RichIndex) ∧ Renaming g.1 I :=
  let ⟨J, shift_scale_tendsto_atTop⟩ := h; let ⟨K, hK⟩ := g.2; ⟨J ∪ K, shift_scale_tendsto_atTop.mono (by simp), hK.mono (by simp)⟩

theorem exists_common_finite_support {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset RichIndex, DependsOn Z (I : Set RichIndex) ∧ DependsOn Z' (I : Set RichIndex) :=
  let ⟨J, shift_scale_tendsto_atTop⟩ := h; let ⟨K, hK⟩ := h'; ⟨J ∪ K, shift_scale_tendsto_atTop.mono (by simp), hK.mono (by simp)⟩

theorem measurable_restrict_digit_coordinates (I : Finset RichIndex) : Measurable (restrictDigitCoordinates I) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

theorem restrict_digits_uniform_atom (I : Finset RichIndex) (x : FiniteDigitAssignments I) :
    (digitProductMeasure.map (restrictDigitCoordinates I)).real {x} = 1 / Fintype.card (FiniteDigitAssignments I) := by
  rw [show digitProductMeasure.map (restrictDigitCoordinates I) = Measure.pi fun n : I ↦
    (PMF.uniformOfFintype (Fin (AlphabetFamily.size (n : RichIndex)))).toMeasure from
      Measure.infinitePi_map_restrict _, measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi]
  simp

theorem finite_uniform_prob_equiv {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) p :
    SharedLabelAssignment.uniformEventProb (fun x ↦ p (e x)) = SharedLabelAssignment.uniformEventProb p := by
  classical simp [SharedLabelAssignment.uniformEventProb, Fintype.card_congr e, Finset.card_equiv e (t := Finset.univ.filter p)]

theorem uniform_event_prob_nonneg (A : DigitSampleSpace → Prop) : 0 ≤ uniformEventProb A := measureReal_nonneg

theorem finite_entropy_formula (A : DigitSampleSpace → Prop) : uniformEventProb A ≤ 1 := measureReal_le_one

theorem fin_prob_congr {A B : DigitSampleSpace → Prop} (h : ∀ ω, A ω ↔ B ω) : uniformEventProb A = uniformEventProb B :=
  by simp_all [uniformEventProb]

theorem digit_prob_eq_one_of_forall {A : DigitSampleSpace → Prop} (h : ∀ ω, A ω) : uniformEventProb A = 1 := by simp_all [uniformEventProb]

theorem digit_prob_eq_zero_of_false {A : DigitSampleSpace → Prop} (h : ∀ ω, ¬ A ω) : uniformEventProb A = 0 := by simp_all [uniformEventProb]

end DigitProbabilityLemmas

theorem depends_on_iff_kernel_support {Z : DigitSampleSpace → Γ} {I : Finset RichIndex} :
    DependsOn Z (I : Set RichIndex) ↔ ConstraintTerm.IsFinitelySupportedSubspace (Setoid.ker Z) I :=
  ⟨fun h _ _ e ↦ h fun i hi ↦ congrFun e ⟨i, hi⟩, fun h _ _ e ↦ h (funext fun n ↦ e n n.2)⟩

theorem Loc.local_of_determined_by {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Loc Z) (h' : IsDeterminedBy Z' Z) : Loc Z' :=
  let ⟨I, hI⟩ := h; ⟨I, DigitProbabilityLemmas.depends_on_of_determined_by hI h'⟩

theorem Loc.comp {Z : DigitSampleSpace → Γ} (h : Loc Z) (f : Γ → Δ) : Loc (f ∘ Z) :=
  h.local_of_determined_by (DigitProbabilityLemmas.determined_by_of_comp Z f)

theorem Loc.commonRefinement {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') : Loc (commonRefinement Z Z') :=
  let ⟨I, hI⟩ := h; let ⟨I', hI'⟩ := h'; ⟨I ∪ I', DigitProbabilityLemmas.depends_on_pair_union hI hI'⟩

open Finset in
theorem Loc.indexedSubspaceProduct {σ : Type} [Finite σ] {Γ : σ → Type} {Z : ∀ α, DigitSampleSpace → Γ α} (h : ∀ α, Loc (Z α)) :
    Loc fun ω α ↦ Z α ω := by
  classical
  have := Fintype.ofFinite σ
  choose I hI using h
  exact ⟨univ.biUnion I, fun x y e ↦ funext fun α ↦ hI α fun i hi ↦
    e i (mem_biUnion.2 ⟨α, mem_univ α, hi⟩)⟩

open Set in
theorem Loc.finite_range_of_finite_dependence {Z : DigitSampleSpace → Γ} (h : Loc Z) : (range Z).Finite :=
  let ⟨I, hI⟩ := h
  (finite_range fun x ↦ Z (extendFromDenseImage I x)).subset
    (range_subset_iff.2 fun ω ↦ ⟨restrictDigitCoordinates I ω, DigitProbabilityLemmas.apply_fill_restrict_of_depends_on hI ω⟩)

theorem ker_rename_digits (g : DigitRenamingGroup) (Z : DigitSampleSpace → Γ) : Setoid.ker (renameDigits g Z) = ConstraintTerm.move g.1 (Setoid.ker Z) := rfl

theorem ker_restrict_digit_coordinates (I : Finset RichIndex) : Setoid.ker (restrictDigitCoordinates I) = coordPartition I := rfl

open Setoid in
theorem rename_digits_eq_iff_mem_stabilizer {g : DigitRenamingGroup} {Z : DigitSampleSpace → Γ} : renameDigits g Z = Z ↔ g ∈ partitionStabilizer (ker Z) :=
  ⟨fun h ω ↦ ker_def.2 <| Eq.symm <| by simpa using congrFun h (g.1 ω),
    fun h ↦ funext fun ω ↦ by simpa using (ker_def.1 (h (g.1.symm ω))).symm⟩

theorem Loc.renameDigits {Z : DigitSampleSpace → Γ} (h : Loc Z) (g : DigitRenamingGroup) : Loc (renameDigits g Z) :=
  (DigitProbabilityLemmas.tight_of_eventual_support_bound h g).imp fun _ h ↦ DigitProbabilityLemmas.depends_on_rename_of_renaming h.2 h.1

open DigitProbabilityLemmas in
theorem event_prob_eq_finite_coordinate_prob {A : DigitSampleSpace → Prop} {I : Finset RichIndex} (h : DependsOn A (I : Set RichIndex)) :
    uniformEventProb A = cylProb I A := by
  classical rw [uniformEventProb, cylProb, SharedLabelAssignment.uniformEventProb, show {ω | A ω} = restrictDigitCoordinates I ⁻¹' ↑({x | A (extendFromDenseImage I x)} : Finset _)
    by ext ω
       simp [apply_fill_restrict_of_depends_on h ω],
    ← map_measureReal_apply (measurable_restrict_digit_coordinates I) (Set.toFinite _).measurableSet,
    ← sum_measureReal_singleton]
  simp only [restrict_digits_uniform_atom, Finset.sum_const, nsmul_eq_mul, mul_one_div]

theorem digit_event_prob_rename (g : DigitRenamingGroup) {A : DigitSampleSpace → Prop} (h : Loc A) : uniformEventProb (renameDigits g A) = uniformEventProb A := by
  open DigitProbabilityLemmas in
  obtain ⟨I, hAI, hg⟩ := tight_of_eventual_support_bound h g
  let e : FiniteDigitAssignments I → FiniteDigitAssignments I := fun x ↦ renameDigits g (restrictDigitCoordinates I) (extendFromDenseImage I x)
  have he : Function.Surjective e := fun y ↦ ⟨restrictDigitCoordinates I ((g : Equiv.Perm DigitSampleSpace) (extendFromDenseImage I y)), by
    change renameDigits g (restrictDigitCoordinates I) (extendFromDenseImage I (restrictDigitCoordinates I _)) = y
    rw [apply_fill_restrict_of_depends_on (depends_on_rename_of_renaming hg (depends_on_restrict_digit_coordinates I))]
    simp [renameDigits, restrict_digits_fill_eq]⟩
  rw [event_prob_eq_finite_coordinate_prob (depends_on_rename_of_renaming hg hAI), event_prob_eq_finite_coordinate_prob hAI, cylProb, cylProb, ← finite_uniform_prob_equiv
    (.ofBijective e ⟨Finite.injective_iff_surjective.mpr he, he⟩) fun y ↦ A (extendFromDenseImage I y)]
  exact congrArg _ (funext fun x ↦ (apply_fill_restrict_of_depends_on hAI _).symm)

namespace DigitProbabilityLemmas

theorem measurable_set_of_local_event {A} (h : Loc A) : MeasurableSet {ω | A ω} := by
  obtain ⟨I, hI⟩ := h
  convert measurable_restrict_digit_coordinates I (Set.toFinite {x | A (extendFromDenseImage I x)}).measurableSet
  exact Set.ext fun ω ↦ by simp [apply_fill_restrict_of_depends_on hI ω]

theorem uniform_event_prob_pos_of_mem {A : DigitSampleSpace → Prop} (h : Loc A) {ω : DigitSampleSpace} (hω : A ω) : 0 < uniformEventProb A := by
  obtain ⟨I, hI⟩ := h
  rw [event_prob_eq_finite_coordinate_prob hI, cylProb, SharedLabelAssignment.uniformEventProb]
  refine div_pos ?_ (by positivity)
  exact_mod_cast Finset.card_pos.mpr ⟨restrictDigitCoordinates I ω, by simp [apply_fill_restrict_of_depends_on hI ω, hω]⟩

theorem sum_joint_atom_prob_eq_event {Z : DigitSampleSpace → Γ} {A : DigitSampleSpace → Prop} (integerNodeProjectiveConv : Loc Z) (hA : Loc A) {s : Finset Γ}
    (hs : ∀ ω, A ω → Z ω ∈ s) : ∑ c ∈ s, uniformEventProb (fun ω ↦ Z ω = c ∧ A ω) = uniformEventProb A := by
  have hU : {ω | A ω} = ⋃ c ∈ s, {ω | Z ω = c ∧ A ω} := by aesop
  simp [uniformEventProb]
  rw [hU, measureReal_biUnion_finset _ fun c _ ↦
    measurable_set_of_local_event (A := fun ω ↦ Z ω = c ∧ A ω) ((integerNodeProjectiveConv.commonRefinement hA).comp fun p ↦ p.1 = c ∧ p.2)]
  exact fun c _ d _ hcd ↦ Set.disjoint_left.mpr fun ω h h' ↦ hcd (h.1.symm.trans h'.1)

open Classical Finset in
theorem uniform_event_prob_comp_equiv {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) (P : Γ → Prop) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    uniformEventProb (fun ω ↦ P (Z ω)) = ∑ c ∈ s.filter P, uniformEventProb fun ω ↦ Z ω = c := by
  rw [← sum_joint_atom_prob_eq_event integerNodeProjectiveConv (A := fun ω ↦ P (Z ω)) (integerNodeProjectiveConv.comp P) (s := s.filter P)
    fun ω h ↦ mem_filter.mpr ⟨hs ω, h⟩]
  refine sum_congr rfl fun c hc ↦ fin_prob_congr fun ω ↦ ?_
  simp_all

theorem exists_finset_cover_of_local {Z} (h : Loc Z) : ∃ s : Finset Γ, ∀ ω, Z ω ∈ s :=
  ⟨h.finite_range_of_finite_dependence.toFinset, fun ω ↦ by simp⟩

theorem sum_fiber_dens_eq_one {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    ∑ c ∈ s, uniformEventProb (fun ω ↦ Z ω = c) = 1 := by
  simpa [digit_prob_eq_one_of_forall] using
    sum_joint_atom_prob_eq_event integerNodeProjectiveConv (A := fun _ ↦ True) (integerNodeProjectiveConv.comp fun _ ↦ True) fun ω _ ↦ hs ω

theorem event_prob_of_locally_uniform [Fintype Γ] {E : DigitSampleSpace → Γ} (h : IsLocallyUniform E) P :
    uniformEventProb (fun ω ↦ P (E ω)) = SharedLabelAssignment.uniformEventProb P := by
  rw [uniform_event_prob_comp_equiv h.1 P fun _ ↦ Finset.mem_univ _]
  simp only [h.2, Finset.sum_const, nsmul_eq_mul, SharedLabelAssignment.uniformEventProb, mul_one_div]

open ProbabilityTheory Set in
theorem prob_inter_eq_mul_of_disjoint_support {A A' : DigitSampleSpace → Prop} {I I' : Finset RichIndex}
    (h : DependsOn A (I : Set RichIndex)) (h' : DependsOn A' (I' : Set RichIndex)) (hd : Disjoint I I') :
    uniformEventProb (fun ω ↦ A ω ∧ A' ω) = uniformEventProb A * uniformEventProb A' := by
  have hind : IndepFun (restrictDigitCoordinates I) (restrictDigitCoordinates I') digitProductMeasure := by
    have : iIndepFun (fun n (ω : DigitSampleSpace) ↦ id (ω n)) digitProductMeasure := iIndepFun_infinitePi fun _ ↦ measurable_id
    exact this.indepFun_finset I I' hd fun n ↦ measurable_pi_apply n
  have hpre {B : DigitSampleSpace → Prop} {J : Finset RichIndex} (hB : DependsOn B (J : Set RichIndex)) :
      {ω | B ω} = restrictDigitCoordinates J ⁻¹' {x | B (extendFromDenseImage J x)} := by
    ext ω
    simp [apply_fill_restrict_of_depends_on hB ω]
  simp only [uniformEventProb, Measure.real, ofPred_and, hpre h, hpre h']
  rw [hind.measure_inter_preimage_eq_mul _ _ (toFinite _).measurableSet
    (toFinite _).measurableSet, ENNReal.toReal_mul]

end DigitProbabilityLemmas

end Shukta.DigitFiltrations
end
end
@[expose] public section

open MeasureTheory

namespace Shukta.DigitFiltrations

variable {Γ Δ Θ : Type}

open DigitProbabilityLemmas in
theorem locally_uniform_restrict_digits (I : Finset RichIndex) : IsLocallyUniform (restrictDigitCoordinates I) := ⟨local_restrict_digit_coordinates I, fun c ↦ by
  rw [← restrict_digits_uniform_atom I c, map_measureReal_apply
    (measurable_restrict_digit_coordinates I) (measurableSet_singleton c)]
  rfl⟩

theorem IsLocallyUniform.renameDigits [Fintype Γ] {E : DigitSampleSpace → Γ} (h : IsLocallyUniform E) (g : DigitRenamingGroup) : IsLocallyUniform (renameDigits g E) :=
  ⟨Loc.renameDigits h.1 g, fun c ↦ h.2 c ▸ digit_event_prob_rename g (Loc.comp h.1 (· = c))⟩

open Fintype in
theorem IsLocallyUniform.comp [Fintype Γ] [Fintype Δ] {E : DigitSampleSpace → Γ} (h : IsLocallyUniform E) {f : Γ → Δ} (hf : HasEqualFiberSizes f) :
    IsLocallyUniform (f ∘ E) := by
  classical
  refine ⟨Loc.comp h.1 f, fun c ↦ ?_⟩
  have hc : (Nat.card {a // f a = c} : ℝ) * card Δ = card Γ := mod_cast hf c
  have : Nonempty Γ := ⟨E (Classical.arbitrary DigitSampleSpace)⟩
  have : Nonempty Δ := ⟨c⟩
  rw [Function.comp_def, DigitProbabilityLemmas.uniform_event_prob_comp_equiv h.1 (f · = c) (s := .univ) (by simp)]
  simp [h.2, card_subtype] at hc ⊢
  field_simp
  linarith

theorem equal_fiber_sizes_of_equiv [Fintype Γ] [Fintype Δ] (e : Γ ≃ Δ) : HasEqualFiberSizes e := fun c ↦ by
  simp [Fintype.card_congr e, ← e.eq_symm_apply]

open Finset in
theorem equal_fiber_sizes_of_surjective_add_hom [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] (f : Γ →+ Δ)
    (hf : Function.Surjective f) : HasEqualFiberSizes f := fun c ↦ by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← card_univ (α := Γ),
    card_eq_sum_card_fiberwise (f := f) (s := .univ) (t := .univ) (by simp),
    sum_congr rfl fun d _ ↦ AddMonoidHom.card_fiber_eq_of_mem_range f (hf d) (hf c)]
  simp [mul_comm]

namespace DigitProbabilityLemmas

theorem locally_uniform_comp_equiv [Fintype Γ] [Fintype Δ] {E : DigitSampleSpace → Γ} (h : IsLocallyUniform E) (e : Γ ≃ Δ) :
    IsLocallyUniform fun ω ↦ e (E ω) := IsLocallyUniform.comp h (equal_fiber_sizes_of_equiv e)

open Finset in
theorem event_prob_mul_of_indep {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Indep Z Z') (P : Γ → Prop) (Q : Δ → Prop) :
    uniformEventProb (fun ω ↦ P (Z ω) ∧ Q (Z' ω)) = uniformEventProb (fun ω ↦ P (Z ω)) * uniformEventProb fun ω ↦ Q (Z' ω) := by
  classical
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := And.intro (exists_finset_cover_of_local h.1) (exists_finset_cover_of_local h.2.1)
  rw [uniform_event_prob_comp_equiv (Loc.commonRefinement h.1 h.2.1) (fun x ↦ P x.1 ∧ Q x.2) (s := s ×ˢ t)
    (fun ω ↦ mem_product.2 ⟨hs ω, ht ω⟩), uniform_event_prob_comp_equiv h.1 P hs, uniform_event_prob_comp_equiv h.2.1 Q ht,
    sum_mul_sum, ← sum_product']
  refine sum_congr (by aesop) fun x _ ↦ ?_
  rw [← h.2.2]
  aesop

theorem determined_by_refl (Z : DigitSampleSpace → Γ) : IsDeterminedBy Z Z := by simp [IsDeterminedBy]

theorem determined_by_pair_left (Z : DigitSampleSpace → Γ) (Z' : DigitSampleSpace → Δ) : IsDeterminedBy Z (commonRefinement Z Z') :=
  by grind [IsDeterminedBy]

theorem determined_by_pair_right (Z : DigitSampleSpace → Γ) (Z' : DigitSampleSpace → Δ) : IsDeterminedBy Z' (commonRefinement Z Z') :=
  by simp [IsDeterminedBy]

theorem locally_uniform_fst_of_pair [Fintype Γ] [Fintype Δ] {E : DigitSampleSpace → Γ} {E' : DigitSampleSpace → Δ} (h : IsLocallyUniform (commonRefinement E E')) :
    IsLocallyUniform E := IsLocallyUniform.comp h (f := Prod.fst) fun c ↦ by
  rw [Nat.card_congr (⟨fun a ↦ a.1.2, fun d ↦ ⟨(c, d), rfl⟩, by grind,
    fun _ ↦ rfl⟩ : {a : Γ × Δ // a.1 = c} ≃ Δ), Nat.card_eq_fintype_card, Fintype.card_prod,
    mul_comm]

theorem locally_uniform_snd_of_pair [Fintype Γ] [Fintype Δ] {E : DigitSampleSpace → Γ} {E' : DigitSampleSpace → Δ} (h : IsLocallyUniform (commonRefinement E E')) :
    IsLocallyUniform E' := locally_uniform_fst_of_pair (E' := E) (locally_uniform_comp_equiv h (Equiv.prodComm Γ Δ))

end DigitProbabilityLemmas

open Fintype DigitProbabilityLemmas in
/-- The paired variable is uniform exactly when its two components are uniform and independent. -/
theorem locally_uniform_pair_iff [Fintype Γ] [Fintype Δ] {E : DigitSampleSpace → Γ} {E' : DigitSampleSpace → Δ} :
    IsLocallyUniform (commonRefinement E E') ↔ IsLocallyUniform E ∧ IsLocallyUniform E' ∧ Indep E E' := by
  have hcard : (1 : ℝ) / card (Γ × Δ) = 1 / card Γ * (1 / card Δ) := by
    rw [card_prod, Nat.cast_mul, one_div_mul_one_div]
  have hJointAtomProb (c : Γ) (z : Δ) : (uniformEventProb fun ω ↦ commonRefinement E E' ω = (c, z)) =
      uniformEventProb fun ω ↦ E ω = c ∧ E' ω = z := by simp
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂, _, _, hind⟩ ↦ ⟨Loc.commonRefinement h₁.1 h₂.1, fun a ↦ ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := And.intro (locally_uniform_fst_of_pair h) (locally_uniform_snd_of_pair h)
    exact ⟨h₁, h₂, h₁.1, h₂.1, fun c z ↦ by rw [← hJointAtomProb, h.2 (c, z), h₁.2 c, h₂.2 z, hcard]⟩
  · rw [hJointAtomProb, hind a.1 a.2, h₁.2, h₂.2, hcard]

open Finset DigitProbabilityLemmas in
/-- A finite tuple is uniform exactly when each component is uniform and the family is independent. -/
theorem locally_uniform_pi_iff {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {E : ∀ α, DigitSampleSpace → Γ α} : IsLocallyUniform (fun ω α ↦ E α ω) ↔ (∀ α, IsLocallyUniform (E α)) ∧ IsIndependentDigitFamily E := by
  have hJointAtomProb (c : (α : σ) → Γ α) : (uniformEventProb fun ω ↦ (fun α ↦ E α ω) = c) =
      uniformEventProb fun ω ↦ ∀ α, E α ω = c α := by grind
  have hcard : (1 : ℝ) / Fintype.card ((α : σ) → Γ α) = ∏ α, (1 : ℝ) / Fintype.card (Γ α) := by
    simp
  refine ⟨fun h ↦ ?_, fun ⟨hE, _, hind⟩ ↦ ⟨Loc.indexedSubspaceProduct fun α ↦ (hE α).1, fun c ↦ ?_⟩⟩
  · have hE := fun α ↦
      locally_uniform_fst_of_pair (E' := fun ω (j : {j // j ≠ α}) ↦ E j ω)
        (locally_uniform_comp_equiv h (Equiv.piSplitAt α Γ))
    refine ⟨hE, fun α ↦ (hE α).1, fun c ↦ ?_⟩
    rw [← hJointAtomProb, h.2 c, hcard]
    exact prod_congr rfl fun α _ ↦ ((hE α).2 (c α)).symm
  · rw [hJointAtomProb, hind c, hcard]
    exact prod_congr rfl fun α _ ↦ (hE α).2 (c α)

theorem Indep.symm {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Indep Z Z') : Indep Z' Z :=
  ⟨h.2.1, h.1, fun z c ↦ by rw [DigitProbabilityLemmas.fin_prob_congr fun _ ↦ and_comm, h.2.2 c z, mul_comm]⟩

theorem Indep.renameDigits {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Indep Z Z') (g : DigitRenamingGroup) :
    Indep (renameDigits g Z) (renameDigits g Z') :=
  ⟨Loc.renameDigits h.1 g, Loc.renameDigits h.2.1 g, fun c z ↦ (digit_event_prob_rename g (Loc.comp (Loc.commonRefinement h.1 h.2.1) fun a ↦
    a.1 = c ∧ a.2 = z)).trans ((h.2.2 c z).trans (congrArg₂ (· * ·)
      (digit_event_prob_rename g (Loc.comp h.1 (· = c))).symm (digit_event_prob_rename g (Loc.comp h.2.1 (· = z))).symm))⟩

open DigitProbabilityLemmas in
theorem Indep.mono {Γ' Δ' : Type} {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} {Y : DigitSampleSpace → Γ'} {Y' : DigitSampleSpace → Δ'}
    (h : Indep Z Z') (hY : IsDeterminedBy Y Z) (hY' : IsDeterminedBy Y' Z') : Indep Y Y' := by
  refine ⟨Loc.local_of_determined_by h.1 hY, Loc.local_of_determined_by h.2.1 hY', fun c z ↦ ?_⟩
  obtain ⟨P, hP⟩ := exists_event_pred_of_determined (A := (Y · = c)) fun ω ω' hω ↦
    congrArg (· = c) (hY ω ω' hω)
  obtain ⟨Q, hQ⟩ := exists_event_pred_of_determined (A := (Y' · = z)) fun ω ω' hω ↦
    congrArg (· = z) (hY' ω ω' hω)
  rw [hP, hQ, ← event_prob_mul_of_indep h P Q]
  exact fin_prob_congr fun ω ↦ by rw [congrFun hP ω, congrFun hQ ω]

open DigitProbabilityLemmas in
theorem indep_of_disjoint_coordinate_support {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} {I I' : Finset RichIndex}
    (h : DependsOn Z (I : Set RichIndex)) (h' : DependsOn Z' (I' : Set RichIndex)) (hd : Disjoint I I') :
    Indep Z Z' := ⟨⟨I, h⟩, ⟨I', h'⟩, fun c z ↦ prob_inter_eq_mul_of_disjoint_support
    (depends_on_of_determined_by h (determined_by_of_comp Z (· = c)))
    (depends_on_of_determined_by h' (determined_by_of_comp Z' (· = z))) hd⟩

open DigitProbabilityLemmas in
theorem Indep.box_assoc_on_compatible_points {Z₁ : DigitSampleSpace → Γ} {Z₂ : DigitSampleSpace → Δ} {Z₃ : DigitSampleSpace → Θ} (h : Indep Z₁ (commonRefinement Z₂ Z₃))
    (h' : Indep Z₂ Z₃) : Indep (commonRefinement Z₁ Z₂) Z₃ ∧ Indep Z₂ (commonRefinement Z₁ Z₃) := by
  have e₁ := fun a b c ↦ h.2.2 a (b, c)
  have e₂ := (Indep.mono h (determined_by_refl Z₁) (determined_by_pair_left Z₂ Z₃)).2.2
  have e₃ := (Indep.mono h (determined_by_refl Z₁) (determined_by_pair_right Z₂ Z₃)).2.2
  simp at e₁ e₂ e₃
  refine ⟨⟨Loc.commonRefinement h.1 h'.1, h'.2.1, fun ⟨a, b⟩ c ↦ ?_⟩,
    ⟨h'.1, Loc.commonRefinement h.1 h'.2.1, fun b ⟨a, c⟩ ↦ ?_⟩⟩ <;>
    simp only [commonRefinement, Prod.mk.injEq]
  · rw [e₂, mul_assoc, ← h'.2.2 b c, ← e₁]
    grind
  · rw [e₃, mul_left_comm, ← h'.2.2 b c, ← e₁]
    grind

open DigitProbabilityLemmas in
theorem Indep.shearTransform [Fintype Γ] {E : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (hE : IsLocallyUniform E) (h : Indep E Z)
    (e : Δ → Γ ≃ Γ) : IsLocallyUniform (fun ω ↦ e (Z ω) (E ω)) ∧ Indep (fun ω ↦ e (Z ω) (E ω)) Z := by
  have hF := Loc.comp (Loc.commonRefinement hE.1 h.2.1) fun p ↦ e p.2 p.1
  have meet : ∀ c z, (uniformEventProb fun ω ↦ e (Z ω) (E ω) = c ∧ Z ω = z) =
      1 / Fintype.card Γ * uniformEventProb fun ω ↦ Z ω = z := fun c z ↦ by
    rw [← hE.2 ((e z).symm c), ← h.2.2]
    grind
  obtain ⟨s, hs⟩ := exists_finset_cover_of_local h.2.1
  have unitIntervalMeasure : ∀ c, (uniformEventProb fun ω ↦ e (Z ω) (E ω) = c) = 1 / Fintype.card Γ := fun c ↦ by
    rw [← sum_joint_atom_prob_eq_event (A := fun ω ↦ e (Z ω) (E ω) = c) h.2.1 (Loc.comp hF (· = c))
      fun ω _ ↦ hs ω, Finset.sum_congr rfl fun z _ ↦ (fin_prob_congr fun _ ↦
        and_comm).trans (meet c z), ← Finset.mul_sum, sum_fiber_dens_eq_one h.2.1 hs, mul_one]
  exact ⟨⟨hF, unitIntervalMeasure⟩, hF, h.2.1, fun c z ↦ by simp_all⟩

namespace DigitProbabilityLemmas

/-- For local events on pairwise disjoint coordinate sets, the probability of their finite conjunction is the product of their probabilities. -/
private theorem prob_forall_eq_prod_of_disjoint {σ : Type} {A : σ → DigitSampleSpace → Prop} {I : σ → Finset RichIndex}
    (h : ∀ α, DependsOn (A α) (I α : Set RichIndex)) (hd : Pairwise fun α β ↦ Disjoint (I α) (I β))
    (s : Finset σ) : uniformEventProb (fun ω ↦ ∀ α ∈ s, A α ω) = ∏ α ∈ s, uniformEventProb (A α) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [uniformEventProb]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← ih, ← prob_inter_eq_mul_of_disjoint_support (h a) (fun x y hxy ↦ propext (forall₂_congr fun α hα ↦ Iff.of_eq ((h α) fun i hi ↦
        hxy i (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨α, hα, hi⟩)))))
      ((Finset.disjoint_biUnion_right _ _ _).2 fun b hb ↦ hd fun e ↦ ha (e ▸ hb))]
    simp

theorem independent_family_of_disjoint_support {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, DigitSampleSpace → Γ α}
    {I : σ → Finset RichIndex} (h : ∀ α, DependsOn (Z α) (I α : Set RichIndex))
    (hd : Pairwise fun α β ↦ Disjoint (I α) (I β)) : IsIndependentDigitFamily Z :=
  ⟨fun α ↦ ⟨I α, h α⟩, fun c ↦ (fin_prob_congr fun _ ↦ by simp).trans (prob_forall_eq_prod_of_disjoint
    (A := fun α ω ↦ Z α ω = c α) (fun α ↦ depends_on_of_determined_by (h α) (determined_by_of_comp (Z α) (· = c α)))
    hd _)⟩

theorem same_law_rename_digits {Z : DigitSampleSpace → Γ} (h : Loc Z) (g : DigitRenamingGroup) : HasSameLaw (renameDigits g Z) Z :=
  fun c ↦ digit_event_prob_rename g (Loc.comp h (· = c))

theorem same_law_of_locally_uniform [Fintype Γ] {E E' : DigitSampleSpace → Γ} (h : IsLocallyUniform E) (h' : IsLocallyUniform E') :
    HasSameLaw E E' := fun c ↦ (h.2 c).trans (h'.2 c).symm

theorem same_law_pair_of_indep {Z Y : DigitSampleSpace → Γ} {Z' Y' : DigitSampleSpace → Δ} (h : Indep Z Z') (h' : Indep Y Y')
    (l : HasSameLaw Z Y) (l' : HasSameLaw Z' Y') : HasSameLaw (commonRefinement Z Z') (commonRefinement Y Y') := fun ⟨a, b⟩ ↦ by
  simp 
  rw [h.2.2 a b, h'.2.2 a b, l a, l' b]

end DigitProbabilityLemmas

end Shukta.DigitFiltrations
open scoped BigOperators

noncomputable section

namespace Shukta.DigitFiltrations

variable {Γ Δ Θ : Type}

namespace DigitProbabilityLemmas

theorem prob_comp_eq_finite_uniform_prob {Z : DigitSampleSpace → Γ} {I : Finset RichIndex} (h : DependsOn Z (I : Set RichIndex))
    (P : Γ → Prop) : uniformEventProb (fun ω ↦ P (Z ω)) = SharedLabelAssignment.uniformEventProb fun x : FiniteDigitAssignments I ↦ P (Z (extendFromDenseImage I x)) :=
  event_prob_eq_finite_coordinate_prob fun _ _ hxy ↦ by simp [h hxy]

theorem entropy_eq_finite_coordinate_entropy {Z : DigitSampleSpace → Γ} {I : Finset RichIndex} (h : DependsOn Z (I : Set RichIndex)) :
    H Z = SharedLabelAssignment.H fun x : FiniteDigitAssignments I ↦ Z (extendFromDenseImage I x) := by
  classical
  unfold H SharedLabelAssignment.H
  rw [finsum_congr fun c ↦ congrArg Real.negMulLog (prob_comp_eq_finite_uniform_prob h (· = c))]
  exact finsum_eq_sum_of_support_subset _ fun _ hc ↦ by_contra fun _ ↦ hc (by simp_all [SharedLabelAssignment.uniformEventProb])

theorem depends_on_pair_same_set {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} {S : Set RichIndex} (h : DependsOn Z S)
    (h' : DependsOn Z' S) : DependsOn (commonRefinement Z Z') S :=
  fun _ _ hxy ↦ Prod.ext (h hxy) (h' hxy)

end DigitProbabilityLemmas

open DigitProbabilityLemmas

theorem entropy_eq_kernel_partition_entropy {Z : DigitSampleSpace → Γ} {I : Finset RichIndex} (h : DependsOn Z (I : Set RichIndex)) :
    H Z = partitionEntropy I (Setoid.ker Z) := by
  rw [entropy_eq_finite_coordinate_entropy h, partitionEntropy_eq_quotient_entropy]
  exact SharedLabelAssignment.entropy_eq_of_same_fibers fun _ _ ↦ Quotient.eq

theorem entropy_pair_decomposition (Z : DigitSampleSpace → Γ) : 0 ≤ H Z :=
  finsum_nonneg fun _ ↦ Real.negMulLog_nonneg (uniform_event_prob_nonneg _) (finite_entropy_formula _)

theorem IsLocallyUniform.H [Fintype Γ] {E : DigitSampleSpace → Γ} (h : IsLocallyUniform E) : H E = Real.log (Fintype.card Γ) := by
  obtain ⟨⟨I, hI⟩, hu⟩ := h
  rw [entropy_eq_finite_coordinate_entropy hI]
  exact SharedLabelAssignment.entropy_eq_log_card_of_uniform fun a ↦ (prob_comp_eq_finite_uniform_prob hI (· = a)).symm.trans (hu a)

theorem entropy_le_of_fiber_imp {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Loc Z) (h' : IsDeterminedBy Z' Z) : H Z' ≤ H Z := by
  obtain ⟨I, hI⟩ := h
  rw [entropy_eq_finite_coordinate_entropy hI, entropy_eq_finite_coordinate_entropy fun x y hxy ↦ h' x y (hI hxy)]
  exact SharedLabelAssignment.entropy_le_of_fiber_refinement fun _ _ hxy ↦ h' _ _ hxy

private theorem exists_joint_entropy_support {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Loc Z) (hZ' : Loc Z') :
    ∃ K : Finset RichIndex, DependsOn Z (K : Set RichIndex) ∧ DependsOn Z' (K : Set RichIndex) :=
  let ⟨I, hI⟩ := integerNodeProjectiveConv; let ⟨J, shift_scale_tendsto_atTop⟩ := hZ'
  ⟨I ∪ J, hI.mono (by simp), shift_scale_tendsto_atTop.mono (by simp)⟩

theorem entropy_pair_le_add {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') :
    H (commonRefinement Z Z') ≤ H Z + H Z' := by
  obtain ⟨K, hK, hK'⟩ := exists_joint_entropy_support h h'
  rw [entropy_eq_finite_coordinate_entropy (depends_on_pair_same_set hK hK'), entropy_eq_finite_coordinate_entropy hK, entropy_eq_finite_coordinate_entropy hK']
  exact SharedLabelAssignment.entropy_pair_le_add _ _

theorem Indep.H {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : Indep Z Z') : H (commonRefinement Z Z') = H Z + H Z' := by
  obtain ⟨K, hK, hK'⟩ := exists_joint_entropy_support h.1 h.2.1
  have hP := depends_on_pair_same_set hK hK'
  rw [entropy_eq_finite_coordinate_entropy hP, entropy_eq_finite_coordinate_entropy hK, entropy_eq_finite_coordinate_entropy hK']
  refine SharedLabelAssignment.entropy_pair_eq_add_of_independent fun a b ↦ ?_
  rw [← prob_comp_eq_finite_uniform_prob hK (· = a), ← prob_comp_eq_finite_uniform_prob hK' (· = b), ← h.2.2 a b]
  exact (prob_comp_eq_finite_uniform_prob hP fun p ↦ p.1 = a ∧ p.2 = b).symm

open Set Real Finset SharedLabelAssignment in
/-- Bounds conditional entropy by the binary entropy of disagreement and the disagreement probability times the logarithm of the range bound. -/
theorem joint_sub_entropy_le_error_bound {Z Z' : DigitSampleSpace → Γ} (h : Loc Z) (h' : Loc Z') {N}
    (hN : (range Z).ncard ≤ N) : H (commonRefinement Z Z') - H Z' ≤
      binEntropy (uniformEventProb fun ω ↦ Z ω ≠ Z' ω) + (uniformEventProb fun ω ↦ Z ω ≠ Z' ω) * log N := by
  classical
  obtain ⟨K, hK, hK'⟩ := exists_joint_entropy_support h h'
  set s : Finset Γ := univ.image fun x ↦ Z (extendFromDenseImage K x)
  have hcard : s.card ≤ N := by
    rwa [← ncard_coe_finset, coe_image, coe_univ, image_univ, ((range_subset_iff.2 fun x ↦ mem_range_self _).antisymm
      (range_subset_iff.2 fun ω ↦ ⟨restrictDigitCoordinates K ω, apply_fill_restrict_of_depends_on hK ω⟩))]
  have log_node_abs_le_sq : log s.card ≤ log N := by
    gcongr
  have hF := cond_entropy_le_fano_of_range_subset (fun x ↦ Z (extendFromDenseImage K x)) (fun x ↦ Z' (extendFromDenseImage K x)) id s
    fun x ↦ mem_image_of_mem _ (mem_univ x)
  have hP := depends_on_pair_same_set hK hK'
  simp [conditionalEntropy] at hF
  rw [entropy_eq_finite_coordinate_entropy hP, entropy_eq_finite_coordinate_entropy hK', prob_comp_eq_finite_uniform_prob hP fun p ↦ p.1 ≠ p.2]
  linarith [mul_le_mul_of_nonneg_left log_node_abs_le_sq
    (uniform_event_prob_nonneg fun x ↦ Z (extendFromDenseImage K x) ≠ Z' (extendFromDenseImage K x))]

/-- Bounds the entropy by the binary error entropy and the probability of missing a fixed value times the logarithmic target size. -/
theorem entropy_le_of_prob_ne_constant [Fintype Γ] {Z : DigitSampleSpace → Γ} (h : Loc Z) (c₀ : Γ) :
    H Z ≤ Real.binEntropy (uniformEventProb fun ω ↦ Z ω ≠ c₀) +
      (uniformEventProb fun ω ↦ Z ω ≠ c₀) * Real.log (Fintype.card Γ) := by
  obtain ⟨K, hK⟩ := h
  have hF := SharedLabelAssignment.fanoBound (fun x ↦ Z (extendFromDenseImage K x)) (fun _ ↦ ()) fun _ ↦ c₀
  have h0 := SharedLabelAssignment.entropy_le_log_fintype_card fun _ : FiniteDigitAssignments K ↦ ()
  simp [SharedLabelAssignment.conditionalEntropy] at hF h0
  rw [entropy_eq_finite_coordinate_entropy hK, prob_comp_eq_finite_uniform_prob hK fun c ↦ c ≠ c₀]
  linarith [SharedLabelAssignment.entropy_le_of_fiber_refinement (Y := fun x ↦ Z (extendFromDenseImage K x)) (Z := fun x ↦ (Z (extendFromDenseImage K x), ()))
    fun _ _ ↦ congrArg Prod.fst]

end Shukta.DigitFiltrations
namespace Shukta.DigitFiltrations

variable {Γ Δ Θ : Type}

theorem conj {Z Z' : DigitSampleSpace → Γ} {I : Finset RichIndex} (h : DependsOn Z (I : Set RichIndex))
    (h' : DependsOn Z' (I : Set RichIndex))
    (hl : HasSameLaw Z Z') : ∃ g : DigitRenamingGroup, Renaming g.1 I ∧ renameDigits g Z = Z' := by
  classical
  obtain ⟨g, hg, hRenamedVariableEq⟩ :=
    exists_renaming_of_fiber_card_eq I Z Z' (depends_on_iff_kernel_support.1 h) (depends_on_iff_kernel_support.1 h') fun c ↦ by
    have h := (DigitProbabilityLemmas.prob_comp_eq_finite_uniform_prob h (· = c)).symm.trans
      ((hl c).trans (DigitProbabilityLemmas.prob_comp_eq_finite_uniform_prob h' (· = c)))
    rw [SharedLabelAssignment.uniformEventProb, SharedLabelAssignment.uniformEventProb, div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero),
      Nat.cast_inj] at h
    simpa
  exact ⟨⟨g, I, hg⟩, hg, funext fun ω ↦ (hRenamedVariableEq _).symm.trans (congrArg Z' (g.apply_symm_apply ω))⟩

theorem conj' {Z Z' : DigitSampleSpace → Γ} (h : Loc Z) (h' : Loc Z') (hl : HasSameLaw Z Z') :
    ∃ g : DigitRenamingGroup, renameDigits g Z = Z' :=
  (DigitProbabilityLemmas.exists_common_finite_support h h').elim fun _ ⟨hI, hI'⟩ ↦
    (conj hI hI' hl).imp fun _ ↦ And.right

namespace DigitProbabilityLemmas

/-- Local pairs with the same joint law admit a common renaming taking each component to its counterpart. -/
theorem exists_rename_pair_of_same_law {Z Y : DigitSampleSpace → Γ} {Z' Y' : DigitSampleSpace → Δ} (h : Loc (commonRefinement Z Z')) (h' : Loc (commonRefinement Y Y'))
    (hl : HasSameLaw (commonRefinement Z Z') (commonRefinement Y Y')) : ∃ g : DigitRenamingGroup, renameDigits g Z = Y ∧ renameDigits g Z' = Y' :=
  (conj' h h' hl).imp fun _ hg ↦ ⟨funext fun ω ↦ congrArg Prod.fst (congrFun hg ω),
    funext fun ω ↦ congrArg Prod.snd (congrFun hg ω)⟩


end DigitProbabilityLemmas


open DigitProbabilityLemmas in
/-- An independent uniform variable can be permuted by a bijection chosen by a second variable using a renaming that fixes the second variable. -/
theorem exists_rename_by_dependent_equiv [Fintype Γ] {E : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (hE : IsLocallyUniform E) (h : Indep E Z)
    (e : Δ → Γ ≃ Γ) : ∃ g : DigitRenamingGroup, renameDigits g E = (fun ω ↦ e (Z ω) (E ω)) ∧ renameDigits g Z = Z :=
  let ⟨hPointwiseCompatibility, hTransformedIndependent⟩ := Indep.shearTransform hE h e
  exists_rename_pair_of_same_law (Loc.commonRefinement h.1 h.2.1) (Loc.commonRefinement hTransformedIndependent.1 hTransformedIndependent.2.1)
    (same_law_pair_of_indep h hTransformedIndependent (same_law_of_locally_uniform hE hPointwiseCompatibility) fun _ ↦ rfl)

theorem Renaming.rename_eq_of_disjoint_support {g : DigitRenamingGroup} {I J : Finset RichIndex} (h : Renaming g.1 I) (hd : Disjoint I J)
    {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : DependsOn Z (J : Set RichIndex)) : renameDigits g Z = Z :=
  funext fun ω ↦ integerNodeProjectiveConv fun n hn ↦
    congrFun (h.renaming_inv.1 ω) ⟨n, Finset.disjoint_right.1 hd hn⟩

namespace DigitProbabilityLemmas

theorem digit_coordinate_permutation_symm_apply (τ : ℕ → Equiv.Perm ℕ) (ω : DigitSampleSpace) n :
    (digitCoordinatePermutation τ).symm ω n = ω (permuteDigitIndex τ n) := rfl

open Equiv in
theorem coordinate_permutation_symm_eq_self {τ : ℕ → Perm ℕ} (inv : ∀ n, permuteDigitIndex τ (permuteDigitIndex τ n) = n) :
    (digitCoordinatePermutation τ).symm = digitCoordinatePermutation τ := by
  refine ext fun ω ↦ funext fun n ↦ ?_
  exact congrArg (fun m : ℕ ↦ (show Fin (n.1 + 2) from ω (n.1, m)))
    ((symm_apply_eq _).2 (congrArg Prod.snd (inv ((n.1, n.2) : RichIndex))).symm).symm

theorem renaming_of_coordinate_involution {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, permuteDigitIndex τ (permuteDigitIndex τ n) = n)
    {S : Finset RichIndex} (fix : ∀ n ∉ S, permuteDigitIndex τ n = n) : Renaming (digitCoordinatePermutation τ) S := by
  rw [← coordinate_permutation_symm_eq_self inv]
  refine ⟨fun ω ↦ ?_, fun ω ω' h ↦ ?_⟩
  · unfold complCoordPartition
    rw [Setoid.ker_def]
    funext n
    rw [digit_coordinate_permutation_symm_apply]
    grind
  · unfold coordPartition at h ⊢
    funext n
    have hmem := by_contra fun hm ↦ hm ((inv n).symm.trans (fix _ hm) ▸ n.2)
    exact congrFun h ⟨_, hmem⟩

end DigitProbabilityLemmas

private theorem profileQuantile_bounded_on_Ioc (I : Finset RichIndex) : ∃ N, 0 < N ∧ ∀ n ∈ I, n.2 < N :=
  ⟨I.sup (fun n : RichIndex ↦ n.2) + 1, Nat.succ_pos _,
    fun _ hn ↦ Nat.lt_succ_of_le (Finset.le_sup (f := fun n : RichIndex ↦ n.2) hn)⟩

/-- Swaps selected copy indices with their shifted copies within each alphabet and fixes all other indices. -/
private noncomputable def swapCopyIndex (I : Finset RichIndex) d k m :=
  open Classical in if (k, m) ∈ I then m + d else if d ≤ m ∧ (k, m - d) ∈ I then m - d else m

open Finset in
private theorem exists_shifted_digit_block_swap (I : Finset RichIndex) {d : ℕ} (hI : ∀ n ∈ I, n.2 < d) :
    ∃ g : DigitRenamingGroup, IsDigitBlockSwap g I (I.image (fun n : RichIndex ↦ (n.1, n.2 + d))) := by
  have inv : ∀ k, Function.Involutive (swapCopyIndex I d k) := fun k m ↦ by
    · have h2 : (k, m + d) ∉ I := fun h ↦ absurd (hI _ h) (Nat.not_lt.2 (Nat.le_add_left d m))
      grind [swapCopyIndex]
  let τ : ℕ → Equiv.Perm ℕ := fun k ↦ (inv k).toPerm _
  have hτ : ∀ n : RichIndex, permuteDigitIndex τ (permuteDigitIndex τ n) = n := fun n ↦ Prod.ext rfl (inv n.1 n.2)
  have hoff : ∀ n, n ∉ I → n ∉ I.image (fun n : RichIndex ↦ (n.1, n.2 + d)) → permuteDigitIndex τ n = n :=
    fun n h1 h2 ↦ Prod.ext rfl <| show swapCopyIndex I d n.1 n.2 = n.2 by
    have h3 : ¬ (d ≤ n.2 ∧ (n.1, n.2 - d) ∈ I) := fun ⟨hle, hmem⟩ ↦
      h2 (mem_image.2 ⟨_, hmem, Prod.ext rfl (Nat.sub_add_cancel hle)⟩)
    simp [swapCopyIndex, show ((n.1, n.2) : RichIndex) ∉ I from h1, h3]
  refine ⟨⟨digitCoordinatePermutation τ, ⟨_, DigitProbabilityLemmas.renaming_of_coordinate_involution hτ fun n hn ↦
    (notMem_union.1 hn).elim (hoff n)⟩⟩, τ, rfl, hτ,
    image_congr fun n hn ↦ Prod.ext rfl ?_, hoff⟩
  show swapCopyIndex I d n.1 n.2 = n.2 + d
  simp [swapCopyIndex, show ((n.1, n.2) : RichIndex) ∈ I from hn]

theorem IsDigitBlockSwap.renaming {g : DigitRenamingGroup} {I I' : Finset RichIndex} (h : IsDigitBlockSwap g I I') :
    Renaming g.1 (I ∪ I') ∧ g * g = 1 := by
  obtain ⟨τ, hg, hτ, -, hoff⟩ := h
  refine ⟨hg ▸ DigitProbabilityLemmas.renaming_of_coordinate_involution hτ fun n hn ↦
    (Finset.notMem_union.1 hn).elim (hoff n), Subtype.ext ?_⟩
  rw [Subgroup.coe_mul, hg, OneMemClass.coe_one, mul_eq_one_iff_eq_inv, Equiv.Perm.inv_def,
    DigitProbabilityLemmas.coordinate_permutation_symm_eq_self hτ]

open Finset in
/-- A finite block can be swapped with a copy disjoint from the original block and any prescribed finite set. -/
theorem exists_fresh_digit_block_swap (I J : Finset RichIndex) :
    ∃ (g : DigitRenamingGroup) (I' : Finset RichIndex), Disjoint I' (I ∪ J) ∧ IsDigitBlockSwap g I I' := by
  obtain ⟨N, -, hlt⟩ := profileQuantile_bounded_on_Ioc (I ∪ J)
  obtain ⟨g, hg⟩ := exists_shifted_digit_block_swap I (d := N) fun n hn ↦ hlt n (mem_union_left _ hn)
  refine ⟨g, _, disjoint_left.2 fun n hn hn' ↦ ?_, hg⟩
  grind

open Finset in
theorem IsDigitBlockSwap.depends_on_swap_union {g : DigitRenamingGroup} {I I' J : Finset RichIndex} (h : IsDigitBlockSwap g I I') (shift_scale_tendsto_atTop : Disjoint J (I ∪ I'))
    {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : DependsOn Z ((J ∪ I : Finset RichIndex) : Set RichIndex)) :
    DependsOn (renameDigits g Z) ((J ∪ I' : Finset RichIndex) : Set RichIndex) := by
  obtain ⟨τ, hg, -, hImageSetIdentity, hoff⟩ := h
  intro ω ω' hω
  show Z (g.1.symm ω) = Z (g.1.symm ω')
  rw [hg]
  refine integerNodeProjectiveConv fun n hn ↦ ?_
  rw [DigitProbabilityLemmas.digit_coordinate_permutation_symm_apply, DigitProbabilityLemmas.digit_coordinate_permutation_symm_apply]
  refine hω _ ?_
  rcases mem_union.1 hn with hn | hn
  · rw [(notMem_union.1 (disjoint_left.1 shift_scale_tendsto_atTop hn)).elim (hoff n)]
    simp_all
  aesop

private theorem depends_on_digit_block_swap {g : DigitRenamingGroup} {I I' : Finset RichIndex} (h : IsDigitBlockSwap g I I')
    {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : DependsOn Z ↑I) : DependsOn (renameDigits g Z) ↑I' := by
  simpa using IsDigitBlockSwap.depends_on_swap_union h (J := ∅) (by simp) (by simp_all)

theorem DigitProbabilityLemmas.exists_rename_to_disjoint_support {Z : DigitSampleSpace → Γ} (h : Loc Z) J :
    ∃ (g : DigitRenamingGroup) (I' : Finset RichIndex), Disjoint J I' ∧ DependsOn (renameDigits g Z) (I' : Set RichIndex) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, I', hd, hg⟩ := exists_fresh_digit_block_swap I J
  exact ⟨g, I', (Disjoint.mono_right Finset.subset_union_right hd).symm,
    depends_on_digit_block_swap hg hI⟩

open Finset in
/-- Realizes independent variables by a common renaming with pairwise disjoint coordinate supports. -/
theorem IsIndependentDigitFamily.exists_disjoint_support_realization {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, DigitSampleSpace → Γ α}
    (h : IsIndependentDigitFamily Z) : ∃ (g : DigitRenamingGroup) (I : σ → Finset RichIndex), Pairwise (fun α β ↦ Disjoint (I α) (I β)) ∧
      ∀ α, DependsOn (renameDigits g (Z α)) (I α : Set RichIndex) := by
  classical
  choose K hK using h.1
  obtain ⟨N, hN, hlt⟩ := profileQuantile_bounded_on_Ioc (univ.biUnion K)
  let idx := Fintype.equivFin σ
  let I : σ → Finset RichIndex := fun α ↦
    (univ.biUnion K).image fun n : RichIndex ↦ (n.1, n.2 + ((idx α : ℕ) + 1) * N)
  choose g' hg' using fun α ↦ exists_shifted_digit_block_swap (univ.biUnion K)
    (d := ((idx α : ℕ) + 1) * N) fun n hn ↦
      (hlt n hn).trans_le (Nat.le_mul_of_pos_left N (by omega))
  have hRenamedCoordinateSupport := fun α ↦ depends_on_digit_block_swap (hg' α)
    ((hK α).mono (coe_subset.2 (subset_biUnion_of_mem K (mem_univ α))))
  have hdisj : Pairwise fun α β ↦ Disjoint (I α) (I β) := fun α β hSideCondition ↦
    disjoint_left.2 fun x hα hβ ↦ hSideCondition (idx.injective (Fin.ext (by
      obtain ⟨n, hn, rfl⟩ := mem_image.1 hα
      obtain ⟨m, hm, he⟩ := mem_image.1 hβ
      have h2 := congrArg (· / N) (congrArg Prod.snd he)
      simp [Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (hlt n hn),
    Nat.div_eq_of_lt (hlt m hm)] at h2
      omega)))
  have hindep := DigitProbabilityLemmas.independent_family_of_disjoint_support hRenamedCoordinateSupport hdisj
  obtain ⟨g, hg⟩ := conj' (Loc.indexedSubspaceProduct h.1) (Loc.indexedSubspaceProduct hindep.1) (fun c ↦ by
    simp only [funext_iff, h.2 c, hindep.2 c,
      fun α ↦ DigitProbabilityLemmas.same_law_rename_digits (h.1 α) (g' α) (c α)])
  exact ⟨g, I, hdisj, fun α ↦
    (funext fun ω ↦ congrFun (congrFun hg ω) α : renameDigits g (Z α) = renameDigits (g' α) (Z α)) ▸ hRenamedCoordinateSupport α⟩

end Shukta.DigitFiltrations
end
end
end
@[expose] public section

open MeasureTheory

open scoped BigOperators

noncomputable section

namespace Shukta.DigitFiltrations

variable {Γ Δ Θ : Type}

private theorem modular_digit_coordinate_size {q} (hq : 2 ≤ q) k : AlphabetFamily.size (digitCoordinate q k) = q :=
  Nat.sub_add_cancel hq

namespace DigitProbabilityLemmas

theorem realizes_base_block_iff_ker_eq {J} {E : DigitSampleSpace → Γ} :
    (DigitBlock.replicatedSupport J).Is E ↔ Setoid.ker E = coordPartition J := Iff.rfl

theorem depends_on_of_realizes_base_block {J} {E : DigitSampleSpace → Γ} (h : (DigitBlock.replicatedSupport J).Is E) : DependsOn E
    (J : Set RichIndex) :=
  depends_on_iff_kernel_support.2 ((realizes_base_block_iff_ker_eq.1 h).ge)

open Fintype in
theorem uniform_of_realizes_block_of_card [Fintype Γ] {J} {E : DigitSampleSpace → Γ} (h : (DigitBlock.replicatedSupport J).Is E)
    (card : card (FiniteDigitAssignments J) = card Γ) : IsLocallyUniform E := by
  let f := E ∘ extendFromDenseImage J
  have hf : Function.Injective f := fun x y e ↦ by
    change Setoid.ker E _ _ at e
    rw [realizes_base_block_iff_ker_eq.1 h, ← ker_restrict_digit_coordinates] at e
    simpa only [Setoid.ker_def, restrict_digits_fill_eq] using e
  let e := Equiv.ofBijective f ((bijective_iff_injective_and_card f).2 ⟨hf, card⟩)
  exact (funext (apply_fill_restrict_of_depends_on (depends_on_of_realizes_base_block h))) ▸
    locally_uniform_comp_equiv (locally_uniform_restrict_digits J) e

theorem card_single_digit_assignments {q} (hq : 2 ≤ q) l : Fintype.card (FiniteDigitAssignments {digitCoordinate q l}) = q := by
  simp [modular_digit_coordinate_size hq]

end DigitProbabilityLemmas

open DigitProbabilityLemmas Finset in
/-- Every nonempty finite target has a uniform local realization on a block disjoint from any prescribed finite set. -/
theorem exists_fresh_uniform_block (Γ : Type) [Fintype Γ] [Nonempty Γ] I :
    ∃ (E : DigitSampleSpace → Γ) (J : Finset RichIndex), Disjoint I J ∧ IsLocallyUniform E ∧ (DigitBlock.replicatedSupport J).Is E := by
  have hq := Fintype.card_pos (α := Γ)
  obtain ⟨J, hIJ, hcard⟩ : ∃ J, Disjoint I J ∧ Fintype.card (FiniteDigitAssignments J) = Fintype.card Γ := by
    rcases Nat.lt_or_ge (Fintype.card Γ) 2 with h | h
    · exact ⟨∅, by simp, by simp; omega⟩
    · exact ⟨{digitCoordinate _ ((I.image Prod.snd).sup id + 1)}, disjoint_singleton_right.2 fun hm ↦
        Nat.not_succ_le_self _ (le_sup (f := id) (mem_image_of_mem Prod.snd hm)),
        card_single_digit_assignments h _⟩
  let e : FiniteDigitAssignments J ≃ Γ := Fintype.equivOfCardEq hcard
  exact ⟨_, J, hIJ, locally_uniform_comp_equiv (locally_uniform_restrict_digits J) e,
    Setoid.ext fun _ _ ↦ e.injective.eq_iff⟩

/-- Every nonempty finite target admits a uniform local variable independent of a prescribed local variable. -/
theorem exists_uniform_indep_of_local Γ [Fintype Γ] [Nonempty Γ] {Z : DigitSampleSpace → Δ} (h : Loc Z) :
    ∃ E : DigitSampleSpace → Γ, IsLocallyUniform E ∧ Indep E Z := by
  obtain ⟨I, hI⟩ := h
  exact (exists_fresh_uniform_block Γ I).imp fun _ ⟨_, hIJ, hu, hB⟩ ↦
    ⟨hu, indep_of_disjoint_coordinate_support (DigitProbabilityLemmas.depends_on_of_realizes_base_block hB) hI hIJ.symm⟩

open DigitProbabilityLemmas Set in
theorem IsConditionallyIndependent.exists_renaming_of_fiber_card_eq {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} {E : DigitSampleSpace → Θ} (h : IsConditionallyIndependent Z Z' E)
    (hE : IsDeterminedBy E Z)
    {I : Finset RichIndex} (hI : DependsOn Z (I : Set RichIndex)) : ∃ (g : DigitRenamingGroup) (I₁ : Finset RichIndex),
        Disjoint I I₁ ∧
      renameDigits g Z = Z ∧ IsDeterminedBy (renameDigits g Z') (commonRefinement E (restrictDigitCoordinates I₁)) := by
  classical
  obtain ⟨hZ, hZ', hLocE, hind⟩ := h
  have := hLocE.finite_range_of_finite_dependence.fintype
  obtain ⟨K, dZ', dE⟩ := exists_common_finite_support hZ' hLocE
  let f := E ∘ extendFromDenseImage K
  let v := Z' ∘ extendFromDenseImage K
  -- A uniform tuple provides one uniform draw from each fiber.
  have hf : ∀ e : range E, Nonempty {x // f x = e.1} :=
    fun ⟨_, ω, he⟩ ↦ ⟨⟨restrictDigitCoordinates K ω, (apply_fill_restrict_of_depends_on dE ω).trans he⟩⟩
  obtain ⟨T, J, hIJ, hT, hB⟩ := exists_fresh_uniform_block (∀ e : range E, {x // f x = e.1}) I
  let φ (e : range E) (ω : DigitSampleSpace) := v (T ω e).1
  let atSample (ω : DigitSampleSpace) : range E := ⟨E ω, ω, rfl⟩
  let Y ω := φ (atSample ω) ω
  have dφ e : DependsOn (φ e) (J : Set RichIndex) :=
    fun _ _ h ↦ congrArg (fun t ↦ v (t e).1) (depends_on_of_realizes_base_block hB h)
  have hφ (e : range E) z :
      uniformEventProb (fun ω ↦ φ e ω = z) * uniformEventProb (fun ω ↦ E ω = e) =
        uniformEventProb fun ω ↦ Z' ω = z ∧ E ω = e := by
    rw [event_prob_of_locally_uniform ((locally_uniform_pi_iff (E := fun e ω ↦ T ω e)).1 hT |>.1 e)
      (fun x ↦ v x.1 = z), prob_comp_eq_finite_uniform_prob dE (· = e.1),
      prob_comp_eq_finite_uniform_prob (depends_on_pair_same_set dZ' dE) (fun c ↦ c.1 = z ∧ c.2 = e.1)]
    have := hf e
    simp only [SharedLabelAssignment.uniformEventProb, ← Fintype.card_subtype]
    rw [Fintype.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (fun x ↦ f x = e.1)
      (fun x ↦ v x = z)).trans (Equiv.subtypeEquivRight fun _ ↦ and_comm))]
    field_simp
    exact mul_comm ..
  have hY : IsDeterminedBy Y (commonRefinement E (restrictDigitCoordinates J)) := fun ω ω' h ↦
    (congrArg (φ · ω) (Subtype.ext (congrArg Prod.fst h) : atSample ω = atSample ω')).trans
      (depends_on_iff_kernel_support.1 (dφ _) (congrArg Prod.snd h))
  refine (exists_rename_pair_of_same_law (hZ.commonRefinement hZ')
    (hZ.commonRefinement ((hLocE.commonRefinement (local_restrict_digit_coordinates J)).local_of_determined_by hY))
    ?_).imp fun _ ⟨hg, hy⟩ ↦ ⟨J, hIJ, hg, hy ▸ hY⟩
  rintro ⟨a, z⟩
  obtain ⟨x, rfl⟩ | ha := em (∃ ω, Z ω = a)
  swap
  · simp_all
  have hEx ω := hE ω x
  have hEq := hind (Z x) z (E x)
  rw [fin_prob_congr (fun ω ↦ and_congr_right fun h ↦ and_iff_left_of_imp fun _ ↦ hEx ω h),
    fin_prob_congr (fun ω ↦ and_iff_left_of_imp (hEx ω)), ← hφ (atSample x) z, ← mul_assoc,
    ← prob_inter_eq_mul_of_disjoint_support
      (fun _ _ h ↦ congrArg (· = Z x) (hI h)) (fun _ _ h ↦ congrArg (· = z) (dφ (atSample x) h)) hIJ] at hEq
  simp only [Prod.mk.injEq]
  rw [fin_prob_congr fun ω ↦ and_congr_right fun h ↦ Iff.of_eq
    (congrArg (fun a ↦ φ a ω = z) (Subtype.ext (hEx ω h) : atSample ω = atSample x))]
  exact mul_right_cancel₀ (uniform_event_prob_pos_of_mem (hLocE.comp (· = E x)) rfl).ne' hEq

namespace DigitProbabilityLemmas

theorem realizes_moved_digit_block {B : DigitBlock} {Z : DigitSampleSpace → Γ} (h : B.Is Z) g : (B.move g).Is (renameDigits g Z) :=
  congrArg (ConstraintTerm.move g.1) h

theorem determined_on_moved_block {B : DigitBlock} {Z : DigitSampleSpace → Γ} (h : B.IsDeterminedOnBlock Z) g : (B.move g).IsDeterminedOnBlock (renameDigits g Z) :=
  (ConstraintTerm.partition_move_le_iff g.1).2 h

theorem local_off_moved_block {B : DigitBlock} {Z : DigitSampleSpace → Γ} (h : B.IsLocalOffBlock Z) g :
    (B.move g).IsLocalOffBlock (renameDigits g Z) :=
  ⟨Loc.renameDigits h.1 g, (ConstraintTerm.partition_move_le_iff g.1).2 h.2⟩

theorem move_block_inv_eq_base (B : DigitBlock) : B.move B.g⁻¹ = DigitBlock.replicatedSupport B.I := by
  simp [DigitBlock.move, DigitBlock.replicatedSupport]

theorem local_off_block_of_disjoint_support {I J : Finset RichIndex} (hd : Disjoint I J) {Z : DigitSampleSpace → Γ}
    (h : DependsOn Z (J : Set RichIndex)) :
    (DigitBlock.replicatedSupport I).IsLocalOffBlock Z :=
  ⟨⟨J, h⟩, (RenamingPerm.complCoord_le_coord_of_disjoint hd).trans (depends_on_iff_kernel_support.1 h)⟩

open Finset HasSpliceSupportBounds RenamingPerm in
theorem off_block_setoid_eq_inf_of_disjoint {I J : Finset RichIndex} (hd : Disjoint I J) : complCoordPartition I = coordPartition J ⊓ complCoordPartition (I ∪ J) := by
  refine le_antisymm (le_inf (complCoord_le_coord_of_disjoint hd) (complCoordPartition_mono subset_union_left)) ?_
  simpa only [union_sdiff_cancel_left hd] using (coord_diff_inf_compl_le (I := I) (I' := I ∪ J))

private theorem realizes_base_block_of_inverse_move {B : DigitBlock} {Z : DigitSampleSpace → Γ} (h : B.Is Z) : (DigitBlock.replicatedSupport B.I).Is
    (renameDigits B.g⁻¹ Z) :=
  move_block_inv_eq_base B ▸ realizes_moved_digit_block h B.g⁻¹

open Finset ConstraintTerm in
/-- Matches uniform variables realizing untransported blocks while carrying one outside-block equivalence relation to the other. -/
theorem exists_rename_uniform_coordinate_blocks [Fintype Γ] {I J : Finset RichIndex} (hd : Disjoint I J) {X Y : DigitSampleSpace → Γ}
    (hX : (DigitBlock.replicatedSupport I).Is X) (hY : (DigitBlock.replicatedSupport J).Is Y) (hFirstMarginalUniform : IsLocallyUniform X) (hSecondMarginalUniform : IsLocallyUniform Y) :
    ∃ g : DigitRenamingGroup, renameDigits g Y = X ∧ (complCoordPartition J).move g.1 = complCoordPartition I := by
  have dX := depends_on_of_realizes_base_block hX
  have dY := depends_on_of_realizes_base_block hY
  have hl := same_law_of_locally_uniform hSecondMarginalUniform hFirstMarginalUniform
  obtain ⟨g, hg, e⟩ := conj (depends_on_pair_union dY dX)
    (union_comm I J ▸ depends_on_pair_union dX dY)
    (same_law_pair_of_indep (indep_of_disjoint_coordinate_support dY dX hd.symm)
      (indep_of_disjoint_coordinate_support dX dY hd) hl (fun a ↦ (hl a).symm))
  have eX : renameDigits g X = Y := congrArg (Prod.snd ∘ ·) e
  refine ⟨g, congrArg (Prod.fst ∘ ·) e, ?_⟩
  rw [off_block_setoid_eq_inf_of_disjoint hd.symm, partition_move_inf,
    ← realizes_base_block_iff_ker_eq.1 hX, ← ker_rename_digits, eX, realizes_base_block_iff_ker_eq.1 hY,
    hg.renaming_fixes_coord_and_compl.2, union_comm J I,
    ← off_block_setoid_eq_inf_of_disjoint hd]

/-- Matches uniform realizations of transported blocks by a renaming that also aligns their outside-block equivalence relations. -/
theorem exists_rename_uniform_digit_blocks [Fintype Γ] {B B' : DigitBlock} {X Y : DigitSampleSpace → Γ} (hX : B.Is X)
    (hY : B'.Is Y) (hFirstMarginalUniform : IsLocallyUniform X)
    (hSecondMarginalUniform : IsLocallyUniform Y) : ∃ g : DigitRenamingGroup, renameDigits g Y = X ∧ (B'.move g).offBlockSetoid = B.offBlockSetoid := by
  have : Nonempty Γ := ⟨X 0⟩
  obtain ⟨E, K, hK, hUniformWitness, hE⟩ := exists_fresh_uniform_block Γ (B.I ∪ B'.I)
  obtain ⟨g1, e1, c1⟩ := exists_rename_uniform_coordinate_blocks (Finset.disjoint_union_left.1 hK).2.symm
    hE (realizes_base_block_of_inverse_move hY) hUniformWitness (hSecondMarginalUniform.renameDigits B'.g⁻¹)
  obtain ⟨g2, e2, c2⟩ := exists_rename_uniform_coordinate_blocks (Finset.disjoint_union_left.1 hK).1
    (realizes_base_block_of_inverse_move hX) hE (hFirstMarginalUniform.renameDigits B.g⁻¹) hUniformWitness
  refine ⟨B.g * g2 * g1 * B'.g⁻¹, ?_, ?_⟩
  · simp [rename_digits_mul, e1, e2, rename_digits_mul_inv_cancel]
  · simp only [DigitBlock.move, DigitBlock.offBlockSetoid, inv_mul_cancel_right,
      Subgroup.coe_mul, ConstraintTerm.move_mul, c1, c2]

theorem coordinate_setoid_union_eq_inf (I J : Finset RichIndex) : coordPartition (I ∪ J) = coordPartition I ⊓ coordPartition J := by
  ext
  simp [Setoid.inf_iff_and, HasSpliceSupportBounds.coordPartition_iff, Finset.mem_union, or_imp, forall_and]

end DigitProbabilityLemmas

open DigitProbabilityLemmas DigitBlock in
theorem Indep.exists_lift_of_slice_tuple_mem_up {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ}
    (h : Indep Z Z') : ∃ B : DigitBlock, B.IsDeterminedOnBlock Z ∧ B.IsLocalOffBlock Z' := by
  obtain ⟨I1, h1⟩ := h.1
  obtain ⟨g2, I2, hI, h2⟩ := exists_rename_to_disjoint_support h.2.1 I1
  have hi := indep_of_disjoint_coordinate_support h1 h2 hI
  obtain ⟨g, e1, e2⟩ := exists_rename_pair_of_same_law (hi.1.commonRefinement hi.2.1) (h.1.commonRefinement h.2.1)
    (same_law_pair_of_indep hi h (fun _ ↦ rfl) (same_law_rename_digits h.2.1 g2))
  exact ⟨move g (replicatedSupport I1), e1 ▸ determined_on_moved_block (B := replicatedSupport I1) (depends_on_iff_kernel_support.1 h1) g,
    e2 ▸ local_off_moved_block (local_off_block_of_disjoint_support hI h2) g⟩

open DigitProbabilityLemmas in
theorem IsLocallyUniform.exists_lift_of_slice_tuple_mem_up [Fintype Γ] {E : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} (hE : IsLocallyUniform E) (h : Indep E Z) :
    ∃ B : DigitBlock, B.Is E ∧ B.IsLocalOffBlock Z := by
  obtain ⟨I, hI⟩ := h.2.1
  have : Nonempty Γ := ⟨E 0⟩
  obtain ⟨F, J, hIJ, hu, hF⟩ := exists_fresh_uniform_block Γ I
  have hi := indep_of_disjoint_coordinate_support (depends_on_of_realizes_base_block hF) hI hIJ.symm
  obtain ⟨g, e1, e2⟩ := exists_rename_pair_of_same_law (hi.1.commonRefinement hi.2.1) (h.1.commonRefinement h.2.1)
    (same_law_pair_of_indep hi h (same_law_of_locally_uniform hu hE) fun _ ↦ rfl)
  exact ⟨DigitBlock.move g (DigitBlock.replicatedSupport J), e1 ▸ realizes_moved_digit_block hF g,
    e2 ▸ local_off_moved_block (local_off_block_of_disjoint_support hIJ.symm hI) g⟩

open DigitProbabilityLemmas in
theorem DigitBlock.exists_matrix_splitting_of_exactness [Fintype Γ] [Fintype Δ] {B : DigitBlock} {E : DigitSampleSpace → Γ} {E' : DigitSampleSpace → Δ}
    (h : B.Is (commonRefinement E E'))
    (hu : IsLocallyUniform (commonRefinement E E')) : ∃ B₁ B₂, B.IsSplitCodimOne B₁ B₂ ∧ B₁.Is E ∧ B₂.Is E' := by
  have : Nonempty Γ := ⟨E 0⟩
  have : Nonempty Δ := ⟨E' 0⟩
  obtain ⟨E1, J1, -, u1, h1⟩ := exists_fresh_uniform_block Γ ∅
  obtain ⟨E2, J2, hd, u2, h2⟩ := exists_fresh_uniform_block Δ J1
  have h1₂ : (DigitBlock.replicatedSupport (J1 ∪ J2)).Is (commonRefinement E1 E2) := by
    rw [realizes_base_block_iff_ker_eq, coordinate_setoid_union_eq_inf,
      ← realizes_base_block_iff_ker_eq.1 h1, ← realizes_base_block_iff_ker_eq.1 h2]
    exact Setoid.ext fun _ _ ↦ Prod.ext_iff
  obtain ⟨g, e, c⟩ := exists_rename_uniform_digit_blocks h h1₂ hu (locally_uniform_pair_iff.2 ⟨u1, u2, indep_of_disjoint_coordinate_support
    (depends_on_of_realizes_base_block h1) (depends_on_of_realizes_base_block h2) hd⟩)
  have e1 : renameDigits g E1 = E := congrArg (Prod.fst ∘ ·) e
  have e2 : renameDigits g E2 = E' := congrArg (Prod.snd ∘ ·) e
  exact ⟨_, _, ⟨g * 1, J1, J2, hd, rfl, rfl, rfl, rfl,
    h ▸ e ▸ realizes_moved_digit_block h1₂ g, c.symm⟩,
    e1 ▸ realizes_moved_digit_block h1 g, e2 ▸ realizes_moved_digit_block h2 g⟩

open DigitProbabilityLemmas in
theorem DigitBlock.Is.localExpansion {B : DigitBlock} {Z : DigitSampleSpace → Γ} (h : B.Is Z) : Loc Z := by
  rw [← rename_digits_mul_inv_cancel B.g Z]
  exact Loc.renameDigits ⟨B.I, depends_on_of_realizes_base_block (realizes_base_block_of_inverse_move h)⟩ B.g

open DigitProbabilityLemmas HasSpliceSupportBounds in
private theorem modular_digit_tuple_realizes_block {q : ℕ} (hq : 2 ≤ q) {σ} [Fintype σ] (i : σ → ℕ) :
    (DigitBlock.replicatedSupport (Finset.univ.image fun α ↦ digitCoordinate q (i α))).Is fun ω α ↦ tensorFunctional q (i α) ω := by
  refine realizes_base_block_iff_ker_eq.2 (Setoid.ext fun _ _ ↦ ?_)
  simp [Setoid.ker_def, coordPartition_iff, funext_iff, tensorFunctional, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt ((Fin.isLt _).trans_eq (modular_digit_coordinate_size hq _)), Fin.val_inj]

open DigitProbabilityLemmas in
theorem modular_digit_realizes_singleton_block {q} (hq : 2 ≤ q) l : (DigitBlock.replicatedSupport {digitCoordinate q l}).Is (tensorFunctional q l) := by
  refine realizes_base_block_iff_ker_eq.2 (Setoid.ext fun ω ω' ↦ ?_)
  have h := realizes_base_block_iff_ker_eq.1 (modular_digit_tuple_realizes_block hq (fun _ : Unit ↦ l))
  rw [Finset.image_const Finset.univ_nonempty] at h
  simpa [Setoid.ker_def, funext_iff] using Setoid.ext_iff.1 h ω ω'

theorem uniform_of_distinct_digit_coordinates {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    IsLocallyUniform fun ω α ↦ tensorFunctional q (i α) ω := by
  refine DigitProbabilityLemmas.uniform_of_realizes_block_of_card (modular_digit_tuple_realizes_block hq i) ?_
  simp only [Fintype.card_pi, Fintype.card_fin]
  rw [Finset.prod_coe_sort _ AlphabetFamily.size,
    Finset.prod_image (g := fun α ↦ digitCoordinate q (i α)) fun _ _ _ _ h ↦ i.injective (congrArg Prod.snd h)]
  simp [modular_digit_coordinate_size hq]

open DigitBlock in
/-- Realizes a uniform modular tuple by renaming distinct digit coordinates and matches the given outside-block equivalence relation. -/
theorem DigitBlock.exists_rename_modular_digits_to_block {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {σ : Type} [Fintype σ] [DecidableEq σ] {B : DigitBlock}
    {E : σ → DigitSampleSpace → ZMod q} (hB : B.Is fun ω α ↦ E α ω) (hE : IsLocallyUniform fun ω α ↦ E α ω) (i : σ ↪ ℕ) :
    ∃ g : DigitRenamingGroup, (∀ α, renameDigits g (tensorFunctional q (i α)) = E α) ∧
      (mk g (Finset.univ.image fun α ↦ digitCoordinate q (i α))).offBlockSetoid = B.offBlockSetoid := by
  exact (DigitProbabilityLemmas.exists_rename_uniform_digit_blocks hB (modular_digit_tuple_realizes_block hq i) hE
    (uniform_of_distinct_digit_coordinates hq i)).imp fun _ ⟨hg, hcov⟩ ↦
    ⟨fun α ↦ congrArg (fun f ω ↦ f ω α) hg, hcov⟩

end Shukta.DigitFiltrations
end
end
section
@[expose] public section

open Filter Topology

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations.DigitProjectionLemmas
section
open MetricCone CompleteCAT0Space
section Space
variable {X : Type} [MetricSpace X] [CompleteCAT0Space X]
/-- The projection onto a closure lies in a closed set when each approximant can be replaced there without increasing its distance to the source. -/
theorem projection_mem_closed_of_approximants {D L} (hC : IsNonemptyClosedGeodesicConvex (closure D)) (hL : IsClosed L) (u : X)
    (h : ∀ y ∈ D, ∃ y' ∈ D, y' ∈ L ∧ dist u y' ≤ dist u y) : proj (closure D) u ∈ L := by
  obtain ⟨hq, hmin⟩ := proj_mem_and_pythagorean_le hC u
  rw [← hL.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y, hy, hd⟩ := mem_closure_iff.1 hq
    {y | dist u y ^ 2 < dist u (proj (closure D) u) ^ 2 + ε ^ 2}
    (isOpen_lt (by fun_prop) continuous_const) (lt_add_of_pos_right _ (sq_pos_of_pos hε))
  obtain ⟨z, hz, hLz, hzy⟩ := h y hd
  exact ⟨z, hLz, lt_of_pow_lt_pow_left₀ 2 hε.le
    (by linarith [hy.out, hmin z (subset_closure hz), pow_le_pow_left₀ dist_nonneg hzy 2])⟩
end Space
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X]
theorem box_fold_mem_of_closed_under_box {K : Set X} (h0 : (0 : X) ∈ K) (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) {l : List X}
    (hl : ∀ x ∈ l, x ∈ K) : l.foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l <;> simp_all

theorem box_fold_eq_of_list_perm {K : Set X} (h : IsFlatSubcone K) {l l' : List X} (e : l.Perm l')
    (hl : ∀ x ∈ l, x ∈ K) : l.foldr (· ⊞₂ ·) 0 = l'.foldr (· ⊞₂ ·) 0 := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simpa using congrArg (_ ⊞₂ ·) (ih (by simp_all))
  | swap a b t =>
    simp only [List.mem_cons, forall_eq_or_imp] at hl
    have ht := box_fold_mem_of_closed_under_box h.zero h.box hl.2.2
    simp only [List.foldr_cons, ← h.box_assoc_on_compatible_points hl.1 hl.2.1 ht,
      ← h.box_assoc_on_compatible_points hl.2.1 hl.1 ht]
    rw [cone_box_comm b a]
  | trans e _ ih ih' => exact (ih hl).trans (ih' fun _ hx ↦ hl _ (e.mem_iff.2 hx))
/-- Each term projects to a common point on some convex cone containing all other terms of any given finite prefix. -/
def HasLeaveOneOutProjection (x : ℕ → X) p := ∀ N i, ∃ K : Set X, IsNonemptyClosedGeodesicConvex K ∧
  (∀ (a : ℝ≥0), ∀ y ∈ K, a • y ∈ K) ∧ (∀ j ≤ N, j ≠ i → x j ∈ K) ∧ proj K (x i) = p
variable {x : ℕ → X} {p : X} {r : ℝ}
theorem HasLeaveOneOutProjection.dist_le_of_near_minimizers (h : HasLeaveOneOutProjection x p) (hr : ∀ i, radialNorm (x i) ≤ r) (i : ℕ) : dist (x i) p ≤ r := by
  obtain ⟨K, hK, hs, -, rfl⟩ := h i i
  obtain ⟨y, hy⟩ := hK.ne
  exact (dist_proj_le_dist_of_mem hK (x i) (by simpa using hs 0 y hy)).trans (hr i)
theorem HasLeaveOneOutProjection.slopeMoment (h : HasLeaveOneOutProjection x p) (hr : ∀ i, radialNorm (x i) ≤ r) (n : ℕ) :
    dist (inductiveMean x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  refine dist_sq_inductive_mean_le_div_count n (fun i _ ↦ h.dist_le_of_near_minimizers hr i) fun i _ ↦ ?_
  obtain ⟨K, hK, -, hmem, rfl⟩ := h (i + 1) (i + 1)
  simpa [dist_comm, add_comm] using (proj_mem_and_pythagorean_le hK (x (i + 1))).2 _
    (inductive_mean_mem_convex hK.convex i fun j hj ↦ hmem j (by omega) (by omega))
variable [Nonempty X]
open Function Finset in
/-- A common leave-one-out projection bounds the squared barycenter error by the squared radius divided by the sample size. -/
theorem HasLeaveOneOutProjection.dist_sq_barycenter_le_of_projection (h : HasLeaveOneOutProjection x p) (hr : ∀ i, radialNorm (x i) ≤ r) (N : ℕ) :
    dist (weightedBarycenter (range (N + 1)) (fun _ ↦ 1 / (N + 1 : ℝ)) x) p ^ 2 ≤
      (1 / (N + 1)) * r ^ 2 := by
  set s := range (N + 1)
  set w : ℝ := 1 / (N + 1 : ℝ)
  have hw (i : ℕ) (_ : i ∈ s) : 0 ≤ w := by dsimp [w]; positivity
  have hs : ∑ _i ∈ s, w = 1 := by simp [s, w]; field_simp
  obtain ⟨lo, eq⟩ := weighted_barycenter_pairing_bounds s (fun _ ↦ w) x hw hs
  set b := weightedBarycenter s (fun _ ↦ w) x
  have hd := h.dist_le_of_near_minimizers hr
  have point i (hi : i ∈ s) :
      conePairing (x i) p = radialNorm p ^ 2 ∧
      conePairing (x i) b ≤ conePairing p b + w * r ^ 2 := by
    obtain ⟨K, hK, hscale, hm, e⟩ := h N i
    obtain ⟨he, hle⟩ := e ▸ cone_proj_pairing_eq_and_le hK hscale (x i)
    refine ⟨he, ?_⟩
    set y := update x i p
    set c := weightedBarycenter s (fun _ ↦ w) y
    have hc : c ∈ K := weighted_barycenter_mem _ _ y hw hs hK fun j hj ↦ by
      by_cases hji : j = i
      · simpa [y, hji, ← e] using proj_mem_closed_geodesic_convex hK (x i)
      · simpa [y, hji] using hm j (by simpa [s] using hj) hji
    have hbc := dist_barycenters_le_weighted_sum _ _ x hw hs y
    rw [sum_eq_single i (fun j _ hj ↦ by simp [y, hj]) (by simp [hi])] at hbc
    simp only [y, update_self] at hbc
    have hmul := mul_le_mul (hd i) (hbc.trans (mul_le_mul_of_nonneg_left (hd i) (hw i hi)))
      dist_nonneg (dist_nonneg.trans (hd i))
    nlinarith [cone_pairing_four_point_bound (x i) p b c, hle c hc]
  have up := sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (point i hi).2 (hw i hi)
  rw [eq, ← sum_mul, hs, one_mul] at up
  have down := lo p
  rw [sum_congr rfl (fun i hi ↦ congrArg (w * ·) (point i hi).1), ← sum_mul, hs, one_mul,
    cone_pairing_comm b p] at down
  rw [dist_sq_eq_norm_sq_sub_pairing, cone_pairing_comm b p]
  linarith only [up, down]
/-- Equal-weight barycenters of a bounded sequence converge to the point supplied by its finite leave-one-out projections. -/
theorem HasLeaveOneOutProjection.tendsto_barycenter_of_common_projection (h : HasLeaveOneOutProjection x p) (hr : ∀ i, radialNorm (x i) ≤ r) :
    Tendsto (fun N : ℕ ↦ weightedBarycenter (Finset.range (N + 1)) (fun _ ↦ 1 / (N + 1 : ℝ)) x) atTop
      (𝓝 p) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
    (fun N ↦ Real.le_sqrt_of_sq_le (h.dist_sq_barycenter_le_of_projection hr N)) ?_)
  simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (r ^ 2)).sqrt
end

open Finset DigitProbabilityLemmas
variable {Γ Δ Θ : Type}
theorem coordPartition_iff {I} {ω ω' : DigitSampleSpace} : coordPartition I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  HasSpliceSupportBounds.coordPartition_iff
theorem complCoordPartition_iff {I} {ω ω' : DigitSampleSpace} : complCoordPartition I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  HasSpliceSupportBounds.complCoordPartition_iff
theorem renaming_iff_fix_off_and_agree_on {g : Equiv.Perm DigitSampleSpace} {I : Finset RichIndex} : Renaming g I ↔
    (∀ ω, ∀ n ∉ I, g ω n = ω n) ∧ ∀ ω ω', (∀ n ∈ I, ω n = ω' n) → ∀ n ∈ I, g ω n = g ω' n := by
  simp [Renaming, complCoordPartition_iff, coordPartition_iff]
theorem rename_digits_mul g h (Z : DigitSampleSpace → Γ) : renameDigits (g * h) Z = renameDigits g (renameDigits h Z) := rfl
theorem rename_digits_inv_mul_cancel g (Z : DigitSampleSpace → Γ) : renameDigits g⁻¹ (renameDigits g Z) = Z :=
  funext fun _ ↦ by simp [Equiv.Perm.inv_def]
theorem rename_digits_pair g (Z : DigitSampleSpace → Γ) (Z' : DigitSampleSpace → Δ) :
    renameDigits g (commonRefinement Z Z') = commonRefinement (renameDigits g Z) (renameDigits g Z') := rfl
theorem rename_eq_of_fixes_determining_variable {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (integerNodeProjectiveConv : IsDeterminedBy Z Z') {g : DigitRenamingGroup}
    (hg : renameDigits g Z' = Z') : renameDigits g Z = Z := funext fun _ ↦ integerNodeProjectiveConv _ _ (congrFun hg _)
theorem determined_by_restrict_of_depends_on {Z : DigitSampleSpace → Γ} {I : Finset RichIndex} (integerNodeProjectiveConv : DependsOn Z (I : Set RichIndex)) :
    IsDeterminedBy Z (restrictDigitCoordinates I) := fun _ _ hω ↦ integerNodeProjectiveConv fun n hn ↦ congrFun hω ⟨n, hn⟩
theorem depends_on_restrict_digit_coordinates I : DependsOn (restrictDigitCoordinates I) (I : Set RichIndex) :=
  DigitProbabilityLemmas.depends_on_restrict_digit_coordinates I
theorem depends_on_of_fiber_determination {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (integerNodeProjectiveConv : IsDeterminedBy Z Z') {I}
    (h : DependsOn Z' I) : DependsOn Z I := depends_on_of_determined_by h integerNodeProjectiveConv
/-- Conjugating by a block swap admits a support that preserves the relevant disjointness conditions. -/
theorem exists_conjugate_renaming_support {σ g : DigitRenamingGroup} {J J' : Finset RichIndex} (hσ : IsDigitBlockSwap σ J J') {I' : Finset RichIndex}
    (hg : Renaming g.1 I') :
    ∃ I'', Renaming (σ⁻¹ * g * σ).1 I'' ∧ (Disjoint I' J' → Disjoint I'' J) ∧
      ∀ A, Disjoint A (J ∪ J') → Disjoint A I' → Disjoint A I'' := by
  obtain ⟨τ, e, hinv, himage, hfix⟩ := hσ
  let f := Function.Involutive.toPerm (permuteDigitIndex τ) hinv
  have inv n : f (f n) = n := hinv n
  have hf (n : RichIndex) : AlphabetFamily.size (f n) = AlphabetFamily.size n := rfl
  have he : σ.1.symm = RenamingPerm.coordPermAction f hf := by
    rw [e]
    exact Equiv.ext fun _ ↦ rfl
  have hI (n) : n ∈ I'.image f ↔ f n ∈ I' := by
    simpa only [inv] using f.injective.mem_finset_image (s := I') (a := f n)
  change J.image f = J' at himage
  change ∀ n, n ∉ J → n ∉ J' → f n = n at hfix
  refine ⟨I'.image f, ?_, ?_, ?_⟩
  · have hc := RenamingPerm.coordPartition_move_coordPerm hf I'
    have hcc := RenamingPerm.complCoord_move_coordPerm hf I'
    rw [← he] at hc hcc
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.inv_def, Equiv.symm_symm] using
      PartitionSupport.renaming_conjugate_of_move_eq hg hc hcc
  · simp only [disjoint_left, hI]
    exact fun d _ hn hj ↦ d hn (himage ▸ mem_image_of_mem f hj)
  · simp only [disjoint_left, hI]
    grind

section
open CompleteCAT0Space

variable {X : Type} [MulAction DigitRenamingGroup X]

/-- Collects points fixed by eligible renamings supported away from a specified finite coordinate set. -/
def fixedOffSet (X : Type) [MulAction DigitRenamingGroup X] (Q : DigitRenamingGroup → Finset RichIndex → Prop) (J : Finset RichIndex) : Set X :=
  {y | ∀ (g : DigitRenamingGroup) (I' : Finset RichIndex), Q g I' → Renaming g.1 I' → Disjoint I' J → g • y = y}

/-- A predicate on renamings and supports is stable under conjugation away from a finite protected set with the specified disjointness conditions. -/
def IsConjugationStableOff (Q : DigitRenamingGroup → Finset RichIndex → Prop) A :=
  ∀ (σ g : DigitRenamingGroup) (S I' I'' : Finset RichIndex), Renaming σ.1 S → Disjoint A S →
    (∀ B ⊆ A, Disjoint B I' → Disjoint B I'') → Q g I' → Q (σ⁻¹ * g * σ) I''

theorem smul_fixed_of_conjugate_fixed {σ g : DigitRenamingGroup} {y : X} (h : (σ⁻¹ * g * σ) • y = y) : g • σ • y = σ • y := by
  simpa [mul_smul] using congrArg (σ • ·) h

variable [MetricSpace X] [CompleteCAT0Space X] [IsIsometricSMul DigitRenamingGroup X]

theorem convex_fixed_off_set {o : X} (ho : ∀ g : DigitRenamingGroup, g • o = o) (Q : DigitRenamingGroup → Finset RichIndex → Prop)
    (J : Finset RichIndex) : IsNonemptyClosedGeodesicConvex (fixedOffSet X Q J) := by
  let S := {g : DigitRenamingGroup // ∃ I', Q g I' ∧ Renaming g.1 I' ∧ Disjoint I' J}
  have H (g : S) : IsNonemptyClosedGeodesicConvex {y : X | g.1 • y = y} :=
    ⟨isClosed_eq (continuous_const_smul g.1) continuous_id,
      geodesic_convex_isometry_equalizer (isometry_smul X g.1) isometry_id, ⟨o, ho g⟩⟩
  convert IsNonemptyClosedGeodesicConvex.geodesic_convex_iInter H ⟨o, by simp [ho]⟩ using 1
  ext
  simp [fixedOffSet, S, and_imp]

/-- A source fixed by renamings away from the protected set has the same projection onto the restricted fixed set as onto the unrestricted one. -/
theorem proj_fixed_off_eq_proj_fixed_empty {o : X} (ho : ∀ g : DigitRenamingGroup, g • o = o) {Q : DigitRenamingGroup → Finset RichIndex → Prop}
    {A : Finset RichIndex} (hQ : IsConjugationStableOff Q A) {u}
    (hu : ∀ (g : DigitRenamingGroup) (I' : Finset RichIndex), Renaming g.1 I' → Disjoint A I' → g • u = u)
    {J : Finset RichIndex} (shift_scale_tendsto_atTop : Disjoint J A) : proj (fixedOffSet X Q J) u = proj (fixedOffSet X Q ∅) u := by
  have cc := convex_fixed_off_set ho Q
  have mono : Monotone (fixedOffSet X Q) :=
    fun _ _ h _ hy g I hq hg hd ↦ hy g I hq hg (hd.mono_right h)
  set D : Set X := ⋃ K : Finset RichIndex, fixedOffSet X Q (K \ A)
  have hD := ConvexProjection.closed_convex_closure_monotone_iUnion (fun K ↦ cc (K \ A))
    (fun _ _ h ↦ mono (sdiff_subset_sdiff h le_rfl))
  have sub K (hK : Disjoint K A) : fixedOffSet X Q K ⊆ D := fun y hy ↦
    Set.mem_iUnion.2 ⟨K, by rwa [sdiff_eq_self_of_disjoint hK]⟩
  have hE : proj (closure D) u ∈ fixedOffSet X Q ∅ := by
    intro g I hq hg _
    refine projection_mem_closed_of_approximants hD (isClosed_eq (continuous_const_smul g) continuous_id) u ?_
    intro y hy
    obtain ⟨K, hy⟩ := Set.mem_iUnion.1 hy
    obtain ⟨σ, K', hd, hσ⟩ := exists_fresh_digit_block_swap (K \ A) (A ∪ I)
    simp only [disjoint_union_right] at hd
    have hA : Disjoint A (K \ A ∪ K') := disjoint_union_right.2 ⟨disjoint_sdiff, hd.2.1.symm⟩
    have hm : σ • y ∈ fixedOffSet X Q K' := by
      intro k L hq' hk hL
      obtain ⟨S, hS, hSK, hAS⟩ := exists_conjugate_renaming_support hσ hk
      exact smul_fixed_of_conjugate_fixed (hy _ S
        (hQ σ k _ L S hσ.renaming.1 hA (fun B hB ↦ hAS B (hA.mono_left hB)) hq') hS (hSK hL))
    refine ⟨σ • y, sub K' hd.2.1 hm, hm g I hq hg hd.2.2.symm, ?_⟩
    rw [← dist_smul σ u y, hu σ _ hσ.renaming.1 hA]
  have key K hK := proj_eq_of_proj_superset_mem (cc K) hD ((sub K hK).trans subset_closure)
    (mono (empty_subset K) hE)
  exact (key J shift_scale_tendsto_atTop).trans (key ∅ (by simp)).symm

end

/-- Constructs countably many swaps to pairwise disjoint copies, with each copy avoiding the original block and a prescribed finite set. -/
theorem exists_pairwise_disjoint_block_swaps I₁ A : ∃ (σ : ℕ → DigitRenamingGroup) (J : ℕ → Finset RichIndex),
    (∀ i, IsDigitBlockSwap (σ i) I₁ (J i)) ∧ (∀ i, Disjoint (J i) (I₁ ∪ A)) ∧
      Pairwise fun i i' ↦ Disjoint (J i) (J i') := by
  choose g J hJ using exists_fresh_digit_block_swap I₁
  let R : ℕ → Finset RichIndex := fun n ↦ n.rec A fun _ S ↦ S ∪ J S
  have mono : Monotone R := monotone_nat_of_le_succ fun _ ↦ subset_union_left
  exact ⟨_, _, fun n ↦ (hJ (R n)).2, fun n ↦ (hJ _).1.mono_right (union_subset_union le_rfl
    (mono n.zero_le)), (pairwise_disjoint_on _).2 fun i j hij ↦ ((hJ _).1.mono_right
    subset_union_right).symm.mono_left (subset_union_right.trans (mono hij))⟩
theorem cond_indep_pair_of_indep_and_determined {V : DigitSampleSpace → Θ} {Z : DigitSampleSpace → Γ} {W : DigitSampleSpace → Δ} (h : Indep W V) (integerNodeProjectiveConv : IsDeterminedBy Z V) :
    IsConditionallyIndependent V (commonRefinement Z W) Z := by
  have loc := h.2.1.local_of_determined_by integerNodeProjectiveConv
  refine ⟨h.2.1, loc.commonRefinement h.1, loc, fun c ⟨z, w⟩ e ↦ ?_⟩
  obtain rfl | hz := eq_or_ne z e
  · have hj : Indep (commonRefinement V Z) W := h.symm.mono
      (fun _ _ hv ↦ Prod.ext hv (integerNodeProjectiveConv _ _ hv)) (determined_by_refl W)
    have prob (P : Θ × Γ → Prop) := event_prob_mul_of_indep hj P (· = w)
    have he (ω : DigitSampleSpace) :
        commonRefinement Z W ω = (z, w) ∧ Z ω = z ↔ Z ω = z ∧ W ω = w := by simp [Prod.mk.injEq]; tauto
    rw [fin_prob_congr fun ω ↦ ((Iff.rfl).and (he ω)).trans and_assoc.symm,
      prob (fun a ↦ a.1 = c ∧ a.2 = z), fin_prob_congr he, prob (fun a ↦ a.2 = z)]
    ring
  · have he (ω : DigitSampleSpace) : ¬ (commonRefinement Z W ω = (z, w) ∧ Z ω = e) := by
      simp only [Prod.mk.injEq]
      grind
    rw [digit_prob_eq_zero_of_false (fun ω h ↦ he ω h.2), digit_prob_eq_zero_of_false he, zero_mul, mul_zero]
def externalCoordinates (Z : DigitSampleSpace → Γ) (W : ℕ → DigitSampleSpace → Δ) (i N : ℕ) : DigitSampleSpace → Γ × ({l // l < N ∧ l ≠ i} → Δ) :=
  commonRefinement Z fun ω l ↦ W l ω
theorem pair_determined_by_omit_copy {Z : DigitSampleSpace → Γ} {W : ℕ → DigitSampleSpace → Δ} {i N j} (hj : j < N) (hi : j ≠ i) :
    IsDeterminedBy (commonRefinement Z (W j)) (externalCoordinates Z W i N) :=
  determined_by_of_comp (externalCoordinates Z W i N) fun a ↦ (a.1, a.2 ⟨j, hj, hi⟩)
/-- Sequential independence from the base and preceding copies implies independence from the base paired with any finite prefix omitting that copy. -/
theorem indep_of_pair_with_other_copies {Z : DigitSampleSpace → Γ} {W : ℕ → DigitSampleSpace → Δ}
    (h : ∀ i, Indep (W i) (commonRefinement Z fun ω (l : Fin i) ↦ W l ω)) i N :
    Indep (W i) (externalCoordinates Z W i N) := by
  have base {N} (hN : N ≤ i + 1) : Indep (W i) (externalCoordinates Z W i N) :=
    (h i).mono (determined_by_refl _) (determined_by_of_comp _ fun a : Γ × (Fin i → Δ) ↦
      (a.1, fun j : {l // l < N ∧ l ≠ i} ↦ a.2 ⟨j, by omega⟩))
  induction N with
  | zero => exact base (Nat.zero_le _)
  | succ N ih =>
    by_cases hN : N + 1 ≤ i + 1
    · exact base hN
    have hf : Indep (W N) (commonRefinement (W i) (externalCoordinates Z W i N)) :=
      (h N).mono (determined_by_refl _) (determined_by_of_comp _ fun a : Γ × (Fin N → Δ) ↦
        (a.2 ⟨i, by omega⟩, a.1, fun j : {l // l < N ∧ l ≠ i} ↦ a.2 ⟨j, j.2.1⟩))
    refine (hf.box_assoc_on_compatible_points ih).2.mono (determined_by_refl _) fun ω ω' e ↦ ?_
    simp only [externalCoordinates, Prod.mk.injEq, funext_iff] at e ⊢
    refine ⟨e.2.1, fun j ↦ ?_⟩
    by_cases hj : j.1 = N
    · simpa [hj] using e.1
    · exact e.2.2 ⟨j, by omega, j.2.2⟩
end Shukta.DigitFiltrations.DigitProjectionLemmas
end
end
@[expose] public section

open Filter Topology

open scoped NNReal

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

noncomputable section

namespace Shukta.DigitFiltrations

open MetricCone CompleteCAT0Space DigitProjectionLemmas Finset DigitFiltrations.Renaming

section Cone

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X]

/-- A set contains zero and is closed under nonnegative scaling and binary convolution. -/
structure IsBoxCone (𝒦 : Set X) : Prop where
  zero : (0 : X) ∈ 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦

def iteratedBoxSum (u : ℕ → X) : ℕ → X
  | 0 => 0
  | i + 1 => iteratedBoxSum u i ⊞₂ u i

/-- Scales the convolution of the first specified number of terms by the reciprocal of that number. -/
def averageBoxPrefix (u : ℕ → X) (N : ℕ) : X := (N : ℝ≥0)⁻¹ • iteratedBoxSum u N

/-- Combines the indexed elements of a finite set with convolution, using its list order and zero as the initial value. -/
def finsetBoxFold {σ : Type} (s : Finset σ) (u : σ → X) : X := (s.toList.map u).foldr (· ⊞₂ ·) 0

def localSubspaceOrderHom (u : ℕ → X) (N : ℕ) : X := weightedBarycenter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u

def realizeFiltration (n n' : X) (α : ℝ) : X := α.toNNReal • n ⊞₂ (-α).toNNReal • n'

theorem IsBoxCone.is_nonempty_closed_geodesic_convex {𝒦 : Set X} (h : IsBoxCone 𝒦) (hc : IsClosed 𝒦) : IsNonemptyClosedGeodesicConvex 𝒦 :=
  ⟨hc, geodesic_convex_of_smul_box_closed h.smul h.box, ⟨0, h.zero⟩⟩

theorem IsBoxCone.closure_preserves_convexity {𝒦 : Set X} (h : IsBoxCone 𝒦) : IsBoxCone (closure 𝒦) where
  zero := subset_closure h.zero
  smul c x hx := map_mem_closure (continuous_cone_smul.comp₂ continuous_const continuous_id) hx (h.smul c)
  box x hx y hy := map_mem_closure₂ continuous_cone_box hx hy h.box

theorem pairing_nonneg_is_closed_cone (u : X) : IsBoxCone {x | 0 ≤ conePairing u x} ∧ IsClosed {x | 0 ≤ conePairing u x} :=
  ⟨⟨by simp, fun c x hx ↦ by
    simpa [cone_pairing_smul_right] using mul_nonneg c.2 hx,
    fun x hx y hy ↦ (add_nonneg hx hy).trans (pairing_sum_le_pairing_box u x y)⟩,
    isClosed_le continuous_const (continuous_cone_pairing.comp₂ continuous_const continuous_id)⟩

/-- A closed cone projection satisfies the pairing identity, variational inequalities, and a distance bound. -/
theorem proj_closed_cone_properties {𝒦 : Set X} (h : IsBoxCone 𝒦) (hc : IsClosed 𝒦) (z : X) :
    proj 𝒦 z ∈ 𝒦 ∧ conePairing z (proj 𝒦 z) = radialNorm (proj 𝒦 z) ^ 2 ∧ (∀ u ∈ 𝒦, conePairing z u ≤ conePairing (proj 𝒦 z) u) ∧
    (∀ u ∈ 𝒦, conePairing z u - radialNorm u ^ 2 / 2 ≤ radialNorm (proj 𝒦 z) ^ 2 / 2) ∧
    ∀ u ∈ 𝒦, dist u (proj 𝒦 z) ^ 2 ≤ radialNorm (proj 𝒦 z) ^ 2 - (2 * conePairing z u - radialNorm u ^ 2) := by
  let H := h.is_nonempty_closed_geodesic_convex hc
  rcases cone_proj_pairing_eq_and_le H h.smul z with ⟨e, le⟩
  refine ⟨proj_mem_closed_geodesic_convex H z, e, le, ?_, ?_⟩
  all_goals
    intro u hu
    specialize le u hu
    simp [conePairing, dist_comm u] at le ⊢
    nlinarith

theorem proj_eq_of_pairing_eq_on_cone {𝒦 : Set X} (h : IsBoxCone 𝒦) (hc : IsClosed 𝒦) {z z' : X}
    (e : ∀ u ∈ 𝒦, conePairing z u = conePairing z' u) :
    proj 𝒦 z = proj 𝒦 z' := by
  rcases proj_closed_cone_properties h hc z with ⟨hp, a, -, -, hd⟩
  rcases proj_closed_cone_properties h hc z' with ⟨hq, b, -, -, hd'⟩
  apply dist_le_zero.mp
  nlinarith [hd _ hq, hd' _ hp, e _ hp, e _ hq]

/-- Records the pairing inequality, variance identity, distance bound, and convex set membership of uniform prefix barycenters. -/
theorem uniform_barycenter_properties (u : ℕ → X) (N : ℕ) :
    (∀ z, (∑ i ∈ Finset.range (N + 1), conePairing (u i) z) / (N + 1) ≤ conePairing (localSubspaceOrderHom u N) z) ∧
    (∑ i ∈ Finset.range (N + 1), dist (localSubspaceOrderHom u N) (u i) ^ 2) / (N + 1) =
      (∑ i ∈ Finset.range (N + 1), radialNorm (u i) ^ 2) / (N + 1) - radialNorm (localSubspaceOrderHom u N) ^ 2 ∧
    (∀ u' : ℕ → X, dist (localSubspaceOrderHom u N) (localSubspaceOrderHom u' N) ≤
        (∑ i ∈ Finset.range (N + 1), dist (u i) (u' i)) / (N + 1)) ∧
    ∀ 𝒦 : Set X, IsNonemptyClosedGeodesicConvex 𝒦 → (∀ i ≤ N, u i ∈ 𝒦) → localSubspaceOrderHom u N ∈ 𝒦 := by
  have hs : ∑ _ ∈ range (N + 1), (N + 1 : ℝ)⁻¹ = 1 := by
    simp
    field_simp
  have hp := weighted_barycenter_pairing_bounds _ _ u (by intros; positivity) hs
  simp [localSubspaceOrderHom, div_eq_inv_mul, mul_sum]
  refine ⟨hp.1, ?_, dist_barycenters_le_weighted_sum _ _ u (by intros; positivity) hs,
    fun _ h hu ↦ weighted_barycenter_mem _ _ u (by intros; positivity) hs h
      (by simpa)⟩
  rw [ConeCalculus.weighted_dist_sq_eq_pairing_expression _ _ u hs, hp.2]
  ring

theorem sum_pairing_le_iterated_box_pairing (z : X) (u : ℕ → X) (N : ℕ) : ∑ i ∈ Finset.range N, conePairing z (u i) ≤ conePairing z
    (iteratedBoxSum u N) := by
  convert MetricCone.sum_pairing_le_iterated_box_pairing z u N using 2
  induction N <;> simp_all [iteratedBoxSum, MetricCone.iteratedBoxSum]

theorem pairing_finset_box_fold {σ : Type} (z : X) (s : Finset σ) (u : σ → X) : ∑ i ∈ s, conePairing z (u i) ≤ conePairing z
    (finsetBoxFold s u) := by
  unfold finsetBoxFold
  rw [← sum_map_toList]
  induction s.toList
  · simp
  exact le_trans (add_le_add le_rfl ‹_›) (pairing_sum_le_pairing_box _ _ _)

theorem IsBoxCone.finsetBoxFold {𝒦 : Set X} (h : IsBoxCone 𝒦) {σ : Type} {s : Finset σ} {u : σ → X}
    (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    finsetBoxFold s u ∈ 𝒦 :=
  box_fold_mem_of_closed_under_box h.zero h.box
    (by simpa using hu)

theorem dist_finset_box_fold_le_sum {σ : Type} (s : Finset σ) (u u' : σ → X) :
    dist (finsetBoxFold s u) (finsetBoxFold s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  unfold finsetBoxFold
  rw [← sum_map_toList]
  induction s.toList
  · simp
  exact le_trans (dist_box_le_sum_dist _ _ _ _) (add_le_add le_rfl ‹_›)

theorem finset_box_fold_insert_of_mem_cone {𝒦 : Set X} (h : IsFlatSubcone 𝒦) {σ : Type} [DecidableEq σ] {s : Finset σ}
    {a : σ} (ha : a ∉ s)
    {u : σ → X} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : finsetBoxFold (insert a s) u = u a ⊞₂ finsetBoxFold s u :=
  box_fold_eq_of_list_perm h ((toList_insert ha).map u)
    (by simpa [↓List.forall_mem_map] using hu)

end Cone

section G

open DigitProbabilityLemmas hiding rename_digits_mul depends_on_restrict_digit_coordinates

variable {X : Type} [MulAction DigitRenamingGroup X] {Γ Δ Θ : Type}

/-- A point is fixed by every digit renaming that fixes the specified random variable. -/
def IsFixedOverVariable (Z : DigitSampleSpace → Γ) (y : X) : Prop := ∀ g : DigitRenamingGroup, renameDigits g Z = Z → g • y = y

/-- Every element of the digit renaming group fixes the point. -/
def IsGloballyDigitFixed (y : X) : Prop := ∀ g : DigitRenamingGroup, g • y = y

/-- A point is fixed by all renamings supported away from the specified finite coordinate set. -/
def IsFixedOffCoordinates (I : Finset RichIndex) (y : X) : Prop :=
  ∀ (g : DigitRenamingGroup) (I' : Finset RichIndex), Renaming g.1 I' → Disjoint I I' → g • y = y

def DigitBlock.IsFinitelySupportedSubspace (B : DigitBlock) (y : X) : Prop := IsFixedOffCoordinates B.I (B.g⁻¹ • y)

/-- A point is fixed by every renaming supported outside some finite set of coordinates. -/
def HasFiniteRenamingSupport (y : X) : Prop := ∃ I, IsFixedOffCoordinates I y

/-- A point is fixed over the restriction to some finite set of digit coordinates. -/
def IsFixedOverFiniteDigits (y : X) : Prop := ∃ I, IsFixedOverVariable (restrictDigitCoordinates I) y

def Eqv [Fintype Γ] (x : (DigitSampleSpace → Γ) → X) : Prop := ∀ (g : DigitRenamingGroup)
    (E : DigitSampleSpace → Γ), IsLocallyUniform E → g • x E = x (renameDigits g E)

open Classical in
/-- Extends a point to the orbit of its reference variable by a chosen renaming and uses the original point elsewhere. -/
def extendOnVariableOrbit (E₀ : DigitSampleSpace → Γ) (y : X) (E : DigitSampleSpace → Γ) : X := if h : ∃ g : DigitRenamingGroup, renameDigits g E₀ = E then
    h.choose • y else y

theorem IsFixedOverVariable.mono {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} {y : X} (h : IsFixedOverVariable Z y) (integerNodeProjectiveConv : IsDeterminedBy Z Z') : IsFixedOverVariable Z' y :=
  fun g hg ↦ h g (rename_eq_of_fixes_determining_variable integerNodeProjectiveConv hg)

theorem IsFixedOverVariable.smul {Z : DigitSampleSpace → Γ} {y : X} (h : IsFixedOverVariable Z y) (g : DigitRenamingGroup) : IsFixedOverVariable (renameDigits g Z)
    (g • y) :=
  fun k e ↦ smul_fixed_of_conjugate_fixed (h _ (by
    simpa [rename_digits_mul, e] using rename_digits_inv_mul_cancel g Z))

theorem IsGloballyDigitFixed.idempotent_fixes_image {y : X} (h : IsGloballyDigitFixed y) (Z : DigitSampleSpace → Γ) : IsFixedOverVariable Z y :=
  fun g _ ↦ h g

theorem IsFixedOverVariable.fixed_over_finite_digits_of_local {Z : DigitSampleSpace → Γ} {y : X} (h : IsFixedOverVariable Z y) (integerNodeProjectiveConv : Loc Z) : IsFixedOverFiniteDigits y :=
  integerNodeProjectiveConv.imp fun _ hi ↦ h.mono (determined_by_restrict_of_depends_on hi)

theorem IsFixedOverVariable.fixed_off_of_depends_on {Z : DigitSampleSpace → Γ} {y : X} (h : IsFixedOverVariable Z y) {I : Finset RichIndex}
    (integerNodeProjectiveConv : DependsOn Z (I : Set RichIndex)) :
    IsFixedOffCoordinates I y :=
  fun g _ hg hd ↦ h g (rename_eq_of_disjoint_support hg hd.symm integerNodeProjectiveConv)

theorem IsFixedOverVariable.on {Z : DigitSampleSpace → Γ} {y : X} (h : IsFixedOverVariable Z y) {B : DigitBlock} (integerNodeProjectiveConv : B.IsDeterminedOnBlock Z) : B.IsFinitelySupportedSubspace y :=
  (h.smul _).fixed_off_of_depends_on (depends_on_iff_kernel_support.2 (by
    simpa [move_block_inv_eq_base] using! determined_on_moved_block integerNodeProjectiveConv B.g⁻¹))

theorem IsFixedOffCoordinates.mono {I J : Finset RichIndex} {y : X} (h : IsFixedOffCoordinates I y) (shift_scale_tendsto_atTop : I ⊆ J) : IsFixedOffCoordinates J y :=
  fun g _ hg hd ↦ h g _ hg (hd.mono_left shift_scale_tendsto_atTop)

theorem IsFixedOffCoordinates.is_convergent_basis_average {I I₁ I₂ : Finset RichIndex} {y : X} (h : IsFixedOffCoordinates (I ∪ I₁) y) {g : DigitRenamingGroup}
    (hg : IsDigitBlockSwap g I₁ I₂)
    (hd : Disjoint I (I₁ ∪ I₂)) : IsFixedOffCoordinates (I ∪ I₂) (g • y) := by
  intro k J hr hj
  rcases exists_conjugate_renaming_support hg hr with ⟨B, hB, e, f⟩
  exact smul_fixed_of_conjugate_fixed (h _ B hB (by grind [disjoint_union_left]))

theorem IsFixedOffCoordinates.renaming {I : Finset RichIndex} {y : X} (h : IsFixedOffCoordinates I y) {g : DigitRenamingGroup}
    (hg : Renaming g.1 I) :
    IsFixedOffCoordinates I (g • y) := by
  intro k J hk hd
  rw [← mul_smul, show k * g = g * k from Subtype.ext (StabilizerSubgroups.renaming_comm_of_disjoint hk hg hd.symm),
    mul_smul, h k J hk hd]

theorem DigitBlock.IsFinitelySupportedSubspace.finite_support_of_local_fixedness {B : DigitBlock} {y : X} (h : B.IsFinitelySupportedSubspace y) : HasFiniteRenamingSupport y :=
  ⟨_, smul_inv_smul B.g y ▸ (IsFixedOffCoordinates.mono h subset_union_left).renaming
    (B.g.2.choose_spec.mono subset_union_right)⟩

theorem IsFixedOverVariable.finite_support_of_local_fixedness {Z : DigitSampleSpace → Γ} {y : X} (h : IsFixedOverVariable Z y) (integerNodeProjectiveConv : Loc Z) : HasFiniteRenamingSupport y :=
  ⟨_, h.fixed_off_of_depends_on integerNodeProjectiveConv.choose_spec⟩

theorem DigitBlock.partition_iff_of_coordPartition {B B' : DigitBlock} (h : B.quadraticEnergyBound = B'.quadraticEnergyBound) (h' : B.offBlockSetoid = B'.offBlockSetoid)
    (y : X) : B.IsFinitelySupportedSubspace y ↔ B'.IsFinitelySupportedSubspace y := open PartitionSupport DigitBlock in by
  constructor
  case' mpr =>
    swap_var B B'
    symm at h h'
  all_goals
    rcases B, B' with ⟨⟨s, I⟩, t, L⟩
    simp [quadraticEnergyBound, offBlockSetoid] at h h'
    let q := t⁻¹ * s
    apply_fun ConstraintTerm.move t.1.symm at h h'
    rw [HasSpliceSupportBounds.partition_move_symm_move, ← ConstraintTerm.move_mul] at h h'
    intro hy g J hg hd
    rw [← smul_inv_smul s y, ← mul_smul t⁻¹]
    let k := q⁻¹ * g * q
    rcases k.2 with ⟨S, hS⟩
    apply smul_fixed_of_conjugate_fixed (hy k (S \ I) ?_ disjoint_sdiff)
    have hf a : coordPartition I (k.1 a) a := by
      have e := complCoord_le_coord_of_disjoint hd.symm (hg.1 (q.1 a))
      erw [← h, HasSpliceSupportBounds.partition_move_iff, Equiv.symm_apply_apply] at e
      exact e
    have hm a b (e : complCoordPartition I a b) : complCoordPartition I (k.1 a) (k.1 b) := by
      change ((complCoordPartition I).move q.1).move g.1⁻¹ (q.1 a) (q.1 b)
      erw [h', complCoord_move_disjoint hg.renaming_inv hd.symm, ← h', HasSpliceSupportBounds.partition_move_iff,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact e
    rw [renaming_iff_fix_off_and_agree_on] at hS ⊢
    simp [coordPartition_iff, complCoordPartition_iff] at hf hm
    refine ⟨by grind, fun a b hab n hn ↦ ?_⟩
    let c := spliceConfig I a b
    have := hm a c (by grind [spliceConfig])
    have := hS.2 c b (by grind [spliceConfig])
    grind

theorem Eqv.idempotent_fixes_image [Fintype Γ] {x : (DigitSampleSpace → Γ) → X} (h : Eqv x) {E : DigitSampleSpace → Γ}
    (hE : IsLocallyUniform E) : IsFixedOverVariable E (x E) := fun g hg ↦ by rw [h g E hE, hg]

theorem Eqv.comp [Fintype Γ] [Fintype Δ] {x : (DigitSampleSpace → Δ) → X} (h : Eqv x) {f : Γ → Δ}
    (hf : HasEqualFiberSizes f) :
    Eqv fun E : DigitSampleSpace → Γ => x (f ∘ E) :=
  fun g E hE ↦ h g _ (hE.comp hf)

theorem orbit_extension_apply_on_orbit {E₀ : DigitSampleSpace → Γ} {y : X} (h : IsFixedOverVariable E₀ y) (g : DigitRenamingGroup) : extendOnVariableOrbit E₀ y
    (renameDigits g E₀) = g • y := by
  unfold extendOnVariableOrbit
  split
  · rename_i e
    rw [← inv_smul_eq_iff, ← mul_smul]
    exact h _ (by rw [rename_digits_mul, e.choose_spec, rename_digits_inv_mul_cancel])
  · grind

/-- The orbit extension of a point fixed over a uniform variable is equivariant on uniform inputs and recovers the original point. -/
theorem orbit_extension_equivariant_of_uniform [Fintype Γ] {E₀ : DigitSampleSpace → Γ} {y : X} (h₀ : IsLocallyUniform E₀) (h : IsFixedOverVariable E₀ y) :
    Eqv (extendOnVariableOrbit E₀ y) ∧ extendOnVariableOrbit E₀ y E₀ = y := by
  refine ⟨?_, (orbit_extension_apply_on_orbit h 1).trans (one_smul _ _)⟩
  intro g E hE
  rcases conj' h₀.1 hE.1 (same_law_of_locally_uniform h₀ hE) with ⟨k, rfl⟩
  simp [← rename_digits_mul, orbit_extension_apply_on_orbit h, smul_smul]

variable [MetricSpace X] [MetricCone X] [CompleteCAT0Space X]

/-- Projects onto the fixed set of the stabilizer of a digit random variable. -/
def projFixedOverVariable (Z : DigitSampleSpace → Γ) (u : X) : X := proj {y | IsFixedOverVariable Z y} u

/-- Projects a point onto the set fixed by every digit renaming. -/
def projGloballyFixed (u : X) : X := proj {y | IsGloballyDigitFixed y} u

/-- Projects a point onto the set fixed by all renamings with support disjoint from the specified coordinates. -/
def projFixedOffSupport (I : Finset RichIndex) (u : X) : X := proj {y | IsFixedOffCoordinates I y} u

/-- A point has nonpositive pairing with every globally fixed point. -/
def IsNonpositiveOnFixedPoints (x : X) : Prop := ∀ p : X, IsGloballyDigitFixed p → conePairing x p ≤ 0

variable [IsIsometricSMul DigitRenamingGroup X] [SMulCommClass DigitRenamingGroup ℝ≥0 X]

theorem digit_smul_zero (g : DigitRenamingGroup) : g • (0 : X) = 0 := by
  simpa using smul_comm g (0 : ℝ≥0) (0 : X)

theorem smul_box_eq (g : DigitRenamingGroup) (x y : X) : g • (x ⊞₂ y) = g • x ⊞₂ g • y := by
  unfold MetricCone.box mid
  rw [smul_comm, smul_geodesic_interpolate g x y (by norm_num)]

theorem pairing_smul_eq (g : DigitRenamingGroup) (x y : X) : conePairing (g • x) (g • y) = conePairing x y :=
  cone_pairing_map_isometry_zero (isometry_smul X g) (digit_smul_zero g) x y

theorem smul_finset_box_fold (g : DigitRenamingGroup) {σ : Type} (s : Finset σ)
    (u : σ → X) : g • finsetBoxFold s u = finsetBoxFold s fun i => g • u i := by
  unfold finsetBoxFold
  induction s.toList <;> simp [*, smul_box_eq, digit_smul_zero]

theorem smul_metric_projection (g : DigitRenamingGroup) {𝒦 : Set X} (h : IsNonemptyClosedGeodesicConvex 𝒦) (u : X) : g • proj 𝒦 u = proj
    ((g • ·) '' 𝒦) (g • u) := isometry_proj_eq_proj_image (isometry_smul X g) h u

theorem common_fixed_set_is_closed_cone (S : Set DigitRenamingGroup) : IsBoxCone {y : X | ∀ g ∈ S, g • y = y} ∧ IsClosed
    {y : X | ∀ g ∈ S, g • y = y} := ⟨⟨fun g _ ↦ digit_smul_zero g,
    fun _ _ hx g hg ↦ by rw [smul_comm, hx g hg],
    fun _ hx _ hy g hg ↦ by rw [smul_box_eq, hx g hg, hy g hg]⟩, by
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun g _ ↦ isClosed_eq (continuous_const_smul g) continuous_id⟩

theorem fixed_over_variable_is_closed_cone (Z : DigitSampleSpace → Γ) : IsBoxCone {y : X | IsFixedOverVariable Z y} ∧ IsClosed {y : X | IsFixedOverVariable Z y} :=
  common_fixed_set_is_closed_cone fun g ↦ renameDigits g Z = Z

theorem globally_fixed_is_closed_cone : IsBoxCone {y : X | IsGloballyDigitFixed y} ∧ IsClosed {y : X | IsGloballyDigitFixed y} := by
  simpa [IsGloballyDigitFixed] using common_fixed_set_is_closed_cone (X := X) Set.univ

theorem fixed_off_is_closed_cone (I : Finset RichIndex) : IsBoxCone {y : X | IsFixedOffCoordinates I y} ∧ IsClosed
    {y : X | IsFixedOffCoordinates I y} := by
  simpa [IsFixedOffCoordinates] using common_fixed_set_is_closed_cone (X := X) {g | ∃ J, Renaming g.1 J ∧ Disjoint I J}

theorem block_fixed_set_is_closed_cone (B : DigitBlock) : IsBoxCone {y : X | B.IsFinitelySupportedSubspace y} ∧ IsClosed {y : X | B.IsFinitelySupportedSubspace y} := by
  simpa [↓Set.forall_mem_image, DigitBlock.IsFinitelySupportedSubspace, IsFixedOffCoordinates,
    mul_smul, smul_eq_iff_eq_inv_smul B.g] using common_fixed_set_is_closed_cone (X := X)
      ((fun g ↦ B.g * g * B.g⁻¹) '' {g | ∃ J, Renaming g.1 J ∧ Disjoint B.I J})

theorem smul_proj_over_variable (g : DigitRenamingGroup) (Z : DigitSampleSpace → Γ) (u : X) : g • projFixedOverVariable Z u = projFixedOverVariable (renameDigits g Z) (g • u) := by
  unfold projFixedOverVariable
  convert smul_metric_projection g ((fixed_over_variable_is_closed_cone Z).elim IsBoxCone.is_nonempty_closed_geodesic_convex) u using 2
  ext y
  exact ⟨fun hy ↦ ⟨_, rename_digits_inv_mul_cancel g Z ▸ hy.smul g⁻¹, smul_inv_smul g y⟩,
    by
      rintro ⟨_, hx, rfl⟩
      exact hx.smul g⟩

theorem global_proj_invariant_under_smul (g : DigitRenamingGroup) (u : X) : projGloballyFixed (g • u) = projGloballyFixed u ∧ g • projGloballyFixed u = projGloballyFixed u := by
  refine globally_fixed_is_closed_cone.elim fun h hc ↦
    ⟨proj_eq_of_pairing_eq_on_cone h hc ?_, (proj_closed_cone_properties h hc u).1 g⟩
  intro v hv
  simpa [hv g] using pairing_smul_eq g u v

theorem proj_over_eq_of_mutual_determination {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (h : IsDeterminedBy Z Z') (h' : IsDeterminedBy Z' Z)
    (u : X) : projFixedOverVariable Z u = projFixedOverVariable Z' u := by
  unfold projFixedOverVariable
  congr 1
  ext
  exact ⟨(.mono · h), (.mono · h')⟩

theorem proj_over_constant_eq_global_proj (c : Γ) (u : X) : projFixedOverVariable (fun _ => c) u = projGloballyFixed u := by
  simp [projFixedOverVariable, projGloballyFixed, IsFixedOverVariable, IsGloballyDigitFixed, renameDigits, Function.comp_def]

theorem nonpositive_on_fixed_iff_proj_eq_zero (x : X) : IsNonpositiveOnFixedPoints x ↔ projGloballyFixed x = 0 := by
  rcases globally_fixed_is_closed_cone.elim (fun h hc ↦ proj_closed_cone_properties h hc x) with ⟨hm, e, le, -⟩
  unfold projGloballyFixed
  constructor
  · intro hx
    simpa [e, radial_norm_eq_zero_iff] using hx _ hm
  · intro h0 p hp
    simpa [h0] using le p hp

theorem IsNonpositiveOnFixedPoints.g {x : X} (h : IsNonpositiveOnFixedPoints x) (g : DigitRenamingGroup) : IsNonpositiveOnFixedPoints (g • x) := by
  simpa [nonpositive_on_fixed_iff_proj_eq_zero, (global_proj_invariant_under_smul g x).1] using h

theorem IsNonpositiveOnFixedPoints.smul {x : X} (h : IsNonpositiveOnFixedPoints x) (c : ℝ≥0) : IsNonpositiveOnFixedPoints (c • x) := fun p hp ↦ by
  rw [cone_pairing_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg (h p hp)

theorem is_closed_nonpositive_on_fixed : IsClosed {x : X | IsNonpositiveOnFixedPoints x} := by
  simp [IsNonpositiveOnFixedPoints, Set.ofPred_forall]
  exact isClosed_biInter fun p _ ↦ isClosed_le (continuous_cone_pairing.comp₂ continuous_id continuous_const) continuous_const

/-- A sequence of swaps copies a source block away from the base and source into pairwise disjoint target blocks. -/
structure IsDisjointBlockCopySequence (I I₁ : Finset RichIndex) (σ : ℕ → DigitRenamingGroup) (J : ℕ → Finset RichIndex) : Prop where
  base_disjoint_source : Disjoint I I₁
  is_convergent_basis_average : ∀ i, IsDigitBlockSwap (σ i) I₁ (J i)
  of_filtration_steps : ∀ i, Disjoint (J i) (I ∪ I₁)
  disjoint_base_supports : Pairwise fun i i' => Disjoint (J i) (J i')

/-- Disjoint base and copied blocks have a sequence of pairwise disjoint swapped copies avoiding any prescribed finite set. -/
theorem exists_fresh_disjoint_copy_sequence {I I₁ : Finset RichIndex} (h : Disjoint I I₁) (I₀ : Finset RichIndex) :
    ∃ σ J, IsDisjointBlockCopySequence I I₁ σ J ∧ ∀ i, Disjoint (J i) I₀ := by
  rcases exists_pairwise_disjoint_block_swaps I₁ (I ∪ I₀) with ⟨σ, J, hs, hj, hp⟩
  refine ⟨σ, J, ⟨h, hs, ?_, hp⟩, ?_⟩ <;> grind [disjoint_union_right]


private theorem closed_geodesic_convex_fixedPoints (S : Set DigitRenamingGroup) : IsNonemptyClosedGeodesicConvex {y : X | ∀ g ∈ S, g • y = y} :=
  (common_fixed_set_is_closed_cone S).elim IsBoxCone.is_nonempty_closed_geodesic_convex

/-- For a point fixed over a pair with disjoint supports, projection onto the first support agrees with projection over the first variable. -/
theorem proj_fixed_off_eq_proj_over_of_disjoint {I I₁ : Finset RichIndex} (hd : Disjoint I I₁) {Z : DigitSampleSpace → Γ} {Z₁ : DigitSampleSpace → Δ}
    (integerNodeProjectiveConv : DependsOn Z (I : Set RichIndex)) (hOtherSupportCondition : DependsOn Z₁ (I₁ : Set RichIndex)) {u : X}
             (hu : IsFixedOverVariable (commonRefinement Z Z₁) u) :
    projFixedOffSupport I u = projFixedOverVariable Z u := by
  let W A := commonRefinement Z (restrictDigitCoordinates A)
  let K A := {z : X | IsFixedOverVariable (W A) z}
  let C := closure (⋃ A, K (A \ I))
  have det {T} {w : DigitSampleSpace → T} {B : Finset RichIndex} (hw : DependsOn w ↑B) :
      IsDeterminedBy (commonRefinement Z w) (W B) := by
    have := determined_by_restrict_of_depends_on hw
    grind [IsDeterminedBy]
  have hc : IsNonemptyClosedGeodesicConvex C :=
    ConvexProjection.closed_convex_closure_monotone_iUnion (fun _ ↦ closed_geodesic_convex_fixedPoints _)
      (fun _ _ h _ hz ↦ IsFixedOverVariable.mono hz (det ((depends_on_restrict_digit_coordinates _).mono
        (by gcongr))))
  have mem {A} (ha : Disjoint A I) : K A ⊆ ⋃ B, K (B \ I) :=
    fun _ hz ↦ Set.mem_iUnion.2 ⟨A, by rwa [sdiff_eq_self_of_disjoint ha]⟩
  have H := (fixed_off_is_closed_cone (X := X) I).elim IsBoxCone.is_nonempty_closed_geodesic_convex
  have hy := proj_mem_closed_geodesic_convex H u
  set y := proj _ u
  have hq : IsFixedOverVariable Z (proj C y) := by
    intro k hk
    refine projection_mem_closed_of_approximants hc (isClosed_eq (continuous_const_smul k) continuous_id) y ?_
    rintro z ⟨_, ⟨A, rfl⟩, hz⟩
    rcases exists_fresh_digit_block_swap (A \ I) (I ∪ k.2.choose) with ⟨g, B, hB, hg⟩
    simp [disjoint_union_right] at hB
    rcases hB with ⟨_, bi, bj⟩
    have d : Disjoint I (A \ I ∪ B) := disjoint_sdiff.sup_right bi.symm
    have hw := IsFixedOverVariable.smul hz g
    rw [rename_digits_pair, rename_eq_of_disjoint_support hg.renaming.1 d.symm integerNodeProjectiveConv] at hw
    have ht := hg.depends_on_swap_union (J := ∅) (by simp)
      ((depends_on_restrict_digit_coordinates (A \ I)).mono (by simp))
    simp at ht
    refine ⟨g • z, mem bi (hw.mono (det ht)), hw k ?_, ?_⟩
    · rw [rename_digits_pair, hk, rename_eq_of_disjoint_support k.2.choose_spec bj.symm ht]
    · conv_lhs => rw [← hy g _ hg.renaming.1 d, dist_smul]
  have e := eq_proj_of_dist_le H (x := u) (hq.fixed_off_of_depends_on integerNodeProjectiveConv)
    (by simpa [proj_eq_self_of_mem_closed_convex hc
                (subset_closure (mem hd.symm (hu.mono (det hOtherSupportCondition))))] using
      (lipschitzWith_proj_closed_convex hc).dist_le_mul u y)
  rw [e] at hq
  exact (proj_eq_of_proj_superset_mem (closed_geodesic_convex_fixedPoints _) H
    (fun _ hz ↦ IsFixedOverVariable.fixed_off_of_depends_on hz integerNodeProjectiveConv) hq).symm

theorem proj_empty_support_eq_global_proj {I₁ : Finset RichIndex} {u : X} (hu : IsFixedOffCoordinates I₁ u) : projFixedOffSupport ∅ u = projGloballyFixed u := by
  unfold projFixedOffSupport projGloballyFixed
  congr 1
  ext
  exact ⟨fun h g ↦ h g _ g.2.choose_spec (by simp), fun h g _ _ _ ↦ h g⟩

/-- Conditional independence makes projection over the finer conditioning variable agree with projection over the coarser one for the specified point. -/
theorem proj_over_eq_of_conditional_indep {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} {E : DigitSampleSpace → Θ} (h : IsConditionallyIndependent Z Z' E) (hE : IsDeterminedBy E Z) {u : X}
    (hu : IsFixedOverVariable Z' u) : projFixedOverVariable Z u = projFixedOverVariable E u := by
  have hI := h.1.choose_spec
  rcases h.exists_renaming_of_fiber_card_eq hE hI with ⟨g, J, hd, eg, e⟩
  have hu' := (hu.smul g).mono e
  apply MulAction.injective g
  simp [smul_proj_over_variable, eg, rename_eq_of_fixes_determining_variable hE eg,
    ← proj_fixed_off_eq_proj_over_of_disjoint hd hI (depends_on_restrict_digit_coordinates _) (hu'.mono (by
      grind [IsDeterminedBy])),
    proj_fixed_off_eq_proj_over_of_disjoint hd (depends_on_of_fiber_determination hE hI)
      (depends_on_restrict_digit_coordinates _) hu']

/-- The projection over a supported variable can be computed using stabilizer elements with renaming supports avoiding a disjoint finite set. -/
theorem proj_disjoint_stabilizer_eq_proj_over {I I₀ : Finset RichIndex} (hd : Disjoint I I₀) {Z : DigitSampleSpace → Γ}
    (integerNodeProjectiveConv : DependsOn Z (I : Set RichIndex)) {u : X}
    (hu : IsFixedOffCoordinates I u) :
    proj {y : X | ∀ (g : DigitRenamingGroup) (I' : Finset RichIndex), renameDigits g Z = Z → Renaming g.1 I' → Disjoint I' I₀ →
        g • y = y} u =
      projFixedOverVariable Z u := by
  refine (proj_fixed_off_eq_proj_fixed_empty digit_smul_zero ?_ hu hd.symm).trans ?_
  · intro σ g S _ _ hr hd _ hg
    simpa [rename_digits_mul, rename_eq_of_disjoint_support hr hd.symm integerNodeProjectiveConv, hg] using rename_digits_inv_mul_cancel σ Z
  unfold projFixedOverVariable
  congr 1
  ext
  exact ⟨fun h g hg ↦ h g _ hg g.2.choose_spec (by simp), fun h g _ hg _ _ ↦ h g hg⟩

theorem proj_over_variable_fixed_off_support {I : Finset RichIndex} {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : DependsOn Z (I : Set RichIndex)) (u : X) :
    IsFixedOffCoordinates I (projFixedOverVariable Z u) :=
  IsFixedOverVariable.fixed_off_of_depends_on (proj_mem_closed_geodesic_convex
    (closed_geodesic_convex_fixedPoints _) u) integerNodeProjectiveConv

private theorem average_box_prefix_succ {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] (u : ℕ → X) (n : ℕ) :
    averageBoxPrefix u (n + 1) = CompleteCAT0Space.inductiveMean u n := by
  rw [inductive_mean_eq_smul_iterated_box, averageBoxPrefix, Nat.cast_succ]
  congr 1
  induction n <;> simp_all [iteratedBoxSum, MetricCone.iteratedBoxSum]

/-- The squared error of averaging disjoint block swaps is bounded by the squared norm divided by the number of swaps. -/
theorem dist_sq_average_swaps_le {I I₁ σ J} (h : IsDisjointBlockCopySequence I I₁ σ J) {u : X} (hu : IsFixedOffCoordinates (I ∪ I₁) u) {N : ℕ}
    (hN : 0 < N) :
    dist (averageBoxPrefix (fun i => σ i • u) N) (projFixedOffSupport I u) ^ 2 ≤ radialNorm u ^ 2 / N := by
  cases N
  · contradiction
  rename_i n
  rw [average_box_prefix_succ, Nat.cast_succ]
  refine HasLeaveOneOutProjection.slopeMoment ?_ (fun i ↦ by simpa [digit_smul_zero] using! (dist_smul (σ i) u 0).le) n
  have hJ i := (h.of_filtration_steps i).mono_right subset_union_left
  have hd i := h.base_disjoint_source.sup_right (hJ i).symm
  have hx i := hu.is_convergent_basis_average (h.is_convergent_basis_average i) (hd i)
  intro M i
  let A := ((range (M + 1)).erase i).biUnion J
  refine ⟨_, convex_fixed_off_set digit_smul_zero (fun _ ↦ Disjoint I) A, ?_, ?_, ?_⟩
  · intro c x hx g B hI hr hA
    rw [smul_comm, hx g B hI hr hA]
  · intro j hj hji g B hI hr hA
    exact hx j g B hr (hI.sup_left (hA.symm.mono_left (subset_biUnion_of_mem J (by simp [*]))))
  · refine (proj_fixed_off_eq_proj_fixed_empty digit_smul_zero
      (fun _ _ _ _ _ _ _ hB h ↦ hB I subset_union_left h) (hx i) ?_).trans ?_
    · simp [A, disjoint_biUnion_left, disjoint_union_right, hJ]
      exact fun j hji _ ↦ h.disjoint_base_supports hji
    rcases fixed_off_is_closed_cone (X := X) I with ⟨a, b⟩
    unfold projFixedOffSupport
    convert proj_eq_of_pairing_eq_on_cone a b _ using 2
    · ext
      simp [fixedOffSet, IsFixedOffCoordinates]
      tauto
    intro v hv
    conv_lhs => rw [← hv _ _ (h.is_convergent_basis_average i).renaming.1 (hd i), pairing_smul_eq]

/-- Each renaming fixes the base variable and takes the initial copy to a copy independent of the base and earlier copies. -/
structure IsIndependentRenamedCopySequence (Z : DigitSampleSpace → Γ) (independentCopies : ℕ → DigitSampleSpace → Δ) (g : ℕ → DigitRenamingGroup) : Prop where
  keep : ∀ i, renameDigits (g i) Z = Z
  move : ∀ i, renameDigits (g i) (independentCopies 0) = independentCopies i
  ind : ∀ i, Indep (independentCopies i) (commonRefinement Z fun ω (l : Fin i) => independentCopies l ω)

/-- Independent renamed copies have a squared convolution-average error bound and their uniform barycenters converge to the base projection. -/
theorem renamed_copy_averages_converge {Z : DigitSampleSpace → Γ} {independentCopies : ℕ → DigitSampleSpace → Δ} {g} (h : IsIndependentRenamedCopySequence Z independentCopies g) {u : X}
    (hu : IsFixedOverVariable (commonRefinement Z (independentCopies 0)) u) :
    (∀ N : ℕ, 0 < N → dist (averageBoxPrefix (fun i => g i • u) N) (projFixedOverVariable Z u) ^ 2 ≤ radialNorm u ^ 2 / N) ∧
    Tendsto (localSubspaceOrderHom fun i => g i • u) atTop (𝓝 (projFixedOverVariable Z u)) := by
  have hx j := by simpa [rename_digits_pair, h.keep, h.move] using hu.smul (g j)
  have hA : HasLeaveOneOutProjection (fun i ↦ g i • u) (projFixedOverVariable Z u) := fun N i ↦ by
    let v := externalCoordinates Z independentCopies i (N + 1)
    refine (fixed_over_variable_is_closed_cone v).elim fun a b ↦
      ⟨_, a.is_nonempty_closed_geodesic_convex b, a.smul, fun j hj hji ↦
        (hx j).mono (pair_determined_by_omit_copy (by omega) hji), ?_⟩
    have hf : IsDeterminedBy Z v := determined_by_pair_left _ _
    refine (proj_over_eq_of_conditional_indep (cond_indep_pair_of_indep_and_determined
      (indep_of_pair_with_other_copies h.ind i _) hf) hf (hx i)).trans ?_
    conv_lhs => rw [← h.keep i, ← smul_proj_over_variable]
    exact proj_mem_closed_geodesic_convex (closed_geodesic_convex_fixedPoints _) u _ (h.keep i)
  have hr i := by simpa [digit_smul_zero] using (dist_smul (g i) u 0).le
  refine ⟨?_, hA.tendsto_barycenter_of_common_projection hr⟩
  rintro (_ | n) hn
  · contradiction
  simpa [average_box_prefix_succ] using! hA.slopeMoment hr n

/-- For a finite subgroup, the expected squared distance of the convolution average to the fixed point projection is at most the squared radius over sample size. -/
theorem mean_orbit_dist_sq_le (S : Subgroup DigitRenamingGroup) [Fintype S] (u : X) {N : ℕ} (hN : 0 < N) :
    (∑ g : Fin N → S, dist (averageBoxPrefix (fun i => if h : i < N then (g ⟨i, h⟩).1 • u else u) N)
      (proj {y : X | ∀ s ∈ S, s • y = y} u) ^ 2) / (Fintype.card S : ℝ) ^ N ≤ radialNorm u ^ 2 / N := by
  cases N
  · contradiction
  rename_i n
  have : IsIsometricSMul S X := ⟨fun g ↦ isometry_smul X g.1⟩
  have h : 0 ∈ MulAction.fixedPoints S X := fun g ↦ digit_smul_zero g.1
  have hd := dist_proj_le_dist_of_mem (CompleteCAT0Space.closed_geodesic_convex_fixedPoints ⟨0, h⟩) u h
  simpa [average_box_prefix_succ, MulAction.fixedPoints, Subgroup.smul_def] using!
    (orbit_averaged_inductive_mean_bound u n).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ dist_nonneg hd _) (by positivity))

/-- Projections using sufficiently large finite renaming supports approximate the projection onto the full stabilizer fixed set. -/
theorem exists_finite_support_proj_approx {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε)
    (I₀ : Finset RichIndex) :
    ∃ I ⊇ I₀, ∀ I' ⊇ I, dist (proj {y : X | ∀ g : DigitRenamingGroup, renameDigits g Z = Z → Renaming g.1 I' → g • y = y} u)
        (projFixedOverVariable Z u) ≤ ε := open Set in by
  have hc I := closed_geodesic_convex_fixedPoints (X := X) {g | renameDigits g Z = Z ∧ Renaming g.1 I}
  simp only [mem_ofPred_eq, and_imp] at hc
  have ht := tendsto_proj_antitone_iInter hc (fun _ _ h _ hy g hg hr ↦ hy g hg (hr.mono h))
    ⟨0, mem_iInter.2 fun _ g _ _ ↦ digit_smul_zero g⟩ u
  rcases Metric.tendsto_atTop.1 ht ε hε with ⟨N, hN⟩
  refine ⟨N ∪ I₀, subset_union_right, fun J hj ↦ ?_⟩
  unfold projFixedOverVariable
  convert (hN J (union_subset_left hj)).le using 4
  ext
  exact ⟨fun h ↦ mem_iInter.2 fun _ _ hg _ ↦ h _ hg, fun h g hg ↦ mem_iInter.1 h _ _ hg g.2.choose_spec⟩

end G

end Shukta.DigitFiltrations
end
end
end

section
@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {σ : Type} {s : Finset σ} {u v : σ → X}

private theorem smul_box_fold_list (c : ℝ≥0) (l : List X) :
    c • l.foldr (· ⊞₂ ·) 0 = (l.map (c • ·)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp
  | cons x l ih => simp [MetricCone.smul_box_distrib, ih]

@[simp] theorem finset_box_fold_empty (u : σ → X) : finsetBoxFold ∅ u = 0 := by simp [finsetBoxFold]
@[simp] theorem finset_box_fold_singleton (a : σ) (u : σ → X) : finsetBoxFold {a} u = u a := by simp [finsetBoxFold]
theorem finset_box_fold_congr_on (h : ∀ i ∈ s, u i = v i) : finsetBoxFold s u = finsetBoxFold s v := by
  unfold finsetBoxFold
  rw [List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem smul_box_fold_finset (c : ℝ≥0) (s : Finset σ) (u : σ → X) :
    c • finsetBoxFold s u = finsetBoxFold s fun i => c • u i := by
  simp only [finsetBoxFold, smul_box_fold_list, List.map_map]
  rfl
theorem finset_box_fold_eq_zero (h : ∀ i ∈ s, u i = 0) : finsetBoxFold s u = 0 := by
  rw [finset_box_fold_congr_on (v := fun i => (0 : ℝ≥0) • u i) fun i hi => by simp [h i hi], ← smul_box_fold_finset,
    MetricCone.zero_smul_cone_point]

omit [CompleteCAT0Space X] in
theorem eq_of_pairing_eq_on_common_set {P : Set X} {x y : X} (hx : x ∈ P) (hy : y ∈ P) (h : ∀ z ∈ P, conePairing z x = conePairing z y) : x = y := by
  refine dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp ?_)
  linarith [h x hx, h y hy, dist_sq_eq_norm_sq_sub_pairing x y, cone_pairing_self x, cone_pairing_self y, cone_pairing_comm x y]

end Shukta.DigitFiltrations

namespace Shukta.MetricCone.IsFlatSubcone
open DigitFiltrations
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {σ : Type} {s : Finset σ} {u v : σ → X}
  {𝒦 : Set X} (h : IsFlatSubcone 𝒦)
include h

theorem is_box_cone_of_additive_cone : IsBoxCone 𝒦 := ⟨h.zero, h.smul, h.box⟩
theorem finset_box_fold_mem_cone (hu : ∀ i ∈ s, u i ∈ 𝒦) : finsetBoxFold s u ∈ 𝒦 := h.is_box_cone_of_additive_cone.finsetBoxFold hu
theorem additive_cone_of_box_cone_subset {otherCone : Set X} (h' : IsBoxCone otherCone) (sub : otherCone ⊆ 𝒦) : IsFlatSubcone otherCone :=
  ⟨h'.zero, h'.smul, h'.box, fun x hx y hy z hz => h.add x (sub hx) y (sub hy) z (sub hz)⟩
theorem ext {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (e : ∀ z ∈ 𝒦, conePairing z x = conePairing z y) : x = y := eq_of_pairing_eq_on_common_set hx hy e
theorem pairing_finset_box_fold {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    conePairing z (finsetBoxFold s u) = ∑ i ∈ s, conePairing z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [finset_box_fold_insert_of_mem_cone h ha hu, h.add _ (hu a (Finset.mem_insert_self a s)) _ (h.finset_box_fold_mem_cone hs) z hz,
      ih hs, Finset.sum_insert ha]
theorem finset_box_fold_pointwise_box (hu : ∀ i ∈ s, u i ∈ 𝒦) (statusFlagWeight : ∀ i ∈ s, v i ∈ 𝒦) :
    finsetBoxFold s (fun i => u i ⊞₂ v i) = finsetBoxFold s u ⊞₂ finsetBoxFold s v := by
  have hw : ∀ i ∈ s, u i ⊞₂ v i ∈ 𝒦 := fun i hi => h.box _ (hu i hi) _ (statusFlagWeight i hi)
  refine h.ext (h.finset_box_fold_mem_cone hw) (h.box _ (h.finset_box_fold_mem_cone hu) _ (h.finset_box_fold_mem_cone statusFlagWeight)) fun z hz => ?_
  rw [h.pairing_finset_box_fold hz hw, h.add _ (h.finset_box_fold_mem_cone hu) _ (h.finset_box_fold_mem_cone statusFlagWeight) z hz, h.pairing_finset_box_fold hz hu,
    h.pairing_finset_box_fold hz statusFlagWeight, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => h.add _ (hu i hi) _ (statusFlagWeight i hi) z hz
theorem finset_box_fold_eq_of_unique_nonzero {a : σ} (ha : a ∈ s) (hu : u a ∈ 𝒦) (h0 : ∀ i ∈ s, i ≠ a → u i = 0) :
    finsetBoxFold s u = u a := by
  have hu' : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => by
    by_cases hia : i = a
    · rw [hia]; exact hu
    · rw [h0 i hi hia]; exact h.zero
  refine h.ext (h.finset_box_fold_mem_cone hu') hu fun z hz => ?_
  rw [h.pairing_finset_box_fold hz hu']
  exact Finset.sum_eq_single_of_mem a ha fun i hi hSideCondition => by rw [h0 i hi hSideCondition, cone_pairing_zero_right]
theorem finset_box_fold_eq_of_embedding {τ : Type} [Fintype σ] [Fintype τ] (i : τ ↪ σ) (hu : ∀ a, u a ∈ 𝒦)
    (h0 : ∀ a ∉ Set.range i, u a = 0) : finsetBoxFold Finset.univ u = finsetBoxFold Finset.univ (u ∘ i) := by
  refine h.ext (h.finset_box_fold_mem_cone fun a _ => hu a) (h.finset_box_fold_mem_cone fun b _ => hu (i b)) fun z hz => ?_
  rw [h.pairing_finset_box_fold hz fun a _ => hu a, h.pairing_finset_box_fold (u := u ∘ i) hz fun b _ => hu (i b)]
  have hs : ∑ a ∈ Finset.univ.map i, conePairing z (u a) = ∑ a, conePairing z (u a) :=
    Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by
      rw [h0 a (by simpa using ha), cone_pairing_zero_right]
  rw [← hs]
  exact Finset.sum_map _ _ _
theorem box_translate_swap_middle {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  have m := h.box
  refine h.ext (m _ (m _ ha _ hb) _ (m _ hc _ hd)) (m _ (m _ ha _ hc) _ (m _ hb _ hd))
    fun z hz => ?_
  rw [h.add _ (m _ ha _ hb) _ (m _ hc _ hd) z hz, h.add _ (m _ ha _ hc) _ (m _ hb _ hd) z hz,
    h.add _ ha _ hb z hz, h.add _ hc _ hd z hz, h.add _ ha _ hc z hz, h.add _ hb _ hd z hz]
  ring
theorem finset_box_fold_split_two [Fintype σ] [DecidableEq σ] {a b : σ} (hab : a ≠ b) (hu : ∀ i, u i ∈ 𝒦) :
    finsetBoxFold Finset.univ u = (u a ⊞₂ u b) ⊞₂ finsetBoxFold ((Finset.univ.erase a).erase b) u := by
  have hm : ∀ i ∈ (Finset.univ : Finset σ), u i ∈ 𝒦 := fun i _ => hu i
  have hr : ∀ i ∈ (Finset.univ.erase a).erase b, u i ∈ 𝒦 := fun i _ => hu i
  have hab' := h.box _ (hu a) _ (hu b)
  refine h.ext (h.finset_box_fold_mem_cone hm) (h.box _ hab' _ (h.finset_box_fold_mem_cone hr)) fun z hz => ?_
  rw [h.pairing_finset_box_fold hz hm, h.add _ hab' _ (h.finset_box_fold_mem_cone hr) z hz, h.add _ (hu a) _ (hu b) z hz,
    h.pairing_finset_box_fold hz hr, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩)]
  ring

end Shukta.MetricCone.IsFlatSubcone
end
end
end

section
@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {P : Set X} {x y z u u' : X}
  {φ ψ : X → ℝ}

private theorem relation_list_box_fold {σ A : Type} [AddCommMonoid A] {r : X → A → Prop} (zero : r 0 0)
    (add : ∀ x a y b, r x a → r y b → r (x ⊞₂ y) (a + b)) {u : σ → X} {c : σ → A} :
    ∀ l : List σ, (∀ i ∈ l, r (u i) (c i)) → r ((l.map u).foldr (· ⊞₂ ·) 0) (l.map c).sum
  | [], _ => zero
  | a :: l, h => add _ _ _ _ (h a (by simp)) (relation_list_box_fold zero add l fun i hi => h i (by simp [hi]))

/-- A relation compatible with zero and convolution compares a finite convolution with the sum of its corresponding labels. -/
theorem relation_finset_box_fold {σ A : Type} [AddCommMonoid A] {r : X → A → Prop} (zero : r 0 0)
    (add : ∀ x a y b, r x a → r y b → r (x ⊞₂ y) (a + b)) {s : Finset σ} {u : σ → X} {c : σ → A}
    (h : ∀ i ∈ s, r (u i) (c i)) : r (finsetBoxFold s u) (∑ i ∈ s, c i) := by
  simpa only [finsetBoxFold, Finset.sum_map_toList] using
    relation_list_box_fold zero add s.toList fun i hi => h i (Finset.mem_toList.mp hi)

theorem map_uniform_barycenter_of_isometry {Y : Type} [MetricSpace Y] [MetricCone Y] [CompleteCAT0Space Y] {K : Set X} (hK : IsNonemptyClosedGeodesicConvex K)
    {f : X → Y}
    (hf : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) = dist x y) {u : ℕ → X} (hu : ∀ i, u i ∈ K) (N : ℕ) :
    f (localSubspaceOrderHom u N) = localSubspaceOrderHom (fun i => f (u i)) N := by
  have : CompleteCAT0Space K := hK.to_complete_cat0_subtype
  have : Nonempty K := ⟨⟨u 0, hu 0⟩⟩
  have : Nonempty Y := ⟨f (u 0)⟩
  have h0 : ∀ i ∈ Finset.range (N + 1), 0 ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have h1 : ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by simp; field_simp
  have statusFlagWeight := isometry_map_weighted_barycenter _ _ (fun i => (⟨u i, hu i⟩ : K)) h0 h1 isometry_subtype_coe
  have hi : Isometry fun p : K => f p := Isometry.of_dist_eq fun p q => hf p p.2 q q.2
  exact (congrArg f statusFlagWeight.symm).trans (isometry_map_weighted_barycenter _ _ _ h0 h1 hi)

structure IsConvolutionModel (P : Set X) (x : X) (φ : X → ℝ) : Prop where
  mem : x ∈ P
  cone_pairing_eq_joint_moment : ∀ z ∈ P, conePairing z x = φ z
  opposite_pairs : ∃ x' ∈ P, ∀ z ∈ P, conePairing z x' = -φ z

namespace IsConvolutionModel
theorem exists_extension_with_compatible_pair (h : IsConvolutionModel P x φ) : ∃ x', x ⊞₂ x' = 0 ∧ ∀ z ∈ P, MetricCone.FlatLocus x x' z := by
  obtain ⟨x', hx', e'⟩ := h.opposite_pairs
  have h1 := h.cone_pairing_eq_joint_moment x h.mem
  have h2 := e' x h.mem
  refine ⟨x', box_eq_zero_of_eq_norm_pairing_le ((pow_left_inj₀ (radial_norm_nonneg _) (radial_norm_nonneg _) two_ne_zero).mp ?_)
    (by linarith [cone_pairing_self x]), fun z hz => ?_⟩
  · linarith [cone_pairing_self x, cone_pairing_self x', h.cone_pairing_eq_joint_moment x' hx', e' x' hx', cone_pairing_comm x x']
  simp [MetricCone.FlatLocus, h.cone_pairing_eq_joint_moment z hz, e' z hz]

omit [CompleteCAT0Space X] in
theorem congr (h : IsConvolutionModel P x φ) (e : ∀ z ∈ P, φ z = ψ z) : IsConvolutionModel P x ψ :=
  let ⟨x', hx', e'⟩ := h.opposite_pairs
  ⟨h.mem, fun z hz => (h.cone_pairing_eq_joint_moment z hz).trans (e z hz), x', hx', fun z hz => by
    rw [e' z hz, e z hz]⟩

omit [CompleteCAT0Space X] in
theorem eq_of_same_limit_data (h : IsConvolutionModel P x φ) (h' : IsConvolutionModel P y ψ) (e : ∀ z ∈ P, φ z = ψ z) : x = y :=
  eq_of_pairing_eq_on_common_set h.mem h'.mem fun z hz => by rw [h.cone_pairing_eq_joint_moment z hz, h'.cone_pairing_eq_joint_moment z hz, e z hz]

theorem pairing_sum_le_pairing_box (h : IsConvolutionModel P x φ) (hu : u ∈ P) (hz : z ∈ P) :
    conePairing z (u ⊞₂ x) = conePairing z u + conePairing z x :=
  let ⟨_, ho, hp⟩ := h.exists_extension_with_compatible_pair
  (hp u hu).pairing_sum_le_pairing_box ho (hp z hz)

theorem box_assoc_on_compatible_points (h : IsConvolutionModel P x φ) (hu : u ∈ P) (hu' : u' ∈ P) : u ⊞₂ u' ⊞₂ x = u ⊞₂ (u' ⊞₂ x) :=
  let ⟨_, ho, hp⟩ := h.exists_extension_with_compatible_pair
  (hp u hu).box_assoc_on_compatible_points ho (hp u' hu')

theorem barycenter_box_representing_vector (h : IsConvolutionModel P x φ) {v : ℕ → X} (statusFlagWeight : ∀ i, v i ∈ P) (N : ℕ) :
    localSubspaceOrderHom v N ⊞₂ x = localSubspaceOrderHom (fun i => v i ⊞₂ x) N :=
  let ⟨_, ho, hp⟩ := h.exists_extension_with_compatible_pair
  map_uniform_barycenter_of_isometry (closed_geodesic_convex_flat_locus ho) (f := (· ⊞₂ x)) (fun _ ha _ hb => FlatLocus.dist_box_le_sum_dist ho ha hb)
    (fun i => hp _ (statusFlagWeight i)) N

variable (hP : IsBoxCone P)
include hP
theorem inducedConstruction : IsConvolutionModel P 0 fun _ => 0 :=
  ⟨hP.zero, fun z _ => cone_pairing_zero_right z, 0, hP.zero, fun z _ => by simp⟩

theorem smul (h : IsConvolutionModel P x φ) (c : ℝ≥0) : IsConvolutionModel P (c • x) fun z => c * φ z :=
  let ⟨x', hx', e'⟩ := h.opposite_pairs
  ⟨hP.smul c x h.mem, fun z hz => by rw [cone_pairing_smul_right, h.cone_pairing_eq_joint_moment z hz], c • x',
    hP.smul c x' hx', fun z hz => by rw [cone_pairing_smul_right, e' z hz, mul_neg]⟩

theorem box (h : IsConvolutionModel P x φ) (h' : IsConvolutionModel P y ψ) : IsConvolutionModel P (x ⊞₂ y) fun z => φ z + ψ z := by
  obtain ⟨x', hx', e⟩ := h.opposite_pairs
  obtain ⟨y', hy', e'⟩ := h'.opposite_pairs
  have g' : IsConvolutionModel P y' fun z => -ψ z :=
    ⟨hy', e', y, h'.mem, fun z hz => by rw [h'.cone_pairing_eq_joint_moment z hz, neg_neg]⟩
  refine ⟨hP.box x h.mem y h'.mem, fun z hz => ?_, x' ⊞₂ y', hP.box x' hx' y' hy', fun z hz => ?_⟩
  · rw [h'.pairing_sum_le_pairing_box h.mem hz, h.cone_pairing_eq_joint_moment z hz, h'.cone_pairing_eq_joint_moment z hz]
  · rw [g'.pairing_sum_le_pairing_box hx' hz, e z hz, e' z hz, neg_add]

theorem finsetBoxFold {σ : Type} {s : Finset σ} {v : σ → X} {χ : σ → X → ℝ}
    (h : ∀ i ∈ s, IsConvolutionModel P (v i) (χ i)) : IsConvolutionModel P (finsetBoxFold s v) fun z => ∑ i ∈ s, χ i z :=
  (relation_finset_box_fold (r := fun x (φ : X → ℝ) => IsConvolutionModel P x φ) (IsConvolutionModel.inducedConstruction hP)
    (fun _ _ _ _ a b => IsConvolutionModel.box hP a b) h).congr fun z _ => Finset.sum_apply z s χ

theorem realizeFiltration {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, MetricCone.FlatLocus n n' z) (α : ℝ) :
    IsConvolutionModel P (realizeFiltration n n' α) fun z => α * conePairing z n := by
  refine (IsConvolutionModel.box hP (IsConvolutionModel.smul hP (φ := fun z => conePairing z n) ⟨hn, fun _ _ => rfl, n', hn', fun z hz => eq_neg_of_add_eq_zero_right (h z hz)⟩ α.toNNReal)
    (IsConvolutionModel.smul hP (φ := fun z => -conePairing z n) ⟨hn', fun z hz => eq_neg_of_add_eq_zero_right (h z hz), n, hn, fun _ _ => (neg_neg _).symm⟩ (-α).toNNReal)).congr fun z _ => ?_
  simp only [Real.coe_toNNReal']
  linear_combination conePairing z n * max_zero_sub_max_neg_zero_eq_self α

theorem box_interchange_of_pairing_representers (h : IsConvolutionModel P x φ) (h' : IsConvolutionModel P y ψ) (hu : u ∈ P) (hu' : u' ∈ P) :
    (u ⊞₂ x) ⊞₂ (u' ⊞₂ y) = (u ⊞₂ u') ⊞₂ (x ⊞₂ y) := by
  rw [← h'.box_assoc_on_compatible_points (hP.box u hu x h.mem) hu', cone_box_comm (u ⊞₂ x) u', ← h.box_assoc_on_compatible_points hu' hu, cone_box_comm u' u,
    h'.box_assoc_on_compatible_points (hP.box u hu u' hu') h.mem]
end IsConvolutionModel

end Shukta.DigitFiltrations
end
end
end

section
@[expose] public section

open Filter Topology

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations.OrthogonalFiltrationGeometry

open MetricCone CompleteCAT0Space

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X]

section

omit [MetricCone X]

private theorem dist_left_midpoint_eq_half (x y : X) : dist x (mid x y) = dist x y / 2 :=
  (dist_left_geodesic_interpolate x y (t := 1 / 2) ⟨by norm_num, by norm_num⟩).trans (by ring)

theorem midpoint_eq_of_cross_dist_le {a b c d : X} (h₁ : dist c b ≤ dist (mid a b) (mid d c))
    (h₂ : dist a d ≤ dist (mid a b) (mid d c)) : mid a c = mid (mid a b) (mid d c) := by
  have := dist_sq_cat0_midpoint_le (mid a b) (mid d c) (mid a c); have := dist_sq_cat0_midpoint_le a b (mid a c)
  have := dist_sq_cat0_midpoint_le d c (mid a c); have := dist_sq_cat0_midpoint_le a c a; have := dist_sq_cat0_midpoint_le a c c
  have := dist_sq_cat0_midpoint_le a c b; have := dist_sq_cat0_midpoint_le a c d
  have := pow_le_pow_left₀ dist_nonneg h₁ 2; have := pow_le_pow_left₀ dist_nonneg h₂ 2
  simp only [dist_self, dist_comm] at *
  exact dist_eq_zero.mp
    (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) (sq_nonneg _)))

/-- When the crossing-edge distances equal the midpoint distance, the diagonal squared distances bound twice the sum of two squared edge lengths. -/
theorem quad_dist_sq_ge_of_midpoint_eq {a b c d : X} {β : ℝ} (h₀ : dist (mid a b) (mid d c) = β) (h₁ : dist c b = β)
    (h₂ : dist a d = β) : 2 * (dist a b ^ 2 + β ^ 2) ≤ dist a c ^ 2 + dist b d ^ 2 := by
  have hac := midpoint_eq_of_cross_dist_le (h₁.trans h₀.symm).le (h₂.trans h₀.symm).le
  have hm' : dist (mid b a) (mid c d) = β := by rw [cat0_midpoint_comm b a, cat0_midpoint_comm c d]; exact h₀
  have hComparisonUpperBound : mid b d = mid (mid b a) (mid c d) :=
    midpoint_eq_of_cross_dist_le (by rw [hm', dist_comm, h₂]) (by rw [hm', dist_comm, h₁])
  rw [cat0_midpoint_comm b a, cat0_midpoint_comm c d, ← hac] at hComparisonUpperBound
  have h := dist_sq_cat0_midpoint_le a b (mid (mid a b) (mid d c))
  rw [dist_comm _ (mid a b), dist_comm _ a, dist_comm _ b, dist_left_midpoint_eq_half, h₀, ← hac,
    dist_left_midpoint_eq_half, ← hComparisonUpperBound, dist_left_midpoint_eq_half] at h
  nlinarith

end

theorem mid_box_eq_of_pairing_additive {V u u' : X} (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') :
    mid (u ⊞₂ V) (u' ⊞₂ V) = mid u u' ⊞₂ V := by
  have hl := dist_box_le_sum_dist u V (mid u u') V; have hr := dist_box_le_sum_dist (mid u u') V u' V
  rw [dist_self, add_zero] at hl hr
  refine (eq_geodesic_interpolate_of_dist_le (t := 1 / 2) ⟨by norm_num, by norm_num⟩ ?_ ?_).symm <;>
    rw [dist_convolution_eq_of_pairing_add h] <;>
    linarith [dist_left_midpoint_eq_half u u', cat0_midpoint_comm u' u ▸ dist_left_midpoint_eq_half u' u, dist_comm (mid u u') u',
      dist_comm u u']

theorem pairing_box_translate_expand (x y x' y' : X) :
    conePairing x x' + conePairing x y' + (conePairing y x' + conePairing y y') ≤ conePairing (x ⊞₂ y) (x' ⊞₂ y') := by
  linarith [pairing_sum_le_pairing_box (x ⊞₂ y) x' y', pairing_sum_le_pairing_box x' x y, pairing_sum_le_pairing_box y' x y, cone_pairing_comm x x', cone_pairing_comm y x',
    cone_pairing_comm (x ⊞₂ y) x', cone_pairing_comm x y', cone_pairing_comm y y', cone_pairing_comm (x ⊞₂ y) y']

section Prod

variable {𝒦 otherCone : Set X} (hCone : IsBoxCone 𝒦) (hOtherCone : IsBoxCone otherCone) (h : ∀ x ∈ 𝒦, ∀ y ∈ otherCone, conePairing x y = 0)

include h

theorem norm_sq_conv_eq_twice_of_orthogonal {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ otherCone) :
    radialNorm (x ⊞₂ y) ^ 2 = radialNorm x ^ 2 + radialNorm y ^ 2 := by
  linarith [radial_norm_sq_box x y, h x hx y hy]

theorem dist_sq_box_le_of_orthogonal_cones {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ otherCone) (hy' : y' ∈ otherCone) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 ≤ dist x x' ^ 2 + dist y y' ^ 2 := by
  linarith [pairing_box_translate_expand x y x' y', h x hx y' hy', cone_pairing_comm y x', h x' hx' y hy,
    dist_sq_eq_norm_sq_sub_pairing (x ⊞₂ y) (x' ⊞₂ y'), dist_sq_eq_norm_sq_sub_pairing x x', dist_sq_eq_norm_sq_sub_pairing y y',
    norm_sq_conv_eq_twice_of_orthogonal h hx hy, norm_sq_conv_eq_twice_of_orthogonal h hx' hy']

include hOtherCone in
theorem dist_box_left_eq_of_orthogonal_cones {x y y' : X} (hx : x ∈ 𝒦) (hy : y ∈ otherCone) (hy' : y' ∈ otherCone) :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' := by
  rw [cone_box_comm x y, cone_box_comm x y']
  apply dist_convolution_eq_of_pairing_add
  rw [h x hx _ (hOtherCone.box y hy y' hy'), h x hx y hy, h x hx y' hy', add_zero]

include hCone hOtherCone

theorem dist_sq_box_eq_of_orthogonal_cones {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ otherCone) (hy' : y' ∈ otherCone) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have ho : ∀ v ∈ otherCone, ∀ u ∈ 𝒦, conePairing v u = 0 := fun v statusFlagWeight u hu => (cone_pairing_comm v u).trans (h u hu v statusFlagWeight)
  have hmid : ∀ v ∈ otherCone, mid (x ⊞₂ v) (x' ⊞₂ v) = mid x x' ⊞₂ v := fun v statusFlagWeight =>
    mid_box_eq_of_pairing_additive (by rw [ho v statusFlagWeight _ (hCone.box x hx x' hx'), ho v statusFlagWeight x hx, ho v statusFlagWeight x' hx', add_zero])
  have hMidpointCalculation : mid x x' ∈ 𝒦 := by rw [mid_eq_half_smul_box]; exact hCone.smul _ _ (hCone.box x hx x' hx')
  have hsum :=
    quad_dist_sq_ge_of_midpoint_eq (by rw [hmid y hy, hmid y' hy']; exact dist_box_left_eq_of_orthogonal_cones hOtherCone h hMidpointCalculation hy hy')
    (by rw [dist_box_left_eq_of_orthogonal_cones hOtherCone h hx' hy' hy, dist_comm]) (dist_box_left_eq_of_orthogonal_cones hOtherCone h hx hy hy')
  rw [show dist (x ⊞₂ y) (x' ⊞₂ y) = dist x x' by
    rw [cone_box_comm x, cone_box_comm x']; exact dist_box_left_eq_of_orthogonal_cones hCone ho hy hx hx'] at hsum
  linarith [dist_sq_box_le_of_orthogonal_cones h hx hx' hy hy', dist_comm x' x ▸ dist_sq_box_le_of_orthogonal_cones h hx' hx hy hy']

theorem pairing_box_eq_of_orthogonal_cones {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ otherCone) (hy' : y' ∈ otherCone) :
    conePairing (x ⊞₂ y) (x' ⊞₂ y') = conePairing x x' + conePairing y y' := by
  simp only [conePairing]
  linarith [dist_sq_box_eq_of_orthogonal_cones hCone hOtherCone h hx hx' hy hy', norm_sq_conv_eq_twice_of_orthogonal h hx hy,
    norm_sq_conv_eq_twice_of_orthogonal h hx' hy']

theorem box_interchange_of_orthogonal_cones {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ otherCone) (hy' : y' ∈ otherCone) :
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  refine dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm ?_ (sq_nonneg _)))
  linarith [radial_norm_sq_box (x ⊞₂ y) (x' ⊞₂ y'), norm_sq_conv_eq_twice_of_orthogonal h hx hy,
    norm_sq_conv_eq_twice_of_orthogonal h hx' hy', pairing_box_eq_of_orthogonal_cones hCone hOtherCone h hx hx' hy hy', radial_norm_sq_box x x', radial_norm_sq_box y y',
    norm_sq_conv_eq_twice_of_orthogonal h (hCone.box x hx x' hx') (hOtherCone.box y hy y' hy'),
    pairing_box_translate_expand (x ⊞₂ y) (x' ⊞₂ y') (x ⊞₂ x') (y ⊞₂ y'),
    conePairing.eq_1 ((x ⊞₂ y) ⊞₂ (x' ⊞₂ y')) ((x ⊞₂ x') ⊞₂ (y ⊞₂ y')), h x hx y hy, h x hx y' hy',
    h x' hx' y hy, h x' hx' y' hy', cone_pairing_comm y x, cone_pairing_comm y' x, cone_pairing_comm y x', cone_pairing_comm y' x',
    cone_pairing_comm x' x, cone_pairing_comm y' y, pairing_box_translate_expand x y x x', pairing_box_translate_expand x y y y', pairing_box_translate_expand x' y' x x',
    pairing_box_translate_expand x' y' y y', cone_pairing_self x, cone_pairing_self y, cone_pairing_self x', cone_pairing_self y']

end Prod

end Shukta.DigitFiltrations.OrthogonalFiltrationGeometry
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory Set

noncomputable section

namespace Shukta.DigitFiltrations.OrthogonalFiltrationGeometry

open MetricCone ValuedFiltration

variable {L : Type*} [NormalizedCompleteValuedLattice L] {n n' x y : ValuedFiltration L}

theorem inf_law_eq_map_min (x y : ValuedFiltration L) : (x ⊓ y).slopeMeasure = (jointSlopeMeasure x y).map fun p => min p.1 p.2 := by
  refine slope_measure_eq_of_real_Ici _ fun a => ?_
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici,
    show (fun p : ℝ × ℝ => min p.1 p.2) ⁻¹' Ici a = Ici a ×ˢ Ici a by
      ext; simp only [mem_preimage, mem_prod, mem_Ici, le_min_iff], joint_slope_real_Ici_prod_Ici]; rfl
/-- Integrates the positive part of a shifted slope gap as the difference of a mean and the mean of a shifted meet. -/
theorem integral_pos_gap_eq_mean_sub_inf (x y : ValuedFiltration L) (r : ℝ) :
    ∫ p, max (p.2 - p.1 - r) 0 ∂jointSlopeMeasure x y = y.slopeMoment - (x.translateLevels r ⊓ y).slopeMoment := by
  have h2 : Integrable (fun p : ℝ × ℝ => p.2) (jointSlopeMeasure x y) :=
    (memLp_snd_joint_slope_measure x y).integrable one_le_two
  rw [ValuedFiltration.slopeMoment, ValuedFiltration.slopeMoment, inf_law_eq_map_min, joint_slope_measure_translate_left, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), ← joint_slope_snd_map_eq_slope_measure x y,
    integral_map measurable_snd.aemeasurable (by fun_prop),
    ← integral_sub h2 (g := fun p : ℝ × ℝ => min (p.1 + r) p.2)
      ((((memLp_fst_joint_slope_measure x y).integrable one_le_two).add (integrable_const r)).inf h2)]
  congr 1 with p; rw [min_def, max_def]; split_ifs <;> linarith
theorem mean_inf_box_common_summand (h : IsOppositeFiltration n n') (hx : IsSplitAlongFiltration n n' x) (hy : IsSplitAlongFiltration n n' y) :
    ((x ⊞₂ n) ⊓ (y ⊞₂ n)).slopeMoment = (x ⊓ y).slopeMoment + n.slopeMoment := by
  have e1 := slope_moment_mono (le_inf (filtration_box_mono inf_le_left le_rfl) (filtration_box_mono inf_le_right le_rfl) :
    (x ⊓ y) ⊞₂ n ≤ (x ⊞₂ n) ⊓ (y ⊞₂ n))
  have e2 := slope_moment_mono (le_inf
    (by simpa [h.box_box_opposite_cancel hx] using filtration_box_mono (inf_le_left : _ ≤ x ⊞₂ n) (le_refl n'))
    (by simpa [h.box_box_opposite_cancel hy] using filtration_box_mono (inf_le_right : _ ≤ y ⊞₂ n) (le_refl n')) :
    ((x ⊞₂ n) ⊓ (y ⊞₂ n)) ⊞₂ n' ≤ x ⊓ y)
  rw [slope_moment_box_add] at e1 e2; linarith [h.slopeMoment]
theorem splitting_compatible_translate (hx : IsSplitAlongFiltration n n' x) (r : ℝ) : IsSplitAlongFiltration n n' (x.translateLevels r) :=
  fun a => hx (a - r)
theorem gap_law_box_common_summand (h : IsOppositeFiltration n n') (hx : IsSplitAlongFiltration n n' x) (hy : IsSplitAlongFiltration n n' y) :
    ((jointSlopeMeasure (x ⊞₂ n) (y ⊞₂ n)).map fun q => q.1 - q.2) = (jointSlopeMeasure x y).map fun q => q.1 - q.2 := by
  rw [joint_slope_measure_swap (y ⊞₂ n), joint_slope_measure_swap y, Measure.map_map (by fun_prop) measurable_swap,
    Measure.map_map (by fun_prop) measurable_swap]
  simp only [Function.comp_def, Prod.fst_swap, Prod.snd_swap]
  have int (u v : ValuedFiltration L) : Integrable id ((jointSlopeMeasure u v).map fun q => q.2 - q.1) :=
    (integrable_map_measure (by fun_prop) (by fun_prop)).2
      (((memLp_snd_joint_slope_measure u v).integrable one_le_two).sub ((memLp_fst_joint_slope_measure u v).integrable one_le_two))
  refine SlopeExcessIntegrals.measure_eq_of_excess_integral_eq (int _ _) (int _ _) fun r => ?_
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
    integral_pos_gap_eq_mean_sub_inf, integral_pos_gap_eq_mean_sub_inf, ← translate_levels_box, mean_inf_box_common_summand h (splitting_compatible_translate hy r) hx,
    slope_moment_box_add]; ring

end Shukta.DigitFiltrations.OrthogonalFiltrationGeometry
end
end
end

section
@[expose] public section

open Filter Topology

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations.OrthogonalFiltrationGeometry

open MetricCone RankedSubspaceSystem SubspaceSystem SubspaceSystem.Sub

variable {K : Type} [Field K] {M N : RankedSubspaceSystem.{0} K} {ι : Type} [Fintype ι] {a b : M.F}

def OppositeStepProjectors (a b : M.F) (S : M.Sub ι) : Prop :=
  ∀ e : M.toSubspaceSystem.admissibleEndomorphismAlgebra, (∀ U, ValuedFiltration.IsSplitElement a b U → U.endomorphismImage e ≤ U) → S.endomorphismImage e ≤ S

theorem bot_invariant_under_split_idempotents : OppositeStepProjectors a b (⊥ : M.Sub ι) := fun e _ => by rw [endomorphism_image_bot]

theorem restricted_subspace_inf_of_idempotent {c c' : M.Sub Unit} (h : c' ≤ c) {e : M.toSubspaceSystem.admissibleEndomorphismAlgebra} (he : e * e = e)
    (image : endomorphismImage e ⊤ = c') {S T : M.Sub ι} (hS : S.endomorphismImage e ≤ S) (hT : T.endomorphismImage e ≤ T) :
    unitSubquotientProjection h ι S ⊓ unitSubquotientProjection h ι T = unitSubquotientProjection h ι (S ⊓ T) := by
  have hE : (⊤ : M.Sub ι).endomorphismImage e = c'.pow ι := by rw [← subspace_coordinate_power_top, Sub.endomorphism_image_pow, image]
  have fix : ∀ x : ι → M.W, x ∈ (c'.pow ι).1 → (fun i => e.1 (x i)) = x := fun x hx =>
    funext ((mem_idempotent_image_iff_fixed he).1 (hE ▸ hx))
  have hIdempotentImageInPower : ∀ x : ι → M.W, (fun i => e.1 (x i)) ∈ (c'.pow ι).1 := fun x => hE ▸ ⟨x, trivial, rfl⟩
  have part : ∀ X : M.Sub ι, X.endomorphismImage e ≤ X → ∀ z : ι → M.W, z ∈ (X ⊓ c.pow ι ⊔ c'.pow ι).1 →
      (z - fun i => e.1 (z i)) ∈ (X ⊓ c.pow ι).1 := by
    intro X hX z hz
    obtain ⟨s, hs, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
    have hCosetSummability : ((s + b) - fun i => e.1 ((s + b) i)) = s - fun i => e.1 (s i) := funext fun i => by
      have hi := congrFun (fix b hb) i
      simp only [Pi.add_apply, Pi.sub_apply, map_add] at hi ⊢; rw [hi]; abel
    rw [hCosetSummability]
    exact Submodule.sub_mem _ hs ⟨hX ⟨s, hs.1, rfl⟩, subspace_coordinate_power_mono h (hIdempotentImageInPower s)⟩
  have norm : ∀ X : M.Sub ι, unitSubquotientProjection h ι X = unitSubquotientProjection h ι (X ⊓ c.pow ι ⊔ c'.pow ι) := fun X =>
    le_antisymm ((unit_projection_le_iff_inf_le_sup h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right)))
      ((unit_projection_le_iff_inf_le_sup h).2 inf_le_left)
  refine le_antisymm ?_ (le_inf ((unitSubquotientProjection h ι).monotone inf_le_left)
      ((unitSubquotientProjection h ι).monotone inf_le_right))
  rw [norm S, norm T, ← unit_projection_inf_of_lower_le h le_sup_right, unit_projection_le_iff_inf_le_sup]
  intro z hz
  have h1 := part S hS z hz.1.1
  rw [← sub_add_cancel z fun i => e.1 (z i)]
  exact Submodule.add_mem_sup ⟨⟨h1.1, (part T hT z hz.1.2).1⟩, h1.2⟩ (hIdempotentImageInPower z)

theorem rank_graded_inf_eq_sum_quotients (h : ValuedFiltration.IsOppositeFiltration a b) (C : M.FiniteSubspaceChain)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ t, C.c j = a.step t)
    {S T : M.Sub ι} (hS : OppositeStepProjectors a b S) (hT : OppositeStepProjectors a b T) : subspaceRank (C.associatedGradedSubspace ι S ⊓ C.associatedGradedSubspace ι T) =
        subspaceRank (S ⊓ T) := by
  have gradedSlice : ∀ j : Fin C.n, unitSubquotientProjection (C.successor_step_le_bound j) ι S ⊓ unitSubquotientProjection (C.successor_step_le_bound j) ι T =
      unitSubquotientProjection (C.successor_step_le_bound j) ι (S ⊓ T) := fun j => by
    rcases hC j.succ with e | e | ⟨t, e⟩
    · exact restricted_subspace_inf_of_idempotent _ (mul_one 1) (by rw [Sub.endomorphism_image_one, e]) (Sub.endomorphism_image_one S).le
        (Sub.endomorphism_image_one T).le
    · exact restricted_subspace_inf_of_idempotent _ (mul_zero 0) (by rw [Sub.endomorphism_image_zero, e])
        ((Sub.endomorphism_image_zero S).trans_le bot_le) ((Sub.endomorphism_image_zero T).trans_le bot_le)
    · obtain ⟨f, hf, hA, hB⟩ := exists_idempotent_of_isCompl (h.isCompl_step_sup_opposite_strict t)
      have hf' U (hU : ValuedFiltration.IsSplitElement a b U) := (endomorphism_stable_iff_idempotent_split hf U).2 (hA ▸ hB ▸ h.parallel_subspace_eq_inf_sup hU t)
      exact restricted_subspace_inf_of_idempotent _ hf (hA.trans e.symm) (hS f hf') (hT f hf')
  have := C.rank_graded_inf_eq_sum_quotients (S ⊓ T) (S ⊓ T)
  simp only [inf_idem] at this
  rw [C.rank_graded_inf_eq_sum_quotients, Finset.sum_congr rfl fun j _ => by rw [gradedSlice j], ← this]
  exact C.inducedRankedMorphism.preserves_subspace_rank ι (S ⊓ T)

/-- A filtration admits a refinement whose transport preserves joins of subspaces invariant under the relevant splitting idempotents. -/
theorem exists_refinement_preserving_stable_joins (a : M.F) :
    ∃ (N : RankedSubspaceSystem.{0} K) (d : RankPreservingSubspaceMorphism M N) (a' : N.F), IsAsymptoticFiltrationModel d a a' ∧
    ∀ b, ValuedFiltration.IsOppositeFiltration a b → ∀ (ι : Type) [Fintype ι] (S T : M.Sub ι), OppositeStepProjectors a b S → OppositeStepProjectors a b T →
      d.gradedTarget ι (S ⊔ T) = d.gradedTarget ι S ⊔ d.gradedTarget ι T := by
  obtain ⟨C, 𝒰, N, U, a', -, hC, -, gradedTarget, -⟩ := exists_chain_ultraproduct_model M a
      (SubspaceSystemAction.triv Unit M) fun _ => rfl
  refine ⟨N, _, a', gradedTarget, fun b h ι _ S T hS hT => ?_⟩
  rw [U.ultraproduct_morphism_subspace_app, U.ultraproduct_morphism_subspace_app, U.ultraproduct_morphism_subspace_app, ← U.ultraproduct_class_sup]
  congr 1; funext i
  show (C i).associatedGradedSubspace ι (S ⊔ T) = (C i).associatedGradedSubspace ι S ⊔ (C i).associatedGradedSubspace ι T
  have l := fun X => (C i).inducedRankedMorphism.preserves_subspace_rank ι X
  refine (eq_of_le_of_rank_ge (sup_le ((C i).associatedGradedSubspace ι |>.mono le_sup_left)
    ((C i).associatedGradedSubspace ι |>.mono le_sup_right)) ?_).symm
  have := subspace_rank_modular ((C i).associatedGradedSubspace ι S) ((C i).associatedGradedSubspace ι T); have := subspace_rank_modular S T
  have := l (S ⊔ T); have := l S; have := l T; have := rank_graded_inf_eq_sum_quotients h (C i) (hC i) hS hT
  change subspaceRank ((C i).associatedGradedSubspace ι (S ⊔ T)) ≤ _
  simp only [FiniteSubspaceChain.inducedRankedMorphism] at *
  linarith

theorem rank_line_subspace_of_ne_zero {v : ι → K} (statusFlagWeight : v ≠ 0) (U : M.Sub Unit) : subspaceRank (M := M) (U.localFiltrationBoxDefect v) = subspaceRank U := by
  refine rank_matrix_map_of_trivial_kernel (bot_unique fun x hx => ?_) U
  obtain ⟨i, hi⟩ := Function.ne_iff.1 statusFlagWeight
  have h := congrFun (show generated_subspace_action M.W _ x = 0 from hx) i
  simp [generated_subspace_action_apply] at h; show x = 0; funext u; exact h.resolve_left hi

theorem transport_line_subspace_commutes (d : RankPreservingSubspaceMorphism M N) (v : ι → K) (U : M.Sub Unit) : d.gradedTarget ι (U.localFiltrationBoxDefect v) =
    (d.gradedTarget Unit U).localFiltrationBoxDefect v := by
  by_cases statusFlagWeight : v = 0
  · have h0 : ∀ {P : RankedSubspaceSystem.{0} K} (W : P.Sub Unit), W.localFiltrationBoxDefect v = ⊥ := fun W => bot_unique fun x hx => by
      obtain ⟨w, -, rfl⟩ := mem_subspace_vector_image.1 hx; show _ = 0; funext i; simp [statusFlagWeight]
    rw [h0, h0, d.morphism_image_bot]
  exact (eq_of_le_of_rank_ge (d.map_le _ U)
      ((le_of_eq (by rw [← localFiltrationBoxDefect, ← localFiltrationBoxDefect, rank_line_subspace_of_ne_zero statusFlagWeight, d.preserves_subspace_rank, d.preserves_subspace_rank, rank_line_subspace_of_ne_zero statusFlagWeight])))).symm

section Sum

variable {d : RankPreservingSubspaceMorphism M N}
  (sup : ∀ S T : M.Sub ι, OppositeStepProjectors a b S → OppositeStepProjectors a b T → d.gradedTarget ι (S ⊔ T) = d.gradedTarget ι S ⊔ d.gradedTarget ι T)

include sup

/-- Finite joins of compatible line subspaces are stable under the splitting idempotents and are preserved by the transport. -/
theorem transport_iSup_of_compatible_lines {κ : Type} (s : Finset κ) (v : κ → ι → K) {U : κ → M.Sub Unit}
    (hU : ∀ i, ValuedFiltration.IsSplitElement a b (U i)) :
    OppositeStepProjectors a b (s.sup fun i => (U i).localFiltrationBoxDefect (v i)) ∧
      d.gradedTarget ι (s.sup fun i => (U i).localFiltrationBoxDefect (v i)) = s.sup fun i =>
          ((d.gradedTarget Unit (U i)).localFiltrationBoxDefect (v i) : N.Sub ι) := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨bot_invariant_under_split_idempotents, d.morphism_image_bot⟩
    | insert j s hj ih =>
      rw [Finset.sup_insert, Finset.sup_insert]
      have hl : OppositeStepProjectors a b ((U j).localFiltrationBoxDefect (v j)) := fun e he => by
        rw [SubspaceSystem.Sub.localFiltrationBoxDefect, Sub.endomorphism_image_matrix_map_comm]; exact subspace_map_mono _ (he _ (hU j))
      exact ⟨fun e he => by rw [endomorphism_image_sup]; exact sup_le_sup (hl e he) (ih.1 e he), by rw [sup _ _ hl ih.1, ih.2, transport_line_subspace_commutes]⟩

end Sum

section ArithmeticShuktaCompletion

variable {d : RankPreservingSubspaceMorphism M N} {a' : N.F} (gradedTarget : IsAsymptoticFiltrationModel d a a') (h : ValuedFiltration.IsOppositeFiltration a b)

include gradedTarget h

theorem transport_opposite_eq_target : d.actOnFiltration2 b = a' := by
  have h' := d.opposite_morphism_of_dist_eq h (gradedTarget.model_dist_eq_of_pairing_add (by
    rw [show a ⊞₂ b = 0 from h, cone_pairing_zero_right, h.pairing_opposite_eq_neg (ValuedFiltration.IsOppositeFiltration.is_split_along_opposite_left h)]; ring))
  exact gradedTarget.opposite_pairs.box_cancel_opposite_translation (gradedTarget.pairwise_split b) gradedTarget.opposite_pairs.is_split_along_opposite_right (Eq.trans h'.symm (Eq.symm gradedTarget.opposite_pairs.symm))

theorem transport_box_opposite_filtration {y : M.F} (hy : ValuedFiltration.IsSplitAlongFiltration a b y) : d.actOnFiltration2 (y ⊞₂ b) = d.actOnFiltration2 y ⊞₂ a' := by
  rw [d.filtration_action_convolution (by rw [transport_opposite_eq_target gradedTarget h, gradedTarget.opposite_pairs.pairing_opposite_eq_neg (gradedTarget.pairwise_split y), gradedTarget.cone_pairing_eq_joint_moment, h.pairing_opposite_eq_neg hy]),
    transport_opposite_eq_target gradedTarget h]

end ArithmeticShuktaCompletion

theorem rank_comparison_of_common_split {a b b' : M.F} (h : ValuedFiltration.IsOppositeFiltration a b) (h' : ValuedFiltration.IsOppositeFiltration a b')
    {ρ κ κ' : Type} [Fintype ρ] [Fintype κ]
    [Fintype κ'] (x : κ → M.F) (y : κ' → M.F) (hx : ∀ i, ValuedFiltration.IsSplitAlongFiltration a b (x i) ∧ ValuedFiltration.IsSplitAlongFiltration a b' (x i))
    (hy : ∀ k, ValuedFiltration.IsSplitAlongFiltration a b (y k) ∧ ValuedFiltration.IsSplitAlongFiltration a b' (y k)) (v : κ → ρ → K) (v' : κ' → ρ → K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    subspaceRank (M := M) ((⨆ i, localFiltrationBoxDefect (v i) ((x i).step (α i))) ⊔ (⨆ k, localFiltrationBoxDefect (v' k) ((y k ⊞₂ b).step (β k)))) =
    subspaceRank (M := M) ((⨆ i, localFiltrationBoxDefect (v i) ((x i).step (α i))) ⊔
             (⨆ k, localFiltrationBoxDefect (v' k) ((y k ⊞₂ b').step (β k)))) := by
  obtain ⟨N, d, a', gradedTarget, sup⟩ := exists_refinement_preserving_stable_joins a
  have side : ∀ c, ValuedFiltration.IsOppositeFiltration a c → (∀ i, ValuedFiltration.IsSplitAlongFiltration a c (x i)) → (∀ k, ValuedFiltration.IsSplitAlongFiltration a c (y k)) →
      subspaceRank (M := M) ((⨆ i, localFiltrationBoxDefect (v i) ((x i).step (α i))) ⊔
               (⨆ k, localFiltrationBoxDefect (v' k) ((y k ⊞₂ c).step (β k)))) =
      subspaceRank (M := N) ((⨆ i, localFiltrationBoxDefect (v i) ((d.actOnFiltration2 (x i)).step (α i))) ⊔
        (⨆ k, localFiltrationBoxDefect (v' k) ((d.actOnFiltration2 (y k) ⊞₂ a').step (β k)))) := by
    intro c hc hxc hyc
    have hX := transport_iSup_of_compatible_lines (sup c hc ρ) .univ v (U := fun i => (x i).step (α i)) fun i => hxc i _
    have hY := transport_iSup_of_compatible_lines (sup c hc ρ) .univ v' (U := fun k => (y k ⊞₂ c).step (β k))
      fun k => hc.is_split_along_box (hyc k) hc.is_split_along_opposite_right _
    simp only [Finset.sup_univ_eq_iSup] at hX hY
    rw [← d.preserves_subspace_rank, sup c hc ρ _ _ hX.1 hY.1, hX.2, hY.2]
    congr 2; exact iSup_congr fun k => by rw [← transport_box_opposite_filtration gradedTarget hc (hyc k), RankPreservingSubspaceMorphism.filtration_action_step2]
  rw [side b h (fun i => (hx i).1) (fun k => (hy k).1), side b' h' (fun i => (hx i).2)
      (fun k => (hy k).2)]

end Shukta.DigitFiltrations.OrthogonalFiltrationGeometry
end
end
end
end
