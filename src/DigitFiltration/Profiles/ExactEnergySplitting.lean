module

public import DigitFiltration.Profiles.RoundingEnergy
public import DigitFiltration.Projective.PlaneNormLimits
import Filtration.Valued.StepComparisons
public import DigitFiltration.Projective.FlatConfigurationOrder
public import DigitFiltration.Projective.StarNormBounds

/-! Bounds centered profile pairings using frame orthogonality and proves exact orthogonal splitting when the projective energy defect vanishes. -/

section
@[expose] public section

open Filter Topology MeasureTheory Set NNReal
noncomputable section
namespace Shukta.DigitFiltrations.ProfilePairingBounds
open MetricCone ConfigurationSpectrum BoundedMeasurableProfile
  ProfileRepresentation ProjectiveDigitRealization HasUniformPairingBound

section GradedFiltrationAssembly
variable {p : ℕ}
open Classical in
theorem measurable_bdd_piecewise_profile {A : Set ℝ} (hA : MeasurableSet A) (γ δ : BoundedMeasurableProfile (p := p)) :
    Measurable (A.piecewise γ.1 δ.1) ∧ BddAbove (A.piecewise γ.1 δ.1 '' Ico 1 p) := by
  refine' ⟨_, (γ.2.2.union δ.2.2).mono _⟩
  all_goals grind [piecewise, Measurable.piecewise]

def spliceConfig {A : Set ℝ} (hA : MeasurableSet A) (γ δ : BoundedMeasurableProfile (p := p)) : BoundedMeasurableProfile (p := p) :=
  ⟨_, measurable_bdd_piecewise_profile hA γ δ⟩



theorem unit_smul_apply (t : ℝ≥0) (γ : BoundedMeasurableProfile (p := p)) (μ) : (γ.smul t).1 μ = t * γ.1 μ := rfl

theorem profile_pointwise_comparison (γ δ : BoundedMeasurableProfile (p := p)) (μ) : (γ.subNonnegativeProfile δ).1 μ = γ.1 μ - δ.1 μ := rfl

theorem profileQuantile_bounded_on_Ioc (γ : BoundedMeasurableProfile (p := p)) : ∃ R : ℝ≥0, ∀ μ ∈ Ico (1 : ℝ) p, γ.1 μ ≤ R :=
  γ.2.2.imp fun _ ↦ forall_mem_image.mp

theorem profile_measurable (γ : BoundedMeasurableProfile (p := p)) : Measurable fun μ => (γ.1 μ : ℝ) := γ.2.1.coe_nnreal_real

end GradedFiltrationAssembly

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {X : ProjectiveDigitRealization a} (B : ProfileRepresentation X)

theorem profile_measure_ae_mem_Ico : ∀ᵐ μ ∂B.m, μ ∈ Ico (1 : ℝ) p := ae_mem_fundamental_interval B

theorem uniform_pairing_bound_of_profile_sum {firstSummandProfile ψ₁ ψ : BoundedMeasurableProfile (p := p)}
    (h : ∀ μ ∈ Ico (1 : ℝ) p, ψ.1 μ = firstSummandProfile.1 μ + ψ₁.1 μ) :
    IsRealizationBox (B.filtrationEntropyProfile firstSummandProfile) (B.filtrationEntropyProfile ψ₁) (B.filtrationEntropyProfile ψ) :=
  is_profile_sum_of_eq_add_on B h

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
  · filter_upwards [profile_measure_ae_mem_Ico B]
    grind [indicator, sq_le_sq, sq_nonpos_iff]
  filter_upwards
  intros
  all_goals positivity

theorem pairing_bound_on_measurable_piece {A : Set ℝ} (hA : MeasurableSet A) (c : BoundedMeasurableProfile (p := p)) :
    radialNorm ((B.filtrationEntropyProfile (spliceConfig hA (c.smul p) c)).f 0) ^ 2 + p * radialNorm ((B.filtrationEntropyProfile c).f 0) ^ 2 =
      (p + 1) * basisVectorPairing (B.filtrationEntropyProfile (spliceConfig hA (c.smul p) c)) (B.filtrationEntropyProfile c) := by
  simp [← configuration_pairing_self, cone_pairing_eq_joint_moment B, ← integral_const_mul,
    ← integral_add (integrable_slope_product B _ _) ((integrable_slope_product B _ _).const_mul _)]
  congr
  unfold spliceConfig piecewise
  simp [unit_smul_apply, apply_ite toReal]
  grind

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
  intro σ
  unfold centeredProfilePairing profilePairingBudget
  linarith [pairing_bound_on_measurable_piece B hA c,
    hz.line_norm_sq_le_sum_sq_sub_pairings hM σ
      (image_is_flat_of_geometric_profile hM B (spliceConfig hA (smul p c) c) fun x hx ↦ by
        unfold spliceConfig piecewise
        dsimp [unit_smul_apply]
        split
        · rcases hc x hx with h | ⟨n, hn⟩
          · grind
          · right
            use n + 1
            push_cast
            grind [zpow_add_one₀]
        exact hc x hx)]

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
      (uniform_pairing_bound_of_profile_sum B fun x hx ↦ (tsub_add_cancel_of_le _).symm)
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
theorem uniform_pairing_bound_of_profile_le {firstSummandProfile : BoundedMeasurableProfile (p := p)} (h : ∀ᵐ μ ∂B.m, c.1 μ < firstSummandProfile.1 μ ∧ firstSummandProfile.1 μ < p * c.1 μ) :
    Tendsto (fun ε : ℝ => √(B.m.real {μ | (firstSummandProfile.1 μ : ℝ) ≤ c.1 μ + ε ∨ (p * c.1 μ : ℝ) ≤ firstSummandProfile.1 μ + ε}))
      (𝓝[>] 0) (𝓝 0) := by
  have := fin B
  rw [← Real.sqrt_zero]
  apply Tendsto.sqrt
  erw [ENNReal.tendsto_toReal_zero_iff, ← OuterMeasureClass.measure_empty B.m]
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ .empty
  · have := @profile_measurable
    simp
    fun_prop
  apply h.mono
  intros
  rify at *
  apply eventually_nhdsWithin_of_eventually_nhds
  simp [← lt_sub_iff_add_lt', eventually_and]
  constructor
  all_goals
    apply eventually_lt_nhds
    linarith

theorem centered_pairing_bound_of_restriction {firstSummandProfile : BoundedMeasurableProfile (p := p)}
    (h₀ : ∀ μ ∈ Ico (1 : ℝ) p, c.1 μ ≤ firstSummandProfile.1 μ ∧ firstSummandProfile.1 μ ≤ p * c.1 μ)
    (h : ∀ᵐ μ ∂B.m, c.1 μ < firstSummandProfile.1 μ ∧ firstSummandProfile.1 μ < p * c.1 μ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ ψ : BoundedMeasurableProfile (p := p), (∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - firstSummandProfile.1 μ| ≤ ε) →
      HasUniformPairingBound B z c ψ (profilePairingBudget B z c + η * ε) := by
  filter_upwards [((uniform_pairing_bound_of_profile_le h).const_smul_zero (nonexpansive B z c)).eventually_lt_const hη,
    self_mem_nhdsWithin] with ε hl he ψ k σ
  grw [← hl, smul_eq_mul, mul_right_comm, mul_assoc]
  -- Splice on the exceptional set from the measure estimate.
  refine' ultralimit_of_tendsto_dist_zero
    (uniform_pairing_bound_of_grid_profile hM hz hc (ψ := spliceConfig ?hm firstSummandProfile ψ) _)
    (dist_le_of_bounded_steps_rel_le B ?hm ..) σ
  · have := @profile_measurable
    simp
    fun_prop
  all_goals
    try unfold spliceConfig piecewise
    rify at *
    grind

end Shukta.DigitFiltrations.ProfilePairingBounds
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.ProfilePairingBounds
open MetricCone CompleteCAT0Space ProjectiveDigitRealization
section ProfileRoundingBounds
variable {p : ℕ} [Fact p.Prime]
theorem round_up_mem_Ico_mul_prime {t μ : ℝ} (ht : 0 < t) (hμ : 0 < μ) :
    t ≤ BoundedMeasurableProfile.roundUpGeometric p t μ ∧ BoundedMeasurableProfile.roundUpGeometric p t μ < p * t := by
  have hq : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have e := Real.rpow_logb (by linarith) hq.ne' (div_pos ht hμ)
  have h₁ := Real.rpow_le_rpow_of_exponent_le hq.le (Int.le_ceil (Real.logb p (t / μ)))
  have h₂ := Real.rpow_lt_rpow_of_exponent_lt hq (Int.ceil_lt_add_one (Real.logb p (t / μ)))
  rw [Real.rpow_intCast, e] at h₁
  rw [Real.rpow_intCast, Real.rpow_add_one (by linarith), e] at h₂
  simp only [BoundedMeasurableProfile.roundUpGeometric, ht.ne', ↓reduceIte]
  have h₃ : μ * ((t / μ) * p) = p * t := by field_simp
  exact ⟨(div_le_iff₀' hμ).1 h₁, by nlinarith⟩
theorem rounded_profile_pointwise_lower (γ : BoundedMeasurableProfile (p := p)) {μ : ℝ} (hμ : μ ∈ Ico (1 : ℝ) p) :
    (γ.roundProfileUp.1 μ : ℝ) = BoundedMeasurableProfile.roundUpGeometric p (γ.1 μ) μ := by
  refine Real.coe_toNNReal _ ?_
  unfold BoundedMeasurableProfile.roundUpGeometric; split_ifs
  exacts [le_rfl, mul_nonneg (by linarith [hμ.1]) (zpow_nonneg (Nat.cast_nonneg _) _)]
theorem rounded_profile_pointwise_upper (γ : BoundedMeasurableProfile (p := p)) : IsGeometricGridProfile γ.roundProfileUp := fun μ hμ => by
  have h := rounded_profile_pointwise_lower γ hμ
  unfold BoundedMeasurableProfile.roundUpGeometric at h; split_ifs at h
  exacts [.inl (by exact_mod_cast h), .inr ⟨_, h⟩]
theorem rounded_profile_pointwise_comparison (γ : BoundedMeasurableProfile (p := p)) (μ : ℝ) (hμ : μ ∈ Ico (1 : ℝ) p) :
    γ.roundProfileUp.1 μ ≤ (γ.smul p).1 μ ∧ (γ.smul p).1 μ ≤ p * γ.roundProfileUp.1 μ := by
  rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, unit_smul_apply, NNReal.coe_mul, NNReal.coe_mul,
    rounded_profile_pointwise_lower γ hμ, NNReal.coe_natCast]
  rcases (γ.1 μ).coe_nonneg.eq_or_lt with h0 | h0
  · simp [← h0, BoundedMeasurableProfile.roundUpGeometric]
  · have h := round_up_mem_Ico_mul_prime (p := p) h0 (one_pos.trans_le hμ.1)
    exact ⟨by linarith, mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg p)⟩
end ProfileRoundingBounds
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {X : ProjectiveDigitRealization a} {B : ProfileRepresentation X}
theorem ae_strict_rounding_at_regular_level {l : ℝ≥0} (hl : IsRegularRoundingLevel p B.m l) : ∀ᵐ μ ∂B.m,
    (BoundedMeasurableProfile.const (p := p) l).roundProfileUp.1 μ < ((BoundedMeasurableProfile.const (p := p) l).smul p).1 μ ∧
      ((BoundedMeasurableProfile.const (p := p) l).smul p).1 μ < p * (BoundedMeasurableProfile.const (p := p) l).roundProfileUp.1 μ := by
  filter_upwards [profile_measure_ae_mem_Ico B, measure_eq_zero_iff_ae_notMem.1 hl.2] with μ hμ hSideCondition
  have h := round_up_mem_Ico_mul_prime (p := p) (NNReal.coe_pos.2 hl.1) (one_pos.trans_le hμ.1)
  have hne' : BoundedMeasurableProfile.roundUpGeometric p l μ ≠ l := hSideCondition
  rw [← NNReal.coe_lt_coe, ← NNReal.coe_lt_coe, unit_smul_apply, NNReal.coe_mul, NNReal.coe_mul,
    rounded_profile_pointwise_lower _ hμ, NNReal.coe_natCast]
  exact ⟨h.2, mul_lt_mul_of_pos_left (h.1.lt_of_ne hne'.symm)
    (Nat.cast_pos.2 (Fact.out : p.Prime).pos)⟩
/-- Applies the chosen projective frame change at each direction to a fixed base filtration. -/
def frameOrbitFiltration (a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M) (z₀ : M.F) (s : OnePoint (ZMod p)) : M.F := a.actOnFiltration2 (projectiveFrameChange s) z₀
variable {z₀ : M.F}
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- The frame orbit preserves the pairings with the first primal coordinate, the complementary primal coordinate, and the complementary dual coordinate. -/
theorem frame_orbit_inner_prod_coordinates (W : ProjectiveDigitRealization a) (s) : conePairing (frameOrbitFiltration a z₀ s) (W.F (projectiveDigitVector s)) = conePairing z₀ (W.f 0) ∧
    conePairing (frameOrbitFiltration a z₀ s) (W.F (projectiveFrameComplement s)) = conePairing z₀ (W.f 1) ∧
      conePairing (frameOrbitFiltration a z₀ s) (W.H (projectiveDigitCovector s)) = conePairing z₀ (W.h 1) := by
  have hF : ∀ i, W.F ((projectiveFrameChange s).1 (e p i)) = a.actOnFiltration2 (projectiveFrameChange s) (W.f i) := fun i =>
    (W.vector_equivariant _ _ (digit_basis_vector_ne_zero i)).symm
  have hH : W.H (projectiveDigitCovector s) = a.actOnFiltration2 (projectiveFrameChange s) (W.h 1) := by
    rw [W.covector_equivariant _ _ (coordinate_covector_is_finite 1), ← frame_change_second_dual s]
  simp only [frameOrbitFiltration, ← frame_change_first_basis s, ← frame_change_second_basis s, hF, hH, SubspaceSystemAction.actOnFiltration2, isometric_hom_map_innerProd_eq, and_self]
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
theorem profile_pairing_budget_frame_orbit (c) : profilePairingBudget B (frameOrbitFiltration a z₀) c =
    ((p + 1) ^ 2 * radialNorm z₀ ^ 2 - primeFieldSectionNorm (frameOrbitFiltration a z₀) ^ 2) / 2 - p * radialNorm ((B.filtrationEntropyProfile c).f 0) ^ 2 := by
  rw [profilePairingBudget, Finset.sum_congr rfl fun s _ => by rw [frameOrbitFiltration, SubspaceSystemAction.actOnFiltration2, rank_hom_filtration_norm], Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, standard_triple_card]
  ring
variable [IsAlgClosed K] (hM : M.totalValuation = 1) (h : IsBaseFrameOrthogonal B z₀)
include hM h
/-- Uses base frame orthogonality to control the pairings of profile images with the base filtration. -/
theorem IsBaseFrameOrthogonal.base_frame_profile_pairing_bound (γ : BoundedMeasurableProfile (p := p)) : p * ((p + 1) * (conePairing z₀ ((B.filtrationEntropyProfile γ).f 0) -
    basisVectorPairing (B.filtrationEntropyProfile γ) (B.filtrationEntropyProfile γ.roundProfileUp))) ≤ profilePairingBudget B (frameOrbitFiltration a z₀) γ.roundProfileUp := by
  have hb := uniform_pairing_bound_of_grid_profile hM h.frameOrthogonality (rounded_profile_pointwise_upper γ) (ψ := γ.smul p) (fun μ hμ => rounded_profile_pointwise_comparison γ μ hμ)
    (OppositePairExtension.init (preserved_profile_pairs_are_opposite B))
  rwa [centered_profile_pairing_smul, h.centered_pairing_frame_orbit_init, NNReal.coe_natCast] at hb
variable {l : ℝ≥0} (hl : IsRegularRoundingLevel p B.m l) {E : ℝ}
  (hE : E ≤ conePairing z₀ ((B.filtrationEntropyProfile (.const l)).f 0) - basisVectorPairing (B.filtrationEntropyProfile (.const l)) (B.filtrationEntropyProfile (BoundedMeasurableProfile.const l).roundProfileUp))
  (hcap : profilePairingBudget B (frameOrbitFiltration a z₀) (BoundedMeasurableProfile.const l).roundProfileUp ≤ p * ((p + 1) * E))
include hl hE hcap
omit hE in
private theorem IsBaseFrameOrthogonal.tendsto_of_approximation {η : ℝ} (hη : 0 < η) : ∃ ε : ℝ, 0 < ε ∧ ε < p * l ∧ ∀ ψ : BoundedMeasurableProfile (p := p),
    (∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - p * l| ≤ ε) → HasUniformPairingBound B (frameOrbitFiltration a z₀) (BoundedMeasurableProfile.const l).roundProfileUp ψ
      (p * ((p + 1) * E) + η * ε) := by
  have hEventuallyLocal := centered_pairing_bound_of_restriction hM h.frameOrthogonality (rounded_profile_pointwise_upper _) (firstSummandProfile := (BoundedMeasurableProfile.const l).smul p)
    (fun μ hμ => rounded_profile_pointwise_comparison _ μ hμ) (ae_strict_rounding_at_regular_level hl) hη
  obtain ⟨ε, hε, hε₀⟩ := (hEventuallyLocal.and (Ioo_mem_nhdsGT (show (0 : ℝ) < p * l by
    have := (Fact.out : p.Prime).pos; have := hl.1; positivity))).exists
  exact ⟨ε, hε₀.1, hε₀.2, fun ψ hψ σ => ((hε ψ fun μ hμ => by
    rw [unit_smul_apply, NNReal.coe_mul, NNReal.coe_natCast]; exact hψ μ hμ) σ).trans (by linarith)⟩
private theorem IsBaseFrameOrthogonal.projector_eq_zero_of_upper_lt : E = 0 := by
  by_contra hLeadingTermCondition
  have hPositiveLimitOrScale : (0 : ℝ) < l := hl.1
  have hA : 0 < (p + 1) * |E| := by have := abs_pos.2 hLeadingTermCondition; positivity
  obtain ⟨ε, hε, hεp, hb⟩ := h.tendsto_of_approximation hM hl hcap (η := (p + 1) * |E| / (2 * l)) (by positivity)
  set τ : ℝ≥0 := ⟨ε / l, by positivity⟩
  have hτ : (τ : ℝ) * l = ε := div_mul_cancel₀ _ hPositiveLimitOrScale.ne'
  have hPerturbationScaleLePrime : τ ≤ p := by
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast]; exact (div_le_iff₀ hPositiveLimitOrScale).2 hεp.le
  have key : ∀ s : ℝ≥0, |(s : ℝ) - p| ≤ τ →
      s * ((p + 1) * E) ≤ p * ((p + 1) * E) + (p + 1) * |E| * τ / 2 :=
    fun s hs => by
    have h₁ := hb ((BoundedMeasurableProfile.const l).smul s) (fun μ _ => by
      simp only [unit_smul_apply, NNReal.coe_mul]
      change |(s : ℝ) * l - p * l| ≤ ε
      rw [← hτ, show (s : ℝ) * l - p * l = (s - p) * l by ring, abs_mul, abs_of_pos hPositiveLimitOrScale]
      exact mul_le_mul_of_nonneg_right hs hPositiveLimitOrScale.le) (OppositePairExtension.init (preserved_profile_pairs_are_opposite B))
    rw [centered_profile_pairing_smul, h.centered_pairing_frame_orbit_init, ← hτ] at h₁
    have e : (p + 1) * |E| / (2 * l) * (τ * l) = (p + 1) * |E| * τ / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ p + 1))
      s.coe_nonneg]
  have h₁ := key (p + τ) (by simp)
  have h₂ := key (p - τ) (by rw [NNReal.coe_sub hPerturbationScaleLePrime]; simp)
  rw [NNReal.coe_sub hPerturbationScaleLePrime] at h₂
  push_cast at h₁ h₂
  have h₃ := mul_pos hA (show (0 : ℝ) < τ from div_pos hε hPositiveLimitOrScale)
  rcases abs_cases E with ⟨hPointwiseCompatibility, -⟩ | ⟨hPointwiseCompatibility, -⟩ <;> rw [hPointwiseCompatibility] at h₁ h₂ h₃ <;> nlinarith
theorem IsBaseFrameOrthogonal.centered_rounded_const_pairing_nonneg :
    0 ≤ centeredProfilePairing (frameOrbitFiltration a z₀) (BoundedMeasurableProfile.const l).roundProfileUp (OppositePairExtension.init (preserved_profile_pairs_are_opposite B)) (BoundedMeasurableProfile.const l).roundProfileUp := by
  set c := (BoundedMeasurableProfile.const (p := p) l).roundProfileUp
  set N := centeredProfilePairing (frameOrbitFiltration a z₀) c (OppositePairExtension.init (preserved_profile_pairs_are_opposite B)) c
  by_contra! hN
  have hPrimeScaledLevelCondition : (0 : ℝ) < p * l := by have := (Fact.out : p.Prime).pos; have := hl.1; positivity
  obtain ⟨ε, hε, hεp, hb⟩ := h.tendsto_of_approximation hM hl hcap (η := -N / (2 * (p * l)))
    (by have := neg_pos.2 hN; positivity)
  set τ : ℝ≥0 := ⟨ε / (p * l), by positivity⟩
  have hτ : (τ : ℝ) * (p * l) = ε := div_mul_cancel₀ _ hPrimeScaledLevelCondition.ne'
  have hcle : ∀ μ ∈ Ico (1 : ℝ) p, (c.1 μ : ℝ) ≤ p * l := fun μ hμ => by
    have h₁ := NNReal.coe_le_coe.2 (rounded_profile_pointwise_comparison (BoundedMeasurableProfile.const l) μ hμ).1
    rwa [unit_smul_apply, NNReal.coe_mul, NNReal.coe_natCast] at h₁
  have hle : ∀ μ ∈ Ico (1 : ℝ) p, (c.smul τ).1 μ ≤ ((BoundedMeasurableProfile.const (p := p) l).smul p).1 μ :=
    fun μ hμ => by
    have h₁ : (τ : ℝ) * c.1 μ ≤ p * l := by
      nlinarith [mul_le_mul_of_nonneg_left (hcle μ hμ) τ.coe_nonneg]
    rwa [← NNReal.coe_le_coe, unit_smul_apply, unit_smul_apply, NNReal.coe_mul, NNReal.coe_mul,
      NNReal.coe_natCast]
  have hs := uniform_pairing_bound_of_profile_sum B (firstSummandProfile := ((BoundedMeasurableProfile.const l).smul p).subNonnegativeProfile (c.smul τ)) (ψ₁ := c.smul τ)
    (ψ := (BoundedMeasurableProfile.const l).smul p) fun μ hμ => (tsub_add_cancel_of_le (hle μ hμ)).symm
  have h₁ := (hb (((BoundedMeasurableProfile.const l).smul p).subNonnegativeProfile (c.smul τ)) fun μ hμ => by
    rw [profile_pointwise_comparison, NNReal.coe_sub (hle μ hμ), unit_smul_apply, unit_smul_apply, NNReal.coe_mul,
      NNReal.coe_mul, NNReal.coe_natCast]
    change |(p : ℝ) * l - τ * c.1 μ - p * l| ≤ ε
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity), ← hτ]
    exact mul_le_mul_of_nonneg_left (hcle μ hμ) τ.coe_nonneg).add_common_summand_preserves_bound hs
    (OppositePairExtension.init (preserved_profile_pairs_are_opposite B))
  rw [centered_profile_pairing_smul, centered_profile_pairing_smul, h.centered_pairing_frame_orbit_init c (BoundedMeasurableProfile.const l), NNReal.coe_natCast, ← hτ] at h₁
  change _ ≤ _ + _ + τ * N at h₁
  have e : -N / (2 * (p * l)) * (τ * (p * l)) = -N * τ / 2 := by
    rw [div_mul_eq_mul_div, show -N * (τ * (p * l)) = -N * τ * (p * l) by ring,
      mul_div_mul_right _ _ hPrimeScaledLevelCondition.ne']
  nlinarith [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ p + 1))
    (Nat.cast_nonneg (α := ℝ) p), mul_pos (neg_pos.2 hN) (show (0 : ℝ) < τ from div_pos hε hPrimeScaledLevelCondition)]
/-- Bounds the rounded constant image norm squared by its pairing with the base and shows that the error term vanishes. -/
theorem IsBaseFrameOrthogonal.rounded_const_norm_sq_le_base_pairing : radialNorm ((B.filtrationEntropyProfile (BoundedMeasurableProfile.const l).roundProfileUp).f 0) ^ 2 ≤
    conePairing z₀ ((B.filtrationEntropyProfile (BoundedMeasurableProfile.const l).roundProfileUp).f 0) ∧ E = 0 := by
  have hN := h.centered_rounded_const_pairing_nonneg hM hl hE hcap
  rw [h.centered_pairing_frame_orbit_init, basisVectorPairing, cone_pairing_self] at hN
  exact ⟨by nlinarith [show (0 : ℝ) < p + 1 by positivity], h.projector_eq_zero_of_upper_lt hM hl hE hcap⟩
end Shukta.DigitFiltrations.ProfilePairingBounds
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.ProfilePairingBounds
open MetricCone CompleteCAT0Space ProjectiveDigitRealization

/-- A filtration orthogonal to all steps of another with zero mean has zero inner product with it. -/
theorem inner_eq_zero_of_step_inner_zero {L : Type*} [NormalizedCompleteValuedLattice L] {x y : ValuedFiltration L}
    (h : ∀ t, conePairing (ValuedFiltration.unitStep (x.step t)) y = 0) (hy : y.slopeMoment = 0) : conePairing x y = 0 := by
  rw [ValuedFiltration.pairing_eq_integral_centered_step]; simp [h, hy]

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N} {Y : ProjectiveDigitRealization a} (Φ : ApproximateProjectiveFiltration Y 0)
def hat : M.F := Φ.H₀ ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0
theorem base_filtration_aligned_at_zero : FlatLocus (Y.f 0) (Y.h 0) Φ.H₀ := by
  have h := Φ.pairCompatibility 0 (by norm_num)
  rw [integratedDegreeDefect] at h; exact le_antisymm (Y.opposite_pairs.pairing_opposite_add_nonpos _) (by linarith)

/-- Expresses the squared norm of the hat filtration in terms of energy, gap, and base norm. -/
theorem hat_norm_sq_formula : ((p : ℝ) + 1) ^ 2 * radialNorm (hat Φ) ^ 2 = (p + 1) ^ 2 * Y.thetaSeries -
    2 * p * (p + 1) * ((p + 1) * radialNorm (Y.f 0) ^ 2 / 2 + Φ.g) + p ^ 2 * radialNorm (Y.f 0) ^ 2 := by
  have h : conePairing Φ.H₀ (Y.f 0) + conePairing Φ.H₀ (Y.h 0) = 0 := base_filtration_aligned_at_zero Φ
  rw [hat, radial_norm_sq_box, radial_norm_smul, cone_pairing_smul_right, Φ.reference_line_norm_sq_eq_energy, Y.covector_realization_norm_eq (coordinate_covector_is_finite 0),
    eq_neg_of_add_eq_zero_right h, ApproximateProjectiveFiltration.g]
  push_cast; field_simp; ring

/-- The shifted group action moves the hat filtration to the corresponding projective line plus scaling. -/
theorem act_hat_eq_box_smul (s : OnePoint (ZMod p)) :
    a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding (projectiveFrameChange s)) (hat Φ) =
      Φ.H (projectiveDigitVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0 := by
  rw [hat, SubspaceSystemAction.actOnFiltration2, map_filtration_convolution, map_filtration_smul, ← SubspaceSystemAction.actOnFiltration2, ← SubspaceSystemAction.actOnFiltration2, Φ.covector_equivariant _ _ (digit_basis_vector_ne_zero 0), frame_change_first_basis,
    Y.covector_equivariant _ _ (coordinate_covector_is_finite 0)]
  exact congrArg (fun φ => _ ⊞₂ _ • Y.H φ) (reindex_finitary_fixes_covector_off_range succIndexEmbedding _ (by simp [succIndexEmbedding]))

variable {d : EquivariantRankMorphism a b} {Y' : ProjectiveDigitRealization b} (hY : d.RelatesRealizations Y Y')
include hY
theorem inner_hat_eq_inner_H0_of_orth {u : N.F} (hu : ValuedFiltration.IsSplitAlongFiltration (Y'.f 0) (Y'.h 0) u) (h0 : conePairing u (Y'.h 0) = 0) :
    conePairing (d.actOnFiltration2 (hat Φ)) u = conePairing (d.actOnFiltration2 Φ.H₀) u := by
  rw [hY.1, hY.2] at hu; rw [hY.2] at h0
  have ho : ValuedFiltration.IsOppositeFiltration (d.actOnFiltration2 (Y.f 0)) (d.actOnFiltration2 (Y.h 0)) := by rw [← hY.1, ← hY.2]; exact Y'.opposite_pairs
  have hp : conePairing Φ.H₀ (Y.f 0) + conePairing Φ.H₀ (Y.h 0) = 0 := base_filtration_aligned_at_zero Φ
  obtain ⟨-, e₁, e₂⟩ : _ ∧ conePairing (d.actOnFiltration2 Φ.H₀) (d.actOnFiltration2 (Y.f 0)) = _ ∧
      conePairing (d.actOnFiltration2 Φ.H₀) (d.actOnFiltration2 (Y.h 0)) = _ :=
    map_parallel_and_pairing_eq d.toRankPreservingSubspaceMorphism ho (Y.opposite_pairs.is_split_along_iff_flat_locus.2 hp)
  have hu' : conePairing u (d.actOnFiltration2 (Y.f 0)) + conePairing u (d.actOnFiltration2 (Y.h 0)) = 0 := ho.is_split_along_iff_flat_locus.1 hu
  rw [hat]
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  have ht := (ho.smul t).symm
  have key := ht.pairing_sum_le_pairing_box (x := d.actOnFiltration2 Φ.H₀) (z := u)
    (ht.is_split_along_iff_flat_locus.2 (by simp only [FlatLocus, cone_pairing_smul_right]; linear_combination t * (e₁ + e₂ + hp)))
    (ht.is_split_along_iff_flat_locus.2 (by simp only [FlatLocus, cone_pairing_smul_right]; linear_combination t * hu'))
  have hb := map_box_eq_of_pairing_le d.toRankPreservingSubspaceMorphism (x := Φ.H₀) (y := t • Y.h 0) (by
    rw [rank_morphism_map_smul, cone_pairing_smul_right, cone_pairing_smul_right]; exact (congrArg _ e₂).le)
  rw [rank_morphism_map_smul] at hb
  rw [show d.actOnFiltration2 (Φ.H₀ ⊞₂ t • Y.h 0) = d.actOnFiltration2 Φ.H₀ ⊞₂ t • d.actOnFiltration2 (Y.h 0) from hb, cone_pairing_comm, key,
    cone_pairing_smul_right, h0, mul_zero, add_zero, cone_pairing_comm]

theorem inner_hat_f_succ_eq_inner_H0 {W : ProjectiveDigitRealization b} (hW : AreCompatibleRealizations W Y') (i : ℕ) :
    conePairing (d.actOnFiltration2 (hat Φ)) (W.f (i + 1)) = conePairing (d.actOnFiltration2 Φ.H₀) (W.f (i + 1)) := by
  have hn : (coordinateCovector p 0) (e p (i + 1)) = 0 := by simp
  refine inner_hat_eq_inner_H0_of_orth Φ hY (hW.vector_parallel_of_kernel_or_line (coordinate_covector_is_finite 0) (by simp) (digit_basis_vector_ne_zero _) (.inl hn)) ?_
  simpa only [hn, ↓reduceIte] using hW.vector_dual_pairing_eq_if (coordinate_covector_is_finite 0) (digit_basis_vector_ne_zero (i + 1))

theorem inner_hat_h_succ_eq_inner_H0 {W : ProjectiveDigitRealization b} (hW : AreCompatibleRealizations W Y') (i : ℕ) :
    conePairing (d.actOnFiltration2 (hat Φ)) (W.h (i + 1)) = conePairing (d.actOnFiltration2 Φ.H₀) (W.h (i + 1)) := by
  have hn : (coordinateCovector p (i + 1)) (e p 0) = 0 := by simp
  have hk := hW.dual_parallel_of_kernel_or_line (coordinate_covector_is_finite 0) (by simp) (coordinate_covector_is_finite (i + 1)) (.inl hn)
  refine inner_hat_eq_inner_H0_of_orth Φ hY hk ?_
  have h := hW.symm.vector_dual_pairing_eq_if (coordinate_covector_is_finite (i + 1)) (digit_basis_vector_ne_zero 0)
  simp only [hn, ↓reduceIte] at h
  have hp : conePairing (W.h (i + 1)) (Y'.f 0) + conePairing (W.h (i + 1)) (Y'.h 0) = 0 := Y'.opposite_pairs.is_split_along_iff_flat_locus.1 hk
  rw [cone_pairing_comm] at h
  change conePairing (W.h (i + 1)) (Y'.f 0) = 0 at h
  linarith

/-- Bounds the inner product of the pushed hat filtration with the level-one base element from below. -/
theorem base_gap_le_inner_hat_f_one : (p + 1) * radialNorm (Y.f 0) ^ 2 / 2 - Φ.g ≤ conePairing (d.actOnFiltration2 (hat Φ)) (Y'.f 1) := by
  rw [inner_hat_f_succ_eq_inner_H0 Φ hY Y'.realizations_compatible_self 0, show Y'.f (0 + 1) = d.actOnFiltration2 (Y.f 1) from hY.F (digit_basis_vector_ne_zero 1),
    ← Φ.specialized_line_inner_second_eq_add]
  exact pairing_le_rank_morphism_pairing d.toRankPreservingSubspaceMorphism _ _

omit hY
variable [IsAlgClosed K] (hM : M.totalValuation = 1) (hN : N.totalValuation = 1)
include hM in
/-- Bounds the excess energy above the base norm squared by the shifted hat line norm squared. -/
theorem energy_gap_le_hat_line_norm_sq : (p ^ 2 + p + 1) * (Y.thetaSeries - p * radialNorm (Y.f 0) ^ 2) ≤
    primeFieldSectionNorm (frameOrbitFiltration (b.comp (reindexFinitaryAutomorphism p succIndexEmbedding)) (d.actOnFiltration2 (hat Φ))) ^ 2 := by
  refine (Φ.proj_plane_conv_norm_sq_le.trans_eq (add_zero _)).trans (pow_le_pow_left₀ (radial_norm_nonneg _)
    ((projective_line_norm_le_reduction hM d.toRankPreservingSubspaceMorphism _).trans_eq (congrArg primeFieldSectionNorm (funext fun s => ?_))) 2)
  rw [frameOrbitFiltration, SubspaceSystemAction.filtration_action_comp, ← EquivariantRankMorphism.filtration_map_commutes_with_action, act_hat_eq_box_smul]; rfl

variable {X : ProjectiveDigitRealization a} {X' : ProjectiveDigitRealization b} (hX : d.RelatesRealizations X X') (B : ProfileRepresentation X')
  (hK : integratedDegreeDefect (X.f 2) (X.h 2) Φ.H₀ ≤ 0)
include hX hK in
/-- The pushed base filtration is orthogonal to the level-one entries of the shifted valuation table. -/
theorem inner_H0_shifted_table_eq_zero (δ) : conePairing (d.actOnFiltration2 Φ.H₀) (((B.transportData hN succIndexEmbedding).filtrationEntropyProfile δ).f 1) = 0 ∧
    conePairing (d.actOnFiltration2 Φ.H₀) (((B.transportData hN succIndexEmbedding).filtrationEntropyProfile δ).h 1) = 0 := by
  have eventually_preserved_condition := fun t => (B.transportData hN succIndexEmbedding).profile_coords_orthogonal_of_tail_compat hN 1 ((d.actOnFiltration2 Φ.H₀).step t) (fun v φ hφ h0 statusFlagWeight => by
    have hu : embedDigitVector succIndexEmbedding v ≠ 0 := fun h => statusFlagWeight (by rw [← embed_covector_apply_embed_vector succIndexEmbedding, h, map_zero])
    have ho := X'.reversed_directions_are_opposite (hφ.embedDigitCovector succIndexEmbedding) (d := embedDigitVector succIndexEmbedding v) (by rwa [embed_covector_apply_embed_vector])
    rw [hX.F hu, hX.H (hφ.embedDigitCovector succIndexEmbedding)] at ho
    show ValuedFiltration.IsSplitElement (X'.F (embedDigitVector succIndexEmbedding v)) (X'.H (embedDigitCovector succIndexEmbedding φ)) _
    rw [hX.F hu, hX.H (hφ.embedDigitCovector succIndexEmbedding)]
    exact (map_parallel_and_pairing_eq d.toRankPreservingSubspaceMorphism ho (Φ.reference_line_compatible_incidence hK hφ (h0 0 one_pos) statusFlagWeight).1).1 t)
    δ (e p 1) (coordinateCovector p 1) (coordinate_covector_is_finite 1) (by simp) (by simp)
  exact ⟨inner_eq_zero_of_step_inner_zero (fun t => (eventually_preserved_condition t).1) (realization_mean_zero_and_norm _ (digit_basis_vector_ne_zero 1)),
    inner_eq_zero_of_step_inner_zero (fun t => (eventually_preserved_condition t).2) (dual_realization_mean_zero _ (coordinate_covector_is_finite 1))⟩

include hM in
/-- Bounds the shifted valuation table defect of the pushed hat filtration in terms of energy and gap. -/
theorem shifted_table_defect_le_gap_bound (d : EquivariantRankMorphism a b) (B₁ : ProfileRepresentation (X'.transportData succIndexEmbedding)) (c) :
    profilePairingBudget B₁ (frameOrbitFiltration (b.comp (reindexFinitaryAutomorphism p succIndexEmbedding)) (d.actOnFiltration2 (hat Φ))) c ≤
      p * ((p + 1) ^ 2 * radialNorm (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g -
        radialNorm ((B₁.filtrationEntropyProfile c).f 0) ^ 2) := by
  rw [profile_pairing_budget_frame_orbit, show radialNorm (d.actOnFiltration2 (hat Φ)) = radialNorm (hat Φ) from rank_morphism_filtration_norm d.toRankPreservingSubspaceMorphism _]
  nlinarith [energy_gap_le_hat_line_norm_sq Φ hM (d := d), hat_norm_sq_formula Φ, vector_line_norm_sq_eq_star_add hM Y]

variable {γ : BoundedMeasurableProfile (p := p)} (hγ : d.RelatesRealizations Y (B.filtrationEntropyProfile γ))
include hX hK hγ in
/-- The pushed hat filtration satisfies the alignment condition for the shifted valuation table. -/
theorem hat_push_is_table_aligned : IsBaseFrameOrthogonal (B.transportData hN succIndexEmbedding) (d.actOnFiltration2 (hat Φ)) := by
  intro δ
  have h₀ := inner_H0_shifted_table_eq_zero Φ hN hX B hK δ
  simp only [ProfileRepresentation.profile_reindex_apply, reindex_realization_vector_basis, reindex_realization_dual_basis] at h₀ ⊢
  exact ⟨(inner_hat_f_succ_eq_inner_H0 Φ hγ (B.compat_of_isDominated δ γ) 1).trans h₀.1, (inner_hat_h_succ_eq_inner_H0 Φ hγ (B.compat_of_isDominated δ γ) 1).trans h₀.2⟩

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
  have e : γ.profileRoundingEnergy B.m =
      2 * ∫ μ, (((p : ℝ) + 1) / 2 * γ.1 μ - 1 * γ.roundProfileUp.1 μ) ^ 2 ∂B.m := by
    rw [BoundedMeasurableProfile.profileRoundingEnergy, ← integral_const_mul]
    exact B.profile_integral_congr_on_interval fun μ hμ => by rw [rounded_profile_pointwise_lower γ hμ]; ring
  have h := (B.transportData hN succIndexEmbedding).profile_integral_comparison ((p + 1) / 2) 1 γ γ.roundProfileUp
  rw [ProfileRepresentation.profile_reindex_measure] at h; rw [e, h]; simp only [basisVectorPairing, cone_pairing_self, hf]; ring

include hM hN hX hK hγ
/-- The squared energy of a projective family equals the weight functional on the table measure. -/
theorem energy_sq_eq_weight_integral : Y.S ^ 2 = γ.profileRoundingEnergy B.m := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hUniformUpperOrConvexity : Y.S ^ 2 ≤ γ.profileRoundingEnergy B.m := by
    rw [← B.energy_sq_eq_profile_rounding_energy hN γ]
    exact pow_le_pow_left₀ (radial_norm_nonneg _) (star_norm_le_of_reduction hM hγ) 2
  have h₁ := (hat_push_is_table_aligned Φ hN hX B hK hγ).base_frame_profile_pairing_bound hN γ
  have h₂ := shifted_table_defect_le_gap_bound Φ hM d (B.transportData hN succIndexEmbedding) γ.roundProfileUp
  have h₃ := mul_le_mul_of_nonneg_left (base_gap_le_inner_hat_f_one Φ hγ) (by positivity : (0 : ℝ) ≤ p + 1)
  have h₄ := weight_integral_eq_shifted_terms hN B hγ
  rw [shifted_table_f_zero_eq_f_one hN B γ] at h₁
  have h₅ := le_of_mul_le_mul_left (h₁.trans h₂) hp
  exact le_antisymm hUniformUpperOrConvexity (by linarith)

omit hγ in
/-- Gives the inner-product lower bound and exact formula for the shifted constant-weight table entry norm squared. -/
theorem const_shifted_entry_norm_sq_bounds {l : ℝ≥0} (hl : IsRegularRoundingLevel p B.m l) (hγ : d.RelatesRealizations Y (B.filtrationEntropyProfile (.const l))) :
    radialNorm ((B.filtrationEntropyProfile (BoundedMeasurableProfile.const l).roundProfileUp).f 1) ^ 2 ≤
            conePairing (d.actOnFiltration2 Φ.H₀) ((B.filtrationEntropyProfile (BoundedMeasurableProfile.const l).roundProfileUp).f 1) ∧
      radialNorm ((B.filtrationEntropyProfile (BoundedMeasurableProfile.const l).roundProfileUp).f 1) ^ 2 =
        (p + 1) ^ 2 * radialNorm (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g := by
  have hS := energy_sq_eq_weight_integral Φ hM hN hX B hK hγ
  have hx := weight_integral_eq_shifted_terms hN B hγ
  have hI := base_gap_le_inner_hat_f_one Φ hγ
  rw [← shifted_table_f_zero_eq_f_one hN B] at hI
  have hl' : IsRegularRoundingLevel p (B.transportData hN succIndexEmbedding).m l := by rwa [ProfileRepresentation.profile_reindex_measure]
  have hcap := shifted_table_defect_le_gap_bound Φ hM d (B.transportData hN succIndexEmbedding) (BoundedMeasurableProfile.const l).roundProfileUp
  have e := ((hat_push_is_table_aligned Φ hN hX B hK hγ).rounded_const_norm_sq_le_base_pairing hN hl'
    (E := (p + 1) * radialNorm (Y.f 0) ^ 2 / 2 - Φ.g -
      basisVectorPairing ((B.transportData hN succIndexEmbedding).filtrationEntropyProfile (.const l)) ((B.transportData hN succIndexEmbedding).filtrationEntropyProfile (BoundedMeasurableProfile.const l).roundProfileUp)) (by linarith)
    (hcap.trans_eq (by rw [hS, hx]; ring)))
  rw [shifted_table_f_zero_eq_f_one hN B, inner_hat_f_succ_eq_inner_H0 Φ hγ (B.compat_of_isDominated (BoundedMeasurableProfile.const l).roundProfileUp _) 0] at e
  rw [shifted_table_f_zero_eq_f_one hN B] at hx
  exact ⟨e.1, by rw [hS, hx]; linear_combination (-(p : ℝ) - 1) * e.2⟩

end Shukta.DigitFiltrations.ProfilePairingBounds
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.ProjectiveFiltrationSplitting
open MetricCone CompleteCAT0Space ProjectiveDigitRealization EquivariantFiltrationGeometry
theorem eq_of_norm_sq_sum_le_pairing {E : Type*} [MetricSpace E] [MetricCone E] {x y : E} (h : radialNorm x ^ 2 ≤ radialNorm y ^ 2)
    (h' : radialNorm y ^ 2 ≤ conePairing x y) : x = y := by
  rw [conePairing] at h'
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M}
  {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
section CoordinatePairs
variable {X Y A A' C D T : ProjectiveDigitRealization a}
private theorem proj_family_f_h_complementary (X : ProjectiveDigitRealization a) (i : ℕ) : ValuedFiltration.IsOppositeFiltration (X.f i) (X.h i) :=
  X.reversed_directions_are_opposite (coordinate_covector_is_finite i) (by simp)
theorem compat_orth_f_all_levels (h : AreCompatibleRealizations X Y) (i j : ℕ) : Y.IsParallelToDigitBasis i (X.f j) :=
  h.vector_parallel_of_kernel_or_line (coordinate_covector_is_finite i) (by simp) (digit_basis_vector_ne_zero j) <| by
    rcases eq_or_ne i j with rfl | hij; exacts [.inr ⟨1, (one_smul _ _).symm⟩, .inl (by simp [hij])]
theorem compat_orth_h_all_levels (h : AreCompatibleRealizations X Y) (i j : ℕ) : Y.IsParallelToDigitBasis i (X.h j) :=
  h.dual_parallel_of_kernel_or_line (coordinate_covector_is_finite i) (by simp) (coordinate_covector_is_finite j) <| by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr ⟨1, (one_smul _ _).symm⟩, .inl (by simp [hij.symm])]
theorem tendsto_realization_component (h : AreCompatibleRealizations X Y) {i j : ℕ} (hij : i ≠ j) : conePairing (X.h i) (Y.f j) = 0 := by
  rw [cone_pairing_comm, h.symm.vector_dual_pairing_eq_if (coordinate_covector_is_finite i) (digit_basis_vector_ne_zero j)]; simp [hij]
theorem basis_vector_pairing_eq_zero_of_ne (h : AreCompatibleRealizations X Y) {i j : ℕ} (hij : i ≠ j) : conePairing (X.f i) (Y.f j) = 0 := by
  simpa [h.vector_dual_pairing_eq_if (coordinate_covector_is_finite j) (digit_basis_vector_ne_zero i), hij.symm] using
    ((proj_family_f_h_complementary Y j).is_split_along_iff_pairing_sum_zero _).1 (compat_orth_f_all_levels h j i)
/-- Combines two filtration sums by cancelling their common summand in the lattice convolution. -/
theorem comb_box_h_eq_box_sources (hC : IsRealizationBox A D C) (hT : IsRealizationBox A' D T) (i : ℕ) :
    C.f i ⊞₂ T.h i = A.f i ⊞₂ A'.h i := by
  have o := proj_family_f_h_complementary D i
  rw [show C.f i = _ from hC.F (digit_basis_vector_ne_zero i), show T.h i = _ from hT.H (coordinate_covector_is_finite i)]
  have hx := compat_orth_f_all_levels hC.1 i i
  have hy := compat_orth_h_all_levels hT.1 i i
  rw [← o.symm.box_assoc_of_split_along (o.is_split_along_box hx o.is_split_along_opposite_left).symm hy.symm, cone_box_comm (A.f i ⊞₂ D.f i),
    ← o.box_assoc_of_split_along hy hx, o.box_box_opposite_cancel (o.is_split_along_box hy hx), cone_box_comm]
theorem push_comb_relation (h : IsRealizationBox X Y C) (i : EquivariantRankEmbedding a b) : IsRealizationBox (X.mapAlongEmbedding i) (Y.mapAlongEmbedding i) (C.mapAlongEmbedding i) :=
  ⟨(map_embedding_compatible_iff i).2 h.1, (congrArg i.actOnFiltration2 h.2.1).trans (map_filtration_convolution i.hom (i.subspaceRank Unit) _ _),
    (congrArg i.actOnFiltration2 h.2.2).trans (map_filtration_convolution i.hom (i.subspaceRank Unit) _ _)⟩
theorem push_proj_family_V_V_prime (X : ProjectiveDigitRealization a) (i : EquivariantRankEmbedding a b) :
    (X.mapAlongEmbedding i).V = i.actOnFiltration2 X.V ∧ (X.mapAlongEmbedding i).V' = i.actOnFiltration2 X.V' :=
  ⟨(map_filtration_convolution i.hom (i.subspaceRank Unit) _ _).symm, (map_filtration_convolution i.hom (i.subspaceRank Unit) _ _).symm⟩
theorem push_compat_V_V_prime_eq {d : EquivariantRankMorphism a b} {X' : ProjectiveDigitRealization b} (h : d.RelatesRealizations X X') :
    d.actOnFiltration2 X.V = X'.V ∧ d.actOnFiltration2 X.V' = X'.V' := by
  have f₁ : X'.f 1 = d.actOnFiltration2 (X.f 1) := h.F (digit_basis_vector_ne_zero 1)
  have h₁ : X'.h 1 = d.actOnFiltration2 (X.h 1) := h.H (coordinate_covector_is_finite 1)
  exact ⟨(map_box_eq_of_pairing_le d.toRankPreservingSubspaceMorphism ((congrArg₂ conePairing h.1 f₁).symm.trans
    (X'.basis_vector_pairing_zero.trans X.basis_vector_pairing_zero.symm)).le).trans (congrArg₂ (· ⊞₂ ·) h.1 f₁).symm,
    (map_box_eq_of_pairing_le d.toRankPreservingSubspaceMorphism ((congrArg₂ conePairing h.2 h₁).symm.trans
    (X'.basis_dual_pairing_zero.trans X.basis_dual_pairing_zero.symm)).le).trans (congrArg₂ (· ⊞₂ ·) h.2 h₁).symm⟩

end CoordinatePairs

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : ProjectiveDigitRealization a}
  (B : ProfileRepresentation X)
/-- Predicate that a filtration is orthogonal to all table entries at a given level. -/
def IsTableOrthogonal (i : ℕ) (u : M.F) : Prop := ∀ δ, (B.filtrationEntropyProfile δ).IsParallelToDigitBasis i u ∧ conePairing u ((B.filtrationEntropyProfile δ).f i) = 0
variable {B} {i j : ℕ} {u v : M.F}
theorem IsTableOrthogonal.inner_h_eq_zero_of_table_orth (h : IsTableOrthogonal B i u) (δ) : conePairing u ((B.filtrationEntropyProfile δ).h i) = 0 := by
  rw [(proj_family_f_h_complementary (B.filtrationEntropyProfile δ) i).pairing_opposite_eq_neg (h δ).1, (h δ).2, neg_zero]
theorem IsTableOrthogonal.box (h : IsTableOrthogonal B i u) (h' : IsTableOrthogonal B i v) : IsTableOrthogonal B i (u ⊞₂ v) := fun δ => by
  have o := proj_family_f_h_complementary (B.filtrationEntropyProfile δ) i
  refine ⟨o.is_split_along_box (h δ).1 (h' δ).1, ?_⟩
  rw [cone_pairing_comm, o.pairing_box_eq_add_of_flat_locus (h δ).1 (h' δ).1, cone_pairing_comm, (h δ).2, cone_pairing_comm, (h' δ).2, add_zero]
theorem IsTableOrthogonal.smul (h : IsTableOrthogonal B i u) (t : ℝ≥0) : IsTableOrthogonal B i (t • u) := fun δ =>
  ⟨(proj_family_f_h_complementary (B.filtrationEntropyProfile δ) i).is_split_along_smul (h δ).1 t, by rw [cone_pairing_smul_left, (h δ).2, mul_zero]⟩
theorem isTableOrthogonal_f_of_ne (B : ProfileRepresentation X) (γ) (h : j ≠ i) : IsTableOrthogonal B i ((B.filtrationEntropyProfile γ).f j) := fun δ =>
  ⟨compat_orth_f_all_levels (B.compat_of_isDominated γ δ) i j, basis_vector_pairing_eq_zero_of_ne (B.compat_of_isDominated γ δ) h⟩
theorem isTableOrthogonal_h_of_ne (B : ProfileRepresentation X) (γ) (h : j ≠ i) : IsTableOrthogonal B i ((B.filtrationEntropyProfile γ).h j) := fun δ =>
  ⟨compat_orth_h_all_levels (B.compat_of_isDominated γ δ) i j, tendsto_realization_component (B.compat_of_isDominated γ δ) h⟩
theorem isTableOrthogonal_table_pair_of_ne (B : ProfileRepresentation X) (γ γ') (h : j ≠ i) : IsTableOrthogonal B i (B.realizeFiltration γ γ' j) :=
  (isTableOrthogonal_f_of_ne B γ h).box (isTableOrthogonal_h_of_ne B γ' h)
theorem IsTableOrthogonal.realizeFiltration (h : IsTableOrthogonal B i u) (γ γ') :
    ValuedFiltration.IsSplitAlongFiltration (B.realizeFiltration γ γ' i) (B.realizeFiltration γ' γ i) u ∧ conePairing u (B.realizeFiltration γ γ' i) = 0 := by
  have o' := (proj_family_f_h_complementary (B.filtrationEntropyProfile γ') i).symm
  have k₁ := (compat_orth_f_all_levels (B.compat_of_isDominated γ γ') i i).symm
  refine ⟨?_, ?_⟩
  · rw [ProfileRepresentation.realizeFiltration, ProfileRepresentation.realizeFiltration, cone_box_comm ((B.filtrationEntropyProfile γ').f i)]
    exact o'.mem_parallel_set_box_opposites (proj_family_f_h_complementary _ i) k₁ (compat_orth_h_all_levels (B.compat_of_isDominated γ γ') i i).symm (h γ').1.symm (h γ).1
  · rw [ProfileRepresentation.realizeFiltration, o'.pairing_sum_le_pairing_box k₁ (h γ').1.symm, (h γ).2, h.inner_h_eq_zero_of_table_orth, add_zero]
theorem rounded_profile_pointwise_comparison (B : ProfileRepresentation X) (γ : BoundedMeasurableProfile (p := p)) (i : ℕ) :
    (B.filtrationEntropyProfile γ.roundProfileUp).f i ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.filtrationEntropyProfile γ).h i = B.realizeFiltration γ.roundingExcess γ.roundingShortfall i := by
  have hC := B.add γ.roundingExcess (γ.roundProfileUp.subNonnegativeProfile γ.roundingExcess) γ.roundProfileUp fun _ =>
    (add_tsub_cancel_of_le tsub_le_self).symm
  have hT := B.add γ.roundingShortfall (γ.roundProfileUp.subNonnegativeProfile γ.roundingExcess) (γ.smul ((p + 1) / 2)) fun μ => by
    change _ = _ - _ + (_ - (_ - _))
    rw [tsub_tsub_eq_min, min_comm, tsub_add_min]
  rw [← smul_realization_covector_apply, ← (B.smul _ γ (γ.smul _) fun _ => rfl).H (coordinate_covector_is_finite i), comb_box_h_eq_box_sources hC hT i]
  rfl
theorem act_shift_table_pair_one_eq_zero (B : ProfileRepresentation X) (γ γ') :
    a.actOnFiltration2 (finitaryBasisSwap p 0 1) (B.realizeFiltration γ γ' 1) = B.realizeFiltration γ γ' 0 := by
  have hf : a.actOnFiltration2 (finitaryBasisSwap p 0 1) ((B.filtrationEntropyProfile γ).f 1) = (B.filtrationEntropyProfile γ).f 0 := by
    rw [(B.filtrationEntropyProfile γ).vector_equivariant _ _ (digit_basis_vector_ne_zero 1), act_swap_basis_vector, Equiv.swap_apply_right]
  have hh : a.actOnFiltration2 (finitaryBasisSwap p 0 1) ((B.filtrationEntropyProfile γ').h 1) = (B.filtrationEntropyProfile γ').h 0 :=
    ((B.filtrationEntropyProfile γ').covector_equivariant _ _ (coordinate_covector_is_finite 1)).trans
      (congrArg _ ((dual_act_swap_coord 0 1 1).trans (by rw [Equiv.swap_apply_right])))
  rw [ProfileRepresentation.realizeFiltration, ProfileRepresentation.realizeFiltration, group_act_box, hf, hh]

end Shukta.DigitFiltrations.ProjectiveFiltrationSplitting
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.ProjectiveFiltrationSplitting
open MetricCone CompleteCAT0Space ProjectiveDigitRealization EquivariantFiltrationGeometry
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N} {d : EquivariantRankMorphism a b}
  {X Y : ProjectiveDigitRealization a} {X' : ProjectiveDigitRealization b} (Φ : ApproximateProjectiveFiltration Y 0) {B : ProfileRepresentation X'} {γ : BoundedMeasurableProfile (p := p)}
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem model_map_convolution_direction {x x' z : M.F} (h : ValuedFiltration.IsOppositeFiltration (d.actOnFiltration2 x) (d.actOnFiltration2 x'))
    (hz : ValuedFiltration.IsSplitAlongFiltration x x' z) (t : ℝ≥0) : d.actOnFiltration2 (z ⊞₂ t • x) = d.actOnFiltration2 z ⊞₂ t • d.actOnFiltration2 x := by
  have k := (map_parallel_and_pairing_eq d.toRankPreservingSubspaceMorphism h hz).2.1
  simp only [EquivariantRankMorphism.actOnFiltration2] at k ⊢
  rw [map_box_eq_of_pairing_le _ (le_of_eq (by rw [rank_morphism_map_smul, cone_pairing_smul_right, cone_pairing_smul_right, k])), rank_morphism_map_smul]
theorem push_split_part_eq_box_h_zero {Y' : ProjectiveDigitRealization b} (hY : d.RelatesRealizations Y Y') :
    d.actOnFiltration2 Φ.adjustedBasisAverage = d.actOnFiltration2 Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.h 0 := by
  rw [ApproximateProjectiveFiltration.adjustedBasisAverage, model_map_convolution_direction hY.pairwise_split.symm
    (base_compatible_of_line_compatible Φ (compatible_of_pair_defect_nonpos (Φ.pairCompatibility 0 (by norm_num)))).symm, hY.2]
theorem push_sig_eq_box_V_prime {Y' : ProjectiveDigitRealization b} (hY : d.RelatesRealizations Y Y') :
    d.actOnFiltration2 Φ.sig = d.actOnFiltration2 Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.V' := by
  have hV := push_compat_V_V_prime_eq hY
  rw [ApproximateProjectiveFiltration.sig, model_map_convolution_direction (hV.1 ▸ hV.2 ▸ Y'.plane_filtrations_are_opposite.symm) Φ.reference_line_compatible_span_pair.1.symm, hV.2]
variable [IsAlgClosed K] (hM : M.totalValuation = 1) (hN : N.totalValuation = 1)
include hN in
theorem push_base_is_table_orth_succ (hX : d.RelatesRealizations X X') (hK : Φ.IsParallelCompatible X 0) (B : ProfileRepresentation X') (i : ℕ) :
    IsTableOrthogonal B (i + 1) (d.actOnFiltration2 Φ.b) := by
  intro δ
  have step := fun t => (B.transportData hN succIndexEmbedding).pairwise_split hN ((d.actOnFiltration2 Φ.b).step t) (fun v φ hφ statusFlagWeight => by
    have hv' : embedDigitVector succIndexEmbedding v ≠ 0 := fun h => statusFlagWeight (by rw [← embed_covector_apply_embed_vector succIndexEmbedding, h, map_zero])
    have opposite_pairs := X'.reversed_directions_are_opposite (hφ.embedDigitCovector succIndexEmbedding) (d := embedDigitVector succIndexEmbedding v) (by rwa [embed_covector_apply_embed_vector])
    change ValuedFiltration.IsSplitElement (X'.F (embedDigitVector succIndexEmbedding v)) (X'.H (embedDigitCovector succIndexEmbedding φ)) _
    rw [hX.F hv', hX.H (hφ.embedDigitCovector succIndexEmbedding)] at opposite_pairs ⊢
    exact (map_parallel_and_pairing_eq d.toRankPreservingSubspaceMorphism opposite_pairs ((hK.base_compatible_and_orthogonal_of_exact Φ).2 v φ hφ statusFlagWeight).1).1 t) δ (e p i) (coordinateCovector p i)
    (coordinate_covector_is_finite i) (by simp)
  have hf := ProfilePairingBounds.inner_eq_zero_of_step_inner_zero (fun t => (step t).1) (realization_mean_zero_and_norm _ (digit_basis_vector_ne_zero i))
  have hh := ProfilePairingBounds.inner_eq_zero_of_step_inner_zero (fun t => (step t).2) (dual_realization_mean_zero _ (coordinate_covector_is_finite i))
  rw [B.profile_reindex_apply, ← ProjectiveDigitRealization.f, reindex_realization_vector_basis] at hf
  rw [B.profile_reindex_apply, ← ProjectiveDigitRealization.h, reindex_realization_dual_basis] at hh
  exact ⟨(is_opposite_basis_filtrations _ (succIndexEmbedding i)).mem_parallel_set_of_pairing_add_nonneg (by rw [hf, hh, add_zero]), hf⟩
include hM in
/-- Deduces the exact norm squared of the split component and additive decomposition of H0. -/
theorem split_part_norm_sq_and_H0_eq {P : N.F} (h0 : conePairing (d.actOnFiltration2 Φ.b) P = 0) (h₁ : radialNorm P ^ 2 ≤ conePairing (d.actOnFiltration2 Φ.H₀) P)
    (h₂ : radialNorm P ^ 2 = (p + 1) ^ 2 * radialNorm (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    radialNorm Φ.adjustedBasisAverage ^ 2 = Y.S ^ 2 / 2 ∧ d.actOnFiltration2 Φ.H₀ = d.actOnFiltration2 Φ.b ⊞₂ P ∧
      conePairing (d.actOnFiltration2 Φ.H₀) (d.actOnFiltration2 Φ.b) = conePairing Φ.H₀ Φ.b := by
  have approximation_constraint : ∀ z, radialNorm (d.actOnFiltration2 z) = radialNorm z := rank_morphism_filtration_norm _
  have hQ : radialNorm (d.actOnFiltration2 Φ.b ⊞₂ P) ^ 2 = radialNorm Φ.b ^ 2 + radialNorm P ^ 2 := by rw [radial_norm_sq_box, h0, approximation_constraint]; ring
  have hx : radialNorm (d.actOnFiltration2 Φ.H₀) ^ 2 = Y.thetaSeries := by rw [approximation_constraint, Φ.reference_line_norm_sq_eq_energy]
  have lb : _ ≤ conePairing (d.actOnFiltration2 Φ.H₀) (d.actOnFiltration2 Φ.b) := pairing_le_rank_morphism_pairing _ _ _; have := inner_prod_line_base_eq_norm_sq Φ (digit_basis_vector_ne_zero 0)
  have := vector_line_norm_sq_eq_star_add hM Y; have := Φ.base_norm_sq_eq_gap_add_residual; have := Φ.half_energy_le_residual_norm_sq hM
  have eq := eq_box_of_norm_and_pairing_bounds (w := d.actOnFiltration2 Φ.H₀) ((pow_le_pow_iff_left₀ (radial_norm_nonneg _) (radial_norm_nonneg _)
    two_ne_zero).1 (by linarith)) (by linarith)
  have up := pairing_sum_le_pairing_box (d.actOnFiltration2 Φ.H₀) (d.actOnFiltration2 Φ.b) P
  have n := congrArg (fun z => radialNorm z ^ 2) eq
  rw [← eq, cone_pairing_self] at up
  exact ⟨by linarith, eq, by linarith⟩
omit [IsAlgClosed K] in
/-- Exchanges a shifted table entry and V' for the base h-component and a table pair element. -/
theorem box_pair_exchange_identity {u : N.F} (h₁ : IsTableOrthogonal B 1 u) :
    u ⊞₂ (B.filtrationEntropyProfile γ.roundProfileUp).f 1 ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.filtrationEntropyProfile γ).V' =
      u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.filtrationEntropyProfile γ).h 0 ⊞₂ B.realizeFiltration γ.roundingExcess γ.roundingShortfall 1 := by
  rw [← rounded_profile_pointwise_comparison B γ 1, V', smul_box_distrib]
  generalize ((p : ℝ≥0) + 1) / 2 = t
  have o := is_opposite_basis_filtrations (B.filtrationEntropyProfile γ) 1
  have o' := o.symm.smul t
  have k := fun {x} (hx : (B.filtrationEntropyProfile γ).IsParallelToDigitBasis 1 x) => o.symm.is_split_along_scale_pair hx.symm t
  have c := compat_orth_f_all_levels (B.compat_of_isDominated γ.roundProfileUp γ) 1 1
  have l := o.is_split_along_smul (compat_orth_h_all_levels (B.compat_of_isDominated γ γ) 1 0) t
  rw [← o'.box_assoc_of_split_along (k (o.is_split_along_box (h₁ γ).1 c)) (k l),
    ← o'.box_assoc_of_split_along (k (o.is_split_along_box (h₁ γ).1 l)) (k c)]
  congr 1
  rw [cone_box_comm, ← (is_opposite_basis_filtrations _ 1).box_assoc_of_split_along
    ((is_opposite_basis_filtrations _ 1).is_split_along_smul (compat_orth_h_all_levels (B.compat_of_isDominated γ γ.roundProfileUp) 1 0) t) (h₁ γ.roundProfileUp).1, cone_box_comm _ u]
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
  obtain ⟨e₁, e₂, e₃⟩ := split_part_norm_sq_and_H0_eq Φ hM ((hb 0 γ.roundProfileUp).2) h₁ h₂
  refine ⟨e₁, e₂, e₃, by rw [push_sig_eq_box_V_prime Φ hγ, e₂, box_pair_exchange_identity (hb 0), ← push_split_part_eq_box_h_zero Φ hγ], fun δ i hi => ?_⟩
  rcases i with _ | j; · omega
  rw [push_split_part_eq_box_h_zero Φ hγ]
  exact ((hb j).box ((isTableOrthogonal_h_of_ne B γ (Nat.succ_ne_zero j).symm).smul _)) δ
end Shukta.DigitFiltrations.ProjectiveFiltrationSplitting
end
end
end
