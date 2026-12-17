module

public import ERH.Amplification.StepBoxShearPaths

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.AdmissibleBoxSums
open Shukta Shukta.DigitFiltrations MetricCone

theorem admissible_finset_box_sum (w : ShuktaAnalyticData L) {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, IsNonpositiveOnFixedPoints (u i)) : IsNonpositiveOnFixedPoints (finsetBoxFold s u) :=
  DigitProjectionLemmas.box_fold_mem_of_closed_under_box (K := {x | IsNonpositiveOnFixedPoints x}) DigitCombination.replication_bound_zero
    (fun x hx y ↦ w.replication_bound_smul_box.2.1 x y hx) (by simpa using hu)

theorem partition_fixed_finset_box_sum (w : ShuktaAnalyticData L) {Δ : Type} {Z : DigitSampleSpace → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, DigitFiltrations.IsFixedOverVariable Z (u i)) : DigitFiltrations.IsFixedOverVariable Z (finsetBoxFold s u) :=
  (fixed_over_variable_is_closed_cone Z).1.finsetBoxFold hu

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.AdmissibleBoxSums

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.SpliceCentering
open Shukta Shukta.DigitFiltrations MetricCone
open List in
theorem splice_config_mean_eq_zero {K : Type} [Field K] (W : FilteredSubspaceSystem K) {ι : Type} [Fintype ι] {Γ : ι → Type}
    {Z : ∀ j, DigitSampleSpace → Γ j} (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : (spliceConfig W Z t).slopeMoment = 0 := by
  unfold spliceConfig
  rw [OrthogonalizationSupports.map_finset_box_eq_sum_of_additive _
    ValuedFiltration.slope_moment_zero ValuedFiltration.slope_moment_box_add]
  simp [ValuedFiltration.slope_moment_smul, partitionFiltration2_mean_eq_zero W (hL _)]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.SpliceCentering

-- <<REGION A13a>>
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusPrimeConstruction
open Shukta Shukta.DigitFiltrations MetricCone

/-- Each Frobenius stage profile is bounded decreasing, fits the extended grid, and has values at most one. -/
theorem frobenius_stage_profile_conditions (g : IsScaledIntegral) (T : ℝ) (σ : L ≃ₐ[ℚ] L) (n : ℕ) (hn : 1 ≤ n) (κ : Type) (Ps : Finset (LiftedFiltration L))
    (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) (hOriginalBoxDepthBound : ∀ α i, (S α).f i ≤ n)
    (hbelow : ∀ α i, iA α ≤ i → (S α).f i = 0) (i : FrobeniusStageIndex κ Ps n × (L ≃ₐ[ℚ] L)) :
    let a := frobeniusStageProfile g σ n iA tileEnd S i
    IsBoundedDecreasingDigitProfile n a ∧ (extendScaleGrid g T).IsLogGridStepProfile a ∧ ∀ m μ, a m μ ≤ 1 := by
  dsimp only
  have extend {a : ℕ → ℝ → ℝ≥0} (h : g.IsLogGridStepProfile a) :
      (extendScaleGrid g T).IsLogGridStepProfile a := by
    have hz m i (hi : g.K ≤ i) μ (hμ : μ ∈ g.encodedInput i) : a m μ = 0 :=
      h.2 m μ fun j hj hj' ↦ Set.disjoint_left.1 (g.disjoint_log_grid_intervals (by omega)) hj' hμ
    refine ⟨fun m i _ μ hμ μ' hμ' ↦ ?_, fun m μ hμ ↦ h.2 m μ fun i hi ↦ hμ i ?_⟩
    · by_cases hi : i < g.K
      · exact h.1 m i hi μ hμ μ' hμ'
      · rw [hz m i (by omega) μ hμ, hz m i (by omega) μ' hμ']
    · exact hi.trans_le (Nat.le_add_right ..)
  have hgen (B : StepBoxUnion g) (hB : ∀ k, B.f k ≤ n) :=
    And.intro (B.prefix_aggregate_bounded_decreasing hB)
      (And.intro (extend B.prefix_aggregate_is_log_grid_step) B.prefix_aggregate_le_one)
  rcases i with ⟨α | x, τ'⟩ <;> simp only [frobeniusStageProfile]
  · refine hgen _ fun k ↦ ?_
    simp only [galoisIndexedStepBoxes, IsScaledIntegral.intervalBlockBox]
    have := hOriginalBoxDepthBound α k
    split_ifs <;> first | omega | have := hbelow α k (by omega); omega
  · split
    · exact ⟨Cone.DigitProfileTruncation.bounded_decreasing_digit_profile_zero n,
        ⟨fun _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩, fun _ _ ↦ zero_le_one⟩
    · rename_i hσ
      refine hgen _ fun k ↦ ?_
      obtain ⟨h1, h2, h3⟩ := shear_path_depth_bounds g hσ n (iA x.2.1) (tileEnd x.2.1) (shearSplitIndex g (iA x.2.1) (liftedRationalPrime x.1.1))
        (S x.2.1) (hOriginalBoxDepthBound x.2.1) (x.2.2.1 + 1) k
      by_cases e1 : τ' = σ
      · exact e1.symm ▸ h1
      by_cases e2 : τ' = 1
      · exact e2.symm ▸ h2.trans hn
      rw [h3 τ' e2 e1]
      omega

theorem interval_profile_on_grid_of_end_le (g : IsScaledIntegral) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.IsLogGridStepProfile (g.intervalBlockDigitProfile i₀ i₁) := by
  exact g.interval_block_box_prefix_aggregate h ▸ (g.intervalBlockBox i₀ i₁).prefix_aggregate_is_log_grid_step

theorem le_and_sq_le_of_pow_ten_le {x T : ℝ} (hT : 1 ≤ T) (h : x ^ 10 ≤ T) : x ≤ T ∧ x ^ 2 ≤ T := by
  have hs : x ^ 2 ≤ T := by
    rcases le_total (x ^ 2) 1 with hx | hx
    · exact hx.trans hT
    · exact (le_self_pow₀ hx (by decide : 5 ≠ 0)).trans (by simpa [← pow_mul] using h)
  exact ⟨by nlinarith [sq_nonneg (x - 1)], hs⟩

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusPrimeConstruction
-- <</REGION A13a>>

-- <<REGION A2>>
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.IsFiniteStepPresentation
open Shukta.DigitFiltrations ShuktaAnalyticData.HasNearbyRationalFiltration

namespace RationalBoxSumBounds

/-- At the prescribed scale, the finite box sum of centered rational approximants has polynomial radius and degree bounds and linear accumulated error. -/
theorem rational_box_sum_at_polynomial_scale (w : ShuktaAnalyticData L) {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (hN : 1 ≤ N)
    (x : ι → w.W.M.F) (ω : PrimeWeightDistribution) (hω : w.HasFiniteSupportBound ω) {X β R0 B0 e0 : ℝ} (hX : 100 ≤ X) (hβ : 1 ≤ β)
    (hR0 : 1 ≤ R0) (hInputRadiusLeApproxScale : R0 ≤ X) (hNX : (N : ℝ) ≤ X)
    (hDegreeCoefficientBound : w.fieldConstant ≤ X) (he0 : 0 < e0) (hBaseErrorLeOne : e0 ≤ 1) (hInvApproxErrorLeScale : e0⁻¹ ≤ X) (hB0 : 0 ≤ B0)
    (hInputDegreeLeBetaPowEight : B0 ≤ β * X ^ 8) (hΛ : β * X ^ 20 ≤ ω.Λ) (hx0 : ∀ i ∈ s, (x i).slopeMoment = 0)
    (hx : ∀ i ∈ s, w.HasNearbyRationalFiltration (x i) R0 B0 e0) :
    w.HasNearbyRationalFiltration (finsetBoxFold s x) (X ^ 3) (β * X ^ 10) (20 * N * e0) := by
  have hr : R0 + 2 ≤ X ^ 2 := by nlinarith
  have h := w.nearby_rat_and_reduction_weighted_sum s hs hN x 1 ω hω hx0 hx
    (by simp) hR0 hB0 he0 hBaseErrorLeOne one_pos rfl
  simp at h
  refine' mono w (h _).1 (by nlinarith) _ le_rfl
  -- The degree and the prime weight both contain the same logarithmic term.
  all_goals
    grw +useKAbstract [Real.log_le_self, div_eq_mul_inv, hInvApproxErrorLeScale, hr,
      hInputDegreeLeBetaPowEight, hDegreeCoefficientBound, hNX]
    try grw [w.card_basis_index_le_field_constant.trans hDegreeCoefficientBound, ← hΛ]
    field_simp
    grw [← hX]
    linarith
  all_goals bound [w.card_basis_index_le_field_constant]

end RationalBoxSumBounds

open RationalBoxSumBounds Finset

/-- The nested box sum of the inner projective approximants is rationally approximable with outer polynomial radius and degree and inverse twentieth power error. -/
theorem rational_nested_box_sum_of_inner_lifts {cH c2 c cF : ℕ} (hc : 60 * (30 * (cH + c2 + 10)) ≤ c)
    (w : ShuktaAnalyticData L) (sc s2 : DigitApproximationScales) (g : IsScaledIntegral)
    {ι : Type} [Fintype ι] (x : ι → (L ≃ₐ[ℚ] L) → w.W.M.F) : w.HasAccurateFieldWindow c sc g → IsFrobeniusInnerScale w sc s2 g c2 cF →
    (Fintype.card ι : ℝ) ≤ sc.T ^ 4 →
    (∀ i aut, x i aut = 0 ∨ (IsNonpositiveOnFixedPoints (x i aut) ∧
      w.HasNearbyRationalFiltration (x i aut) (s2.T ^ cH) (g.β * s2.T ^ cH) (s2.T ^ (c2 + 10))⁻¹)) →
    w.HasNearbyRationalFiltration (finsetBoxFold univ fun i ↦ finsetBoxFold univ fun aut ↦ x i aut) (sc.T ^ c) (g.β * sc.T ^ c)
      (sc.T ^ 20)⁻¹ := by
  -- The outer approximation uses scale (T ^ m) ^ 3.
  set m := 30 * (cH + c2 + 10) with hmDef
  rintro ⟨-, ⟨-, -, hg, -, hw, -⟩, ⟨-, hs, -⟩, hf⟩ hi ha hx
  simp [hi.1] at hx
  have := sc.hundred_le_scale
  grw [← one_le_pow₀] at hg
  have := w.one_le_card_basis_index
  have hd := w.card_basis_index_le_field_constant
  grw [← le_self_pow₀ (le_trans _ hd)] at hf
  have hm i j (_ : j ∈ univ) := (hx i j).elim
    (· ▸ Shukta.ValuedFiltration.slope_moment_zero) (·.1.slopeMoment)
  -- Use max 1 (Fintype.card ι) to cover the empty outer family.
  refine' mono w
    (rational_box_sum_at_polynomial_scale w univ (le_max_right 1 _)
      (le_max_left ..) _ _ hs _ hg _ le_rfl
      _ _ _ ?small ?inv _ _ _
      (fun i _ ↦ w.special_fiber_digit_sum_reindex _ _ (hm i))
      (fun i _ ↦ rational_box_sum_at_polynomial_scale w univ
        (by simp [w.card_basis_index_eq_finrank, ← IsGalois.card_aut_eq_finrank])
        this _ _ hs (X := sc.T ^ m) _ hg (by bound) _ _ _
        _ _ _ _ _ _ (hm i)
        (fun j _ ↦ (hx i j).elim
          (· ▸ ⟨0, .mono .inducedConstruction (by bound) (by positivity), by rw [dist_self]; bound⟩) And.right))) _ _ ?err
  all_goals
    push_cast
    try grw [card_univ, max_le _ ha]
  case' small | err =>
    field_simp
    grw [show 20 ≤ sc.T by linarith, hd, hf]
    conv_lhs => ring_nf
  case' inv =>
    field_simp
    grw [← le_mul_of_one_le_left, ← le_self_pow₀]
  all_goals
    try positivity
    try grw [← hw, mul_pow]
    try simp [← pow_mul]
    try gcongr 2
    try grw [← le_self_pow₀]
  all_goals first | linarith | bound

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.IsFiniteStepPresentation

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates
open Shukta Shukta.DigitFiltrations MetricCone
variable {w : ShuktaAnalyticData L} {c : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA tileEnd : κ → ℕ} {S : κ → StepBoxUnion g} {q : κ → ℕ} [∀ α, NeZero (q α)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
  [∀ α, DecidableEq (Θ α)] {X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)} {V : ∀ α, DigitSampleSpace → Θ α} {Ps : Finset (LiftedFiltration L)}
  {s : κ → LiftedFiltration L → ℝ}

theorem IsFrobeniusPairingInput.input_prime_le_outer_scale (h : IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s) : ∀ p ∈ Ps, ((p.1.P : ℕ) : ℝ) ≤ sc.T := by
  intro p hp
  exact (le_self_pow₀ (by exact_mod_cast p.1.P.2.one_lt.le) w.card_basis_index_pos.ne').trans
    (h.natPrimeFactorSet p hp).2.2.1

theorem IsFrobeniusPairingInput.card_a2 (h : IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s) :
    (Fintype.card (FrobeniusStageIndex κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 / 2 := by
  have hT := sc.hundred_le_scale
  have hPs : (Ps.card : ℝ) ≤ Module.finrank ℚ L * sc.T := by
    classical
    let f (p : LiftedFiltration L) := p.1.P
    have h₁ := Finset.card_le_mul_card_image (f := f) Ps (Module.finrank ℚ L) fun P hP ↦ by
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hP
      let P := p.1.P
      haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
      have hc := card_residue_homs_eq_finrank (L := L) (P : ℕ) p.2
      haveI := Nat.finite_of_card_ne_zero (hc ▸ Module.finrank_pos.ne')
      rw [← Nat.card_eq_finsetCard, ← hc]
      refine Nat.card_le_card_of_injective (f := fun x ↦
        cast (congrArg (fun Q ↦ 𝓞 L →+* primeFieldAlgClosure Q) (Finset.mem_filter.1 x.2).2) x.1.1.ι) ?_
      rintro ⟨⟨⟨A, a⟩, _⟩, ha⟩ ⟨⟨⟨B, b⟩, _⟩, hb⟩ e
      have ea : A = p.1.P := (Finset.mem_filter.1 ha).2
      have eb : B = p.1.P := (Finset.mem_filter.1 hb).2
      subst A B
      cases (cast_inj _).1 e
      rfl
    have h₂ : (Ps.image f).card ≤ ⌊sc.T⌋₊ := by
      refine (Finset.card_le_card_of_injOn (s := Ps.image f) (t := Finset.Icc 1 ⌊sc.T⌋₊)
        (fun P : Nat.Primes ↦ (P : ℕ)) ?_ Subtype.val_injective.injOn).trans (by simp)
      intro P hP
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hP
      exact Finset.mem_Icc.2 ⟨p.1.P.2.one_lt.le, Nat.le_floor (h.input_prime_le_outer_scale p hp)⟩
    exact (show (Ps.card : ℝ) ≤ (Module.finrank ℚ L : ℝ) * (Ps.image f).card by exact_mod_cast h₁).trans
      (mul_le_mul_of_nonneg_left ((Nat.cast_le.2 h₂).trans (Nat.floor_le (by linarith))) (by positivity))
  have hd : (Module.finrank ℚ L : ℝ) * 100 ≤ sc.T := by
    rw [← w.card_basis_index_eq_finrank]
    have h0 := w.uniform_field_degree_estimates.hundred
    nlinarith [w.card_basis_index_le_field_constant, h.scale_capacity_bound.2.2.2,
      pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ w.fieldConstant) (by decide : 2 ≤ 10)]
  have hk := h.card
  have hn := sc.cast_levels_le_scaleT
  simp only [FrobeniusStageIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  push_cast
  have hB : (Ps.card : ℝ) * ((Fintype.card κ : ℝ) * (2 * sc.n + 1)) ≤ (sc.T / 100 * sc.T) * (sc.T * (2 * sc.T + 1)) := by
    gcongr
    nlinarith
  nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ sc.T) (by norm_num : 3 ≤ 4)]

/-- The number of original and auxiliary stages is at most half the fourth power of the scale under the degree and depth bounds. -/
theorem IsFrobeniusPairingInput.frobenius_stage_card_le_pow_four (h : IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s) (hT : (10 : ℝ) ^ 20 ≤ sc.T)
    (hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10)) (hn : (sc.n : ℝ) ≤ sc.T) :
    (Fintype.card (FrobeniusStageIndex κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 / 2 :=
  h.card_a2

private theorem IsFrobeniusPairingInput.scale_lower_bounds
    (h : IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s) :
    1 ≤ g.β ∧ 100 ≤ g.β * sc.T ∧ 1 ≤ sc.Y ^ sc.n := by
  have hT := sc.hundred_le_scale
  have hβ := (one_le_pow₀ (by linarith)).trans h.scale_capacity_bound.1.2.2.2.1
  exact ⟨hβ, by nlinarith, one_le_pow₀ (by linarith [sc.digit_base_log_and_length_bounds.1])⟩

private theorem IsFrobeniusPairingInput.rounding_bounds_a2
    (h : IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s) (p : Ps) :
    let Γ := ceilingPrimePower (liftedRationalPrime p.1) (frobeniusRoundingThreshold g sc.T)
    (g.β * sc.T) ^ 3 ≤ (Γ : ℝ) ∧ (Γ : ℝ) ≤ (g.β * sc.T) ^ 4 ∧ 0 < Γ := by
  have hT := sc.hundred_le_scale
  obtain ⟨hβ, hb, -⟩ := h.scale_lower_bounds
  have h0 : 1 < frobeniusRoundingThreshold g sc.T := one_lt_pow₀ (by linarith) (by decide)
  obtain ⟨h1, h2, _⟩ := ceiling_prime_power_bounds p.1.1.P.2.two_le h0
  refine ⟨h1, h2.le.trans ?_, by exact_mod_cast zero_lt_one.trans (h0.trans_le h1)⟩
  have hp := (h.input_prime_le_outer_scale p.1 p.2).trans
    (le_mul_of_one_le_left (by linarith) hβ)
  unfold frobeniusRoundingThreshold
  rw [pow_succ' (g.β * sc.T) 3]
  gcongr

/-- The available size margin absorbs rounding loss and leaves the rounded stage modulus above the required projective threshold. -/
theorem required_a2 {B Y Γ q sd A : ℝ} {n j c cH : ℕ} (hB : 100 ≤ B) (hY : 1 ≤ Y ^ n) (hRoundingPowerGeOne : 1 ≤ Γ)
    (hRoundingPowerLeFourth : Γ ≤ B ^ 4) (hj : j ≤ 2 * n + 1) (hc : 30 * cH + 40 ≤ c) (hA : A ≤ Y ^ n * B ^ (30 * cH))
    (hq : Y ^ n * B ^ (c * (n + 1)) ≤ q) (hs : q - Γ ^ (n + 3) * Γ ^ j ≤ sd * Γ ^ j) : A ≤ sd := by
  have hB1 : 1 ≤ B := by linarith
  have hg (r : ℕ) : Γ ^ r ≤ B ^ (4 * r) := by rw [pow_mul]; gcongr
  obtain ⟨e, he⟩ : ∃ e, e = 30 * cH + 4 * (n + 3 + j) := ⟨_, rfl⟩
  have h₁ : A * Γ ^ j ≤ Y ^ n * B ^ e := by
    grw [hA, hg, mul_assoc, ← pow_add]
    gcongr
    omega
  have h₂ : Γ ^ (n + 3) * Γ ^ j ≤ Y ^ n * B ^ e := by
    grw [← pow_add, hg]
    exact (pow_le_pow_right₀ hB1 (by omega)).trans (le_mul_of_one_le_left (by positivity) hY)
  have h₃ : 2 * (Y ^ n * B ^ e) ≤ q := calc
    _ ≤ Y ^ n * B ^ (e + 1) := by
      rw [pow_succ', mul_left_comm]
      gcongr
      linarith
    _ ≤ q := le_trans (by gcongr; nlinarith) hq
  refine le_of_mul_le_mul_right ?_ (pow_pos (by linarith) j : 0 < Γ ^ j)
  linarith

theorem IsFrobeniusPairingInput.stage_moduli_fit (hH : IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s) {cF : ℕ} (hc : 30 * cF + 100 ≤ c)
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) (γ : FrobeniusStageIndex κ Ps sc.n) :
    let Q := frobeniusStageModulus (Ps := Ps) g sc.T sc.n q γ
    Q ≠ 0 ∧ sc.Y ^ sc.n * (g.β * sc.T ^ 30) ^ cF ≤ Q ∧
      (Fintype.card w.D : ℝ) * Real.log Q ≤ sc.T := by
  intro Q
  let B := g.β * sc.T
  obtain ⟨hβ, hB, hY⟩ := hH.scale_lower_bounds
  have hB1 : 1 ≤ B := by linarith
  have key : sc.Y ^ sc.n * B ^ (30 * cF) ≤ (Q : ℝ) ∧
      ∃ a, Q ≤ q a := by
    rcases γ with a | ⟨p, a, j⟩
    · exact ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1
        (le_trans (by omega : 30 * cF ≤ c) (Nat.le_mul_of_pos_right c (Nat.succ_pos _)))) (by linarith)).trans (hH.side a), a, le_rfl⟩
    · obtain ⟨-, hΓ4, hΓ⟩ := hH.rounding_bounds_a2 p
      obtain ⟨hb1, hb2⟩ := rounded_modulus_scaled_bounds (liftedRationalPrime p.1) (frobeniusRoundingThreshold g sc.T) sc.n (q a) (j.1 + 1)
      push_cast [roundingBlockSize] at hb2
      exact ⟨required_a2 (cH := cF) (j := j.1 + 1) hB hY (by exact_mod_cast hΓ) hΓ4 j.2 (by omega) le_rfl (hH.side a) hb2, a,
        (Nat.le_mul_of_pos_right _ (pow_pos hΓ _)).trans hb1⟩
  obtain ⟨hM, a, hle⟩ := key
  have hpos := (mul_pos (zero_lt_one.trans_le hY) (pow_pos (zero_lt_one.trans_le hB1) (30 * cF))).trans_le hM
  refine ⟨by exact_mod_cast hpos.ne', le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) hM,
    (mul_le_mul_of_nonneg_left (Real.log_le_log hpos (by exact_mod_cast hle)) (by positivity)).trans (hq a)⟩
  rw [pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  dsimp only [B]
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ (by norm_num)) (by positivity)


private theorem realization_admissible {Q : κ → ℕ} [∀ γ, NeZero (Q γ)] {a : κ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {e : ℝ}
    (Λ : w.GradedSubspaceFamily sc κ Q a e) {X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (Q γ)}
    (hX : IsLocallyUniform (fun o γ ↦ X γ o)) :
    IsNonpositiveOnFixedPoints (Λ.toRealCoordinates X) ∧ IsFixedOverVariable (fun o γ ↦ X γ o) (Λ.toRealCoordinates X) := by
  have hu := (locally_uniform_pi_iff.1 hX).1
  exact (isBoxSubcone_replicationBound_fixed (h := w.toNumberFieldLocalShuktaData) _).finsetBoxFold
    (s := Finset.univ) fun γ _ ↦ ⟨Λ.replication_bound γ _ (hu γ), (Λ.fix γ _ (hu γ)).mono (fun _ _ e ↦ congrFun e γ)⟩

private theorem component_rank_budget (w : ShuktaAnalyticData L) (sc : DigitApproximationScales)
    (hF : w.fieldConstant ^ 10 ≤ sc.T) :
    2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 ≤ sc.T ^ 2 := by
  have hT := sc.hundred_le_scale
  have h1 : 1 ≤ w.fieldConstant := by linarith [w.uniform_field_degree_estimates.hundred]
  have hd := (pow_le_pow_left₀ (Nat.cast_nonneg _) w.card_basis_index_le_field_constant 4).trans
    ((pow_le_pow_right₀ h1 (by decide : 4 ≤ 10)).trans hF)
  have hD : (Fintype.card w.D : ℝ) ^ 2 ≤ sc.T / 10 := by
    nlinarith only [hd, hT, sq_nonneg ((Fintype.card w.D : ℝ) ^ 2 - 10)]
  rw [mul_assoc]
  grw [sc.depth_mul_log_endpoint_le, hD]
  nlinarith only [hT]

private theorem inverse_frobenius_exponent_bounds (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {T : ℝ}
    (h : (liftedRationalPrime p : ℝ) ^ Fintype.card w.D ≤ T) :
    1 ≤ inverseFrobeniusExponent p ∧ inverseFrobeniusExponent p ≤ T := by
  have hp : (1 : ℝ) ≤ (liftedRationalPrime p : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hd : liftedResidueDegree p ≤ Fintype.card w.D := by
    rw [w.card_basis_index_eq_finrank]
    exact (residue_norm_prime_pow_and_degree p).2.2
  exact ⟨one_le_pow₀ hp, (pow_le_pow_right₀ hp ((Nat.sub_le ..).trans hd)).trans h⟩

open Classical in
/-- Marks all original stages and auxiliary stages with a nonidentity automorphism and a nonterminal stage index. -/
def active_a2 {κ : Type} {Ps : Finset (LiftedFiltration L)} (σ : L ≃ₐ[ℚ] L) (n : ℕ) : FrobeniusStageIndex κ Ps n → Prop
  | Sum.inl _ => True
  | Sum.inr x => σ ≠ 1 ∧ x.2.2 ≠ Fin.last (2 * n)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates
-- <</REGION A2>>

-- <<REGION A13b>>
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates
open Shukta Shukta.DigitFiltrations MetricCone

open Sum in
/-- Sufficient capacity yields the joint Frobenius lift realization and compatible local contexts at every selected prime. -/
theorem exists_frobenius_pairing_data (hH : HasStepDigitPatternLifts L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) : ∃ frobeniusExponentThreshold : ℕ, c₂ ≤ frobeniusExponentThreshold ∧ ∀ cF : ℕ, frobeniusExponentThreshold ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' ↦ (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (V : ∀ α, DigitSampleSpace → Θ α) (Ps : Finset (LiftedFiltration L)) (s : κ → LiftedFiltration L → ℝ),
      IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s →
    Nonempty (FrobeniusPairingData w c c₂ cF sc g σ iA tileEnd S q J X V Ps) := by
  obtain ⟨cH, hGridScaleComparison, hP⟩ := exists_projective_lifts_at_inner_scale hH c₂ hc₂
  refine ⟨cH + 10, by omega, fun cF hcF ↦ ?_⟩
  obtain ⟨c1, hc1⟩ := hP cF hcF
  obtain ⟨c5, hS⟩ := exists_frobenius_inner_scale (L := L) c₂ cF (by omega)
  refine ⟨max c1 (max (30 * cF + 100) (max (60 * (30 * (cH + c₂ + 10))) c5)), fun c hc w sc g σ κ _ _ iA tileEnd S q _ J Θ _ _ _ X V Ps s h ↦ ?_⟩
  obtain ⟨s2, hI⟩ := hS w sc g (ShuktaAnalyticData.HasAccurateFieldWindow.mono w (by omega) h.scale_capacity_bound) h.eta
  let T := sc.T
  let n := sc.n
  let d := (Fintype.card w.D : ℝ)
  let ι := FrobeniusStageIndex κ Ps n
  let Qs : ι → ℕ := frobeniusStageModulus g T n q
  let A : ι × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := frobeniusStageProfile g σ n iA tileEnd S
  have hpc := FrobeniusPrimeConstruction.frobenius_stage_profile_conditions g T σ n sc.one_le_digit_depth κ Ps iA tileEnd S h.depth h.below
  have hMod := h.stage_moduli_fit (cF := cF) (by omega) fun α ↦ (J α 1).log_modulus_le_budget
  obtain ⟨s1, ⟨hw1, hn1, hlo₁, hy1⟩, ht1, htau1, he1, hee, hg1, hg2, hlog, hPairs⟩ :=
    hc1 c (by omega) w sc s2 g h.scale_capacity_bound h.eta hI
  have hi := hI
  obtain ⟨⟨hw2, hn2, -, hy2, ht2⟩, he2, ⟨htau2, hτβ, -⟩, -, -, hwacc⟩ := hi
  rw [← ht2] at hMod
  have hT : 100 ≤ T := sc.hundred_le_scale
  have hT0 : 1 ≤ T := by linarith
  have hTi : T ≤ s2.T := ht2 ▸ le_self_pow₀ hT0 (by decide)
  obtain ⟨hβ, hb, hY⟩ := h.scale_lower_bounds
  have hF := h.scale_capacity_bound.2.2.2
  have hfc := FrobeniusPrimeConstruction.le_and_sq_le_of_pow_ten_le hT0 hF
  have hd : d ≤ T := w.card_basis_index_le_field_constant.trans hfc.1
  let Dg : ℝ := Fintype.card (L ≃ₐ[ℚ] L)
  have hGal : Dg ≤ T := by
    dsimp only [Dg]
    rwa [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, ← w.card_basis_index_eq_finrank]
  have hpow : sc.Y ^ n * (g.β * s2.T) ^ cH ≤ sc.Y ^ n * (g.β * s2.T) ^ cF := by
    have : 1 ≤ g.β * s2.T := by bound
    gcongr
    omega
  have budgets {M : ℕ} (hM : (M : ℝ) ≤ T ^ 5) :
      (M : ℝ) * s1.e + s2.e / 2 ≤ 1 / 10 ∧ 3600 * M * s1.e ≤ s2.e ∧ (M : ℝ) ≤ Real.exp s2.T ∧
        (50 * w.fieldConstant * (M : ℝ) ^ 2 * s2.T) ^ 2 * s1.G ≤ s2.G ∧ (s2.T ^ 5)⁻¹ ≤ 1 ∧
        1000 * Dg ^ 2 * s1.e * s2.T ^ 2 ≤ (s2.T ^ 5)⁻¹ ∧ w.fieldConstant ≤ s2.T := by
    have hp k (hk : k ≤ 30) : T ^ k ≤ s2.T := ht2 ▸ pow_le_pow_right₀ hT0 hk
    have ht : 10000 ≤ T ^ 2 := by nlinarith only [hT]
    have hGG := (by linarith [s1.hundred_le_scale] : 0 ≤ s1.T).trans s1.scale_le_size_bound
    have h2 := ht.trans (hp 2 (by decide))
    have h21 : 1 ≤ s2.T := by linarith
    have he0 := s1.entropy_drop_pos.le
    have he : s1.e * s2.T ^ 10 = s2.e := by
      rw [he1, he2, pow_add]; field_simp
    have hn' := hM.trans (hp 5 (by decide))
    have hb : 3600 * (M : ℝ) * s1.e ≤ s2.e := by
      rw [← he, mul_comm s1.e]
      gcongr
      grw [← pow_le_pow_right₀ h21 (by decide : 2 ≤ 10)]
      nlinarith only [h2, hn']
    refine ⟨by linarith only [hb, s2.error_le_scale_bound,
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10000) h2],
      hb, hn'.trans (by linarith only [Real.add_one_le_exp s2.T]), ?_,
      inv_le_one_of_one_le₀ (one_le_pow₀ h21), ?_, hfc.1.trans hTi⟩
    · have hnorm : 2500 * w.fieldConstant ^ 2 * (M : ℝ) ^ 4 ≤ s2.T := calc
        _ ≤ T ^ 2 * T * (T ^ 5) ^ 4 := by gcongr <;> linarith only [ht, hfc.2]
        _ = T ^ 23 := by ring
        _ ≤ _ := hp 23 (by decide)
      nlinarith only [hg2, mul_le_mul_of_nonneg_right hnorm (show 0 ≤ s2.T ^ 2 * s1.G by positivity)]
    · have hGal' : 1000 * Dg ^ 2 ≤ s2.T ^ 3 := calc
        _ ≤ T ^ 2 * T ^ 2 := by gcongr; linarith only [ht]
        _ = T ^ 4 := by ring
        _ ≤ s2.T := hp 4 (by decide)
        _ ≤ _ := le_self_pow₀ h21 (by decide)
      have he1 : s1.e ≤ (s2.T ^ 10)⁻¹ :=
        he1.symm ▸ inv_anti₀ (by positivity) (pow_le_pow_right₀ h21 (by omega))
      calc 1000 * Dg ^ 2 * s1.e * s2.T ^ 2 ≤ s2.T ^ 3 * (s2.T ^ 10)⁻¹ * s2.T ^ 2 := by gcongr
        _ = _ := by field_simp
  let g' := extendScaleGrid g T
  have hK : ∀ p ∈ Ps, ∃ K : FrobeniusPrimeContext w c₂ cF s2 g' T σ p κ,
      K.iA = iA ∧ K.Γ = ceilingPrimePower (liftedRationalPrime p) (frobeniusRoundingThreshold g T) ∧
        K.AreFrobeniusProfilesAdmissible Qs A := by
    intro p hp
    obtain ⟨hScaledTwistIdentity, hComplexityLtSelectedPrime, hBlockFactorEq, -⟩ := h.natPrimeFactorSet p hp
    let Q := inverseFrobeniusExponent p
    obtain ⟨hQHeightPos, hLevelGadgetBounds⟩ := inverse_frobenius_exponent_bounds w p hBlockFactorEq
    have hidx α := (h.tiles α).1.trans (h.tiles α).2
    have hfl := (Nat.floor_mono (div_le_div_of_nonneg_right
      (Real.log_le_log (by linarith) hLevelGadgetBounds) g.log_step_pos.le)).trans (Nat.floor_le_ceil _)
    have htop (α : κ) : residueWindowEnd g' (iA α) Q ≤ g'.K :=
      (Nat.sub_le ..).trans (Nat.add_le_add (hidx α) hfl)
    let a₀ α := residueWindowProfile g' (iA α) Q
    have hpr α := (residue_window_profile_bounds g' (iA α) hQHeightPos).2
    have hSingleProfileBound α := Cone.DigitAssemblyMidpoints.bounded_decreasing_profile_mono_depth (hpr α).1 sc.one_le_digit_depth
    let U : w.ApproximateProjectivePairFamily s1 σ κ a₀ g.β cF :=
      ⟨fun α N _ hN hlogN ↦ (hPairs σ _ N (hSingleProfileBound α)
        (FrobeniusPrimeConstruction.interval_profile_on_grid_of_end_le _ (htop α)) (hpr α).2.1
        (hpow.trans (by simpa [hy1, hn1, ht1] using hN)) (ht1 ▸ hlogN)).choose⟩
    obtain ⟨hε, he, hN, hG, hP5, ho, hc'⟩ := budgets (h.card.trans (le_self_pow₀ hT0 (by decide)))
    have hTermBitBound : U.IsDiscriminantCoprimePrime s2 (s2.T ^ 5)⁻¹ :=
      ShuktaAnalyticData.ApproximateProjectivePairFamily.admissible_of_realization w U hwacc.2.2.1.prime_support_in_coordinates
        (ht1.symm ▸ hc') (hw1.trans hw2.symm) (hn1.trans hn2.symm) htau1
        (hy1.trans hy2.symm) ht1.ge (fun α ↦ hn2.symm ▸ hSingleProfileBound α)
        hε he hlog hN hG hP5 (ht1.symm ▸ ho)
    have hb := h.rounding_bounds_a2 ⟨p, hp⟩
    refine ⟨⟨hwacc, by omega, ht2, hT, h.eta, hF, hScaledTwistIdentity, hComplexityLtSelectedPrime, hBlockFactorEq,
      h.card, by simpa [hn2, hy2] using sc.depth_mul_log_endpoint_le, iA, htop, ?_, s1,
      ⟨hw1.trans hw2.symm, hn1.trans hn2.symm, hy1.trans hy2.symm, ht1, htau1⟩,
      U, hTermBitBound, _, ⟨_, rfl⟩, hb.1, hb.2.1⟩, rfl, rfl, ?_, ?_⟩
    · exact fun α ↦ (gridLevel_mono g (hidx α)).trans (mul_le_mul_of_nonneg_left h.scale_capacity_bound.2.1.2.1 g.base_scale_pos.le)
    · exact hn2.symm ▸ hpc
    · intro γ
      refine ⟨(hMod γ).1, ?_, (hMod γ).2.2⟩
      change s1.Y ^ s1.n * (g.β * s1.T) ^ (cF : ℝ) ≤ _
      simpa only [hy1, hn1, ht1, Real.rpow_natCast] using (hMod γ).2.1
  choose K hK using hK
  classical
  haveI : ∀ γ, NeZero (Qs γ) := fun γ ↦ ⟨(hMod γ).1⟩
  obtain ⟨D, instD, decD, Z, Y, hu, hinl, hYZ, huY⟩ :=
    IsFiniteStepPresentation.extended_sample_modulus_bounds w g T n Ps q X V h.unitIntervalMeasure
  have huY' := (locally_uniform_pair_iff.1 huY).1
  have hUY := (locally_uniform_pi_iff.1 huY').1
  have ht (α : κ) : 10 * d * sc.Y ^ n ≤ s2.τ * q α := by
    have hc' : 2 ≤ c * (n + 1) := by nlinarith [sc.one_le_digit_depth, show 1 ≤ c by omega]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hτβ (by positivity))
    apply (le_inv_mul_iff₀ (by linarith : 0 < g.β)).2
    refine le_trans (b := sc.Y ^ n * (g.β * T) ^ 2) ?_ ?_
    · nlinarith only [mul_le_mul_of_nonneg_left
        (show g.β * (10 * d) ≤ (g.β * T) ^ 2 by
          grw [hd, pow_two]
          nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ g.β * T by positivity)]) (show 0 ≤ sc.Y ^ n by positivity)]
    · exact (by gcongr <;> linarith : sc.Y ^ n * (g.β * T) ^ 2 ≤ _).trans (h.side α)
  have hω : w.HasFiniteSupportBound s2.ω := hwacc.2.2.1.prime_support_in_coordinates
  let F : Finset (ι × (L ≃ₐ[ℚ] L)) := Finset.univ.filter fun i ↦ active_a2 σ n i.1
  have ha0 : ∀ i ∉ F, A i = 0 := by
    rintro ⟨a | ⟨p, a, j⟩, τ⟩ hi
    · exact (hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, trivial⟩)).elim
    · by_cases hσ : σ = 1
      · simp [A, frobeniusStageProfile, hσ]
      · have hj : j = Fin.last (2 * n) := by
          by_contra hj
          exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ, hj⟩)
        subst j
        ext m μ
        simp [A, n, frobeniusStageProfile, hσ, StepBoxUnion.prefixAggregate,
          shear_path_terminal_depth_zero _ _ _ _ _ _ _ (h.depth a)]
  choose J0 hJ0 using fun α aut ↦
    ShuktaAnalyticData.HasApproximateProjectivePair.rescaleRank w (J α aut) hw1 hn1 hlo₁ hy1 (hTi.trans ht1.ge) hee hg1
      (htau1.symm ▸ htau2) (by simpa [htau1, hy1, hn1] using ht α)
  choose J1 hJ1 using fun (x : Ps × κ × Fin (2 * n + 1)) aut ↦
    hPairs aut (A (inr x, aut)) (Qs (inr x)) (hpc _).1 (hpc _).2.1 (hpc _).2.2
      (hpow.trans (hMod (inr x)).2.1) ((hMod (inr x)).2.2.trans hTi)
  let J' (γ : ι) (aut : L ≃ₐ[ℚ] L) : w.HasApproximateProjectivePair s1 aut (Qs γ) (A (γ, aut)) :=
    match γ with
    | inl α => J0 α aut
    | inr x => J1 x aut
  let pairs (i : F) := J' i.1.1 i.1.2
  have hCopySupportControl : (F.card : ℝ) ≤ T ^ 5 := by
    refine (Nat.cast_le.2 (Finset.card_le_univ F)).trans ?_
    push_cast [Fintype.card_prod]
    nlinarith only [mul_le_mul h.card_a2 hGal (by positivity) (by positivity)]
  obtain ⟨hε, he, hN, hG, hSourceIndexRelation, ho, hc'⟩ := budgets hCopySupportControl
  obtain ⟨Λ, hStepEstimate, hVanishing⟩ := ShuktaAnalyticData.GradedSubspaceFamily.exists_realization_of_projective_pairs w (sc := s2) (sc' := s1) F ha0 pairs hω (ht1.symm ▸ hc')
    (hw1.trans hw2.symm) (hn1.trans hn2.symm) htau1 (hy1.trans hy2.symm) ht1.ge (fun i => by rw [hn2]; exact (hpc i).1)
    hε he hlog hN hG hSourceIndexRelation (ht1.symm ▸ ho)
  obtain ⟨hsplit, hadm, hnorm, -⟩ :=
    IsFiniteStepPresentation.GradedSubspaceFamily.realization_split_norm_sq_eq Λ Y huY'
  have hfix := IsFiniteStepPresentation.GradedSubspaceFamily.aux_realization_fixed_of_factors Λ Y huY' Z hYZ
  let y (x : Ps × κ × Fin (2 * n + 1)) (aut : L ≃ₐ[ℚ] L) :=
    if hm : (inr x, aut) ∈ F then (pairs ⟨_, hm⟩).Y (Y (inr x)) else 0
  have hy x : Λ.part (inr x) (Y (inr x)) = finsetBoxFold Finset.univ (y x) := by
    rw [hStepEstimate]
    unfold ShuktaAnalyticData.projectiveComponentBoxSum
    refine finset_box_fold_congr_on fun aut _ ↦ ?_
    by_cases hm : (inr x, aut) ∈ F <;> simp [y, hm]
  have hy' x aut : y x aut = 0 ∨ (IsNonpositiveOnFixedPoints (y x aut) ∧
      w.HasNearbyRationalFiltration (y x aut) (s2.T ^ cH) (g.β * s2.T ^ cH) (s2.T ^ (c₂ + 10))⁻¹) := by
    dsimp only [y]
    split
    next hm =>
      exact .inr ⟨(pairs ⟨_, hm⟩).replication_bound _ (hUY _), he1 ▸ hJ1 x aut _ (hUY _)⟩
    · exact .inl rfl
  let z := finsetBoxFold Finset.univ fun i ↦ Λ.part (inr i) (Y (inr i))
  have hz := finset_box_fold_congr_on (s := Finset.univ) fun i _ ↦ hy i
  have hcard : (Fintype.card (Ps × κ × Fin (2 * n + 1)) : ℝ) ≤ T ^ 4 := by
    have hd := h.card_a2
    simp only [FrobeniusStageIndex, Fintype.card_sum, Nat.cast_add] at hd
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card κ)]
  have hY0 : 0 ≤ Real.log sc.Y := Real.log_nonneg (by linarith [sc.digit_base_log_and_length_bounds.1])
  have hB := (component_rank_budget w sc hF).trans (pow_le_pow_right₀ hT0 (by decide : 2 ≤ 4))
  have happrox := IsFiniteStepPresentation.rational_nested_box_sum_of_inner_lifts (cH := cH)
    (by omega : 60 * (30 * (cH + c₂ + 10)) ≤ c) w sc s2 g y h.scale_capacity_bound hI hcard hy'
  have hbase : (finsetBoxFold Finset.univ fun α ↦ Λ.part (inl α) (Y (inl α))) = w.boxGaloisLiftFamilies J X := by
    simp only [ShuktaAnalyticData.boxGaloisLiftFamilies, hStepEstimate,
      ShuktaAnalyticData.projectiveComponentBoxSum, ShuktaAnalyticData.boxGaloisLifts]
    refine finset_box_fold_congr_on fun α _ ↦ finset_box_fold_congr_on fun aut _ ↦ ?_
    rw [dif_pos (Finset.mem_filter.2 ⟨Finset.mem_univ _, trivial⟩ : (inl α, aut) ∈ F), hinl α]
    exact congrFun (hJ0 α aut) _
  have hsq : radialNorm z ^ 2 ≤ (T ^ 4) ^ 2 := by
    dsimp only [z]
    rw [hnorm]
    refine (Finset.sum_le_card_nsmul _ _ (2 * d ^ 2 * n * Real.log sc.Y + 1) fun i _ => ?_).trans ?_
    · have := Λ.radial_norm_sq_eq_weighted_rank_sum (inr i) (Y (inr i)) (hUY (inr i))
      rwa [hn2, hy2] at this
    · rw [Finset.card_univ, nsmul_eq_mul]
      nlinarith only [mul_le_mul hcard hB (by positivity) (by positivity)]
  refine ⟨⟨s2, hI, ⟨D, Z, hu, z, hadm, hfix,
    (pow_le_pow_iff_left₀ (radial_norm_nonneg _) (by positivity) two_ne_zero).1 hsq,
    by simpa only [z, hz] using happrox, Y, hinl, hYZ, huY, Λ, ?_, ?_⟩,
    K, fun p hp ↦ (hK p hp).1, fun p hp ↦ (hK p hp).2.1, fun p hp ↦ (hK p hp).2.2⟩⟩
  · rw [hsplit, hbase]
  · exact fun p α ↦ hVanishing _ fun aut hm ↦ ((Finset.mem_filter.1 hm).2 : σ ≠ 1 ∧ _ ≠ _).2 rfl

/-- Computes the local pairing of the corrected realization with side information against the weighted residue and side sample splice. -/
def frobeniusLocalPairing (w : ShuktaAnalyticData L) {sc : DigitApproximationScales} {κ : Type} [Fintype κ] {q : κ → ℕ} [∀ α, NeZero (q α)]
    {a : κ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (a α)) (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α))
    {Θ : κ → Type} (V : ∀ α, DigitSampleSpace → Θ α) (BucketPayloadArray : w.W.M.F) (s : κ → LiftedFiltration L → ℝ) (p : LiftedFiltration L) : ℝ :=
  (w.toPlaceEmbedding p).b ((w.boxGaloisLiftFamilies J X ⊞₂ BucketPayloadArray) ⊞₂ kernelPartitionFiltration w.W (fun o α ↦ V α o))
    ((w.toPlaceEmbedding p).centeredFiltrationLift (spliceConfig w.W (fun α o ↦ (p.1.ι (w.liftBasisVariable 1 (X α) o), V α o)) (fun α ↦ (s α p).toNNReal)))

/-- Sums the weighted residue and side-sample entropy costs and the scale-dependent Frobenius approximation errors. -/
def frobeniusPairingError (sc : DigitApproximationScales) (g : IsScaledIntegral) {κ : Type} [Fintype κ] (iA : κ → ℕ) (Θ : κ → Type) [∀ α, Fintype (Θ α)]
    (s : κ → LiftedFiltration L → ℝ) (p : LiftedFiltration L) : ℝ :=
  ∑ α, (s α p * (Real.log (p.1.P : ℕ) + Real.log (Fintype.card (Θ α)) + 3 * g.η) +
    200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) + g.β / sc.T

/-- Splices the partitions obtained from the residue samples with the specified weights. -/
def residueSampleSplice (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {κ : Type} [Fintype κ] {N : κ → ℕ} (Y : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α))
    (t : κ → ℝ≥0) : w.W.M.F :=
  spliceConfig w.W (fun α o ↦ p.1.ι (w.liftBasisVariable 1 (Y α) o)) t

/-- Reduces the integral lift of a modular basis sample at the selected lifted prime. -/
def reduceModularSample (p : LiftedFiltration L) {w : ShuktaAnalyticData L} {N : ℕ} (Z : DigitSampleSpace → modularBasisCoordinates w.D N) : DigitSampleSpace → primeFieldAlgClosure p.1.P :=
  fun o ↦ p.1.ι (w.liftBasisVariable 1 Z o)

/-- Relates two component profiles by a unit depth drop in a specified window at one automorphism with unit weights and identical remaining boxes. -/
def IsProfileDropAtAutomorphism {g : IsScaledIntegral} {ν : Type} (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (x y : ν) (τ : L ≃ₐ[ℚ] L)
    (lo hi : ℝ) : Prop :=
  ∃ A B : (L ≃ₐ[ℚ] L) → StepBoxUnion g, (∀ τ', a (x, τ') = (A τ').prefixAggregate) ∧ (∀ τ', a (y, τ') = (B τ').prefixAggregate) ∧
    (∀ τ', τ' ≠ τ → B τ' = A τ') ∧ (∀ i, (A τ).φ i = 1) ∧ IsUnitDepthDropOnWindow (A τ) (B τ) lo hi

/-- Embeds the weighted splice of selected residue samples into the local place. -/
def localResidueSplicePoint (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {κ ν : Type} [Fintype κ] {coordinateModuli : ν → ℕ} (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ))
    (pos : κ → ν) (s : κ → ℝ≥0) : (w.toPlaceEmbedding p).T.toShiftedLatticeSystem.X :=
  (w.toPlaceEmbedding p).centeredFiltrationLift (spliceConfig w.W (fun α ↦ reduceModularSample p (X (pos α))) s)

/-- Splices the selected residue samples with the given weights in the reduced filtration system. -/
def fiberResidueSplice (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {κ ν : Type} [Fintype κ] {coordinateModuli : ν → ℕ} (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ))
    (pos : κ → ν) (t : κ → ℝ≥0) : (w.A.res p.1.P).M.F :=
  spliceConfig (w.A.res p.1.P) (fun α ↦ reduceModularSample p (X (pos α))) t

open Classical in
/-- Adds the lifted auxiliary modular sample at each index hit by the selection map and keeps the other samples unchanged. -/
def shiftSelectedModularSamples (w : ShuktaAnalyticData L) {κ ν : Type} {coordinateModuli : ν → ℕ} (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (pos : κ → ν) {ω : ℕ}
    (W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω) : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ) :=
  fun γ ↦ if h : ∃ α, pos α = γ then w.translateBasisVariable 1 (X γ) (w.liftBasisVariable 1 (W h.choose)) else X γ

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates
-- <</REGION A13b>>

-- <<REGION B>>
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.IndependentSideSampleSplicing
open Shukta Shukta.DigitFiltrations MetricCone
/-- Combines two sample families into a single dependent family indexed by the disjoint sum. -/
def sumIndexedSampleFamily {κ : Type} {Γ Θ : κ → Type} (E : ∀ α, DigitSampleSpace → Γ α) (V : ∀ α, DigitSampleSpace → Θ α) :
    ∀ j : κ ⊕ κ, DigitSampleSpace → Sum.elim Γ Θ j
  | .inl α => E α
  | .inr α => V α

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.IndependentSideSampleSplicing

namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}

end ShuktaAnalysis.Field

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone
namespace ShuktaAnalyticData
variable (w : ShuktaAnalyticData L)

/-- The pairing after adjoining the side sample on both sides is bounded by the base pairing plus the sum of the weighted side log cardinalities. -/
theorem local_pairing_side_information_bound (p : LiftedFiltration L) {Γ₁ : Type} {W₁ : DigitSampleSpace → Γ₁} (hW₁ : Loc W₁) {κ : Type} [Fintype κ] [DecidableEq κ]
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] {V : ∀ α, DigitSampleSpace → Θ α} (hV : IsLocallyUniform fun o α ↦ V α o)
    (hVW : Indep (fun o α ↦ V α o) W₁) {Λ : w.W.M.F} (hΛ : IsNonpositiveOnFixedPoints Λ) (hBaseFiltrationFixedBySample : DigitFiltrations.IsFixedOverVariable W₁ Λ)
    {Γ : κ → Type} {E : ∀ α, DigitSampleSpace → Γ α} (hE : ∀ α, IsDeterminedBy (E α) W₁) (hRestrictedFamilyUniform : IsIndependentDigitFamily E) (s : κ → ℝ≥0) :
    (w.toPlaceEmbedding p).b (Λ ⊞₂ kernelPartitionFiltration w.W fun o α ↦ V α o)
        ((w.toPlaceEmbedding p).centeredFiltrationLift (spliceConfig w.W (fun α ↦ commonRefinement (E α) (V α)) s)) ≤
      (w.toPlaceEmbedding p).b Λ ((w.toPlaceEmbedding p).centeredFiltrationLift (spliceConfig w.W E s)) +
        ∑ α, (s α : ℝ) * Real.log (Fintype.card (Θ α)) := by
  classical
  let h := w.toNumberFieldLocalShuktaData
  let P {Δ : Type} (Z : DigitSampleSpace → Δ) := kernelPartitionFiltration w.W Z
  let b y z := (w.toPlaceEmbedding p).b y ((w.toPlaceEmbedding p).centeredFiltrationLift z)
  let z := spliceConfig w.W (fun α ↦ commonRefinement (E α) (V α)) s
  obtain ⟨hVU, hVI⟩ := locally_uniform_pi_iff.1 hV
  have hVf (α : κ) : IsDeterminedBy (V α) (fun o α ↦ V α o) := fun _ _ e ↦ congrFun e α
  have hi (α : κ) := hVW.symm.mono (hE α) (hVf α)
  have hloc α := (hi α).1.commonRefinement (hi α).2.1
  refine le_trans (b := b Λ z + _) ?_ (add_le_add ?_ le_rfl)
  · haveI := h.toExt.extended_filtered_system_is_dense
    obtain ⟨B, hB, hOff⟩ := hV.exists_lift_of_slice_tuple_mem_up hVW
    let t := B.top w.W
    let u := B.negateInput w.W
    have ht : t = P (fun o α ↦ V α o) := hB.top
    have opp := DigitBlock.opposite_pairs (W := w.W) B
    have ft : IsFiniteSupportFiltrationImage h t := ht ▸ finite_support_image_of_local_expansion hB.localExpansion
    have fu := finite_support_image_negate_input (h := h) B
    have ht0 := ft.slope_moment_zero
    have hu0 : u.slopeMoment = 0 := fu.slope_moment_zero
    have away {x : w.W.M.F} (hx : IsNonpositiveOnFixedPoints x) (hf : IsFixedOverVariable W₁ x) :=
      FrobeniusPairingEstimates.embedded_off_residue_pair_compatible h B hx (hf.complCoordPartition hOff)
    have hΛ' := (away hΛ hBaseFiltrationFixedBySample).1
    have hab := centered_box_lift_comparison (w.toPlaceEmbedding p) (x := Λ ⊞₂ t)
      (by simp [ValuedFiltration.slope_moment_box_add, hΛ.slopeMoment, ht0]) hu0 ht0 opp.symm
      (fu.centered_lifts_opposite_of_finite_support (isometric_place_embedding_on_partitions h) p ft)
      (opp.to_param_constraints (opp.is_split_along_box hΛ' opp.is_split_along_opposite_left)).symm
      (GaussianPlaceApproximation.embedded_matrix_degree_defect_zero (w.toPlaceEmbedding p) z)
    rw [opp.box_box_opposite_cancel hΛ'] at hab
    have hz := FrobeniusPairingEstimates.SpliceCentering.splice_config_mean_eq_zero w.W hloc s
    have hb := PlaceEmbeddingEquivariance.centered_pairing_le_place_pairing h p u z
    rw [center_eq_self_of_slope_moment_zero hu0, center_eq_self_of_slope_moment_zero hz] at hb
    have hcost : -(∑ α, (s α : ℝ) * Real.log (Fintype.card (Θ α))) ≤ conePairing u z := by
      refine le_trans ?_ (DigitFiltrations.pairing_finset_box_fold u Finset.univ _)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun α _ ↦ ?_
      rw [cone_pairing_smul_right, ← mul_neg]
      gcongr
      change -Real.log _ ≤ conePairing u (P (commonRefinement (E α) (V α)))
      have eq := (partition_joint_eq_box_of_indep (W := w.W) (hi α)).1
      change P _ = _ at eq
      rw [eq]
      have he := (hi α).1
      have hzero : conePairing u (P (E α)) = 0 := (away (partitionFiltration_replication_bound he)
        ((partitionFiltration_fixed_by_stabilizer he).mono (hE α))).2.2
      have hp := opp.to_param_constraints
        (FrobeniusPairingEstimates.block_compatible_of_finite_support h B
          (FiniteDigitModels.block_support_of_input_fixed (W := w.W) hB
            ((partitionFiltration_fixed_by_stabilizer (W := w.W) (hVU α).1).mono (hVf α))))
      have hH : conePairing t (P (V α)) = Real.log (Fintype.card (Θ α)) := by
        rw [ht]
        simp only [P, pairing_partition_of_factors_through hV.1 (hVf α), (hVU α).H]
      change conePairing (P (V α)) t + conePairing (P (V α)) u = 0 at hp
      rw [cone_pairing_comm _ t, cone_pairing_comm _ u, hH] at hp
      linarith only [pairing_sum_le_pairing_box u (P (E α)) (P (V α)), hzero, hp]
    change b (Λ ⊞₂ P (fun o α ↦ V α o)) z ≤ _
    rw [← ht]
    dsimp only [b] at *
    linarith only [hcost, hab, hb]
  · have hEV : Indep (fun o α ↦ E α o) (fun o α ↦ V α o) :=
      hVW.symm.mono (fun o o' e ↦ funext fun α ↦ hE α o o' e) (fun _ _ e ↦ e)
    have hJoint : IsIndependentDigitFamily (fun α ↦ commonRefinement (E α) (V α)) := by
      refine ⟨hloc, fun c ↦ ?_⟩
      have e := hEV.2.2 (fun α ↦ (c α).1) (fun α ↦ (c α).2)
      simp only [funext_iff] at e
      simp only [commonRefinement, Prod.ext_iff, forall_and]
      rw [e, hRestrictedFamilyUniform.2, hVI.2, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun α _ ↦ ((hi α).2.2 ..).symm
    have hr := (isBoxSubcone_replicationBound_fixed (h := h) W₁).finsetBoxFold (s := Finset.univ)
      fun α _ ↦ smul_partFiltration2_mem_fixed_cone hW₁ (hE α) (s α)
    have hrest (a : κ) : Indep (V a) (commonRefinement W₁
        (commonRefinement (fun o (b : {b : κ // b ≠ a}) ↦ V b.1 o) W₁)) := by
      let e := Equiv.piSplitAt a Θ
      have hi := indep_pair_right_of_indep_pair_left
        (locally_uniform_pair_iff.1 (DigitProbabilityLemmas.locally_uniform_comp_equiv hV e)).2.2
        (hVW.mono (fun _ _ q ↦ congrArg e q) (fun _ _ q ↦ q))
      exact hi.mono (fun _ _ e ↦ e) (fun _ _ e ↦ congrArg (fun x ↦ (x.2, x)) e)
    dsimp only [b]
    rw [show z = _ from splice_joint_eq_box_of_indep (h := h) E V hJoint hi s, cone_box_comm]
    have hb := placePairing_finsetBox_partition_le (h := h) (isometric_place_embedding_on_partitions h) p hVI hVW
      (r := spliceConfig w.W E s) hr.2 hr.1 hΛ (V := fun _ ↦ W₁) (Y := V) (v := fun _ ↦ 0)
      (fun α ↦ (isBoxSubcone_replicationBound_fixed (h := h) (V α)).zero)
      (fun _ ↦ (fixed_over_variable_is_closed_cone _).1.zero) hVU hrest (fun _ _ _ e ↦ e)
      (fun _ ↦ hBaseFiltrationFixedBySample.mono fun _ _ e ↦ congrArg Prod.fst e) s
    simpa [finset_box_sum_const_zero, spliceConfig] using hb

/-- Near minimizers for the original and approximately affine-transformed samples become close after adding the independent parameter partition to both. -/
theorem dist_box_near_minimizers_affine_le {sc : DigitApproximationScales} (hω : w.HasFiniteSupportBound sc.ω) (hc : w.fieldConstant ≤ sc.T) {ν : Type} [Fintype ν] [DecidableEq ν]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hs : ∀ i, IsBoundedDecreasingDigitProfile sc.n (a i))
    (ha : ∀ i k μ, a i k μ ≤ 1) {V V' : ν → DigitSampleSpace → 𝓞 L} {x x' : w.W.M.F}
    (hx : w.HasCenteredDigitBoxLift sc a V x) (hx' : w.HasCenteredDigitBoxLift sc a V' x') {Δ : Type} [Fintype Δ] {Z : DigitSampleSpace → Δ}
    (integerNodeProjectiveConv : Loc Z) (hAuxiliaryInputUniform : IsLocallyUniform Z) (hH : Real.log (Fintype.card Δ) ≤ sc.G) (κ : ν → Δ → 𝓞 L) {m : ℕ}
    (hm : 0 < m) (hml : (m : ℝ) < sc.lo)
    (hV' : ∀ α, uniformEventProb (fun t ↦ V' α t ≠ (m : 𝓞 L) * V α t + κ α (Z t)) ≤ sc.τ / 4)
    (hE : ∀ P ∈ sc.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      w.IsApproximateGaloisResidueFamily P sc.n (sc.τ / 4) E V ∧ Indep (fun t i ↦ E i t) Z) :
    dist (x' ⊞₂ kernelPartitionFiltration w.W Z) (x ⊞₂ kernelPartitionFiltration w.W Z) ≤ 50 * sc.e := by
  letI : DecidableEq ν := Classical.decEq _
  letI : DecidableEq (L ≃ₐ[ℚ] L) := Classical.decEq _
  have hτ := sc.mismatch_tolerance_pos
  have he := sc.entropy_drop_pos
  have hG := sc.hundred_le_scale.trans sc.scale_le_size_bound
  have he1 : sc.e ≤ 1 := sc.errorParam_le_one_div_hundred.trans (by norm_num)
  have hf0 := partitionFiltration2_mean_eq_zero w.W integerNodeProjectiveConv
  have hsG : 1 ≤ √sc.G := Real.one_le_sqrt.mpr (by linarith)
  have hs' : √sc.G ≤ sc.G := Real.sqrt_le_self_iff.mpr (.inr (by linarith))
  have heq := Real.sq_sqrt (show 0 ≤ sc.G by linarith)
  have hf := scaled_comparison_norm_le w integerNodeProjectiveConv hsG he he1
    (heq.symm ▸ (entropy_le_log_fintype_card integerNodeProjectiveConv).trans hH)
  rw [heq] at hf
  have hc0 := (Nat.cast_nonneg (α := ℝ) (Fintype.card w.D)).trans w.card_basis_index_le_field_constant
  have hg := mul_le_mul_of_nonneg_left (show √sc.G + 1 ≤ 3000 * sc.G by linarith) hc0
  refine le_trans (b := 2 * sc.e + 20 * sc.e) ?_ (by linarith)
  refine w.dist_box_le_of_prime_weight_dist_box sc hω hc hx'.2.1 hx.2.1 hf0 hf
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (mul_div_assoc _ _ _).le
    (by positivity) (by nlinarith only [hg]) ?_
  refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono sc.ω
    (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison sc.ω hx'.2.2 hx.2.2)
    (by norm_num) ?_
  rintro P hP ⟨h₁, h₂⟩
  have hp := hω hP
  have h7 := sc.ω.seven_le_supported_prime P hP
  obtain ⟨E, ⟨hu, hE⟩, hi⟩ := hE P hP
  have hmP : m < (P : ℕ) := by exact_mod_cast hml.trans_le (sc.has_bounded_filtration_support P hP).1
  have hcop := ((Nat.Prime.coprime_iff_not_dvd P.2).2 (Nat.not_dvd_of_pos_of_lt hm hmP)).symm.pow_right sc.n
  let u := ZMod.unitOfCoprime m hcop
  let k (i : ν × (L ≃ₐ[ℚ] L)) (d : Δ) := w.readIndexedCoordinate P sc.n (i.2 • κ i.1 d)
  let E' i o := (u : ZMod ((P : ℕ) ^ sc.n)) * E i o + k i (Z o)
  let S := w.sys P h7
  let U := Equiv.piCongrRight fun _ : ν × (L ≃ₐ[ℚ] L) ↦ Units.mulLeft u
  obtain ⟨hU, hiU⟩ := hi.shearTransform hu fun _ ↦ U
  have hu' := (hiU.shearTransform hU fun d ↦ Equiv.addRight fun i ↦ k i d).1
  have hbox := box_shift_eq_of_le_scaled_partition (Cone.digit_box_replication_family S hs).eqv
    (Cone.digit_box_le_smul_partition S hs (fun i μ _ ↦ ha i 0 μ)) hU hiU fun d i ↦ k i d
  have hUbox : Cone.assembleDigitBox S sc.n a (fun o ↦ U (fun i ↦ E i o)) =
      Cone.assembleDigitBox S sc.n a (fun o i ↦ E i o) :=
    finset_box_fold_congr_on fun i _ ↦
      Cone.assemble_prime_power_unit_mul S (hs i) u (uniform_coordinate_of_joint_uniform hu i)
  rw [hUbox, one_smul] at hbox
  have hm' α τ' : uniformEventProb (fun o ↦ E' (α, τ') o ≠ w.readIndexedCoordinate P sc.n (τ' • V' α o)) ≤ sc.τ := by
    have hb := DigitFiltrationStabilizerProjection.eventProb_le_add_of_covered (hE α τ') (hV' α)
      (A := fun o ↦ E' (α, τ') o ≠ w.readIndexedCoordinate P sc.n (τ' • V' α o)) fun o h1 h2 ↦ by
        simp only [not_not, ne_eq] at h1 h2 ⊢
        have hm0 : τ' • (m : 𝓞 L) = (m : 𝓞 L) := map_natCast (MulSemiringAction.toRingHom _ _ τ') m
        simp only [E', k, u, ZMod.coe_unitOfCoprime, h2, smul_add, smul_mul', map_add,
          w.prime_power_residue_mul hp, hm0, w.prime_power_residue_natCast hp, ← h1]
    linarith only [hb, hτ]
  have d₁ := h₁ E' ⟨hu', hm'⟩
  have d₂ := h₂ E ⟨hu, fun α τ' ↦ (hE α τ').trans (by linarith only [hτ])⟩
  let f (D : _ → DigitSampleSpace → _) :=
    finsetBoxFold Finset.univ fun i ↦ w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (a i) (D i)
  let z' := kernelPartitionFiltration (w.A.res P) Z
  have hcone : f E' ⊞₂ z' = f E ⊞₂ z' := by
    let C := w.core P
    have h := congrArg C.levelSliceRel hbox
    erw [C.core_map_box, C.core_map_box, C.core_map_partitionFiltration integerNodeProjectiveConv] at h
    simpa only [Cone.assembleDigitBox, level_slice_finset_box_sum, f, z',
      ShuktaAnalyticData.specialFiberDigitFiltration, dite_eq_left h7] using! h
  rw [w.reduced_subspace_hom_partition hp integerNodeProjectiveConv, two_mul]
  refine (dist_triangle _ (f E' ⊞₂ z') _).trans
    (add_le_add ((dist_box_same_right_le _ _ z').trans d₁) ?_)
  rw [hcone]
  exact (dist_comm _ _).trans_le ((dist_box_same_right_le _ _ z').trans d₂)

theorem HasCenteredDigitBoxLift.of_reindexing {sc : DigitApproximationScales} (hω : w.HasFiniteSupportBound sc.ω) {ν ν' : Type} [Fintype ν] [DecidableEq ν]
    [Fintype ν'] [DecidableEq ν'] (e : ν ≃ ν') {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : ∀ i, IsBoundedDecreasingDigitProfile sc.n (a i)) {V : ν → DigitSampleSpace → 𝓞 L} {x : w.W.M.F} (h : w.HasCenteredDigitBoxLift sc a V x) :
    w.HasCenteredDigitBoxLift sc (fun i ↦ a (e.symm i.1, i.2)) (fun β ↦ V (e.symm β)) x :=
  ShiftedProfileShear.select_shifted_coordinate_eq_off_insert w sc e.symm hs h

end ShuktaAnalyticData

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
-- <</REGION B>>

-- <<REGION C>>
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusPairingComparison
open Shukta Shukta.DigitFiltrations MetricCone

open Classical Sum in
/-- The assembled Frobenius data give the local preliminary pairing estimates at the selected lifted place. -/
theorem frobenius_pairing_preparatory_bounds {c c₂ cF : ℕ} (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' ↦ (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (V : ∀ α, DigitSampleSpace → Θ α) (Ps : Finset (LiftedFiltration L)) (s : κ → LiftedFiltration L → ℝ)
    (hC : IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s) (U : FrobeniusPairingData w c c₂ cF sc g σ iA tileEnd S q J X V Ps) (p : LiftedFiltration L) :
    letI := U.lv.stageModulusNeZero
    frobeniusLocalPairing w J X V U.lv.BucketPayloadArray s p ≤
      (w.toPlaceEmbedding p).b (U.lv.Λ.toRealCoordinates U.lv.extendedSamples) ((w.toPlaceEmbedding p).centeredFiltrationLift (residueSampleSplice w p X fun α ↦ (s α p).toNNReal)) +
        ∑ α, s α p * Real.log (Fintype.card (Θ α)) := by
  let lv := U.lv
  letI := lv.stageModulusNeZero
  have hu := locally_uniform_pair_iff.1 lv.extended_samples_uniform_with_side
  have hΛ := realization_admissible lv.Λ hu.1
  let E α := reduceModularSample p (X α)
  have hE α : IsDeterminedBy (E α) (fun o γ ↦ lv.extendedSamples γ o) := fun o o' e ↦
    congrArg (fun x ↦ reduceModularSample p (fun _ ↦ x) o)
      (by simpa only [lv.extended_samples_inl_eq] using! congrFun e (inl α))
  have hIE : IsIndependentDigitFamily E :=
    jointly_indep_comp (locally_uniform_pi_iff.1 hC.unitIntervalMeasure).2
      fun _ x ↦ reduceModularSample p (fun _ ↦ x.1) default
  have key := ShuktaAnalyticData.local_pairing_side_information_bound w p hu.1.1 hu.2.1 hu.2.2.symm
    hΛ.1 hΛ.2 hE hIE (fun α ↦ (s α p).toNNReal)
  simp only [Real.coe_toNNReal _ (hC.weights _ _).1] at key
  unfold frobeniusLocalPairing residueSampleSplice
  rw [← U.lv.realization_eq_original_box_correction]
  exact key

open Classical in
/-- The place pairing against a scaled residue splice is at most the scaled fiber pairing plus twice the centered norm. -/
theorem local_residue_splice_pairing_upper (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {κ : Type} [Fintype κ] [DecidableEq κ] {q : κ → ℕ} [∀ α, NeZero (q α)]
    (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (hX : IsLocallyUniform fun o α ↦ X α o) (y : w.W.M.F) (s t : κ → ℝ≥0) (primeWeightCap : ℝ≥0)
    (hst : s = primeWeightCap • t) :
    (w.toPlaceEmbedding p).b y ((w.toPlaceEmbedding p).centeredFiltrationLift (residueSampleSplice w p X s)) ≤
      primeWeightCap * conePairing (w.reduceFiltration p y) (spliceConfig (w.A.res p.1.P) (fun α ↦ reduceModularSample p (X α)) t) + 2 * radialNorm y.centerBySlopeMoment := by
  have hC : IsIndependentDigitFamily (fun α ↦ reduceModularSample p (X α)) :=
    jointly_indep_comp (locally_uniform_pi_iff.1 hX).2
      fun _ x ↦ reduceModularSample p (fun _ ↦ x) default
  have hr := exists_scaled_lift_of_error_bound w p hC hC.1 t
  have hm := SpliceCentering.splice_config_mean_eq_zero (w.A.res p.1.P) hC.1 t
  subst s
  rw [show residueSampleSplice w p X (primeWeightCap • t) = _ from spliceConfig_smul w.W primeWeightCap t]
  refine (PrimeLocalScalarExtension.local_pairing_le_reduced_centered (w.res p) y _ _).trans_eq ?_
  change primeWeightCap * conePairing (w.reduceFiltration p y).centerBySlopeMoment (w.reduceFiltration p (residueSampleSplice w p X t)).centerBySlopeMoment + 2 * radialNorm y.centerBySlopeMoment = _
  erw [hr, ValuedFiltration.centered_innerProd_eq_sub_means
    (RankedSubspaceSystem.total_valuation_eq_total_mass.trans (w.A.res p.1.P).mass), hm, mul_zero, sub_zero]

/-- If every residue is fixed by the prime power map, the residue quotient has cardinality equal to the underlying prime. -/
theorem residue_quotient_card_eq_prime (p : LiftedFiltration L) (h : ∀ a : 𝓞 L, p.1.ι a = p.1.ι a ^ (p.1.P : ℕ)) :
    Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = (p.1.P : ℕ) := by
  obtain ⟨⟨P, ι⟩, _⟩ := p
  dsimp only at h ⊢
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have e : ι.range = (⊥ : Subfield (primeFieldAlgClosure P)).toSubring := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact (Subfield.mem_bot_iff_pow_eq_self _ (P : ℕ)).2 (h a).symm
    · intro hx
      obtain ⟨n, rfl⟩ := (mem_bot_iff_intCast (P : ℕ) (primeFieldAlgClosure P)).1 hx
      exact ⟨n, map_intCast ι n⟩
  rw [Nat.card_congr (RingHom.quotientKerEquivRange ι).toEquiv, e]
  exact Subfield.card_bot _ _

open Classical Fintype in
/-- The assembled data satisfy the Frobenius local pairing bound in the identity automorphism case. -/
theorem frobenius_pairing_bound_of_identity : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' ↦ (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (V : ∀ α, DigitSampleSpace → Θ α) (Ps : Finset (LiftedFiltration L)) (s : κ → LiftedFiltration L → ℝ),
      IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s → σ = 1 →
    ∀ U : FrobeniusPairingData w c c₂ cF sc g σ iA tileEnd S q J X V Ps, letI := U.lv.stageModulusNeZero;
      radialNorm (U.lv.Λ.toRealCoordinates U.lv.extendedSamples) ^ 2 ≤ sc.T ^ 6 := by
  intro c₂ cF
  refine ⟨0, fun c _ w sc g σ κ _ _ iA tileEnd S q _ J Θ _ _ _ X V Ps s hyp _ U ↦ ?_⟩
  letI := U.lv.stageModulusNeZero
  have hU := (locally_uniform_pair_iff.1 U.lv.extended_samples_uniform_with_side).1
  have hu := (locally_uniform_pi_iff.1 hU).1
  have hsum := (IsFiniteStepPresentation.GradedSubspaceFamily.realization_split_norm_sq_eq U.lv.Λ U.lv.extendedSamples hU).2.2.2
  have hB := component_rank_budget w sc hyp.scale_capacity_bound.2.2.2
  have hStep γ : radialNorm (U.lv.Λ.part γ (U.lv.extendedSamples γ)) ^ 2 ≤ sc.T ^ 2 := by
    have h := U.lv.Λ.radial_norm_sq_eq_weighted_rank_sum γ _ (hu γ)
    rw [U.inner.1.2.1, U.inner.1.2.2.2.1] at h
    exact h.trans hB
  rw [hsum]
  refine (Finset.sum_le_card_nsmul _ _ _ fun γ _ ↦ hStep γ).trans ?_
  rw [Finset.card_univ, nsmul_eq_mul]
  nlinarith only [mul_le_mul_of_nonneg_right hyp.card_a2 (sq_nonneg sc.T), pow_nonneg (sq_nonneg sc.T) 3]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusPairingComparison

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusShiftComparison
open Shukta Shukta.DigitFiltrations MetricCone

/-- Collects the profile, norm, uniformity, selection, divisibility, and modulus bounds for shifting selected modular samples. -/
structure IsFrobeniusShiftInput {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) {ν : Type} [Fintype ν]
    [DecidableEq ν] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)] (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) {realizationError : ℝ}
    (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError) (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω]
    (W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω) : Prop where
  realization_error_le_inv_pow_five : realizationError ≤ (sc.T ^ 5)⁻¹
  stage_profiles_admissible : K.AreFrobeniusProfilesAdmissible coordinateModuli a
  card : (Fintype.card ν : ℝ) ≤ comparisonBase ^ 4
  base_modular_samples_uniform : IsLocallyUniform (fun o γ ↦ X γ o)
  realization_norm_sq_le_outer_pow : radialNorm (Λ.toRealCoordinates X) ^ 2 ≤ comparisonBase ^ 6
  inj : Function.Injective pos
  joint_shift_samples_uniform : IsLocallyUniform (fun o ↦ ((fun γ ↦ X γ o), (fun α ↦ W α o)))
  dvd : liftedRationalPrime p ∣ ω
  side : ∀ α, (Fintype.card w.D : ℝ) * ω ≤ sc.τ * coordinateModuli (pos α) / 4

/-- Identifies reduced filtrations expressible as finite weighted box sums of partitions determined by the auxiliary sample. -/
def IsAuxiliaryFiberBoxSum (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {κ : Type} {ω : ℕ} (W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω)
    (C : (w.A.res p.1.P).M.F) : Prop :=
  ∃ (n : ℕ) (Γ : Fin n → Type) (f : ∀ i, (κ → modularBasisCoordinates w.D ω) → Γ i) (s : Fin n → ℝ≥0),
    C = finsetBoxFold Finset.univ fun i ↦ s i • kernelPartitionFiltration (w.A.res p.1.P) (fun o ↦ f i fun α ↦ W α o)

/-- A finite coordinate renaming realizes the selected modular shifts, fixes the auxiliary samples, and supplies disjointness witnesses for the associated blocks. -/
theorem exists_renaming_of_modular_shift {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {coordinateModuli : ν → ℕ} [∀ γ, NeZero (coordinateModuli γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {realizationError : ℝ}
    {Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError} {X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω} (hG : IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W) :
    ∃ (k : DigitRenamingGroup) (sourceBlock reverseMap : DigitBlock), (∀ γ, renameDigits k (X γ) = shiftSelectedModularSamples w X pos W γ) ∧ (∀ α, renameDigits k (W α) = W α) ∧
      sourceBlock.Is (fun o α ↦ X (pos α) o) ∧ reverseMap.Is (fun o α ↦ W α o) ∧ reverseMap.IsLocalOffBlock (fun o γ ↦ X γ o) ∧
      sourceBlock.IsLocalOffBlock (fun o ↦ ((fun γ : {γ // γ ∉ Set.range pos} ↦ X γ.1 o), fun α ↦ W α o)) := by
  classical
  obtain ⟨_, hW, hi⟩ := locally_uniform_pair_iff.1 hG.joint_shift_samples_uniform
  let A γ := modularBasisCoordinates w.D (coordinateModuli γ)
  let Side := κ → modularBasisCoordinates w.D ω
  let e (z : Side) :=
    Equiv.piCongrRight fun γ ↦
      if h : ∃ α, pos α = γ then Equiv.addRight (reduceBasisCoords (w.binaryFormBasisPolynomial 1) (coordinateModuli γ) (liftModularBasisVector (w.binaryFormBasisPolynomial 1) (z h.choose)))
      else Equiv.refl (A γ)
  obtain ⟨k, hk, hkW⟩ := exists_rename_by_dependent_equiv hG.base_modular_samples_uniform hi e
  let sp := ((Equiv.piEquivPiSubtypeProd (fun γ ↦ γ ∈ Set.range pos) A).prodCongr (Equiv.refl Side)).trans
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.piCongrLeft' (fun γ : Set.range pos ↦ A γ.1)
      (Equiv.ofInjective pos hG.inj).symm).prodCongr (Equiv.refl _)))
  obtain ⟨hX, _, hXi⟩ := locally_uniform_pair_iff.1
    (DigitProbabilityLemmas.locally_uniform_comp_equiv hG.joint_shift_samples_uniform sp)
  obtain ⟨B, hB, hBi⟩ := hX.exists_lift_of_slice_tuple_mem_up hXi
  obtain ⟨C, hC, hCi⟩ := hW.exists_lift_of_slice_tuple_mem_up hi.symm
  refine ⟨k, B, C, ?_, fun α ↦ funext fun o ↦ congrFun (congrFun hkW o) α, hB, hC, hCi, hBi⟩
  intro γ
  funext o
  refine (congrFun (congrFun hk o) γ).trans ?_
  simp only [e, Equiv.piCongrRight_apply, Pi.map_apply, shiftSelectedModularSamples]
  split_ifs <;> rfl

theorem block_top_and_dual_are_paired {K : Type} [Field K] (W : FilteredSubspaceSystem K) (B : DigitBlock) : ValuedFiltration.IsOppositeFiltration (B.top W) (B.negateInput W) :=
  B.opposite_pairs

/-- Convolution preserves compatibility with the top and dual filtrations of a block. -/
theorem block_compatible_box {K : Type} [Field K] (W : FilteredSubspaceSystem K) (B : DigitBlock) {y y' : W.M.F}
    (hy : ValuedFiltration.IsSplitAlongFiltration (B.top W) (B.negateInput W) y) (hy' : ValuedFiltration.IsSplitAlongFiltration (B.top W) (B.negateInput W) y') :
    ValuedFiltration.IsSplitAlongFiltration (B.top W) (B.negateInput W) (y ⊞₂ y') :=
  (block_top_and_dual_are_paired W B).is_split_along_box hy hy'

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusShiftComparison

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusShiftComparison.AuxiliaryBlockOrthogonality
open Shukta Shukta.DigitFiltrations MetricCone

theorem reduced_block_facts {w : ShuktaAnalyticData L} (p : LiftedFiltration L) {Γ : Type} {E : DigitSampleSpace → Γ} {B : DigitBlock} (hB : B.Is E) {y : w.W.M.F}
    (hy : ValuedFiltration.IsSplitAlongFiltration (B.top w.W) (B.negateInput w.W) y) :
    ValuedFiltration.IsSplitAlongFiltration (B.top (w.A.res p.1.P)) (B.negateInput (w.A.res p.1.P)) (w.reduceFiltration p y) ∧
      conePairing (w.reduceFiltration p y) (B.top (w.A.res p.1.P)) = conePairing y (B.top w.W) := by
  haveI : w.W.IsDense := w.extended_filtered_system_is_dense
  have hu : IsFiniteSupportFiltrationImage w.toNumberFieldLocalShuktaData (B.top w.W) := by
    rw [hB.top]; exact finite_support_image_of_local_expansion hB.localExpansion
  have h := reduce_compatible_box_and_pairing w.toNumberFieldLocalShuktaData p hu (finite_support_image_negate_input B) (DigitBlock.opposite_pairs B)
    (DigitBlock.opposite_pairs B) hy (by simpa using reduced_scaled_block_pair_is_opposite w.toNumberFieldLocalShuktaData p B 1)
  rw [reduce_block_top_eq, reduce_block_opposite_eq] at h
  exact ⟨h.1, h.2.1⟩

/-- Under the Frobenius shift hypotheses, the reduced realization is compatible with the opposite pair associated to the auxiliary sample block. -/
theorem reduced_realization_aux_compatible (hH : HasStepDigitPatternLifts L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (realizationError : ℝ) (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError)
      (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω),
      IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W →
    ∀ (k : DigitRenamingGroup) (sourceBlock reverseMap : DigitBlock), (∀ γ, renameDigits k (X γ) = shiftSelectedModularSamples w X pos W γ) → (∀ α, renameDigits k (W α) = W α) →
      sourceBlock.Is (fun o α ↦ X (pos α) o) → reverseMap.Is (fun o α ↦ W α o) → reverseMap.IsLocalOffBlock (fun o γ ↦ X γ o) →
      sourceBlock.IsLocalOffBlock (fun o ↦ ((fun γ : {γ // γ ∉ Set.range pos} ↦ X γ.1 o), fun α ↦ W α o)) →
      ValuedFiltration.IsSplitAlongFiltration (reverseMap.top (w.A.res p.1.P)) (reverseMap.negateInput (w.A.res p.1.P)) (w.reduceFiltration p (Λ.toRealCoordinates X)) := by
  refine ⟨0, fun c _ cF _ w sc g comparisonBase σ p κ _ _ K ν _ _ coordinateModuli _ a realizationError Λ X pos ω _ W hG k sourceBlock reverseMap _ _ _ hB hA _ ↦ ?_⟩
  haveI : w.W.IsDense := w.extended_filtered_system_is_dense
  have hfix := (realization_admissible Λ hG.base_modular_samples_uniform).2
  exact (reduced_block_facts p hB (DigitBlock.compatible_of_generated_away_block (hfix.complCoordPartition hA))).1

/-- Under the Frobenius shift hypotheses, the reduced realization has zero pairing with the top of the auxiliary sample block. -/
theorem reduced_realization_aux_pairing_zero (hH : HasStepDigitPatternLifts L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (realizationError : ℝ) (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError)
      (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω),
      IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W →
    ∀ (k : DigitRenamingGroup) (sourceBlock reverseMap : DigitBlock), (∀ γ, renameDigits k (X γ) = shiftSelectedModularSamples w X pos W γ) → (∀ α, renameDigits k (W α) = W α) →
      sourceBlock.Is (fun o α ↦ X (pos α) o) → reverseMap.Is (fun o α ↦ W α o) → reverseMap.IsLocalOffBlock (fun o γ ↦ X γ o) →
      sourceBlock.IsLocalOffBlock (fun o ↦ ((fun γ : {γ // γ ∉ Set.range pos} ↦ X γ.1 o), fun α ↦ W α o)) →
      conePairing (w.reduceFiltration p (Λ.toRealCoordinates X)) (reverseMap.top (w.A.res p.1.P)) = 0 := by
  refine ⟨0, fun c _ cF _ w sc g comparisonBase σ p κ _ _ K ν _ _ coordinateModuli _ a realizationError Λ X pos ω _ W hG k sourceBlock reverseMap _ _ _ hB hA _ ↦ ?_⟩
  haveI : w.W.IsDense := w.extended_filtered_system_is_dense
  have hfix := (realization_admissible Λ hG.base_modular_samples_uniform).2
  rw [(reduced_block_facts p hB (DigitBlock.compatible_of_generated_away_block (hfix.complCoordPartition hA))).2, hB.top]
  exact (pairing_joint_full_of_indep (ShiftedDigitProjections.indep_of_joint_local_uniform hG.joint_shift_samples_uniform) hfix).2

/-- The perturbing action sends the reduced weight realization to the reduction of the realization on the perturbed samples. -/
theorem smul_reduce_eq_reduce_perturbed (hH : HasStepDigitPatternLifts L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (realizationError : ℝ) (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError)
      (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω),
      IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W →
    ∀ (k : DigitRenamingGroup) (sourceBlock reverseMap : DigitBlock), (∀ γ, renameDigits k (X γ) = shiftSelectedModularSamples w X pos W γ) → (∀ α, renameDigits k (W α) = W α) →
      sourceBlock.Is (fun o α ↦ X (pos α) o) → reverseMap.Is (fun o α ↦ W α o) → reverseMap.IsLocalOffBlock (fun o γ ↦ X γ o) →
      sourceBlock.IsLocalOffBlock (fun o ↦ ((fun γ : {γ // γ ∉ Set.range pos} ↦ X γ.1 o), fun α ↦ W α o)) →
      k • w.reduceFiltration p (Λ.toRealCoordinates X) = w.reduceFiltration p (Λ.toRealCoordinates (shiftSelectedModularSamples w X pos W)) := by
  classical
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g comparisonBase σ p κ _ _ K ν _ _ coordinateModuli _ a realizationError Λ X pos ω _ W hG k sourceBlock reverseMap hNodeCountLeX hRenamingFixesAuxiliarySamples _ _ _ _
  have hSeqDefectEq := (locally_uniform_pi_iff.mp hG.base_modular_samples_uniform).1
  have statusFlagWeight : k • Λ.toRealCoordinates X = Λ.toRealCoordinates (shiftSelectedModularSamples w X pos W) := by
    simp only [ShuktaAnalyticData.GradedSubspaceFamily.toRealCoordinates, smul_finset_box_fold]
    congr 1
    funext γ
    rw [Λ.eqv γ k (X γ) (hSeqDefectEq γ), hNodeCountLeX γ]
  rw [← statusFlagWeight, FilteredSubspaceSystem.smul_eq_act_on_filtration, FilteredSubspaceSystem.smul_eq_act_on_filtration, NumberFieldLocalShuktaData.reduceFiltration_dist_eq]

/-- The reduced weight realization is compatible with the top and dual filtrations of the selected source block. -/
theorem reduced_realization_source_compatible (hH : HasStepDigitPatternLifts L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (realizationError : ℝ) (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError)
      (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω),
      IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W →
    ∀ (k : DigitRenamingGroup) (sourceBlock reverseMap : DigitBlock), (∀ γ, renameDigits k (X γ) = shiftSelectedModularSamples w X pos W γ) → (∀ α, renameDigits k (W α) = W α) →
      sourceBlock.Is (fun o α ↦ X (pos α) o) → reverseMap.Is (fun o α ↦ W α o) → reverseMap.IsLocalOffBlock (fun o γ ↦ X γ o) →
      sourceBlock.IsLocalOffBlock (fun o ↦ ((fun γ : {γ // γ ∉ Set.range pos} ↦ X γ.1 o), fun α ↦ W α o)) →
      ValuedFiltration.IsSplitAlongFiltration (sourceBlock.top (w.A.res p.1.P)) (sourceBlock.negateInput (w.A.res p.1.P)) (w.reduceFiltration p (Λ.toRealCoordinates X)) := by
  refine ⟨0, fun c _ cF _ w sc g comparisonBase σ p κ _ _ K ν _ _ coordinateModuli _ a realizationError Λ X pos ω _ W hG k sourceBlock reverseMap _ _ hBX _ _ hSelectedBlockAwayFromComplement ↦ ?_⟩
  haveI : w.W.IsDense := w.extended_filtered_system_is_dense
  have hU := (locally_uniform_pi_iff.1 hG.base_modular_samples_uniform).1
  apply (reduced_block_facts p hBX ?_).1
  let t := sourceBlock.top w.W
  let u := sourceBlock.negateInput w.W
  have opp : ValuedFiltration.IsOppositeFiltration t u := sourceBlock.opposite_pairs
  apply opp.is_split_along_iff_flat_locus.2
  apply (DigitCombination.is_cone_compatible_with_opposites opp).finsetBoxFold
  intro γ _
  apply opp.to_param_constraints
  by_cases hγ : γ ∈ Set.range pos
  · obtain ⟨α, rfl⟩ := hγ
    exact block_compatible_of_finite_support w.toNumberFieldLocalShuktaData sourceBlock
      (FiniteDigitModels.block_support_of_input_fixed hBX
        ((Λ.fix _ _ (hU _)).mono fun _ _ e ↦ congrFun e α))
  · exact (embedded_off_residue_pair_compatible w.toNumberFieldLocalShuktaData sourceBlock
      (Λ.replication_bound _ _ (hU _))
      (((Λ.fix _ _ (hU _)).mono fun _ _ e ↦ congrFun (congrArg Prod.fst e) ⟨γ, hγ⟩).complCoordPartition
        hSelectedBlockAwayFromComplement)).1

/-- The reduced weight realization has nonnegative cone pairing with every admissible complement to the auxiliary samples. -/
theorem reduced_pairing_complement_nonneg (hH : HasStepDigitPatternLifts L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (realizationError : ℝ) (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError)
      (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω),
      IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W →
    ∀ (k : DigitRenamingGroup) (sourceBlock reverseMap : DigitBlock), (∀ γ, renameDigits k (X γ) = shiftSelectedModularSamples w X pos W γ) → (∀ α, renameDigits k (W α) = W α) →
      sourceBlock.Is (fun o α ↦ X (pos α) o) → reverseMap.Is (fun o α ↦ W α o) → reverseMap.IsLocalOffBlock (fun o γ ↦ X γ o) →
      sourceBlock.IsLocalOffBlock (fun o ↦ ((fun γ : {γ // γ ∉ Set.range pos} ↦ X γ.1 o), fun α ↦ W α o)) →
      ∀ C, IsAuxiliaryFiberBoxSum w p W C → 0 ≤ conePairing (w.reduceFiltration p (Λ.toRealCoordinates X)) C := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g comparisonBase σ p κ _ _ K ν _ _ Q _ a r Λ X pos ω _ W hG k B C _ _ _ hC _ _ z hz
  haveI := w.extended_filtered_system_is_dense
  obtain ⟨n, Γ, f, s, rfl⟩ := hz
  let y := Λ.toRealCoordinates X
  have hf := (realization_admissible Λ hG.base_modular_samples_uniform).2
  have hi := (locally_uniform_pair_iff.1 hG.joint_shift_samples_uniform).2.2
  refine (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ ?_).trans
    (DigitFiltrations.pairing_finset_box_fold (w.reduceFiltration p y) _ _)
  rw [cone_pairing_smul_right]
  apply mul_nonneg (s i).2
  let Z o := f i (fun α ↦ W α o)
  have hI : Indep (fun o γ ↦ X γ o) Z := hi.mono (fun _ _ e ↦ e) (fun _ _ e ↦ congrArg (f i) e)
  have h0 := (pairing_joint_full_of_indep (W := w.W) hI hf).2
  have h := (w.res p).reduceFiltration_norm_eq y (kernelPartitionFiltration w.W Z)
  change _ ≤ conePairing (w.reduceFiltration p y) (w.reduceFiltration p _) at h
  have hZ : w.reduceFiltration p (kernelPartitionFiltration w.W Z) = _ :=
    rational_filtration_pairing_bound w.toNumberFieldLocalShuktaData p (hC.localExpansion.comp (f i))
  rwa [h0, hZ] at h

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusShiftComparison.AuxiliaryBlockOrthogonality
-- <</REGION C>>

-- <<REGION D1>>
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ModularShearBounds
open Shukta Shukta.DigitFiltrations MetricCone

/-- Bounds the coordinates of a multiplied modular lift in the binary-form basis in terms of the multiplier's house. -/
theorem abs_repr_mul_lift_le_basis_house (w : ShuktaAnalyticData L) {q : ℕ} [NeZero q] (u : 𝓞 L) {H : ℝ} (hu : NumberField.house (u : L) ≤ H)
    (x : modularBasisCoordinates w.D q) (i : w.D) :
    (|((w.binaryFormBasisPolynomial 1).repr (u * liftModularBasisVector (w.binaryFormBasisPolynomial 1) x) i : ℝ)|) ≤ w.fieldConstant ^ 2 * Fintype.card w.D * H * q := by
  let y := liftModularBasisVector (w.binaryFormBasisPolynomial 1) x
  let d := w.fieldConstant
  have hd : 0 ≤ d := by linarith [w.uniform_field_degree_estimates.hundred]
  have hH := (NumberField.house_nonneg _).trans hu
  have h := (w.uniform_field_degree_estimates.house 1 (u * y)).1 i
  change _ ≤ d * NumberField.house ((u : L) * (y : L)) at h
  refine h.trans ?_
  calc
    _ ≤ d * (H * (d * Fintype.card w.D * q)) := by
      exact mul_le_mul_of_nonneg_left ((NumberField.house_mul_le _ _).trans
        (mul_le_mul hu (w.house_lift_modular_basis_vector_le 1 x) (NumberField.house_nonneg _) hH)) hd
    _ = _ := by ring

/-- For a sufficiently large exponent, the probability that a bounded shear wraps in the modular lift is at most inverse T to power 901. -/
theorem exists_shear_wrap_prob_le_inv_pow : ∃ c₃ : ℕ, ∀ c : ℕ, c₃ ≤ c → ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral), w.HasAccurateFieldWindow c sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (FirstLabelType SecondLabelType : Type) [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
      (N : ℕ) [NeZero N] (coordinateModuli : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (coordinateModuli γ)] (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli)
      (u : 𝓞 L), NumberField.house (u : L) ≤ sc.T ^ 62 →
      uniformEventProb (fun o ↦ w.liftBasisVariable 1 (w.translateBasisVariable 1 shearProfileData.X (fun o ↦ u * w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j)) o)) o ≠
        w.liftBasisVariable 1 shearProfileData.X o + u * w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
  refine ⟨1000, ?_⟩
  intro c hc w sc g hR σ₀ σ₁ _ _ _ _ A B _ _ _ _ N _ Q _ D u hu
  let T := sc.T
  have hT : 100 ≤ T := sc.hundred_le_scale
  have h1 : 1 ≤ T := by linarith
  have hd : (Fintype.card w.D : ℝ) ≤ T :=
    (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr (Fintype.card_pos (α := Option (σ₀ ⊕ σ₁))))).trans D.card
  have hF := (FrobeniusPrimeConstruction.le_and_sq_le_of_pow_ten_le h1 hR.2.2.2).2
  let q := Q (.inr D.j)
  let r : ℝ := w.fieldConstant ^ 2 * Fintype.card w.D * T ^ 62 * q
  let v o := u * w.liftBasisVariable 1 (D.U (.inr D.j)) o
  have hr : 0 ≤ r := by positivity
  have hB o : basisCoeffMaxAbs (w.binaryFormBasisPolynomial 1) (v o) ≤ ⌈r⌉₊ := by
    have h := basis_coeff_max_abs_le _ hr (fun i ↦ abs_repr_mul_lift_le_basis_house w u hu (D.U (.inr D.j) o) i)
    exact_mod_cast h.trans (Nat.le_ceil r)
  have h := D.unitIntervalMeasure
  have hi : Indep D.X v := h.indep_generated_of_disjoint_supports.mono (fun _ _ e ↦ e) fun o o' e ↦ by
    simp only [v, ShuktaAnalyticData.liftBasisVariable, D.inr_factors_through_T1 D.j o o' (congrArg Prod.snd e)]
  refine (prob_lift_translate_ne_add_le (w.binaryFormBasisPolynomial 1) h.joint_uniform_fst hi hB).trans ?_
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hr' : r ≤ T ^ 64 * q := by
    calc
      _ ≤ T * T * T ^ 62 * q := by dsimp only [r]; gcongr
      _ = _ := by ring
  have hceil : (⌈r⌉₊ : ℝ) ≤ 2 * (T ^ 64 * q) := by
    have : 1 ≤ T ^ 64 * q := by bound
    linarith only [this, hr', (Nat.ceil_lt_add_one hr).le]
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [div_le_iff₀ hN, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  change (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) * T ^ 901 ≤ N
  calc
    _ ≤ T * (T * (T ^ 64 * q)) * T ^ 901 := by grw [hd, hceil, show (2 : ℝ) ≤ T by linarith]
    _ = (q : ℝ) * T ^ 967 := by ring
    _ ≤ (q : ℝ) * T ^ c := by gcongr; omega
    _ ≤ N := D.base_modulus_N_bounds.1

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ModularShearBounds

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.BoundedResidueRepresentatives
open Shukta Shukta.DigitFiltrations MetricCone
variable {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

open Fintype in
theorem exists_bounded_residue_representatives (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) :
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (c₀ : C) (ul : C → 𝓞 L), ul c₀ = 0 ∧
      Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = card C ∧ 2 ≤ card C ∧
      (card C : ℝ) ≤ sc.T ∧ Function.Injective (fun v ↦ p.1.ι (σ • ul v)) ∧
      (∀ v (n : ℤ), n < 0 → σ • ul v ≠ (n : 𝓞 L)) ∧ ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62 := by
  have hb := w.uniform_field_degree_estimates.binary_form_basis_height_bound 1
  obtain ⟨C, hC, c₀, ul, h0, hinj, -, hcard, h2, hH, hneg⟩ := FrobeniusPairingEstimates.exists_bounded_residue_representatives _ hb p
  obtain ⟨hnorm, -, hfd⟩ := residue_norm_prime_pow_and_degree p
  have hB := K.outer_scale_ge_hundred
  have hB1 : 1 ≤ comparisonBase := by linarith
  have hP : (1 : ℝ) ≤ (p.1.P : ℕ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hpow := K.prime_pow_basis_card_le_scale
  have hC' : (card C : ℝ) ≤ comparisonBase := by
    rw [hcard, hnorm, Nat.cast_pow]
    exact (pow_le_pow_right₀ hP (w.card_basis_index_eq_finrank ▸ hfd)).trans hpow
  have hc : comparisonBase ≤ sc.T := by rw [K.T_eq]; exact le_self_pow₀ hB1 (by decide)
  refine ⟨C, hC, Classical.decEq C, c₀, ul, h0, hcard.symm, h2, hC'.trans hc, residue_frobenius_comp_injective p K.frob hinj, ?_, ?_⟩
  · intro v n hn h
    have hn' : σ • ((n : ℤ) : 𝓞 L) = (n : 𝓞 L) := map_intCast (MulSemiringAction.toRingHom _ _ σ) n
    exact (not_le_of_gt hn) (hneg v n (MulAction.injective σ (h.trans hn'.symm)))
  · intro v
    have hp := (le_self_pow₀ hP (Nat.ne_of_gt w.card_basis_index_pos)).trans hpow
    have hf := (pow_le_pow_right₀ hb.one_le (by decide : 5 ≤ 10)).trans K.field_constant_le_scale
    calc
      _ ≤ w.fieldConstant ^ 5 * ((p.1.P : ℕ) : ℝ) := hH v
      _ ≤ comparisonBase ^ 2 := by rw [pow_two]; gcongr
      _ ≤ sc.T ^ 62 := by rw [K.T_eq, ← pow_mul]; gcongr <;> decide

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.BoundedResidueRepresentatives

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ProfileWindowSelection
open Shukta Shukta.DigitFiltrations MetricCone
variable {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem exists_lattice_sup_representative (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) (α₀ : κ) :
    ∃ lo hi : ℝ, g.β ≤ lo ∧ lo ≤ hi ∧ hi ≤ g.β * sc.T ^ 2 ∧
      hi / lo ≤ (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) : ℝ) * (1 - 1 / sc.T) ∧
      IsProfileDropAtAutomorphism (g := g) (ShuktaAnalyticData.extendSingleAutomorphismProfiles (Sum.inl : κ → κ ⊕ Unit) σ fun α ↦ residueWindowProfile g (K.iA α) (inverseFrobeniusExponent p))
        (.inl α₀) (.inr ()) σ lo hi := by
  classical
  have hadd (i k : ℕ) : scaledGridLevel g (i + k) = scaledGridLevel g i * Real.exp (k * g.η) := by
    simp only [scaledGridLevel, Nat.cast_add, add_mul, Real.exp_add, mul_assoc]
  let a := K.iA α₀
  let P : ℝ := liftedRationalPrime p
  let Q := inverseFrobeniusExponent p
  let iU := residueWindowEnd g a Q
  let lo := scaledGridLevel g (a + 1)
  have hβ := g.base_scale_pos
  have hB := K.outer_scale_ge_hundred
  have hT := sc.hundred_le_scale
  have hP : (2 : ℝ) ≤ (liftedRationalPrime p : ℝ) := by exact_mod_cast p.1.P.2.two_le
  change 2 ≤ P at hP
  obtain ⟨hnorm, hf, -⟩ := residue_norm_prime_pow_and_degree p
  have hq : (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) : ℝ) = P * Q := by
    change (Ideal.absNorm p.1.residueKernelIdeal : ℝ) = _
    rw [hnorm, Nat.cast_pow]
    change P ^ liftedResidueDegree p = P * P ^ (liftedResidueDegree p - 1)
    have hf' : 1 ≤ liftedResidueDegree p := hf
    rw [← pow_succ', Nat.sub_add_cancel hf']
  obtain ⟨hQHeightPos, hQ⟩ := inverse_frobenius_exponent_bounds w p K.prime_pow_basis_card_le_scale
  change 1 ≤ Q at hQHeightPos
  change Q ≤ comparisonBase at hQ
  have he : Real.exp g.η ≤ comparisonBase := by
    linarith [Real.exp_le_exp.mpr (g.log_step_le_one_fiftieth.trans (by norm_num : (1 : ℝ) / 50 ≤ 1)), Real.exp_one_lt_d9]
  have hB2 : g.β * comparisonBase * comparisonBase ≤ g.β * sc.T ^ 2 := by
    rw [K.T_eq, mul_assoc, ← pow_two, ← pow_mul]
    gcongr <;> linarith
  have hlo : 0 < lo := hβ.trans_le (beta_le_scaled_grid_level g _)
  have htop : scaledGridLevel g iU ≤ scaledGridLevel g a * Q := by
    refine (gridLevel_mono g (Nat.sub_le ..)).trans ?_
    rw [hadd]
    apply mul_le_mul_of_nonneg_left _ (hβ.le.trans (beta_le_scaled_grid_level g a))
    exact (Real.le_log_iff_exp_le (by linarith)).1
      ((le_div_iff₀ g.log_step_pos).1 (Nat.floor_le (div_nonneg (Real.log_nonneg hQHeightPos) g.log_step_pos.le)))
  refine ⟨lo, max lo (scaledGridLevel g a * Q), beta_le_scaled_grid_level g _, le_max_left _ _, ?_, ?_, ?_⟩
  · have hA := K.anchor_level_le_scaled_beta α₀
    have h1 : lo = scaledGridLevel g a * Real.exp g.η := by
      simp [lo, hadd]
    rw [h1]
    have hUpper {b : ℝ} (hb : b ≤ comparisonBase) (h0 : 0 ≤ b) :=
      (mul_le_mul hA hb h0 (by positivity)).trans hB2
    exact max_le (hUpper he (Real.exp_pos _).le) (hUpper hQ (by linarith))
  · rw [div_le_iff₀ hlo, hq]
    have hT' : 1 / sc.T ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hF : 1 ≤ P * (1 - 1 / sc.T) := by nlinarith
    have hPQ : Q ≤ P * Q * (1 - 1 / sc.T) := by nlinarith only [mul_le_mul_of_nonneg_right hF (by linarith : 0 ≤ Q)]
    apply max_le
    · exact le_mul_of_one_le_left hlo.le (hQHeightPos.trans hPQ)
    · have hA := gridLevel_mono g (Nat.le_succ a)
      calc
        _ ≤ lo * Q := by gcongr
        _ ≤ lo * (P * Q * (1 - 1 / sc.T)) := by gcongr
        _ = _ := by ring
  · let z := unitWeightStepBox g fun _ ↦ 0
    have hz : z.prefixAggregate = 0 := by
      funext m μ
      simp [z, StepBoxUnion.prefixAggregate, unitWeightStepBox]
    refine ⟨fun τ' ↦ if τ' = σ then g.intervalBlockBox (a + 1) iU else z,
      fun _ ↦ z, ?_, ?_, ?_, ?_, ?_⟩
    · intro τ'
      by_cases h : τ' = σ
      · subst h
        simp only [ShuktaAnalyticData.extendSingleAutomorphismProfiles, if_true]
        rw [Sum.inl_injective.extend_apply, g.interval_block_box_prefix_aggregate (K.residue_window_end_le_grid α₀)]
        rfl
      · simp only [ShuktaAnalyticData.extendSingleAutomorphismProfiles, h, if_false, hz]
    · intro τ'
      simp only [ShuktaAnalyticData.extendSingleAutomorphismProfiles, hz]
      split_ifs
      · rw [Function.extend_apply']
        · rfl
        · rintro ⟨b, hb⟩; cases hb
      · rfl
    · intro τ' h
      simp [h]
    · intro i
      simp [IsScaledIntegral.intervalBlockBox]
    · intro i
      simp only [if_true]
      refine ⟨rfl, Nat.zero_le _, ?_, ?_⟩
      · change (if a + 1 ≤ i ∧ i < iU then 1 else 0) ≤ _
        split_ifs <;> omega
      · intro h
        have hi : a + 1 ≤ i ∧ i < iU := by by_contra hc; exact h (if_neg hc)
        exact ⟨gridLevel_mono g hi.1, (gridLevel_mono g hi.2).trans (htop.trans (le_max_right _ _))⟩

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ProfileWindowSelection

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.PlacedProfileAdmissibility
open Shukta Shukta.DigitFiltrations MetricCone
variable {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

/-- Placing the binary profiles in the left summand yields an admissible weight family for admissible coordinate moduli. -/
theorem admissible_placed_profiles_inl (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) (coordinateModuli : κ ⊕ Unit → ℕ) (hQ : ∀ γ, K.IsFrobeniusModulus (coordinateModuli γ)) :
    K.AreFrobeniusProfilesAdmissible coordinateModuli (ShuktaAnalyticData.extendSingleAutomorphismProfiles (Sum.inl : κ → κ ⊕ Unit) σ fun α => residueWindowProfile g (K.iA α) (inverseFrobeniusExponent p)) := by
  classical
  have hQHeightPos := (inverse_frobenius_exponent_bounds w p K.prime_pow_basis_card_le_scale).1
  have hVanishing : IsBoundedDecreasingDigitProfile sc.n (0 : ℕ → ℝ → ℝ≥0) ∧ g.IsLogGridStepProfile (0 : ℕ → ℝ → ℝ≥0) ∧
      ∀ m μ, (0 : ℕ → ℝ → ℝ≥0) m μ ≤ 1 :=
    ⟨Cone.DigitProfileTruncation.bounded_decreasing_digit_profile_zero _,
      ⟨fun _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩, fun _ _ ↦ zero_le_one⟩
  refine ⟨fun i ↦ ?_, hQ⟩
  rcases i with ⟨x, τ⟩
  simp only [ShuktaAnalyticData.extendSingleAutomorphismProfiles]
  split_ifs with h
  · rcases x with α | u
    · rw [Sum.inl_injective.extend_apply]
      obtain ⟨-, h, hle, -⟩ := residue_window_profile_bounds g (K.iA α) hQHeightPos
      exact ⟨Cone.DigitAssemblyMidpoints.bounded_decreasing_profile_mono_depth h sc.one_le_digit_depth,
        FrobeniusPrimeConstruction.interval_profile_on_grid_of_end_le g (K.residue_window_end_le_grid α), hle⟩
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨a, ha⟩; cases ha)]
      exact hVanishing
  · exact hVanishing

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.PlacedProfileAdmissibility
-- <</REGION D1>>

-- <<REGION D2>>
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusShiftComparison.PerturbationPreparations
open Shukta Shukta.DigitFiltrations MetricCone

/-- For sufficiently large exponents, each selected prime admits approximating digit samples independent of the auxiliary samples. -/
theorem exists_indep_prime_digit_samples : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (realizationError : ℝ) (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError)
      (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω),
      IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W →
    ∀ P ∈ sc.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      w.IsApproximateGaloisResidueFamily P sc.n (sc.τ / 4) E (fun γ ↦ w.liftBasisVariable 1 (X γ)) ∧ Indep (fun t i ↦ E i t) (fun o α ↦ W α o) := by
  refine ⟨1, fun c hc cF hcF w sc g comparisonBase σ p κ _ _ K ν _ _ coordinateModuli _ a realizationError Λ X pos ω _ W hG P hP ↦ ?_⟩
  classical
  have hSp := K.scale_capacity_bound.2.2.1.2.1 (Finset.mem_coe.mpr hP)
  obtain ⟨hYStrict, hCardNatPos, hEvaluationComponentIdentity, hTimeIndexBound, -⟩ := K.projective_scale_parameters_eq
  have hb : ∀ γ, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / coordinateModuli γ ≤ sc.τ / 4 ∧
      (P : ℕ) ^ sc.n ≤ coordinateModuli γ := by
    intro γ
    obtain ⟨-, hS, log_node_abs_le_sq⟩ := hG.stage_profiles_admissible.2 γ
    rw [hCardNatPos, hEvaluationComponentIdentity, hTimeIndexBound] at hS
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    rw [Real.rpow_natCast] at hS
    let T := sc.T
    let β := g.β
    let Q : ℝ := coordinateModuli γ
    have hB := K.outer_scale_ge_hundred
    have hB1 : 1 ≤ comparisonBase := by linarith
    have hT : 100 * comparisonBase ≤ T := by
      change _ ≤ sc.T
      rw [K.T_eq]
      refine le_trans ?_ (pow_le_pow_right₀ hB1 (by decide : 2 ≤ 30))
      rw [pow_two]
      gcongr
    have hT1 : 1 ≤ T := by linarith
    have hβ : T ≤ β := (le_self_pow₀ hT1 (by omega : c ≠ 0)).trans K.scale_capacity_bound.1.2.2.2.1
    have hβ0 : 0 < β := by linarith
    have hb : 1 ≤ β * T := by bound
    have hp1 : (1 : ℝ) ≤ (P : ℕ) := by exact_mod_cast P.prop.one_lt.le
    have hp : (1 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := one_le_pow₀ hp1
    have hpY := (sc.has_bounded_filtration_support P hP).2
    have hPQ : ((P : ℕ) : ℝ) ^ sc.n * (β * T) ≤ Q := by
      have hp0 : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
      exact (mul_le_mul (pow_le_pow_left₀ hp0 hpY sc.n)
        (le_self_pow₀ hb (by omega : cF ≠ 0)) (by positivity)
        (pow_nonneg (hp0.trans hpY) _)).trans hS
    have hQ0 : 0 < Q := by linarith [le_mul_of_one_le_left (show 0 ≤ β * T by positivity) hp]
    have hlog : 1 ≤ Real.log Q := (Real.le_log_iff_exp_le hQ0).2 (by
      linarith [Real.exp_one_lt_d9, le_mul_of_one_le_left (show 0 ≤ β * T by positivity) hp,
        le_mul_of_one_le_right hβ0.le hT1])
    have hd := (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) _) hlog).trans log_node_abs_le_sq
    refine ⟨?_, (le_mul_of_one_le_right (by positivity) hb).trans hPQ⟩
    rw [div_le_iff₀ hQ0]
    have hτ := K.scale_capacity_bound.1.1.2
    have hτ0 := sc.mismatch_tolerance_pos.le
    calc
      _ ≤ T / 4 * ((P : ℕ) : ℝ) ^ sc.n := by gcongr; linarith
      _ = β⁻¹ / 4 * (((P : ℕ) : ℝ) ^ sc.n * (β * T)) := by field_simp
      _ ≤ _ := by gcongr
  haveI hm0 : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  set m := (P : ℕ) ^ sc.n with hm
  have hInputSideIndep : Indep (fun o γ ↦ X γ o) (fun o α ↦ W α o) := ShiftedDigitProjections.indep_of_joint_local_uniform hG.joint_shift_samples_uniform
  have hJointSideVariableLocal : Loc (fun o α ↦ W α o) := hG.joint_shift_samples_uniform.1.comp Prod.snd
  obtain ⟨F, quotientSample, hFirstCodeUniform, hFamilyCompatibility, hpr⟩ := locally_uniform_of_interval_shear (σ := ν) (m := m) (fun _ ↦ w.binaryFormBasisPolynomial 1)
    (q := coordinateModuli) (X := X) hG.base_modular_samples_uniform hJointSideVariableLocal hInputSideIndep (fun γ ↦ (hb γ).2)
  obtain ⟨hU, hI⟩ := locally_uniform_pi_iff.1 hFirstCodeUniform
  have hF : IsLocallyUniform fun o (α : ν) ↦ F α o :=
    locally_uniform_pi_iff.2 ⟨fun α ↦ DigitProbabilityLemmas.locally_uniform_fst_of_pair (hU α),
      jointly_indep_comp hI (fun _ ↦ Prod.fst)⟩
  let conjugateResidueHoms := galoisResidueHom (w.primePowerResidueHom P hSp sc.n)
  have hbij := w.bijective_coordinate_prime_galois_eval hSp sc.n
  refine ⟨fun i o ↦ evalResidueCoordinates (w.binaryFormBasisPolynomial 1) conjugateResidueHoms (F i.1 o) i.2, ⟨?_, fun α τ' ↦ ?_⟩, ?_⟩
  · convert joint_uniform_residue_coordinates (w.binaryFormBasisPolynomial 1) conjugateResidueHoms hbij hF
  · refine le_trans ?_ ((hpr α).trans (hb α).1)
    refine measureReal_mono ?_
    intro o
    simp only [Set.mem_setOf_eq]
    intro ho h
    apply ho
    rw [w.prime_power_residue_eq_tower_hom hSp, ← galois_residue_hom_apply, ShuktaAnalyticData.liftBasisVariable,
      h, map_add, map_zsmul, indep_focus_of_reassociated_coords]
    simp only [conjugateResidueHoms, evalResidueCoordinates, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
  · refine hFamilyCompatibility.mono (fun o o' h ↦ ?_) (fun _ _ h ↦ h)
    have hF' : (fun α ↦ F α o) = fun α ↦ F α o' := congrArg (fun p ↦ p.2.1) h
    funext i
    simp only [congrFun hF' i.1]

theorem coordinateBasisVectors : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (realizationError : ℝ) (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError)
      (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω),
      IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W →
    w.HasFiniteSupportBound sc.ω ∧ w.fieldConstant ≤ sc.T ∧ (1 : ℝ) < sc.lo ∧ Loc (fun o α ↦ W α o) ∧ IsLocallyUniform (fun o α ↦ W α o) ∧
      Real.log (Fintype.card (κ → modularBasisCoordinates w.D ω)) ≤ sc.G := by
  refine ⟨1, fun c hc cF _ w sc g comparisonBase σ p κ _ _ K ν _ _ coordinateModuli _ a realizationError Λ X pos ω _ W hG ↦ ?_⟩
  have hR := K.scale_capacity_bound
  have hT := sc.hundred_le_scale
  have hT1 : 1 ≤ sc.T := by linarith
  have hβ := (le_self_pow₀ hT1 (by omega : c ≠ 0)).trans hR.1.2.2.2.1
  have hb : 1 < g.β * sc.T := by nlinarith
  refine ⟨hR.2.2.1.prime_support_in_coordinates,
    (FrobeniusPrimeConstruction.le_and_sq_le_of_pow_ten_le hT1 hR.2.2.2).1,
    hb.trans_le ((le_self_pow₀ hb.le (by omega : c ≠ 0)).trans hR.1.2.2.2.2.1),
    hG.joint_shift_samples_uniform.1.comp Prod.snd, DigitProbabilityLemmas.locally_uniform_snd_of_pair hG.joint_shift_samples_uniform, ?_⟩
  have hB := K.outer_scale_ge_hundred
  have hBG := (pow_le_pow_right₀ (by linarith : 1 ≤ comparisonBase) (by decide : 2 ≤ 30)).trans (K.T_eq ▸ sc.scale_le_size_bound)
  simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  rcases isEmpty_or_nonempty κ with _ | ⟨⟨α⟩⟩
  · simpa using (sq_nonneg _).trans hBG
  · have hω : (1 : ℝ) ≤ ω := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ω)
    have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_basis_index_pos
    have hτ : sc.τ ≤ 1 := by
      have hT0 : 0 < sc.T := by linarith
      refine sc.mismatch_le_error_ratio_pow.trans (pow_le_one₀ (div_nonneg sc.entropy_drop_pos.le hT0.le) ((div_le_one hT0).2 ?_))
      exact sc.errorParam_le_one_div_hundred.trans (by linarith)
    have hQ : (ω : ℝ) ≤ coordinateModuli (pos α) := calc
      _ ≤ Fintype.card w.D * (ω : ℝ) := le_mul_of_one_le_left (by positivity) hd
      _ ≤ _ := (hG.side α).trans (by
        linarith [mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) (coordinateModuli (pos α))) hτ,
          Nat.cast_nonneg (α := ℝ) (coordinateModuli (pos α))])
    have hlog := (hG.stage_profiles_admissible.2 (pos α)).2.2
    have hD : (Fintype.card w.D : ℝ) * Real.log ω ≤ comparisonBase :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hQ) (by positivity)).trans hlog
    refine le_trans ?_ hBG
    rw [pow_two]
    exact mul_le_mul K.card hD (mul_nonneg (by positivity) (Real.log_nonneg hω)) (by linarith)


theorem reduce_filtration_smul (w : ShuktaAnalyticData L) (p : LiftedFiltration L) (g : DigitRenamingGroup) (y : w.W.M.F) :
    w.reduceFiltration p (g • y) = g • w.reduceFiltration p y := by
  simpa only [FilteredSubspaceSystem.smul_eq_act_on_filtration] using
    w.toNumberFieldLocalShuktaData.reduceFiltration_dist_eq p g y

open Finset in
/-- After reduction, filtrations supported on disjoint index sets have nonpositive cone pairing. -/
theorem reduced_pairing_nonpos_of_disjoint (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {I I' : Finset RichIndex} {y : w.W.M.F} {x : IndexedPartitionFiltration RichIndex}
    (hy : IsFixedOffCoordinates I y) (hx : x.IsSupportedFiltration I') (hxp : x.HasFiniteFiltrationSupport) (hd : Disjoint I I') :
    conePairing ((w.A.res p.1.P).F x) (w.reduceFiltration p y) ≤ 0 := by
  let V := w.A.res p.1.P
  let u := V.F x
  let z := w.reduceFiltration p y
  obtain ⟨σ, J, hc, -⟩ := exists_fresh_disjoint_copy_sequence hd ∅
  have hz i : σ i • z = z := by
    rw [← reduce_filtration_smul w p]
    exact congrArg (w.reduceFiltration p) (hy _ _ (hc.is_convergent_basis_average i).renaming.1
      (disjoint_union_right.2 ⟨hd, (disjoint_of_subset_right subset_union_left (hc.of_filtration_steps i)).symm⟩))
  have hp i : conePairing (σ i • u) z = conePairing u z := by
    simpa only [hz i] using pairing_smul_eq (σ i) u z
  have hcopy : IsDisjointBlockCopySequence ∅ I' σ J :=
    ⟨disjoint_empty_left _, hc.is_convergent_basis_average,
      fun i ↦ by simpa using disjoint_of_subset_right subset_union_right (hc.of_filtration_steps i),
      hc.disjoint_base_supports⟩
  refine nonpos_of_linear_le_sqrt (D := radialNorm u * radialNorm z) fun N hN ↦ ?_
  have hsum := DigitFiltrations.sum_pairing_le_iterated_box_pairing z (fun i ↦ σ i • u) N
  simp only [cone_pairing_comm z, hp, sum_const, card_range, nsmul_eq_mul] at hsum
  have hn := norm_renamed_box_fold_le hcopy (admissible_realization_replication_bound (W := V) hxp)
    (supported_realization_of_supported_input hx) hN
  refine hsum.trans ((le_abs_self _).trans ((abs_cone_pairing_le_mul_norm _ _).trans ?_))
  exact (mul_le_mul_of_nonneg_right hn (radial_norm_nonneg _)).trans_eq (mul_right_comm ..)

theorem reduce_box_indep_partition (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {Γ Δ : Type} {movedBoxCoordinate : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} {y : w.W.M.F}
    (hy : DigitFiltrations.IsFixedOverVariable movedBoxCoordinate y) (hc : y.slopeMoment = 0) (hind : Indep movedBoxCoordinate Z) (integerNodeProjectiveConv : Loc Z) :
    w.reduceFiltration p (y ⊞₂ kernelPartitionFiltration w.W Z) = w.reduceFiltration p y ⊞₂ kernelPartitionFiltration (w.A.res p.1.P) Z := by
  obtain ⟨g, I, I', hd, hX, hZ⟩ := StabilizerProjection.exists_disjoint_support_realization hind
  have hloc : Loc (renameDigits g Z) := ⟨I', hZ⟩
  have hx := IndexedPartitionFiltration.isSupported_stepFiltration (DigitFiltrations.depends_on_iff_kernel_support.1 hZ)
  have hxp := kernel_partition_admissible_of_local hloc
  have hfix : IsFixedOffCoordinates I (g • y) := by
    intro h J hh hj
    apply DigitProjectionLemmas.smul_fixed_of_conjugate_fixed
    apply hy
    rw [DigitProjectionLemmas.rename_digits_mul, DigitProjectionLemmas.rename_digits_mul,
      DigitFiltrations.Renaming.rename_eq_of_disjoint_support hh hj.symm hX, DigitProjectionLemmas.rename_digits_inv_mul_cancel]
  let u := g • y
  let z := kernelPartitionFiltration w.W (renameDigits g Z)
  let r := w.reduceFiltration p
  have hr := rational_filtration_pairing_bound w.toNumberFieldLocalShuktaData p hloc
  have hq : conePairing u z = 0 := by
    haveI := w.toExt.extended_filtered_system_is_dense
    rw [cone_pairing_comm]
    exact pairing_eq_zero_of_disjoint_support hd.symm (admissible_realization_replication_bound hxp)
      (supported_realization_of_supported_input hx) hfix
  have h0 : conePairing (r u) (r z) = 0 := by
    refine le_antisymm ?_ (hq ▸ (w.res p).reduceFiltration_norm_eq u z)
    rw [show r z = _ from hr, cone_pairing_comm]
    exact reduced_pairing_nonpos_of_disjoint w p hfix hx hxp hd
  have hdist : dist (r u) (r z) = dist u z := by
    apply (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1
    rw [dist_sq_eq_norm_sq_sub_pairing, dist_sq_eq_norm_sq_sub_pairing, h0, hq,
      (w.toNumberFieldLocalShuktaData.reduceFiltration_mean_eq p u).2,
      (w.toNumberFieldLocalShuktaData.reduceFiltration_mean_eq p z).2]
  have key : r (u ⊞₂ z) = r u ⊞₂ kernelPartitionFiltration (w.A.res p.1.P) (renameDigits g Z) := by
    rw [← hr]
    have hlip : LipschitzWith 1 r := LipschitzWith.of_dist_le_mul fun a b ↦ by
      simpa using w.toNumberFieldLocalShuktaData.reduceFiltration_inner_eq p a b
    exact map_box_of_smul_and_dist_preserved hlip (w.res p).reduceFiltration_box_eq hdist
  have hChangeOfBasisEq : ∀ {K : Type} [Field K] (V : FilteredSubspaceSystem K) (u : V.M.F),
      g⁻¹ • (g • u ⊞₂ kernelPartitionFiltration V (renameDigits g Z)) = u ⊞₂ kernelPartitionFiltration V Z := by
    intro K _ V u
    rw [← smul_partitionFiltration g integerNodeProjectiveConv, FilteredSubspaceSystem.smul_eq_act_on_filtration V g⁻¹, FilteredSubspaceSystem.filtration_action_box]
    simp only [← FilteredSubspaceSystem.smul_eq_act_on_filtration, inv_smul_smul]
  dsimp only [r, u, z] at key
  rw [← hChangeOfBasisEq w.W y, reduce_filtration_smul w p, key,
    reduce_filtration_smul w p, hChangeOfBasisEq (w.A.res p.1.P)]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusShiftComparison.PerturbationPreparations

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ZeroWeightPairingBounds
open Shukta Shukta.DigitFiltrations MetricCone

theorem radial_norm_finset_box_le_sum (w : ShuktaAnalyticData L) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F) :
    radialNorm (finsetBoxFold s u) ≤ ∑ i ∈ s, radialNorm (u i) := by
  unfold finsetBoxFold
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (HasIteratedValuationContraction.projection_comparison_le _ _).trans (add_le_add le_rfl ih)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ZeroWeightPairingBounds

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusShiftComparison.SpliceComplements
open Shukta Shukta.DigitFiltrations MetricCone
section SpliceReindexing

variable {K : Type} [Field K] (W : FilteredSubspaceSystem K) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, DigitSampleSpace → Γ j}

open Finset in
/-- Repeating independent local partition coordinates in a splice preserves the filtration when the weights sum to the original weight on each fiber. -/
theorem splice_reindex_eq_of_fiber_sum [DecidableEq ι] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (integerNodeProjectiveConv : IsIndependentDigitFamily Z) (hL : ∀ j, Loc (Z j)) {ι' : Type}
    [Fintype ι'] (f : ι' → ι) (u : ι' → ℝ≥0) (t : ι → ℝ≥0)
    (h : ∀ j, ∑ i ∈ univ.filter (fun i ↦ f i = j), u i = t j) :
    spliceConfig W (fun i ↦ Z (f i)) u = spliceConfig W Z t := by
  classical
  change finsetBoxFold univ (fun i ↦ u i • kernelPartitionFiltration W (Z (f i))) = _
  simp_rw [← spliceConfig_single_eq_smul W (Z := Z),
    finsetBox_spliceConfig_eq_sum W hK integerNodeProjectiveConv hL]
  congr 1
  funext j
  rw [Finset.sum_apply, ← h j, Finset.sum_filter]
  simp only [Pi.single_apply, eq_comm]

end SpliceReindexing

/-- Assigns one coordinate type to the left copy of the index type and another to the right copy. -/
def SumCoordinateTypes (κ A B : Type) : κ ⊕ κ → Type := Sum.elim (fun _ ↦ A) (fun _ ↦ B)

/-- Provides the finite-type instance for each branch of the sum-indexed coordinate types. -/
instance SumCoordinateTypes.sumCoordinateFintype (κ A B : Type) [Fintype A] [Fintype B] : ∀ j, Fintype (SumCoordinateTypes κ A B j)
  | .inl _ => ‹Fintype A›
  | .inr _ => ‹Fintype B›

open RingHom in
/-- A splice with weights at most one admits a complement in the auxiliary block with a lower bound on its pairing. -/
theorem exists_splice_complement_with_pairing {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {coordinateModuli : ν → ℕ} [∀ γ, NeZero (coordinateModuli γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {realizationError : ℝ}
    {Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError} {X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω} (hG : IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W) {k : DigitRenamingGroup} {sourceBlock reverseMap : DigitBlock}
    (hk : ∀ γ, renameDigits k (X γ) = shiftSelectedModularSamples w X pos W γ) (hRenamingFixesAuxiliarySamples : ∀ α, renameDigits k (W α) = W α)
    (hBX : sourceBlock.Is (fun o α ↦ X (pos α) o)) (hBlockRealizesInput : reverseMap.Is (fun o α ↦ W α o))
    (hAuxBlockAwayFromAllBase : reverseMap.IsLocalOffBlock (fun o γ ↦ X γ o))
    (hSelectedBlockAwayFromComplement : sourceBlock.IsLocalOffBlock (fun o ↦ ((fun γ : {γ // γ ∉ Set.range pos} ↦ X γ.1 o), fun α ↦ W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    ∃ C : (w.A.res p.1.P).M.F, IsAuxiliaryFiberBoxSum w p W C ∧ spliceConfig (w.A.res p.1.P) (fun α ↦ reduceModularSample p (W α)) t ⊞₂ C = reverseMap.top (w.A.res p.1.P) ∧
      radialNorm (reverseMap.top (w.A.res p.1.P)) ^ 2 - ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ ker p.1.ι)) ≤
        conePairing (reverseMap.top (w.A.res p.1.P)) C := by
  classical
  have hK : ∃ x : primeFieldAlgClosure p.1.P, x ≠ 0 ∧ x ≠ 1 := by
    simpa using Infinite.exists_notMem_finset ({0, 1} : Finset (primeFieldAlgClosure p.1.P))
  obtain ⟨R, _, e, he⟩ := ModularLiftReduction.exists_modular_residue_product_equiv (w.binaryFormBasisPolynomial 1) p.1.ι (N := ω) hG.dvd
  haveI : Finite (𝓞 L ⧸ ker p.1.ι) :=
    Finite.of_injective (fun y ↦ e.symm (y, (e 0).2)) fun y y' h ↦ by simpa using h
  letI : Fintype (𝓞 L ⧸ ker p.1.ι) := Fintype.ofFinite _
  let E : (κ → modularBasisCoordinates w.D ω) ≃ (∀ j, SumCoordinateTypes κ (𝓞 L ⧸ ker p.1.ι) R j) :=
    { toFun := fun x j ↦ match j with
        | .inl α => (e (x α)).1
        | .inr α => (e (x α)).2
      invFun := fun y α ↦ e.symm (y (.inl α), y (.inr α))
      left_inv := fun x ↦ funext fun α ↦ e.symm_apply_apply _
      right_inv := fun y ↦ funext fun j ↦ by cases j <;> simp }
  let Z j o := E (fun α ↦ W α o) j
  have hAuxiliaryInputUniform : IsLocallyUniform (fun o j ↦ Z j o) :=
    DigitProbabilityLemmas.locally_uniform_comp_equiv
      (DigitProbabilityLemmas.locally_uniform_snd_of_pair hG.joint_shift_samples_uniform) E
  obtain ⟨hSplitCoordinateLaws, hProfileCompatibility⟩ := locally_uniform_pi_iff.1 hAuxiliaryInputUniform
  have hL := fun j ↦ (hSplitCoordinateLaws j).1
  set M := w.A.res p.1.P
  have htop : reverseMap.top M = spliceConfig M Z 1 := by
    rw [hBlockRealizesInput.top, spliceConfig_one_eq_partitionFiltration M hProfileCompatibility hL]
    exact partitionFiltration_eq_of_mutual_factor (fun _ _ h ↦ E.injective h) fun _ _ h ↦ congrArg E h
  have hExtensionProperty : ∀ α o, reduceModularSample p (W α) o = kerLift p.1.ι (Z (.inl α) o) := by
    intro α o
    simp [reduceModularSample, Z, E, he, kerLift_mk]
  have hA : spliceConfig M (fun α ↦ reduceModularSample p (W α)) t = spliceConfig M Z (Sum.elim t 0) := by
    have h1 : spliceConfig M (fun α ↦ reduceModularSample p (W α)) t = spliceConfig M (fun α ↦ Z (.inl α)) t := by
      refine finset_box_fold_congr_on fun α _ ↦ ?_
      congr 1
      refine partitionFiltration_eq_of_mutual_factor (fun o o' h ↦ ?_) (fun o o' h ↦ ?_)
      · simpa only [hExtensionProperty] using congrArg (kerLift p.1.ι) h
      · exact kerLift_injective _ (by simpa only [hExtensionProperty] using h)
    rw [h1]
    refine splice_reindex_eq_of_fiber_sum M hK hProfileCompatibility hL Sum.inl t _ fun j ↦ ?_
    cases j with
    | inl β => simp [Finset.filter_eq']
    | inr β => simp
  set s : κ ⊕ κ → ℝ≥0 := Sum.elim (fun α ↦ 1 - t α) 1 with hs
  have hsum : Sum.elim t 0 + s = 1 := by
    funext j
    cases j with
    | inl β => simp [hs, add_tsub_cancel_of_le (ht β)]
    | inr β => simp [hs]
  set sumIndexEquivFin := Fintype.equivFin (κ ⊕ κ)
  refine ⟨spliceConfig M Z s, ?_, ?_, ?_⟩
  · refine ⟨Fintype.card (κ ⊕ κ), fun i ↦ SumCoordinateTypes κ (𝓞 L ⧸ ker p.1.ι) R (sumIndexEquivFin.symm i),
      fun i x ↦ E x (sumIndexEquivFin.symm i), fun i ↦ s (sumIndexEquivFin.symm i), ?_⟩
    refine (splice_reindex_eq_of_fiber_sum M hK hProfileCompatibility hL sumIndexEquivFin.symm _ s fun j ↦ ?_).symm
    simp [Equiv.symm_apply_eq, Finset.filter_eq']
  · rw [hA, htop, ← discrete_window_support_bound M hK hProfileCompatibility hL, hsum]
  · rw [htop, ← cone_pairing_self, fourier_convolution_restriction M hK hProfileCompatibility hL, fourier_convolution_restriction M hK hProfileCompatibility hL]
    have hH : ∀ α, H (Z (.inl α)) = Real.log (Nat.card (𝓞 L ⧸ ker p.1.ι)) := by
      intro α
      rw [(hSplitCoordinateLaws (.inl α)).H, Nat.card_eq_fintype_card]
      rfl
    have hc α : ((1 - t α : ℝ≥0) : ℝ) = 1 - t α := NNReal.coe_sub (ht α)
    simp only [Fintype.sum_sum_type, Pi.one_apply, NNReal.coe_one, one_mul, hs, Sum.elim_inl, Sum.elim_inr, hc,
      hH, sub_mul, Finset.sum_sub_distrib]
    linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusShiftComparison.SpliceComplements
-- <</REGION D2>>
