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
open List ValuedFiltration in
theorem splice_config_mean_eq_zero {K : Type} [Field K] (W : FilteredSubspaceSystem K) {ι : Type} [Fintype ι] {Γ : ι → Type}
    {Z : ∀ j, DigitSampleSpace → Γ j} (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : (spliceConfig W Z t).slopeMoment = 0 := by
  unfold spliceConfig
  rw [OrthogonalizationSupports.map_finset_box_eq_sum_of_additive _ slope_moment_zero slope_moment_box_add]
  simp [slope_moment_smul, partitionFiltration2_mean_eq_zero W (hL _)]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.SpliceCentering

-- <<REGION A13a>>
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusPrimeConstruction
open Shukta Shukta.DigitFiltrations MetricCone

theorem le_and_sq_le_of_pow_ten_le (w : ShuktaAnalyticData L) {T : ℝ}
    (h : w.fieldConstant ^ 10 ≤ T) :
    w.fieldConstant ≤ T ∧ (Fintype.card w.D : ℝ) ≤ T / 100 ∧ ∀ k ≤ 10, w.fieldConstant ^ k ≤ T := by
  have hx := w.uniform_field_degree_estimates.hundred
  have hp k (hk : k ≤ 10) : w.fieldConstant ^ k ≤ T := (pow_le_pow_right₀ (by linarith : 1 ≤ w.fieldConstant) hk).trans h
  have hs := hp 2 (by decide)
  have h100 := mul_le_mul_of_nonneg_right hx (by linarith : 0 ≤ w.fieldConstant)
  exact ⟨by nlinarith, by nlinarith [w.card_basis_index_le_field_constant], hp⟩

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusPrimeConstruction
-- <</REGION A13a>>

-- <<REGION A2>>
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.IsFiniteStepPresentation
open Shukta.DigitFiltrations ShuktaAnalyticData.HasNearbyRationalFiltration

namespace RationalBoxSumBounds

end RationalBoxSumBounds

open RationalBoxSumBounds Finset

/-- The nested box sum of the inner projective approximants is rationally approximable with outer polynomial radius and degree and inverse twentieth power error. -/
theorem rational_nested_box_sum_of_inner_lifts {cH c2 c : ℕ} (hc : 60 * (30 * (cH + c2 + 10)) ≤ c)
    (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral)
    {ι : Type} [Fintype ι] (x : ι → (L ≃ₐ[ℚ] L) → w.W.M.F) : w.HasAccurateFieldWindow c sc g →
    (Fintype.card ι : ℝ) ≤ sc.T ^ 4 →
    (∀ i aut, w.HasNearbyRationalFiltration (x i aut) ((sc.T ^ 30) ^ cH)
      (g.β * (sc.T ^ 30) ^ cH) ((sc.T ^ 30) ^ (c2 + 10))⁻¹) →
    w.HasNearbyRationalFiltration (finsetBoxFold univ fun i ↦ finsetBoxFold univ fun aut ↦ x i aut) (sc.T ^ c) (g.β * sc.T ^ c)
      (sc.T ^ 20)⁻¹ := by
  -- The outer approximation uses scale (T ^ m) ^ 3.
  set m := 30 * (cH + c2 + 10) with hmDef
  rintro ⟨-, ⟨-, -, hg, -, hw, -⟩, ⟨-, hs, -⟩, hf⟩ ha hx
  have := sc.hundred_le_scale
  grw [← one_le_pow₀] at hg
  have := w.one_le_card_basis_index
  have hd := w.card_basis_index_le_field_constant
  grw [← le_self_pow₀ (le_trans _ hd)] at hf
  have approx {I : Type} [Fintype I] {N : ℕ} (hN : Fintype.card I ≤ N) (hn : 1 ≤ N)
      (u : I → w.W.M.F) {X R B e : ℝ} (hX : 100 ≤ X) (hR0 : 1 ≤ R) (hR : R ≤ X)
      (hNX : (N : ℝ) ≤ X) (hDX : w.fieldConstant ≤ X) (he0 : 0 < e) (he : e ≤ 1)
      (hi : e⁻¹ ≤ X) (hB0 : 0 ≤ B) (hB : B ≤ g.β * X ^ 8) (hΛ : g.β * X ^ 20 ≤ sc.ω.Λ)
      (hu : ∀ i, w.HasNearbyRationalFiltration (u i) R B e) :
      w.HasNearbyRationalFiltration (finsetBoxFold univ u) (X ^ 3) (g.β * X ^ 10) (21 * N * e) := by
    have hr : R + 2 ≤ X ^ 2 := by nlinarith only [hX, hR, sq_nonneg (X - 1)]
    have h := MatrixDefectCalculus.box_fold_rational_and_reduction_bound
      (w := w) (univ : Finset I).toList (by simpa using hN) hn u (fun _ ↦ e) sc.ω hs
      (fun i _ ↦ hu i) hR0 hB0 he0 he one_pos rfl
    simp [nsmul_eq_mul] at h
    refine' mono w (h _).1 (by nlinarith only [hX, hR, hR0, hNX, Nat.cast_nonneg (α := ℝ) N, sq_nonneg X]) _ ?error
    case' error =>
      grw [show (Fintype.card I : ℝ) ≤ N by exact_mod_cast hN]
      linarith
    all_goals
      grw +useKAbstract [Real.log_le_self, div_eq_mul_inv, hi, hr, hB, hDX, hNX]
      try grw [hd.trans hDX, ← hΛ]
      field_simp
      grw [← hX]
      linarith
    all_goals bound [hd]
  -- Use max 1 (Fintype.card ι) to cover the empty outer family.
  refine' mono w
    (approx (le_max_right 1 _) (le_max_left ..) _ _ _ le_rfl
      _ _ _ ?small ?inv _ _ _
      (fun i ↦ approx
        (by simp [w.card_basis_index_eq_finrank, ← IsGalois.card_aut_eq_finrank])
        this _ (X := sc.T ^ m) _ (by bound) _ _ _ _ _ _ _ _ _
        (hx i))) _ _ ?err
  all_goals
    push_cast
    try grw [max_le _ ha]
  case' small | err =>
    field_simp
    grw [show 21 ≤ sc.T by linarith, hd, hf]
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

private theorem inverse_frobenius_exponent_bounds (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {T : ℝ}
    (h : (liftedRationalPrime p : ℝ) ^ Fintype.card w.D ≤ T) :
    1 ≤ inverseFrobeniusExponent p ∧ inverseFrobeniusExponent p ≤ T ∧ (liftedRationalPrime p : ℝ) ≤ T := by
  have hp : (1 : ℝ) ≤ (liftedRationalPrime p : ℝ) := Nat.one_le_cast.2 p.1.P.2.one_lt.le
  exact ⟨one_le_pow₀ hp, (pow_le_pow_right₀ hp ((Nat.sub_le ..).trans
    (w.card_basis_index_eq_finrank ▸ (residue_norm_prime_pow_and_degree p).2.2))).trans h,
    (le_self_pow₀ hp w.card_basis_index_pos.ne').trans h⟩

open Finset in
theorem IsFrobeniusPairingInput.card_a2 (h : IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s) :
    (Fintype.card (FrobeniusStageIndex κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 / 2 := by
  have hT := sc.hundred_le_scale
  have hPs : (Ps.card : ℝ) ≤ Module.finrank ℚ L * (sc.T + 1) := by
    let e (P : Nat.Primes) hP :=
      letI : Fact (P : ℕ).Prime := ⟨P.2⟩
      let hc := card_residue_homs_eq_finrank (L := L) (P : ℕ) hP
      (Nat.equivFinOfCardPos (hc.trans_ne Module.finrank_pos.ne')).trans (finCongr hc)
    have h1 := Fintype.card_le_of_injective (β := Fin (Module.finrank ℚ L) × Fin (⌊sc.T⌋₊ + 1))
      (fun p : Ps ↦ ⟨e _ p.1.2 p.1.1.ι, ⟨_, Nat.lt_succ_of_le (Nat.le_floor ((inverse_frobenius_exponent_bounds w p (h.natPrimeFactorSet p p.2).2.2.1).2.2))⟩⟩) (by
        rintro ⟨⟨⟨P, a⟩, hP⟩, _⟩ ⟨⟨⟨Q, b⟩, _⟩, _⟩ ee
        have hPQ : P = Q := Subtype.ext (congrArg (fun t ↦ t.2.1) ee)
        subst Q
        cases (e P hP).injective (congrArg Prod.fst ee)
        rfl)
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at h1
    grw [← Nat.floor_le (by linarith : 0 ≤ sc.T)]
    exact_mod_cast h1
  have hd : (Module.finrank ℚ L : ℝ) ≤ sc.T / 100 := by
    rw [← w.card_basis_index_eq_finrank]
    exact (FrobeniusPrimeConstruction.le_and_sq_le_of_pow_ten_le w h.scale_capacity_bound.2.2.2).2.1
  simp only [FrobeniusStageIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  push_cast
  grw [hPs, h.card, sc.cast_levels_le_scaleT, hd]
  nlinarith only [hT, sq_nonneg (sc.T ^ 2 - sc.T), sq_nonneg (sc.T ^ 2 - 2), sq_nonneg (sc.T - 3)]

/-- The available size margin absorbs rounding loss and leaves the rounded stage modulus above the required projective threshold. -/
theorem required_a2 {B Y Γ q sd A : ℝ} {n j c cH : ℕ} (hB : 100 ≤ B) (hY : 1 ≤ Y ^ n) (hRoundingPowerGeOne : 1 ≤ Γ)
    (hRoundingPowerLeFourth : Γ ≤ B ^ 4) (hj : j ≤ 2 * n + 1) (hc : 30 * cH + 40 ≤ c) (hA : A ≤ Y ^ n * B ^ (30 * cH))
    (hq : Y ^ n * B ^ (c * (n + 1)) ≤ q) (hs : q - Γ ^ (n + 3) * Γ ^ j ≤ sd * Γ ^ j) : A ≤ sd := by
  have hB1 : 1 ≤ B := by linarith
  have hg (r : ℕ) : Γ ^ r ≤ B ^ (4 * r) := by rw [pow_mul]; gcongr
  set e := 30 * cH + 4 * (n + 3 + j) with he
  have h1 : A * Γ ^ j ≤ Y ^ n * B ^ e := by
    grw [hA, hg, mul_assoc, ← pow_add]
    gcongr
    omega
  have h2 : Γ ^ (n + 3) * Γ ^ j ≤ Y ^ n * B ^ e := by
    grw [← pow_add, hg]
    exact (pow_le_pow_right₀ hB1 (by omega)).trans (le_mul_of_one_le_left (by positivity) hY)
  have h3 : 2 * (Y ^ n * B ^ e) ≤ q := by
    grw [← hq, ← show e + 1 ≤ c * (n + 1) by nlinarith, pow_succ', mul_left_comm]
    gcongr
    linarith
  exact le_of_mul_le_mul_right (by linarith) (pow_pos (by linarith) j : 0 < Γ ^ j)

open Real in
private theorem realization_admissible {Q : κ → ℕ} [∀ γ, NeZero (Q γ)] {a : κ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {e : ℝ}
    (Λ : w.GradedSubspaceFamily sc κ Q a e) {X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (Q γ)}
    (hX : IsLocallyUniform (fun o γ ↦ X γ o)) :
    IsNonpositiveOnFixedPoints (Λ.toRealCoordinates X) ∧ IsFixedOverVariable (fun o γ ↦ X γ o) (Λ.toRealCoordinates X) := by
  have hu := (locally_uniform_pi_iff.1 hX).1
  exact (isBoxSubcone_replicationBound_fixed (h := w.toNumberFieldLocalShuktaData) _).finsetBoxFold
    (s := Finset.univ) fun γ _ ↦ ⟨Λ.replication_bound γ _ (hu γ), (Λ.fix γ _ (hu γ)).mono (fun _ _ e ↦ congrFun e γ)⟩

open Fintype in
private theorem component_rank_budget (w : ShuktaAnalyticData L) (sc : DigitApproximationScales)
    (hF : w.fieldConstant ^ 10 ≤ sc.T) :
    2 * (card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 ≤ sc.T ^ 2 := by
  have hT := sc.hundred_le_scale
  have hd := (FrobeniusPrimeConstruction.le_and_sq_le_of_pow_ten_le w hF).2.2 4 (by decide)
  have hD : w.fieldConstant ^ 2 ≤ sc.T / 10 := by
    nlinarith only [hd, hT, sq_nonneg (w.fieldConstant ^ 2 - 10)]
  rw [mul_assoc]
  grw [sc.depth_mul_log_endpoint_le, w.card_basis_index_le_field_constant, hD]
  nlinarith only [hT]

open Classical Sum in
/-- Marks all original stages and nonterminal auxiliary stages. -/
def active_a2 {κ : Type} {Ps : Finset (LiftedFiltration L)} (n : ℕ) : FrobeniusStageIndex κ Ps n → Prop
  | inl _ => True
  | inr x => x.2.2 ≠ Fin.last (2 * n)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates
-- <</REGION A2>>

-- <<REGION A13b>>
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates
open Shukta Shukta.DigitFiltrations MetricCone

open Sum Finset in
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
  let I := Ps × κ × Fin (2 * n + 1)
  let ι := κ ⊕ I
  let Qs := frobeniusStageModulus (Ps := Ps) g T n q
  let A := frobeniusStageProfile (Ps := Ps) g σ n iA tileEnd S
  let g' := extendScaleGrid g T
  have hpc (i : ι × (L ≃ₐ[ℚ] L)) :
      IsBoundedDecreasingDigitProfile n (A i) ∧ g'.IsLogGridStepProfile (A i) ∧ ∀ m μ, A i m μ ≤ 1 := by
    have extend {a : ℕ → ℝ → ℝ≥0} (h : g.IsLogGridStepProfile a) :
        (extendScaleGrid g T).IsLogGridStepProfile a := by
      refine ⟨fun m i _ u hu v hv ↦ ?_, fun m u hu ↦ h.2 m u fun i hi ↦ hu i (hi.trans_le (Nat.le_add_right ..))⟩
      by_cases hi : i < g.K
      · exact h.1 m i hi u hu v hv
      have z x hx := h.2 m x fun j hj hj' ↦
        Set.disjoint_left.1 (g.disjoint_log_grid_intervals (show j ≠ i by omega)) hj' hx
      rw [z u hu, z v hv]
    have box (B : StepBoxUnion g) (hB : ∀ k, B.f k ≤ n) :=
      And.intro (B.prefix_aggregate_bounded_decreasing hB)
        (And.intro (extend B.prefix_aggregate_is_log_grid_step) B.prefix_aggregate_le_one)
    rcases i with ⟨α | ⟨p, α, j⟩, τ⟩ <;> simp only [A, frobeniusStageProfile]
    · refine box _ fun k ↦ ?_
      simp only [galoisIndexedStepBoxes, IsScaledIntegral.intervalBlockBox]
      have hn : 1 ≤ n := sc.one_le_digit_depth
      have hk : (S α).f k ≤ n := h.depth α k
      split_ifs <;> first | omega | have := h.below α k (by omega); omega
    · split
      · simp [IsScaledIntegral.IsLogGridStepProfile, Cone.DigitProfileTruncation.bounded_decreasing_digit_profile_zero]
      · rename_i hσ
        refine box _ fun k ↦ ?_
        obtain ⟨h1, h2, h3⟩ := shear_path_depth_bounds g hσ n (iA α) (tileEnd α)
          (shearSplitIndex g (iA α) (liftedRationalPrime p.1)) (S α) (h.depth α) (j.1 + 1) k
        by_cases e : τ = σ
        · exact e ▸ h1
        by_cases f : τ = 1
        · exact f ▸ h2.trans sc.one_le_digit_depth
        rw [h3 τ f e]
        omega
  obtain ⟨s1, ⟨hw1, hn1, hlo₁, hy1⟩, ht1, htau1, he1, hee, hg1, hg2, hlog, hPairs⟩ :=
    hc1 c (by omega) w sc s2 g h.scale_capacity_bound h.eta hI
  have hi := hI
  obtain ⟨⟨hw2, hn2, -, hy2, ht2⟩, he2, ⟨htau2, hτβ, -⟩, -, -, hwacc⟩ := hi
  have hT : 100 ≤ T := sc.hundred_le_scale
  have hT0 : 1 ≤ T := by linarith only [hT]
  have hTi : T ≤ s2.T := ht2 ▸ le_self_pow₀ hT0 (by decide)
  have h1 := hw1.trans hw2.symm
  have h2 := hn1.trans hn2.symm
  have h3 := hy1.trans hy2.symm
  have hβ := (one_le_pow₀ hT0).trans h.scale_capacity_bound.1.2.2.2.1
  have hb : 100 ≤ g.β * T := by nlinarith only [hβ, hT]
  have hY : 1 ≤ sc.Y ^ n := one_le_pow₀ (by linarith [sc.digit_base_log_and_length_bounds.1])
  have hRound (p : Ps) :
      let Γ := ceilingPrimePower (liftedRationalPrime p.1) (frobeniusRoundingThreshold g T)
      (g.β * T) ^ 3 ≤ (Γ : ℝ) ∧ (Γ : ℝ) ≤ (g.β * T) ^ 4 ∧ 0 < Γ := by
    have h0 : 1 < frobeniusRoundingThreshold g T := one_lt_pow₀ (by linarith only [hb]) (by decide)
    obtain ⟨h1, h2, -⟩ := ceiling_prime_power_bounds p.1.1.P.2.two_le h0
    refine ⟨h1, h2.le.trans ?_, Nat.cast_pos.1 (zero_lt_one.trans (h0.trans_le h1))⟩
    unfold frobeniusRoundingThreshold
    rw [pow_succ' (g.β * T) 3]
    gcongr
    exact (inverse_frobenius_exponent_bounds w p (h.natPrimeFactorSet p p.2).2.2.1).2.2.trans
      (le_mul_of_one_le_left (by linarith only [hT]) hβ)
  have hMod (γ : ι) : Qs γ ≠ 0 ∧ sc.Y ^ n * (g.β * s2.T) ^ cF ≤ Qs γ ∧
      d * Real.log (Qs γ) ≤ T := by
    rw [ht2]
    let Q := Qs γ
    let B := g.β * sc.T
    have hB1 : 1 ≤ B := by linarith
    have key : sc.Y ^ sc.n * B ^ (30 * cF) ≤ (Q : ℝ) ∧
        ∃ a, Q ≤ q a := by
      rcases γ with a | ⟨p, a, j⟩
      · refine ⟨?_, a, le_rfl⟩
        change _ ≤ (q a : ℝ)
        grw [← h.side a, show 30 * cF ≤ c * (sc.n + 1) by rw [Nat.mul_succ]; omega]
      · obtain ⟨-, hΓ4, hΓ⟩ := hRound p
        obtain ⟨hb1, hb2⟩ := rounded_modulus_scaled_bounds (liftedRationalPrime p.1) (frobeniusRoundingThreshold g sc.T) sc.n (q a) (j.1 + 1)
        push_cast [roundingBlockSize] at hb2
        exact ⟨required_a2 hb hY (by exact_mod_cast hΓ) hΓ4 j.2 (by omega) le_rfl (h.side a) hb2, a,
          (Nat.le_mul_of_pos_right _ (pow_pos hΓ _)).trans hb1⟩
    obtain ⟨hM, a, hle⟩ := key
    have hpos := (show 0 < sc.Y ^ sc.n * B ^ (30 * cF) by positivity).trans_le hM
    refine ⟨by exact_mod_cast hpos.ne', le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) hM,
      (mul_le_mul_of_nonneg_left (Real.log_le_log hpos (by exact_mod_cast hle)) (by positivity)).trans ((J a 1).log_modulus_le_budget)⟩
    rw [pow_mul, show B ^ 30 = _ from mul_pow g.β sc.T 30]
    gcongr
    exact le_self_pow₀ hβ (by decide)
  have hF := h.scale_capacity_bound.2.2.2
  have hfc := FrobeniusPrimeConstruction.le_and_sq_le_of_pow_ten_le w hF
  have hd : d ≤ T := w.card_basis_index_le_field_constant.trans hfc.1
  let Dg := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ)
  have hGal : Dg ≤ T := by simpa only [Dg, d, Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank,
    ← w.card_basis_index_eq_finrank] using hd
  have hpow : sc.Y ^ n * (g.β * s2.T) ^ cH ≤ sc.Y ^ n * (g.β * s2.T) ^ cF := by
    gcongr <;> first | omega | bound
  have hp k (hk : k ≤ 30) : T ^ k ≤ s2.T := ht2 ▸ pow_le_pow_right₀ hT0 hk
  have htsq : 10000 ≤ T ^ 2 := by nlinarith only [hT]
  have h21 := hT0.trans hTi
  have hc' : w.fieldConstant ≤ s1.T := ht1.symm ▸ hfc.1.trans hTi
  have hP5 := inv_le_one_of_one_le₀ (one_le_pow₀ (n := 5) h21)
  have he0 := s1.entropy_drop_pos.le
  have ho : 1000 * Dg ^ 2 * s1.e * s1.T ^ 2 ≤ (s2.T ^ 5)⁻¹ := by
    have hGal' : 1000 * Dg ^ 2 ≤ s2.T ^ 3 := by
      grw [hGal, show (1000 : ℝ) ≤ T ^ 2 by linarith only [htsq], ← pow_add, hp 4 (by decide)]
      exact le_self_pow₀ h21 (by decide)
    have he10 : s1.e ≤ (s2.T ^ 10)⁻¹ := he1.symm ▸
      inv_anti₀ (by positivity) (pow_le_pow_right₀ h21 (by omega))
    grw [ht1, hGal', he10]
    field_simp; norm_num
  have budgets {M : ℕ} (hM : (M : ℝ) ≤ T ^ 5) :
      (M : ℝ) * s1.e + s2.e / 2 ≤ 1 / 10 ∧ 3600 * M * s1.e ≤ s2.e ∧ (M : ℝ) ≤ Real.exp s2.T ∧
        (50 * w.fieldConstant * (M : ℝ) ^ 2 * s2.T) ^ 2 * s1.G ≤ s2.G := by
    have h2 := htsq.trans (hp 2 (by decide))
    have hGG : 0 ≤ s1.G := by linarith only [hT, sc.scale_le_size_bound, hg1]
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
      hb, hn'.trans (by linarith only [Real.add_one_le_exp s2.T]), ?_⟩
    have hnorm : 2500 * w.fieldConstant ^ 2 * (M : ℝ) ^ 4 ≤ T ^ 23 := by
      grw [hfc.2.2 2 (by decide), hM, show (2500 : ℝ) ≤ T ^ 2 by linarith only [htsq]]
      ring_nf; rfl
    nlinarith only [hg2, mul_le_mul_of_nonneg_right (hnorm.trans (hp 23 (by decide)))
      (show 0 ≤ s2.T ^ 2 * s1.G by positivity)]
  have hω := hwacc.2.2.1.prime_support_in_coordinates
  have hK (p) (hp : p ∈ Ps) : ∃ K : FrobeniusPrimeContext w c₂ cF s2 g' T σ p κ,
      K.iA = iA ∧ K.Γ = ceilingPrimePower (liftedRationalPrime p) (frobeniusRoundingThreshold g T) ∧
        K.AreFrobeniusProfilesAdmissible Qs A := by
    obtain ⟨hScaledTwistIdentity, hComplexityLtSelectedPrime, hBlockFactorEq, -⟩ := h.natPrimeFactorSet p hp
    let Q := inverseFrobeniusExponent p
    obtain ⟨hQHeightPos, hLevelGadgetBounds, -⟩ := inverse_frobenius_exponent_bounds w p hBlockFactorEq
    have hidx α := (h.tiles α).1.trans (h.tiles α).2
    have htop (α : κ) : residueWindowEnd g' (iA α) Q ≤ g'.K :=
      (Nat.sub_le ..).trans (Nat.add_le_add (hidx α) ((Nat.floor_mono (div_le_div_of_nonneg_right
        (Real.log_le_log (by linarith) hLevelGadgetBounds) g.log_step_pos.le)).trans (Nat.floor_le_ceil _)))
    let a₀ α := residueWindowProfile g' (iA α) Q
    have hpr α := (residue_window_profile_bounds g' (iA α) hQHeightPos).2
    have hSingleProfileBound α := Cone.DigitAssemblyMidpoints.bounded_decreasing_profile_mono_depth (hpr α).1 sc.one_le_digit_depth
    let U : w.ApproximateProjectivePairFamily s1 σ κ a₀ g.β cF :=
      ⟨fun α N _ hN hlogN ↦ (hPairs σ _ N (hSingleProfileBound α)
        (by rw [residueWindowProfile, ← g'.interval_block_box_prefix_aggregate (htop α)]
            exact StepBoxUnion.prefix_aggregate_is_log_grid_step _) (hpr α).2.1
        (hpow.trans (by simpa [hy1, hn1, ht1] using hN)) (ht1 ▸ hlogN)).choose⟩
    obtain ⟨hε, he, hN, hG⟩ := budgets (h.card.trans (le_self_pow₀ hT0 (by decide)))
    have hb := hRound ⟨p, hp⟩
    refine ⟨⟨hwacc, by omega, ht2, hT, h.eta, hF, hScaledTwistIdentity, hComplexityLtSelectedPrime, hBlockFactorEq,
      h.card, by simpa [hn2, hy2] using sc.depth_mul_log_endpoint_le, iA, htop, ?_, s1,
      ⟨h1, h2, h3, ht1, htau1⟩,
      U, ?_, _, ⟨_, rfl⟩, hb.1, hb.2.1⟩, rfl, rfl, ?_, ?_⟩
    · exact fun α ↦ (gridLevel_mono g (hidx α)).trans (mul_le_mul_of_nonneg_left h.scale_capacity_bound.2.1.2.1 g.base_scale_pos.le)
    · exact U.admissible_of_realization w hω
        hc' h1 h2 htau1 h3 ht1.ge
        (fun α ↦ hn2.symm ▸ hSingleProfileBound α) hε he hlog hN hG hP5 ho
    · exact hn2.symm ▸ hpc
    · intro γ
      change _ ∧ s1.Y ^ s1.n * (g.β * s1.T) ^ (cF : ℝ) ≤ _ ∧ _
      simpa only [hy1, hn1, ht1, Real.rpow_natCast] using hMod γ
  choose K hKA hKG hKP using hK
  classical
  haveI : ∀ γ, NeZero (Qs γ) := fun γ ↦ ⟨(hMod γ).1⟩
  obtain ⟨D, instD, decD, Z, Y, hu, hinl, hYZ, huY⟩ :=
    IsFiniteStepPresentation.extended_sample_modulus_bounds w g T n Ps q X V h.unitIntervalMeasure
  have huY' := (locally_uniform_pair_iff.1 huY).1
  have hUY := (locally_uniform_pi_iff.1 huY').1
  have ht (α : κ) : 10 * d * sc.Y ^ n ≤ s2.τ * q α := by
    refine ((le_inv_mul_iff₀ g.base_scale_pos).2 ?_).trans (mul_le_mul_of_nonneg_right hτβ (by positivity))
    refine le_trans ?_ (hMod (inl α)).2.1
    have h10 : 10 ≤ g.β * T := by linarith
    have hY' := zero_le_one.trans hY
    have hB : 1 ≤ g.β * s2.T := by bound
    grw [← show 2 ≤ cF by omega, ← hTi, hd]
    nlinarith only [mul_le_mul_of_nonneg_right h10 (show 0 ≤ g.β * T * sc.Y ^ n by positivity)]
  let F : Finset (ι × (L ≃ₐ[ℚ] L)) := univ.filter fun i ↦ active_a2 n i.1
  have ha0 : ∀ i ∉ F, A i = 0 := by
    rintro ⟨i, τ⟩ hi
    have ht : ¬ active_a2 n i := fun e ↦ hi (mem_filter.2 ⟨mem_univ _, e⟩)
    rcases i with a | ⟨p, a, j⟩
    · exact (ht trivial).elim
    obtain rfl : j = Fin.last (2 * n) := not_not.mp ht
    by_cases hσ : σ = 1
    · simp [A, frobeniusStageProfile, hσ]
    ext m μ
    simp [A, n, frobeniusStageProfile, hσ, StepBoxUnion.prefixAggregate,
      shear_path_terminal_depth_zero _ _ _ _ _ _ _ (h.depth a)]
  choose J0 hJ0 using fun α aut ↦
    (J α aut).rescaleRank w hw1 hn1 hlo₁ hy1 (hTi.trans ht1.ge) hee hg1
      (htau1.symm ▸ htau2) (by simpa [htau1, hy1, hn1] using ht α)
  choose J1 hJ1 using fun (x : I) aut ↦
    let ⟨hn, hg, hA1⟩ := hpc (inr x, aut)
    let ⟨_, hm, hl⟩ := hMod (inr x)
    hPairs aut _ _ hn hg hA1 (hpow.trans hm) (hl.trans hTi)
  let pairs (i : F) : w.HasApproximateProjectivePair s1 i.1.2 (Qs i.1.1) (A i.1) :=
    match i.1 with
    | (inl α, aut) => J0 α aut
    | (inr x, aut) => J1 x aut
  have hCopySupportControl : (F.card : ℝ) ≤ T ^ 5 := by
    refine (Nat.cast_le.2 (card_le_univ F)).trans ?_
    push_cast [Fintype.card_prod]
    nlinarith only [mul_le_mul h.card_a2 hGal (by positivity) (by positivity)]
  obtain ⟨hε, he, hN, hG⟩ := budgets hCopySupportControl
  obtain ⟨Λ, hStepEstimate, hVanishing⟩ := ShuktaAnalyticData.GradedSubspaceFamily.exists_realization_of_projective_pairs w F ha0 pairs hω hc'
    h1 h2 htau1 h3 ht1.ge (fun i ↦ hn2.symm ▸ (hpc i).1)
    hε he hlog hN hG hP5 ho
  obtain ⟨hsplit, hadm, hnorm, -⟩ :=
    IsFiniteStepPresentation.GradedSubspaceFamily.realization_split_norm_sq_eq Λ Y huY'
  have hfix := IsFiniteStepPresentation.GradedSubspaceFamily.aux_realization_fixed_of_factors Λ Y huY' Z hYZ
  let y (γ : ι) (aut : L ≃ₐ[ℚ] L) :=
    if hm : (γ, aut) ∈ F then (pairs ⟨_, hm⟩).Y (Y γ) else 0
  have hy γ : Λ.part γ (Y γ) = finsetBoxFold univ (y γ) := by
    simp only [hStepEstimate, ShuktaAnalyticData.projectiveComponentBoxSum, y]
  have hy' (x : I) aut :
      w.HasNearbyRationalFiltration (y (inr x) aut) (s2.T ^ cH) (g.β * s2.T ^ cH) (s2.T ^ (c₂ + 10))⁻¹ := by
    unfold y
    split
    · exact he1 ▸ hJ1 x aut _ (hUY _)
    · exact ⟨0, .mono .inducedConstruction (by bound) (by positivity), by rw [dist_self]; bound⟩
  let z := finsetBoxFold univ fun i ↦ Λ.part (inr i) (Y (inr i))
  have hcard : (Fintype.card I : ℝ) ≤ T ^ 4 := by
    have hd := h.card_a2
    simp only [FrobeniusStageIndex, Fintype.card_sum, Nat.cast_add] at hd
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card κ)]
  have hY0 := Real.log_nonneg (by linarith [sc.seven_le_upperY] : 1 ≤ sc.Y)
  have hB := (component_rank_budget w sc hF).trans (pow_le_pow_right₀ hT0 (by decide : 2 ≤ 4))
  have happrox := IsFiniteStepPresentation.rational_nested_box_sum_of_inner_lifts (cH := cH)
    (by omega : 60 * (30 * (cH + c₂ + 10)) ≤ c) w sc g (fun i ↦ y (inr i)) h.scale_capacity_bound hcard (by simpa only [ht2] using hy')
  have hbase : (finsetBoxFold univ fun α ↦ Λ.part (inl α) (Y (inl α))) = w.boxGaloisLiftFamilies J X := by
    simp only [ShuktaAnalyticData.boxGaloisLiftFamilies, hy, ShuktaAnalyticData.boxGaloisLifts, y]
    refine finset_box_fold_congr_on fun α _ ↦ finset_box_fold_congr_on fun aut _ ↦ ?_
    rw [dite_eq_left (mem_filter.2 ⟨mem_univ _, trivial⟩ : (inl α, aut) ∈ F), hinl α]
    rw [hJ0]
  have hsq : radialNorm z ^ 2 ≤ (T ^ 4) ^ 2 := by
    simp only [z, hnorm]
    refine (sum_le_card_nsmul _ _ (2 * d ^ 2 * n * Real.log sc.Y + 1) fun i _ => ?_).trans ?_
    · simpa only [hn2, hy2] using Λ.radial_norm_sq_eq_weighted_rank_sum (inr i) _ (hUY _)
    · rw [card_univ, nsmul_eq_mul]
      nlinarith only [mul_le_mul hcard hB (by positivity) (by positivity)]
  refine ⟨⟨s2, hI, ⟨D, Z, hu, z, hadm, hfix,
    le_of_sq_le_sq hsq (by positivity),
    by simpa only [z, hy] using happrox, Y, hinl, hYZ, huY, Λ, ?_, ?_⟩,
    K, hKA, hKG, hKP⟩⟩
  · rw [hsplit, hbase]
  · exact fun p α ↦ hVanishing _ fun aut hm ↦ (mem_filter.1 hm).2 rfl

/-- Computes the local pairing of the corrected realization with side information against the weighted residue and side sample splice. -/
def frobeniusLocalPairing (w : ShuktaAnalyticData L) {sc : DigitApproximationScales} {κ : Type} [Fintype κ] {q : κ → ℕ} [∀ α, NeZero (q α)]
    {a : κ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (a α)) (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α))
    {Θ : κ → Type} (V : ∀ α, DigitSampleSpace → Θ α) (BucketPayloadArray : w.W.M.F) (s : κ → LiftedFiltration L → ℝ) (p : LiftedFiltration L) : ℝ :=
  (w.toPlaceEmbedding p).b ((w.boxGaloisLiftFamilies J X ⊞₂ BucketPayloadArray) ⊞₂ kernelPartitionFiltration w.W (fun o α ↦ V α o))
    ((w.toPlaceEmbedding p).centeredFiltrationLift (spliceConfig w.W (fun α o ↦ (p.1.ι (w.liftBasisVariable 1 (X α) o), V α o)) (fun α ↦ (s α p).toNNReal)))

open Real in
/-- Sums the weighted residue and side-sample entropy costs and the scale-dependent Frobenius approximation errors. -/
def frobeniusPairingError (sc : DigitApproximationScales) (g : IsScaledIntegral) {κ : Type} [Fintype κ] (iA : κ → ℕ) (Θ : κ → Type) [∀ α, Fintype (Θ α)]
    (s : κ → LiftedFiltration L → ℝ) (p : LiftedFiltration L) : ℝ :=
  ∑ α, (s α p * (log (p.1.P : ℕ) + log (Fintype.card (Θ α)) + 3 * g.η) +
    200 * sc.n * log (g.β * sc.T) * g.β * exp (iA α * g.η) / (p.1.P : ℕ)) + g.β / sc.T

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
def sumIndexedSampleFamily {κ : Type} : κ ⊕ κ → Unit
  | .inl _ | .inr _ => ()
end ShuktaAnalysis.Field.GaloisShuktaAnalysis.IndependentSideSampleSplicing

namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}

end ShuktaAnalysis.Field

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone
namespace ShuktaAnalyticData
variable (w : ShuktaAnalyticData L)

open Finset in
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
  letI := Classical.decEq ν
  letI := Classical.decEq (L ≃ₐ[ℚ] L)
  have hτ := sc.mismatch_tolerance_pos
  have he := sc.entropy_drop_pos
  have hG := sc.hundred_le_scale.trans sc.scale_le_size_bound
  have he1 := sc.errorParam_lt_one.le
  have hs' : √sc.G ≤ sc.G := Real.sqrt_le_self_iff.mpr (.inr (by linarith))
  have heq := Real.sq_sqrt (show 0 ≤ sc.G by linarith)
  have hf := scaled_comparison_norm_le w integerNodeProjectiveConv (Real.one_le_sqrt.2 (by linarith)) he he1
    (heq.symm ▸ (entropy_le_log_fintype_card integerNodeProjectiveConv).trans hH)
  rw [heq] at hf
  have hc0 := (Nat.cast_nonneg (α := ℝ) (Fintype.card w.D)).trans w.card_basis_index_le_field_constant
  refine (w.dist_box_le_of_prime_weight_dist_box sc hω hc (stabilityMargin := 2 * sc.e) hx'.2.1 hx.2.1
    (partitionFiltration2_mean_eq_zero w.W integerNodeProjectiveConv) hf
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (mul_div_assoc _ _ _).le
    (by positivity) (by rw [mul_comm 3000, mul_assoc]; gcongr; linarith) ?_).trans (by linarith)
  refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono sc.ω
    (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison sc.ω hx'.2.2 hx.2.2)
    (by norm_num) ?_
  rintro P hP ⟨h₁, h₂⟩
  have hp := hω hP
  have h7 := sc.ω.seven_le_supported_prime P hP
  obtain ⟨E, ⟨hu, hE⟩, hi⟩ := hE P hP
  have hmP := Nat.cast_lt.1 (hml.trans_le (sc.has_bounded_filtration_support P hP).1)
  let u := ZMod.unitOfCoprime m ((P.2.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt hm hmP)).symm.pow_right sc.n)
  let k (i : ν × (L ≃ₐ[ℚ] L)) d := w.readIndexedCoordinate P sc.n (i.2 • κ i.1 d)
  let E' i o := u.val * E i o + k i (Z o)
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
  have hm' α τ : uniformEventProb (fun o ↦ E' (α, τ) o ≠ w.readIndexedCoordinate P sc.n (τ • V' α o)) ≤ sc.τ := by
    refine (DigitFiltrationStabilizerProjection.eventProb_le_add_of_covered (hE α τ) (hV' α)
      (fun o h1 h2 ↦ ?_)).trans (by linarith only [hτ])
    simp only [not_not, ne_eq] at h1 h2 ⊢
    have hm0 : τ • (m : 𝓞 L) = (m : 𝓞 L) := map_natCast (MulSemiringAction.toRingHom _ _ τ) m
    simp only [E', k, u, ZMod.coe_unitOfCoprime, h2, smul_add, smul_mul', map_add,
      w.prime_power_residue_mul hp, hm0, w.prime_power_residue_natCast hp, ← h1]
  let f := w.toRationalShuktaData.assembleDigitBox P sc.n a
  let z' := kernelPartitionFiltration (w.A.res P) Z
  have hcone : f E' ⊞₂ z' = f E ⊞₂ z' := by
    let C := w.core P
    have h := congrArg C.levelSliceRel hbox
    erw [C.core_map_box, C.core_map_box, C.core_map_partitionFiltration integerNodeProjectiveConv] at h
    simpa only [f, z', w.toRationalShuktaData.multidigit_assembly_eq_core_image P h7] using! h
  rw [w.reduced_subspace_hom_partition hp integerNodeProjectiveConv, two_mul]
  refine (dist_triangle_right _ _ (f E' ⊞₂ z')).trans
    (add_le_add ((dist_box_same_right_le _ _ z').trans (h₁ E' ⟨hu', hm'⟩)) ?_)
  rw [hcone]
  exact (dist_box_same_right_le _ _ z').trans (h₂ E ⟨hu, fun α τ ↦ (hE α τ).trans (by linarith only [hτ])⟩)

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

open Classical Sum Real in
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
        ∑ α, s α p * log (Fintype.card (Θ α)) := by
  let lv := U.lv
  letI := lv.stageModulusNeZero
  have hJ := lv.extended_samples_uniform_with_side
  obtain ⟨hU, hV, hWV⟩ := locally_uniform_pair_iff.1 hJ
  have hΛ := realization_admissible lv.Λ hU
  let E α := reduceModularSample p (X α)
  have hE α : IsDeterminedBy (E α) (fun o γ ↦ lv.extendedSamples γ o) := fun o o' e ↦
    congrArg (fun x ↦ reduceModularSample p (fun _ ↦ x) o)
      (by simpa only [lv.extended_samples_inl_eq] using! congrFun e (inl α))
  have hI :=
    jointly_indep_comp (locally_uniform_pi_iff.1 hC.unitIntervalMeasure).2
      fun _ x ↦ (reduceModularSample p (fun _ ↦ x.1) default, x.2)
  let W₁ o γ := lv.extendedSamples γ o
  let Λ := lv.Λ.toRealCoordinates lv.extendedSamples
  let m α := (s α p).toNNReal
  let P {Δ : Type} := kernelPartitionFiltration w.W (Γ := Δ)
  let v := w.toPlaceEmbedding p
  let b y z := v.b y (v.centeredFiltrationLift z)
  let z := spliceConfig w.W (fun α ↦ commonRefinement (E α) (V α)) m
  let cost := ∑ α, (m α : ℝ) * Real.log (Fintype.card (Θ α))
  suffices H : b (Λ ⊞₂ P (fun o α ↦ V α o)) z ≤ b Λ (spliceConfig w.W E m) + cost by
    unfold frobeniusLocalPairing residueSampleSplice
    rw [← lv.realization_eq_original_box_correction]
    simpa only [cost, m, coe_toNNReal _ (hC.weights _ _).1] using! H
  classical
  let h := w.toNumberFieldLocalShuktaData
  obtain ⟨hVU, hVI⟩ := locally_uniform_pi_iff.1 hV
  have hVf (α : κ) : IsDeterminedBy (V α) (fun o α ↦ V α o) := fun _ _ e ↦ congrFun e α
  have hi (α : κ) := hWV.mono (hE α) (hVf α)
  refine le_trans (b := b Λ z + _) ?_ (add_le_add ?_ le_rfl)
  · haveI := h.toExt.extended_filtered_system_is_dense
    obtain ⟨B, hB, hOff⟩ := hV.exists_lift_of_slice_tuple_mem_up hWV.symm
    let t := B.top w.W
    let u := B.negateInput w.W
    have ht : t = P (fun o α ↦ V α o) := hB.top
    have opp := DigitBlock.opposite_pairs (W := w.W) B
    have ft : IsFiniteSupportFiltrationImage h t := ht ▸ finite_support_image_of_local_expansion hB.localExpansion
    have fu := finite_support_image_negate_input (h := h) B
    have hu0 := fu.slope_moment_zero
    have hΛ' : ValuedFiltration.IsSplitAlongFiltration t u Λ :=
      DigitBlock.compatible_of_generated_away_block (hΛ.2.complCoordPartition hOff)
    have hab := centered_box_lift_comparison v (x := Λ ⊞₂ t)
      (by simp [ValuedFiltration.slope_moment_box_add, Λ, hΛ.1.slopeMoment, ft.slope_moment_zero]) hu0 ft.slope_moment_zero opp.symm
      (fu.centered_lifts_opposite_of_finite_support (isometric_place_embedding_on_partitions h) p ft)
      (opp.to_param_constraints (opp.is_split_along_box hΛ' opp.is_split_along_opposite_left)).symm
      (GaussianPlaceApproximation.embedded_matrix_degree_defect_zero v z)
    rw [opp.box_box_opposite_cancel hΛ'] at hab
    have hb : conePairing u z ≤ b u z := sub_nonneg.1
      (reduction_rank_gain_nonneg v hu0 (SpliceCentering.splice_config_mean_eq_zero w.W hI.1 m))
    have hcost : -cost ≤ conePairing u z := by
      refine le_trans ?_ (DigitFiltrations.pairing_finset_box_fold u Finset.univ _)
      simp_rw [cost, ← Finset.sum_neg_distrib, cone_pairing_smul_right, ← mul_neg]
      gcongr with α
      change -Real.log _ ≤ conePairing u (kernelPartitionFiltration w.W (commonRefinement (E α) (V α)))
      rw [(partition_joint_eq_box_of_indep (W := w.W) (hi α)).1]
      have hzero := pairing_block_away_eq_zero (B.replication_bound (W := w.W)).2 B.finitely_supported_top.2
        (((partitionFiltration_fixed_by_stabilizer (hi α).1).mono (hE α)).complCoordPartition hOff)
      have hp := opp.pairing_opposite_eq_neg (DigitBlock.compatible_of_block_supported
        (((partitionFiltration_fixed_by_stabilizer (W := w.W) (hVU α).1).mono (hVf α)).on hB.ge))
      rw [cone_pairing_comm _ t, cone_pairing_comm _ u, ht] at hp
      simp only [P, pairing_partition_of_factors_through hV.1 (hVf α), (hVU α).H] at hp
      linarith only [pairing_sum_le_pairing_box u (P (E α)) (P (V α)), hzero, hp]
    rw [← ht]
    dsimp only [b] at *
    linarith only [hcost, hab, hb]
  · have hr := (isBoxSubcone_replicationBound_fixed (h := h) W₁).finsetBoxFold (s := Finset.univ)
      fun α _ ↦ smul_partFiltration2_mem_fixed_cone hWV.1 (hE α) (m α)
    dsimp only [b]
    rw [show z = _ from splice_joint_eq_box_of_indep (h := h) E V hI hi m, cone_box_comm]
    simpa [finset_box_sum_const_zero, spliceConfig] using
      placePairing_finsetBox_partition_le (h := h) (isometric_place_embedding_on_partitions h) p hVI hWV.symm
      (r := spliceConfig w.W E m) hr.2 hr.1 hΛ.1 (V := fun _ ↦ W₁) (v := fun _ ↦ 0)
      (fun α ↦ (isBoxSubcone_replicationBound_fixed (h := h) (V α)).zero)
      (fun _ ↦ (fixed_over_variable_is_closed_cone _).1.zero) hVU
      (fun α ↦ (indep_coordinate_digits_of_ne hJ.swap α).mono
        (fun _ _ e ↦ e) (fun _ _ e ↦ congrArg (fun x ↦ (x.2, x)) e))
      (fun _ _ _ e ↦ e) (fun _ ↦ hΛ.2.mono fun _ _ ↦ congrArg Prod.fst) m

open Classical in
/-- The place pairing against a scaled residue splice is at most the scaled fiber pairing plus twice the centered norm. -/
theorem local_residue_splice_pairing_upper (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {κ : Type} [Fintype κ] [DecidableEq κ] {q : κ → ℕ} [∀ α, NeZero (q α)]
    (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (hX : IsLocallyUniform fun o α ↦ X α o) (y : w.W.M.F) (s t : κ → ℝ≥0) (primeWeightCap : ℝ≥0)
    (hst : s = primeWeightCap • t) :
    (w.toPlaceEmbedding p).b y ((w.toPlaceEmbedding p).centeredFiltrationLift (residueSampleSplice w p X s)) ≤
      primeWeightCap * conePairing (w.reduceFiltration p y) (spliceConfig (w.A.res p.1.P) (fun α ↦ reduceModularSample p (X α)) t) + 2 * radialNorm y.centerBySlopeMoment := by
  have hC :=
    jointly_indep_comp (locally_uniform_pi_iff.1 hX).2
      fun _ x ↦ reduceModularSample p (fun _ ↦ x) default
  have hr := exists_scaled_lift_of_error_bound w p hC hC.1 t
  have hm := SpliceCentering.splice_config_mean_eq_zero (w.A.res p.1.P) hC.1 t
  subst s
  unfold residueSampleSplice
  rw [spliceConfig_smul]
  refine (PrimeLocalScalarExtension.local_pairing_le_reduced_centered (w.res p) y _ _).trans_eq ?_
  congr 2
  change conePairing (w.reduceFiltration p y).centerBySlopeMoment (w.reduceFiltration p (residueSampleSplice w p X t)).centerBySlopeMoment = _
  erw [hr, ValuedFiltration.centered_innerProd_eq_sub_means
    (RankedSubspaceSystem.total_valuation_eq_total_mass.trans (w.A.res p.1.P).mass), hm, mul_zero, sub_zero]
  rfl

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

open Classical Fintype Finset in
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
  let lv := U.lv
  letI := lv.stageModulusNeZero
  have hU := lv.extended_samples_uniform_with_side.joint_uniform_fst
  have hu := (locally_uniform_pi_iff.1 hU).1
  rw [(IsFiniteStepPresentation.GradedSubspaceFamily.realization_split_norm_sq_eq _ _ hU).2.2.2]
  refine (sum_le_card_nsmul _ _ (sc.T ^ 2) fun γ _ ↦ ?_).trans ?_
  · have h := lv.Λ.radial_norm_sq_eq_weighted_rank_sum γ _ (hu γ)
    rw [U.inner.1.2.1, U.inner.1.2.2.2.1] at h
    exact h.trans (component_rank_budget w sc hyp.scale_capacity_bound.2.2.2)
  · rw [card_univ, nsmul_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_right hyp.card_a2 (sq_nonneg sc.T)]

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
  obtain ⟨hX, hW, hi⟩ := locally_uniform_pair_iff.1 hG.joint_shift_samples_uniform
  let A γ := modularBasisCoordinates w.D (coordinateModuli γ)
  let Side := κ → modularBasisCoordinates w.D ω
  let F := w.binaryFormBasisPolynomial 1
  let e (z : Side) := Equiv.addRight fun γ ↦
      if h : ∃ α, pos α = γ then reduceBasisCoords F (coordinateModuli γ) (liftModularBasisVector F (z h.choose))
      else 0
  obtain ⟨k, hk, hkW⟩ := exists_rename_by_dependent_equiv hX hi e
  let sp := ((Equiv.piEquivPiSubtypeProd (· ∈ Set.range pos) A).prodCongr (Equiv.refl Side)).trans
    ((Equiv.prodAssoc ..).trans (((Equiv.ofInjective pos hG.inj).piCongrLeft _).symm.prodCongr (.refl _)))
  obtain ⟨hX, _, hXi⟩ := locally_uniform_pair_iff.1
    (DigitProbabilityLemmas.locally_uniform_comp_equiv hG.joint_shift_samples_uniform sp)
  obtain ⟨B, hB, hBi⟩ := hX.exists_lift_of_slice_tuple_mem_up hXi
  obtain ⟨C, hC, hCi⟩ := hW.exists_lift_of_slice_tuple_mem_up hi.symm
  refine ⟨k, B, C, ?_, fun α ↦ congrArg (fun f o ↦ f o α) hkW, hB, hC, hCi, hBi⟩
  intro γ
  funext o
  refine (congrFun (congrFun hk o) γ).trans ?_
  simp only [e, Equiv.coe_addRight, Pi.add_apply, shiftSelectedModularSamples]
  split_ifs <;> first | rfl | exact add_zero _

theorem block_top_and_dual_are_paired {K : Type} [Field K] (W : FilteredSubspaceSystem K) (B : DigitBlock) : ValuedFiltration.IsOppositeFiltration (B.top W) (B.negateInput W) :=
  B.opposite_pairs

open ValuedFiltration in
/-- Convolution preserves compatibility with the top and dual filtrations of a block. -/
theorem block_compatible_box {K : Type} [Field K] (W : FilteredSubspaceSystem K) (B : DigitBlock) {y y' : W.M.F}
    (hy : IsSplitAlongFiltration (B.top W) (B.negateInput W) y) (hy' : IsSplitAlongFiltration (B.top W) (B.negateInput W) y') :
    IsSplitAlongFiltration (B.top W) (B.negateInput W) (y ⊞₂ y') :=
  B.opposite_pairs.is_split_along_box hy hy'

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusShiftComparison

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusShiftComparison.AuxiliaryBlockOrthogonality
open Shukta Shukta.DigitFiltrations MetricCone

theorem reduced_block_facts {w : ShuktaAnalyticData L} (p : LiftedFiltration L) {Γ : Type} {E : DigitSampleSpace → Γ} {B : DigitBlock} (hB : B.Is E) {y : w.W.M.F}
    (hy : ValuedFiltration.IsSplitAlongFiltration (B.top w.W) (B.negateInput w.W) y) :
    ValuedFiltration.IsSplitAlongFiltration (B.top (w.A.res p.1.P)) (B.negateInput (w.A.res p.1.P)) (w.reduceFiltration p y) ∧
      conePairing (w.reduceFiltration p y) (B.top (w.A.res p.1.P)) = conePairing y (B.top w.W) := by
  haveI : w.W.IsDense := w.extended_filtered_system_is_dense
  let h := w.toNumberFieldLocalShuktaData
  have op := B.opposite_pairs (W := w.W)
  have ht := hB.top (W := w.W)
  have hu : IsFiniteSupportFiltrationImage h (B.top w.W) := ht ▸ finite_support_image_of_local_expansion hB.localExpansion
  have he := reduce_compatible_box_and_pairing h p hu
    (finite_support_image_negate_input B) op op hy
    (by simpa only [one_smul] using reduced_scaled_block_pair_is_opposite h p B 1)
  rw [reduce_block_top_eq, reduce_block_opposite_eq] at he
  exact ⟨he.1, he.2.1⟩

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
  exact (reduced_block_facts p hB (DigitBlock.compatible_of_generated_away_block
    ((realization_admissible Λ hG.base_modular_samples_uniform).2.complCoordPartition hA))).1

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
  exact (pairing_joint_full_of_indep hG.joint_shift_samples_uniform.indep_generated_of_disjoint_supports hfix).2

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
  refine ⟨0, fun c _ cF _ w sc g B σ p κ _ _ K ν _ _ Q _ a r Λ X pos ω _ W hG k S R hk _ _ _ _ _ ↦ ?_⟩
  have hu := (locally_uniform_pi_iff.1 hG.base_modular_samples_uniform).1
  have e : k • Λ.toRealCoordinates X = Λ.toRealCoordinates (shiftSelectedModularSamples w X pos W) := by
    simp only [ShuktaAnalyticData.GradedSubspaceFamily.toRealCoordinates, smul_finset_box_fold]
    exact finset_box_fold_congr_on fun γ _ ↦ (Λ.eqv γ k (X γ) (hu γ)).trans (congrArg (Λ.part γ) (hk γ))
  simp only [← e, FilteredSubspaceSystem.smul_eq_act_on_filtration, NumberFieldLocalShuktaData.reduceFiltration_dist_eq]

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
  apply (FiniteDigitModels.opposite_compatible_set_is_cone (sourceBlock.opposite_pairs (W := w.W))).finsetBoxFold
  intro γ _
  by_cases hγ : γ ∈ Set.range pos
  · obtain ⟨α, rfl⟩ := hγ
    exact DigitBlock.compatible_of_block_supported (((Λ.fix _ _ (hU _)).mono fun _ _ e ↦ congrFun e α).on hBX.ge)
  · exact DigitBlock.compatible_of_generated_away_block
      (((Λ.fix _ _ (hU _)).mono fun _ _ e ↦ congrFun (congrArg Prod.fst e) ⟨γ, hγ⟩).complCoordPartition
        hSelectedBlockAwayFromComplement)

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
  rintro c _ cF _ w sc g B σ p κ _ _ K ν _ _ Q _ a r Λ X pos ω _ W hG k S C _ _ _ hC _ _ _ ⟨n, Γ, f, s, rfl⟩
  have := w.extended_filtered_system_is_dense
  let y := Λ.toRealCoordinates X
  have hf := (realization_admissible Λ hG.base_modular_samples_uniform).2
  have hi := hG.joint_shift_samples_uniform.indep_generated_of_disjoint_supports
  refine (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ ?_).trans
    (DigitFiltrations.pairing_finset_box_fold (w.reduceFiltration p y) _ _)
  erw [cone_pairing_smul_right, ← rational_filtration_pairing_bound w.toNumberFieldLocalShuktaData p (hC.localExpansion.comp (f i))]
  refine mul_nonneg (s i).2 ?_
  exact (pairing_joint_full_of_indep
    (hi.mono (fun _ _ e ↦ e) fun _ _ ↦ congrArg (f i)) hf).2.ge.trans ((w.res p).reduceFiltration_norm_eq _ _)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusShiftComparison.AuxiliaryBlockOrthogonality
-- <</REGION C>>

-- <<REGION D1>>
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ModularShearBounds
open Shukta Shukta.DigitFiltrations MetricCone

open NumberField in
/-- Bounds the coordinates of a multiplied modular lift in the binary-form basis in terms of the multiplier's house. -/
theorem abs_repr_mul_lift_le_basis_house (w : ShuktaAnalyticData L) {q : ℕ} [NeZero q] (u : 𝓞 L) {H : ℝ} (hu : house (u : L) ≤ H)
    (x : modularBasisCoordinates w.D q) (i : w.D) :
    (|((w.binaryFormBasisPolynomial 1).repr (u * liftModularBasisVector (w.binaryFormBasisPolynomial 1) x) i : ℝ)|) ≤ w.fieldConstant ^ 2 * Fintype.card w.D * H * q := by
  let y := liftModularBasisVector (w.binaryFormBasisPolynomial 1) x
  have hc := w.uniform_field_degree_estimates.hundred
  have hy := house_nonneg (y : L)
  have hH := (house_nonneg _).trans hu
  refine ((w.uniform_field_degree_estimates.house 1 (u * y)).1 i).trans ?_
  change _ * house ((u : L) * (y : L)) ≤ _
  grw [house_mul_le, hu, show house (y : L) ≤ _ from w.house_lift_modular_basis_vector_le 1 x]
  ring_nf
  rfl

open Nat in
/-- For a sufficiently large exponent, the probability that a bounded shear wraps in the modular lift is at most inverse T to power 901. -/
theorem exists_shear_wrap_prob_le_inv_pow : ∃ c₃ : ℕ, ∀ c : ℕ, c₃ ≤ c → ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral), w.HasAccurateFieldWindow c sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (FirstLabelType SecondLabelType : Type) [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
      (N : ℕ) [NeZero N] (coordinateModuli : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (coordinateModuli γ)] (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli)
      (u : 𝓞 L), NumberField.house (u : L) ≤ sc.T ^ 62 →
      uniformEventProb (fun o ↦ w.liftBasisVariable 1 (w.translateBasisVariable 1 shearProfileData.X (fun o ↦ u * w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j)) o)) o ≠
        w.liftBasisVariable 1 shearProfileData.X o + u * w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
  refine ⟨966, ?_⟩
  intro c hc w sc g hR _ _ _ _ _ _ _ _ _ _ _ _ N _ Q _ D u hu
  let T := sc.T
  have hT := sc.hundred_le_scale
  have h1 : 1 ≤ T := by linarith
  obtain ⟨hD, -, hF⟩ := FrobeniusPrimeConstruction.le_and_sq_le_of_pow_ten_le w hR.2.2.2
  have hd := w.card_basis_index_le_field_constant.trans hD
  let q := Q (.inr D.j)
  let r : ℝ := w.fieldConstant ^ 2 * Fintype.card w.D * T ^ 62 * q
  let v o := u * w.liftBasisVariable 1 (D.U (.inr D.j)) o
  have h := D.unitIntervalMeasure
  have hi : Indep D.X v := DigitProbability.indep_of_right_factor h.indep_generated_of_disjoint_supports fun o o' e ↦ by
    simp only [v, ShuktaAnalyticData.liftBasisVariable, D.inr_factors_through_T1 D.j o o' (congrArg Prod.snd e)]
  refine (prob_lift_translate_ne_add_le _ h.joint_uniform_fst hi (B := ⌊r⌋₊) fun o ↦
    Finset.sup_le fun i _ ↦ le_floor (by simpa using abs_repr_mul_lift_le_basis_house w u hu (D.U (.inr D.j) o) i)).trans ?_
  rw [div_le_iff₀ (cast_pos.2 (NeZero.pos N)), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  calc
    _ ≤ T * (T * T * T ^ 62 * q) * T ^ 901 := by
      grw [floor_le (show 0 ≤ r by positivity)]
      dsimp only [r]; gcongr <;> exact hF 2 (by decide)
    _ = (q : ℝ) * T ^ 966 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hc) (by positivity)).trans D.base_modulus_N_bounds.1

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
  have hP : (1 : ℝ) ≤ (p.1.P : ℕ) := Nat.one_le_cast.2 p.1.P.2.one_lt.le
  have hpow := K.prime_pow_basis_card_le_scale
  refine ⟨C, hC, Classical.decEq C, c₀, ul, h0, hcard.symm, h2, ?_,
    residue_frobenius_comp_injective p K.frob hinj, ?_, ?_⟩
  · rw [hcard, hnorm, Nat.cast_pow, K.T_eq]
    exact (pow_le_pow_right₀ hP (w.card_basis_index_eq_finrank ▸ hfd)).trans
      (hpow.trans (le_self_pow₀ hB1 (by decide)))
  · intro v n hn h
    exact hn.not_ge (hneg v n (MulAction.injective σ
      (h.trans (map_intCast (MulSemiringAction.toRingHom _ (𝓞 L) σ) n).symm)))
  · intro v
    have hp := (inverse_frobenius_exponent_bounds w p hpow).2.2
    have hf := (pow_le_pow_right₀ hb.one_le (by decide : 5 ≤ 10)).trans K.field_constant_le_scale
    grw [hH v, hf, hp]
    rw [← pow_two, K.T_eq, ← pow_mul]
    gcongr <;> decide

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
  have hP : 2 ≤ P := Nat.ofNat_le_cast.mpr p.1.P.2.two_le
  obtain ⟨hnorm, hf, -⟩ := residue_norm_prime_pow_and_degree p
  have hq : (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) : ℝ) = P * Q := by
    change (Ideal.absNorm p.1.residueKernelIdeal : ℝ) = _
    rw [hnorm, Nat.cast_pow]
    change P ^ liftedResidueDegree p = P * P ^ (liftedResidueDegree p - 1)
    rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ liftedResidueDegree p from hf)]
  obtain ⟨hQ1, hQ, -⟩ := inverse_frobenius_exponent_bounds w p K.prime_pow_basis_card_le_scale
  have he : Real.exp g.η ≤ comparisonBase := (exp_eta_le_fifty_div_fortyNine g).trans (by linarith)
  have hlev i := hβ.trans_le (beta_le_scaled_grid_level g i)
  have hlo := hlev (a + 1)
  have htop : scaledGridLevel g iU ≤ scaledGridLevel g a * Q := by
    refine (gridLevel_mono g (Nat.sub_le ..)).trans ?_
    rw [hadd]
    refine mul_le_mul_of_nonneg_left ((Real.le_log_iff_exp_le (zero_lt_one.trans_le hQ1)).1 ?_) (hlev a).le
    exact (le_div_iff₀ g.log_step_pos).1 (Nat.floor_le (div_nonneg (Real.log_nonneg hQ1) g.log_step_pos.le))
  refine ⟨lo, max lo (scaledGridLevel g a * Q), beta_le_scaled_grid_level g _, le_max_left _ _, ?_, ?_, ?_⟩
  · rw [show lo = scaledGridLevel g a * Real.exp g.η by simp [lo, hadd], ← mul_max_of_nonneg _ _ (hlev a).le]
    have ha : scaledGridLevel g a ≤ g.β * comparisonBase := K.anchor_level_le_scaled_beta α₀
    have hmax : max (Real.exp g.η) Q ≤ comparisonBase := max_le he hQ
    grw [ha, hmax]
    rw [K.T_eq, mul_assoc, ← pow_two, ← pow_mul]
    gcongr <;> linarith
  · rw [div_le_iff₀ hlo, hq]
    have hT' : 1 / sc.T ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hF : 1 ≤ P * (1 - 1 / sc.T) := by nlinarith
    have hPQ : Q ≤ P * Q * (1 - 1 / sc.T) := by
      nlinarith only [mul_le_mul_of_nonneg_right hF (by linarith : 0 ≤ Q)]
    rw [mul_comm _ lo]
    exact max_le (le_mul_of_one_le_right hlo.le (hQ1.trans hPQ))
      (mul_le_mul (gridLevel_mono g (Nat.le_succ a)) hPQ (zero_le_one.trans hQ1) hlo.le)
  · let z := unitWeightStepBox g fun _ ↦ 0
    have hz : z.prefixAggregate = 0 := by
      funext m μ
      simp [z, StepBoxUnion.prefixAggregate, unitWeightStepBox]
    refine ⟨fun τ' ↦ if τ' = σ then g.intervalBlockBox (a + 1) iU else z,
      fun _ ↦ z, ?_, ?_, ?_, ?_, ?_⟩
    · intro τ'
      by_cases h : τ' = σ <;> simp [ShuktaAnalyticData.extendSingleAutomorphismProfiles, h, Sum.inl_injective.extend_apply,
        g.interval_block_box_prefix_aggregate (K.residue_window_end_le_grid α₀), residueWindowProfile, a, iU, Q, hz]
    · simp [ShuktaAnalyticData.extendSingleAutomorphismProfiles, hz]
    · simp +contextual
    · simp [IsScaledIntegral.intervalBlockBox]
    · intro i
      simp only [ite_true, IsScaledIntegral.intervalBlockBox, z, unitWeightStepBox, Nat.zero_le, true_and]
      split_ifs with hi
      · simpa using And.intro (gridLevel_mono g hi.1)
          ((gridLevel_mono g hi.2).trans (htop.trans (le_max_right lo _)))
      · simp

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.ProfileWindowSelection

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.PlacedProfileAdmissibility
open Shukta Shukta.DigitFiltrations MetricCone
variable {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

/-- Placing the binary profiles in the left summand yields an admissible weight family for admissible coordinate moduli. -/
theorem admissible_placed_profiles_inl (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) (coordinateModuli : κ ⊕ Unit → ℕ) (hQ : ∀ γ, K.IsFrobeniusModulus (coordinateModuli γ)) :
    K.AreFrobeniusProfilesAdmissible coordinateModuli (ShuktaAnalyticData.extendSingleAutomorphismProfiles (Sum.inl : κ → κ ⊕ Unit) σ fun α => residueWindowProfile g (K.iA α) (inverseFrobeniusExponent p)) := by
  classical
  refine ⟨fun i ↦ ShiftedProfileShear.shifted_box_pairing_le_of_uniform sc.n g σ ?_ i, hQ⟩
  rintro (α | u)
  · rw [Sum.inl_injective.extend_apply]
    obtain ⟨-, h, hle, -⟩ := residue_window_profile_bounds g (K.iA α)
      (inverse_frobenius_exponent_bounds w p K.prime_pow_basis_card_le_scale).1
    exact ⟨Cone.DigitAssemblyMidpoints.bounded_decreasing_profile_mono_depth h sc.one_le_digit_depth,
      by
        rw [residueWindowProfile, ← g.interval_block_box_prefix_aggregate (K.residue_window_end_le_grid α)]
        exact StepBoxUnion.prefix_aggregate_is_log_grid_step _, hle⟩
  · rw [Function.extend_apply' _ _ _ (by rintro ⟨a, ha⟩; cases ha)]
    exact ⟨Cone.DigitProfileTruncation.bounded_decreasing_digit_profile_zero _,
      by simp [IsScaledIntegral.IsLogGridStepProfile], by simp⟩

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.PlacedProfileAdmissibility
-- <</REGION D1>>

-- <<REGION D2>>
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusShiftComparison.PerturbationPreparations
open Shukta Shukta.DigitFiltrations MetricCone

open Nat in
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
  obtain ⟨-, hn, hY, hT', -⟩ := K.projective_scale_parameters_eq
  have hT := sc.hundred_le_scale
  have hβ := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans K.scale_capacity_bound.1.2.2.2.1
  have hβT : 1 ≤ g.β * sc.T := by bound
  have hd := (FrobeniusPrimeConstruction.le_and_sq_le_of_pow_ten_le w K.scale_capacity_bound.2.2.2).2.1.trans
    (show sc.T / 100 ≤ sc.T / 4 by linarith)
  have hb (γ) : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / coordinateModuli γ ≤ sc.τ / 4 ∧
      (P : ℕ) ^ sc.n ≤ coordinateModuli γ := by
    obtain ⟨-, hS, -⟩ := hG.stage_profiles_admissible.2 γ
    rw [hn, hY, hT', Real.rpow_natCast] at hS
    rw [← cast_le (α := ℝ)]
    push_cast
    have hPQ : ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ≤ coordinateModuli γ := by
      grw [← hS, (sc.has_bounded_filtration_support P hP).2, ← le_self_pow₀ hβT (by omega : cF ≠ 0)]
      exact pow_nonneg (by linarith [sc.seven_le_upperY]) _
    have hQ0 : (0 : ℝ) < coordinateModuli γ := Nat.cast_pos.2 (NeZero.pos _)
    refine ⟨(div_le_iff₀ hQ0).2 ?_, (le_mul_of_one_le_right (by positivity) hβT).trans hPQ⟩
    calc
      _ ≤ sc.T / 4 * ((P : ℕ) : ℝ) ^ sc.n := by gcongr
      _ = g.β⁻¹ / 4 * (((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T)) := by field_simp [g.base_scale_pos.ne']
      _ ≤ _ := by
        have := sc.mismatch_tolerance_pos
        grw [K.scale_capacity_bound.1.1.2, hPQ]
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  set m := (P : ℕ) ^ sc.n
  obtain ⟨hX, hW, hind⟩ := locally_uniform_pair_iff.1 hG.joint_shift_samples_uniform
  obtain ⟨F, Q, hU, hI, hpr⟩ := locally_uniform_of_interval_shear (m := m)
    (fun _ ↦ w.binaryFormBasisPolynomial 1) hX hW.1 hind (fun γ ↦ (hb γ).2)
  have hF := uniform_dependent_pair_fst hU
  let ρ := galoisResidueHom (w.primePowerResidueHom P hSp sc.n)
  let E := evalResidueCoordinates (w.binaryFormBasisPolynomial 1) ρ
  refine ⟨fun i o ↦ E (F i.1 o) i.2, ⟨?_, fun α τ' ↦ ?_⟩, ?_⟩
  · convert joint_uniform_residue_coordinates (w.binaryFormBasisPolynomial 1) ρ (w.bijective_coordinate_prime_galois_eval hSp sc.n) hF
  · refine (measureReal_mono ?_).trans ((hpr α).trans (hb α).1)
    intro o
    simp only [Set.mem_setOf_eq]
    intro ho h
    apply ho
    rw [w.prime_power_residue_eq_tower_hom hSp, ← galois_residue_hom_apply, ShuktaAnalyticData.liftBasisVariable,
      h, map_add, map_zsmul, indep_focus_of_reassociated_coords]
    simp [E, ρ, evalResidueCoordinates, zsmul_eq_mul]
  · exact hI.mono (fun _ _ h ↦ funext fun i ↦ congrArg (fun s ↦ E (s.2.1 i.1) i.2) h) fun _ _ h ↦ h

open Real in
theorem coordinateBasisVectors : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (realizationError : ℝ) (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError)
      (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω),
      IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W →
    w.HasFiniteSupportBound sc.ω ∧ w.fieldConstant ≤ sc.T ∧ (1 : ℝ) < sc.lo ∧ Loc (fun o α ↦ W α o) ∧ IsLocallyUniform (fun o α ↦ W α o) ∧
      log (Fintype.card (κ → modularBasisCoordinates w.D ω)) ≤ sc.G := by
  refine ⟨1, fun c hc cF _ w sc g comparisonBase σ p κ _ _ K ν _ _ coordinateModuli _ a realizationError Λ X pos ω _ W hG ↦ ?_⟩
  have hR := K.scale_capacity_bound
  have hT := sc.hundred_le_scale
  have hT1 : 1 ≤ sc.T := by linarith
  have hβ := (one_le_pow₀ hT1).trans hR.1.2.2.2.1
  have hu := DigitProbabilityLemmas.locally_uniform_snd_of_pair hG.joint_shift_samples_uniform
  have hb : 1 < g.β * sc.T := by nlinarith
  refine ⟨hR.2.2.1.prime_support_in_coordinates,
    (FrobeniusPrimeConstruction.le_and_sq_le_of_pow_ten_le w hR.2.2.2).1,
    hb.trans_le ((le_self_pow₀ hb.le (by omega : c ≠ 0)).trans hR.1.2.2.2.2.1),
    hu.1, hu, ?_⟩
  have hB := K.outer_scale_ge_hundred
  have hBG := (pow_le_pow_right₀ (by linarith : 1 ≤ comparisonBase) (by decide : 2 ≤ 30)).trans (K.T_eq ▸ sc.scale_le_size_bound)
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_basis_index_pos
  have hτ := sc.mismatch_le_error_ratio_pow.trans
    (pow_le_one₀ (div_nonneg sc.entropy_drop_pos.le (by positivity)) ((div_le_one (by linarith)).2 (by linarith [sc.errorParam_le_one_div_hundred])))
  have hlog (α : κ) : (Fintype.card w.D : ℝ) * log ω ≤ comparisonBase := by
    have hQ : (ω : ℝ) ≤ coordinateModuli (pos α) := (le_mul_of_one_le_left (by positivity) hd).trans
      ((hG.side α).trans (by grw [hτ]; linarith [Nat.cast_nonneg (α := ℝ) (coordinateModuli (pos α))]))
    grw [log_le_log (Nat.cast_pos.2 (NeZero.pos ω)) hQ]
    exact (hG.stage_profiles_admissible.2 (pos α)).2.2
  classical
  calc
    _ = ∑ _ : κ, (Fintype.card w.D : ℝ) * log ω := by
      simp only [Fintype.card_fun, w.card_modular_basis_coordinates, Nat.cast_pow, log_pow,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := (Finset.sum_le_sum fun α _ ↦ hlog α).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right K.card (by linarith)).trans (pow_two comparisonBase ▸ hBG)


theorem reduce_filtration_smul (w : ShuktaAnalyticData L) (p : LiftedFiltration L) (g : DigitRenamingGroup) (y : w.W.M.F) :
    w.reduceFiltration p (g • y) = g • w.reduceFiltration p y := by
  simpa only [FilteredSubspaceSystem.smul_eq_act_on_filtration] using
    w.toNumberFieldLocalShuktaData.reduceFiltration_dist_eq p g y

open Finset in
open DigitProjectionLemmas in
theorem reduce_box_indep_partition (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {Γ Δ : Type} {movedBoxCoordinate : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ} {y : w.W.M.F}
    (hy : DigitFiltrations.IsFixedOverVariable movedBoxCoordinate y) (hc : y.slopeMoment = 0) (hind : Indep movedBoxCoordinate Z) (integerNodeProjectiveConv : Loc Z) :
    w.reduceFiltration p (y ⊞₂ kernelPartitionFiltration w.W Z) = w.reduceFiltration p y ⊞₂ kernelPartitionFiltration (w.A.res p.1.P) Z := by
  let z := kernelPartitionFiltration w.W Z
  let r := w.reduceFiltration p
  let V := w.A.res p.1.P
  let v := kernelPartitionFiltration V Z
  have hr : r z = v := rational_filtration_pairing_bound w.toNumberFieldLocalShuktaData p integerNodeProjectiveConv
  change r (y ⊞₂ z) = r y ⊞₂ v
  rw [← hr]
  refine ValuedFiltration.map_box_of_pairing_eq _ (w.res p).reduction_preserves_rank (w.res p).red_top_eq_top _ _ ?_
  change conePairing (r y) (r z) = conePairing y z
  refine le_antisymm ?_ ((w.res p).reduceFiltration_norm_eq y z)
  have hq : conePairing y z = 0 := by
    haveI := w.extended_filtered_system_is_dense
    exact (pairing_joint_full_of_indep hind hy).2
  rw [hq, hr]
  obtain ⟨g, I, I', hd, hX, hZ⟩ := StabilizerProjection.exists_disjoint_support_realization hind
  have hZloc : Loc (renameDigits g Z) := ⟨I', hZ⟩
  have hfix := (hy.smul g).fixed_off_of_depends_on hX
  let v' := kernelPartitionFiltration V (renameDigits g Z)
  have hv : IsFixedOffCoordinates I' v' :=
    (partitionFiltration_fixed_by_stabilizer hZloc).fixed_off_of_depends_on hZ
  have hp : projFixedOffSupport I v' = projGloballyFixed v' := by
    simpa [projFixedOffSupport, proj_over_constant_eq_global_proj, IsFixedOffCoordinates, disjoint_comm,
      renameDigits, Function.comp_def] using
      proj_disjoint_stabilizer_eq_proj_over hd.symm (Z := fun _ ↦ ()) (fun _ _ _ ↦ rfl) hv
  have hN := (nonpositive_on_fixed_iff_proj_eq_zero v').1 (partitionFiltration_replication_bound hZloc)
  have hy' : IsFixedOffCoordinates I (r (g • y)) := fun g J hj hd ↦ by
    dsimp only [r]
    rw [← reduce_filtration_smul, hfix g J hj hd]
  obtain ⟨h, hc⟩ := fixed_off_is_closed_cone (X := V.M.F) I
  have h' := (proj_closed_cone_properties h hc v').2.2.1 _ hy'
  change _ ≤ conePairing (projFixedOffSupport I v') _ at h'
  rw [← pairing_smul_eq g, smul_partitionFiltration _ integerNodeProjectiveConv, ← reduce_filtration_smul, cone_pairing_comm]
  simpa [hp, hN] using h'

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusShiftComparison.PerturbationPreparations

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ZeroWeightPairingBounds
open Shukta Shukta.DigitFiltrations MetricCone

open List in
theorem radial_norm_finset_box_le_sum (w : ShuktaAnalyticData L) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F) :
    radialNorm (finsetBoxFold s u) ≤ ∑ i ∈ s, radialNorm (u i) := by
  simpa only [radialNorm, finset_box_sum_const_zero] using
    dist_finset_box_fold_le_sum s u (fun _ ↦ 0)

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
  simp_rw [← spliceConfig_single_eq_smul W (Z := Z), finsetBox_spliceConfig_eq_sum W hK integerNodeProjectiveConv hL]
  congr 1
  funext j
  simpa only [Finset.sum_apply, Pi.single_apply, Finset.sum_filter, eq_comm] using h j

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
  letI := Fintype.ofSurjective _ (ModularLiftReduction.modular_lift_quotient_surjective
    (w.binaryFormBasisPolynomial 1) p.1.ι hG.dvd)
  let D := SumCoordinateTypes κ (𝓞 L ⧸ ker p.1.ι) R
  let E := (Equiv.piCongrRight fun _ : κ ↦ e).trans
    ((Equiv.arrowProdEquivProdArrow ..).trans (Equiv.sumPiEquivProdPi D).symm)
  let Z j o := E (fun α ↦ W α o) j
  obtain ⟨hU, hI⟩ := locally_uniform_pi_iff.1 (DigitProbabilityLemmas.locally_uniform_comp_equiv
    (DigitProbabilityLemmas.locally_uniform_snd_of_pair hG.joint_shift_samples_uniform) E)
  have hL := fun j ↦ (hU j).1
  set M := w.A.res p.1.P
  have htop : reverseMap.top M = spliceConfig M Z 1 := by
    rw [hBlockRealizesInput.top, spliceConfig_one_eq_partitionFiltration M hI hL]
    exact partitionFiltration_eq_of_mutual_factor (fun _ _ h ↦ E.injective h) fun _ _ h ↦ congrArg E h
  have hZ (α : κ) : reduceModularSample p (W α) = kerLift p.1.ι ∘ Z (.inl α) := by
    funext o
    change _ = kerLift p.1.ι ((e (W α o)).1)
    simp [reduceModularSample, he, kerLift_mk]
  have hA : spliceConfig M (fun α ↦ reduceModularSample p (W α)) t = spliceConfig M Z (Sum.elim t 0) := by
    rw [← splice_reindex_eq_of_fiber_sum M hK hI hL Sum.inl t (Sum.elim t 0) (by rintro (β | β) <;> simp [Finset.filter_eq'])]
    refine finset_box_fold_congr_on fun α _ ↦ ?_
    congr 1
    dsimp only
    rw [hZ]
    exact partitionFiltration_eq_of_mutual_factor (fun _ _ h ↦ congrArg (kerLift p.1.ι) h) fun _ _ h ↦ kerLift_injective _ h
  set s : κ ⊕ κ → ℝ≥0 := Sum.elim (fun α ↦ 1 - t α) 1 with hs
  let f := (Fintype.equivFin (κ ⊕ κ)).symm
  refine ⟨spliceConfig M Z s, ?_, ?_, ?_⟩
  · refine ⟨_, D ∘ f, fun i x ↦ E x (f i), s ∘ f,
      (splice_reindex_eq_of_fiber_sum M hK hI hL f _ s fun j ↦ ?_).symm⟩
    simp [f, Equiv.symm_apply_eq, Finset.filter_eq']
  · rw [hA, htop, ← discrete_window_support_bound M hK hI hL]
    congr 1
    ext (j | j) <;> simp [hs, add_tsub_cancel_of_le (ht _)]
  · rw [htop, ← cone_pairing_self, fourier_convolution_restriction M hK hI hL, fourier_convolution_restriction M hK hI hL]
    have hD (α : κ) : Fintype.card (D (.inl α)) = Fintype.card (𝓞 L ⧸ ker p.1.ι) := rfl
    simp [hs, fun α ↦ NNReal.coe_sub (ht α), fun α : κ ↦ (hU (.inl α)).H,
      Nat.card_eq_fintype_card, hD, sub_mul, Finset.sum_sub_distrib]
    linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FrobeniusPairingEstimates.FrobeniusShiftComparison.SpliceComplements
-- <</REGION D2>>
