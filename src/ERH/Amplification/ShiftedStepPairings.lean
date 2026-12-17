module

public import ERH.Amplification.TiledProfileApproximation

/-! Constructs two-stage shifted step lifts, transfers norm and entropy estimates through modular decompositions, and bounds projective pairings below by logarithmic valuations up to approximation error. -/

section
section
@[expose] public section
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section
open scoped NNReal BigOperators
open Shukta.DigitFiltrations

open Real in
/-- Two-stage scale refinement, modulus splitting, and shifted step-box projective lifts for local place transfer. -/
structure StepTruncationTransferData (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (indexedStep : L ≃ₐ[ℚ] L) {σ : Type} [Fintype σ]
    [DecidableEq σ] (S : σ → StepBoxUnion g) (hi : σ → ℝ) (q : σ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.HasApproximateProjectivePair sc indexedStep (q α) (S α).prefixAggregate) (p : LiftedFiltration L) (s : σ → ℝ) (cS : ℕ) where
  sc' : DigitApproximationScales
  refinedScale : DigitApproximationScales
  cubedScale_params_eq : sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ 3
  cubedScale_admissible : w.HasAccurateFieldWindow cS sc' g
  refinedScale_params_eq : refinedScale.ω = sc.ω ∧ refinedScale.n = sc.n ∧ refinedScale.lo = sc.lo ∧ refinedScale.Y = sc.Y ∧ refinedScale.T = 2 * sc.T
  e'' : refinedScale.e = (sc.T ^ 30)⁻¹
  τ'' : refinedScale.τ ≤ sc.τ ∧ refinedScale.τ ≤ sc'.τ ∧ refinedScale.τ ≤ (sc.T ^ 40)⁻¹ ∧ sc'.τ ≤ (sc.T ^ 40)⁻¹
  G'' : sc.G ≤ refinedScale.G ∧ sc'.G ≤ refinedScale.G
  h : ℕ
  D : σ → ℕ
  intermModulus : σ → ℕ
  neZero_stepH : NeZero h
  neZero_coarseD : ∀ α, NeZero (D α)
  neZero_intermModulus : ∀ α, NeZero (intermModulus α)
  neZero_coarse_mul_h_sq : ∀ α, NeZero (D α * h ^ 2)
  pow_fortyOne_le_h : sc.T ^ 41 ≤ h
  h_le : (h : ℝ) ≤ 2 * sc.T ^ 41
  interm_mul_pow_le_q : ∀ α, (intermModulus α : ℝ) * sc.T ^ 41 ≤ q α
  modulus_q_le_two_mul_coarse : ∀ α, (q α : ℝ) ≤ 2 * D α * sc.T ^ (12 * cS + 265)
  cube_mul_h_mul_D_le_q : ∀ α, sc.T ^ 3 * (h : ℝ) * D α * sc.T ^ 41 ≤ q α
  level_mul_K_eta_le_log_q : ∀ α, sc.n * g.K * g.η ≤ log (q α)
  cubedScale_pow_le_coarse : ∀ α, sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cS ≤ ((D α * h ^ 2 : ℕ) : ℝ)
  coarse_mul_pow_le_interm : ∀ α, ((D α * h ^ 2 : ℕ) : ℝ) * sc'.T ^ cS ≤ intermModulus α
  four_cube_mul_coarse_le_tau : ∀ α, 4 * sc.T ^ 3 * ((D α * h ^ 2 : ℕ) : ℝ) ≤ sc'.τ * intermModulus α
  sum_log_moduli_le_cubedT : ∑ α, ((Fintype.card w.D : ℝ) * log (intermModulus α) +
    (Fintype.card w.D : ℝ) * log ((D α * h ^ 2 : ℕ) : ℝ)) ≤ sc'.T
  four_card_mul_Y_pow_le_tau : ∀ α, 4 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * ((D α * h ^ 2 : ℕ) : ℝ)
  unshiftedLiftPair : ∀ α, @ShuktaAnalyticData.HasApproximateProjectivePair L _ _ _ w refinedScale indexedStep (intermModulus α) (neZero_intermModulus α)
    (shiftedStepBoxProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0)
  shiftedLiftPair : ∀ α, @ShuktaAnalyticData.HasApproximateProjectivePair L _ _ _ w refinedScale indexedStep (D α * h ^ 2) (neZero_coarse_mul_h_sq α)
    (shiftedStepBoxProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1)
  combined_shifted_lifts_approx : ∀ (U' : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (intermModulus α)) (Y' : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (D α * h ^ 2)),
    (∀ α, @IsLocallyUniform _ (@Pi.instFintype _ _ _ _ fun _ ↦ @ZMod.fintype _ (neZero_intermModulus α)) (U' α)) →
    (∀ α, @IsLocallyUniform _ (@Pi.instFintype _ _ _ _ fun _ ↦ @ZMod.fintype _ (neZero_coarse_mul_h_sq α)) (Y' α)) →
    w.HasCenteredDigitBoxLift sc' (singleAutomorphismProfile indexedStep fun k : σ ⊕ σ ↦ k.elim
        (fun α ↦ shiftedStepBoxProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * sc'.T) 0)
        (fun α ↦ shiftedStepBoxProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * sc'.T) 1))
      (fun k : σ ⊕ σ ↦ k.elim (fun α ↦ w.liftBasisVariable 1 (U' α)) (fun α ↦ w.liftBasisVariable 1 (Y' α)))
      (finsetBoxFold Finset.univ fun k : σ ⊕ σ ↦ k.elim
        (fun α ↦ (s α / (g.β * sc'.T)).toNNReal • (unshiftedLiftPair α).Y (U' α))
        (fun α ↦ (s α / (g.β * sc'.T)).toNNReal • (shiftedLiftPair α).Y (Y' α)))
  refinedBaseLiftPair : ∀ α, w.HasApproximateProjectivePair refinedScale indexedStep (q α) (S α).prefixAggregate
  refinedBaseLift_eq : ∀ α, (refinedBaseLiftPair α).Y = (J α).Y

open StepTruncationTransferData in
attribute [instance] neZero_stepH neZero_coarseD neZero_intermModulus neZero_coarse_mul_h_sq

/-- Product type of intermediate, quadratic-step, linear-step, and coarse modular basis coordinate tuples. -/
abbrev StepTruncationTransferData.StepTransferCoordTuple {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {indexedStep : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ]
    [DecidableEq σ] {S : σ → StepBoxUnion g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {J : ∀ α, w.HasApproximateProjectivePair sc indexedStep (q α) (S α).prefixAggregate} {p : LiftedFiltration L} {s : σ → ℝ} {cS : ℕ}
    (ST : StepTruncationTransferData w sc g indexedStep S hi q J p s cS) : Type :=
  (∀ α : σ, modularBasisCoordinates w.D (ST.intermModulus α)) × (∀ _ : σ, modularBasisCoordinates w.D (ST.h ^ 2)) × (∀ _ : σ, modularBasisCoordinates w.D ST.h) ×
    (∀ α : σ, modularBasisCoordinates w.D (ST.D α))

open TwoStageScaleEstimates ModulusSplittingScales

/-- Constructs two-stage scale refinement and shifted step-box projective lifts for a family of step-box unions. -/
theorem nonempty_stepTruncationTransferData (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : HasStepDigitPatternLifts L) (cS : ℕ) :
    ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral), w.HasAccurateFieldWindow c sc g → ∀ (indexedStep : L ≃ₐ[ℚ] L),
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → StepBoxUnion g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).BoundedLevel (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) →
    ∀ (J : ∀ α, w.HasApproximateProjectivePair sc indexedStep (q α) (S α).prefixAggregate) (p : LiftedFiltration L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (s : σ → ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
      Nonempty (StepTruncationTransferData w sc g indexedStep S hi q J p s cS) := by
  let e := 3 * cS + 30
  obtain ⟨ch, hch⟩ := hH e
  let k := ch + 2
  let G := 2 * k + 3 * cS + 40
  let E := 20 * G + 60 * cS + (12 * cS + 262) + k + 1000
  refine ⟨E + 4, ?_⟩
  intro w sc g hw b σ _ _ hn S hf hi _ q _ hq hlog J p _ s hs
  obtain ⟨⟨⟨he, hTau⟩, hW⟩, hF⟩ := hw
  let T := sc.T
  let beta := g.β
  have hT := sc.hundred_le_scale
  have h1 : 1 ≤ T := by linarith
  have ht := zero_le_one.trans h1
  have hb := (one_le_pow₀ h1).trans hW.2.2.1
  have hB : T ≤ beta * T := by nlinarith
  have hB1 := h1.trans hB
  have invPowLe {i j : ℕ} (h : i ≤ j) : (T ^ j)⁻¹ ≤ (T ^ i)⁻¹ :=
    by bound
  have hL := (scaleGrowth_mono_exp hW $ Nat.le_add_right E 4).2.2.2.2.1
  have hbLarge := (scaleGrowth_mono_exp hW $ Nat.le_succ $ E + 3).2.2.1
  obtain ⟨_, hDiv, hFc⟩ := id hF
  let C := cubedScaleParams sc g cS k hb
    (rescaled_G_div_error_pow_twenty_le hT hb hL)
  let R := doubledScaleParams sc g cS k hb
    (max_G_div_inv_pow_twenty_le hT hb hL sc.weight_normalizer_ge_error_ratio
      sc.entropy_drop_pos (he.trans $ invPowLe $ by omega) $ ht.trans sc.scale_le_size_bound)
  let d : ℝ := Fintype.card w.D
  have d1 : 1 ≤ d := Nat.one_le_cast.2 w.one_le_card_basis_index
  have d0 := zero_le_one.trans d1
  have hd := w.card_basis_index_le_field_constant
  have hc := (le_self_pow₀ (d1.trans hd) (by decide : 10 ≠ 0)).trans hFc
  have hdT := hd.trans hc
  have hY1 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ $ h1.trans $ scaleT_le_upperY_of_growth hW $ by omega
  have hcube := card_mul_le_cubic_budget hT
  have hs' i : 0 ≤ s i ∧ s i ≤ beta * T ^ 3 := by
    rcases hs i with h | ⟨lo, hi⟩
    · simp [h]
      positivity
    exact ⟨(by positivity : 0 ≤ beta / T).trans lo, hi.trans $ by gcongr⟩
  let h := ⌈T ^ 41⌉₊
  have hh' : (h : ℝ) ≤ 2 * T ^ 41 :=
    Nat.ceil_le_two_mul (by linarith [one_le_pow₀ (n := 41) h1])
  have nh : NeZero h := ⟨(Nat.ceil_pos.2 $ by positivity).ne'⟩
  choose D U hD hU hUq hqD hqC hYc hCU hUC hCY hUm hUexp hDm hDexp hUt hDt hqt hUle hDle using
    fun i ↦ exists_modulus_splitting_factors (P := T ^ 3) hT hbLarge
      (one_le_mul_of_one_le_of_one_le d1 hY1)
      (by
        refine le_trans ?_ $ hq i
        rw [pow_succ' _ $ E + 3, mul_comm d, mul_assoc]
        gcongr
        linarith)
      ((le_mul_of_one_le_left (by positivity) d1).trans $ hlog i)
      le_rfl hTau (Nat.le_ceil _) hh'
  simp only [← mul_assoc] at hCY hUt hDt hqt
  have nD i : NeZero (D i) := ⟨Nat.ne_of_gt $ hD i⟩
  have nU i : NeZero (U i) := ⟨Nat.ne_of_gt $ hU i⟩
  have logBound i {m : ℕ} [NeZero m] (hm : (m : ℝ) ≤ q i) :=
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast NeZero.pos m) hm) d0).trans $ hlog i
  let Q := Sum.elim U (D · * h ^ 2)
  have nQ k : NeZero (Q k) := by cases k <;> infer_instance
  let f : σ ⊕ σ → σ := by bound
  choose ha hstep hone using fun k ↦ shiftedStepBoxProfile_admissible _ _ p.1.P _ (hi $ f k)
    (hf $ f k) (hs' $ f k).1 le_rfl k.isRight.toNat
  have A k := (hch w b sc g (hF.prime_window_of_exponent_le w h1 $ by omega) _ (Q k) (ha k) (hstep k) (hone k)
    ((mul_pow_le_d_mul_pow_add_two d1 (by positivity) hB1).trans $ Sum.rec hUm hDm k)
    (Sum.rec hUexp hDexp k)).some
  have htR : T ≤ R.T := le_mul_of_one_le_left ht $ by norm_num
  have hG : beta * T ^ ch ≤ R.G := by
    refine le_max_of_le_right (le_trans ?_ (pow_le_pow_right₀ hB1 (by omega : ch + 1 ≤ G)))
    rw [pow_succ']
    bound
  have heR := invPowLe (by omega : 30 ≤ e)
  have hTauR : R.τ ≤ (T ^ (4 * e + 4))⁻¹ :=
    (min_le_right _ _).trans $ invPowLe $ by omega
  have hOmega := hDiv.2.1
  choose B hBY using fun k ↦ exists_projectivePair_of_patternLift w R (A k)
    ((le_mul_of_one_le_left (by positivity) hb).trans hG) hG heR hTauR heR hOmega
    (ha k) (hone k) (support_mem_Ioo_of_stepProfile (hstep k) hb hW.2.1
      ((lt_self_pow₀ (by linarith) $ by omega).trans_le hW.2.2.2.1))
    (Sum.rec hUt hDt k)
    ((logBound (f k) (m := Q k) $ Sum.rec hUle hDle k).trans htR)
  choose J' hJ using fun i ↦ (J i).rescaleRank w (sc' := R) rfl rfl rfl rfl htR
    (he.trans (invPowLe (by omega))) (le_max_left _ _) (min_le_left _ _)
    (hqt i)
  have h40 := invPowLe (by omega : 40 ≤ 4 * e + 4)
  have hg := scaleGrowth_cube_of_three_mul_le (c' := cS) hW $ by omega
  have invCubePowLe {j} (h : 3 * cS ≤ j) : (T ^ j)⁻¹ ≤ ((T ^ 3) ^ cS)⁻¹ := by rw [← pow_mul]
                                                                              bound
  refine ⟨⟨C, R, by bound, ?_, by bound, rfl,
    ⟨min_le_left _ _, hTauR, hTauR.trans h40, h40⟩, ⟨le_max_left _ _, le_max_right _ _⟩,
    h, D, U, nh, nD, nU, by infer_instance, Nat.le_ceil _, hh', hUq, hqD, hqC,
    fun i ↦ mul_K_mul_eta_le_log_modulus hW (by omega) $ hq i,
    ?_, hCU, hUC, sum_add_le_cube_of_card_le hT hn _ _ (fun i ↦ logBound i $ hUle i) $ fun i ↦ logBound i $ hDle i,
    hCY, fun i ↦ B (.inl i), fun i ↦ B (.inr i), ?_, J', hJ⟩⟩
  · exact ⟨⟨⟨invCubePowLe $ by omega, inv_anti₀ (by positivity) $ (pow_le_pow_right₀ h1 $ by omega).trans hbLarge⟩, hg⟩,
      hg, hDiv.mono w $ invCubePowLe $ by omega, hFc.trans hcube⟩
  · intro i
    refine le_trans ?_ $ hYc i
    dsimp [C, cubedScaleParams]
    gcongr
    nlinarith
  · intro X Y hX hY
    let c k := (s (f k) / (beta * C.T)).toNNReal
    let Z k : DigitSampleSpace → modularBasisCoordinates w.D (Q k) := by bound
    have hZ k : IsLocallyUniform (Z k) := by bound
    have hp : 0 < beta * T ^ 3 := by positivity
    obtain ⟨l, t, e, G, H⟩ := field_boxLift_lambda_and_error_bounds (N := Fintype.card (σ ⊕ σ) + 1)
      hT hb hL (by omega) (by simp
                              linarith) d0 hdT (d0.trans hd) hc
    convert ← w.weighted_box_lift_mem_scalePackage C A ha Z hZ c
      (fun k ↦ Real.toNNReal_le_one.mpr $ (div_le_one hp).2 (hs' $ f k).2)
      (by omega) (by omega) (one_le_pow₀ h1) (by positivity) (by positivity)
      (inv_le_one_of_one_le₀ $ one_le_pow₀ h1) (by positivity) (by positivity) hOmega l le_rfl t e G H using 3
    all_goals
      rename_i k
      cases k <;> first
        | rfl
        | funext m μ
          exact mul_shiftedStepBoxProfile_self_eq g _ _ _ (hs' _).1 hp ..
        | simp only [Sum.elim, hBY]
          rfl
end

open MeasureTheory
open scoped NNReal BigOperators NumberField
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

open Nat in
theorem ShuktaAnalyticData.HasApproximateProjectivePair.prime_pow_div_le
    {w : ShuktaAnalyticData L} {sc β}
    {q} [NeZero q] {a} (J : w.HasApproximateProjectivePair sc β q a)
    {P : Primes} (hP : P ∈ sc.ω.S) : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
  have hY := pow_le_pow_left₀ (cast_nonneg (α := ℝ) (P : ℕ)) (sc.has_bounded_filtration_support P hP).2 sc.n
  have hd : (1 : ℝ) ≤ Fintype.card w.D := one_le_cast.2 w.one_le_card_basis_index
  rw [div_le_iff₀ $ cast_pos.2 $ NeZero.pos q]
  push_cast
  nlinarith [J.hat, pow_nonneg ((cast_nonneg (α := ℝ) (P : ℕ)).trans (sc.has_bounded_filtration_support P hP).2) sc.n]

theorem ShuktaAnalyticData.HasApproximateProjectivePair.exists_approx_residue_pattern (w : ShuktaAnalyticData L)
    {sc : DigitApproximationScales} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.HasApproximateProjectivePair sc β q a)
    {X : DigitSampleSpace → modularBasisCoordinates w.D q} (hX : IsLocallyUniform X) (P : Nat.Primes) (hP : P ∈ sc.ω.S) :
    ∃ E : DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.IsApproximateUniformReduction P sc.n (sc.τ / 10) E (w.liftBasisVariable β X) := by
  obtain ⟨E, hE⟩ := exists_approx_uniform_reduction w (J.prime_support_in_coordinates hP) (n := sc.n) (β := β) hX
  exact ⟨E, hE.mono $ J.prime_pow_div_le hP⟩

theorem ShuktaAnalyticData.IsApproximateUniformReduction.add_error_of_prob_ne_le {w : ShuktaAnalyticData L} {P : Nat.Primes}
    {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ τ'} {E V V'}
    (h : w.IsApproximateUniformReduction P n τ E V) (h' : uniformEventProb (fun o ↦ V o ≠ V' o) ≤ τ') : w.IsApproximateUniformReduction P n (τ + τ') E V' := by
  refine ⟨h.1, le_trans ?_ $ add_le_add h.2 h'⟩
  refine (measureReal_mono fun o hA ↦ ?_).trans $ measureReal_union_le _ _
  grind

open Fintype in
theorem ShuktaAnalyticData.dist_le_of_reducedSubspace_dist_le (w : ShuktaAnalyticData L) (sc : DigitApproximationScales)
    {x x' : w.W.M.F} {R B e} (hx : w.HasNearbyRationalFiltration x sc.G sc.G sc.e) (hx' : w.HasNearbyRationalFiltration x' R B e)
    (hω : w.HasFiniteSupportBound sc.ω) (hc : w.fieldConstant ≤ sc.T) {ε η : ℝ} (hε : ε ≤ 1 / 2)
    (h : sc.ω.HasSmallExceptionalPrimeWeight ε fun P ↦ dist (w.reducedSubspaceHom P x) (w.reducedSubspaceHom P x') ≤ η)
    (hR : R ≤ sc.G ∨ R + 2 * sc.e ≤ 3 * (sc.G / sc.e) ^ 2)
    (hB : B ≤ sc.G ∨ B ≤ 100 * (sc.G / sc.e) ^ 6) :
    dist x x' ≤ η + 11 * sc.e + 2 * e := by
  have he := sc.entropy_drop_pos
  have hG := sc.hundred_le_scale.trans sc.scale_le_size_bound
  have he1 := sc.errorParam_le_one_div_hundred
  obtain ⟨hr, hEnumerationBound, hG2, -⟩ := approximation_ratio_bounds hG he he1
  set r := sc.G / sc.e
  have h1 : 1 ≤ r := by linarith
  have hS : sc.G + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hB' : B ≤ 100 * r ^ 6 := hB.elim (fun h ↦ by linarith [pow_le_pow_right₀ h1 (by decide : 2 ≤ 6)]) id
  have hbudget : (card w.D : ℝ) * (sc.G + B + w.fieldConstant * (3 * r ^ 2) * (2 * (3 * r ^ 2) / sc.e)) /
      (sc.e ^ 2 / (24 * r ^ 2) * sc.ω.Λ) ≤ 1 / 4 := by
    have hg : sc.G ≤ r := by unfold r; bound
    have hc' := hc.trans $ sc.scale_le_size_bound.trans hg
    have hd := w.card_basis_index_le_field_constant.trans hc'
    have hΛ := sc.weight_normalizer_ge_error_ratio
    have hN : (card w.D : ℝ) * (sc.G + B + w.fieldConstant * (3 * r ^ 2) * (2 * (3 * r ^ 2) / sc.e)) ≤ 10 ^ 5 * r ^ 7 := by
      rw [div_eq_mul_one_div]
      calc
        _ ≤ r * (r ^ 6 + 100 * r ^ 6 + r * (3 * r ^ 2) * (2 * (3 * r ^ 2) * r)) := by
          have hh : sc.G ≤ r ^ 6 := hg.trans $ le_self_pow₀ h1 $ by decide
          have hi : 1 / sc.e ≤ r := by unfold r; bound
          have hc0 := le_trans (Nat.cast_nonneg _) w.card_basis_index_le_field_constant
          refine le_trans (mul_le_mul_of_nonneg_left ?_ $ Nat.cast_nonneg _) $ mul_le_mul_of_nonneg_right hd $ by positivity
          gcongr
        _ ≤ _ := by linarith [pow_nonneg (zero_le_one.trans h1) 7]
    have hΛ0 := lt_of_lt_of_le (by positivity) hΛ
    rw [div_le_iff₀ $ by positivity]
    have h2 : r ^ 20 ≤ (sc.e * r) ^ 2 * sc.ω.Λ := hΛ.trans $ le_mul_of_one_le_left hΛ0.le $ one_le_pow₀ hEnumerationBound
    have hK : r ^ 16 / 96 ≤ 1 / 4 * (sc.e ^ 2 / (24 * r ^ 2) * sc.ω.Λ) := by
      rw [show 1 / 4 * (sc.e ^ 2 / (24 * r ^ 2) * sc.ω.Λ) = (sc.e * r) ^ 2 * sc.ω.Λ / (96 * r ^ 4) by grind, div_le_div_iff₀ (by norm_num) $ by positivity]
      linarith
    have h9 := (by norm_num : (10 : ℝ) ^ 36 = (10 ^ 4) ^ 9).trans_le $ pow_le_pow_left₀ (by norm_num) hr 9
    nlinarith
  have key := w.dist_le_of_most_reductions_close hx hx' he hS (hR.elim (fun h ↦ by linarith) id)
    (by positivity : 0 < sc.e ^ 2 / (24 * r ^ 2)) sc.ω hω h
    (by linarith)
  rw [show 8 * (3 * r ^ 2) * (sc.e ^ 2 / (24 * r ^ 2)) = sc.e ^ 2 by grind, Real.sqrt_sq he.le] at key
  linarith

section

variable (w : ShuktaAnalyticData L) {sc : DigitApproximationScales} {β : L ≃ₐ[ℚ] L}

theorem ShuktaAnalyticData.HasApproximateProjectivePair.projectivePair_profile_norm_est {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.HasApproximateProjectivePair sc β q a)
    {X : DigitSampleSpace → modularBasisCoordinates w.D q} (hX : IsLocallyUniform X) : |radialNorm (J.Y X) ^ 2 - logProfilePairing sc.n a a| ≤ 100 * sc.e * sc.T := by
  rcases (J.names X hX).exists _ sc.errorParam_lt_one with ⟨P, hP, close⟩
  rcases J.exists_approx_residue_pattern w hX P hP with ⟨E, hE⟩
  rcases sc.has_bounded_filtration_support P hP with ⟨lo, hi⟩
  have sq_eq := w.toRationalShuktaData.conePairing_specialFiberDigitFiltration P (sc.ω.seven_le_supported_prime P hP) J.prefixAggregate J.prefixAggregate hE.1
  rw [cone_pairing_self, coneDigitPairing_eq_logProfilePairing w.explicit_digit_interval_criteria lo J.supp J.supp] at sq_eq
  refine' sq_eq ▸ (w.reduced_subspace_hom_mean_norm (J.prime_support_in_coordinates hP) _).2 ▸
    abs_sq_sub_sq_le_of_bounds dist_nonneg dist_nonneg (le_trans (abs_dist_sub_le ..) $ close E $ hE.mono _)
      (Real.le_sqrt_of_sq_le (sq_eq ▸ le_trans
        (logProfilePairing_self_le_mul_log J.prefixAggregate.1 J.le_one (le_trans (mod_cast P.2.pos) hi) _) sc.depth_mul_log_endpoint_le))
      sc.entropy_drop_pos sc.errorParam_lt_one.le sc.hundred_le_scale
  all_goals grind [sc.mismatch_tolerance_pos, J.supp]

theorem ShuktaAnalyticData.HasApproximateProjectivePair.radial_norm_le_support_radius {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.HasApproximateProjectivePair sc β q a) {X : DigitSampleSpace → modularBasisCoordinates w.D q}
    (hX : IsLocallyUniform X) : radialNorm (J.Y X) ≤ 2 * √sc.T := by
  rcases Finset.nonempty_of_sum_ne_zero (ne_zero_of_eq_one sc.ω.prime_weights_sum_one) with ⟨P, hP⟩
  have := sc.has_bounded_filtration_support P hP
  refine' le_of_sq_le_sq _ $ by positivity
  grind [J.projectivePair_profile_norm_est w hX,
    le_trans (logProfilePairing_self_le_mul_log J.prefixAggregate.1 J.le_one (le_trans (mod_cast P.2.pos) this.2)
      (by grind [J.supp])) sc.depth_mul_log_endpoint_le,
    mul_le_mul_of_nonneg_right sc.errorParam_le_one_div_hundred $ le_trans (by norm_num) sc.hundred_le_scale]

theorem ShuktaAnalyticData.HasApproximateProjectivePair.projectivePair_radialNorm_bound {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0} (J : w.HasApproximateProjectivePair sc β q a)
    (hc : w.fieldConstant ≤ sc.T) (J' : w.HasApproximateProjectivePair sc β q' a) {X : DigitSampleSpace → modularBasisCoordinates w.D q} {X' : DigitSampleSpace → modularBasisCoordinates w.D q'} (hX : IsLocallyUniform X)
    (hX' : IsLocallyUniform X') (h : uniformEventProb (fun o ↦ w.liftBasisVariable β X o ≠ w.liftBasisVariable β X' o) ≤ sc.τ / 2) :
    dist (J.Y X) (J'.Y X') ≤ 20 * sc.e := by
  refine' le_trans (w.dist_le_of_reducedSubspace_dist_le sc (J.approx X hX) (J'.approx X' hX') J.prime_support_in_coordinates hc _
    (((J.names X hX).exceptional_bound_of_comparison _ $ J'.names X' hX').mono _ le_rfl fun P hP both ↦
      let ⟨E, hE⟩ := J.exists_approx_residue_pattern w hX P hP
      le_trans (dist_triangle_right ..)
        (add_le_add (both.1 E (hE.mono _)) (both.2 E ((hE.add_error_of_prob_ne_le h).mono _)))) (.inl le_rfl) (.inl le_rfl)) _
  all_goals linarith [sc.mismatch_tolerance_pos, sc.errorParam_le_one_div_hundred, sc.entropy_drop_pos]

theorem ShuktaAnalyticData.HasApproximateProjectivePair.projectivePair_logPairing_bound {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0}
    (J : w.HasApproximateProjectivePair sc β q a) (hc : w.fieldConstant ≤ sc.T) (J' : w.HasApproximateProjectivePair sc β q' a) {X : DigitSampleSpace → modularBasisCoordinates w.D q}
    {X' : DigitSampleSpace → modularBasisCoordinates w.D q'} (hX : IsLocallyUniform X) (hX' : IsLocallyUniform X') {τ₀ : ℝ} (hMismatchToleranceNonneg : τ₀ ≤ 1 / 4)
    (h : uniformEventProb (fun o ↦ w.liftBasisVariable β X o ≠ w.liftBasisVariable β X' o) ≤ τ₀) :
    dist (J.Y X) (J'.Y X') ≤ 20 * sc.e + 20 * fanoBound (2 * τ₀ + 2 * sc.τ) sc.T := by
  have one_le_T := le_trans Nat.one_le_ofNat sc.hundred_le_scale
  have := sc.entropy_drop_pos
  have := div_le_self this.le one_le_T
  have := sc.errorParam_le_one_div_hundred
  refine' if small : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2 then
    le_trans (w.dist_le_of_reducedSubspace_dist_le sc (J.approx X hX) (J'.approx X' hX') J.prime_support_in_coordinates hc _
      (((J.names X hX).exceptional_bound_of_comparison _ $ J'.names X' hX').mono _ le_rfl fun P hP both ↦
        let ⟨E, hE⟩ := J.exists_approx_residue_pattern w hX P hP
        let ⟨F, hF⟩ := J'.exists_approx_residue_pattern w hX' P hP
        le_trans (dist_triangle4_right ..)
          (add_le_add (add_le_add (both.1 E $ hE.mono _) $ both.2 F $ hF.mono _)
            (w.toRationalShuktaData.dist_specialFiberFiltration_le_fano P J.prefixAggregate J.le_one hE.1 hF.1 (le_trans ((hE.add_error_of_prob_ne_le h).event_prob_ne_le_of_approx_reductions hF) _) small
              (le_trans (by
                gcongr
                exact_mod_cast P.2.pos
                exact (sc.has_bounded_filtration_support P hP).2) sc.depth_mul_log_endpoint_le)))) (.inl le_rfl) (.inl le_rfl)) _
  else
    -- Above 1/2, the two norm bounds suffice.
    have := le_trans sc.mismatch_le_error_ratio_pow $ pow_le_of_le_one _ _ four_ne_zero
    have := mul_le_mul_of_nonneg_right (le_of_not_ge small) $ by positivity
    le_trans (dist_triangle_right ..) (le_trans (add_le_add (J.radial_norm_le_support_radius w hX) $ J'.radial_norm_le_support_radius w hX')
      (le_add_of_nonneg_of_le _ $ le_of_sq_le_sq _ _))
  all_goals grind [div_nonneg_iff, fanoBound, Real.binEntropy_nonneg, Real.sqrt_nonneg, sc.mismatch_tolerance_pos, measureReal_nonneg.trans h]
end

section

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem isCone_admissible_elements (h : NumberFieldLocalShuktaData L) : IsBoxCone {x : h.W.M.F | IsNonpositiveOnFixedPoints x} where
  zero := by simp [IsNonpositiveOnFixedPoints]
  smul c x hx := h.toExt.replication_bound_smul_box.2.2 c x hx
  box x hx y hy := h.toExt.replication_bound_smul_box.2.1 x y hx hy

open Finset in
theorem box_pair_exchange_identity {h : NumberFieldLocalShuktaData L} {Γ : σ → Type} {Z : ∀ α, DigitSampleSpace → Γ α} (integerNodeProjectiveConv : IsIndependentDigitFamily Z) {x y : σ → h.W.M.F}
    (hx : ∀ α, IsNonpositiveOnFixedPoints (x α) ∧ IsFixedOverVariable (Z α) (x α)) (hy : ∀ α, IsNonpositiveOnFixedPoints (y α) ∧ IsFixedOverVariable (Z α) (y α)) :
    finsetBoxFold univ x ⊞₂ finsetBoxFold univ y = finsetBoxFold univ (fun α ↦ x α ⊞₂ y α) ∧
      radialNorm (finsetBoxFold univ x) ^ 2 = ∑ α, radialNorm (x α) ^ 2 ∧
      conePairing (finsetBoxFold univ x) (finsetBoxFold univ y) = ∑ α, conePairing (x α) (y α) := by
  have f {y} := finset_box_dist_sq_and_pairing_eq_sum h integerNodeProjectiveConv (x' := y) $ fun α ↦ (hx α).symm
  obtain ⟨-, hp, hb⟩ := f fun α ↦ (hy α).symm
  exact ⟨hb, by simpa only [cone_pairing_self] using (f fun α ↦ (hx α).symm).2.1, hp⟩

variable (w : ShuktaAnalyticData L) {sc : DigitApproximationScales} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0}

/-- Weighted box sum of approximate projective lifts across a finite index type. -/
def ShuktaAnalyticData.weightedProjectiveBox (J : ∀ α, w.HasApproximateProjectivePair sc β (q α) (a α)) (s : σ → ℝ≥0) (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) : w.W.M.F :=
  finsetBoxFold Finset.univ fun α ↦ s α • (J α).Y (X α)

theorem ShuktaAnalyticData.equivariant_weightedProjectiveBox (J : ∀ α, w.HasApproximateProjectivePair sc β (q α) (a α)) (s : σ → ℝ≥0) :
    Eqv (fun E : DigitSampleSpace → (∀ α, modularBasisCoordinates w.D (q α)) ↦ w.weightedProjectiveBox J s fun α ω ↦ E ω α) := by
  intro g E hE
  unfold ShuktaAnalyticData.weightedProjectiveBox
  rw [smul_finset_box_fold]
  congr 1
  funext α
  rw [smul_comm g $ s α, (J α).eqv g (fun ω ↦ E ω α) ((locally_uniform_pi_iff (E := fun α ω ↦ E ω α) |>.mp hE).1 α)]
  rfl

theorem ShuktaAnalyticData.replicationBound_weightedProjectiveBox (J : ∀ α, w.HasApproximateProjectivePair sc β (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)}
    (hU : IsLocallyUniform fun ω α ↦ X α ω) : IsNonpositiveOnFixedPoints (w.weightedProjectiveBox J s X) :=
  (isCone_admissible_elements w.toNumberFieldLocalShuktaData).finsetBoxFold fun α _ ↦
    ((J α).replication_bound _ $ (locally_uniform_pi_iff.mp hU).1 α).smul _

theorem ShuktaAnalyticData.coordSupported_weightedProjectiveBox (J : ∀ α, w.HasApproximateProjectivePair sc β (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)}
    (hU : IsLocallyUniform fun ω α ↦ X α ω) : IsFixedOverVariable (fun ω α ↦ X α ω) (w.weightedProjectiveBox J s X) := (fixed_over_variable_is_closed_cone _).1.finsetBoxFold fun α _ ↦ (fixed_over_variable_is_closed_cone _).1.smul _ _
    (((J α).fix (X α) $ (locally_uniform_pi_iff.mp hU).1 α).mono fun ω ω' h ↦ congrFun h α)

/-- Bounds the squared radial norm of a weighted projective lift box sum via logarithmic self-pairings. -/
theorem ShuktaAnalyticData.radialNorm_sq_weightedProjectiveBox_le (J : ∀ α, w.HasApproximateProjectivePair sc β (q α) (a α)) {s : σ → ℝ≥0} {s₀} (hs : ∀ α, s α ≤ s₀)
    {X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)} (hU : IsLocallyUniform fun ω α ↦ X α ω) :
    radialNorm (w.weightedProjectiveBox J s X) ^ 2 ≤ (s₀ : ℝ) ^ 2 * ∑ α, (logProfilePairing sc.n (a α) (a α) + 100 * sc.e * sc.T) := by
  have hu := (locally_uniform_pi_iff.mp hU).1
  have hc α := (isBoxSubcone_replicationBound_fixed (h := w.toNumberFieldLocalShuktaData) $ X α).smul (s α) _
    ⟨(J α).replication_bound _ $ hu α, (J α).fix _ $ hu α⟩
  rw [ShuktaAnalyticData.weightedProjectiveBox, (box_pair_exchange_identity (h := w.toNumberFieldLocalShuktaData) (locally_uniform_pi_iff.mp hU).2 hc hc).2.1, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  rw [radial_norm_smul, mul_pow]
  have := (abs_le.1 $ (J α).projectivePair_profile_norm_est w $ hu α).2
  bound

variable {G : σ → Type} [∀ α, AddCommGroup (G α)] [∀ α, Fintype (G α)]

theorem splice_regular_and_order_bounds {h : NumberFieldLocalShuktaData L} (s : σ → ℝ≥0) :
    IsEquivariantReplicationFamily (fun E : DigitSampleSpace → (∀ α, G α) ↦ spliceConfig h.W (fun α ω ↦ E ω α) s) := by
  refine ⟨fun g E hE ↦ ?_, fun E hE ↦ ?_⟩
  · unfold spliceConfig
    rw [smul_finset_box_fold]
    congr 1
    funext α
    rw [smul_comm g $ s α]
    erw [smul_partitionFiltration g (hE.1.comp (· α))]
    rfl
  · exact (isCone_admissible_elements h).finsetBoxFold fun j _ ↦ (partitionFiltration_replication_bound (hE.1.comp (· j))).smul _

theorem isFiniteSupportImage_spliceConfig {h : NumberFieldLocalShuktaData L} (s : σ → ℝ≥0) {E : DigitSampleSpace → (∀ α, G α)} (hE : IsLocallyUniform E) :
    IsFiniteSupportFiltrationImage h (spliceConfig h.W (fun α ω => E ω α) s) := open IndexedPartitionFiltration in by
  obtain ⟨g, I, hd, hR⟩ := IsIndependentDigitFamily.exists_disjoint_support_realization
    ((locally_uniform_pi_iff (E := fun α ω ↦ E ω α)).mp hE).2
  choose x hx he using fun α ↦ show ∃ x : IndexedPartitionFiltration RichIndex, x.IsSupportedFiltration (I α) ∧
      h.W.F x = s α • kernelPartitionFiltration h.W (renameDigits g fun ω ↦ E ω α) from by
    by_cases ha : s α = 0
    · exact ⟨_, isSupported_zeroFiltration, by rw [ha, zero_smul_cone_point]; exact h.W.realization_zero_test_function⟩
    have hy := isSupported_stepFiltration $ depends_on_iff_kernel_support.mp $ hR α
    exact ⟨_, hy.scaleFiltration $ NNReal.coe_pos.mpr $ pos_iff_ne_zero.mpr ha, h.W.scale _ _ ha ⟨_, hy⟩⟩
  have hP : (joinVal Finset.univ x).HasFiniteFiltrationSupport :=
    ⟨_, isSupported_joinVal_disjoint _ _ I (fun i _ ↦ hx i) $ hd.set_pairwise _⟩
  refine ⟨_, hP.move (g⁻¹).2, ?_⟩
  rw [← h.W.act_on_realized_test_function (g⁻¹) hP, ← h.W.smul_eq_act_on_filtration,
    DigitReplication.realization_joinVal_eq_box _ _ _ hx hd, funext he]
  exact inv_smul_eq_iff.mpr ((splice_regular_and_order_bounds (h := h) s).1 g E hE).symm

open Finset in
private theorem spliceConfig_box_smul_partition_eq {h : NumberFieldLocalShuktaData L} {s : σ → ℝ≥0} {s₀}
    (hs : ∀ α, s α ≤ s₀) {V E' : DigitSampleSpace → (∀ α, G α)} (hV : IsLocallyUniform (commonRefinement V E')) :
    spliceConfig h.W (fun α ω ↦ V ω α) s ⊞₂ s₀ • kernelPartitionFiltration h.W E' =
      finsetBoxFold univ fun α ↦ s α • kernelPartitionFiltration h.W (commonRefinement (fun ω ↦ V ω α) fun ω ↦ E' ω α) ⊞₂
        (s₀ - s α) • kernelPartitionFiltration h.W (fun ω ↦ E' ω α) := by
  have hE := IsLocallyUniform.snd hV
  have hi := ((locally_uniform_pi_iff (E := fun α ω ↦ E' ω α)).mp hE).2
  have hF : s₀ • kernelPartitionFiltration h.W E' = finsetBoxFold univ fun α ↦ s₀ • kernelPartitionFiltration h.W (fun ω ↦ E' ω α) := by
    rw [← spliceConfig_one_eq_partitionFiltration h.W hi hi.1, spliceConfig, smul_box_fold_finset]
    simp
  have hu := (locally_uniform_pi_iff (E := fun α ω ↦ (V ω α, E' ω α))).mp
    (DigitProbabilityLemmas.locally_uniform_comp_equiv hV (Equiv.arrowProdEquivProdArrow σ _ _).symm)
  have hb := (box_pair_exchange_identity (h := h) hu.2
    (fun α ↦ smul_partFiltration2_mem_fixed_cone (hu.1 α).1 (fun _ _ h ↦ congrArg Prod.fst h) $ s α)
    (fun α ↦ smul_partFiltration2_mem_fixed_cone (hu.1 α).1 (fun _ _ h ↦ congrArg Prod.snd h) s₀)).1
  rw [hF]
  refine hb.trans (congrArg (finsetBoxFold univ) (funext fun α ↦ ?_))
  haveI := h.extended_filtered_system_is_dense
  have hi := (locally_uniform_pair_iff.1 $ hu.1 α).2.2
  have hY c := smul_partFiltration2_mem_fixed_cone (h := h) hi.2.1 (DigitProbabilityLemmas.determined_by_refl _) c
  have hX := smul_partFiltration2_mem_fixed_cone (h := h) hi.1 (DigitProbabilityLemmas.determined_by_refl _) $ s α
  rw [(partition_joint_eq_box_of_indep hi).1, smul_box_distrib,
    ← (box_dist_assoc_of_indep hi hX.1 hX.2 (hY $ s α).2 (hY $ s₀ - s α).2).2, smul_box_smul_same, add_tsub_cancel_of_le $ hs α]

theorem interpolated_family_le_partition {h : NumberFieldLocalShuktaData L} {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) :
    Le (fun E : DigitSampleSpace → (∀ α, G α) ↦ spliceConfig h.W (fun α ω ↦ E ω α) s) (fun E ↦ s₀ • kernelPartitionFiltration h.W E) := by
  intro E E' hE
  have hD : IsLocallyUniform (commonRefinement (fun ω ↦ E ω + E' ω) E') := IsLocallyUniform.joint_uniform_add_fiberwise hE id
  refine (spliceConfig_box_smul_partition_eq hs hD).trans (Eq.trans ?_ (spliceConfig_box_smul_partition_eq hs hE).symm)
  refine congrArg (finsetBoxFold Finset.univ) (funext fun α ↦ ?_)
  congr 2
  apply partitionFiltration_eq_of_mutual_factor <;> intro x y h <;> simp_all
  grind

end

section

variable {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {indexedStep : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → StepBoxUnion g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.HasApproximateProjectivePair sc indexedStep (q α) (S α).prefixAggregate}
  {p : LiftedFiltration L} {s : σ → ℝ} {cS : ℕ}

namespace StepTransferNormBounds

theorem le_of_card_basis_mul_le (w : ShuktaAnalyticData L) {x z : ℝ} (hx : 0 ≤ x) (h : (Fintype.card w.D : ℝ) * x ≤ z) :
    x ≤ z := by
  exact (le_mul_of_one_le_left hx $ Nat.one_le_cast.2 w.one_le_card_basis_index).trans h

end StepTransferNormBounds

open Real in
theorem rn_le_mul_sqrt {r a b : ℝ} (ha : 0 ≤ a) (h : r ^ 2 ≤ a ^ 2 * b) : r ≤ a * √b := by
  rw [← sqrt_sq ha, ← sqrt_mul $ sq_nonneg a]
  exact (le_abs_self r).trans $ abs_le_sqrt h

open Fintype in
theorem radialNorm_weighted_pairPartition_le {z : ℝ} {A : σ → Type} [∀ α, Fintype (A α)] [∀ α, Nonempty (A α)]
    (hq : ∀ α, (card w.D : ℝ) * Real.log (q α) ≤ z) (hA : ∀ α, Real.log (card (A α)) ≤ z) {s' : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s' α ≤ s₀)
    {Γ : σ → Type} (F : ∀ α, modularBasisCoordinates w.D (q α) × A α → Γ α) (X : DigitSampleSpace → ∀ α, modularBasisCoordinates w.D (q α))
    (Rx : DigitSampleSpace → ∀ α, A α) (hU : IsLocallyUniform (commonRefinement X Rx)) :
    radialNorm (finsetBoxFold Finset.univ fun α ↦ s' α • kernelPartitionFiltration w.W (fun ω ↦ F α (X ω α, Rx ω α))) ≤ s₀ * √(2 * card σ * z) := by
  have hu := locally_uniform_pi_iff.mp $ DigitProbabilityLemmas.locally_uniform_comp_equiv hU (Equiv.arrowProdEquivProdArrow _ _ _).symm
  have hL i := (hu.1 i).1
  have hD i := DigitProbabilityLemmas.determined_by_of_comp (fun ω ↦ (X ω i, Rx ω i)) $ F i
  have hc i := smul_partFiltration2_mem_fixed_cone (h := w.toNumberFieldLocalShuktaData) (hL i) (hD i) $ s' i
  refine rn_le_mul_sqrt s₀.2 ?_
  rw [(box_pair_exchange_identity hu.2 hc hc).2.1]
  refine (Finset.sum_le_card_nsmul _ _ (s₀ ^ 2 * (2 * z)) fun i _ ↦ ?_).trans_eq $ by grind
  have := (entropy_le_of_fiber_imp (hL i) $ hD i).trans $ entropy_le_log_fintype_card $ hL i
  rw [card_prod, w.card_modular_basis_coordinates, Nat.cast_mul, Nat.cast_pow,
    Real.log_mul (pow_ne_zero _ $ Nat.cast_ne_zero.2 $ NeZero.ne _) $ by positivity, Real.log_pow] at this
  rw [radial_norm_smul, mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (s' i).2 (hs i) 2)
    (by linarith [norm_sq_partitionFiltration (W := w.W) $ (hL i).local_of_determined_by $ hD i, hq i, hA i])
    (sq_nonneg _) $ sq_nonneg _

/-- Combines quadratic-step, linear-step, and coarse coordinate tuples into coordinates modulo D α * h ^ 2. -/
def assembleShiftedModulusCoords (ST : StepTruncationTransferData w sc g indexedStep S hi q J p s cS) (V₀ : DigitSampleSpace → ∀ _ : σ, modularBasisCoordinates w.D (ST.h ^ 2))
    (H : DigitSampleSpace → ∀ _ : σ, modularBasisCoordinates w.D ST.h) (Lt : DigitSampleSpace → ∀ α, modularBasisCoordinates w.D (ST.D α)) :
    DigitSampleSpace → ∀ α, modularBasisCoordinates w.D (ST.D α * ST.h ^ 2) :=
  fun ω α j ↦ (((V₀ ω α j + (((H ω α j).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α + (Lt ω α j).val : ℕ) :
    ZMod (ST.D α * ST.h ^ 2))

/-- Box sum of unshifted and shifted projective lifts together with the scaled partition filtration on auxiliary coordinates. -/
def bundledStepTransferLift (ST : StepTruncationTransferData w sc g indexedStep S hi q J p s cS) (s₀ : ℝ≥0) (G : DigitSampleSpace → ST.StepTransferCoordTuple) : w.W.M.F :=
  (w.weightedProjectiveBox ST.unshiftedLiftPair (fun α ↦ (s α).toNNReal) (fun α ω ↦ (G ω).1 α) ⊞₂
      w.weightedProjectiveBox ST.shiftedLiftPair (fun α ↦ (s α).toNNReal)
        (fun α ω ↦ assembleShiftedModulusCoords ST (fun ω ↦ (G ω).2.1) (fun ω ↦ (G ω).2.2.1) (fun ω ↦ (G ω).2.2.2) ω α)) ⊞₂
    s₀ • kernelPartitionFiltration w.W G

/-- Fano error term associated with the refined scale of a step-truncation transfer datum. -/
def stepTransferFanoError (ST : StepTruncationTransferData w sc g indexedStep S hi q J p s cS) : ℝ :=
  fanoBound (2 * (4 * (sc.T ^ 40)⁻¹) + 2 * ST.refinedScale.τ) ST.refinedScale.T

/-- Establishes equivariance, replication boundedness, and coordinate support for the bundled step-transfer filtration. -/
theorem equivariant_and_supported_bundledLift (ST : StepTruncationTransferData w sc g indexedStep S hi q J p s cS) (s₀ : ℝ≥0) :
    Eqv (bundledStepTransferLift ST s₀) ∧ ∀ G : DigitSampleSpace → ST.StepTransferCoordTuple, IsLocallyUniform G → IsNonpositiveOnFixedPoints (bundledStepTransferLift ST s₀ G) ∧ IsFixedOverVariable G (bundledStepTransferLift ST s₀ G) := by
  refine ⟨fun r G hG ↦ ?_, fun G hG ↦ ?_⟩ <;> have hu := DigitProbabilityLemmas.locally_uniform_fst_of_pair hG <;>
    have hy := ModularCarryUniformity.uniform_shifted_combinedBlock hG <;> unfold bundledStepTransferLift
  · rw [smul_box_eq, smul_box_eq, smul_comm r s₀, smul_partitionFiltration r hG.1]
    congr 2
    exacts [w.equivariant_weightedProjectiveBox _ _ r _ hu, w.equivariant_weightedProjectiveBox _ _ r _ hy]
  · have hC := w.toNumberFieldLocalShuktaData.toExt.replication_bound_smul_box
    have hK := (fixed_over_variable_is_closed_cone (X := w.W.M.F) G).1
    exact ⟨hC.2.1 _ _ (hC.2.1 _ _ (w.replicationBound_weightedProjectiveBox _ _ hu) $ w.replicationBound_weightedProjectiveBox _ _ hy)
        ((partitionFiltration_replication_bound hG.1).smul _),
      hK.box _ (hK.box _ ((w.coordSupported_weightedProjectiveBox _ _ hu).mono fun ω ω' h ↦ by simp_all) _
        ((w.coordSupported_weightedProjectiveBox _ _ hy).mono fun ω ω' h ↦ by simp_all)) _
        (hK.smul _ _ $ partitionFiltration_fixed_by_stabilizer hG.1)⟩

open Fintype in
theorem radialNorm_projectiveBox_le_three_T (ST : StepTruncationTransferData w sc g indexedStep S hi q J p s cS)
    (hStepBoxUpperCutoff : ∀ α, (S α).BoundedLevel (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (hMaxWeightLeBetaMulT : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T) (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (hX : IsLocallyUniform fun ω α ↦ X α ω) :
    radialNorm (w.boxDigitPatternLifts J X) ≤ 3 * sc.T := by
  have hX' := (locally_uniform_pi_iff.mp hX).1
  have hc α := And.intro ((J α).replication_bound _ $ hX' α) $ (J α).fix _ $ hX' α
  have : radialNorm (w.boxDigitPatternLifts J X) ^ 2 ≤ card σ * (4 * sc.T) := by
    rw [ShuktaAnalyticData.boxDigitPatternLifts, (box_pair_exchange_identity (h := w.toNumberFieldLocalShuktaData) (locally_uniform_pi_iff.mp hX).2 hc hc).2.1]
    refine (Finset.sum_le_card_nsmul _ _ (4 * sc.T) fun α _ ↦ ?_).trans_eq $ by simp
    nlinarith [mul_self_le_mul_self (radial_norm_nonneg _) $ (J α).radial_norm_le_support_radius w $ hX' α, Real.sq_sqrt (by linarith : 0 ≤ sc.T)]
  nlinarith

open Real in
theorem radialNorm_unshifted_and_shifted_le (ST : StepTruncationTransferData w sc g indexedStep S hi q J p s cS)
    (hStepBoxUpperCutoff : ∀ α, (S α).BoundedLevel (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (hMaxWeightLeBetaMulT : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * log (q α) ≤ z) (hz : z ≤ sc.T)
    (U : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (ST.intermModulus α)) (hU : IsLocallyUniform fun ω α ↦ U α ω)
    (Y : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (ST.D α * ST.h ^ 2)) (hY : IsLocallyUniform fun ω α ↦ Y α ω) :
    radialNorm (w.weightedProjectiveBox ST.unshiftedLiftPair (fun α ↦ (s α).toNNReal) U) ≤ s₀ * √(2 * Fintype.card σ * z) ∧
      radialNorm (w.weightedProjectiveBox ST.shiftedLiftPair (fun α => (s α).toNNReal) Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
  have hT := sc.hundred_le_scale
  have hs0 α : 0 ≤ s α := by
    rcases hs α with h | ⟨h, -⟩
    · simp_all
    · exact (div_pos g.base_scale_pos $ by linarith).le.trans h
  have hs' α := toNNReal_le_iff_le_coe.mpr $ hs₀ α
  have h41 : 100 ≤ sc.T ^ 41 := hT.trans $ le_self_pow₀ (by linarith) $ by norm_num
  have hlog α : 1 ≤ log (q α) := by
    have := (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (NeZero.one_le (n := ST.intermModulus α)))).trans $ ST.interm_mul_pow_le_q α
    rw [le_log_iff_exp_le $ by linarith]
    linarith [exp_one_lt_d9]
  have he : 100 * ST.refinedScale.e * ST.refinedScale.T ≤ 1 := by
    rw [ST.e'', ST.refinedScale_params_eq.2.2.2.2]
    have h3 : sc.T ^ 3 ≤ sc.T ^ 30 := by bound
    have h4 : 200 * sc.T ≤ sc.T ^ 2 * sc.T := by nlinarith
    rw [show 100 * (sc.T ^ 30)⁻¹ * (2 * sc.T) = 200 * sc.T / sc.T ^ 30 by ring, div_le_one $ by positivity]
    linarith
  have hg α k : logProfilePairing ST.refinedScale.n (shiftedStepBoxProfile g (S α) (hi α) (s α) p.1.P (s α) k)
      (shiftedStepBoxProfile g (S α) (hi α) (s α) p.1.P (s α) k) + 100 * ST.refinedScale.e * ST.refinedScale.T ≤ 2 * z := by
    have h := shiftedStepBoxProfile_admissible sc.n g p.1.P (S α) (hi α) (hf α) (hs0 α) le_rfl k
    rw [ST.refinedScale_params_eq.2.1]
    linarith [logProfilePairing_self_le_mul_K_eta (n := sc.n) h.2.1 h.2.2 h.1.1, ST.level_mul_K_eta_le_log_q α,
      StepTransferNormBounds.le_of_card_basis_mul_le w (by positivity) $ hq α, hlog α]
  refine ⟨rn_le_mul_sqrt s₀.2 ((w.radialNorm_sq_weightedProjectiveBox_le _ hs' hU).trans ?_),
    rn_le_mul_sqrt s₀.2 ((w.radialNorm_sq_weightedProjectiveBox_le _ hs' hY).trans ?_)⟩ <;>
    exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun α _ => hg α _).trans_eq (by simp
                                                                                        ring)) $ sq_nonneg _

open Fintype in
theorem radialNorm_quotientBox_and_bundled_le (ST : StepTruncationTransferData w sc g indexedStep S hi q J p s cS)
    (hStepBoxUpperCutoff : ∀ α, (S α).BoundedLevel (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (hMaxWeightLeBetaMulT : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (hOneLeModulusDenom : ∀ α, 1 ≤ Ω α) {auxiliaryFiberFamily : σ → Type} [∀ α, Fintype (auxiliaryFiberFamily α)]
    [∀ α, Nonempty (auxiliaryFiberFamily α)] [∀ α, DecidableEq (auxiliaryFiberFamily α)] (statusFlagWeight : ∀ α, Real.log (card (auxiliaryFiberFamily α)) ≤ z)
    (X : DigitSampleSpace → ∀ α, modularBasisCoordinates w.D (q α)) (Rx : DigitSampleSpace → ∀ α, auxiliaryFiberFamily α) (G : DigitSampleSpace → ST.StepTransferCoordTuple)
    (hU : IsLocallyUniform (commonRefinement (commonRefinement X Rx) G)) :
    radialNorm ((finsetBoxFold Finset.univ fun α ↦ (s α).toNNReal • kernelPartitionFiltration w.W
              (fun ω ↦ (Ideal.Quotient.mk 𝔫 (w.liftBasisVariable indexedStep (fun o ↦ X o α) ω), optionalClassCode (Ω α) (X ω α), Rx ω α))) ⊞₂
            bundledStepTransferLift ST s₀ G) ≤ 10 * s₀ * √(card σ * z) ∧
      radialNorm (bundledStepTransferLift ST s₀ G) ≤ 10 * s₀ * √(card σ * z) := by
  have hG := DigitProbabilityLemmas.locally_uniform_snd_of_pair hU
  obtain ⟨ha, hb⟩ := radialNorm_unshifted_and_shifted_le ST hStepBoxUpperCutoff hf hP hσ hs hs₀ hMaxWeightLeBetaMulT hq hz _
    (DigitProbabilityLemmas.locally_uniform_fst_of_pair hG) _ $ ModularCarryUniformity.uniform_shifted_combinedBlock hG
  have hF : radialNorm (kernelPartitionFiltration w.W G) ≤ 2 * √(card σ * z) := by
    refine rn_le_mul_sqrt zero_le_two ?_
    rw [norm_sq_partitionFiltration hG.1]
    refine (entropy_le_log_fintype_card hG.1).trans ?_
    have hT := sc.hundred_le_scale
    have h0 α : (0 : ℝ) < ST.intermModulus α * (ST.h ^ 2 * (ST.h * ST.D α)) := by
      exact_mod_cast NeZero.pos _
    have : (card ST.StepTransferCoordTuple : ℝ) = ∏ α, ((ST.intermModulus α : ℝ) * (ST.h ^ 2 * (ST.h * ST.D α))) ^ card w.D := by
      simp only [StepTruncationTransferData.StepTransferCoordTuple, card_prod, card_pi, ZMod.card, mul_pow, Finset.prod_mul_distrib]
      simp
    rw [this, Real.log_prod fun α _ ↦ (pow_pos (h0 α) _).ne']
    refine (Finset.sum_le_card_nsmul _ _ (4 * z) fun α _ ↦ ?_).trans_eq $ by grind
    have hD : (1 : ℝ) ≤ ST.D α := Nat.one_le_cast.2 NeZero.one_le
    have h41 : (1 : ℝ) ≤ sc.T ^ 41 := by bound
    have : 1 * (ST.h * ST.D α : ℝ) * 1 ≤ sc.T ^ 3 * (ST.h * ST.D α) * sc.T ^ 41 := by bound
    have hhD : (ST.h : ℝ) * ST.D α ≤ q α := by linarith [ST.cube_mul_h_mul_D_le_q α]
    have := (le_mul_of_one_le_right (Nat.cast_nonneg _) h41).trans $ ST.interm_mul_pow_le_q α
    have := (le_mul_of_one_le_right (Nat.cast_nonneg _) hD).trans hhD
    have := Real.log_le_log (h0 α) (show _ ≤ (q α : ℝ) ^ 4 from (by gcongr : _ ≤ (q α : ℝ) * (q α ^ 2 * q α)).trans_eq $ by ring)
    rw [Real.log_pow] at this ⊢
    push_cast at this
    nlinarith [hq α]
  have hB := radialNorm_weighted_pairPartition_le hq statusFlagWeight (Real.toNNReal_le_iff_le_coe.mpr $ hs₀ ·)
    (fun α pr ↦ (Ideal.Quotient.mk 𝔫 $ liftModularBasisVector (w.binaryFormBasisPolynomial indexedStep) pr.1, optionalClassCode (Ω α) pr.1, pr.2)) X Rx
    $ DigitProbabilityLemmas.locally_uniform_fst_of_pair hU
  have hR :=
    (IsGridStep.projection_comparison_le _ _).trans (add_le_add ((IsGridStep.projection_comparison_le _ _).trans $ add_le_add ha hb)
      ((radial_norm_smul _ _).trans_le $ mul_le_mul_of_nonneg_left hF s₀.2))
  have h4 := mul_nonneg s₀.coe_nonneg $ Real.sqrt_nonneg $ card σ * z
  have h3 := mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨zero_le_two, by norm_num⟩ : √2 ≤ 2) h4
  rw [show √(2 * card σ * z) = √2 * √(card σ * z) by rw [mul_assoc, Real.sqrt_mul zero_le_two]] at hR hB
  exact ⟨(IsGridStep.projection_comparison_le _ _).trans $ (add_le_add hB hR).trans $ by linarith, hR.trans $ by linarith⟩

open Fintype in
/-- The lift bounds control the error after scaling by the field constant and the time parameter. -/
theorem field_scaled_error_le_of_lift_bounds (ST : StepTruncationTransferData w sc g indexedStep S hi q J p s cS)
    (hq : ∀ α, (card w.D : ℝ) * Real.log (q α) ≤ sc.T) {π : 𝓞 L} (hAmbientSizeBound : NumberField.house (π : L) ≤ sc.T) (hW : w.fieldConstant ^ 10 ≤ sc.T) :
    4 * (sc.T ^ 40)⁻¹ ≤ 1 / 4 ∧ (card w.D : ℝ) / ST.h ≤ 4 * (sc.T ^ 40)⁻¹ ∧
      2 * (card w.D : ℝ) / ST.h ≤ 4 * (sc.T ^ 40)⁻¹ ∧
      (∀ α, Real.log (card (modularBasisCoordinates w.D (ST.h * ST.D α))) ≤ ST.refinedScale.T) ∧
      ∀ α (x : modularBasisCoordinates w.D (ST.h * ST.D α)),
        (card w.D : ℝ) * basisCoeffMaxAbs (w.binaryFormBasisPolynomial indexedStep) (-(π * liftModularBasisVector (w.binaryFormBasisPolynomial indexedStep) x)) ≤ 4 * (sc.T ^ 40)⁻¹ * q α := by
  have hT := sc.hundred_le_scale
  have h1 : 1 ≤ sc.T := by linarith
  have hb := w.uniform_field_degree_estimates.binary_form_basis_height_bound indexedStep
  have c1 := hb.one_le
  have hdc := hb.card_le
  have hC := (pow_le_pow_right₀ c1 (by norm_num : 4 ≤ 10)).trans hW
  have hh := ST.pow_fortyOne_le_h
  have hd : (card w.D : ℝ) / ST.h ≤ (sc.T ^ 40)⁻¹ := by
    rw [div_le_iff₀ ((by positivity : (0:ℝ) < sc.T ^ 41).trans_le hh), ← div_eq_inv_mul, le_div_iff₀ $ by positivity]
    nlinarith [(le_self_pow₀ c1 (by norm_num : 4 ≠ 0)).trans hC]
  have hq4 α : sc.T ^ 4 * (ST.h * ST.D α) ≤ (sc.T ^ 40)⁻¹ * q α := by
    rw [← div_eq_inv_mul, le_div_iff₀ $ by positivity]
    linarith [ST.cube_mul_h_mul_D_le_q α]
  have hε : (0:ℝ) ≤ (sc.T ^ 40)⁻¹ := by positivity
  refine ⟨by linarith [inv_anti₀ (by norm_num) ((by linarith : (16:ℝ) ≤ sc.T).trans (le_self_pow₀ h1 (by norm_num : 40 ≠ 0)))], by linarith, by grind, fun α ↦ ?_, fun α x ↦ ?_⟩
  · rw [w.card_modular_basis_coordinates, Nat.cast_pow, Real.log_pow, ST.refinedScale_params_eq.2.2.2.2]
    have := Real.log_le_log (Nat.cast_pos.2 $ NeZero.pos $ ST.h * ST.D α) (show ((ST.h * ST.D α : ℕ) : ℝ) ≤ q α by
      push_cast
      nlinarith [ST.cube_mul_h_mul_D_le_q α, one_le_pow₀ h1 (n := 44)])
    nlinarith [hq α]
  · have hv := (Nat.cast_le (α := ℝ)).2 (basis_max_coeff_lift_lt_modulus (w.binaryFormBasisPolynomial indexedStep) x).le
    have hm := hb.basis_max_coeff_mul_le π $ liftModularBasisVector (w.binaryFormBasisPolynomial indexedStep) x
    simp [basisCoeffMaxAbs, map_neg, Int.natAbs_neg, Nat.cast_mul] at hm hv ⊢
    calc _ ≤ w.fieldConstant * (w.fieldConstant ^ 3 * sc.T * (ST.h * ST.D α)) := by gcongr
                                                                                    exact hm.trans $ by gcongr
      _ = w.fieldConstant ^ 4 * (sc.T * (ST.h * ST.D α)) := by ring
      _ ≤ sc.T ^ 3 * (sc.T * (ST.h * ST.D α)) := by gcongr
                                                    exact hC.trans $ le_self_pow₀ h1 $ by norm_num
      _ ≤ _ := by linarith [hq4 α, (by positivity : (0:ℝ) ≤ sc.T ^ 4 * (ST.h * ST.D α))]

theorem step_bound_of_rescaled_profile (ST : StepTruncationTransferData w sc g indexedStep S hi q J p s cS)
    (U : ∀ i, DigitSampleSpace → modularBasisCoordinates w.D (ST.intermModulus i))
    (Y : ∀ i, DigitSampleSpace → modularBasisCoordinates w.D (ST.D i * ST.h ^ 2))
    (hU : IsLocallyUniform fun ω i ↦ (U i ω, Y i ω)) :
    ∀ P ∈ ST.sc'.ω.S, ∃ E, w.IsApproximateGaloisResidueFamily P ST.sc'.n (ST.sc'.τ / 4) E
      (fun k : σ ⊕ σ ↦ k.elim (fun i ↦ w.liftBasisVariable 1 (U i)) fun i ↦ w.liftBasisVariable 1 (Y i)) :=
  open Fintype in by
  have W := ST.cubedScale_admissible
  have hd1 : (1 : ℝ) ≤ card w.D := Nat.one_le_cast.2 w.one_le_card_basis_index
  have h1 : 1 ≤ sc.T := by linarith [sc.hundred_le_scale]
  let sc := ST.sc'
  have hτ := sc.mismatch_tolerance_pos
  intro P' hP'
  let Q := Sum.elim ST.intermModulus fun i ↦ ST.D i * ST.h ^ 2
  have nQ : ∀ k, NeZero (Q k) := Sum.rec ST.neZero_intermModulus ST.neZero_coarse_mul_h_sq
  have hX : IsLocallyUniform fun ω k ↦ (Sum.rec U Y k ω : modularBasisCoordinates w.D $ Q k) := by
    convert DigitProbabilityLemmas.locally_uniform_comp_equiv hU (Δ := ∀ k, modularBasisCoordinates w.D $ Q k)
      ⟨fun t k ↦ Sum.rec (fun α ↦ (t α).1) (fun α ↦ (t α).2) k, fun u α ↦ (u (.inl α), u (.inr α)), fun _ ↦ rfl,
        fun u ↦ funext fun k ↦ by bound⟩ using 2 with ω
    bound
  have hY := (sc.has_bounded_filtration_support P' hP').2
  have hM : (((P' : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
    push_cast
    bound
  have hτ1 := ST.τ''.2.2.2.trans $ inv_le_one_of_one_le₀ $ one_le_pow₀ h1
  have hthr k : 4 * (card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * (Q k : ℝ) := by
    rcases k with α | α
    · exact (ST.four_card_mul_Y_pow_le_tau α).trans (mul_le_mul_of_nonneg_left
        ((le_mul_of_one_le_right (Nat.cast_nonneg _) $ one_le_pow₀ $ show 1 ≤ sc.T by linarith [sc.hundred_le_scale]).trans $ ST.coarse_mul_pow_le_interm α) hτ.le)
    · exact ST.four_card_mul_Y_pow_le_tau α
  obtain ⟨N, hN, hNQ⟩ : ∃ N : ℕ, 4 * (card w.D : ℝ) * sc.Y ^ sc.n ≤ N * sc.τ ∧ ∀ k, N ≤ Q k :=
    ⟨_, (div_le_iff₀ hτ).1 $ Nat.le_ceil _, fun k ↦ Nat.ceil_le.2 $ (div_le_iff₀ hτ).2 $ by linarith [hthr k]⟩
  have hYn : (0 : ℝ) ≤ sc.Y ^ sc.n := by linarith
  have hPN : (P' : ℕ) ^ sc.n ≤ N := by exact_mod_cast (show ((P' : ℕ) : ℝ) ^ sc.n ≤ N by push_cast at hM; nlinarith)
  obtain ⟨E, hE⟩ := w.exists_uniform_galois_digit_reductions (W.2.2.1.2.1 $ Finset.mem_coe.2 hP') sc.n N hPN hNQ _ hX
  have hε : (card w.D : ℝ) * ((P' : ℕ) ^ sc.n : ℕ) / N ≤ sc.τ / 4 :=
    (div_le_iff₀ $ by exact_mod_cast (pow_pos P'.2.pos _).trans_le hPN).2 $ by nlinarith
  refine ⟨E, hE.1, fun k τ' ↦ ?_⟩
  cases k <;> exact (hE.2 _ τ').trans hε
end

namespace ShiftedProfileShear
open NumberField

theorem select_shifted_coordinate_eq_off_insert (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) {τ σ : Type} [Fintype τ] [DecidableEq τ]
    [Fintype σ] [DecidableEq σ] (e : τ ≃ σ) {a : σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (ha : ∀ k, IsBoundedDecreasingDigitProfile sc.n (a k)) {V : σ → DigitSampleSpace → 𝓞 L} {x} (h : w.HasCenteredDigitBoxLift sc a V x) :
    w.HasCenteredDigitBoxLift sc (fun t ↦ a (e t.1, t.2)) (fun t ↦ V (e t)) x := by
  classical
  refine ⟨h.1, h.2.1, h.2.2.mono _ le_rfl fun P _ hQ E ⟨hu, hm⟩ ↦ ?_⟩
  let e' := Equiv.prodCongr e $ Equiv.refl $ L ≃ₐ[ℚ] L
  have hu' : IsLocallyUniform fun o k ↦ E (e'.symm k) o := .of_reindexing (by convert hu) e'.symm.injective
  have hb := ShiftedStepProfiles.finset_box_specialFiber_reindex w.toRationalShuktaData P sc.n e' ha hu'
  simp at hb
  exact (congrArg (dist $ w.reducedSubspaceHom P x) hb).le.trans (hQ _ ⟨by convert hu', fun α τ' ↦ by simpa [e'] using hm (e.symm α) τ'⟩)

open Nat in
theorem loc_sheared_basis_lift (w : ShuktaAnalyticData L) (indexedStep : L ≃ₐ[ℚ] L) {intermModulus modQ2 : ℕ} [NeZero intermModulus] [NeZero modQ2]
    {X : DigitSampleSpace → modularBasisCoordinates w.D intermModulus} {Y : DigitSampleSpace → modularBasisCoordinates w.D modQ2} (h : IsLocallyUniform (commonRefinement X Y)) (π : 𝓞 L) {τ : ℝ}
    (h4 : 4 * (Fintype.card w.D : ℝ) * w.fieldConstant ^ 3 * house (π : L) * modQ2 ≤ τ * intermModulus) :
    uniformEventProb (fun ω ↦ w.liftBasisVariable 1 (w.translateBasisVariable indexedStep X fun o ↦ -(π * w.liftBasisVariable indexedStep Y o)) ω ≠
      w.liftBasisVariable 1 X ω + (indexedStep⁻¹ • (-π)) * w.liftBasisVariable 1 Y ω) ≤ τ / 4 := by
  obtain ⟨hX, -, hXY⟩ := locally_uniform_pair_iff.1 h
  have hb := w.uniform_field_degree_estimates.binary_form_basis_height_bound indexedStep
  set B := w.binaryFormBasisPolynomial indexedStep
  let t o := -(π * w.liftBasisVariable indexedStep Y o)
  have hc0 : 0 ≤ w.fieldConstant ^ 3 * house (π : L) :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hb.one_le) 3) $ house_nonneg _
  have hw := prob_lift_translate_ne_add_le B hX
    (hXY.mono (DigitProbabilityLemmas.determined_by_refl X) $ DigitProbabilityLemmas.determined_by_of_comp Y fun y ↦ -(π * liftModularBasisVector B y))
    fun o ↦ le_floor (show (basisCoeffMaxAbs B (t o) : ℝ) ≤ w.fieldConstant ^ 3 * house (π : L) * modQ2 by
      rw [show basisCoeffMaxAbs B (t o) = basisCoeffMaxAbs B (π * w.liftBasisVariable indexedStep Y o) by simp [t, basisCoeffMaxAbs]]
      exact (hb.basis_max_coeff_mul_le π _).trans $ mul_le_mul_of_nonneg_left (by exact_mod_cast (basis_max_coeff_lift_lt_modulus B $ Y o).le) hc0)
  refine le_trans (DigitProbability.uniform_event_prob_mono ?_) (hw.trans ?_)
  · intro ω h' heq
    apply h'
    apply MulAction.injective indexedStep
    simp only [smul_add, smul_mul', smul_inv_smul, ← w.lift_basis_variable_eq_galois_smul, neg_mul]
    exact heq
  rw [div_le_iff₀ (cast_pos.2 (NeZero.pos intermModulus) : (0 : ℝ) < _)]
  nlinarith [mul_le_mul_of_nonneg_left (floor_le $ mul_nonneg hc0 $ cast_nonneg modQ2) (cast_nonneg (Fintype.card w.D) : (0 : ℝ) ≤ _)]

def selectShiftedCoordinate (w : ShuktaAnalyticData L) (indexedStep : L ≃ₐ[ℚ] L) (π : 𝓞 L) {σ : Type} [DecidableEq σ] {intermModulus modQ2 : σ → ℕ}
    (A : Finset σ) (U : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (intermModulus α)) (tripleDifferenceQuotient : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (modQ2 α)) :
    ∀ k : σ ⊕ σ, DigitSampleSpace → modularBasisCoordinates w.D (ShiftedStepProfiles.shiftedStepIndex intermModulus modQ2 k)
  | .inl β => if β ∈ A then w.translateBasisVariable indexedStep (U β) (fun o ↦ -(π * w.liftBasisVariable indexedStep (tripleDifferenceQuotient β) o)) else U β
  | .inr β => tripleDifferenceQuotient β

/-- The locally uniform input family gives a pairing bound for the shifted step box. -/
theorem shifted_box_pairing_le_of_uniform {ν : Type} (n : ℕ) (g : IsScaledIntegral) (β : L ≃ₐ[ℚ] L) {a : ν → ℕ → ℝ → ℝ≥0}
    (ha : ∀ i, IsBoundedDecreasingDigitProfile n (a i) ∧ g.IsLogGridStepProfile (a i) ∧ ∀ m μ, a i m μ ≤ 1) (t : ν × (L ≃ₐ[ℚ] L)) :
    IsBoundedDecreasingDigitProfile n (singleAutomorphismProfile β a t) ∧ g.IsLogGridStepProfile (singleAutomorphismProfile β a t) ∧ ∀ m μ, singleAutomorphismProfile β a t m μ ≤ 1 := by
  unfold singleAutomorphismProfile
  split
  · simp_all
  exact ⟨bounded_decreasing_digit_profile_zero n, by simp [IsScaledIntegral.IsLogGridStepProfile], by simp⟩

end ShiftedProfileShear

open Fintype in
/-- The intermediate moduli transfer the shifted box estimate to the enlarged scale. -/
theorem shifted_box_bound_of_scale_transfer (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hS : HasLocalShearPlaceInvariance L) :
    ∃ cS : ℕ, ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (indexedStep : L ≃ₐ[ℚ] L) {σ : Type} [Fintype σ]
    [DecidableEq σ] (S : σ → StepBoxUnion g) (hi : σ → ℝ) (q : σ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.HasApproximateProjectivePair sc indexedStep (q α) (S α).prefixAggregate) (p : LiftedFiltration L) (s : σ → ℝ)
    (ST : StepTruncationTransferData w sc g indexedStep S hi q J p s cS),
    (∀ α, (S α).BoundedLevel (hi α)) → (∀ α i, (S α).f i ≤ sc.n) → ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    (card σ : ℝ) ≤ sc.T → (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (π : 𝓞 L), p.1.ι π = 0 → π ≠ 0 → NumberField.house (π : L) ≤ sc.T →
      NumberField.house ((π : L)⁻¹) ≤ sc.T →
    ∀ (U : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (ST.intermModulus α)) (tripleDifferenceQuotient : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (ST.D α * ST.h ^ 2)),
      IsLocallyUniform (fun ω α ↦ (U α ω, tripleDifferenceQuotient α ω)) →
      dist ((w.toPlaceEmbedding p).centeredFiltrationLift (w.weightedProjectiveBox ST.unshiftedLiftPair (fun α ↦ (s α).toNNReal) U ⊞₂
          w.weightedProjectiveBox ST.shiftedLiftPair (fun α ↦ (s α).toNNReal) tripleDifferenceQuotient))
        ((w.toPlaceEmbedding p).centeredFiltrationLift (w.weightedProjectiveBox ST.unshiftedLiftPair (fun α ↦ (s α).toNNReal)
            (fun α ↦ w.translateBasisVariable indexedStep (U α) fun o ↦ -(π * w.liftBasisVariable indexedStep (tripleDifferenceQuotient α) o)) ⊞₂
          w.weightedProjectiveBox ST.shiftedLiftPair (fun α ↦ (s α).toNNReal) tripleDifferenceQuotient)) ≤
        card σ * g.β / sc.T ^ 3 := open Real Fintype Finset Equiv DigitProbabilityLemmas ShiftedProfileShear
    ShuktaAnalyticData ShiftedStepProfiles NumberField in by
  apply hS.imp
  intro c transfer w d g t σ _ _ S hi q _ J p s ST hb hf hP hcard hs z hz _ hh _ U Y hU
  obtain ⟨-, hn, -, -, hT⟩ := ST.cubedScale_params_eq
  have W := ST.cubedScale_admissible
  have h1 : 1 ≤ d.T := by linarith [d.hundred_le_scale]
  have h3 : d.T ≤ ST.sc'.T := hT ▸ TwoStageScaleEstimates.card_mul_le_cubic_budget d.hundred_le_scale
  have hβ := g.base_scale_pos
  have hd := w.card_basis_index_le_field_constant
  have hd1 : (1 : ℝ) ≤ card w.D := Nat.one_le_cast.2 w.one_le_card_basis_index
  have hc2 : w.fieldConstant ^ 2 ≤ d.T := le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by linarith)
    (by rw [← pow_mul]
        exact W.2.2.2.trans $ hT.trans_le $ pow_le_pow_right₀ h1 $ by norm_num)
  have hcD : (card w.D : ℝ) ≤ d.T := by nlinarith
  have h0 := NumberField.house_nonneg (z : L)
  let A' (A : Finset σ) α := if α ∈ A then w.translateBasisVariable t (U α) (fun o ↦ -(z * w.liftBasisVariable t (Y α) o)) else U α
  let sc := ST.sc'
  let M := ST.intermModulus
  let Q i := ST.D i * ST.h ^ 2
  let C A := selectShiftedCoordinate w t z A U Y
  have nonzero : ∀ k, NeZero (shiftedStepIndex M Q k) := Sum.rec ST.neZero_intermModulus ST.neZero_coarse_mul_h_sq
  let V A (k : σ ⊕ σ) := k.elim (fun α ↦ w.liftBasisVariable 1 (A' A α)) fun α ↦ w.liftBasisVariable 1 (Y α)
  have decode A k : V A k = w.liftBasisVariable 1 (C A k) := by cases k <;> rfl
  let F A (k : σ ⊕ σ) := k.elim (fun α ↦ (s α / (g.β * sc.T)).toNNReal • (ST.unshiftedLiftPair α).Y (A' A α))
    fun α ↦ (s α / (g.β * sc.T)).toNNReal • (ST.shiftedLiftPair α).Y (Y α)
  have hpair A : IsLocallyUniform (fun ω α ↦ (A' A α ω, Y α ω)) := by
    let B := w.binaryFormBasisPolynomial t
    convert locally_uniform_comp_equiv hU (piCongrRight fun α ↦ if α ∈ A then (Equiv.prodComm _ _).trans
      ((Equiv.prodShear (Equiv.refl _) fun y ↦ Equiv.addRight $ reduceBasisCoords B _ $ -(z * liftModularBasisVector B y)).trans $ Equiv.prodComm _ _)
      else Equiv.refl _) using 2 with ω
    funext α
    by_cases hα : α ∈ A <;> simp [A', hα] <;> rfl
  have hsl A α := locally_uniform_pair_iff.1 $ (locally_uniform_pi_iff.1 $ hpair A).1 α
  have residues A : ∀ P ∈ sc.ω.S, ∃ E, w.IsApproximateGaloisResidueFamily P sc.n (sc.τ / 4) E (V A) :=
    step_bound_of_rescaled_profile ST (A' A) Y $ hpair A
  have sizeBound : (card w.D : ℝ) * (2 * card σ) ≤ sc.T := by
    rw [show sc.T = d.T ^ 3 from hT, pow_succ']
    gcongr
    nlinarith only [hcard, d.hundred_le_scale]
  have hs i : s i = 0 ∨ g.β / sc.T ≤ s i ∧ s i ≤ g.β * sc.T :=
    (hs i).imp_right fun h ↦ ⟨(div_le_div_of_nonneg_left hβ.le (by linarith) h3).trans h.1,
      h.2.trans $ mul_le_mul_of_nonneg_left h3 hβ.le⟩
  have hf : ∀ i k, (S i).f k ≤ sc.n := hn ▸ hf
  have scaleOne := h1.trans h3
  have scalePos := one_pos.trans_le scaleOne
  have widthPos : 0 < g.β * sc.T := mul_pos hβ scalePos
  have sBounds i : 0 ≤ s i ∧ s i ≤ g.β * sc.T :=
    (hs i).elim (fun h ↦ ⟨h.ge, h.le.trans widthPos.le⟩) fun h ↦ ⟨(div_pos hβ scalePos).le.trans h.1, h.2⟩
  have uniform A : ∀ k, IsLocallyUniform (C A k) := by
    rintro (i | i)
    · exact (hsl A i).1
    exact (hsl A i).2.1
  have hx A := ST.combined_shifted_lifts_approx (A' A) Y (fun i ↦ (hsl A i).1) $ fun i ↦ (hsl A i).2.1
  -- Recover the common profile from the lift at the empty set.
  have profiles := shifted_box_pairing_le_of_uniform sc.n g t
    (a := (fun {a} (_ : w.HasCenteredDigitBoxLift sc (singleAutomorphismProfile t a) _ _) ↦ a) $ hx ∅) (by
      rintro (i | i) <;>
        exact shiftedStepBoxProfile_admissible _ _ _ _ _ (hf i) (sBounds i).1 (sBounds i).2 _)
  have bound i := le_trans (single_le_sum (by intros
                                              positivity) $ mem_univ i) ST.sum_log_moduli_le_cubedT
  have logM i := le_of_add_le_of_nonneg_left (bound i) $ by positivity
  have logQ i := le_of_add_le_of_nonneg_right (bound i) $ by positivity

  let x A := finsetBoxFold univ $ F A
  let f A := (w.toPlaceEmbedding p).centeredFiltrationLift ((g.β * sc.T).toNNReal • x A)
  have key : dist (f ∅) (f univ) ≤ card σ * (g.β / sc.T) := by
    -- Add one sheared coordinate at a time.
    rw [← card_univ]
    refine' univ.induction_on (by simp) _
    · intro i A hi ih
      have loc B := w.local_lift_modular_basis_variable 1 (uniform B $ .inl i).1
      simp [hi, add_mul]
      refine' le_trans (dist_triangle ..) $ add_le_add ih _
      rcases scale_product_ne_zero_of_pos sc g W.1.2.2.1 sc.cast_levels_le_scaleT
        p.1.P _ _ (hb i) (hf i) _ (hs i) with ⟨lo, up, hl, hlu, hu, hw, diffBounds⟩
      let e := shiftedProfilePiece i
      have lift B := select_shifted_coordinate_eq_off_insert w sc e (fun k ↦ (profiles k).1) $ hx B
      -- The split at i gives the two labels and their joint uniformity.
      refine' transfer w sc g W _ Unit _ _ _ _
        ⟨(), t, by
          rw [card_congr e]
          simpa [two_mul] using sizeBound,
        _, fun k ↦ (profiles $ Prod.map e id k).1, fun _ ↦ (profiles _).2.1, fun _ ↦ (profiles _).2.2, _,
        le_mul_of_one_le_right hβ.le scaleOne, mul_le_mul_of_nonneg_left (le_self_pow₀ scaleOne $ by decide) hβ.le,
        by
          simp [singleAutomorphismProfile]
          exact shiftedStepBoxProfile_interlace_bounds _ _ _ _ _ (sBounds i).1 widthPos,
        by
          simp [singleAutomorphismProfile]
          exact fun m r h ↦ (diffBounds m r h).2,
        fun _ h ↦ by simp [singleAutomorphismProfile, h],
        _, _, _, by
          apply le_exp_of_log_le
          rw [Fintype.card_pi, Nat.cast_prod, log_prod (by intros
                                                           positivity)]
          refine' le_trans (sum_le_sum_of_injOn _ Subtype.val_injective.injOn
            (subset_univ _) _ (by intros
                                  positivity)) ST.sum_log_moduli_le_cubedT
          simp [w.card_modular_basis_coordinates, log_mul, log_pow, NeZero.ne],
        by
          apply le_exp_of_log_le
          simpa using logQ i,
        locally_uniform_comp_equiv hU
          (trans (piSplitAt i _) $ trans (prodAssoc ..) $ prodCongrRight fun _ ↦ prodComm ..),
        _, fun k ↦ uniform A $ e $ some k, by
          rintro ⟨k | k, h, h'⟩ o o' he <;>
            rcases Prod.mk.inj (congrFun he ⟨k, by simp at h h'
                                                   assumption⟩) with ⟨hu, hy⟩
          · simp [e, shiftedProfilePiece, C, selectShiftedCoordinate, shiftedStepIndex, ite_apply,
              translateBasisVariable, liftBasisVariable, hu, hy]
          simpa,
        fun _ _ _ ↦ id, by
          intro k
          rcases e (some k) with l | l
          · exact ⟨le_trans (ST.cubedScale_pow_le_coarse l)
              (le_of_mul_le_of_one_le (ST.coarse_mul_pow_le_interm l) (by positivity) $ one_le_pow₀ scaleOne), logM l⟩
          exact ⟨ST.cubedScale_pow_le_coarse l, logQ l⟩,
        by
          classical
          intro P hp
          rcases residues A P hp with ⟨E, u, v⟩
          exact ⟨_, by
            convert! IsLocallyUniform.of_reindexing (E := E) (by convert u)
              ((e.injective.comp $ Option.some_injective _).prodMap Function.injective_id),
            fun k ↦ decode A _ ▸ v _⟩,
        ST.coarse_mul_pow_le_interm i, logM i⟩ p (hP.trans h3) lo up hl hlu hu hw _ 0 (t⁻¹ • -z) _ _ _ _
        _ _ (loc A) (loc $ insert i A) ..
      · intro m r h
        simp [singleAutomorphismProfile] at h
        exact (diffBounds m r h).1
      · simp
      · simpa
      · simpa [house] using scalePos.le
      · refine' le_trans (log_le_sub_one_of_pos (by unfold house
                                                    positivity)) _
        simpa [house] using le_trans ((pi_norm_le_iff_of_nonempty _).2 fun φ ↦ norm_embedding_le_house z.1 (φ.comp (t⁻¹ : L ≃ₐ[ℚ] L)) : house ((t⁻¹ • z : 𝓞 L) : L) ≤ house (z : L)) $ hh.trans h3
      · simp [C, selectShiftedCoordinate, hi, uniformEventProb, shiftedStepIndex]
        linarith [sc.mismatch_tolerance_pos]
      · have shearBound i : 4 * (card w.D : ℝ) * w.fieldConstant ^ 3 * house (z : L) * (Q i : ℝ) ≤ sc.τ * M i := by
          refine le_trans ?_ $ ST.four_cube_mul_coarse_le_tau i
          have h4 := pow_le_pow_left₀ (sq_nonneg _) hc2 2
          have hc0 := zero_le_one.trans $ hd1.trans hd
          apply mul_le_mul_of_nonneg_right _ $ by positivity
          calc
            _ ≤ 4 * w.fieldConstant * w.fieldConstant ^ 3 * d.T := by gcongr
            _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right h4 $ zero_le_one.trans h1]
        simpa [C, selectShiftedCoordinate] using!
          loc_sheared_basis_lift w t ((locally_uniform_pi_iff.1 hU).1 i) z $ shearBound i
      -- Away from the inserted coordinate both lifts use the same decoder.
      all_goals
        convert! lift _ using 1
        ext (_ | ⟨⟨k | k, h, _⟩⟩ | u) <;>
          simp [e, shiftedProfilePiece, A', C, selectShiftedCoordinate, shiftedStepIndex]
      all_goals simp_all only [ne_eq, Sum.inl.injEq, false_or]
  have : w.W.IsDense := w.toNumberFieldLocalShuktaData.toExt.extended_filtered_system_is_dense
  have hsplit A : (g.β * sc.T).toNNReal • finsetBoxFold Finset.univ (F A) =
      w.weightedProjectiveBox ST.unshiftedLiftPair (fun α => (s α).toNNReal) (A' A) ⊞₂ w.weightedProjectiveBox ST.shiftedLiftPair (fun α => (s α).toNNReal) Y := by
    obtain ⟨K, hK, hmem, -⟩ := exists_flat_cone_of_indep_family (W := w.W)
      (jointly_indep_sum_of_pairs (Z := A' A) (Z' := Y) (locally_uniform_pi_iff.1 $ hpair A).2 fun α => (hsl A α).2.2) (x := F A) fun k => by
      rcases k with i | i
      · exact (isBoxSubcone_replicationBound_fixed (h := w.toNumberFieldLocalShuktaData) $ A' A i).smul _ _
          ⟨(ST.unshiftedLiftPair i).replication_bound _ (hsl A i).1, (ST.unshiftedLiftPair i).fix _ (hsl A i).1⟩
      · exact (isBoxSubcone_replicationBound_fixed (h := w.toNumberFieldLocalShuktaData) $ Y i).smul _ _
          ⟨(ST.shiftedLiftPair i).replication_bound _ (hsl A i).2.1, (ST.shiftedLiftPair i).fix _ (hsl A i).2.1⟩
    rw [step_box_bounds_of_admissible hK hmem, smul_box_distrib, smul_box_fold_finset, smul_box_fold_finset]
    simp only [F, ShuktaAnalyticData.weightedProjectiveBox, Sum.elim_inl, Sum.elim_inr, smul_smul, ← Real.toNNReal_mul widthPos.le, mul_div_cancel₀ _ widthPos.ne']
  unfold f x at key
  rw [hsplit, hsplit] at key
  simp only [A', Finset.notMem_empty, Finset.mem_univ, ↓reduceIte] at key
  rw [← mul_div_assoc, show sc.T = d.T ^ 3 from hT] at key
  exact key

section

variable (w : ShuktaAnalyticData L) {sc : DigitApproximationScales} {β : L ≃ₐ[ℚ] L}

private theorem tau_le_hundredth (sc : DigitApproximationScales) : sc.τ ≤ 1 / 100 := by
  have hT := sc.hundred_le_scale
  have h := div_le_self sc.entropy_drop_pos.le $ by linarith
  have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.entropy_drop_pos.le $ by linarith
  linarith [sc.mismatch_le_error_ratio_pow, sc.errorParam_le_one_div_hundred, pow_le_of_le_one h0 (by linarith [sc.errorParam_le_one_div_hundred]) (by norm_num : 4 ≠ 0)]

open Real in
set_option maxHeartbeats 800000 in
/-- A uniform primewise estimate gives the comparison for the rational box approximation. -/
private theorem ShuktaAnalyticData.rational_box_comparison_of_prime_bounds {q intermModulus} [NeZero q] [NeZero intermModulus] {b a} (J : w.HasApproximateProjectivePair sc β q b)
    (hc : w.fieldConstant ≤ sc.T) (unshiftedLiftPair : w.HasApproximateProjectivePair sc β intermModulus a) {Z X : DigitSampleSpace → modularBasisCoordinates w.D q} {U₀}
    (hZU : IsLocallyUniform (commonRefinement Z U₀)) (hX : IsLocallyUniform X) {τ₀} (hMismatchToleranceNonneg : τ₀ ≤ 1 / 4)
    (hAdditiveInputMismatchLe : uniformEventProb (fun o ↦ w.liftBasisVariable β X o ≠ w.liftBasisVariable β Z o + w.liftBasisVariable β U₀ o) ≤ τ₀) :
    logProfilePairing sc.n b a - 1000 * √sc.T * (sc.e + fanoBound (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      conePairing (J.Y X) (unshiftedLiftPair.Y U₀ ⊞₂ kernelPartitionFiltration w.W Z) := by
  obtain ⟨hZ, hU, hI⟩ := locally_uniform_pair_iff.1 hZU
  have integerNodeProjectiveConv := hZ.1
  have hω := J.prime_support_in_coordinates
  have he := sc.entropy_drop_pos
  have hT := sc.hundred_le_scale
  have hTopPowFourLeG := sc.scale_le_size_bound
  have he1 := sc.errorParam_le_one_div_hundred
  have hInitialMismatchNonneg := (DigitProbability.uniform_event_prob_nonneg _).trans hAdditiveInputMismatchLe
  set sqrtTime := √sc.T
  have hScaleComparisonBound : 10 ≤ sqrtTime := le_sqrt_of_sq_le $ by linarith
  set φ := fanoBound (2 * τ₀ + 2 * sc.τ) sc.T
  have hφ : 0 ≤ φ := sqrt_nonneg _
  set x := J.Y X
  set z := unshiftedLiftPair.Y U₀ ⊞₂ kernelPartitionFiltration w.W Z
  have hx2 := J.radial_norm_le_support_radius w hX
  have hSecondConstraint := unshiftedLiftPair.radial_norm_le_support_radius w hU
  have hFirstEntropyBound : H Z ≤ sc.T := by
    rw [IsLocallyUniform.H hZ, w.card_modular_basis_coordinates, Nat.cast_pow, log_pow]
    exact J.log_modulus_le_budget
  have hf : radialNorm (kernelPartitionFiltration w.W Z) ≤ sqrtTime := by
    exact le_sqrt_of_sq_le $ (norm_sq_partitionFiltration integerNodeProjectiveConv).trans_le hFirstEntropyBound
  have hz3 : radialNorm z ≤ 3 * sqrtTime := by
    exact (IsGridStep.projection_comparison_le _ _).trans $ by linarith
  obtain ⟨hr, hRatioBoundForNormalizer, hGrowthLeRatioSq, hLogGrowthCutoffLe, -, hδ, hScaleLowerBound⟩ := approximation_ratio_bounds (by linarith : 100 ≤ sc.G) he he1
  have hHG : H Z ≤ sc.G ^ 2 := by nlinarith
  have hGrowthLeRatioDivHundred : sc.G ≤ sc.G / sc.e / 100 := by
    rw [le_div_iff₀ $ by norm_num, le_div_iff₀ he]
    nlinarith
  have hAnalyticConstantBound : w.fieldConstant ≤ sc.G / sc.e / 100 := by linarith
  have hUniformConstantNonneg := le_trans (Nat.cast_nonneg _) w.card_basis_index_le_field_constant
  have hApproximationBudgetLe : w.fieldConstant * (sc.G + 1) ≤ (sc.G / sc.e) ^ 2 := by
    nlinarith only [mul_le_mul hAnalyticConstantBound (by linarith : sc.G + 1 ≤ sc.G / sc.e / 100 + 1) (by linarith) $ by linarith, hr]
  have hWitnessProperty : w.fieldConstant ≤ (sc.G / sc.e) ^ 2 := by linarith
  obtain ⟨noisePartitionApprox, hyf, hyd, hNoiseApproxGoodPrimeBound⟩ := exists_rational_partition_approx w integerNodeProjectiveConv (σ := sc.G) (δ := sc.e) (by linarith) he
    (by linarith) hHG
  obtain ⟨baseFiltrationApprox, hya, hda⟩ := unshiftedLiftPair.approx U₀ hU
  have hΛ : ((sc.G / sc.e) ^ 2) ^ 10 ≤ sc.ω.Λ := by rw [← pow_mul]
                                                    exact sc.weight_normalizer_ge_error_ratio
  obtain ⟨wz, hwz, hRationalBoxApproxDistLe, hProjectionGoodPrimeEstimate⟩ := exists_rational_box_approx w sc.ω hω (S := (sc.G / sc.e) ^ 2) (δ := sc.e) hScaleLowerBound hWitnessProperty
    hδ (by linarith) hGrowthLeRatioSq hLogGrowthCutoffLe hGrowthLeRatioSq hApproximationBudgetLe hΛ hya hyf
  have hApproxBoxDistLeThreeError : dist wz z ≤ 3 * sc.e := by
    have h := ConeCalculus.dist_box_le_sum_dist baseFiltrationApprox noisePartitionApprox (unshiftedLiftPair.Y U₀) $ kernelPartitionFiltration w.W Z
    linarith [dist_triangle wz (baseFiltrationApprox ⊞₂ noisePartitionApprox) z]
  set ρ := sc.e * radialNorm z + (7 * sc.e + 4 * φ) * (radialNorm x + sc.e)
  set Q := radialNorm x ^ 2 + radialNorm z ^ 2 - 2 * logProfilePairing sc.n b a + 2 * ρ with hSquaredDistBudgetDef
  have hN := ((J.names X hX).exceptional_bound_of_comparison _ $ unshiftedLiftPair.names U₀ hU).exceptional_bound_of_comparison _ hProjectionGoodPrimeEstimate
  have hN2 : sc.ω.HasSmallExceptionalPrimeWeight (sc.e + sc.e + sc.e) fun P ↦ dist (w.reducedSubspaceHom P x) (w.reducedSubspaceHom P z) ^ 2 ≤ Q :=
    by
      refine hN.mono _ le_rfl ?_
      rintro P hP ⟨⟨h1, h2⟩, h3, -⟩
      have h4 := hNoiseApproxGoodPrimeBound P $ hω hP
      have hSp := hω hP
      have h7 := sc.ω.seven_le_supported_prime P hP
      obtain ⟨hlo, hY⟩ := sc.has_bounded_filtration_support P hP
      have hτ := sc.mismatch_tolerance_pos
      have hrd a := w.prime_power_residue_eq_tower_hom hSp sc.n a
      obtain ⟨F, hF⟩ := J.exists_approx_residue_pattern w hX P hP
      have hFu := hF.mono (by linarith : sc.τ / 10 ≤ sc.τ)
      obtain ⟨j, hj⟩ := w.exists_basis_residue_is_unit hSp β sc.n
      have hτ1 := tau_le_hundredth sc
      have hM : (0 : ℝ) < intermModulus := by exact_mod_cast NeZero.pos intermModulus
      have hPU := (unshiftedLiftPair.prime_pow_div_le hP).trans (by linarith : sc.τ / 10 ≤ sc.τ)
      obtain ⟨B, hBl, hBi, hBe⟩ := exists_residue_shift_of_indep (w.binaryFormBasisPolynomial β) (w.primePowerResidueHom P hSp sc.n)
        ⟨j, by simp_all⟩ hU hZ.1 hI.symm (by
          exact_mod_cast (div_le_one hM).1 $ hPU.trans $ hτ1.trans $ by norm_num)
      have hBu : w.IsApproximateUniformReduction P sc.n sc.τ B (w.liftBasisVariable β U₀) := ⟨hBl, by simp [hrd]
                                                                                                      exact hBe.trans hPU⟩
      let κ (c : modularBasisCoordinates w.D q) := w.readIndexedCoordinate P sc.n $ liftModularBasisVector (w.binaryFormBasisPolynomial β) c
      have hlog : log (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.T := by
        push_cast
        rw [log_pow]
        exact le_trans (by gcongr) sc.depth_mul_log_endpoint_le
      have hFano := entropy_le_fano_of_local_mismatch (DigitProbability.loc_map_pair (DigitProbability.loc_map_pair hBu.1.1 hZ.1 fun u z ↦ u + κ z) hFu.1.1 fun u v ↦ u - v)
        ((DigitFiltrationStabilizerProjection.eventProb_le_add_of_covered hBu.2
          (hFu.add_error_of_prob_ne_le hAdditiveInputMismatchLe).2 $ by grind).trans $ by linarith) hInitialMismatchNonneg hMismatchToleranceNonneg hτ.le hτ1 hlog
      let D := w.toRationalShuktaData.specialFiberDigitFiltration P sc.n
      set d : (w.A.res P).M.F := D b F
      set K := kernelPartitionFiltration (w.A.res P) Z
      set c : (w.A.res P).M.F := D a F ⊞₂ K
      set e : (w.A.res P).M.F := D a B
      have hSub : dist (e ⊞₂ K) c ≤ 4 * φ := (w.toRationalShuktaData.dist_special_fiber_shear_le_entropy P h7 unshiftedLiftPair.prefixAggregate
        unshiftedLiftPair.le_one hZ.1 κ hBu.1 hBi hFu.1 (DigitFiltrationStabilizerProjection.shift hBu.1 hBi fun ω ω' h => by simp_all).1).trans $ by linarith
      have hG : logProfilePairing sc.n b a ≤ conePairing d c :=
        w.toRationalShuktaData.special_fiber_shear_pairing_bound P h7 (by simp_all) unshiftedLiftPair.prefixAggregate J.prefixAggregate unshiftedLiftPair.supp J.supp hFu.1 hZ.1
      set u := w.reducedSubspaceHom P x
      set v := w.reducedSubspaceHom P z
      set r := w.reducedSubspaceHom P baseFiltrationApprox
      have hu := h1 F hFu
      have hv : dist v c ≤ 7 * sc.e + 4 * φ := by
        linarith! [(w.dist_reduced_subspace_hom_le P _ _).trans $ (dist_comm _ _).trans_le hApproxBoxDistLeThreeError, (w.dist_reduced_subspace_hom_le P _ _).trans hda, h2 B hBu,
          ConeCalculus.dist_box_le_sum_dist r (w.reducedSubspaceHom P noisePartitionApprox) e K, dist_triangle r (w.reducedSubspaceHom P $ unshiftedLiftPair.Y U₀) e,
          dist_triangle4 v (w.reducedSubspaceHom P wz) (r ⊞₂ w.reducedSubspaceHom P noisePartitionApprox) $ e ⊞₂ K, dist_triangle v (e ⊞₂ K) c]
      have hun := (w.reduced_subspace_hom_mean_norm hSp x).2
      have hvn := (w.reduced_subspace_hom_mean_norm hSp z).2
      have hd : radialNorm d ≤ radialNorm x + sc.e :=
        ((dist_triangle_left d 0 _).trans $ add_le_add hu hun.le).trans_eq $ add_comm _ _
      rw [dist_sq_eq_norm_sq_sub_pairing, hun, hvn]
      have a1 := cone_pairing_sub_le_norm_mul_dist d u v
      have a2 := (abs_le.1 $ abs_pairing_sub_le_norm_mul_dist d c v).2
      rw [dist_comm, hvn] at a1
      rw [dist_comm] at a2
      unfold Q ρ
      linarith! only [a1, a2, hG, mul_le_mul_of_nonneg_right hu $ radial_norm_nonneg z,
        mul_le_mul hd hv dist_nonneg $ add_nonneg (radial_norm_nonneg x) he.le]
  have hWeightNonnegative : 0 ≤ Q := by
    obtain ⟨P, hP, hPQ⟩ := hN2.exists _ $ by linarith
    exact (sq_nonneg _).trans hPQ
  set r := sc.G / sc.e
  have hr0 : 0 < r := by linarith
  have h1r : 1 ≤ r := by linarith
  set logGrowthCutoff := 20 * sc.G * (1 + log (sc.G / sc.e)) with hLogGrowthCutoffDef
  have hS' : sc.G + logGrowthCutoff + sc.e + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hB : sc.G + w.fieldConstant * (sc.G + 1) +
      10 * w.fieldConstant * (sc.G + logGrowthCutoff + 1) * log (r ^ 2) ≤ 100 * r ^ 6 := by
    have hg : sc.G ≤ r := by linarith
    have hc' : w.fieldConstant ≤ r := by linarith
    have hl := log_le_sub_one_of_pos (by positivity : 0 < r ^ 2)
    have hl0 := log_nonneg (one_le_pow₀ (n := 2) h1r)
    have : 0 ≤ logGrowthCutoff := by bound
    calc
      _ ≤ r ^ 6 + r ^ 6 + 10 * r * (3 * r ^ 2) * (r ^ 2) := by
        have hp := pow_le_pow_right₀ h1r (by decide : 2 ≤ 6)
        have : sc.G + logGrowthCutoff + 1 ≤ 3 * r ^ 2 := by linarith
        gcongr <;> linarith
      _ ≤ _ := by linarith [pow_le_pow_right₀ h1r (by decide : 5 ≤ 6), pow_nonneg hr0.le 5]
  have hd := w.dist_le_of_reducedSubspace_dist_le sc (J.approx X hX) ⟨wz, hwz, hApproxBoxDistLeThreeError⟩ hω hc
    (by linarith) (hN2.mono _ le_rfl fun _ _ h ↦ le_sqrt_of_sq_le h) (.inr hS') (.inr hB)
  have hdist : dist x z ≤ 5 * sqrtTime :=
    (dist_triangle_right x z 0).trans (by change radialNorm x + radialNorm z ≤ _; linarith)
  have hSq : dist x z ^ 2 ≤ Q + 170 * (sc.e * sqrtTime) := by
    nlinarith only [sq_sqrt hWeightNonnegative, mul_le_mul_of_nonneg_right hd (dist_nonneg (x := x) (y := z)),
      mul_le_mul_of_nonneg_left hdist he.le, sq_nonneg $ dist x z - √Q]
  have hρ : ρ ≤ (24 * sc.e + 12 * φ) * sqrtTime := calc
    _ ≤ sc.e * (3 * sqrtTime) + (7 * sc.e + 4 * φ) * (3 * sqrtTime) := by
      dsimp only [ρ]
      gcongr <;> linarith
    _ = _ := by ring
  unfold conePairing
  nlinarith only [hSquaredDistBudgetDef, hSq, hρ, mul_nonneg he.le $ sqrt_nonneg sc.T,
    mul_nonneg hφ $ sqrt_nonneg sc.T]
end

section

variable (w : ShuktaAnalyticData L)

/-- The mismatch bound controls the energy of the shifted profile. -/
theorem shift_energy_le_of_mismatch {sc : DigitApproximationScales} {β : L ≃ₐ[ℚ] L} {q intermModulus : ℕ} [NeZero q] [NeZero intermModulus] {b a : ℕ → ℝ → ℝ≥0}
    (J : w.HasApproximateProjectivePair sc β q b) (hc : w.fieldConstant ≤ sc.T) (unshiftedLiftPair : w.HasApproximateProjectivePair sc β intermModulus a) (s : ℝ≥0) {Z X : DigitSampleSpace → modularBasisCoordinates w.D q}
    {U₀ : DigitSampleSpace → modularBasisCoordinates w.D intermModulus} (hZU : IsLocallyUniform (commonRefinement Z U₀)) (hX : IsLocallyUniform X) {τ₀ : ℝ} (hMismatchToleranceNonneg : τ₀ ≤ 1 / 4)
    (hAdditiveInputMismatchLe : uniformEventProb (fun o ↦ w.liftBasisVariable β X o ≠ w.liftBasisVariable β Z o + w.liftBasisVariable β U₀ o) ≤ τ₀) :
    s * logProfilePairing sc.n b a - 10000 * s * √sc.T * (sc.e + fanoBound (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      conePairing (J.Y X) (s • unshiftedLiftPair.Y U₀ ⊞₂ s • kernelPartitionFiltration w.W Z) := by
  rw [← ConeCalculus.smul_box_distrib, ConeCalculus.cone_pairing_smul_right]
  have hφ : 0 ≤ fanoBound (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  linarith [mul_le_mul_of_nonneg_left (w.rational_box_comparison_of_prime_bounds J hc unshiftedLiftPair hZU hX hMismatchToleranceNonneg hAdditiveInputMismatchLe) s.coe_nonneg,
    mul_nonneg (mul_nonneg s.coe_nonneg $ Real.sqrt_nonneg sc.T) $ add_nonneg sc.entropy_drop_pos.le hφ]
open Shukta.MetricCone

theorem ShuktaAnalyticData.HasNearbyRationalFiltration.smul {x : w.W.M.F} {R B e : ℝ} (h : w.HasNearbyRationalFiltration x R B e) (c : ℝ≥0) :
    w.HasNearbyRationalFiltration (c • x) (c * R) (c * B) (c * e) := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨c • y, hy.smul c, by rw [dist_scale_cone_points]
                              gcongr⟩

/-- The scaled comparison and its error bound control the pairing. -/
theorem pairing_bound_of_scaled_comparison {x : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hn : radialNorm (w.W.F x) ≤ N) : w.HasNearbyRationalFiltration (w.W.F x) (10 * N ^ 2 / e) (w.fieldConstant * (N + 1)) e := by
  set z := w.W.F x
  have hm : totalValuation (w.W.M.Sub Unit) = 1 := w.W.mass
  have hδ : (0 : ℝ) < e / 4 := by positivity
  set a : ℝ≥0 := ⟨7 * N ^ 2 / e, by positivity⟩
  have ha : (a : ℝ) = 7 * N ^ 2 / e := rfl
  set u := (z.discretizeLevels (e / 4) 0 hδ).truncateRange a
  obtain ⟨hfin, hD⟩ := w.uniform_field_degree_estimates.discretized_realization_degree_bound x (e / 4) 0 hδ a hx
  have hl := (ValuedFiltration.lipschitzWith_truncate_range a).dist_le_mul (z.discretizeLevels (e / 4) 0 hδ) z
  have hr := ValuedFiltration.dist_discretize_le_grid_mul_sqrt_val hδ (θ := 0) z
  rw [hm, Real.sqrt_one, mul_one, dist_comm] at hr
  simp at hl
  have hc := (realization_has_gaussian_moment_bounds (W := w.W) hx).opposite_truncation_dist_eq hn
    (by rw [← NNReal.coe_pos, ha]
        positivity : (0 : ℝ≥0) < a) (k := 2) $ by norm_num
  rw [show (a : ℝ) ^ 2 * (2 * (2 : ℕ) * N ^ 2 / (a : ℝ) ^ 2) ^ 2 = (4 * e / 7) ^ 2 by rw [ha]
                                                                                      field_simp
                                                                                      ring] at hc
  have h2 : dist z (z.truncateRange a) ≤ 4 * e / 7 := by nlinarith
  have h3 := dist_triangle u (z.truncateRange a) z
  rw [dist_comm (z.truncateRange a) z] at h3
  obtain ⟨hc1, hc2⟩ := centered_dist_le_dist hm u (w.W.realization_mean_zero_and_norm hx).1
  refine ⟨u.centerBySlopeMoment, (Ext.IsRat.centerBySlopeMoment hfin $ truncate_has_bounded_slope_range a _).mono ?_ ?_, by linarith⟩
  · linarith [show 7 * N ^ 2 / e + 3 * N ^ 2 / e = 10 * N ^ 2 / e by ring, show e ≤ 3 * N ^ 2 / e by rw [le_div_iff₀ he]
                                                                                                     nlinarith]
  · exact hD.trans $ mul_le_mul_of_nonneg_left (by linarith) $ le_trans (by positivity) $ ShuktaAnalyticData.card_basis_index_le_field_constant w

theorem scaled_comparison_norm_le {Γ : Type} {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hH : H Z ≤ N ^ 2) : w.HasNearbyRationalFiltration (kernelPartitionFiltration w.W Z) (10 * N ^ 2 / e) (w.fieldConstant * (N + 1)) e := by
  have hn : radialNorm (kernelPartitionFiltration w.W Z) ≤ N := by
    nlinarith [norm_sq_partitionFiltration (W := w.W) integerNodeProjectiveConv]
  exact pairing_bound_of_scaled_comparison w (kernel_partition_admissible_of_local integerNodeProjectiveConv) hN he he1 hn

theorem dist_scaled_comparison_le_of_error (B : DigitBlock) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hn : radialNorm (B.negateInput w.W) ≤ N) :
    w.HasNearbyRationalFiltration (B.negateInput w.W) (10 * N ^ 2 / e) (w.fieldConstant * (N + 1)) e := by
  have h := _root_.dist_smul B.g (w.W.F $ IndexedPartitionFiltration.negUnitStepFiltration ⊤ B.I) 0
  rw [digit_smul_zero] at h
  obtain ⟨y, hy, hd⟩ := pairing_bound_of_scaled_comparison w (digit_complement_input_admissible B.I) hN he he1 $ h.symm.trans_le hn
  exact ⟨B.g • y, ShuktaAnalyticData.IsRat.g w hy B.g, (_root_.dist_smul B.g y _).trans_le hd⟩

/-- The error bound gives a choice of scale for the lifted comparison. -/
theorem exists_scaled_lift_of_error_bound (p : LiftedFiltration L) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, DigitSampleSpace → Γ j} (integerNodeProjectiveConv : IsIndependentDigitFamily Z)
    (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : w.reduceFiltration p (spliceConfig w.W Z t) = spliceConfig (w.A.res p.1.P) Z t := by
  classical
  have h := fourier_convolution_restriction w.W ⟨2, two_ne_zero, by norm_num⟩ integerNodeProjectiveConv hL t
  have h' := fourier_convolution_restriction (w.A.res p.1.P) (by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset $ primeFieldAlgClosure p.1.P)
    exact ⟨a, by simp_all⟩) integerNodeProjectiveConv hL t t
  apply ConeCalculus.eq_of_norm_sq_sum_le_pairing
  rw [(NumberFieldLocalShuktaData.reduceFiltration_mean_eq w.toNumberFieldLocalShuktaData p _).2,
    ← cone_pairing_self, h, ← cone_pairing_self, h', ← two_mul]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ $ pairing_finset_box_fold _ _ _) zero_le_two
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj := h $ Pi.single j 1
  rw [spliceConfig_single_eq_smul, one_smul, Finset.sum_eq_single j] at hj
  · simp at hj
    have he : w.reduceFiltration p (kernelPartitionFiltration w.W $ Z j) = kernelPartitionFiltration (w.A.res p.1.P) (Z j) :=
      NumberFieldLocalShuktaData.reduce_realized_filtration w.toNumberFieldLocalShuktaData p _ $ kernel_partition_admissible_of_local $ hL j
    rw [cone_pairing_smul_right, ← he, mul_assoc, ← hj]
    exact mul_le_mul_of_nonneg_left (SubspaceReduction.reduceFiltration_norm_eq (w.res p) _ _) (t j).2
  all_goals simp +contextual
end

section

variable (w : ShuktaAnalyticData L) {sc : DigitApproximationScales}

theorem ShuktaAnalyticData.exists_approximate_projective_pair {x x' : w.W.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.HasNearbyRationalFiltration x R B e)
    (hx' : w.HasNearbyRationalFiltration x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : PrimeWeightDistribution) (hω : w.HasFiniteSupportBound ω) (h : ω.HasSmallExceptionalPrimeWeight ε fun P ↦ dist (w.reducedSubspaceHom P x) (w.reducedSubspaceHom P x') ≤ η)
    (hε : ε + (Fintype.card w.D : ℝ) * (B + B' + w.fieldConstant * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    (radialNorm x ^ 2 + radialNorm x' ^ 2 - (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2) / 2 ≤ conePairing x x' := by
  show _ ≤ (radialNorm x ^ 2 + radialNorm x' ^ 2 - dist x x' ^ 2) / 2
  linarith [pow_le_pow_left₀ dist_nonneg (w.dist_le_of_most_reductions_close hx hx' hδ hS hS' hK ω hω h hε) 2]

theorem ShuktaAnalyticData.HasApproximateProjectivePair.radial_norm_le_of_projective_pair {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.HasApproximateProjectivePair sc β q a) {X : DigitSampleSpace → modularBasisCoordinates w.D q} (hX : IsLocallyUniform X) {Γ : Type} {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) :
    sc.ω.HasSmallExceptionalPrimeWeight sc.e fun P ↦ dist (w.reducedSubspaceHom P (J.Y X)) (w.reducedSubspaceHom P (kernelPartitionFiltration w.W Z)) ≤
      sc.e + √((radialNorm (J.Y X) + sc.e) ^ 2 + H Z) := by
  refine (J.names X hX).mono _ le_rfl fun P hP hQ ↦ ?_
  have hSp := J.prime_support_in_coordinates hP
  obtain ⟨E, hE⟩ := J.exists_approx_residue_pattern w hX P hP
  set c : (w.A.res P).M.F := w.toRationalShuktaData.specialFiberDigitFiltration P sc.n a E
  have h1 := hQ E $ hE.mono $ by linarith [sc.mismatch_tolerance_pos]
  have : 0 ≤ conePairing c (kernelPartitionFiltration (w.A.res P) Z) := w.toRationalShuktaData.approx_projective_pair_of_prime_bounds P J.prefixAggregate hE.unitIntervalMeasure integerNodeProjectiveConv
  have hnc : radialNorm c ≤ radialNorm (J.Y X) + sc.e :=
    ((dist_triangle_left c 0 _).trans $ add_le_add h1 (w.reduced_subspace_hom_mean_norm hSp $ J.Y X).2.le).trans_eq $ add_comm _ _
  rw [w.reduced_subspace_hom_partition hSp integerNodeProjectiveConv]
  exact (dist_triangle _ c _).trans (add_le_add h1 (by
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_eq_norm_sq_sub_pairing]
    rw [norm_sq_partitionFiltration integerNodeProjectiveConv]
    nlinarith [radial_norm_nonneg c]))
end

section
open scoped ENNReal
open Shukta.MetricCone Shukta.DigitFiltrations.DigitProbabilityLemmas Shukta.DigitFiltrations.DigitProbability

theorem ShuktaAnalyticData.HasApproximateProjectivePair.projective_pair_dist_le_on_special_fiber (w : ShuktaAnalyticData L) {sc β q} [NeZero q]
    {a} (J : w.HasApproximateProjectivePair sc β q a) {X} (hX : IsLocallyUniform X) {P : Nat.Primes}
    (hP : P ∈ sc.ω.S)
    (hQ : ∀ E, w.IsApproximateUniformReduction P sc.n sc.τ E (w.liftBasisVariable β X) →
      dist (w.reducedSubspaceHom P (J.Y X)) (w.toRationalShuktaData.specialFiberDigitFiltration P sc.n a E) ≤ sc.e) :
    ∃ E, dist (w.reducedSubspaceHom P (J.Y X)) (w.toRationalShuktaData.specialFiberDigitFiltration P sc.n a E) ≤ sc.e ∧
      |conePairing (kernelPartitionFiltration (w.A.res P) X) (w.toRationalShuktaData.specialFiberDigitFiltration P sc.n a E) - logTotalValuation sc.n a| ≤
        (radialNorm (J.Y X) + sc.e) * (4 * sc.e / sc.T) := by
  have hSp := J.prime_support_in_coordinates hP
  have hT := sc.hundred_le_scale
  have he := sc.entropy_drop_pos
  have he1 := sc.error_le_scale_bound
  have hτ := sc.mismatch_le_error_ratio_pow
  have hW := (J.prime_pow_div_le hP).trans (by linarith [sc.mismatch_tolerance_pos] : sc.τ / 10 ≤ sc.τ)
  have hτ1 := tau_le_hundredth sc
  have hX' : IsLocallyUniform fun o (_ : Unit) ↦ X o := locally_uniform_comp_equiv hX (Equiv.funUnique Unit _).symm
  obtain ⟨Θ, _, _, _, E, Q, dec, hi, hR, hu, -, hp⟩ := exists_uniform_remainder_quotient_split w (β := β) (q := fun _ ↦ q) (n := sc.n) hX'
    (local_const_variable ()) (indep_const_of_local hX'.1) hSp fun _ ↦ by
      exact_mod_cast (div_le_one $ Nat.cast_pos.2 $ NeZero.pos q).1 $ hW.trans $ by linarith
  have hU := locally_uniform_comp_equiv hu $ Equiv.piUnique _
  have hdec := hp ()
  have hinj := hi ()
  let E := E ()
  let Q := Q ()
  let dec := dec ()
  have hc0 := hQ E ⟨locally_uniform_fst_of_pair hU, (uniform_event_prob_mono fun o h e ↦
    h $ by grind).trans $ hdec.trans hW⟩
  refine ⟨E, hc0, ?_⟩
  set c : (w.A.res P).M.F := w.toRationalShuktaData.specialFiberDigitFiltration P sc.n a E
  have h1 := w.toRationalShuktaData.reduced_prefix_pairing_of_indep P (sc.ω.seven_le_supported_prime P hP) J.prefixAggregate (locally_uniform_fst_of_pair hU) (locally_uniform_pair_iff.mp hU).2.2
  rw [log_modulus_bound_of_projective_cutoff w.explicit_digit_interval_criteria P J.prefixAggregate.1 J.supp (sc.has_bounded_filtration_support P hP).1, ← (partitionFiltration_eq_of_mutual_factor (fun _ _ h ↦ congrArg dec h) fun _ _ h ↦ hinj h)] at h1
  have habs := abs_pairing_sub_le_norm_mul_dist c (kernelPartitionFiltration (w.A.res P) X) (kernelPartitionFiltration (w.A.res P) fun o ↦ dec (E o, Q o))
  erw [cone_pairing_comm c, cone_pairing_comm c, h1] at habs
  have hd := dist_partitionFiltration2_le_two_fano (w.A.res P) hX.1 (hU.1.comp dec) hdec (T := sc.T)
    (by linarith) $ by simpa [w.card_modular_basis_coordinates, Real.log_pow] using J.log_modulus_le_budget
  have hnc : radialNorm c ≤ radialNorm (J.Y X) + sc.e :=
    ((dist_triangle_left c 0 _).trans $ add_le_add hc0 (w.reduced_subspace_hom_mean_norm hSp $ J.Y X).2.le).trans_eq $ add_comm _ _
  have := radial_norm_nonneg $ J.Y X
  rw [show 4 * sc.e / sc.T = 2 * (2 * sc.e / sc.T) by ring]
  exact habs.trans (mul_le_mul hnc (hd.trans (mul_le_mul_of_nonneg_left
    (remainder_entropy_le_of_modulus_ratio hT he he1 (by positivity) $ hW.trans hτ) zero_le_two)) dist_nonneg $ by positivity)
end

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end
@[expose] public section

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta DigitFiltrations MetricCone PrimeWeightDistribution ProjectivePairScaleBounds

namespace ShuktaAnalyticData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L) {sc : DigitApproximationScales}

/-- The projective approximation controls the loss in the pairing lower bound derived from the total log valuation. -/
theorem HasApproximateProjectivePair.pairing_lower_bound_of_projective_pair {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a}
    (J : w.HasApproximateProjectivePair sc β q a) (hc : w.fieldConstant ≤ sc.T) {X} (hX : IsLocallyUniform X) :
    |conePairing (J.Y X) (kernelPartitionFiltration w.W X) - logTotalValuation sc.n a| ≤ 100 * sc.e * sc.T := by
  have := sc.errorParam_le_one_div_hundred
  cases sc
  expose_names
  have := le_trans hundred_le_scale scale_le_size_bound
  let x := J.Y X
  let z := kernelPartitionFiltration w.W X

  -- The cutoff estimate lets us use T itself as a bound on the partition norm.
  have hz : radialNorm z ≤ T := by
    apply le_of_sq_le_sq
    simp [z, norm_sq_partitionFiltration hX.1, hX.H]
    all_goals nlinarith [J.log_modulus_le_budget]

  -- If the claim fails, every good reduction shortens the distance by at least 14e.
  -- Transferring that bound back adds only 13e, a contradiction.
  by_contra bad
  refine' not_le_of_gt _ (dist_le_of_most_reductions_close w (η := dist x z - 14 * e)
    (J.approx X hX)
    (pairing_bound_of_scaled_comparison w (kernel_partition_admissible_of_local hX.1)
      _ entropy_drop_pos _ hz)
    entropy_drop_pos _ _ _ _ J.prime_support_in_coordinates
    (HasSmallExceptionalPrimeWeight.mono _ (J.names X hX) _ _)
    (projective_budget_le_of_cutoff_bounds
      hundred_le_scale scale_le_size_bound entropy_drop_pos error_le_scale_bound
      weight_normalizer_ge_error_ratio _ le_rfl _ le_rfl _ hc _ _ rfl rfl))
  rw [mul_div_cancel₀, Real.sqrt_sq]
  any_goals positivity
  any_goals linarith! [card_basis_index_le_field_constant w]
  bound

  intro P hP hQ
  contrapose! bad
  cases' J.projective_pair_dist_le_on_special_fiber w hX hP hQ with E fiber
  have := le_trans (abs_pairing_sub_le_norm_mul_dist (reducedSubspaceHom w P z) ..)
    (mul_le_mul_of_nonneg_left fiber.1 dist_nonneg)

  -- Reduction preserves both radial norms, so the pairing changes by half
  -- the difference of the squared distances.
  have := J.radial_norm_le_support_radius w hX
  have := abs_dist_sub_le x 0 z
  have := dist_reduced_subspace_hom_le w P x z
  have := J.prime_support_in_coordinates hP
  simp_all [conePairing, reduced_subspace_hom_mean_norm,
    ← reduced_subspace_hom_partition w this hX.1]
  simp_all [dist_comm, z, kernelPartitionFiltration, radialNorm, abs_le, mul_div_assoc]
  constructor
  all_goals
    nlinarith [show e / T ≤ e by bound,
      show √T < T by
        simp
        linarith]

end ShuktaAnalyticData

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
