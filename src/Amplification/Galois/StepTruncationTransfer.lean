module

public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import Amplification.Galois.ThetaWitnesses
public import Amplification.Lifts.ShiftedStepProfiles
public import Amplification.Galois.TiledProfileAssembly
public import NumberFieldTransfer.Filtrations.LocalShearTransfer
public import NumberFieldTransfer.Sampling.BasisResidueDecoding
public import NumberFieldTransfer.Filtrations.RationalBoxApproximation
public import DigitFiltration.Assembly.ProfileOrder
public import Amplification.Lifts.CenteredComparisons
public import DigitFiltration.Replication.IndependentCones
public import Shukta.AnalyticPrerequisites
public import Amplification.Windows.InterpolationScales
public import DigitFiltration.Profiles.LogarithmicPairings
public import DigitFiltration.Assembly.WeightedProfileSums
public import Amplification.Windows.QuarticTiles
public import Filtration.Geometry.CatZeroSpaces
public import NumberFieldTransfer.Scalars.PrimeComponents
public import DigitFiltration.Profiles.FiberFieldExpansion
import DigitFiltration.Profiles.CombinationCores
import Filtration.Valued.ConvolutionMetric

/-! Constructs two-stage shifted step lifts and transfers norm, pairing, and entropy estimates through modular decompositions. -/

section
@[expose] public section
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


section
open scoped NNReal BigOperators
open Shukta.DigitFiltrations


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
  level_mul_K_eta_le_log_q : ∀ α, sc.n * g.K * g.η ≤ Real.log (q α)
  cubedScale_pow_le_coarse : ∀ α, sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cS ≤ ((D α * h ^ 2 : ℕ) : ℝ)
  coarse_mul_pow_le_interm : ∀ α, ((D α * h ^ 2 : ℕ) : ℝ) * sc'.T ^ cS ≤ intermModulus α
  four_cube_mul_coarse_le_tau : ∀ α, 4 * sc.T ^ 3 * ((D α * h ^ 2 : ℕ) : ℝ) ≤ sc'.τ * intermModulus α
  sum_log_moduli_le_cubedT : ∑ α, ((Fintype.card w.D : ℝ) * Real.log (intermModulus α) +
    (Fintype.card w.D : ℝ) * Real.log ((D α * h ^ 2 : ℕ) : ℝ)) ≤ sc'.T
  four_card_mul_Y_pow_le_tau : ∀ α, 4 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * ((D α * h ^ 2 : ℕ) : ℝ)
  unshiftedLiftPair : ∀ α, @ShuktaAnalyticData.HasApproximateProjectivePair L _ _ _ w refinedScale indexedStep (intermModulus α) (neZero_intermModulus α)
    (shiftedStepBoxProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0)
  shiftedLiftPair : ∀ α, @ShuktaAnalyticData.HasApproximateProjectivePair L _ _ _ w refinedScale indexedStep (D α * h ^ 2) (neZero_coarse_mul_h_sq α)
    (shiftedStepBoxProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1)
  combined_shifted_lifts_approx : ∀ (U' : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (intermModulus α)) (Y' : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (D α * h ^ 2)),
    (∀ α, @IsLocallyUniform _ (@Pi.instFintype _ _ _ _ fun _ => @ZMod.fintype _ (neZero_intermModulus α)) (U' α)) →
    (∀ α, @IsLocallyUniform _ (@Pi.instFintype _ _ _ _ fun _ => @ZMod.fintype _ (neZero_coarse_mul_h_sq α)) (Y' α)) →
    w.HasCenteredDigitBoxLift sc' (singleAutomorphismProfile indexedStep fun k : σ ⊕ σ => k.elim
        (fun α => shiftedStepBoxProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * sc'.T) 0)
        (fun α => shiftedStepBoxProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * sc'.T) 1))
      (fun k : σ ⊕ σ => k.elim (fun α => w.liftBasisVariable 1 (U' α)) (fun α => w.liftBasisVariable 1 (Y' α)))
      (finsetBoxFold Finset.univ fun k : σ ⊕ σ => k.elim
        (fun α => (s α / (g.β * sc'.T)).toNNReal • (unshiftedLiftPair α).Y (U' α))
        (fun α => (s α / (g.β * sc'.T)).toNNReal • (shiftedLiftPair α).Y (Y' α)))
  refinedBaseLiftPair : ∀ α, w.HasApproximateProjectivePair refinedScale indexedStep (q α) (S α).prefixAggregate
  refinedBaseLift_eq : ∀ α, (refinedBaseLiftPair α).Y = (J α).Y

attribute [instance] StepTruncationTransferData.neZero_stepH StepTruncationTransferData.neZero_coarseD StepTruncationTransferData.neZero_intermModulus StepTruncationTransferData.neZero_coarse_mul_h_sq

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
  have hb : 1 ≤ beta := (one_le_pow₀ h1).trans hW.2.2.1
  have hB : T ≤ beta * T := by nlinarith
  have hB1 := h1.trans hB
  have invPowLe {i j : ℕ} (h : i ≤ j) : (T ^ j)⁻¹ ≤ (T ^ i)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 h)
  have hL := (scaleGrowth_mono_exp hW (Nat.le_add_right E 4)).2.2.2.2.1
  have hbLarge := (scaleGrowth_mono_exp hW (Nat.le_succ (E + 3))).2.2.1
  obtain ⟨_, hDiv, hFc⟩ := id hF
  let C := cubedScaleParams sc g cS k hb
    (rescaled_G_div_error_pow_twenty_le hT hb hL)
  let R := doubledScaleParams sc g cS k hb
    (max_G_div_inv_pow_twenty_le hT hb hL sc.weight_normalizer_ge_error_ratio
      sc.entropy_drop_pos (he.trans (invPowLe (by omega))) (ht.trans sc.scale_le_size_bound))
  let d : ℝ := Fintype.card w.D
  have d1 : 1 ≤ d := Nat.one_le_cast.2 w.one_le_card_basis_index
  have d0 := zero_le_one.trans d1
  have hd := w.card_basis_index_le_field_constant
  have hc : w.fieldConstant ≤ T := (le_total w.fieldConstant 1).elim (·.trans h1)
    fun h ↦ (le_self_pow₀ h (by decide)).trans hFc
  have hdT := hd.trans hc
  have hY1 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (h1.trans (scaleT_le_upperY_of_growth hW (by omega)))
  have hcube := card_mul_le_cubic_budget hT
  have hs' i : 0 ≤ s i ∧ s i ≤ beta * T ^ 3 := by
    rcases hs i with h | ⟨lo, hi⟩
    · simp [h]
      positivity
    exact ⟨(by positivity : 0 ≤ beta / T).trans lo, hi.trans (by gcongr)⟩
  let h := ⌈T ^ 41⌉₊
  have hh' : (h : ℝ) ≤ 2 * T ^ 41 :=
    Nat.ceil_le_two_mul (by linarith [one_le_pow₀ (n := 41) h1])
  have nh : NeZero h := ⟨(Nat.ceil_pos.2 (by positivity)).ne'⟩
  choose D U hD hU hUq hqD hqC hYc hCU hUC hCY hUm hUexp hDm hDexp hUt hDt hqt hUle hDle using
    fun i ↦ exists_modulus_splitting_factors (P := T ^ 3) hT hbLarge
      (one_le_mul_of_one_le_of_one_le d1 hY1)
      (by
        refine le_trans ?_ (hq i)
        rw [pow_succ' _ (E + 3), mul_comm d, mul_assoc]
        gcongr
        linarith)
      ((le_mul_of_one_le_left (by positivity) d1).trans (hlog i))
      le_rfl hTau (Nat.le_ceil _) hh'
  simp only [← mul_assoc] at hCY hUt hDt hqt
  have nD i : NeZero (D i) := ⟨Nat.ne_of_gt (hD i)⟩
  have nU i : NeZero (U i) := ⟨Nat.ne_of_gt (hU i)⟩
  have logBound i {m : ℕ} [NeZero m] (hm : (m : ℝ) ≤ q i) :=
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast NeZero.pos m) hm) d0).trans (hlog i)
  let Q := Sum.elim U (D · * h ^ 2)
  have nQ k : NeZero (Q k) := by cases k <;> infer_instance
  let f : σ ⊕ σ → σ := Sum.elim id id
  choose ha hstep hone using fun k ↦ shiftedStepBoxProfile_admissible sc.n g p.1.P (S (f k)) (hi (f k))
    (hf (f k)) (hs' (f k)).1 le_rfl k.isRight.toNat
  have A k := (hch w b sc g (hF.prime_window_of_exponent_le w h1 (by omega)) _ (Q k) (ha k) (hstep k) (hone k)
    ((mul_pow_le_d_mul_pow_add_two d1 (by positivity) hB1).trans (Sum.rec hUm hDm k))
    (Sum.rec hUexp hDexp k)).some
  have htR : T ≤ R.T := le_mul_of_one_le_left ht (by norm_num)
  have hG : beta * T ^ ch ≤ R.G := by
    refine le_max_of_le_right (le_trans ?_ (pow_le_pow_right₀ hB1 (by omega : ch + 1 ≤ G)))
    rw [pow_succ']
    gcongr
    nlinarith
  have heR := invPowLe (by omega : 30 ≤ e)
  have hTauR : R.τ ≤ (T ^ (4 * e + 4))⁻¹ :=
    (min_le_right _ _).trans (invPowLe (by omega))
  have hOmega := hDiv.2.1
  choose B hBY using fun k ↦ exists_projectivePair_of_patternLift w R (A k)
    ((le_mul_of_one_le_left (by positivity) hb).trans hG) hG heR hTauR heR hOmega
    (ha k) (hone k) (support_mem_Ioo_of_stepProfile (hstep k) hb hW.2.1
      ((lt_self_pow₀ (by linarith) (by omega)).trans_le hW.2.2.2.1))
    (Sum.rec hUt hDt k)
    ((logBound (f k) (m := Q k) (Sum.rec hUle hDle k)).trans htR)
  choose J' hJ using fun i ↦ (J i).rescaleRank w (sc' := R) rfl rfl rfl rfl htR
    (he.trans (invPowLe (by omega))) (le_max_left _ _) (min_le_left _ _)
    (hqt i)
  have h40 := invPowLe (by omega : 40 ≤ 4 * e + 4)
  have hg := scaleGrowth_cube_of_three_mul_le (c' := cS) hW (by omega)
  have invCubePowLe {j} (h : 3 * cS ≤ j) : (T ^ j)⁻¹ ≤ ((T ^ 3) ^ cS)⁻¹ := by rw [← pow_mul]; exact invPowLe h
  refine ⟨⟨C, R, by repeat constructor, ?_, by repeat constructor, rfl,
    ⟨min_le_left _ _, hTauR, hTauR.trans h40, h40⟩, ⟨le_max_left _ _, le_max_right _ _⟩,
    h, D, U, nh, nD, nU, by infer_instance, Nat.le_ceil _, hh', hUq, hqD, hqC,
    fun i ↦ mul_K_mul_eta_le_log_modulus hW (by omega) (hq i),
    ?_, hCU, hUC, sum_add_le_cube_of_card_le hT hn _ _ (fun i ↦ logBound i (hUle i)) (fun i ↦ logBound i (hDle i)),
    hCY, fun i ↦ B (.inl i), fun i ↦ B (.inr i), ?_, J', hJ⟩⟩
  · exact ⟨⟨⟨invCubePowLe (by omega), inv_anti₀ (by positivity) ((pow_le_pow_right₀ h1 (by omega)).trans hbLarge)⟩, hg⟩,
      hg, hDiv.mono w (invCubePowLe (by omega)), hFc.trans hcube⟩
  · intro i
    refine le_trans ?_ (hYc i)
    dsimp [C, cubedScaleParams]
    gcongr
    exact le_mul_of_one_le_left (by positivity) d1
  · intro X Y hX hY
    let c k := (s (f k) / (beta * C.T)).toNNReal
    let Z k : DigitSampleSpace → modularBasisCoordinates w.D (Q k) := Sum.rec X Y k
    have hZ k : IsLocallyUniform (Z k) := Sum.rec hX hY k
    have hp : 0 < beta * T ^ 3 := by positivity
    obtain ⟨l, t, e, G, H⟩ := field_boxLift_lambda_and_error_bounds (N := Fintype.card (σ ⊕ σ) + 1)
      hT hb hL (by omega) (by simp [Fintype.card_sum]; linarith) d0 hdT (d0.trans hd) hc
    convert ← w.weighted_box_lift_mem_scalePackage C A ha Z hZ c
      (fun k ↦ Real.toNNReal_le_one.mpr ((div_le_one hp).2 (hs' (f k)).2))
      (by omega) (by omega) (one_le_pow₀ h1) (by positivity) (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ h1)) (by positivity) (by positivity) hOmega l le_rfl t e G H using 3
    all_goals
      rename_i k
      cases k <;> first
        | rfl
        | funext m μ; exact mul_shiftedStepBoxProfile_self_eq g _ _ _ (hs' _).1 hp ..
        | simp only [Sum.elim, hBY]; rfl
end

open MeasureTheory
open scoped NNReal BigOperators NumberField
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field



theorem ShuktaAnalyticData.HasApproximateProjectivePair.exists_approx_residue_pattern (w : ShuktaAnalyticData L)
    {sc : DigitApproximationScales} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.HasApproximateProjectivePair sc β q a)
    {X : DigitSampleSpace → modularBasisCoordinates w.D q} (hX : IsLocallyUniform X) (P : Nat.Primes) (hP : P ∈ sc.ω.S) :
    ∃ E : DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.IsApproximateUniformReduction P sc.n (sc.τ / 10) E (w.liftBasisVariable β X) := by
  obtain ⟨E, hE⟩ := exists_approx_uniform_reduction w (J.prime_support_in_coordinates hP) (n := sc.n) (β := β) hX
  refine ⟨E, hE.mono ?_⟩
  have h1 : (P : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) (sc.has_bounded_filtration_support P hP).2 _
  have h0 : (0 : ℝ) ≤ (P : ℝ) ^ sc.n := by positivity
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_basis_index
  have hb := J.hat
  push_cast
  rw [div_le_iff₀ (by exact_mod_cast NeZero.pos q)]
  nlinarith [mul_le_mul_of_nonneg_right hd (h0.trans h1)]

theorem ShuktaAnalyticData.IsApproximateUniformReduction.add_error_of_prob_ne_le {w : ShuktaAnalyticData L} {P : Nat.Primes}
    {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ τ' : ℝ} {E : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} {V V' : DigitSampleSpace → 𝓞 L}
    (h : w.IsApproximateUniformReduction P n τ E V) (h' : uniformEventProb (fun o => V o ≠ V' o) ≤ τ') : w.IsApproximateUniformReduction P n (τ + τ') E V' := by
  refine ⟨h.1, le_trans ?_ (add_le_add h.2 h')⟩
  unfold uniformEventProb
  refine (measureReal_mono fun o hA => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
  exact hA (by rw [hc.1, hc.2])

theorem DigitApproximationScales.exceptional_prime_weight_ratio_le (w : ShuktaAnalyticData L) (sc : DigitApproximationScales)
    (hc : w.fieldConstant ≤ sc.T) :
    (Fintype.card w.D : ℝ) * (sc.G + sc.G + w.fieldConstant * (3 * sc.G) * (2 * (3 * sc.G) / sc.e)) /
      (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) ≤ 1 / 4 := by
  have he := sc.entropy_drop_pos
  have hG : 100 ≤ sc.G := sc.hundred_le_scale.trans sc.scale_le_size_bound
  have he1 := sc.errorParam_le_one_div_hundred
  have hcG : w.fieldConstant ≤ sc.G := hc.trans sc.scale_le_size_bound
  have hd : (Fintype.card w.D : ℝ) ≤ sc.G := w.card_basis_index_le_field_constant.trans hcG
  have hd1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_basis_index
  have hc0 : 0 ≤ w.fieldConstant := by linarith [w.card_basis_index_le_field_constant]
  have hΛ := sc.weight_normalizer_ge_error_ratio
  have h6 : sc.G ^ 20 ≤ sc.e ^ 3 * (sc.G / sc.e) ^ 20 := by
    rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_one₀ he.le (by linarith : sc.e ≤ 1) (n := 17)) (by positivity : 0 ≤ sc.e ^ 3 * sc.G ^ 20)]
  have h7 : 1920 * sc.G ^ 5 ≤ sc.G ^ 20 := by nlinarith [pow_le_pow_left₀ (by norm_num) hG 15, pow_pos (by linarith : (0:ℝ) < sc.G) 5]
  have key : 1920 * sc.G ^ 5 ≤ sc.e ^ 3 * sc.ω.Λ := by nlinarith [pow_pos he 3]
  have := sc.ω.prime_weight_normalizer_pos
  have h2 := mul_le_mul hd hcG hc0 (by linarith)
  have h3 : (Fintype.card w.D : ℝ) * sc.e ≤ sc.G := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h2 (pow_pos (by linarith : (0:ℝ) < sc.G) 3).le, mul_le_mul_of_nonneg_right h3 (pow_pos (by linarith : (0:ℝ) < sc.G) 2).le,
    pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ sc.G) (by norm_num : 3 ≤ 5)]

theorem ShuktaAnalyticData.dist_le_of_reducedSubspace_dist_le (w : ShuktaAnalyticData L) (sc : DigitApproximationScales)
    {x x' : w.W.M.F} (hx : w.HasNearbyRationalFiltration x sc.G sc.G sc.e) (hx' : w.HasNearbyRationalFiltration x' sc.G sc.G sc.e) (hω : w.HasFiniteSupportBound sc.ω)
    (hc : w.fieldConstant ≤ sc.T) {ε η : ℝ} (hε : ε ≤ 1 / 2)
    (h : sc.ω.HasSmallExceptionalPrimeWeight ε fun P => dist (w.reducedSubspaceHom P x) (w.reducedSubspaceHom P x') ≤ η) : dist x x' ≤ η + 13 * sc.e := by
  have he := sc.entropy_drop_pos
  have he1 := sc.errorParam_le_one_div_hundred
  have hG : 100 ≤ sc.G := sc.hundred_le_scale.trans sc.scale_le_size_bound
  have hS : sc.G + 2 * sc.e ≤ 3 * sc.G := by linarith
  have key := w.dist_le_of_most_reductions_close hx hx' he hS hS (by positivity : 0 < sc.e ^ 2 / (24 * sc.G)) sc.ω hω h
    (by linarith [DigitApproximationScales.exceptional_prime_weight_ratio_le w sc hc])
  rw [show 8 * (3 * sc.G) * (sc.e ^ 2 / (24 * sc.G)) = sc.e ^ 2 by field_simp; ring, Real.sqrt_sq he.le] at key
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
    abs_sq_sub_sq_le_of_bounds dist_nonneg dist_nonneg (le_trans (abs_dist_sub_le ..) (close E (hE.mono _)))
      (Real.le_sqrt_of_sq_le (sq_eq ▸ le_trans
        (logProfilePairing_self_le_mul_log J.prefixAggregate.1 J.le_one (le_trans (mod_cast P.2.pos) hi) _) sc.depth_mul_log_endpoint_le))
      sc.entropy_drop_pos sc.errorParam_lt_one.le sc.hundred_le_scale
  all_goals grind [sc.mismatch_tolerance_pos, J.supp]

theorem ShuktaAnalyticData.HasApproximateProjectivePair.radial_norm_le_support_radius {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.HasApproximateProjectivePair sc β q a) {X : DigitSampleSpace → modularBasisCoordinates w.D q}
    (hX : IsLocallyUniform X) : radialNorm (J.Y X) ≤ 2 * √sc.T := by
  rcases Finset.nonempty_of_sum_ne_zero (ne_zero_of_eq_one sc.ω.prime_weights_sum_one) with ⟨P, hP⟩
  have := sc.has_bounded_filtration_support P hP
  refine' le_of_sq_le_sq _ (by positivity)
  grind [J.projectivePair_profile_norm_est w hX,
    le_trans (logProfilePairing_self_le_mul_log J.prefixAggregate.1 J.le_one (le_trans (mod_cast P.2.pos) this.2)
      (by grind [J.supp])) sc.depth_mul_log_endpoint_le,
    mul_le_mul_of_nonneg_right sc.errorParam_le_one_div_hundred (le_trans (by norm_num) sc.hundred_le_scale)]


theorem ShuktaAnalyticData.HasApproximateProjectivePair.projectivePair_radialNorm_bound {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0} (J : w.HasApproximateProjectivePair sc β q a)
    (hc : w.fieldConstant ≤ sc.T) (J' : w.HasApproximateProjectivePair sc β q' a) {X : DigitSampleSpace → modularBasisCoordinates w.D q} {X' : DigitSampleSpace → modularBasisCoordinates w.D q'} (hX : IsLocallyUniform X)
    (hX' : IsLocallyUniform X') (h : uniformEventProb (fun o => w.liftBasisVariable β X o ≠ w.liftBasisVariable β X' o) ≤ sc.τ / 2) :
    dist (J.Y X) (J'.Y X') ≤ 20 * sc.e := by
  refine' le_trans (w.dist_le_of_reducedSubspace_dist_le sc (J.approx X hX) (J'.approx X' hX') J.prime_support_in_coordinates hc _
    (((J.names X hX).exceptional_bound_of_comparison _ (J'.names X' hX')).mono _ le_rfl fun P hP both =>
      let ⟨E, hE⟩ := J.exists_approx_residue_pattern w hX P hP
      le_trans (dist_triangle_right ..)
        (add_le_add (both.1 E (hE.mono _)) (both.2 E ((hE.add_error_of_prob_ne_le h).mono _))))) _
  all_goals linarith [sc.mismatch_tolerance_pos, sc.errorParam_le_one_div_hundred, sc.entropy_drop_pos]

theorem ShuktaAnalyticData.HasApproximateProjectivePair.projectivePair_logPairing_bound {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0}
    (J : w.HasApproximateProjectivePair sc β q a) (hc : w.fieldConstant ≤ sc.T) (J' : w.HasApproximateProjectivePair sc β q' a) {X : DigitSampleSpace → modularBasisCoordinates w.D q}
    {X' : DigitSampleSpace → modularBasisCoordinates w.D q'} (hX : IsLocallyUniform X) (hX' : IsLocallyUniform X') {τ₀ : ℝ} (hMismatchToleranceNonneg : τ₀ ≤ 1 / 4)
    (h : uniformEventProb (fun o => w.liftBasisVariable β X o ≠ w.liftBasisVariable β X' o) ≤ τ₀) :
    dist (J.Y X) (J'.Y X') ≤ 20 * sc.e + 20 * fanoBound (2 * τ₀ + 2 * sc.τ) sc.T := by
  have one_le_T := le_trans Nat.one_le_ofNat sc.hundred_le_scale
  have := sc.entropy_drop_pos
  have := div_le_self this.le one_le_T
  have := sc.errorParam_le_one_div_hundred
  refine' if small : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2 then
    le_trans (w.dist_le_of_reducedSubspace_dist_le sc (J.approx X hX) (J'.approx X' hX') J.prime_support_in_coordinates hc _
      (((J.names X hX).exceptional_bound_of_comparison _ (J'.names X' hX')).mono _ le_rfl fun P hP both =>
        let ⟨E, hE⟩ := J.exists_approx_residue_pattern w hX P hP
        let ⟨F, hF⟩ := J'.exists_approx_residue_pattern w hX' P hP
        le_trans (dist_triangle4_right ..)
          (add_le_add (add_le_add (both.1 E (hE.mono _)) (both.2 F (hF.mono _)))
            (w.toRationalShuktaData.dist_specialFiberFiltration_le_fano P J.prefixAggregate J.le_one hE.1 hF.1 (le_trans ((hE.add_error_of_prob_ne_le h).event_prob_ne_le_of_approx_reductions hF) _) small
              (le_trans (by
                gcongr
                exact_mod_cast P.2.pos
                exact (sc.has_bounded_filtration_support P hP).2) sc.depth_mul_log_endpoint_le))))) _
  else
    -- Above 1/2, the two norm bounds suffice.
    have := le_trans sc.mismatch_le_error_ratio_pow (pow_le_of_le_one _ _ four_ne_zero)
    have := mul_le_mul_of_nonneg_right (le_of_not_ge small) (by positivity)
    le_trans (dist_triangle_right ..) (le_trans (add_le_add (J.radial_norm_le_support_radius w hX) (J'.radial_norm_le_support_radius w hX'))
      (le_add_of_nonneg_of_le _ (le_of_sq_le_sq _ _)))
  all_goals grind [div_nonneg_iff, fanoBound, Real.binEntropy_nonneg, Real.sqrt_nonneg, sc.mismatch_tolerance_pos, measureReal_nonneg.trans h]
end

section

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem mutualIndep_of_uniformTuple {Γ : σ → Type} [∀ α, Fintype (Γ α)] {X : ∀ α, DigitSampleSpace → Γ α}
    (hU : IsLocallyUniform fun ω α => X α ω) : IsIndependentDigitFamily X :=
  ((locally_uniform_pi_iff (E := X)).mp hU).2

private theorem uniform_of_distinct_digit_coordinates {Γ : σ → Type} [∀ α, Fintype (Γ α)] {X : ∀ α, DigitSampleSpace → Γ α}
    (hX : IsLocallyUniform fun o α => X α o) (α : σ) : IsLocallyUniform (X α) :=
  (locally_uniform_pi_iff.mp hX).1 α

private theorem replication_bound_zero (h : NumberFieldLocalShuktaData L) : IsNonpositiveOnFixedPoints (0 : h.W.M.F) := by
  have h0 : IsNonpositiveOnFixedPoints (kernelPartitionFiltration h.W (fun _ : DigitSampleSpace => ())) := partitionFiltration_replication_bound ⟨∅, fun _ _ _ => rfl⟩
  have := (h.toExt.replication_bound_smul_box).2.2 0 _ h0
  rwa [MetricCone.zero_smul_cone_point] at this

private theorem isCone_admissible_elements (h : NumberFieldLocalShuktaData L) : IsBoxCone {x : h.W.M.F | IsNonpositiveOnFixedPoints x} where
  zero := replication_bound_zero h
  smul c x hx := (h.toExt.replication_bound_smul_box).2.2 c x hx
  box x hx y hy := (h.toExt.replication_bound_smul_box).2.1 x y hx hy

omit [Fintype σ] [DecidableEq σ] in
private theorem loc_eval_of_loc_pi {Γ : σ → Type} {E : DigitSampleSpace → ∀ α, Γ α} (h : Loc E) (α : σ) : Loc fun ω => E ω α :=
  let ⟨I, hI⟩ := h
  ⟨I, fun _ _ h' => congrFun (hI h') α⟩

theorem box_pair_exchange_identity {h : NumberFieldLocalShuktaData L} {Γ : σ → Type} {Z : ∀ α, DigitSampleSpace → Γ α} (integerNodeProjectiveConv : IsIndependentDigitFamily Z) {x y : σ → h.W.M.F}
    (hx : ∀ α, IsNonpositiveOnFixedPoints (x α) ∧ IsFixedOverVariable (Z α) (x α)) (hy : ∀ α, IsNonpositiveOnFixedPoints (y α) ∧ IsFixedOverVariable (Z α) (y α)) :
    finsetBoxFold Finset.univ x ⊞₂ finsetBoxFold Finset.univ y = finsetBoxFold Finset.univ (fun α => x α ⊞₂ y α) ∧
      radialNorm (finsetBoxFold Finset.univ x) ^ 2 = ∑ α, radialNorm (x α) ^ 2 ∧
      conePairing (finsetBoxFold Finset.univ x) (finsetBoxFold Finset.univ y) = ∑ α, conePairing (x α) (y α) := by
  have hx' α := (hx α).symm
  have h0 α : IsFixedOverVariable (Z α) ((fun _ => (0 : h.W.M.F)) α) ∧ IsNonpositiveOnFixedPoints ((fun _ => (0 : h.W.M.F)) α) :=
    ⟨(fixed_over_variable_is_closed_cone (Z α)).1.zero, replication_bound_zero h⟩
  obtain ⟨-, hip, hc⟩ := finset_box_dist_sq_and_pairing_eq_sum h integerNodeProjectiveConv hx' fun α => (hy α).symm
  obtain ⟨hd, -⟩ := finset_box_dist_sq_and_pairing_eq_sum h integerNodeProjectiveConv hx' h0
  rw [finset_box_fold_eq_zero fun _ _ => rfl] at hd
  exact ⟨hc, by simpa [radialNorm] using hd, hip⟩

variable (w : ShuktaAnalyticData L) {sc : DigitApproximationScales} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0}

/-- Weighted box sum of approximate projective lifts across a finite index type. -/
def ShuktaAnalyticData.weightedProjectiveBox (J : ∀ α, w.HasApproximateProjectivePair sc β (q α) (a α)) (s : σ → ℝ≥0) (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) : w.W.M.F :=
  finsetBoxFold Finset.univ fun α => s α • (J α).Y (X α)

theorem ShuktaAnalyticData.equivariant_weightedProjectiveBox (J : ∀ α, w.HasApproximateProjectivePair sc β (q α) (a α)) (s : σ → ℝ≥0) :
    Eqv (fun E : DigitSampleSpace → (∀ α, modularBasisCoordinates w.D (q α)) => w.weightedProjectiveBox J s fun α ω => E ω α) := by
  intro g E hE
  unfold ShuktaAnalyticData.weightedProjectiveBox
  rw [smul_finset_box_fold]
  congr 1
  funext α
  rw [smul_comm g (s α), (J α).eqv g (fun ω => E ω α) (uniform_of_distinct_digit_coordinates (X := fun α ω => E ω α) hE α)]
  rfl

theorem ShuktaAnalyticData.replicationBound_weightedProjectiveBox (J : ∀ α, w.HasApproximateProjectivePair sc β (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)}
    (hU : IsLocallyUniform fun ω α => X α ω) : IsNonpositiveOnFixedPoints (w.weightedProjectiveBox J s X) :=
  (isCone_admissible_elements w.toNumberFieldLocalShuktaData).finsetBoxFold fun α _ => (isCone_admissible_elements w.toNumberFieldLocalShuktaData).smul _ _
    ((J α).replication_bound (X α) (uniform_of_distinct_digit_coordinates hU α))

theorem ShuktaAnalyticData.coordSupported_weightedProjectiveBox (J : ∀ α, w.HasApproximateProjectivePair sc β (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)}
    (hU : IsLocallyUniform fun ω α => X α ω) : IsFixedOverVariable (fun ω α => X α ω) (w.weightedProjectiveBox J s X) := by
  exact (fixed_over_variable_is_closed_cone _).1.finsetBoxFold fun α _ => (fixed_over_variable_is_closed_cone _).1.smul _ _
    (((J α).fix (X α) (uniform_of_distinct_digit_coordinates hU α)).mono fun ω ω' h => congrFun h α)

/-- Bounds the squared radial norm of a weighted projective lift box sum via logarithmic self-pairings. -/
theorem ShuktaAnalyticData.radialNorm_sq_weightedProjectiveBox_le (J : ∀ α, w.HasApproximateProjectivePair sc β (q α) (a α)) {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀)
    {X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)} (hU : IsLocallyUniform fun ω α => X α ω) :
    radialNorm (w.weightedProjectiveBox J s X) ^ 2 ≤ (s₀ : ℝ) ^ 2 * ∑ α, (logProfilePairing sc.n (a α) (a α) + 100 * sc.e * sc.T) := by
  have hu := uniform_of_distinct_digit_coordinates hU
  have hc α : IsNonpositiveOnFixedPoints (s α • (J α).Y (X α)) ∧ IsFixedOverVariable (X α) (s α • (J α).Y (X α)) :=
    ⟨(isCone_admissible_elements _).smul _ _ ((J α).replication_bound _ (hu α)), (fixed_over_variable_is_closed_cone _).1.smul _ _ ((J α).fix _ (hu α))⟩
  rw [ShuktaAnalyticData.weightedProjectiveBox, (box_pair_exchange_identity (h := w.toNumberFieldLocalShuktaData) (mutualIndep_of_uniformTuple hU) hc hc).2.1, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [radial_norm_smul, mul_pow]
  have := (abs_le.1 ((J α).projectivePair_profile_norm_est w (hu α))).2
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (s α).2 (by exact_mod_cast hs α) 2) (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))

variable {G : σ → Type} [∀ α, AddCommGroup (G α)] [∀ α, Fintype (G α)]

theorem splice_regular_and_order_bounds {h : NumberFieldLocalShuktaData L} (s : σ → ℝ≥0) :
    IsEquivariantReplicationFamily (fun E : DigitSampleSpace → (∀ α, G α) => spliceConfig h.W (fun α ω => E ω α) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · unfold spliceConfig
    rw [smul_finset_box_fold]
    congr 1
    funext α
    rw [smul_comm g (s α), smul_partitionFiltration g (loc_eval_of_loc_pi hE.1 α)]
    rfl
  · exact (isCone_admissible_elements h).finsetBoxFold fun j _ => (isCone_admissible_elements h).smul _ _ (partitionFiltration_replication_bound (loc_eval_of_loc_pi hE.1 j))

private theorem exists_supportedFiltration_eq_foldr_box {h : NumberFieldLocalShuktaData L} {ι : Type} [DecidableEq ι] (I : ι → Finset RichIndex)
    (hd : Pairwise fun a b => Disjoint (I a) (I b)) (s : ι → ℝ≥0) (y : ι → IndexedPartitionFiltration RichIndex)
    (hy : ∀ a, (y a).IsSupportedFiltration (I a)) :
    ∀ l : List ι, l.Nodup → ∃ x : IndexedPartitionFiltration RichIndex, x.IsSupportedFiltration (l.toFinset.biUnion I) ∧
      h.W.F x = (l.map fun a => s a • h.W.F (y a)).foldr (· ⊞₂ ·) 0 := by
  classical
  intro l hl
  induction l with
  | nil => exact ⟨IndexedPartitionFiltration.inducedConstruction, IndexedPartitionFiltration.isSupported_zeroFiltration, h.W.realization_zero_test_function⟩
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨x, hx, hF⟩ := ih hl'
    have hda : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hd fun h => ha (h ▸ List.mem_toFinset.mp hb)
    obtain ⟨xa, hxa, hFa⟩ : ∃ xa : IndexedPartitionFiltration RichIndex, xa.IsSupportedFiltration (I a) ∧ h.W.F xa = s a • h.W.F (y a) := by
      by_cases h0 : s a = 0
      · exact ⟨IndexedPartitionFiltration.inducedConstruction, IndexedPartitionFiltration.isSupported_zeroFiltration, by rw [h0, MetricCone.zero_smul_cone_point]; exact h.W.realization_zero_test_function⟩
      · exact ⟨(y a).scaleFiltration (s a), (hy a).scaleFiltration (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)),
          h.W.scale (s a) (y a) h0 ⟨I a, hy a⟩⟩
    refine ⟨xa.add x, ?_, ?_⟩
    · rw [List.toFinset_cons, Finset.biUnion_insert]
      exact hxa.add hx hda
    · rw [h.W.add (I a) _ xa x hxa hx hda, hFa, hF]
      rfl

theorem isFiniteSupportImage_spliceConfig {h : NumberFieldLocalShuktaData L} (s : σ → ℝ≥0) {E : DigitSampleSpace → (∀ α, G α)} (hE : IsLocallyUniform E) :
    IsFiniteSupportFiltrationImage h (spliceConfig h.W (fun α ω => E ω α) s) := by
  classical
  obtain ⟨g, I, hd, hR⟩ := IsIndependentDigitFamily.exists_disjoint_support_realization (mutualIndep_of_uniformTuple (X := fun α ω => E ω α) hE)
  obtain ⟨x, hx, hF⟩ := exists_supportedFiltration_eq_foldr_box (h := h) I hd s _
    (fun α => IndexedPartitionFiltration.isSupported_stepFiltration (depends_on_iff_kernel_support.mp (hR α))) Finset.univ.toList (Finset.nodup_toList _)
  have hg : g • spliceConfig h.W (fun α ω => E ω α) s =
      finsetBoxFold Finset.univ fun α => s α • h.W.F (IndexedPartitionFiltration.F (Setoid.ker (renameDigits g fun ω => E ω α))) := by
    rw [spliceConfig, smul_finset_box_fold]
    congr 1
    funext α
    rw [smul_comm g (s α), smul_partitionFiltration g (loc_eval_of_loc_pi hE.1 α)]
    rfl
  have hx' : h.W.F x = g • spliceConfig h.W (fun α ω => E ω α) s := by
    rw [hg, hF]
    rfl
  have hP : x.HasFiniteFiltrationSupport := ⟨_, hx⟩
  refine ⟨x.move (g⁻¹).1, hP.move (g⁻¹).2, ?_⟩
  rw [← h.W.act_on_realized_test_function (g⁻¹) hP, ← h.W.smul_eq_act_on_filtration, hx', inv_smul_smul]

private theorem smul_partition_box_add_smul_eq {h : NumberFieldLocalShuktaData L} {Γ Δ : Type} {X : DigitSampleSpace → Γ} {Y : DigitSampleSpace → Δ} (hi : Indep X Y)
    (t r : ℝ≥0) :
    t • kernelPartitionFiltration h.W X ⊞₂ (t + r) • kernelPartitionFiltration h.W Y = t • kernelPartitionFiltration h.W (commonRefinement X Y) ⊞₂ r • kernelPartitionFiltration h.W Y := by
  haveI : h.W.IsDense := h.toExt.extended_filtered_system_is_dense
  have hY c := (fixed_over_variable_is_closed_cone (X := h.W.M.F) Y).1.smul c _ (partitionFiltration_fixed_by_stabilizer hi.2.1)
  rw [← smul_box_smul_same, (box_dist_assoc_of_indep hi ((isCone_admissible_elements h).smul t _ (partitionFiltration_replication_bound hi.1))
    ((fixed_over_variable_is_closed_cone X).1.smul _ _ (partitionFiltration_fixed_by_stabilizer hi.1)) (hY _) (hY _)).2, ← smul_box_distrib,
    ← (partition_joint_eq_box_of_indep hi).1]

private theorem spliceConfig_box_smul_partition_eq {h : NumberFieldLocalShuktaData L} {s : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s α ≤ s₀) {V E' : DigitSampleSpace → (∀ α, G α)} (hV : IsLocallyUniform (commonRefinement V E')) :
    spliceConfig h.W (fun α ω => V ω α) s ⊞₂ s₀ • kernelPartitionFiltration h.W E' =
      finsetBoxFold Finset.univ fun α => s α • kernelPartitionFiltration h.W (commonRefinement (fun ω => V ω α) fun ω => E' ω α) ⊞₂
        (s₀ - s α) • kernelPartitionFiltration h.W (fun ω => E' ω α) := by
  haveI : h.W.IsDense := h.toExt.extended_filtered_system_is_dense
  have hE := IsLocallyUniform.snd hV
  have hL α := loc_eval_of_loc_pi hE.1 α
  have hL' α := loc_eval_of_loc_pi (IsLocallyUniform.joint_uniform_fst hV).1 α
  have hF : s₀ • kernelPartitionFiltration h.W E' = finsetBoxFold Finset.univ fun α => s₀ • kernelPartitionFiltration h.W (fun ω => E' ω α) := by
    rw [← spliceConfig_one_eq_partitionFiltration h.W (mutualIndep_of_uniformTuple (X := fun α ω => E' ω α) hE) hL, spliceConfig, smul_box_fold_finset]
    simp only [Pi.one_apply, one_smul]
  obtain ⟨-, -, hb⟩ := finset_box_dist_sq_and_pairing_eq_sum h (mutualIndep_of_uniformTuple (X := fun α ω => (V ω α, E' ω α))
    (DigitProbabilityLemmas.locally_uniform_comp_equiv hV (⟨fun p α => (p.1 α, p.2 α), fun f => (fun α => (f α).1, fun α => (f α).2), fun _ => rfl, fun _ => rfl⟩ : (∀ α, G α) × (∀ α, G α) ≃ ∀ α, G α × G α)))
    (fun α => ⟨(fixed_over_variable_is_closed_cone _).1.smul _ _ ((partitionFiltration_fixed_by_stabilizer (hL' α)).mono fun ω ω' h => congrArg Prod.fst h),
      (isCone_admissible_elements h).smul (s α) _ (partitionFiltration_replication_bound (hL' α))⟩)
    (fun α => ⟨(fixed_over_variable_is_closed_cone _).1.smul _ _ ((partitionFiltration_fixed_by_stabilizer (hL α)).mono fun ω ω' h => congrArg Prod.snd h),
      (isCone_admissible_elements h).smul s₀ _ (partitionFiltration_replication_bound (hL α))⟩)
  rw [hF]
  refine hb.trans (congrArg (finsetBoxFold Finset.univ) (funext fun α => ?_))
  have hi : Indep (fun ω => V ω α) (fun ω => E' ω α) :=
    (IsLocallyUniform.indep_generated_of_disjoint_supports hV).mono (fun ω ω' h => congrFun h α) (fun ω ω' h => congrFun h α)
  have := smul_partition_box_add_smul_eq (h := h) hi (s α) (s₀ - s α)
  rwa [add_tsub_cancel_of_le (hs α)] at this

theorem interpolated_family_le_partition {h : NumberFieldLocalShuktaData L} {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) :
    Le (fun E : DigitSampleSpace → (∀ α, G α) => spliceConfig h.W (fun α ω => E ω α) s) (fun E => s₀ • kernelPartitionFiltration h.W E) := by
  intro E E' hE
  have hD : IsLocallyUniform (commonRefinement (fun ω => E ω + E' ω) E') := IsLocallyUniform.joint_uniform_add_fiberwise hE id
  refine (spliceConfig_box_smul_partition_eq hs hD).trans (Eq.trans ?_ (spliceConfig_box_smul_partition_eq hs hE).symm)
  refine congrArg (finsetBoxFold Finset.univ) (funext fun α => ?_)
  have f1 : IsDeterminedBy (commonRefinement (fun ω => (E ω + E' ω) α) fun ω => E' ω α) (commonRefinement (fun ω => E ω α) fun ω => E' ω α) := fun ω ω' h' => by
    simp only [Prod.mk.injEq, Pi.add_apply] at h' ⊢
    simp_all
  have f2 : IsDeterminedBy (commonRefinement (fun ω => E ω α) fun ω => E' ω α) (commonRefinement (fun ω => (E ω + E' ω) α) fun ω => E' ω α) := fun ω ω' h' => by
    simp only [Prod.mk.injEq, Pi.add_apply] at h' ⊢
    obtain ⟨h1, h2⟩ := h'
    rw [h2] at h1
    exact ⟨add_right_cancel h1, h2⟩
  rw [partitionFiltration_eq_of_mutual_factor f1 f2]
end

section

variable {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {indexedStep : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → StepBoxUnion g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.HasApproximateProjectivePair sc indexedStep (q α) (S α).prefixAggregate}
  {p : LiftedFiltration L} {s : σ → ℝ} {cS : ℕ}

namespace StepTransferNormBounds

theorem le_of_card_basis_mul_le (w : ShuktaAnalyticData L) {x z : ℝ} (hx : 0 ≤ x) (h : (Fintype.card w.D : ℝ) * x ≤ z) :
    x ≤ z := by
  have h1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_basis_index
  nlinarith


end StepTransferNormBounds

theorem rn_le_mul_sqrt {r a b : ℝ} (ha : 0 ≤ a) (h : r ^ 2 ≤ a ^ 2 * b) : r ≤ a * √b := by
  rw [← Real.sqrt_sq ha, ← Real.sqrt_mul (sq_nonneg a)]
  exact (le_abs_self r).trans (Real.abs_le_sqrt h)

theorem radialNorm_weighted_pairPartition_le {z : ℝ} {A : σ → Type} [∀ α, Fintype (A α)] [∀ α, Nonempty (A α)]
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hA : ∀ α, Real.log (Fintype.card (A α)) ≤ z) {s' : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s' α ≤ s₀)
    {Γ : σ → Type} (F : ∀ α, modularBasisCoordinates w.D (q α) × A α → Γ α) (X : DigitSampleSpace → ∀ α, modularBasisCoordinates w.D (q α))
    (Rx : DigitSampleSpace → ∀ α, A α) (hU : IsLocallyUniform (commonRefinement X Rx)) :
    radialNorm (finsetBoxFold Finset.univ fun α => s' α • kernelPartitionFiltration w.W (fun ω => F α (X ω α, Rx ω α))) ≤ s₀ * √(2 * Fintype.card σ * z) := by
  have hZ : IsLocallyUniform fun ω α => (X ω α, Rx ω α) :=
    DigitProbabilityLemmas.locally_uniform_comp_equiv hU (Equiv.arrowProdEquivProdArrow _ _ _).symm
  have hL α := ((locally_uniform_pi_iff.mp hZ).1 α).1
  have hD α : IsDeterminedBy (fun ω => F α (X ω α, Rx ω α)) fun ω => (X ω α, Rx ω α) := fun ω ω' h => by simp_all
  have hK α := Loc.local_of_determined_by (hL α) (hD α)
  have hc α := And.intro ((partitionFiltration_replication_bound (W := w.W) (hK α)).smul (s' α))
    ((fixed_over_variable_is_closed_cone _).1.smul (s' α) _ ((partitionFiltration_fixed_by_stabilizer (W := w.W) (hK α)).mono (hD α)))
  refine rn_le_mul_sqrt s₀.2 ?_
  rw [(box_pair_exchange_identity (h := w.toNumberFieldLocalShuktaData) (locally_uniform_pi_iff.mp hZ).2 hc hc).2.1]
  refine (Finset.sum_le_card_nsmul _ _ (s₀ ^ 2 * (2 * z)) fun α _ => ?_).trans_eq (by simp; ring)
  have := (entropy_le_of_fiber_imp (hL α) (hD α)).trans (entropy_le_log_fintype_card (hL α))
  rw [Fintype.card_prod, w.card_modular_basis_coordinates, Nat.cast_mul, Nat.cast_pow,
    Real.log_mul (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne _))) (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Real.log_pow] at this
  rw [radial_norm_smul, mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (s' α).2 (hs α) 2) (by linarith [norm_sq_partitionFiltration (W := w.W) (hK α), hq α, hA α]) (sq_nonneg _) (sq_nonneg _)


/-- Combines quadratic-step, linear-step, and coarse coordinate tuples into coordinates modulo D α * h ^ 2. -/
def assembleShiftedModulusCoords (ST : StepTruncationTransferData w sc g indexedStep S hi q J p s cS) (V₀ : DigitSampleSpace → ∀ _ : σ, modularBasisCoordinates w.D (ST.h ^ 2))
    (H : DigitSampleSpace → ∀ _ : σ, modularBasisCoordinates w.D ST.h) (Lt : DigitSampleSpace → ∀ α, modularBasisCoordinates w.D (ST.D α)) :
    DigitSampleSpace → ∀ α, modularBasisCoordinates w.D (ST.D α * ST.h ^ 2) :=
  fun ω α j => (((V₀ ω α j + (((H ω α j).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α + (Lt ω α j).val : ℕ) :
    ZMod (ST.D α * ST.h ^ 2))

/-- Box sum of unshifted and shifted projective lifts together with the scaled partition filtration on auxiliary coordinates. -/
def bundledStepTransferLift (ST : StepTruncationTransferData w sc g indexedStep S hi q J p s cS) (s₀ : ℝ≥0) (G : DigitSampleSpace → ST.StepTransferCoordTuple) : w.W.M.F :=
  (w.weightedProjectiveBox ST.unshiftedLiftPair (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α) ⊞₂
      w.weightedProjectiveBox ST.shiftedLiftPair (fun α => (s α).toNNReal)
        (fun α ω => assembleShiftedModulusCoords ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α)) ⊞₂
    s₀ • kernelPartitionFiltration w.W G

/-- Fano error term associated with the refined scale of a step-truncation transfer datum. -/
def stepTransferFanoError (ST : StepTruncationTransferData w sc g indexedStep S hi q J p s cS) : ℝ :=
  fanoBound (2 * (4 * (sc.T ^ 40)⁻¹) + 2 * ST.refinedScale.τ) ST.refinedScale.T

/-- Establishes equivariance, replication boundedness, and coordinate support for the bundled step-transfer filtration. -/
theorem equivariant_and_supported_bundledLift (ST : StepTruncationTransferData w sc g indexedStep S hi q J p s cS) (s₀ : ℝ≥0) :
    Eqv (bundledStepTransferLift ST s₀) ∧ ∀ G : DigitSampleSpace → ST.StepTransferCoordTuple, IsLocallyUniform G → IsNonpositiveOnFixedPoints (bundledStepTransferLift ST s₀ G) ∧ IsFixedOverVariable G (bundledStepTransferLift ST s₀ G) := by
  refine ⟨fun r G hG => ?_, fun G hG => ?_⟩ <;> have hu := DigitProbabilityLemmas.locally_uniform_fst_of_pair hG <;>
    have hy := ModularCarryUniformity.uniform_shifted_combinedBlock hG <;> unfold bundledStepTransferLift
  · rw [smul_box_eq, smul_box_eq, smul_comm r s₀, smul_partitionFiltration r hG.1]
    congr 2
    exacts [w.equivariant_weightedProjectiveBox _ _ r _ hu, w.equivariant_weightedProjectiveBox _ _ r _ hy]
  · have hC := w.toNumberFieldLocalShuktaData.toExt.replication_bound_smul_box
    have hK := (fixed_over_variable_is_closed_cone (X := w.W.M.F) G).1
    exact ⟨hC.2.1 _ _ (hC.2.1 _ _ (w.replicationBound_weightedProjectiveBox _ _ hu) (w.replicationBound_weightedProjectiveBox _ _ hy))
        ((partitionFiltration_replication_bound hG.1).smul _),
      hK.box _ (hK.box _ ((w.coordSupported_weightedProjectiveBox _ _ hu).mono fun ω ω' h => by simp only [assembleShiftedModulusCoords, h]) _
        ((w.coordSupported_weightedProjectiveBox _ _ hy).mono fun ω ω' h => by simp only [assembleShiftedModulusCoords, h])) _
        (hK.smul _ _ (partitionFiltration_fixed_by_stabilizer hG.1))⟩

theorem radialNorm_projectiveBox_le_three_T (ST : StepTruncationTransferData w sc g indexedStep S hi q J p s cS)
    (hStepBoxUpperCutoff : ∀ α, (S α).BoundedLevel (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (hMaxWeightLeBetaMulT : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T) (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (hX : IsLocallyUniform fun ω α => X α ω) :
    radialNorm (w.boxDigitPatternLifts J X) ≤ 3 * sc.T := by
  have hT := sc.hundred_le_scale
  have hX' := (locally_uniform_pi_iff.mp hX).1
  have hc α := And.intro ((J α).replication_bound _ (hX' α)) ((J α).fix _ (hX' α))
  have : radialNorm (w.boxDigitPatternLifts J X) ^ 2 ≤ Fintype.card σ * (4 * sc.T) := by
    rw [ShuktaAnalyticData.boxDigitPatternLifts, (box_pair_exchange_identity (h := w.toNumberFieldLocalShuktaData) (locally_uniform_pi_iff.mp hX).2 hc hc).2.1]
    refine (Finset.sum_le_card_nsmul _ _ (4 * sc.T) fun α _ => ?_).trans_eq (by simp)
    nlinarith [mul_self_le_mul_self (radial_norm_nonneg _) ((J α).radial_norm_le_support_radius w (hX' α)), Real.sq_sqrt (by linarith : 0 ≤ sc.T)]
  exact le_of_sq_le_sq (this.trans (by nlinarith)) (by positivity)

theorem radialNorm_unshifted_and_shifted_le (ST : StepTruncationTransferData w sc g indexedStep S hi q J p s cS)
    (hStepBoxUpperCutoff : ∀ α, (S α).BoundedLevel (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (hMaxWeightLeBetaMulT : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T)
    (U : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (ST.intermModulus α)) (hU : IsLocallyUniform fun ω α => U α ω)
    (Y : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (ST.D α * ST.h ^ 2)) (hY : IsLocallyUniform fun ω α => Y α ω) :
    radialNorm (w.weightedProjectiveBox ST.unshiftedLiftPair (fun α => (s α).toNNReal) U) ≤ s₀ * √(2 * Fintype.card σ * z) ∧
      radialNorm (w.weightedProjectiveBox ST.shiftedLiftPair (fun α => (s α).toNNReal) Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
  have hT := sc.hundred_le_scale
  have hs0 α : 0 ≤ s α := by
    rcases hs α with h | ⟨h, -⟩
    · exact h.ge
    · exact (div_pos g.base_scale_pos (by linarith)).le.trans h
  have hs' α : (s α).toNNReal ≤ s₀ := Real.toNNReal_le_iff_le_coe.mpr (hs₀ α)
  have h41 : 100 ≤ sc.T ^ 41 := hT.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hlog α : 1 ≤ Real.log (q α) := by
    have := (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (NeZero.one_le (n := ST.intermModulus α)))).trans (ST.interm_mul_pow_le_q α)
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have he : 100 * ST.refinedScale.e * ST.refinedScale.T ≤ 1 := by
    rw [ST.e'', ST.refinedScale_params_eq.2.2.2.2]
    have h3 : sc.T ^ 3 ≤ sc.T ^ 30 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : 200 ≤ sc.T ^ 2 := by nlinarith
    have h4 : 200 * sc.T ≤ sc.T ^ 2 * sc.T := by nlinarith
    rw [show 100 * (sc.T ^ 30)⁻¹ * (2 * sc.T) = 200 * sc.T / sc.T ^ 30 by field_simp; ring, div_le_one (by positivity)]
    linarith [show sc.T ^ 2 * sc.T = sc.T ^ 3 by ring]
  have hg α k : logProfilePairing ST.refinedScale.n (shiftedStepBoxProfile g (S α) (hi α) (s α) p.1.P (s α) k)
      (shiftedStepBoxProfile g (S α) (hi α) (s α) p.1.P (s α) k) + 100 * ST.refinedScale.e * ST.refinedScale.T ≤ 2 * z := by
    have h := shiftedStepBoxProfile_admissible sc.n g p.1.P (S α) (hi α) (hf α) (hs0 α) le_rfl k
    rw [ST.refinedScale_params_eq.2.1]
    linarith [logProfilePairing_self_le_mul_K_eta (n := sc.n) h.2.1 h.2.2 h.1.1, ST.level_mul_K_eta_le_log_q α,
      StepTransferNormBounds.le_of_card_basis_mul_le w (by linarith [hlog α]) (hq α), hlog α]
  refine ⟨rn_le_mul_sqrt s₀.2 ((w.radialNorm_sq_weightedProjectiveBox_le _ hs' hU).trans ?_),
    rn_le_mul_sqrt s₀.2 ((w.radialNorm_sq_weightedProjectiveBox_le _ hs' hY).trans ?_)⟩ <;>
    exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun α _ => hg α _).trans_eq (by simp; ring)) (sq_nonneg _)

theorem radialNorm_quotientBox_and_bundled_le (ST : StepTruncationTransferData w sc g indexedStep S hi q J p s cS)
    (hStepBoxUpperCutoff : ∀ α, (S α).BoundedLevel (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (hMaxWeightLeBetaMulT : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (hOneLeModulusDenom : ∀ α, 1 ≤ Ω α) {auxiliaryFiberFamily : σ → Type} [∀ α, Fintype (auxiliaryFiberFamily α)]
    [∀ α, Nonempty (auxiliaryFiberFamily α)] [∀ α, DecidableEq (auxiliaryFiberFamily α)] (statusFlagWeight : ∀ α, Real.log (Fintype.card (auxiliaryFiberFamily α)) ≤ z)
    (X : DigitSampleSpace → ∀ α, modularBasisCoordinates w.D (q α)) (Rx : DigitSampleSpace → ∀ α, auxiliaryFiberFamily α) (G : DigitSampleSpace → ST.StepTransferCoordTuple)
    (hU : IsLocallyUniform (commonRefinement (commonRefinement X Rx) G)) :
    radialNorm ((finsetBoxFold Finset.univ fun α => (s α).toNNReal • kernelPartitionFiltration w.W
              (fun ω => (Ideal.Quotient.mk 𝔫 (w.liftBasisVariable indexedStep (fun o => X o α) ω), optionalClassCode (Ω α) (X ω α), Rx ω α))) ⊞₂
            bundledStepTransferLift ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) ∧
      radialNorm (bundledStepTransferLift ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) := by
  have hG := DigitProbabilityLemmas.locally_uniform_snd_of_pair hU
  obtain ⟨ha, hb⟩ := radialNorm_unshifted_and_shifted_le ST hStepBoxUpperCutoff hf hP hσ hs hs₀ hMaxWeightLeBetaMulT hq hz _
    (DigitProbabilityLemmas.locally_uniform_fst_of_pair hG) _ (ModularCarryUniformity.uniform_shifted_combinedBlock hG)
  have hF : radialNorm (kernelPartitionFiltration w.W G) ≤ 2 * √(Fintype.card σ * z) := by
    refine rn_le_mul_sqrt zero_le_two ?_
    rw [norm_sq_partitionFiltration hG.1]
    refine (entropy_le_log_fintype_card hG.1).trans ?_
    have hT := sc.hundred_le_scale
    have h0 α : (0 : ℝ) < ST.intermModulus α * (ST.h ^ 2 * (ST.h * ST.D α)) := by
      have := NeZero.pos (ST.intermModulus α); have := NeZero.pos ST.h; have := NeZero.pos (ST.D α); positivity
    have : (Fintype.card ST.StepTransferCoordTuple : ℝ) = ∏ α, ((ST.intermModulus α : ℝ) * (ST.h ^ 2 * (ST.h * ST.D α))) ^ Fintype.card w.D := by
      simp only [StepTruncationTransferData.StepTransferCoordTuple, Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const,
        Finset.card_univ, mul_pow, Finset.prod_mul_distrib]
      push_cast
      ring
    rw [this, Real.log_prod fun α _ => (pow_pos (h0 α) _).ne']
    refine (Finset.sum_le_card_nsmul _ _ (4 * z) fun α _ => ?_).trans_eq (by simp; ring)
    have hD : (1 : ℝ) ≤ ST.D α := Nat.one_le_cast.2 NeZero.one_le
    have h41 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ (by linarith)
    have : 1 * (ST.h * ST.D α : ℝ) * 1 ≤ sc.T ^ 3 * (ST.h * ST.D α) * sc.T ^ 41 := by gcongr <;> exact one_le_pow₀ (by linarith)
    have hhD : (ST.h : ℝ) * ST.D α ≤ q α := by linarith [ST.cube_mul_h_mul_D_le_q α]
    have := (le_mul_of_one_le_right (Nat.cast_nonneg _) h41).trans (ST.interm_mul_pow_le_q α)
    have := (le_mul_of_one_le_right (Nat.cast_nonneg _) hD).trans hhD
    have := Real.log_le_log (h0 α) (show _ ≤ (q α : ℝ) ^ 4 from (by gcongr : _ ≤ (q α : ℝ) * (q α ^ 2 * q α)).trans_eq (by ring))
    rw [Real.log_pow] at this ⊢
    push_cast at this
    nlinarith [hq α, (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card w.D)]
  have hB := radialNorm_weighted_pairPartition_le hq statusFlagWeight (fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α))
    (fun α pr => (Ideal.Quotient.mk 𝔫 (liftModularBasisVector (w.binaryFormBasisPolynomial indexedStep) pr.1), optionalClassCode (Ω α) pr.1, pr.2)) X Rx
    (DigitProbabilityLemmas.locally_uniform_fst_of_pair hU)
  have hR : radialNorm (bundledStepTransferLift ST s₀ G) ≤ s₀ * √(2 * Fintype.card σ * z) + s₀ * √(2 * Fintype.card σ * z) + s₀ * (2 * √(Fintype.card σ * z)) :=
    (IsGridStep.projection_comparison_le _ _).trans (add_le_add ((IsGridStep.projection_comparison_le _ _).trans (add_le_add ha hb))
      ((radial_norm_smul _ _).trans_le (mul_le_mul_of_nonneg_left hF s₀.2)))
  have h4 := mul_nonneg s₀.coe_nonneg (Real.sqrt_nonneg (Fintype.card σ * z))
  have h3 := mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨zero_le_two, by norm_num⟩ : √2 ≤ 2) h4
  rw [show √(2 * Fintype.card σ * z) = √2 * √(Fintype.card σ * z) by rw [mul_assoc, Real.sqrt_mul zero_le_two]] at hR hB
  exact ⟨(IsGridStep.projection_comparison_le _ _).trans ((add_le_add hB hR).trans (by linarith)), hR.trans (by linarith)⟩


/-- The lift bounds control the error after scaling by the field constant and the time parameter. -/
theorem field_scaled_error_le_of_lift_bounds (ST : StepTruncationTransferData w sc g indexedStep S hi q J p s cS)
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) {π : 𝓞 L} (hAmbientSizeBound : NumberField.house (π : L) ≤ sc.T) (hW : w.fieldConstant ^ 10 ≤ sc.T) :
    4 * (sc.T ^ 40)⁻¹ ≤ 1 / 4 ∧ (Fintype.card w.D : ℝ) / ST.h ≤ 4 * (sc.T ^ 40)⁻¹ ∧
      2 * (Fintype.card w.D : ℝ) / ST.h ≤ 4 * (sc.T ^ 40)⁻¹ ∧
      (∀ α, Real.log (Fintype.card (modularBasisCoordinates w.D (ST.h * ST.D α))) ≤ ST.refinedScale.T) ∧
      ∀ α (x : modularBasisCoordinates w.D (ST.h * ST.D α)),
        (Fintype.card w.D : ℝ) * basisCoeffMaxAbs (w.binaryFormBasisPolynomial indexedStep) (-(π * liftModularBasisVector (w.binaryFormBasisPolynomial indexedStep) x)) ≤ 4 * (sc.T ^ 40)⁻¹ * q α := by
  have hT := sc.hundred_le_scale
  have h1 : 1 ≤ sc.T := by linarith
  have hb := w.uniform_field_degree_estimates.binary_form_basis_height_bound indexedStep
  have c1 := hb.one_le
  have hdc := hb.card_le
  have hC := (pow_le_pow_right₀ c1 (by norm_num : 4 ≤ 10)).trans hW
  have hh := ST.pow_fortyOne_le_h
  have hd : (Fintype.card w.D : ℝ) / ST.h ≤ (sc.T ^ 40)⁻¹ := by
    rw [div_le_iff₀ ((by positivity : (0:ℝ) < sc.T ^ 41).trans_le hh), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith [(le_self_pow₀ c1 (by norm_num : 4 ≠ 0)).trans hC, (by positivity : (0:ℝ) < sc.T ^ 40)]
  have hq4 α : sc.T ^ 4 * (ST.h * ST.D α) ≤ (sc.T ^ 40)⁻¹ * q α := by
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]; linarith [ST.cube_mul_h_mul_D_le_q α]
  have hε : (0:ℝ) ≤ (sc.T ^ 40)⁻¹ := by positivity
  refine ⟨by linarith [inv_anti₀ (by norm_num) ((by linarith : (16:ℝ) ≤ sc.T).trans (le_self_pow₀ h1 (by norm_num : 40 ≠ 0)))], by linarith, by rw [mul_div_assoc]; linarith, fun α ↦ ?_, fun α x ↦ ?_⟩
  · rw [w.card_modular_basis_coordinates, Nat.cast_pow, Real.log_pow, ST.refinedScale_params_eq.2.2.2.2]
    have := Real.log_le_log (Nat.cast_pos.2 (NeZero.pos (ST.h * ST.D α))) (show ((ST.h * ST.D α : ℕ) : ℝ) ≤ q α by
      push_cast; nlinarith [ST.cube_mul_h_mul_D_le_q α, one_le_pow₀ h1 (n := 44), (by positivity : (0:ℝ) ≤ ST.h * ST.D α)])
    nlinarith [hq α, mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) (Fintype.card w.D))]
  · have hv := (Nat.cast_le (α := ℝ)).2 (basis_max_coeff_lift_lt_modulus (w.binaryFormBasisPolynomial indexedStep) x).le
    have hm := hb.basis_max_coeff_mul_le π (liftModularBasisVector (w.binaryFormBasisPolynomial indexedStep) x)
    simp only [basisCoeffMaxAbs, map_neg, Finsupp.neg_apply, Int.natAbs_neg, Nat.cast_mul] at hm hv ⊢
    calc _ ≤ w.fieldConstant * (w.fieldConstant ^ 3 * sc.T * (ST.h * ST.D α)) := by gcongr; exact hm.trans (by gcongr)
      _ = w.fieldConstant ^ 4 * (sc.T * (ST.h * ST.D α)) := by ring
      _ ≤ sc.T ^ 3 * (sc.T * (ST.h * ST.D α)) := by gcongr; exact hC.trans (le_self_pow₀ h1 (by norm_num))
      _ ≤ _ := by linarith [hq4 α, (by positivity : (0:ℝ) ≤ sc.T ^ 4 * (ST.h * ST.D α))]
end


namespace ShiftedProfileShear
open NumberField


theorem select_shifted_coordinate_eq_off_insert (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) {τ σ : Type} [Fintype τ] [DecidableEq τ]
    [Fintype σ] [DecidableEq σ] (e : τ ≃ σ) {a : σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (ha : ∀ k, IsBoundedDecreasingDigitProfile sc.n (a k)) {V : σ → DigitSampleSpace → 𝓞 L} {x : w.W.M.F} (h : w.HasCenteredDigitBoxLift sc a V x) :
    w.HasCenteredDigitBoxLift sc (fun t : τ × (L ≃ₐ[ℚ] L) => a (e t.1, t.2)) (fun t => V (e t)) x := by
  classical
  refine ⟨h.1, h.2.1, h.2.2.mono _ le_rfl fun P _ hQ E ⟨hu, hm⟩ ↦ ?_⟩
  let e' := Equiv.prodCongr e (Equiv.refl (L ≃ₐ[ℚ] L))
  have hu' : IsLocallyUniform fun o k => E (e'.symm k) o := .of_reindexing (by convert hu) e'.symm.injective
  have hb := ShuktaAnalysis.ShiftedStepProfiles.finset_box_specialFiber_reindex w.toRationalShuktaData P sc.n e' ha hu'
  simp only [Equiv.symm_apply_apply] at hb
  exact (congrArg (dist (w.reducedSubspaceHom P x)) hb).le.trans (hQ _ ⟨by convert hu', fun α τ' ↦ by simpa [e'] using hm (e.symm α) τ'⟩)

theorem loc_sheared_basis_lift (w : ShuktaAnalyticData L) (indexedStep : L ≃ₐ[ℚ] L) {intermModulus modQ2 : ℕ} [NeZero intermModulus] [NeZero modQ2]
    {X : DigitSampleSpace → modularBasisCoordinates w.D intermModulus} {Y : DigitSampleSpace → modularBasisCoordinates w.D modQ2} (h : IsLocallyUniform (commonRefinement X Y)) (π : 𝓞 L) {τ : ℝ}
    (h4 : 4 * (Fintype.card w.D : ℝ) * w.fieldConstant ^ 3 * NumberField.house (π : L) * modQ2 ≤ τ * intermModulus) :
    uniformEventProb (fun ω => w.liftBasisVariable 1 (w.translateBasisVariable indexedStep X fun o => -(π * w.liftBasisVariable indexedStep Y o)) ω ≠
      w.liftBasisVariable 1 X ω + (indexedStep⁻¹ • (-π)) * w.liftBasisVariable 1 Y ω) ≤ τ / 4 := by
  obtain ⟨hX, -, hXY⟩ := locally_uniform_pair_iff.1 h
  have hb := w.uniform_field_degree_estimates.binary_form_basis_height_bound indexedStep
  set B := w.binaryFormBasisPolynomial indexedStep
  set t : DigitSampleSpace → 𝓞 L := fun o => -(π * w.liftBasisVariable indexedStep Y o) with ht
  have hc0 : 0 ≤ w.fieldConstant ^ 3 * NumberField.house (π : L) :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hb.one_le) 3) (NumberField.house_nonneg _)
  have hw := prob_lift_translate_ne_add_le B hX
    (hXY.mono (DigitProbabilityLemmas.determined_by_refl X) (DigitProbabilityLemmas.determined_by_of_comp Y fun y => -(π * liftModularBasisVector B y)))
    fun o => Nat.le_floor (show (basisCoeffMaxAbs B (t o) : ℝ) ≤ w.fieldConstant ^ 3 * NumberField.house (π : L) * modQ2 by
      rw [show basisCoeffMaxAbs B (t o) = basisCoeffMaxAbs B (π * w.liftBasisVariable indexedStep Y o) by simp [ht, basisCoeffMaxAbs]]
      exact (hb.basis_max_coeff_mul_le π _).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (basis_max_coeff_lift_lt_modulus B (Y o)).le) hc0))
  refine le_trans (Shukta.DigitFiltrations.DigitProbability.uniform_event_prob_mono ?_) (hw.trans ?_)
  · intro ω h' heq
    apply h'
    have h1 : w.liftBasisVariable indexedStep (w.translateBasisVariable indexedStep X t) ω = w.liftBasisVariable indexedStep X ω + t ω := heq
    rw [w.lift_basis_variable_eq_galois_smul indexedStep, w.lift_basis_variable_eq_galois_smul indexedStep X] at h1
    have h2 := congrArg (fun z => indexedStep⁻¹ • z) h1
    simp only [inv_smul_smul, smul_add] at h2
    rw [h2, ht]
    simp only [w.lift_basis_variable_eq_galois_smul indexedStep Y, smul_neg, smul_mul', inv_smul_smul, neg_mul]
  rw [div_le_iff₀ (Nat.cast_pos.2 (NeZero.pos intermModulus) : (0 : ℝ) < _)]
  nlinarith [mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hc0 (Nat.cast_nonneg modQ2))) (Nat.cast_nonneg (Fintype.card w.D) : (0 : ℝ) ≤ _)]

def selectShiftedCoordinate (w : ShuktaAnalyticData L) (indexedStep : L ≃ₐ[ℚ] L) (π : 𝓞 L) {σ : Type} [DecidableEq σ] {intermModulus modQ2 : σ → ℕ}
    (A : Finset σ) (U : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (intermModulus α)) (tripleDifferenceQuotient : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (modQ2 α)) :
    ∀ k : σ ⊕ σ, DigitSampleSpace → modularBasisCoordinates w.D (ShuktaAnalysis.ShiftedStepProfiles.shiftedStepIndex intermModulus modQ2 k)
  | .inl β => if β ∈ A then w.translateBasisVariable indexedStep (U β) (fun o => -(π * w.liftBasisVariable indexedStep (tripleDifferenceQuotient β) o)) else U β
  | .inr β => tripleDifferenceQuotient β

/-- The locally uniform input family gives a pairing bound for the shifted step box. -/
theorem shifted_box_pairing_le_of_uniform {ν : Type} (n : ℕ) (g : IsScaledIntegral) (β : L ≃ₐ[ℚ] L) {a : ν → ℕ → ℝ → ℝ≥0}
    (ha : ∀ i, IsBoundedDecreasingDigitProfile n (a i) ∧ g.IsLogGridStepProfile (a i) ∧ ∀ m μ, a i m μ ≤ 1) (t : ν × (L ≃ₐ[ℚ] L)) :
    IsBoundedDecreasingDigitProfile n (singleAutomorphismProfile β a t) ∧ g.IsLogGridStepProfile (singleAutomorphismProfile β a t) ∧ ∀ m μ, singleAutomorphismProfile β a t m μ ≤ 1 := by
  unfold singleAutomorphismProfile
  split
  · apply ha
  exact ⟨ShuktaAnalysis.bounded_decreasing_digit_profile_zero n, by simp [IsScaledIntegral.IsLogGridStepProfile], by simp⟩

end ShiftedProfileShear

theorem step_bound_of_rescaled_profile (hS : HasLocalShearPlaceInvariance L) :
    ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral), w.HasAccurateFieldWindow c sc g →
    ∀ (indexedStep : L ≃ₐ[ℚ] L) (p : LiftedFiltration L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (π : 𝓞 L), p.1.ι π = 0 → NumberField.house (π : L) ≤ sc.T →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card w.D : ℝ) * (2 * Fintype.card σ + 1) ≤ sc.T →
    ∀ (S : σ → StepBoxUnion g) (hi : σ → ℝ), (∀ α, (S α).BoundedLevel (hi α)) → (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (s : σ → ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (intermModulus modQ2 : σ → ℕ) [∀ α, NeZero (intermModulus α)] [∀ α, NeZero (modQ2 α)],
      (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ modQ2 α) → (∀ α, (modQ2 α : ℝ) * sc.T ^ c ≤ intermModulus α) →
      (∀ α, 4 * (Fintype.card w.D : ℝ) * w.fieldConstant ^ 3 * NumberField.house (π : L) * (modQ2 α : ℝ) ≤ sc.τ * intermModulus α) →
      ∑ α, ((Fintype.card w.D : ℝ) * Real.log (intermModulus α) + (Fintype.card w.D : ℝ) * Real.log (modQ2 α)) ≤ sc.T →
    ∀ (U : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (intermModulus α)) (tripleDifferenceQuotient : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (modQ2 α)), IsLocallyUniform (fun ω α => (U α ω, tripleDifferenceQuotient α ω)) →
    ∀ (V : Finset σ → σ ⊕ σ → DigitSampleSpace → 𝓞 L),
      (∀ A k, V A k = w.liftBasisVariable 1 (ShiftedProfileShear.selectShiftedCoordinate w indexedStep π A U tripleDifferenceQuotient k)) →
      (∀ A, ∀ P' ∈ sc.ω.S, ∃ E : (σ ⊕ σ) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P' : ℕ) ^ sc.n),
        w.IsApproximateGaloisResidueFamily P' sc.n (sc.τ / 4) E (V A)) →
    ∀ x : Finset σ → w.W.M.F,
      (∀ A, w.HasCenteredDigitBoxLift sc (singleAutomorphismProfile indexedStep fun k : σ ⊕ σ => k.elim
        (fun α => shiftedStepBoxProfile g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 0)
        (fun α => shiftedStepBoxProfile g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 1)) (V A) (x A)) →
      dist ((w.toPlaceEmbedding p).centeredFiltrationLift ((g.β * sc.T).toNNReal • x ∅))
        ((w.toPlaceEmbedding p).centeredFiltrationLift ((g.β * sc.T).toNNReal • x Finset.univ)) ≤ Fintype.card σ * (g.β / sc.T) :=
  open Real Fintype Finset Equiv DigitProbabilityLemmas ShiftedProfileShear
    GaloisShuktaAnalysis.ShuktaAnalyticData ShuktaAnalysis.ShiftedStepProfiles NumberField in by
  apply hS.imp
  intro c transfer w sc g window t p hP z hz houseBound σ _ _ sizeBound S b level hf s hs
  have betaPos := g.base_scale_pos
  have scaleOne : 1 ≤ sc.T := by linarith [sc.hundred_le_scale]
  have scalePos := one_pos.trans_le scaleOne
  have widthPos := mul_pos betaPos scalePos
  have sBounds i : 0 ≤ s i ∧ s i ≤ g.β * sc.T := by
    clear transfer
    grind [div_pos betaPos scalePos]
  intro M Q m q lower gap shearBound hsum U Y joint V decode residues x hx

  -- Recover the common profile from the lift at the empty set.
  have profiles := shifted_box_pairing_le_of_uniform sc.n g t
    (a := (fun {a} (_ : w.HasCenteredDigitBoxLift sc (singleAutomorphismProfile t a) _ _) ↦ a) (hx ∅)) (by
      rintro (i | i) <;>
        exact shiftedStepBoxProfile_admissible _ _ _ _ _ (hf i) (sBounds i).1 (sBounds i).2 _)
  have bound i := le_trans (single_le_sum (by intros; positivity) (mem_univ i)) hsum
  have logM i := le_of_add_le_of_nonneg_left (bound i) (by positivity)
  have logQ i := le_of_add_le_of_nonneg_right (bound i) (by positivity)

  have nonzero : ∀ k, NeZero (shiftedStepIndex M Q k) := Sum.rec m q
  let C A := selectShiftedCoordinate w t z A U Y
  have pair := (locally_uniform_pi_iff.1 joint).1
  have uniform A : ∀ k, IsLocallyUniform (C A k) := by
    rintro (i | i)
    · rcases locally_uniform_pair_iff.1 (pair i) with ⟨u, -, v⟩
      let B := w.binaryFormBasisPolynomial t
      exact iteInduction (fun _ ↦ (v.shearTransform u fun y ↦
        .addRight (reduceBasisCoords B _ (-(z * liftModularBasisVector B y)))).1) fun _ ↦ u
    exact locally_uniform_snd_of_pair (pair i)

  -- Add one sheared coordinate at a time.
  rw [← card_univ]
  refine' univ.induction_on (by simp) _
  · intro i A hi ih
    have loc B := w.local_lift_modular_basis_variable 1 (uniform B (.inl i)).1
    simp [hi, add_mul]
    refine' le_trans (dist_triangle ..) (add_le_add ih _)
    rcases scale_product_ne_zero_of_pos sc g window.1.2.2.1 sc.cast_levels_le_scaleT
      p.1.P _ _ (level i) (hf i) _ (hs i) with ⟨lo, up, hl, hlu, hu, hw, diffBounds⟩
    let e := shiftedProfilePiece i
    have lift B := select_shifted_coordinate_eq_off_insert w sc e (fun k ↦ (profiles k).1) (hx B)
    -- The split at i gives the two labels and their joint uniformity.
    refine' transfer w sc g window _ Unit _ _ _ _
      ⟨(), t, by
        rw [card_congr e]
        refine' le_trans _ sizeBound
        gcongr 1
        simp
        linarith,
      _, fun k ↦ (profiles (Prod.map e id k)).1, fun _ ↦ (profiles _).2.1, fun _ ↦ (profiles _).2.2, _,
      le_mul_of_one_le_right betaPos.le scaleOne, by
        gcongr
        exact le_self_pow₀ scaleOne two_ne_zero,
      by
        simp [singleAutomorphismProfile]
        exact shiftedStepBoxProfile_interlace_bounds _ _ _ _ _ (sBounds i).1 widthPos,
      by
        simp [singleAutomorphismProfile]
        exact fun m r h ↦ (diffBounds m r h).2,
      fun _ h ↦ by simp [singleAutomorphismProfile, h],
      _, _, _, by
        apply le_exp_of_log_le
        rw [Fintype.card_pi, Nat.cast_prod, log_prod (by intros; positivity)]
        refine' le_trans (sum_le_sum_of_injOn _ Subtype.val_injective.injOn
          (subset_univ _) _ (by intros; positivity)) hsum
        simp [w.card_modular_basis_coordinates, log_mul, log_pow, NeZero.ne],
      by
        apply le_exp_of_log_le
        simpa [w.card_modular_basis_coordinates, log_pow] using logQ i,
      locally_uniform_comp_equiv joint
        (trans (piSplitAt i _) (trans (prodAssoc ..) (prodCongrRight fun _ ↦ prodComm ..))),
      _, fun k ↦ uniform A (e (some k)), by
        rintro ⟨k | k, h, h'⟩ o o' he <;>
          rcases Prod.mk.inj (congrFun he ⟨k, by simp at h h'; assumption⟩) with ⟨hu, hy⟩
        · simp [e, shiftedProfilePiece, C, selectShiftedCoordinate, shiftedStepIndex, ite_apply,
            translateBasisVariable, liftBasisVariable, hu, hy]
        exact hy,
      fun _ _ _ ↦ id, by
        intro k
        rcases e (some k) with l | l
        · exact ⟨le_trans (lower l)
            (le_of_mul_le_of_one_le (gap l) (by positivity) (one_le_pow₀ scaleOne)), logM l⟩
        exact ⟨lower l, logQ l⟩,
      by
        classical
        intro P hp
        rcases residues A P hp with ⟨E, u, v⟩
        exact ⟨_, by
          convert! IsLocallyUniform.of_reindexing (E := E) (by convert u)
            ((e.injective.comp (Option.some_injective _)).prodMap Function.injective_id),
          fun k ↦ decode A _ ▸ v _⟩,
      gap i, logM i⟩ p hP lo up hl hlu hu hw _ 0 (t⁻¹ • -z) _ _ _ _
      _ _ (loc A) (loc (insert i A)) ..
    · intro m r h
      simp [singleAutomorphismProfile] at h
      exact (diffBounds m r h).1
    · simp
    · simp [hz]
    · simpa [house] using scalePos.le
    · refine' le_trans (log_le_sub_one_of_pos (by unfold house; positivity)) _
      simpa [house] using le_trans ((pi_norm_le_iff_of_nonempty _).2 fun φ ↦ norm_embedding_le_house z.1 (φ.comp (t⁻¹ : L ≃ₐ[ℚ] L)) : house ((t⁻¹ • z : 𝓞 L) : L) ≤ house (z : L)) houseBound
    · simp [C, selectShiftedCoordinate, hi, uniformEventProb, shiftedStepIndex]
      linarith [sc.mismatch_tolerance_pos]
    · simpa [C, selectShiftedCoordinate] using!
        loc_sheared_basis_lift w t (pair i) z (shearBound i)
    -- Away from the inserted coordinate both lifts use the same decoder.
    all_goals
      convert! lift _ using 1
      ext (_ | ⟨⟨k | k, h, _⟩⟩ | u) <;>
        simp [e, shiftedProfilePiece, decode, C, selectShiftedCoordinate]
    simp [ne_of_apply_ne _ h]

/-- The intermediate moduli transfer the shifted box estimate to the enlarged scale. -/
theorem shifted_box_bound_of_scale_transfer (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hS : HasLocalShearPlaceInvariance L) :
    ∃ cS : ℕ, ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (indexedStep : L ≃ₐ[ℚ] L) {σ : Type} [Fintype σ]
    [DecidableEq σ] (S : σ → StepBoxUnion g) (hi : σ → ℝ) (q : σ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.HasApproximateProjectivePair sc indexedStep (q α) (S α).prefixAggregate) (p : LiftedFiltration L) (s : σ → ℝ)
    (ST : StepTruncationTransferData w sc g indexedStep S hi q J p s cS),
    (∀ α, (S α).BoundedLevel (hi α)) → (∀ α i, (S α).f i ≤ sc.n) → ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    (Fintype.card σ : ℝ) ≤ sc.T → (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (π : 𝓞 L), p.1.ι π = 0 → π ≠ 0 → NumberField.house (π : L) ≤ sc.T →
      NumberField.house ((π : L)⁻¹) ≤ sc.T →
    ∀ (U : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (ST.intermModulus α)) (tripleDifferenceQuotient : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (ST.D α * ST.h ^ 2)),
      IsLocallyUniform (fun ω α => (U α ω, tripleDifferenceQuotient α ω)) →
      dist ((w.toPlaceEmbedding p).centeredFiltrationLift (w.weightedProjectiveBox ST.unshiftedLiftPair (fun α => (s α).toNNReal) U ⊞₂
          w.weightedProjectiveBox ST.shiftedLiftPair (fun α => (s α).toNNReal) tripleDifferenceQuotient))
        ((w.toPlaceEmbedding p).centeredFiltrationLift (w.weightedProjectiveBox ST.unshiftedLiftPair (fun α => (s α).toNNReal)
            (fun α => w.translateBasisVariable indexedStep (U α) fun o => -(π * w.liftBasisVariable indexedStep (tripleDifferenceQuotient α) o)) ⊞₂
          w.weightedProjectiveBox ST.shiftedLiftPair (fun α => (s α).toNNReal) tripleDifferenceQuotient)) ≤
        Fintype.card σ * g.β / sc.T ^ 3 := by
  refine (step_bound_of_rescaled_profile hS).imp fun c hc ↦ ?_
  intro w sc g t σ _ _ S hi q _ J p s ST hb hf hP hcard hs π hπ _ hh _ U Y hU
  obtain ⟨-, hn, -, -, hT⟩ := ST.cubedScale_params_eq
  have W := ST.cubedScale_admissible
  have h1 : 1 ≤ sc.T := by linarith [sc.hundred_le_scale]
  have h3 : sc.T ≤ ST.sc'.T := by rw [hT]; exact le_self_pow₀ h1 (by norm_num)
  have hβ := g.base_scale_pos
  have hd := w.card_basis_index_le_field_constant
  have hd1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_basis_index
  have hc2 : w.fieldConstant ^ 2 ≤ sc.T := le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by linarith)
    (by rw [← pow_mul]; exact W.2.2.2.trans (hT.trans_le (pow_le_pow_right₀ h1 (by norm_num))))
  have hcD : (Fintype.card w.D : ℝ) ≤ sc.T := by nlinarith
  have h0 := NumberField.house_nonneg (π : L)
  have hτ := ST.sc'.mismatch_tolerance_pos
  let A' (A : Finset σ) α := if α ∈ A then w.translateBasisVariable t (U α) (fun o => -(π * w.liftBasisVariable t (Y α) o)) else U α
  let V A (k : σ ⊕ σ) := k.elim (fun α => w.liftBasisVariable 1 (A' A α)) fun α => w.liftBasisVariable 1 (Y α)
  let F A (k : σ ⊕ σ) := k.elim (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.unshiftedLiftPair α).Y (A' A α))
    fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.shiftedLiftPair α).Y (Y α)
  have hpair A : IsLocallyUniform (fun ω α => (A' A α ω, Y α ω)) := by
    let B := w.binaryFormBasisPolynomial t
    convert DigitProbabilityLemmas.locally_uniform_comp_equiv hU (Equiv.piCongrRight fun α => if α ∈ A then (Equiv.prodComm _ _).trans
      ((Equiv.prodShear (Equiv.refl _) fun y => Equiv.addRight (reduceBasisCoords B _ (-(π * liftModularBasisVector B y)))).trans (Equiv.prodComm _ _))
      else Equiv.refl _) using 2 with ω
    funext α
    by_cases hα : α ∈ A <;> simp [A', B, hα, ShuktaAnalyticData.translateBasisVariable, ShuktaAnalyticData.liftBasisVariable, translateModularCoords]
  have hsl A α := locally_uniform_pair_iff.1 ((locally_uniform_pi_iff.1 (hpair A)).1 α)
  have hres A : ∀ P' ∈ ST.sc'.ω.S, ∃ E : (σ ⊕ σ) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P' : ℕ) ^ ST.sc'.n),
      w.IsApproximateGaloisResidueFamily P' ST.sc'.n (ST.sc'.τ / 4) E (V A) := by
    intro P' hP'
    let Q : σ ⊕ σ → ℕ := Sum.elim ST.intermModulus fun α => ST.D α * ST.h ^ 2
    have _ : ∀ k, NeZero (Q k) := Sum.rec ST.neZero_intermModulus ST.neZero_coarse_mul_h_sq
    have hX : IsLocallyUniform fun ω k => (Sum.rec (A' A) Y k ω : modularBasisCoordinates w.D (Q k)) := by
      convert DigitProbabilityLemmas.locally_uniform_comp_equiv (hpair A) (Δ := ∀ k, modularBasisCoordinates w.D (Q k))
        ⟨fun t k => Sum.rec (fun α => (t α).1) (fun α => (t α).2) k, fun u α => (u (.inl α), u (.inr α)), fun _ => rfl,
          fun u => funext fun k => by cases k <;> rfl⟩ using 2 with ω
      funext k
      cases k <;> rfl
    have hY : (P' : ℝ) ≤ ST.sc'.Y := (ST.sc'.has_bounded_filtration_support P' hP').2
    have hM : (((P' : ℕ) ^ ST.sc'.n : ℕ) : ℝ) ≤ ST.sc'.Y ^ ST.sc'.n := by
      push_cast
      exact pow_le_pow_left₀ (by positivity) hY _
    have hτ1 : ST.sc'.τ ≤ 1 := ST.τ''.2.2.2.trans (inv_le_one_of_one_le₀ (one_le_pow₀ h1))
    have hthr k : 4 * (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n ≤ ST.sc'.τ * (Q k : ℝ) := by
      rcases k with α | α
      · exact (ST.four_card_mul_Y_pow_le_tau α).trans (mul_le_mul_of_nonneg_left
          ((le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (h1.trans h3))).trans (ST.coarse_mul_pow_le_interm α)) hτ.le)
      · exact ST.four_card_mul_Y_pow_le_tau α
    obtain ⟨N, hN, hNQ⟩ : ∃ N : ℕ, 4 * (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n ≤ N * ST.sc'.τ ∧ ∀ k, N ≤ Q k :=
      ⟨_, (div_le_iff₀ hτ).1 (Nat.le_ceil _), fun k => Nat.ceil_le.2 ((div_le_iff₀ hτ).2 (by linarith [hthr k]))⟩
    have hYn : (0 : ℝ) ≤ ST.sc'.Y ^ ST.sc'.n := pow_nonneg ((Nat.cast_nonneg _).trans hY) _
    have hPN : (P' : ℕ) ^ ST.sc'.n ≤ N := by exact_mod_cast (show ((P' : ℕ) : ℝ) ^ ST.sc'.n ≤ N by push_cast at hM; nlinarith)
    obtain ⟨E, hE⟩ := w.exists_uniform_galois_digit_reductions (W.2.2.1.2.1 (Finset.mem_coe.2 hP')) ST.sc'.n N hPN hNQ _ hX
    have hε : (Fintype.card w.D : ℝ) * ((P' : ℕ) ^ ST.sc'.n : ℕ) / N ≤ ST.sc'.τ / 4 :=
      (div_le_iff₀ (by exact_mod_cast (pow_pos P'.2.pos _).trans_le hPN)).2 (by nlinarith [mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ Fintype.card w.D)])
    refine ⟨E, hE.1, fun k τ' => ?_⟩
    cases k <;> exact (hE.2 _ τ').trans hε
  have key := hc w ST.sc' g W t p (hP.trans h3) π hπ (hh.trans h3) σ
    (by rw [hT]; nlinarith [mul_le_mul hcD (show (2 * Fintype.card σ + 1 : ℝ) ≤ 3 * sc.T by linarith) (by positivity) (by linarith), sq_nonneg sc.T, sc.hundred_le_scale])
    S hi hb (hn ▸ hf) s
    (fun α => (hs α).imp_right fun h => ⟨(div_le_div_of_nonneg_left hβ.le (by linarith) h3).trans h.1, h.2.trans (mul_le_mul_of_nonneg_left h3 hβ.le)⟩)
    ST.intermModulus (fun α => ST.D α * ST.h ^ 2) ST.cubedScale_pow_le_coarse ST.coarse_mul_pow_le_interm
    (fun α => by
      refine le_trans ?_ (ST.four_cube_mul_coarse_le_tau α)
      have hX : (0 : ℝ) ≤ ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (pow_nonneg (by linarith : (0 : ℝ) ≤ w.fieldConstant) 3)) (mul_nonneg h0 hX),
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc2 2) (mul_nonneg h0 hX),
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (sq_nonneg sc.T)) hX])
    ST.sum_log_moduli_le_cubedT U Y hU V (fun A k => by cases k <;> rfl) hres (fun A => finsetBoxFold Finset.univ (F A))
    fun A => ST.combined_shifted_lifts_approx (A' A) Y (fun α => (hsl A α).1) (fun α => (hsl A α).2.1)
  have : w.W.IsDense := w.toNumberFieldLocalShuktaData.toExt.extended_filtered_system_is_dense
  have hcen := w.toNumberFieldLocalShuktaData.toExt.replication_bound_smul_box.2.2
  have hsc : 0 < g.β * ST.sc'.T := mul_pos hβ (by linarith)
  have hsplit A : (g.β * ST.sc'.T).toNNReal • finsetBoxFold Finset.univ (F A) =
      w.weightedProjectiveBox ST.unshiftedLiftPair (fun α => (s α).toNNReal) (A' A) ⊞₂ w.weightedProjectiveBox ST.shiftedLiftPair (fun α => (s α).toNNReal) Y := by
    obtain ⟨K, hK, hmem, -⟩ := exists_flat_cone_of_indep_family (W := w.W)
      (jointly_indep_sum_of_pairs (Z := A' A) (Z' := Y) (locally_uniform_pi_iff.1 (hpair A)).2 fun α => (hsl A α).2.2) (x := F A) fun k => by
      rcases k with α | α
      · exact ⟨hcen _ _ ((ST.unshiftedLiftPair α).replication_bound _ (hsl A α).1), (fixed_over_variable_is_closed_cone (X := w.W.M.F) (A' A α)).1.smul _ _ ((ST.unshiftedLiftPair α).fix _ (hsl A α).1)⟩
      · exact ⟨hcen _ _ ((ST.shiftedLiftPair α).replication_bound _ (hsl A α).2.1), (fixed_over_variable_is_closed_cone (X := w.W.M.F) (Y α)).1.smul _ _ ((ST.shiftedLiftPair α).fix _ (hsl A α).2.1)⟩
    rw [step_box_bounds_of_admissible hK hmem, smul_box_distrib, smul_box_fold_finset, smul_box_fold_finset]
    simp only [F, ShuktaAnalyticData.weightedProjectiveBox, Sum.elim_inl, Sum.elim_inr, smul_smul, ← Real.toNNReal_mul hsc.le, mul_div_cancel₀ _ hsc.ne']
  rw [hsplit, hsplit] at key
  simp only [A', Finset.notMem_empty, Finset.mem_univ, ↓reduceIte] at key
  exact key.trans_eq (by rw [hT]; ring)


section

variable (w : ShuktaAnalyticData L) {sc : DigitApproximationScales} {β : L ≃ₐ[ℚ] L}

private theorem tau_le_hundredth (sc : DigitApproximationScales) : sc.τ ≤ 1 / 100 := by
  have hT := sc.hundred_le_scale
  have h : sc.e / sc.T ≤ sc.e := div_le_self sc.entropy_drop_pos.le (by linarith)
  have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.entropy_drop_pos.le (by linarith)
  linarith [sc.mismatch_le_error_ratio_pow, sc.errorParam_le_one_div_hundred, pow_le_of_le_one h0 (by linarith [sc.errorParam_le_one_div_hundred]) (by norm_num : 4 ≠ 0)]

/-- The lower bound on the weight normalizer controls the contribution of the approximation parameters. -/
private theorem normalizer_bound_of_ratio_pow {e r Λ N : ℝ} (he : 0 < e) (hr : 10 ^ 4 ≤ r) (hEnumerationBound : 1 ≤ e * r)
    (hΛ : r ^ 20 ≤ Λ) (hN : N ≤ 10 ^ 5 * r ^ 7) : N / (e ^ 2 / (24 * r ^ 2) * Λ) ≤ 1 / 4 := by
  have hr0 : 0 < r := by linarith
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  rw [div_le_iff₀ (by positivity)]
  have h2 : r ^ 20 ≤ (e * r) ^ 2 * Λ := hΛ.trans (le_mul_of_one_le_left hΛ0.le (one_le_pow₀ hEnumerationBound))
  have hK : r ^ 16 / 96 ≤ 1 / 4 * (e ^ 2 / (24 * r ^ 2) * Λ) := by
    rw [show 1 / 4 * (e ^ 2 / (24 * r ^ 2) * Λ) = (e * r) ^ 2 * Λ / (96 * r ^ 4) by field_simp; ring, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have h9 : (10 : ℝ) ^ 36 ≤ r ^ 9 := (by norm_num : (10 : ℝ) ^ 36 = (10 ^ 4) ^ 9).trans_le (pow_le_pow_left₀ (by norm_num) hr 9)
  have : 10 ^ 5 * r ^ 7 ≤ r ^ 16 / 96 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left h9 (pow_pos hr0 7).le, pow_pos hr0 7]
  linarith

/-- The field constant and cutoff bounds control the weighted logarithmic growth by a power of the approximation ratio. -/
private theorem weighted_log_growth_le_ratio_pow {d c G logGrowthCutoff e r : ℝ} (hr : 10 ^ 4 ≤ r) (he : 0 < e) (hinv : 1 / e ≤ r)
    (hdr : d ≤ r) (hc0 : 0 ≤ c) (hCardMulLoEq : c ≤ r) (hRequiredSideCondition : 0 ≤ G) (hDegreeBoundLeRatio : G ≤ r) (hGrowthLeRatioSq : G ≤ r ^ 2)
    (hLogGrowthCutoffNonneg : 0 ≤ logGrowthCutoff) (hLogGrowthCutoffLe : logGrowthCutoff ≤ r ^ 2) :
    d * (G + (G + c * (G + 1) + 10 * c * (G + logGrowthCutoff + 1) * Real.log (r ^ 2)) +
      c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e)) ≤ 10 ^ 5 * r ^ 7 := by
  have hr0 : 0 < r := by linarith
  have h1r : 1 ≤ r := by linarith
  have hr1 : 1 ≤ r ^ 2 := one_le_pow₀ h1r
  have hl : Real.log (r ^ 2) ≤ 2 * r := by
    rw [Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos hr0]
  have hl0 : 0 ≤ Real.log (r ^ 2) := Real.log_nonneg hr1
  have h2 : c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) = 18 * r ^ 4 * (c * (1 / e)) := by field_simp; ring
  have hA : 0 ≤ G + (G + c * (G + 1) + 10 * c * (G + logGrowthCutoff + 1) * Real.log (r ^ 2)) + c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) := by
    linarith [mul_nonneg hc0 (by linarith : 0 ≤ G + 1), mul_nonneg (mul_nonneg hc0 (by linarith : 0 ≤ G + logGrowthCutoff + 1)) hl0,
      mul_nonneg (mul_nonneg hc0 (by positivity : (0 : ℝ) ≤ 3 * r ^ 2)) (by positivity : (0 : ℝ) ≤ 2 * (3 * r ^ 2) / e)]
  have hB : G + (G + c * (G + 1) + 10 * c * (G + logGrowthCutoff + 1) * Real.log (r ^ 2)) + c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) ≤ 100 * r ^ 6 := by
    linarith [le_self_pow₀ h1r (by norm_num : 6 ≠ 0), pow_le_pow_right₀ h1r (by norm_num : 2 ≤ 6), pow_le_pow_right₀ h1r (by norm_num : 4 ≤ 6),
      mul_le_mul hCardMulLoEq (by linarith : G + 1 ≤ r + 1) (by linarith) hr0.le,
      mul_le_mul (mul_le_mul hCardMulLoEq (by linarith : G + logGrowthCutoff + 1 ≤ 3 * r ^ 2) (by linarith) hr0.le) hl hl0 (by positivity),
      mul_le_mul_of_nonneg_left (mul_le_mul hCardMulLoEq hinv (by positivity) hr0.le) (by positivity : (0 : ℝ) ≤ 18 * r ^ 4)]
  linarith [mul_le_mul_of_nonneg_right hdr hA, mul_le_mul_of_nonneg_left hB hr0.le, pow_pos hr0 7]

theorem ShuktaAnalyticData.reduced_shear_bound_of_approx_uniform {q intermModulus : ℕ} [NeZero q] [NeZero intermModulus] {b a : ℕ → ℝ → ℝ≥0}
    (J : w.HasApproximateProjectivePair sc β q b) (unshiftedLiftPair : w.HasApproximateProjectivePair sc β intermModulus a) {Z X : DigitSampleSpace → modularBasisCoordinates w.D q} {U₀ : DigitSampleSpace → modularBasisCoordinates w.D intermModulus}
    (hZU : IsLocallyUniform (commonRefinement Z U₀)) (hX : IsLocallyUniform X) {τ₀ : ℝ} (h0 : 0 ≤ τ₀) (h14 : τ₀ ≤ 1 / 4)
    (hXZU : uniformEventProb (fun ω => w.liftBasisVariable β X ω ≠ w.liftBasisVariable β Z ω + w.liftBasisVariable β U₀ ω) ≤ τ₀)
    {y₁ y₂ wz : w.W.M.F} (hda : dist y₁ (unshiftedLiftPair.Y U₀) ≤ sc.e)
    (hwz : dist wz (unshiftedLiftPair.Y U₀ ⊞₂ kernelPartitionFiltration w.W Z) ≤ 3 * sc.e) {P : Nat.Primes} (hP : P ∈ sc.ω.S)
    (h1 : ∀ E : DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.IsApproximateUniformReduction P sc.n sc.τ E (w.liftBasisVariable β X) →
      dist (w.reducedSubspaceHom P (J.Y X)) (w.toRationalShuktaData.specialFiberDigitFiltration P sc.n b E) ≤ sc.e)
    (h2 : ∀ E : DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.IsApproximateUniformReduction P sc.n sc.τ E (w.liftBasisVariable β U₀) →
      dist (w.reducedSubspaceHom P (unshiftedLiftPair.Y U₀)) (w.toRationalShuktaData.specialFiberDigitFiltration P sc.n a E) ≤ sc.e)
    (h3 : dist (w.reducedSubspaceHom P wz) (w.reducedSubspaceHom P y₁ ⊞₂ w.reducedSubspaceHom P y₂) ≤ sc.e)
    (h4 : dist (w.reducedSubspaceHom P y₂) (kernelPartitionFiltration (w.A.res P) Z) ≤ sc.e) :
    dist (w.reducedSubspaceHom P (J.Y X)) (w.reducedSubspaceHom P (unshiftedLiftPair.Y U₀ ⊞₂ kernelPartitionFiltration w.W Z)) ^ 2 ≤
      radialNorm (J.Y X) ^ 2 + radialNorm (unshiftedLiftPair.Y U₀ ⊞₂ kernelPartitionFiltration w.W Z) ^ 2 - 2 * logProfilePairing sc.n b a +
        2 * (sc.e * radialNorm (unshiftedLiftPair.Y U₀ ⊞₂ kernelPartitionFiltration w.W Z) +
          (7 * sc.e + 4 * fanoBound (2 * τ₀ + 2 * sc.τ) sc.T) * (radialNorm (J.Y X) + sc.e)) := by
  obtain ⟨hZ, hU, hI⟩ := locally_uniform_pair_iff.1 hZU
  have hSp := J.prime_support_in_coordinates hP
  have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h7 := sc.ω.seven_le_supported_prime P hP
  obtain ⟨hlo, hY⟩ := sc.has_bounded_filtration_support P hP
  have hPY : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) hY _
  have hτ := sc.mismatch_tolerance_pos
  have hY0 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) hPY
  have hD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_basis_index
  have hrd a := w.prime_power_residue_eq_tower_hom hSp sc.n a
  obtain ⟨F, hF⟩ := w.exists_approx_uniform_reduction hSp (n := sc.n) (β := β) hX
  have hFu : w.IsApproximateUniformReduction P sc.n sc.τ F (w.liftBasisVariable β X) := hF.mono (by
    rw [div_le_iff₀ (by exact_mod_cast NeZero.pos q)]
    nlinarith [J.hat])
  obtain ⟨j, hj⟩ := w.exists_basis_residue_is_unit hSp β sc.n
  have hτ1 := tau_le_hundredth sc
  have hM : (0 : ℝ) < intermModulus := by exact_mod_cast NeZero.pos intermModulus
  have hPU : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.τ * intermModulus := by nlinarith [unshiftedLiftPair.hat]
  obtain ⟨B, hBl, hBi, hBe⟩ := exists_residue_shift_of_indep (w.binaryFormBasisPolynomial β) (w.primePowerResidueHom P hSp sc.n)
    ⟨j, by rwa [hrd] at hj⟩ hU hZ.1 hI.symm (by exact_mod_cast (show (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ intermModulus by nlinarith))
  have hBu : w.IsApproximateUniformReduction P sc.n sc.τ B (w.liftBasisVariable β U₀) := ⟨hBl, by simp only [hrd]; exact hBe.trans ((div_le_iff₀ hM).2 hPU)⟩
  set κ : modularBasisCoordinates w.D q → ZMod ((P : ℕ) ^ sc.n) := fun c => w.readIndexedCoordinate P sc.n (liftModularBasisVector (w.binaryFormBasisPolynomial β) c) with hκ
  have hpr : uniformEventProb (fun ω => B ω + κ (Z ω) - F ω ≠ 0) ≤ τ₀ + 2 * sc.τ := by
    refine (DigitFiltrationStabilizerProjection.eventProb_le_add_of_covered (C := fun ω => F ω ≠ w.readIndexedCoordinate P sc.n (w.liftBasisVariable β X ω) ∨
      w.liftBasisVariable β X ω ≠ w.liftBasisVariable β Z ω + w.liftBasisVariable β U₀ ω) hBu.2 (DigitFiltrationStabilizerProjection.eventProb_le_add_of_covered hFu.2 hXZU
      fun ω h h' h'' => h''.elim h h') fun ω hB hC => ?_).trans (by linarith)
    push Not at hB hC ⊢
    rw [hB, hC.1, hC.2, map_add]
    simp only [hκ, ShuktaAnalyticData.liftBasisVariable]
    abel
  have hlog : Real.log (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.T := by
    push_cast
    rw [Real.log_pow]
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast P.2.pos) hY) (Nat.cast_nonneg (α := ℝ) sc.n), sc.depth_mul_log_endpoint_le]
  have hFano := entropy_le_fano_of_local_mismatch (DigitProbability.loc_map_pair (DigitProbability.loc_map_pair hBu.1.1 hZ.1 fun u z => u + κ z) hFu.1.1 fun u v => u - v)
    hpr h0 h14 hτ.le hτ1 hlog
  set d : (w.A.res P).M.F := w.toRationalShuktaData.specialFiberDigitFiltration P sc.n b F
  set K := kernelPartitionFiltration (w.A.res P) Z
  set c : (w.A.res P).M.F := w.toRationalShuktaData.specialFiberDigitFiltration P sc.n a F ⊞₂ K
  set e : (w.A.res P).M.F := w.toRationalShuktaData.specialFiberDigitFiltration P sc.n a B
  have hSub : dist (e ⊞₂ K) c ≤ 4 * fanoBound (2 * τ₀ + 2 * sc.τ) sc.T := (w.toRationalShuktaData.dist_special_fiber_shear_le_entropy P h7 unshiftedLiftPair.prefixAggregate
    unshiftedLiftPair.le_one hZ.1 κ hBu.1 hBi hFu.1 (DigitFiltrationStabilizerProjection.shift hBu.1 hBi fun ω ω' h => by simp only [h]).1).trans (by linarith)
  have hG : logProfilePairing sc.n b a ≤ conePairing d c :=
    w.toRationalShuktaData.special_fiber_shear_pairing_bound P h7 (by exact_mod_cast hlo) unshiftedLiftPair.prefixAggregate J.prefixAggregate unshiftedLiftPair.supp J.supp hFu.1 hZ.1
  set u := w.reducedSubspaceHom P (J.Y X)
  set v := w.reducedSubspaceHom P (unshiftedLiftPair.Y U₀ ⊞₂ kernelPartitionFiltration w.W Z)
  set r := w.reducedSubspaceHom P y₁
  have hu : dist u d ≤ sc.e := h1 F hFu
  have hv : dist v c ≤ 7 * sc.e + 4 * fanoBound (2 * τ₀ + 2 * sc.τ) sc.T := by
    linarith [(w.dist_reduced_subspace_hom_le P _ _).trans ((dist_comm _ _).trans_le hwz), (w.dist_reduced_subspace_hom_le P _ _).trans hda, h2 B hBu,
      ConeCalculus.dist_box_le_sum_dist r (w.reducedSubspaceHom P y₂) e K, dist_triangle r (w.reducedSubspaceHom P (unshiftedLiftPair.Y U₀)) e,
      dist_triangle4 v (w.reducedSubspaceHom P wz) (r ⊞₂ w.reducedSubspaceHom P y₂) (e ⊞₂ K), dist_triangle v (e ⊞₂ K) c]
  have hun : radialNorm u = radialNorm (J.Y X) := (w.reduced_subspace_hom_mean_norm hSp _).2
  have hvn : radialNorm v = radialNorm (unshiftedLiftPair.Y U₀ ⊞₂ kernelPartitionFiltration w.W Z) := (w.reduced_subspace_hom_mean_norm hSp _).2
  have hdn : radialNorm d ≤ radialNorm (J.Y X) + sc.e := by
    unfold radialNorm at hun ⊢
    linarith [dist_triangle d u 0, dist_comm d u]
  have p1 : dist d u * radialNorm v ≤ sc.e * radialNorm (unshiftedLiftPair.Y U₀ ⊞₂ kernelPartitionFiltration w.W Z) := by
    rw [hvn, dist_comm]
    exact mul_le_mul_of_nonneg_right hu dist_nonneg
  have p2 : dist c v * radialNorm d ≤ (7 * sc.e + 4 * fanoBound (2 * τ₀ + 2 * sc.τ) sc.T) * (radialNorm (J.Y X) + sc.e) := by
    rw [dist_comm]
    exact mul_le_mul hv hdn dist_nonneg (by linarith [dist_nonneg (x := v) (y := c)])
  have hd : dist u v ^ 2 = radialNorm u ^ 2 + radialNorm v ^ 2 - 2 * conePairing u v := by unfold conePairing; ring
  rw [hd, hun, hvn]
  linarith [cone_pairing_sub_le_norm_mul_dist d u v, cone_pairing_sub_le_norm_mul_dist c v d, ConeCalculus.cone_pairing_comm c d, ConeCalculus.cone_pairing_comm v d]

set_option maxHeartbeats 800000 in
/-- A uniform primewise estimate gives the comparison for the rational box approximation. -/
private theorem ShuktaAnalyticData.rational_box_comparison_of_prime_bounds {q intermModulus : ℕ} [NeZero q] [NeZero intermModulus] {b a : ℕ → ℝ → ℝ≥0} (J : w.HasApproximateProjectivePair sc β q b)
    (hc : w.fieldConstant ≤ sc.T) (unshiftedLiftPair : w.HasApproximateProjectivePair sc β intermModulus a) {Z X : DigitSampleSpace → modularBasisCoordinates w.D q} {U₀ : DigitSampleSpace → modularBasisCoordinates w.D intermModulus}
    (hZU : IsLocallyUniform (commonRefinement Z U₀)) (hX : IsLocallyUniform X) {τ₀ : ℝ} (hMismatchToleranceNonneg : τ₀ ≤ 1 / 4)
    (hAdditiveInputMismatchLe : uniformEventProb (fun o => w.liftBasisVariable β X o ≠ w.liftBasisVariable β Z o + w.liftBasisVariable β U₀ o) ≤ τ₀) :
    logProfilePairing sc.n b a - 1000 * √sc.T * (sc.e + fanoBound (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      conePairing (J.Y X) (unshiftedLiftPair.Y U₀ ⊞₂ kernelPartitionFiltration w.W Z) := by
  obtain ⟨hAuxiliaryInputUniform, hPartitionCoverOrFactorization, -⟩ := locally_uniform_pair_iff.1 hZU
  have integerNodeProjectiveConv : Loc Z := hAuxiliaryInputUniform.1
  have hω : w.HasFiniteSupportBound sc.ω := J.prime_support_in_coordinates
  have he := sc.entropy_drop_pos
  have hT := sc.hundred_le_scale
  have hTopPowFourLeG := sc.scale_le_size_bound
  have hτ := sc.mismatch_tolerance_pos
  have he1 := sc.errorParam_le_one_div_hundred
  have hτ1 := tau_le_hundredth sc
  have hInitialMismatchNonneg : 0 ≤ τ₀ := (DigitProbability.uniform_event_prob_nonneg _).trans hAdditiveInputMismatchLe
  set sqrtTime := √sc.T
  have hSqrtTimeSqEq : sqrtTime ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have hScaleComparisonBound : 10 ≤ sqrtTime := Real.le_sqrt_of_sq_le (by linarith)
  set φ := fanoBound (2 * τ₀ + 2 * sc.τ) sc.T with hFanoErrorDef
  have hFunctionalOnStep : 0 ≤ φ := Real.sqrt_nonneg _
  have hFanoErrorLeTwoSqrtTime : φ ≤ 2 * sqrtTime := by
    rw [hFanoErrorDef, fanoBound, ← Real.sqrt_sq (by linarith : 0 ≤ 2 * sqrtTime)]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.binEntropy_le_log_two (p := 2 * τ₀ + 2 * sc.τ), Real.log_two_lt_d9,
      mul_le_mul_of_nonneg_right (show 2 * τ₀ + 2 * sc.τ ≤ 1 by linarith) (show 0 ≤ sc.T by linarith)])
  set x := J.Y X
  set z := unshiftedLiftPair.Y U₀ ⊞₂ kernelPartitionFiltration w.W Z
  have hx2 : radialNorm x ≤ 2 * sqrtTime := J.radial_norm_le_support_radius w hX
  have hSecondConstraint : radialNorm (unshiftedLiftPair.Y U₀) ≤ 2 * sqrtTime := unshiftedLiftPair.radial_norm_le_support_radius w hPartitionCoverOrFactorization
  have hFirstEntropyBound : H Z ≤ sc.T := by
    rw [IsLocallyUniform.H hAuxiliaryInputUniform, w.card_modular_basis_coordinates, Nat.cast_pow, Real.log_pow]
    exact J.log_modulus_le_budget
  have hf : radialNorm (kernelPartitionFiltration w.W Z) ≤ sqrtTime := by
    rw [← Real.sqrt_sq (show 0 ≤ radialNorm (kernelPartitionFiltration w.W Z) from dist_nonneg), norm_sq_partitionFiltration integerNodeProjectiveConv]
    exact Real.sqrt_le_sqrt hFirstEntropyBound
  have hz3 : radialNorm z ≤ 3 * sqrtTime := by
    have h := ConeCalculus.dist_box_le_sum_dist (unshiftedLiftPair.Y U₀) (kernelPartitionFiltration w.W Z) 0 0
    rw [ConeCalculus.box_zero_right] at h
    show dist z 0 ≤ _
    unfold radialNorm at hSecondConstraint hf
    linarith
  have hx0 : 0 ≤ radialNorm x := dist_nonneg
  have hNormNonneg : 0 ≤ radialNorm z := dist_nonneg
  obtain ⟨hr, hRatioBoundForNormalizer, hGrowthLeRatioSq, hLogGrowthCutoffLe, -, hδ, hScaleLowerBound⟩ := approximation_ratio_bounds (by linarith : 100 ≤ sc.G) he he1
  have hHG : H Z ≤ sc.G ^ 2 := by nlinarith only [hFirstEntropyBound, hTopPowFourLeG, hT]
  have hGrowthLeRatioDivHundred : sc.G ≤ sc.G / sc.e / 100 := by
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ he]
    nlinarith only [he1, hTopPowFourLeG, hT]
  have hAnalyticConstantBound : w.fieldConstant ≤ sc.G / sc.e / 100 := hc.trans (hTopPowFourLeG.trans hGrowthLeRatioDivHundred)
  have hUniformConstantNonneg : 0 ≤ w.fieldConstant := le_trans (Nat.cast_nonneg _) w.card_basis_index_le_field_constant
  have hApproximationBudgetLe : w.fieldConstant * (sc.G + 1) ≤ (sc.G / sc.e) ^ 2 := by
    nlinarith only [mul_le_mul hAnalyticConstantBound (by linarith : sc.G + 1 ≤ sc.G / sc.e / 100 + 1) (by linarith) (by linarith), hr]
  have hWitnessProperty : w.fieldConstant ≤ (sc.G / sc.e) ^ 2 := by nlinarith only [hAnalyticConstantBound, hr]
  obtain ⟨noisePartitionApprox, hyf, hyd, hNoiseApproxGoodPrimeBound⟩ := exists_rational_partition_approx w integerNodeProjectiveConv (σ := sc.G) (δ := sc.e) (by linarith) he
    (by linarith) hHG
  obtain ⟨baseFiltrationApprox, hya, hda⟩ := unshiftedLiftPair.approx U₀ hPartitionCoverOrFactorization
  have hΛ : ((sc.G / sc.e) ^ 2) ^ 10 ≤ sc.ω.Λ := by rw [← pow_mul]; exact sc.weight_normalizer_ge_error_ratio
  obtain ⟨wz, hwz, hRationalBoxApproxDistLe, hProjectionGoodPrimeEstimate⟩ := exists_rational_box_approx w sc.ω hω (S := (sc.G / sc.e) ^ 2) (δ := sc.e) hScaleLowerBound hWitnessProperty
    hδ (by linarith) hGrowthLeRatioSq hLogGrowthCutoffLe hGrowthLeRatioSq hApproximationBudgetLe hΛ hya hyf
  have hApproxBoxDistLeThreeError : dist wz z ≤ 3 * sc.e := by
    have h := ConeCalculus.dist_box_le_sum_dist baseFiltrationApprox noisePartitionApprox (unshiftedLiftPair.Y U₀) (kernelPartitionFiltration w.W Z)
    linarith [dist_triangle wz (baseFiltrationApprox ⊞₂ noisePartitionApprox) z]
  set ρ := sc.e * radialNorm z + (7 * sc.e + 4 * φ) * (radialNorm x + sc.e) with hAuxiliaryErrorScaleDef
  set Q := radialNorm x ^ 2 + radialNorm z ^ 2 - 2 * logProfilePairing sc.n b a + 2 * ρ with hSquaredDistBudgetDef
  have hN := PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison sc.ω (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison sc.ω (J.names X hX) (unshiftedLiftPair.names U₀ hPartitionCoverOrFactorization)) hProjectionGoodPrimeEstimate
  have hN2 : sc.ω.HasSmallExceptionalPrimeWeight (sc.e + sc.e + sc.e) fun P => dist (w.reducedSubspaceHom P x) (w.reducedSubspaceHom P z) ^ 2 ≤ Q :=
    PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono sc.ω hN le_rfl fun P hP h =>
      w.reduced_shear_bound_of_approx_uniform J unshiftedLiftPair hZU hX hInitialMismatchNonneg hMismatchToleranceNonneg hAdditiveInputMismatchLe hda hApproxBoxDistLeThreeError hP h.1.1 h.1.2 h.2.1 (hNoiseApproxGoodPrimeBound P (hω hP))
  have hWeightNonnegative : 0 ≤ Q := by
    obtain ⟨P, hP, hPQ⟩ := PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exists sc.ω hN2 (by linarith)
    exact (sq_nonneg _).trans hPQ
  set r := sc.G / sc.e
  have hr0 : 0 < r := by linarith
  have h1r : 1 ≤ r := by linarith
  set logGrowthCutoff := 20 * sc.G * (1 + Real.log (sc.G / sc.e)) with hLogGrowthCutoffDef
  have hLogGrowthCutoffNonneg : 0 ≤ logGrowthCutoff := by
    have : 0 ≤ Real.log r := Real.log_nonneg h1r
    rw [hLogGrowthCutoffDef]
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hS : sc.G + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hS' : sc.G + logGrowthCutoff + sc.e + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hK : 0 < sc.e ^ 2 / (24 * r ^ 2) := by positivity
  have hinv : 1 / sc.e ≤ r := by rw [div_le_iff₀ he]; linarith
  have hDegreeBoundLeRatio : sc.G ≤ r := by linarith
  have hFieldConstantLeRatio : w.fieldConstant ≤ r := by linarith
  have hdr : (Fintype.card w.D : ℝ) ≤ r := w.card_basis_index_le_field_constant.trans hFieldConstantLeRatio
  have hPolynomialBudgetBound := weighted_log_growth_le_ratio_pow hr he hinv hdr hUniformConstantNonneg hFieldConstantLeRatio (by linarith) hDegreeBoundLeRatio hGrowthLeRatioSq hLogGrowthCutoffNonneg hLogGrowthCutoffLe
  have hNormalizerBoundFromRatio := normalizer_bound_of_ratio_pow he hr hRatioBoundForNormalizer sc.weight_normalizer_ge_error_ratio hPolynomialBudgetBound
  have hd := w.dist_le_of_most_reductions_close (J.approx X hX) ⟨wz, hwz, hApproxBoxDistLeThreeError⟩ he hS hS' hK sc.ω hω
    (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono sc.ω hN2 le_rfl fun P hP h => Real.le_sqrt_of_sq_le h) (by linarith)
  rw [show 8 * (3 * r ^ 2) * (sc.e ^ 2 / (24 * r ^ 2)) = sc.e ^ 2 by field_simp; ring, Real.sqrt_sq he.le] at hd
  have hd' : dist x z ≤ √Q + 17 * sc.e := by linarith
  have hRequiredSideCondition := log_ratio_bound_for_approximation sc.n b a
  have hEnlargedRadiusBound : sc.e * radialNorm z ≤ sc.e * (3 * sqrtTime) := mul_le_mul_of_nonneg_left hz3 he.le
  have hErrorParameterBound : (7 * sc.e + 4 * φ) * (radialNorm x + sc.e) ≤ (7 * sc.e + 4 * φ) * (2 * sqrtTime + sc.e) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hρ : ρ ≤ 17 * (sc.e * sqrtTime) + 7 * sc.e ^ 2 + 8 * (φ * sqrtTime) + 4 * (sc.e * φ) := by linarith
  have hTimeErrorComparison : sc.e * sqrtTime ≤ sqrtTime / 100 := by nlinarith only [he1, hScaleComparisonBound]
  have hSecondLevelBound : sc.e ^ 2 ≤ sc.e * sqrtTime := by nlinarith only [he, he1, hScaleComparisonBound]
  have hFanoMulErrorLeMulSqrtTime : sc.e * φ ≤ φ * sqrtTime := by nlinarith only [he1, hScaleComparisonBound, hFunctionalOnStep]
  have hFanoMulSqrtTimeLeTwoTime : φ * sqrtTime ≤ 2 * sqrtTime ^ 2 := by nlinarith only [hFanoErrorLeTwoSqrtTime, hScaleComparisonBound]
  have hScaleLowerComparison : sqrtTime ≤ sqrtTime ^ 2 / 10 := by nlinarith only [hScaleComparisonBound]
  have hPowFourLe : radialNorm x ^ 2 ≤ 4 * sqrtTime ^ 2 := by nlinarith only [hx2, hx0]
  have hBoxNormSqLeNineTime : radialNorm z ^ 2 ≤ 9 * sqrtTime ^ 2 := by nlinarith only [hz3, hNormNonneg]
  have hSquaredBudgetLeSevenSqrtTimeSq : Q ≤ (7 * sqrtTime) ^ 2 := by
    rw [hSquaredDistBudgetDef]
    nlinarith only [hPowFourLe, hBoxNormSqLeNineTime, hρ, hRequiredSideCondition, hTimeErrorComparison, hSecondLevelBound, hFanoMulErrorLeMulSqrtTime, hFanoMulSqrtTimeLeTwoTime, hScaleLowerComparison, hScaleComparisonBound]
  have hsq : √Q ≤ 7 * sqrtTime := (Real.sqrt_le_sqrt hSquaredBudgetLeSevenSqrtTimeSq).trans_eq (Real.sqrt_sq (by linarith))
  have hSquaredApproximationBound : dist x z ^ 2 ≤ (√Q + 17 * sc.e) ^ 2 := pow_le_pow_left₀ dist_nonneg hd' 2
  have hPointwiseFormula : (√Q + 17 * sc.e) ^ 2 = Q + 34 * (sc.e * √Q) + 289 * sc.e ^ 2 := by
    linear_combination Real.sq_sqrt hWeightNonnegative
  have hCutoffErrorComparison : sc.e * √Q ≤ 7 * (sc.e * sqrtTime) := by nlinarith only [hsq, he]
  unfold conePairing
  have hErrorMulSqrtTimeNonneg : 0 ≤ sc.e * sqrtTime := by positivity
  have hFanoMulSqrtTimeNonneg : 0 ≤ φ * sqrtTime := mul_nonneg hFunctionalOnStep (by linarith)
  linarith only [hSquaredDistBudgetDef, hSquaredApproximationBound, hPointwiseFormula, hCutoffErrorComparison, hρ, hSecondLevelBound, hFanoMulErrorLeMulSqrtTime, hErrorMulSqrtTimeNonneg, hFanoMulSqrtTimeNonneg]
end

section

variable (w : ShuktaAnalyticData L)

/-- The mismatch bound controls the energy of the shifted profile. -/
theorem shift_energy_le_of_mismatch {sc : DigitApproximationScales} {β : L ≃ₐ[ℚ] L} {q intermModulus : ℕ} [NeZero q] [NeZero intermModulus] {b a : ℕ → ℝ → ℝ≥0}
    (J : w.HasApproximateProjectivePair sc β q b) (hc : w.fieldConstant ≤ sc.T) (unshiftedLiftPair : w.HasApproximateProjectivePair sc β intermModulus a) (s : ℝ≥0) {Z X : DigitSampleSpace → modularBasisCoordinates w.D q}
    {U₀ : DigitSampleSpace → modularBasisCoordinates w.D intermModulus} (hZU : IsLocallyUniform (commonRefinement Z U₀)) (hX : IsLocallyUniform X) {τ₀ : ℝ} (hMismatchToleranceNonneg : τ₀ ≤ 1 / 4)
    (hAdditiveInputMismatchLe : uniformEventProb (fun o => w.liftBasisVariable β X o ≠ w.liftBasisVariable β Z o + w.liftBasisVariable β U₀ o) ≤ τ₀) :
    s * logProfilePairing sc.n b a - 10000 * s * √sc.T * (sc.e + fanoBound (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      conePairing (J.Y X) (s • unshiftedLiftPair.Y U₀ ⊞₂ s • kernelPartitionFiltration w.W Z) := by
  rw [← ConeCalculus.smul_box_distrib, ConeCalculus.cone_pairing_smul_right]
  have hφ : 0 ≤ fanoBound (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  linarith [mul_le_mul_of_nonneg_left (w.rational_box_comparison_of_prime_bounds J hc unshiftedLiftPair hZU hX hMismatchToleranceNonneg hAdditiveInputMismatchLe) s.coe_nonneg,
    mul_nonneg (mul_nonneg s.coe_nonneg (Real.sqrt_nonneg sc.T)) (add_nonneg sc.entropy_drop_pos.le hφ)]
open Shukta.MetricCone

theorem ShuktaAnalyticData.HasNearbyRationalFiltration.smul {x : w.W.M.F} {R B e : ℝ} (h : w.HasNearbyRationalFiltration x R B e) (c : ℝ≥0) :
    w.HasNearbyRationalFiltration (c • x) (c * R) (c * B) (c * e) := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨c • y, hy.smul c, by rw [MetricCone.dist_scale_cone_points]; gcongr⟩

/-- The scaled comparison and its error bound control the pairing. -/
theorem pairing_bound_of_scaled_comparison {x : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hn : radialNorm (w.W.F x) ≤ N) : w.HasNearbyRationalFiltration (w.W.F x) (10 * N ^ 2 / e) (w.fieldConstant * (N + 1)) e := by
  set z := w.W.F x
  have hm : totalValuation (w.W.M.Sub Unit) = 1 := by rw [RankedSubspaceSystem.total_valuation_eq_total_mass]; exact w.W.mass
  have hδ : (0 : ℝ) < e / 4 := by positivity
  set a : ℝ≥0 := ⟨7 * N ^ 2 / e, by positivity⟩
  have ha : (a : ℝ) = 7 * N ^ 2 / e := rfl
  set u := (z.discretizeLevels (e / 4) 0 hδ).truncateRange a
  obtain ⟨hfin, hD⟩ := w.uniform_field_degree_estimates.discretized_realization_degree_bound x (e / 4) 0 hδ a hx
  have hl := (ValuedFiltration.lipschitzWith_truncate_range a).dist_le_mul (z.discretizeLevels (e / 4) 0 hδ) z
  have hr := ValuedFiltration.dist_discretize_le_grid_mul_sqrt_val hδ (θ := 0) z
  rw [hm, Real.sqrt_one, mul_one, dist_comm] at hr
  simp only [NNReal.coe_one, one_mul] at hl
  have h1 : dist u (z.truncateRange a) ≤ e / 4 := hl.trans hr
  have hc := (realization_has_gaussian_moment_bounds (W := w.W) hx).opposite_truncation_dist_eq hn
    (by rw [← NNReal.coe_pos, ha]; positivity : (0 : ℝ≥0) < a) (k := 2) (by norm_num)
  rw [show (a : ℝ) ^ 2 * (2 * (2 : ℕ) * N ^ 2 / (a : ℝ) ^ 2) ^ 2 = (4 * e / 7) ^ 2 by rw [ha]; field_simp; ring] at hc
  have h2 : dist z (z.truncateRange a) ≤ 4 * e / 7 := by nlinarith [dist_nonneg (x := z) (y := z.truncateRange a)]
  have h3 := dist_triangle u (z.truncateRange a) z
  rw [dist_comm (z.truncateRange a) z] at h3
  obtain ⟨hc1, hc2⟩ := centered_dist_le_dist hm u (w.W.realization_mean_zero_and_norm hx).1
  refine ⟨u.centerBySlopeMoment, (Ext.IsRat.centerBySlopeMoment hfin (truncate_has_bounded_slope_range a _)).mono ?_ ?_, by linarith⟩
  · rw [ha]
    linarith [show 7 * N ^ 2 / e + 3 * N ^ 2 / e = 10 * N ^ 2 / e by ring, show e ≤ 3 * N ^ 2 / e by rw [le_div_iff₀ he]; nlinarith]
  · exact hD.trans (mul_le_mul_of_nonneg_left (by linarith) (le_trans (by positivity) (ShuktaAnalyticData.card_basis_index_le_field_constant w)))

theorem scaled_comparison_norm_le {Γ : Type} {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hH : H Z ≤ N ^ 2) : w.HasNearbyRationalFiltration (kernelPartitionFiltration w.W Z) (10 * N ^ 2 / e) (w.fieldConstant * (N + 1)) e := by
  have hn : radialNorm (kernelPartitionFiltration w.W Z) ≤ N := by
    nlinarith [norm_sq_partitionFiltration (W := w.W) integerNodeProjectiveConv, radial_norm_nonneg (kernelPartitionFiltration w.W Z)]
  exact pairing_bound_of_scaled_comparison w (kernel_partition_admissible_of_local integerNodeProjectiveConv) hN he he1 hn

theorem dist_scaled_comparison_le_of_error (B : DigitBlock) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hn : radialNorm (B.negateInput w.W) ≤ N) :
    w.HasNearbyRationalFiltration (B.negateInput w.W) (10 * N ^ 2 / e) (w.fieldConstant * (N + 1)) e := by
  have h := _root_.dist_smul B.g (w.W.F (IndexedPartitionFiltration.negUnitStepFiltration ⊤ B.I)) 0
  rw [digit_smul_zero] at h
  obtain ⟨y, hy, hd⟩ := pairing_bound_of_scaled_comparison w (digit_complement_input_admissible B.I) hN he he1 (h.symm.trans_le hn)
  exact ⟨B.g • y, ShuktaAnalyticData.IsRat.g w hy B.g, (_root_.dist_smul B.g y _).trans_le hd⟩

/-- The error bound gives a choice of scale for the lifted comparison. -/
theorem exists_scaled_lift_of_error_bound (p : LiftedFiltration L) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, DigitSampleSpace → Γ j} (integerNodeProjectiveConv : IsIndependentDigitFamily Z)
    (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : w.reduceFiltration p (spliceConfig w.W Z t) = spliceConfig (w.A.res p.1.P) Z t := by
  classical
  set W := w.W
  set ζ := spliceConfig W Z t
  set μ := spliceConfig (w.A.res p.1.P) Z t
  have hKL : ∃ α : L, α ≠ 0 ∧ α ≠ 1 := ⟨2, two_ne_zero, by norm_num⟩
  have hKP : ∃ α : primeFieldAlgClosure p.1.P, α ≠ 0 ∧ α ≠ 1 := by
    obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (primeFieldAlgClosure p.1.P))
    exact ⟨α, by simpa using hα⟩
  have hFull : ∀ j, w.reduceFiltration p (kernelPartitionFiltration W (Z j)) = kernelPartitionFiltration (w.A.res p.1.P) (Z j) := fun j =>
    NumberFieldLocalShuktaData.reduce_realized_filtration w.toNumberFieldLocalShuktaData p _ (kernel_partition_admissible_of_local (hL j))
  have hζ : radialNorm ζ ^ 2 = ∑ j, (t j : ℝ) * t j * H (Z j) := by
    rw [← cone_pairing_self]; exact fourier_convolution_restriction W hKL integerNodeProjectiveConv hL t t
  have hμ : radialNorm μ ^ 2 = ∑ j, (t j : ℝ) * t j * H (Z j) := by
    rw [← cone_pairing_self]; exact fourier_convolution_restriction (w.A.res p.1.P) hKP integerNodeProjectiveConv hL t t
  have hj : ∀ j, conePairing ζ (kernelPartitionFiltration W (Z j)) = t j * H (Z j) := by
    intro j
    have h := fourier_convolution_restriction W hKL integerNodeProjectiveConv hL t (Pi.single j 1)
    rw [spliceConfig_single_eq_smul, one_smul] at h
    rw [h, Finset.sum_eq_single j] <;> simp +contextual [Pi.single_apply]
  have hip : ∑ j, (t j : ℝ) * t j * H (Z j) ≤ conePairing (w.reduceFiltration p ζ) μ := by
    calc ∑ j, (t j : ℝ) * t j * H (Z j) = ∑ j, (t j : ℝ) * conePairing ζ (kernelPartitionFiltration W (Z j)) :=
          Finset.sum_congr rfl fun j _ => by rw [hj]; ring
      _ ≤ ∑ j, (t j : ℝ) * conePairing (w.reduceFiltration p ζ) (w.reduceFiltration p (kernelPartitionFiltration W (Z j))) := by
          gcongr; exact SubspaceReduction.reduceFiltration_norm_eq (w.res p) _ _
      _ = ∑ j, conePairing (w.reduceFiltration p ζ) (t j • kernelPartitionFiltration (w.A.res p.1.P) (Z j)) :=
          Finset.sum_congr rfl fun j _ => by rw [hFull j, cone_pairing_smul_right]
      _ ≤ conePairing (w.reduceFiltration p ζ) μ := pairing_finset_box_fold _ _ _
  have hd : dist (w.reduceFiltration p ζ) μ ^ 2 ≤ 0 := by
    rw [MetricCone.dist_sq_eq_norm_sq_sub_pairing, (NumberFieldLocalShuktaData.reduceFiltration_mean_eq w.toNumberFieldLocalShuktaData p _).2, hζ, hμ]; linarith
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := w.reduceFiltration p ζ) (y := μ)])
end

section

variable (w : ShuktaAnalyticData L) {sc : DigitApproximationScales}

theorem ShuktaAnalyticData.HasApproximateProjectivePair.prime_pow_div_le {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.HasApproximateProjectivePair sc β q a)
    {P : Nat.Primes} (hP : P ∈ sc.ω.S) : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ := by
  have hPY := (sc.has_bounded_filtration_support P hP).2
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_basis_index
  rw [div_le_iff₀ (Nat.cast_pos.2 (NeZero.pos q))]
  push_cast
  nlinarith [J.hat, pow_le_pow_left₀ (by positivity) hPY sc.n, pow_nonneg ((by positivity : (0:ℝ) ≤ P).trans hPY) sc.n]

theorem ShuktaAnalyticData.exists_approximate_projective_pair {x x' : w.W.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.HasNearbyRationalFiltration x R B e)
    (hx' : w.HasNearbyRationalFiltration x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : PrimeWeightDistribution) (hω : w.HasFiniteSupportBound ω) (h : ω.HasSmallExceptionalPrimeWeight ε fun P => dist (w.reducedSubspaceHom P x) (w.reducedSubspaceHom P x') ≤ η)
    (hε : ε + (Fintype.card w.D : ℝ) * (B + B' + w.fieldConstant * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    (radialNorm x ^ 2 + radialNorm x' ^ 2 - (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2) / 2 ≤ conePairing x x' := by
  show _ ≤ (radialNorm x ^ 2 + radialNorm x' ^ 2 - dist x x' ^ 2) / 2
  linarith [pow_le_pow_left₀ dist_nonneg (w.dist_le_of_most_reductions_close hx hx' hδ hS hS' hK ω hω h hε) 2]

theorem ShuktaAnalyticData.HasApproximateProjectivePair.radial_norm_le_of_projective_pair {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.HasApproximateProjectivePair sc β q a) {X : DigitSampleSpace → modularBasisCoordinates w.D q} (hX : IsLocallyUniform X) {Γ : Type} {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) :
    sc.ω.HasSmallExceptionalPrimeWeight sc.e fun P => dist (w.reducedSubspaceHom P (J.Y X)) (w.reducedSubspaceHom P (kernelPartitionFiltration w.W Z)) ≤
      sc.e + √((radialNorm (J.Y X) + sc.e) ^ 2 + H Z) := by
  refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono _ (J.names X hX) le_rfl fun P hP hQ => ?_
  have hSp := J.prime_support_in_coordinates hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, hE⟩ := w.exists_approx_uniform_reduction hSp (n := sc.n) (β := β) hX
  set c : (w.A.res P).M.F := w.toRationalShuktaData.specialFiberDigitFiltration P sc.n a E
  have h1 : dist (w.reducedSubspaceHom P (J.Y X)) c ≤ sc.e := hQ E (hE.mono (J.prime_pow_div_le w hP))
  have : 0 ≤ conePairing c (kernelPartitionFiltration (w.A.res P) Z) := w.toRationalShuktaData.approx_projective_pair_of_prime_bounds P J.prefixAggregate hE.unitIntervalMeasure integerNodeProjectiveConv
  have hnc : radialNorm c ≤ radialNorm (J.Y X) + sc.e :=
    ((dist_triangle_left c 0 _).trans (add_le_add h1 (w.reduced_subspace_hom_mean_norm hSp (J.Y X)).2.le)).trans_eq (add_comm _ _)
  rw [w.reduced_subspace_hom_partition hSp integerNodeProjectiveConv]
  have hdc : dist c (kernelPartitionFiltration (w.A.res P) Z) ≤ √((radialNorm (J.Y X) + sc.e) ^ 2 + H Z) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_eq_norm_sq_sub_pairing]
    nlinarith [radial_norm_nonneg c, (norm_sq_partitionFiltration integerNodeProjectiveConv : radialNorm (kernelPartitionFiltration (w.A.res P) Z) ^ 2 = H Z)]
  exact (dist_triangle _ c _).trans (add_le_add h1 hdc)
end

section
open scoped ENNReal
open Shukta.MetricCone Shukta.DigitFiltrations.DigitProbabilityLemmas Shukta.DigitFiltrations.DigitProbability


theorem exists_independent_remainder_decoder (w : ShuktaAnalyticData L) {β : L ≃ₐ[ℚ] L} {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {q : ℕ} [NeZero q] {X : DigitSampleSpace → modularBasisCoordinates w.D q} (hX : IsLocallyUniform X) (hm : (P : ℕ) ^ n ≤ q) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : DecidableEq Θ) (_ : Nonempty Θ) (E : DigitSampleSpace → ZMod ((P : ℕ) ^ n))
      (Q : DigitSampleSpace → Θ) (dec : ZMod ((P : ℕ) ^ n) × Θ → modularBasisCoordinates w.D q),
      Function.Injective dec ∧ IsLocallyUniform (commonRefinement E Q) ∧
        w.IsApproximateUniformReduction P n ((((P : ℕ) ^ n : ℕ) : ℝ) / q) E (w.liftBasisVariable β X) ∧
        uniformEventProb (fun o => X o ≠ dec (E o, Q o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q := by
  have hX' : IsLocallyUniform fun o (_ : Unit) => X o := locally_uniform_comp_equiv hX (Equiv.funUnique Unit _).symm
  obtain ⟨Θ, hF, hD, hN, E, Q, dec, hinj, hR, hU, -, hpr⟩ := exists_uniform_remainder_quotient_split w (β := β) (q := fun _ => q) hX'
    (local_const_variable ()) (indep_const_of_local hX'.1) hP fun _ => hm
  have hUp : IsLocallyUniform (commonRefinement (E ()) (Q ())) := locally_uniform_comp_equiv hU (Equiv.piUnique _)
  exact ⟨_, hF (), hD (), hN (), E (), Q (), dec (), hinj (), hUp, ⟨locally_uniform_fst_of_pair hUp, (uniform_event_prob_mono fun o h e => h (by
    show E () o = w.readIndexedCoordinate P n (liftModularBasisVector (w.binaryFormBasisPolynomial β) (X o)); rw [e, hR])).trans (hpr ())⟩, hpr ()⟩

theorem ShuktaAnalyticData.HasApproximateProjectivePair.projective_pair_dist_le_on_special_fiber (w : ShuktaAnalyticData L) {sc : DigitApproximationScales} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} (J : w.HasApproximateProjectivePair sc β q a) {X : DigitSampleSpace → modularBasisCoordinates w.D q} (hX : IsLocallyUniform X) {P : Nat.Primes}
    (hP : P ∈ sc.ω.S)
    (hQ : ∀ E : DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.IsApproximateUniformReduction P sc.n sc.τ E (w.liftBasisVariable β X) →
      dist (w.reducedSubspaceHom P (J.Y X)) (w.toRationalShuktaData.specialFiberDigitFiltration P sc.n a E) ≤ sc.e) :
    ∃ E : DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n), dist (w.reducedSubspaceHom P (J.Y X)) (w.toRationalShuktaData.specialFiberDigitFiltration P sc.n a E) ≤ sc.e ∧
      |conePairing (kernelPartitionFiltration (w.A.res P) X) (w.toRationalShuktaData.specialFiberDigitFiltration P sc.n a E) - logTotalValuation sc.n a| ≤
        (radialNorm (J.Y X) + sc.e) * (4 * sc.e / sc.T) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hSp := J.prime_support_in_coordinates hP
  have hT := sc.hundred_le_scale
  have he := sc.entropy_drop_pos
  have he1 := sc.error_le_scale_bound
  have hτ := sc.mismatch_le_error_ratio_pow
  have hW := J.prime_pow_div_le w hP
  have hx : sc.e / sc.T ≤ 1 / 100 := by rw [le_div_iff₀ (by positivity)] at he1; rw [div_le_iff₀ (by positivity)]; nlinarith
  have h4 : (sc.e / sc.T) ^ 4 ≤ 1 / 2 := (pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans (by linarith)
  obtain ⟨Θ, _, _, _, E, Q, dec, hinj, hU, hRes, hdec⟩ := exists_independent_remainder_decoder w (β := β) hSp hX
    (by exact_mod_cast (div_le_iff₀ (Nat.cast_pos.2 (NeZero.pos q))).1 (hW.trans (by linarith)) |>.trans_eq (one_mul _) : (P : ℕ) ^ sc.n ≤ q)
  have hc0 := hQ E ⟨hRes.1, hRes.2.trans hW⟩
  refine ⟨E, hc0, ?_⟩
  set c : (w.A.res P).M.F := w.toRationalShuktaData.specialFiberDigitFiltration P sc.n a E
  have h1 : conePairing (kernelPartitionFiltration (w.A.res P) (commonRefinement E Q)) c = ShuktaAnalysis.Cone.totalValuation P sc.n a :=
    w.toRationalShuktaData.reduced_prefix_pairing_of_indep P (sc.ω.seven_le_supported_prime P hP) J.prefixAggregate (locally_uniform_fst_of_pair hU) (locally_uniform_pair_iff.mp hU).2.2
  have hk : kernelPartitionFiltration (w.A.res P) (fun o => dec (E o, Q o)) = kernelPartitionFiltration (w.A.res P) (commonRefinement E Q) :=
    partitionFiltration_eq_of_mutual_factor (fun _ _ h => congrArg dec h) fun _ _ h => hinj h
  rw [log_modulus_bound_of_projective_cutoff w.explicit_digit_interval_criteria P J.prefixAggregate.1 J.supp (sc.has_bounded_filtration_support P hP).1, ← hk] at h1
  have habs := abs_pairing_sub_le_norm_mul_dist c (kernelPartitionFiltration (w.A.res P) X) (kernelPartitionFiltration (w.A.res P) fun o => dec (E o, Q o))
  rw [cone_pairing_comm c, cone_pairing_comm c, h1] at habs
  have hdist : dist (kernelPartitionFiltration (w.A.res P) X) (kernelPartitionFiltration (w.A.res P) fun o => dec (E o, Q o)) ≤ 2 * (2 * sc.e / sc.T) :=
    (dist_partitionFiltration2_le_two_fano (w.A.res P) hX.1 (hU.1.comp dec) hdec (T := sc.T) (by linarith) (by
      rw [w.card_modular_basis_coordinates]; push_cast; rw [Real.log_pow]; exact J.log_modulus_le_budget)).trans
      (by linarith [remainder_entropy_le_of_modulus_ratio hT he he1 (by positivity) (hW.trans hτ)])
  have hnc : radialNorm c ≤ radialNorm (J.Y X) + sc.e :=
    ((dist_triangle_left c 0 _).trans (add_le_add hc0 (w.reduced_subspace_hom_mean_norm hSp (J.Y X)).2.le)).trans_eq (add_comm _ _)
  have := radial_norm_nonneg (J.Y X)
  calc _ ≤ _ := habs
    _ ≤ (radialNorm (J.Y X) + sc.e) * (2 * (2 * sc.e / sc.T)) := by gcongr
    _ = _ := by ring
end

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end
