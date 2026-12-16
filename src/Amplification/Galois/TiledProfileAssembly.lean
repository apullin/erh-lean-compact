module

public import Amplification.Galois.IndicatorLiftBootstrap
public import Amplification.Galois.ThetaWitnesses
public import NumberFieldTransfer.Sampling.BasisResidueDecoding
public import Amplification.Galois.TiledWindowEntries
public import PrimeEstimate.TiledWindowSums
public import Amplification.Windows.ModulusBootstrap
public import Amplification.Galois.ThetaTableAssembly
public import DigitFiltration.Profiles.LogarithmicPairings
public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import DigitFiltration.Assembly.ProfileOrder
public import NumberFieldTransfer.Filtrations.LocalShearTransfer
public import Amplification.Windows.QuarticTiles
public import NumberFieldTransfer.Filtrations.RationalBoxApproximation
public import PrimeEstimate.QuarticSmoothing
public import Amplification.Windows.TrimmedWeights
public import Amplification.Theta.ProfileInterlacing
public import Shukta.AnalyticPrerequisites
public import Amplification.Windows.InterpolationScales
public import DigitFiltration.Assembly.SplitErrorBounds
public import Amplification.Theta.PairedProfileSymmetry
public import Amplification.Theta.QuadraticContraction
public import Amplification.Galois.SingleBumpApproximation
public import Amplification.Lifts.ShiftedStepProfiles

/-! Combines lower, prime, and remainder table hypotheses into rational tiled profile approximations with controlled reductions and shift invariance. -/

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field Real

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

-- @@R:A
set_option maxHeartbeats 800000 in
open SplitWindowArithmetic in
/-- Proves the multi-channel approximation bound for the 2 ^ h-split tiled window function with error (m ^ 30)⁻¹. -/
theorem approx_bound_split_tiled_window (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : HasSingleLevelWindowEntries L) :
    ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (β : L ≃ₐ[ℚ] L) (g : IsScaledIntegral) (Lp m h k Y q : ℕ) [NeZero q] (ℓ S G wd : ℝ)
      (j₁ j₂ : ℤ),
      w.GaloisWindowRegime κ ω g Lp m h k Y ℓ S G wd → IsAdmissibleShiftModulus κ ω m ℓ S wd 1 q → 0 ≤ j₁ → j₁ ≤ j₂ →
      g.gridEndpoint Lp / 2 * exp (((j₂ : ℝ) + kernelSupportRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤
        4 * ((m : ℝ) ^ 2 * wd) →
      w.HasValuationTableEntry ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) ↦ singleLevelDigitProfile fun μ ↦
          (basePoint (2 ^ h) α (tiledWindowProfile ((fun x ↦ (iteratedTrimProfile (200 * ℓ) (nnrealTentBump (1 / 20)) x : ℝ))) (1 / 20)
            ((m : ℝ) ^ 40)⁻¹ (g.gridEndpoint Lp / 2) j₁ j₂ μ)).toNNReal) β (fun _ ↦ q)
        ((2 : ℝ) ^ h * (log q * (∫ μ, tiledWindowProfile ((fun x ↦ (iteratedTrimProfile (200 * ℓ) (nnrealTentBump (1 / 20)) x : ℝ)))
            (1 / 20) ((m : ℝ) ^ 40)⁻¹ (g.gridEndpoint Lp / 2) j₁ j₂ μ) +
          g.gridEndpoint Lp / 2 * exp (((j₂ : ℝ) + kernelSupportRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) *
            (200 * ℓ) ^ κ))
        ((m : ℝ) ^ 30)⁻¹ := by
  rcases approx_bound_tiled_window L hP with ⟨c, single⟩
  use c + 50, by omega
  intro w ω β g Lp m h k Y q _ ℓ S G wd j1 j2 regime hq hi hij htop
  have regular := regime.weight_regularity
  have shiftQ :=
    (regime.shift_data_of_admissible_modulus hq regime.degree_mul_log_sq_le_scale (Fin (2 ^ h))).1
  rcases regime with ⟨params, triple, fieldBound⟩
  have windowScale := params.one_le_four_mul_m_sq_wd_mul_S
  have hS1 := params.one_le_scaleS
  have := params.beta_le_stepCutoff_div_three
  have := params.widthParam_pos
  rcases RegimeBounds.basic_scale_bounds_of_regime params with ⟨hm1, logMesh, cubeScale, -⟩
  rcases params with
    ⟨⟨hS, scaleBudget, -⟩, hm, hLog, penaltyMesh, -, meshPower, logS, logG,
      logPrime, thin, cutoff, -, topBudget, grid⟩
  rename_i channels _
  set M := (m : ℝ)

  -- The mesh bound puts both the channel count and the enlarged log modulus below S^(1/4).
  have meshScale : M ≤ S := le_trans (by bound) cubeScale
  have logLower : 1 ≤ 200 * ℓ := by linarith
  have channelLog := channels_le_ten_mul_log_bound (by positivity) (by linarith) channels $
    le_trans (by gcongr) logS
  have mesh400 : M ^ 400 ≤ S := le_trans (by gcongr; omega) meshPower
  have hc := Nat.le_add_right c 50
  have penalty := le_trans (pow_le_pow_right₀ logLower hc) penaltyMesh
  have quarter := le_rpow_quarter_of_pow_four (by positivity) $ (pow_mul M 100 4).symm.trans_le mesh400
  have channelCap : 2 * M ^ 6 ≤ M ^ 100 := by
    rw [pow_succ' _ 99]
    bound

  -- The dyadic split starts at the larger modulus q1.
  have := NeZero.pos q
  rcases exists_log_inflated_modulus_shift (Nat.one_le_cast.2 this) hS1 (by linarith) logS channelLog with
    ⟨modulusLe, D, -, hD, logShift⟩
  set q1 := q * ⌈S ^ 20⌉₊ ^ (2 * h)
  have : NeZero q1 := ⟨by positivity⟩
  have logBound : log q1 ≤ 2 * M ^ 3 := by
    grw [logShift, two_mul, pow_succ', hq.2, hD]
    bound
  have logCap := logBound.trans $ le_trans (by bound) channelCap
  have shiftQ1 : w.ShiftData ω S 1 (fun _ : Unit ↦ q1) := by
    refine' fun _ ↦ ⟨le_trans _ mesh400, fun P mem ↦ le_trans ((shiftQ 0).2 P mem) modulusLe⟩
    grw [pow_succ' _ 399, w.card_basis_index_le_field_constant, fieldBound, logCap]
    gcongr
    decide

  set a := g.gridEndpoint Lp / 2
  have scaleBase : S ^ (c + 50) ≤ a := by
    refine' le_trans _ $ grid.trans _
    · gcongr
      have := g.log_step_pos
      exact le_mul_of_one_le_right (by positivity) $ one_le_exp $ by positivity
    · unfold a
      linarith [g.base_scale_pos]
  have : S ≤ a := le_trans (by bound) scaleBase
  have a0 : 0 < a := by linarith

  rcases hij.eq_or_lt with rfl | hlt
  · unfold singleLevelDigitProfile
    simp [tiledWindowProfile, discreteTiledWindow, linearSliceRamp_at_zero, Pi.zero_def]
    intro _ _
    refine' (w.valuation_witness_zero_profiles ω _ 1 _).mono _ _ <;> positivity

  -- The upper endpoint bounds the number of mesh intervals.
  set step := (M ^ 40)⁻¹
  have stepPos : 0 < step := by positivity
  have stepBound : step ≤ (1 / 20) ^ 2 / 100 := by
    unfold step
    grw [← hm]
    norm_num
  set x := (↑j2 + kernelSupportRadius (1 / 20) step) * step
  have := hi.trans hij
  have := one_le_exp (x := x) $ by positivity
  have := le_mul_of_one_le_right a0.le this
  have : S ^ 50 ≤ a := le_trans (by gcongr; omega) scaleBase
  have exponentBound : x ≤ ℓ := by
    apply exp_le_exp.mp
    grw [← le_exp_of_log_le logG, ← topBudget, ← htop, mul_comm]
    trans exp x * a <;> bound
  have spanBound : ↑(j2 - j1) ≤ ℓ * M ^ 40 := by
    refine' le_trans _ $ (mul_inv_le_iff₀ (by positivity)).mp exponentBound
    norm_cast
    omega
  have topPower : (a * exp x) ^ c ≤ Y := by
    grw [htop, ← cutoff, ← hc]
    bound

  -- Use a supported prime to bound log Y and choose the base modulus.
  rcases Finset.nonempty_of_sum_ne_zero (ne_zero_of_eq_one ω.prime_weights_sum_one) with ⟨P, mem⟩
  have := (thin P mem).1
  have := le_trans (one_le_pow₀ windowScale) cutoff
  rcases exists_bootstrap_base_modulus this hS hLog (le_trans (by gcongr) (logPrime P mem)) logS with
    ⟨b, hb, baseLower, baseUpper, logBase⟩
  have := NeZero.of_pos hb

  rcases is_bounded_decreasing_tent_window (β := a) logLower stepPos stepBound j1 j2 with ⟨decreasing, unitBound⟩
  rcases integral_tent_tiled_window_bounds logLower stepPos stepBound a0 j1 j2 with ⟨intNonneg, intTop⟩
  have err := split_window_err_le_inv_mesh30 hm mesh400 logMesh
    (by positivity) penalty (by positivity) spanBound channels channelLog

  -- Split the single entry and compare the resulting height and error budgets.
  rw [← split_single_level_eq_ramp_slice]
  · refine' (hasValuationTableEntry_dyadic_split w regular (channels.trans $ channelCap.trans quarter)
      le_rfl hS1 rfl shiftQ shiftQ1
      (fun _ _ ↦ decreasing) (fun _ _ ↦ unitBound)
      (split_window_budget_le_G hm meshScale hS scaleBudget _ topBudget intNonneg intTop htop
        _ logBound _ penalty logMesh channelLog)
      (by
        rw [div_one] at err
        refine' le_trans _ $ err.trans $ inv_le_one_of_one_le₀ $ one_le_pow₀ hm1
        bound)
      (single w ω β S G _ _ step a _ Y b q1 j1 j2 regular _ _ _ _
        (penalty.trans $ le_trans (by bound) quarter) _ _ _ stepPos stepBound hlt (by
          apply le_sqrt_of_sq_le
          grw [spanBound, ← mesh400, pow_mul M 200 2, pow_succ' _ 199]
          gcongr
          decide) a0
        (le_trans _ $ scaleBase.trans $ le_mul_of_one_le_right _ $ one_le_exp _)
        topPower (le_trans _ topBudget)
        (fun P mem ↦ ⟨topPower.trans (by exact_mod_cast (thin P mem).1.le),
          le_exp_of_log_le (by linarith [logPrime P mem])⟩)
        (triple.mono w _) (fun P mem ↦ by
          grw [← baseLower, (thin P mem).2, inv_le_one_of_one_le₀ (one_le_pow₀ hS1)]
          linarith)
        logBase shiftQ1 (by
          refine' Nat.cast_le.mp $ baseUpper.trans $ le_trans _ $
            le_trans ((hq.mono (show 25 ≤ _ by omega) windowScale).1 P mem) modulusLe
          rw [mul_comm (2 ^ 25), mul_assoc, pow_one, mul_pow]
          gcongr
          · linarith
          · decide) le_rfl (logCap.trans quarter))).mono_bounds _ err
    -- Discharge the height bound before closing the numeric side conditions.
    rotate_right
    rw [div_one, pow_add]
    gcongr 1
    refine' split_window_budget_le_main_err hm meshScale hS hLog logMesh _ intNonneg intTop
      logShift hD logBound (one_le_pow₀ logLower) _ channelLog
    all_goals first | positivity | gcongr | norm_num
    all_goals linarith
  exact fun μ ↦ (piecewise_value_apply_mem logLower stepPos stepBound j1 j2 μ).1

/-- Equivalence splitting Fin A x Fin A into the slice with second coordinate a and its complement. -/
private def finProdSliceEquiv (A : ℕ) (a : Fin A) : Fin A ⊕ {x : Fin A × Fin A // x.2 ≠ a} ≃ Fin A × Fin A where
  toFun := Sum.elim (fun α ↦ (α, a)) Subtype.val
  invFun x := if h : x.2 = a then Sum.inl x.1 else Sum.inr ⟨x, h⟩
  left_inv y := by
    rcases y with α | ⟨x, hx⟩
    · simp
    · simp [hx]
  right_inv x := by
    by_cases h : x.2 = a
    · obtain ⟨α, b⟩ := x
      simp only at h
      subst h
      simp
    · simp [h]

private theorem uniform_prod_slice {A : ℕ} {D : Type} [Fintype D] [DecidableEq D] {Q : Fin A × Fin A → ℕ}
    [∀ x, NeZero (Q x)] {X : (x : Fin A × Fin A) → DigitSampleSpace → modularBasisCoordinates D (Q x)} (hX : IsLocallyUniform fun o x ↦ X x o)
    (a : Fin A) : IsLocallyUniform fun o (α : Fin A) ↦ X (α, a) o := by
  let f : ((x : Fin A × Fin A) → modularBasisCoordinates D (Q x)) →+ ((α : Fin A) → modularBasisCoordinates D (Q (α, a))) :=
    { toFun := fun g α ↦ g (α, a), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hf : Function.Surjective f := by
    intro c
    refine ⟨fun x ↦ if h : x.2 = a then cast (congrArg (fun b ↦ modularBasisCoordinates D (Q (x.1, b))) h.symm) (c x.1) else 0, ?_⟩
    funext α
    simp [f]
  exact IsLocallyUniform.comp hX (equal_fiber_sizes_of_surjective_add_hom f hf)

theorem ShuktaAnalyticData.HasValuationTableEntry.finiteProduct {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n A : ℕ}
    (hA : (A : ℝ) ^ 2 ≤ S) {β : L ≃ₐ[ℚ] L} {s : Fin A → Nat.Primes → Fin A → ℕ → ℝ → ℝ≥0}
    {q : Fin A → Fin A → ℕ} [∀ a α, NeZero (q a α)] {B e : Fin A → ℝ} (hB : ∀ a, B a ≤ G)
    (hBs : ∑ a, B a ≤ G) (he : ∀ a, e a ≤ 1) (hst : ∀ a, ∀ P ∈ ω.S, ∀ α, IsBoundedDecreasingDigitProfile n (s a P α))
    (hle : ∀ a P α m μ, (s a P α m μ : ℝ) ≤ 1) (hFieldAdmissible : w.ShiftData ω S n fun x : Fin A × Fin A ↦ q x.2 x.1)
    (h : ∀ a, w.HasValuationTableEntry ω S n (s a) β (q a) (B a) (e a)) :
    w.HasValuationTableEntry ω S n (fun P (x : Fin A × Fin A) ↦ s x.2 P x.1) β (fun x : Fin A × Fin A ↦ q x.2 x.1)
      (∑ a, B a + S ^ 31) (∑ a, e a + 1 / S) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have hV : IsBoundedDecreasingDigitProfile n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ ↦ measurable_const, ⟨0, fun _ _ ↦ le_rfl⟩, fun _ _ ↦ le_rfl, fun _ _ ↦ rfl⟩
  rcases Nat.eq_zero_or_pos A with rfl | hA0
  · intro X _
    rw [show (fun P (x : Fin 0 × Fin 0) ↦ s x.2 P x.1) = 0 from funext₂ fun _ x ↦ x.1.elim0]
    exact (w.valuation_witness_zero_profiles ω hS0 n _).mono (by simp; positivity) (by simp; positivity)
  have hlog := IntervalProfileBounds.order_mul_log_prime_le_of_shift_data hS1 fun _ ↦ ShuktaAnalyticData.ShiftData.toRationalShuktaData w hFieldAdmissible (⟨0, hA0⟩, ⟨0, hA0⟩)
  have hAS : (A : ℝ) ≤ S := by nlinarith [show (1 : ℝ) ≤ A by exact_mod_cast hA0]
  have hcard : ((Fintype.card (Fin A × Fin A) : ℕ) : ℝ) ≤ S := by simpa [sq] using hA
  set t : Fin A → Nat.Primes → Fin A × Fin A → ℕ → ℝ → ℝ≥0 :=
    fun a P x ↦ if x.2 = a then s a P x.1 else 0 with ht
  have hsum : ∑ a, t a = fun P (x : Fin A × Fin A) ↦ s x.2 P x.1 := by
    funext P x
    simp [ht, Finset.sum_apply]
  have hU : ∀ a, w.HasValuationTableEntry ω S n (t a) β (fun x : Fin A × Fin A ↦ q x.2 x.1) (B a) (e a) := by
    intro a X hX
    have h3 := ((h a (fun α ↦ X (α, a)) (uniform_prod_slice hX a)).extend_by_zero_right
      ⟨fun P hP ↦ ⟨hst a P hP, fun α m μ ↦ (hle a P α m μ).trans hS1⟩, by simpa using hAS, hlog⟩
      (fun (y : {x : Fin A × Fin A // x.2 ≠ a}) o ↦ liftModularBasisVector (w.binaryFormBasisPolynomial β) (X y.1 o))).of_reindexing
      (⟨fun P hP ↦ ⟨by rintro (α | y); exacts [hst a P hP α, hV], by rintro (α | y) m μ; exacts [(hle a P α m μ).trans hS1, by simpa using hS0]⟩,
        by rw [Fintype.card_congr (finProdSliceEquiv A a)]; exact hcard, hlog⟩ :
        HasBoundedPrimeDigitProfiles ω S n (fun P ↦ Sum.elim (s a P) (0 : {x : Fin A × Fin A // x.2 ≠ a} → ℕ → ℝ → ℝ≥0)))
      (finProdSliceEquiv A a)
    have e1 : t a = fun P ↦ Sum.elim (s a P) (0 : {x : Fin A × Fin A // x.2 ≠ a} → ℕ → ℝ → ℝ≥0) ∘
        (finProdSliceEquiv A a).symm := by
      funext P
      rw [Equiv.eq_comp_symm]
      ext (α | ⟨x, hx⟩) : 1
      · simp [ht, finProdSliceEquiv]
      · simp [ht, finProdSliceEquiv, hx]
    have e2 : (fun (x : Fin A × Fin A) o ↦ liftModularBasisVector (w.binaryFormBasisPolynomial β) (X x o)) =
        Sum.elim (fun (α : Fin A) o ↦ liftModularBasisVector (w.binaryFormBasisPolynomial β) (X (α, a) o))
          (fun (y : {x : Fin A × Fin A // x.2 ≠ a}) o ↦ liftModularBasisVector (w.binaryFormBasisPolynomial β) (X y.1 o)) ∘
          (finProdSliceEquiv A a).symm := by
      rw [Equiv.eq_comp_symm]
      ext (α | y) : 1 <;> rfl
    show w.HasCubicRadiusDigitLift ω S n (t a) (fun (x : Fin A × Fin A) o ↦ liftModularBasisVector (w.binaryFormBasisPolynomial β) (X x o)) (B a) (e a)
    rw [e1, e2]
    exact h3
  have hS := HasValuationTableEntry.joinVal hreg Finset.univ (by simpa using hAS)
    (fun a _ ↦ ⟨fun P hP ↦ ⟨fun x ↦ by by_cases hx : x.2 = a <;> simp [ht, hx, hst a P hP x.1, hV],
      fun x m μ ↦ by by_cases hx : x.2 = a <;> simp [ht, hx, (hle a P x.1 m μ).trans hS1, hS0]⟩, hcard, hlog⟩)
    (by rw [hsum]; exact ⟨fun P hP ↦ ⟨fun x ↦ hst x.2 P hP x.1, fun x m μ ↦ (hle x.2 P x.1 m μ).trans hS1⟩, hcard, hlog⟩)
    hFieldAdmissible (fun a _ ↦ hB a) hBs (fun a _ ↦ he a) (fun a _ ↦ hU a)
  rw [hsum] at hS
  exact fun X hX ↦ (hS X hX).mono (by linarith [pow_le_pow_right₀ hS1 (by norm_num : 30 ≤ 31)]) le_rfl

-- @@R:B1
section
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem exists_uniform_approx_mod_reduction (w : ShuktaAnalyticData L) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → DigitSampleSpace → modularBasisCoordinates w.D (q α)} (hX : IsLocallyUniform fun o α ↦ X α o) {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace)
    {n : ℕ} [NeZero ((P : ℕ) ^ n)] (hm : ∀ α, (P : ℕ) ^ n ≤ q α) :
    ∃ E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n), IsLocallyUniform (fun o α ↦ E α o) ∧
      ∀ α, uniformEventProb (fun o ↦ E α o ≠ w.readIndexedCoordinate P n (w.liftBasisVariable β (X α) o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := by
  have integerNodeProjectiveConv : Loc (fun _ : DigitSampleSpace ↦ ()) := ⟨∅, fun _ _ _ ↦ rfl⟩
  have hind : Indep (fun o α ↦ X α o) (fun _ : DigitSampleSpace ↦ ()) := by
    refine ⟨hX.1, integerNodeProjectiveConv, fun c z ↦ ?_⟩
    cases z
    simp [uniformEventProb]
  obtain ⟨Θ, _, _, _, E, Q, dec, -, hUniformFamilyEstimate, hSplitJointlyUniform, -, hpr⟩ := exists_uniform_remainder_quotient_split w (β := β) hX integerNodeProjectiveConv hind hP hm
  refine ⟨E, ?_, fun α ↦ ?_⟩
  · have hFiberBalance : HasEqualFiberSizes (fun (x : (α : σ) → ZMod ((P : ℕ) ^ n) × Θ α) (α : σ) ↦ (x α).1) := by
      intro c
      have e : {x : (α : σ) → ZMod ((P : ℕ) ^ n) × Θ α // (fun α ↦ (x α).1) = c} ≃ ((α : σ) → Θ α) :=
        { toFun := fun x α ↦ (x.1 α).2
          invFun := fun b ↦ ⟨fun α ↦ (c α, b α), rfl⟩
          left_inv := fun x ↦ by
            obtain ⟨x, hx⟩ := x
            subst hx
            rfl
          right_inv := fun b ↦ rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_pi, Fintype.card_pi,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun α _ ↦ ?_
      rw [Fintype.card_prod, mul_comm]
    exact hSplitJointlyUniform.comp hFiberBalance
  · refine le_trans ?_ (hpr α)
    unfold uniformEventProb
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro o ho
    simp only [Set.mem_setOf_eq] at ho ⊢
    intro heq
    apply ho
    show E α o = w.readIndexedCoordinate P n (liftModularBasisVector (w.binaryFormBasisPolynomial β) (X α o))
    rw [heq, hUniformFamilyEstimate]

end

namespace ShuktaAnalyticData

variable (w : ShuktaAnalyticData L)

set_option maxHeartbeats 800000 in
/-- Transfers a valuation table entry and projective pairs to a nearby rational filtration. -/
theorem hasNearbyRationalFiltration_of_entry {sc : DigitApproximationScales} {β : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] [Nonempty σ] {S B e' r z : ℝ} {s : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a : σ → ℕ → ℝ → ℝ≥0}
    (hEntryAtEachLevel : w.HasValuationTableEntry sc.ω S sc.n s β q B e') (J : ∀ α, w.HasApproximateProjectivePair sc β (q α) (a α))
    (hst : ∀ P ∈ sc.ω.S, ∀ α, IsBoundedDecreasingDigitProfile sc.n (s P α)) (hs : ∀ P α m μ, s P α m μ ≤ 1) (hr : 0 ≤ r)
    (hd : ∀ P ∈ sc.ω.S, ∑ α, Cone.submoduleDimensionGap (P : ℕ) sc.n (s P α) (a α) ≤ r ^ 2)
    (hz : ∀ P ∈ sc.ω.S, sc.n * log P ≤ z)
    (hτ : sc.τ ≤ matrixDefectLogSum S) (hS : 1 ≤ S) (hR : S ^ 3 ≤ sc.G) (hB : B ^ 2 ≤ sc.ω.Λ) (hBasisEmbeddingOrPos : e' ≤ 1)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T) (hc : w.fieldConstant ≤ sc.T)
    (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (hX : IsLocallyUniform (fun o α ↦ X α o)) :
    w.HasNearbyRationalFiltration (w.boxDigitPatternLifts J X) (S ^ 3) B
      (sqrt (r ^ 2 + 10 ^ 4 * (Fintype.card σ : ℝ) ^ 2 * (e' + sc.e) * z)) := by
  classical
  set N : ℕ := Fintype.card σ
  have hN0 : 0 < N := Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have he0 : 0 < sc.e := sc.entropy_drop_pos
  have hT : 100 ≤ sc.T := sc.hundred_le_scale
  have hTe : sc.e ≤ 1 / sc.T := sc.error_le_scale_bound
  have he1 : sc.e ≤ 1 / 100 := hTe.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by
    nlinarith [mul_le_mul_of_nonneg_right hN he0.le, (le_div_iff₀ (by linarith : (0 : ℝ) < sc.T)).1 hTe]
  have hG : 100 ≤ sc.G := hT.trans sc.scale_le_size_bound
  have hNG : 10 * (N : ℝ) ≤ sc.G := hN.trans sc.scale_le_size_bound
  have hτ1 : sc.τ ≤ 1 := sc.mismatch_le_error_ratio_pow.trans
    (pow_le_one₀ (by positivity) ((div_le_one (by linarith)).2 (by linarith)))
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_basis_index
  have hcG : w.fieldConstant ≤ sc.G := hc.trans sc.scale_le_size_bound
  have hDG : (Fintype.card w.D : ℝ) ≤ sc.G := w.card_basis_index_le_field_constant.trans hcG
  have hc0 : 0 ≤ w.fieldConstant := by linarith [w.card_basis_index_le_field_constant]
  have hUX : ∀ α, IsLocallyUniform (X α) := (locally_uniform_pi_iff.mp hX).1
  have hIn : w.HasFiniteSupportBound sc.ω := (J (Classical.arbitrary σ)).prime_support_in_coordinates
  obtain ⟨y, f, hy, hf0, hfm, hfy⟩ := hEntryAtEachLevel X hX
  have he'0 : 0 ≤ e' := le_trans (Finset.sum_nonneg fun P _ ↦ mul_nonneg (sc.ω.nonneg P) (hf0 P)) hfm
  set I : ℝ := N * sc.G + w.fieldConstant * N * (N * (sc.G + 2)) * log (2 * (N * (sc.G + 2)) / sc.e)
  have hI : sc.e * I ≤ sc.G ^ 7 := RationalFiltrationBounds.total_degree_cost_le hG he0 he1 hN1 hNG hc0 hcG
  have hI0 : 0 ≤ I := by
    have := Real.log_nonneg (show 1 ≤ 2 * (N * (sc.G + 2)) / sc.e by rw [le_div_iff₀ he0]; nlinarith)
    positivity
  obtain ⟨hBoxLiftAssembly, hcomm⟩ := w.nearby_rat_and_reduction_weighted_sum Finset.univ (N := N) le_rfl hN0
    (fun α ↦ (J α).Y (X α)) (fun _ ↦ 1) sc.ω hIn (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e / 4)
    (S := N * (sc.G + 2)) (fun α _ ↦ ((J α).replication_bound _ (hUX α)).slopeMoment) (fun α _ ↦ (J α).approx _ (hUX α))
    (fun _ _ ↦ le_rfl) (by linarith) (by linarith) he0 (by linarith) (by positivity) rfl
    (RationalFiltrationBounds.degree_defect_div_error_cube_le_lambda hG he0 he1 hN1 hNG sc.weight_normalizer_ge_error_ratio (by linarith) hDG hI0 hI)
  simp only [one_smul] at hBoxLiftAssembly hcomm
  obtain ⟨P₀, hP₀⟩ := Finset.nonempty_of_sum_ne_zero (ne_zero_of_eq_one sc.ω.prime_weights_sum_one)
  have hz1 : 1 ≤ z := by
    have h7 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast sc.ω.seven_le_supported_prime P₀ hP₀
    have : 1 ≤ log (P₀ : ℕ) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_digit_depth
    nlinarith [hz P₀ hP₀]
  set r₁ := min r (sqrt (N * z)) with hr₁
  set η := (2 * e' + sc.e) + r₁ + N * sc.e + (20 * N * sc.e + sc.e / 4) with hη
  have hSmall : sc.ω.HasSmallExceptionalPrimeWeight (e' / (2 * e' + sc.e) + ∑ _α : σ, sc.e + sc.e / 4)
      fun P ↦ dist (w.reducedSubspaceHom P y) (w.reducedSubspaceHom P (w.boxDigitPatternLifts J X)) ≤ η := by
    refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono sc.ω (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison sc.ω (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison sc.ω (PrimeWeightDistribution.exceptional_weight_le_of_weighted_sum sc.ω hf0 (K := 2 * e' + sc.e) (by linarith) hfm) (PrimeWeightDistribution.exceptional_weight_finset_forall sc.ω Finset.univ (fun _ ↦ sc.e) _
      (fun α _ ↦ (J α).names (X α) (hUX α)))) hcomm) le_rfl ?_
    rintro P hP ⟨⟨hfP, hFA⟩, hRS⟩
    have hY : (P : ℝ) ≤ sc.Y := (sc.has_bounded_filtration_support P hP).2
    have hY0 : (0 : ℝ) ≤ sc.Y := le_trans (by positivity) hY
    have hPP : ∀ α, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ * q α / 10 := fun α ↦ by
      have := (J α).hat
      have := le_mul_of_one_le_left (pow_nonneg hY0 sc.n) hD1
      have := pow_le_pow_left₀ (by positivity) hY sc.n
      linarith
    have hq0 : ∀ α, (0 : ℝ) < q α := fun α ↦ Nat.cast_pos.2 (NeZero.pos (q α))
    obtain ⟨E, hJU, hCD⟩ := exists_uniform_approx_mod_reduction w (β := β) hX (hIn (Finset.mem_coe.mpr hP)) (n := sc.n)
      fun α ↦ by exact_mod_cast (show ((P : ℕ) : ℝ) ^ sc.n ≤ q α by nlinarith [hPP α, hq0 α, sc.mismatch_tolerance_pos])
    have hDD : ∀ α, uniformEventProb (fun o ↦ E α o ≠ w.readIndexedCoordinate P sc.n (liftModularBasisVector (w.binaryFormBasisPolynomial β) (X α o))) ≤ sc.τ := fun α ↦ by
      refine (hCD α).trans ?_
      rw [div_le_iff₀ (hq0 α)]
      push_cast
      nlinarith [hPP α, sc.mismatch_tolerance_pos, hq0 α]
    have h1 : dist (w.reducedSubspaceHom P y) (w.toRationalShuktaData.assembleDigitBox P sc.n (s P) E) ≤ f P := hfy P hP E ⟨hJU, fun α ↦ (hDD α).trans hτ⟩
    have h2 : @dist ((w.A.res P).M.F) _ (w.toRationalShuktaData.assembleDigitBox P sc.n (s P) E) (w.toRationalShuktaData.assembleDigitBox P sc.n a E) ≤ r₁ := by
      have hsq := w.toRationalShuktaData.dist_sq_special_fiber_digit_box (sc.ω.seven_le_supported_prime P hP) (hst P hP) (fun α ↦ (J α).prefixAggregate) hJU
      exact le_min ((Real.le_sqrt_of_sq_le (hsq.trans_le (hd P hP))).trans_eq (Real.sqrt_sq hr)) (Real.le_sqrt_of_sq_le (hsq.trans_le ((Finset.sum_le_sum fun α _ ↦
        Cone.digit_profile_dist_sq_le_depth_log _ _ (hs P α) (J α).le_one).trans (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; gcongr; exact hz P hP))))
    have h3 : @dist ((w.A.res P).M.F) _ (w.toRationalShuktaData.assembleDigitBox P sc.n a E)
        (finsetBoxFold Finset.univ fun α ↦ w.reducedSubspaceHom P ((J α).Y (X α))) ≤ N * sc.e :=
      (dist_finset_box_fold_le_sum _ _ _ : dist (w.toRationalShuktaData.assembleDigitBox P sc.n a E) _ ≤ _).trans ((Finset.sum_le_sum fun α _ ↦ (dist_comm _ _).trans_le
        (hFA α (Finset.mem_univ α) (E α) ⟨(locally_uniform_pi_iff.mp hJU).1 α, hDD α⟩)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
    have h4 : dist (finsetBoxFold Finset.univ fun α ↦ w.reducedSubspaceHom P ((J α).Y (X α))) (w.reducedSubspaceHom P (w.boxDigitPatternLifts J X)) ≤
        20 * N * sc.e + sc.e / 4 := by
      rw [dist_comm]; exact hRS
    rw [hη]
    linarith [dist_triangle4 (w.reducedSubspaceHom P y) (w.toRationalShuktaData.assembleDigitBox P sc.n (s P) E) (w.toRationalShuktaData.assembleDigitBox P sc.n a E)
      (finsetBoxFold Finset.univ fun α ↦ w.reducedSubspaceHom P ((J α).Y (X α))), dist_triangle (w.reducedSubspaceHom P y) (finsetBoxFold Finset.univ fun α ↦ w.reducedSubspaceHom P ((J α).Y (X α)))
      (w.reducedSubspaceHom P (w.boxDigitPatternLifts J X))]
  have hSum : ∑ _α : σ, sc.e = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hMid : e' / (2 * e' + sc.e) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hCR := RationalFiltrationBounds.exceptional_weight_ratio_le_tenth hG he0 he1 hN1 hNG sc.weight_normalizer_ge_error_ratio hB (by linarith) hDG hc0 hcG hI0 hI
  have key := w.dist_le_of_most_reductions_close (⟨y, hy, by simp⟩ : w.HasNearbyRationalFiltration y (S ^ 3) B 0) hBoxLiftAssembly (by positivity)
    (by linarith only [hR, le_mul_of_one_le_left (by linarith : 0 ≤ sc.G + 2) hN1, he1, he0, hG] : S ^ 3 + 2 * (sc.e / 64) ≤ 2 * (N * (sc.G + 2)) + 1)
    (by linarith : 2 * (N * (sc.G + 2)) + 2 * (sc.e / 64) ≤ 2 * (N * (sc.G + 2)) + 1) (by positivity : 0 < sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1))) sc.ω hIn hSmall
    (by rw [hSum]; linarith)
  have hsq : sqrt (8 * (2 * (N * (sc.G + 2)) + 1) * (sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1)))) = sc.e / 8 :=
    (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).2 (by field_simp; ring)
  refine ⟨y, hy, le_trans ?_ (add_error_le_sqrt_sq_add_quad (le_min hr (Real.sqrt_nonneg _)) (min_le_left _ _) (min_le_right _ _) hN1 hz1 he0 he1 hNe he'0 hBasisEmbeddingOrPos)⟩
  have hk : dist y (w.boxDigitPatternLifts J X) ≤ η + 2 * (0 + 20 * N * sc.e + 4 * (sc.e / 64)) + _ := key
  linarith [le_mul_of_one_le_left he0.le hN1]

end ShuktaAnalyticData

-- @@R:B2
open ShuktaAnalysis.GridWindowSetup

theorem exists_snapped_grid_window_entry (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : HasSingleLevelWindowEntries L) :
    ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (β : L ≃ₐ[ℚ] L) (g : IsScaledIntegral) (Lp m h k Y : ℕ) (ℓ S G wd : ℝ) (sc : DigitApproximationScales)
      (iA tileEnd : ℕ → ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (gridIndexEquiv : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) (q : σ → ℕ)
      [∀ x, NeZero (q x)],
      w.GaloisWindowRegime κ ω g Lp m h k Y ℓ S G wd → ShuktaAnalysis.SnappedGridWindowSpec g Lp m h ℓ wd iA tileEnd →
      sc.ω = ω → sc.n = 1 → sc.lo = Y → sc.Y ≤ 4 * Y → S ^ 3 ≤ sc.T → sc.τ ≤ matrixDefectLogSum S → sc.e ≤ ((m : ℝ) ^ 30)⁻¹ →
      (∀ x, IsAdmissibleShiftModulus κ ω m ℓ S wd 1 (q x)) → (∀ x, exp ((200 * ℓ) ^ (κ + 3)) ≤ q x) →
      (∀ x x', (gridIndexEquiv x).2 = (gridIndexEquiv x').2 → q x = q x') →
      ∀ J : ∀ x, w.HasApproximateProjectivePair sc β (q x) (g.intervalBlockDigitProfile (iA (gridIndexEquiv x).1) (tileEnd (gridIndexEquiv x).1)),
        w.HasRationalDigitBoxApproximation J (S ^ 3)
          (∑ x, g.β * exp (tileEnd (gridIndexEquiv x).1 * g.η) * log (q x) +
            Fintype.card σ * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (κ + 3))
          ((m : ℝ) ^ 2)⁻¹ := by
  obtain ⟨idxType, hKappaSubLe, hTiledWindowSpec⟩ := approx_bound_split_tiled_window L hP
  refine ⟨max idxType 31, le_max_of_le_left hKappaSubLe, ?_⟩
  intro w ω β g Lp m h k Y ℓ S G wd sc iA tileEnd σ _ _ gridIndexEquiv q _ hR hE hω hn hlo hY hT hτ he hModQSpec hq hDependenceBound J
  subst hω
  have hκ : 31 ≤ max idxType 31 := le_max_right _ _
  have hMeshOrIndexBound : idxType ≤ max idxType 31 := le_max_left _ _
  obtain ⟨hS1, hw1, hm1, hLogMajorantGeOne, hSplitALeS, hTotalErrorLeOne, hInvPowThirtyLeOne, hN, hRelTendstoZero, hStrictThresholdCondition⟩ := grid_params_basic_bounds hR.1 hκ
  obtain ⟨hj₁, hj₁₂, htop⟩ := grid_window_index_bounds hR.1
  have hScalarMatEq : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by simp
  let a₀ : Fin (2 ^ h) := ⟨0, by positivity⟩
  have hqa : ∀ (a α : Fin (2 ^ h)), q (gridIndexEquiv.symm (α, a)) = q (gridIndexEquiv.symm (a₀, a)) := fun a α ↦
    hDependenceBound _ _ (by simp)
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ μ, upperGridWindow g Lp m ℓ wd μ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = g.gridEndpoint Lp / 2 * exp (((gridWindowIndex g Lp m ((m : ℝ) ^ 2 * wd) : ℝ) +
      kernelSupportRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := by rw [hI]; exact integral_nonneg (grid_main_window_nonneg g Lp m hLogMajorantGeOne wd)
  have htop' : t ≤ 4 * ((m : ℝ) ^ 2 * wd) := ht ▸ htop
  have hAI : ((2 ^ h : ℕ) : ℝ) * I ≤
      ∑ α ∈ Finset.range (2 ^ h), g.β * exp (tileEnd α * g.η) + 2 * ((m : ℝ) ^ 2 * wd) := by
    rw [hI, ← setIntegral_eq_integral_of_forall_compl_eq_zero (f := upperGridWindow g Lp m ℓ wd) (s := Set.Ioi (0 : ℝ))
      (fun μ hμ ↦ grid_main_window_eq_zero_of_nonpos g Lp m ℓ wd (not_lt.mp hμ))]
    exact hE.2.2.1
  have hU : ∑ α ∈ Finset.range (2 ^ h), g.β * exp (tileEnd α * g.η) ≤
      ((2 ^ h : ℕ) : ℝ) * (1.3 * ((m : ℝ) ^ 2 * wd) * exp g.η) := by
    simpa using Finset.sum_le_sum fun α hα ↦ (hE.1 α (Finset.mem_range.mp hα)).2.2.2.2.2
  obtain ⟨hTermLowerNonneg, hSliceUpperEstimate⟩ := grid_degree_sum_nonneg_and_le_G hR.1 hκ hMeshOrIndexBound
    (Finset.sum_nonneg fun α _ ↦ mul_nonneg g.base_scale_pos.le (Real.exp_pos _).le) hU
  have hSliceDegreeBound : ∀ a : Fin (2 ^ h), (2 : ℝ) ^ h * (log (q (gridIndexEquiv.symm (a₀, a))) * I + t * (200 * ℓ) ^ idxType) ≤
      (m : ℝ) * ℓ ^ 2 * (∑ α ∈ Finset.range (2 ^ h), g.β * exp (tileEnd α * g.η) + 2 * ((m : ℝ) ^ 2 * wd)) +
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ idxType := by
    intro a
    obtain ⟨hl, hl0, -⟩ := hStrictThresholdCondition _ (hModQSpec (gridIndexEquiv.symm (a₀, a)))
    rw [← hScalarMatEq]
    nlinarith [mul_le_mul hl hAI (by positivity) (hl0.trans hl), mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htop'
      (by positivity : (0 : ℝ) ≤ (200 * ℓ) ^ idxType)) (by positivity : (0 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ))]
  have hSingleLevelProfile := isBoundedDecreasing_split_grid_window g Lp m h ℓ wd
  have hSingleLevelLeOne := split_grid_window_profile_le_one g Lp m h ℓ wd
  have hBs : ∑ a : Fin (2 ^ h), (2 : ℝ) ^ h * (log (q (gridIndexEquiv.symm (a₀, a))) * I + t * (200 * ℓ) ^ idxType) ≤ G := by
    refine (Finset.sum_le_sum fun a _ ↦ hSliceDegreeBound a).trans ?_
    rw [Fin.sum_const, nsmul_eq_mul]
    exact hSliceUpperEstimate
  have hPairProfileAdmissible : HasBoundedPrimeDigitProfiles sc.ω S 1 fun (_ : Nat.Primes) (p : Fin (2 ^ h) × Fin (2 ^ h)) ↦
      singleLevelDigitProfile fun μ ↦ (basePoint (2 ^ h) p.1 (upperGridWindow g Lp m ℓ wd μ)).toNNReal := by
    refine ⟨fun P _ ↦ ⟨fun p ↦ hSingleLevelProfile _, fun p i μ ↦ (hSingleLevelLeOne _ i μ).trans hS1⟩, ?_,
      IntervalProfileBounds.order_mul_log_prime_le_of_shift_data hS1 fun _ ↦ (hStrictThresholdCondition _ (hModQSpec (gridIndexEquiv.symm (a₀, a₀)))).2.2⟩
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← sq]; exact hSplitALeS
  have hσ := (ShuktaAnalyticData.HasValuationTableEntry.finiteProduct hR.weight_regularity hSplitALeS
    (s := fun _ _ α ↦ singleLevelDigitProfile fun μ ↦ (basePoint (2 ^ h) α (upperGridWindow g Lp m ℓ wd μ)).toNNReal)
    (q := fun a α ↦ q (gridIndexEquiv.symm (α, a)))
    (B := fun a ↦ (2 : ℝ) ^ h * (log (q (gridIndexEquiv.symm (a₀, a))) * I + t * (200 * ℓ) ^ idxType))
    (e := fun _ ↦ ((m : ℝ) ^ 30)⁻¹)
    (fun a ↦ (hSliceDegreeBound a).trans (le_trans (le_mul_of_one_le_left hTermLowerNonneg (by exact_mod_cast Nat.one_le_two_pow)) hSliceUpperEstimate))
    hBs (fun _ ↦ hInvPowThirtyLeOne) (fun _ _ _ α ↦ hSingleLevelProfile α)
    (fun _ _ α i μ ↦ hSingleLevelLeOne α i μ)
    (fun x ↦ ⟨(mul_le_mul_of_nonneg_left (hStrictThresholdCondition _ (hModQSpec _)).1 (Nat.cast_nonneg _)).trans hR.degree_mul_log_sq_le_scale,
      (hStrictThresholdCondition _ (hModQSpec _)).2.2.2⟩)
    fun a ↦ by
      rw [hI, ht]
      convert hTiledWindowSpec w sc.ω β g Lp m h k Y (q (gridIndexEquiv.symm (a₀, a))) ℓ S G wd _ _
        (hR.mono hKappaSubLe hMeshOrIndexBound) (admissible_shift_modulus_mono hS1 hw1 hm1 hMeshOrIndexBound (hModQSpec _)) hj₁ hj₁₂ htop using 1 <;>
        first | rfl | exact funext (hqa a)).of_reindexing hPairProfileAdmissible gridIndexEquiv.symm
  intro X hX
  have : Nonempty σ := ⟨gridIndexEquiv.symm (a₀, a₀)⟩
  have hcard : (Fintype.card σ : ℝ) = ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) := by
    simp [Fintype.card_congr gridIndexEquiv]
  have hEtaPos := g.log_step_pos
  have hd : ∀ P ∈ sc.ω.S, ∑ x, Cone.submoduleDimensionGap (P : ℕ) sc.n
      (singleLevelDigitProfile fun μ ↦ (basePoint (2 ^ h) (gridIndexEquiv x).1 (upperGridWindow g Lp m ℓ wd μ)).toNNReal)
      (g.intervalBlockDigitProfile (iA (gridIndexEquiv x).1) (tileEnd (gridIndexEquiv x).1)) ≤
      sqrt (((2 ^ h : ℕ) : ℝ) * (2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η)) ^ 2 := by
    intro P _
    rw [hn, Real.sq_sqrt (by positivity), ← Equiv.sum_comp gridIndexEquiv.symm, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply, Fin.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    gcongr
    refine le_trans ?_ hE.2.1
    rw [← Fin.sum_univ_eq_sum_range]
    gcongr with α
    exact cone_dist_split_window_le_integral (P : ℕ) g Lp m h wd (by exact_mod_cast hm1) hLogMajorantGeOne α _ _
  have key := w.hasNearbyRationalFiltration_of_entry (sc := sc) (S := S)
    (s := fun _ x ↦ singleLevelDigitProfile fun μ ↦ (basePoint (2 ^ h) (gridIndexEquiv x).1 (upperGridWindow g Lp m ℓ wd μ)).toNNReal)
    (r := sqrt (((2 ^ h : ℕ) : ℝ) * (2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η))) (z := ℓ)
    (by rw [hn]; exact hσ) J (fun P _ x ↦ by rw [hn]; exact hSingleLevelProfile _) (fun P x i μ ↦ hSingleLevelLeOne _ i μ)
    (Real.sqrt_nonneg _) hd (fun P hP ↦ by simpa [hn] using hR.1.log_prime_le_log_bound P hP) hτ hS1 (hT.trans sc.scale_le_size_bound) ?_ ?_ ?_
    ((ShuktaAnalyticData.ShiftScaleData.field_constant_le_scale (w := w) (h := hR.weight_regularity)).trans ((le_self_pow₀ hS1 (by norm_num)).trans hT)) X hX
  rotate_left
  · have hj0 : 0 < g.gridEndpoint Lp := mul_pos g.base_scale_pos (Real.exp_pos _)
    have hPositiveOrNonneg : 0 ≤ t := by rw [ht]; positivity
    refine hRelTendstoZero _ (Finset.sum_nonneg fun a _ ↦ ?_) hBs
    have hPositiveLimitOrScale := (hStrictThresholdCondition _ (hModQSpec (gridIndexEquiv.symm (a₀, a)))).2.1
    positivity
  · simpa using hTotalErrorLeOne
  · rw [hcard]; exact hN.trans hT
  have hRealPartFormula : ∑ x, g.β * exp (tileEnd (gridIndexEquiv x).1 * g.η) * log (q x) =
      ∑ a : Fin (2 ^ h), log (q (gridIndexEquiv.symm (a₀, a))) *
        ∑ α ∈ Finset.range (2 ^ h), g.β * exp (tileEnd α * g.η) := by
    rw [← Equiv.sum_comp gridIndexEquiv.symm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [Equiv.apply_symm_apply, hqa a α]; ring
  have hD : ∑ a : Fin (2 ^ h), (2 : ℝ) ^ h * (log (q (gridIndexEquiv.symm (a₀, a))) * I + t * (200 * ℓ) ^ idxType) +
      S ^ 31 ≤ ∑ x, g.β * exp (tileEnd (gridIndexEquiv x).1 * g.η) * log (q x) +
        Fintype.card σ * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (max idxType 31 + 3) := by
    have h2 : ∀ a : Fin (2 ^ h), (2 : ℝ) ^ h * (log (q (gridIndexEquiv.symm (a₀, a))) * I + t * (200 * ℓ) ^ idxType) ≤
        log (q (gridIndexEquiv.symm (a₀, a))) * ∑ α ∈ Finset.range (2 ^ h), g.β * exp (tileEnd α * g.η) +
          ((m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd)) + ((2 ^ h : ℕ) : ℝ) * (t * (200 * ℓ) ^ idxType)) := fun a ↦ by
      obtain ⟨hl, hl0, -⟩ := hStrictThresholdCondition _ (hModQSpec (gridIndexEquiv.symm (a₀, a)))
      rw [← hScalarMatEq]
      nlinarith [mul_le_mul_of_nonneg_left hAI hl0, mul_le_mul_of_nonneg_right hl (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) ^ 2 * wd))]
    have h3 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ h2 a
    rw [Finset.sum_add_distrib, Fin.sum_const, nsmul_eq_mul] at h3
    rw [hRealPartFormula, hcard]
    linarith [grid_degree_budget_le_pow hR.1 hκ hMeshOrIndexBound htop']
  refine ShuktaAnalyticData.HasNearbyRationalFiltration.mono w key le_rfl hD ?_
  rw [hcard, Real.sq_sqrt (by positivity), Fin.sum_const, nsmul_eq_mul]
  exact sqrt_grid_l2_error_le_inv_sq hR.1 hκ he

-- @@R:C1
/-- Constructs a valuation table entry for weighted sums of cutoff digit profiles from the remainder hypothesis. -/
theorem exists_tableEntry_weighted_cutoff_sum (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hR : intervalMixingProfile L) :
    ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (β : L ≃ₐ[ℚ] L) (S G fixedEntryIndex z : ℝ)
    (Y n k q : ℕ) [NeZero q] (s : Finset ℕ) (lam : ℕ → ℝ) (D N : ℕ → ℕ) (wt : ℕ → ℝ≥0),
    w.ShiftScaleData ω S G → w.fieldConstant ≤ fixedEntryIndex → w.HasTripleDivisorWindow ω Y (S ^ c)⁻¹ → 2 ≤ fixedEntryIndex → log S ≤ fixedEntryIndex → log G ≤ fixedEntryIndex →
    log Y ≤ fixedEntryIndex → (n : ℝ) ≤ sqrt S → S ^ c ≤ k → w.ShiftData ω S n (fun _ : Unit ↦ q) → 1 ≤ z →
    log q ≤ z → z ≤ sqrt S → (s.card : ℝ) ≤ S →
    (∀ B ∈ s, 2 ≤ D B ∧ 2 * D B + 5 ≤ n ∧ (N B : ℝ) ≤ sqrt S ∧ ((k : ℝ) * S) ^ c ≤ lam B / k ∧
      lam B ^ c ≤ Y ∧ lam B ^ 3 ≤ G ∧ (wt B : ℝ) ≤ S ∧ wt B * (10 * N B / S) ≤ 1 / 2 ∧
      N B * lam B * z * fixedEntryIndex ^ c ≤ G) →
    ∑ B ∈ s, (wt B : ℝ) * N B ≤ S →
    ∑ B ∈ s, wt B * (N B * lam B * z * fixedEntryIndex ^ c) ≤ G →
    w.HasValuationTableEntry ω S n
      (fun (_ : Nat.Primes) (_ : Unit) ↦
        ∑ B ∈ s, wt B • ShuktaAnalysis.geometricIteration (ShuktaAnalysis.triangularSlopeExpression k (lam B)) (1 / (2 * D B)) (N B)) β
      (fun _ ↦ q) (∑ B ∈ s, wt B * (N B * lam B * z * fixedEntryIndex ^ c) + S ^ 30)
      (∑ B ∈ s, (wt B * (10 * N B / S) + 1 / S) + 1 / S) := by
  obtain ⟨c, hc⟩ := hR
  refine ⟨c, ?_⟩
  intro w ω β S G F z Y n k q _ s lam D N wt hreg h1 h2 h3 h4 h5 h6 hn hk hq hz hzq hzS hs hB hNS hGS
  simp only [imp_and, forall_and] at hB
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := hB
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hk1 := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ S)).trans hk
  have hk0 := zero_lt_one.trans_le hk1
  have hw : ∀ l μ, ShuktaAnalysis.triangularSlopeExpression k l μ ≤ 1 := fun l μ ↦ by
    rw [ShuktaAnalysis.triangularSlopeExpression, mul_div_right_comm, mul_div_assoc]
    nlinarith [min_le_left 1 (μ / l * k), min_le_right 1 (μ / l * k)]
  have hlam : ∀ B ∈ s, 0 < lam B := fun B hBs ↦
    (div_pos_iff_of_pos_right hk0).mp ((pow_pos (by positivity) c).trans_le (d4 B hBs))
  have hst := fun B (hBs : B ∈ s) ↦ ThetaIterationBounds.theta_iterate_bounded_digit_profile (m := n) (B := D B)
    (by unfold ShuktaAnalysis.triangularSlopeExpression; fun_prop) (hw (lam B))
    (by have := d1 B hBs; omega) (N B) (by have := d2 B hBs; omega)
  have hle := fun B (hBs : B ∈ s) m μ ↦ (ThetaIterationBounds.theta_profile_le_quarter_iterations
    (hw (lam B)) (e := 1 / (2 * D B)) (by positivity) (N B) m μ).trans
    (div_le_self (Nat.cast_nonneg _) (by norm_num : (1 : ℝ) ≤ 4))
  have hT : ∀ B ∈ s, 10 * (N B : ℝ) ≤ S := fun B hBs ↦ by
    have := mul_le_mul (le_sqrt_of_sq_le (by linarith) : (10 : ℝ) ≤ sqrt S) (d3 B hBs) (by positivity) (Real.sqrt_nonneg S)
    rwa [Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ S)] at this
  have hnl := IntervalProfileBounds.order_mul_log_prime_le_of_shift_data (by linarith) hq.toRationalShuktaData
  have hadm := fun B (hBs : B ∈ s) ↦ IntervalProfileBounds.admissible_const_unit_profile ((hst B hBs).smul (wt B))
    (fun m μ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
      exact (mul_le_mul_of_nonneg_left (hle B hBs m μ) (wt B).coe_nonneg).trans
        ((Finset.single_le_sum (f := fun B ↦ (wt B : ℝ) * N B) (fun _ _ ↦ by positivity) hBs).trans hNS)) (by linarith) hnl
  have heq : (∑ B ∈ s, fun (_ : Nat.Primes) (_ : Unit) ↦
      wt B • ShuktaAnalysis.geometricIteration (ShuktaAnalysis.triangularSlopeExpression k (lam B)) (1 / (2 * D B)) (N B)) =
      fun (_ : Nat.Primes) (_ : Unit) ↦
        ∑ B ∈ s, wt B • ShuktaAnalysis.geometricIteration (ShuktaAnalysis.triangularSlopeExpression k (lam B)) (1 / (2 * D B)) (N B) := by
    funext P α
    simp only [Finset.sum_apply]
  rw [← heq]
  exact ShuktaAnalyticData.HasValuationTableEntry.joinVal hreg s hs hadm (by
      rw [heq]
      refine IntervalProfileBounds.admissible_const_unit_profile (Finset.sum_induction _ (IsBoundedDecreasingDigitProfile n)
        (fun _ _ ↦ IsBoundedDecreasingDigitProfile.add) ⟨fun _ ↦ measurable_const, ⟨0, fun _ _ ↦ le_rfl⟩, fun _ _ ↦ le_rfl, fun _ _ ↦ rfl⟩
        fun B hBs ↦ (hst B hBs).smul (wt B)) (fun m μ ↦ ?_) (by linarith) hnl
      rw [Finset.sum_apply, Finset.sum_apply, NNReal.coe_sum]
      refine (Finset.sum_le_sum fun B hBs ↦ ?_).trans hNS
      simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
      exact mul_le_mul_of_nonneg_left (hle B hBs m μ) (wt B).coe_nonneg) hq
    (fun B hBs ↦ (Finset.single_le_sum (f := fun B ↦ (wt B : ℝ) * (N B * lam B * z * F ^ c))
      (fun i hi ↦ by have := hlam i hi; positivity) hBs).trans hGS)
    hGS (fun B hBs ↦ by linarith [d8 B hBs, one_div_le_one_div_of_le (by norm_num) hS]) fun B hBs ↦ ShuktaAnalyticData.HasValuationTableEntry.smul hreg
      (IntervalProfileBounds.admissible_const_unit_profile (hst B hBs)
        (fun m μ ↦ by linarith [hle B hBs m μ, hT B hBs, Nat.cast_nonneg (α := ℝ) (N B)]) (by linarith) hnl)
      (d7 B hBs) (hadm B hBs) hq (d9 B hBs) ((div_le_one (by positivity)).mpr (hT B hBs)) (by linarith [d8 B hBs])
      (hc w ω β S G F z (lam B) Y n (D B) (N B) k q hreg h1 h2 h3 h4 h5 h6 (d1 B hBs) (d2 B hBs) hn (d3 B hBs) hk
        (d4 B hBs) (d5 B hBs) (d6 B hBs) hq hz hzq hzS)

namespace RemainderBoxDecomposition

open ShuktaAnalysis.StepBoxUnion

theorem hasValuationTableEntry_sliced_remainder {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {m h k q q₁ κ : ℕ} [NeZero q] [NeZero q₁]
    {S G wd r ℓ H₀ e₀ T : ℝ} {β : L ≃ₐ[ℚ] L} (hreg : w.ShiftScaleData ω S G) (hDimensionLeSixRadius : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k)
    (hWidthPos : 0 < wd) (hr0 : 0 < r) (hq₁ : q₁ = q * ⌈S ^ 20⌉₊ ^ (2 * h))
    (hShiftDataFinTwoPow : w.ShiftData ω S (2 * m) (fun _ : Fin (2 ^ h) ↦ q)) (hShiftDataQ1 : w.ShiftData ω S (2 * m) (fun _ : Unit ↦ q₁))
    (hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6) (hDyadicExpLeFourteenM : (h : ℝ) ≤ 14 * m) (hProfileSumOrScaleBound : (m : ℝ) ^ 50 ≤ S)
    (hReferenceImageEq : H₀ ≤ T + S ^ 30) (hT : T ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ / 2) (hTopPowFourLeG : T ≤ G / 2)
    (hFourthPowerBound : 4 * S ^ 47 ≤ wd) (hRadiusLogProductBound : 1 ≤ (m : ℝ) ^ 2 * (200 * ℓ) ^ κ) (he₀ : e₀ ≤ 9200 * (m : ℝ) ^ 2 / S)
    (hEntryAtEachLevel : w.HasValuationTableEntry ω S (2 * m) (fun _ (_ : Unit) ↦ fun i μ ↦ (bandLogReductionSum m k wd r μ i).toNNReal) β (fun _ ↦ q₁)
      H₀ e₀) :
    w.HasValuationTableEntry ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ ↦
        (basePoint (2 ^ h) a (bandLogReductionSum m k wd r μ i / profileHeightBound (stepBandLimit m))).toNNReal) β (fun _ ↦ q)
      ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹ := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hm : (18485 : ℝ) ≤ m := by linarith
  have hmm := mul_le_mul_of_nonneg_right hm (by linarith : (0 : ℝ) ≤ m)
  have hmp : ∀ j ≤ 50, (m : ℝ) ^ j ≤ S := fun j hj ↦ (pow_le_pow_right₀ (by linarith) hj).trans hProfileSumOrScaleBound
  have hm2 := hmp 2 (by norm_num)
  have hb : (12 : ℝ) ≤ boxScale (stepBandLimit m) ∧ (boxScale (stepBandLimit m) : ℝ) ≤ m := by
    have : 1000000 ≤ m := by exact_mod_cast (by linarith : (1000000 : ℝ) ≤ m)
    unfold boxScale stepBandLimit
    constructor <;> norm_cast <;> omega
  have hΘ : 1 ≤ profileHeightBound (stepBandLimit m) := by
    unfold profileHeightBound
    linarith [Real.log_le_log (by norm_num) (by linarith [hb.1] : (2 : ℝ) ≤ boxScale (stepBandLimit m)), Real.log_two_gt_d9]
  have h47 : (0 : ℝ) ≤ S ^ 47 := by positivity
  have hS47 : S ^ 30 + h * S ^ 46 ≤ 2 * S ^ 47 ∧ 4 * S ^ 47 ≤ S ^ 50 := by
    constructor <;> linarith [mul_le_mul_of_nonneg_right (by linarith : (h : ℝ) ≤ S) (by positivity : (0 : ℝ) ≤ S ^ 46),
      pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ S) (by norm_num : 30 ≤ 47),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hS 3) h47]
  have hE : e₀ + 3 * h / S ≤ 9242 * (m : ℝ) ^ 2 / S := by
    have : 3 * (h : ℝ) / S ≤ 42 * m ^ 2 / S := div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith [show 9200 * (m : ℝ) ^ 2 / S + 42 * m ^ 2 / S = 9242 * m ^ 2 / S by ring]
  have hE' : 2 ^ h * (9242 * (m : ℝ) ^ 2 / S) + 1 / S ≤ ((m : ℝ) ^ 30)⁻¹ := by
    rw [mul_div_assoc', ← add_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hA (by positivity : (0 : ℝ) ≤ 9242 * m ^ 2 * m ^ 30),
      mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ m ^ 38),
      pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ m) (by norm_num : 30 ≤ 38), hmp 39 (by norm_num)]
  have hX := mul_le_mul_of_nonneg_left hRadiusLogProductBound hWidthPos.le
  have hL := hasValuationTableEntry_dyadic_split w hreg
    (RemainderBoxDecomposition.le_rpow_quarter_of_pow_four_le (by positivity) (by positivity)
      (by linarith [pow_le_pow_left₀ (by positivity) hA 4, hmp 25 (by norm_num),
        mul_le_mul_of_nonneg_right (by linarith : (16 : ℝ) ≤ m) (by positivity : (0 : ℝ) ≤ m ^ 24)]))
    hΘ (by unfold profileHeightBound; linarith [hb.2, Real.log_le_sub_one_of_pos (by linarith [hb.1] : (0 : ℝ) < boxScale (stepBandLimit m))])
    hq₁ hShiftDataFinTwoPow hShiftDataQ1
    (fun _ _ ↦ RemainderBoxDecomposition.isBoundedDecreasing_remainderProfile hDimensionLeSixRadius hk hWidthPos hr0)
    (fun _ _ i μ ↦ by
      rw [Real.coe_toNNReal _ (remainderBoxProfile_nonneg m k wd r μ i)]
      exact RemainderBoxDecomposition.remainderBoxProfile_le_totalCap hDimensionLeSixRadius hk hWidthPos hr0 μ i)
    (by linarith [hreg.1.2.1, hS47.1, hS47.2])
    (by linarith [mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ 2 ^ h),
      inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : (1 : ℝ) ≤ m) : (1 : ℝ) ≤ m ^ 30), (by positivity : (0 : ℝ) ≤ 1 / S)])
    hEntryAtEachLevel
  refine (hL.mono ((mul_le_mul_of_nonneg_left (by linarith [hS47.1] : H₀ + h * S ^ 46 ≤ m ^ 2 * wd * (200 * ℓ) ^ κ) (by positivity)).trans
    ((mul_le_mul_of_nonneg_right (div_le_self (by positivity) hΘ) (by linarith)).trans_eq (by ring)))
    (by linarith [(mul_le_mul_of_nonneg_left hE (by positivity)).trans (mul_le_mul_of_nonneg_right
      (div_le_self (by positivity : (0 : ℝ) ≤ 2 ^ h) hΘ) (by positivity : (0 : ℝ) ≤ 9242 * m ^ 2 / S))])).split_at_threshold
    fun _ _ ↦ ?_
  ext α i μ
  simp only [RemainderBoxDecomposition.linearSliceRamp_toNNReal_eq_min, Real.coe_toNNReal _ (remainderBoxProfile_nonneg m k wd r μ i)]
  congr 2
  push_cast
  ring

end RemainderBoxDecomposition
-- @@R:C2
open ShuktaAnalysis.StepBoxUnion

set_option maxHeartbeats 800000 in
open ShuktaAnalysis.RemainderBoxDecomposition in
/-- Produces valuation table entries for dyadic slices of the remainder profile from the remainder hypothesis. -/
theorem exists_sliced_remainder_tableEntry (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hR : intervalMixingProfile L) :
    ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (β : L ≃ₐ[ℚ] L) (g : IsScaledIntegral) (Lp m h k Y q : ℕ) [NeZero q] (ℓ S G wd r : ℝ),
      w.GaloisWindowRegime κ ω g Lp m h k Y ℓ S G wd → r ∈ Set.Icc (1 / 2 : ℝ) 2 → IsAdmissibleShiftModulus κ ω m ℓ S wd (2 * m) q →
      w.HasValuationTableEntry ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ ↦
          (basePoint (2 ^ h) a (bandLogReductionSum m k wd r μ i / profileHeightBound (stepBandLimit m))).toNNReal) β (fun _ ↦ q)
        ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹ := by
  obtain ⟨c, hc⟩ := exists_tableEntry_weighted_cutoff_sum L hR
  refine ⟨c + 50, by omega, fun w ω β g Lp m h k Y q _ ℓ S G wd r hA hr hq ↦ ?_⟩
  have R := hA.1
  have hreg := hA.weight_regularity
  have hS : (100 : ℝ) ≤ S := R.weight_regularity.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hm := R.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hm0 : (0 : ℝ) < m := by linarith
  have mesh : ∀ j ≤ 40 * (c + 50), (m : ℝ) ^ j ≤ S := fun j hj ↦ (pow_le_pow_right₀ hm1 hj).trans R.mesh_pow_le_scale
  have hmS : (m : ℝ) ≤ S := by simpa using mesh 1 (by omega)
  have hℓ := R.log_bound_ge_two_hundred
  have hlogm : log m ≤ ℓ := (Real.log_le_log hm0 hmS).trans R.log_scale_le_log_bound
  have h200 : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have hℓm : ℓ ≤ m := by linarith [(le_self_pow₀ h200 (by omega : c + 50 ≠ 0)).trans R.log_bound_pow_le_mesh]
  have hℓc3 : ℓ ^ (c + 3) ≤ m :=
    (pow_le_pow_left₀ (by linarith) (by linarith) _).trans ((pow_le_pow_right₀ h200 (by omega)).trans R.log_bound_pow_le_mesh)
  have h24 : 24000 * ℓ ^ (c + 4) ≤ (200 * ℓ) ^ (c + 50) := by
    have h1 : (200 * ℓ) ^ (c + 4) ≤ (200 * ℓ) ^ (c + 50) := pow_le_pow_right₀ h200 (by omega)
    have h2 : (200 : ℝ) ^ 4 ≤ 200 ^ (c + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : 0 ≤ ℓ ^ (c + 4) := by positivity
    rw [mul_pow] at h1
    nlinarith
  have hℓ4 : ℓ ^ (c + 4) ≤ (m : ℝ) ^ 2 := by
    rw [pow_succ, sq]
    exact mul_le_mul hℓc3 hℓm (by linarith) (by linarith)
  have hk1 : (1 : ℝ) ≤ k := (one_le_pow₀ hS1).trans R.scale_pow_le_arity
  have hkS : (1 : ℝ) ≤ k * S := one_le_mul_of_one_le_of_one_le hk1 hS1
  have hpr : 1 ≤ g.gridRatioPower Lp := one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.log_step_pos.le)
  have hβE : g.β ≤ g.gridEndpoint Lp := le_mul_of_one_le_right g.base_scale_pos.le hpr
  have hβ : g.β ≤ wd := hβE.trans ((le_mul_of_one_le_right (by linarith [g.base_scale_pos])
    (one_le_pow₀ hm1)).trans R.half_width_le_window_log_width)
  have hkc : ∀ j ≤ c + 50, (k : ℝ) * ((k : ℝ) * S) ^ j ≤ wd := fun j hj ↦
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hkS hj) (by linarith)).trans (R.arity_scale_pow_le_beta.trans hβ)
  have hkS' : S ≤ k * S := by nlinarith
  have hSwd : S ^ (c + 50) ≤ wd := by
    nlinarith [hkc _ le_rfl, one_le_pow₀ hkS (n := c + 50), pow_le_pow_left₀ (by linarith) hkS' (c + 50)]
  have hwd1 : (1 : ℝ) ≤ wd := (one_le_pow₀ hS1).trans hSwd
  have h47 : 4 * S ^ 47 ≤ wd := by
    nlinarith [pow_le_pow_right₀ hS1 (by omega : 50 ≤ c + 50), pow_le_pow_left₀ (by norm_num) hS 3,
      pow_nonneg hS0.le 47]
  have hsq : (m : ℝ) ^ 4 ≤ sqrt S := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact mesh 8 (by omega))
  have hh := SplitWindowArithmetic.channels_le_ten_mul_log_bound hm0 (by linarith) R.two_pow_channels_le hlogm
  have := NeZero.pos q
  obtain ⟨hqq, D, -, hD, hlogq⟩ :=
    SplitWindowArithmetic.exists_log_inflated_modulus_shift (Nat.one_le_cast.2 this) hS1 (by linarith) R.log_scale_le_log_bound hh
  have : NeZero (q * ⌈S ^ 20⌉₊ ^ (2 * h)) := ⟨by positivity⟩
  have hlq : log ((q * ⌈S ^ 20⌉₊ ^ (2 * h) : ℕ) : ℝ) ≤ 2 * m * ℓ ^ 2 := by nlinarith [hq.2, sq_nonneg ℓ]
  have hzm : 2 * m * ℓ ^ 2 ≤ (m : ℝ) ^ 4 := by
    have : 2 * m * ℓ ^ 2 ≤ 2 * m * (m : ℝ) ^ 2 := by gcongr
    nlinarith [pow_pos hm0 3]
  have hz1 : (1 : ℝ) ≤ 2 * m * ℓ ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
  have hSD := hA.shift_data_of_admissible_modulus hq hA.degree_mul_log_sq_le_scale
  have hℓ3 : ℓ * (2 * m * ℓ ^ 2) ≤ S := by
    have : ℓ * (2 * m * ℓ ^ 2) ≤ m * (2 * m * (m : ℝ) ^ 2) := by gcongr
    nlinarith [mesh 5 (by omega), pow_pos hm0 4]
  have hSDQ1 : w.ShiftData ω S (2 * m) (fun _ : Unit ↦ q * ⌈S ^ 20⌉₊ ^ (2 * h)) := fun _ ↦
    ⟨(mul_le_mul (w.card_basis_index_le_field_constant.trans hA.2.2) hlq (Real.log_natCast_nonneg _) (by linarith)).trans hℓ3,
      fun P hP ↦ (((hSD Unit).1 ()).2 P hP).trans hqq⟩
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [ω.prime_weights_sum_one]; norm_num)
  have h4 := R.one_le_four_mul_m_sq_wd_mul_S
  have hlogY : log Y ≤ ℓ := (Real.log_le_log (by linarith [(one_le_pow₀ h4).trans R.window_scale_pow_le_cutoff])
    (by exact_mod_cast (R.thin P₀ hP₀).1.le)).trans (R.log_prime_le_log_bound P₀ hP₀)
  have hw := fun B ↦ Real.coe_toNNReal _ (blockWeightCoeff_nonneg B)
  obtain ⟨hs1, hs2⟩ := sum_blockWeight_mul_cutoff_bounds hm hr (by linarith : (0 : ℝ) < wd) hℓ hlogm
  have hT : ∑ B ∈ Finset.Icc 2 (stepBandLimit m), (((log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B).toNNReal : ℝ≥0) : ℝ) *
      ((core_existence_of_weak_reduction B : ℝ) * bandNormalizedScale m wd r B * (2 * m * ℓ ^ 2) * ℓ ^ c) ≤
      12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) := by
    simp only [hw]
    have := mul_le_mul_of_nonneg_right hs1 (by positivity : (0 : ℝ) ≤ 2 * m * ℓ ^ 2 * ℓ ^ c)
    rw [Finset.sum_mul] at this
    convert this using 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · ring
  have hG2 : 12000 * (m : ℝ) ^ 2 * wd * ℓ ^ (c + 4) ≤ G / 2 := by
    have h100 : (100 : ℝ) ≤ (m : ℝ) ^ 4 * wd ^ 3 :=
      le_trans (by norm_num) (mul_le_mul (pow_le_pow_left₀ (by norm_num) hm 4) (one_le_pow₀ hwd1) (by norm_num) (by positivity))
    linarith [R.window_top_pow_four_le_budget, mul_le_mul_of_nonneg_left hℓ4 (by positivity : (0 : ℝ) ≤ 12000 * (m : ℝ) ^ 2 * wd),
      mul_le_mul_of_nonneg_left h100 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 4 * wd), (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 4 * wd)]
  have he₀ : ∑ B ∈ Finset.Icc 2 (stepBandLimit m),
      ((((log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B).toNNReal : ℝ≥0) : ℝ) *
        (10 * (core_existence_of_weak_reduction B : ℝ) / S) + 1 / S) + 1 / S ≤ 9200 * (m : ℝ) ^ 2 / S := by
    simp only [hw]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, show ∑ B ∈ Finset.Icc 2 (stepBandLimit m),
      log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B * (10 * (core_existence_of_weak_reduction B : ℝ) / S) =
      10 / S * ∑ B ∈ Finset.Icc 2 (stepBandLimit m), log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B *
        core_existence_of_weak_reduction B by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hcard : ((Finset.Icc 2 (stepBandLimit m)).card : ℝ) ≤ m := Nat.cast_le.2 (by rw [Nat.card_Icc]; unfold stepBandLimit; omega)
    rw [show ∀ x y : ℝ, 10 / S * x + y * (1 / S) + 1 / S = (10 * x + y + 1) / S by intros; ring]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hℓm hm0.le]) hS0.le
  have hE := hc w ω β S G ℓ (2 * m * ℓ ^ 2) Y (2 * m) k (q * ⌈S ^ 20⌉₊ ^ (2 * h)) (Finset.Icc 2 (stepBandLimit m))
    (bandNormalizedScale m wd r) (· + 5) core_existence_of_weak_reduction (fun B ↦ (log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B).toNNReal)
    hreg hA.2.2 (ShuktaAnalyticData.HasTripleDivisorWindow.mono w (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))) hA.2.1)
    (by linarith) R.log_scale_le_log_bound R.log_budget_le_log_bound hlogY
    (by push_cast; exact le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))) (hzm.trans hsq))
    ((pow_le_pow_right₀ hS1 (by omega)).trans R.scale_pow_le_arity) hSDQ1 hz1 hlq (hzm.trans hsq)
    ((Nat.cast_le.2 (by rw [Nat.card_Icc]; unfold stepBandLimit; omega)).trans hmS)
    (fun B hB ↦ block_cutoff_parameters_admissible hm hr hwd1 hℓ hlogm hℓm hℓc3 hB hsq (mesh 4 (by omega)) hS1 (by linarith)
      (hkc c (by omega)) ((pow_le_pow_right₀ h4 (by omega)).trans R.window_scale_pow_le_cutoff) R.window_top_pow_four_le_budget)
    (by simp only [hw]; linarith [hs2, mesh 3 (by omega), mul_le_mul_of_nonneg_right hℓm hm0.le,
      mul_le_mul_of_nonneg_right (show (910 : ℝ) ≤ m by linarith) (sq_nonneg (m : ℝ))])
    (hT.trans (by linarith [R.weight_regularity.2.1, pow_pos hS0 50]))
  refine RemainderBoxDecomposition.hasValuationTableEntry_sliced_remainder hreg hm (by exact_mod_cast hk1) (by linarith) (by linarith [hr.1]) rfl
    (hSD (Fin (2 ^ h))).1 hSDQ1 R.two_pow_channels_le (by linarith) (mesh 50 (by omega)) le_rfl
    (hT.trans (by nlinarith [mul_le_mul_of_nonneg_left h24 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2 * wd)])) (hT.trans hG2) h47
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) (one_le_pow₀ h200)) he₀ ?_
  convert hE using 1
  funext P u i μ
  apply NNReal.coe_injective
  simp only [sum_stepDigitProfile_eq_remainder, Real.coe_toNNReal _ (remainderBoxProfile_nonneg m k wd r μ i)]

-- @@R:D
private lemma initialIndicatorProfile_le_one (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) : initialIndicatorProfile j I m μ ≤ 1 := by
  unfold initialIndicatorProfile
  split_ifs
  · by_cases h : μ ∈ I <;> simp [h]
  · simp

private lemma initialIndicatorProfile_empty (j : ℕ) : initialIndicatorProfile j (∅ : Set ℝ) = 0 := by
  funext m μ
  unfold initialIndicatorProfile
  split_ifs <;> simp

private lemma isBoundedDecreasing_sum_indicator {n : ℕ} (s : Finset ℕ) (j : ℕ → ℕ) (I : ℕ → Set ℝ)
    (hj : ∀ d ∈ s, j d ≤ n) (hI : ∀ d ∈ s, MeasurableSet (I d)) :
    IsBoundedDecreasingDigitProfile n (∑ d ∈ s, initialIndicatorProfile (j d) (I d)) := by
  refine ⟨fun m ↦ ?_, ⟨s.card, fun m μ ↦ ?_⟩, fun m μ ↦ ?_, fun m hm ↦ ?_⟩
  · simp only [Finset.sum_apply]
    convert Finset.measurable_sum s (f := fun d μ ↦ initialIndicatorProfile (j d) (I d) m μ) (fun d hd ↦ by
      unfold initialIndicatorProfile
      split_ifs
      exacts [measurable_const.indicator (hI d hd), measurable_const]) using 1
    funext μ
    simp [Finset.sum_apply]
  · simp only [Finset.sum_apply]
    exact (Finset.sum_le_sum fun d _ ↦ initialIndicatorProfile_le_one _ _ _ _).trans (by simp)
  · simp only [Finset.sum_apply]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    unfold initialIndicatorProfile
    split_ifs <;> first | exact le_rfl | omega | simp
  · funext μ
    simp only [Finset.sum_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have : ¬ m < j d := by have := hj d hd; omega
    simp [initialIndicatorProfile, this]

/-- Constructs a valuation table entry for chains of interval indicator digit profiles from the lower hypothesis. -/
theorem exists_tableEntry_indicator_chain (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hW : HasIntervalIndicatorEntries L) :
    ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (β : L ≃ₐ[ℚ] L) (S G T : ℝ) (Y n q : ℕ) [NeZero q] (p : ℕ → ℝ),
    w.ShiftScaleData ω S G → w.fieldConstant ≤ T → 100 ≤ T → T ^ c ≤ S → w.HasTripleDivisorWindow ω Y (S ^ c)⁻¹ → n * log (2 * Y) ≤ T →
    1 ≤ n → (n : ℝ) ≤ S → 1 ≤ p 0 → (∀ d < n, p d ≤ p (d + 1)) →
    (∀ d < n, (S * p (d + 1) / p d) ^ c ≤ p d) → (p n * S) ^ c ≤ Y → (p n * S) ^ c ≤ ω.Λ →
    (Y : ℝ) ^ n * (p n * S) ^ c ≤ q → (q : ℝ) ≤ exp T → w.ShiftData ω S n (fun _ : Unit ↦ q) →
    ∑ d ∈ Finset.range n, p (d + 1) * T ^ c ≤ G →
    w.HasValuationTableEntry ω S n (fun (_ : Nat.Primes) (_ : Unit) ↦
        ∑ d ∈ Finset.range n, initialIndicatorProfile (d + 1) (Set.Ioc (p d) (p (d + 1))))
      β (fun _ ↦ q) (∑ d ∈ Finset.range n, p (d + 1) * T ^ c + S ^ 30) (n / T + 1 / S) := by
  obtain ⟨c, hc⟩ := hW
  refine ⟨c, fun w ω β S G T Y n q _ p hreg hT0 hT hTS hY hnY hn1 hnS hp0 hmono hstep hpY hpΛ hYq hqT hF hG ↦ ?_⟩
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have key : ∀ k d, d + k ≤ n → p d ≤ p (d + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => exact fun d hd ↦ (ih d (by omega)).trans (hmono (d + k) (by omega))
  have hpn : ∀ d ≤ n, p d ≤ p n := fun d hd ↦ by
    have := key (n - d) d (by omega)
    rwa [Nat.add_sub_cancel' hd] at this
  have hp1 : ∀ d ≤ n, 1 ≤ p d := fun d hd ↦ hp0.trans (by simpa using key d 0 (by omega))
  set s := (Finset.range n).filter (fun d ↦ p d < p (d + 1)) with hs
  have hsr : s ⊆ Finset.range n := Finset.filter_subset _ _
  have hsn : s.card ≤ n := (Finset.card_filter_le _ _).trans (by simp)
  set a : ℕ → Nat.Primes → Unit → ℕ → ℝ → ℝ≥0 := fun d _ _ ↦ initialIndicatorProfile (d + 1) (Set.Ioc (p d) (p (d + 1))) with ha
  have hpos : ∀ d ∈ Finset.range n, 0 ≤ p (d + 1) * T ^ c := fun d hd ↦ by
    have := hp1 (d + 1) (by simp at hd; omega)
    positivity
  have hadm : ∀ t ⊆ Finset.range n, HasBoundedPrimeDigitProfiles ω S n (∑ d ∈ t, a d) := by
    intro t ht
    refine ⟨fun P _ ↦ ⟨fun α ↦ ?_, fun α m μ ↦ ?_⟩, by simp; linarith,
      IntervalProfileBounds.order_mul_log_prime_le_of_shift_data (by linarith) hF.toRationalShuktaData⟩
    · have : (∑ d ∈ t, a d) P α = ∑ d ∈ t, initialIndicatorProfile (d + 1) (Set.Ioc (p d) (p (d + 1))) := by
        simp [ha, Finset.sum_apply]
      rw [this]
      exact isBoundedDecreasing_sum_indicator t _ _ (fun d hd ↦ by have := ht hd; simp at this; omega)
        (fun d _ ↦ measurableSet_Ioc)
    · have h1 : (∑ d ∈ t, a d) P α m μ ≤ ∑ _d ∈ t, (1 : ℝ≥0) := by
        simp only [Finset.sum_apply, ha]
        exact Finset.sum_le_sum fun d _ ↦ initialIndicatorProfile_le_one _ _ _ _
      have : (t.card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_card ht).trans (by simp)
      have h2 : ((∑ _d ∈ t, (1 : ℝ≥0) : ℝ≥0) : ℝ) = t.card := by simp
      linarith [NNReal.coe_le_coe.2 h1]
  have hent : ∀ d ∈ s, w.HasValuationTableEntry ω S n (a d) β (fun _ ↦ q) (p (d + 1) * T ^ c) T⁻¹ := by
    intro d hd
    have hdn : d < n := by simpa using hsr hd
    have hWp : (p (d + 1) * S) ^ c ≤ (p n * S) ^ c :=
      pow_le_pow_left₀ (by have := hp1 (d + 1) (by omega); positivity) (mul_le_mul_of_nonneg_right (hpn (d + 1) (by omega)) hS0) c
    exact hc w ω β S G T (p d) (p (d + 1)) Y n (d + 1) q hreg hT0 hT hTS hY hnY (by omega) (by omega)
      (hp1 d (by omega)) (hstep d hdn) (Finset.mem_filter.mp hd).2 (hWp.trans hpY) (hWp.trans hpΛ)
      ((mul_le_mul_of_nonneg_left hWp (by positivity)).trans hYq) hqT
  have hss : ∑ d ∈ s, p (d + 1) * T ^ c ≤ ∑ d ∈ Finset.range n, p (d + 1) * T ^ c :=
    Finset.sum_le_sum_of_subset_of_nonneg hsr (fun d hd _ ↦ hpos d hd)
  have hsum := ShuktaAnalyticData.HasValuationTableEntry.joinVal hreg s ((by exact_mod_cast hsn : (s.card : ℝ) ≤ n).trans hnS)
    (fun d hd ↦ by simpa using hadm {d} (by simpa using hsr hd)) (hadm s hsr) hF (B := fun d ↦ p (d + 1) * T ^ c) (e := fun _ ↦ T⁻¹)
    (fun d hd ↦ (Finset.single_le_sum hpos (hsr hd)).trans hG) (hss.trans hG) (fun _ _ ↦ inv_le_one_of_one_le₀ (by linarith)) hent
  rw [show (fun (_ : Nat.Primes) (_ : Unit) ↦
      ∑ d ∈ Finset.range n, initialIndicatorProfile (d + 1) (Set.Ioc (p d) (p (d + 1)))) = ∑ d ∈ s, a d by
    funext P α
    simp only [Finset.sum_apply, ha, hs]
    refine (Finset.sum_filter_of_ne fun d _ h ↦ ?_).symm
    by_contra hlt
    exact h (by rw [Set.Ioc_eq_empty hlt, initialIndicatorProfile_empty])]
  have : ∑ _d ∈ s, T⁻¹ ≤ (n : ℝ) / T := by
    rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsn) (by positivity)
  exact hsum.mono_bounds (by linarith) (by linarith)

open ShuktaAnalysis.StepBoxUnion
namespace LowerProfileIndicatorDecomp

private theorem exists_bounded_endpoints_sum_indicator {g : IsScaledIntegral} {L : ℕ} (t : EquivariantLimitData g L) {n' : ℕ} (hn : t.n ≤ n') :
    ∃ p : ℕ → ℝ, Monotone p ∧ (∀ d, g.β ≤ p d) ∧ (∀ d, p d ≤ g.gridEndpoint L) ∧
      t.prefixRankDropProfile L = ∑ d ∈ Finset.range n', initialIndicatorProfile (d + 1) (Set.Ioc (p d) (p (d + 1))) := by
  by_cases hL : L ≤ g.K
  · obtain ⟨p, hmono, hβ, hi, -, hsum⟩ := t.exists_endpoints_eq_sum_indicator hn hL
    refine ⟨p, hmono, hβ, fun d ↦ ?_, hsum⟩
    obtain ⟨i, hNotLtLowerIdx, hpi⟩ := hi d
    rw [hpi, IsScaledIntegral.gridEndpoint, IsScaledIntegral.gridRatioPower]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hNotLtLowerIdx) g.log_step_pos.le)) g.base_scale_pos.le
  · push_neg at hL
    have h0 : t.rankProfile 0 = 0 := by rw [← t.flat g.K hL]; exact t.zero g.K le_rfl
    have hVanishing : ∀ i, t.rankProfile i = 0 := fun i ↦ Nat.le_zero.mp (h0 ▸ t.anti (Nat.zero_le i))
    let t0 : EquivariantLimitData g 0 :=
      ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i), fun _ _ ↦ rfl⟩
    obtain ⟨p, hmono, hβ, hi, -, hsum⟩ :=
      t0.exists_endpoints_eq_sum_indicator (n' := n') (Nat.zero_le _) (Nat.zero_le _)
    refine ⟨p, hmono, hβ, fun d ↦ ?_, ?_⟩
    · obtain ⟨i, hGradedIndep, hpi⟩ := hi d
      obtain rfl : i = 0 := by omega
      rw [hpi, IsScaledIntegral.gridEndpoint, IsScaledIntegral.gridRatioPower]
      simp only [CharP.cast_eq_zero, zero_mul, Real.exp_zero, mul_one]
      exact le_mul_of_one_le_right g.base_scale_pos.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg L) g.log_step_pos.le))
    · rw [← hsum]
      funext m μ
      simp [EquivariantLimitData.prefixRankDropProfile, EquivariantLimitData.binomialLayer, hVanishing]

end LowerProfileIndicatorDecomp

/-- Produces a valuation table entry for the lower equivariant limit profile from the lower hypothesis. -/
theorem exists_lower_limit_tableEntry (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hW : HasIntervalIndicatorEntries L) :
    ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (β : L ≃ₐ[ℚ] L) (g : IsScaledIntegral) (Lp m h k Y q : ℕ) [NeZero q] (ℓ S G wd : ℝ)
      (t : EquivariantLimitData g Lp),
      w.GaloisWindowRegime κ ω g Lp m h k Y ℓ S G wd → t.n ≤ 2 * m → IsAdmissibleShiftModulus κ ω m ℓ S wd (2 * m) q →
      w.HasValuationTableEntry ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) ↦ t.prefixRankDropProfile Lp) β (fun _ ↦ q) (m * wd)
        ((m : ℝ) ^ 38)⁻¹ := by
  obtain ⟨c, hc⟩ := exists_tableEntry_indicator_chain L hW
  refine ⟨c + 31, by omega, fun w ω β g Lp m h k Y q _ ℓ S G wd t hR ht hB ↦ ?_⟩
  obtain ⟨p, hmono, hβp, hpj, hsum⟩ := LowerProfileIndicatorDecomp.exists_bounded_endpoints_sum_indicator t ht
  have R := hR.1
  have hc31 : c ≤ c + 31 := by omega
  have hm := R.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hmN : 1 ≤ m := by exact_mod_cast hm1
  have hS1 : (1 : ℝ) ≤ S := le_trans (by norm_num) R.weight_regularity.1
  have mesh : ∀ j ≤ 40 * (c + 31), (m : ℝ) ^ j ≤ S := fun j hj ↦ (pow_le_pow_right₀ hm1 hj).trans R.mesh_pow_le_scale
  have hℓ := R.log_bound_ge_two_hundred
  have hℓm : ℓ ≤ m := by
    linarith [(le_self_pow₀ (by linarith : (1 : ℝ) ≤ 200 * ℓ) (by omega : c + 31 ≠ 0)).trans R.log_bound_pow_le_mesh]
  have hpr : 1 ≤ g.gridRatioPower Lp := one_le_exp (mul_nonneg (Nat.cast_nonneg Lp) g.log_step_pos.le)
  have hX1 : 1 ≤ S * g.gridRatioPower Lp := one_le_mul_of_one_le_of_one_le hS1 hpr
  have hSβ : S ^ (c + 31) ≤ g.β :=
    (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) hpr) _).trans R.scale_grid_span_pow_le_beta
  have hβ1 : 1 ≤ g.β := (one_le_pow₀ hS1).trans hSβ
  have hβE : g.β ≤ g.gridEndpoint Lp := le_mul_of_one_le_right (by linarith) hpr
  have hE0 : 0 ≤ g.gridEndpoint Lp := by linarith
  have hEw : ∀ e ≤ 40 * (c + 31) + 2, g.gridEndpoint Lp * (m : ℝ) ^ e ≤ wd := fun e he ↦
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 he) hE0).trans R.half_width_le_window_log_width
  have hEwd : g.gridEndpoint Lp ≤ wd := by simpa using hEw 0 (Nat.zero_le _)
  have hwd1 : (1 : ℝ) ≤ wd := by linarith
  have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have hw4 : wd ≤ 4 * ((m : ℝ) ^ 2 * wd) := by nlinarith
  have hA1 := R.one_le_four_mul_m_sq_wd_mul_S
  have hp0 : ∀ d, 0 ≤ p d := fun d ↦ by linarith [hβp d]
  have hpc : ∀ d, (p d * S) ^ c ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) := fun d ↦
    (pow_le_pow_left₀ (mul_nonneg (hp0 d) (by linarith)) (mul_le_mul_of_nonneg_right ((hpj d).trans (hEwd.trans hw4))
      (by linarith)) c).trans (pow_le_pow_right₀ hA1 hc31)
  obtain ⟨P0, hP0⟩ : ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [ω.prime_weights_sum_one]; norm_num)
  have hYP : (Y : ℝ) ≤ (P0 : ℕ) := by exact_mod_cast (R.thin P0 hP0).1.le
  have hY1 : (1 : ℝ) ≤ Y := le_trans (one_le_pow₀ hA1) R.window_scale_pow_le_cutoff
  have hm3 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 40 := pow_le_pow_right₀ hm1 (by norm_num)
  have hlq : log q ≤ (m : ℝ) ^ 3 :=
    hB.2.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hℓm 2) (by linarith)).trans_eq (by ring))
  have hF4 : 4 * S ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) := by
    have h4 : 4 * S ^ 20 ≤ (4 * S) ^ 20 := by rw [mul_pow]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ S) 20]
    exact h4.trans ((pow_le_pow_left₀ (by linarith)
      (by nlinarith [one_le_mul_of_one_le_of_one_le hm2 hwd1]) 20).trans (pow_le_pow_right₀ hA1 (by omega)))
  have hsp : ∑ d ∈ Finset.range (2 * m), p (d + 1) * ((m : ℝ) ^ 40) ^ c ≤ g.gridEndpoint Lp * (m : ℝ) ^ (40 * c + 2) := by
    calc _ ≤ ∑ _d ∈ Finset.range (2 * m), g.gridEndpoint Lp * (m : ℝ) ^ (40 * c) :=
          Finset.sum_le_sum fun d _ ↦ by rw [← pow_mul]; exact mul_le_mul_of_nonneg_right (hpj _) (by positivity)
      _ ≤ _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_add]
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right (show 2 * (m : ℝ) ≤ (m : ℝ) ^ 2 by nlinarith)
            (by positivity : (0 : ℝ) ≤ g.gridEndpoint Lp * (m : ℝ) ^ (40 * c))]
  rw [hsum]
  refine (hc w ω β S G ((m : ℝ) ^ 40) Y (2 * m) q p hR.weight_regularity ?_ ?_ ?_ ?_ ?_ (by omega) ?_
    ?_ (fun d _ ↦ hmono (Nat.le_succ d)) ?_ ?_ ?_ ?_ ?_ ?_ ?_).mono_bounds ?_ ?_
  · exact hR.2.2.trans (hℓm.trans (le_self_pow₀ hm1 (by norm_num)))
  · exact le_trans (by norm_num) (hm.trans (le_self_pow₀ hm1 (by norm_num)))
  · rw [← pow_mul]
    exact mesh _ (by omega)
  · exact ShuktaAnalyticData.HasTripleDivisorWindow.mono (w := w) (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 hc31)) hR.2.1
  · have : log (2 * Y) ≤ 2 * m := by
      have := Real.log_le_log (by linarith) (show (2 : ℝ) * Y ≤ 2 * (P0 : ℕ) by linarith)
      rw [Real.log_mul (by norm_num) (by exact_mod_cast P0.2.pos.ne' : ((P0 : ℕ) : ℝ) ≠ 0)] at this
      linarith [Real.log_two_lt_d9, R.log_prime_le_log_bound P0 hP0]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * m)]
  · push_cast
    nlinarith [mesh 2 (by omega)]
  · exact hβ1.trans (hβp 0)
  · intro d _
    have hpd : 0 < p d := by linarith [hβp d]
    have : S * p (d + 1) / p d ≤ S * g.gridRatioPower Lp := by
      rw [div_le_iff₀ hpd]
      have : p (d + 1) ≤ g.gridRatioPower Lp * p d :=
        (hpj _).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hβp d) (by linarith))
      nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ S)]
    exact (pow_le_pow_left₀ (div_nonneg (mul_nonneg (by linarith) (hp0 _)) hpd.le) this c).trans
      ((pow_le_pow_right₀ hX1 hc31).trans (R.scale_grid_span_pow_le_beta.trans (hβp d)))
  · exact (hpc _).trans R.window_scale_pow_le_cutoff
  · exact (hpc _).trans R.window_scale_pow_le_total_weight
  · exact (mul_le_mul (pow_le_pow_left₀ (by linarith) hYP _) (hpc _) (pow_nonneg (mul_nonneg (hp0 _) (by linarith)) _)
      (by positivity)).trans (hB.1 P0 hP0)
  · exact (Real.log_le_iff_le_exp (Nat.cast_pos.2 (NeZero.pos q))).1 (hlq.trans hm3)
  · exact fun _ ↦ ⟨(mul_le_mul (w.card_basis_index_le_field_constant.trans (hR.2.2.trans hℓm)) hlq (Real.log_natCast_nonneg q)
      (by positivity)).trans (by linarith [mesh 4 (by omega)]), fun P hP ↦ by
        linarith [mul_le_mul_of_nonneg_left hF4 (by positivity : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ (2 * m)), hB.1 P hP]⟩
  · exact hsp.trans ((hEw _ (by omega)).trans (hw4.trans ((le_self_pow₀ (by linarith) (by norm_num)).trans
      R.window_top_pow_four_le_budget)))
  · have h3 := hEw (40 * c + 3) (by omega)
    rw [pow_succ] at h3
    linarith [mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ m by linarith)
      (by positivity : (0 : ℝ) ≤ g.gridEndpoint Lp * (m : ℝ) ^ (40 * c + 2)), le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ wd) hm1,
      ((pow_le_pow_right₀ hS1 (by omega : 30 ≤ c + 31)).trans hSβ).trans hβE,
      le_mul_of_one_le_right hE0 (one_le_pow₀ hm1 : (1 : ℝ) ≤ (m : ℝ) ^ (40 * c + 2))]
  · push_cast
    have hm38 : (0 : ℝ) < (m : ℝ) ^ 38 := by positivity
    have h1 : 2 * (m : ℝ) / (m : ℝ) ^ 40 ≤ ((m : ℝ) ^ 38)⁻¹ / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num),
        show (m : ℝ) ^ 40 = (m : ℝ) ^ 38 * (m : ℝ) ^ 2 by ring, ← mul_assoc, inv_mul_cancel₀ hm38.ne', one_mul]
      nlinarith
    have h2 : 1 / S ≤ ((m : ℝ) ^ 38)⁻¹ / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      calc (1 : ℝ) * 2 ≤ m := by linarith
        _ = ((m : ℝ) ^ 38)⁻¹ * ((m : ℝ) ^ 38 * m) := by rw [← mul_assoc, inv_mul_cancel₀ hm38.ne', one_mul]
        _ = ((m : ℝ) ^ 38)⁻¹ * (m : ℝ) ^ 39 := by ring
        _ ≤ ((m : ℝ) ^ 38)⁻¹ * S := mul_le_mul_of_nonneg_left (mesh 39 (by omega)) (by positivity)
    linarith

-- @@R:E
/-- Equivalence splitting a finite index type into a distinguished element and its complement. -/
private def sumUnitComplEquiv {σ : Type} [DecidableEq σ] (α : σ) : Unit ⊕ {γ : σ // γ ≠ α} ≃ σ where
  toFun := Sum.elim (fun _ ↦ α) Subtype.val
  invFun γ := if h : γ = α then Sum.inl () else Sum.inr ⟨γ, h⟩
  left_inv y := by rcases y with _ | ⟨γ, hγ⟩ <;> simp [*]
  right_inv γ := by by_cases h : γ = α <;> simp [h]

/-- Combines single-coordinate valuation table entries into a joint family valuation table entry. -/
theorem ShuktaAnalyticData.HasValuationTableEntry.of_unit_index_entries {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] [DecidableEq σ] (hσ : (Fintype.card σ : ℝ) ≤ S) {s : σ → Nat.Primes → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : σ → ℝ} (hB : ∀ α, B α ≤ G) (hBs : ∑ α, B α ≤ G)
    (he : ∀ α, e α ≤ 1) (hst : ∀ α, ∀ P ∈ ω.S, IsBoundedDecreasingDigitProfile n (s α P)) (hle : ∀ α P m μ, (s α P m μ : ℝ) ≤ 1)
    (hFieldAdmissible : w.ShiftData ω S n q) (h : ∀ α, w.HasValuationTableEntry ω S n (fun P (_ : Unit) ↦ s α P) β (fun _ ↦ q α) (B α) (e α)) :
    w.HasValuationTableEntry ω S n (fun P α ↦ s α P) β q (∑ α, B α + S ^ 31) (∑ α, e α + 1 / S) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have hV : IsBoundedDecreasingDigitProfile n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ ↦ measurable_const, ⟨0, fun _ _ ↦ le_rfl⟩, fun _ _ ↦ le_rfl, fun _ _ ↦ rfl⟩
  rcases isEmpty_or_nonempty σ with _ | ⟨⟨α₀⟩⟩
  · intro X _
    rw [show (fun P (α : σ) ↦ s α P) = 0 from funext fun _ ↦ funext isEmptyElim]
    exact (w.valuation_witness_zero_profiles ω (by linarith) n _).mono (by simp; positivity) (by simp; positivity)
  have hD := IntervalProfileBounds.order_mul_log_prime_le_of_shift_data hS1 fun (_ : Unit) ↦ ShuktaAnalyticData.ShiftData.toRationalShuktaData w hFieldAdmissible α₀
  have hsum : ∑ α : σ, (fun P γ ↦ if γ = α then s α P else 0) = fun P γ ↦ s γ P := by
    funext P γ
    simp [Finset.sum_apply]
  have hS := joinVal hreg Finset.univ (by simpa using hσ) (a := fun α P (γ : σ) ↦ if γ = α then s α P else 0)
    (fun α _ ↦ ⟨fun P hP ↦ ⟨fun γ ↦ by by_cases hγ : γ = α <;> simp [hγ, hst α P hP, hV],
      fun γ m μ ↦ by by_cases hγ : γ = α <;> simp [hγ, (hle α P m μ).trans hS1] <;> linarith⟩, hσ, hD⟩)
    (hsum ▸ ⟨fun P hP ↦ ⟨fun α ↦ hst α P hP, fun α m μ ↦ (hle α P m μ).trans hS1⟩, hσ, hD⟩)
    hFieldAdmissible (fun α _ ↦ hB α) hBs (fun α _ ↦ he α) fun α _ X hX ↦ by
      have h2 := (h α (fun _ ↦ X α) (hX.comp (equal_fiber_sizes_of_surjective_add_hom
        { toFun := fun g (_ : Unit) ↦ g α, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
        fun c ↦ ⟨Function.update 0 α (c ()), funext fun _ ↦ by simp⟩))).extend_by_zero_right
        ⟨fun P hP ↦ ⟨fun _ ↦ hst α P hP, fun _ m μ ↦ (hle α P m μ).trans hS1⟩, by simpa using hS1, hD⟩
        fun (y : {γ : σ // γ ≠ α}) o ↦ liftModularBasisVector (w.binaryFormBasisPolynomial β) (X y.1 o)
      convert h2.of_reindexing ⟨fun P hP ↦ ⟨by rintro (_ | _); exacts [hst α P hP, hV],
        by rintro (_ | _) m μ <;> simp [(hle α P m μ).trans hS1] <;> linarith⟩,
        by rwa [Fintype.card_congr (sumUnitComplEquiv α)], hD⟩ (sumUnitComplEquiv α) using 1
      · funext P γ
        by_cases hγ : γ = α
        · subst hγ
          simp [sumUnitComplEquiv]
        · simp [sumUnitComplEquiv, hγ]
      · funext γ
        by_cases hγ : γ = α
        · subst hγ
          simp [sumUnitComplEquiv] <;> rfl
        · simp [sumUnitComplEquiv, hγ] <;> rfl
  rw [hsum] at hS
  exact fun X hX ↦ (hS X hX).mono (by linarith [pow_le_pow_right₀ hS1 (show 30 ≤ 31 by norm_num)]) le_rfl

namespace RegimeBounds
open ShuktaAnalysis.StepBoxUnion

section TiledAssemblyAux
variable {w : ShuktaAnalyticData L} {κ : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA tileEnd : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {β : L ≃ₐ[ℚ] L}
open ShuktaAnalysis.RegimeBounds

theorem hasValuationTableEntry_grid_remainder (hScaleControls : w.GaloisWindowRegime κ ω g Lp m h k Y ℓ S G wd)
    (hT : StepBoxUnionParams g Lp m (2 ^ h) k wd r iA tileEnd) (gridIndexEquiv : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : IsAdmissibleShiftModulus κ ω m ℓ S wd (2 * m) q)
    (H : ∀ α : Fin (2 ^ h), w.HasValuationTableEntry ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ ↦
          (basePoint (2 ^ h) a (bandLogReductionSum m k wd (r α) μ i / profileHeightBound (stepBandLimit m))).toNNReal) β (fun _ ↦ q)
        ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹) :
    w.HasValuationTableEntry ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) i μ ↦
              (basePoint (2 ^ h) (gridIndexEquiv x).2 (bandLogReductionSum m k wd (r (gridIndexEquiv x).1) μ i / profileHeightBound (stepBandLimit m))).toNNReal) β
        (fun _ ↦ q) ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31)
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, hw, hAS⟩ := basic_scale_bounds_of_regime hScaleControls.1
  have := hScaleControls.1.log_bound_ge_two_hundred
  have hw0 : 0 ≤ wd := le_trans (by positivity) hw
  have hG := grid_remainder_degree_le_scaleG hScaleControls.1
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  refine ValuationTableReindex.valuation_table_entry_mono (ValuationTableReindex.hasValuationTableEntry_reindex
    ((Equiv.prodComm _ _).trans gridIndexEquiv.symm) (q := fun _ ↦ q) (fun _ ↦ rfl)
    (admissibleProfileFamily_of_card_le hScaleControls.1 (by simp [sq]) (fun _ _ x ↦ isBoundedDecreasing_dyadicSlice_rem hT x.2 x.1)
      fun _ _ _ _ ↦ by exact_mod_cast linearSliceRamp_toNNReal_le_one _ _ _) (fun P _ y ↦ by simp [Equiv.prodComm])
    (ShuktaAnalyticData.HasValuationTableEntry.finiteProduct hScaleControls.weight_regularity (by simpa using hAS) (fun _ ↦ ?_) ?_
      (fun _ ↦ inv_le_one_of_one_le₀ (one_le_pow₀ hm)) (fun α _ _ a ↦ isBoundedDecreasing_dyadicSlice_rem hT α a)
      (fun _ _ _ _ _ ↦ by exact_mod_cast linearSliceRamp_toNNReal_le_one _ _ _)
      (hScaleControls.shift_data_of_admissible_modulus hq hScaleControls.degree_mul_log_sq_le_scale _).1 H)) (by simp) (by simp)
  · nlinarith [(by positivity : (0 : ℝ) ≤ 2 ^ h * m * (m * wd) * (200 * ℓ) ^ κ)]
  · simp
    linarith

theorem hasValuationTableEntry_grid_lowerLimit (hScaleControls : w.GaloisWindowRegime κ ω g Lp m h k Y ℓ S G wd)
    (hT : StepBoxUnionParams g Lp m (2 ^ h) k wd r iA tileEnd) (gridIndexEquiv : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : IsAdmissibleShiftModulus κ ω m ℓ S wd (2 * m) q)
    (H : ∀ x : σ, w.HasValuationTableEntry ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) ↦
        (stepBoxLimitData hT (gridIndexEquiv x).1 (gridIndexEquiv x).2 (gridIndexEquiv x).1.isLt).prefixRankDropProfile Lp) β (fun _ ↦ q) (m * wd)
        ((m : ℝ) ^ 38)⁻¹) :
    w.HasValuationTableEntry ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) ↦
        (stepBoxLimitData hT (gridIndexEquiv x).1 (gridIndexEquiv x).2 (gridIndexEquiv x).1.isLt).prefixRankDropProfile Lp) β (fun _ ↦ q)
      (Fintype.card σ * (m * wd) + S ^ 31) (Fintype.card σ * ((m : ℝ) ^ 38)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, hw, hAS⟩ := basic_scale_bounds_of_regime hScaleControls.1
  have := hScaleControls.1.log_bound_ge_two_hundred
  have hw0 : 0 ≤ wd := le_trans (by positivity) hw
  have hG := grid_remainder_degree_le_scaleG hScaleControls.1
  have hP : (1 : ℝ) ≤ m * (200 * ℓ) ^ κ := one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ (by linarith))
  have hA : (1 : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hcard : (Fintype.card σ : ℝ) = ((2 : ℝ) ^ h) ^ 2 := by simp [Fintype.card_congr gridIndexEquiv, sq]
  refine ValuationTableReindex.valuation_table_entry_mono (ShuktaAnalyticData.HasValuationTableEntry.of_unit_index_entries
    hScaleControls.weight_regularity (hcard ▸ hAS) (fun _ ↦ ?_) ?_ (fun _ ↦ inv_le_one_of_one_le₀ (one_le_pow₀ hm))
    (fun x _ _ ↦ isBoundedDecreasing_tiledLowerLimit hT (gridIndexEquiv x).1 (gridIndexEquiv x).2)
    (fun x _ d μ ↦ by exact_mod_cast truncatedLimitProfile_apply_le_one _ Lp d μ)
    (hScaleControls.shift_data_of_admissible_modulus hq hScaleControls.degree_mul_log_sq_le_scale σ).1 H) (by simp) (by simp)
  · nlinarith [mul_le_mul_of_nonneg_left hP (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd)), mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ m * wd)]
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    nlinarith [mul_le_mul_of_nonneg_left hP (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd))]

-- @@R:F
open ShuktaAnalysis.RegimeBounds in
theorem hasValuationTableEntry_grid_windowRamp (hScaleControls : w.GaloisWindowRegime κ ω g Lp m h k Y ℓ S G wd) (hE : SnappedGridWindowSpec g Lp m h ℓ wd iA tileEnd)
    (gridIndexEquiv : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q] (hq : IsAdmissibleShiftModulus κ ω m ℓ S wd (2 * m) q)
    {κ₃ : ℕ} (hTenLeWindowKappa : 10 ≤ κ₃) (hWindowKappaLeKappa : κ₃ ≤ κ)
    (H : ∀ j₁ j₂ : ℤ, w.GaloisWindowRegime κ₃ ω g Lp m h k Y ℓ S G wd → IsAdmissibleShiftModulus κ₃ ω m ℓ S wd 1 q → 0 ≤ j₁ → j₁ ≤ j₂ →
      g.gridEndpoint Lp / 2 * exp (((j₂ : ℝ) + kernelSupportRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤
        4 * ((m : ℝ) ^ 2 * wd) →
      w.HasValuationTableEntry ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) ↦ singleLevelDigitProfile fun μ ↦
          (basePoint (2 ^ h) α (tiledWindowProfile ((fun x ↦ (iteratedTrimProfile (200 * ℓ) (nnrealTentBump (1 / 20)) x : ℝ))) (1 / 20) ((m : ℝ) ^ 40)⁻¹
            (g.gridEndpoint Lp / 2) j₁ j₂ μ)).toNNReal) β (fun _ ↦ q)
        ((2 : ℝ) ^ h * (log q * (∫ μ, tiledWindowProfile ((fun x ↦ (iteratedTrimProfile (200 * ℓ) (nnrealTentBump (1 / 20)) x : ℝ))) (1 / 20) ((m : ℝ) ^ 40)⁻¹
            (g.gridEndpoint Lp / 2) j₁ j₂ μ) +
          g.gridEndpoint Lp / 2 * exp (((j₂ : ℝ) + kernelSupportRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) *
            (200 * ℓ) ^ κ₃))
        ((m : ℝ) ^ 30)⁻¹) :
    w.HasValuationTableEntry ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) ↦ singleLevelDigitProfile fun ν ↦
              (basePoint (2 ^ h) (2 ^ h - 1 - ((gridIndexEquiv x).1 : ℕ)) (lowerGridWindow g Lp m ℓ wd ν)).toNNReal) β (fun _ ↦ q)
        ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) + S ^ 31)
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) := by
  classical
  have hR1 := hScaleControls.1
  have hRegularWeightScale := hScaleControls.weight_regularity
  have hreg := hR1.weight_regularity
  have hRegimeShiftBound := hR1.exponent_ge_ten
  have hDimensionLeSixRadius : (10 : ℝ) ^ 6 ≤ m := hR1.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hDimensionLeSixRadius
  have hTwoLeMCast : (2 : ℝ) ≤ m := le_trans (by norm_num) hDimensionLeSixRadius
  have hComparisonInequality : 2 ≤ m := by exact_mod_cast hTwoLeMCast
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have hLogMajorantGeOne : (1 : ℝ) ≤ ℓ := by linarith [hR1.log_bound_ge_two_hundred]
  have hThresholdCondition : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have hLogBoundLeMesh : 200 * ℓ ≤ m := le_trans (le_self_pow₀ hThresholdCondition (by omega)) hR1.log_bound_pow_le_mesh
  have hBranchFiberMembership : (m : ℝ) ^ 13 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) hR1.mesh_pow_le_scale
  have hSPowTenLeWd : S ^ 10 ≤ wd := scale_pow_ten_le_width hR1
  have hWidthPos : 0 < wd := lt_of_lt_of_le (by positivity) hSPowTenLeWd
  have hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := hR1.two_pow_channels_le
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have hCombinedProfileOrPowerBound : (2 : ℝ) ^ h * (2 : ℝ) ^ h ≤ 4 * (m : ℝ) ^ 12 := by
    have := mul_le_mul hA hA (by positivity) (by positivity)
    nlinarith
  have hTwelveLeBoxScale : 4 * (m : ℝ) ^ 12 ≤ S := by
    have : 4 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 13 := by
      rw [pow_succ]
      nlinarith [pow_pos (show (0 : ℝ) < m by linarith) 12]
    linarith
  have hIndexCardLeScale : (Fintype.card (Fin (2 ^ h)) : ℝ) ≤ S := by
    rw [Fintype.card_fin]
    push_cast
    nlinarith
  have hGridPairCardLeS : (Fintype.card (Fin (2 ^ h) × Fin (2 ^ h)) : ℝ) ≤ S := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    linarith
  have hA2 : (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S := by
    push_cast
    nlinarith
  have hPrimePowerComparison : ∀ n : ℕ, n ≤ 2 * m → ∀ P ∈ ω.S, (n : ℝ) * log P ≤ S := by
    intro n hn P hP
    have hl := hR1.log_prime_le_log_bound P hP
    have hPositiveLimitOrScale : 0 ≤ log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have hn' : (n : ℝ) ≤ 2 * m := by exact_mod_cast hn
    have hLogScaleLeM : ℓ ≤ m := by linarith
    calc (n : ℝ) * log P ≤ (2 * m) * m := mul_le_mul hn' (hl.trans hLogScaleLeM) hPositiveLimitOrScale (by positivity)
      _ ≤ (m : ℝ) ^ 3 := by nlinarith [sq_nonneg (m : ℝ)]
      _ ≤ (m : ℝ) ^ 13 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := hBranchFiberMembership
  have hj : 0 < g.gridEndpoint Lp := by
    unfold IsScaledIntegral.gridEndpoint IsScaledIntegral.gridRatioPower
    exact mul_pos g.base_scale_pos (Real.exp_pos _)
  have hLowerCutoffLeMWd : g.gridEndpoint Lp ≤ (m : ℝ) * wd := by
    calc g.gridEndpoint Lp ≤ g.gridEndpoint Lp * (m : ℝ) ^ (40 * κ + 2) :=
          le_mul_of_one_le_right hj.le (one_le_pow₀ hm1)
      _ ≤ wd := hR1.half_width_le_window_log_width
      _ ≤ (m : ℝ) * wd := le_mul_of_one_le_left hWidthPos.le hm1
  obtain ⟨hj₂, hPointwiseFormula⟩ := windowTopIndex_nonneg_and_exp_le hTwoLeMCast hj hLowerCutoffLeMWd
  have hScaledSizeBound : (m : ℝ) * wd ≤ (m : ℝ) ^ 2 * wd := by
    rw [sq, mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hm1
  have hWindowTopExpLeFourMSq := hPointwiseFormula.trans (show 3 * ((m : ℝ) * wd) ≤ 4 * ((m : ℝ) ^ 2 * wd) by linarith)
  have H1 := H 0 (gridWindowIndex g Lp m ((m : ℝ) * wd)) (hScaleControls.mono hTenLeWindowKappa hWindowKappaLeKappa)
    (admissible_shift_modulus_mono hR1 hWindowKappaLeKappa (admissible_shift_modulus_level_one hR1 hq)) le_rfl hj₂ hWindowTopExpLeFourMSq
  have hint := integral_primeWindowRamp_le hComparisonInequality hLogMajorantGeOne hWidthPos hj hE
  have hIntegralEstimate : 0 ≤ ∫ μ, lowerGridWindow g Lp m ℓ wd μ :=
    integral_nonneg fun μ ↦ (primeWindowRamp_mem_Icc_zero_one hComparisonInequality hLogMajorantGeOne μ).1
  have hLowerEndpoint : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hLogModQNonneg : 0 ≤ log q := Real.log_nonneg hLowerEndpoint
  have hlq : log q ≤ m * ℓ ^ 2 := hq.2
  have hPowerOrMembershipBound : (200 * ℓ) ^ κ₃ ≤ (200 * ℓ) ^ κ := pow_le_pow_right₀ hThresholdCondition hWindowKappaLeKappa
  have hP0 : 0 ≤ (200 * ℓ) ^ κ := by positivity
  have hpow2 : 2 * ℓ ^ 2 ≤ (200 * ℓ) ^ κ := by
    calc 2 * ℓ ^ 2 ≤ (200 * ℓ) ^ 2 := by nlinarith
      _ ≤ (200 * ℓ) ^ κ := pow_le_pow_right₀ hThresholdCondition (by omega)
  have hNormNonzeroOrSign : 0 ≤ (m : ℝ) * wd := by positivity
  have hLeadingTermCondition : 0 ≤ g.gridEndpoint Lp / 2 * exp (((gridWindowIndex g Lp m ((m : ℝ) * wd) : ℝ) +
      kernelSupportRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) := by positivity
  have hNormEstimate : log q * (∫ μ, lowerGridWindow g Lp m ℓ wd μ) +
      g.gridEndpoint Lp / 2 * exp (((gridWindowIndex g Lp m ((m : ℝ) * wd) : ℝ) +
        kernelSupportRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) * (200 * ℓ) ^ κ₃ ≤
      5 * (m * (m * wd)) * (200 * ℓ) ^ κ := by
    have h1 : log q * (∫ μ, lowerGridWindow g Lp m ℓ wd μ) ≤ (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) :=
      mul_le_mul hlq hint hIntegralEstimate (by positivity)
    have h2 := mul_le_mul hPointwiseFormula hPowerOrMembershipBound (by positivity) (by positivity)
    have h3 : (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by
      calc (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) = (m * ((m : ℝ) * wd)) * (2 * ℓ ^ 2) := by ring
        _ ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := mul_le_mul_of_nonneg_left hpow2 (by positivity)
    have h4 : 3 * ((m : ℝ) * wd) * (200 * ℓ) ^ κ ≤ 4 * (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by
      have : 3 * ((m : ℝ) * wd) ≤ 4 * (m * ((m : ℝ) * wd)) := by nlinarith
      exact mul_le_mul_of_nonneg_right this hP0
    have h5 : 0 ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by positivity
    linarith
  have hScaledErrorComparison := mul_le_mul_of_nonneg_left hNormEstimate (show (0 : ℝ) ≤ 2 ^ h by positivity)
  have hMeshPowLeWidth : (m : ℝ) ^ 7 ≤ wd :=
    le_trans (le_trans (pow_le_pow_right₀ hm1 (by norm_num : 7 ≤ 13)) hBranchFiberMembership)
      (le_trans (le_self_pow₀ hS1 (by norm_num)) hSPowTenLeWd)
  have hWidthGeOne : 1 ≤ wd := le_trans (one_le_pow₀ hm1) hMeshPowLeWidth
  have hPrimeMembershipOrSizeBound : (200 * ℓ) ^ κ ≤ m := hR1.log_bound_pow_le_mesh
  have hGridWindowDegreeLeG : (2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ≤ G := by
    have h7 : (m : ℝ) ^ 7 ≤ wd ^ 3 := hMeshPowLeWidth.trans (le_self_pow₀ hWidthGeOne (by norm_num))
    have hPositiveMargin : 0 ≤ (m : ℝ) ^ 8 * wd ^ 4 := by positivity
    calc (2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ))
        = ((2 : ℝ) ^ h * (2 : ℝ) ^ h) * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ) := by ring
      _ ≤ (4 * (m : ℝ) ^ 12) * (5 * (m * (m * wd)) * m) :=
          mul_le_mul hCombinedProfileOrPowerBound (mul_le_mul_of_nonneg_left hPrimeMembershipOrSizeBound (by positivity)) (by positivity) (by positivity)
      _ = 20 * ((m : ℝ) ^ 8 * wd) * (m : ℝ) ^ 7 := by ring
      _ ≤ 20 * ((m : ℝ) ^ 8 * wd) * wd ^ 3 := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = 20 * ((m : ℝ) ^ 8 * wd ^ 4) := by ring
      _ ≤ 256 * ((m : ℝ) ^ 8 * wd ^ 4) := by nlinarith
      _ = (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by ring
      _ ≤ G := hR1.window_top_pow_four_le_budget
  have hDegreeBudgetLeGrowth : (2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ) ≤ G :=
    le_trans (le_mul_of_one_le_left (by positivity) hA1) hGridWindowDegreeLeG
  have hmeas : ∀ α : ℕ, Measurable fun ν ↦ (basePoint (2 ^ h) α (lowerGridWindow g Lp m ℓ wd ν)).toNNReal :=
    fun α ↦ measurable_sliced_primeWindowRamp g Lp m (2 ^ h) α ℓ wd
  have hImageComparison : ∀ (α : ℕ) μ, (basePoint (2 ^ h) α (lowerGridWindow g Lp m ℓ wd μ)).toNNReal ≤ 1 :=
    fun α μ ↦ linearSliceRamp_toNNReal_le_one _ _ _
  have H2 : w.HasValuationTableEntry ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) ↦ singleLevelDigitProfile fun ν ↦
      (basePoint (2 ^ h) α (lowerGridWindow g Lp m ℓ wd ν)).toNNReal) β (fun _ ↦ q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ :=
    ShuktaAnalyticData.HasValuationTableEntry.mono' H1 hScaledErrorComparison le_rfl
  have hExtendedRepresentation : HasBoundedPrimeDigitProfiles ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) ↦ singleLevelDigitProfile fun ν ↦
      (basePoint (2 ^ h) α (lowerGridWindow g Lp m ℓ wd ν)).toNNReal) :=
    admissibleProfileFamily_singleLevel le_rfl (fun α ↦ hmeas α) (fun α ↦ hImageComparison α) hS1 hIndexCardLeScale (hPrimePowerComparison 1 (by omega))
  have hCombinedCheckCircuit : w.HasValuationTableEntry ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) ↦ singleLevelDigitProfile fun ν ↦
      (basePoint (2 ^ h) α (lowerGridWindow g Lp m ℓ wd ν)).toNNReal) β (fun _ ↦ q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ :=
    fun X hX ↦ ShuktaAnalyticData.HasCubicRadiusDigitLift.raise_order_at_node (by omega) hExtendedRepresentation (H2 X hX)
  have hExtendedFactorization : HasBoundedPrimeDigitProfiles ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) ↦ singleLevelDigitProfile fun ν ↦
      (basePoint (2 ^ h) α (lowerGridWindow g Lp m ℓ wd ν)).toNNReal) :=
    admissibleProfileFamily_singleLevel (by omega) (fun α ↦ hmeas α) (fun α ↦ hImageComparison α) hS1 hIndexCardLeScale (hPrimePowerComparison (2 * m) le_rfl)
  have hUniformStepEstimate : w.HasValuationTableEntry ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) ↦ singleLevelDigitProfile fun ν ↦
      (basePoint (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (lowerGridWindow g Lp m ℓ wd ν)).toNNReal) β (fun _ ↦ q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ := by
    refine ValuationTableReindex.hasValuationTableEntry_reindex Fin.revPerm (fun _ ↦ rfl) hExtendedFactorization (fun P _ α ↦ ?_) hCombinedCheckCircuit
    have hα := α.isLt
    have hRevPermComplEq : 2 ^ h - 1 - ((Fin.revPerm α : Fin (2 ^ h)) : ℕ) = (α : ℕ) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    simp only [hRevPermComplEq]
  have hEvaluationReductionErrorEstimate := ShuktaAnalyticData.HasValuationTableEntry.finiteProduct (w := w) hRegularWeightScale (A := 2 ^ h) hA2
    (s := fun (_ : Fin (2 ^ h)) (_ : Nat.Primes) (α : Fin (2 ^ h)) ↦ singleLevelDigitProfile fun ν ↦
      (basePoint (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (lowerGridWindow g Lp m ℓ wd ν)).toNNReal)
    (q := fun _ _ ↦ q) (B := fun _ ↦ (2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ))
    (e := fun _ ↦ ((m : ℝ) ^ 30)⁻¹) (fun _ ↦ hDegreeBudgetLeGrowth)
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact hGridWindowDegreeLeG)
    (fun _ ↦ inv_le_one_of_one_le₀ (one_le_pow₀ hm1))
    (fun _ P _ α ↦ isBoundedDecreasing_singleLevel (by omega) (hmeas _) (hImageComparison _))
    (fun _ P α d μ ↦ singleLevelDigitProfile_coe_le_one (hImageComparison _) d μ)
    (hScaleControls.shift_data_of_admissible_modulus hq hScaleControls.degree_mul_log_sq_le_scale (Fin (2 ^ h) × Fin (2 ^ h))).1 (fun _ ↦ hUniformStepEstimate)
  have hBoundedProfilesAtPrime : HasBoundedPrimeDigitProfiles ω S (2 * m) (fun (_ : Nat.Primes) (y : Fin (2 ^ h) × Fin (2 ^ h)) ↦ singleLevelDigitProfile fun ν ↦
      (basePoint (2 ^ h) (2 ^ h - 1 - (y.1 : ℕ)) (lowerGridWindow g Lp m ℓ wd ν)).toNNReal) :=
    admissibleProfileFamily_singleLevel (by omega) (fun y ↦ hmeas _) (fun y ↦ hImageComparison _) hS1 hGridPairCardLeS (hPrimePowerComparison (2 * m) le_rfl)
  have hReindexedWindowEntry := ValuationTableReindex.hasValuationTableEntry_reindex gridIndexEquiv.symm (q := fun _ ↦ q) (fun _ ↦ rfl) hBoundedProfilesAtPrime
    (a' := fun (_ : Nat.Primes) (x : σ) ↦ singleLevelDigitProfile fun ν ↦
      (basePoint (2 ^ h) (2 ^ h - 1 - ((gridIndexEquiv x).1 : ℕ)) (lowerGridWindow g Lp m ℓ wd ν)).toNNReal)
    (fun P _ y ↦ by simp only [Equiv.apply_symm_apply]) hEvaluationReductionErrorEstimate
  refine ShuktaAnalyticData.HasValuationTableEntry.mono' hReindexedWindowEntry (le_of_eq ?_) (le_of_eq ?_)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

end TiledAssemblyAux

end RegimeBounds

/-- Combines three valuation table entries into an entry for their unit-truncated pointwise sum. -/
theorem ShuktaAnalyticData.HasValuationTableEntry.min_one_add_three_entries {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a₁ a₂ a₃ : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {B₁ B₂ B₃ e₁ e₂ e₃ : ℝ}
    (hFieldAdmissible : w.ShiftData ω S n q) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    (hq : ∀ P ∈ ω.S, ∀ α, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q α)
    (hst : ∀ i ∈ [a₁, a₂, a₃], ∀ P ∈ ω.S, ∀ α, IsBoundedDecreasingDigitProfile n (i P α))
    (hle : ∀ P α m μ, ((a₁ + a₂ + a₃) P α m μ : ℝ) ≤ S)
    (hB : B₁ + B₂ + B₃ + 3 * S ^ 30 ≤ G) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hComplementLiftWitness : 0 ≤ B₃)
    (he₁ : e₁ ≤ 1) (he₂ : e₂ ≤ 1) (hThirdErrorLeOne : e₃ ≤ 1)
    (he : e₁ + e₂ + e₃ + 3 / S ≤ 1)
    (h₁ : w.HasValuationTableEntry ω S n a₁ β q B₁ e₁) (h₂ : w.HasValuationTableEntry ω S n a₂ β q B₂ e₂) (h₃ : w.HasValuationTableEntry ω S n a₃ β q B₃ e₃) :
    w.HasValuationTableEntry ω S n (fun P α m μ ↦ min 1 (a₁ P α m μ + a₂ P α m μ + a₃ P α m μ)) β q
      (B₁ + B₂ + B₃ + S ^ 31) (e₁ + e₂ + e₃ + 4 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have h30 := pow_pos hS0 30
  have h4 : 1 / S + 2 / S ≤ 4 / S := by
    rw [← add_div]
    gcongr
    norm_num
  rcases isEmpty_or_nonempty σ with _ | ⟨⟨α₀⟩⟩
  · intro X hX
    obtain ⟨-, f₂, -, hf₂, hfe₂, -⟩ := h₂ X hX
    obtain ⟨-, f₃, -, hf₃, hfe₃, -⟩ := h₃ X hX
    rw [show (fun P α m μ ↦ min 1 (a₁ P α m μ + a₂ P α m μ + a₃ P α m μ)) = a₁ from funext fun _ ↦ funext isEmptyElim]
    have := Finset.sum_nonneg (s := ω.S) fun P _ ↦ mul_nonneg (ω.nonneg P) (hf₂ P)
    have := Finset.sum_nonneg (s := ω.S) fun P _ ↦ mul_nonneg (ω.nonneg P) (hf₃ P)
    exact (h₁ X hX).mono (by linarith [pow_pos hS0 31]) (by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hS0])
  have hD := IntervalProfileBounds.order_mul_log_prime_le_of_shift_data (by linarith) fun (_ : Unit) ↦ ShuktaAnalyticData.ShiftData.toRationalShuktaData w hFieldAdmissible α₀
  have hcard : (Fintype.card σ : ℝ) ≤ S := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card σ)]
  have h1 := hst a₁ (by simp)
  have h2 := hst a₂ (by simp)
  have h3 := hst a₃ (by simp)
  have hle' : ∀ P α m μ, (a₁ P α m μ : ℝ) + a₂ P α m μ + a₃ P α m μ ≤ S := by simpa using hle
  have hb₁ : HasBoundedPrimeDigitProfiles ω S n a₁ :=
    ⟨fun P hP ↦ ⟨h1 P hP, fun α m μ ↦ by linarith [hle' P α m μ, (a₂ P α m μ).2, (a₃ P α m μ).2]⟩, hcard, hD⟩
  have hb₂ : HasBoundedPrimeDigitProfiles ω S n a₂ :=
    ⟨fun P hP ↦ ⟨h2 P hP, fun α m μ ↦ by linarith [hle' P α m μ, (a₁ P α m μ).2, (a₃ P α m μ).2]⟩, hcard, hD⟩
  have hb₃ : HasBoundedPrimeDigitProfiles ω S n a₃ :=
    ⟨fun P hP ↦ ⟨h3 P hP, fun α m μ ↦ by linarith [hle' P α m μ, (a₁ P α m μ).2, (a₂ P α m μ).2]⟩, hcard, hD⟩
  have hb : HasBoundedPrimeDigitProfiles ω S n (a₁ + a₂ + a₃) :=
    ⟨fun P hP ↦ ⟨fun α ↦ ((h1 P hP α).add (h2 P hP α)).add (h3 P hP α), hle P⟩, hcard, hD⟩
  have hsum := joinVal (β := β) hreg Finset.univ (by simp; linarith) (a := ![a₁, a₂, a₃]) (fun i _ ↦ by fin_cases i <;> simpa)
    (by simpa [Fin.sum_univ_three] using hb) hFieldAdmissible (B := ![B₁, B₂, B₃]) (e := ![e₁, e₂, e₃])
    (fun i _ ↦ by fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_three]; linarith)
    (fun i _ ↦ by fin_cases i <;> simpa) (fun i _ ↦ by fin_cases i <;> simpa)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons] at hsum
  have hM := shiftedProjection hreg hb hσ hFieldAdmissible (fun α P hP ↦ hq P hP α) (θ := 1) (by simp; linarith) (by linarith)
    (by linarith [div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 3) hS0.le]) hsum
  simp_rw [min_comm (1 : ℝ≥0)]
  exact fun X hX ↦ (hM X hX).mono (by nlinarith) (by linarith)

-- @@R:G
open ShuktaAnalysis.StepBoxUnion ShuktaAnalysis.RegimeBounds

section TiledAssemblyAux
variable {κ : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA tileEnd : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
private theorem sum_coneProfileDist_combined_le (hScaleControls : PrimeWindowRegime κ ω g Lp m h k Y ℓ S G wd)
    (hT : StepBoxUnionParams g Lp m (2 ^ h) k wd r iA tileEnd) (hE : SnappedGridWindowSpec g Lp m h ℓ wd iA tileEnd)
    (gridIndexEquiv : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) (P : Nat.Primes) :
    ∑ x : σ, Cone.submoduleDimensionGap (P : ℕ) (2 * m)
        (combinedTiledProfile m (2 ^ h) k wd (r (gridIndexEquiv x).1) (lowerGridWindow g Lp m ℓ wd)
          (stepBoxLimitData hT (gridIndexEquiv x).1 (gridIndexEquiv x).2 (gridIndexEquiv x).1.isLt) (gridIndexEquiv x).1 (gridIndexEquiv x).2)
        ((stepBoxLimitData hT (gridIndexEquiv x).1 (gridIndexEquiv x).2 (gridIndexEquiv x).1.isLt).prefixRankDropProfile (iA (gridIndexEquiv x).1)) ≤
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  rw [← gridIndexEquiv.symm.sum_comp]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
  refine (sum_total_tiledProfileError_le hScaleControls hT hE).trans' (Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun a _ ↦
    profile_error_le_sum_log_integrals _ _ (hi := max (2 * ((m : ℝ) ^ 2 * wd)) (g.β * exp (iA α * g.η))) (C := 1) g.base_scale_pos
      (isBoundedDecreasing_combinedProfile (ℓ := ℓ) hT α a).1 ((stepBoxLimitData hT α a α.isLt).isBoundedDecreasing_truncatedLimit _ le_rfl).1
      (fun d μ ↦ ⟨NNReal.coe_le_one.2 (combinedTiledProfile_le_one ..), NNReal.coe_le_one.2 (EquivariantLimitData.truncatedLimitProfile_le_one ..)⟩) fun d μ hx ↦ ?_)
  rcases hx with hx | hx
  · exact ⟨not_lt.1 fun hμ ↦ hx (combinedTiledProfile_eq_zero_outside hScaleControls hT hE α a d (.inl hμ.le)),
      le_max_of_le_left (not_lt.1 fun hμ ↦ hx (combinedTiledProfile_eq_zero_outside hScaleControls hT hE α a d (.inr hμ)))⟩
  · obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    have hmem := Set.mem_of_indicator_ne_zero (ite_ne_right_iff.1 hne).2
    exact ⟨(g.beta_lt_of_mem_scaleBin hmem).le, le_max_of_le_right (g.le_beta_mul_exp_of_mem_scaleBin (Finset.mem_range.1 hi) hmem)⟩

private theorem slicedStep_boundedDecreasing_le_one (hT : StepBoxUnionParams g Lp m (2 ^ h) k wd r iA tileEnd) (α a : Fin (2 ^ h)) :
    IsBoundedDecreasingDigitProfile (2 * m) (fun i μ ↦ (basePoint (2 ^ h) a (bandLogReductionSum m k wd (r α) μ i / profileHeightBound (stepBandLimit m))).toNNReal) ∧
      ∀ i μ, ((basePoint (2 ^ h) a (bandLogReductionSum m k wd (r α) μ i / profileHeightBound (stepBandLimit m))).toNNReal : ℝ) ≤ 1 :=
  ⟨isBoundedDecreasing_dyadicSlice_rem hT α a, fun i μ ↦ by exact_mod_cast linearSliceRamp_toNNReal_le_one _ _ _⟩

private theorem singleLevel_cutoff_profile_le_one (hm : 1 ≤ m) (α : ℕ) :
    IsBoundedDecreasingDigitProfile (2 * m) (singleLevelDigitProfile fun ν ↦ (basePoint (2 ^ h) α (lowerGridWindow g Lp m ℓ wd ν)).toNNReal) ∧
      ∀ i μ, (singleLevelDigitProfile (fun ν ↦ (basePoint (2 ^ h) α (lowerGridWindow g Lp m ℓ wd ν)).toNNReal) i μ : ℝ) ≤ 1 :=
  ⟨isBoundedDecreasing_singleLevel (by omega) (measurable_sliced_primeWindowRamp g Lp m (2 ^ h) α ℓ wd)
    (fun μ ↦ linearSliceRamp_toNNReal_le_one _ _ _),
    singleLevelDigitProfile_coe_le_one fun μ ↦ linearSliceRamp_toNNReal_le_one _ _ _⟩

private theorem limitProfile_boundedDecreasing_le_one (hT : StepBoxUnionParams g Lp m (2 ^ h) k wd r iA tileEnd) (α a : Fin (2 ^ h)) :
    IsBoundedDecreasingDigitProfile (2 * m) ((stepBoxLimitData hT α a α.isLt).prefixRankDropProfile Lp) ∧
      ∀ i μ, (((stepBoxLimitData hT α a α.isLt).prefixRankDropProfile Lp i μ : ℝ≥0) : ℝ) ≤ 1 :=
  ⟨isBoundedDecreasing_tiledLowerLimit hT α a, fun i μ ↦ by exact_mod_cast truncatedLimitProfile_apply_le_one _ _ _ _⟩

end TiledAssemblyAux

/-- Combines lower, prime, and remainder table hypotheses to produce a rational digit box approximation for equivariant limit profiles. -/
theorem exists_rational_box_approx_of_hyps (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (hL : HasIntervalIndicatorEntries L) (hP : HasSingleLevelWindowEntries L) (hR : intervalMixingProfile L) : ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (β : L ≃ₐ[ℚ] L) (g : IsScaledIntegral) (Lp m h k Y : ℕ) (ℓ S G wd : ℝ) (sc : DigitApproximationScales)
      (iA tileEnd : ℕ → ℕ) (r : ℕ → ℝ) (hT : StepBoxUnionParams g Lp m (2 ^ h) k wd r iA tileEnd)
      {σ : Type} [Fintype σ] [DecidableEq σ] (gridIndexEquiv : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) (q : ℕ) [NeZero q],
      w.GaloisWindowRegime κ ω g Lp m h k Y ℓ S G wd → SnappedGridWindowSpec g Lp m h ℓ wd iA tileEnd →
      sc.ω = ω → sc.n = 2 * m → sc.lo = Y → sc.Y ≤ 4 * Y → S ^ 3 ≤ sc.T → sc.τ ≤ matrixDefectLogSum S → sc.e ≤ ((m : ℝ) ^ 30)⁻¹ →
      IsAdmissibleShiftModulus κ ω m ℓ S wd (2 * m) q →
      ∀ J : ∀ x, w.HasApproximateProjectivePair sc β q
          ((stepBoxLimitData hT (gridIndexEquiv x).1 (gridIndexEquiv x).2 (gridIndexEquiv x).1.isLt).prefixRankDropProfile (iA (gridIndexEquiv x).1)),
        w.HasRationalDigitBoxApproximation J (S ^ 3) (Fintype.card σ * m * (m * wd) * (200 * ℓ) ^ (κ + 3)) ((m : ℝ) ^ 2)⁻¹ := by
  obtain ⟨κ₁, hκ₁, H₁⟩ := exists_sliced_remainder_tableEntry L hR
  obtain ⟨κ₂, hκ₂, H₂⟩ := exists_lower_limit_tableEntry L hL
  obtain ⟨κ₃, hTenLeWindowKappa, H₃⟩ := approx_bound_split_tiled_window L hP
  refine ⟨max κ₁ (max κ₂ κ₃), le_trans hκ₁ (le_max_left _ _), ?_⟩
  intro w ω β g Lp m h k Y ℓ S G wd sc iA tileEnd r hT σ _ _ gridIndexEquiv q _ hScaleControls hE hω hn hlo hY hCubicGrowthBound hτ he hq J
  have hk1 : κ₁ ≤ max κ₁ (max κ₂ κ₃) := le_max_left _ _
  have hk2 : κ₂ ≤ max κ₁ (max κ₂ κ₃) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk3 : κ₃ ≤ max κ₁ (max κ₂ κ₃) := le_trans (le_max_right _ _) (le_max_right _ _)
  set κ := max κ₁ (max κ₂ κ₃)
  subst hω
  have hBaseRegime := hScaleControls.1
  have hS : (100 : ℝ) ≤ S := hBaseRegime.weight_regularity.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hBaseRegime.m_ge
  have hLogMajorantGeOne : (1 : ℝ) ≤ 200 * ℓ := by linarith [hBaseRegime.log_bound_ge_two_hundred]
  have hWidthPos : 0 < wd := lt_of_lt_of_le (by positivity) (scale_pow_ten_le_width hBaseRegime)
  have hTransferredCertificate := RegimeBounds.hasValuationTableEntry_grid_remainder (w := w) hScaleControls hT gridIndexEquiv hq fun α ↦
    (H₁ w sc.ω β g Lp m h k Y q ℓ S G wd (r α) (hScaleControls.mono hκ₁ hk1)
      ⟨by linarith [(hT.scale_factor_mem_Icc α α.isLt).1], (hT.scale_factor_mem_Icc α α.isLt).2⟩ (admissible_shift_modulus_mono hBaseRegime hk1 hq)).mono'
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLogMajorantGeOne hk1) (by positivity)) le_rfl
  have hUniformPointwiseBound := RegimeBounds.hasValuationTableEntry_grid_lowerLimit (w := w) hScaleControls hT gridIndexEquiv hq fun x ↦ H₂ w sc.ω β g Lp m h k Y q ℓ S G wd
    (stepBoxLimitData hT (gridIndexEquiv x).1 (gridIndexEquiv x).2 (gridIndexEquiv x).1.isLt) (hScaleControls.mono hκ₂ hk2)
    (by rw [step_box_limit_data_height_eq hT]; exact initial_step_box_height_le_two_mul hT _ (gridIndexEquiv x).2.isLt) (admissible_shift_modulus_mono hBaseRegime hk2 hq)
  have hlo := RegimeBounds.hasValuationTableEntry_grid_windowRamp (w := w) hScaleControls hE gridIndexEquiv hq hTenLeWindowKappa hk3
    (H₃ w sc.ω β g Lp m h k Y q ℓ S G wd)
  have hcard : (Fintype.card σ : ℝ) = ((2 : ℝ) ^ h) ^ 2 := by
    rw [Fintype.card_congr gridIndexEquiv, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hFieldAdmissible := hScaleControls.shift_data_of_admissible_modulus hq hScaleControls.degree_mul_log_sq_le_scale σ
  have hSigmaFixesCompl : 2 * (Fintype.card σ : ℝ) ≤ S := by
    rw [hcard]
    have h1 := hBaseRegime.two_pow_channels_le
    linarith [hBaseRegime.mesh_pow_le_scale, mul_le_mul h1 h1 (by positivity) (by positivity), pow_le_pow_right₀ hm1 (by omega : 13 ≤ 40 * κ),
      mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ m by linarith [hBaseRegime.m_ge]) (pow_nonneg (by linarith : (0 : ℝ) ≤ m) 12)]
  have hFiberUnitMass : 1 ≤ m := by exact_mod_cast hm1
  obtain ⟨hSymmetryIdentity, hBudgetSlack, hBoundSqLeLambda⟩ := channel_budget_le_total_weight hBaseRegime
  obtain ⟨he₁, hThirdErrorLeOne, hErrorSumLeOne, hBasisEmbeddingOrPos, hfin⟩ := channel_error_budget_bounds hBaseRegime sc.entropy_drop_pos.le he
  have hCombinedTableEntry := ShuktaAnalyticData.HasValuationTableEntry.min_one_add_three_entries hScaleControls.weight_regularity hFieldAdmissible.1 hSigmaFixesCompl (fun P hP _ ↦ hFieldAdmissible.2 P hP)
    (by
      intro i hi P _ x
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact (slicedStep_boundedDecreasing_le_one hT (gridIndexEquiv x).1 (gridIndexEquiv x).2).1
      · exact (singleLevel_cutoff_profile_le_one hFiberUnitMass _).1
      · exact (limitProfile_boundedDecreasing_le_one hT (gridIndexEquiv x).1 (gridIndexEquiv x).2).1)
    (by
      intro P x i μ
      simp only [Pi.add_apply, NNReal.coe_add]
      linarith [(slicedStep_boundedDecreasing_le_one hT (gridIndexEquiv x).1 (gridIndexEquiv x).2).2 i μ, (singleLevel_cutoff_profile_le_one (g := g) (Lp := Lp) (ℓ := ℓ) (wd := wd) (h := h) hFiberUnitMass
        (2 ^ h - 1 - ((gridIndexEquiv x).1 : ℕ))).2 i μ, (limitProfile_boundedDecreasing_le_one hT (gridIndexEquiv x).1 (gridIndexEquiv x).2).2 i μ])
    (by rw [hcard] at *; linarith) (by positivity) (by positivity) (by positivity) he₁ he₁ (by rw [hcard]; exact hThirdErrorLeOne)
    (by rw [hcard]; linarith) hTransferredCertificate hlo hUniformPointwiseBound
  rw [hcard] at hCombinedTableEntry
  have hAdjustedTableEntry := hCombinedTableEntry.mono' hBudgetSlack le_rfl
  have : Nonempty σ := gridIndexEquiv.nonempty
  intro X hX
  rw [← hn] at hAdjustedTableEntry
  have hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T := by
    nlinarith [mul_le_mul_of_nonneg_right (show (5 : ℝ) ≤ S ^ 2 by nlinarith) (by linarith : (0 : ℝ) ≤ S)]
  have hST : S ≤ sc.T := le_trans (le_self_pow₀ (by linarith) (by norm_num)) hCubicGrowthBound
  have hap := w.hasNearbyRationalFiltration_of_entry (sc := sc) hAdjustedTableEntry J
    (fun P _ x ↦ by rw [hn]; exact isBoundedDecreasing_combinedProfile hT (gridIndexEquiv x).1 (gridIndexEquiv x).2)
    (fun P x i μ ↦ combinedTiledProfile_le_one _ _ _ _ _ _ _ _ _ _ _)
    (Real.sqrt_nonneg (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2))
    (fun P _ ↦ by
      rw [Real.sq_sqrt (by positivity), hn]
      exact sum_coneProfileDist_combined_le hBaseRegime hT hE gridIndexEquiv P)
    (z := 2 * m * ℓ) (fun P hP ↦ by
      rw [hn]; push_cast
      exact mul_le_mul_of_nonneg_left (hBaseRegime.log_prime_le_log_bound P hP) (by positivity))
    hτ (by linarith) (le_trans hCubicGrowthBound sc.scale_le_size_bound) hBoundSqLeLambda hBasisEmbeddingOrPos hN (le_trans (ShuktaAnalyticData.ShiftScaleData.field_constant_le_scale w hScaleControls.weight_regularity) hST) X hX
  rw [hcard]
  refine ShuktaAnalyticData.HasNearbyRationalFiltration.mono w hap le_rfl le_rfl ?_
  rw [Real.sq_sqrt (by positivity), hcard]
  calc sqrt _ ≤ sqrt ((((m : ℝ) ^ 2)⁻¹) ^ 2 * ((2 : ℝ) ^ h) ^ 2) := Real.sqrt_le_sqrt (by linarith [hfin])
    _ = ((m : ℝ) ^ 2)⁻¹ * sqrt (((2 : ℝ) ^ h) ^ 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

-- @@R:H
private theorem sum_finProd_le {A : ℕ} {rr : ℕ → ℝ} (F : Fin A → ℕ → ℝ) (X Y : ℝ) {C : ℝ} (hC : 200 ≤ C)
    (hr : ∀ α < A, rr α ∈ Set.Icc (3 / 4 : ℝ) 2) (h : ∀ α : Fin A, ∑ a ∈ Finset.range A, F α a ≤ A * X * Y + 100 * A) :
    ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 * F (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 ≤
      (∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1) * X * Y + ((A * A : ℕ) : ℝ) * C := by
  have e : ((A * A : ℕ) : ℝ) * C = ∑ _α : Fin A, (A : ℝ) * C := by simp [mul_assoc]
  rw [sum_finProdFinEquiv_symm_eq (fun p ↦ rr p.1 * F p.1 p.2), sum_finProdFinEquiv_symm_eq (fun p ↦ rr p.1), Finset.sum_mul,
    Finset.sum_mul, e, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  simp only [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (F α) A, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := hr α α.isLt
  linarith [mul_le_mul_of_nonneg_left (h α) (by linarith [this.1] : (0 : ℝ) ≤ rr α), mul_le_mul_of_nonneg_left this.2 (Nat.cast_nonneg A),
    mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg (α := ℝ) A)]

set_option maxHeartbeats 800000 in
/-- Assembles the tiled profile approximation package HasEquivariantProfileDecomposition L from the lower, prime, and remainder hypotheses. -/
theorem tiled_profile_package_of_hyps (hL : HasIntervalIndicatorEntries L) (hP : HasSingleLevelWindowEntries L) (hR : intervalMixingProfile L) : HasEquivariantProfileDecomposition L := by
  obtain ⟨kappaSingleLevel, hTenLeKappaSingle, hIntermediateSubspaceLe⟩ := exists_snapped_grid_window_entry L hP
  obtain ⟨kappaTiledBox, hTenLeKappaTiled, hGroupedBoxOrProfile⟩ := exists_rational_box_approx_of_hyps L hL hP hR
  set K := max kappaSingleLevel kappaTiledBox
  have hκ : 10 ≤ K := le_trans hTenLeKappaSingle (le_max_left _ _)
  obtain ⟨c, c', hc, hScaleIntegralRegime⟩ := exists_scaled_regime_and_modulus_bounds K hκ
  have hDefectThresholdPos : 0 < (c' + 1) * K := Nat.mul_pos (Nat.succ_pos _) (by omega)
  have hCPrimeLeProdMax : c' ≤ (c' + 1) * K :=
    le_trans (by omega : c' ≤ (c' + 1) * 1) (Nat.mul_le_mul_left _ (by omega))
  refine ⟨c, (c' + 1) * K, by omega, ?_⟩
  intro w m ℓ sc sc₁ g Lp hSecondBasisCoordinateEq hℓ hn hn₁ hω₁ hT₁ he₁ hτ₁ hG₁ hTargetScaleBound hLocY1 hUpperYLeFourLo hAnalyticScaleHyps hFieldConstBound hLogYUpper hLogBoundLeMesh hLogScalePowLe hη
    vr j₀ wd M a hCoordinateRealization htop hT
  obtain ⟨hInitialScaleCond, -, hPrimeSplitBound, -⟩ := hAnalyticScaleHyps
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hDefectThresholdPos.trans_le hSecondBasisCoordinateEq
  have hProductNonneg : (m : ℝ) ^ c' ≤ (m : ℝ) ^ ((c' + 1) * K) := pow_le_pow_right₀ hm1 hCPrimeLeProdMax
  have hSummationOrLowerBound : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_scale
  have hWeakenedScaleCond : HasAccurateScaledWindow c' sc g := HasAccurateScaledWindow.mono hCPrimeLeProdMax hInitialScaleCond
  have hOneLeScale : (1 : ℝ) ≤ g.β := (one_le_pow₀ hSummationOrLowerBound).trans hWeakenedScaleCond.2.2.2.1
  have hOneLeBetaMulScaleT : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeScale hSummationOrLowerBound
  have hmono : ∀ y x : ℝ, 0 ≤ x → y * (g.β * sc.T) ^ ((c' + 1) * K) ≤ x →
      y * (g.β * sc.T) ^ c' ≤ x := by
    intro y x hx hyx
    rcases le_or_gt y 0 with hy | hy
    · nlinarith [pow_nonneg (le_trans zero_le_one hOneLeBetaMulScaleT) c']
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeBetaMulScaleT hCPrimeLeProdMax) hy.le).trans hyx
  have hCPrimeLeStepM : c' ≤ m := hCPrimeLeProdMax.trans hSecondBasisCoordinateEq
  have hContEps : g.η ≤ ((m : ℝ) ^ c')⁻¹ := hη.trans (inv_anti₀ (by positivity) hProductNonneg)
  have hPowCPrimeLeRatio : (m : ℝ) ^ c' ≤ vr := hProductNonneg.trans hCoordinateRealization
  have hT' : (m : ℝ) ^ c' ≤ sc.T := hProductNonneg.trans hT
  obtain ⟨h, k, S, G, primePointComplexFourierKernel, hCubicGrowthBound, hτ, he, hTwoMModulusCond, hLevelOneModulusCond⟩ :=
    hScaleIntegralRegime m ℓ sc g Lp hCPrimeLeStepM hℓ hn hUpperYLeFourLo hWeakenedScaleCond hLogYUpper hLogBoundLeMesh hLogScalePowLe hContEps hPowCPrimeLeRatio htop hT'
  change PrimeWindowRegime (K) sc.ω g Lp m h k ⌊sc.lo⌋₊ ℓ S G wd at primePointComplexFourierKernel
  have hS1 : (1 : ℝ) ≤ S := primePointComplexFourierKernel.one_le_scaleS
  have hSK : S ^ K ≤ sc.T ^ ((c' + 1) * K) := by
    calc S ^ K ≤ (S ^ 3) ^ K :=
          pow_le_pow_left₀ (by linarith) (le_self_pow₀ hS1 (by norm_num)) _
      _ ≤ ((m : ℝ) ^ c') ^ K := pow_le_pow_left₀ (by positivity) hCubicGrowthBound _
      _ ≤ (m : ℝ) ^ ((c' + 1) * K) := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hm1 (Nat.mul_le_mul_right _ (by omega))
      _ ≤ _ := hT.trans (le_self_pow₀ hSummationOrLowerBound hDefectThresholdPos.ne')
  have hMaxKappaRegime : w.GaloisWindowRegime (K) sc.ω g Lp m h k ⌊sc.lo⌋₊ ℓ S G wd :=
    ⟨primePointComplexFourierKernel, ShuktaAnalyticData.HasTripleDivisorWindow.mono w (inv_anti₀ (pow_pos (by linarith) _) hSK) hPrimeSplitBound, hFieldConstBound⟩
  have hSingleLevelRegime := hMaxKappaRegime.mono hTenLeKappaSingle (le_max_left _ _)
  have hTiledBoxRegime := hMaxKappaRegime.mono hTenLeKappaTiled (le_max_right _ _)
  have hlo : sc.lo = (⌊sc.lo⌋₊ : ℝ) := hWeakenedScaleCond.2.2.2.2.2.2.1
  have hTargetFamilyCompatible : sc.Y ≤ 4 * (⌊sc.lo⌋₊ : ℝ) := hUpperYLeFourLo.trans_eq (congrArg (fun t ↦ 4 * t) hlo)
  have hDimensionLeSixRadius := primePointComplexFourierKernel.ten_pow_six_le_cast_m
  have hComparisonInequality : 2 ≤ m := by exact_mod_cast (le_trans (by norm_num) hDimensionLeSixRadius : (2 : ℝ) ≤ m)
  have hTransportedMembership := primePointComplexFourierKernel.widthParam_pos
  have hCastMPos : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hDimensionLeSixRadius
  have hVarPos : 0 < (m : ℝ) ^ 2 * wd := by positivity
  have hStepMulWidthPos : 0 < (m : ℝ) * wd := by positivity
  have hj := PrimeWindowRegime.stepCutoff_pos g Lp
  have hTwoHundredLeEll := primePointComplexFourierKernel.log_bound_ge_two_hundred
  have hSecondaryRatePos : 2 ≤ c := by omega
  have hSmoothBumpKernelCond : IsTiledWindowKernel (1 / 20) (iteratedBumpReal (200 * ℓ) (1 / 20)) :=
    is_tiled_kernel_iter_trim_tent (by norm_num) (by norm_num) (by linarith)
  have hK : 2 * ((m : ℝ) ^ 2 * wd) ≤ g.β * exp (g.K * g.η) := by
    have := primePointComplexFourierKernel.top_le; linarith
  obtain ⟨iA, tileEnd, hE⟩ := exists_snapped_tiled_window_approx (A := 2 ^ h) (m := m) (j₀ := g.gridEndpoint Lp)
    (M := (m : ℝ) * wd) (a := (m : ℝ) ^ 2 * wd) hSmoothBumpKernelCond g Nat.one_le_two_pow hComparisonInequality hj primePointComplexFourierKernel.eight_mul_stepCutoff_le_m_mul_wd
    primePointComplexFourierKernel.eight_mul_m_mul_wd_le_sq primePointComplexFourierKernel.beta_le_stepCutoff_div_three hK primePointComplexFourierKernel.log_step_le_one_fiftieth
  have hProductCondition : SnappedGridWindowSpec g Lp m h ℓ wd iA tileEnd := hE
  have hJoinCompatibility := primePointComplexFourierKernel.tiled_extension_data_of_exp_bounds hProductCondition.1
  set A := 2 ^ h with hCombinedConstantDef
  set rr : ℕ → ℝ := fun α ↦ g.β * exp (tileEnd α * g.η) / ((m : ℝ) ^ 2 * wd)
  simp only [M, a]
  have hpc : (200 : ℝ) ≤ ℓ ^ c := le_trans hTwoHundredLeEll (le_self_pow₀ (by linarith) (by omega))
  refine ⟨A * A, fun x ↦ rr (finProdFinEquiv.symm x).1, fun x ↦ (stepBoxLimitData hJoinCompatibility (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt), fun x ↦ iA (finProdFinEquiv.symm x).1, fun x ↦ tileEnd (finProdFinEquiv.symm x).1,
    fun x ↦ scaledDepthRatio m A wd (rr (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2, quarticTileWeight m,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hCombinedConstantDef]; positivity
  · exact primePointComplexFourierKernel.two_pow_h_mul_self_le_S_cube.trans (hCubicGrowthBound.trans hProductNonneg)
  · have hlm : 0 < log m := Real.log_pos (by linarith)
    exact (div_le_div_of_nonneg_left hCastMPos.le (by positivity) (primePointComplexFourierKernel.twoThousand_mul_log_m_le_ell_pow
      hSecondaryRatePos)).trans (div_log_le_quarticTileWeight_and_le hJoinCompatibility).1
  · exact (div_log_le_quarticTileWeight_and_le hJoinCompatibility).2
  · intro x
    obtain ⟨hr1, hCutoffComparison⟩ := hJoinCompatibility.scale_factor_mem_Icc _ (finProdFinEquiv.symm x).1.isLt
    refine ⟨by linarith, hCutoffComparison, ?_, hJoinCompatibility.tiles _ (finProdFinEquiv.symm x).1.isLt⟩
    rw [step_box_limit_data_height_eq hJoinCompatibility (finProdFinEquiv.symm x).1.isLt]
    exact initial_step_box_height_le_two_mul hJoinCompatibility _ (finProdFinEquiv.symm x).2.isLt
  · exact fun x ↦ hJoinCompatibility.top_eq _ (finProdFinEquiv.symm x).1.isLt
  · exact fun x i h1 h2 ↦ step_box_profile_eq_one_on_tile hJoinCompatibility (finProdFinEquiv.symm x).1.isLt _ h1 h2
  · intro x i hi
    beta_reduce at hi
    obtain ⟨h1, h2, -⟩ := hJoinCompatibility.tiles _ (finProdFinEquiv.symm x).1.isLt
    show stepBoxProfile g Lp m A k wd (rr (finProdFinEquiv.symm x).1) (tileEnd (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2 i = 0
    unfold stepBoxProfile
    rw [if_neg (by omega), if_neg (by omega)]
  · intro x
    obtain ⟨-, -, h1, h2, -, -⟩ := hProductCondition.1 _ (finProdFinEquiv.symm x).1.isLt
    have hee := exp_eta_le_fifty_div_fortyNine g
    have hThirtyLeExpC : (30 : ℝ) ≤ c := by exact_mod_cast (by omega : 30 ≤ c)
    constructor
    · rw [div_le_iff₀ (by linarith)]
      have h3 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ c)
      have h4 := mul_le_mul_of_nonneg_left hThirtyLeExpC hStepMulWidthPos.le
      linarith
    · have h3 := mul_le_mul_of_nonneg_left hee (by linarith : (0 : ℝ) ≤ 1.3 * ((m : ℝ) * wd))
      have h4 := mul_le_mul_of_nonneg_right hThirtyLeExpC hStepMulWidthPos.le
      linarith
  · exact fun x ↦ measurable_scaled_depth_ratio hJoinCompatibility _ _
  · intro x μ hμ
    have hμ' : g.gridEndpoint Lp ≤ μ := hμ
    obtain ⟨h1, h2⟩ := scaled_depth_ratio_bounds hJoinCompatibility (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ'
    refine ⟨h1, h2.trans (min_le_min le_rfl ?_)⟩
    have hμp : 0 < μ := lt_of_lt_of_le hj hμ'
    have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hStepMulWidthPos.le hc1) hμp.le
  · exact fun x _ _ ↦ scaled_depth_ratio_almost_antitone hJoinCompatibility (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt
  · exact fun x _ _ ↦ mul_scaled_depth_ratio_mono hJoinCompatibility (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt
  · exact fun x _ ↦ scaled_depth_ratio_le_limit_profile hJoinCompatibility (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt
  · intro μ hμ
    have hμ' : 2 * g.gridEndpoint Lp ≤ μ := hμ
    constructor
    · have := sum_finProd_le (fun α a ↦ -scaledDepthRatio m A wd (rr α) a (rr α * μ)) (-quarticTileWeight m) (quarticSmoothingKernel (μ / wd)) hpc
        hJoinCompatibility.scale_factor_mem_Icc fun α ↦ by
          simp only [Finset.sum_neg_distrib]; linarith [quarticSmoothing_le_sum_stepSlice hJoinCompatibility α.isLt hμ']
      simp only [mul_neg, neg_mul, Finset.sum_neg_distrib] at this
      linarith
    · exact sum_finProd_le (fun α a ↦ (stepBoxLimitData hJoinCompatibility α a α.isLt).limitRankIntegrand (rr α * μ)) _ _ hpc
        hJoinCompatibility.scale_factor_mem_Icc fun α ↦ sum_limitSlice_le_quarticSmoothing hJoinCompatibility α.isLt hμ'
  · have := sum_finProd_le (fun α a ↦ ((stepBoxLimitData hJoinCompatibility α a α.isLt).n : ℝ)) 4 (quarticTileWeight m) hpc
      hJoinCompatibility.scale_factor_mem_Icc fun α ↦ by
        simp only [step_box_limit_data_height_eq hJoinCompatibility]; linarith [sum_initialTileLevel_le_quarticWeight hJoinCompatibility]
    linarith
  · intro intervalAutomorphism rankDropAutomorphism commonModulus _ modulusByDepth hModulusFactorRel hLogModulusUpper hgq tileProjectivePair JB
    have hModulusLowerCPrime := hmono _ _ (Nat.cast_nonneg _) hModulusFactorRel
    have hBaseChangeRel := primePointComplexFourierKernel.one_le_four_mul_m_sq_wd_mul_S
    have hScaledEndpointOrLogPowLe := four_mul_twoHundred_ell_pow_le hTwoHundredLeEll (le_max_left kappaSingleLevel kappaTiledBox) hκ hc
    have hTwoHundredEllPowLe := four_mul_twoHundred_ell_pow_le hTwoHundredLeEll (le_max_right kappaSingleLevel kappaTiledBox) hκ hc
    constructor
    · have hPa := hIntermediateSubspaceLe w sc.ω intervalAutomorphism g Lp m h k ⌊sc.lo⌋₊ ℓ S G wd sc₁ iA tileEnd finProdFinEquiv.symm
        (fun x ↦ modulusByDepth (stepBoxLimitData hJoinCompatibility (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1) hSingleLevelRegime hProductCondition hω₁ hn₁ (hTargetScaleBound.trans hlo) (by rw [hLocY1]; exact hTargetFamilyCompatible)
        (by rw [hT₁]; exact hCubicGrowthBound.trans hT') (by rw [hτ₁]; exact hτ) (by rw [he₁]; exact he)
        (fun x ↦ (hLevelOneModulusCond _ (by exact_mod_cast hmono _ _ (by positivity) (hgq x).1)
          ((Real.log_le_log (by positivity) (by exact_mod_cast (hgq x).2.1)).trans hLogModulusUpper)).mono (le_max_left _ _) hBaseChangeRel)
        (fun x ↦ by
          push_cast
          exact (Real.exp_le_exp.2 (by linarith [pow_nonneg (show (0 : ℝ) ≤ 200 * ℓ by linarith) (kappaSingleLevel + 3)])).trans (hgq x).2.2)
        (fun x x' hxx' ↦ by simp only [step_box_limit_data_height_eq hJoinCompatibility, hxx']) tileProjectivePair
      intro X hX
      refine ShuktaAnalyticData.HasNearbyRationalFiltration.mono (w := w) (hPa X hX) (hCubicGrowthBound.trans hProductNonneg) ?_ le_rfl
      refine add_le_add (le_of_eq (Finset.sum_congr rfl ?_)) ?_
      · intro x _
        beta_reduce
        rw [← hJoinCompatibility.top_eq _ (finProdFinEquiv.symm x).1.isLt]; push_cast; ring
      · rw [Fintype.card_fin]
        linarith [mul_le_mul_of_nonneg_left hScaledEndpointOrLogPowLe (mul_nonneg (Nat.cast_nonneg (α := ℝ) (A * A)) hVarPos.le)]
    · have hStrictThresholdCondition := (hTwoMModulusCond commonModulus hModulusLowerCPrime hLogModulusUpper).mono (le_max_right _ _) hBaseChangeRel
      have hPb := hGroupedBoxOrProfile w sc.ω rankDropAutomorphism g Lp m h k ⌊sc.lo⌋₊ ℓ S G wd sc iA tileEnd rr hJoinCompatibility finProdFinEquiv.symm commonModulus hTiledBoxRegime hProductCondition
        rfl hn hlo hTargetFamilyCompatible (hCubicGrowthBound.trans hT') hτ he hStrictThresholdCondition JB
      intro X hX
      refine ShuktaAnalyticData.HasNearbyRationalFiltration.mono (w := w) (hPb X hX) (hCubicGrowthBound.trans hProductNonneg) ?_ le_rfl
      rw [Fintype.card_fin]
      have hQ : 0 ≤ ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) := by positivity
      linarith [mul_le_mul_of_nonneg_left hTwoHundredEllPowLe hQ, mul_nonneg hQ (pow_nonneg (show (0 : ℝ) ≤ 200 * ℓ by linarith) (kappaTiledBox + 3))]

-- @@R:I
namespace ShuktaAnalyticData
variable (w : ShuktaAnalyticData L)

def transfer_shift_invariance {ν : Type} [Fintype ν] (ω : PrimeWeightDistribution) (n : ℕ) (ε e τ : ℝ) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (V : ν → DigitSampleSpace → 𝓞 L) (x : w.W.M.F) : Prop :=
  ω.HasSmallExceptionalPrimeWeight ε fun P => ∀ E : ν × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n), w.IsApproximateGaloisResidueFamily P n τ E V →
    dist (w.reducedSubspaceHom P x) (w.toRationalShuktaData.assembleDigitBox P n a E) ≤ e

end ShuktaAnalyticData

/-- Configuration of digit profiles and modular basis coordinates for testing place invariance under an elementary shear. -/
structure SingleShearTransferDatum (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (c : ℕ) (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] (FirstLabelType SecondLabelType : Type) [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
    (N : ℕ) [NeZero N] (coordinateModuli : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (coordinateModuli γ)] where
  j : σ₁
  τ : L ≃ₐ[ℚ] L
  card : (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ sc.T
  a : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0
  prefixAggregate : ∀ i, IsBoundedDecreasingDigitProfile sc.n (a i)
  is_step_profile : ∀ i, g.IsLogGridStepProfile (a i)
  le_one : ∀ i m μ, a i m μ ≤ 1
  MatchesOrbitActivity : ℝ
  beta_le_scale : g.β ≤ MatchesOrbitActivity
  scale_le_beta_mul_sq : MatchesOrbitActivity ≤ g.β * sc.T ^ 2
  int : ∀ m μ, a (some (.inr j), τ) m μ ≤ a (none, τ) m μ ∧ a (none, τ) (m + 1) μ ≤ a (some (.inr j), τ) m μ
  scaledMidpointDistance : ∀ m μ, (a (none, τ) m μ : ℝ) - a (some (.inr j), τ) m μ ≠ 0 →
    g.β / sc.T ^ 2 ≤ MatchesOrbitActivity * ((a (none, τ) m μ : ℝ) - a (some (.inr j), τ) m μ) ∧
    MatchesOrbitActivity * ((a (none, τ) m μ : ℝ) - a (some (.inr j), τ) m μ) ≤ μ
  eq : ∀ τ', τ' ≠ τ → a (none, τ') = a (some (.inr j), τ')
  X : DigitSampleSpace → modularBasisCoordinates w.D N
  T₀ : DigitSampleSpace → FirstLabelType
  T₁ : DigitSampleSpace → SecondLabelType
  card_T0_le_exp : (Fintype.card FirstLabelType : ℝ) ≤ Real.exp sc.T
  card_T1_le_exp : (Fintype.card SecondLabelType : ℝ) ≤ Real.exp sc.T
  unitIntervalMeasure : IsLocallyUniform fun o => (X o, T₀ o, T₁ o)
  U : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)
  uniform_coord_U : ∀ γ, IsLocallyUniform (U γ)
  inl_factors_through_T0 : ∀ a, IsDeterminedBy (U (.inl a)) T₀
  inr_factors_through_T1 : ∀ b, IsDeterminedBy (U (.inr b)) T₁
  coord_modulus_bounds : ∀ γ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ coordinateModuli γ ∧ (Fintype.card w.D : ℝ) * Real.log (coordinateModuli γ) ≤ sc.T
  exists_residue_pattern_U : ∀ P ∈ sc.ω.S, ∃ E : (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n),
    w.IsApproximateGaloisResidueFamily P sc.n (sc.τ / 4) E (fun γ => w.liftBasisVariable 1 (U γ))
  base_modulus_N_bounds : (coordinateModuli (.inr j) : ℝ) * sc.T ^ c ≤ N ∧ (Fintype.card w.D : ℝ) * Real.log N ≤ sc.T

namespace SingleShearTransferDatum
variable {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {FirstLabelType SecondLabelType : Type} [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
  {N : ℕ} [NeZero N] {coordinateModuli : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (coordinateModuli γ)]
  (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli)

def V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → 𝓞 L := fun α => α.elim (w.liftBasisVariable 1 shearProfileData.X) fun γ => w.liftBasisVariable 1 (shearProfileData.U γ)

def b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun i m μ => shearProfileData.MatchesOrbitActivity.toNNReal * shearProfileData.a i m μ

def HasCompatibleProfile (lo hi : ℝ) : Prop :=
  ∀ m μ, (shearProfileData.a (none, shearProfileData.τ) m μ : ℝ) - shearProfileData.a (some (.inr shearProfileData.j), shearProfileData.τ) m μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi

end SingleShearTransferDatum

def HasLocalShearPlaceInvariance (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral), w.HasAccurateFieldWindow c sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (FirstLabelType SecondLabelType : Type) [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
      (N : ℕ) [NeZero N] (coordinateModuli : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (coordinateModuli γ)] (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli)
      (p : LiftedFiltration L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (lo hi : ℝ), g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 → hi / lo ≤ (p.1.P : ℕ) * (1 - 1 / sc.T) →
      shearProfileData.HasCompatibleProfile lo hi →
    ∀ (u u' : 𝓞 L), p.1.ι (shearProfileData.τ • u) = 0 → p.1.ι (shearProfileData.τ • u') = 0 →
      Real.log (1 + NumberField.house (u : L)) ≤ sc.T → Real.log (1 + NumberField.house (u' : L)) ≤ sc.T →
    ∀ (V₀ V₀' : DigitSampleSpace → 𝓞 L), Loc V₀ → Loc V₀' →
      uniformEventProb (fun o => V₀ o ≠ w.liftBasisVariable 1 shearProfileData.X o + u * w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j)) o) ≤ sc.τ / 4 →
      uniformEventProb (fun o => V₀' o ≠ w.liftBasisVariable 1 shearProfileData.X o + u' * w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j)) o) ≤ sc.τ / 4 →
    ∀ x x' : w.W.M.F,
      w.HasCenteredDigitBoxLift sc shearProfileData.a (fun α => α.elim V₀ fun γ => w.liftBasisVariable 1 (shearProfileData.U γ)) x →
      w.HasCenteredDigitBoxLift sc shearProfileData.a (fun α => α.elim V₀' fun γ => w.liftBasisVariable 1 (shearProfileData.U γ)) x' →
      dist ((w.toPlaceEmbedding p).centeredFiltrationLift (shearProfileData.MatchesOrbitActivity.toNNReal • x)) ((w.toPlaceEmbedding p).centeredFiltrationLift (shearProfileData.MatchesOrbitActivity.toNNReal • x')) ≤ g.β / sc.T

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta DigitFiltrations MetricCone Finset Classical NumberField NNReal DigitFiltrations.Core
  ShuktaAnalysis.ShuktaAnalyticData PrimeWeightDistribution HasSmallExceptionalPrimeWeight
open Cone hiding assembleDigitBox

namespace ShuktaAnalyticData
open DigitPatternLiftFamily IsBoundedDecreasingDigitProfile
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

theorem transfer_shift_invariance.smul {ν : Type} [Fintype ν] [DecidableEq ν] {ω : PrimeWeightDistribution} {n : ℕ} {ε e τ : ℝ}
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : ∀ i, IsBoundedDecreasingDigitProfile n (a i)) {V : ν → DigitSampleSpace → 𝓞 L} {x : w.W.M.F}
    (h : w.transfer_shift_invariance ω n ε e τ a V x) (c : ℝ≥0) :
    w.transfer_shift_invariance ω n ε (c * e) τ (fun i m μ => c * a i m μ) V (c • x) := by
  -- Use the classical equality instance built into IsApproximateGaloisResidueFamily.
  rename_i dec
  clear dec
  apply mono _ h le_rfl
  intro P hP hp E hE
  convert! mul_le_mul_of_nonneg_left (hp E hE) c.2
  unfold assembleDigitBox
  erw [reduced_subspace_hom_smul, ← dist_scale_cone_points, @smul_box_fold_finset]
  congr 2
  funext i
  simp [specialFiberDigitFiltration, seven_le_supported_prime ω P hP]
  erw [assemble_prime_power_smul _ (ha i) c (uniform_coordinate_of_joint_uniform hE.1 i), core_map_smul]
  rfl

/-- Constructs a rational filtration near a weighted Galois-indexed box sum of digit pattern lifts with shift invariance. -/
theorem exists_isRat_near_weighted_galois_box {ν : Type} [Fintype ν] [DecidableEq ν] {ω : PrimeWeightDistribution} {n : ℕ} {q : ν → ℕ}
    [∀ α, NeZero (q α)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ i : ν × (L ≃ₐ[ℚ] L), w.DigitPatternLiftFamily ω i.2 (q i.1) n (a i) R B e τ ε) (ha : ∀ i, IsBoundedDecreasingDigitProfile n (a i))
    (U : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (hU : ∀ α, IsLocallyUniform (U α)) (c : ν × (L ≃ₐ[ℚ] L) → ℝ≥0) (hc : ∀ i, c i ≤ 1)
    {N : ℕ} (hN : Fintype.card (ν × (L ≃ₐ[ℚ] L)) ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.HasFiniteSupportBound ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.fieldConstant * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ ω.Λ) :
    (finsetBoxFold Finset.univ fun i => c i • (J i).Y (U i.1)).slopeMoment = 0 ∧
    (∃ y, w.IsRat y (2 * (N * (R + 2))) (N * B + w.fieldConstant * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) ∧
      dist y (finsetBoxFold Finset.univ fun i => c i • (J i).Y (U i.1)) ≤ 20 * N * e ∧
      w.transfer_shift_invariance ω n (N * ε + δ) (41 * N * e + δ) τ (fun i m μ => c i * a i m μ) (fun α => w.liftBasisVariable 1 (U α)) y) ∧
    w.transfer_shift_invariance ω n (N * ε + δ) (21 * N * e + δ) τ (fun i m μ => c i * a i m μ) (fun α => w.liftBasisVariable 1 (U α))
      (finsetBoxFold Finset.univ fun i => c i • (J i).Y (U i.1)) := by
  rename_i dec _
  clear dec
  rcases nearby_rat_and_reduction_weighted_sum w univ hN hN1 _ c ω hω
      (by solve_by_elim [slopeMoment]) (fun i _ ↦ approx (J i) _ (hU _)) (by solve_by_elim)
      hR hB he he1 hδ rfl hΛ with ⟨⟨y, hy, hd⟩, hr⟩
  refine ⟨by simp [digit_filtration_sum_compat, ValuedFiltration.slope_moment_smul, slopeMoment, hU],
    (and_iff_right_of_imp fun H ↦ ⟨y, hy, hd, mono _ H le_rfl fun P _ hp E hE ↦ by
        apply le_trans (dist_triangle ..)
        grw [dist_reduced_subspace_hom_le, hd, hp E hE]
        linarith⟩).2 ?_⟩
  apply mono _ (exceptional_bound_of_comparison _
    (exceptional_weight_finset_forall ω univ _ _ fun i _ ↦ names (J i) _ (hU _)) hr)
  · simp at hN ⊢
    gcongr
    norm_cast
  rintro P hP ⟨f, g⟩ E ⟨u, d⟩
  grw (transparency := default) [dist_triangle, g, dist_finset_box_fold_le_sum,
    sum_le_card_nsmul, nsmul_le_nsmul_left he.le hN]
  · ring_nf
    rfl
  intro i
  simp [specialFiberDigitFiltration, seven_le_supported_prime ω P hP, ← lift_basis_variable_eq_galois_smul] at f d ⊢
  erw [assemble_prime_power_smul _ (ha i) _ (uniform_coordinate_of_joint_uniform u _),
    core_map_smul, dist_scale_cone_points]
  apply le_trans (mul_le_of_le_one_left dist_nonneg (hc i))
  solve_by_elim [uniform_coordinate_of_joint_uniform]

theorem productSpecialFiber_singleGalois_eq_box {ν : Type} [Fintype ν] (β : (L ≃ₐ[ℚ] L)) (P : Nat.Primes) (n : ℕ)
    {b : ν → ℕ → ℝ → ℝ≥0} (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (E : ν × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n))
    (hE : IsLocallyUniform fun o i => E i o) :
    w.toRationalShuktaData.assembleDigitBox P n (singleAutomorphismProfile β b) E = finsetBoxFold Finset.univ fun α => w.toRationalShuktaData.specialFiberDigitFiltration P n (b α) (E (α, β)) := by
  unfold assembleDigitBox
  rw [← special_fiber_box_sum_eq_full _ P n _ _ E hE univ (·, β)]
  all_goals grind [singleAutomorphismProfile, bounded_decreasing_digit_profile_zero]

/-- Establishes rational approximation and special-fiber reduction bounds for a weighted box sum of digit pattern lifts. -/
theorem weighted_box_lift_mem_scalePackage {ν : Type} [Fintype ν] [DecidableEq ν] (sc : DigitApproximationScales) {q : ν → ℕ}
    [∀ α, NeZero (q α)] {β : (L ≃ₐ[ℚ] L)} {a : ν → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ α, w.DigitPatternLiftFamily sc.ω β (q α) sc.n (a α) R B e τ ε) (ha : ∀ α, IsBoundedDecreasingDigitProfile sc.n (a α))
    (U : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (hU : ∀ α, IsLocallyUniform (U α)) (c : ν → ℝ≥0) (hc : ∀ α, c α ≤ 1)
    {N : ℕ} (hN : Fintype.card ν ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.HasFiniteSupportBound sc.ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.fieldConstant * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ sc.ω.Λ)
    (hτ : sc.τ ≤ τ) (hSampleOrCouplingBound : N * ε + δ ≤ 1 / 10) (hRequiredEstimate : 41 * N * e + δ ≤ sc.e)
    (hG : 2 * (N * (R + 2)) ≤ sc.G) (hSymmetryIdentity : N * B + w.fieldConstant * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e) ≤ sc.G) :
    w.HasCenteredDigitBoxLift sc (singleAutomorphismProfile β fun α m μ => c α * a α m μ) (fun α => w.liftBasisVariable 1 (U α))
      (finsetBoxFold Finset.univ fun α => c α • (J α).Y (U α)) := by
  rename_i dec _
  clear dec
  rcases nearby_rat_and_reduction_weighted_sum w univ hN hN1 _ c sc.ω hω
      (by solve_by_elim [slopeMoment]) (fun i _ ↦ approx (J i) _ (hU _)) (by solve_by_elim)
      hR hB he he1 hδ rfl hΛ with ⟨⟨y, hy, hd⟩, hr⟩
  have := le_trans dist_nonneg hd
  refine ⟨by simp [digit_filtration_sum_compat, ValuedFiltration.slope_moment_smul, slopeMoment, hU], ⟨y, hy.mono hG hSymmetryIdentity, by linarith⟩,
    mono _ (exceptional_bound_of_comparison _ (exceptional_weight_finset_forall sc.ω univ _ _ fun i _ ↦ names (J i) _ (hU _)) hr)
      (le_trans ?_ hSampleOrCouplingBound) ?_⟩
  · simp
    gcongr
  rintro P hP ⟨f, g⟩ E ⟨u, d⟩
  replace d := fun α τ' ↦ (d α τ').trans hτ
  refine le_trans ?_ (by linarith : 21 * N * e + δ ≤ sc.e)
  show dist (w.reducedSubspaceHom P _) (w.toRationalShuktaData.assembleDigitBox P sc.n _ E) ≤ _
  rw [productSpecialFiber_singleGalois_eq_box _ β P sc.n (by solve_by_elim [const_mul_of_profile_bound]) E u]
  grw (transparency := default) [dist_triangle, g, dist_finset_box_fold_le_sum,
    sum_le_card_nsmul, nsmul_le_nsmul_left he.le hN]
  · ring_nf
    rfl
  intro i
  simp [specialFiberDigitFiltration, seven_le_supported_prime sc.ω P hP, ← lift_basis_variable_eq_galois_smul] at f d ⊢
  erw [assemble_prime_power_smul _ (ha i) _ (uniform_coordinate_of_joint_uniform u _),
    core_map_smul, dist_scale_cone_points]
  apply le_trans (mul_le_of_le_one_left dist_nonneg (hc i))
  solve_by_elim [uniform_coordinate_of_joint_uniform]

end ShuktaAnalyticData

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end
