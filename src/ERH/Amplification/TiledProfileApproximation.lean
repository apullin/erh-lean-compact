module

public import ERH.Amplification.TiledWindowEntries
public import ERH.Amplification.PrimeWindowApproximation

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
      w.HasValuationTableEntry ω S 1 (fun _ (α : Fin (2 ^ h)) ↦ singleLevelDigitProfile fun μ ↦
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
  have mesh400 : M ^ 400 ≤ S := le_trans (by gcongr
                                             omega) meshPower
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
  have : S ^ 50 ≤ a := le_trans (by gcongr
                                    omega) scaleBase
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
          simp) le_rfl (logCap.trans quarter))).mono_bounds _ err
    -- Discharge the height bound before closing the numeric side conditions.
    rotate_right
    rw [div_one, pow_add]
    gcongr 1
    refine' split_window_budget_le_main_err hm meshScale hS hLog logMesh _ intNonneg intTop
      logShift hD logBound (one_le_pow₀ logLower) _ channelLog
    all_goals first | positivity | gcongr | norm_num
    all_goals linarith
  exact fun μ ↦ (piecewise_value_apply_mem logLower stepPos stepBound j1 j2 μ).1

theorem ShuktaAnalyticData.HasValuationTableEntry.finiteProduct {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {τ ι σ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ] [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype σ] [DecidableEq σ]
    (p : σ ≃ τ × ι) (hs : (Fintype.card σ : ℝ) ≤ S) {β : L ≃ₐ[ℚ] L} {s : ι → τ → ℕ → ℝ → ℝ≥0}
    {q : σ → ℕ} [∀ x, NeZero (q x)] {B : ι → ℝ} {e : ℝ}
    (hB : ∀ a, 0 ≤ B a) (hBs : ∑ a, B a ≤ G) (he : e ≤ 1)
    (hst : ∀ a α, IsBoundedDecreasingDigitProfile n (s a α))
    (hle : ∀ a α i μ, (s a α i μ : ℝ) ≤ 1) (hq : w.ShiftData ω S n q)
    (h : ∀ a, w.HasValuationTableEntry ω S n (fun _ ↦ s a) β (fun α ↦ q (p.symm (α, a))) (B a) e) :
    w.HasValuationTableEntry ω S n (fun _ x ↦ s (p x).2 (p x).1) β q
      (∑ a, B a + S ^ 31) (Fintype.card ι * e + 1 / S) ∧
    ∀ x, IsBoundedDecreasingDigitProfile n (s (p x).2 (p x).1) ∧ ∀ i μ, (s (p x).2 (p x).1 i μ : ℝ) ≤ 1 := by
  refine ⟨?_, fun x ↦ ⟨hst .., hle _ _⟩⟩
  have hcard : (Fintype.card (τ × ι) : ℝ) ≤ S := by rwa [← Fintype.card_congr p]
  have hF : w.ShiftData ω S n (fun x ↦ q (p.symm x)) := fun _ ↦ hq _
  have hS1 : 1 ≤ S := by linarith [hreg.1.1]
  have hlog := IntervalProfileBounds.order_mul_log_prime_le_of_shift_data hS1 fun _ ↦
    ShuktaAnalyticData.ShiftData.toRationalShuktaData w hF (Classical.arbitrary _)
  let t (a : ι) (_ : Nat.Primes) (x : τ × ι) := if x.2 = a then s a x.1 else 0
  have hadm (a) : HasBoundedPrimeDigitProfiles ω S n (t a) := by
    refine ⟨fun P hP ↦ ⟨fun x ↦ ?_, fun x i μ ↦ ?_⟩, hcard, hlog⟩
    · unfold t
      split
      · exact hst a _
      exact bounded_decreasing_digit_profile_zero n
    · unfold t
      split
      · exact (hle ..).trans hS1
      simp
      linarith
  have hU (a) : w.HasValuationTableEntry ω S n (t a) β (fun x ↦ q (p.symm x)) (B a) e := by
    intro X hX
    have hu : IsLocallyUniform (fun o b α ↦ X (α, b) o) :=
      DigitProbabilityLemmas.locally_uniform_comp_equiv hX
        ⟨fun f b α ↦ f (α, b), fun f x ↦ f x.2 x.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
    obtain ⟨y, f, hy, hf, he, hE⟩ := h a (fun α ↦ X (α, a)) ((locally_uniform_pi_iff.mp hu).1 a)
    refine ⟨y, f, hy, hf, he, fun P hP E hV ↦ ?_⟩
    unfold ShuktaAnalysis.ShuktaAnalyticData.assembleDigitBox
    rw [← w.toRationalShuktaData.special_fiber_box_sum_eq_full P n _ ((hadm a).1 P hP).1 E hV.1 Finset.univ (·, a)]
    · simp only [t, ite_true]
      exact hE P hP (fun α ↦ E (α, a))
        ⟨uniform_family_comp_injective (i := (·, a)) (fun _ _ h ↦ congrArg Prod.fst h) hV.1, fun α ↦ hV.2 (α, a)⟩
    · simp
    rintro ⟨x, b⟩
    simp [t] <;> grind
  have hsum : ∑ a, t a = fun (_ : Nat.Primes) x ↦ s x.2 x.1 := by
    funext P x
    simp [t]
  have hb : HasBoundedPrimeDigitProfiles ω S n (∑ a, t a) := by
    rw [hsum]
    exact ⟨fun _ _ ↦ ⟨fun _ ↦ hst .., fun _ _ _ ↦ (hle ..).trans hS1⟩, hcard, hlog⟩
  have hi := Fintype.card_le_of_injective (fun a : ι ↦ (Classical.arbitrary τ, a)) (fun _ _ h ↦ congrArg Prod.snd h)
  have H := joinVal hreg Finset.univ ((Nat.cast_le.mpr hi).trans hcard) (fun a _ ↦ hadm a) hb hF
    (fun a ha ↦ (Finset.single_le_sum (fun a _ ↦ hB a) ha).trans hBs) hBs (fun _ _ ↦ he) (fun a _ ↦ hU a)
  have H' := H.of_reindexing hb p.symm
  rw [hsum] at H'
  exact H'.mono (add_le_add_right (pow_le_pow_right₀ hS1 (by decide)) _) (by simp)

-- @@R:B1
section
variable {σ : Type} [Fintype σ] [DecidableEq σ]


end

namespace ShuktaAnalyticData

variable (w : ShuktaAnalyticData L)

open Finset in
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
  have hN1 : (1 : ℝ) ≤ N := by simpa
  have he0 := sc.entropy_drop_pos
  have hT := sc.hundred_le_scale
  have hTe := sc.error_le_scale_bound
  have he1 := sc.errorParam_le_one_div_hundred
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by
    nlinarith [(le_div_iff₀ (by linarith : (0 : ℝ) < sc.T)).1 hTe]
  have hG := hT.trans sc.scale_le_size_bound
  have hNG := hN.trans sc.scale_le_size_bound
  have hτ1 := sc.mismatch_le_error_ratio_pow.trans
    (pow_le_one₀ (by positivity) ((div_le_one (by linarith)).2 (by linarith)))
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_basis_index
  have hcG := hc.trans sc.scale_le_size_bound
  have hDG := w.card_basis_index_le_field_constant.trans hcG
  have hc0 : 0 ≤ w.fieldConstant := by linarith [w.card_basis_index_le_field_constant]
  have hUX := (locally_uniform_pi_iff.mp hX).1
  have hIn := (J (Classical.arbitrary σ)).prime_support_in_coordinates
  obtain ⟨y, f, hy, hf0, hfm, hfy⟩ := hEntryAtEachLevel X hX
  have he'0 := le_trans (sum_nonneg fun P _ ↦ mul_nonneg (sc.ω.nonneg P) (hf0 P)) hfm
  set I : ℝ := N * sc.G + w.fieldConstant * N * (N * (sc.G + 2)) * log (2 * (N * (sc.G + 2)) / sc.e)
  have hI := RationalFiltrationBounds.total_degree_cost_le hG he0 he1 hN1 hNG hc0 hcG
  have hI0 : 0 ≤ I := by
    have := Real.log_nonneg (show 1 ≤ 2 * (N * (sc.G + 2)) / sc.e by rw [le_div_iff₀ he0]
                                                                     nlinarith)
    positivity
  obtain ⟨hBoxLiftAssembly, hcomm⟩ := w.nearby_rat_and_reduction_weighted_sum univ (N := N) le_rfl hN0
    (fun α ↦ (J α).Y (X α)) (fun _ ↦ 1) sc.ω hIn (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e / 4)
    (S := N * (sc.G + 2)) (fun α _ ↦ ((J α).replication_bound _ (hUX α)).slopeMoment) (fun α _ ↦ (J α).approx _ (hUX α))
    (fun _ _ ↦ le_rfl) (by linarith) (by linarith) he0 (by linarith) (by positivity) rfl
    (RationalFiltrationBounds.degree_defect_div_error_cube_le_lambda hG he0 he1 hN1 hNG sc.weight_normalizer_ge_error_ratio (by linarith) hDG hI0 hI)
  simp at hBoxLiftAssembly hcomm
  obtain ⟨P, hp⟩ := nonempty_of_sum_ne_zero (ne_zero_of_eq_one sc.ω.prime_weights_sum_one)
  have hz1 : 1 ≤ z := by
    refine le_trans (one_le_mul_of_one_le_of_one_le (by exact_mod_cast sc.one_le_digit_depth) ?_) (hz P hp)
    have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.seven_le_supported_prime P hp
    exact (le_log_iff_exp_le (by linarith)).2 (by linarith [exp_one_lt_three])
  set r₁ := min r (sqrt (N * z)) with hr₁
  set η := (2 * e' + sc.e) + r₁ + N * sc.e + (20 * N * sc.e + sc.e / 4) with hη
  have hSmall : sc.ω.HasSmallExceptionalPrimeWeight (e' / (2 * e' + sc.e) + ∑ _α : σ, sc.e + sc.e / 4)
      fun P ↦ dist (w.reducedSubspaceHom P y) (w.reducedSubspaceHom P (w.boxDigitPatternLifts J X)) ≤ η := by
    refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono sc.ω (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison sc.ω (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison sc.ω (PrimeWeightDistribution.exceptional_weight_le_of_weighted_sum sc.ω hf0 (K := 2 * e' + sc.e) (by linarith) hfm) (PrimeWeightDistribution.exceptional_weight_finset_forall sc.ω univ (fun _ ↦ sc.e) _
      (fun α _ ↦ (J α).names (X α) (hUX α)))) hcomm) le_rfl ?_
    rintro P hP ⟨⟨hfP, hFA⟩, hRS⟩
    set F := finsetBoxFold univ fun α ↦ w.reducedSubspaceHom P ((J α).Y (X α))
    have hPP (α) : (P : ℝ) ^ sc.n ≤ sc.τ * q α := by
      have hY := (sc.has_bounded_filtration_support P hP).2
      refine le_trans ?_ (J α).hat
      exact (pow_le_pow_left₀ (by positivity) hY _).trans (le_mul_of_one_le_left (by
        have : 0 ≤ sc.Y := by linarith
        positivity) (by linarith))
    obtain ⟨Θ, _, _, _, E, Q, dec, -, hdE, hu, -, hpr⟩ :=
      exists_uniform_remainder_quotient_split w (β := β) hX (DigitProbability.local_const_variable ())
        (DigitProbability.indep_const_of_local hX.1) (hIn hP) (n := sc.n)
        fun α ↦ by exact_mod_cast (hPP α).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hτ1)
    have hJU := uniform_dependent_pair_fst hu
    have hDD (α) : uniformEventProb (fun o ↦ E α o ≠ w.readIndexedCoordinate P sc.n (w.liftBasisVariable β (X α) o)) ≤ sc.τ := by
      refine (measureReal_mono ?_).trans ((hpr α).trans ?_)
      · unfold liftBasisVariable
        grind
      rw [div_le_iff₀ (Nat.cast_pos.2 (NeZero.pos _))]
      exact_mod_cast hPP α
    have h1 := (hfy P hP E ⟨hJU, fun α ↦ (hDD α).trans hτ⟩).trans hfP
    have hsq := w.toRationalShuktaData.dist_sq_special_fiber_digit_box (sc.ω.seven_le_supported_prime P hP)
      (hst P hP) (fun α ↦ (J α).prefixAggregate) hJU
    refine (dist_triangle _ F _).trans (add_le_add ((dist_triangle4 _ _ (w.toRationalShuktaData.assembleDigitBox P sc.n a E) _).trans
      (add_le_add (add_le_add h1 ?_) ?_)) ((dist_comm ..).trans_le hRS))
    · exact le_min ((le_sqrt_of_sq_le (hsq.trans_le (hd P hP))).trans_eq (sqrt_sq hr))
        (le_sqrt_of_sq_le (hsq.trans_le ((sum_le_sum fun α _ ↦
          Cone.digit_profile_dist_sq_le_depth_log _ _ (hs P α) (J α).le_one).trans (by aesop))))
    exact (dist_finset_box_fold_le_sum _ _ _).trans ((sum_le_sum fun α _ ↦ (dist_comm _ _).trans_le
        (hFA α (mem_univ α) (E α) ⟨(locally_uniform_pi_iff.mp hJU).1 α, hDD α⟩)).trans_eq (by aesop))
  have hSum : ∑ _α : σ, sc.e = N * sc.e := by aesop
  have hMid : e' / (2 * e' + sc.e) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hCR := RationalFiltrationBounds.exceptional_weight_ratio_le_tenth hG he0 he1 hN1 hNG sc.weight_normalizer_ge_error_ratio hB (by linarith) hDG hc0 hcG hI0 hI
  set D := 2 * (N * (sc.G + 2)) + 1
  have hD : 0 < D := by positivity
  have hsq : sqrt (8 * D * (sc.e ^ 2 / (512 * D))) = sc.e / 8 :=
    (sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).2 (by field_simp; ring)
  refine ⟨y, hy, le_trans ?_ (add_error_le_sqrt_sq_add_quad (le_min hr (sqrt_nonneg _))
    (min_le_left _ _) (min_le_right _ _) hN1 hz1 he0 he1 hNe he'0 hBasisEmbeddingOrPos)⟩
  have hk := w.dist_le_of_most_reductions_close (x := y) (x' := w.boxDigitPatternLifts J X) (e := 0) (δ := sc.e / 64) (S := D)
    (K := sc.e ^ 2 / (512 * D)) ⟨y, hy, by simp⟩ hBoxLiftAssembly (by positivity)
    (by linarith [le_mul_of_one_le_left (by linarith : 0 ≤ sc.G + 2) hN1])
    (by linarith) (by positivity) sc.ω hIn hSmall (by linarith)
  linarith [le_mul_of_one_le_left he0.le hN1]

end ShuktaAnalyticData

-- @@R:B2
open ShuktaAnalysis.GridWindowSetup

open Finset in
theorem exists_snapped_grid_window_entry (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : HasSingleLevelWindowEntries L) :
    ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (β : L ≃ₐ[ℚ] L) (g : IsScaledIntegral) (Lp m h k Y : ℕ) (ℓ S G wd : ℝ) (sc : DigitApproximationScales)
      (iA tileEnd : ℕ → ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (gridIndexEquiv : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) (q : σ → ℕ)
      [∀ x, NeZero (q x)],
      w.GaloisWindowRegime κ ω g Lp m h k Y ℓ S G wd → SnappedGridWindowSpec g Lp m h ℓ wd iA tileEnd →
      sc.ω = ω → sc.n = 1 → S ^ 3 ≤ sc.T → sc.τ ≤ matrixDefectLogSum S → sc.e ≤ ((m : ℝ) ^ 30)⁻¹ →
      (∀ x, IsAdmissibleShiftModulus κ ω m ℓ S wd 1 (q x)) →
      (∀ x x', (gridIndexEquiv x).2 = (gridIndexEquiv x').2 → q x = q x') →
      ∀ J : ∀ x, w.HasApproximateProjectivePair sc β (q x) (g.intervalBlockDigitProfile (iA (gridIndexEquiv x).1) (tileEnd (gridIndexEquiv x).1)),
        w.HasRationalDigitBoxApproximation J (S ^ 3)
          (∑ x, g.β * exp (tileEnd (gridIndexEquiv x).1 * g.η) * log (q x) +
            Fintype.card σ * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (κ + 3))
          ((m : ℝ) ^ 2)⁻¹ := by
  obtain ⟨i, hi, H⟩ := approx_bound_split_tiled_window L hP
  refine ⟨max i 31, le_max_of_le_left hi, ?_⟩
  intro w ω β g Lp m h k Y ℓ S G wd sc l u σ _ _ p q _ R E hω hn hT hτ he hq hdep J X hX
  subst hω
  have hk : 31 ≤ max i 31 := le_max_right _ _
  have hi' : i ≤ max i 31 := le_max_left _ _
  obtain ⟨hs, hw, hm, hl, ha, he1, he2, hN, hΛ, -⟩ := grid_params_basic_bounds R.1 hk
  obtain ⟨hj, hj', ht⟩ := grid_window_index_bounds R.1
  let A := 2 ^ h
  let b : Fin A := ⟨0, by unfold A; positivity⟩
  let Q (a : Fin A) := q (p.symm (b, a))
  have hQ (a α : Fin A) : q (p.symm (α, a)) = Q a := hdep _ _ (by simp)
  have hc : (Fintype.card σ : ℝ) = (A : ℝ) * A := by simp [Fintype.card_congr p, A]
  have := p.nonempty
  have hβ := g.base_scale_pos
  have hη := g.log_step_pos
  let W := (m : ℝ) ^ 2 * wd
  let U := ∑ α ∈ range A, g.β * exp (u α * g.η)
  have hU : 0 ≤ U := by unfold U; positivity
  have hu : U ≤ (A : ℝ) * (1.3 * W * exp g.η) := by
    simpa [U, W, A] using sum_le_sum fun α hα ↦ (E.1 α (mem_range.mp hα)).2.2.2.2.2
  let C := m * ℓ ^ 2 * (2 * W) + (A : ℝ) * (4 * W * (200 * ℓ) ^ i)
  let B a := log (Q a) * U + C
  have hB (a) : 0 ≤ B a := by unfold B C W; positivity
  have hBs : ∑ a, B a ≤ G := by
    have hG := (grid_degree_sum_nonneg_and_le_G R.1 hk hi' hU hu).2
    rw [← nsmul_eq_mul, ← Fin.sum_const] at hG
    refine le_trans (sum_le_sum fun a _ ↦ ?_) hG
    unfold B C W Q A
    linarith [mul_le_mul_of_nonneg_right (hq (p.symm (b, a))).2 hU]
  let f (α : Fin A) := singleLevelDigitProfile fun μ ↦
    (basePoint A α (upperGridWindow g Lp m ℓ wd μ)).toNNReal
  obtain ⟨entry, hf⟩ := ShuktaAnalyticData.HasValuationTableEntry.finiteProduct R.weight_regularity p
    (by rw [hc, ← sq]; exact ha) (s := fun _ ↦ f) (β := β) (q := q) hB hBs he2
    (fun _ α ↦ isBoundedDecreasing_split_grid_window ..)
    (fun _ α i μ ↦ split_grid_window_profile_le_one ..)
    (fun x ↦ (R.shift_data_of_admissible_modulus (hq x) R.degree_mul_log_sq_le_scale Unit).1 ())
    (fun a ↦ by
      simp only [hQ]
      refine (H w sc.ω β g Lp m h k Y (Q a) ℓ S G wd _ _ (R.mono hi hi')
        (admissible_shift_modulus_mono hs hw hm hi' (hq _)) hj hj' ht).mono ?_ le_rfl
      have hI : (A : ℝ) * (∫ μ, upperGridWindow g Lp m ℓ wd μ) ≤ U + 2 * W := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (f := upperGridWindow g Lp m ℓ wd) (s := Set.Ioi (0 : ℝ))
          (fun μ hμ ↦ grid_main_window_eq_zero_of_nonpos g Lp m ℓ wd (not_lt.mp hμ))]
        exact E.2.2.1
      change (2 : ℝ) ^ h * (log (Q a) * (∫ μ, upperGridWindow g Lp m ℓ wd μ) + _ * _) ≤ B a
      grw [ht]
      rw [← show (A : ℝ) = (2 : ℝ) ^ h by simp [A]]
      unfold B C
      change _ * (_ + 4 * W * _) ≤ _
      linarith [mul_le_mul_of_nonneg_left hI (log_natCast_nonneg (Q a)),
        mul_le_mul_of_nonneg_right (show log (Q a) ≤ m * ℓ ^ 2 from (hq _).2) (by unfold W; positivity : 0 ≤ 2 * W)])
  rw [← hn] at entry hf
  refine ShuktaAnalyticData.HasNearbyRationalFiltration.mono w (w.hasNearbyRationalFiltration_of_entry
    (sc := sc) entry J (fun _ _ x ↦ (hf x).1) (fun _ x ↦ fun i μ ↦ NNReal.coe_le_one.mp ((hf x).2 i μ))
    (sqrt_nonneg ((A : ℝ) * (2 + 4 * A * g.η))) ?_
    (z := ℓ) (fun P hP ↦ by simpa [hn] using R.1.log_prime_le_log_bound P hP) hτ hs
    (hT.trans sc.scale_le_size_bound) (hΛ _ (sum_nonneg fun a _ ↦ hB a) hBs)
    (by simpa using he1) (by rw [hc]; exact hN.trans hT)
    ((ShuktaAnalyticData.ShiftScaleData.field_constant_le_scale w R.weight_regularity).trans
      ((le_self_pow₀ hs (by decide)).trans hT)) X hX) le_rfl ?_ ?_
  · intro P _
    rw [hn, sq_sqrt (by positivity), ← Equiv.sum_comp p.symm, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply, Fin.sum_const, nsmul_eq_mul, ← mul_sum]
    gcongr
    refine le_trans ?_ E.2.1
    rw [← Fin.sum_univ_eq_sum_range]
    gcongr with α
    exact cone_dist_split_window_le_integral (P : ℕ) g Lp m h wd (by exact_mod_cast hm) hl α _ _
  · have hsum : ∑ x, g.β * exp (u (p x).1 * g.η) * log (q x) = ∑ a, log (Q a) * U := by
      rw [← Equiv.sum_comp p.symm, Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun a _ ↦ ?_
      unfold U
      rw [← Fin.sum_univ_eq_sum_range, mul_sum]
      exact sum_congr rfl fun α _ ↦ by rw [p.apply_symm_apply, hQ, mul_comm]
    unfold B C
    rw [hsum, hc, sum_add_distrib, Fin.sum_const, nsmul_eq_mul]
    linarith [grid_degree_budget_le_pow R.1 hk hi' le_rfl]
  rw [hc, sq_sqrt (by positivity), Fintype.card_fin]
  exact sqrt_grid_l2_error_le_inv_sq R.1 hk he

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
      (fun _ (_ : Unit) ↦
        ∑ B ∈ s, wt B • geometricIteration (triangularSlopeExpression k (lam B)) (1 / (2 * D B)) (N B)) β
      (fun _ ↦ q) (∑ B ∈ s, wt B * (N B * lam B * z * fixedEntryIndex ^ c) + S ^ 30)
      (∑ B ∈ s, (wt B * (10 * N B / S) + 1 / S) + 1 / S) := by
  obtain ⟨c, hc⟩ := hR
  refine ⟨c, ?_⟩
  intro w ω β S G F z Y n k q _ s lam D N wt hreg h1 h2 h3 h4 h5 h6 hn hk hq hz hzq hzS hs hB hNS hGS
  simp only [forall_and] at hB
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := hB
  have hS := hreg.1.1
  have hk1 := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ S)).trans hk
  have hk0 := zero_lt_one.trans_le hk1
  have hw : ∀ l μ, triangularSlopeExpression k l μ ≤ 1 := fun l μ ↦ by
    rw [triangularSlopeExpression, mul_div_right_comm, mul_div_assoc]
    nlinarith [min_le_left 1 (μ / l * k), min_le_right 1 (μ / l * k)]
  have hlam := fun B hBs ↦
    (div_pos_iff_of_pos_right hk0).mp ((pow_pos (by positivity) c).trans_le (d4 B hBs))
  have hst := fun B hBs ↦ ThetaIterationBounds.theta_iterate_bounded_digit_profile (m := n) (B := D B)
    (by unfold triangularSlopeExpression
        fun_prop) (hw (lam B))
    (by have := d1 B hBs
        omega) (N B) (by grind)
  have hle := fun B (hBs : B ∈ s) m μ ↦ (ThetaIterationBounds.theta_profile_le_quarter_iterations
    (hw (lam B)) (e := 1 / (2 * D B)) (by positivity) (N B) m μ).trans
    (div_le_self (Nat.cast_nonneg _) (by norm_num : (1 : ℝ) ≤ 4))
  have hT : ∀ B ∈ s, 10 * (N B : ℝ) ≤ S := fun B hBs ↦ by
    have := mul_le_mul (le_sqrt_of_sq_le (by linarith) : (10 : ℝ) ≤ sqrt S) (d3 B hBs) (by positivity) (sqrt_nonneg S)
    grind
  have hnl := IntervalProfileBounds.order_mul_log_prime_le_of_shift_data (by linarith) hq.toRationalShuktaData
  have hadm := fun B hBs ↦ IntervalProfileBounds.admissible_const_unit_profile ((hst B hBs).smul (wt B))
    (fun m μ ↦ (mul_le_mul_of_nonneg_left (hle B hBs m μ) (wt B).coe_nonneg).trans
        ((Finset.single_le_sum (f := fun B ↦ (wt B : ℝ) * N B) (fun _ _ ↦ by positivity) hBs).trans hNS)) (by linarith) hnl
  have heq : (∑ B ∈ s, fun (_ : Nat.Primes) (_ : Unit) ↦
      wt B • geometricIteration (triangularSlopeExpression k (lam B)) (1 / (2 * D B)) (N B)) =
      fun _ (_ : Unit) ↦
        ∑ B ∈ s, wt B • geometricIteration (triangularSlopeExpression k (lam B)) (1 / (2 * D B)) (N B) := by
    bound
  rw [← heq]
  exact ShuktaAnalyticData.HasValuationTableEntry.joinVal hreg s hs hadm (by
      rw [heq]
      refine IntervalProfileBounds.admissible_const_unit_profile (Finset.sum_induction _ (IsBoundedDecreasingDigitProfile n)
        (fun _ _ ↦ IsBoundedDecreasingDigitProfile.add) (bounded_decreasing_digit_profile_zero n)
        fun B hBs ↦ (hst B hBs).smul (wt B)) (fun m μ ↦ ?_) (by linarith) hnl
      rw [Finset.sum_apply, Finset.sum_apply, NNReal.coe_sum]
      refine (Finset.sum_le_sum fun B hBs ↦ ?_).trans hNS
      simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
      bound) hq
    (fun B hBs ↦ (Finset.single_le_sum (f := fun B ↦ (wt B : ℝ) * (N B * lam B * z * F ^ c))
      (fun i hi ↦ by have := hlam i hi
                     positivity) hBs).trans hGS)
    hGS (fun B hBs ↦ by linarith [d8 B hBs, one_div_le_one_div_of_le (by norm_num) hS]) fun B hBs ↦ ShuktaAnalyticData.HasValuationTableEntry.smul hreg
      (IntervalProfileBounds.admissible_const_unit_profile (hst B hBs)
        (fun m μ ↦ by grind) (by linarith) hnl)
      (d7 B hBs) (hadm B hBs) hq (d9 B hBs) ((div_le_one (by positivity)).mpr (hT B hBs)) (by grind)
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
    w.HasValuationTableEntry ω S (2 * m) (fun _ (a : Fin (2 ^ h)) i μ ↦
        (basePoint (2 ^ h) a (bandLogReductionSum m k wd r μ i / profileHeightBound (stepBandLimit m))).toNNReal) β (fun _ ↦ q)
      ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹ := by
  have hS := hreg.1.1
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
    linarith [log_le_log (by norm_num) (by linarith : (2 : ℝ) ≤ boxScale (stepBandLimit m)), log_two_gt_d9]
  have h47 : (0 : ℝ) ≤ S ^ 47 := by positivity
  have hS47 : S ^ 30 + h * S ^ 46 ≤ 2 * S ^ 47 ∧ 4 * S ^ 47 ≤ S ^ 50 := by
    constructor <;> linarith [mul_le_mul_of_nonneg_right (by linarith : (h : ℝ) ≤ S) (by positivity : (0 : ℝ) ≤ S ^ 46),
      pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ S) (by norm_num : 30 ≤ 47),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hS 3) h47]
  have hE : e₀ + 3 * h / S ≤ 9242 * (m : ℝ) ^ 2 / S := by
    have : 3 * (h : ℝ) / S ≤ 42 * m ^ 2 / S := by bound
    grind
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
    hΘ (by unfold profileHeightBound
           linarith [log_le_sub_one_of_pos (by linarith : (0 : ℝ) < boxScale (stepBandLimit m))])
    hq₁ hShiftDataFinTwoPow hShiftDataQ1
    (fun _ _ ↦ RemainderBoxDecomposition.isBoundedDecreasing_remainderProfile hDimensionLeSixRadius hk hWidthPos hr0)
    (fun _ _ i μ ↦ by
      rw [coe_toNNReal _ (remainderBoxProfile_nonneg m k wd r μ i)]
      exact RemainderBoxDecomposition.remainderBoxProfile_le_totalCap hDimensionLeSixRadius hk hWidthPos hr0 μ i)
    (by linarith [hreg.1.2.1])
    (by linarith [mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ 2 ^ h),
      inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : (1 : ℝ) ≤ m) : (1 : ℝ) ≤ m ^ 30), (by positivity : (0 : ℝ) ≤ 1 / S)])
    hEntryAtEachLevel
  refine (hL.mono ((mul_le_mul_of_nonneg_left (by linarith : H₀ + h * S ^ 46 ≤ m ^ 2 * wd * (200 * ℓ) ^ κ) (by positivity)).trans
    ((mul_le_mul_of_nonneg_right (div_le_self (by positivity) hΘ) (by linarith)).trans_eq (by ring)))
    (by linarith [(mul_le_mul_of_nonneg_left hE (by positivity)).trans (mul_le_mul_of_nonneg_right
      (div_le_self (by positivity : (0 : ℝ) ≤ 2 ^ h) hΘ) (by positivity : (0 : ℝ) ≤ 9242 * m ^ 2 / S))])).split_at_threshold
    fun _ _ ↦ ?_
  ext α i μ
  simp [RemainderBoxDecomposition.linearSliceRamp_toNNReal_eq_min, coe_toNNReal _ (remainderBoxProfile_nonneg m k wd r μ i)]
  grind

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
      w.HasValuationTableEntry ω S (2 * m) (fun _ (a : Fin (2 ^ h)) i μ ↦
          (basePoint (2 ^ h) a (bandLogReductionSum m k wd r μ i / profileHeightBound (stepBandLimit m))).toNNReal) β (fun _ ↦ q)
        ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹ := by
  obtain ⟨c, hc⟩ := exists_tableEntry_weighted_cutoff_sum L hR
  refine ⟨c + 50, by omega, fun w ω β g Lp m h k Y q _ ℓ S G wd r hA hr hq ↦ ?_⟩
  have R := hA.1
  have hreg := hA.weight_regularity
  have hS := R.weight_regularity.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hm := R.m_ge
  obtain ⟨hm1, hℓm, -⟩ := RegimeBounds.basic_scale_bounds_of_regime R
  have hm0 : (0 : ℝ) < m := by linarith
  have mesh : ∀ j ≤ 40 * (c + 50), (m : ℝ) ^ j ≤ S := fun j hj ↦ (pow_le_pow_right₀ hm1 hj).trans R.mesh_pow_le_scale
  have hmS : (m : ℝ) ≤ S := by simpa using mesh 1 (by omega)
  have hℓ := R.log_bound_ge_two_hundred
  have hlogm := (log_le_log hm0 hmS).trans R.log_scale_le_log_bound
  have h200 : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have hℓc3 : ℓ ^ (c + 3) ≤ m :=
    (pow_le_pow_left₀ (by linarith) (by linarith) _).trans ((pow_le_pow_right₀ h200 (by omega)).trans R.log_bound_pow_le_mesh)
  have h24 : 24000 * ℓ ^ (c + 4) ≤ (200 * ℓ) ^ (c + 50) := by
    have h1 : (200 * ℓ) ^ (c + 4) ≤ (200 * ℓ) ^ (c + 50) := by bound
    have h2 : (200 : ℝ) ^ 4 ≤ 200 ^ (c + 4) := by bound
    have h3 : 0 ≤ ℓ ^ (c + 4) := by positivity
    rw [mul_pow] at h1
    nlinarith
  have hℓ4 : ℓ ^ (c + 4) ≤ (m : ℝ) ^ 2 := by
    rw [pow_succ, sq]
    nlinarith
  have hk1 := (one_le_pow₀ hS1).trans R.scale_pow_le_arity
  have hkS := one_le_mul_of_one_le_of_one_le hk1 hS1
  have hpr : 1 ≤ g.gridRatioPower Lp := one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.log_step_pos.le)
  have hβE := le_mul_of_one_le_right g.base_scale_pos.le hpr
  have hβ := hβE.trans ((le_mul_of_one_le_right (by linarith [g.base_scale_pos])
    (one_le_pow₀ hm1)).trans R.half_width_le_window_log_width)
  have hkc : ∀ j ≤ c + 50, (k : ℝ) * ((k : ℝ) * S) ^ j ≤ wd := fun j hj ↦
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hkS hj) (by linarith)).trans (R.arity_scale_pow_le_beta.trans hβ)
  have hkS' : S ≤ k * S := by nlinarith
  have hSwd : S ^ (c + 50) ≤ wd := by
    nlinarith [hkc _ le_rfl, one_le_pow₀ hkS (n := c + 50), pow_le_pow_left₀ (by linarith) hkS' (c + 50)]
  have hwd1 := (one_le_pow₀ hS1).trans hSwd
  have h47 : 4 * S ^ 47 ≤ wd := by
    nlinarith [pow_le_pow_right₀ hS1 (by omega : 50 ≤ c + 50), pow_le_pow_left₀ (by norm_num) hS 3]
  have hsq : (m : ℝ) ^ 4 ≤ sqrt S := le_sqrt_of_sq_le (by grind)
  have hh := SplitWindowArithmetic.channels_le_ten_mul_log_bound hm0 (by linarith) R.two_pow_channels_le hlogm
  have := NeZero.pos q
  obtain ⟨hqq, D, -, hD, hlogq⟩ :=
    SplitWindowArithmetic.exists_log_inflated_modulus_shift (Nat.one_le_cast.2 this) hS1 (by linarith) R.log_scale_le_log_bound hh
  set q1 := q * ⌈S ^ 20⌉₊ ^ (2 * h)
  have : NeZero q1 := ⟨by positivity⟩
  have hlq : log (q1 : ℝ) ≤ 2 * m * ℓ ^ 2 := by nlinarith [hq.2, sq_nonneg ℓ]
  have hzm : 2 * m * ℓ ^ 2 ≤ (m : ℝ) ^ 4 := by
    have : 2 * m * ℓ ^ 2 ≤ 2 * m * (m : ℝ) ^ 2 := by gcongr
    nlinarith [pow_pos hm0 3]
  have hz1 : (1 : ℝ) ≤ 2 * m * ℓ ^ 2 := by bound
  have hSD := hA.shift_data_of_admissible_modulus hq hA.degree_mul_log_sq_le_scale
  have hℓ3 : ℓ * (2 * m * ℓ ^ 2) ≤ S := by
    have : ℓ * (2 * m * ℓ ^ 2) ≤ m * (2 * m * (m : ℝ) ^ 2) := by gcongr
    nlinarith [mesh 5 (by omega), pow_pos hm0 4]
  have hSDQ1 : w.ShiftData ω S (2 * m) (fun _ : Unit ↦ q1) := fun _ ↦
    ⟨(mul_le_mul (w.card_basis_index_le_field_constant.trans hA.2.2) hlq (log_natCast_nonneg _) (by linarith)).trans hℓ3,
      fun P hP ↦ (((hSD Unit).1 ()).2 P hP).trans hqq⟩
  obtain ⟨P₀, hP₀⟩ := Finset.nonempty_of_sum_ne_zero (ne_zero_of_eq_one ω.prime_weights_sum_one)
  have h4 := R.one_le_four_mul_m_sq_wd_mul_S
  have hlogY : log Y ≤ ℓ := (log_le_log (by linarith [(one_le_pow₀ h4).trans R.window_scale_pow_le_cutoff])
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
    · grind
    ring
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
        core_existence_of_weak_reduction B by rw [Finset.mul_sum]
                                              grind]
    have hcard : ((Finset.Icc 2 (stepBandLimit m)).card : ℝ) ≤ m := Nat.cast_le.2 (by rw [Nat.card_Icc]
                                                                                      unfold stepBandLimit
                                                                                      omega)
    rw [show ∀ x y : ℝ, 10 / S * x + y * (1 / S) + 1 / S = (10 * x + y + 1) / S by grind]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hℓm hm0.le]) hS0.le
  have hE := hc w ω β S G ℓ (2 * m * ℓ ^ 2) Y (2 * m) k q1 (Finset.Icc 2 (stepBandLimit m))
    (bandNormalizedScale m wd r) (· + 5) core_existence_of_weak_reduction (fun B ↦ (log (1 + 1 / (B : ℝ)) * (8 * boxStep B) * boxIntercept B).toNNReal)
    hreg hA.2.2 (hA.2.1.mono w (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))))
    (by linarith) R.log_scale_le_log_bound R.log_budget_le_log_bound hlogY
    (by push_cast
        exact le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))) (hzm.trans hsq))
    ((pow_le_pow_right₀ hS1 (by omega)).trans R.scale_pow_le_arity) hSDQ1 hz1 hlq (hzm.trans hsq)
    ((Nat.cast_le.2 (by rw [Nat.card_Icc]
                        unfold stepBandLimit
                        omega)).trans hmS)
    (fun B hB ↦ block_cutoff_parameters_admissible hm hr hwd1 hℓ hlogm hℓm hℓc3 hB hsq (mesh 4 (by omega)) hS1 (by linarith)
      (hkc c (by omega)) ((pow_le_pow_right₀ h4 (by omega)).trans R.window_scale_pow_le_cutoff) R.window_top_pow_four_le_budget)
    (by simp only [hw]
        linarith [mesh 3 (by omega), mul_le_mul_of_nonneg_right hℓm hm0.le, mul_le_mul_of_nonneg_right (show (910 : ℝ) ≤ m by linarith) (sq_nonneg (m : ℝ))])
    (hT.trans (by linarith [R.weight_regularity.2.1, pow_pos hS0 50]))
  refine RemainderBoxDecomposition.hasValuationTableEntry_sliced_remainder hreg hm (by exact_mod_cast hk1) (by linarith) (by grind) rfl
    (hSD (Fin (2 ^ h))).1 hSDQ1 R.two_pow_channels_le (by linarith) (mesh 50 (by omega)) le_rfl
    (hT.trans (by nlinarith [mul_le_mul_of_nonneg_left h24 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2 * wd)])) (hT.trans hG2) h47
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) (one_le_pow₀ h200)) he₀ ?_
  convert hE using 1
  funext P u i μ
  apply NNReal.coe_injective
  simp only [sum_stepDigitProfile_eq_remainder, coe_toNNReal _ (remainderBoxProfile_nonneg m k wd r μ i)]

-- @@R:D
private lemma initialIndicatorProfile_empty (j : ℕ) : initialIndicatorProfile j (∅ : Set ℝ) = 0 := by
  unfold initialIndicatorProfile
  aesop

open ShuktaAnalysis.StepBoxUnion
namespace LowerProfileIndicatorDecomp

open Nat IsScaledIntegral in
private theorem exists_bounded_endpoints_sum_indicator {g : IsScaledIntegral} {L : ℕ} (t : EquivariantLimitData g L) {n' : ℕ} (hn : t.n ≤ n') (hL : L ≤ g.K) :
    ∃ p : ℕ → ℝ, Monotone p ∧ (∀ d, g.β ≤ p d) ∧ (∀ d, p d ≤ g.gridEndpoint L) ∧
      t.prefixRankDropProfile L = ∑ d ∈ Finset.range n', initialIndicatorProfile (d + 1) (Set.Ioc (p d) (p (d + 1))) := by
  obtain ⟨p, hm, hb, hi, -, hs⟩ := t.exists_endpoints_eq_sum_indicator hn hL
  refine ⟨p, hm, hb, fun d ↦ ?_, hs⟩
  obtain ⟨i, hi, hp⟩ := hi d
  rw [hp, gridEndpoint, gridRatioPower]
  have := g.log_step_pos
  have := g.base_scale_pos
  gcongr

end LowerProfileIndicatorDecomp

/-- Produces a valuation table entry for the lower equivariant limit profile from the lower hypothesis. -/
theorem exists_lower_limit_tableEntry (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hW : HasIntervalIndicatorEntries L) :
    ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (β : L ≃ₐ[ℚ] L) (g : IsScaledIntegral) (Lp m h k Y q : ℕ) [NeZero q] (ℓ S G wd : ℝ)
      (t : EquivariantLimitData g Lp),
      w.GaloisWindowRegime κ ω g Lp m h k Y ℓ S G wd → Lp ≤ g.K → t.n ≤ 2 * m → IsAdmissibleShiftModulus κ ω m ℓ S wd (2 * m) q →
      w.HasValuationTableEntry ω S (2 * m) (fun _ (_ : Unit) ↦ t.prefixRankDropProfile Lp) β (fun _ ↦ q) (m * wd)
        ((m : ℝ) ^ 38)⁻¹ := by
  obtain ⟨c, hc⟩ := hW
  refine ⟨c + 31, by omega, ?_⟩
  intro w ω β g Lp m h k Y q _ ℓ S G wd t hR hL ht hq
  obtain ⟨p, hmono, hβ, hpj, hsum⟩ := LowerProfileIndicatorDecomp.exists_bounded_endpoints_sum_indicator t ht hL
  have R := hR.1
  obtain ⟨hs, hm, hl, hr⟩ := RegimeBounds.regime_basic R
  have hm0 := R.m_ge
  have he := R.log_bound_ge_two_hundred
  have hw := R.widthParam_pos
  have hE := PrimeWindowRegime.stepCutoff_pos g Lp
  have hc' := Nat.le_add_right c 31
  have mesh n (hn : n ≤ 40 * (c + 31)) := (pow_le_pow_right₀ hm hn).trans R.mesh_pow_le_scale
  set M := (m : ℝ)
  set T := M ^ 40
  have hm2 : M ^ 2 ≤ T := pow_le_pow_right₀ hm (by decide)
  have hM : 2 * M ≤ T := by nlinarith
  have hTS : T ≤ S := mesh 40 (by omega)
  have hSβ : S ^ 30 ≤ g.β :=
    (pow_le_pow_right₀ hs (show 30 ≤ c+31 by omega)).trans
      ((pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) hr) _).trans R.scale_grid_span_pow_le_beta)
  have hβ1 := (one_le_pow₀ hs).trans hSβ
  have hβE : g.β ≤ g.gridEndpoint Lp := by linarith [R.beta_le_stepCutoff_div_three]
  have hEw : g.gridEndpoint Lp ≤ wd := (le_mul_of_one_le_right hE.le (one_le_pow₀ hm)).trans R.half_width_le_window_log_width
  have hw1 : 1 ≤ wd := by linarith
  have hwG : wd ≤ G := (le_self_pow₀ hw1 (by decide : 4 ≠ 0)).trans
    ((pow_le_pow_left₀ hw.le (by nlinarith [one_le_pow₀ hm (n := 2)]) _).trans R.window_top_pow_four_le_budget)
  set B := g.gridEndpoint Lp * T ^ c
  have hB : 2 * M * B ≤ wd := by
    unfold B T
    rw [← pow_mul, mul_comm (2 * M), mul_assoc]
    refine le_trans ?_ R.half_width_le_window_log_width
    gcongr
    grw [hM]
    unfold T
    rw [← pow_add]
    exact pow_le_pow_right₀ hm (by omega)
  have hF := (hR.shift_data_of_admissible_modulus hq hR.degree_mul_log_sq_le_scale Unit).1
  have hn := IntervalProfileBounds.order_mul_log_prime_le_of_shift_data hs hF.toRationalShuktaData
  let a d (_ : Nat.Primes) (_ : Unit) := initialIndicatorProfile (d + 1) (Set.Ioc (p d) (p (d + 1)))
  have ha : ∑ d ∈ Finset.range (2 * m), a d = fun _ _ ↦ t.prefixRankDropProfile Lp := by
    funext P u
    simp [a, hsum]
  rw [← ha]
  refine (ShuktaAnalyticData.HasValuationTableEntry.joinVal hR.weight_regularity _ ?_
    (a := a) (B := fun _ ↦ B) (e := fun _ ↦ T⁻¹) ?_ ?_ hF ?_ ?_ (fun _ _ ↦ inv_le_one_of_one_le₀ (one_le_pow₀ hm)) ?_).mono ?_ ?_
  · simp
    exact hM.trans hTS
  · intro d hd
    exact IntervalProfileBounds.admissible_const_unit_profile
      (bounded_decreasing_step_profile (Finset.mem_range.mp hd) measurableSet_Ioc)
      (fun i μ ↦ (NNReal.coe_le_one.mpr (initial_indicator_profile_le_one ..)).trans hs) hs hn
  · rw [ha]
    exact IntervalProfileBounds.admissible_const_unit_profile (t.isBoundedDecreasing_truncatedLimit _ ht)
      (fun i μ ↦ (NNReal.coe_le_one.mpr (t.truncatedLimitProfile_le_one ..)).trans hs) hs hn
  · intros
    exact (le_mul_of_one_le_left (by positivity) (by linarith)).trans (hB.trans hwG)
  · simpa using hB.trans hwG
  · intro d hd
    have hd' := Finset.mem_range.mp hd
    have hpd := hβ1.trans (hβ d)
    have hp := hβ1.trans (hβ (d+1))
    rcases (hmono (Nat.le_succ d)).eq_or_lt with h | h
    · intro X _
      simp only [a, h, Set.Ioc_self, initialIndicatorProfile_empty]
      exact (w.valuation_witness_zero_profiles ω (by linarith) _ _).mono (by positivity) (by positivity)
    obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (ne_zero_of_eq_one ω.prime_weights_sum_one)
    have hYP : (Y : ℝ) ≤ P := by exact_mod_cast (R.thin P hP).1.le
    have hY := le_trans (one_le_pow₀ R.one_le_four_mul_m_sq_wd_mul_S) R.window_scale_pow_le_cutoff
    have hpc : (p (d+1) * S) ^ c ≤ (4 * (M ^ 2 * wd) * S) ^ (c + 31) := by
      refine le_trans ?_ (pow_le_pow_right₀ R.one_le_four_mul_m_sq_wd_mul_S hc')
      gcongr
      exact (hpj _).trans (hEw.trans (by nlinarith [one_le_pow₀ hm (n := 2)]))
    refine (hc w ω β S G T (p d) (p (d + 1)) Y (2 * m) _ q hR.weight_regularity
      (hR.2.2.trans (by linarith)) (by linarith) ?_ (hR.2.1.mono w (by bound))
      ?_ (by omega) hd' hpd ?_ h (hpc.trans R.window_scale_pow_le_cutoff)
      (hpc.trans R.window_scale_pow_le_total_weight) (le_trans ?_ (hq.1 P hP)) ?_).mono (by bound) le_rfl
    · unfold T
      rw [← pow_mul]
      exact mesh _ (by omega)
    · have hlog := (log_le_log (by linarith) hYP).trans (R.log_prime_le_log_bound P hP)
      rw [log_mul (by norm_num) (by linarith : (Y : ℝ) ≠ 0)]
      push_cast
      have hh : log 2 + log Y ≤ 2 * M := by linarith [log_two_lt_d9]
      grw [hh]
      nlinarith [pow_le_pow_right₀ hm (show 3 ≤ 40 by decide)]
    · refine le_trans ?_ ((pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hs hr) hc').trans
        (R.scale_grid_span_pow_le_beta.trans (hβ d)))
      gcongr
      rw [div_le_iff₀ (by linarith), mul_assoc]
      grw [hpj]
      unfold IsScaledIntegral.gridEndpoint
      rw [mul_comm g.β]
      bound
    · gcongr
    exact le_exp_of_log_le (hq.2.trans (by grw [hl, ← pow_succ']; bound))
  · simp
    nlinarith
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  grw [← hTS]
  unfold T
  field_simp
  nlinarith

-- @@R:E
namespace RegimeBounds
open ShuktaAnalysis.StepBoxUnion

section TiledAssemblyAux
variable {w : ShuktaAnalyticData L} {κ : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA tileEnd : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {β : L ≃ₐ[ℚ] L}
open ShuktaAnalysis.RegimeBounds


end TiledAssemblyAux

end RegimeBounds

open Matrix in
/-- Combines three valuation table entries into an entry for their unit-truncated pointwise sum. -/
theorem ShuktaAnalyticData.HasValuationTableEntry.min_one_add_three_entries {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a b c : σ → ℕ → ℝ → ℝ≥0} {A B C x y z : ℝ}
    (ha : w.HasValuationTableEntry ω S n (fun _ ↦ a) β q A x)
    (hb : w.HasValuationTableEntry ω S n (fun _ ↦ b) β q B y)
    (hc : w.HasValuationTableEntry ω S n (fun _ ↦ c) β q C z)
    (hf : w.ShiftData ω S n q) (hs : 2 * (Fintype.card σ : ℝ) ≤ S)
    (hq : ∀ P ∈ ω.S, ∀ α, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q α)
    (h1 : ∀ α, IsBoundedDecreasingDigitProfile n (a α) ∧ ∀ i μ, (a α i μ : ℝ) ≤ 1)
    (h2 : ∀ α, IsBoundedDecreasingDigitProfile n (b α) ∧ ∀ i μ, (b α i μ : ℝ) ≤ 1)
    (h3 : ∀ α, IsBoundedDecreasingDigitProfile n (c α) ∧ ∀ i μ, (c α i μ : ℝ) ≤ 1)
    (hG : A + B + C + 3 * S ^ 30 ≤ G) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) (he : x + y + z + 3 / S ≤ 1) :
    w.HasValuationTableEntry ω S n (fun _ α m μ ↦ min 1 (a α m μ + b α m μ + c α m μ)) β q
      (A + B + C + S ^ 31) (x + y + z + 4 / S) := by
  have hS := hreg.1.1
  have h30 : 0 < S ^ 30 := by positivity
  have h4 : 1 / S + 2 / S ≤ 4 / S := by rw [← add_div]; bound
  have hD := IntervalProfileBounds.order_mul_log_prime_le_of_shift_data (by linarith) fun _ ↦
    ShuktaAnalyticData.ShiftData.toRationalShuktaData w hf (Classical.arbitrary _)
  have hcard : (Fintype.card σ : ℝ) ≤ S := by linarith
  have ht : HasBoundedPrimeDigitProfiles ω S n (fun _ ↦ a + b + c) :=
    ⟨fun _ _ ↦ ⟨fun α ↦ ((h1 α).1.add (h2 α).1).add (h3 α).1, fun α i μ ↦ by
      simp
      linarith [(h1 α).2 i μ, (h2 α).2 i μ, (h3 α).2 i μ]⟩, hcard, hD⟩
  have hsum := joinVal (β := β) hreg Finset.univ (by simp; linarith)
    (a := fun j _ ↦ ![a,b,c] j) (fun j _ ↦
      ⟨fun _ _ ↦ ⟨fun α ↦ by fin_cases j <;> simp <;> grind,
        fun α i μ ↦ by fin_cases j <;> simp <;> grind⟩, hcard, hD⟩)
    (by simp [Fin.sum_univ_three]; exact ht) hf (B := ![A,B,C]) (e := ![x,y,z])
    (fun i _ ↦ by fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_three]; linarith)
    (fun i _ ↦ by fin_cases i <;> simpa) (fun i _ ↦ by fin_cases i <;> simpa)
  simp only [Fin.sum_univ_three, cons_val_zero, cons_val_one, head_cons, cons_val_two, tail_cons] at hsum
  simp_rw [min_comm (1 : ℝ≥0)]
  exact (shiftedProjection hreg ht hs hf (fun α P hP ↦ hq P hP α) (θ := 1)
    (by simp; linarith) (by linarith) (by grind) hsum).mono (by nlinarith) (by linarith)

-- @@R:G
open ShuktaAnalysis.StepBoxUnion ShuktaAnalysis.RegimeBounds

section TiledAssemblyAux
variable {κ : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA tileEnd : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem lower_window_cost (R : PrimeWindowRegime κ ω g Lp m h k Y ℓ S G wd)
    (E : SnappedGridWindowSpec g Lp m h ℓ wd iA tileEnd) {l q : ℕ} (hk : l ≤ κ) (hq : log q ≤ m * ℓ ^ 2)
    {t : ℝ} (ht : t ≤ 3 * (m * wd)) :
    log q * (∫ μ, lowerGridWindow g Lp m ℓ wd μ) + t * (200 * ℓ) ^ l ≤ 5 * (m * (m * wd)) * (200 * ℓ) ^ κ := by
  have hlog := R.log_bound_ge_two_hundred
  have hL : 1 ≤ 200 * ℓ := by linarith
  have hw := R.widthParam_pos
  have hm2 : 2 ≤ m := by exact_mod_cast (show (2 : ℝ) ≤ m by linarith [R.m_ge])
  grw [mul_le_mul hq (integral_primeWindowRamp_le hm2 (by linarith) hw (PrimeWindowRegime.stepCutoff_pos g Lp) E)
    (integral_nonneg fun μ ↦ (primeWindowRamp_mem_Icc_zero_one hm2 (by linarith) μ).1) (by positivity),
    ht, pow_le_pow_right₀ hL hk]
  have h : 2 * ℓ ^ 2 ≤ (200 * ℓ) ^ κ :=
    le_trans (by nlinarith) (pow_le_pow_right₀ hL (le_trans (show 2 ≤ 10 by decide) R.exponent_ge_ten))
  linarith [mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ m * (m * wd)),
    mul_le_mul_of_nonneg_right R.eight_mul_m_mul_wd_le_sq (by positivity : (0 : ℝ) ≤ (200 * ℓ) ^ κ),
    (by positivity : (0 : ℝ) ≤ m * wd * (200 * ℓ) ^ κ)]

open Finset NNReal in
omit [DecidableEq σ] in
private theorem sum_coneProfileDist_combined_le (hScaleControls : PrimeWindowRegime κ ω g Lp m h k Y ℓ S G wd)
    (hT : StepBoxUnionParams g Lp m (2 ^ h) k wd r iA tileEnd) (hE : SnappedGridWindowSpec g Lp m h ℓ wd iA tileEnd)
    (gridIndexEquiv : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) (P : Nat.Primes) :
    ∑ x : σ, Cone.submoduleDimensionGap (P : ℕ) (2 * m)
        (combinedTiledProfile m (2 ^ h) k wd (r (gridIndexEquiv x).1) (lowerGridWindow g Lp m ℓ wd)
          (stepBoxLimitData hT (gridIndexEquiv x).1 (gridIndexEquiv x).2 (gridIndexEquiv x).1.isLt) (gridIndexEquiv x).1 (gridIndexEquiv x).2)
        ((stepBoxLimitData hT (gridIndexEquiv x).1 (gridIndexEquiv x).2 (gridIndexEquiv x).1.isLt).prefixRankDropProfile (iA (gridIndexEquiv x).1)) ≤
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
  rw [← gridIndexEquiv.symm.sum_comp]
  simp [Fintype.sum_prod_type]
  refine (sum_total_tiledProfileError_le hScaleControls hT hE).trans' (sum_le_sum fun α _ ↦ sum_le_sum fun a _ ↦
    profile_error_le_sum_log_integrals _ _ (hi := max (2 * ((m : ℝ) ^ 2 * wd)) (g.β * exp (iA α * g.η))) (C := 1) g.base_scale_pos
      (isBoundedDecreasing_combinedProfile (ℓ := ℓ) hT α a).1 ((stepBoxLimitData hT α a α.isLt).isBoundedDecreasing_truncatedLimit _ le_rfl).1
      (fun d μ ↦ ⟨coe_le_one.2 (combinedTiledProfile_le_one ..), coe_le_one.2 (EquivariantLimitData.truncatedLimitProfile_le_one ..)⟩) fun d μ hx ↦ ?_)
  rcases hx with hx | hx
  · exact ⟨not_lt.1 fun hμ ↦ hx (combinedTiledProfile_eq_zero_outside hScaleControls hT hE α a d (.inl hμ.le)),
      le_max_of_le_left (not_lt.1 fun hμ ↦ hx (combinedTiledProfile_eq_zero_outside hScaleControls hT hE α a d (.inr hμ)))⟩
  · obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero hx
    have hmem := Set.mem_of_indicator_ne_zero (ite_ne_right_iff.1 hne).2
    exact ⟨(g.beta_lt_of_mem_scaleBin hmem).le, le_max_of_le_right (g.le_beta_mul_exp_of_mem_scaleBin (mem_range.1 hi) hmem)⟩

end TiledAssemblyAux

open Fintype ShuktaAnalyticData ValuationTableReindex in
/-- Combines lower, prime, and remainder table hypotheses to produce a rational digit box approximation for equivariant limit profiles. -/
theorem exists_rational_box_approx_of_hyps (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (hL : HasIntervalIndicatorEntries L) (hP : HasSingleLevelWindowEntries L) (hR : intervalMixingProfile L) : ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (β : L ≃ₐ[ℚ] L) (g : IsScaledIntegral) (Lp m h k Y : ℕ) (ℓ S G wd : ℝ) (sc : DigitApproximationScales)
      (iA tileEnd : ℕ → ℕ) (r : ℕ → ℝ) (hT : StepBoxUnionParams g Lp m (2 ^ h) k wd r iA tileEnd)
      {σ : Type} [Fintype σ] [DecidableEq σ] (gridIndexEquiv : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) (q : ℕ) [NeZero q],
      w.GaloisWindowRegime κ ω g Lp m h k Y ℓ S G wd → SnappedGridWindowSpec g Lp m h ℓ wd iA tileEnd →
      sc.ω = ω → sc.n = 2 * m → S ^ 3 ≤ sc.T → sc.τ ≤ matrixDefectLogSum S → sc.e ≤ ((m : ℝ) ^ 30)⁻¹ →
      IsAdmissibleShiftModulus κ ω m ℓ S wd (2 * m) q →
      ∀ J : ∀ x, w.HasApproximateProjectivePair sc β q
          ((stepBoxLimitData hT (gridIndexEquiv x).1 (gridIndexEquiv x).2 (gridIndexEquiv x).1.isLt).prefixRankDropProfile (iA (gridIndexEquiv x).1)),
        w.HasRationalDigitBoxApproximation J (S ^ 3) (card σ * m * (m * wd) * (200 * ℓ) ^ (κ + 3)) ((m : ℝ) ^ 2)⁻¹ := by
  obtain ⟨i, hi, H1⟩ := exists_sliced_remainder_tableEntry L hR
  obtain ⟨j, hj, H2⟩ := exists_lower_limit_tableEntry L hL
  obtain ⟨l, hl, H3⟩ := approx_bound_split_tiled_window L hP
  let κ := max i (max j l)
  refine ⟨κ, le_max_of_le_left hi, ?_⟩
  intro w ω β g Lp m h k Y ℓ S G wd sc iA tileEnd r hT σ _ _ p q _ H hE hω hn hTg hτ he hq J X hX
  subst hω
  have hk1 : i ≤ κ := le_max_left _ _
  have hk2 : j ≤ κ := by simp [κ]
  have hk3 : l ≤ κ := by simp [κ]
  have R := H.1
  have hS := R.weight_regularity.1
  have hm := R.m_ge
  have hm2 : 2 ≤ m := le_trans (by decide) hT.m_ge
  have hs := R.one_le_scaleS
  have hw := R.widthParam_pos
  have hlog := R.log_bound_ge_two_hundred
  have hL : 1 ≤ 200 * ℓ := by linarith
  have := p.nonempty
  obtain ⟨hm1, hℓm, hm3, -, hAS⟩ := basic_scale_bounds_of_regime R
  have hcard : (card σ : ℝ) = ((2 : ℝ) ^ h) ^ 2 := by simp [card_congr p, sq]
  have hcs := hcard.trans_le hAS
  have hreg := H.weight_regularity
  obtain ⟨hf, hq'⟩ := H.shift_data_of_admissible_modulus hq H.degree_mul_log_sq_le_scale σ
  obtain ⟨hG, hslack, hΛ⟩ := channel_budget_le_total_weight R
  obtain ⟨h1, h2, h3, h4, hfin⟩ := channel_error_budget_bounds R sc.entropy_drop_pos.le he
  let A : ℝ := 2 ^ h
  let B := A * m * (m * wd) * (200 * ℓ) ^ κ
  let C := A * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)
  change A * B + S ^ 31 + (A * C + S ^ 31) + (A ^ 2 * (m * wd) + S ^ 31) + 3 * S ^ 30 ≤ G at hG
  have hB : 0 ≤ A * B := by positivity
  have hC : 0 ≤ A * C := by positivity
  have hD : 0 ≤ A ^ 2 * (m * wd) := by positivity
  have h30 : 0 < S ^ 30 := by positivity
  have h31 : 0 < S ^ 31 := by positivity
  obtain ⟨rem, hr⟩ := HasValuationTableEntry.finiteProduct hreg (p.trans (Equiv.prodComm ..)) hcs
    (β := β) (B := fun _ ↦ B) (e := ((m : ℝ) ^ 30)⁻¹)
    (fun _ ↦ by positivity) (by simpa [A] using (show A * B ≤ G by linarith only [hG,hB,hC,hD,h30,h31])) (inv_le_one_of_one_le₀ (one_le_pow₀ hm1))
    (fun α a ↦ isBoundedDecreasing_dyadicSlice_rem hT α a)
    (fun _ _ _ _ ↦ NNReal.coe_le_one.mpr (linearSliceRamp_toNNReal_le_one ..)) hf
    (fun α ↦ (H1 w sc.ω β g Lp m h k Y q ℓ S G wd (r α) (H.mono hi hk1)
      (by have := hT.scale_factor_mem_Icc α α.isLt; grind)
      (admissible_shift_modulus_mono R hk1 hq)).mono
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hk1) (by positivity)) le_rfl)
  obtain ⟨low, hd⟩ := HasValuationTableEntry.finiteProduct hreg (Equiv.punitProd σ).symm hcs
    (τ := Unit) (β := β) (B := fun _ ↦ m * wd) (e := ((m : ℝ) ^ 38)⁻¹)
    (fun _ ↦ by positivity) (by simp [hcard]; exact (show A ^ 2 * (m * wd) ≤ G by linarith only [hG,hB,hC,hD,h30,h31])) (inv_le_one_of_one_le₀ (one_le_pow₀ hm1))
    (fun x _ ↦ isBoundedDecreasing_tiledLowerLimit hT (p x).1 (p x).2)
    (fun x _ d μ ↦ NNReal.coe_le_one.mpr (truncatedLimitProfile_apply_le_one _ _ d μ)) hf
    (fun x ↦ H2 w sc.ω β g Lp m h k Y q ℓ S G wd _ (H.mono hj hk2)
      (by have := hT.tiles _ (p x).1.isLt; omega)
      (by rw [step_box_limit_data_height_eq hT]
          exact initial_step_box_height_le_two_mul hT _ (p x).2.isLt)
      (admissible_shift_modulus_mono R hk2 hq))
  let f (a : Fin (2 ^ h)) := fun μ ↦ (basePoint (2 ^ h) a (lowerGridWindow g Lp m ℓ wd μ)).toNNReal
  have hmF (a) : Measurable (f a) := measurable_sliced_primeWindowRamp ..
  have hf1 (a μ) : f a μ ≤ 1 := linearSliceRamp_toNNReal_le_one ..
  have hhc : (card (Fin (2 ^ h)) : ℝ) ≤ S := by
    simpa using (le_self_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) two_ne_zero).trans hAS
  have htop := PrimeWindowRegime.stepCutoff_pos g Lp
  obtain ⟨hj', hE3⟩ := windowTopIndex_nonneg_and_exp_le (m := m) (wd := wd)
    (by linarith) htop (by linarith [R.eight_mul_stepCutoff_le_m_mul_wd])
  obtain ⟨win, hwin⟩ := HasValuationTableEntry.finiteProduct hreg
    (p.trans (Equiv.prodCongr Fin.revPerm (Equiv.refl _))) hcs (β := β)
    (s := fun _ a ↦ singleLevelDigitProfile (f a)) (B := fun _ ↦ C) (e := ((m : ℝ) ^ 30)⁻¹)
    (fun _ ↦ by positivity) (by simpa [A] using (show A * C ≤ G by linarith only [hG,hB,hC,hD,h30,h31])) (inv_le_one_of_one_le₀ (one_le_pow₀ hm1))
    (fun _ a ↦ isBoundedDecreasing_singleLevel (by omega) (hmF a) (hf1 a))
    (fun _ a ↦ singleLevelDigitProfile_coe_le_one (hf1 a)) hf
    (fun _ X hX ↦ HasCubicRadiusDigitLift.raise_order_at_node (by omega)
      (admissibleProfileFamily_singleLevel le_rfl hmF hf1 hs hhc
        (fun P hP ↦ by simp; exact (R.log_prime_le_log_bound P hP).trans (hℓm.trans ((le_self_pow₀ hm1 (by decide)).trans hm3))))
      ((H3 w sc.ω β g Lp m h k Y q ℓ S G wd 0 _ (H.mono hl hk3)
        (admissible_shift_modulus_mono R hk3 (admissible_shift_modulus_level_one R hq))
        le_rfl hj' (hE3.trans (by bound))).mono
          (mul_le_mul_of_nonneg_left (lower_window_cost R hE hk3 hq.2 hE3) (by positivity)) le_rfl X hX))
  have rev (x : Fin (2 ^ h)) : (Fin.revPerm x : ℕ) = 2 ^ h - 1 - x := by
    rw [Fin.revPerm_apply, Fin.val_rev]
    omega
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply] at win hwin
  unfold f at win hwin
  simp only [Prod.map_fst, rev] at win hwin
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_fin, Nat.cast_pow, Nat.cast_ofNat, hcard] at rem win low
  have hσ : 2 * (card σ : ℝ) ≤ S := by
    rw [hcard]
    grw [R.two_pow_channels_le, ← R.mesh_pow_le_scale, ← pow_le_pow_right₀ hm1 (show 13 ≤ 40 * κ by omega)]
    linarith only [mul_le_mul_of_nonneg_right hm (pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 12), pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 12]
  have hCombined := HasValuationTableEntry.min_one_add_three_entries hreg rem win low hf hσ
    (fun P hP _ ↦ hq' P hP) hr hwin hd hG (by positivity) (by positivity) (by positivity)
    h1 h1 h2 h3
  have hAdjustedTableEntry := hCombined.mono hslack le_rfl
  rw [← hn] at hAdjustedTableEntry
  rw [hcard]
  refine HasNearbyRationalFiltration.mono w (w.hasNearbyRationalFiltration_of_entry (sc := sc) hAdjustedTableEntry J
    (fun P _ x ↦ by rw [hn]
                    exact isBoundedDecreasing_combinedProfile hT (p x).1 (p x).2)
    (fun P x i μ ↦ combinedTiledProfile_le_one _ _ _ _ _ _ _ _ _ _ _)
    (sqrt_nonneg (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2))
    (fun P _ ↦ by
      rw [sq_sqrt (by positivity), hn]
      exact sum_coneProfileDist_combined_le R hT hE p P)
    (z := 2 * m * ℓ) (fun P hP ↦ by
      rw [hn]
      push_cast
      exact mul_le_mul_of_nonneg_left (R.log_prime_le_log_bound P hP) (by positivity))
    hτ hs (le_trans hTg sc.scale_le_size_bound) hΛ h4 (by
    have := pow_le_pow_left₀ (by norm_num) hS 2
    linarith only [hcs, hTg, mul_le_mul_of_nonneg_right this (by linarith : (0 : ℝ) ≤ S)]) (le_trans (ShiftScaleData.field_constant_le_scale w hreg) (le_trans (le_self_pow₀ hs (by decide)) hTg)) X hX) le_rfl le_rfl ?_
  rw [sq_sqrt (by positivity), hcard]
  calc sqrt _ ≤ sqrt ((((m : ℝ) ^ 2)⁻¹) ^ 2 * ((2 : ℝ) ^ h) ^ 2) := by bound
    _ = ((m : ℝ) ^ 2)⁻¹ * sqrt (((2 : ℝ) ^ h) ^ 2) := by
      rw [sqrt_mul (by positivity), sqrt_sq (by positivity)]

-- @@R:H
open Finset Nat in
private theorem sum_finProd_le {A : ℕ} {rr : ℕ → ℝ} (F : Fin A → ℕ → ℝ) (X Y : ℝ) {C : ℝ} (hC : 200 ≤ C)
    (hr : ∀ α < A, rr α ∈ Set.Icc (3 / 4 : ℝ) 2) (h : ∀ α : Fin A, ∑ a ∈ range A, F α a ≤ A * X * Y + 100 * A) :
    ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 * F (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 ≤
      (∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1) * X * Y + ((A * A : ℕ) : ℝ) * C := by
  have e : ((A * A : ℕ) : ℝ) * C = ∑ _α : Fin A, (A : ℝ) * C := by simp [mul_assoc]
  rw [sum_finProdFinEquiv_symm_eq (fun p ↦ rr p.1 * F p.1 p.2), sum_finProdFinEquiv_symm_eq (fun p ↦ rr p.1), sum_mul,
    sum_mul, e, ← sum_add_distrib]
  refine sum_le_sum fun α _ ↦ ?_
  simp [← mul_sum, Fin.sum_univ_eq_sum_range (F α) A, nsmul_eq_mul]
  have := hr α α.isLt
  linarith [mul_le_mul_of_nonneg_left (h α) (by grind : (0 : ℝ) ≤ rr α), mul_le_mul_of_nonneg_left this.2 (cast_nonneg A),
    mul_le_mul_of_nonneg_left hC (cast_nonneg (α := ℝ) A)]

open ShuktaAnalyticData in
set_option maxHeartbeats 800000 in
/-- Assembles the tiled profile approximation package HasEquivariantProfileDecomposition L from the lower, prime, and remainder hypotheses. -/
theorem tiled_profile_package_of_hyps (hL : HasIntervalIndicatorEntries L) (hP : HasSingleLevelWindowEntries L) (hR : intervalMixingProfile L) : HasEquivariantProfileDecomposition L := by
  obtain ⟨kappaSingleLevel, hTenLeKappaSingle, hIntermediateSubspaceLe⟩ := exists_snapped_grid_window_entry L hP
  obtain ⟨kappaTiledBox, hTenLeKappaTiled, hGroupedBoxOrProfile⟩ := exists_rational_box_approx_of_hyps L hL hP hR
  set K := max kappaSingleLevel kappaTiledBox
  have hκ : 10 ≤ K := by omega
  obtain ⟨c, c', hc, hScaleIntegralRegime⟩ := exists_scaled_regime_and_modulus_bounds K hκ
  have hDefectThresholdPos : 0 < (c' + 1) * K := by positivity
  have hCPrimeLeProdMax : c' ≤ (c' + 1) * K :=
    by nlinarith
  refine ⟨c, (c' + 1) * K, by omega, ?_⟩
  intro w m ℓ sc sc₁ g Lp hSecondBasisCoordinateEq hℓ hn hn₁ hω₁ hT₁ he₁ hτ₁ hG₁ hTargetScaleBound hLocY1 hUpperYLeFourLo hAnalyticScaleHyps hFieldConstBound hLogYUpper hLogBoundLeMesh hLogScalePowLe hη
    vr j₀ wd M a hCoordinateRealization htop hT
  obtain ⟨hInitialScaleCond, -, hPrimeSplitBound, -⟩ := hAnalyticScaleHyps
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hProductNonneg := pow_le_pow_right₀ hm1 hCPrimeLeProdMax
  have hSummationOrLowerBound : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_scale
  have hWeakenedScaleCond := HasAccurateScaledWindow.mono hCPrimeLeProdMax hInitialScaleCond
  have hOneLeScale := (one_le_pow₀ hSummationOrLowerBound).trans hWeakenedScaleCond.2.2.2.1
  have hOneLeBetaMulScaleT := one_le_mul_of_one_le_of_one_le hOneLeScale hSummationOrLowerBound
  have hmono : ∀ y x : ℝ, 0 ≤ x → y * (g.β * sc.T) ^ ((c' + 1) * K) ≤ x →
      y * (g.β * sc.T) ^ c' ≤ x := by
    intro y x hx hyx
    rcases le_or_gt y 0 with hy | hy
    · nlinarith [pow_nonneg (le_trans zero_le_one hOneLeBetaMulScaleT) c']
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeBetaMulScaleT hCPrimeLeProdMax) hy.le).trans hyx
  have hCPrimeLeStepM := hCPrimeLeProdMax.trans hSecondBasisCoordinateEq
  have hContEps := hη.trans (inv_anti₀ (by positivity) hProductNonneg)
  have hPowCPrimeLeRatio := hProductNonneg.trans hCoordinateRealization
  have hT' := hProductNonneg.trans hT
  obtain ⟨h, k, S, G, primePointComplexFourierKernel, hCubicGrowthBound, hτ, he, hTwoMModulusCond, hLevelOneModulusCond⟩ :=
    hScaleIntegralRegime m ℓ sc g Lp hCPrimeLeStepM hℓ hn hUpperYLeFourLo hWeakenedScaleCond hLogYUpper hLogBoundLeMesh hLogScalePowLe hContEps hPowCPrimeLeRatio htop hT'
  change PrimeWindowRegime K sc.ω g Lp m h k ⌊sc.lo⌋₊ ℓ S G wd at primePointComplexFourierKernel
  have hS1 := primePointComplexFourierKernel.one_le_scaleS
  have hSK : S ^ K ≤ sc.T ^ ((c' + 1) * K) := by
    calc S ^ K ≤ (S ^ 3) ^ K :=
          by bound
      _ ≤ ((m : ℝ) ^ c') ^ K := by bound
      _ ≤ (m : ℝ) ^ ((c' + 1) * K) := by
        rw [← pow_mul]
        bound
      _ ≤ _ := hT.trans (le_self_pow₀ hSummationOrLowerBound hDefectThresholdPos.ne')
  have hMaxKappaRegime : w.GaloisWindowRegime K sc.ω g Lp m h k ⌊sc.lo⌋₊ ℓ S G wd :=
    ⟨primePointComplexFourierKernel, HasTripleDivisorWindow.mono w (inv_anti₀ (pow_pos (by linarith) _) hSK) hPrimeSplitBound, hFieldConstBound⟩
  have hSingleLevelRegime := hMaxKappaRegime.mono hTenLeKappaSingle (le_max_left _ _)
  have hTiledBoxRegime := hMaxKappaRegime.mono hTenLeKappaTiled (le_max_right _ _)
  have hDimensionLeSixRadius := primePointComplexFourierKernel.ten_pow_six_le_cast_m
  have hComparisonInequality : 2 ≤ m := by nlinarith
  have hTransportedMembership := primePointComplexFourierKernel.widthParam_pos
  have hCastMPos : (0 : ℝ) < m := by linarith
  have hVarPos : 0 < (m : ℝ) ^ 2 * wd := by positivity
  have hStepMulWidthPos : 0 < (m : ℝ) * wd := by positivity
  have hj := PrimeWindowRegime.stepCutoff_pos g Lp
  have hTwoHundredLeEll := primePointComplexFourierKernel.log_bound_ge_two_hundred
  have hSecondaryRatePos : 2 ≤ c := by omega
  have hSmoothBumpKernelCond : IsTiledWindowKernel (1 / 20) (iteratedBumpReal (200 * ℓ) (1 / 20)) :=
    is_tiled_kernel_iter_trim_tent (by norm_num) (by norm_num) (by linarith)
  have hK : 2 * ((m : ℝ) ^ 2 * wd) ≤ g.β * exp (g.K * g.η) := by
    linarith
  obtain ⟨iA, tileEnd, hE⟩ := exists_snapped_tiled_window_approx (A := 2 ^ h) (m := m) (j₀ := g.gridEndpoint Lp)
    (M := (m : ℝ) * wd) (a := (m : ℝ) ^ 2 * wd) hSmoothBumpKernelCond g Nat.one_le_two_pow hComparisonInequality hj primePointComplexFourierKernel.eight_mul_stepCutoff_le_m_mul_wd
    primePointComplexFourierKernel.eight_mul_m_mul_wd_le_sq primePointComplexFourierKernel.beta_le_stepCutoff_div_three hK primePointComplexFourierKernel.log_step_le_one_fiftieth
  have hJoinCompatibility := primePointComplexFourierKernel.tiled_extension_data_of_exp_bounds hE.1
  set A := 2 ^ h with hCombinedConstantDef
  set rr : ℕ → ℝ := fun α ↦ g.β * exp (tileEnd α * g.η) / ((m : ℝ) ^ 2 * wd)
  simp only [M, a]
  have hpc : (200 : ℝ) ≤ ℓ ^ c := le_trans hTwoHundredLeEll (le_self_pow₀ (by linarith) (by omega))
  refine ⟨A * A, fun x ↦ rr (finProdFinEquiv.symm x).1, fun x ↦ (stepBoxLimitData hJoinCompatibility (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt), fun x ↦ iA (finProdFinEquiv.symm x).1, fun x ↦ tileEnd (finProdFinEquiv.symm x).1,
    fun x ↦ scaledDepthRatio m A wd (rr (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2, quarticTileWeight m,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · positivity
  · exact primePointComplexFourierKernel.two_pow_h_mul_self_le_S_cube.trans (hCubicGrowthBound.trans hProductNonneg)
  · have hlm : 0 < log m := by bound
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
    grind
  · intro x
    obtain ⟨-, -, h1, h2, -, -⟩ := hE.1 _ (finProdFinEquiv.symm x).1.isLt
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
    have hμ' := hμ
    obtain ⟨h1, h2⟩ := scaled_depth_ratio_bounds hJoinCompatibility (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ'
    refine ⟨h1, h2.trans (min_le_min le_rfl ?_)⟩
    have hμp := lt_of_lt_of_le hj hμ'
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hStepMulWidthPos.le (by bound)) hμp.le
  · exact fun x _ _ ↦ scaled_depth_ratio_almost_antitone hJoinCompatibility (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt
  · exact fun x _ _ ↦ mul_scaled_depth_ratio_mono hJoinCompatibility (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt
  · exact fun x _ ↦ scaled_depth_ratio_le_limit_profile hJoinCompatibility (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt
  · intro μ hμ
    have hμ' := hμ
    constructor
    · have := sum_finProd_le (fun α a ↦ -scaledDepthRatio m A wd (rr α) a (rr α * μ)) (-quarticTileWeight m) (quarticSmoothingKernel (μ / wd)) hpc
        hJoinCompatibility.scale_factor_mem_Icc fun α ↦ by
          simp only [Finset.sum_neg_distrib]
          linarith [quarticSmoothing_le_sum_stepSlice hJoinCompatibility α.isLt hμ']
      simp only [mul_neg, neg_mul, Finset.sum_neg_distrib] at this
      linarith
    · exact sum_finProd_le (fun α a ↦ (stepBoxLimitData hJoinCompatibility α a α.isLt).limitRankIntegrand (rr α * μ)) _ _ hpc
        hJoinCompatibility.scale_factor_mem_Icc fun α ↦ sum_limitSlice_le_quarticSmoothing hJoinCompatibility α.isLt hμ'
  · have := sum_finProd_le (fun α a ↦ ((stepBoxLimitData hJoinCompatibility α a α.isLt).n : ℝ)) 4 (quarticTileWeight m) hpc
      hJoinCompatibility.scale_factor_mem_Icc fun α ↦ by
        simp only [step_box_limit_data_height_eq hJoinCompatibility]
        linarith [sum_initialTileLevel_le_quarticWeight hJoinCompatibility]
    linarith
  · intro intervalAutomorphism rankDropAutomorphism commonModulus _ modulusByDepth hModulusFactorRel hLogModulusUpper hgq tileProjectivePair JB
    have hModulusLowerCPrime := hmono _ _ (Nat.cast_nonneg _) hModulusFactorRel
    have hBaseChangeRel := primePointComplexFourierKernel.one_le_four_mul_m_sq_wd_mul_S
    have hScaledEndpointOrLogPowLe := four_mul_twoHundred_ell_pow_le hTwoHundredLeEll (le_max_left kappaSingleLevel kappaTiledBox) hκ hc
    have hTwoHundredEllPowLe := four_mul_twoHundred_ell_pow_le hTwoHundredLeEll (le_max_right kappaSingleLevel kappaTiledBox) hκ hc
    constructor
    · have hPa := hIntermediateSubspaceLe w sc.ω intervalAutomorphism g Lp m h k ⌊sc.lo⌋₊ ℓ S G wd sc₁ iA tileEnd finProdFinEquiv.symm
        (fun x ↦ modulusByDepth (stepBoxLimitData hJoinCompatibility (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1) hSingleLevelRegime hE hω₁ hn₁
        (by linarith) (by linarith) (by linarith)
        (fun x ↦ (hLevelOneModulusCond _ (by exact_mod_cast hmono _ _ (by positivity) (hgq x).1)
          ((log_le_log (by positivity) (by exact_mod_cast (hgq x).2.1)).trans hLogModulusUpper)).mono (le_max_left _ _) hBaseChangeRel)
        (fun x x' hxx' ↦ by simp only [step_box_limit_data_height_eq hJoinCompatibility, hxx']) tileProjectivePair
      intro X hX
      refine HasNearbyRationalFiltration.mono (w := w) (hPa X hX) (hCubicGrowthBound.trans hProductNonneg) ?_ le_rfl
      refine add_le_add (le_of_eq (Finset.sum_congr rfl ?_)) ?_
      · intro x _
        beta_reduce
        rw [← hJoinCompatibility.top_eq _ (finProdFinEquiv.symm x).1.isLt]
        grind
      · rw [Fintype.card_fin]
        linarith [mul_le_mul_of_nonneg_left hScaledEndpointOrLogPowLe (mul_nonneg (Nat.cast_nonneg (α := ℝ) (A * A)) hVarPos.le)]
    · have hPb := hGroupedBoxOrProfile w sc.ω rankDropAutomorphism g Lp m h k ⌊sc.lo⌋₊ ℓ S G wd sc iA tileEnd rr hJoinCompatibility finProdFinEquiv.symm commonModulus hTiledBoxRegime hE
        rfl hn (hCubicGrowthBound.trans hT') hτ he ((hTwoMModulusCond commonModulus hModulusLowerCPrime hLogModulusUpper).mono (le_max_right _ _) hBaseChangeRel) JB
      intro X hX
      refine HasNearbyRationalFiltration.mono (w := w) (hPb X hX) (hCubicGrowthBound.trans hProductNonneg) ?_ le_rfl
      rw [Fintype.card_fin]
      bound

-- @@R:I
namespace ShuktaAnalyticData
variable (w : ShuktaAnalyticData L)

def transfer_shift_invariance {ν : Type} [Fintype ν] (ω : PrimeWeightDistribution) (n : ℕ) (ε e τ : ℝ) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (V : ν → DigitSampleSpace → 𝓞 L) (x : w.W.M.F) : Prop :=
  ω.HasSmallExceptionalPrimeWeight ε fun P ↦ ∀ E : ν × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n), w.IsApproximateGaloisResidueFamily P n τ E V →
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
  card_T0_le_exp : (Fintype.card FirstLabelType : ℝ) ≤ exp sc.T
  card_T1_le_exp : (Fintype.card SecondLabelType : ℝ) ≤ exp sc.T
  unitIntervalMeasure : IsLocallyUniform fun o ↦ (X o, T₀ o, T₁ o)
  U : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)
  uniform_coord_U : ∀ γ, IsLocallyUniform (U γ)
  inl_factors_through_T0 : ∀ a, IsDeterminedBy (U (.inl a)) T₀
  inr_factors_through_T1 : ∀ b, IsDeterminedBy (U (.inr b)) T₁
  coord_modulus_bounds : ∀ γ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ coordinateModuli γ ∧ (Fintype.card w.D : ℝ) * log (coordinateModuli γ) ≤ sc.T
  exists_residue_pattern_U : ∀ P ∈ sc.ω.S, ∃ E : (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n),
    w.IsApproximateGaloisResidueFamily P sc.n (sc.τ / 4) E (fun γ ↦ w.liftBasisVariable 1 (U γ))
  base_modulus_N_bounds : (coordinateModuli (.inr j) : ℝ) * sc.T ^ c ≤ N ∧ (Fintype.card w.D : ℝ) * log N ≤ sc.T

namespace SingleShearTransferDatum
variable {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {FirstLabelType SecondLabelType : Type} [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
  {N : ℕ} [NeZero N] {coordinateModuli : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (coordinateModuli γ)]
  (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli)

def V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → 𝓞 L := fun α ↦ α.elim (w.liftBasisVariable 1 shearProfileData.X) fun γ ↦ w.liftBasisVariable 1 (shearProfileData.U γ)

def b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun i m μ ↦ shearProfileData.MatchesOrbitActivity.toNNReal * shearProfileData.a i m μ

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
      log (1 + NumberField.house (u : L)) ≤ sc.T → log (1 + NumberField.house (u' : L)) ≤ sc.T →
    ∀ (V₀ V₀' : DigitSampleSpace → 𝓞 L), Loc V₀ → Loc V₀' →
      uniformEventProb (fun o ↦ V₀ o ≠ w.liftBasisVariable 1 shearProfileData.X o + u * w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j)) o) ≤ sc.τ / 4 →
      uniformEventProb (fun o ↦ V₀' o ≠ w.liftBasisVariable 1 shearProfileData.X o + u' * w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j)) o) ≤ sc.τ / 4 →
    ∀ x x' : w.W.M.F,
      w.HasCenteredDigitBoxLift sc shearProfileData.a (fun α ↦ α.elim V₀ fun γ ↦ w.liftBasisVariable 1 (shearProfileData.U γ)) x →
      w.HasCenteredDigitBoxLift sc shearProfileData.a (fun α ↦ α.elim V₀' fun γ ↦ w.liftBasisVariable 1 (shearProfileData.U γ)) x' →
      dist ((w.toPlaceEmbedding p).centeredFiltrationLift (shearProfileData.MatchesOrbitActivity.toNNReal • x)) ((w.toPlaceEmbedding p).centeredFiltrationLift (shearProfileData.MatchesOrbitActivity.toNNReal • x')) ≤ g.β / sc.T

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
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
    w.transfer_shift_invariance ω n ε (c * e) τ (fun i m μ ↦ c * a i m μ) V (c • x) := by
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
    (finsetBoxFold univ fun i ↦ c i • (J i).Y (U i.1)).slopeMoment = 0 ∧
    (∃ y, w.IsRat y (2 * (N * (R + 2))) (N * B + w.fieldConstant * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) ∧
      dist y (finsetBoxFold univ fun i ↦ c i • (J i).Y (U i.1)) ≤ 20 * N * e ∧
      w.transfer_shift_invariance ω n (N * ε + δ) (41 * N * e + δ) τ (fun i m μ ↦ c i * a i m μ) (fun α ↦ w.liftBasisVariable 1 (U α)) y) ∧
    w.transfer_shift_invariance ω n (N * ε + δ) (21 * N * e + δ) τ (fun i m μ ↦ c i * a i m μ) (fun α ↦ w.liftBasisVariable 1 (U α))
      (finsetBoxFold univ fun i ↦ c i • (J i).Y (U i.1)) := by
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
  · grind
  intro i
  simp [specialFiberDigitFiltration, seven_le_supported_prime ω P hP, ← lift_basis_variable_eq_galois_smul] at f d ⊢
  erw [assemble_prime_power_smul _ (ha i) _ (uniform_coordinate_of_joint_uniform u _),
    core_map_smul, dist_scale_cone_points]
  apply le_trans (mul_le_of_le_one_left dist_nonneg (hc i))
  solve_by_elim [uniform_coordinate_of_joint_uniform]

theorem productSpecialFiber_singleGalois_eq_box {ν : Type} [Fintype ν] (β : (L ≃ₐ[ℚ] L)) (P : Nat.Primes) (n : ℕ)
    {b : ν → ℕ → ℝ → ℝ≥0} (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (E : ν × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n))
    (hE : IsLocallyUniform fun o i ↦ E i o) :
    w.toRationalShuktaData.assembleDigitBox P n (singleAutomorphismProfile β b) E = finsetBoxFold univ fun α ↦ w.toRationalShuktaData.specialFiberDigitFiltration P n (b α) (E (α, β)) := by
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
    w.HasCenteredDigitBoxLift sc (singleAutomorphismProfile β fun α m μ ↦ c α * a α m μ) (fun α ↦ w.liftBasisVariable 1 (U α))
      (finsetBoxFold univ fun α ↦ c α • (J α).Y (U α)) := by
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
  show dist (w.reducedSubspaceHom P _) (w.toRationalShuktaData.assembleDigitBox P sc.n _ E) ≤ _
  rw [productSpecialFiber_singleGalois_eq_box _ β P sc.n (by solve_by_elim [const_mul_of_profile_bound]) E u]
  grw (transparency := default) [dist_triangle, g, dist_finset_box_fold_le_sum,
    sum_le_card_nsmul, nsmul_le_nsmul_left he.le hN]
  · grind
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
