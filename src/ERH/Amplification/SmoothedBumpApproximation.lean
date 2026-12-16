module

public import ERH.Amplification.GaloisThetaWitnesses
public import ERH.Amplification.PrimeWindowApproximation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ERH.NumberFieldTransfer.LocalShearIsometries

/-! Lifts theta indicators through square-root modulus shear amplification and uses a three-node degree estimate to prove the approximation bound for a rescaled smoothed bump. -/

section
section
@[expose] public section

open MeasureTheory
open Real Finset
open NNReal (coe_le_coe coe_mul coe_one coe_ofNat coe_nonneg coe_eq_zero)
open Nat (Primes)
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

open ShuktaAnalysis.ShuktaAnalyticData (multi_channel_digit_unit)
open PrimeWeightDistribution.HasSmallExceptionalPrimeWeight (mono exceptional_bound_of_comparison exists_le_weighted_average)

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem supportedPrime (ω : PrimeWeightDistribution) : ω.S.Nonempty :=
  nonempty_of_sum_ne_zero (by rw [ω.prime_weights_sum_one]
                              norm_num)

theorem ShuktaAnalyticData.IsApproximateUniformResidueFamily.reducedSubspaceHom {w : ShuktaAnalyticData L} {P : Primes} {j n : ℕ} (hjn : j ≤ n) {t : ℝ}
    {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} {V : σ → DigitSampleSpace → 𝓞 L} (h : w.IsApproximateUniformResidueFamily P n t E V) :
    w.IsApproximateUniformResidueFamily P j t (fun α o ↦ DigitFiltrations.reducedSubspaceHom (P : ℕ) j (E α o)) V := by
  refine ⟨lower_truncation_uniform hjn h.1, fun α ↦ le_trans ?_ (h.2 α)⟩
  refine measureReal_mono fun o hA hB ↦ hA ?_
  show DigitFiltrations.reducedSubspaceHom (P : ℕ) j (E α o) = w.readIndexedCoordinate P j (V α o)
  rw [hB, DigitFiltrations.reducedSubspaceHom, ZMod.natCast_val]
  by_cases hP : P ∈ w.CoordinateSubspace
  · rw [← w.cast_prime_power_residue hP hjn, ZMod.castHom_apply]
  · simp [ShuktaAnalyticData.readIndexedCoordinate, hP]

/-- Extending a profile by zero on a new index summand preserves its approximation bounds. -/
theorem ShuktaAnalyticData.HasCubicRadiusDigitLift.extend_by_zero_right {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : HasBoundedPrimeDigitProfiles ω S n a) {V : σ → DigitSampleSpace → 𝓞 L} {B e : ℝ}
    (h : w.HasCubicRadiusDigitLift ω S n a V B e) {σ' : Type} [Fintype σ'] [DecidableEq σ'] (V' : σ' → DigitSampleSpace → 𝓞 L) :
    w.HasCubicRadiusDigitLift ω S n (fun P => Sum.elim (a P) 0) (Sum.elim V V') B e := by
  obtain ⟨y, f, hy, hf0, hsum, hf⟩ := h
  refine ⟨y, f, hy, hf0, hsum, fun P hP E hE ↦ ?_⟩
  have h7 := ω.seven_le_supported_prime P hP
  rw [w.toRationalShuktaData.assemble_digit_box_sum_index P h7 (by
    rintro (α | β)
    · exact (hst.1 P hP).1 α
    · exact bounded_decreasing_digit_profile_zero n) hE.1]
  erw [w.toRationalShuktaData.multidigit_assembly_zero_profile P h7 (uniform_family_comp_injective Sum.inr_injective hE.1), box_zero_right]
  exact hf P hP (fun α ↦ E (Sum.inl α)) ⟨uniform_family_comp_injective Sum.inl_injective hE.1, fun α ↦ hE.2 (Sum.inl α)⟩

/-- Changing the digit profiles by a uniformly bounded squared error increases the approximation error by at most its square root. -/
theorem ShuktaAnalyticData.HasCubicRadiusDigitLift.of_profile_error_le_sq {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : HasBoundedPrimeDigitProfiles ω S n a) (hb : HasBoundedPrimeDigitProfiles ω S n b) {r : ℝ} (hr : 0 ≤ r)
    (hab : ∀ P ∈ ω.S, ∑ α, Cone.submoduleDimensionGap (P : ℕ) n (a P α) (b P α) ≤ r ^ 2) {V : σ → DigitSampleSpace → 𝓞 L} {B e : ℝ}
    (h : w.HasCubicRadiusDigitLift ω S n a V B e) : w.HasCubicRadiusDigitLift ω S n b V B (e + r) := by
  obtain ⟨y, f, hy, hf0, hsum, hf⟩ := h
  refine ⟨y, fun P ↦ f P + r, hy, fun P ↦ add_nonneg (hf0 P) hr, ?_, fun P hP E hE ↦ ?_⟩
  · simp [mul_add, sum_add_distrib, ← sum_mul, ω.prime_weights_sum_one]
    linarith
  · exact (dist_triangle _ _ _).trans (add_le_add (hf P hP E hE)
      (le_of_sq_le_sq ((w.toRationalShuktaData.dist_sq_digit_box_eq_sum P (ω.seven_le_supported_prime P hP) (ha.1 P hP).1 (hb.1 P hP).1 hE.1).trans_le (hab P hP)) hr))

theorem ShuktaAnalyticData.HasCubicRadiusDigitLift.raise_order_at_node {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {j n : ℕ} (hjn : j ≤ n)
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : HasBoundedPrimeDigitProfiles ω S j a) {V : σ → DigitSampleSpace → 𝓞 L} {B e : ℝ}
    (h : w.HasCubicRadiusDigitLift ω S j a V B e) : w.HasCubicRadiusDigitLift ω S n a V B e := by
  obtain ⟨y, f, hy, hf0, hsum, hf⟩ := h
  refine ⟨y, f, hy, hf0, hsum, fun P hP E hE ↦ ?_⟩
  rw [w.toRationalShuktaData.digit_filtration_eq_reduce_order P hjn (hst.1 P hP).1 hE.1]
  exact hf P hP _ (hE.reducedSubspaceHom hjn)

private theorem supported {ω : PrimeWeightDistribution} {Q : Primes → Prop} {δ : ℝ}
    (hp : 0 ≤ δ) (h : ∀ P ∈ ω.S, Q P) : ω.HasSmallExceptionalPrimeWeight δ Q :=
  by simp_all [PrimeWeightDistribution.HasSmallExceptionalPrimeWeight]

private theorem ShuktaAnalyticData.IsApproximateUniformResidueFamily.relax {w : ShuktaAnalyticData L}
    {P : Primes} {n : ℕ} {S : ℝ} {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)}
    {V : σ → DigitSampleSpace → 𝓞 L} (h : w.IsApproximateUniformResidueFamily P n (matrixDefectLogSum S) E V) :
    w.IsApproximateUniformResidueFamily P n (4 * matrixDefectLogSum S) E V :=
  ⟨h.1, fun i ↦ (h.2 i).trans (le_mul_of_one_le_left ((DigitProbabilityLemmas.uniform_event_prob_nonneg _).trans (h.2 i)) (by norm_num))⟩

theorem ShuktaAnalyticData.HasCubicRadiusDigitLift.lower_order {w : ShuktaAnalyticData L} {ω S G} (hreg : w.ShiftScaleData ω S G) {j n : ℕ} (hjn : j ≤ n)
    {a : Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → DigitSampleSpace → 𝓞 L} (ht : w.IsRegularShiftedSystem ω S n a V) (hst : HasBoundedPrimeDigitProfiles ω S j a)
    {B e} (he : e ≤ S + 1) (h : w.HasCubicRadiusDigitLift ω S n a V B e) : w.HasCubicRadiusDigitLift ω S j a V B (e + 1 / S) := by
  obtain ⟨y, f, hy, hf, hsum, hd⟩ := h
  have hS := hreg.1.1
  choose! E hE using fun P hP ↦ (ht.2.2 P hP).2.2.2
  let D := fun (P : Primes) α o ↦ DigitFiltrations.reducedSubspaceHom (P : ℕ) j (E P α o)
  have hD :=
    fun P hP ↦ (hE P hP).reducedSubspaceHom hjn
  refine w.valuation_witness_of_approx_reductions hreg ⟨ht.1, ht.2.1, fun P hP ↦ ⟨(hst.1 P hP).1, (hst.1 P hP).2, hst.2.2 P hP, D P, hD P hP⟩⟩ hy (pow_le_pow_right₀ (by linarith) (by decide))
    D (fun P hP ↦ (hD P hP).relax) hf he hsum (supported (by positivity) fun P hP ↦ ?_)
  rw [← w.toRationalShuktaData.digit_filtration_eq_reduce_order P hjn (hst.1 P hP).1 (hE P hP).1]
  exact (hd P hP _ (hE P hP)).trans (le_add_of_nonneg_right (sq_nonneg _))

open ShuktaAnalysis.IntervalProfileBounds

theorem shift_data_of_order_le (w : ShuktaAnalyticData L) {ω S} {j n q : ℕ} (hjn : j ≤ n)
    (hq : w.ShiftData ω S n (fun _ : Unit ↦ q)) : w.ShiftData ω S j (fun _ : Unit ↦ q) :=
  fun α ↦ ⟨(hq α).1, fun P hP ↦ le_trans (by gcongr
                                             exact_mod_cast P.2.one_lt.le) ((hq α).2 P hP)⟩

private abbrev thetaCount (j : ℕ) := (4 * j + 2) ^ 3

private abbrev thetaProfile (j : ℕ) (e t lam : ℝ) :=
  geometricIteration (coordinateRenaming.valuationFiltrationPairingSum t lam) e (thetaCount j)

open coordinateRenaming in
set_option maxHeartbeats 800000 in
/-- Three theta profile entries combine through clipping and addition to give an interval indicator entry with controlled degree and error. -/
private theorem ShuktaAnalyticData.indicator_entry_of_three_theta_entries (w : ShuktaAnalyticData L) {ω S G} (hreg : w.ShiftScaleData ω S G) {n n' j}
    (hj : 1 ≤ j) (hjn : j ≤ n) (hjn' : j ≤ n') {lo hi de e : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de)
    (hdeMax : de ≤ 1 / 10) (hscaled : 20 / de * thetaCount j / 4 ≤ S) (he : 0 ≤ e)
    (heSmall : e ≤ de / (50 * thetaCount j)) {stepH scaleH stepU scaleU stepL scaleL}
    (hH : 0 < stepH ∧ stepH ≤ lo ∧ 8 * (thetaCount j : ℝ) * hi ≤ scaleH) (hU : 0 < stepU ∧ stepU ≤ lo ∧ scaleU = 2 * hi)
    (hL : 0 < stepL ∧ stepL < scaleL ∧ 2 * lo * (1 / stepL - 1 / scaleL) = 1 ∧ 8 * hi ≤ scaleL)
    (hz : ∀ {t lam}, 0 < t → t ≤ lam → ∀ i, n' ≤ i → ∀ μ,
      thetaProfile j e t lam i μ = 0)
    {β} {qLarge qBase q : ℕ} [NeZero qLarge] [NeZero qBase] [NeZero q] (hqLarge : w.ShiftData ω S n' (fun _ : Unit ↦ qLarge))
    (hqBase : w.ShiftData ω S n' (fun _ : Unit ↦ qBase)) (hq : w.ShiftData ω S n (fun _ : Unit ↦ q)) (hlargeGap : (qBase : ℝ) * ⌈S⌉₊ ^ 40 ≤ qLarge)
    (htargetGap : q * S ^ 20 ≤ qBase) (hprimePowers : ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * S ^ 20 ≤ qBase)
    {B err} (hB : 0 ≤ B) (hAvailableDegreeBudget : (4 + 40 / de) * B + 40 * S ^ 30 ≤ G) (herr : 0 ≤ err)
    (hCombinedErrorBound : (4 + 40 / de) * err + 40 / S ≤ 1)
    (heightEntry : w.HasValuationTableEntry ω S n' (fun _ (_ : Unit) ↦ thetaProfile j e stepH scaleH) β (fun _ : Unit ↦ qLarge) B err)
    (upperEntry : w.HasValuationTableEntry ω S n' (fun _ (_ : Unit) ↦ thetaProfile j e stepU scaleU) β (fun _ : Unit ↦ qLarge) B err)
    (lowerEntry : w.HasValuationTableEntry ω S n' (fun _ (_ : Unit) ↦ thetaProfile j e stepL scaleL) β (fun _ : Unit ↦ qLarge) B err) :
    w.HasValuationTableEntry ω S n (fun _ (_ : Unit) ↦ initialIndicatorProfile j (Set.Ioc lo hi)) β (fun _ : Unit ↦ q)
      ((4 + 40 / de) * B + 40 * S ^ 30) ((4 + 40 / de) * err + 40 / S + sqrt (3 * j * de)) := by
  have hHundredLeS := hreg.1.1
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have hN1 : (4 : ℝ) ≤ thetaCount j := by exact_mod_cast (by omega : 4 ≤ 4 * j + 2).trans (Nat.le_self_pow (by norm_num) _)
  have theta := fun {t lam} (ht : 0 < t) (hl : t ≤ lam) ↦
    have h := pairing_sum_le_one_of_step_le_lambda ht hl
    And.intro (bounded_theta_profile_of_vanish (measurable_valuation_pairing_sum _ _) h he (hz ht hl))
      (theta_iterate_le_count_div_four h he (thetaCount j))
  obtain ⟨height, hHf⟩ := theta hH.1 (by nlinarith [hH.2.1, hH.2.2] : stepH ≤ scaleH)
  obtain ⟨sU, hu⟩ := theta hU.1 (by linarith : stepU ≤ scaleU)
  obtain ⟨lower, hl⟩ := theta hL.1 hL.2.1.le
  have adm := fun {a} (ha : IsBoundedDecreasingDigitProfile n' a) h ↦
    admissible_const_unit_profile ha h hS1 (order_mul_log_prime_le_of_shift_data hS1 hqLarge.toRationalShuktaData)
  have hscaledCount := (mul_div_assoc _ _ _).symm.trans_le hscaled
  have hcount : thetaCount j ≤ S := by
    linarith [(mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ hde]
                                              linarith : (4 : ℝ) ≤ 20 / de) (by positivity)).trans hscaledCount]
  have hquarter : thetaCount j / 4 ≤ S := by linarith
  have hfactor := (le_mul_of_one_le_right (by positivity) (by linarith)).trans hscaledCount
  have hS20 : 1 ≤ S ^ 20 := one_le_pow₀ hS1
  let mid := qBase * ⌈S⌉₊ ^ 20
  have hceil := pow_le_pow_left₀ hS0.le (Nat.le_ceil S) 20
  have hmidGap : mid * S ^ 20 ≤ qLarge := by
    unfold mid
    push_cast
    linarith [mul_le_mul_of_nonneg_left hceil (by positivity : (0 : ℝ) ≤ qBase * ⌈S⌉₊ ^ 20)]
  have hbaseGap : qBase * S ^ 20 ≤ mid := by unfold mid
                                             push_cast
                                             gcongr
  have hmid : 0 < mid := Nat.mul_pos (NeZero.pos _) (pow_pos (Nat.ceil_pos.mpr hS0) _)
  have : NeZero mid := ⟨hmid.ne'⟩
  have hlarge := (le_mul_of_one_le_right (by positivity) hS20).trans hmidGap
  have hmidShift : w.ShiftData ω S n' (fun _ : Unit ↦ mid) := fun u ↦
    ⟨(mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr hmid) hlarge) (by positivity)).trans (hqLarge u).1,
      fun P hP ↦ ((hqBase u).2 P hP).trans ((le_mul_of_one_le_right (by positivity) hS20).trans hbaseGap)⟩
  have hcostNonneg : 0 ≤ 40 / de * B := by positivity
  have herrNonneg : 0 ≤ 40 / de * err := by positivity
  have hScalePowThirtyBound : 0 < S ^ 30 := by positivity
  have hDegreeAdjustedInvPowLe : 0 < 1 / S := by positivity
  have hFortyDivScale : 40 / S = 40 * (1 / S) := by ring
  have hDoubleScaleEstimate : 2 / S = 2 * (1 / S) := by ring
  have hB1 : B ≤ G := by linarith
  have he1 : err ≤ 1 := by linarith
  have hunit : 2 * Fintype.card Unit ≤ S := by simp
                                               linarith
  have excess := height.sub_threshold
    (AdjacentProfileAveraging.geometricIteration 1 0 (thetaCount j) j).toNNReal
  have hmidProj : ∀ _ : Unit, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * S ^ 40 ≤ mid := fun _ P hP ↦ by
    unfold mid
    push_cast
    linarith [mul_le_mul (hprimePowers P hP) hceil (by positivity) (by positivity)]
  have scaledHeight := excess.const_mul_of_profile_bound 4
  have hScaledHeight := adm scaledHeight (fun i μ ↦ (coe_le_coe.2 (mul_le_mul_of_nonneg_left tsub_le_self zero_le)).trans
    (by push_cast
        grind))
  have h2 : w.HasValuationTableEntry ω S n' _ β _ (4 * (B + 2 * S ^ 30)) (4 * (err + 2 / S) + 1 / S) :=
    (heightEntry.restrictToDigitInterval hreg (adm height fun i μ ↦ (hHf i μ).trans hquarter) hunit hqLarge hmidShift (fun _ ↦ hmidGap)
        (by rw [coe_toNNReal _ (AdjacentProfileAveraging.theta_iterate_nonneg _ _ _ _)];
            exact (AdjacentProfileAveraging.theta_iterate_le_count_div_four le_rfl le_rfl _ _).trans hquarter) hB1 he1).smul
      hreg (adm excess fun i μ ↦ (coe_le_coe.2 tsub_le_self).trans ((hHf i μ).trans hquarter)) (c := 4) (by norm_num
                                                                                                            linarith) hScaledHeight hmidShift (by linarith) (by linarith)
      (by push_cast
          linarith)
  have hm : ∀ x : ℝ≥0, (min x 1 : ℝ≥0) ≤ S := by simp_all
  have capH := scaledHeight.min_threshold 1
  have hres : ((20 / de).toNNReal : ℝ) = 20 / de := coe_toNNReal _ (by positivity)
  have hHalfSideError : 20 / de * err = 40 / de * err / 2 := by ring
  have hHalfSideDegree : 20 / de * B = 40 / de * B / 2 := by ring
  -- Both sides of the window use the same rescaling, cap and projection.
  have cap := fun {a} (ha : IsBoundedDecreasingDigitProfile n' a)
      (hbound : ∀ i μ, (a i μ : ℝ) ≤ thetaCount j / 4)
      (h : w.HasValuationTableEntry ω S n' (fun _ (_ : Unit) ↦ a) β (fun _ ↦ qLarge) B err) ↦
    have scaled := ha.const_mul_of_profile_bound (20 / de).toNNReal
    have As := adm scaled (fun i μ ↦ by
      push_cast
      rw [hres]
      exact (mul_le_mul_of_nonneg_left (hbound i μ) (by positivity)).trans hscaledCount)
    have H : w.HasValuationTableEntry ω S n' ((20 / de).toNNReal • (fun _ (_ : Unit) ↦ a)) β (fun _ ↦ qLarge)
        (20 / de * B) (20 / de * err + 1 / S) := by
      simpa only [hres] using h.smul hreg (adm ha fun i μ ↦ (hbound i μ).trans hquarter) (c := (20 / de).toNNReal) (by simp_all)
        As hqLarge hB1 he1 (by grind)
    have capped := scaled.min_threshold 1
    have Ac := by bound
    And.intro capped (And.intro Ac ((H.shiftedProjection hreg As hunit hqLarge (fun u P hP ↦ (hmidProj u P hP).trans hlarge) (θ := 1)
      (by simp_all) (by linarith) (by linarith)).exists_three_step_width_amplification hreg Ac hunit hqLarge hmidShift
      (fun _ ↦ hmidGap) (by linarith) (by linarith)))
  obtain ⟨capU, hCapU, capEntryU⟩ :=
    cap sU hu upperEntry
  obtain ⟨capL, hCapL, capEntryL⟩ :=
    cap lower hl lowerEntry
  have pairProfile := bounded_decreasing_digit_profile_add capH capU
  have hPair := adm pairProfile (fun i μ ↦
    (coe_le_coe.2 (add_le_add (min_le_right _ _) (min_le_right _ _))).trans (by norm_num
                                                                                linarith))
  have hTripleSumProfile := bounded_decreasing_digit_profile_add pairProfile capL
  have hTriple := adm hTripleSumProfile (fun i μ ↦
    (coe_le_coe.2 (add_le_add (add_le_add (min_le_right _ _) (min_le_right _ _)) (min_le_right _ _))).trans (by norm_num
                                                                                                                linarith))
  have sumEntry := ((h2.shiftedProjection hreg hScaledHeight hunit hmidShift hmidProj (θ := 1) (by simpa) (by linarith) (by linarith)).add hreg (adm capH fun i μ ↦ hm _) hCapU hPair hmidShift (by linarith) (by linarith) (by linarith)
      (by linarith) capEntryU).add hreg hPair hCapL hTriple hmidShift (by linarith) (by linarith) (by linarith)
      (by linarith) capEntryL
  -- Subtracting two from the three clipped profiles recovers the window.
  have hb_eq : ∀ i μ,
      (((min (4 * (thetaProfile j e stepH scaleH i μ - (AdjacentProfileAveraging.geometricIteration 1 0 (thetaCount j) j).toNNReal)) 1
         + min ((20 / de).toNNReal * thetaProfile j e stepU scaleU i μ) 1
         + min ((20 / de).toNNReal * thetaProfile j e stepL scaleL i μ) 1 - 2) : ℝ≥0) : ℝ) =
      thetaWindowProfile j de e stepH scaleH stepU scaleU stepL scaleL i μ := fun i μ ↦ by
    rw [theta_window_eq_pos_part_form j hde he]
    simp only [NNReal.coe_sub_def, NNReal.coe_add, NNReal.coe_min, coe_mul, coe_one, coe_ofNat, hres, thetaProfile, geometricIteration, coe_toNNReal _ (AdjacentProfileAveraging.theta_iterate_nonneg _ _ _ _)]
  obtain ⟨hp1, -, -, hintegral⟩ := theta_window_indicator_approx j hlo hlh hde hdeMax he heSmall hH hU hL
  have hle := fun i μ ↦ (hb_eq i μ).trans_le (hp1 i μ).2
  have windowLeOne := fun i μ ↦ (hle i μ).trans (c := 1) (by unfold unitPaddedProduct
                                                             bound)
  have window := hTripleSumProfile.sub_threshold 2
  have shortProfile : IsBoundedDecreasingDigitProfile j _ := ⟨window.1, window.2.1, window.2.2.1, fun i hi ↦ funext fun μ ↦
    coe_eq_zero.mp (le_antisymm ((hle i μ).trans_eq (ite_eq_right (not_and_of_not_left _ (by omega)))) (coe_nonneg _))⟩
  have hlogShort := order_mul_log_prime_le_of_shift_data hS1 (shift_data_of_order_le w hjn hq).toRationalShuktaData
  have hshort := admissible_const_unit_profile shortProfile (fun i μ ↦ (windowLeOne i μ).trans hS1) hS1 hlogShort
  have nodeBound : w.HasValuationTableEntry ω S j _ β _ _ _ := fun X hX ↦
    (sumEntry.restrictToDigitInterval hreg hTriple hunit hmidShift hqBase (fun _ ↦ hbaseGap) (θ := 2) (by norm_num
                                                                                                          linarith)
      (by linarith) (by linarith) X hX).lower_order hreg hjn' (split_mismatch_prob_le_ratio w (β := β) hS1 hreg.2.1 (adm window fun i μ ↦ (windowLeOne i μ).trans hS1) hqBase hX) hshort (by linarith)
  have hind := bounded_initial_indicator_ioc j lo hi
  have hIndicatorLeOne := fun i μ ↦ coe_le_coe.mpr (initial_indicator_profile_le_one j (Set.Ioc lo hi) i μ)
  have hindAdm := admissible_const_unit_profile hind (fun i μ ↦ (hIndicatorLeOne i μ).trans hS1) hS1 hlogShort
  intro X hX
  have indicatorLift := (nodeBound.exists_three_step_width_amplification hreg hshort hunit
    (shift_data_of_order_le w hjn' hqBase) (shift_data_of_order_le w hjn hq) (fun _ ↦ htargetGap) (by linarith)
      (by linarith) X hX).of_profile_error_le_sq hshort hindAdm (sqrt_nonneg (3 * j * de)) (fun P _ ↦ by
    rw [sq_sqrt (by positivity), Fintype.sum_unique]
    refine (profile_error_le_sum_log_integrals (P : ℕ) j hlo (hi := hi) (C := 1) shortProfile.1 hind.1
      (fun i μ ↦ ⟨windowLeOne i μ, hIndicatorLeOne i μ⟩) (fun i μ h ↦ ?_)).trans (le_trans (le_of_eq ?_) hintegral)
    · rcases h with h | h
      · by_contra hmem
        exact h (coe_eq_zero.mp (le_antisymm ((hle i μ).trans_eq
          (ite_eq_right fun h' ↦ hmem (Set.Ioo_subset_Icc_self h'.2))) (coe_nonneg _)))
      · by_contra hmem
        have : μ ∉ Set.Ioc lo hi := fun h' ↦ hmem (Set.Ioc_subset_Icc_self h')
        exact h (by unfold initialIndicatorProfile
                    split_ifs <;> simp [this])
    · refine Finset.sum_congr rfl fun i hi' ↦ ?_
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [(Set.countable_singleton hi).ae_notMem volume] with μ hmem _
      have hij := Finset.mem_range.mp hi'
      have hindicator : (initialIndicatorProfile j (Set.Ioc lo hi) i μ : ℝ) = unitPaddedProduct j lo hi i μ := by
        unfold initialIndicatorProfile unitPaddedProduct
        rw [ite_eq_left hij]
        by_cases h : μ ∈ Set.Ioo lo hi
        · simp [Set.Ioo_subset_Ioc_self h, hij, h]
        · have : μ ∉ Set.Ioc lo hi := fun h2 ↦ h ⟨h2.1, lt_of_le_of_ne h2.2 hmem⟩
          simp [this, h]
      simp [hb_eq, hindicator])
  exact (indicatorLift.raise_order_at_node hjn hindAdm).mono (by linarith) (by linarith)

open ShuktaAnalysis.IndicatorScaleEstimates

/-- Uniform valuation table entries for theta iterates yield uniform entries for initial digit indicators on half-open intervals. -/
theorem indicator_entries_of_theta_entries (h : intervalMixingProfile L) : HasIntervalIndicatorEntries L := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨C, hC⟩ : ∃ C, 3000 * (c + 1) ^ 2 + 60000 ≤ C := by bound
  refine ⟨C, ?_⟩
  intro w ω β S G T lo hi Y n j q _ hreg hfield hT hTS hwindowSupport hdepth hj hjn hlo hX hlh hY hweight hq hqExp
  have hC1 : 1 ≤ C := by omega
  have hcC : c ≤ C := by nlinarith
  have hS : 100 ≤ S := hreg.1.1
  have hloPos : 0 < lo := by linarith
  have hhi : 1 ≤ hi := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hDimScaledLogBound (r : ℕ) (hr : log r ≤ T ^ 12) : Fintype.card w.D * log r ≤ T ^ 24 := by
    rw [show T ^ 24 = T ^ 12 * T ^ 12 by ring]
    exact mul_le_mul ((w.card_basis_index_le_field_constant.trans hfield).trans (le_self_pow₀ hT1 (by decide))) hr
      (log_natCast_nonneg _) (by positivity)
  obtain ⟨hCT, hnT, hlog2Y, hHundredLeY, hLogHiLeT⟩ := indicator_parameters_of_modulus_bounds hC1 hS hhi (hj.trans hjn) hdepth hY hq hqExp
  have hjT : j ≤ T := le_trans (by exact_mod_cast hjn) hnT
  obtain ⟨haux100, hauxGrowth, hlogGrowth, hauxUpper, haux, hScale, hlogAux, h12⟩ := indicator_auxiliary_scale_bounds hC hT hCT hTS hhi hLogHiLeT hS
  have hregAux : w.ShiftScaleData ω (T ^ 24) ((hi * (T ^ 24) ^ (c + 20)) ^ 3) :=
    ⟨⟨haux100, hauxGrowth, hlogGrowth, hauxUpper.trans hweight⟩, hreg.2.1, (pow_le_pow_left₀ (by linarith [w.uniform_field_degree_estimates.hundred]) hfield _).trans (pow_le_pow_right₀ hT1 (by decide))⟩
  obtain ⟨hiter5, hB2, horder10, hjn', hscaled, heSmall⟩ := theta_window_iteration_parameters hT hjT
  let N := (4 * j + 2) ^ 3
  let B := ⌈300 * N * T ^ 3⌉₊
  let n' := 2 * B + 5
  have hN1 : (1 : ℝ) ≤ N := by bound
  have hsq : sqrt (T ^ 24) = T ^ 12 := by
    rw [show T ^ 24 = (T ^ 12) ^ 2 by ring, sqrt_sq (by positivity)]
  have horder : n' ≤ sqrt (T ^ 24) := hsq ▸ horder10.trans (pow_le_pow_right₀ hT1 (by norm_num))
  have hiter : N ≤ sqrt (T ^ 24) := hsq ▸ hiter5.trans (pow_le_pow_right₀ hT1 (by norm_num))
  have hP : ∀ P ∈ ω.S, (P : ℝ) ≤ 2 * Y ∧ (P : ℝ) ^ n ≤ 3 * Y ^ n := fun P hP ↦
    prime_pow_le_of_relative_width (hj.trans hjn) (by positivity) (by positivity) (by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact (hnT.trans ((le_self_pow₀ hT1 (by omega)).trans hTS)).trans
        (le_self_pow₀ (by linarith) (by omega))) (by positivity) (hwindowSupport.1 P hP).2
  let s := ⌈T ^ 24⌉₊
  have hs0 : 0 < s := by positivity
  have hTPowerLeCeil : T ^ 24 ≤ s := Nat.le_ceil _
  let qBase := max q (8 * (2 * Y) ^ n') * s ^ 20
  let qLarge := qBase * s ^ 40
  have hq0 := NeZero.pos q
  have hbasePos : 0 < qBase := by unfold qBase
                                  positivity
  have : NeZero qBase := ⟨hbasePos.ne'⟩
  have : NeZero qLarge := ⟨by unfold qLarge
                              positivity⟩
  have hcastBase : qBase = max (q : ℝ) (8 * (2 * Y) ^ n') * s ^ 20 := by
    unfold qBase
    push_cast
    rfl
  have hcastLarge : (qLarge : ℝ) = qBase * s ^ 40 := by unfold qLarge
                                                        push_cast
                                                        rfl
  have hlogLarge := log_enlarged_modulus_le_pow_twelve hT hqExp (by linarith) hlog2Y horder10
  have hbaseLarge : (qBase : ℝ) ≤ qLarge := by
    rw [hcastLarge]
    bound
  have hprimePowers : ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * (T ^ 24) ^ 20 ≤ qBase := by
    intro P hP'
    rw [hcastBase]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hP P hP').1 n')
      (by norm_num)).trans (le_max_right _ _)) (by gcongr) (by positivity) (by positivity)
  have hshift : w.ShiftData ω (T ^ 24) n (fun _ : Unit ↦ q) := fun _ ↦
    ⟨hDimScaledLogBound q (((log_le_iff_le_exp (Nat.cast_pos.mpr hq0)).mpr hqExp).trans
        (le_self_pow₀ hT1 (by decide))), fun P hP' ↦ calc
      4 * (P : ℝ) ^ n * (T ^ 24) ^ 20 ≤ 4 * (3 * Y ^ n) * (T ^ 24) ^ 20 := by
            gcongr
            exact (hP P hP').2
        _ = Y ^ n * (12 * (T ^ 24) ^ 20) := by ring
        _ ≤ Y ^ n * (hi * S) ^ C := by gcongr
        _ ≤ q := hq⟩
  have hshiftBase : w.ShiftData ω (T ^ 24) n' (fun _ : Unit ↦ qBase) := fun _ ↦
    ⟨hDimScaledLogBound qBase
      ((log_le_log (by exact_mod_cast hbasePos) hbaseLarge).trans hlogLarge), fun P hP' ↦ le_trans (by gcongr
                                                                                                       norm_num) (hprimePowers P hP')⟩
  have hshiftLarge : w.ShiftData ω (T ^ 24) n' (fun _ : Unit ↦ qLarge) := fun _ ↦
    ⟨hDimScaledLogBound qLarge hlogLarge, fun P hP' ↦ ((hshiftBase ()).2 P hP').trans hbaseLarge⟩
  have hT2 : T ≤ T ^ 2 := by bound
  have hlogY := (log_le_log (by positivity)
    (show (Y : ℝ) ≤ 2 * Y by linarith)).trans (hlog2Y.trans hT2)
  have hL2 : 2 ≤ T ^ 2 := by linarith
  have haux1 : 1 ≤ (T ^ 24) ^ c := by bound
  have one (lam : ℝ) (k : ℕ) (hl : 0 < lam) (hCastLower : (T ^ 24) ^ c ≤ k)
      (hk : k ≤ 40 * (hi / lo) * (T ^ 24) ^ (c + 1))
      (hstep : lo / (4 * (T ^ 24) ^ c) ≤ lam / k) (hsize : lam ≤ 66 * hi * (T ^ 24) ^ (c + 1)) :
      w.HasValuationTableEntry ω (T ^ 24) n' (fun _ (_ : Unit) ↦ thetaProfile j (1 / (2 * (B : ℝ))) (lam / k) lam)
        β (fun _ : Unit ↦ qLarge) (N * (hi * (T ^ 24) ^ (c + 2)) * T ^ 12 * (T ^ 2) ^ c) (10 * N / T ^ 24) := by
    obtain ⟨hCastUpper, hLogCardSupportLe, hsize⟩ :=
      window_scale_powers_of_ratio_bounds hC hT haux hlo hlh hX hY hl hk hstep hsize
    have entry := hc w ω β (T ^ 24) ((hi * (T ^ 24) ^ (c + 20)) ^ 3) (T ^ 2) (T ^ 12) lam Y n' B N k qLarge hregAux (hfield.trans (le_self_pow₀ hT1 (by norm_num))) (hwindowSupport.mono w (inv_anti₀ (by positivity) ((pow_le_pow_left₀ (by positivity) haux _).trans
      (pow_le_pow_right₀ (by linarith) hcC))))
      hL2 hlogAux hScale hlogY hB2 le_rfl horder hiter hCastLower hCastUpper hLogCardSupportLe (by
      gcongr
      exact hsize.trans (by bound)) hshiftLarge (one_le_pow₀ hT1) hlogLarge hsq.ge
    rw [show triangularSlopeExpression k lam = _ from funext fun μ ↦ (coordinateRenaming.pairing_sum_div_nat_eq hl (show 1 ≤ k by exact_mod_cast haux1.trans hCastLower) μ).symm] at entry
    exact ShiftedLatticeFiltration.valuation_table_entry_mono w entry (by gcongr) le_rfl
  let m := ⌈(T ^ 24) ^ c⌉₊
  have hm : 1 ≤ m := Nat.ceil_pos.mpr (by positivity)
  have above := fun lam hl hu ↦
    have hp := by linarith
    have hsize : lam ≤ 66 * hi * (T ^ 24) ^ (c + 1) := by
      have h5 : T ^ 5 ≤ (T ^ 24) ^ (c + 1) := by rw [← pow_mul]
                                                 gcongr
                                                 omega
      refine hu.trans ?_
      rw [mul_right_comm, mul_assoc 8, mul_assoc 66]
      gcongr
      linarith
    have ⟨hmin, hmax, hstep⟩ := ceil_ratio_multiple_bounds (c := c) hT hloPos hl hu
    And.intro (coordinateRenaming.div_ceil_ratio_mul_le_lower hloPos hp hm rfl)
      (one lam _ hp hmin hmax hstep hsize)
  obtain ⟨hH, heightEntry⟩ := above (8 * N * hi)
    (hlh.le.trans (le_mul_of_one_le_left (by linarith) (by linarith))) (by gcongr)
  obtain ⟨hU, upperEntry⟩ := above (2 * hi) (by linarith)
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  obtain ⟨hcut, hmin, hmax, hlow, htop⟩ := lower_cutoff_count_bounds (c := c) hT hloPos hlh
  let k := 8 * ⌈hi / lo⌉₊ * m + 1
  let t := 2 * lo * (1 - 1 / k)
  have hLc := coordinateRenaming.lower_cutoff_parameters_of_ratio_le hloPos hlh hcut
  have hkt : k * t / k = t := by simp
  have lowerEntry := one (k * t) k (hLc.1.trans hLc.2.1) hmin hmax
    (by rw [hkt]
        exact (div_le_self hloPos.le (by linarith)).trans hlow) htop
  rw [hkt] at lowerEntry
  obtain ⟨hfG, hCostLeHiTPow, hf1, hfe⟩ := combined_cost_and_error_bounds (N := N) hC hT hhi hiter5 hjT
  intro X hX
  exact ((w.indicator_entry_of_three_theta_entries hregAux hj hjn hjn' hloPos hlh (e := 1 / (2 * (B : ℝ))) (by positivity) (one_div_le_one_div_of_le (by norm_num) (by linarith [one_le_pow₀ (n := 3) hT1])) hscaled (by positivity) heSmall
    ⟨hH.1, hH.2, le_rfl⟩ ⟨hU.1, hU.2, rfl⟩ hLc (fun ht hle i (hi : n' ≤ i) μ ↦ by
      simp only [thetaProfile, geometricIteration, AdjacentProfileAveraging.theta_iterate_zero_of_cutoff_le
        (coordinateRenaming.pairing_sum_le_one_of_step_le_lambda ht hle μ) (le_trans (by decide : 1 ≤ 2) hB2 : 1 ≤ B) _ (by omega : B ≤ i), toNNReal_zero]) hshiftLarge hshiftBase hshift hcastLarge.symm.le (by rw [hcastBase]
                                                                                                                                                                                                                 gcongr
                                                                                                                                                                                                                 simp) hprimePowers (by positivity) hfG
    (by positivity) hf1 heightEntry upperEntry lowerEntry X hX).scaleFiltration (by linarith) haux).mono hCostLeHiTPow hfe

namespace DigitLiftEquivariance

theorem uniform_unit_family {Γ : Type} [Fintype Γ] {E : DigitSampleSpace → Γ} (h : IsLocallyUniform E) : IsLocallyUniform fun o (_ : Unit) => E o :=
  ShuktaAnalysis.partition_norm_bound_of_entropy h

end DigitLiftEquivariance

open DigitLiftEquivariance

namespace ShuktaAnalyticData

theorem HasValuationTableEntry.exit {w : ShuktaAnalyticData L} {ω β S G} (hreg : w.ShiftScaleData ω S G) {n a} (ha : HasBoundedPrimeDigitProfiles ω S n fun (_ : Primes) (_ : Unit) ↦ a) {q : ℕ} [NeZero q]
    (hq : w.ShiftData ω S n fun _ : Unit ↦ q) {B e} (hB : B ≤ G) (herr : 0 ≤ e) (he : e ≤ 1)
    (h : w.HasValuationTableEntry ω S n (fun (_ : Primes) (_ : Unit) ↦ a) β (fun _ : Unit ↦ q) B e) :
    Nonempty (w.DigitPatternLiftFamily ω β q n a (S ^ 3 + 1) (B + S ^ 30) (3 * (sqrt (e + 1 / S) + 1 / S)) (matrixDefectLogSum S)
      (3 * (sqrt (e + 1 / S) + 1 / S))) := by
  classical
  have hS := hreg.1.1
  have hsupp := hreg.2.1
  obtain ⟨Xbase, _, _, hXbase, _⟩ := exists_fresh_uniform_block
    (modularBasisCoordinates w.D q) ∅
  have hS0 : 0 < S := by linarith
  have hS1 := one_div_pos.2 hS0
  have hG0 : 0 ≤ G := le_trans (by positivity) hreg.1.2.1
  have hbase := uniform_unit_family hXbase
  have ht := split_mismatch_prob_le_ratio w (β := β) (by linarith) hsupp ha hq (X := fun _ ↦ Xbase) hbase
  obtain ⟨y, f, hy, hyz, hf0, hsum, hfd⟩ := (h _ hbase).exists_nearly_projected_valuation_witness hreg ht (by linarith) (by linarith)
  set Zbase : DigitSampleSpace → Unit → 𝓞 L := fun o _ ↦ w.liftBasisVariable β Xbase o with hLiftedUnitInputDef
  set z := projFixedOverVariable Zbase y
  have heq : IsDeterminedBy Zbase Xbase := by grind [IsDeterminedBy]
  have hfix := (IsGridStep.stabilizer_fixed_project Zbase y).mono heq
  have hrc := w.orthogonal_projection_decomposition z
  have hfixed := (w.orthogonal_component_preserves_support z ∅ Xbase).2 hfix
  obtain ⟨p, hChosen, -, hErrAtPrime⟩ :=
    exists_le_weighted_average ω
      (ω.exceptional_weight_zero_of_support (Q := fun _ ↦ True) (fun _ _ ↦ trivial))
      zero_lt_one f hf0 hsum
  simp only [sub_zero, div_one] at hErrAtPrime
  have hAdmissible := hsupp (mem_coe.2 hChosen)
  obtain ⟨Ebase, hEbase⟩ := (ht.2.2 p hChosen).2.2.2
  have hdBase := hfd p hChosen Ebase hEbase
  rw [multi_channel_digit_unit] at hdBase
  have hcenter : IsNonpositiveOnFixedPoints (w.toRationalShuktaData.specialFiberDigitFiltration p n a (Ebase ())) := by
    have h7 := ω.seven_le_supported_prime p hChosen
    have hN := (ShuktaAnalysis.Cone.prime_power_digit_replication_family (w.toRationalShuktaData.sys p h7)
      ((ha.1 p hChosen).1 ())).replication_bound _ (IsLocallyUniform.trivialObject hEbase.1 ())
    rw [ShuktaAnalysis.ShuktaAnalyticData.specialFiberDigitFiltration, dite_eq_left h7]
    rw [nonpositive_on_fixed_iff_proj_eq_zero] at hN ⊢
    rw [← ShuktaAnalysis.level_slice_centering_comm, hN, Core.core_map_zero]
  have hpr : radialNorm (projGloballyFixed z) ≤ e + 1 / S + 1 / S := by
    have H := w.small (w.selectedPair p hAdmissible) z _ hcenter
    rw [← w.reduced_subspace_hom_eq_reduce hAdmissible] at H
    linarith [H.trans ((dist_triangle _ (w.reducedSubspaceHom p y) _).trans
      (add_le_add (w.dist_reduced_subspace_hom_le p z y) hdBase)), dist_comm z y]
  have hdist : dist y (w.extensionRules z) ≤ e + 1 / S + 1 / S + 1 / S := by
    linarith [dist_triangle y z (w.extensionRules z), dist_comm z (w.extensionRules z)]
  let s := sqrt (e + 1 / S)
  have hsqpos : 0 < e + 1 / S := by positivity
  have hs0 := sqrt_pos.2 hsqpos
  have hss := mul_self_sqrt hsqpos.le
  have hErrorLeRoot : e ≤ s := by nlinarith
  -- Discard the primes where the approximation error exceeds its square-root threshold.
  have hsmall : ω.HasSmallExceptionalPrimeWeight s fun P ↦ f P ≤ s := by
    apply le_of_mul_le_mul_right _ hs0
    rw [sum_mul, hss]
    refine le_trans ?_ hsum
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
    · exact fun P hp ↦ mul_le_mul_of_nonneg_left (not_le.mp (mem_filter.mp hp).2).le (ω.nonneg P)
    · exact fun P _ _ ↦ mul_nonneg (ω.nonneg P) (hf0 P)
  have hreductions : w.HasApproximateDigitReductions ω n a β Xbase (w.extensionRules z) (3 * (s + 1 / S)) (matrixDefectLogSum S) (3 * (s + 1 / S)) := by
    refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω hsmall (by linarith) fun P hP hfP E hE ↦ ?_
    have hd := hfd P hP (fun _ ↦ E) ⟨uniform_unit_family hE.1, fun _ ↦ hE.2⟩
    rw [multi_channel_digit_unit] at hd
    refine (dist_triangle _ _ _).trans ((add_le_add (w.dist_reduced_subspace_hom_le P (w.extensionRules z) y) hd).trans ?_)
    rw [dist_comm]
    linarith
  have heqv := orbit_extension_equivariant_of_uniform hXbase hfixed
  refine ⟨⟨extendOnVariableOrbit Xbase (w.extensionRules z), heqv.1, fun X hX ↦ ?_, fun X hX ↦ heqv.1.idempotent_fixes_image hX, fun X hX ↦ ?_, fun X hX ↦ ?_⟩⟩
  all_goals
    obtain ⟨g, rfl⟩ := IsLocallyUniform.conj hXbase hX
    rw [orbit_extension_apply_on_orbit hfixed g]
  · rw [← w.orthogonal_projection_rename_eq]
    exact (w.orthogonal_projection_decomposition _).1
  · exact ⟨g • y, hy.actOnFiltration g, by rw [_root_.dist_smul]
                                           linarith⟩
  · -- Pull a residue approximation back along the inverse action.
    have hV := w.local_lift_modular_basis_variable (β := β) hXbase.1
    refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω hreductions le_rfl fun P hP hQ E hE ↦ ?_
    let V := w.liftBasisVariable β Xbase
    have hInv : w.IsApproximateUniformReduction P n (matrixDefectLogSum S) (renameDigits g⁻¹ E) V := by
      refine ⟨hE.1.renameDigits g⁻¹, ?_⟩
      conv_lhs => rw [← DigitProbabilityLemmas.rename_digits_mul_inv_cancel g⁻¹ V, inv_inv]
      exact (digit_event_prob_rename g⁻¹ ((hE.1.1.commonRefinement (hV.renameDigits g)).comp fun p ↦ p.1 ≠ w.readIndexedCoordinate P n p.2)).trans_le hE.2
    have hm := w.toRationalShuktaData.move_multidigit_assembly P (ω.seven_le_supported_prime P hP)
      (fun _ : Unit ↦ (ha.1 P hP).1 ()) g (uniform_unit_family hInv.1)
    simp [multi_channel_digit_unit, DigitProbabilityLemmas.rename_digits_mul_inv_cancel] at hm
    rw [w.reduced_subspace_hom_renaming (hsupp hP), ← hm]
    erw [_root_.dist_smul]
    grind

/-- Increase the residue tolerance by coupling to a reduction at the original tolerance. -/
theorem DigitPatternLiftFamily.enlarge_residue_tolerance (w : ShuktaAnalyticData L) {ω} (hsupp : w.HasFiniteSupportBound ω) {β} {q n : ℕ} [NeZero q]
    {a R B e τ ε τ' h} (J : w.DigitPatternLiftFamily ω β q n a R B e τ ε) (ha : IsBoundedDecreasingDigitProfile n a)
    (hleOne : ∀ m μ, a m μ ≤ 1) (htol : τ ≤ τ') (htolNext : 2 * τ' ≤ 1) (hq : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ^ n / q ≤ τ)
    (hh : ∀ P ∈ ω.S, n * log P ≤ h) :
    Nonempty (w.DigitPatternLiftFamily ω β q n a R B (e + 4 * entropyMismatchRadius (2 * τ') h) τ' ε) := by
  refine ⟨⟨J.Y, J.eqv, J.replication_bound, J.fix,
    fun X hX ↦ HasNearbyRationalFiltration.mono w (J.approx X hX) le_rfl le_rfl
      (le_add_of_nonneg_right (by unfold entropyMismatchRadius
                                  positivity)),
    fun X hX ↦ ?_⟩⟩
  refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω (J.names X hX) le_rfl ?_
  intro P hP good E hE
  obtain ⟨F, hF⟩ := w.exists_approx_uniform_reduction (hsupp hP) (n := n) (β := β) hX
  have H := hF.mono (τ' := τ) (by push_cast
                                  exact hq P hP)
  have h0 := le_trans (by positivity) (hq P hP)
  have hd := w.toRationalShuktaData.dist_digit_box_le_of_mismatch_prob P (a := fun _ : Unit ↦ a)
    (fun _ ↦ ha) (ϱ := 1) (fun _ m μ ↦ by simp_all)
    (uniform_unit_family hF.1) (uniform_unit_family hE.1) (by linarith) htolNext
    (fun _ ↦ by linarith [H.event_prob_ne_le_of_approx_reductions hE])
  simp only [multi_channel_digit_unit, Fintype.card_unit] at hd
  refine (dist_triangle _ _ _).trans (add_le_add (good F H) (hd.trans ?_))
  unfold entropyMismatchRadius
  bound

end ShuktaAnalyticData

private theorem lift_exit_error_le_half_inv {c T lam lo hi S} (hD : IndicatorLiftBounds.DivisorFiltrationData c T lam lo hi S) :
    3 * (sqrt ((100 * T ^ 2)⁻¹ + 1 / S) + 1 / S) ≤ 1 / (2 * T) := by
  have hT := hD.ten_pow_five_le_time
  have ht : 0 < T := by linarith
  have h1 : 1 / S ≤ 1 / 100 * T⁻¹ ^ 2 := by
    rw [one_div, show 1 / 100 * T⁻¹ ^ 2 = (100 * T ^ 2)⁻¹ by ring]
    exact inv_anti₀ (by positivity) hD.hundred_mul_time_sq_le_lift_scale
  have hroot : sqrt ((100 * T ^ 2)⁻¹ + 1 / S) ≤ 3 / 20 * T⁻¹ := by
    rw [show (100 * T ^ 2)⁻¹ = 1 / 100 * T⁻¹ ^ 2 by ring]
    exact sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  rw [show 1 / (2 * T) = 1 / 2 * T⁻¹ by ring]
  nlinarith [inv_pos.mpr ht, inv_le_one_of_one_le₀ hD.one_le_lift_time]

set_option maxHeartbeats 800000 in
/-- Interval indicator valuation entries yield digit pattern lift families with uniform polynomial bounds and inverse time errors. -/
theorem indicator_lifts_of_interval_entries (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (h : HasIntervalIndicatorEntries L) :
    HasIntervalDigitPatternLifts L := by
  obtain ⟨entryExponent, hW⟩ := h
  refine ⟨IndicatorLiftBounds.exponentFinsupp (entryExponent + 4), ?_⟩
  intro w β T hT hConstantLeThreshold n j lam lo hi Y Ybase ω q _ hnT hjn hlam hlo hlh hhi hwi hdiv hLogYUpper hweight hmod hqExp
  let C := IndicatorLiftBounds.exponentFinsupp (entryExponent + 4)
  let S := (100 * T ^ 2) ^ (entryExponent + 4 + 1)
  obtain ⟨p, hp⟩ := supportedPrime ω
  have ht : 1 ≤ T := by linarith
  have hc : C ≠ 0 := Nat.ne_of_gt (IndicatorLiftBounds.one_le_lift_exponent _)
  have hl := ht.trans ((le_self_pow₀ ht hc).trans hlam)
  have hprime := hwi p hp
  have hy := ((le_self_pow₀ hl hc).trans hprime.1).trans hprime.2
  have hy0 : 0 < Y := by linarith
  have hD : IndicatorLiftBounds.DivisorFiltrationData (entryExponent + 4) T lam lo hi S :=
    ⟨hT, hlam, hlo, hlh, hhi, hy.trans ((log_le_iff_le_exp hy0).mp hLogYUpper), rfl⟩
  have hqPos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hlogq := (log_le_iff_le_exp hqPos).mpr hqExp
  have hYPowLower := pow_nonneg hy0.le n
  have hprimePow := fun P hP ↦ pow_le_pow_left₀ (Nat.cast_nonneg _) (hwi P hP).2 n
  have hlogP : ∀ P ∈ ω.S, (n : ℝ) * log P ≤ T := by
    intro P hP
    rw [← log_pow]
    exact (log_le_log (pow_pos (Nat.cast_pos.mpr P.prop.pos) n) ((hprimePow P hP).trans
      ((le_mul_of_one_le_right hYPowLower (one_le_pow₀ hl)).trans hmod))).trans hlogq
  have hS0 : 0 < S := by positivity
  have htsq : (1 : ℝ) ≤ 100 * T ^ 2 := by nlinarith
  have hprofile : T ≤ 100 * T ^ 2 := by nlinarith
  have hscale100 : (100 : ℝ) ≤ 100 * T ^ 2 := by nlinarith
  have hfield10 : w.fieldConstant ^ 10 ≤ S := by
    have hF := w.uniform_field_degree_estimates.hundred
    rw [show w.fieldConstant ^ 10 = (w.fieldConstant ^ 2) ^ 5 by ring]
    exact (pow_le_pow_left₀ (by positivity) (show w.fieldConstant ^ 2 ≤ 100 * T ^ 2 by nlinarith) _).trans
      (pow_le_pow_right₀ htsq (by omega))
  have hIn := hdiv.2.1
  have hreg : w.ShiftScaleData ω S ((hi * S) ^ 50) :=
    ⟨⟨hscale100.trans hD.hundred_mul_time_sq_le_lift_scale, hD.scale_pow_fifty_le_upper_scale_pow, hD.log_growth_le_lift_scale, hD.growth_pow_thousand_le_lambda_pow.trans hweight⟩, hIn, hfield10⟩
  have ha := bounded_decreasing_step_profile hjn (measurableSet_Ioc (a := lo) (b := hi))
  have hst := admissible_const_unit_profile ha (fun m μ ↦
    (coe_le_coe.mpr (initial_indicator_profile_le_one j _ m μ)).trans hD.one_le_lift_scale)
    hD.one_le_lift_scale (fun P hP ↦ (hlogP P hP).trans hD.time_le_lift_scale)
  have hshiftQ : w.ShiftData ω S n (fun _ : Unit ↦ q) := fun _ ↦ ⟨by
    refine (mul_le_mul (w.card_basis_index_le_field_constant.trans hConstantLeThreshold) hlogq (log_natCast_nonneg q) (by linarith)).trans ?_
    exact le_trans (by linarith) hD.hundred_mul_time_sq_le_lift_scale, fun P hP ↦ by
    rw [mul_comm 4, mul_assoc]
    exact (mul_le_mul (hprimePow P hP) hD.four_scale_pow_le_lambda_pow
      (by positivity) hYPowLower).trans hmod⟩
  have hbasePow : (100 * T ^ 2) ^ entryExponent ≤ (100 * T ^ 2) ^ (entryExponent + 4) := by bound
  have hwindow : (hi * S) ^ entryExponent ≤ (hi * S) ^ (entryExponent + 4) := pow_le_pow_right₀ hD.one_le_upper_mul_scale (by omega)
  have hhi0 : 0 ≤ hi := by linarith
  have hentry : w.HasValuationTableEntry ω S n (fun (_ : Primes) (_ : Unit) ↦ initialIndicatorProfile j (Set.Ioc lo hi)) β (fun _ ↦ q)
      (hi * (100 * T ^ 2) ^ entryExponent) (100 * T ^ 2)⁻¹ := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact fun X _ ↦ (w.valuation_witness_zero_profiles ω hS0.le n _).mono (by positivity) (by positivity)
    · have hstart : (0 : ℝ) ≤ Ybase := by simp
      have hYbase : (Ybase : ℝ) ≤ Y := le_trans (by exact_mod_cast (hdiv.1 p hp).1.le) hprime.2
      have hLambdaPowerLeTwiceStart : lam ^ C ≤ 2 * Ybase := by
        linarith [(hdiv.1 p hp).2, mul_le_of_le_one_right hstart (inv_le_one_of_one_le₀ (one_le_pow₀ (n := C) ht))]
      exact hW w ω β S ((hi * S) ^ 50) (100 * T ^ 2) lo hi Ybase n j q hreg (hConstantLeThreshold.trans hprofile) hscale100
        (hbasePow.trans hD.base_pow_le_lift_scale) (hdiv.mono w (hD.inv_time_pow_le_inv_scale_pow.trans
        (inv_anti₀ (by positivity) (pow_le_pow_right₀ hD.one_le_lift_scale (by omega : entryExponent ≤ entryExponent + 4))))) (by
        have h1 := (one_le_pow₀ (n := C) hl).trans hLambdaPowerLeTwiceStart
        have hh := log_le_log (by linarith : (0 : ℝ) < 2 * Ybase) (by gcongr : (2 : ℝ) * Ybase ≤ 2 * Y)
        rw [log_mul (by norm_num) hy0.ne'] at hh
        exact (mul_le_mul hnT (hh.trans (add_le_add log_two_lt_d9.le hLogYUpper))
          (log_nonneg h1) (by linarith)).trans (by nlinarith)) hj hjn hD.one_le_lower_endpoint
        ((pow_le_pow_right₀ (by
        rw [le_div_iff₀ hD.lower_endpoint_pos_and_le_upper, one_mul]
        exact hlh.le.trans (le_mul_of_one_le_left hhi0 hD.one_le_lift_scale)) (by omega)).trans hD.slope_range_control) hlh (hwindow.trans (by linarith [hD.twice_upper_scale_pow_le_lambda_pow]))
        (hwindow.trans (hD.upper_scale_pow_le_lambda_pow.trans hweight)) ((mul_le_mul (pow_le_pow_left₀ hstart hYbase n)
        (hwindow.trans hD.upper_scale_pow_le_lambda_pow) (by positivity) hYPowLower).trans hmod) (hqExp.trans (exp_le_exp.2 hprofile))
  have hcost := mul_le_mul_of_nonneg_left hbasePow hhi0
  obtain ⟨J⟩ := hentry.exit hreg hst hshiftQ (hcost.trans hD.indicator_cost_le_growth)
    (by positivity) (inv_le_one_of_one_le₀ htsq)
  obtain ⟨ζ⟩ := J.enlarge_residue_tolerance w hIn ha (initial_indicator_profile_le_one j _) hD.matrix_defect_le_complement
    (by linarith [hD.inv_fourth_pow_le_quarter]) (fun P hP ↦ by
      unfold matrixDefectLogSum
      rw [inv_pow, div_le_iff₀ hqPos, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      linarith [(hshiftQ ()).2 P hP]) hlogP
  have herr := lift_exit_error_le_half_inv hD
  have ht' : 1 / (2 * T) + 1 / (2 * T) = T⁻¹ := by ring
  exact ⟨(ζ.mono w hD.scale_cube_add_one_le_time_pow
    ((add_le_add_left hcost _).trans hD.total_degree_cost_le)
    ((add_le_add herr hD.four_entropy_error_le_half_inv).trans_eq ht') le_rfl
    (herr.trans ((le_add_of_nonneg_right (by positivity)).trans_eq ht'))).choose⟩

/-- Theta profile entries yield single-level window entries with uniform polynomial cost bounds. -/
theorem single_level_entries_of_theta_entries (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (h : intervalMixingProfile L) : HasSingleLevelWindowEntries L := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c * c + 4 * c + 40, fun w ω β S G T l Y q _inst hreg hfield hL2 hlogS hcompatible hW hT hsqrt hEmbeddedSizeBound _ _ hlG hLambdaPowerLeY hq hMismatchOrLogBound ↦ ?_⟩
  have hHundredLeS := hreg.1.1
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hsq := sq_sqrt hS0
  have hTwoHundredSqrtLeS : 200 * sqrt S ≤ S := by nlinarith
  have hSlarge : 40000 ≤ S := by linarith
  have hLogBoundLeScale : 100 * T ≤ S := by linarith
  have hScaleLeLength : S ≤ l := (le_self_pow₀ hS1 (by omega)).trans hEmbeddedSizeBound
  have hlpos : 0 < l := by linarith
  obtain ⟨p, hp⟩ : ω.S.Nonempty := supportedPrime ω
  have hwidth : (S ^ (c * c + 4 * c + 40))⁻¹ ≤ (1 : ℝ) := by bound
  have hSupportedPrimesLeTwiceY : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ≤ 2 * Y := fun P hP ↦ by
    nlinarith [(hT.1 P hP).2, mul_le_mul_of_nonneg_left hwidth (Nat.cast_nonneg (α := ℝ) Y)]
  have hY1 := (one_le_pow₀ (hS1.trans hScaleLeLength)).trans hLambdaPowerLeY
  have hLogYUpper : log Y ≤ T := by
    have hy : (Y : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (hT.1 p hp).1.le
    exact (log_le_iff_le_exp (by linarith)).mpr (hy.trans (hW p hp).2)
  obtain ⟨k, hCountGeSixteen, hkScale, hIdxEq⟩ := exists_count_of_large_window_scale c hHundredLeS hEmbeddedSizeBound
  obtain ⟨Q, hWeightNonnegative, hshiftQ, hprimePowers, hgap, hlogQ⟩ :=
    exists_shift_modulus_through_thirteen (ω := ω) (q := q) hSlarge hL2 hlogS hLogBoundLeScale hY1 hLogYUpper hSupportedPrimesLeTwiceY hMismatchOrLogBound
  have : NeZero Q := ⟨hWeightNonnegative⟩
  have hShift : w.ShiftData ω S 13 (fun _ : Unit ↦ Q) := fun u ↦
    ⟨(mul_le_mul_of_nonneg_left (hlogQ.trans hsqrt) (by positivity)).trans
      ((hreg.card_basis_mul_sqrt_scale_le w).trans (by linarith)), (hshiftQ 13 le_rfl u).2⟩
  have hEightLengthLeSq : 8 * l ≤ l ^ 2 := by nlinarith
  have hEightLengthPowLeY : (8 * l) ^ c ≤ (Y : ℝ) := (pow_le_pow_left₀ (by linarith) hEightLengthLeSq c).trans
    ((pow_mul l 2 c).symm.trans_le ((pow_le_pow_right₀ (by linarith) (by nlinarith)).trans hLambdaPowerLeY))
  have hGrowthUpperEstimate : (8 * l) ^ 3 ≤ G := by
    nlinarith [mul_le_mul_of_nonneg_left (show (512 : ℝ) ≤ l by linarith) (pow_nonneg hlpos.le 3)]
  have hsr := hc w ω β S G T (100 * T) (8 * l) Y 13 4 1 k Q hreg hfield (hT.mono w (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega : c ≤ c * c + 4 * c + 40)))) hL2 hlogS hcompatible hLogYUpper
    (by norm_num) (by norm_num) (by push_cast
                                    linarith) (by simpa) hkScale hIdxEq hEightLengthPowLeY hGrowthUpperEstimate
    hShift (by linarith) hlogQ hsqrt
  obtain ⟨hgm, hquarter, hwindow⟩ := first_theta_weight_bounds_on_window hCountGeSixteen hlpos
  rw [show (1 / (2 * ((4 : ℕ) : ℝ))) = 1 / 8 by norm_num,
    theta_first_iterate_eq_single_level _ (by norm_num : (0 : ℝ) ≤ 1 / 8)] at hsr
  obtain ⟨hKG, hSingleLevelCostLePower⟩ := single_level_degree_cost_bounds c hSlarge hL2 hLogBoundLeScale hEmbeddedSizeBound hlG
  -- Lower the order before multiplying the window weight by sixteen and capping it at one.
  set g := fun μ ↦ (max (max (triangularSlopeExpression k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal
  set K := l * T ^ (c + 1)
  have h : w.HasValuationTableEntry ω S 13 (fun _ (_ : Unit) ↦ singleLevelDigitProfile g) β (fun _ ↦ Q) (800 * K) (10 / S) :=
    by grind
  have hs : 0 ≤ S ^ 30 := by positivity
  have hu := one_div_le_one_div_of_le (by norm_num) hSlarge
  have h10 : 10 / S = 10 * (1 / S) := by ring
  have htwo : 2 / S = 2 * (1 / S) := by ring
  have hQ := shift_data_of_order_le w (by decide : 1 ≤ 13) hShift
  have hlog := order_mul_log_prime_le_of_shift_data hS1 hQ.toRationalShuktaData
  have hSingle := admissible_prime_weight_family hgm (by norm_num) hquarter (by linarith) le_rfl hS1 hlog
  have h1 : w.HasValuationTableEntry ω S 1 (fun _ (_ : Unit) ↦ singleLevelDigitProfile g) β (fun _ ↦ Q) _ _ :=
    fun X hX ↦ (h X hX).lower_order hreg (by decide)
      (split_mismatch_prob_le_ratio w hS1 hreg.2.1 (admissible_prime_weight_family hgm (by norm_num) hquarter (by linarith)
    (by decide) hS1 (order_mul_log_prime_le_of_shift_data hS1 hShift.toRationalShuktaData)) hShift hX) hSingle (by linarith)
  have hscaleEq : (16 : ℝ≥0) • (fun (_ : Primes) (_ : Unit) ↦ singleLevelDigitProfile g) =
      fun _ _ ↦ singleLevelDigitProfile (fun μ ↦ 16 * g μ) :=
    funext fun _ ↦ funext fun _ ↦ smul_single_level_profile 16 g
  have hm := hgm.const_mul 16
  have hScaled := admissible_prime_weight_family hm (M := 4) (by norm_num)
    (fun μ ↦ by push_cast
                grind) (by linarith) le_rfl hS1 hlog
  have h2 := h1.smul hreg hSingle (c := 16) (by push_cast
                                                linarith)
    (by grind) hQ (by linarith) (by linarith) (by push_cast
                                                  linarith)
  rw [hscaleEq] at h2
  have hcard : 2 * (Fintype.card Unit : ℝ) ≤ S := by simp
                                                     linarith
  have h3 := h2.shiftedProjection hreg hScaled hcard hQ (fun _ ↦ hprimePowers) (θ := 1)
    (by simpa) (by push_cast
                   linarith) (by push_cast; linarith)
  have hMeetFormula : (fun (_ : Primes) (_ : Unit) (i : ℕ) (μ : ℝ) ↦
      min (singleLevelDigitProfile (fun μ ↦ 16 * g μ) i μ) (1 : ℝ≥0)) = fun _ _ ↦ singleLevelDigitProfile fun μ ↦ min (16 * g μ) 1 := by
    funext P α i μ
    simp only [singleLevelDigitProfile]
    bound
  rw [hMeetFormula] at h3
  have h4 := h3.exists_three_step_width_amplification hreg (admissible_prime_weight_family (hm.min (measurable_const (a := 1))) zero_le_one
    (fun μ ↦ by simp) hS1 le_rfl hS1 hlog) hcard hQ hq (fun _ ↦ hgap)
    (by push_cast
        linarith) (by push_cast
                      linarith)
  refine ⟨_, hm.min (measurable_const (a := 1)), fun μ ↦ min_le_right _ _, fun μ hmem ↦ ?_, ?_⟩
  · apply min_eq_right
    have := hwindow μ hmem
    linarith
  · intro X hX
    refine (h4 X hX).mono (le_trans ?_ hSingleLevelCostLePower) (le_trans ?_ (show 181 / S ≤ _ from ?_))
    · push_cast
      linarith
    · push_cast
      grind
    bound

namespace ShuktaAnalyticData
variable (w : ShuktaAnalyticData L)

theorem fold_box_grid_approximation_bounds {ι : Type} (ω : PrimeWeightDistribution) (hω : w.HasFiniteSupportBound ω) (z u : ι → w.W.M.F) {N : ℕ}
    {δ R₁ S B₀ e₀ H K m : ℝ} (hδ : 0 < δ) (hOneLeToleranceMulScale : δ ≤ S) (hR₁ : 0 ≤ R₁) (hS : N * R₁ ≤ S) (hK : 0 < K)
    (hm : m = w.fieldConstant * S * Real.log (2 * S / δ)) (hH : N * (B₀ + m) ≤ H) (l : List ι) (hl : l.length ≤ N)
    (hz : ∀ i ∈ l, w.IsFinitelyGeneratedFiltration (z i) ∧ IsBoundedGridFiltration (z i) δ R₁ ∧ w.numberFieldFiltrationDegree (z i) ≤ B₀ ∧ |(z i).slopeMoment| ≤ 2 * δ ∧
      dist (z i) (u i) ≤ e₀ + 2 * δ) :
    w.IsFinitelyGeneratedFiltration ((l.map z).foldr (· ⊞₂ ·) 0) ∧ IsBoundedGridFiltration ((l.map z).foldr (· ⊞₂ ·) 0) δ (l.length * R₁) ∧
      w.numberFieldFiltrationDegree ((l.map z).foldr (· ⊞₂ ·) 0) ≤ l.length * (B₀ + m) ∧
      |((l.map z).foldr (· ⊞₂ ·) 0).slopeMoment| ≤ l.length * (2 * δ) ∧
      dist ((l.map z).foldr (· ⊞₂ ·) 0) ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * (e₀ + 2 * δ) ∧
      ω.HasSmallExceptionalPrimeWeight (l.length * ((Fintype.card w.D : ℝ) * H / (K * ω.Λ))) fun P =>
        dist (w.reducedSubspaceHom P ((l.map z).foldr (· ⊞₂ ·) 0)) ((l.map fun i => w.reducedSubspaceHom P (z i)).foldr (· ⊞₂ ·) 0) ≤
          l.length * √(8 * S * K) := by
  induction l with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, zero_mul]
    refine ⟨RationalFiltrations.zero_filtration_finitely_generated _, zero_bounded_grid_filtration hδ, le_of_eq (RationalFiltrations.filtration_degree_zero_eq _), by simp [mean_zero_filtration],
      (dist_self _).le, ω.exceptional_weight_zero_of_support fun P _ ↦ by simp [w.reduced_subspace_hom_zero]⟩
  | cons i l ih =>
    rw [List.length_cons] at hl
    obtain ⟨hf, hg, hd, ha, ht⟩ := hz i List.mem_cons_self
    obtain ⟨hf', hg', hd', ha', ht', hr⟩ := ih (by omega) fun j hj ↦ hz j (List.mem_cons_of_mem _ hj)
    have hk : (l.length : ℝ) + 1 ≤ N := by exact_mod_cast hl
    have hS0 := hδ.trans_le hOneLeToleranceMulScale
    have hB := (RationalFiltrations.number_field_filtration_degree_nonneg _ hf).trans hd
    have hm0 : 0 ≤ m := by
      rw [hm]
      exact mul_nonneg (mul_nonneg ((Nat.cast_nonneg _).trans w.card_basis_index_le_field_constant) hS0.le)
        (log_nonneg ((le_div_iff₀ hδ).2 (by linarith)))
    obtain ⟨hD, hcol, hred⟩ := w.grid_box_degree_and_reduction_bounds hδ hOneLeToleranceMulScale hf hf'
      (bounded_grid_mono_range hg (by nlinarith)) (bounded_grid_mono_range hg' (by nlinarith))
    have split (x : ℝ) : (l.length + 1 : ℝ) * x = x + l.length * x := by ring
    simp [List.map_cons, List.length_cons, Nat.cast_succ, split]
    refine ⟨RationalFiltrations.pairing_add_inner_le_pairing_box _ hf hf',
      IsBoundedGridFiltration.box hδ hg hg', by linarith, ?_,
      (dist_box_le_sum_dist _ _ _ _).trans (add_le_add ht ht'), ?_⟩
    · rw [ValuedFiltration.slope_moment_box_add]
      grind
    · have hM := w.exceptional_weight_of_local_weight_sum hω
        (fun q ↦ w.gridBoxReductionDefect q (z i) ((l.map z).foldr (· ⊞₂ ·) 0) S)
        (fun q ↦ (mul_nonneg_iff_of_pos_left (by positivity : 0 < 8 * S)).mp
          ((sq_nonneg _).trans (hred q))) (B := H) (fun T ↦ by
          refine (hcol T).trans ?_
          nlinarith) hK
      refine mono ω
        (exceptional_bound_of_comparison ω hr hM)
        (add_comm _ _).le fun P hP ⟨h1, h2⟩ ↦ ?_
      have hp := hω hP
      refine (dist_triangle _ (w.reducedSubspaceHom P (z i) ⊞₂ w.reducedSubspaceHom P ((l.map z).foldr (· ⊞₂ ·) 0)) _).trans
        (add_le_add ?_ ((dist_box_le_sum_dist _ _ _ _).trans ?_))
      · simp [w.reduced_subspace_hom_eq_reduce hp]
        exact (le_abs_self _).trans (abs_le_sqrt ((hred _).trans
          (mul_le_mul_of_nonneg_left (h2 hp).le (by positivity))))
      simp_all

private theorem centered_weighted_box_sum {ι : Type} (s : Finset ι) (c : ι → ℝ≥0) (y : ι → w.W.M.F)
    (hy : ∀ i ∈ s, IsNonpositiveOnFixedPoints (y i)) : IsNonpositiveOnFixedPoints (finsetBoxFold s fun i ↦ c i • y i) := by
  have hl := fun i hi ↦ hy i (mem_toList.mp hi)
  unfold finsetBoxFold
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact DigitCombination.replication_bound_zero
  | cons i l ih =>
    obtain ⟨_, box, smul⟩ := Ext.replication_bound_smul_box w.toNumberFieldLocalShuktaData.toExt
    simp_all

/-- A weighted convolution sum of centered nearby rational filtrations has controlled rational approximation and reduction errors outside a small exceptional set. -/
theorem nearby_rat_and_reduction_weighted_sum {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (hN : 1 ≤ N)
    (x : ι → w.W.M.F) (c : ι → ℝ≥0) (ω : PrimeWeightDistribution) (hω : w.HasFiniteSupportBound ω) {R₀ B₀ e₀ e₁ S : ℝ}
    (hx0 : ∀ i ∈ s, (x i).slopeMoment = 0) (hx : ∀ i ∈ s, w.HasNearbyRationalFiltration (x i) R₀ B₀ e₀) (hc : ∀ i ∈ s, c i ≤ 1)
    (hR₀ : 1 ≤ R₀) (hB₀ : 0 ≤ B₀) (he₀ : 0 < e₀) (hBaseErrorLeOne : e₀ ≤ 1) (he₁ : 0 < e₁) (hS : S = N * (R₀ + 2))
    (hΛ : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * B₀ + w.fieldConstant * N * S * Real.log (2 * S / e₀))) /
      e₁ ^ 3 ≤ ω.Λ) :
    w.HasNearbyRationalFiltration (finsetBoxFold s fun i => c i • x i) (2 * S) (N * B₀ + w.fieldConstant * N * S * Real.log (2 * S / e₀))
        (20 * N * e₀) ∧
      ω.HasSmallExceptionalPrimeWeight e₁ fun P => dist (w.reducedSubspaceHom P (finsetBoxFold s fun i => c i • x i)) (finsetBoxFold s fun i => c i • w.reducedSubspaceHom P (x i)) ≤
        20 * N * e₀ + e₁ := by
  classical
  let K := e₁ ^ 2 / (8 * S * N ^ 2)
  set H := (N : ℝ) * B₀ + w.fieldConstant * N * S * log (2 * S / e₀)
  let m := w.fieldConstant * S * log (2 * S / e₀)
  have hH : (N : ℝ) * (B₀ + m) = H := by linarith
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := by linarith
  have h3 : 3 * (N : ℝ) ≤ S := by nlinarith
  have hs0 : 0 < S := by linarith
  have hRange : (N : ℝ) * (R₀ + 2 * e₀) ≤ S := by
    simp_all
  have hK : 0 < K := by unfold K
                        positivity
  have hm : 0 ≤ m := mul_nonneg (mul_nonneg
    ((Nat.cast_nonneg _).trans w.card_basis_index_le_field_constant) hs0.le)
    (log_nonneg ((le_div_iff₀ he₀).2 (by linarith)))
  have hH0 : 0 ≤ H := by nlinarith
  have scaled : ∀ i ∈ s, w.HasNearbyRationalFiltration (c i • x i) R₀ B₀ e₀ := by
    intro i hi
    obtain ⟨y, hy, hd⟩ := hx i hi
    have hc' : (c i : ℝ) ≤ 1 := by simp_all
    refine ⟨c i • y, (hy.smul _).mono (mul_le_of_le_one_left (by linarith) hc') (mul_le_of_le_one_left hB₀ hc'), ?_⟩
    rw [dist_scale_cone_points]
    nlinarith
  choose! z hz using fun i hi ↦ w.exists_grid_approx_of_nearby_rat (scaled i hi) he₀
  have hl : s.toList.length ≤ N := by simp_all
  have hcard : (s.toList.length : ℝ) ≤ N := by exact_mod_cast hl
  obtain ⟨hf, hg, hd, ha, ht, hr⟩ := w.fold_box_grid_approximation_bounds ω hω z (fun i ↦ c i • x i)
    (B₀ := B₀) (e₀ := e₀) he₀ (by linarith) (by linarith) hRange hK rfl hH.le s.toList hl fun i hi ↦ by
      simp_all
  have hsmall := mul_le_mul_of_nonneg_right hcard he₀.le
  refine ⟨⟨_, (Ext.IsRat.centerBySlopeMoment hf hg.2).mono ?_
    (hd.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans hH.le)), ?_⟩, ?_⟩
  · nlinarith
  · refine (dist_triangle _ _ _).trans ((add_le_add ?_ ht).trans
      (show s.toList.length * (2 * e₀) + _ ≤ _ by nlinarith))
    rwa [DigitWindowLifts.dist_centered_eq_abs_mean (by
      exact w.W.mass)]
  · have hsqrt : √(8 * S * K) = e₁ / N := by
      rw [show 8 * S * K = (e₁ / N) ^ 2 by unfold K
                                           field_simp, sqrt_sq (by positivity)]
    have hweightPos := ω.prime_weight_normalizer_pos
    refine mono ω hr ?_ fun P _ hP ↦ ?_
    · refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
      unfold K
      field_simp at hΛ ⊢
      simp_all
    · rw [hsqrt] at hP
      have he : s.toList.length * (e₁ / N) ≤ e₁ := by
        rw [← mul_div_assoc, div_le_iff₀ hn0, mul_comm]
        gcongr
      have ht' := (w.dist_reduced_subspace_hom_le_dist P _ _).trans ht
      rw [dist_comm] at ht'
      refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add ht' hP) ?_).trans
        (show _ + s.toList.length * (e₀ + 2 * e₀) ≤ _ by nlinarith))
      refine (dist_finset_box_fold_le_sum s _ _).trans ?_
      rw [length_toList, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun i hi ↦ ?_
      rw [← w.reduced_subspace_hom_smul]
      exact (w.dist_reduced_subspace_hom_le_dist P _ _).trans (hz i hi).2.2.2.1

/-- Weighted sums of digit pattern lift families give a lift family for the weighted profile with explicit accumulated error bounds. -/
theorem exists_weighted_sum_lift_family {ω β} {q n : ℕ} [NeZero q] {ι : Type} (s : Finset ι) {N}
    (hs : s.card ≤ N) (hN : 1 ≤ N) (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0) {radius cost err τ eps} {delta S : ℝ}
    (J : ∀ i, w.DigitPatternLiftFamily ω β q n (a i) radius cost err τ eps) (hsupp : w.HasFiniteSupportBound ω) (heps : 0 ≤ eps)
    (ha : ∀ i ∈ s, IsBoundedDecreasingDigitProfile n (a i)) (hc : ∀ i ∈ s, c i ≤ 1) (hradius : 1 ≤ radius) (hcost : 0 ≤ cost) (herr : 0 < err)
    (herr1 : err ≤ 1) (hdelta : 0 < delta) (hS : S = N * (radius + 2))
    (hweight : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * cost + w.fieldConstant * N * S * log (2 * S / err))) /
      delta ^ 3 ≤ ω.Λ) :
    Nonempty ( w.DigitPatternLiftFamily ω β q n (fun m μ ↦ ∑ i ∈ s, c i * a i m μ) (2 * S)
        (N * cost + w.fieldConstant * N * S * log (2 * S / err)) (30 * N * err + delta) τ (N * eps + delta)) := by
  classical
  have hcard : (s.card : ℝ) ≤ N := by simp_all
  have hsum := fun X (hX : IsLocallyUniform X) ↦ w.nearby_rat_and_reduction_weighted_sum s hs hN (fun i ↦ (J i).Y X) c ω hsupp
    (fun i _ ↦ DigitPatternLiftFamily.slopeMoment w (J i) hX) (fun i _ ↦ (J i).approx X hX) hc hradius hcost herr herr1 hdelta hS hweight
  refine ⟨⟨fun X ↦ finsetBoxFold s fun i ↦ c i • (J i).Y X, ?_,
    fun X hX ↦ w.centered_weighted_box_sum s c _ fun i _ ↦ (J i).replication_bound X hX, ?_,
    fun X hX ↦ HasNearbyRationalFiltration.mono w (hsum X hX).1 le_rfl le_rfl (by nlinarith), ?_⟩⟩
  · intro g E hE
    rw [smul_finset_box_fold]
    exact congrArg (finsetBoxFold s) (funext fun i ↦ by rw [smul_comm, (J i).eqv g E hE])
  · intro X hX g hg
    rw [smul_finset_box_fold]
    exact congrArg (finsetBoxFold s) (funext fun i ↦ by rw [smul_comm, (J i).fix X hX g hg])
  · intro X hX
    refine mono ω
      (exceptional_bound_of_comparison ω (ω.exceptional_weight_finset_forall s (fun _ ↦ eps) _ fun i _ ↦ (J i).names X hX) (hsum X hX).2)
      ?_ fun P _ ⟨h1, h2⟩ E hE ↦ ?_
    · rw [sum_const, nsmul_eq_mul]
      nlinarith
    · rw [w.toRationalShuktaData.fiber_digit_filtration_weighted_sum P s a c ha hE.1]
      refine (dist_triangle _ _ _).trans ((add_le_add h2 ?_).trans
        (show _ + s.card * err ≤ _ by nlinarith))
      refine (dist_finset_box_fold_le_sum s _ _).trans ?_
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun i hi ↦ ?_
      erw [dist_scale_cone_points]
      exact (mul_le_of_le_one_left dist_nonneg (by simp_all)).trans (h1 i hi E hE)

theorem DigitPatternLiftFamily.raise_order_at_node {ω : PrimeWeightDistribution} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile 1 a)
    {R B e τ ε : ℝ} (J : w.DigitPatternLiftFamily ω β q 1 a R B e τ ε) {n : ℕ} (hn : 1 ≤ n) :
    ∃ J' : w.DigitPatternLiftFamily ω β q n a R B e τ ε, J'.Y = J.Y := by
  refine ⟨⟨J.Y, J.eqv, J.replication_bound, J.fix, J.approx, fun X hX ↦ ?_⟩, rfl⟩
  refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω (J.names X hX) le_rfl fun P _ hP E hE ↦ ?_
  have H : w.IsApproximateUniformResidueFamily P n τ (fun _ : Unit ↦ E) (fun _ ↦ w.liftBasisVariable β X) :=
    ⟨uniform_unit_family hE.1, fun _ ↦ hE.2⟩
  have hcone := w.toRationalShuktaData.digit_filtration_eq_reduce_order P hn
    (a := fun _ : Unit ↦ a) (fun _ ↦ ha) H.1
  simp [multi_channel_digit_unit] at hcone
  rw [hcone]
  exact hP _ ⟨hE.1.comp (equal_fiber_sizes_truncate hn), (H.reducedSubspaceHom hn).2 ()⟩

end ShuktaAnalyticData

open GridLiftEstimates

/-- Combining interval indicator lifts through the grid decomposition yields lift families for bounded grid profiles. -/
theorem grid_lifts_of_indicator_lifts (h : HasIntervalDigitPatternLifts L) : HasStepDigitPatternLifts L := by
  obtain ⟨C, hC⟩ := h
  intro d
  let c := (d + 3) * 8 + (d + 3) * C * 4 + 40
  refine ⟨c, ?_⟩
  intro w β sc g hW a q _ ha hg hleOne hq hqExp
  have hT := sc.hundred_le_scale
  have ht : 1 ≤ sc.T := by linarith
  obtain ⟨h7, _, hn⟩ := prime_scale_and_order_bounds sc
  obtain ⟨⟨hK, hspace, hscale, hlo, hweight, -, -, -⟩, hw, hfield⟩ := hW
  have hsupp := hw.2.1
  have hF : 1 ≤ w.fieldConstant := le_trans (by norm_num) w.uniform_field_degree_estimates.hundred
  have hf := (le_self_pow₀ hF (by decide : 10 ≠ 0)).trans hfield
  have hb := (one_le_pow₀ ht).trans hscale
  have hb0 := g.base_scale_pos
  let X := sc.T ^ (d + 3)
  let R := X ^ C
  let A := sc.T ^ d
  have hX : A * sc.T ^ 3 = X := (pow_add _ _ _).symm
  have hA : 1 ≤ A := one_le_pow₀ ht
  have hX1 : 1 ≤ X := one_le_pow₀ ht
  have hR : 1 ≤ R := one_le_pow₀ hX1
  have hTX : sc.T ≤ X := le_self_pow₀ ht (by omega)
  have hr : R ≤ sc.T ^ c := by
    unfold R X c
    rw [← pow_mul]
    exact pow_le_pow_right₀ ht (by omega)
  -- Build each cell at the larger time X, then sum the resulting lifts.
  have cell (p : Fin g.K × Fin sc.n) :
      Nonempty (w.DigitPatternLiftFamily sc.ω β q sc.n (initialIndicatorProfile (p.2 + 1) (g.encodedInput p.1))
        R (g.β * sc.T * R) X⁻¹ (X ^ 4)⁻¹ X⁻¹) := by
    obtain ⟨i, j⟩ := p
    have hstepPos := g.log_step_pos
    let lam := g.β * exp ((i : ℕ) * g.η)
    have hl : g.β ≤ lam := by aesop
    have hl' : lam ≤ g.β * sc.T := by
      refine mul_le_mul_of_nonneg_left ((exp_le_exp.2 ?_).trans hspace) hb0.le
      simp_all
    have hc : lam ^ C ≤ (g.β * sc.T) ^ c := by
      have : C ≤ c := by grind
      exact (pow_le_pow_left₀ (by positivity) hl' _).trans
        (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hb ht) this)
    have hhi : g.β * exp (((i : ℕ) + 1 : ℝ) * g.η) = lam * exp g.η := by
      unfold lam
      rw [mul_assoc, ← exp_add]
      ring_nf
    have hy : log sc.Y ≤ sc.T := by
      have : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_digit_depth
      nlinarith only [hT, this, sc.depth_mul_log_endpoint_le]
    obtain ⟨J⟩ := hC w β X (by linarith) (hf.trans hTX) sc.n (j + 1) lam lam
      (g.β * exp (((i : ℕ) + 1 : ℝ) * g.η)) sc.Y ⌊sc.lo⌋₊ sc.ω q
      (hn.trans hTX) j.2 (hr.trans (hscale.trans hl)) (by linarith only [hl,hb0])
      (by rw [hhi]
          exact lt_mul_of_one_lt_right (by positivity) (one_lt_exp_iff.2 hstepPos))
      (by rw [hhi, mul_comm lam]
          exact mul_lt_mul_of_pos_right (by
        have := g.log_step_le_one_fiftieth
        nlinarith only [this, hstepPos, (abs_le.mp (abs_exp_sub_one_sub_id_le (x := g.η) (by grind))).2]) (by positivity))
      (fun P hP ↦ ⟨(hc.trans hlo).trans (sc.has_bounded_filtration_support P hP).1,
        (sc.has_bounded_filtration_support P hP).2⟩)
      (ShuktaAnalyticData.HasTripleDivisorWindow.mono w (inv_anti₀ (by positivity) hr) hw)
      (hy.trans hTX) (hc.trans hweight) ((mul_le_mul_of_nonneg_left hc (by positivity)).trans hq)
      (hqExp.trans (exp_le_exp.2 hTX))
    exact ⟨(J.mono w le_rfl (mul_le_mul_of_nonneg_right hl' (by positivity)) le_rfl le_rfl le_rfl).choose⟩
  have hK0 := Nat.cast_nonneg (α := ℝ) g.K
  have hn0 := Nat.cast_nonneg (α := ℝ) sc.n
  obtain ⟨s1, s2, s3, s4⟩ := grid_sum_range_cost_error_bounds hT hX hA hR hb hK0 hK hn0 hn (by linarith only [hF]) hf
  have hpow : sc.T ^ c = X ^ 8 * R ^ 4 * sc.T ^ 40 := by
    ring
  have hpow' : g.β * sc.T ^ c ≤ (g.β * sc.T) ^ c := by
    rw [mul_pow]
    bound
  have hN : ((g.K * sc.n + 1 : ℕ) : ℝ) = g.K * sc.n + 1 := by push_cast
                                                              ring
  have hN1 : (1 : ℝ) ≤ g.K * sc.n + 1 := le_add_of_nonneg_left (by positivity)
  have hN2 : (g.K : ℝ) * sc.n + 1 ≤ 2 * sc.T ^ 2 := by nlinarith only [hT, hK, hn, hn0, hK0]
  have hs : ((g.K : ℝ) * sc.n + 1) * (R + 2) ≤ 6 * sc.T ^ 2 * R := by nlinarith only [hN2,hR, sq_nonneg sc.T]
  have hlog : 0 ≤ log (2 * (((g.K : ℝ) * sc.n + 1) * (R + 2)) / X⁻¹) := by
    rw [div_inv_eq_mul]
    bound
  have hM := grid_exceptional_weight_cost_bound hT hX hA hR hb hN1 hN2 (by positivity) hs (by positivity) s2
  have hcost := mul_le_mul (w.card_basis_index_le_field_constant.trans hf) hM (by positivity) (by positivity)
  have hcost' : sc.T * (g.β * sc.T ^ 21 * R ^ 3 * X ^ 4) ≤ sc.ω.Λ := by
    refine le_trans ?_ (hpow'.trans hweight)
    rw [hpow]
    calc
      _ = g.β * sc.T ^ 22 * R ^ 3 * X ^ 4 := by ring
      _ ≤ g.β * sc.T ^ 40 * R ^ 4 * X ^ 8 := by gcongr <;> norm_num
      _ = _ := by ring
  let cf : Fin g.K × Fin sc.n → ℝ≥0 := fun p ↦
    a p.2 (g.β * exp ((((p.1 : ℕ) : ℝ) + 1) * g.η)) - a ((p.2 : ℕ) + 1) (g.β * exp ((((p.1 : ℕ) : ℝ) + 1) * g.η))
  obtain ⟨Jsum⟩ := ShuktaAnalyticData.exists_weighted_sum_lift_family w (univ : Finset (Fin g.K × Fin sc.n)) (N := g.K * sc.n + 1)
    (by simp) (by omega) (fun p ↦ initialIndicatorProfile ((p.2 : ℕ) + 1) (g.encodedInput p.1)) cf (fun p ↦ Classical.choice (cell p)) hsupp (by positivity)
    (fun p _ ↦ bounded_decreasing_step_profile p.2.2 measurableSet_Ioc) (fun p _ ↦ tsub_le_self.trans (hleOne _ _)) hR
    (by positivity) (by positivity) (inv_le_one_of_one_le₀ hX1) (by positivity) (delta := A⁻¹ / 10) rfl
    (by grind)
  have heq : (fun m μ ↦ ∑ p ∈ univ,
      cf p * initialIndicatorProfile ((p.2 : ℕ) + 1) (g.encodedInput p.1) m μ) = a := by
    funext m μ
    rw [hg.eq_sum_initial_indicator_profiles ha m μ, sum_product, Fintype.sum_prod_type]
    simp only [sum_range]
    rfl
  have htol1 : (X ^ 4)⁻¹ ≤ (sc.T ^ (4 * d + 4))⁻¹ :=
    inv_anti₀ (by positivity) (by unfold X
                                  rw [← pow_mul]
                                  exact pow_le_pow_right₀ ht (by omega))
  have htol2 : 2 * (sc.T ^ (4 * d + 4))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact le_trans (by linarith) (le_self_pow₀ ht (by omega))
  obtain ⟨J⟩ := (heq ▸ Jsum).enlarge_residue_tolerance w hsupp ha hleOne htol1 htol2 (by
    intro P hP
    rw [div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos q)), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (sc.has_bounded_filtration_support P hP).2 _)
      ?_ (by positivity) (by positivity)) hq
    refine le_trans ?_ ((le_mul_of_one_le_left (by positivity) hb).trans hpow')
    unfold X c
    rw [← pow_mul]
    exact pow_le_pow_right₀ ht (by omega)) (fun P hP ↦
    (mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr P.prop.pos) (sc.has_bounded_filtration_support P hP).2)
      hn0).trans sc.depth_mul_log_endpoint_le)
  have hk := grid_entropy_error_le_three_tenths hT hA
  rw [show A ^ 4 * sc.T ^ 4 = sc.T ^ (4 * d + 4) by ring] at hk
  rw [hN] at J
  refine ⟨(J.mono w (R' := sc.T ^ c) (B' := g.β * sc.T ^ c) (e' := A⁻¹) (ε' := A⁻¹)
    ?_ ?_ ?_ le_rfl ?_).choose⟩
  · exact s1.trans (by unfold R X c
                       rw [← pow_mul, ← pow_add]
                       exact pow_le_pow_right₀ ht (by omega))
  · refine le_trans s2 ?_
    rw [hpow]
    calc
      _ ≤ g.β * sc.T ^ 40 * R ^ 4 * X ^ 8 := by
        gcongr <;> first | exact le_self_pow₀ hX1 (by decide) | norm_num
      _ = _ := by ring
  · linarith only [s3,hk]
  · linarith only [s4]

/-- A uniform exponent for grid lifts gives approximate projective pairs for bounded profiles satisfying the grid and scale conditions. -/
theorem projective_pair_exponent_of_grid_lifts (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (h : HasStepDigitPatternLifts L) :
    ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (β : L ≃ₐ[ℚ] L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (T' : ℝ), sc.T ≤ T' →
    T'⁻¹ ≤ sc.e → w.HasScaledFieldWindow c sc g T' → (g.β * T') ^ c ≤ sc.G → sc.τ ≤ (T' ^ c)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], IsBoundedDecreasingDigitProfile sc.n a → g.IsLogGridStepProfile a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * T') ^ c ≤ q → (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T →
      Nonempty (w.HasApproximateProjectivePair sc β q a) := by
  obtain ⟨c, hc⟩ := h 1
  refine ⟨c + 40, ?_⟩
  intro w β sc g t ht he hw hG htol hinv a q _ ha hg hle hq hlog
  have hT := sc.hundred_le_scale.trans ht
  have ht1 : 1 ≤ t := by linarith
  have hY := (prime_scale_and_order_bounds sc).1
  obtain ⟨⟨-, hstep, hb, hlo, hweight, -, -, -⟩, htr, hf⟩ := id hw
  have hb1 : 1 < g.β := (one_lt_pow₀ (by linarith : 1 < t) (by omega)).trans_le hb
  have hb0 := g.base_scale_pos
  have hbt : 1 < g.β * t := by nlinarith
  have hp : t ^ (c + 40) ≤ (g.β * t) ^ (c + 40) :=
    pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) hb1.le) _
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_basis_index
  have hcard := w.card_basis_index_le_field_constant
  have hdt := hcard.trans ((le_self_pow₀ (hd.trans hcard) (by decide : 10 ≠ 0)).trans hf)
  have hq' := ((le_mul_of_one_le_left (log_natCast_nonneg q) hd).trans hlog).trans ht
  let sc' : DigitApproximationScales :=
    ⟨sc.ω, sc.n, t, t⁻¹, (t⁻¹ / t) ^ 4, t, sc.lo, sc.Y, sc.has_bounded_filtration_support,
      sc.one_le_digit_depth, sc.depth_mul_log_endpoint_le.trans ht, hT, le_rfl, by positivity,
      (one_div t).ge, by positivity, le_rfl, by
    rw [div_inv_eq_mul, ← pow_two, ← pow_mul]
    exact (pow_le_pow_right₀ ht1 (by omega)).trans (hp.trans hweight)⟩
  obtain ⟨J⟩ := hc w β sc' g (hw.prime_window_of_exponent_le w ht1 (by omega : c ≤ c + 40))
    a q ha hg hle ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbt.le (by omega)) (by positivity)).trans hq)
    ((log_le_iff_le_exp (Nat.cast_pos.mpr (NeZero.pos q))).mp hq')
  have htc : t ^ c ≤ t ^ (c + 40) := by bound
  have hB : g.β * t ^ c ≤ sc.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    bound
  have he' : (t ^ 1)⁻¹ ≤ sc.e := by simp_all
  refine ⟨⟨(J.mono w (htc.trans (hp.trans hG)) hB he'
    (htol.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ ht1 (by omega)))) he').choose, htr.prime_support_in_coordinates, ha, hle, ?_, ?_, hlog⟩⟩
  · intro m μ hmem
    obtain ⟨i, hi, hl, hu⟩ : ∃ i < g.K, μ ∈ g.encodedInput i := by
      by_contra! h
      exact hmem (hg.2 m μ h)
    have hstepPos := g.log_step_pos
    have hexp : exp ((i + 1) * g.η) ≤ exp (g.K * g.η) := by gcongr
                                                            exact_mod_cast hi
    refine ⟨hb1.trans_le ((le_mul_of_one_le_right hb0.le (one_le_exp (by positivity))).trans hl.le), ?_⟩
    exact (hu.trans (mul_le_mul_of_nonneg_left (hexp.trans hstep) hb0.le)).trans_lt
      ((lt_self_pow₀ hbt (by omega)).trans_le hlo)
  · refine le_trans ?_ (mul_le_mul hinv hq (by positivity) sc.mismatch_tolerance_pos.le)
    rw [inv_mul_eq_div, le_div_iff₀ hb0]
    have h10 : 10 ≤ g.β * t := by nlinarith
    calc
      _ = sc.Y ^ sc.n * (10 * (g.β * (Fintype.card w.D : ℝ))) := by ring
      _ ≤ sc.Y ^ sc.n * ((g.β * t) * (g.β * t)) := by gcongr
      _ ≤ _ := by
        rw [← sq]
        bound

namespace ShuktaAnalyticData
variable (w : ShuktaAnalyticData L)

/-- Extends the prime-window regime with Galois-field short-interval support and degree-constant bounds. -/
def GaloisWindowRegime (κ : ℕ) (ω : PrimeWeightDistribution) (g : IsScaledIntegral) (Lp m h k Y : ℕ) (ℓ S G wd : ℝ) : Prop :=
  PrimeWindowRegime κ ω g Lp m h k Y ℓ S G wd ∧ w.HasTripleDivisorWindow ω Y (S ^ κ)⁻¹ ∧ w.fieldConstant ≤ ℓ

variable {w} {κ : ℕ} {ω : PrimeWeightDistribution} {g : IsScaledIntegral} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ}

private theorem log_bound_le_mesh_and_scale (hR : w.GaloisWindowRegime κ ω g Lp m h k Y ℓ S G wd) :
    ℓ ≤ m ∧ (1 : ℝ) ≤ m ∧ (m : ℝ) ^ 10 ≤ S := by
  have hC := hR.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hC.m_ge
  refine ⟨?_, hm1, (pow_le_pow_right₀ hm1 (by linarith [hC.exponent_ge_ten])).trans hC.mesh_pow_le_scale⟩
  have h1 : (1 : ℝ) ≤ 200 * ℓ := by linarith [hC.log_bound_ge_two_hundred]
  linarith [hC.log_bound_pow_le_mesh, le_self_pow₀ h1 (by linarith [hC.exponent_ge_ten] : κ ≠ 0)]

theorem GaloisWindowRegime.weight_regularity (hR : w.GaloisWindowRegime κ ω g Lp m h k Y ℓ S G wd) : w.ShiftScaleData ω S G := by
  obtain ⟨hl, -, h⟩ := log_bound_le_mesh_and_scale hR
  exact ⟨hR.1.weight_regularity, hR.2.1.prime_support_in_coordinates,
    (pow_le_pow_left₀ ((Nat.cast_nonneg _).trans w.card_basis_index_le_field_constant)
      (hR.2.2.trans hl) _).trans h⟩

theorem GaloisWindowRegime.mono {κ' : ℕ} (hR : w.GaloisWindowRegime κ' ω g Lp m h k Y ℓ S G wd) (hκ : 10 ≤ κ)
    (hκκ' : κ ≤ κ') : w.GaloisWindowRegime κ ω g Lp m h k Y ℓ S G wd := by
  have hS := hR.1.weight_regularity.1
  refine ⟨hR.1.mono hκ hκκ', ShuktaAnalyticData.HasTripleDivisorWindow.mono w ?_ hR.2.1, hR.2.2⟩
  bound

theorem GaloisWindowRegime.shift_data_of_admissible_modulus (hR : w.GaloisWindowRegime κ ω g Lp m h k Y ℓ S G wd) {n q : ℕ}
    (hq : IsAdmissibleShiftModulus κ ω m ℓ S wd n q) (hd : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ S)
    (ι : Type) [Fintype ι] [DecidableEq ι] :
    w.ShiftData ω S n (fun _ : ι => q) ∧ ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q := by
  obtain ⟨hF, hPositiveMargin⟩ := RegimeBounds.shift_data_of_admissible_modulus hR.1 hq ι
  refine ⟨fun α ↦ ⟨?_, (hF α).2⟩, hPositiveMargin⟩
  exact (mul_le_mul_of_nonneg_left hq.2 (Nat.cast_nonneg _)).trans hd

theorem GaloisWindowRegime.degree_mul_log_sq_le_scale (hR : w.GaloisWindowRegime κ ω g Lp m h k Y ℓ S G wd) :
    (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ S := by
  obtain ⟨hmesh, hm1, hmeshPow⟩ := log_bound_le_mesh_and_scale hR
  have hBasePos : 0 ≤ ℓ := by linarith [hR.1.log_bound_ge_two_hundred]
  have hd := (w.card_basis_index_le_field_constant.trans hR.2.2).trans hmesh
  refine le_trans ?_ ((pow_le_pow_right₀ hm1 (by decide : 4 ≤ 10)).trans hmeshPow)
  rw [show (m : ℝ) ^ 4 = m * (m * (m : ℝ) ^ 2) by ring]
  gcongr

end ShuktaAnalyticData

end ShuktaAnalysis.Field.GaloisShuktaAnalysis

namespace ShuktaAnalysis.Field
open Shukta DigitFiltrations DigitProbabilityLemmas

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

private theorem decode_residue {q m : ℕ} [NeZero q] [NeZero m] b
    (ρ : O →+* ZMod m) (hres : ∃ j, IsUnit (ρ (b j))) (hm : m ≤ q)
    {X : DigitSampleSpace → modularBasisCoordinates D q} {Δ : Type} {Y : DigitSampleSpace → Δ}
    (hx : IsLocallyUniform X) (hy : Loc Y) (h : Indep X Y) :
    ∃ E : DigitSampleSpace → ZMod m, IsLocallyUniform E ∧ Indep (commonRefinement X E) Y ∧
      uniformEventProb (fun o ↦ E o ≠ ρ (liftModularBasisVector b (X o))) ≤ (m : ℝ) / q := by
  obtain ⟨Θ, _, _, _, E, Q, dec, -, hd, hu, hi, he⟩ :=
    exists_uniform_basis_residue_decoder (σ := Unit) b ρ hres (q := fun _ ↦ q) (X := fun _ ↦ X)
      (partition_norm_bound_of_entropy hx) hy
      (h.mono (fun _ _ e ↦ funext fun _ ↦ e) (determined_by_refl Y)) (fun _ ↦ hm)
  refine ⟨E (), (locally_uniform_pair_iff.mp (locally_uniform_comp_equiv hu (Equiv.funUnique Unit (ZMod m × Θ ())))).1, hi.mono ?_ (determined_by_refl Y), le_trans ?_ (he ())⟩
  · grind [IsDeterminedBy]
  · refine measureReal_mono fun o hbad hgood ↦ hbad ?_
    simp_all

theorem exists_uniform_loc_coord_pair (q₁ modQ2 : ℕ) [NeZero q₁] [NeZero modQ2] :
    ∃ (X : DigitSampleSpace → modularBasisCoordinates D q₁) (Y : DigitSampleSpace → modularBasisCoordinates D modQ2), IsLocallyUniform (commonRefinement X Y) ∧ Loc (commonRefinement X Y) := by
  obtain ⟨E, J, -, hE, -⟩ := exists_fresh_uniform_block (modularBasisCoordinates D q₁ × modularBasisCoordinates D modQ2) ∅
  exact ⟨fun ω ↦ (E ω).1, fun ω ↦ (E ω).2, hE, hE.1⟩

theorem uniform_shear_shift (b : Module.Basis D ℤ O) {q₁ modQ2 : ℕ} [NeZero q₁] [NeZero modQ2] {X : DigitSampleSpace → modularBasisCoordinates D q₁}
    {Y : DigitSampleSpace → modularBasisCoordinates D modQ2} (h : IsLocallyUniform (commonRefinement X Y)) (k : O) :
    IsLocallyUniform (fun o => translateModularCoords b (X o) (k * liftModularBasisVector b (Y o))) := by
  obtain ⟨hX, -, hXY⟩ := locally_uniform_pair_iff.mp h
  exact (Indep.shearTransform hX hXY fun y ↦ Equiv.addRight (reduceBasisCoords b q₁ (k * liftModularBasisVector b y))).1

theorem loc_lift_shear_shift (b : Module.Basis D ℤ O) {q₁ modQ2 : ℕ} {X : DigitSampleSpace → modularBasisCoordinates D q₁} {Y : DigitSampleSpace → modularBasisCoordinates D modQ2}
    (h : Loc (commonRefinement X Y)) (k : O) :
    Loc (fun o => liftModularBasisVector b (translateModularCoords b (X o) (k * liftModularBasisVector b (Y o)))) := h.comp fun p ↦ liftModularBasisVector b (translateModularCoords b p.1 (k * liftModularBasisVector b p.2))

/-- Constructs coupled uniform mod-m reductions approximating the 6-shifted variable and the shift variable with small mismatch probability. -/
theorem exists_coupled_mod_reduction_pair (b : Module.Basis D ℤ O) {q₁ modQ2 : ℕ} [NeZero q₁] [NeZero modQ2]
    {X : DigitSampleSpace → modularBasisCoordinates D q₁} {Y : DigitSampleSpace → modularBasisCoordinates D modQ2} (hXY : IsLocallyUniform (commonRefinement X Y)) {m : ℕ} [NeZero m]
    (ρ : O →+* ZMod m) (hρ : ∃ j, IsUnit (ρ (b j))) (hm₁ : m ≤ q₁) (hModLeQ2 : m ≤ modQ2) :
    ∃ E₆ E' : DigitSampleSpace → ZMod m, IsLocallyUniform (commonRefinement E₆ E') ∧
      Indep E' (commonRefinement (fun o => liftModularBasisVector b (translateModularCoords b (X o) (6 * liftModularBasisVector b (Y o)))) E₆) ∧
      uniformEventProb (fun ω => E₆ ω ≠ ρ (liftModularBasisVector b (translateModularCoords b (X ω) (6 * liftModularBasisVector b (Y ω))))) ≤ (m : ℝ) / q₁ ∧
      uniformEventProb (fun ω => E' ω ≠ ρ (liftModularBasisVector b (Y ω))) ≤ (m : ℝ) / modQ2 := by
  obtain ⟨hx, hy, hxy⟩ := locally_uniform_pair_iff.mp hXY
  let Z := fun o ↦ translateModularCoords b (X o) (6 * liftModularBasisVector b (Y o))
  have hz : IsLocallyUniform Z ∧ Indep Z Y := hxy.shearTransform hx
    fun y ↦ Equiv.addRight (reduceBasisCoords b q₁ (6 * liftModularBasisVector b y))
  obtain ⟨E, he, hze, err⟩ := decode_residue b ρ hρ hm₁ hz.1 hy.1 hz.2
  obtain ⟨F, hf, hi, err'⟩ := decode_residue b ρ hρ hModLeQ2 hy (hz.1.1.commonRefinement he.1) hze.symm
  have h := hi.mono (determined_by_pair_right Y F) (determined_by_refl _)
  refine ⟨E, F, locally_uniform_pair_iff.mpr ⟨he, hf, (h.mono (determined_by_refl _) (determined_by_pair_right Z E)).symm⟩,
    h.mono (determined_by_refl _) ?_, err, err'⟩
  grind [IsDeterminedBy]

/-- Packages the linear-combination mismatch bound into the modular approximation predicate for shifts v <= 6. -/
theorem mod_approx_linear_comb_shift (b : Module.Basis D ℤ O) {q₁ modQ2 : ℕ} [NeZero q₁] [NeZero modQ2]
    {X : DigitSampleSpace → modularBasisCoordinates D q₁} {Y : DigitSampleSpace → modularBasisCoordinates D modQ2} (hXY : IsLocallyUniform (commonRefinement X Y)) {m : ℕ} [NeZero m]
    (ρ : O →+* ZMod m) {E₆ E' : DigitSampleSpace → ZMod m} (hE : IsLocallyUniform (commonRefinement E₆ E')) {τ : ℝ}
    (hτ : uniformEventProb (fun ω => E₆ ω ≠ ρ (liftModularBasisVector b (translateModularCoords b (X ω) (6 * liftModularBasisVector b (Y ω))))) +
      uniformEventProb (fun ω => E' ω ≠ ρ (liftModularBasisVector b (Y ω))) + 12 * Fintype.card D * (modQ2 : ℝ) / q₁ ≤ τ) (v : ℕ) (statusFlagWeight : v ≤ 6) :
    IsUniformResidueApproximation ρ τ (fun (_ : Unit) ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω)
      (fun _ ω => liftModularBasisVector b (translateModularCoords b (X ω) (((v : ℤ) : O) * liftModularBasisVector b (Y ω)))) := by
  obtain ⟨hfirst, -, hind⟩ := locally_uniform_pair_iff.mp hE
  refine ⟨partition_norm_bound_of_entropy ((Indep.shearTransform hfirst hind fun e ↦ Equiv.subRight (((6 - v : ℕ) : ZMod m) * e)).1), fun _ ↦ le_trans ?_ hτ⟩
  obtain ⟨hX, -, hi⟩ := locally_uniform_pair_iff.mp hXY
  have wrap : ∀ n : ℕ, n ≤ 6 → uniformEventProb (fun ω ↦ liftModularBasisVector b (translateModularCoords b (X ω) (((n : ℤ) : O) * liftModularBasisVector b (Y ω))) ≠
      liftModularBasisVector b (X ω) + ((n : ℤ) : O) * liftModularBasisVector b (Y ω)) ≤ 6 * Fintype.card D * (modQ2 : ℝ) / q₁ := by
    intro n hn
    refine (prob_lift_translate_ne_add_le b hX (t := fun ω ↦ ((n : ℤ) : O) * liftModularBasisVector b (Y ω))
      (hi.mono (determined_by_refl X) fun _ _ e ↦ by simp_all) (B := 6 * modQ2) (fun o ↦ ?_)).trans ?_
    · refine Finset.sup_le fun j _ ↦ ?_
      rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, liftModularBasisVector,
        Module.Basis.repr_sum_self, smul_eq_mul, Int.natAbs_mul]
      exact Nat.mul_le_mul hn (ZMod.val_lt _).le
    grind
  have h6 := wrap 6 le_rfl
  norm_num only at h6
  open DigitFiltrationStabilizerProjection in
    refine eventProb_le_add_of_covered (event_prob_or_le_add le_rfl le_rfl)
      ((event_prob_or_le_add h6 (wrap v statusFlagWeight)).trans (le_of_eq (by ring))) ?_
  intro o he hw
  push Not at he hw ⊢
  rw [hw.2, he.1, hw.1, he.2, Nat.cast_sub statusFlagWeight]
  simp [map_add, map_natCast, map_ofNat]
  ring

/-- Establishes joint modular approximation and independence for the 6-shifted and 2-shifted lattice variables. -/
theorem coupled_shift_approx_six_two (b : Module.Basis D ℤ O) {q₁ modQ2 : ℕ} [NeZero q₁] [NeZero modQ2]
    {X : DigitSampleSpace → modularBasisCoordinates D q₁} {Y : DigitSampleSpace → modularBasisCoordinates D modQ2} (hXY : IsLocallyUniform (commonRefinement X Y)) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ))
    (ρ : O →+* ZMod ((P : ℕ) ^ 1)) {E₆ E' : DigitSampleSpace → ZMod ((P : ℕ) ^ 1)} (hE : IsLocallyUniform (commonRefinement E₆ E'))
    (hind : Indep E' (commonRefinement (fun o => liftModularBasisVector b (translateModularCoords b (X o) (6 * liftModularBasisVector b (Y o)))) E₆)) {τ : ℝ}
    (hτ : uniformEventProb (fun ω => E₆ ω ≠ ρ (liftModularBasisVector b (translateModularCoords b (X ω) (6 * liftModularBasisVector b (Y ω))))) +
      uniformEventProb (fun ω => E' ω ≠ ρ (liftModularBasisVector b (Y ω))) + 12 * Fintype.card D * (modQ2 : ℝ) / q₁ ≤ τ) :
    IsUniformResidueApproximation ρ τ (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))
        (Sum.elim (fun (_ : Unit) ω => liftModularBasisVector b (translateModularCoords b (X ω) (6 * liftModularBasisVector b (Y ω))))
          (fun (_ : Unit) ω => liftModularBasisVector b (translateModularCoords b (X ω) ((((2 : ℕ) : ℤ) : O) * liftModularBasisVector b (Y ω))))) ∧
      Indep (fun o (_ : Unit) => E₆ o - 4 * E' o)
        (commonRefinement (fun o (_ : Unit) => liftModularBasisVector b (translateModularCoords b (X o) (6 * liftModularBasisVector b (Y o)))) (fun o (_ : Unit) => E₆ o)) := by
  let u := ZMod.unitOfCoprime 4 (Nat.Coprime.pow 2 1 ((Nat.coprime_primes Nat.prime_two P.2).mpr (by omega)))
  have hu : (u : ZMod ((P : ℕ) ^ 1)) = 4 := rfl
  obtain ⟨h6, he, -⟩ := locally_uniform_pair_iff.mp hE
  have hs := Indep.shearTransform he hind fun w ↦ (Units.mulLeft u).trans (Equiv.subLeft w.2)
  refine ⟨⟨uniform_sum_elim_unit_pair (locally_uniform_pair_iff.mpr
    ⟨h6, hs.1, (hs.2.mono (determined_by_refl _) (determined_by_pair_right _ E₆)).symm⟩), ?_⟩, ?_⟩
  · rintro (⟨⟩ | ⟨⟩)
    · exact (le_add_of_nonneg_right (uniform_event_prob_nonneg _)).trans
        ((le_add_of_nonneg_right (by positivity)).trans hτ)
    · have H := (mod_approx_linear_comb_shift b hXY ρ hE hτ 2 (by decide)).2 ()
      simp_all
  · refine hs.2.mono (fun _ _ e ↦ funext fun _ ↦ e) ?_
    grind [IsDeterminedBy]

namespace GaloisShuktaAnalysis
open MetricCone
open ShuktaAnalysis.ShuktaAnalyticData (multi_channel_digit_unit multi_channel_digit_sum_unit)
open PrimeWeightDistribution.HasSmallExceptionalPrimeWeight (mono exists_le_weighted_average)
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

open DigitLiftEquivariance

theorem ShuktaAnalyticData.HasCubicRadiusDigitLift.truncateRange {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → DigitSampleSpace → 𝓞 L} (ht : w.IsRegularShiftedSystem ω S n a V) {B e : ℝ}
    (he : e ≤ 3 / 2) (h : w.HasCubicRadiusDigitLift ω S n a V B e) {ν : ℝ} (hν : 1 ≤ ν) (hNormCapLeScaleSq : ν ≤ S ^ 2)
    (hNormPreservation : ∀ P ∈ ω.S, ∀ E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n), (IsLocallyUniform fun o α => E α o) →
      radialNorm (w.toRationalShuktaData.assembleDigitBox P n (a P) E) ≤ ν) :
    w.HasWeightedRationalDigitLift ω S n a V (20 * ν * Real.sqrt (1 + Real.log (ν * S)) + 2) B (e + 1 / S) := by
  have hS := hreg.1.1
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h
  choose! E hE using fun P hP ↦ (ht.2.2 P hP).2.2.2
  exact w.global_witness_with_bounded_clip_error hreg ht hy (pow_le_pow_right₀ (by linarith) (by decide))
    hν hNormCapLeScaleSq hNormPreservation E (fun P hP ↦ (hE P hP).relax) hf he hfe
    (supported (by positivity) fun P hP ↦ (hd P hP _ (hE P hP)).trans (le_add_of_nonneg_right (sq_nonneg _)))

private theorem base_bound {ω : PrimeWeightDistribution} {S : ℝ} {b : ℕ} (hS : 100 ≤ S)
    (hb : ∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) : S ^ 21 ≤ b := by
  obtain ⟨P, hP⟩ := supportedPrime ω
  exact (le_mul_of_one_le_left (by positivity) (by linarith [show (2 : ℝ) ≤ P by exact_mod_cast P.2.two_le])).trans (hb P hP)

private theorem shift_from_base {w : ShuktaAnalyticData L} {ω S G} {b q : ℕ}
    (hr : w.ShiftScaleData ω S G) (hb : ∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b)
    (hbq : b ≤ q) (hq : log q ≤ 2 * S ^ (1 / 4 : ℝ)) :
    w.ShiftData ω S 1 (fun _ : Unit ↦ q) := by
  have hs := hr.1.1
  have h := w.uniform_field_degree_estimates.hundred
  refine fun _ ↦ ⟨(mul_le_mul w.card_basis_index_le_field_constant hq (log_natCast_nonneg _) (by linarith)).trans
    (GaloisModulusBounds.mul_two_rpow_quarter_le hs (by linarith) hr.2.2), fun P hP ↦ ?_⟩
  refine le_trans ?_ ((hb P hP).trans (Nat.cast_le.mpr hbq))
  have : 1 ≤ S := by linarith
  gcongr <;> norm_num

open ShuktaAnalysis.ShiftedLatticeFiltration (two_mul_log_nat_sqrt_le scaledProfileMass
  scaled_profile_mass_le_two_mul scaled_profile_mass_nonneg IsNormalizedBumpProfile admissible_rescaled_profile_family
  rescaleWeight rescale_weight_div_self trimmed_weight_rescale integral_rescale_weight measurable_trimmed_weight)
open ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShiftedLatticeFiltration (valuation_table_entry_mono)

abbrev HasRescaledTableEntry (w : ShuktaAnalyticData L) (ω) (S l : ℝ)
    (e : ℝ → ℝ≥0) (β) (q : ℕ) [NeZero q] (B err) :=
  w.HasValuationTableEntry ω S 1 (fun (_ : Primes) (_ : Unit) ↦ singleLevelDigitProfile fun μ ↦ e (μ / l)) β (fun _ ↦ q) B err

set_option maxHeartbeats 800000 in
/-- Pass from modulus `√q * b` to `q` and damp the normalized profile once.
The shear estimate uses the rescaled weight, so both masses are converted
back to the normalized coordinates together. -/
private theorem valuation_table_sqrt_amplification_step
    (w : ShuktaAnalyticData L) (ω β S G T l B e) (k b q r : ℕ) [NeZero q] [NeZero r] (a) :
    w.ShiftScaleData ω S G → w.fieldConstant ≤ T → 2 ≤ T → T ^ 43 ≤ S → log S ≤ T → (∀ P ∈ ω.S, log P ≤ T) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → IsNormalizedBumpProfile l a → (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ T ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → b ^ 4 ≤ q →
    log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → e ≤ S ^ (-(1 / 2) : ℝ) → r = Nat.sqrt q * b →
    HasRescaledTableEntry w ω S l a β r B e →
    HasRescaledTableEntry w ω S l (dampedDigitWeight k a) β q
      (B + log (Nat.sqrt q) * (2 * scaledProfileMass l (dampedDigitWeight k a) - scaledProfileMass l a) + l * T ^ 43)
      (e + 10 / S) := by
  intro hr hw hT hc hs hp hl hG ha hlp hk hkT hb hq hlog hB he hrq h Z hZ
  let f := rescaleWeight l a
  let first := fun μ ↦ a (μ / l)
  let trim := fun μ ↦ dampedDigitWeight k a (μ / l)
  let rest := fun μ ↦ (f μ - dampedDigitWeight k f μ) / l.toNNReal
  let Q := Nat.sqrt q
  have hS := hr.1.1
  have hs1 : 1 ≤ S := by linarith
  have hsl : S ≤ l := (le_self_pow₀ hs1 (by decide)).trans hl
  have pos : 0 < l := by linarith
  have hTS : T ≤ S := (le_self_pow₀ (by linarith) (by decide)).trans hc
  have hpow : T ^ 42 ≤ S := by nlinarith
  have hps : ∀ P ∈ ω.S, log P ≤ S := by grind
  have hsupp := hr.2.1
  have hdS := (w.card_basis_index_le_field_constant.trans hw).trans hTS
  have hBasis : Nonempty w.D := Fintype.card_pos_iff.1 w.card_basis_index_pos
  have hb2 : 2 ≤ b := by exact_mod_cast (by linarith [(le_self_pow₀ hs1 (by decide)).trans (base_bound hS hb)] : (2 : ℝ) ≤ b)
  have hQpos : 0 < Q := Nat.sqrt_pos.mpr (NeZero.pos q)
  have : NeZero (q / Q) := ⟨(Nat.div_pos (Nat.sqrt_le_self q) hQpos).ne'⟩
  have hQ : 1 ≤ (Q : ℝ) := by exact_mod_cast hQpos
  have hlogQ : log Q ≤ S ^ (1 / 4 : ℝ) :=
    (log_le_log (by linarith) (Nat.cast_le.mpr (Nat.sqrt_le_self q))).trans hlog
  let W := Z ()
  have hW := locally_uniform_comp_equiv hZ (Equiv.funUnique Unit _)
  obtain ⟨X, Y, hXY, hm⟩ := exists_coord_sqrt_split_coupling (w.binaryFormBasisPolynomial β)
    (k := k) (q' := q / Q) hb2 hq hrq rfl hW
  obtain ⟨huX, huY, hind⟩ := locally_uniform_pair_iff.mp hXY
  have hX := uniform_unit_family huX
  have hqb : (b : ℝ) ≤ q := Nat.cast_le.mpr ((Nat.le_self_pow (by decide) b).trans hq)
  have hshift : w.ShiftData ω S 1 (fun (_ : Unit) ↦ r) := by
    apply shift_from_base hr hb (hrq ▸ Nat.le_mul_of_pos_left b hQpos)
    have := NeZero.pos q
    rw [hrq, Nat.cast_mul, log_mul (by positivity) (by positivity)]
    linarith [log_le_log (by positivity) hqb]
  have A := admissible_rescaled_profile_family hs1 hps ha
  have ht := split_mismatch_prob_le_ratio w (β := β) hs1 hsupp A hshift hX
  have he1 := he.trans (rpow_le_one_of_one_le_of_nonpos hs1 (by norm_num))
  have hfm : Measurable first := ha.1.comp (measurable_id.div_const l)
  have hf1 : ∀ μ, first μ ≤ 1 := fun _ ↦ ha.2.1 _
  have clip := (h (fun _ ↦ X) hX).truncateRange hr ht (by linarith) (ν := sqrt T)
    (one_le_sqrt.2 (by linarith))
    (sqrt_le_iff.2 ⟨by positivity, by nlinarith [le_self_pow₀ hs1 (by decide : 4 ≠ 0)]⟩)
    (fun P H E hE ↦ by
      have hU := IsLocallyUniform.trivialObject hE ()
      rw [multi_channel_digit_unit,
        w.toRationalShuktaData.special_fiber_digit_level_one (ω.seven_le_supported_prime P H) hfm ⟨1, hf1⟩ hU]
      exact (w.toRationalShuktaData.radial_norm_single_digit_le P hfm hf1
        (DigitCombination.uniform_digit_of_lt_length hU Nat.one_pos)).trans (sqrt_le_sqrt (hp P H)))
  obtain ⟨y, g, hy, hg, hsum, approx⟩ := clip
  have hmb (P : Primes) (H : P ∈ ω.S) : (P : ℕ) ^ 1 ≤ b := by
    rw [pow_one]
    exact_mod_cast (by nlinarith only [(Nat.cast_pos.mpr P.prop.pos : (0 : ℝ) < P), one_le_pow₀ hs1 (n := 21), hb P H] : (P : ℝ) ≤ b)
  choose! D F hu hi h3 h4 h5 using fun (P : Primes) H ↦
    hm ((P : ℕ) ^ 1) (hmb P H) (w.primePowerResidueHom P (hsupp H) 1)
  have reductions (P : Primes) (H : P ∈ ω.S) :
      w.IsApproximateUniformReduction P 1 (matrixDefectLogSum S) (D P) (w.liftBasisVariable β W) ∧
      w.IsApproximateUniformReduction P 1 (matrixDefectLogSum S) (F P) (w.liftBasisVariable β Y) ∧
      ∀ v : ℕ, v < k → w.IsApproximateUniformReduction P 1 (matrixDefectLogSum S)
        (fun o ↦ D P o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * F P o)
        (w.liftBasisVariable β (w.translateBasisVariable β X fun o ↦ -(v : 𝓞 L) * w.liftBasisVariable β Y o)) := by
    have hp0 : (0 : ℝ) < P := Nat.cast_pos.mpr P.prop.pos
    have hkp := (hkT.trans (pow_le_pow_left₀ (by linarith) (hTS.trans hsl) 2)).trans (hlp P H)
    have bound := fun {b x : ℝ} (hb : 8 * (P : ℝ) * S ^ 21 ≤ b) ↦
      GaloisModulusBounds.mul_div_base_le_inv_pow_twenty (x := x) hs1 hp0 hb (by positivity) hdS
    have hread := w.prime_power_residue_eq_tower_hom (hsupp H) 1
    obtain ⟨hx, hy, hxy⟩ := locally_uniform_pair_iff.mp (hu P H)
    refine ⟨⟨hx, ?_⟩, ⟨hy, ?_⟩, fun v hv ↦ ⟨?_, ?_⟩⟩
    · simp only [hread]
      refine (h3 P H).trans ?_
      grind [matrixDefectLogSum]
    · simp only [hread]
      refine (h4 P H).trans ?_
      grind [matrixDefectLogSum]
    · exact (Indep.shearTransform hx hxy fun y ↦ Equiv.subRight (((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * y)).1
    · simp only [hread]
      have hv' := h5 P H v hv.le
      simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_natCast, pow_one] at hv'
      exact hv'.trans (bound (hb P H) (by positivity) (by linarith))
  have mf : Measurable f := measurable_const.mul hfm
  -- The same shear nodes control the degree and the reduction errors.
  have h40 : T ^ 40 ≤ S := (pow_le_pow_right₀ (by linarith) (by decide : 40 ≤ 42)).trans hpow
  have hcard : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_basis_index
  have hdc := w.card_basis_index_le_field_constant
  have hl1 := hs1.trans hsl
  have hk1 : 1 ≤ k := by omega
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨z, N, hz, hzint, hN, hzmean, hzdeg, hzdist⟩ := exists_scaled_grid_approx_of_is_rat w hy hl1
  let R := N + 1
  have hbound : PolynomialFiltrations.IsBoundedIntegralFiltration z R := by
    refine ⟨hzint.1, top_unique ?_, bot_unique ?_⟩
    · rw [← hzint.2.1]
      exact z.anti (by grind)
    · rw [← hzint.2.2]
      exact z.anti (by simp [R])
  have hR1 : (1 : ℝ) ≤ R := by simp [R]
  have hR : (R : ℝ) ≤ 100 * l * T ^ 2 + 4 := by
    unfold R
    push_cast
    linarith only [hN, mul_le_mul_of_nonneg_left (StepArithmetic.sqrt_log_degree_radius_le hS hT hs) pos.le]
  choose act hact _ using fun v : Fin k ↦ exists_rename_by_dependent_equiv huX hind fun y ↦
    Equiv.addRight (reduceBasisCoords (w.binaryFormBasisPolynomial β) r
      (-((v : ℕ) : 𝓞 L) * liftModularBasisVector (w.binaryFormBasisPolynomial β) y))
  let E := GaloisShearNodes.mkShearNodeFamily w hk1 (fun v ↦ act v • z) R
    (fun v ↦ w.finitely_generated_act_on_filtration _ hz)
    (fun v ↦ Shukta.PrimeLocalFiltrationGeometry.CenteredFiltrationEstimates.scale_bounded_filtration_discrete_sum hbound _)
  have hmatrix : ∀ v, E.integralNodeMatrices v = !![1, ((v : ℕ) : 𝓞 L); 0, 1] := fun _ ↦ rfl
  have hrad : ∀ v, E.R v = R := fun _ ↦ rfl
  have htotal : (E.totalWindowRadius : ℝ) = k * R := by
    simp [PolynomialFiltrations.DivisorFiltrationData.totalWindowRadius, hrad]
  have hdeg : ∀ v, w.numberFieldFiltrationDegree (E.z v) = w.numberFieldFiltrationDegree z := fun v ↦ by
    change w.numberFieldFiltrationDegree (act v • z) = _
    rw [FilteredSubspaceSystem.smul_eq_act_on_filtration, w.filtration_degree_renaming_eq _ hz]
  have hB0 := (RationalFiltrations.number_field_filtration_degree_nonneg _ hy.fin).trans hy.ht
  have hbudget := GaloisShearNodes.shear_node_reduction_budget_le w E hk1 hQpos htotal rfl hdeg hzdeg
    (by positivity) (by linarith)
  have hex := small_exceptional_weight_node_red w ω hsupp E Q hbudget
  have hsmall := GaloisStepArithmetic.galois_exceptional_weight_le_inv_pow hS hr.1.2.1 hr.1.2.2.2
    h40 hT (by linarith) hkT hR1 hR hl1 hG hB hQ hlogQ (Nat.cast_nonneg _) hdc hr.2.2
  rw [htotal] at hex
  have good := mono ω hex hsmall (fun _ _ h ↦ h)
  have hhalf : (S ^ 9)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) ((by linarith : 2 ≤ S).trans (le_self_pow₀ hs1 (by decide)))
  obtain ⟨p, hpChosen, hgood, herr⟩ := exists_le_weighted_average
    ω good (by linarith) g hg hsum
  have hgp : g p ≤ 4 * S ^ (-(1 / 2) : ℝ) := by
    have hnn := (sum_nonneg fun P _ ↦ mul_nonneg (ω.nonneg P) (hg P)).trans hsum
    refine herr.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [hnn, hhalf, he, StepArithmetic.inv_scale_le_rpow_neg_half hs1]
  have sizes := fun P hP ↦ prime_step_parameter_bounds hS hT h40 hl (hlp P hP) (hp P hP) hk3 hkT
  have estimate := fun P hP ↦ local_shear_node_reduction_estimate w (hsupp hP) hk
    (by exact_mod_cast (sizes P hP).1) mf hl1
    (fun x ↦ by
      simp only [f, rescaleWeight, coe_mul, coe_toNNReal l pos.le]
      bound)
    (fun x h ↦ by
      simp only [f, rescaleWeight, coe_mul, coe_toNNReal l pos.le, mul_comm l]
      exact (le_div_iff₀ pos).mp (ha.2.2.1 _ (div_nonneg h pos.le)))
    (fun x h ↦ by
      obtain ⟨lo, hi⟩ := ha.2.2.2 (x / l) (right_ne_zero_of_mul h)
      exact ⟨(div_le_div_iff_of_pos_right pos).mp lo, (div_le_iff₀ pos).mp hi⟩)
    (sizes P hP).2.1 (sizes P hP).2.2.1 huX.1 huY.1
    (hg P) (fun U hU ↦ by
      have hh := approx P hP (fun _ ↦ U) ⟨uniform_unit_family hU.1, fun _ ↦ hU.2⟩
      rw [multi_channel_digit_unit,
        w.toRationalShuktaData.special_fiber_digit_level_one (ω.seven_le_supported_prime P hP) hfm ⟨1, hf1⟩ hU.1] at hh
      simpa only [f, rescale_weight_div_self pos] using hh)
    hzdist act hact E (fun _ ↦ rfl) hmatrix hrad hQpos
  -- Center the evaluated filtration and divide by the total dilation.
  obtain ⟨heval, hint, hmean⟩ := GaloisShearNodes.shear_node_eval_fg_and_mean w E hmatrix hQpos
  have hmean' : |(E.evaluationFiber ((Q : L), 1)).slopeMoment| ≤ 2 * k := by
    have heq : ∀ v, (E.z v).slopeMoment = z.slopeMoment := fun v ↦ by
      change (act v • z).slopeMoment = _
      rw [FilteredSubspaceSystem.smul_eq_act_on_filtration, FilteredSubspaceSystem.filtration_action_preserves_mean]
    rw [hmean, sum_congr rfl (fun v _ ↦ heq v), sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, abs_mul, Nat.abs_cast, mul_comm 2]
    bound
  have center := Ext.IsRat.smul (Ext.IsRat.centerBySlopeMoment heval
    (bounded_slope_range_of_integral_grid hint)) (((k : ℝ≥0) * l.toNNReal)⁻¹)
  rw [← ValuedFiltration.centered_filtration_smul, NNReal.coe_inv, coe_mul, NNReal.coe_natCast,
    coe_toNNReal _ pos.le] at center
  have hkl : (0 : ℝ) < k * l := by positivity
  have huRat := center.mono (R' := S ^ 7)
    (B' := B + log Q * (2 * (∫ μ, (dampedDigitWeight k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * T ^ 42)
    (by
      rw [htotal, inv_mul_eq_div, div_le_iff₀ hkl]
      linarith only [hmean', mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg k : (0 : ℝ) ≤ k),
        mul_le_mul_of_nonneg_left hl1 (by positivity : 0 ≤ (6 : ℝ) * k),
        mul_le_mul_of_nonneg_left (sizes p hpChosen).2.2.2.2 hkl.le])
    (by
      have hsum' : ∑ v, w.numberFieldFiltrationDegree (E.z v) ≤ k * (l * B) := by
        simp only [hdeg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        bound
      have hlogl := (log_le_log pos ((le_self_pow₀ hl1 (by decide)).trans (hlp p hpChosen))).trans (hp p hpChosen)
      have cost := GaloisStepArithmetic.galois_step_degree_overhead_le hS hT hpow hl hlogl
        (hg p) hgp (log_nonneg hQ) hlogQ hk3 hkT hR1 hR hcard hdc hw
      have hval := w.uniform_field_degree_estimates.shear_evaluation_degree_bound E hk1
        (by omega : 1 ≤ R) hQpos hrad rfl hmatrix
      have hlocal := (estimate p hpChosen (by simpa only [Int.cast_neg] using hgood (hsupp hpChosen))
        (hu p hpChosen) ((reductions p hpChosen).2.2)).2
      simp only [Int.cast_natCast, Int.cast_neg, Int.cast_one] at hlocal
      generalize (∫ μ, (dampedDigitWeight k f μ : ℝ)) = A at hlocal ⊢
      generalize (∫ μ, (f μ : ℝ)) = Bf at hlocal ⊢
      rw [div_le_iff₀ hkl] at cost
      rw [inv_mul_eq_div, div_le_iff₀ hkl, add_mul, add_mul,
        show log Q * (2 * A / l - Bf / l) * (k * l) = log Q * (k * (2 * A - Bf)) by field_simp]
      linarith only [hsum', hval, cost, mul_le_mul_of_nonneg_left hlocal (log_nonneg hQ)])
  -- Damping commutes with rescaling. Convert both integrals in the degree bound.
  have mass : 2 * (∫ μ, (dampedDigitWeight k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l =
      2 * scaledProfileMass l (dampedDigitWeight k a) - scaledProfileMass l a := by
    unfold f
    rw [trimmed_weight_rescale pos, integral_rescale_weight pos, integral_rescale_weight pos]
    unfold scaledProfileMass
    field_simp
  rw [mass] at huRat
  have htrim : (fun μ ↦ dampedDigitWeight k f μ / l.toNNReal) = trim := by
    unfold f
    rw [trimmed_weight_rescale pos]
    exact funext (rescale_weight_div_self pos _)
  have ha' := ha.dampedDigitWeight k
  have mt : Measurable trim := ha'.1.comp (measurable_id.div_const l)
  have ht1 : ∀ μ, trim μ ≤ 1 := fun _ ↦ ha'.2.1 _
  have mr : Measurable rest := (mf.sub (measurable_trimmed_weight k mf)).div_const _
  have hrest : ∀ μ, rest μ ≤ 1 := fun μ ↦
    (div_le_div_of_nonneg_right tsub_le_self bot_le).trans ((rescale_weight_div_self pos a μ).trans_le (hf1 μ))
  have At := admissible_rescaled_profile_family hs1 hps ha'
  have Ar := admissible_prime_weight_family mr zero_le_one (fun μ ↦ by exact_mod_cast hrest μ) hs1 le_rfl hs1 At.2.2
  let V := Sum.elim (fun _ : Unit ↦ w.liftBasisVariable β W) (fun _ : Unit ↦ w.liftBasisVariable β Y)
  let profiles := fun _ : Primes ↦ Sum.elim (fun _ : Unit ↦ singleLevelDigitProfile trim)
    (fun _ : Unit ↦ singleLevelDigitProfile rest)
  let pair := fun P : Primes ↦ Sum.elim (fun _ : Unit ↦ D P) (fun _ : Unit ↦ F P)
  have hpairs : ∀ P ∈ ω.S, w.IsApproximateUniformResidueFamily P 1 (matrixDefectLogSum S) (pair P) V :=
    fun P H ↦ ⟨uniform_sum_elim_unit_pair (hu P H), fun i ↦ by
      cases i
      · exact (reductions P H).1.2
      · exact (reductions P H).2.1.2⟩
  have hloc := w.local_lift_modular_basis_variable (β := β) hW.1
  have regular : w.IsRegularShiftedSystem ω S 1 profiles V := by
    refine ⟨?_, by simp
                   linarith, fun P H ↦ ⟨?_, ?_, At.2.2 P H, pair P, hpairs P H⟩⟩
    · rintro (_ | _)
      · exact hloc
      · exact w.local_lift_modular_basis_variable β huY.1
    · rintro (i | i)
      · exact (At.1 P H).1 i
      · exact (Ar.1 P H).1 i
    · rintro (i | i)
      · exact (At.1 P H).2 i
      · exact (Ar.1 P H).2 i
  have regTrim := split_mismatch_prob_le_ratio w (β := β) hs1 hsupp At
    (shift_from_base hr hb ((Nat.le_self_pow (by decide) b).trans hq) (by linarith [log_natCast_nonneg q])) hZ
  have h7 : 7 / S ≤ 1 / 10 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]
                                 linarith
  have h1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100) hS
  have lift := w.valuation_witness_of_approx_reductions hr regular huRat le_rfl pair
    (fun P H ↦ (hpairs P H).relax) hg (by linarith)
    (hsum.trans (le_add_of_nonneg_right (by positivity : 0 ≤ 7 / S))) (by
      refine mono ω good (by simp) fun P H h ↦ ?_
      rw [multi_channel_digit_sum_unit]
      dsimp only [pair, profiles, Sum.elim_inl, Sum.elim_inr]
      rw [w.toRationalShuktaData.special_fiber_digit_level_one (ω.seven_le_supported_prime P H) mt ⟨1, ht1⟩ (locally_uniform_fst_of_pair (hu P H)),
        w.toRationalShuktaData.special_fiber_digit_level_one (ω.seven_le_supported_prime P H) mr ⟨1, hrest⟩ (locally_uniform_snd_of_pair (hu P H)), inv_pow]
      have hlocal := (estimate P H (by simpa only [Int.cast_neg] using h (hsupp H)) (hu P H) ((reductions P H).2.2)).1
      simp only [Int.cast_natCast, Int.cast_one, htrim] at hlocal
      exact hlocal.trans (add_le_add le_rfl (sizes P H).2.2.2.1))
  have hdrop := lift.drop (a := fun _ (_ : Unit) ↦ singleLevelDigitProfile trim)
    (a' := fun _ (_ : Unit) ↦ singleLevelDigitProfile rest)
    (V := fun _ ↦ w.liftBasisVariable β W) (V' := fun _ ↦ w.liftBasisVariable β Y)
    hr regular regTrim (fun P H ↦ by
      refine ⟨fun _ ↦ D P, fun _ ↦ F P, hpairs P H, (hi P H).mono (fun _ _ h ↦ funext fun _ ↦ h) ?_⟩
      intro x y h
      exact Prod.ext (funext fun _ ↦ congrArg (liftModularBasisVector (w.binaryFormBasisPolynomial β))
        (congrArg Prod.fst h)) (funext fun _ ↦ congrArg Prod.snd h)) (by
        have h0 := log_nonneg hQ
        have h2 := StepArithmetic.two_mul_scale_rpow_quarter_le (S := S) (by linarith)
        linarith only [hG, hB, mul_le_mul_of_nonneg_left hsl pos.le, mul_le_mul_of_nonneg_left hpow pos.le,
          mul_le_mul_of_nonneg_left (show 2 * log Q ≤ S by linarith) pos.le,
          mul_le_mul_of_nonneg_left (scaled_profile_mass_le_two_mul pos ha') h0,
          mul_nonneg h0 (scaled_profile_mass_nonneg pos.le a)]) (by linarith)
  refine hdrop.mono ?_ (le_of_eq (by ring))
  linarith only [(pow_le_pow_right₀ hs1 (by decide : 30 ≤ 60)).trans hl,
    le_mul_of_one_le_right pos.le (one_le_pow₀ (by linarith) : 1 ≤ T ^ 42),
    mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ l * T ^ 42)]

theorem table_entry_modulus_bootstrap (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (β : L ≃ₐ[ℚ] L) (S G fixedEntryIndex l : ℝ) (b : ℕ) [NeZero b]
    (e₀ : ℝ → ℝ≥0),
    w.ShiftScaleData ω S G → w.fieldConstant ≤ fixedEntryIndex → 100 ≤ fixedEntryIndex → Real.log S ≤ fixedEntryIndex → (∀ P ∈ ω.S, Real.log P ≤ fixedEntryIndex) →
    fixedEntryIndex ^ c ≤ S ^ (1 / 4 : ℝ) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → (∀ P ∈ ω.S, l ^ 2 ≤ P) →
    Measurable e₀ → (∀ x, e₀ x ≤ 1) → (∀ x, 0 ≤ x → (e₀ x : ℝ) ≤ x) → (∀ x, e₀ x ≠ 0 → x ∈ Set.Icc (1 / l) 2) →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * fixedEntryIndex →
    w.HasValuationTableEntry ω S 1 (fun _ (_ : Unit) => singleLevelDigitProfile fun μ => e₀ (μ / l)) β (fun _ => b ^ 6)
      (l * fixedEntryIndex ^ c₀) (fixedEntryIndex ^ c₀ / S) →
    ∀ (q : ℕ) [NeZero q], w.ShiftData ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
      w.HasValuationTableEntry ω S 1 (fun _ (_ : Unit) => singleLevelDigitProfile fun μ => iteratedTrimProfile fixedEntryIndex e₀ (μ / l)) β
        (fun _ => q) (l * (∫ x, (iteratedTrimProfile fixedEntryIndex e₀ x : ℝ)) * Real.log q + l * fixedEntryIndex ^ c) (fixedEntryIndex ^ c / S) := by
  refine ⟨max c₀ 43 + 5, ?_⟩
  intro w ω β S G T l b _ f hr hw hT hs hp hc hl hG hP hm h1 hx hf hb hbT hbase q _ _ hbq hq
  have hS := hr.1.1
  have hb0 := NeZero.pos b
  have hs1 : 1 ≤ S := by linarith
  have ht : 1 ≤ T := by linarith
  have hsl : S ≤ l := (le_self_pow₀ hs1 (by decide)).trans hl
  have pos : 0 < l := by linarith
  have hi : (bootstrapIterCount T : ℝ) < 4 * T + 1 := Nat.ceil_lt_add_one (by linarith)
  have hU : 400 * T + T ^ 43 ≤ T ^ (max c₀ 43 + 3) := by
    have h3 : T ^ 43 * T ^ 2 ≤ T ^ (max c₀ 43 + 3) := by rw [← pow_add]
                                                         bound
    nlinarith only [h3, le_self_pow₀ ht (by decide : 43 ≠ 0), pow_pos (by linarith : (0 : ℝ) < T) 43,
      (by nlinarith : (401 : ℝ) ≤ T ^ 2)]
  have hNU : (2 * bootstrapIterCount T + 2) * T ^ (max c₀ 43 + 3) ≤ T ^ (max c₀ 43 + 5) := by
    rw [show max c₀ 43 + 5 = 2 + (max c₀ 43 + 3) by omega, pow_add T 2]
    gcongr
    nlinarith
  have hR : 3 * S ^ (1 / 4 : ℝ) ≤ S := by
    have hs : 100 ≤ S ^ (1 / 4 : ℝ) := hT.trans ((le_self_pow₀ ht (by omega)).trans hc)
    have h4 : (S ^ (1 / 4 : ℝ)) ^ 4 = S := by
      rw [← rpow_natCast, ← rpow_mul (by positivity : 0 ≤ S)]
      norm_num
    nlinarith only [hs, h4, pow_le_pow_right₀ (by linarith : 1 ≤ S ^ (1 / 4 : ℝ)) (by decide : 2 ≤ 4)]
  set N := bootstrapIterCount T
  let K := bootstrapTrimArity T
  set U := T ^ (max c₀ 43 + 3)
  set R := S ^ (1 / 4 : ℝ)
  have hUp : 0 < U := by positivity
  have limit : ∀ {x : ℝ}, x ≤ 2 * N + 1 → (x + 1) * U ≤ T ^ (max c₀ 43 + 5) :=
    fun h ↦ le_trans (mul_le_mul_of_nonneg_right (by linarith) hUp.le) hNU
  have hUR : U ≤ R := by nlinarith
  have hpow : 0 < T ^ 43 := by positivity
  have h6 : 6 * log b ≤ R := by linarith
  have hblog : 1 ≤ log b := (le_log_iff_exp_le (by positivity)).2
    (by linarith [exp_one_lt_d9, (le_self_pow₀ hs1 (by decide)).trans (base_bound hS hb)])
  have hn : 4 * T ≤ N := Nat.le_ceil _
  have hK : (K : ℝ) ≤ T ^ 2 := by
    change ((20 * N : ℕ) : ℝ) ≤ _
    push_cast
    nlinarith
  have hk : 3 ≤ K := by
    have : 0 < N := Nat.ceil_pos.mpr (by positivity)
    change 3 ≤ 20 * N
    omega
  have reach : log q ≤ 2 ^ N * (2 * log b) + 2 * log b := by
    have h2 : R ≤ 2 ^ N := by
      unfold R
      rw [rpow_def_of_pos (by positivity : 0 < S), ← exp_log (by norm_num : (0 : ℝ) < 2),
        ← exp_nat_mul]
      exact exp_le_exp.mpr (by nlinarith only [hn,hs,hT,log_two_gt_d9])
    nlinarith only [hq,h2,hblog,show (0 : ℝ) ≤ 2 ^ N by positivity]
  let e := fun n ↦ (dampedDigitWeight K)^[n] f
  have he (n) : IsNormalizedBumpProfile l (e n) :=
    (show IsNormalizedBumpProfile l f from ⟨hm, h1, hx, hf⟩).iterate K n
  let M := fun n ↦ scaledProfileMass l (e n)
  have m0 (n) : 0 ≤ M n := scaled_profile_mass_nonneg pos.le _
  have m2 (n) : M n ≤ 2 * l := scaled_profile_mass_le_two_mul pos (he n)
  -- One unit of x pays for one modulus change. The mass term tracks the current profile.
  let B := fun n (r : ℕ) (x : ℝ) ↦ M n * log r + l * ((x + 1) * U)
  let E := fun x : ℝ ↦ (x + 1) * U / S
  let P := fun n r x ↦ ∀ [NeZero r], HasRescaledTableEntry w ω S l (e n) β r (B n r x) (E x)
  have cost (n r : ℕ) (x : ℝ) [NeZero r] (h : log r ≤ R) (hu : x ≤ 2 * N + 1) : B n r x ≤ l * S := by
    have h0 := log_nonneg (show (1 : ℝ) ≤ r by exact_mod_cast NeZero.pos r)
    unfold B
    linarith only [mul_le_mul (m2 n) h h0 (by positivity), mul_le_mul_of_nonneg_left ((limit hu).trans hc) pos.le,
      mul_le_mul_of_nonneg_left hR pos.le]
  have err {x : ℝ} (hu : x ≤ 2 * N + 1) : E x ≤ S ^ (-(1 / 2) : ℝ) := by
    unfold E
    rw [div_le_iff₀ (by positivity : 0 < S), ← rpow_add_one (by positivity : S ≠ 0)]
    exact ((limit hu).trans hc).trans (rpow_le_rpow_of_exponent_le hs1 (by norm_num))
  have errStep (x) : E x + 10 / S ≤ E (x + 1) := by
    unfold E
    rw [← add_div]
    bound
  have hq6 : log ((b ^ 6 : ℕ) : ℝ) = 6 * log b := by simp
  have main : ∀ n ≤ N, ∀ q, b ≤ q → log q ≤ R → log q ≤ 2 ^ n * (2 * log b) + 2 * log b →
      P n q (2 * n + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn q hbq hqR hlog
      have large : ∀ r : ℕ, b ^ 4 ≤ r → log r ≤ R →
          (r = b ^ 6 ∨ b ^ 4 < r ∧ log r ≤ 2 ^ n * (2 * log b) + 2 * log b) → P n r (2 * n) := by
        intro r h4 hrR hrn
        cases n with
        | zero =>
          rcases hrn with rfl | ⟨hlt, h⟩
          · simp only [Nat.cast_zero, mul_zero]
            intro _
            have h0 : T ^ c₀ ≤ U := pow_le_pow_right₀ ht (by omega)
            refine valuation_table_entry_mono w hbase ?_ ?_
            · unfold B
              rw [hq6]
              nlinarith only [m0 0,h0,hblog,pos]
            bound
          · have := log_lt_log (by positivity : 0 < ((b ^ 4 : ℕ) : ℝ))
              (Nat.cast_lt.mpr hlt)
            simp [log_pow] at this h
            linarith
        | succ n =>
          have hsr := Nat.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) h4)
          have : NeZero (Nat.sqrt r) := ⟨hsr.ne'⟩
          have hlog' : log ((Nat.sqrt r * b : ℕ) : ℝ) = log (Nat.sqrt r) + log b := by
            rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]
          have hsq := two_mul_log_nat_sqrt_le r
          have H := ih n (by omega) (by omega) _ (Nat.le_mul_of_pos_left _ hsr) (by linarith) (by
            rw [hlog']
            rcases hrn with rfl | ⟨-, h⟩
            · rw [hq6] at hsq
              nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]
            · rw [pow_succ] at h
              linarith)
          intro _
          have hu : 2 * (n : ℝ) + 1 ≤ 2 * N + 1 := by norm_cast
                                                      omega
          have hh := valuation_table_sqrt_amplification_step w ω β S G T l _ _ K b r (Nat.sqrt r * b) (e n) hr hw (by linarith) (by linarith) hs hp hl hG
            (he n) hP hk hK hb h4 hrR (cost n _ _ (by linarith) hu) (err hu) rfl H
          have eq : e (n + 1) = dampedDigitWeight K (e n) := Function.iterate_succ_apply' _ _ _
          rw [← eq] at hh
          refine valuation_table_entry_mono w hh ?_ ?_
          · change B n _ _ + log (Nat.sqrt r) * (2 * M (n + 1) - M n) + _ ≤ B (n + 1) r _
            unfold B
            rw [hlog']
            push_cast
            linarith only [pos, mul_le_mul_of_nonneg_left hT pos.le, mul_le_mul (m2 n) hbT (by linarith) (by positivity),
              mul_le_mul_of_nonneg_left hsq (m0 (n+1)), mul_le_mul_of_nonneg_left hU pos.le]
          · push_cast
            convert errStep (2 * n + 1) using 2
            ring
      rcases le_or_gt q (b ^ 4) with h | h
      · have hr6 := hq6.trans_le h6
        have H := large _ (Nat.pow_le_pow_right hb0 (by decide)) hr6 (.inl rfl)
        intro _
        have hlo := log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast NeZero.pos q)
        have hu : 2 * (n : ℝ) ≤ 2 * N + 1 := by linarith [show (n : ℝ) ≤ N from Nat.cast_le.mpr hn]
        have hs20 : S ^ 20 ≤ (b : ℝ) ^ 2 :=
          ((pow_le_pow_right₀ hs1 (by decide : 20 ≤ 21)).trans (base_bound hS hb)).trans
            (le_self_pow₀ (by exact_mod_cast hb0) (by decide))
        have hh := ShuktaAnalyticData.HasValuationTableEntry.exists_three_step_width_amplification hr
          (admissible_rescaled_profile_family hs1 (fun p h ↦ by linarith [hp p h]) (he n)) (by simp
                                                                                               linarith)
          (shift_from_base hr hb (Nat.le_self_pow (by decide : 6 ≠ 0) b) (by linarith))
          (shift_from_base hr hb hbq (by linarith))
          (fun _ ↦ by push_cast
                      rw [show (b : ℝ) ^ 6 = (b : ℝ) ^ 4 * b ^ 2 by ring]
                      gcongr
                      exact_mod_cast h)
          ((cost n _ _ hr6 hu).trans (by nlinarith only [pos,hG,hsl]))
          ((err hu).trans (rpow_le_one_of_one_le_of_nonpos hs1 (by norm_num))) H
        refine valuation_table_entry_mono w hh ?_ (le_trans (add_le_add le_rfl
          (div_le_div_of_nonneg_right (by norm_num) (by positivity))) (errStep _))
        unfold B
        rw [hq6]
        have h30 := (pow_le_pow_right₀ hs1 (by decide : 30 ≤ 60)).trans hl
        linarith only [h30, mul_pos pos hpow, pos, mul_le_mul_of_nonneg_left hT pos.le, mul_le_mul (m2 n) hbT (by linarith) (by positivity), mul_nonneg (m0 n) hlo,
          mul_le_mul_of_nonneg_left hU pos.le]
      · intro _
        refine valuation_table_entry_mono w (large q h.le hqR (.inr ⟨h, hlog⟩)) ?_ (le_trans (le_add_of_nonneg_right (by positivity)) (errStep _))
        bound
  have hlim := limit (x := 2 * N + 1) le_rfl
  exact valuation_table_entry_mono w (main N le_rfl q hbq hq reach) (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlim pos.le))
    (div_le_div_of_nonneg_right hlim (by positivity))

/-- Projects a two-component shifted-system bound onto the first component when the second reduction variable is independent. -/
theorem ShuktaAnalyticData.hasValuationTableEntry_of_indep_split {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G)
    {β : L ≃ₐ[ℚ] L} {q₁ : ℕ} [NeZero q₁] (hFieldAdmissible : w.ShiftData ω S 1 (fun _ : Unit => q₁)) {Z : DigitSampleSpace → modularBasisCoordinates w.D q₁}
    (integerNodeProjectiveConv : IsLocallyUniform Z) {V₂ : DigitSampleSpace → 𝓞 L} (hV₂ : Loc V₂) {f g : Nat.Primes → ℝ → ℝ≥0}
    (hAdmFirstProfile : HasBoundedPrimeDigitProfiles ω S 1 (fun P (_ : Unit) => singleLevelDigitProfile (f P)))
    (hst : HasBoundedPrimeDigitProfiles ω S 1 (fun P => Sum.elim (fun (_ : Unit) => singleLevelDigitProfile (f P)) (fun (_ : Unit) => singleLevelDigitProfile (g P))))
    (hind : ∀ P ∈ ω.S, ∃ (E E' : Unit → DigitSampleSpace → ZMod ((P : ℕ) ^ 1)),
      w.IsApproximateUniformResidueFamily P 1 (matrixDefectLogSum S) (Sum.elim E E') (Sum.elim (fun _ => w.liftBasisVariable β Z) (fun _ => V₂)) ∧
        Indep (fun o α => E' α o) (commonRefinement (fun o (_ : Unit) => w.liftBasisVariable β Z o) (fun o α => E α o)))
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1)
    (h : w.HasCubicRadiusDigitLift ω S 1 (fun P => Sum.elim (fun (_ : Unit) => singleLevelDigitProfile (f P)) (fun (_ : Unit) => singleLevelDigitProfile (g P)))
      (Sum.elim (fun _ => w.liftBasisVariable β Z) (fun _ => V₂)) B e) :
    w.HasValuationTableEntry ω S 1 (fun P (_ : Unit) => singleLevelDigitProfile (f P)) β (fun _ => q₁) (B + S ^ 30) (e + 1 / S) := by
  have hS : 1 ≤ S := by linarith [hreg.1.1]
  have hu := uniform_unit_family integerNodeProjectiveConv
  have ht := split_mismatch_prob_le_ratio w (β := β) hS hreg.2.1 hAdmFirstProfile hFieldAdmissible hu
  have hG := (pow_nonneg (by linarith : 0 ≤ S) 50).trans hreg.1.2.1
  refine ShuktaAnalyticData.valuation_table_entry_of_lifted_witness hAdmFirstProfile hreg.2.1 hu
    (h.drop hreg ⟨?_, hst.2.1, fun P hP ↦ ⟨(hst.1 P hP).1, (hst.1 P hP).2, hst.2.2 P hP, ?_⟩⟩
      ht hind (by linarith) (by linarith))
  · rintro (_ | _)
    · exact ht.1 ()
    simp_all
  grind

end GaloisShuktaAnalysis
end ShuktaAnalysis.Field
end
end
end
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field ShuktaAnalysis


variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ThreeNodeBudget

open Classical PolynomialFiltrations ThreeNodeBump Finset ShuktaAnalyticData Real ZMod OnePoint in
theorem dist_three_node_bump_reduction (w : ShuktaAnalyticData L) {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace) (hSupportedPrimeAtLeastSeven : 7 ≤ (P : ℕ)) {l : ℝ} (hLowerEstimate : 2 ≤ l)
    {U : ℝ → ℝ≥0} (hMeasurableCells : Measurable U) (hSecondDigitUniform : ∀ μ, U μ ≤ 1) {f g : ℝ → ℝ≥0} (hfm : Measurable f)
    (hgm : Measurable g) (hFLeThree : ∀ μ, (f μ : ℝ) ≤ 3) (hg3 : ∀ μ, (g μ : ℝ) ≤ 3)
    (hSupportHomIdentity : ∀ e₁ e₂ : DigitSampleSpace → ZMod (P : ℕ), IsLocallyUniform (commonRefinement e₁ e₂) →
      integerNodeProjectiveConv (P : ℕ) (fun i ↦ ((standardTripleLabels i : ℕ) : ℤ))
               (fun v ↦ l.toNNReal • w.toRationalShuktaData.specialFiberSingleDigitFiltration P U fun ω ↦ e₁ ω + ((standardTripleLabels v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
        l.toNNReal • (w.toRationalShuktaData.specialFiberSingleDigitFiltration P f (fun ω ↦ e₁ ω + 6 * e₂ ω) ⊞₂ w.toRationalShuktaData.specialFiberSingleDigitFiltration P g (fun ω ↦ e₁ ω + 2 * e₂ ω)))
    {E₆ E' : DigitSampleSpace → ZMod ((P : ℕ) ^ 1)} (hE : IsLocallyUniform (commonRefinement E₆ E')) {y : Fin 3 → w.W.M.F} {d : Fin 3 → ℝ}
    (hy : ∀ v, dist (w.reducedSubspaceHom P (y v)) (w.toRationalShuktaData.assembleDigitBox P 1 (fun (_ : Unit) ↦ singleLevelDigitProfile U)
      (fun (_ : Unit) ω ↦ E₆ ω - ((6 - standardTripleLabels v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω)) ≤ d v)
    {convFiltration : w.W.M.F} {δ : ℝ}
    (hF : ∀ nd : Fin 3 → OnePoint (primeFieldAlgClosure P), Function.Injective nd →
      (∀ v, mappedFirstRowForm (w.ι P hP) ((negShearIntMatrix (standardTripleLabels v)).map (Int.cast : ℤ → 𝓞 L)) (toRealCoordinates (nd v)) = 0) →
      ∀ s : OnePoint (primeFieldAlgClosure P), s ∉ Set.range nd →
      (toRealCoordinates s).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : primeFieldAlgClosure P) = (toRealCoordinates s).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : primeFieldAlgClosure P) →
      ∀ z : OnePoint (primeFieldAlgClosure P) → (w.A.res P).M.F,
        dist (w.reducedSubspaceHom P convFiltration) (projectiveConv (P : ℕ) (univ.image nd) z s) ≤
          ∑ v, dist (w.reducedSubspaceHom P (l.toNNReal • y v)) (z (nd v)) + 2 * ((3 : ℕ) : ℝ) + δ + |∑ v, (z (nd v)).slopeMoment|) :
    dist (w.reducedSubspaceHom P (l⁻¹.toNNReal • convFiltration))
        (w.toRationalShuktaData.assembleDigitBox P 1 (Sum.elim (fun (_ : Unit) ↦ singleLevelDigitProfile f) (fun (_ : Unit) ↦ singleLevelDigitProfile g))
          (Sum.elim (fun (_ : Unit) ↦ E₆) (fun (_ : Unit) ω ↦ E₆ ω - 4 * E' ω))) ≤
      ∑ v, d v + (6 + δ) / l := by
  have hl := zero_lt_two.trans_le hLowerEstimate
  set χ := ringEquivCongr (pow_one P.1)
  have hc x : zmodBaseDigit P 0 x = χ x := by
    rw [← natCast_zmod_val (χ x), ringEquivCongr_val]; simp [zmodBaseDigit]
  set a := fun ω ↦ χ (E₆ ω + -6 * E' ω)
  set b := χ ∘ E'
  have hu c : IsLocallyUniform fun ω ↦ E₆ ω - c * E' ω := by
    simpa [sub_eq_add_neg] using uniform_add_const_mul hE (-c)
  have hL v : w.toRationalShuktaData.assembleDigitBox P 1 (fun _ : Unit ↦ singleLevelDigitProfile U)
      (fun _ ω ↦ E₆ ω - (6 - standardTripleLabels v : ℕ) * E' ω) =
        w.toRationalShuktaData.specialFiberSingleDigitFiltration P U fun ω ↦ a ω + standardTripleLabels v * b ω := by
    fin_cases v <;> simp [multi_channel_digit_unit, special_fiber_digit_level_one _ hSupportedPrimeAtLeastSeven hMeasurableCells ⟨1, hSecondDigitUniform⟩ (hu _), Function.comp_def, hc, a, b, standardTripleLabels, map_ofNat] <;> ring_nf
  have hinj := coe_injective.comp (standard_triple_labels_injective hSupportedPrimeAtLeastSeven)
  have h1 ω : χ (E₆ ω) = a ω + 6 * b ω := by simp [a, b, map_ofNat]
  have h2 ω : χ (E₆ ω - 4 * E' ω) = a ω + 2 * b ω := by simp [a, b, map_ofNat]; ring
  simp only [multi_channel_digit_sum_unit, Sum.elim, special_fiber_digit_level_one _ hSupportedPrimeAtLeastSeven hfm ⟨3, by exact_mod_cast hFLeThree⟩ hE.joint_uniform_fst,
    special_fiber_digit_level_one _ hSupportedPrimeAtLeastSeven hgm ⟨3, by exact_mod_cast hg3⟩ (hu 4), Function.comp_def, hc, h1, h2]
  erw [← inv_smul_smul₀ (toNNReal_pos.2 hl).ne' (_ ⊞₂ _),
    ← hSupportHomIdentity a b (DigitProbabilityLemmas.locally_uniform_comp_equiv (WeightedDigitAssembly.joint_uniform_add_smul_fst_keep_snd hE (-6)) (χ.toEquiv.prodCongr χ.toEquiv)),
    ← projective_conv_three_nodes_eq P _ _ (hinj.extend_apply _ 0), toNNReal_inv, reduced_subspace_hom_smul, dist_scale_cone_points, NNReal.coe_inv, coe_toNNReal _ hl.le, inv_mul_le_iff₀ hl]
  refine (hF _ hinj (by simp [mappedFirstRowForm, negShearIntMatrix, toRealCoordinates]) _ ?_ (by simp [toRealCoordinates]) _).trans ?_
  · rintro ⟨v, h⟩
    have := Int.le_of_dvd (by fin_cases v <;> decide) ((CharP.intCast_eq_intCast _ P).1 (coe_injective h)).dvd
    omega
  simp only [hinj.extend_apply, ← hL, reduced_subspace_hom_smul]
  erw [sum_congr rfl fun v _ ↦ dist_scale_cone_points .., sum_congr rfl fun v _ ↦ ValuedFiltration.slope_moment_smul _ _]
  simp [multidigit_assembly_mean_zero _ _ hSupportedPrimeAtLeastSeven (fun _ ↦ is_bounded_decreasing_single_level hMeasurableCells ⟨1, hSecondDigitUniform⟩) (partition_norm_bound_of_entropy (hu _)), coe_toNNReal _ hl.le, ← mul_sum, mul_add, mul_div_cancel₀ _ hl.ne']
  nlinarith [sum_le_sum fun x (_ : x ∈ univ) ↦ hy x]

end ThreeNodeBudget

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone Shukta.DigitFiltrations.DigitProbabilityLemmas ShuktaAnalysis.Field

open Nat Fintype Set ShuktaAnalyticData in
set_option maxHeartbeats 800000 in
/-- Upgrades a flat-window valuation-table entry into a shifted bump profile entry via three-node projective convolution. -/
theorem ShuktaAnalyticData.exists_shifted_bump_valuation_entry L [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (β : L ≃ₐ[ℚ] L) (S G fixedEntryIndex l η : ℝ) (q₁ : ℕ) [NeZero q₁]
    (U : ℝ → ℝ≥0),
    w.ShiftScaleData ω S G → w.fieldConstant ≤ fixedEntryIndex → 2 ≤ fixedEntryIndex → Real.log S ≤ fixedEntryIndex → (∀ P ∈ ω.S, Real.log P ≤ fixedEntryIndex) →
    fixedEntryIndex ^ c ≤ S → 100 * fixedEntryIndex ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G →
    (card w.D : ℝ) * Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ fixedEntryIndex → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁) →
    Measurable U → (∀ μ, U μ ≤ 1) → (∀ μ ∈ Icc (l / 2) (2 * l), U μ = 1) →
    w.HasValuationTableEntry ω S 1 (fun (_ : Primes) (_ : Unit) ↦ singleLevelDigitProfile U) β (fun _ ↦ q₁) (l * fixedEntryIndex ^ c₀) (200 / S) →
    ∃ f : Primes → ℝ → ℝ≥0, (∀ P, Measurable (f P)) ∧ (∀ P μ, (f P μ : ℝ) ≤ 3) ∧
      (∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * normalizedWindowTent η (μ / l)).toNNReal) ∧
      w.HasValuationTableEntry ω S 1 (fun P (_ : Unit) ↦ singleLevelDigitProfile (f P)) β (fun _ ↦ q₁) (l * fixedEntryIndex ^ c) (700 / S) :=
  open Real Finset NumberField RingHom ShuktaAnalysis.ThreeNodeBump ShuktaAnalysis.ThreeNodeBudget in by
  use c₀ + 41 + 1
  intro w ω β S G T l η q1 _ U hr hc hT hlog hPlog hpowT hsqrt hlS hlG2 hlG hcard hη hη5 _ hl hp hq1 hU hU1 hUI htable
  obtain ⟨⟨hS, hSG, -, hGL⟩, hsupport, -⟩ := id hr
  have hs : 0 < S := by linarith
  have hs1 : 1 ≤ S := by linarith
  have ht1 : 1 ≤ T := by linarith
  have hl0 : 0 < l := by linarith
  have := sqrt_le_self_iff.mpr (Or.inr hs1)
  have hsT : T ≤ S := by linarith
  have hSl := (le_self_pow₀ hs1 (by decide : 60 ≠ 0)).trans hlS
  have hPl (P) (hP : P ∈ ω.S) := (hPlog P hP).trans hsT
  obtain ⟨P₀, hP₀⟩ := nonempty_of_sum_ne_zero (ne_zero_of_eq_one ω.prime_weights_sum_one)
  have h40 : 0 < S ^ 40 := by positivity
  have h2 (P) (hP : P ∈ ω.S) : 4 * (P : ℝ) * S ^ 20 + 1 ≤ q1 / S ^ 40 := by
    have : (7 : ℝ) ≤ P := by exact_mod_cast (hp P hP).1
    rw [le_div_iff₀ h40]
    nlinarith [hq1 P hP, pow_le_pow_right₀ hs1 (by norm_num : 40 ≤ 60)]
  obtain ⟨q2, _, hq, hq2⟩ : ∃ q2 : ℕ, NeZero q2 ∧ (q2 : ℝ) * S ^ 40 ≤ q1 ∧ ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ q2 :=
    ⟨⌊(q1 : ℝ) / S ^ 40⌋₊, ⟨(Nat.floor_pos.2 ((le_add_of_nonneg_left (by positivity)).trans (h2 P₀ hP₀))).ne'⟩,
      (le_div_iff₀ h40).1 (Nat.floor_le (by positivity)), fun P hP ↦ by linarith [h2 P hP, Nat.sub_one_lt_floor ((q1 : ℝ) / S ^ 40)]⟩
  obtain ⟨X, Y, hXY, -⟩ := exists_uniform_loc_coord_pair (D := w.D) q1 q2
  have hI := w.toRationalShuktaData.explicit_digit_interval_criteria.1
  choose! γ₁ γ₂ hγ using fun P hP ↦ w.toRationalShuktaData.exists_analytic_window_bump_split (hp P hP).1 (hI P) hη hη5 hl (hp P hP).2 hU hU1 hUI
  classical
  let F (γ : Primes → ℝ → ℝ≥0) P : ℝ → ℝ≥0 := if P ∈ ω.S then fun μ ↦ restrictToDigitInterval P (γ P) μ / l.toNNReal else 0
  have hF (γ : Primes → ℝ → ℝ≥0) (h : ∀ P ∈ ω.S, Measurable (γ P) ∧ ∀ μ, (γ P μ : ℝ) ≤ 3 * l) P :
      Measurable (F γ P) ∧ ∀ μ, (F γ P μ : ℝ) ≤ 3 := by
    by_cases hP : P ∈ ω.S
    · simp only [F, hP, if_true]
      refine ⟨(measurable_piecewise_fst_threshold (hI P) (h P hP).1).div_const _, fun μ ↦ ?_⟩
      rw [NNReal.coe_div, coe_toNNReal _ hl0.le, div_le_iff₀ hl0]
      exact (NNReal.coe_le_coe.2 (indicator_le_self _ _ μ)).trans ((h P hP).2 μ)
    · simp only [F, hP, if_false]
      exact ⟨measurable_const, fun _ ↦ by simp⟩
  have hf := hF γ₁ fun P hP ↦ ⟨(hγ P hP).1, (hγ P hP).2.2.1⟩
  have hg := hF γ₂ fun P hP ↦ ⟨(hγ P hP).2.1, (hγ P hP).2.2.2.1⟩
  have W {P : Primes} {γ : ℝ → ℝ≥0} (h1 : Measurable γ) (h3 : ∀ μ, (γ μ : ℝ) ≤ 3 * l) :
      IsDigitWeight P γ ∧ IsDigitWeight P (restrictToDigitInterval P γ) :=
    have hb μ := NNReal.le_toNNReal_of_coe_le (h3 μ)
    ⟨isDigitWeight_of_measurable_le h1 hb,
      isDigitWeight_of_measurable_le (measurable_piecewise_fst_threshold (hI P) h1) fun μ ↦ (indicator_le_self _ _ μ).trans (hb μ)⟩
  have hq2pos : (0 : ℝ) < q2 := by exact_mod_cast NeZero.pos q2
  have hqle := (le_mul_of_one_le_right hq2pos.le (one_le_pow₀ hs1)).trans hq
  have h20 : 0 < S ^ 20 := by positivity
  let δ := 12 * card w.D * (q2 : ℝ) / q1
  have hratio : δ * S ^ 20 ≤ 1 / 4 := by
    dsimp [δ]
    have hd : 48 * (card w.D : ℝ) ≤ S ^ 20 :=
      le_trans (by linarith [w.card_basis_index_le_field_constant]) (le_self_pow₀ hs1 (by decide))
    rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast NeZero.pos q1)]
    nlinarith only [mul_le_mul_of_nonneg_right hd (mul_nonneg h20.le hq2pos.le), hq]
  have coupled (P) (hP : P ∈ ω.S) :=
    have hb2 : (P : ℕ) ^ 1 ≤ q2 := by
      rw [pow_one]
      exact_mod_cast (show (P : ℝ) ≤ q2 by
        nlinarith only [hq2 P hP, (by positivity : 0 ≤ (P : ℝ)), one_le_pow₀ hs1 (n := 20)])
    exists_coupled_mod_reduction_pair (w.binaryFormBasisPolynomial β) hXY (w.primePowerResidueHom P (hsupport hP) 1)
      (by simpa only [← w.prime_power_residue_eq_tower_hom (hsupport hP)] using w.exists_basis_residue_is_unit (hsupport hP) β 1)
      (hb2.trans (by exact_mod_cast hqle)) hb2
  choose! A B hUAB hInd hA hB using coupled
  simp only [pow_one] at hA hB
  have hE (P) (hP : P ∈ ω.S) :=
    (add_le_add_left (add_le_add ((hA P hP).trans
      (div_le_div_of_nonneg_left (by positivity) hq2pos hqle)) (hB P hP)) δ).trans
      (show _ ≤ matrixDefectLogSum S by
        rw [matrixDefectLogSum, inv_pow, ← one_div, le_div_iff₀ h20]
        have hp' : (P : ℝ) / q2 * S ^ 20 ≤ 1 / 4 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hq2pos]
          linarith only [hq2 P hP]
        linarith only [hp', hratio])
  have hn : ∀ v : Fin 3, standardTripleLabels v ≤ 6 := by decide
  have cv {σ : Type} [Fintype σ] [DecidableEq σ] {P} (hP : P ∈ ω.S) {τ τ' E V}
      (h : IsUniformResidueApproximation (σ := σ) (w.primePowerResidueHom P (hsupport hP) 1) τ E V) (hτ : τ ≤ τ') :
      w.IsApproximateUniformResidueFamily P 1 τ' E V :=
    ⟨h.1, fun α ↦ by simpa only [w.prime_power_residue_eq_tower_hom (hsupport hP)] using (h.2 α).trans hτ⟩
  have shear (v) (P) (hP : P ∈ ω.S) :=
    cv hP (mod_approx_linear_comb_shift _ hXY _ (hUAB P hP) (hE P hP) _ (hn v)) le_rfl
  have two (P) (hP : P ∈ ω.S) :=
    coupled_shift_approx_six_two _ hXY (hp P hP).1 _ (hUAB P hP) (hInd P hP) (hE P hP)
  simp only [Nat.cast_ofNat, Int.cast_ofNat] at two
  have hOne := ThreeNodeBump.admissible_prime_weight_family hs1 hs1 hPl fun _ _ ↦
      ⟨hU, fun μ ↦ by exact_mod_cast hU1 μ⟩
  have nodes (v) :=
    (htable _ (partition_norm_bound_of_entropy
      (uniform_shear_shift _ hXY ((standardTripleLabels v : ℤ) : 𝓞 L)))).truncateRange hr
      ⟨fun _ ↦ loc_lift_shear_shift _ hXY.1 _, hOne.2.1, fun P hP ↦ ⟨(hOne.1 P hP).1, (hOne.1 P hP).2, hOne.2.2 P hP, _, shear v P hP⟩⟩
      (by rw [div_le_iff₀ hs]; linarith) (one_le_sqrt.mpr ht1)
      ((sqrt_le_self_iff.mpr (Or.inr ht1)).trans (by nlinarith))
      fun P hP E hE' ↦ (w.toRationalShuktaData.radial_norm_digit_box_le P (hp P hP).1 (hOne.1 P hP).1 (ϱ := 1)
        (fun _ μ _ ↦ by simpa [singleLevelDigitProfile] using hU1 μ) hE').trans (by simpa using sqrt_le_sqrt (hPlog P hP))
  choose y d hy hd he hdist using nodes
  obtain ⟨hR0, hR⟩ := sqrt_log_degree_radius_le hT hs1 hlog
  set R := 20 * √T * √(1 + log (√T * S)) + 2
  let M (v) := negShearIntMatrix (standardTripleLabels v)
  obtain ⟨hdet, hsep, hhouse, hp', hoff, hheight⟩ := three_node_shear_matrix_props
  have hSG' : S ≤ G := by nlinarith only [hlG2, hSl, hl, hl0]
  have hsmall : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hs1)
  have hsize : 3 * (l * R + 3) ≤ G := by
    nlinarith [show 2 * √S ≤ S by nlinarith [sq_sqrt hs.le]]
  have hpow := (pow_le_pow_right₀ ht1 (by omega : c₀ ≤ c₀ + 41 + 1)).trans (hpowT.trans hSl)
  have hBudget : ∑ _ : Fin 3, l * (l * T ^ c₀) ≤ G := by
    simp
    nlinarith [mul_nonneg (sq_nonneg l) (show 0 ≤ l * l - 3 * T ^ c₀ by nlinarith)]
  obtain ⟨z, hz, hM⟩ := exists_rational_projective_conv w ω (by linarith) hsupport
    ((hc.trans hsT).trans hSG') (by
      rw [inv_pow, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) ((pow_le_pow_right₀ hs1 (by decide)).trans hSG)) hsmall
    (fun v ↦ (Int.castRingHom _).mapMatrix (M v))
    (fun v ↦ by rw [← map_det, hdet v, map_one])
    (fun v v' h ↦ by
      simp [mapMatrix_apply]
      exact_mod_cast hsep h)
    (fun v i j ↦ by
      change house ((M v i j : ℤ) : L) ≤ _
      rw [house_intCast, ← Nat.cast_natAbs, Nat.cast_le]
      exact (le_sup (Finset.mem_univ (i, j))).trans (hhouse v))
    hp' (fun v ↦ by
      simp only [mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
      exact_mod_cast hoff v) (by decide)
    ((log_le_self (by positivity)).trans (by push_cast; linarith)) hheight
    (fun v ↦ by simpa only [coe_toNNReal _ hl0.le] using IsRat.smul_with_scaled_bounds (hy v) l.toNNReal) hsize hBudget
    ((pow_le_pow_right₀ (by linarith) (by decide)).trans hGL)
  have hz' := IsRat.smul_with_scaled_bounds hz l⁻¹.toNNReal
  have hyz : w.IsRat _ _ (l * T ^ (c₀ + 41)) :=
    { hz' with ht := hz'.ht.trans (by
      have h := rescaled_three_node_budget_le (c₀ := c₀) hT hl
        ((log_le_log hl0 (by linarith [(hp P₀ hP₀).2])).trans (hPlog P₀ hP₀)) hR0 hR
      simp only [Nat.cast_ofNat, mul_assoc] at h ⊢
      set N := 3 * (l * R + 3)
      set X := N ^ 2 * log (2 * (6 * N))
      have hX : 0 ≤ X := mul_nonneg (sq_nonneg _) (log_nonneg (by dsimp [N]; nlinarith))
      set A := ∑ _v : Fin 3, l * (l * T ^ c₀)
      rw [pow_succ T (c₀ + 40)]
      nlinarith only [show 0 ≤ l⁻¹.toNNReal * A by positivity,
        show 0 ≤ l⁻¹.toNNReal * X by positivity, ht1, hc,
        mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ T)]) }
  have hAF := ThreeNodeBump.admissible_prime_weight_family hs1 (by linarith) hPl fun P _ ↦ hf P
  have hAG := ThreeNodeBump.admissible_prime_weight_family hs1 (by linarith) hPl fun P _ ↦ hg P
  have ha : HasBoundedPrimeDigitProfiles ω S 1 (fun P ↦ Sum.elim (fun (_ : Unit) ↦ singleLevelDigitProfile (F γ₁ P))
      fun (_ : Unit) ↦ singleLevelDigitProfile (F γ₂ P)) :=
    ⟨fun P hP ↦ ⟨fun α ↦ α.rec (hAF.1 P hP).1 (hAG.1 P hP).1, fun α ↦ α.rec (hAF.1 P hP).2 (hAG.1 P hP).2⟩,
      by simp; linarith, hAF.2.2⟩
  have herror : (6 + S⁻¹ ^ 9) / l ≤ S⁻¹ ^ 2 := by
    have h58 : 7 ≤ S ^ 58 := (by linarith : 7 ≤ S).trans (le_self_pow₀ hs1 (by decide))
    rw [div_le_iff₀ hl0, inv_pow S 2, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hs)]
    nlinarith only [h58, hsmall, hlS, sq_nonneg S]
  have H := w.valuation_witness_of_approx_reductions hr
    ⟨fun α ↦ by cases α <;> exact loc_lift_shear_shift _ hXY.1 _, ha.2.1,
      fun P hP ↦ ⟨(ha.1 P hP).1, (ha.1 P hP).2, ha.2.2 P hP, _, cv hP (two P hP).1 le_rfl⟩⟩ hyz
    (rescaled_three_node_radius_le hS hsT (by linarith) hR) _
    (fun P hP ↦ cv hP (two P hP).1 (le_mul_of_one_le_left (pow_nonneg (inv_nonneg.mpr hs.le) _) (by norm_num)))
    (g := fun P ↦ ∑ v, d v P) (fun P ↦ sum_nonneg fun v _ ↦ hd v P) (e := 649 / S)
    (by rw [div_le_iff₀ hs]; nlinarith)
    (by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine (sum_le_sum fun v _ ↦ he v).trans ?_
      simp
      field_simp
      norm_num)
    (hM.mono ω le_rfl fun P hP hQ ↦ (ThreeNodeBudget.dist_three_node_bump_reduction w (hsupport hP) (hp P hP).1 hl hU hU1
      (hf P).1 (hg P).1 (hf P).2 (hg P).2 (fun e₁ e₂ hu ↦ by
        obtain ⟨h1, h2, h3, h4, -, h⟩ := hγ P hP
        simp only [F, hP, if_true]
        rw [smul_box_distrib, w.toRationalShuktaData.smul_special_fiber_div_eq_scaled (hp P hP).1 (hI P) hl0 (W h1 h3).1 (W h1 h3).2
            (uniform_add_const_mul hu 6),
          w.toRationalShuktaData.smul_special_fiber_div_eq_scaled (hp P hP).1 (hI P) hl0 (W h2 h4).1 (W h2 h4).2 (uniform_add_const_mul hu 2)]
        exact h e₁ e₂ hu) (hUAB P hP)
      (fun v ↦ hdist v P hP _ (shear v P hP)) (hQ (hsupport hP))).trans (add_le_add_right herror _))
  refine ⟨F γ₁, fun P ↦ (hf P).1, fun P ↦ (hf P).2, fun P hP μ ↦ ?_,
    (hasValuationTableEntry_of_indep_split hr (fun _ ↦ ⟨hcard, fun P hP ↦ ?_⟩)
      (uniform_shear_shift _ hXY 6) (loc_lift_shear_shift _ hXY.1 2)
      hAF ha (fun P hP ↦ ⟨_, _, cv hP (two P hP).1 le_rfl, (two P hP).2⟩) ?_ ?_ H).mono ?_ ?_⟩
  · simpa only [F, hP, if_true] using restricted_div_sub_threshold_eq (hI P) hη hη5 hl (hp P hP).2 (hγ P hP).2.2.2.2.1 μ
  · rw [pow_one]
    exact (hq2 P hP).trans hqle
  · exact (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ ht1 (by omega)).trans (hpowT.trans hSl)) hl0.le).trans (by nlinarith)
  · rw [← add_div, div_le_one hs]
    nlinarith [sq_sqrt hs.le, sqrt_nonneg S]
  · rw [pow_succ T (c₀ + 41), ← mul_assoc]
    nlinarith [mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ l * T ^ (c₀ + 41)),
      le_mul_of_one_le_right hl0.le (one_le_pow₀ ht1 (n := c₀ + 41)), pow_le_pow_right₀ hs1 (by norm_num : 30 ≤ 60)]
  · rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) hs.le

attribute [-instance] PrimeLocalFiltrationGeometry.instFactPrimeOfNatPrimes

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {σ : Type} [Fintype σ] [DecidableEq σ]

theorem ShuktaAnalyticData.HasValuationTableEntry.mono' {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.HasValuationTableEntry ω S n a β q B e) (hB : B ≤ B')
    (he : e ≤ e') : w.HasValuationTableEntry ω S n a β q B' e' := h.mono hB he

private theorem admissible_prime_weight_family {ω : PrimeWeightDistribution} {S : ℝ} (hS : 1 ≤ S) (log_node_abs_le_sq : ∀ P ∈ ω.S, Real.log P ≤ S)
    {a : Nat.Primes → Unit → ℕ → ℝ → ℝ≥0} {g : Nat.Primes → ℝ → ℝ≥0} (ha : ∀ P, a P () = singleLevelDigitProfile (g P))
    (hgm : ∀ P ∈ ω.S, Measurable (g P)) (hgb : ∀ P ∈ ω.S, ∀ μ, (g P μ : ℝ) ≤ S) : HasBoundedPrimeDigitProfiles ω S 1 a := by
  obtain rfl : a = fun P _ ↦ singleLevelDigitProfile (g P) := funext fun P ↦ funext fun _ ↦ ha P
  exact ⟨fun P hP ↦ ⟨fun _ ↦ is_bounded_decreasing_single_level (hgm P hP) ⟨⟨S, by linarith⟩, hgb P hP⟩,
    fun _ m μ ↦ by by_cases h : m = 0 <;> simp [singleLevelDigitProfile, h, hgb P hP] <;> linarith⟩, by simp_all, by simp_all⟩

namespace SmoothedDigitProfiles

open Nat NeZero Fintype in
/-- Establishes the Shukta approximation bound for a single smoothed bump function from the prime hypothesis. -/
theorem approx_bound_single_bump (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : HasSingleLevelWindowEntries L) :
    ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → ∀ (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (β : L ≃ₐ[ℚ] L) (S G fixedEntryIndex η l a : ℝ)
    (Y b q : ℕ) [NeZero b] [NeZero q],
    w.ShiftScaleData ω S G → w.fieldConstant ≤ fixedEntryIndex → 100 ≤ fixedEntryIndex → Real.log S ≤ fixedEntryIndex → Real.log G ≤ fixedEntryIndex → fixedEntryIndex ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ fixedEntryIndex → S ^ c ≤ l → l ≤ a → a ^ c ≤ Y → a ^ 4 ≤ G →
    ω.HasPrimeSupportInClosedInterval (a ^ c) (Real.exp fixedEntryIndex) → w.HasTripleDivisorWindow ω Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * fixedEntryIndex →
    w.ShiftData ω S 1 (fun _ : Unit ↦ q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
    w.HasValuationTableEntry ω S 1 (fun (_ : Primes) (_ : Unit) ↦ singleLevelDigitProfile fun μ ↦ iteratedTrimProfile fixedEntryIndex (nnrealTentBump η) (μ / l)) β
      (fun _ ↦ q) (l * (∫ x, (iteratedTrimProfile fixedEntryIndex (nnrealTentBump η) x : ℝ)) * Real.log q + l * fixedEntryIndex ^ c₁) (fixedEntryIndex ^ c₁ / S) := by
  obtain ⟨k, hF⟩ := hP
  obtain ⟨m, hm⟩ := ShuktaAnalyticData.exists_shifted_bump_valuation_entry L (3 * k)
  obtain ⟨n, hn⟩ := table_entry_modulus_bootstrap L (m + 3)
  refine ⟨k + m + n + 60, ?_⟩
  intro c hc w ω β S G T η l a Y b q _ _ hr hw hT hs hg hTc hη hη5 hηT hl hla hY haG hW hTD hb hbT hq hbq hlq
  obtain ⟨P₀, hP₀⟩ := Finset.nonempty_of_sum_ne_zero (ω.prime_weights_sum_one.trans_ne one_ne_zero)
  have hS := hr.1.1
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hT2 := mul_le_mul_of_nonneg_left hT hT0
  have hT3 := mul_le_mul_of_nonneg_left hT2 hT0
  have hT4 := mul_le_mul_of_nonneg_left hT3 hT0
  have hTS : ∀ i ≤ c, T ^ i ≤ S := fun i hi ↦ (pow_le_pow_right₀ hT1 hi).trans (hTc.trans (Real.rpow_le_self_of_one_le hS1 (by norm_num)))
  have h4 : T ^ 4 ≤ √S := (Real.le_sqrt' (by positivity)).2 (by rw [← pow_mul]; exact hTS 8 (by omega))
  have h7 : 702 * T ≤ S := by linarith [hTS 3 (by omega)]
  have hl60 : S ^ 60 ≤ l := (pow_le_pow_right₀ hS1 (by omega)).trans hl
  have hS30 : S ≤ S ^ 30 := le_self_pow₀ hS1 (by norm_num)
  have h2S : 2 * S ^ 30 ≤ l := by linarith [mul_le_mul_of_nonneg_left (hS.trans hS30) (by positivity : (0 : ℝ) ≤ S ^ 30)]
  have hl2 : (2 : ℝ) ≤ l := by linarith
  have hA : ∀ i j, i ≤ j → l ^ i ≤ a ^ j := fun i j h ↦ (pow_le_pow_left₀ (by linarith) hla i).trans (pow_le_pow_right₀ (by linarith) h)
  have hG : ∀ j ≤ 4, l ^ j ≤ G := fun j hj ↦ (hA j 4 hj).trans haG
  have hlP : ∀ j ≤ c, ∀ P ∈ ω.S, l ^ j ≤ P := fun j hj P hP ↦ (hA j c hj).trans (hW P hP).1
  have hPT : ∀ P ∈ ω.S, Real.log P ≤ T := fun P hP ↦ (Real.log_le_iff_le_exp (by exact_mod_cast P.prop.pos)).2 (hW P hP).2
  have hK : ∀ x ≤ 250 * T, (card w.D : ℝ) * x ≤ S := fun x hx ↦ by
    linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (card w.D)), mul_le_mul_of_nonneg_right (w.card_basis_index_le_field_constant.trans hw) (by linarith : 0 ≤ 250 * T), hTS 4 (by omega)]
  have hb1 : ∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 20 ≤ b := fun P hP ↦ by linarith [hb P hP, mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ P * S ^ 20)]
  have hSb : S ^ 20 ≤ b := by
    linarith [hb1 P₀ hP₀, mul_le_mul_of_nonneg_right (by exact_mod_cast ω.seven_le_supported_prime P₀ hP₀ : (7 : ℝ) ≤ P₀) (by positivity : (0 : ℝ) ≤ S ^ 20)]
  have hB1 : (1 : ℝ) ≤ b := by linarith [one_le_pow₀ hS1 (n := 20)]
  have hQ : ∀ j, j ≠ 0 → j ≤ 7 → w.ShiftData ω S 1 (fun _ : Unit ↦ b ^ j) := fun j h0 h7 _ ↦
    ⟨hK _ (by simp [Real.log_pow]; linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast h7 : (j : ℝ) ≤ 7) (Real.log_nonneg hB1)]), fun P hP ↦ by simp; linarith [hb1 P hP, le_self_pow₀ hB1 h0]⟩
  have hQ7 := hQ 7 (by norm_num) le_rfl
  have hQ6 := hQ 6 (by norm_num) (by norm_num)
  obtain ⟨U, hU, hU1, hUI, hFl⟩ := hF w ω β S G (250 * T) l Y (b ^ 7) hr (by linarith) (by linarith) (by linarith) (by linarith)
    (fun P hP ↦ ⟨hlP k (by omega) P hP, (hW P hP).2.trans (Real.exp_le_exp.2 (by linarith))⟩)
    (hTD.mono w (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega)))) (by linarith)
    ((pow_le_pow_right₀ hS1 (by omega)).trans hl) (hG 2 (by norm_num)) (hG 3 (by norm_num)) (hG 4 le_rfl)
    ((hA k c (by omega)).trans hY) hQ7 (by simp [Real.log_pow]; linarith)
  obtain ⟨f, hfm, hfb, hf, hE⟩ := hm w ω β S G T l η (b ^ 7) U hr hw (by linarith) hs hPT (hTS m (by omega)) (by linarith) hl60
    (hG 2 (by norm_num)) (hG 4 le_rfl) (hQ7 ()).1 hη hη5 hηT hl2
    (fun P hP ↦ ⟨ω.seven_le_supported_prime P hP, by linarith [hlP 2 (by omega) P hP, mul_le_mul_of_nonneg_left hl2 (by linarith : (0 : ℝ) ≤ l)]⟩)
    (fun P hP ↦ by push_cast; linarith [mul_le_mul (hb1 P hP) (pow_le_pow_left₀ (by positivity) hSb 2) (by positivity) (by positivity), pow_le_pow_right₀ hB1 (by norm_num : 3 ≤ 7)])
    hU hU1 hUI (hFl.mono (mul_le_mul_of_nonneg_left (by rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) (by linarith) k) (by linarith)) le_rfl)
  have hPS : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP ↦ (hPT P hP).trans (by linarith)
  have hlG : l * S ≤ G := by linarith [mul_le_mul_of_nonneg_left (by linarith : S ≤ l) (by linarith : (0 : ℝ) ≤ l), hG 2 (by norm_num)]
  have h1 := hE.restrictToDigitInterval hr (by exact admissible_prime_weight_family hS1 hPS (fun _ ↦ rfl) (fun P _ ↦ hfm P) fun P _ μ ↦ (hfb P μ).trans (by linarith)) (by simp; linarith) hQ7 hQ6 (fun _ ↦ by push_cast; linarith [mul_le_mul_of_nonneg_left hSb (by positivity : (0 : ℝ) ≤ b ^ 6)])
    (θ := (2 - η / 2).toNNReal) ((Real.coe_toNNReal _ (by linarith)).trans_le (by linarith))
    (by linarith [mul_le_mul_of_nonneg_left (hTS m (by omega)) (by linarith : (0 : ℝ) ≤ l)]) ((div_le_one (by linarith)).2 (by linarith))
  have hgt : ∀ P ∈ ω.S, ∀ μ, ((f P μ - (2 - η / 2).toNNReal : ℝ≥0) : ℝ) ≤ η / 2 := fun P hP μ ↦ by
    rw [hf P hP μ, Real.coe_toNNReal _ (mul_nonneg hη.le (normalized_window_tent_nonneg hη _))]
    linarith [mul_le_mul_of_nonneg_left (normalized_window_tent_le_half hη (μ / l)) hη.le]
  set c : ℝ≥0 := (1 / η).toNNReal with hc
  have hc' : (c : ℝ) = 1 / η := Real.coe_toNNReal _ (by positivity)
  have hcS : (c : ℝ) ≤ S := hc'.trans_le (by linarith)
  have hB2 : l * T ^ m + 2 * S ^ 30 ≤ l * T ^ (m + 2) := by
    rw [pow_add]
    linarith [mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ T ^ 2) (by positivity : (0 : ℝ) ≤ l * T ^ m), le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ l) (one_le_pow₀ hT1 : 1 ≤ T ^ m)]
  have h2 := (h1.mono hB2 le_rfl).smul hr (by exact admissible_prime_weight_family hS1 hPS (fun P ↦ single_level_profile_sub_const (f P) _) (fun P _ ↦ (hfm P).sub measurable_const) fun P hP μ ↦ (hgt P hP μ).trans (by linarith)) hcS
    (by exact admissible_prime_weight_family hS1 hPS (fun P ↦ (congrArg (c • ·) (single_level_profile_sub_const (f P) _)).trans (smul_single_level_profile c _)) (fun P _ ↦ ((hfm P).sub measurable_const).const_smul c) fun P hP μ ↦ (mul_le_mul hcS ((hgt P hP μ).trans (by linarith)) (by positivity) (by linarith)).trans_eq (mul_one S))
    hQ6 ((mul_le_mul_of_nonneg_left (hTS (m + 2) (by omega)) (by linarith)).trans hlG)
    (by rw [← add_div, div_le_one (by linarith)]; linarith) (by rw [hc', ← add_div, mul_div_assoc', div_le_one (by linarith)]; linarith)
  refine (hn w ω β S G T l b (nnrealTentBump η) hr hw hT hs hPT ((pow_le_pow_right₀ hT1 (by omega)).trans hTc) hl60 (hG 2 (by norm_num)) (hlP 2 (by omega))
    (measurable_nnreal_tent_bump η) (nnreal_tent_bump_le_one hη) (nnreal_tent_bump_le_self hη hη5) (nnreal_tent_bump_support_subset hη hη5 hl2) hb hbT
    ((h2.split_at_threshold fun P hP ↦ ?_).mono ((mul_le_mul_of_nonneg_right (hc'.trans_le hηT) (by positivity)).trans_eq (by ring)) ?_) q hq hbq hlq).mono ?_ ?_
  · funext _ i μ
    by_cases h : i = 0 <;> simp [singleLevelDigitProfile, h, hf P hP]
    rw [hc, inv_eta_mul_scaled_tent_toNNReal hη]
    simp [nnrealTentBump, asymmetricTentBump, normalizedWindowTent, max_comm]
  · rw [hc', ← add_div, mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right (by linarith [pow_le_pow_right₀ hT1 (by omega : 3 ≤ m + 3)]) (by linarith)
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT1 (by omega)) (by positivity))
  · exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hT1 (by omega)) (by positivity)

end SmoothedDigitProfiles

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end
end
