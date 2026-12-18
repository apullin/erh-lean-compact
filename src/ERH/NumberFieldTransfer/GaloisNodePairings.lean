module

public import ERH.Amplification.FrobeniusProjectiveDerivativeBounds
public import ERH.NumberFieldTransfer.SampledShearGraphBounds

/-! Extends integral Galois node configurations at finite points and infinity and proves global pairing lower bounds, convolution norm bounds, and Fourier interpolation estimates. -/

section
section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis.Field.ExcessGapPairing
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone PolynomialFiltrations ShuktaAnalysis.Cone MeasureTheory

variable {p : ℕ} [Fact p.Prime] {n : ℕ} (N : Finset (OnePoint (ZMod p)))

open Set in
/-- Lower-bounds the log-digit pairing of the excess gap with a truncated slope weight at one digit level. -/
theorem card_mul_gap_min_pairing_sub_le {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (m : ℕ)
    (hca : ∀ μ, c m μ ≤ a m μ) (hk : 3 ≤ N.card) {exclSet : ℝ} (hTermLowerNonneg : 0 ≤ exclSet) (t : ℝ≥0)
    (hd : ∀ μ, (a m μ : ℝ) - c m μ ≠ 0 → (0 ≤ μ ∧ μ ≤ exclSet) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) :
    (N.card : ℝ) * digitWeightPairing p (restrictToDigitInterval p fun μ ↦ a m μ - c m μ) (restrictToDigitInterval p fun μ ↦ min t μ.toNNReal) -
        2 * t * exclSet ≤
      digitWeightPairing p (restrictToDigitInterval p (scaledDiagonalScore N ((fun _ ↦ a) - fun _ ↦ c) m)) (restrictToDigitInterval p fun μ ↦ min t μ.toNNReal) := by
  let k : ℝ := N.card
  let d μ := a m μ - c m μ
  let w := restrictToDigitInterval p fun μ ↦ min t μ.toNNReal
  let F (v : ℝ → ℝ≥0) (μ : ℝ) := μ⁻¹ * ((restrictToDigitInterval p v μ : ℝ) * w μ)
  let E := scaledDiagonalScore N ((fun _ ↦ a) - fun _ ↦ c) m
  let g := (Icc 0 exclSet).indicator fun _ ↦ 2 * (t : ℝ)
  let I := Ico (1 : ℝ) p
  have hg : Integrable g volume :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const measure_Icc_lt_top.ne)
  have g0 μ : 0 ≤ g μ := indicator_nonneg (fun _ _ ↦ by positivity) _
  have hpt μ (hμ : μ ∈ I) : F E μ ≤ k * t ∧ k * F d μ ≤ F E μ + g μ := by
    have h0 := one_pos.trans_le hμ.1
    by_cases h : μ ∈ openDigitInterval p
    · have hw := (w μ).2
      have ht : (w μ : ℝ) ≤ t := NNReal.coe_le_coe.2
        ((indicator_le_self _ _ _).trans (min_le_left _ _))
      simp only [F, Order.restrict_digit_interval_apply, ite_eq_left h, E, FourierKernelPairing.const_excess_gap_eq_max,
        d, NNReal.coe_sub (hca _)]
      by_cases he : (a m μ : ℝ) - c m μ = 0
      · simp [he, min_eq_left h0.le, max_eq_right (by linarith : -(2 * μ) ≤ 0)]
        exact ⟨by positivity, g0 μ⟩
      obtain ⟨hc, h1, h2⟩ := hd μ he
      rw [min_eq_left h2, two_mul, add_sub_cancel_left, max_eq_left (sub_nonneg.mpr
        (by rw [mul_comm (N.card : ℝ)]; exact (div_le_iff₀ (by positivity : 0 < (N.card : ℝ))).mp h1))]
      unfold g k
      rw [indicator_of_mem (show μ ∈ Icc 0 exclSet from hc)]
      constructor
      · rw [inv_mul_le_iff₀ h0]
        grw [sub_le_self _ (by positivity), h2, ht]
        exact le_of_eq (by ring)
      · field_simp
        nlinarith
    · simp only [F, Order.restrict_digit_interval_apply, ite_eq_right h, NNReal.coe_zero,
        zero_mul, mul_zero, zero_add]
      exact ⟨by positivity, g0 μ⟩
  have hi : IntegrableOn (F E) I := by
    have hm : MeasurableSet (openDigitInterval p) := measurable_set_digit_interval
    have ha' := ha.1 m
    have hc' := hc.1 m
    refine IntegrableOn.of_bound measure_Ico_lt_top ?_ (k * t)
      (ae_restrict_of_forall_mem measurableSet_Ico fun μ hμ ↦ ?_)
    · unfold F E w scaledDiagonalScore restrictToDigitInterval
      simp only [Pi.sub_apply]
      exact (by fun_prop : Measurable _).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (show 0 ≤ F E μ by
        have := one_pos.trans_le hμ.1
        unfold F
        positivity)]
      exact (hpt μ hμ).1
  rw [digitWeightPairing, digitWeightPairing, DigitWeightTrim.integral_logDigitMeasure_eq_Ico,
    DigitWeightTrim.integral_logDigitMeasure_eq_Ico, sub_le_iff_le_add, ← integral_const_mul]
  change (∫ μ in I, k * F d μ) ≤ (∫ μ in I, F E μ) + _
  refine le_trans (integral_mono_of_nonneg ?_ (hi.add hg.integrableOn)
    (ae_restrict_of_forall_mem measurableSet_Ico fun μ hμ ↦ (hpt μ hμ).2)) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with μ hμ
    have := one_pos.trans_le hμ.1
    unfold F
    positivity
  rw [integral_add' hi hg.integrableOn]
  refine add_le_add le_rfl ((setIntegral_le_integral hg (ae_of_all _ g0)).trans ?_)
  unfold g
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le hTermLowerNonneg, sub_zero, mul_comm]

end ShuktaAnalysis.Field.ExcessGapPairing

namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone PolynomialFiltrations ShuktaAnalysis.Cone

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {T exclSet : ℝ}

open ShuktaAnalysis.FourierKernelPairing Cone MeasureTheory Finset ProjectiveNodeScores Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone in
open ShuktaAnalysis.FourierKernelPairing Cone MeasureTheory Finset ProjectiveNodeScores Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone ScaledDiagonalScores FourierProfileStability Real Real NNReal in
open Finset Real FourierKernelPairing in
/-- Lower-bounds the combined lower-profile and excess-gap pairing sum by the cardinality times the single-profile functional. -/
theorem const_profile_pairing_sum_lower_bound (hW : HasExplicitDigitIntervalCriteria) (hT : 1 ≤ T) (hn : n * log p ≤ T) {a c : ℕ → ℝ → ℝ≥0}
    (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hProfileUpperBound : ∀ m μ, (a m μ : ℝ) ≤ exclSet)
    (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card)
    (profile_gap_bounds : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      μ ≤ exclSet ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ exclSet) :
    N.card * (t * totalValuation p n c + ∑ m ∈ range n,
        digitWeightPairing p (restrictToDigitInterval p fun μ ↦ a m μ - c m μ) (restrictToDigitInterval p fun μ ↦ min t μ.toNNReal)) - 50 * exclSet ^ 2 * T ^ 2 ≤
      t * totalValuation p n (lowerFourierDigitProfile N (fun _ ↦ a) fun _ ↦ c) +
        ∑ m ∈ range n, digitWeightPairing p (restrictToDigitInterval p (scaledDiagonalScore N ((fun _ ↦ a) - fun _ ↦ c) m))
          (restrictToDigitInterval p fun μ ↦ min t μ.toNNReal) -
        3 * t * excessGapTotalValuation p n N (fun _ ↦ a) (fun _ ↦ c) / (N.card - 2) := by
  have h3 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have h0 := t.2.trans ht
  have ht0 := t.2
  have hca m μ := (hint m μ).1
  have hd : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (0 ≤ μ ∧ μ ≤ exclSet) ∧
      2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ := by grind
  have card_mul_totalValuation_le_lower (hac : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (hd : ∀ m, ∀ μ ∈ openDigitInterval p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)) : (N.card : ℝ) * totalValuation p n c ≤ totalValuation p n (lowerFourierDigitProfile N (fun _ ↦ a) fun _ ↦ c) := by
    have hC := (uniform_fourier_profiles_eq_transfers hW ha hc hac hk hd).2
    simp only [Cone.totalValuation, digitWeightMass, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [← integral_const_mul]
    refine integral_mono ((integrable_digit_weight (is_small_bias_of_profile_slice hc i).1).const_mul _)
      (integrable_digit_weight (is_small_bias_of_profile_slice
        (lower_fourier_profile_bounded_decreasing hW (fun _ ↦ ha) (fun _ ↦ hc) (fun _ ↦ hac)) i).1) fun μ ↦ ?_
    by_cases hμ : μ ∈ openDigitInterval p <;> simp [restrictToDigitInterval, hμ, hC]
    bound
  have hc' := mul_le_mul_of_nonneg_left (card_mul_totalValuation_le_lower
     (fun i μ _ ↦ hint i μ) fun m μ _ ↦ or_iff_not_imp_left.mpr
      fun h ↦ (hd m μ (sub_ne_zero.mpr (NNReal.coe_injective.ne h))).2) ht0
  have hp := sum_le_sum fun m (_ : m ∈ range n) ↦
    ExcessGapPairing.card_mul_gap_min_pairing_sub_le N ha hc m (hca m) hk h0 t (hd m)
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hp
  have hlog : 1 / 2 ≤ log p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    linarith [log_le_log (by norm_num) hp2, log_two_gt_d9]
  have const_excess_gap_integral_le (m : ℕ) (hca : ∀ μ, c m μ ≤ a m μ) {lo hi : ℝ} (hd : ∀ μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
        (a m μ : ℝ) - c m μ ≤ μ) (profile_le_max_bound : ∀ μ, (a m μ : ℝ) ≤ exclSet) : digitWeightMass p (restrictToDigitInterval p (scaledDiagonalScore N ((fun _ ↦ a) - fun _ ↦ c) m)) ≤ N.card * exclSet * log p := by
    rw [digitWeightMass, ← log_digit_measure_real_univ]
    refine (le_norm_self _).trans (norm_integral_le_of_norm_le_const ?_)
    filter_upwards [] with μ
    rw [norm_of_nonneg (coe_nonneg _), Order.restrict_digit_interval_apply]
    split_ifs with hμ
    · refine (scaled_diagonal_score_le_weight_sum _ m (digit_parameter_pos_of_mem hμ).le).trans
        ((sum_profile_tsub_le_sum_upper m μ).trans ?_)
      simpa using mul_le_mul_of_nonneg_left (profile_le_max_bound μ) (Nat.cast_nonneg N.card)
    · have := (coe_nonneg (a m 0)).trans (profile_le_max_bound 0)
      positivity
  have hg := sum_le_sum fun m (_ : m ∈ range n) ↦
    const_excess_gap_integral_le m (hca m) (hd m) (hProfileUpperBound m)
  rw [sum_const, card_range, nsmul_eq_mul, mul_left_comm (n : ℝ)] at hg
  have hg' : 3 * t * excessGapTotalValuation p n N (fun _ ↦ a) (fun _ ↦ c) / (N.card - 2) ≤
      9 * exclSet ^ 2 * T := by
    rw [div_le_iff₀ (by linarith)]
    unfold excessGapTotalValuation
    grw [hg, hn, ht]
    linarith only [mul_le_mul_of_nonneg_right h3 (show 0 ≤ exclSet ^ 2 * T by positivity)]
  have hn' : (n : ℝ) ≤ 2 * T := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have he : n * (2 * (t : ℝ) * exclSet) ≤ 4 * exclSet ^ 2 * T := by
    grw [hn', ht]; exact le_of_eq (by ring)
  have hm : 13 * exclSet ^ 2 * T ≤ 50 * exclSet ^ 2 * T ^ 2 := by bound
  linarith! only [hc', hp, hg', he, hm]

end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D)
  {n : ℕ} {T exclSet : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

namespace ReindexShearPair

def reindexCoordinates {I : Type} [DecidableEq I] {i j : I} (hij : i ≠ j) :
    Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit) ≃ I where
  toFun
    | none => i
    | some (.inl x) => x.1
    | some (.inr _) => j
  invFun x := if h : x = i then none else if h' : x = j then some (.inr ()) else some (.inl ⟨x, h, h'⟩)
  left_inv := by
    rintro (_ | (⟨x, hx1, hx2⟩ | ⟨⟩))
    all_goals simp_all [hij.symm]
  right_inv := by
    intro x
    dsimp
    split_ifs <;> simp_all

theorem shear_coord_eq_update {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → DigitSampleSpace → ZMod m) (i j : σ) (c : ZMod m)
    k ω :
    shearResidueTuple E i j c k ω = Function.update (fun α ↦ E α ω) i (E i ω + c * E j ω) k := by
  by_cases h : k = i <;> simp_all [shearResidueTuple]

end ReindexShearPair

variable (hW : HasExplicitDigitIntervalCriteria) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (profile_le_max_bound : ∀ α m μ, (b α m μ : ℝ) ≤ exclSet)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (hInftyNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (profile_gap_bounds : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ exclSet ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
include hW hT hn hij hcard hb profile_le_max_bound hsupp hint hInftyNotMemN hk profile_gap_bounds

open Classical ShuktaAnalysis.Cone ShearCouplingPerturb FourierKernelPairing DigitProbabilityLemmas
  DigitProbability DigitFiltrationStabilizerProjection Function Real Finset Equiv in
/-- Lower-bounds the prime-fiber sheared convolution norm after inserting a partition filtration via the simplified profile functional. -/
theorem prime_fiber_shear_insert_pairing_ge
    {τ : ℝ} (hτ : 0 ≤ τ) (hSmallProbParam : 8 * Fintype.card I * τ ≤ 1 / 2)
    (E : I → DigitSampleSpace → ZMod (p ^ n)) (hE : IsLocallyUniform fun ω α ↦ E α ω) (s : Option ℤ) (hs : optionIntToProjectivePoint p s ∉ N)
    {Θ : Type} [Fintype Θ] (Z : DigitSampleSpace → Θ) (integerNodeProjectiveConv : IsLocallyUniform Z) (hΘ : (Fintype.card Θ : ℝ) ≤ exp (2 * T))
    (A : Finset I) (hAuxiliaryWitnessSpec : i ∉ A) (hjNotMemActive : j ∉ A) (idxType : Θ → ZMod (p ^ n)) (κ : I → Θ → ZMod (p ^ n))
    (hL : uniformEventProb (fun ω ↦ optionShearLinearComb E i j s ω ≠ idxType (Z ω)) ≤ τ)
    (hA : ∀ α ∈ A, uniformEventProb (fun ω ↦ E α ω ≠ κ α (Z ω)) ≤ τ) (t : ℝ≥0) (ht : (t : ℝ) ≤ exclSet) :
    let x := shearedDigitFiltration S n b E i j
    ∀ r, radialNorm (realPlaceFourierKernel p N (extendFamilyToOnePoint x) r) ^ 2 + 2 * N.card * localPairingTarget p n b i j A t -
        projectiveFanoErrorTerm exclSet T τ (Fintype.card I) N.card ≤
      radialNorm (realPlaceFourierKernel p (insert (optionIntToProjectivePoint p s) N) (update (extendFamilyToOnePoint x) (optionIntToProjectivePoint p s) (t • kernelPartitionFiltration W Z)) r) ^ 2 := by
  dsimp only
  intro r
  -- Group the pivot with the active coordinates and split off their complement.
  let M := ZMod $ p ^ n
  let c : M := s.elim 0 Int.cast
  let l := s.elim j fun _ ↦ i
  let B := insert l A
  let u : B := ⟨l, by grind⟩
  let e := piEquivPiSubtypeProd (· ∈ B) fun _ ↦ M
  rcases locally_uniform_pair_iff.mp $ locally_uniform_comp_equiv (uniform_sheared_coords hij hE c) e with ⟨hX, hY, hi⟩
  rcases exists_uniform_indep_of_local (B → M) $ hE.1.commonRefinement integerNodeProjectiveConv.1 with ⟨R, hR, hind⟩
  have hr := indep_of_left_factor hind.symm $ determined_by_pair_right _ _

  -- A union bound controls the probability of a disagreement anywhere in B.
  refine
    have hx : _ ≤ #B.attach • τ := ?_
    let ⟨U, Z', hUZ, hf, hg, hp⟩ :=
      exists_coupled_uniform_approx integerNodeProjectiveConv hR hr (fun z a ↦ update κ l idxType a z) hX hx
    ?_
  · simp_rw [ne_iff]
    apply le_trans $ GaloisShuktaAnalysis.FiniteEventUnion.fin_prob_exists_le_sum _
    apply sum_le_card_nsmul
    rintro ⟨a, ha⟩ -
    by_cases h : a = l
    · simpa [h, ← shear_coord_option_eq_linear_comb hij] using hL
    simpa (disch := grind) [shearResidueTuple] using hA a $ by grind

  have hu := eventProb_le_add_of_covered hp hx
    fun _ h g ↦ not_not_intro $ of_not_not g ▸ of_not_not h
  rcases exists_uniform_approx_indep_new_context (locally_uniform_fst_of_pair hUZ).1 hY.1 hY hi.symm
    with ⟨V, hV, hv, hq⟩
  simp [uniformEventProb] at hu hq
  have hB := B.card_le_univ
  rify at hB

  -- Reassemble the two coupled tuples and undo the shear.
  let G := flip $ e.symm ∘ commonRefinement U V
  let E' := shearResidueTuple G i j $ -c
  have hE' := uniform_sheared_coords hij
    (locally_uniform_comp_equiv (locally_uniform_pair_iff.mpr ⟨locally_uniform_fst_of_pair hUZ, hV, hv.symm⟩) e.symm) $ -c

  -- The same error bound works for N and for the enlarged set of nodes.
  have h0 := le_trans t.2 ht
  set f := fanoBound ..
  have : 0 ≤ f := sqrt_nonneg _
  have hErr : exclSet ^ 2 * T ^ 2 * (1 + 16 * N.card.succ ^ 2 * f) ≤
      exclSet ^ 2 * T ^ 4 * (1000 + 1000 * #N ^ 2 * f) := by
    gcongr 3 <;> norm_cast
    nlinarith

  have cmp := shear_conv_norm_sq_le_of_prob_close S b hij hT hn hcard hb profile_le_max_bound h0 hτ hSmallProbParam
  have coord (a : B) : G a = _ := funext fun _ ↦ dite_eq_left a.property
  rcases coord_zeroedRest_factors_iff U Z' u with ⟨f1, f2⟩
  have hclose (d : M) (a : I) : uniformEventProb
      (fun ω ↦ shearResidueTuple E' i j d a ω ≠ shearResidueTuple E i j d a ω) ≤ 8 * Fintype.card I * τ := by
    apply le_trans $ eventProb_le_add_of_covered hu hq _
    · nlinarith
    simp +contextual [E', G, flip, e, shearResidueTuple, update, ite_apply, hij.symm]

  have hF :=
    coord u ▸ shear_coord_frame_relation hij G s
  have hActive (a : I) (ha : a ∈ A) :
      ∃ (Δ' : Type) (complementVar : DigitSampleSpace → Δ'), Indep (E' a) complementVar ∧
        IsDeterminedBy (commonRefinement (U · u) (zeroedCoordWithAux U Z' u)) (commonRefinement (E' a) complementVar) ∧
        IsDeterminedBy (commonRefinement (E' a) complementVar) (commonRefinement (U · u) (zeroedCoordWithAux U Z' u)) := by
    let v : B := ⟨a, mem_insert_of_mem ha⟩
    rcases coord_zeroedRest_factors_iff U Z' v with ⟨g1, g2⟩
    unfold E' shearResidueTuple
    erw [update_of_ne $ ne_of_mem_of_not_mem ha hAuxiliaryWitnessSpec, coord v]
    exact ⟨_, _, indep_coord_zeroedRest hUZ v, residue_comparison_bound f1 g2,
      residue_comparison_bound g1 f2⟩
  let err : ℝ := 10 ^ 3 * exclSet ^ 2 * T ^ 4 * (1 + N.card ^ 2 * f)
  have h1 := cmp E E' hE hE' (by simpa [ne_comm] using hclose) N .infty 0 (by simp; positivity)
  erw [update_eq_self, update_eq_self] at h1
  grw [Nat.le_succ #N] at h1
  have h2 :
      radialNorm (primePointComplexFourierKernel (insert (optionIntToProjectivePoint p s) N)
        (update (extendFamilyToOnePoint (shearedDigitFiltration S n b E' i j)) (optionIntToProjectivePoint p s)
          (t • kernelPartitionFiltration W (commonRefinement (U · u) (zeroedCoordWithAux U Z' u))))) ^ 2 - err ≤
        radialNorm (primePointComplexFourierKernel (insert (optionIntToProjectivePoint p s) N)
          (update (extendFamilyToOnePoint (shearedDigitFiltration S n b E i j)) (optionIntToProjectivePoint p s)
            (t • kernelPartitionFiltration W Z))) ^ 2 := by
    dsimp [err]
    rw [sub_le_iff_le_add,
      partitionFiltration_eq_of_mutual_factor (residue_comparison_bound f1 hf) $ residue_comparison_bound hg f2]
    have hR' : H R ≤ T ^ 2 := by
      simp [M, hR.H, sq]
      grw [hB, hcard, hn]
    apply le_trans $ cmp E' E hE' hE hclose ..
    · rw [card_insert_of_notMem hs, ← radialNorm_sq_lift_insert_indep_pair hs _
        integerNodeProjectiveConv.1 hR hind.symm hr _ (determined_by_pair_right _ _) t]
      · grw [hR', ht]
        linarith
      rintro (_|_) hv
      · contradiction
      apply fixed_by_stabilizer_mono _ $ digit_box_stabilizer_fixed S hb $ uniform_sheared_coords hij hE _
      simp [IsDeterminedBy, funext_iff]
      grind [shear_coord_congr_pointwise]
    have := Nonempty.map Z inferInstance
    rw [← log_le_iff_le_exp $ by positivity] at hΘ
    rw [radial_norm_smul, mul_comm 2, mul_assoc]
    gcongr
    · exact dist_nonneg
    apply le_of_sq_le_sq _ $ by positivity
    rw [norm_sq_partitionFiltration $ hr.1.commonRefinement hR.1, hr.H, integerNodeProjectiveConv.H]
    nlinarith

  have hex := shear_family_fourier_insert_pairing_ge S i j b N hW hij hb (fun m μ _ ↦ hint m μ)
    (fun m μ _ ↦ or_iff_not_imp_left.mpr fun h ↦ (profile_gap_bounds m μ (sub_ne_zero.mpr (NNReal.coe_injective.ne h))).2) hInftyNotMemN hk E' hE' hs hF (indep_coord_zeroedRest hUZ u) A hAuxiliaryWitnessSpec hjNotMemActive hActive t r
  have hnum := const_profile_pairing_sum_lower_bound hW hT hn (hb i) (hb j) (fun m μ ↦ profile_le_max_bound i m μ) (hsupp i) hint N hk profile_gap_bounds t ht
  simp only [radialNorm_fourierKernel_eq_lift] at hex ⊢
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (show 2 ≤ (4 : ℕ) by decide)) (sq_nonneg exclSet)
  have h5 : exclSet ^ 2 * T ^ 4 ≤ exclSet ^ 2 * T ^ 4 * (1 + (N.card : ℝ) ^ 2 * f) := by
    exact le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sqrt_nonneg _)))
  have hExcessErrorZero : 2 * err + 100 * exclSet ^ 2 * T ^ 2 ≤
      projectiveFanoErrorTerm exclSet T τ (Fintype.card I) N.card := by
    unfold projectiveFanoErrorTerm
    change 2 * err + _ ≤ 10 ^ 4 * exclSet ^ 2 * T ^ 4 * (1 + N.card ^ 2 * f)
    dsimp only [err]
    nlinarith only [h4, h5, show 0 ≤ exclSet ^ 2 * T ^ 4 by positivity]
  dsimp only [err] at h2 hExcessErrorZero
  unfold localPairingTarget
  nlinarith only [h1, h2, hnum, hex, hErr, hExcessErrorZero]

variable (hTermLowerNonneg : 0 < exclSet) (E : I → DigitSampleSpace → ZMod (p ^ n)) (hE : IsLocallyUniform fun ω α ↦ E α ω)
include hTermLowerNonneg hE

open ReindexShearPair Fintype Equiv Cone in
/-- Proves norm and approximation estimates for the Fourier kernel of a sheared multi-coordinate digit filtration. -/
theorem shear_family_fourier_norm_bounds :
    let x := shearedDigitFiltration S n b E i j
    (∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') ∧ (∀ s : ℤ, radialNorm (x s) ^ 2 = sumConeSelfPairing p n b) ∧
    (∀ r, (N.card : ℝ) ^ 2 * sumConeSelfPairing p n b - 2 * N.card * restrictedProfileDiffSum p n (b i) (b j) ≤
      radialNorm (realPlaceFourierKernel p N (extendFamilyToOnePoint x) r) ^ 2) ∧
    (∀ s : ℤ, dist (realPlaceFourierKernel p N (extendFamilyToOnePoint x) ((s : ZMod p) : OnePoint (ZMod p))) ((N.card : ℝ≥0) • x s) ≤
      2 * exclSet * T) ∧
    dist (realPlaceFourierKernel p N (extendFamilyToOnePoint x) OnePoint.infty)
      ((N.card : ℝ≥0) • assembleDigitBox S n b fun ω α ↦ E (swap i j α) ω) ≤ 2 * exclSet * T := by
  have h := sheared_family_fourierKernel_estimate S ()
    (fun α ↦ b (reindexCoordinates hij α)) N hW hT hn (by
    rw [card_congr (reindexCoordinates hij)]; simp_all) (fun α ↦ hb _) (fun α ↦ profile_le_max_bound _) (fun α ↦ hsupp _)
    hint hInftyNotMemN hk (by simp only [reindexCoordinates, coe_fn_mk]; grind) (lt_min one_pos hTermLowerNonneg) (min_le_right _ _) le_rfl
    (fun α ↦ E (reindexCoordinates hij α)) (DigitProbabilityLemmas.locally_uniform_comp_equiv hE
      (piCongrLeft (fun _ ↦ ZMod (p ^ n)) (reindexCoordinates hij)).symm)
  have hnorm : sumConeSelfPairing p n (fun α ↦ b (reindexCoordinates hij α)) = sumConeSelfPairing p n b := sum_equiv (reindexCoordinates hij) _ _ fun _ ↦ rfl
  rw [show shearedDigitFiltration S n (fun α ↦ b (reindexCoordinates hij α)) (fun α ↦ E (reindexCoordinates hij α)) none (some (.inr ())) =
      shearedDigitFiltration S n b E i j by
    funext s
    unfold shearedDigitFiltration
    rw [← Cone.multi_filtration_reindex_equiv S (reindexCoordinates hij) hb (by
      have h := WeightedDigitAssembly.uniform_of_fiberwise_coordinate_update hE hij 1 (s : ZMod (p ^ n))
      aesop)]
    congr 1
    funext ω α
    rw [shear_coord_eq_update, shear_coord_eq_update]
    rcases α with _ | (⟨x, hx1, hx2⟩ | ⟨⟩)
    · simp [reindexCoordinates]
    · simp [reindexCoordinates, hx1]
    · simp [reindexCoordinates, Ne.symm hij], hnorm] at h
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ?_⟩
  -- At infinity the shear interchanges the two distinguished coordinates.
  have hac m μ (_ : μ ∈ DigitFiltrationSynthesis.openDigitInterval p) := hint m μ
  have hkern := InftyFourierShear.fourier_kernel_shear_at_infty S hW hb hij hac hk
    (fun m μ _ ↦ or_iff_not_imp_left.mpr fun h ↦ (profile_gap_bounds m μ (sub_ne_zero.mpr (NNReal.coe_injective.ne h))).2)
    (fun v hv h ↦ hInftyNotMemN (h ▸ hv)) hE (DigitProbability.indep_const_of_local hE.1)
    (fun _ _ ↦ ShiftedLatticeFiltration.zero_fixed_by_stabilizer _)
  rw [ProjectiveDigit.fiber_zero_family, box_zero_right] at hkern
  rw [ProjectiveDigit.fiber_congr_on_finset N OnePoint.infty ?_, hkern,
    dist_scale_cone_points, NNReal.coe_natCast]
  · have key := dist_sq_digit_box_eq_sum S
      (rebalanced_profile_family_is_bounded hW hb hij hk hsupp hac
        fun m μ _ ↦ or_iff_not_imp_left.mpr fun h ↦ (profile_gap_bounds m μ (sub_ne_zero.mpr (NNReal.coe_injective.ne h))).2) hb
      (InftyFourierShear.uniform_comp_swap hE i j)
    have h := rebalanced_profile_family_l2_le hW hT hn hb hij hk le_rfl hac
      (by grind)
      (lt_min one_pos hTermLowerNonneg) (min_le_right _ _)
    rwa [← key, Real.sqrt_sq dist_nonneg] at h
  · intro v hv
    cases v using OnePoint.rec with
    | infty => exact (hInftyNotMemN hv).elim
    | coe w =>
      rw [box_zero_right]
      change shearedDigitFiltration S n b E i j (w.val : ℤ) = _
      unfold shearedDigitFiltration
      congr 1
      funext ω α
      rw [ReindexShearPair.shear_coord_eq_update, Int.cast_natCast]
      rfl

end ShuktaAnalysis.Field
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta DigitFiltrations MetricCone PolynomialFiltrations

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Relates the radial norm of the prime-fiber Fourier kernel to the projective convolution in the algebraic closure. -/
theorem InftyNodePairing.InftyFiberHelpers.radialNorm_fourier_eq_projectiveConv (w : ShuktaAnalyticData L) (P : Nat.Primes) [Fact (P : ℕ).Prime] (C : Finset (OnePoint (ZMod P)))
    (Z : OnePoint (ZMod P) → (w.core P).W'.M.F) (r : OnePoint (ZMod P)) :
    radialNorm (realPlaceFourierKernel (P : ℕ) C Z r) = radialNorm (projectiveConv (P : ℕ) (C.map (primePointEmbedding (P : ℕ)))
      (fun s ↦ (w.core P).levelSliceRel (Z (Function.invFun (primePointEmbedding (P : ℕ)) s))) (primePointEmbedding (P : ℕ) r)) := by
  rw [← ((w.core P).core_map_preserves_pairing_norm (realPlaceFourierKernel (P : ℕ) C Z r) 0).2]
  unfold realPlaceFourierKernel Core.levelSliceRel
  rw [projective_conv_map_hom]

open Fintype in
theorem prod_index_card_le_of_hyp
    {ι : Type} [Fintype ι] {w : ShuktaAnalyticData L} {T : ℝ}
    (hcard : (card w.D : ℝ) * card ι ≤ T) :
    (card (ι × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
  rwa [card_prod, PrimePowerResidueTower.card_galois_eq_card_basis w, mul_comm, Nat.cast_mul]

open Real Cone in
private theorem digitBox_norm_le {p n : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense]
    {D : SingleDigitFiltrationSystem W} (S : DigitFiltrationSynthesis.FiltrationMatrixInput D)
    {ι : Type} [Fintype ι] [DecidableEq ι] {b : ι → ℕ → ℝ → ℝ≥0} {F : DigitSampleSpace → ι → ZMod (p ^ n)}
    (hb : ∀ i, IsBoundedDecreasingDigitProfile n (b i)) (hF : IsLocallyUniform F)
    {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) (hcard : (Fintype.card ι : ℝ) ≤ T)
    (hn : n * log p ≤ T) (hbound : ∀ i μ, (b i 0 μ : ℝ) ≤ M) :
    radialNorm (assembleDigitBox S n b F) ≤ M * T := by
  have h := radial_norm_digit_box_le S hb
    (fun i μ _ ↦ (le_toNNReal_iff_coe_le hM).2 (hbound i μ)) hF
  rw [coe_toNNReal _ hM] at h
  refine h.trans (mul_le_mul_of_nonneg_left ((sqrt_le_left hT).2 ?_) hM)
  rw [mul_assoc, pow_two]
  exact mul_le_mul hcard hn (by positivity) hT

namespace FinitePointPairing.IntNodeLift

open Finset Nat GaloisShearLifts in
/-- Constructs integral node matrix data from integer node parameters and an existing projective node family. -/
def mkIntegralNodeData (w : ShuktaAnalyticData L) {k : ℕ} (cN : Fin k → ℤ) (D : DivisorFiltrationData w.W.M k)
    (hg : ∀ v, D.g v = toF (upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.IsFinitelyGeneratedFiltration (D.z v))
    (hneg : ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1) :
    w.IntegralNumberFieldNodeFamily k where
  toDivisorFiltrationData := D
  integralNodeMatrices v := upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L)
  cast := hg
  one v := by simp [upperUnipotentShearMatrix, Matrix.det_fin_two]
  fin := hfin
  H := k + 3
  one_le := by omega
  bound v i l := by
    refine (ExtendedNodeLift.house_nodeMatrix_entry_le _ i l).trans ?_
    rw [house_int_cast_natAbs]
    have := hneg v
    norm_cast
    omega

end FinitePointPairing.IntNodeLift

section

variable {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {n : ℕ} {T exclSet suppCut τ tauCap ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {indexedStep : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → 𝓞 L}
  {cN : Fin k → ℤ} {D : PolynomialFiltrations.DivisorFiltrationData w.W.M k}

namespace FinitePointPairing

open Classical Finset Function Fin Real in
/-- Lower-bounds the global squared-norm gap after inserting a node at the projective point of `s` over one good prime. -/
theorem prime_fiber_node_insert_norm_sq_ge (hI : GaloisProjectiveNodeInput w ω n T exclSet suppCut τ tauCap ε e₁ R B j indexedStep b k V cN D)
    {P : Nat.Primes} (hSelectedWitnessCondition : P ∈ ω.S) (hinj : Injective fun v ↦ (cN v : ZMod (P : ℕ)))
    (E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) (hRotatedCoordsUnif : IsLocallyUniform fun o α ↦ E' α o)
    (hSelectedPrimeReducedNodeDistLe : ∀ v, dist (w.reducedSubspaceHom P (D.z v)) (w.toRationalShuktaData.assembleDigitBox P n b
      (shearResidueTuple E' (none, indexedStep) (some (.inr j), indexedStep) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {t : ℝ} (hAlmostEverywhereCondition : 1 ≤ t) (ht : t ≤ exclSet) {Θ : Type} [Fintype Θ] (Z : DigitSampleSpace → Θ) (integerNodeProjectiveConv : IsLocallyUniform Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ exp (2 * T)) (s : Option ℤ) (hs : ∀ v, ((cN v : ZMod P) : OnePoint (ZMod P)) ≠ optionIntToProjectivePoint P s)
    (A : Finset (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) (hAuxiliaryWitnessSpec : (none, indexedStep) ∉ A) (hPivotPairNotMem : (some (.inr j), indexedStep) ∉ A)
    (idxType : Θ → ZMod ((P : ℕ) ^ n)) (K : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → Θ → ZMod ((P : ℕ) ^ n))
    (hL : uniformEventProb (fun o ↦ optionShearLinearComb E' (none, indexedStep) (some (.inr j), indexedStep) s o ≠ idxType (Z o)) ≤ tauCap)
    (hActiveCoordsProbLe : ∀ α ∈ A, uniformEventProb (fun o ↦ E' α o ≠ K α (Z o)) ≤ tauCap) {G : ℝ}
    (hG : localPairingTarget P n b (none, indexedStep) (some (.inr j), indexedStep) A t.toNNReal = G)
    (E₁ : w.IntegralNumberFieldNodeFamily (k + 1)) (hExtMatInit : ∀ v : Fin k, E₁.integralNodeMatrices v.castSucc = upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L))
    (hExtMatLast : ∀ hP, mappedFirstRowForm (w.ι P hP) (E₁.integralNodeMatrices (last k))
      (toRealCoordinates (primePointEmbedding P (optionIntToProjectivePoint P s))) = 0)
    (hExtFiltInit : ∀ v : Fin k, E₁.z v.castSucc = D.z v)
    (hy : dist (w.reducedSubspaceHom P (E₁.z (last k))) (t.toNNReal • kernelPartitionFiltration (w.A.res P) Z) ≤ 3)
    (hUniformPointwiseBound : ∀ hP : P ∈ w.CoordinateSubspace, ∀ nd : Fin (k + 1) → OnePoint (primeFieldAlgClosure P), Injective nd →
      (∀ v, mappedFirstRowForm (w.ι P hP) (E₁.integralNodeMatrices v) (toRealCoordinates (nd v)) = 0) → ∀ (z : OnePoint (primeFieldAlgClosure P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.reducedSubspaceHom P (E₁.z v)) → ∀ (s : OnePoint (primeFieldAlgClosure P)) (p : L × L), p ≠ 0 →
        radialNorm (projectiveConv (P : ℕ) (univ.image nd) z s) ^ 2 ≤ radialNorm ((E₁.h w.W.mass).evaluationFiber p) ^ 2 + 1) :
    2 * k * G - globalProjectiveErrorTerm exclSet T tauCap e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      radialNorm ((E₁.h w.W.mass).evaluationFiber (0, 1)) ^ 2 - radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ^ 2 := by
  let p : ℕ := P
  have : Fact p.Prime := ⟨P.2⟩
  have h7 := ω.seven_le_supported_prime P hSelectedWitnessCondition
  have hP := hI.hω hSelectedWitnessCondition
  let S := w.sys P h7
  let i := ((none : Option (σ₀ ⊕ σ₁)), indexedStep)
  let l := (some (Sum.inr j : σ₀ ⊕ σ₁), indexedStep)
  have hil : i ≠ l := by simp [i, l]
  have hk := hI.hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hT := hI.hT
  have hM := hI.hundred_le_max_bound
  have ht0 : 0 ≤ t := by linarith
  have hcard := prod_index_card_le_of_hyp hI.hcard
  have hsupp α m μ h := (hI.hsupp α m μ h).imp_right
    (·.trans_le (hI.supp_cut_le_prime P hSelectedWitnessCondition))
  have he := dist_nonneg.trans (hSelectedPrimeReducedNodeDistLe ⟨0, by omega⟩)
  let a := optionIntToProjectivePoint p s
  let N := univ.image fun v ↦ ((cN v : ZMod p) : OnePoint (ZMod p))
  have hin := OnePoint.coe_injective.comp hinj
  have hN : #N = k := (card_image_of_injective _ hin).trans (card_fin _)
  have ho : OnePoint.infty ∉ N := by simp [N]
  have ha : a ∉ N := by simpa [N, a] using hs
  have hW := w.explicit_digit_interval_criteria
  have ht1 : 1 ≤ T := by linarith
  have hn := hI.hn P hSelectedWitnessCondition
  have hgap := hN.symm ▸ hI.profile_gap_bounds
  have hcong := (shear_family_fourier_norm_bounds S b N hW ht1 hn hil hcard
    hI.hb hI.profile_le_max_bound hsupp hI.hint ho (hk.trans hN.ge) hgap (by positivity) E' hRotatedCoordsUnif).1
  let x := shearedDigitFiltration S n b E' i l
  have hlow := prime_fiber_shear_insert_pairing_ge S b N hW ht1 hn hil hcard
    hI.hb hI.profile_le_max_bound hsupp hI.hint ho (hk.trans hN.ge) hgap
    (hI.hτ.trans hI.tau_le_tau_cap) hI.tau_cap_small E' hRotatedCoordsUnif s ha Z integerNodeProjectiveConv hΘ A
    hAuxiliaryWitnessSpec hPivotPairNotMem idxType K hL hActiveCoordsProbLe t.toNNReal (by rwa [coe_toNNReal _ ht0]) .infty
  rw [hN, hG] at hlow
  let f := extendFamilyToOnePoint x
  have hf v : radialNorm (f v) ≤ exclSet * T := by
    cases v using OnePoint.rec with
    | infty => simp [f, extendFamilyToOnePoint, radialNorm]; positivity
    | coe v =>
      exact digitBox_norm_le S hI.hb (uniform_sheared_coords hil hRotatedCoordsUnif _)
        (by positivity) (by positivity) hcard hn (fun i μ ↦ hI.profile_le_max_bound i 0 μ)
  let ρ : OnePoint (ZMod p) ↪ OnePoint (primeFieldAlgClosure P) := primePointEmbedding p
  have hρ v : invFun ρ (ρ v) = v := leftInverse_invFun ρ.injective _
  let nd v := ρ ((cN v : ZMod p) : OnePoint (ZMod p))
  let nd' : Fin (k + 1) → _ := snoc nd (ρ a)
  have hi : Injective nd := ρ.injective.comp hin
  have hi' : Injective nd' := snoc_injective_of_injective hi (fun ⟨v, hv⟩ ↦ hs v (ρ.injective hv))
  have hmap : univ.image nd = N.map ρ := by unfold N; rw [map_eq_image, image_image]; rfl
  have hmap' : univ.image nd' = (insert a N).map ρ := by
    rw [map_insert, ← hmap]
    ext
    simp [nd', exists_fin_succ', or_comm, eq_comm]
  have hmat (c : ℤ) : mappedFirstRowForm (w.ι P hP) (upperUnipotentShearMatrix (c : 𝓞 L))
      (toRealCoordinates (ρ ((c : ZMod p) : OnePoint (ZMod p)))) = 0 := by
    simp [ρ, primePointEmbedding, mappedFirstRowForm, toRealCoordinates, upperUnipotentShearMatrix]
  let Y := IntNodeLift.mkIntegralNodeData w cN D hI.hg hI.hfin hI.hneg
  let z := extend nd (w.reducedSubspaceHom P ∘ D.z) 0
  let z' := extend nd' (w.reducedSubspaceHom P ∘ E₁.z) 0
  have hbase := (projectiveConv_norm_sq_prime_comparison w ω hI.hω Y).1 P hP nd hi
    (fun v ↦ hmat (cN v)) z (hi.extend_apply _ _) (ρ .infty) (0, 1) (by simp)
  have hext := hUniformPointwiseBound hP nd' hi' (by
    intro v
    induction v using lastCases with
    | last => simp only [nd', snoc_last]; exact hExtMatLast hP
    | cast v => rw [hExtMatInit]; simp only [nd', snoc_castSucc]; exact hmat (cN v))
    z' (hi'.extend_apply _ _) (ρ .infty) (0, 1) (by simp)
  let F := t.toNNReal • kernelPartitionFiltration (w.core P).W' Z
  let f' := update f a F
  let lift (g : OnePoint (ZMod p) → (w.core P).W'.M.F) r := (w.core P).levelSliceRel (g (invFun ρ r))
  let C (M : Finset (OnePoint (primeFieldAlgClosure P))) (y : OnePoint (primeFieldAlgClosure P) → (w.A.res P).M.F) :=
    projectiveConv p M y (ρ .infty)
  let M := univ.image nd
  let M' := univ.image nd'
  have hsum : ∑ v, dist (w.reducedSubspaceHom P (D.z v)) (lift f (nd v)) ≤ k * e₁ := by
    refine (sum_le_card_nsmul _ _ e₁ fun v _ ↦ ?_).trans_eq (by simp)
    simp only [lift, nd, hρ, f, extendFamilyToOnePoint]
    change dist _ ((w.core P).levelSliceRel (x ((cN v : ZMod p).val : ℤ))) ≤ _
    have hx : x ((cN v : ZMod p).val : ℤ) = x (cN v) := hcong _ _ (by simp [← ZMod.intCast_eq_intCast_iff])
    rw [hx]
    have h := hSelectedPrimeReducedNodeDistLe v
    rw [ShuktaAnalyticData.multidigit_assembly_eq_core_image _ P h7] at h
    exact h
  have hb : radialNorm (C M z) ≤ radialNorm (C M (lift f)) + k * e₁ := by
    refine (IsGridStep.radial_norm_le_add_dist _ _).trans (add_le_add le_rfl ((dist_projective_conv_le ..).trans ?_))
    unfold M z
    rw [sum_image hi.injOn]
    simpa only [hi.extend_apply, comp_apply] using hsum
  have hd : radialNorm (C M' (lift f')) - (k * e₁ + 3) ≤ radialNorm (C M' z') := by
    apply sub_le_iff_le_add.mpr
    refine (IsGridStep.radial_norm_le_add_dist _ _).trans (add_le_add le_rfl ?_)
    rw [dist_comm]
    refine (dist_projective_conv_le ..).trans ?_
    have hz v : z' (nd' v) = w.reducedSubspaceHom P (E₁.z v) := hi'.extend_apply _ _ _
    unfold M'
    rw [sum_image hi'.injOn, sum_univ_castSucc]
    simp only [hz, hExtFiltInit]
    simp only [nd', snoc_castSucc, snoc_last]
    refine add_le_add ?_ ?_
    · simpa (disch := apply hs) only [lift, f', nd, hρ,
        update_of_ne] using hsum
    · unfold lift f'
      erw [hρ, update_self]
      unfold F
      rw [Core.core_map_smul, Core.core_map_partitionFiltration _ integerNodeProjectiveConv.1]
      exact hy
  have hnF : radialNorm F ≤ exclSet * T := by
    have := Nonempty.map Z inferInstance
    rw [← log_le_iff_le_exp (by positivity)] at hΘ
    unfold F
    rw [radial_norm_smul, coe_toNNReal _ ht0]
    refine mul_le_mul ht ?_ (radial_norm_nonneg _) (by positivity)
    apply le_of_sq_le_sq _ (by positivity)
    rw [norm_sq_partitionFiltration integerNodeProjectiveConv.1, integerNodeProjectiveConv.H]
    nlinarith
  have hnK U (g : OnePoint (ZMod p) → (w.core P).W'.M.F) (hg : ∀ v, radialNorm (g v) ≤ exclSet * T) :
      radialNorm (realPlaceFourierKernel p U g .infty) ≤ U.card * (exclSet * T) :=
    (PrimeNodeReduction.radialNorm_fourier_kernel_le_sum ..).trans
      ((sum_le_card_nsmul _ _ _ fun u _ ↦ hg u).trans_eq (nsmul_eq_mul ..))
  have hu := hnK N f hf
  have hu' := hnK (insert a N) f' fun v ↦ by by_cases h : v = a <;> simp [f', h, hnF, hf]
  rw [card_insert_of_notMem ha, hN, Nat.cast_add, Nat.cast_one] at hu'
  rw [hN] at hu
  rw [InftyNodePairing.InftyFiberHelpers.radialNorm_fourier_eq_projectiveConv w P,
      ← hmap] at hu hlow
  rw [InftyNodePairing.InftyFiberHelpers.radialNorm_fourier_eq_projectiveConv w P,
      ← hmap'] at hu' hlow
  have hb' := PrimeNodeReduction.sq_le_sq_add_two_mul_of_le_add (radial_norm_nonneg _) hb hu (by positivity)
  have hd' := PrimeNodeReduction.sq_sub_two_mul_le_sq_of_sub_le
    (radial_norm_nonneg _) (radial_norm_nonneg _) (by positivity) hd hu'
  have he1 := hI.he₁.trans (le_mul_of_one_le_right (by positivity) ht1)
  have hsq := mul_le_mul_of_nonneg_left he1 (show 0 ≤ (k : ℝ)^2 * e₁ by positivity)
  have herr : 2 * ((k : ℝ) + 1) * (exclSet * T) * (k * e₁ + 3) ≤
      4 * k ^ 2 * (e₁ + 3) * exclSet * T := by
    grw [show (k : ℝ) + 1 ≤ 2 * k by linarith, show k * e₁ + 3 ≤ (k : ℝ) * (e₁ + 3) by linarith]
    exact le_of_eq (by ring)
  change radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ^ 2 ≤ _ at hbase
  unfold globalProjectiveErrorTerm
  linarith only [hb', hd', hlow, hbase, hext, hsq, herr,
    show 0 ≤ (k : ℝ) ^ 2 * exclSet * T by positivity,
    show 0 ≤ (k : ℝ) ^ 2 * e₁ * exclSet * T by positivity, show 0 ≤ exclSet ^ 2 * T by positivity]

end FinitePointPairing

namespace InftyNodePairing

/-- Unimodular 2x2 matrix over the ring of integers whose first-row kernel is the point at infinity. -/
def inftyNodeMatrix : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0]

theorem toF_inftyNodeMatrix_eq : (toF (inftyNodeMatrix (L := L)) : Matrix (Fin 2) (Fin 2) L) = projectiveChartMatrix (OnePoint.infty : OnePoint L) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toF, inftyNodeMatrix, projectiveChartMatrix]

open Classical Finset in
/-- Active index set pairing active base indices with all Galois embeddings and the pivot with off-step embeddings. -/
def inftyActiveIndexSet {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] (A₀ : Finset (σ₀ ⊕ σ₁)) (j : σ₁) (indexedStep : L ≃ₐ[ℚ] L) :
    Finset (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) :=
  (A₀.image some) ×ˢ univ ∪ (univ.filter (· ≠ indexedStep)).image fun τ'' ↦ (some (.inr j), τ'')

end InftyNodePairing

open Classical FinitePointPairing Fintype Real Fin Nat in
private theorem exists_node_pairing_lower_bound
    (hI : GaloisProjectiveNodeInput w ω n T exclSet suppCut τ tauCap ε e₁ R B j indexedStep b k V cN D)
    {t : ℝ} (ht₁ : 1 ≤ t) (ht : t ≤ exclSet) {Θ : Type} [Fintype Θ] (Z : DigitSampleSpace → Θ)
    (hZ : IsLocallyUniform Z) (hΘ : (card Θ : ℝ) ≤ exp (2 * T))
    (M : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hM : M.det = 1)
    (ha : ∀ v, D.g v 0 0 * toF M 0 1 ≠ D.g v 0 1 * toF M 0 0)
    {A G : ℝ} (hA : 0 ≤ A) (hMA : ∀ i l, NumberField.house ((M i l : 𝓞 L) : L) ≤ A + 1)
    (hlog : log (1 + A) ≤ T ^ 2)
    (hgap : 1 ≤ R → 0 ≤ B → (card w.D : ℝ) ≤ T →
      ∀ E : w.IntegralNumberFieldNodeFamily (k + 1),
        (∀ v : Fin k, E.integralNodeMatrices v.castSucc = upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L)) →
        E.integralNodeMatrices (last k) = M →
        (∀ v : Fin k, E.z v.castSucc = D.z v) →
        (∀ P ∈ w.CoordinateSubspace, dist (w.reducedSubspaceHom P (E.z (last k)))
          (t.toNNReal • kernelPartitionFiltration (w.A.res P) Z) ≤ 3) →
        2 * (card w.D : ℝ) * integralNodeErrorWeight w E / ω.Λ ≤ 1 / 4 →
        0 ≤ e₁ ∧ 2 * k * G - globalProjectiveErrorTerm exclSet T tauCap e₁
          (card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
          radialNorm ((E.h w.W.mass).evaluationFiber (0, 1)) ^ 2 - radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ^ 2) :
    ∃ y : w.W.M.F, IsBoundedIntegralFiltration y (filtrationRankCutoff exclSet T) ∧
      dist y (t.toNNReal • kernelPartitionFiltration w.W Z) ≤ 3 ∧
      k * G - 2 * globalProjectiveErrorTerm exclSet T tauCap e₁
        (card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
        D.divisorFiltration.finiteJetPairing (toF M) y (filtrationRankCutoff exclSet T) := by
  have hk := hI.hk
  have hR1 : 1 ≤ R := by nlinarith [hI.cutoff_sq_le_R, sq_nonneg (exclSet * T)]
  have hB0 := (w.number_field_filtration_degree_nonneg (hI.hfin ⟨0, by omega⟩)).trans (hI.hD _)
  have hcard := w.card_basis_index_le_field_constant.trans hI.data_const_le_T
  have hT := hI.hT
  have hm := hI.hundred_le_max_bound
  have hT₁ : 1 ≤ T := by linarith
  have hT₀ : 0 < T := by linarith
  have ht₀ : 0 < t := by linarith
  have hM₀ : 0 < exclSet := by linarith
  have hH : H Z ≤ 2 * T := by
    have := Nonempty.map Z inferInstance
    rw [hZ.H]
    exact (log_le_iff_le_exp (by positivity)).2 hΘ
  have hMX : 20 * (1 + T + exclSet) + 1 ≤ exclSet * T := by
    nlinarith only [hT, hm, mul_nonneg (sub_nonneg.mpr hT) (sub_nonneg.mpr hm)]
  have hlog' : log (T * t) ≤ T + exclSet := by
    rw [log_mul hT₀.ne' ht₀.ne']
    linarith only [log_le_sub_one_of_pos hT₀, log_le_sub_one_of_pos ht₀, ht]
  have hRank : t * 20 * T * (1 + log (T * t)) + 3 ≤ (filtrationRankCutoff exclSet T : ℝ) := by
    refine le_trans ?_ (le_ceil _)
    have h1 : t * 20 * T * (1 + log (T * t)) ≤ exclSet * 20 * T * (1 + T + exclSet) := by
      have h3 := log_nonneg (one_le_mul_of_one_le_of_one_le hT₁ ht₁)
      calc
        _ ≤ exclSet * 20 * T * (1 + log (T * t)) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith only [h1, mul_le_mul_of_nonneg_left hMX (mul_nonneg hM₀.le hT₀.le), hT, hm]
  obtain ⟨y, hyf, hyI, hD, hdy, -, hPlace⟩ := exists_finitely_gen_approx_partition w hZ.1 hT₁
    (by nlinarith only [hH, hT]) ht₁ hRank
  have hyh : w.numberFieldFiltrationDegree y ≤ exclSet ^ 2 * T ^ 2 := by
    have h1 : t * T + t + 1 ≤ exclSet * (exclSet * T) := by
      nlinarith only [mul_le_mul_of_nonneg_right ht hT₀.le, ht, mul_le_mul_of_nonneg_left hMX hM₀.le, hm, hT]
    nlinarith only [hD, mul_le_mul_of_nonneg_right hI.data_const_le_T (show 0 ≤ t * T + t + 1 by positivity),
      mul_le_mul_of_nonneg_left h1 hT₀.le]
  have hny : radialNorm y ^ 2 ≤ 10 * exclSet ^ 2 * T := by
    let x := kernelPartitionFiltration w.W Z
    have hx : radialNorm x ≤ √(2 * T) := by
      rw [← sqrt_sq (radial_norm_nonneg x), norm_sq_partitionFiltration hZ.1]
      exact sqrt_le_sqrt hH
    have hy := IsGridStep.radial_norm_le_add_dist y (t.toNNReal • x)
    rw [radial_norm_smul, coe_toNNReal _ ht₀.le] at hy
    have h1 : 1 ≤ √(2 * T) := le_sqrt_of_sq_le (by linarith)
    have hy' : radialNorm y ≤ 2 * exclSet * √(2 * T) := by
      change dist y (t.toNNReal • x) ≤ 3 at hdy
      nlinarith only [hy, hdy, mul_le_mul_of_nonneg_left hx ht₀.le,
        mul_le_mul_of_nonneg_right ht (sqrt_nonneg (2 * T)), mul_le_mul_of_nonneg_left h1 hM₀.le, hm]
    calc
      _ ≤ (2 * exclSet * √(2 * T)) ^ 2 := pow_le_pow_left₀ (radial_norm_nonneg _) hy' 2
      _ = 8 * exclSet ^ 2 * T := by rw [mul_pow, sq_sqrt (by positivity)]; ring
      _ ≤ _ := by nlinarith only [show 0 ≤ exclSet ^ 2 * T by positivity]
  have hRank : (filtrationRankCutoff exclSet T : ℝ) ≤ R := by
    unfold filtrationRankCutoff
    linarith [ceil_lt_add_one (show 0 ≤ exclSet ^ 2 * T ^ 2 by positivity), hI.cutoff_sq_le_R]
  obtain ⟨E, hInit, hLast, hz, hRankInit, hLastZ, hLastRank, hErr⟩ :=
    exists_extended_integral_node_config w cN D hI.hg hI.hfin hI.hT hk hR1 hB0 hI.hR hI.hD hI.log_node_abs_le_sq
      hI.data_const_le_T hcard hI.hΛ M hM ha hA hMA hlog y hyf hyI hRank (by linarith [hI.cutoff_sq_le_R])
  obtain ⟨he₁, hNorm⟩ := hgap hR1 hB0 hcard E hInit hLast hz (fun P hP ↦ by rw [hLastZ]; exact hPlace P hP) hErr
  have hJet := half_norm_sq_increment_sub_le_pairing D E.toDivisorFiltrationData
    (fun v ↦ by rw [E.cast, hInit, hI.hg]) hz hRankInit (p := ((0 : L), (1 : L))) (by simp)
  rw [E.cast, hLast, hLastZ, hLastRank] at hJet
  change (radialNorm ((E.h w.W.mass).evaluationFiber (0, 1)) ^ 2 -
    radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ^ 2) / 2 - radialNorm y ^ 2 ≤ _ at hJet
  have hErrNorm : 10 * exclSet ^ 2 * T ≤ globalProjectiveErrorTerm exclSet T tauCap e₁
      (card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold globalProjectiveErrorTerm projectiveFanoErrorTerm fanoBound
    rw [← sub_nonneg]
    ring_nf
    positivity
  refine ⟨y, hyI, hdy, ?_⟩
  linarith only [hNorm, hJet, hny, hErrNorm, sq_nonneg (radialNorm y)]

open Classical FinitePointPairing InftyNodePairing Finset Function Real NumberField

variable (hI : GaloisProjectiveNodeInput w ω n T exclSet suppCut τ tauCap ε e₁ R B j indexedStep b k V cN D)
  (hkT : T ^ 60 ≤ (k : ℝ))
  (hExc : 1 / 10 + (k + 1) * (ε + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / ω.Λ) ≤ 1 / 2)
  (u : Option (𝓞 L)) (hu : u.elim True fun a ↦ ∀ v, indexedStep • a ≠ (cN v : 𝓞 L))
  (huT : u.elim True fun a ↦ log (1 + house (a : L)) ≤ T ^ 2)
include hI hkT hExc hu huT

open NumberField Real in
/-- The same prime event supplies separated nodes and digit approximations for insertion and evaluation. -/
theorem GaloisProjectiveNodeInput.good_node_fibers :
    ω.HasSmallExceptionalPrimeWeight (2 / 5) fun P ↦ ∀ hP : P ∈ w.CoordinateSubspace,
      Injective (fun v ↦ (cN v : ZMod P)) ∧
      (u.elim True fun a ↦ ∀ v, w.ι P hP (indexedStep • a - (cN v : 𝓞 L)) ≠ 0) ∧
      ∃ E, w.IsApproximateGaloisResidueFamily P n τ E V ∧ ∀ v,
        dist (w.reducedSubspaceHom P (D.z v)) (w.toRationalShuktaData.assembleDigitBox P n b
          (shearResidueTuple E (none, indexedStep) (some (.inr j), indexedStep) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁ := by
  let C := 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / ω.Λ
  have hT : 1 ≤ T := by linarith only [hI.hT]
  have hΛ := ω.prime_weight_normalizer_pos.le
  have hC : 0 ≤ C := by unfold C; positivity
  have log_one_add_house_smul_sub_le (u : 𝓞 L) (c : ℤ) (hu : log (1 + house (u : L)) ≤ T ^ 2) (hc : log (1 + |(c : ℝ)|) ≤ T ^ 2) : log (1 + house (((indexedStep • u - ((c : ℤ) : 𝓞 L) : 𝓞 L)) : L)) ≤ 2 * T ^ 2 := by
    let v := ((indexedStep • u : 𝓞 L) : L)
    have hv : (((indexedStep • u - ((c : ℤ) : 𝓞 L) : 𝓞 L)) : L) = v - (c : L) := by
      simp only [v, RingOfIntegers.coe_eq_algebraMap, map_sub, map_intCast]
    rw [hv]
    have h := IntegralFrameHeightBounds.house_sub_le_add_house v (c : L)
    rw [show house v = house (u : L) from FinitePointPairing.house_smul_ringOfIntegers _ _,
      house_intCast, Int.cast_abs] at h
    have h0 := house_nonneg (u : L)
    have h1 : 1 + house (v - (c : L)) ≤ (1 + house (u : L)) * (1 + |(c : ℝ)|) := by
      nlinarith only [h, mul_nonneg h0 (abs_nonneg (c : ℝ))]
    have h' := log_le_log (add_pos_of_pos_of_nonneg one_pos (house_nonneg (v - (c : L)))) h1
    rw [log_mul (by linarith) (by positivity)] at h'
    linarith only [h', hu, hc]
  have hOff v : ω.HasSmallExceptionalPrimeWeight C fun P ↦ ∀ hP : P ∈ w.CoordinateSubspace,
      u.elim True fun a ↦ w.ι P hP (indexedStep • a - (cN v : 𝓞 L)) ≠ 0 := by
    cases u with
    | none => exact (ω.exceptional_weight_zero_of_support (Q := fun _ ↦ True) (by simp)).mono ω hC (by simp)
    | some a =>
      have hd := ((w.card_basis_index_le_field_constant.trans hI.data_const_le_T).trans
        (le_self_pow₀ hT (by decide : 60 ≠ 0))).trans hkT
      refine (w.exceptional_weight_residue_vanishing hI.hω (sub_ne_zero.mpr (hu v))
        ((le_add_of_nonneg_left zero_le_one).trans
          ((log_le_iff_le_exp (add_pos_of_pos_of_nonneg one_pos (house_nonneg _))).1
            (log_one_add_house_smul_sub_le a (cN v) huT (hI.log_node_abs_le_sq v))))
        (one_le_exp (by positivity))).mono ω ?_ (fun _ _ ↦ id)
      rw [log_exp, ← mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul (by nlinarith) (by linarith) (sq_nonneg _) (by positivity)) hΛ
  have nodes := ω.exceptional_weight_finset_forall univ _ _ fun v _ ↦
    (hI.node_prime_approx v).exceptional_bound_of_comparison ω (hOff v)
  refine (hI.nodes_inj_mod_most_primes.exceptional_bound_of_comparison ω nodes).mono ω ?_ ?_
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold C at *
    linarith only [hExc, hC]
  rintro P hp ⟨hi, hv⟩ hP
  obtain ⟨E, hE⟩ := hI.exists_mod_approx P hp
  exact ⟨hi, by cases u with
    | none => trivial
    | some a => exact fun v ↦ (hv v (mem_univ _)).2 hP, E, hE, fun v ↦ (hv v (mem_univ _)).1 E hE⟩

/-- Insert a finite shear or the point at infinity into the integral frame. -/
theorem exists_projective_node_pairing
    (h3 : 3 * τ ≤ tauCap) {t : ℝ} (ht₁ : 1 ≤ t) (ht : t ≤ exclSet) {Θ : Type} [Fintype Θ]
    (Z : DigitSampleSpace → Θ) (hZ : IsLocallyUniform Z) (hΘ : (Fintype.card Θ : ℝ) ≤ exp (2 * T))
    (κ : Θ → 𝓞 L) (hκ : uniformEventProb (fun o ↦ κ (Z o) ≠
      u.elim (V (some (.inr j)) o) fun a ↦ V none o + a * V (some (.inr j)) o) ≤ tauCap / 3)
    (A : Finset (σ₀ ⊕ σ₁)) (hj : .inr j ∉ A) (hA : ∀ γ ∈ A, IsDeterminedBy (V (some γ)) Z) :
    ∃ y : w.W.M.F, IsBoundedIntegralFiltration y (filtrationRankCutoff exclSet T) ∧
      dist y (t.toNNReal • kernelPartitionFiltration w.W Z) ≤ 3 ∧
      k * galoisPairingTarget n b j indexedStep A t - 2 * globalProjectiveErrorTerm exclSet T tauCap e₁
        (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
        D.divisorFiltration.finiteJetPairing
          (toF (u.elim inftyNodeMatrix fun a ↦ upperUnipotentShearMatrix (indexedStep • a))) y (filtrationRankCutoff exclSet T) := by
  refine exists_node_pairing_lower_bound hI ht₁ ht Z hZ hΘ _ ?_ ?_
    (A := u.elim 0 fun a ↦ house ((indexedStep • a : 𝓞 L) : L)) ?_ ?_ ?_ ?_
  · cases u <;> simp [upperUnipotentShearMatrix, inftyNodeMatrix, Matrix.det_fin_two]
  · intro v
    cases u with
    | none => simp [hI.hg, upperUnipotentShearMatrix, inftyNodeMatrix]
    | some a => simpa [hI.hg, upperUnipotentShearMatrix] using fun e ↦ hu v (FaithfulSMul.algebraMap_injective (𝓞 L) L (by simpa using e))
  · cases u <;> simp [house_nonneg]
  · cases u with
    | some a => exact ExtendedNodeLift.house_nodeMatrix_entry_le _
    | none => intro i l; fin_cases i <;> fin_cases l <;> simp [inftyNodeMatrix, house]
  · cases u with
    | none => simpa using sq_nonneg T
    | some a => simpa [house_smul_ringOfIntegers] using huT
  intro _ _ _ F hinit hlast hz hPlace hErr
  obtain ⟨P, hp, hnode, hub⟩ := ((hI.good_node_fibers hkT hExc u hu huT).exceptional_bound_of_comparison ω
    (projectiveConv_norm_sq_prime_comparison w ω hI.hω F).2).exists ω (by linarith only [hErr])
  have hP := hI.hω hp
  obtain ⟨hi, hne, E, hE, hd⟩ := hnode hP
  have hk := hI.hk
  refine ⟨dist_nonneg.trans (hd ⟨0, by omega⟩), ?_⟩
  have target := localPairingTarget_finite_eq_galois w.explicit_digit_interval_criteria b j indexedStep hI.hb
    (fun α m μ h ↦ (hI.hsupp α m μ h).imp_right (·.trans_le (hI.supp_cut_le_prime P hp)))
    hI.heq (fun m μ ↦ (hI.hint m μ).1) A (zero_le_one.trans ht₁)
  let f (γ : σ₀ ⊕ σ₁) := extend Z (V (some γ)) 0
  have hf γ hγ := FactorsThrough.extend_apply (hA γ hγ) 0
  let r (g : L ≃ₐ[ℚ] L) θ := w.readIndexedCoordinate P n (g • κ θ)
  have hτ : 2 * τ + tauCap / 3 ≤ tauCap := by linarith only [h3]
  cases u with
  | some a =>
    obtain ⟨s, hs, E', hU, -, -, hshear, hPivot, hOther, hSide⟩ :=
      exists_aligned_galois_shear_approx w hP (ω.seven_le_supported_prime P hp) n j indexedStep b hI.heq hI.hb
        V E hE a Z κ hκ A f fun γ hγ o ↦ (hf γ hγ o).symm
    obtain ⟨l, hl, hι⟩ := GaloisShearLifts.exists_int_digit_and_residue_lift w hP n (indexedStep • a)
    simp only [optionShearLinearComb, Option.elim_some, hs, ← hl] at hPivot
    let K (α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) θ :=
      w.readIndexedCoordinate P n (α.2 • α.1.elim (κ θ) (fun γ ↦ f γ θ))
    refine prime_fiber_node_insert_norm_sq_ge hI hp hi E' hU (fun v ↦ by rw [hshear]; exact hd v)
      ht₁ ht Z hZ hΘ (some l) ?_ _ (by simp [finitePointIndexSet]) (by simp [finitePointIndexSet, hj])
      (r indexedStep) K (hPivot.trans hτ) ?_ target F hinit ?_ hz (hPlace P hP) hub
    · intro v h
      apply hne v
      rw [map_sub, ← hι, map_intCast, sub_eq_zero]
      simpa using congrArg (algebraMap (ZMod P) (primeFieldAlgClosure P)) (OnePoint.coe_injective h).symm
    · rintro ⟨α, g⟩ hα
      simp only [finitePointIndexSet, mem_union, mem_product, mem_image, mem_univ, and_true,
        mem_filter, true_and, Prod.mk.injEq] at hα
      rcases hα with ⟨γ, hγ, rfl⟩ | ⟨g', hg, rfl, rfl⟩
      · exact (hSide γ hγ g).trans hI.tau_le_tau_cap
      · exact (hOther g' hg).trans hτ
    · intro hP'
      simp [hlast, primePointEmbedding, mappedFirstRowForm, toRealCoordinates, upperUnipotentShearMatrix,
        optionIntToProjectivePoint, hι]
  | none =>
    let K (α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) θ :=
      if α.1 = some (.inr j) then r α.2 θ else α.1.elim 0 fun γ ↦ w.readIndexedCoordinate P n (α.2 • f γ θ)
    have pivot g : uniformEventProb (fun o ↦ E (some (.inr j), g) o ≠ r g (Z o)) ≤ tauCap :=
      (DigitFiltrationStabilizerProjection.eventProb_le_add_of_covered (hE.2 _ g) hκ
        (fun o h₁ h₂ h ↦ h (by unfold r; rw [of_not_not h₁, of_not_not h₂]; rfl))).trans (by linarith only [h3, hI.hτ])
    refine prime_fiber_node_insert_norm_sq_ge hI hp hi E (by convert hE.1) hd ht₁ ht Z hZ hΘ
      none (fun _ ↦ OnePoint.coe_ne_infty _) (inftyActiveIndexSet A j indexedStep)
      (by simp [inftyActiveIndexSet]) (by simp [inftyActiveIndexSet, hj]) (r indexedStep) K
      (pivot _) ?_ ?_ F hinit (fun _ ↦ by simp [hlast, mappedFirstRowForm, toRealCoordinates,
        inftyNodeMatrix, primePointEmbedding, optionIntToProjectivePoint]) hz (hPlace P hP) hub
    · rintro ⟨a, g⟩ hα
      simp only [inftyActiveIndexSet, mem_union, mem_product, mem_image, mem_univ, and_true, Prod.mk.injEq] at hα
      rcases hα with ⟨γ, hγ, rfl⟩ | ⟨g', -, rfl, rfl⟩
      · have hn : γ ≠ .inr j := by grind
        simpa [K, f, hn, hf γ hγ] using (hE.2 (some γ) g).trans hI.tau_le_tau_cap
      · simpa [K] using pivot g'
    rw [← target]
    have heq := hI.heq
    letI : DecidableEq σ₀ := decEq _
    letI : DecidableEq σ₁ := decEq _
    unfold localPairingTarget inftyActiveIndexSet finitePointIndexSet
    rw [sum_union, sum_union, sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h),
      sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h)]
    · congr 3
      exact sum_congr rfl fun a ha ↦ by rw [heq a (mem_filter.mp ha).2]
    all_goals rw [disjoint_left]; grind

end

namespace GaloisNodeAssembly

variable  {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {FirstLabelType SecondLabelType : Type} [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
  {N : ℕ} [NeZero N] {coordinateModuli : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (coordinateModuli γ)]

open Classical Real in
/-- Verifies the full Galois node-pairing hypothesis package from scale parameters and prime-local node approximations. -/
theorem mk_galois_node_pairing_hypotheses {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (hScaleIntegralRegime : w.HasAccurateFieldWindow c sc g)
    (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) (cN : Fin k → ℤ)
    (hinj : Function.Injective cN) (hrange : ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1) (D : DivisorFiltrationData w.W.M k)
    (hg : ∀ v, D.g v = toF (upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L))) (hR : ∀ v, D.R v = shearProfileData.R₀) (hfin : ∀ v, w.IsFinitelyGeneratedFiltration (D.z v))
    (hD : ∀ v, w.numberFieldFiltrationDegree (D.z v) ≤ (g.β * sc.T) ^ c')
    (node_prime_approx : ∀ v, sc.ω.HasSmallExceptionalPrimeWeight (sc.T ^ 190)⁻¹ fun P ↦
      ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.IsApproximateGaloisResidueFamily P sc.n (sc.τ / 4) E shearProfileData.V →
        dist (w.reducedSubspaceHom P (D.z v)) (w.toRationalShuktaData.assembleDigitBox P sc.n shearProfileData.b
          (shearResidueTuple E (none, shearProfileData.τ) (some (.inr shearProfileData.j), shearProfileData.τ) (cN v : ZMod ((P : ℕ) ^ sc.n)))) ≤
          g.β * (sc.T ^ 190)⁻¹) :
    GaloisProjectiveNodeInput w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) ((g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + shearProfileData.R₀) ((g.β * sc.T) ^ c') shearProfileData.j shearProfileData.τ shearProfileData.b k shearProfileData.V cN D ∧
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
  have hT := sc.hundred_le_scale
  have h1 : 1 ≤ sc.T := by linarith
  obtain ⟨⟨he, -⟩, -, hgrid, hb, hlo, hL, -⟩ := hScaleIntegralRegime.1
  have hw := hScaleIntegralRegime.2.2.1.prime_support_in_coordinates
  have hβ := g.base_scale_pos
  have hb1 := (one_le_pow₀ h1).trans hb
  have hM := hβ.trans_le shearProfileData.beta_le_scale
  have h60 := hk ▸ Nat.le_ceil _
  have h60' : sc.T ≤ sc.T ^ 60 := le_self_pow₀ h1 (by decide)
  have hk3 : 3 ≤ k := by exact_mod_cast (show (3 : ℝ) ≤ k by linarith)
  have hk' : (k : ℝ) + 3 ≤ sc.T ^ 62 := by
    rw [hk, pow_add _ 60 2]
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ sc.T ^ 60),
      mul_le_mul_of_nonneg_left (show 2 ≤ sc.T ^ 2 by nlinarith) (by positivity : 0 ≤ sc.T ^ 60)]
  have h62 : (k : ℝ) + 2 ≤ sc.T ^ 62 := by linarith
  have htb := le_mul_of_one_le_left (by positivity : 0 ≤ sc.T) hb1
  have hbt : 1 < g.β * sc.T := by linarith
  have hhi : 2 * g.β * sc.T ≤ g.β * sc.T ^ 2 := by nlinarith
  obtain ⟨-, -, -, -, -, hR0, hcast, -⟩ := ScaleParamBounds.scale_param_budget_bounds
    (by omega) hT hb hM.le shearProfileData.scale_le_beta_mul_sq sc.entropy_drop_pos he hhi h60
  have htop := mul_le_mul_of_nonneg_left hgrid hβ.le
  obtain ⟨hprof, hmax, hsupp⟩ := scaled_profile_family_bounds shearProfileData.prefixAggregate
    shearProfileData.is_step_profile shearProfileData.le_one hM.le hb1
    (htop.trans_lt ((lt_self_pow₀ hbt (show 1 < c by omega)).trans_le hlo))
  have hsg := scaled_profile_interlacing_and_gap (n := sc.n) hM hhi (by omega) hcast shearProfileData.int
    fun m μ h ↦ ⟨((scaled_profile_family_bounds shearProfileData.prefixAggregate
        shearProfileData.is_step_profile shearProfileData.le_one zero_le_one hb1
        (htop.trans_lt (show g.β * sc.T < 2 * g.β * sc.T by linarith))).2.2 (none, shearProfileData.τ) m μ (by
          simpa using fun e ↦ h (by simp [e, le_antisymm ((shearProfileData.int m μ).1.trans e.le) zero_le]))).imp
        le_of_lt le_of_lt, shearProfileData.scaledMidpointDistance m μ h⟩
  have hcard := prod_index_card_le_of_hyp shearProfileData.card
  refine ⟨⟨hT, ?_, shearProfileData.card, hprof, by linarith,
    fun i m u ↦ (hmax i m u).trans shearProfileData.scale_le_beta_mul_sq,
    mul_le_mul_of_nonneg_left ((inv_le_one_of_one_le₀ (one_le_pow₀ h1)).trans (one_le_pow₀ h1)) hβ.le,
    le_add_of_nonneg_right (by positivity), hsupp, fun P h ↦ (sc.has_bounded_filtration_support P h).1,
    hsg.1, hk3, hsg.2.2, fun t ht ↦ by funext m μ; simp [SingleShearTransferDatum.b, shearProfileData.eq t ht], ?_, hw,
    (le_self_pow₀ (by linarith [w.uniform_field_degree_estimates.hundred]) (by norm_num)).trans hScaleIntegralRegime.2.2.2,
    ShuktaAnalyticData.exists_prime_mod_approx_for_setup (by omega) hScaleIntegralRegime hw shearProfileData,
    by linarith [sc.mismatch_tolerance_pos],
    by
      have he0 := sc.entropy_drop_pos
      have hd := div_le_self he0.le h1
      have hp := pow_le_of_le_one (by positivity) ((hd.trans sc.error_le_scale_bound).trans
        (div_le_one_of_le₀ h1 (by positivity))) four_ne_zero
      linarith [sc.mismatch_le_error_ratio_pow, inv_anti₀ (by positivity)
        (pow_le_pow_right₀ h1 (show 900 ≤ c by omega)), (by positivity : 0 ≤ (sc.T ^ 900)⁻¹)],
    by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      nlinarith only [hcard, hT, pow_le_pow_right₀ h1 (show 2 ≤ 900 by decide)],
    hinj, hrange, ?_, ?_, hg, fun v ↦ by rw [hR]; exact le_add_of_nonneg_left (by positivity),
    hfin, hD, node_prime_approx, by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      grw [h62, ← pow_le_pow_right₀ h1 (show 63 ≤ 190 by decide)]
      nlinarith only [hT, pow_nonneg (show 0 ≤ sc.T by positivity) 62],
    le_trans (by
      refine le_trans ?_ (pow_le_pow_right₀ hbt.le (show (62 + (c' + 7)) * 90 ≤ c by linarith))
      rw [pow_mul, pow_add]
      gcongr
      · exact h62.trans (by gcongr)
      have h6 := pow_le_pow_right₀ hbt.le (Nat.le_add_left 6 c')
      have ha : (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 ≤ (g.β * sc.T) ^ 6 := by
        rw [show (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 = g.β ^ 2 * sc.T ^ 6 by ring, mul_pow]
        gcongr; norm_num
      have hr : (shearProfileData.R₀ : ℝ) ≤ 3 * (g.β * sc.T) ^ 6 :=
        hR0.trans (by rw [mul_pow, ← mul_assoc]; grw [le_self_pow₀ hb1 (by decide : 6 ≠ 0)])
      rw [show (g.β * sc.T) ^ (c' + 7) = _ from pow_succ _ (c' + 6)]
      have h2 := le_self_pow₀ hbt.le (by decide : 6 ≠ 0)
      have h3 := pow_le_pow_right₀ hbt.le (Nat.le_add_right c' 6)
      linarith [mul_le_mul_of_nonneg_left (show 8 ≤ g.β * sc.T by linarith)
        (show 0 ≤ (g.β * sc.T) ^ (c' + 6) by positivity)]) hL⟩, hcard⟩
  · intro P hP
    refine le_trans ?_ sc.depth_mul_log_endpoint_le
    gcongr
    · exact_mod_cast P.prop.pos
    exact (sc.has_bounded_filtration_support P hP).2
  · rintro (_ | γ)
    · exact w.local_lift_modular_basis_variable 1 (shearProfileData.unitIntervalMeasure.1.comp Prod.fst)
    exact w.local_lift_modular_basis_variable 1 (shearProfileData.uniform_coord_U γ).1
  · intro v
    have hv := hrange v
    rify at hv
    rw [abs_of_nonpos (by linarith)]
    refine (log_le_log (by linarith) (show 1 + -(cN v : ℝ) ≤ sc.T ^ 62 by linarith)).trans ?_
    rw [log_pow]
    norm_num
    nlinarith only [hT, log_le_self (show 0 ≤ sc.T by positivity)]
  · refine .mono _
      (PrimeWeightDistribution.exceptional_weight_zero_of_support _ fun P hP ↦ ?_)
      (by positivity) fun _ _ h ↦ h
    intro v v' h
    have hlt : (k : ℤ) + 2 < (P : ℕ) := by
      have := (sc.has_bounded_filtration_support P hP).1
      exact_mod_cast (show (k : ℝ) + 2 < P by
        linarith [(pow_le_pow_left₀ (by positivity) htb 62).trans ((pow_le_pow_right₀ hbt.le (by omega)).trans hlo)])
    have := hrange v
    have := hrange v'
    have := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h)
      (by rw [abs_lt]; omega)
    exact hinj (by omega)

end GaloisNodeAssembly
end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end
@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta DigitFiltrations MetricCone PolynomialFiltrations Finset Function

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {n : ℕ} {T exclSet suppCut τ tauCap ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {indexedStep : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k} {V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → 𝓞 L}
  {cN : Fin k → ℤ} {D : PolynomialFiltrations.DivisorFiltrationData w.W.M k}

open Classical GaloisShearLifts FinitePointPairing.IntNodeLift Real in
/-- At one good prime the shear controls the profile, all node norms and means, and the fiber at zero. -/
theorem node_conv_eval_norm_sq_lower_bound (hI : GaloisProjectiveNodeInput w ω n T exclSet suppCut τ tauCap ε e₁ R B j indexedStep b k V cN D) :
    0 ≤ sumLogSelfPairing n b ∧ √(sumLogSelfPairing n b) ≤ exclSet * T ∧
    (∀ v, radialNorm (D.z v) ≤ √(sumLogSelfPairing n b) + e₁) ∧ (∀ v, |(D.z v).slopeMoment| ≤ e₁) ∧
    (k : ℝ) ^ 2 * sumLogSelfPairing n b - 2 * k * profileDiffIntegralSum n (b (none, indexedStep)) (b (some (.inr j), indexedStep)) -
        globalProjectiveErrorTerm exclSet T tauCap e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ^ 2 := by
  cases hI
  rename_i hT hlog hcard hb hm hmax _ hcut hsupp hprime hint hk hgap _ _
    hw hconst hres _ _ _ _ hneg _ hinj hmat hrad hfin hdeg happ heps hL
  generalize hX : (_ : ℝ) * _ = X at hL
  -- Choose one prime satisfying injectivity, approximation and comparison together.
  obtain ⟨P, hp, ⟨hi, ha⟩, hu⟩ := ((hinj.exceptional_bound_of_comparison ω
    (ω.exceptional_weight_finset_forall univ _ _ fun v _ ↦ happ v)).exceptional_bound_of_comparison ω
    (projectiveConv_norm_sq_prime_comparison w ω hw
      (mkIntegralNodeData w cN D hmat hfin hneg)).2).exists ω $ by
    simp [← lt_sub_iff_add_lt']
    refine lt_of_le_of_lt ?_ (show 1 / 4 < _ by nlinarith)
    have : 1 ≤ R := by nlinarith
    have := le_trans (w.number_field_filtration_degree_nonneg $ hfin ⟨0, by omega⟩) $ hdeg _
    have : k + R + B + T ≤ X := by nlinarith
    have hx1 : 1 ≤ X := by linarith
    have hs {f : Fin k → ℝ} {t} (h : ∀ v, f v ≤ t) (ht : t ≤ R + B + T) : ∑ v, f v ≤ X := by
      rw [← hX]
      grw [sum_le_sum fun v _ ↦ h v, ht]
      simp
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have := w.uniform_field_degree_estimates.hundred
    have hc : w.fieldConstant ≤ X := by linarith
    field_simp [ω.prime_weight_normalizer_pos]
    simp [integralNodeErrorWeight, mkIntegralNodeData, DivisorFiltrationData.totalWindowRadius]
    grw [log_le_self (by positivity), hs hdeg, hs hrad, hs hrad, hs hrad, show (k : ℝ) + 3 ≤ X by linarith,
      w.card_basis_index_le_field_constant, hc, hc, ← hL,
      ← pow_le_pow_right₀ hx1 (show 8 ≤ 90 by decide)]
    · nlinarith only [show 48 ≤ X by linarith, pow_nonneg (zero_le_one.trans hx1) 7,
        pow_le_pow_right₀ hx1 (show 3 ≤ 7 by decide)]
    all_goals linarith

  have h7 := ω.seven_le_supported_prime P hp
  rcases hres P hp with ⟨F, hF⟩
  have ha0 v := ha v (mem_univ _) F hF
  simp [ShuktaAnalyticData.multidigit_assembly_eq_core_image _ _ h7] at ha
  have he := le_trans dist_nonneg $ ha ⟨0, by omega⟩ F hF
  have hf := OnePoint.coe_injective.comp hi
  have hN := (card_image_of_injective univ hf).trans $ card_fin _
  have hs a m u h := (hsupp a m u h).imp_right (·.trans_le $ hprime P hp)
  rcases shear_family_fourier_norm_bounds (w.sys P h7) b _ w.explicit_digit_interval_criteria (by linarith)
    (hlog P hp) (by simp) (prod_index_card_le_of_hyp hcard) hb hmax hs hint
    (by simp) (hk.trans hN.ge) (hN.symm ▸ hgap) (by positivity) F (by convert hF.1) with ⟨hg, hn, hl, -⟩
  have hnd := (primePointEmbedding (K := primeFieldAlgClosure P) P).injective.comp hf
  have hE := (localProfileNorms_eq_globalProfileNorms w.explicit_digit_interval_criteria _ hb hs).1
  let x := shearedDigitFiltration (w.sys P h7) n b F (none, indexedStep) (some (.inr j), indexedStep)
  have hnorm s : radialNorm (x s) = √(sumLogSelfPairing n b) := by
    rw [← hE, ← hn s, sqrt_sq (radial_norm_nonneg _)]
  have hsize : √(sumLogSelfPairing n b) ≤ exclSet * T := by
    rw [← hnorm 0]
    exact digitBox_norm_le _ hb (uniform_sheared_coords (by simp) (by convert hF.1) _) (by linarith)
      (by linarith) (prod_index_card_le_of_hyp hcard) (hlog P hp) (fun i μ ↦ hmax i 0 μ)
  refine ⟨(sq_nonneg _).trans_eq ((hn 0).trans hE), hsize, ?_, ?_, ?_⟩
  · intro v
    rw [← (w.reduced_subspace_hom_mean_norm (hw hp) (D.z v)).2, ← hnorm (cN v),
      ← ((w.core P).core_map_preserves_pairing_norm (x (cN v)) 0).2]
    exact (IsGridStep.radial_norm_le_add_dist _ _).trans (add_le_add le_rfl (ha v F hF))
  · intro v
    have h := (ValuedFiltration.abs_slope_moment_sub_le_dist (L := (w.A.res P).M.Sub Unit)
      (w.A.res P).mass _ _).trans (ha0 v)
    rw [(w.reduced_subspace_hom_mean_norm (hw hp) _).1] at h
    refine (congrArg abs (sub_eq_self.2 (ShuktaAnalyticData.multidigit_assembly_mean_zero
      w.toRationalShuktaData P h7 hb ?_))).symm.le.trans h
    exact uniform_sheared_coords (by simp) (by convert hF.1) _
  specialize hl .infty
  rw [hN, hE, localGapIntegral_eq_globalGapIntegral w.explicit_digit_interval_criteria _ _ (hb _) (hb _) (hs _) (hs _),
    InftyNodePairing.InftyFiberHelpers.radialNorm_fourier_eq_projectiveConv w P, map_eq_image, image_image] at hl

  -- Transfer the Fourier estimate to the evaluation fiber.
  rw [globalProjectiveErrorTerm, ← sub_sub, sub_le_iff_le_add]
  refine le_trans (sub_le_sub hl ?_) $ le_trans
    (PrimeNodeReduction.sq_sub_two_mul_le_sq_of_sub_le (M := k * (exclSet * T))
      dist_nonneg dist_nonneg (mul_nonneg (Nat.cast_nonneg k) he) ?_ ?_) $
    hu (hw hp) _ hnd (by
      intro v
      simp [primePointEmbedding]
      exact shear_matrix_annihilates_affine_node ..)
      (extend _ (w.reducedSubspaceHom P ∘ D.z) 0)
      (hnd.extend_apply _ _) .infty (0, 1) (by simp)
  · rw [← sub_nonneg]
    unfold projectiveFanoErrorTerm fanoBound
    ring_nf
    positivity
  refine sub_le_comm.2 $ le_trans (le_of_abs_le $ abs_dist_sub_le ..) $ le_trans (dist_projective_conv_le ..) ?_
  swap
  grw [norm_projective_conv_le_sum]
  -- Both the norm and the distance reduce to pointwise bounds on the same image.
  all_goals
    rw [sum_image hnd.injOn]
    conv_rhs => rw [← nsmul_eq_mul, ← card_fin k]
    apply sum_le_card_nsmul
    intro v _
    try rw [hnd.extend_apply]
    simp [extendFamilyToOnePoint]
  · rwa [((w.core P).core_map_preserves_pairing_norm _ 0).2, ← sqrt_sq (radial_norm_nonneg _), hn, hE]
  · rw [dist_comm, hg _ (cN v) (by simp [← ZMod.intCast_eq_intCast_iff])]
    exact ha v F hF


open Real in
/-- The combined grid cost is at most two million times the eighth power of the scale. -/
private theorem grid_cost_quotient_le_half {X S B T c c' d e m Λ : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (hB : B ≤ X)
    (hT : T ≤ X) (h1 : 1 ≤ T) (hc : c ≤ T) (hc0 : 0 ≤ c) (hc' : c' ≤ T) (hc0' : 0 ≤ c') (hd : d ≤ B) (he : e ≤ c * (T + 1))
    (hm1 : 1 ≤ m) (hm : m ≤ 17 * X) (hΛ : X ^ 90 ≤ Λ) :
    c' * (d + e + c * S * log (2 * S / (1 / m))) / (T / (4 * S) * Λ) ≤ 1 / 2 := by
  have hx : 1 ≤ X := by linarith
  have hp := lt_of_lt_of_le (by positivity) hΛ
  have hg : d + e + c * S * log (2 * S / (1 / m)) ≤ 2 * 10 ^ 6 * X ^ 8 := by
    subst S
    rw [div_div_eq_mul_div, div_one]
    grw [hd, hB, he, log_le_self (by positivity), hm, hc, hT, hT]
    linarith [pow_le_pow_right₀ hx (show 2 ≤ 8 by decide), le_self_pow₀ hx (by decide : 8 ≠ 0)]
  generalize d + e + c * S * log (2 * S / (1 / m)) = G at hg ⊢
  subst S
  field_simp
  grw [hg, hc', ← hΛ, ← pow_le_pow_right₀ hx (show 16 ≤ 90 by decide)]
  have h := pow_le_pow_left₀ (by norm_num) hX 5
  have ht : 0 ≤ T * X ^ 11 := by positivity
  linarith only [mul_le_mul_of_nonneg_left h ht, ht]

open Int DigitBlock in
/-- Each interpolation node pairs with a bounded opposite block filtration above the negative profile mass minus a uniform error. -/
theorem neg_mass_sub_error_le_node_pairing (hI : GaloisProjectiveNodeInput w ω n T exclSet suppCut τ tauCap ε e₁ R B j indexedStep b k V cN D) :
    ∀ uniformDigitBlock : DigitBlock, radialNorm (uniformDigitBlock.top w.W) ^ 2 ≤ 3 * T → ∀ v,
      -sumLogTotalValuation n b - 10 * (e₁ + 3) * T ≤ conePairing (D.z v) (uniformDigitBlock.negateInput w.W) := by
  classical
  intro U htop v
  have ht := hI.hT
  have hT : 1 ≤ T := by linarith
  have hm := hI.hundred_le_max_bound
  have hk : (3 : ℝ) ≤ k := by exact_mod_cast hI.hk
  have he : ε ≤ 1 / 10 := by nlinarith [hI.hε]
  have hc := w.card_basis_index_le_field_constant.trans hI.data_const_le_T
  have hu : radialNorm (U.negateInput w.W) ≤ T := by
    rw [← (opposite_box_norm_pairing_dist (FiniteDigitModels.block_complement_box_top_zero U)).1]
    nlinarith
  have hB := (w.number_field_filtration_degree_nonneg (hI.hfin v)).trans (hI.hD v)
  have hR : exclSet * T ≤ R := by
    nlinarith [hI.cutoff_sq_le_R, sq_nonneg (exclSet * T - 1)]
  have hR0 := le_trans (by positivity) hR
  set X := ((k : ℝ) + 2) * (R + B + T + 100) with hX
  have hle : R + B + T + 100 ≤ X := le_mul_of_one_le_left (by positivity) (by linarith)
  have h100 : 100 ≤ X := by linarith
  have hTX : T ≤ X := by linarith
  have hz :=
    ((bounded_slope_range_of_integral_grid (D.int v)).radial_norm_le_support_radius w.W.mass).1.trans
      ((hI.hR v).trans (by linarith))
  let m := ⌈16 * X⌉₊
  have h16 : 16 * X ≤ m := Nat.le_ceil _
  have h17 : (m : ℝ) ≤ 17 * X := by
    unfold m
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 16 * X by positivity)]
  have hm1 : (1 : ℝ) ≤ m := by linarith
  set δ := 1 / (m : ℝ)
  have hd : 0 < δ := by positivity
  have hd1 : δ ≤ 1 := (div_le_one (by positivity)).2 hm1
  set S := 200 * X ^ 3
  have hS : 0 < S := by positivity
  have hx : X ≤ X ^ 3 := le_self_pow₀ (by linarith) (by decide)
  obtain ⟨y, fy, gy, dy, hy, -⟩ := w.exists_grid_approx_of_nearby_rat
    (dist_scaled_comparison_le_of_error w U hT hd hd1 hu) hd
  have hgy := bounded_grid_mono_range gy (show 10 * T ^ 2 / δ + 2 * δ ≤ S by
    rw [show 10 * T ^ 2 / δ = 10 * T ^ 2 * m by simp [δ]]
    grw [hTX, h17, hd1]
    linarith)
  have hf := hI.hfin v
  have hg : IsBoundedGridFiltration (D.z v) δ S := by
    obtain ⟨h1, h2, h3⟩ := D.int v
    have hS' : (D.R v : ℝ) ≤ S := by linarith [hI.hR v]
    have hm0 : (0 : ℝ) < m := by linarith
    refine ⟨fun a ↦ ?_, top_unique (h2 ▸ (D.z v).anti (neg_le_neg hS')), fun a ha ↦ ?_⟩
    · simp only [δ]
      rw [h1 a, h1 (1 / (m : ℝ) * ⌈a / (1 / (m : ℝ))⌉), show a / (1 / (m : ℝ)) = a * m by field_simp]
      congr 2
      apply le_antisymm
      · apply ceil_mono
        rw [one_div_mul_eq_div, le_div_iff₀ hm0]
        bound
      · apply ceil_le.2
        rw [one_div_mul_eq_div, div_le_iff₀ hm0]
        exact_mod_cast ceil_le.2 (by push_cast; exact mul_le_mul_of_nonneg_right (le_ceil a) hm0.le)
    · rw [h1 a, ← le_bot_iff, ← h3]
      exact (D.z v).anti (by exact_mod_cast (lt_ceil.2 (by push_cast; linarith) : (D.R v : ℤ) < ⌈a⌉))
  have hg' := (w.grid_box_degree_and_reduction_bounds hd (show δ ≤ S by linarith) hf fy hg hgy).2.1
  have hdef := w.exceptional_weight_of_local_weight_sum hI.hω (fun q ↦ w.gridBoxReductionDefect q (D.z v) y S)
    (fun q ↦ (RationalFiltrationReduction.grid_box_defect_bounds_dist_sq w q hf fy hS).1)
    hg' (show 0 < T / (4 * S) by positivity)
  have hq := grid_cost_quotient_le_half h100 rfl (show B ≤ X by linarith) hTX hT hI.data_const_le_T
    (by linarith [w.uniform_field_degree_estimates.hundred]) hc (by positivity) (hI.hD v)
    (dy.trans_eq (by ring)) hm1 h17 hI.hΛ
  obtain ⟨P, hp, ha, hδ⟩ := ((hI.node_prime_approx v).exceptional_bound_of_comparison ω hdef).exists ω
    (by unfold δ; linarith only [hq, he])
  have hP := hI.hω hp
  obtain ⟨E, hE⟩ := hI.exists_mod_approx P hp
  have h7 := ω.seven_le_supported_prime P hp
  have ha' := ha E hE
  have he' := dist_nonneg.trans ha'
  let F := shearResidueTuple E (none, indexedStep) (some (.inr j), indexedStep) (cN v : ZMod ((P : ℕ) ^ n))
  let Z := w.toRationalShuktaData.assembleDigitBox P n b F
  have hU : IsLocallyUniform fun o i ↦ F i o :=
    uniform_sheared_coords (by simp) (by convert hE.1) _
  have hmass : -sumLogTotalValuation n b ≤ conePairing Z (U.negateInput (w.A.res P)) := by
    dsimp only [Z]
    rw [← (localProfileNorms_eq_globalProfileNorms w.explicit_digit_interval_criteria b hI.hb
      fun i l u h ↦ (hI.hsupp i l u h).imp_right (·.trans_le (hI.supp_cut_le_prime P hp))).2,
      ShuktaAnalyticData.multidigit_assembly_eq_core_image _ P h7, show U.negateInput (w.A.res P) = (w.toRationalShuktaData.core P).levelSliceRel (U.negateInput _) by
        rw [negateInput, negateInput, Core.core_map_action, level_slice_support_complement]; rfl,
      ((w.toRationalShuktaData.core P).core_map_preserves_pairing_norm _ _).1]
    exact Cone.neg_total_valuation_le_family_pairing (w.sys P h7) hI.hb hU U
  let W := U.negateInput w.W
  let r := w.reducedSubspaceHom P
  have hr x : radialNorm (r x) = radialNorm x := (w.reduced_subspace_hom_mean_norm hP x).2
  have hw : w.reducedSubspaceHom P W = U.negateInput (w.A.res P) := by
    unfold W negateInput
    rw [w.reduced_subspace_hom_renaming hP, w.reduced_subspace_hom_support_compl hP]
  rw [← hw, cone_pairing_comm Z (r W)] at hmass
  have hcomp := (RationalFiltrationReduction.grid_box_defect_bounds_dist_sq w (w.selectedPair P hP) hf fy hS).2.2
  rw [← w.reduced_subspace_hom_eq_reduce hP, ← w.reduced_subspace_hom_eq_reduce hP,
    dist_sq_eq_norm_sq_sub_pairing] at hcomp
  have hdist := dist_sq_eq_norm_sq_sub_pairing (r (D.z v)) (r y)
  rw [hr, hr] at hdist
  have hcol := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * S)).mp (hδ hP)
  have hpair : conePairing (r (D.z v)) (r y) ≤ conePairing (D.z v) y + T := by
    linarith! only [hcomp, hcol, hdist]
  have hz' : radialNorm (D.z v) * dist y W ≤ 1 := by
    refine (mul_le_mul hz hy dist_nonneg (by positivity)).trans ?_
    unfold δ
    field_simp
    linarith
  have h1 := (abs_pairing_sub_le_norm_mul_dist (r W) (r (D.z v)) Z).trans (show _ ≤ T * e₁ by
    rw [hr]
    exact mul_le_mul hu ha' dist_nonneg (by positivity))
  rw [cone_pairing_comm (r W) (r (D.z v))] at h1
  have h2 := (abs_pairing_sub_le_norm_mul_dist (r (D.z v)) (r y) (r W)).trans
    (le_trans (mul_le_mul_of_nonneg_left (w.dist_reduced_subspace_hom_le_dist P y W)
      (radial_norm_nonneg _)) (by rw [hr]))
  have ha1 := (abs_le.mp h1).1
  have ha2 := (abs_le.mp (h2.trans hz')).1
  have ha3 := (abs_le.mp ((abs_pairing_sub_le_norm_mul_dist (D.z v) y W).trans hz')).2
  have hb : T * e₁ + T + 2 ≤ 10 * (e₁ + 3) * T := by nlinarith only [he', ht]
  change -sumLogTotalValuation n b - _ ≤ conePairing (D.z v) W
  linarith! only [hmass, ha1, ha2, ha3, hpair, hb]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end
