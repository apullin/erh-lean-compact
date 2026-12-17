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
  have hpt (μ) (hμ : μ ∈ I) : F E μ ≤ k * t ∧ k * F d μ ≤ F E μ + g μ := by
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
  · filter_upwards [ae_restrict_mem (s := I) measurableSet_Ico] with μ hμ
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

open Finset in
/-- Lower-bounds the combined lower-profile and excess-gap pairing sum by the cardinality times the single-profile functional. -/
theorem const_profile_pairing_sum_lower_bound (hW : HasExplicitDigitIntervalCriteria) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) {a c : ℕ → ℝ → ℝ≥0}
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
  have hc' := mul_le_mul_of_nonneg_left (FourierKernelPairing.card_mul_totalValuation_le_lower N
    hW ha hc (fun i μ _ ↦ hint i μ) hk fun m μ _ ↦ or_iff_not_imp_left.mpr
      fun h ↦ (hd m μ (sub_ne_zero.mpr (NNReal.coe_injective.ne h))).2) ht0
  have hp := sum_le_sum fun m (_ : m ∈ range n) ↦
    ExcessGapPairing.card_mul_gap_min_pairing_sub_le N ha hc m (hca m) hk h0 t (hd m)
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hp
  have hlog : 1 / 2 ≤ Real.log p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    linarith [Real.log_le_log (by norm_num) hp2, Real.log_two_gt_d9]
  have hg := sum_le_sum fun m (_ : m ∈ range n) ↦
    FourierKernelPairing.const_excess_gap_integral_le N hW m (hca m) hk (hd m) (hProfileUpperBound m)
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
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone PolynomialFiltrations ShuktaAnalysis.Cone ShearCouplingPerturb FourierKernelPairing DigitProbabilityLemmas DigitProbability DigitFiltrationStabilizerProjection Function Real Finset Equiv

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D)
  {n : ℕ} {T exclSet : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

open Classical in
/-- Lower-bounds the prime-fiber sheared convolution norm after inserting a partition filtration via the simplified profile functional. -/
theorem prime_fiber_shear_insert_pairing_ge (hW : HasExplicitDigitIntervalCriteria) (hT : 1 ≤ T) (hn : n * log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (profile_le_max_bound : ∀ α m μ, (b α m μ : ℝ) ≤ exclSet)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (hInftyNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (profile_gap_bounds : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ exclSet ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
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

  have hint' m μ (_ : μ ∈ openDigitInterval p) := hint m μ
  have hd m μ (_ : μ ∈ openDigitInterval p) :
      b i m μ = b j m μ ∨ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ :=
    or_iff_not_imp_left.mpr fun h ↦ (profile_gap_bounds m μ (sub_ne_zero.mpr (NNReal.coe_injective.ne h))).2
  have hex := shear_family_fourier_insert_pairing_ge S i j b N hW hij hb hint' hd hInftyNotMemN hk E' hE' hs hF (indep_coord_zeroedRest hUZ u) A hAuxiliaryWitnessSpec hjNotMemActive hActive t r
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

end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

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
    by_cases h : x = i
    · subst h; simp
    · by_cases h' : x = j
      · subst h'; simp [h]
      · simp [h, h']

theorem shear_coord_eq_update {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → DigitSampleSpace → ZMod m) (i j : σ) (c : ZMod m)
    k ω :
    shearResidueTuple E i j c k ω = Function.update (fun α ↦ E α ω) i (E i ω + c * E j ω) k := by
  by_cases h : k = i <;> simp_all [shearResidueTuple]

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D)
  {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) {i j : I}

theorem shear_family_comp_reindex (hij : i ≠ j) (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (E : I → DigitSampleSpace → ZMod (p ^ n))
    (hE : IsLocallyUniform fun ω α ↦ E α ω) :
    shearedDigitFiltration S n (fun α ↦ b (reindexCoordinates hij α)) (fun α ↦ E (reindexCoordinates hij α)) none (some (.inr ())) =
      shearedDigitFiltration S n b E i j := by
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
  · simp [reindexCoordinates, Ne.symm hij]

theorem gap_support_lower_bound_min_one {exclSet : ℝ} {k : ℕ} (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (profile_gap_bounds : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ exclSet ∧ 2 * μ / k ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ) :
    ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      (min 1 exclSet ≤ μ ∧ μ ≤ exclSet) ∧ 2 * μ / k ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ := by
  grind

end ReindexShearPair

open ReindexShearPair in
/-- Proves norm and approximation estimates for the Fourier kernel of a sheared multi-coordinate digit filtration. -/
theorem shear_family_fourier_norm_bounds (hW : HasExplicitDigitIntervalCriteria) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (profile_le_max_bound : ∀ α m μ, (b α m μ : ℝ) ≤ exclSet)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (hInftyNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (profile_gap_bounds : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ exclSet ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    (hTermLowerNonneg : 0 < exclSet) (E : I → DigitSampleSpace → ZMod (p ^ n)) (hE : IsLocallyUniform fun ω α ↦ E α ω) :
    let x := shearedDigitFiltration S n b E i j
    (∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') ∧ (∀ s : ℤ, radialNorm (x s) ^ 2 = sumConeSelfPairing p n b) ∧
    (∀ r, (N.card : ℝ) ^ 2 * sumConeSelfPairing p n b - 2 * N.card * restrictedProfileDiffSum p n (b i) (b j) ≤
      radialNorm (realPlaceFourierKernel p N (extendFamilyToOnePoint x) r) ^ 2) ∧
    ∀ s : ℤ, dist (realPlaceFourierKernel p N (extendFamilyToOnePoint x) ((s : ZMod p) : OnePoint (ZMod p))) ((N.card : ℝ≥0) • x s) ≤
      2 * exclSet * T := by
  have h := sheared_family_fourierKernel_estimate S (σ₀ := {x : I // x ≠ i ∧ x ≠ j}) (σ₁ := Unit) (lo := min 1 exclSet) (hi := exclSet) ()
    (fun α ↦ b (reindexCoordinates hij α)) N hW hT hn (by
    rw [Fintype.card_congr (reindexCoordinates hij)]; simp_all) (fun α ↦ hb _) (fun α ↦ profile_le_max_bound _) (fun α ↦ hsupp _)
    hint hInftyNotMemN hk (gap_support_lower_bound_min_one b hsupp profile_gap_bounds) (lt_min one_pos hTermLowerNonneg) (min_le_right _ _) le_rfl
    (fun α ↦ E (reindexCoordinates hij α)) (DigitProbabilityLemmas.locally_uniform_comp_equiv hE
      (Equiv.piCongrLeft (fun _ ↦ ZMod (p ^ n)) (reindexCoordinates hij)).symm)
  have hnorm : sumConeSelfPairing p n (fun α ↦ b (reindexCoordinates hij α)) = sumConeSelfPairing p n b := Fintype.sum_equiv (reindexCoordinates hij) _ _ fun _ ↦ rfl
  rw [shear_family_comp_reindex S b hij hb E hE, hnorm] at h
  bound

open Cone in
/-- Bounds the distance between the Fourier kernel at infinity of a sheared family and the scaled swapped filtration. -/
theorem dist_fourier_infty_swap_le (hW : HasExplicitDigitIntervalCriteria) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (profile_le_max_bound : ∀ α m μ, (b α m μ : ℝ) ≤ exclSet)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (hInftyNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (profile_gap_bounds : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ exclSet ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    (hTermLowerNonneg : 0 < exclSet) (E : I → DigitSampleSpace → ZMod (p ^ n)) (hE : IsLocallyUniform fun ω α ↦ E α ω) :
    dist (realPlaceFourierKernel p N (extendFamilyToOnePoint (shearedDigitFiltration S n b E i j)) OnePoint.infty)
      ((N.card : ℝ≥0) • assembleDigitBox S n b fun ω α ↦ E (Equiv.swap i j α) ω) ≤ 2 * exclSet * T := by
  let d := uniformDigitTransfer N.card (b i) (b j)
  let b' := Function.update (Function.update b i (b i - d)) j (b j + d)
  let E' := fun ω α ↦ E (Equiv.swap i j α) ω
  have hac m μ (_ : μ ∈ DigitFiltrationSynthesis.openDigitInterval p) := hint m μ
  have hd m μ (_ : μ ∈ DigitFiltrationSynthesis.openDigitInterval p) :
      b i m μ = b j m μ ∨ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ :=
    or_iff_not_imp_left.mpr fun h ↦ (profile_gap_bounds m μ (sub_ne_zero.mpr (NNReal.coe_injective.ne h))).2
  have hkern := InftyFourierShear.fourier_kernel_shear_at_infty S hW hb hij hac hk hd
    (fun v hv h ↦ hInftyNotMemN (h ▸ hv)) hE (DigitProbability.indep_const_of_local hE.1)
    (y := fun _ ↦ 0) (fun _ _ ↦ ShiftedLatticeFiltration.zero_fixed_by_stabilizer _)
  rw [ProjectiveDigit.fiber_zero_family, box_zero_right] at hkern
  rw [ProjectiveDigit.fiber_congr_on_finset N OnePoint.infty (z' := _) ?_, hkern,
    dist_scale_cone_points, NNReal.coe_natCast]
  · have key := dist_sq_digit_box_eq_sum S
      (rebalanced_profile_family_is_bounded hW hb hij hk hsupp hac hd) hb
      (InftyFourierShear.uniform_comp_swap hE i j)
    have h := rebalanced_profile_family_l2_le hW hT hn hb hij hk le_rfl hac
      (ReindexShearPair.gap_support_lower_bound_min_one b hsupp profile_gap_bounds)
      (lt_min one_pos hTermLowerNonneg) (min_le_right _ _)
    change (N.card : ℝ) * √(∑ α, submoduleDimensionGap p n (b' α) (b α)) ≤ _ at h
    change (N.card : ℝ) * dist (assembleDigitBox S n b' E') (assembleDigitBox S n b E') ≤ _
    rw [← key, Real.sqrt_sq dist_nonneg] at h
    exact h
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
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.InftyNodePairing.InftyFiberHelpers
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Relates the radial norm of the prime-fiber Fourier kernel to the projective convolution in the algebraic closure. -/
theorem radialNorm_fourier_eq_projectiveConv (w : ShuktaAnalyticData L) (P : Nat.Primes) [Fact (P : ℕ).Prime] (C : Finset (OnePoint (ZMod P)))
    (Z : OnePoint (ZMod P) → (w.core P).W'.M.F) (r : OnePoint (ZMod P)) :
    radialNorm (realPlaceFourierKernel (P : ℕ) C Z r) = radialNorm (projectiveConv (P : ℕ) (C.map (primePointEmbedding (P : ℕ)))
      (fun s ↦ (w.core P).levelSliceRel (Z (Function.invFun (primePointEmbedding (P : ℕ)) s))) (primePointEmbedding (P : ℕ) r)) := by
  rw [← ((w.core P).core_map_preserves_pairing_norm (realPlaceFourierKernel (P : ℕ) C Z r) 0).2]
  unfold realPlaceFourierKernel Core.levelSliceRel
  rw [projective_conv_map_hom]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.InftyNodePairing.InftyFiberHelpers

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone

open Fintype in
private theorem prod_index_card_le_of_hyp {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {ι : Type} [Fintype ι] {w : ShuktaAnalyticData L} {T : ℝ}
    (hcard : (card w.D : ℝ) * card ι ≤ T) :
    (card (ι × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
  rwa [card_prod, PrimePowerResidueTower.card_galois_eq_card_basis w, mul_comm, Nat.cast_mul]

open Real in
private theorem digitBox_norm_le {p n : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense]
    {D : SingleDigitFiltrationSystem W} (S : DigitFiltrationSynthesis.FiltrationMatrixInput D)
    {ι : Type} [Fintype ι] [DecidableEq ι] {b : ι → ℕ → ℝ → ℝ≥0} {F : DigitSampleSpace → ι → ZMod (p ^ n)}
    (hb : ∀ i, IsBoundedDecreasingDigitProfile n (b i)) (hF : IsLocallyUniform F)
    {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) (hcard : (Fintype.card ι : ℝ) ≤ T)
    (hn : n * log p ≤ T) (hbound : ∀ i μ, (b i 0 μ : ℝ) ≤ M) :
    radialNorm (Cone.assembleDigitBox S n b F) ≤ M * T := by
  have h := Cone.radial_norm_digit_box_le S hb
    (fun i μ _ ↦ (le_toNNReal_iff_coe_le hM).2 (hbound i μ)) hF
  rw [coe_toNNReal _ hM] at h
  refine h.trans (mul_le_mul_of_nonneg_left ((sqrt_le_left hT).2 ?_) hM)
  rw [mul_assoc, pow_two]
  exact mul_le_mul hcard hn (by positivity) hT

end ShuktaAnalysis.Field.GaloisShuktaAnalysis

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FinitePointPairing
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IntNodeLift

open Finset in
/-- Constructs integral node matrix data from integer node parameters and an existing projective node family. -/
def mkIntegralNodeData (w : ShuktaAnalyticData L) {k : ℕ} (cN : Fin k → ℤ) (D : DivisorFiltrationData w.W.M k)
    (hg : ∀ v, D.g v = toF (upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.IsFinitelyGeneratedFiltration (D.z v)) (hk : 1 ≤ k) :
    w.IntegralNumberFieldNodeFamily k where
  toDivisorFiltrationData := D
  integralNodeMatrices v := upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L)
  cast := hg
  one v := by simp [upperUnipotentShearMatrix, Matrix.det_fin_two]
  fin := hfin
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (single_le_sum (f := fun v ↦ (cN v).natAbs + 1)
    (fun _ _ ↦ Nat.zero_le _) (mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    obtain ⟨x, hx, hxc⟩ := GaloisShearLifts.int_node_matrix_entry_bound (L := L) (cN v) i l
    rw [hx, GaloisShearLifts.house_int_cast_natAbs]
    have h1 := hxc.trans
      (single_le_sum (f := fun v ↦ (cN v).natAbs + 1) (fun _ _ ↦ Nat.zero_le _) (mem_univ v))
    exact_mod_cast h1

end IntNodeLift

variable {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {n : ℕ} {T exclSet suppCut τ tauCap ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {indexedStep : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → 𝓞 L}
  {cN : Fin k → ℤ} {D : PolynomialFiltrations.DivisorFiltrationData w.W.M k}

open Classical Finset in
/-- Lower-bounds the global squared-norm gap after inserting a node at the projective point of `s` over one good prime. -/
theorem prime_fiber_node_insert_norm_sq_ge (hI : GaloisProjectiveNodeInput w ω n T exclSet suppCut τ tauCap ε e₁ R B j indexedStep b k V cN D)
    {P : Nat.Primes} (hSelectedWitnessCondition : P ∈ ω.S) (hinj : Function.Injective fun v ↦ (cN v : ZMod (P : ℕ)))
    (E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) (hRotatedCoordsUnif : IsLocallyUniform fun o α ↦ E' α o)
    (hSelectedPrimeReducedNodeDistLe : ∀ v, dist (w.reducedSubspaceHom P (D.z v)) (w.toRationalShuktaData.assembleDigitBox P n b
      (shearResidueTuple E' (none, indexedStep) (some (.inr j), indexedStep) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {t : ℝ} (hAlmostEverywhereCondition : 1 ≤ t) (ht : t ≤ exclSet) {Θ : Type} [Fintype Θ] (Z : DigitSampleSpace → Θ) (integerNodeProjectiveConv : IsLocallyUniform Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (s : Option ℤ) (hs : ∀ v, ((cN v : ZMod P) : OnePoint (ZMod P)) ≠ optionIntToProjectivePoint P s)
    (A : Finset (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) (hAuxiliaryWitnessSpec : (none, indexedStep) ∉ A) (hPivotPairNotMem : (some (.inr j), indexedStep) ∉ A)
    (idxType : Θ → ZMod ((P : ℕ) ^ n)) (K : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → Θ → ZMod ((P : ℕ) ^ n))
    (hL : uniformEventProb (fun o ↦ optionShearLinearComb E' (none, indexedStep) (some (.inr j), indexedStep) s o ≠ idxType (Z o)) ≤ tauCap)
    (hActiveCoordsProbLe : ∀ α ∈ A, uniformEventProb (fun o ↦ E' α o ≠ K α (Z o)) ≤ tauCap) {G : ℝ}
    (hG : localPairingTarget P n b (none, indexedStep) (some (.inr j), indexedStep) A t.toNNReal = G)
    (E₁ : w.IntegralNumberFieldNodeFamily (k + 1)) (hExtMatInit : ∀ v : Fin k, E₁.integralNodeMatrices v.castSucc = upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L))
    (hExtMatLast : ∀ hP, mappedFirstRowForm (w.ι P hP) (E₁.integralNodeMatrices (Fin.last k))
      (toRealCoordinates (primePointEmbedding (K := primeFieldAlgClosure P) P (optionIntToProjectivePoint P s))) = 0)
    (hExtFiltInit : ∀ v : Fin k, E₁.z v.castSucc = D.z v)
    (hy : dist (w.reducedSubspaceHom P (E₁.z (Fin.last k))) (t.toNNReal • kernelPartitionFiltration (w.A.res P) Z) ≤ 3)
    (hUniformPointwiseBound : ∀ hP : P ∈ w.CoordinateSubspace, ∀ nd : Fin (k + 1) → OnePoint (primeFieldAlgClosure P), Function.Injective nd →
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
  have hcard := prod_index_card_le_of_hyp (w := w) hI.hcard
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
    hAuxiliaryWitnessSpec hPivotPairNotMem idxType K hL hActiveCoordsProbLe t.toNNReal (by rwa [Real.coe_toNNReal _ ht0]) .infty
  rw [hN, hG] at hlow
  let f := extendFamilyToOnePoint (p := p) x
  have hf v : radialNorm (f v) ≤ exclSet * T := by
    cases v using OnePoint.rec with
    | infty => simp [f, extendFamilyToOnePoint, radialNorm] <;> positivity
    | coe v =>
      exact digitBox_norm_le S hI.hb (uniform_sheared_coords hil hRotatedCoordsUnif _)
        (by positivity) (by positivity) hcard hn (fun i μ ↦ hI.profile_le_max_bound i 0 μ)
  let ρ : OnePoint (ZMod p) ↪ OnePoint (primeFieldAlgClosure P) := primePointEmbedding p
  have hρ v : Function.invFun ρ (ρ v) = v := Function.leftInverse_invFun ρ.injective _
  let nd v := ρ ((cN v : ZMod p) : OnePoint (ZMod p))
  let nd' : Fin (k + 1) → _ := Fin.snoc nd (ρ a)
  have hi : Function.Injective nd := ρ.injective.comp hin
  have hi' : Function.Injective nd' := Fin.snoc_injective_of_injective hi (fun ⟨v, hv⟩ ↦ hs v (ρ.injective hv))
  have hmap : univ.image nd = N.map ρ := by unfold N; rw [map_eq_image, image_image]; rfl
  have hmap' : univ.image nd' = (insert a N).map ρ := by
    rw [map_insert, ← hmap]
    ext
    simp [nd', Fin.exists_fin_succ', or_comm, eq_comm]
  have hmat (c : ℤ) : mappedFirstRowForm (w.ι P hP) (upperUnipotentShearMatrix (c : 𝓞 L))
      (toRealCoordinates (ρ ((c : ZMod p) : OnePoint (ZMod p)))) = 0 := by
    simp [ρ, primePointEmbedding, mappedFirstRowForm, toRealCoordinates, upperUnipotentShearMatrix]
  let Y := IntNodeLift.mkIntegralNodeData w cN D hI.hg hI.hfin (by omega)
  let z := Function.extend nd (w.reducedSubspaceHom P ∘ D.z) 0
  let z' := Function.extend nd' (w.reducedSubspaceHom P ∘ E₁.z) 0
  have hbase := (projectiveConv_norm_sq_prime_comparison w ω hI.hω Y).1 P hP nd hi
    (fun v ↦ hmat (cN v)) z (hi.extend_apply _ _) (ρ .infty) (0, 1) (by simp)
  have hext := hUniformPointwiseBound hP nd' hi' (by
    intro v
    induction v using Fin.lastCases with
    | last => simp only [nd', Fin.snoc_last]; exact hExtMatLast hP
    | cast v => rw [hExtMatInit]; simp only [nd', Fin.snoc_castSucc]; exact hmat (cN v))
    z' (hi'.extend_apply _ _) (ρ .infty) (0, 1) (by simp)
  let F := t.toNNReal • kernelPartitionFiltration (w.core P).W' Z
  let f' := Function.update f a F
  let lift (g : OnePoint (ZMod p) → (w.core P).W'.M.F) r := (w.core P).levelSliceRel (g (Function.invFun ρ r))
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
    simpa only [hi.extend_apply, Function.comp_apply] using hsum
  have hd : radialNorm (C M' (lift f')) - (k * e₁ + 3) ≤ radialNorm (C M' z') := by
    apply sub_le_iff_le_add.mpr
    refine (IsGridStep.radial_norm_le_add_dist _ _).trans (add_le_add le_rfl ?_)
    rw [dist_comm]
    refine (dist_projective_conv_le ..).trans ?_
    have hz v : z' (nd' v) = w.reducedSubspaceHom P (E₁.z v) := hi'.extend_apply _ _ _
    unfold M'
    rw [sum_image hi'.injOn, Fin.sum_univ_castSucc]
    simp only [hz, hExtFiltInit]
    simp only [nd', Fin.snoc_castSucc, Fin.snoc_last]
    refine add_le_add ?_ ?_
    · simpa (disch := apply hs) only [lift, f', nd, hρ,
        Function.update_of_ne] using hsum
    · unfold lift f'
      erw [hρ, Function.update_self]
      unfold F
      rw [Core.core_map_smul, Core.core_map_partitionFiltration _ integerNodeProjectiveConv.1]
      exact hy
  have hnF : radialNorm F ≤ exclSet * T := by
    have := Nonempty.map Z inferInstance
    rw [← Real.log_le_iff_le_exp (by positivity)] at hΘ
    unfold F
    rw [radial_norm_smul, Real.coe_toNNReal _ ht0]
    refine mul_le_mul ht ?_ (radial_norm_nonneg _) (by positivity)
    apply le_of_sq_le_sq _ (by positivity)
    rw [norm_sq_partitionFiltration integerNodeProjectiveConv.1, integerNodeProjectiveConv.H]
    nlinarith
  have hnK (U) (g : OnePoint (ZMod p) → (w.core P).W'.M.F) (hg : ∀ v, radialNorm (g v) ≤ exclSet * T) :
      radialNorm (realPlaceFourierKernel p U g .infty) ≤ U.card * (exclSet * T) :=
    (PrimeNodeReduction.radialNorm_fourier_kernel_le_sum ..).trans
      ((sum_le_card_nsmul _ _ _ fun u _ ↦ hg u).trans_eq (nsmul_eq_mul ..))
  have hu := hnK N f hf
  have hu' := hnK (insert a N) f' (by
    intro v
    by_cases h : v = a
    · simpa [h, f'] using hnF
    · simpa [f', h] using hf v)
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

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FinitePointPairing
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.InftyNodePairing
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Unimodular 2x2 matrix over the ring of integers whose first-row kernel is the point at infinity. -/
def inftyNodeMatrix : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0]

theorem toF_inftyNodeMatrix_eq : (toF (inftyNodeMatrix (L := L)) : Matrix (Fin 2) (Fin 2) L) = projectiveChartMatrix (OnePoint.infty : OnePoint L) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toF, inftyNodeMatrix, projectiveChartMatrix]

open Real in
/-- Constructs a finitely generated filtration approximating a scaled partition filtration with explicit height and norm bounds. -/
theorem exists_approx_partition_with_norm_bound (w : ShuktaAnalyticData L) {T exclSet t : ℝ} (hT : 100 ≤ T) (hundred_le_max_bound : 100 ≤ exclSet) (data_const_le_T : w.fieldConstant ≤ T)
    (hAlmostEverywhereCondition : 1 ≤ t) (ht : t ≤ exclSet) {Θ : Type} [Fintype Θ] (Z : DigitSampleSpace → Θ) (integerNodeProjectiveConv : IsLocallyUniform Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ exp (2 * T)) :
    ∃ y : w.W.M.F, w.IsFinitelyGeneratedFiltration y ∧ IsBoundedIntegralFiltration y (filtrationRankCutoff exclSet T) ∧ w.numberFieldFiltrationDegree y ≤ exclSet ^ 2 * T ^ 2 ∧
      dist y (t.toNNReal • kernelPartitionFiltration w.W Z) ≤ 3 ∧
      (∀ P ∈ w.CoordinateSubspace, dist (w.reducedSubspaceHom P y) (t.toNNReal • kernelPartitionFiltration (w.A.res P) Z) ≤ 3) ∧
      radialNorm y ^ 2 ≤ 10 * exclSet ^ 2 * T := by
  have hT₁ : 1 ≤ T := by linarith
  have hT₀ : 0 < T := by linarith
  have ht₀ : 0 < t := by linarith
  have hM₀ : 0 < exclSet := by linarith
  have hH : H Z ≤ 2 * T := by
    have := Nonempty.map Z inferInstance
    rw [integerNodeProjectiveConv.H]
    exact (log_le_iff_le_exp (by positivity)).2 hΘ
  have hMX : 20 * (1 + T + exclSet) + 1 ≤ exclSet * T := by
    nlinarith only [hT, hundred_le_max_bound, mul_nonneg (sub_nonneg.mpr hT) (sub_nonneg.mpr hundred_le_max_bound)]
  have hlog : log (T * t) ≤ T + exclSet := by
    rw [log_mul hT₀.ne' ht₀.ne']
    linarith only [log_le_sub_one_of_pos hT₀, log_le_sub_one_of_pos ht₀, ht]
  have hRank : t * 20 * T * (1 + log (T * t)) + 3 ≤ (filtrationRankCutoff exclSet T : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    have h1 : t * 20 * T * (1 + log (T * t)) ≤ exclSet * 20 * T * (1 + T + exclSet) := by
      have h2 := one_le_mul_of_one_le_of_one_le hT₁ hAlmostEverywhereCondition
      have h3 := log_nonneg h2
      calc
        _ ≤ exclSet * 20 * T * (1 + log (T * t)) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith only [h1, mul_le_mul_of_nonneg_left hMX (mul_nonneg hM₀.le hT₀.le), hT, hundred_le_max_bound]
  obtain ⟨y, hf, hi, hD, hd, -, hP⟩ := exists_finitely_gen_approx_partition w integerNodeProjectiveConv.1 hT₁
    (by nlinarith only [hH, hT]) hAlmostEverywhereCondition hRank
  refine ⟨y, hf, hi, ?_, hd, hP, ?_⟩
  · have h1 : t * T + t + 1 ≤ exclSet * (exclSet * T) := by
      nlinarith only [mul_le_mul_of_nonneg_right ht hT₀.le, ht, mul_le_mul_of_nonneg_left hMX hM₀.le,
        hundred_le_max_bound, hT]
    nlinarith only [hD, mul_le_mul_of_nonneg_right data_const_le_T (show 0 ≤ t * T + t + 1 by positivity),
      mul_le_mul_of_nonneg_left h1 hT₀.le]
  · let x := kernelPartitionFiltration w.W Z
    have hx : radialNorm x ≤ √(2 * T) := by
      rw [← sqrt_sq (radial_norm_nonneg x), norm_sq_partitionFiltration integerNodeProjectiveConv.1]
      exact sqrt_le_sqrt hH
    have hy := IsGridStep.radial_norm_le_add_dist y (t.toNNReal • x)
    rw [radial_norm_smul, coe_toNNReal _ ht₀.le] at hy
    have h1 : 1 ≤ √(2 * T) := le_sqrt_of_sq_le (by linarith)
    have hy' : radialNorm y ≤ 2 * exclSet * √(2 * T) := by
      change dist y (t.toNNReal • x) ≤ 3 at hd
      nlinarith only [hy, hd, mul_le_mul_of_nonneg_left hx ht₀.le,
        mul_le_mul_of_nonneg_right ht (sqrt_nonneg (2 * T)), mul_le_mul_of_nonneg_left h1 hM₀.le, hundred_le_max_bound]
    calc
      _ ≤ (2 * exclSet * √(2 * T)) ^ 2 := pow_le_pow_left₀ (radial_norm_nonneg _) hy' 2
      _ = 8 * exclSet ^ 2 * T := by rw [mul_pow, sq_sqrt (by positivity)]; ring
      _ ≤ _ := by nlinarith only [show 0 ≤ exclSet ^ 2 * T by positivity]

open Classical Finset in
/-- Active index set pairing active base indices with all Galois embeddings and the pivot with off-step embeddings. -/
def inftyActiveIndexSet {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] (A₀ : Finset (σ₀ ⊕ σ₁)) (j : σ₁) (indexedStep : L ≃ₐ[ℚ] L) :
    Finset (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) :=
  (A₀.image some) ×ˢ univ ∪ (univ.filter (· ≠ indexedStep)).image fun τ'' ↦ (some (.inr j), τ'')

namespace InftyFiberHelpers

end InftyFiberHelpers

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.InftyNodePairing
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {n : ℕ} {T exclSet suppCut τ tauCap ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {indexedStep : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → 𝓞 L}
  {cN : Fin k → ℤ} {D : PolynomialFiltrations.DivisorFiltrationData w.W.M k}

open NumberField in
/-- Bounds the logarithmic house of a Galois-conjugated algebraic integer minus an integer node. -/
theorem log_one_add_house_smul_sub_le {T : ℝ} (indexedStep : L ≃ₐ[ℚ] L) (u : 𝓞 L) (c : ℤ) (hu : Real.log (1 + house (u : L)) ≤ T ^ 2)
    (hc : Real.log (1 + |(c : ℝ)|) ≤ T ^ 2) :
    Real.log (1 + house (((indexedStep • u - ((c : ℤ) : 𝓞 L) : 𝓞 L)) : L)) ≤ 2 * T ^ 2 := by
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
  have h' := Real.log_le_log (add_pos_of_pos_of_nonneg one_pos (house_nonneg (v - (c : L)))) h1
  rw [Real.log_mul (by linarith) (by positivity)] at h'
  linarith only [h', hu, hc]

open Classical FinitePointPairing Fintype in
private theorem exists_node_pairing_lower_bound
    (hI : GaloisProjectiveNodeInput w ω n T exclSet suppCut τ tauCap ε e₁ R B j indexedStep b k V cN D)
    {t : ℝ} (ht₁ : 1 ≤ t) (ht : t ≤ exclSet) {Θ : Type} [Fintype Θ] (Z : DigitSampleSpace → Θ)
    (hZ : IsLocallyUniform Z) (hΘ : (card Θ : ℝ) ≤ Real.exp (2 * T))
    (M : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hM : M.det = 1)
    (ha : ∀ v, D.g v 0 0 * toF M 0 1 ≠ D.g v 0 1 * toF M 0 0)
    {A G : ℝ} (hA : 0 ≤ A) (hMA : ∀ i l, NumberField.house ((M i l : 𝓞 L) : L) ≤ A + 1)
    (hlog : Real.log (1 + A) ≤ T ^ 2)
    (hgap : 1 ≤ R → 0 ≤ B → (card w.D : ℝ) ≤ T →
      ∀ E : w.IntegralNumberFieldNodeFamily (k + 1),
        (∀ v : Fin k, E.integralNodeMatrices v.castSucc = upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L)) →
        E.integralNodeMatrices (Fin.last k) = M →
        (∀ v : Fin k, E.z v.castSucc = D.z v) →
        (∀ P ∈ w.CoordinateSubspace, dist (w.reducedSubspaceHom P (E.z (Fin.last k)))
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
  obtain ⟨y, hyf, hyI, hyh, hdy, hPlace, hny⟩ := InftyNodePairing.exists_approx_partition_with_norm_bound
    w hI.hT hI.hundred_le_max_bound hI.data_const_le_T ht₁ ht Z hZ hΘ
  have hRank : (filtrationRankCutoff exclSet T : ℝ) ≤ R := by
    unfold filtrationRankCutoff
    linarith [Nat.ceil_lt_add_one (show 0 ≤ exclSet ^ 2 * T ^ 2 by positivity), hI.cutoff_sq_le_R]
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
    have : 0 ≤ e₁ + 3 := by linarith
    have : 0 ≤ exclSet := by linarith [hI.hundred_le_max_bound]
    have : 0 ≤ T := by linarith [hI.hT]
    unfold globalProjectiveErrorTerm projectiveFanoErrorTerm fanoBound
    rw [← sub_nonneg]
    ring_nf
    positivity
  refine ⟨y, hyI, hdy, ?_⟩
  linarith only [hNorm, hJet, hny, hErrNorm, sq_nonneg (radialNorm y)]

open Classical FinitePointPairing Finset in
/-- Constructs an approximating filtration achieving the global projective pairing lower bound at a finite algebraic node. -/
theorem exists_finite_node_pairing_lower_bound (hI : GaloisProjectiveNodeInput w ω n T exclSet suppCut τ tauCap ε e₁ R B j indexedStep b k V cN D)
    (h3 : 3 * τ ≤ tauCap) (u : 𝓞 L)
    (hu : ∀ v, indexedStep • u ≠ ((cN v : ℤ) : 𝓞 L)) (hTimeScaleRelation : Real.log (1 + NumberField.house (u : L)) ≤ T ^ 2)
    {t : ℝ} (hAlmostEverywhereCondition : 1 ≤ t) (ht : t ≤ exclSet) {Θ : Type} [Fintype Θ] (Z : DigitSampleSpace → Θ) (integerNodeProjectiveConv : IsLocallyUniform Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : uniformEventProb (fun o ↦ κ (Z o) ≠ V none o + u * V (some (.inr j)) o) ≤ tauCap / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (hjNotMemActive : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, IsDeterminedBy (V (some γ)) Z) :
    ∃ y : w.W.M.F, IsBoundedIntegralFiltration y (filtrationRankCutoff exclSet T) ∧ dist y (t.toNNReal • kernelPartitionFiltration w.W Z) ≤ 3 ∧
      k * galoisPairingTarget n b j indexedStep A₀ t - 2 * globalProjectiveErrorTerm exclSet T tauCap e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
        D.divisorFiltration.finiteJetPairing (toF (upperUnipotentShearMatrix (indexedStep • u))) y (filtrationRankCutoff exclSet T) := by
  refine exists_node_pairing_lower_bound hI hAlmostEverywhereCondition ht Z integerNodeProjectiveConv hΘ
    (upperUnipotentShearMatrix (indexedStep • u)) (by simp [upperUnipotentShearMatrix, Matrix.det_fin_two])
    (fun v ↦ by simpa [hI.hg, upperUnipotentShearMatrix] using fun e ↦ hu v (FaithfulSMul.algebraMap_injective (𝓞 L) L (by simpa using e)))
    (NumberField.house_nonneg _) (FinitePointPairing.ExtendedNodeLift.house_nodeMatrix_entry_le _)
    (by rwa [FinitePointPairing.house_smul_ringOfIntegers]) ?_
  intro hR1 hB0 hBasisCardLeT E₁ hZeroComparison hlast hz hPlace hDerivedNonnegOrComparison
  have hT := hI.hT
  have hk := hI.hk
  have hIndexPos : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hcol := ω.exceptional_weight_finset_forall (univ : Finset (Fin k))
    (fun _ ↦ 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ) _ fun v _ ↦
      small_exceptional_weight_mod_prime_nz w hI.hω (sub_ne_zero.2 (hu v)) (by positivity) (log_one_add_house_smul_sub_le indexedStep u (cN v) hTimeScaleRelation (hI.log_node_abs_le_sq v))
  have hAll := ω.exceptional_weight_finset_forall univ _ _ fun v _ ↦ hI.node_prime_approx v
  have hc := ((hI.nodes_inj_mod_most_primes.exceptional_bound_of_comparison ω hAll).exceptional_bound_of_comparison
    ω hcol).exceptional_bound_of_comparison ω (projectiveConv_norm_sq_prime_comparison w ω hI.hω E₁).2
  obtain ⟨P, hp, ⟨⟨hi, hd⟩, hne⟩, hub⟩ := hc.exists ω (by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdif : (k : ℝ) * (2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ) ≤ 1 / 8 := by
      have hL := hI.hΛ
      generalize hx : (_ : ℝ) * _ = X at hL
      have hkX : k + T ≤ X := by nlinarith
      have hx1 : 1 ≤ X := by linarith
      rw [← mul_div_assoc, div_le_iff₀ ω.prime_weight_normalizer_pos]
      grw [show (k : ℝ) ≤ X by linarith, hBasisCardLeT, show 2 * T ^ 2 + 1 ≤ 3 * X ^ 2 by nlinarith,
        show T ≤ X by linarith, ← hL, ← pow_le_pow_right₀ hx1 (show 5 ≤ 90 by decide)]
      nlinarith only [show 48 ≤ X by linarith, sq_nonneg (X ^ 2)]
    nlinarith [hI.hε, show 0 ≤ ε from
      (sum_nonneg fun P _ ↦ ω.nonneg P).trans hI.nodes_inj_mod_most_primes])
  obtain ⟨E, hE⟩ := hI.exists_mod_approx P hp
  have he := dist_nonneg.trans (hd ⟨0, by omega⟩ (mem_univ _) E hE)
  let p : ℕ := P
  have : Fact p.Prime := ⟨P.2⟩
  have hP := hI.hω (mem_coe.2 hp)
  let κ' (γ : σ₀ ⊕ σ₁) := Function.extend Z (V (some γ)) 0
  obtain ⟨s, hs, E', hRotatedCoordsUnif, -, -, hShearedFiltrationEq, hRotatedPivotProb, hOffGalProbLe, hSupportingCondition⟩ :=
    exists_aligned_galois_shear_approx w hP (ω.seven_le_supported_prime P hp) n j indexedStep b hI.heq hI.hb V E
      hE u Z κ (τ' := tauCap / 3) hκ A₀ κ' fun γ hγ o ↦ (Function.FactorsThrough.extend_apply (hA γ hγ) 0 o).symm
  let K (α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) θ :=
    w.readIndexedCoordinate P n (α.2 • α.1.elim (κ θ) (fun γ ↦ κ' γ θ))
  obtain ⟨a, hOneLeSqrtN, ha⟩ : ∃ a : ℤ, (a : ZMod (p ^ 1)) = w.readIndexedCoordinate P 1 (indexedStep • u) ∧
      (a : ZMod (p ^ n)) = s := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero _)
      exact ⟨_, ZMod.intCast_zmod_cast _, Subsingleton.elim _ _⟩
    · refine ⟨s, ?_, rfl⟩
      rw [← w.cast_prime_power_residue hP hn, ← hs, map_intCast]
  have hInsertedProbLe := hRotatedPivotProb
  simp only [optionShearLinearComb, Option.elim_some, ← ha] at hInsertedProbLe
  have hι : w.ι P hP (indexedStep • u) = (a : primeFieldAlgClosure P) := by
    rw [w.residue_embedding_eq_level_one, ← w.prime_power_residue_eq_tower_hom hP, ← hOneLeSqrtN,
      ← ZMod.cast_eq_val]
    exact ZMod.cast_intCast (dvd_pow_self p one_ne_zero) _
  have h1 : ∀ v, dist (w.reducedSubspaceHom P (D.z v)) (w.toRationalShuktaData.assembleDigitBox P n b
      (shearResidueTuple E' (none, indexedStep) (some (.inr j), indexedStep) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁ := fun v ↦ by
    rw [hShearedFiltrationEq]; exact hd v (mem_univ _) E hE
  have h2 : ∀ v, ((cN v : ZMod P) : OnePoint (ZMod P)) ≠ optionIntToProjectivePoint P (some a) := fun v h ↦ hne v (mem_univ _) (by
    rw [map_sub, ← hOneLeSqrtN, w.prime_power_residue_intCast hP 1 (cN v), ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, pow_one]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a - cN v) p).1 (by push_cast; rw [OnePoint.coe_injective h, sub_self]))
  have h4 : ∀ α ∈ finitePointIndexSet A₀ indexedStep, uniformEventProb (fun o ↦ E' α o ≠ K α (Z o)) ≤ tauCap := by
    rintro ⟨α, g⟩ hα
    simp only [finitePointIndexSet, mem_union, mem_product, mem_image, mem_univ, and_true,
      mem_filter, true_and, Prod.mk.injEq] at hα
    rcases hα with ⟨γ, hγ, rfl⟩ | ⟨g', hg, rfl, rfl⟩
    · exact (hSupportingCondition γ hγ g).trans hI.tau_le_tau_cap
    · exact (hOffGalProbLe g' hg).trans (by linarith only [h3])
  have h5 := localPairingTarget_finite_eq_galois w.explicit_digit_interval_criteria b j indexedStep hI.hb
      (fun α m μ h ↦ (hI.hsupp α m μ h).imp_right (·.trans_le (hI.supp_cut_le_prime P hp))) hI.heq (fun m μ ↦ (hI.hint m μ).1) A₀
      (by linarith only [hAlmostEverywhereCondition] : (0 : ℝ) ≤ t)
  have h6 : ∀ hP, mappedFirstRowForm (w.ι P hP) (E₁.integralNodeMatrices (Fin.last k))
      (toRealCoordinates (primePointEmbedding (K := primeFieldAlgClosure P) P (optionIntToProjectivePoint P (some a)))) = 0 := fun hP ↦ by
    simp [hlast, primePointEmbedding, mappedFirstRowForm, toRealCoordinates, upperUnipotentShearMatrix, optionIntToProjectivePoint, hι]
  exact ⟨he, FinitePointPairing.prime_fiber_node_insert_norm_sq_ge hI hp hi E' hRotatedCoordsUnif h1
    hAlmostEverywhereCondition ht Z integerNodeProjectiveConv hΘ (some a) h2 _ (by simp [finitePointIndexSet]) (by simp [finitePointIndexSet, hjNotMemActive]) (K (none, indexedStep)) K
    (hInsertedProbLe.trans (show 2 * τ + tauCap / 3 ≤ tauCap by linarith only [h3])) h4 h5 E₁ hZeroComparison h6 hz (hPlace P hP) hub⟩

open Classical InftyNodePairing PrimeWeightDistribution in
/-- Constructs an approximating filtration achieving the global projective pairing lower bound at the infinity node. -/
theorem exists_infty_node_pairing_lower_bound (hI : GaloisProjectiveNodeInput w ω n T exclSet suppCut τ tauCap ε e₁ R B j indexedStep b k V cN D)
    (h3 : 3 * τ ≤ tauCap)
    {t : ℝ} (hAlmostEverywhereCondition : 1 ≤ t) (ht : t ≤ exclSet) {Θ : Type} [Fintype Θ] (Z : DigitSampleSpace → Θ) (integerNodeProjectiveConv : IsLocallyUniform Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : uniformEventProb (fun o ↦ κ (Z o) ≠ V (some (.inr j)) o) ≤ tauCap / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (hjNotMemActive : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, IsDeterminedBy (V (some γ)) Z) :
    ∃ y : w.W.M.F, IsBoundedIntegralFiltration y (filtrationRankCutoff exclSet T) ∧ dist y (t.toNNReal • kernelPartitionFiltration w.W Z) ≤ 3 ∧
      k * galoisPairingTarget n b j indexedStep A₀ t - 2 * globalProjectiveErrorTerm exclSet T tauCap e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
        D.divisorFiltration.finiteJetPairing (projectiveChartMatrix (OnePoint.infty : OnePoint L)) y (filtrationRankCutoff exclSet T) := by
  rw [← toF_inftyNodeMatrix_eq]
  refine exists_node_pairing_lower_bound hI hAlmostEverywhereCondition ht Z integerNodeProjectiveConv hΘ inftyNodeMatrix
    (by simp [inftyNodeMatrix, Matrix.det_fin_two]) (fun v ↦ by simp [hI.hg, upperUnipotentShearMatrix, inftyNodeMatrix]) le_rfl
    (fun i l ↦ by fin_cases i <;> fin_cases l <;> simp [inftyNodeMatrix, NumberField.house]) (by simpa using sq_nonneg T) ?_
  intro _ _ _ E₁ hExtMatInit hExtMatLast hExtFiltInit hPlace hDerivedNonnegOrComparison
  obtain ⟨-, hStructureIdentity⟩ := projectiveConv_norm_sq_prime_comparison w ω hI.hω E₁
  have hPointwiseSquaredBound := exceptional_weight_finset_forall ω Finset.univ (fun _ ↦ ε) _ fun v _ ↦ hI.node_prime_approx v
  have hc := HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω (HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω hI.nodes_inj_mod_most_primes hPointwiseSquaredBound) hStructureIdentity
  have hsum : (∑ _v : Fin k, ε) = k * ε := by simp
  obtain ⟨P, hSelectedWitnessCondition, ⟨hNodesModPInj, hSelectedPrimeReducedNodeDistLe⟩, hPrimeConvUpper⟩ := HasSmallExceptionalPrimeWeight.exists ω hc (by
    rw [hsum]
    have h1 := hI.hε
    have hε0 : 0 ≤ ε := by
      have h := hI.nodes_inj_mod_most_primes
      unfold HasSmallExceptionalPrimeWeight at h
      exact (Finset.sum_nonneg fun P _ ↦ ω.nonneg P).trans h
    nlinarith)
  have hPrimeInCoordinateSupport := hI.hω hSelectedWitnessCondition
  obtain ⟨fiberCoords, hResidueApproxSpecification⟩ := hI.exists_mod_approx P hSelectedWitnessCondition
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  let f (γ : σ₀ ⊕ σ₁) := Function.extend Z (V (some γ)) 0
  let K : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → Θ → ZMod ((P : ℕ) ^ n) := fun α θ ↦
    if α.1 = some (.inr j) then w.readIndexedCoordinate P n (α.2 • κ θ) else α.1.elim 0 fun γ ↦ w.readIndexedCoordinate P n (α.2 • f γ θ)
  have hPivotGalProbLe (τ'') : uniformEventProb (fun o ↦ fiberCoords (some (.inr j), τ'') o ≠ w.readIndexedCoordinate P n (τ'' • κ (Z o))) ≤ tauCap :=
    (DigitFiltrationStabilizerProjection.eventProb_le_add_of_covered (hResidueApproxSpecification.2 _ τ'') hκ
      (fun o h₁ h₂ h ↦ h (by rw [of_not_not h₁, of_not_not h₂]))).trans (by linarith only [h3, hI.hτ])
  have hActiveCoordsProbLe : ∀ α ∈ inftyActiveIndexSet A₀ j indexedStep, uniformEventProb (fun o ↦ fiberCoords α o ≠ K α (Z o)) ≤ tauCap := by
    rintro ⟨a, τ''⟩ hα
    simp only [inftyActiveIndexSet, Finset.mem_union, Finset.mem_product, Finset.mem_image,
      Finset.mem_univ, and_true, Prod.mk.injEq] at hα
    rcases hα with ⟨γ, hγ, rfl⟩ | ⟨g, -, rfl, rfl⟩
    · have hSideCondition : (some γ : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := fun he ↦ hjNotMemActive (Option.some_injective _ he ▸ hγ)
      refine le_trans (digit_family_reduction_compat fun o h ↦ ?_) ((hResidueApproxSpecification.2 (some γ) τ'').trans (by linarith only [h3, hI.hτ, hI.tau_le_tau_cap]))
      simpa only [K, f, if_neg hSideCondition, Option.elim_some, Function.FactorsThrough.extend_apply (hA γ hγ) 0 o] using h
    · simpa [K] using hPivotGalProbLe g
  have hk := hI.hk
  refine ⟨dist_nonneg.trans (hSelectedPrimeReducedNodeDistLe ⟨0, by omega⟩ (Finset.mem_univ _) fiberCoords hResidueApproxSpecification), ?_⟩
  refine FinitePointPairing.prime_fiber_node_insert_norm_sq_ge hI hSelectedWitnessCondition hNodesModPInj fiberCoords (by convert hResidueApproxSpecification.1)
    (fun v ↦ hSelectedPrimeReducedNodeDistLe v (Finset.mem_univ v) fiberCoords hResidueApproxSpecification)
    hAlmostEverywhereCondition ht Z integerNodeProjectiveConv hΘ none (fun v ↦ OnePoint.coe_ne_infty _) _ (by simp [inftyActiveIndexSet])
    (by simp [inftyActiveIndexSet, hjNotMemActive]) (fun θ ↦ w.readIndexedCoordinate P n (indexedStep • κ θ)) K (hPivotGalProbLe indexedStep) hActiveCoordsProbLe
    ?_
    E₁ hExtMatInit (fun hP ↦ by simp [hExtMatLast, mappedFirstRowForm, toRealCoordinates, inftyNodeMatrix, primePointEmbedding, optionIntToProjectivePoint])
    hExtFiltInit (hPlace P hPrimeInCoordinateSupport) hPrimeConvUpper
  rw [← FinitePointPairing.localPairingTarget_finite_eq_galois w.explicit_digit_interval_criteria b j indexedStep hI.hb
      (fun α m μ h ↦ (hI.hsupp α m μ h).imp_right (·.trans_le (hI.supp_cut_le_prime P hSelectedWitnessCondition))) hI.heq (fun m μ ↦ (hI.hint m μ).1) A₀ (by linarith only [hAlmostEverywhereCondition] : 0 ≤ t)]
  have heq := hI.heq
  letI : DecidableEq σ₀ := Classical.decEq _
  letI : DecidableEq σ₁ := Classical.decEq _
  unfold localPairingTarget inftyActiveIndexSet FinitePointPairing.finitePointIndexSet
  rw [Finset.sum_union, Finset.sum_union,
    Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h),
    Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h)]
  · congr 3
    exact Finset.sum_congr rfl fun a ha ↦ by rw [heq a (Finset.mem_filter.mp ha).2]
  all_goals rw [Finset.disjoint_left]; grind

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.GaloisNodeAssembly
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {FirstLabelType SecondLabelType : Type} [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
  {N : ℕ} [NeZero N] {coordinateModuli : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (coordinateModuli γ)]

namespace AssemblyParamBounds

theorem norm_sq_placed_le_target_mass_add {T β R₀ supportBits : ℝ} {c c' : ℕ} (hT : 100 ≤ T) (hOneLeScale : 1 ≤ β) (hKAddTwoLeTPow62 : supportBits + 2 ≤ T ^ 62)
    (hIndexPos : 0 ≤ supportBits) (hZeroCondition : 0 ≤ R₀) (hR0LeThreeBetaTPow6 : R₀ ≤ 3 * β * T ^ 6) (hc : 2000 * (c' + 100) ≤ c) :
    ((supportBits + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)) ^ 90 ≤ (β * T) ^ c := by
  have ht : 1 ≤ T := by linarith
  have hb := one_le_mul_of_one_le_of_one_le hOneLeScale ht
  have hbt := le_mul_of_one_le_left (by positivity : 0 ≤ T) hOneLeScale
  refine le_trans ?_ (pow_le_pow_right₀ hb (show (62 + (c' + 7)) * 90 ≤ c by linarith))
  rw [pow_mul, pow_add]
  gcongr
  · exact hKAddTwoLeTPow62.trans (by gcongr)
  have h6 := pow_le_pow_right₀ hb (show 6 ≤ c' + 6 by omega)
  have ha : (β * T ^ 2) ^ 2 * T ^ 2 ≤ (β * T) ^ 6 := by
    rw [show (β * T ^ 2) ^ 2 * T ^ 2 = β ^ 2 * T ^ 6 by ring, mul_pow]
    gcongr <;> norm_num
  have hr : R₀ ≤ 3 * (β * T) ^ 6 := by
    rw [mul_pow, ← mul_assoc]
    grw [hR0LeThreeBetaTPow6, le_self_pow₀ hOneLeScale (by decide : 6 ≠ 0)]
  rw [show (β * T) ^ (c' + 7) = _ from pow_succ _ (c' + 6)]
  have h1 := pow_le_pow_right₀ hb (Nat.le_add_right c' 6)
  have h2 := le_self_pow₀ hb (by decide : 6 ≠ 0)
  linarith [mul_le_mul_of_nonneg_left (show 8 ≤ β * T by linarith)
    (show 0 ≤ (β * T) ^ (c' + 6) by positivity)]

theorem matrix_defect_le_complement {T e τ : ℝ} {c : ℕ} (hT : 100 ≤ T) (he0 : 0 < e) (hTimeErrorComparison : e ≤ 1 / T) (he : e ≤ (T ^ c)⁻¹)
    (hτ : τ ≤ (e / T) ^ 4) (hc : 900 ≤ c) : τ / 4 ≤ (T ^ 900)⁻¹ := by
  have h1 : 1 ≤ T := by linarith
  have hd := div_le_self he0.le h1
  have hu := (hd.trans hTimeErrorComparison).trans (by rw [div_le_one (by linarith)]; exact h1)
  have hp := pow_le_of_le_one (by positivity) hu (show (4 : ℕ) ≠ 0 by decide)
  have hi := inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 hc)
  linarith only [hτ, hd, hp, he, hi, inv_nonneg.2 (by positivity : 0 ≤ T ^ 900)]

end AssemblyParamBounds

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
  obtain ⟨⟨he, -⟩, -, hgrid, hb, hlo, hL, -, -, -⟩ := hScaleIntegralRegime.1
  have hw := hScaleIntegralRegime.2.2.1.prime_support_in_coordinates
  have hβ := g.base_scale_pos
  have hb1 := (one_le_pow₀ h1).trans hb
  have hM := hβ.trans_le shearProfileData.beta_le_scale
  have h60 : sc.T ^ 60 ≤ k := hk ▸ Nat.le_ceil _
  have h60' : sc.T ≤ sc.T ^ 60 := le_self_pow₀ h1 (by decide)
  have hk3 : 3 ≤ k := by exact_mod_cast (show (3 : ℝ) ≤ k by linarith)
  have hk' : (k : ℝ) + 3 ≤ sc.T ^ 62 := by
    rw [hk, show sc.T ^ 62 = sc.T ^ 60 * sc.T ^ 2 from pow_add _ 60 2]
    nlinarith only [hT, h60', Nat.ceil_lt_add_one (by positivity : 0 ≤ sc.T ^ 60),
      mul_le_mul_of_nonneg_left (show 2 ≤ sc.T ^ 2 by nlinarith) (by positivity : 0 ≤ sc.T ^ 60)]
  have h62 : (k : ℝ) + 2 ≤ sc.T ^ 62 := by linarith
  have htb := le_mul_of_one_le_left (by positivity : 0 ≤ sc.T) hb1
  have hbt : 1 < g.β * sc.T := by linarith
  have hhi : 2 * g.β * sc.T ≤ g.β * sc.T ^ 2 := by
    rw [mul_comm 2, mul_assoc]
    gcongr
    nlinarith
  obtain ⟨-, -, -, -, -, hR0, hcast, -, -⟩ := ScaleParamBounds.scale_param_budget_bounds
    (by omega) hT hb hM.le shearProfileData.scale_le_beta_mul_sq sc.entropy_drop_pos he hhi h60
  have htop := mul_le_mul_of_nonneg_left hgrid hβ.le
  have hp {MatchesOrbitActivity suppCut} := scaled_profile_family_bounds (MatchesOrbitActivity := MatchesOrbitActivity)
    (suppCut := suppCut) shearProfileData.prefixAggregate
    shearProfileData.is_step_profile shearProfileData.le_one
  obtain ⟨hprof, hmax, hsupp⟩ := hp hM.le hb1 (htop.trans_lt
    ((lt_self_pow₀ hbt (show 1 < c by omega)).trans_le hlo))
  have hsmall := (hp (MatchesOrbitActivity := 1) zero_le_one hb1
    (htop.trans_lt (show g.β * sc.T < 2 * g.β * sc.T by linarith))).2.2
  have hsg := scaled_profile_interlacing_and_gap (n := sc.n) (lo := 0) (a := shearProfileData.a)
    (i := (none, shearProfileData.τ)) (j := (some (.inr shearProfileData.j), shearProfileData.τ))
    hM hhi (by omega) hcast shearProfileData.int (by
      intro m μ h
      refine ⟨?_, shearProfileData.scaledMidpointDistance m μ h⟩
      have hs i (hi : shearProfileData.a i m μ ≠ 0) : 0 ≤ μ ∧ μ ≤ 2 * g.β * sc.T := by
        obtain ⟨h1,h2⟩ := hsmall i m μ (by simpa)
        exact ⟨zero_le_one.trans h1.le, h2.le⟩
      by_cases ha : shearProfileData.a (none, shearProfileData.τ) m μ = 0
      · exact hs (some (.inr shearProfileData.j), shearProfileData.τ) (by simpa [ha] using h)
      exact hs _ ha)
  have hcard := prod_index_card_le_of_hyp (w := w) shearProfileData.card
  have hls : sc.T ^ 62 ≤ sc.lo :=
    (pow_le_pow_left₀ (by positivity) htb _).trans ((pow_le_pow_right₀ hbt.le (by omega)).trans hlo)
  refine ⟨⟨hT, ?_, shearProfileData.card, hprof, by linarith,
    fun i m u ↦ (hmax i m u).trans shearProfileData.scale_le_beta_mul_sq, ?_,
    le_add_of_nonneg_right (by positivity), hsupp, fun P h ↦ (sc.has_bounded_filtration_support P h).1,
    hsg.1, hk3, hsg.2.2, ?_, ?_, hw, ?_,
    ShuktaAnalyticData.exists_prime_mod_approx_for_setup (by omega) hScaleIntegralRegime hw shearProfileData,
    by have := sc.mismatch_tolerance_pos; positivity,
    AssemblyParamBounds.matrix_defect_le_complement hT sc.entropy_drop_pos sc.error_le_scale_bound he
      sc.mismatch_le_error_ratio_pow (by omega),
    by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      nlinarith only [hcard, hT, pow_le_pow_right₀ h1 (show 2 ≤ 900 by decide)],
    hinj, hrange, ?_, ?_, hg, ?_,
    hfin, hD, node_prime_approx, by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      grw [h62, ← pow_le_pow_right₀ h1 (show 63 ≤ 190 by decide)]
      nlinarith only [hT, pow_nonneg (show 0 ≤ sc.T by positivity) 62],
    (AssemblyParamBounds.norm_sq_placed_le_target_mass_add hT hb1 h62 (Nat.cast_nonneg k)
      (Nat.cast_nonneg shearProfileData.R₀) hR0 hc).trans hL⟩, hcard⟩
  · intro P hP
    refine le_trans ?_ sc.depth_mul_log_endpoint_le
    gcongr
    · exact_mod_cast P.prop.pos
    exact (sc.has_bounded_filtration_support P hP).2
  · exact mul_le_mul_of_nonneg_left ((inv_le_one_of_one_le₀ (one_le_pow₀ h1)).trans (one_le_pow₀ h1)) hβ.le
  · intro t ht
    show (fun m μ ↦ shearProfileData.MatchesOrbitActivity.toNNReal * shearProfileData.a (none, t) m μ) =
      fun m μ ↦ shearProfileData.MatchesOrbitActivity.toNNReal * shearProfileData.a (some (.inr shearProfileData.j), t) m μ
    rw [shearProfileData.eq t ht]
  · rintro (_ | γ)
    · exact w.local_lift_modular_basis_variable 1 (X := shearProfileData.X) (shearProfileData.unitIntervalMeasure.1.comp Prod.fst)
    exact w.local_lift_modular_basis_variable 1 (shearProfileData.uniform_coord_U γ).1
  · exact (le_self_pow₀ ((show (1 : ℝ) ≤ 100 by norm_num).trans w.uniform_field_degree_estimates.hundred)
      (by norm_num)).trans hScaleIntegralRegime.2.2.2
  · intro v
    have hv := hrange v
    rify at hv
    rw [abs_of_nonpos (by linarith)]
    refine (log_le_log (by linarith : (0 : ℝ) < 1 + -(cN v : ℝ)) (show 1 + -(cN v : ℝ) ≤ sc.T ^ 62 by linarith)).trans ?_
    rw [log_pow]
    norm_num
    nlinarith only [hT, log_le_self (show 0 ≤ sc.T by positivity)]
  · refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono _
      (PrimeWeightDistribution.exceptional_weight_zero_of_support _ fun P hP ↦ ?_)
      (by positivity) fun _ _ h ↦ h
    intro v v' h
    have hlt : (k : ℤ) + 2 < (P : ℕ) := by
      have := (sc.has_bounded_filtration_support P hP).1
      exact_mod_cast (show (k : ℝ) + 2 < P by linarith)
    have := hrange v
    have := hrange v'
    have := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h)
      (by rw [abs_lt]; omega)
    exact hinj (by omega)
  · intro v
    rw [hR]
    exact le_add_of_nonneg_left (by positivity)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.GaloisNodeAssembly
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {n : ℕ} {T exclSet suppCut τ tauCap ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {indexedStep : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → 𝓞 L}
  {cN : Fin k → ℤ} {D : PolynomialFiltrations.DivisorFiltrationData w.W.M k}

/-- Bounds the total profile L2 energy and each node filtration’s radial norm and absolute mean under the Galois pairing hypotheses. -/
theorem node_filtration_norm_le_profile_l2 (hI : GaloisProjectiveNodeInput w ω n T exclSet suppCut τ tauCap ε e₁ R B j indexedStep b k V cN D) :
    0 ≤ sumLogSelfPairing n b ∧ √(sumLogSelfPairing n b) ≤ exclSet * T ∧
    (∀ v, radialNorm (D.z v) ≤ √(sumLogSelfPairing n b) + e₁) ∧ ∀ v, |(D.z v).slopeMoment| ≤ e₁ := by
  classical
  have hk := hI.hk
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hε : ε < 1 := by nlinarith [hI.hε]
  have h (v : Fin k) : (0 ≤ sumLogSelfPairing n b ∧ √(sumLogSelfPairing n b) ≤ exclSet * T) ∧
      radialNorm (D.z v) ≤ √(sumLogSelfPairing n b) + e₁ ∧ |(D.z v).slopeMoment| ≤ e₁ := by
    obtain ⟨P, hP, hv⟩ := PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exists ω (hI.node_prime_approx v) hε
    obtain ⟨E, hE⟩ := hI.exists_mod_approx P hP
    letI : Fact (P : ℕ).Prime := ⟨P.2⟩
    have h7 := ω.seven_le_supported_prime P hP
    let F := shearResidueTuple E (none, indexedStep) (some (.inr j), indexedStep) (cN v : ZMod ((P : ℕ) ^ n))
    let X := Cone.assembleDigitBox (w.sys P h7) n b fun o α ↦ F α o
    have hij : ((none, indexedStep) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), indexedStep) := by simp
    have hU : IsLocallyUniform fun o α ↦ F α o := uniform_sheared_coords (E := E) hij (by convert hE.1) _
    have hsupp α m μ (h : b α m μ ≠ 0) := (hI.hsupp α m μ h).imp_right (·.trans_le (hI.supp_cut_le_prime P hP))
    have hX : radialNorm X ^ 2 = sumLogSelfPairing n b := by
      rw [← (localProfileNorms_eq_globalProfileNorms w.explicit_digit_interval_criteria b hI.hb hsupp).1]
      exact (cone_pairing_self X).symm.trans (Cone.pairing_digit_box_eq_sum (w.sys P h7) hI.hb hI.hb hU)
    obtain ⟨hm, hr⟩ := w.reduced_subspace_hom_mean_norm (hI.hω hP) (D.z v)
    have hd := hv E hE
    have hm' := (ValuedFiltration.abs_slope_moment_sub_le_dist (L := (w.A.res P).M.Sub Unit) (w.A.res P).mass _ _).trans hd
    rw [hm] at hm'
    have hmean : |(D.z v).slopeMoment| ≤ e₁ :=
      (congrArg abs (sub_eq_self.2 (ShuktaAnalyticData.multidigit_assembly_mean_zero
        w.toRationalShuktaData P h7 hI.hb hU))).symm.le.trans hm'
    rw [← hX, Real.sqrt_sq (radial_norm_nonneg X)]
    refine ⟨⟨sq_nonneg _, digitBox_norm_le _ hI.hb hU (by linarith [hI.hT]) (by linarith [hI.hundred_le_max_bound])
      (prod_index_card_le_of_hyp (w := w) hI.hcard) (hI.hn P hP) (fun i μ ↦ hI.profile_le_max_bound i 0 μ)⟩, ?_, hmean⟩
    rw [ShuktaAnalyticData.multidigit_assembly_eq_core_image _ P h7] at hd
    rw [← hr, ← ((w.core P).core_map_preserves_pairing_norm X 0).2]
    exact (IsGridStep.radial_norm_le_add_dist _ _).trans (add_le_add le_rfl hd)
  obtain ⟨h0, hs⟩ := (h ⟨0, by omega⟩).1
  exact ⟨h0, hs, fun v ↦ (h v).2.1, fun v ↦ (h v).2.2⟩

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

open Classical GaloisShearLifts FinitePointPairing.IntNodeLift in
/-- Lower-bounds the squared radial norm of the projective convolution at (0, 1) in terms of the profile L2 energy and gap. -/
theorem node_conv_eval_norm_sq_lower_bound (hI : GaloisProjectiveNodeInput w ω n T exclSet suppCut τ tauCap ε e₁ R B j indexedStep b k V cN D) :
    (k : ℝ) ^ 2 * sumLogSelfPairing n b - 2 * k * profileDiffIntegralSum n (b (none, indexedStep)) (b (some (.inr j), indexedStep)) -
        globalProjectiveErrorTerm exclSet T tauCap e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ^ 2 := by
  have := (node_filtration_norm_le_profile_l2 hI).2.1
  cases hI
  rename_i hT hlog hcard hb hm hmax _ hcut hsupp hprime hint hk hgap _ _
    hw hconst hres _ _ _ _ hneg _ hinj hmat hrad hfin hdeg happ heps hL
  generalize hX : (_ : ℝ) * _ = X at hL
  -- Choose one prime satisfying injectivity, approximation and comparison together.
  obtain ⟨P, hp, ⟨hi, ha⟩, hu⟩ := ((hinj.exceptional_bound_of_comparison ω
    (ω.exceptional_weight_finset_forall univ _ _ fun v _ ↦ happ v)).exceptional_bound_of_comparison ω
    (projectiveConv_norm_sq_prime_comparison w ω hw
      (mkIntegralNodeData w cN D hmat hfin (by omega))).2).exists ω $ by
    simp [← lt_sub_iff_add_lt']
    refine lt_of_le_of_lt ?_ (show 1 / 4 < _ by nlinarith)
    have : 1 ≤ R := by nlinarith
    have := le_trans (w.number_field_filtration_degree_nonneg $ hfin ⟨0, by omega⟩) $ hdeg _
    have : k + R + B + T ≤ X := by nlinarith
    have hx1 : 1 ≤ X := by linarith
    -- The degree, radius and height sums are each at most X².
    have hs {f : Fin k → ℝ} {t} (h : ∀ v, f v ≤ t) (ht : t ≤ X) : ∑ v, f v ≤ X * X := by
      grw [sum_le_sum fun v _ ↦ h v, ht]
      simp
      gcongr
      linarith
    have := w.uniform_field_degree_estimates.hundred
    have hc : w.fieldConstant ≤ X := by linarith
    field_simp [ω.prime_weight_normalizer_pos]
    simp [integralNodeErrorWeight, mkIntegralNodeData, DivisorFiltrationData.totalWindowRadius]
    grw [Real.log_le_self (by positivity), hs hdeg, hs hrad, hs hrad, hs hrad, hs (t := k + 3),
      w.card_basis_index_le_field_constant, hc, hc, ← hL,
      ← pow_le_pow_right₀ hx1 (show 13 ≤ 90 by decide)]
    -- After clearing denominators the error is at most 16 X⁵ + 32 X¹².
    · nlinarith only [show 48 ≤ X by linarith, sq_nonneg (X ^ 6), pow_le_pow_right₀ hx1 (show 5 ≤ 12 by decide)]
    · norm_cast
      grind
    all_goals linarith

  have h7 := ω.seven_le_supported_prime P hp
  rcases hres P hp with ⟨F, hF⟩
  simp [ShuktaAnalyticData.multidigit_assembly_eq_core_image _ _ h7] at ha
  have he := le_trans dist_nonneg $ ha ⟨0, by omega⟩ F hF
  have hf := OnePoint.coe_injective.comp hi
  have hN := (card_image_of_injective univ hf).trans $ card_fin _
  have hs a m u h := (hsupp a m u h).imp_right (·.trans_le $ hprime P hp)
  rcases shear_family_fourier_norm_bounds (w.sys P h7) b _ w.explicit_digit_interval_criteria (by linarith)
    (hlog P hp) (by simp) (prod_index_card_le_of_hyp (w := w) hcard) hb hmax hs hint
    (by simp) (hk.trans hN.ge) (hN.symm ▸ hgap) (by positivity) F (by convert hF.1) with ⟨hg, hn, hl, -⟩
  have hnd := (primePointEmbedding (K := primeFieldAlgClosure P) P).injective.comp hf
  have hE := (localProfileNorms_eq_globalProfileNorms w.explicit_digit_interval_criteria _ hb hs).1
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
  · rwa [((w.core P).core_map_preserves_pairing_norm _ 0).2, ← Real.sqrt_sq (radial_norm_nonneg _), hn, hE]
  · rw [dist_comm, hg _ (cN v) (by simp [← ZMod.intCast_eq_intCast_iff])]
    exact ha v F hF


/-- The negative sum of digit valuations bounds the pairing of a digit filtration with the opposite block filtration in the prime fiber. -/
private theorem neg_valuation_le_digit_block_pairing (W : ShuktaAnalysis.ShuktaAnalyticData) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {ν} [Fintype ν]
    [DecidableEq ν] {n : ℕ} {a : ν → ℕ → ℝ → ℝ≥0} (ha : ∀ i, IsBoundedDecreasingDigitProfile n (a i))
    {E : ν → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o i ↦ E i o) (uniformDigitBlock : DigitBlock) :
    -(∑ i, Cone.totalValuation P n (a i)) ≤ conePairing (W.assembleDigitBox P n a E) (uniformDigitBlock.negateInput (W.A.res P)) := by
  have level_slice_opposite_block_eq : (W.core P).levelSliceRel (uniformDigitBlock.negateInput (W.core P).W') = uniformDigitBlock.negateInput (W.A.res P) := by
    unfold DigitBlock.negateInput digitSupportComplement
    rw [Core.core_map_action]
    congr 1
    exact (W.core P).F _ (digit_complement_input_admissible _)
  rw [W.multidigit_assembly_eq_core_image P h7, ← level_slice_opposite_block_eq, ((W.core P).core_map_preserves_pairing_norm _ _).1]
  exact Cone.neg_total_valuation_le_family_pairing (W.sys P h7) ha hE uniformDigitBlock

open Int in
private theorem exists_field_projective_deriv_bound {y : w.W.M.F} {r} (hy : IsBoundedIntegralFiltration y r) {m : ℕ} (hm : 1 ≤ m) {S} (hS : (r : ℝ) ≤ S) :
    IsBoundedGridFiltration y (1 / (m : ℝ)) S := by
  obtain ⟨h1, h2, h3⟩ := hy
  have hm0 : (0 : ℝ) < m := by simpa
  refine ⟨fun a ↦ ?_, top_unique (h2 ▸ y.anti (neg_le_neg hS)), fun a ha ↦ ?_⟩
  · rw [h1 a, h1 (1 / (m : ℝ) * ⌈a / (1 / (m : ℝ))⌉), show a / (1 / (m : ℝ)) = a * m by field_simp]
    congr 2
    apply le_antisymm
    · apply ceil_mono
      rw [one_div_mul_eq_div, le_div_iff₀ hm0]
      bound
    · apply ceil_le.2
      rw [one_div_mul_eq_div, div_le_iff₀ hm0]
      exact_mod_cast ceil_le.2 (by push_cast; exact mul_le_mul_of_nonneg_right (le_ceil a) hm0.le)
  · rw [h1 a, ← le_bot_iff, ← h3]
    have : (r : ℤ) < ⌈a⌉ := lt_ceil.2 (by push_cast; linarith)
    exact y.anti (by exact_mod_cast this)

open Real in
/-- The combined grid cost is at most two million times the eighth power of the scale. -/
private theorem grid_cost_le_polynomial_scale {X S B T c hGridDegreeLe hFirstGridDistanceLe m : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (hB : B ≤ X)
    (hT : T ≤ X) (hc : c ≤ T) (hc0 : 0 ≤ c) (hDz : hGridDegreeLe ≤ B) (hNormSqUpper : hFirstGridDistanceLe ≤ c * (T + 1)) (hm1 : 1 ≤ m)
    (hm : m ≤ 17 * X) :
    hGridDegreeLe + hFirstGridDistanceLe + c * S * log (2 * S / (1 / m)) ≤ 2 * 10 ^ 6 * X ^ 8 := by
  have hx : 1 ≤ X := by linarith
  have ht := hc0.trans hc
  subst S
  rw [div_div_eq_mul_div, div_one]
  grw [hDz, hB, hNormSqUpper, log_le_self (by positivity), hm, hc, hT, hT]
  linarith [pow_le_pow_right₀ hx (show 2 ≤ 8 by decide), le_self_pow₀ hx (by decide : 8 ≠ 0)]

private theorem grid_cost_quotient_le_half {X S gridCost T c Λ : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (hSummationOrLowerBound : 1 ≤ T)
    (hc : c ≤ T) (hc0 : 0 ≤ c) (hΛ : X ^ 90 ≤ Λ) (hEntropyEstimate : gridCost ≤ 2 * 10 ^ 6 * X ^ 8) :
    c * gridCost / (T / (4 * S) * Λ) ≤ 1 / 2 := by
  have hx : 1 ≤ X := by linarith
  have hp := lt_of_lt_of_le (by positivity) hΛ
  subst S
  field_simp
  grw [hEntropyEstimate, hc, ← hΛ, ← pow_le_pow_right₀ hx (show 16 ≤ 90 by decide)]
  have h := pow_le_pow_left₀ (by norm_num) hX 5
  have ht : 0 ≤ T * X ^ 11 := by positivity
  linarith only [mul_le_mul_of_nonneg_left h ht, ht]

private theorem radial_norm_opposite_block_eq_top {K} [Field K] (W : FilteredSubspaceSystem K) (uniformDigitBlock : DigitBlock) :
    radialNorm (uniformDigitBlock.negateInput W) = radialNorm (uniformDigitBlock.top W) := by
  have hsq : radialNorm (uniformDigitBlock.negateInput W) ^ 2 + radialNorm (uniformDigitBlock.top W) ^ 2 + 2 * conePairing (uniformDigitBlock.negateInput W) (uniformDigitBlock.top W) = 0 := by
    rw [← radial_norm_sq_box, (FiniteDigitModels.block_complement_box_top_zero (W := W) uniformDigitBlock), radial_norm_zero]
    ring
  nlinarith [(abs_le.mp (abs_cone_pairing_le_mul_norm (uniformDigitBlock.negateInput W) (uniformDigitBlock.top W))).1]

open Real in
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
    rw [radial_norm_opposite_block_eq_top]
    nlinarith
  have hB := (w.number_field_filtration_degree_nonneg (hI.hfin v)).trans (hI.hD v)
  have hR : exclSet * T ≤ R := by
    nlinarith [hI.cutoff_sq_le_R, sq_nonneg (exclSet * T - 1)]
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  set X := ((k : ℝ) + 2) * (R + B + T + 100) with hX
  have hle : R + B + T + 100 ≤ X := le_mul_of_one_le_left (by positivity) (by linarith)
  have h100 : 100 ≤ X := by linarith
  have hTX : T ≤ X := by linarith
  have hz : radialNorm (D.z v) ≤ 2 * X := by
    obtain ⟨-, hs, hn, -⟩ := node_filtration_norm_le_profile_l2 hI
    nlinarith [hn v, hI.he₁]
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
  have hg := exists_field_projective_deriv_bound (D.int v) (m := m) (by exact_mod_cast hm1)
    (show (D.R v : ℝ) ≤ S by linarith [hI.hR v])
  have hg' := (w.grid_box_degree_and_reduction_bounds hd (show δ ≤ S by linarith) hf fy hg hgy).2.1
  have hdef := w.exceptional_weight_of_local_weight_sum hI.hω (fun q ↦ w.gridBoxReductionDefect q (D.z v) y S)
    (fun q ↦ (RationalFiltrationReduction.grid_box_defect_bounds_dist_sq w q hf fy hS).1)
    hg' (show 0 < T / (4 * S) by positivity)
  have hcost := grid_cost_le_polynomial_scale h100 (show S = _ from rfl) (show B ≤ X by linarith)
    hTX hI.data_const_le_T (by linarith [w.uniform_field_degree_estimates.hundred]) (hI.hD v)
    (dy.trans (le_of_eq (by ring))) hm1 h17
  have hq := grid_cost_quotient_le_half h100 (show S = _ from rfl) hT hc
    (by positivity) hI.hΛ hcost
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
    uniform_sheared_coords (E := E) (by simp) (by convert hE.1) _
  have hmass : -sumLogTotalValuation n b ≤ conePairing Z (U.negateInput (w.A.res P)) := by
    rw [← (localProfileNorms_eq_globalProfileNorms w.explicit_digit_interval_criteria b hI.hb
      fun i l u h ↦ (hI.hsupp i l u h).imp_right (·.trans_le (hI.supp_cut_le_prime P hp))).2]
    exact neg_valuation_le_digit_block_pairing _ P h7 hI.hb hU U
  let W := U.negateInput w.W
  let r := w.reducedSubspaceHom P
  have hr x : radialNorm (r x) = radialNorm x := (w.reduced_subspace_hom_mean_norm hP x).2
  have hw : w.reducedSubspaceHom P W = U.negateInput (w.A.res P) := by
    unfold W DigitBlock.negateInput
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
  have h3 := (abs_pairing_sub_le_norm_mul_dist (D.z v) y W).trans hz'
  have ha1 := (abs_le.mp h1).1
  have ha2 := (abs_le.mp (h2.trans hz')).1
  have ha3 := (abs_le.mp h3).2
  have hb : T * e₁ + T + 2 ≤ 10 * (e₁ + 3) * T := by nlinarith only [he', ht]
  change -sumLogTotalValuation n b - _ ≤ conePairing (D.z v) W
  linarith! only [hmass, ha1, ha2, ha3, hpair, hb]

open Classical in
/-- Interleaved digit profiles and separated residues yield the prime fiber Fourier comparison for a sheared interpolation direction. -/
theorem fiber_fourier_shear_interpolation (w : ShuktaAnalyticData L) (P : Nat.Primes) (hP : P ∈ w.CoordinateSubspace) (h7 : 7 ≤ (P : ℕ)) {n : ℕ}
    {T exclSet e₁ e : ℝ} (hT : 1 ≤ T) (hn : n * Real.log P ≤ T) {σ₀ σ₁} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] j indexedStep
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, IsBoundedDecreasingDigitProfile n (b i)) (hProfileCapGeOne : 1 ≤ exclSet)
    (profile_le_max_bound : ∀ i m μ, (b i m μ : ℝ) ≤ exclSet) (hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ))
    (hint : ∀ m μ, b (some (.inr j), indexedStep) m μ ≤ b (none, indexedStep) m μ ∧
      b (none, indexedStep) (m + 1) μ ≤ b (some (.inr j), indexedStep) m μ) {k : ℕ} (hk : 3 ≤ k)
    (profile_gap_bounds : ∀ m μ, (b (none, indexedStep) m μ : ℝ) - b (some (.inr j), indexedStep) m μ ≠ 0 → μ ≤ exclSet ∧
      2 * μ / k ≤ (b (none, indexedStep) m μ : ℝ) - b (some (.inr j), indexedStep) m μ ∧
      (b (none, indexedStep) m μ : ℝ) - b (some (.inr j), indexedStep) m μ ≤ μ)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : IsLocallyUniform fun o i ↦ E i o)
    (c : Fin k → ℤ) (hc : Injective fun v ↦ (c v : ZMod P)) (z : Fin k → w.W.M.F)
    (node_prime_approx : ∀ v, dist (w.reducedSubspaceHom P (z v))
      (w.toRationalShuktaData.assembleDigitBox P n b (shearResidueTuple E (none, indexedStep) (some (.inr j), indexedStep) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (s : ℤ) (x : w.W.M.F)
    (hx : dist (w.reducedSubspaceHom P x)
      (w.toRationalShuktaData.assembleDigitBox P n b (shearResidueTuple E (none, indexedStep) (some (.inr j), indexedStep) (s : ZMod ((P : ℕ) ^ n)))) ≤ e) :
    dist (integerNodeProjectiveConv (P : ℕ) c (fun v ↦ w.reducedSubspaceHom P (z v)) s) (w.reducedSubspaceHom P ((k : ℝ≥0) • x)) ≤ k * e₁ + 2 * exclSet * T + k * e := by
  let X := shearedDigitFiltration (w.sys P h7) n b E (none, indexedStep) (some (.inr j), indexedStep)
  have hN := (card_image_of_injective univ (OnePoint.coe_injective.comp hc)).trans (card_fin _)
  obtain ⟨hg, -, -, hu⟩ := shear_family_fourier_norm_bounds (w.sys P h7) b _
    w.explicit_digit_interval_criteria hT hn (by simp) hcard hb profile_le_max_bound hsupp hint
    (by simp) (hk.trans hN.ge) (hN.symm ▸ profile_gap_bounds) (by positivity) E hE
  have hi : Injective fun i ↦ (c i : AlgebraicClosure (ZMod P)) := fun _ _ h ↦
    hc ((algebraMap (ZMod P) (AlgebraicClosure (ZMod P))).injective (by simpa using h))
  simp only [ShuktaAnalyticData.multidigit_assembly_eq_core_image _ P h7] at node_prime_approx hx
  refine (dist_triangle4 _ (integerNodeProjectiveConv P c (fun v ↦ (w.core P).levelSliceRel (X (c v))) s)
    ((w.core P).levelSliceRel ((k : ℝ≥0) • X s)) _).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · exact (integer_node_conv_dist_le_sum P hi _ _ _).trans
      ((sum_le_sum fun v _ ↦ node_prime_approx v).trans_eq (by simp))
  · rw [← level_slice_integer_node_conv (w.core P) c hi, (w.core P).isometry_core_filtration_map.dist_eq,
      node_conv_eq_fourier_kernel c hc _ X hg (fun _ ↦ rfl) s]
    simpa only [hN] using! hu s
  · rw [Core.core_map_smul, ShuktaAnalyticData.reduced_subspace_hom_smul,
      dist_scale_cone_points, dist_comm, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left hx (by positivity)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.GaloisNodeAssembly
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {FirstLabelType SecondLabelType : Type} [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
  {N : ℕ} [NeZero N] {coordinateModuli : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (coordinateModuli γ)]

open Classical Real in
theorem profile_shift_identity {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (hScaleIntegralRegime : w.HasAccurateFieldWindow c sc g)
    (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D} {R B : ℝ}
    (hI : GaloisProjectiveNodeInput w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B shearProfileData.j shearProfileData.τ shearProfileData.b k shearProfileData.V cN D) :
    (∀ v, (k : ℝ) ^ 2 * radialNorm (D.z v) ^ 2 ≤ (k : ℝ) ^ 2 * shearProfileData.profileL2NormSq + g.β ^ 2 * sc.T ^ 30) ∧
    (k : ℝ) ^ 2 * shearProfileData.profileL2NormSq - 2 * k * shearProfileData.D₁ - g.β ^ 2 * sc.T ^ 30 ≤ radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ^ 2 ∧
    D.divisorFiltration.degreeDefect ≤ k * shearProfileData.D₁ + g.β ^ 2 * sc.T ^ 30 ∧
    3 * radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ≤ g.β ^ 2 * sc.T ^ 30 ∧
    sqrt shearProfileData.profileL2NormSq ≤ g.β * sc.T ^ 3 ∧
    globalProjectiveErrorTerm (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤ g.β ^ 2 * sc.T ^ 30 := by
  have hT := sc.hundred_le_scale
  have h1 : (1 : ℝ) ≤ sc.T := by linarith
  have hT0 : (0 : ℝ) < sc.T := by linarith
  have hβ : sc.T ^ 1000 ≤ g.β := (pow_le_pow_right₀ h1 (by omega)).trans hScaleIntegralRegime.1.2.2.2.1
  have hb := (one_le_pow₀ h1).trans hβ
  have hb0 : 0 < g.β := by linarith
  have h60 : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ h1
  have hk0 := hk ▸ Nat.ceil_lt_add_one (by positivity)
  have hK := h60.trans (hk ▸ Nat.le_ceil _)
  have hE := (ScaleParamBounds.interpolation_and_entropy_error_bounds (k := k) hT hβ (by nlinarith) (prod_index_card_le_of_hyp (w := w) hI.hcard) (by positivity) le_rfl).1
  obtain ⟨hP, hs, hz, -⟩ := node_filtration_norm_le_profile_l2 hI
  have hL := node_conv_eval_norm_sq_lower_bound hI
  have hD := node_conv_energy_le_half_norm_sq_diff D hz (p := (0, 1)) (by simp)
  have hD0 := D.divisorFiltration.degree_defect_nonneg
  have hF : 0 ≤ projectiveFanoErrorTerm (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold projectiveFanoErrorTerm fanoBound
    positivity
  unfold globalProjectiveErrorTerm at hE hL ⊢
  unfold SingleShearTransferDatum.profileL2NormSq SingleShearTransferDatum.D₁
  set e := g.β * (sc.T ^ 190)⁻¹
  set s := √(sumLogSelfPairing sc.n shearProfileData.b)
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have h0 : 0 ≤ e := by positivity
  have h2 : 1 ≤ g.β * sc.T ^ 2 * sc.T := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ h1)) h1
  have he : e ≤ g.β * sc.T ^ 2 * sc.T := (mul_le_of_le_one_right hb0.le (inv_le_one_of_one_le₀ (one_le_pow₀ h1))).trans
    (by rw [mul_assoc]; exact le_mul_of_one_le_right hb0.le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) h1))
  have hk2 := mul_le_mul_of_nonneg_left (show (s + e) ^ 2 ≤ sumLogSelfPairing sc.n shearProfileData.b + 3 * (g.β * sc.T ^ 2 * sc.T) * e by
    nlinarith [sq_sqrt hP, mul_le_mul_of_nonneg_right hs h0, mul_le_mul_of_nonneg_right he h0]) (sq_nonneg (k : ℝ))
  have hq : 0 ≤ (k : ℝ) ^ 2 * (g.β * sc.T ^ 2 * sc.T) * e := by positivity
  have hq' : 0 ≤ (k : ℝ) ^ 2 * (g.β * sc.T ^ 2 * sc.T) := by positivity
  have hX2 : 0 ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T := by positivity
  have hev : radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ≤ k * (s + e) :=
    (pow_le_pow_iff_left₀ (radial_norm_nonneg _) (by positivity) two_ne_zero).1 (by linarith)
  have hKK : (k : ℝ) ≤ k ^ 2 := by nlinarith
  refine ⟨fun v ↦ ?_, by linarith, by linarith, ?_, hs.trans_eq (by ring), hE⟩
  · linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (radial_norm_nonneg _) (hz v) 2) (sq_nonneg (k : ℝ))]
  · linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg k : (0 : ℝ) ≤ k), mul_le_mul_of_nonneg_right hKK (by positivity : (0 : ℝ) ≤ g.β * sc.T ^ 2 * sc.T),
      mul_le_mul hKK (le_mul_of_one_le_left h0 h2) h0 (sq_nonneg (k : ℝ))]

open Classical Finset in
/-- The summed interpolation node pairing against a bounded opposite block is bounded below by the negative total profile mass minus the scaled error budget. -/
theorem neg_total_mass_le_sum_node_pairings {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (hScaleIntegralRegime : w.HasAccurateFieldWindow c sc g)
    (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : DivisorFiltrationData w.W.M k} {R B : ℝ}
    (hI : GaloisProjectiveNodeInput w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B shearProfileData.j shearProfileData.τ shearProfileData.b k shearProfileData.V cN D) :
    ∀ uniformDigitBlock : DigitBlock, radialNorm (uniformDigitBlock.top w.W) ^ 2 ≤ 3 * sc.T →
      -(k * sumLogTotalValuation sc.n shearProfileData.b) - g.β ^ 2 * sc.T ^ 30 / (g.β * sc.T ^ 2) ≤ ∑ v, conePairing (D.z v) (uniformDigitBlock.negateInput w.W) := by
  intro U hU
  have hT := sc.hundred_le_scale
  have h1 : (1 : ℝ) ≤ sc.T := by linarith
  have h0 : (0 : ℝ) < sc.T := by linarith
  have hβ : sc.T ^ 62 ≤ g.β := (pow_le_pow_right₀ h1 (by omega)).trans hScaleIntegralRegime.1.2.2.2.1
  have hb : 0 < g.β := by linarith [one_le_pow₀ h1 (n := 62)]
  have hsum := sum_le_sum fun v (_ : v ∈ univ) ↦ neg_mass_sub_error_le_node_pairing hI U hU v
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hk' := hk ▸ Nat.ceil_lt_add_one (by positivity : 0 ≤ sc.T ^ 60)
  rw [show g.β ^ 2 * sc.T ^ 30 / (g.β * sc.T ^ 2) = g.β * sc.T ^ 28 by field_simp]
  linarith [mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ 2 * sc.T ^ 60 by linarith [one_le_pow₀ h1 (n := 60)]) (by positivity : (0 : ℝ) ≤ 10 * (g.β * (sc.T ^ 190)⁻¹ + 3) * sc.T),
    mul_le_of_le_one_right hb.le (inv_mul_le_one_of_le₀ (pow_le_pow_right₀ h1 (show 61 ≤ 190 by norm_num)) (by positivity)),
    mul_le_mul_of_nonneg_right hT (by positivity : (0 : ℝ) ≤ sc.T ^ 61),
    mul_le_mul_of_nonneg_left ((show (21 : ℝ) ≤ 100 by norm_num).trans (hT.trans (le_self_pow₀ h1 (by norm_num : 28 ≠ 0)))) hb.le]

open Classical Finset in
/-- Every nonzero projective direction has divisor evaluation with absolute mean at most the sample count times beta divided by T to the hundredth. -/
theorem abs_node_mean_le_scaled_error {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (hScaleIntegralRegime : w.HasAccurateFieldWindow c sc g)
    (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D} {R B : ℝ}
    (hI : GaloisProjectiveNodeInput w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B shearProfileData.j shearProfileData.τ shearProfileData.b k shearProfileData.V cN D) :
    ∀ q : L × L, q ≠ 0 → |(D.divisorFiltration.evaluationFiber q).slopeMoment| ≤ k * g.β / sc.T ^ 100 := by
  intro q hq
  have := CharZero.infinite L
  rw [DivisorFiltrationData.generated_fiber_mean_eq_sum D hq]
  have hT := sc.hundred_le_scale
  have h1 : (1 : ℝ) ≤ sc.T := by linarith
  have h (v) : |(D.z v).slopeMoment| ≤ g.β / sc.T ^ 100 := by
    refine ((node_filtration_norm_le_profile_l2 hI).2.2.2 v).trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by norm_num))) g.base_scale_pos.le
  calc |∑ v, (D.z v).slopeMoment| ≤ ∑ v, |(D.z v).slopeMoment| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v : Fin k, g.β / sc.T ^ 100 := sum_le_sum fun v _ ↦ h v
    _ = k * g.β / sc.T ^ 100 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.GaloisNodeAssembly
end
end
end
