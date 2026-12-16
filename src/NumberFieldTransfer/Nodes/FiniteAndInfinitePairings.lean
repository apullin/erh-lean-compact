module

public import Amplification.Galois.TwistedCarryCoupling
public import DigitFiltration.Fourier.ShiftEnergy
public import Amplification.Projective.InsertedNodesPart2
public import DigitFiltration.Equivariance.PrimePowerActions
public import Amplification.Projective.ShearPerturbation
public import Amplification.Projective.InsertedNodesPart3
public import DigitFiltration.Fourier.ShearedFamilyEstimates
import Amplification.Projective.DerivativeLowerBounds
import DigitFiltration.Fourier.PiecewiseDecomposition
import DigitFiltration.Profiles.WeightedLines
import DigitFiltration.Windows.StandardFrames
public import NumberFieldTransfer.Nodes.RandomTupleMixing
import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import NumberFieldTransfer.Scalars.PrimeComponents
import DigitFiltration.Profiles.LogarithmicPairings
import NumberFieldTransfer.Nodes.DivisorReduction
public import Amplification.Lifts.ResidueTowerPairings
public import DigitFiltration.Probability.SampleSpaces
import Amplification.Theta.ProfileInterlacing
public import Amplification.Windows.InterpolationScales
public import Amplification.Galois.ThetaWitnesses

/-! Constructs finite and infinity node extensions with global pairing lower bounds and controls infinity Fourier evaluations by swapped profile assemblies. -/

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis.Field
open Shukta DigitFiltrations MetricCone Cone ShearCouplingPerturb FourierKernelPairing DigitProbabilityLemmas DigitProbability DigitFiltrationStabilizerProjection Function Real Finset Equiv

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D)
  {n : ℕ} {T exclSet : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

open Classical in
/-- Lower-bounds the squared radial norm after inserting a partition filtration that approximately determines the sheared coordinates. -/
theorem shear_insert_norm_sq_ge_of_approx (hW : HasExplicitDigitIntervalCriteria) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (profile_le_max_bound : ∀ α m μ, (b α m μ : ℝ) ≤ exclSet)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (hInftyNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (profile_gap_bounds : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ exclSet ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    {τ : ℝ} (hτ : 0 ≤ τ) (hSmallProbParam : 8 * Fintype.card I * τ ≤ 1 / 2)
    (E : I → DigitSampleSpace → ZMod (p ^ n)) (hE : IsLocallyUniform fun ω α => E α ω) (s : Option ℤ) (hs : optionIntToProjectivePoint p s ∉ N)
    {Θ : Type} [Fintype Θ] (Z : DigitSampleSpace → Θ) (integerNodeProjectiveConv : IsLocallyUniform Z) (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T))
    (A : Finset I) (hAuxiliaryWitnessSpec : i ∉ A) (hjNotMemActive : j ∉ A) (idxType : Θ → ZMod (p ^ n)) (κ : I → Θ → ZMod (p ^ n))
    (hL : uniformEventProb (fun ω => optionShearLinearComb E i j s ω ≠ idxType (Z ω)) ≤ τ)
    (hA : ∀ α ∈ A, uniformEventProb (fun ω => E α ω ≠ κ α (Z ω)) ≤ τ) (t : ℝ≥0) (ht : (t : ℝ) ≤ exclSet) :
    ∃ (E'' : I → DigitSampleSpace → ZMod (p ^ n)) (L L' : DigitSampleSpace → ZMod (p ^ n)) (Δ : Type) (Z' : DigitSampleSpace → Δ),
      (IsLocallyUniform fun ω α => E'' α ω) ∧ IsProjectiveAdaptedBasis (E'' i) (E'' j) (optionIntToProjectivePoint p s) L L' ∧ Indep L Z' ∧
      (∀ α ∈ A, ∃ (Δ' : Type) (complementVar : DigitSampleSpace → Δ'), Indep (E'' α) complementVar ∧ IsDeterminedBy (commonRefinement L Z') (commonRefinement (E'' α) complementVar) ∧
        IsDeterminedBy (commonRefinement (E'' α) complementVar) (commonRefinement L Z')) ∧
      radialNorm (Cone.primePointComplexFourierKernel N (extendFamilyToOnePoint (shearedDigitFiltration S n b E i j))) ^ 2 ≤
        radialNorm (Cone.primePointComplexFourierKernel N (extendFamilyToOnePoint (shearedDigitFiltration S n b E'' i j))) ^ 2 +
          10 ^ 3 * exclSet ^ 2 * T ^ 4 * (1 + N.card ^ 2 * fanoBound (8 * Fintype.card I * τ) (3 * T ^ 2)) ∧
      radialNorm (Cone.primePointComplexFourierKernel (insert (optionIntToProjectivePoint p s) N) (Function.update (extendFamilyToOnePoint (shearedDigitFiltration S n b E'' i j))
              (optionIntToProjectivePoint p s) (t • kernelPartitionFiltration W (commonRefinement L Z')))) ^ 2 -
              10 ^ 3 * exclSet ^ 2 * T ^ 4 * (1 + N.card ^ 2 * fanoBound (8 * Fintype.card I * τ) (3 * T ^ 2)) ≤
        radialNorm (Cone.primePointComplexFourierKernel (insert (optionIntToProjectivePoint p s) N) (Function.update (extendFamilyToOnePoint (shearedDigitFiltration S n b E i j))
          (optionIntToProjectivePoint p s) (t • kernelPartitionFiltration W Z))) ^ 2 := by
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
  have : exclSet ^ 2 * T ^ 2 * (1 + 16 * N.card.succ ^ 2 * f) ≤
      exclSet ^ 2 * T ^ 4 * (1000 + 1000 * #N ^ 2 * f) := by
    gcongr 3 <;> norm_cast
    nlinarith

  have cmp := shear_conv_norm_sq_le_of_prob_close S b hij hT hn hcard hb profile_le_max_bound h0 hτ hSmallProbParam
  have coord (a : B) : G a = _ := funext fun _ ↦ dite_eq_left a.property
  rcases coord_zeroedRest_factors_iff U Z' u with ⟨f1, f2⟩
  refine
    have := ?_
    have cmp' := cmp E' E hE' hE this
    ⟨E', _, _, _, _, hE', coord u ▸ shear_coord_frame_relation hij G s, indep_coord_zeroedRest hUZ u, ?_⟩
  · intro d a
    apply le_trans $ eventProb_le_add_of_covered hu hq _
    · nlinarith
    simp +contextual [E', G, flip, e, shearResidueTuple, update, ite_apply, hij.symm]

  and_intros
  · intro a ha
    let v : B := ⟨a, mem_insert_of_mem ha⟩
    rcases coord_zeroedRest_factors_iff U Z' v with ⟨g1, g2⟩
    unfold E' shearResidueTuple
    erw [update_of_ne $ ne_of_mem_of_not_mem ha hAuxiliaryWitnessSpec, coord v]
    exact ⟨_, _, indep_coord_zeroedRest hUZ v, residue_comparison_bound f1 g2,
      residue_comparison_bound g1 f2⟩
  · have h := cmp E E' hE hE' (by simpa [ne_comm]) N .infty 0 $ by simp; positivity
    erw [update_eq_self, update_eq_self] at h
    grw [Nat.le_succ #N] at h
    nlinarith
  · rw [sub_le_iff_le_add,
      partitionFiltration_eq_of_mutual_factor (residue_comparison_bound f1 hf) $ residue_comparison_bound hg f2]
    have hR' : H R ≤ T ^ 2 := by
      simp [M, hR.H, log_pow, sq]
      grw [hB, hcard, hn]
    apply le_trans $ cmp' ..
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

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal

namespace ShuktaAnalysis.Field.ExcessGapPairing
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone PolynomialFiltrations ShuktaAnalysis.Cone MeasureTheory

variable {p : ℕ} [Fact p.Prime] {n : ℕ} (N : Finset (OnePoint (ZMod p)))

/-- Lower-bounds the log-digit pairing of the excess gap with a truncated slope weight at one digit level. -/
theorem card_mul_gap_min_pairing_sub_le (hW : HasExplicitDigitIntervalCriteria) {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (m : ℕ)
    (hca : ∀ μ, c m μ ≤ a m μ) (hk : 3 ≤ N.card) {exclSet : ℝ} (hTermLowerNonneg : 0 ≤ exclSet) (t : ℝ≥0)
    (hd : ∀ μ, (a m μ : ℝ) - c m μ ≠ 0 → (0 ≤ μ ∧ μ ≤ exclSet) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) :
    (N.card : ℝ) * digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p fun μ => a m μ - c m μ) (ShuktaAnalysis.restrictToDigitInterval p fun μ => min t μ.toNNReal) -
        2 * t * exclSet ≤
      digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (scaledDiagonalScore N ((fun _ => a) - fun _ => c) m)) (ShuktaAnalysis.restrictToDigitInterval p fun μ => min t μ.toNNReal) := by
  have hDigitIntervalMeasurable : openDigitInterval p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have := ShuktaAnalysis.ProjectiveNodeScores.is_finite_measure_log_digit_measure (p := p)
  obtain ⟨B, hB⟩ := ha.2.1
  have hCardSignBound : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  set k : ℝ := (N.card : ℝ) with hkDef
  have hIndexPos : 0 ≤ k := hCardSignBound.le
  have hPositiveOrNonneg : (0 : ℝ) ≤ t := t.2
  have hB0 : (0 : ℝ) ≤ B := B.2
  set d : ℝ → ℝ := fun μ => (a m μ : ℝ) - c m μ with differenceWeightDef
  have hdm : Measurable d := ((ha.1 m).coe_nnreal_real).sub ((hc.1 m).coe_nnreal_real)
  have hDenominatorCondition : ∀ μ, 0 ≤ d μ := fun μ => sub_nonneg.2 (by exact_mod_cast hca μ)
  have hChosenWitnessMem : ∀ μ, d μ ≤ B := fun μ => by
    have h1 : (a m μ : ℝ) ≤ B := by exact_mod_cast hB m μ
    have h2 : (0 : ℝ) ≤ c m μ := (c m μ).2
    simp only [differenceWeightDef]; linarith
  set f : ℝ → ℝ := fun μ => (ShuktaAnalysis.restrictToDigitInterval p (scaledDiagonalScore N ((fun _ => a) - fun _ => c) m) μ : ℝ) *
    (ShuktaAnalysis.restrictToDigitInterval p (fun μ => min t μ.toNNReal) μ : ℝ) with hPrincipalWeightDef
  set q : ℝ → ℝ := fun μ => (ShuktaAnalysis.restrictToDigitInterval p (fun μ => a m μ - c m μ) μ : ℝ) *
    (ShuktaAnalysis.restrictToDigitInterval p (fun μ => min t μ.toNNReal) μ : ℝ) with hTargetQDef
  set g : ℝ → ℝ := (Set.Icc 0 exclSet ∩ Set.Ioo 1 (p : ℝ)).indicator (fun μ => 2 * (t : ℝ) * μ) with hProfileDef
  have hpf : digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (scaledDiagonalScore N ((fun _ => a) - fun _ => c) m)) (ShuktaAnalysis.restrictToDigitInterval p fun μ => min t μ.toNNReal) =
      ∫ μ, f μ ∂logDigitMeasure p := by simp only [digitWeightPairing, hPrincipalWeightDef]
  have hpq : digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p fun μ => a m μ - c m μ) (ShuktaAnalysis.restrictToDigitInterval p fun μ => min t μ.toNNReal) =
      ∫ μ, q μ ∂logDigitMeasure p := by simp only [digitWeightPairing, hTargetQDef]
  have profile_gap_bounds : ∀ μ, (scaledDiagonalScore N ((fun _ => a) - fun _ => c) m μ : ℝ) =
      max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 := fun μ => by
    rw [FourierKernelPairing.const_excess_gap_eq_max, NNReal.coe_sub (hca μ)]
  have hfr : ∀ μ, f μ = (Set.Ioo 1 (p : ℝ)).indicator
      (fun μ => max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min (t : ℝ) μ) μ := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ' : μ ∈ openDigitInterval p := hDigitIntervalMeasurable ▸ hμ
      have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      simp only [hPrincipalWeightDef, ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_mem hμ', Set.indicator_of_mem hμ, NNReal.coe_min,
        Real.coe_toNNReal _ hμ0.le]
      rw [profile_gap_bounds μ]
    · have hμ' : μ ∉ openDigitInterval p := hDigitIntervalMeasurable ▸ hμ
      simp only [hPrincipalWeightDef, ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_notMem hμ', Set.indicator_of_notMem hμ, NNReal.coe_zero,
        zero_mul]
  have hqr : ∀ μ, q μ = (Set.Ioo 1 (p : ℝ)).indicator (fun μ => d μ * min (t : ℝ) μ) μ := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ' : μ ∈ openDigitInterval p := hDigitIntervalMeasurable ▸ hμ
      have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      simp only [hTargetQDef, differenceWeightDef, ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_mem hμ', Set.indicator_of_mem hμ, NNReal.coe_min,
        Real.coe_toNNReal _ hμ0.le, NNReal.coe_sub (hca μ)]
    · have hμ' : μ ∉ openDigitInterval p := hDigitIntervalMeasurable ▸ hμ
      simp only [hTargetQDef, ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_notMem hμ', Set.indicator_of_notMem hμ, NNReal.coe_zero,
        zero_mul]
  have hfg : ∀ μ, k * q μ - g μ ≤ f μ := by
    intro μ
    rw [hfr μ, hqr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ]
      have hmt : min (t : ℝ) μ ≤ t := min_le_left _ _
      have hm0 : 0 ≤ min (t : ℝ) μ := le_min hPositiveOrNonneg hμ0.le
      have hg0 : 0 ≤ g μ := by
        simp only [hProfileDef]
        exact Set.indicator_nonneg (fun x hx => mul_nonneg (mul_nonneg (by norm_num) hPositiveOrNonneg)
          (by linarith [hx.2.1])) μ
      by_cases h0 : d μ = 0
      · have h1 := mul_nonneg (le_max_right (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0) hm0
        have h2 : k * (d μ * min (t : ℝ) μ) = 0 := by rw [h0]; ring
        linarith
      · obtain ⟨⟨hMuEndpointComparison, hμB⟩, h2, h3⟩ := hd μ h0
        change 2 * μ / k ≤ d μ at h2
        change d μ ≤ μ at h3
        have hRankOrCardComparison : 2 * μ ≤ k * d μ := by
          rw [div_le_iff₀ hCardSignBound] at h2; linarith
        rw [min_eq_left h3, max_eq_left (by linarith)]
        have hVectorImage : g μ = 2 * t * μ := by
          simp only [hProfileDef]; exact Set.indicator_of_mem
            (show μ ∈ Set.Icc 0 exclSet ∩ Set.Ioo 1 (p : ℝ) from ⟨⟨hMuEndpointComparison, hμB⟩, hμ⟩) _
        rw [hVectorImage]
        nlinarith [mul_le_mul_of_nonneg_left hmt hμ0.le]
    · rw [Set.indicator_of_notMem hμ, Set.indicator_of_notMem hμ]
      have hg : g μ = 0 := by
        simp only [hProfileDef]; exact Set.indicator_of_notMem (fun hm => hμ hm.2) _
      rw [hg]; simp
  have hMinimizerCondition : Measurable fun μ : ℝ => min (t : ℝ) μ := measurable_const.min measurable_id
  have hfi : Integrable f (logDigitMeasure p) := by
    have hmeas : Measurable fun μ => (Set.Ioo 1 (p : ℝ)).indicator
        (fun μ => max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min (t : ℝ) μ) μ := by
      refine Measurable.indicator ?_ measurableSet_Ioo
      refine Measurable.mul ?_ hMinimizerCondition
      exact ((measurable_const.mul ((measurable_const.mul (hdm.min measurable_id)).sub hdm)).sub
        (measurable_const.mul measurable_id)).max measurable_const
    refine Integrable.of_bound
      (hmeas.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun μ => (hfr μ).symm))
      (k * B * t) (Filter.Eventually.of_forall fun μ => ?_)
    rw [hfr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      rw [Set.indicator_of_mem hμ, Real.norm_eq_abs]
      have h0 : 0 ≤ max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 := le_max_right _ _
      have hm0 : 0 ≤ min (t : ℝ) μ := le_min hPositiveOrNonneg hμ0.le
      rw [abs_of_nonneg (mul_nonneg h0 hm0)]
      have h1 : max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 ≤ k * B := by
        refine max_le ?_ (by positivity)
        have h2 : 2 * min (d μ) μ - d μ ≤ B := by
          have := hChosenWitnessMem μ; have : min (d μ) μ ≤ d μ := min_le_left _ _
          linarith
        have := mul_le_mul_of_nonneg_left h2 hIndexPos
        linarith
      exact mul_le_mul h1 (min_le_left _ _) hm0 (by positivity)
    · rw [Set.indicator_of_notMem hμ, norm_zero]; positivity
  have hTargetQCond : Integrable q (logDigitMeasure p) := by
    refine Integrable.of_bound ((((hdm.mul hMinimizerCondition).indicator measurableSet_Ioo).aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun μ => (hqr μ).symm)) (B * t) (Filter.Eventually.of_forall fun μ => ?_)
    rw [hqr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      have hm0 : 0 ≤ min (t : ℝ) μ := le_min hPositiveOrNonneg hμ0.le
      rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hDenominatorCondition μ) hm0)]
      exact mul_le_mul (hChosenWitnessMem μ) (min_le_left _ _) hm0 hB0
    · rw [Set.indicator_of_notMem hμ, norm_zero]; positivity
  have hgi : Integrable g (logDigitMeasure p) := by
    refine Integrable.of_bound ((measurable_const.mul measurable_id).indicator
      (measurableSet_Icc.inter measurableSet_Ioo)).aestronglyMeasurable (2 * t * exclSet)
      (Filter.Eventually.of_forall fun μ => ?_)
    simp only [hProfileDef]
    by_cases hμ : μ ∈ Set.Icc 0 exclSet ∩ Set.Ioo 1 (p : ℝ)
    · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hμ.1.1])]
      nlinarith [hμ.1.2, hμ.1.1]
    · rw [Set.indicator_of_notMem hμ, norm_zero]; positivity
  have hg2 : ∫ μ, g μ ∂logDigitMeasure p ≤ 2 * t * exclSet := by
    have hWindowWeightZeroOutside : ∀ μ, g μ ≠ 0 → 1 < μ ∧ μ < p := fun μ hSideCondition => by
      by_contra hc'
      exact hSideCondition (by
        simp only [hProfileDef]
        exact Set.indicator_of_notMem
          (show μ ∉ Set.Icc 0 exclSet ∩ Set.Ioo 1 (p : ℝ) from fun hm => hc' hm.2) _)
    rw [integral_logDigitMeasure_eq_div hWindowWeightZeroOutside]
    have : ∫ μ in Set.Ioi (0 : ℝ), g μ / μ =
        ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc 0 exclSet ∩ Set.Ioo 1 (p : ℝ)).indicator (fun _ => 2 * (t : ℝ)) μ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (0 : ℝ) < μ := hμ
      simp only [hProfileDef]
      by_cases hm : μ ∈ Set.Icc 0 exclSet ∩ Set.Ioo 1 (p : ℝ)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        field_simp
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_div]
    rw [this, setIntegral_indicator (measurableSet_Icc.inter measurableSet_Ioo), setIntegral_const,
      smul_eq_mul]
    have hsub : Set.Ioi (0 : ℝ) ∩ (Set.Icc 0 exclSet ∩ Set.Ioo 1 (p : ℝ)) ⊆ Set.Icc 0 exclSet := fun x hx => hx.2.1
    have hmono : volume.real (Set.Ioi (0 : ℝ) ∩ (Set.Icc 0 exclSet ∩ Set.Ioo 1 (p : ℝ))) ≤ exclSet - 0 := by
      calc _ ≤ volume.real (Set.Icc 0 exclSet) := measureReal_mono hsub measure_Icc_lt_top.ne
        _ = exclSet - 0 := Real.volume_real_Icc_of_le hTermLowerNonneg
    have hnn : 0 ≤ volume.real (Set.Ioi (0 : ℝ) ∩ (Set.Icc 0 exclSet ∩ Set.Ioo 1 (p : ℝ))) := measureReal_nonneg
    nlinarith
  have hmono : ∫ μ, (k * q μ - g μ) ∂logDigitMeasure p ≤ ∫ μ, f μ ∂logDigitMeasure p :=
    integral_mono ((hTargetQCond.const_mul k).sub hgi) hfi fun μ => hfg μ
  rw [integral_sub (hTargetQCond.const_mul k) hgi, integral_const_mul] at hmono
  rw [hpf, hpq]
  linarith

end ShuktaAnalysis.Field.ExcessGapPairing

namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone PolynomialFiltrations ShuktaAnalysis.Cone

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {T exclSet : ℝ}

/-- Lower-bounds the combined lower-profile and excess-gap pairing sum by the cardinality times the single-profile functional. -/
theorem const_profile_pairing_sum_lower_bound (hW : HasExplicitDigitIntervalCriteria) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) {a c : ℕ → ℝ → ℝ≥0}
    (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hProfileUpperBound : ∀ m μ, (a m μ : ℝ) ≤ exclSet)
    (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card)
    (profile_gap_bounds : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      μ ≤ exclSet ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ exclSet) :
    N.card * (t * totalValuation p n c + ∑ m ∈ Finset.range n,
        digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p fun μ => a m μ - c m μ) (ShuktaAnalysis.restrictToDigitInterval p fun μ => min t μ.toNNReal)) - 50 * exclSet ^ 2 * T ^ 2 ≤
      t * totalValuation p n (lowerFourierDigitProfile N (fun _ => a) fun _ => c) +
        ∑ m ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (scaledDiagonalScore N ((fun _ => a) - fun _ => c) m))
          (ShuktaAnalysis.restrictToDigitInterval p fun μ => min t μ.toNNReal) -
        3 * t * excessGapTotalValuation p n N (fun _ => a) (fun _ => c) / (N.card - 2) := by
  have three_le_node_count : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  set k : ℝ := (N.card : ℝ) with hkDef
  have hca : ∀ m μ, c m μ ≤ a m μ := fun m μ => (hint m μ).1
  have hTermLowerNonneg : 0 ≤ exclSet := le_trans (a 0 0).2 (hProfileUpperBound 0 0)
  have hPositiveOrNonneg : (0 : ℝ) ≤ t := t.2
  have hd : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (0 ≤ μ ∧ μ ≤ exclSet) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ := by
    intro m μ h0
    obtain ⟨h1, h2, h3⟩ := profile_gap_bounds m μ h0
    have h4 : (0 : ℝ) ≤ (a m μ : ℝ) - c m μ := sub_nonneg.2 (by exact_mod_cast hca m μ)
    exact ⟨⟨le_trans h4 h3, h1⟩, h2, h3⟩
  have hC : k * totalValuation p n c ≤ totalValuation p n (lowerFourierDigitProfile N (fun _ => a) fun _ => c) := by
    refine FourierKernelPairing.card_mul_totalValuation_le_lower N hW ha hc (fun i μ _ => hint i μ) hk fun m μ _ => ?_
    by_cases h0 : (a m μ : ℝ) - c m μ = 0
    · left; exact_mod_cast (sub_eq_zero.1 h0)
    · right; exact (profile_gap_bounds m μ h0).2
  have hTotalValuationComparison : (t : ℝ) * (k * totalValuation p n c) ≤ t * totalValuation p n (lowerFourierDigitProfile N (fun _ => a) fun _ => c) :=
    mul_le_mul_of_nonneg_left hC hPositiveOrNonneg
  have hP : k * ∑ m ∈ Finset.range n,
        digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p fun μ => a m μ - c m μ) (ShuktaAnalysis.restrictToDigitInterval p fun μ => min t μ.toNNReal) - 2 * n * t * exclSet ≤
      ∑ m ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (scaledDiagonalScore N ((fun _ => a) - fun _ => c) m))
        (ShuktaAnalysis.restrictToDigitInterval p fun μ => min t μ.toNNReal) := by
    have h1 : ∀ m ∈ Finset.range n,
        k * digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p fun μ => a m μ - c m μ) (ShuktaAnalysis.restrictToDigitInterval p fun μ => min t μ.toNNReal) - 2 * t * exclSet ≤
          digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (scaledDiagonalScore N ((fun _ => a) - fun _ => c) m)) (ShuktaAnalysis.restrictToDigitInterval p fun μ => min t μ.toNNReal) :=
      fun m _ => ExcessGapPairing.card_mul_gap_min_pairing_sub_le N hW ha hc m (hca m) hk hTermLowerNonneg t (hd m)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    linarith
  have hPrimeLogLowerBound : (1 : ℝ) / 2 ≤ Real.log p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have := Real.log_le_log (by norm_num) hp2
    linarith [Real.log_two_gt_d9]
  have hCardNatPos : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hTimeIndexBound : (n : ℝ) ≤ 2 * T := by nlinarith
  have hG : excessGapTotalValuation p n N (fun _ => a) (fun _ => c) ≤ k * exclSet * T := by
    have h1 : ∀ m ∈ Finset.range n, digitWeightMass p (ShuktaAnalysis.restrictToDigitInterval p (scaledDiagonalScore N ((fun _ => a) - fun _ => c) m)) ≤
        k * exclSet * Real.log p :=
      fun m _ => FourierKernelPairing.const_excess_gap_integral_le N hW m (hca m) hk (hd m) (fun μ => hProfileUpperBound m μ)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have h3 : (n : ℝ) * (k * exclSet * Real.log p) ≤ k * exclSet * T := by
      have : 0 ≤ k * exclSet := by positivity
      nlinarith
    simp only [excessGapTotalValuation]
    linarith
  have hG' : 3 * t * excessGapTotalValuation p n N (fun _ => a) (fun _ => c) / (k - 2) ≤ 9 * exclSet ^ 2 * T := by
    have hCastUpper : 0 < k - 2 := by linarith
    rw [div_le_iff₀ hCastUpper]
    have h1 : 3 * (t : ℝ) * excessGapTotalValuation p n N (fun _ => a) (fun _ => c) ≤ 3 * t * (k * exclSet * T) :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    have h2 : (t : ℝ) * exclSet ≤ exclSet ^ 2 := by nlinarith
    have hTargetNonzero : 0 ≤ T := by linarith
    have h3 : 3 * (t : ℝ) * (k * exclSet * T) ≤ 9 * exclSet ^ 2 * T * (k - 2) := by
      have : 3 * (t : ℝ) * (k * exclSet * T) = 3 * k * T * (t * exclSet) := by ring
      rw [this]
      have h4 : 3 * k * T * ((t : ℝ) * exclSet) ≤ 3 * k * T * exclSet ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 : 3 * k * T * exclSet ^ 2 ≤ 9 * exclSet ^ 2 * T * (k - 2) := by
        have : 0 ≤ exclSet ^ 2 * T := by positivity
        nlinarith
      linarith
    linarith
  have hnB : 2 * n * t * exclSet ≤ 4 * exclSet ^ 2 * T := by
    have h1 : (t : ℝ) * exclSet ≤ exclSet ^ 2 := by nlinarith
    have h2 : 2 * (n : ℝ) * ((t : ℝ) * exclSet) ≤ 2 * n * exclSet ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 2 * (n : ℝ) * exclSet ^ 2 ≤ 2 * (2 * T) * exclSet ^ 2 := by
      have : 0 ≤ exclSet ^ 2 := by positivity
      nlinarith
    nlinarith
  have hCorrespondenceTransfer : 13 * exclSet ^ 2 * T ≤ 50 * exclSet ^ 2 * T ^ 2 := by
    have : 0 ≤ exclSet ^ 2 := by positivity
    have : T ≤ T ^ 2 := by nlinarith
    nlinarith
  linarith

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone PolynomialFiltrations ShuktaAnalysis.Cone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D)
  {n : ℕ} {T exclSet : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

open Classical in
/-- Lower-bounds the prime-fiber sheared convolution norm after inserting a partition filtration via the simplified profile functional. -/
theorem prime_fiber_shear_insert_pairing_ge (hW : HasExplicitDigitIntervalCriteria) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (profile_le_max_bound : ∀ α m μ, (b α m μ : ℝ) ≤ exclSet)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (hInftyNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (profile_gap_bounds : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ exclSet ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    {τ : ℝ} (hτ : 0 ≤ τ) (hSmallProbParam : 8 * Fintype.card I * τ ≤ 1 / 2)
    (E : I → DigitSampleSpace → ZMod (p ^ n)) (hE : IsLocallyUniform fun ω α => E α ω) (s : Option ℤ) (hs : optionIntToProjectivePoint p s ∉ N)
    {Θ : Type} [Fintype Θ] (Z : DigitSampleSpace → Θ) (integerNodeProjectiveConv : IsLocallyUniform Z) (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T))
    (A : Finset I) (hAuxiliaryWitnessSpec : i ∉ A) (hjNotMemActive : j ∉ A) (idxType : Θ → ZMod (p ^ n)) (κ : I → Θ → ZMod (p ^ n))
    (hL : uniformEventProb (fun ω => optionShearLinearComb E i j s ω ≠ idxType (Z ω)) ≤ τ)
    (hA : ∀ α ∈ A, uniformEventProb (fun ω => E α ω ≠ κ α (Z ω)) ≤ τ) (t : ℝ≥0) (ht : (t : ℝ) ≤ exclSet) :
    let x := shearedDigitFiltration S n b E i j
    ∀ r, radialNorm (realPlaceFourierKernel p N (extendFamilyToOnePoint x) r) ^ 2 + 2 * N.card * localPairingTarget p n b i j A t -
        projectiveFanoErrorTerm exclSet T τ (Fintype.card I) N.card ≤
      radialNorm (realPlaceFourierKernel p (insert (optionIntToProjectivePoint p s) N) (Function.update (extendFamilyToOnePoint x) (optionIntToProjectivePoint p s) (t • kernelPartitionFiltration W Z)) r) ^ 2 := by
  dsimp only
  intro r
  obtain ⟨E'', L, L', Δ, Z', hU, hF, hFamilyCompatibility, hSubcoordFixed, h1, h2⟩ :=
    shear_insert_norm_sq_ge_of_approx S b N hW hT hn hij hcard hb profile_le_max_bound hsupp hint hInftyNotMemN hk profile_gap_bounds hτ hSmallProbParam E hE s hs Z integerNodeProjectiveConv hΘ A
      hAuxiliaryWitnessSpec hjNotMemActive idxType κ hL hA t ht
  have hint' : ∀ m, ∀ μ ∈ openDigitInterval p, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ := fun m μ _ => hint m μ
  have hd : ∀ m, ∀ μ ∈ openDigitInterval p, b i m μ = b j m μ ∨
      (2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b i m μ : ℝ) - b j m μ = 0
    · left
      exact NNReal.coe_injective (sub_eq_zero.mp h0)
    · right
      exact ⟨(profile_gap_bounds m μ h0).2.1, (profile_gap_bounds m μ h0).2.2⟩
  have hex := shear_family_fourier_insert_pairing_ge S i j b N hW hij hb hint' hd hInftyNotMemN hk E'' hU hs hF hFamilyCompatibility A hAuxiliaryWitnessSpec hjNotMemActive hSubcoordFixed t r
  have hnum := const_profile_pairing_sum_lower_bound hW hT hn (hb i) (hb j) (fun m μ => profile_le_max_bound i m μ) (hsupp i) hint N hk profile_gap_bounds t ht
  simp only [FourierKernelPairing.radialNorm_fourierKernel_eq_lift] at hex ⊢
  have hφ : 0 ≤ fanoBound (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2) := by
    unfold fanoBound
    exact Real.sqrt_nonneg _
  have hK : 1 ≤ 1 + (N.card : ℝ) ^ 2 * fanoBound (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2) := by
    have := mul_nonneg (sq_nonneg (N.card : ℝ)) hφ
    linarith
  have hPolynomialOverheadBound : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
  have hB : 0 ≤ exclSet ^ 2 := sq_nonneg _
  have h4 : exclSet ^ 2 * T ^ 2 ≤ exclSet ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left hPolynomialOverheadBound hB
  have h5 : exclSet ^ 2 * T ^ 4 ≤ exclSet ^ 2 * T ^ 4 *
      (1 + (N.card : ℝ) ^ 2 * fanoBound (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2)) :=
    le_mul_of_one_le_right (by positivity) hK
  have hExcessErrorZero : 2 * (10 ^ 3 * exclSet ^ 2 * T ^ 4 *
      (1 + (N.card : ℝ) ^ 2 * fanoBound (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2))) + 100 * exclSet ^ 2 * T ^ 2 ≤
      projectiveFanoErrorTerm exclSet T τ (Fintype.card I) N.card := by
    unfold projectiveFanoErrorTerm
    nlinarith
  unfold localPairingTarget
  linear_combination h1 + hex + h2 + 2 * hnum + hExcessErrorZero

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D)
  {n : ℕ} {T exclSet lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

/-- Bounds the distance between the infinity Fourier kernel of a sheared Option-indexed family and the scaled swapped filtration. -/
theorem dist_fourier_infty_swap_option_le (hW : HasExplicitDigitIntervalCriteria) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (profile_le_max_bound : ∀ α m μ, (b α m μ : ℝ) ≤ exclSet)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (hInftyNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (profile_gap_bounds : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ exclSet)
    (E : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → ZMod (p ^ n)) (hE : IsLocallyUniform fun ω α => E α ω) :
    dist (realPlaceFourierKernel p N (extendFamilyToOnePoint (shearedDigitFiltration S n b E none (some (.inr j)))) OnePoint.infty)
      ((N.card : ℝ≥0) • Cone.assembleDigitBox S n b fun ω α => E (Equiv.swap none (some (.inr j)) α) ω) ≤ 2 * exclSet * T := by
  have hSideCondition : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := by simp
  have hxs : ∀ s : ℤ, shearedDigitFiltration S n b E none (some (.inr j)) s = Cone.assembleDigitBox S n b (fun ω =>
      Function.update (fun α => E α ω) none (E none ω + (s : ZMod (p ^ n)) * E (some (.inr j)) ω)) := by
    intro s
    unfold shearedDigitFiltration shearResidueTuple
    congr 1
    funext ω α
    by_cases h : α = none
    · subst h; simp
    · simp [Function.update_of_ne h]
  have hac : ∀ i, ∀ μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval p, b (some (.inr j)) i μ ≤ b none i μ ∧
      b none (i + 1) μ ≤ b (some (.inr j)) i μ := fun i μ _ => hint i μ
  have hd : ∀ m, ∀ μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval p, b none m μ = b (some (.inr j)) m μ ∨
      (2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
    · exact Or.inl (NNReal.coe_injective (sub_eq_zero.1 h0))
    · exact Or.inr (profile_gap_bounds m μ h0).2
  have hMemNeInfty : ∀ v ∈ N, v ≠ OnePoint.infty := fun v statusFlagWeight h => hInftyNotMemN (h ▸ statusFlagWeight)
  have integerNodeProjectiveConv : Indep (fun ω α => E α ω) (fun _ : DigitSampleSpace => ()) := Shukta.DigitFiltrations.DigitProbability.indep_const_of_local hE.1
  have hy : ∀ v ∈ N, IsFixedOverVariable (fun _ : DigitSampleSpace => ()) ((fun _ : OnePoint (ZMod p) => (0 : W.M.F)) v) :=
    fun _ _ => Shukta.DigitFiltrations.ShiftedLatticeFiltration.zero_fixed_by_stabilizer _
  have hL : ∀ r, realPlaceFourierKernel p N (extendFamilyToOnePoint (shearedDigitFiltration S n b E none (some (.inr j)))) r =
      realPlaceFourierKernel p N (fun v => Cone.assembleDigitBox S n b (fun ω => Function.update
        (fun α => E α ω) none (projectiveLinearDigit (fun ω' => E none ω') (fun ω' => E (some (.inr j)) ω') v ω)) ⊞₂
          (fun _ : OnePoint (ZMod p) => (0 : W.M.F)) v) r := by
    intro r
    refine Shukta.DigitFiltrations.ProjectiveDigit.fiber_congr_on_finset N r fun v statusFlagWeight => ?_
    induction v using OnePoint.rec with
    | infty => exact absurd statusFlagWeight hInftyNotMemN
    | coe w =>
      rw [Shukta.MetricCone.box_zero_right]
      show shearedDigitFiltration S n b E none (some (.inr j)) (w.val : ℤ) = _
      rw [hxs]
      simp only [Int.cast_natCast]
      rfl
  set t := Cone.uniformDigitTransfer N.card (b none) (b (some (.inr j))) with ht
  set A' := Function.update (Function.update b none (b none - t)) (some (.inr j)) (b (some (.inr j)) + t)
    with hA'
  have hFiberCardOrComparison : realPlaceFourierKernel p N (extendFamilyToOnePoint (shearedDigitFiltration S n b E none (some (.inr j)))) OnePoint.infty =
      (N.card : ℝ≥0) • Cone.assembleDigitBox S n A' (fun ω α => E (Equiv.swap none (some (.inr j)) α) ω) := by
    rw [hL]
    refine (Cone.InftyFourierShear.fourier_kernel_shear_at_infty S hW hb hSideCondition hac hk hd hMemNeInfty hE integerNodeProjectiveConv hy).trans ?_
    rw [Shukta.DigitFiltrations.ProjectiveDigit.fiber_zero_family, Shukta.MetricCone.box_zero_right]
  have hA : ∀ β, IsBoundedDecreasingDigitProfile n (A' β) := rebalanced_profile_family_is_bounded hW hb hSideCondition hk hsupp hac hd
  have hU : IsLocallyUniform fun ω α => E (Equiv.swap none (some (.inr j)) α) ω :=
    Cone.InftyFourierShear.uniform_comp_swap hE _ _
  have key := Cone.dist_sq_digit_box_eq_sum S hA hb hU
  have hSubgradBound := rebalanced_profile_family_l2_le hW hT hn hb hSideCondition hk hhi hac profile_gap_bounds hlo hlh
  rw [hFiberCardOrComparison, Shukta.MetricCone.dist_scale_cone_points, NNReal.coe_natCast]
  have hX := dist_nonneg (x := Cone.assembleDigitBox S n A' (fun ω α => E (Equiv.swap none (some (.inr j)) α) ω))
    (y := Cone.assembleDigitBox S n b (fun ω α => E (Equiv.swap none (some (.inr j)) α) ω))
  rw [← key, Real.sqrt_sq hX] at hSubgradBound
  exact hSubgradBound

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal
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
    · simp
    · simp [hx1, hx2]
    · simp [Ne.symm hij]
  right_inv := by
    intro x
    by_cases h : x = i
    · subst h; simp
    · by_cases h' : x = j
      · subst h'; simp [h]
      · simp [h, h']

theorem uniform_family_comp_equiv {κ I Γ : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] [Fintype Γ] (f : κ ≃ I) {E : I → DigitSampleSpace → Γ}
    (hE : IsLocallyUniform fun ω α => E α ω) : IsLocallyUniform fun ω α => E (f α) ω := by
  let g : (I → Γ) ≃ (κ → Γ) :=
    { toFun := fun h α => h (f α)
      invFun := fun h k => h (f.symm k)
      left_inv := fun h => by funext k; simp
      right_inv := fun h => by funext α; simp }
  exact DigitProbabilityLemmas.locally_uniform_comp_equiv hE g

theorem shear_coord_eq_update {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → DigitSampleSpace → ZMod m) (i j : σ) (c : ZMod m)
    (k : σ) (ω : DigitSampleSpace) :
    shearResidueTuple E i j c k ω = Function.update (fun α => E α ω) i (E i ω + c * E j ω) k := by
  by_cases h : k = i
  · subst h; simp [shearResidueTuple]
  · simp [shearResidueTuple, Function.update_of_ne h]

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D)
  {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) {i j : I}

theorem shear_family_comp_reindex (hij : i ≠ j) (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (E : I → DigitSampleSpace → ZMod (p ^ n))
    (hE : IsLocallyUniform fun ω α => E α ω) :
    shearedDigitFiltration S n (fun α => b (reindexCoordinates hij α)) (fun α => E (reindexCoordinates hij α)) none (some (.inr ())) =
      shearedDigitFiltration S n b E i j := by
  funext s
  unfold shearedDigitFiltration
  have hU : IsLocallyUniform fun ω k => shearResidueTuple E i j (s : ZMod (p ^ n)) k ω := by
    have h := Shukta.DigitFiltrations.WeightedDigitAssembly.uniform_of_fiberwise_coordinate_update hE hij 1 (s : ZMod (p ^ n))
    convert h using 2 with ω
    funext α
    rw [shear_coord_eq_update]
    by_cases h' : α = i
    · subst h'; simp
    · simp [Function.update_of_ne h']
  rw [← Cone.multi_filtration_reindex_equiv S (reindexCoordinates hij) hb hU]
  congr 1
  funext ω α
  rw [shear_coord_eq_update, shear_coord_eq_update]
  rcases α with _ | (⟨x, hx1, hx2⟩ | ⟨⟩)
  · simp [reindexCoordinates]
  · simp [reindexCoordinates, hx1]
  · simp [reindexCoordinates, Ne.symm hij]

theorem reindex_comp_swap_option (hij : i ≠ j) (α : Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit)) :
    reindexCoordinates hij (Equiv.swap none (some (.inr ())) α) = Equiv.swap i j (reindexCoordinates hij α) := by
  rcases α with _ | (⟨x, hx1, hx2⟩ | ⟨⟩)
  · simp [reindexCoordinates]
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    exact (Equiv.swap_apply_of_ne_of_ne hx1 hx2).symm
  · simp [reindexCoordinates]

theorem gap_support_lower_bound_min_one {exclSet : ℝ} {k : ℕ} (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (profile_gap_bounds : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ exclSet ∧ 2 * μ / k ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ) :
    ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      (min 1 exclSet ≤ μ ∧ μ ≤ exclSet) ∧ 2 * μ / k ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ := by
  intro m μ h
  obtain ⟨h1, h2, h3⟩ := profile_gap_bounds m μ h
  refine ⟨⟨?_, h1⟩, h2, h3⟩
  by_cases hGradedIndep : b i m μ = 0
  · have hj0 : b j m μ ≠ 0 := by
      intro hj0
      apply h
      simp [hGradedIndep, hj0]
    exact (min_le_left _ _).trans (hsupp j m μ hj0).1.le
  · exact (min_le_left _ _).trans (hsupp i m μ hGradedIndep).1.le

end ReindexShearPair

/-- Proves norm and approximation estimates for the Fourier kernel of a sheared multi-coordinate digit filtration. -/
theorem shear_family_fourier_norm_bounds (hW : HasExplicitDigitIntervalCriteria) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (profile_le_max_bound : ∀ α m μ, (b α m μ : ℝ) ≤ exclSet)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (hInftyNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (profile_gap_bounds : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ exclSet ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    (hTermLowerNonneg : 0 < exclSet) (E : I → DigitSampleSpace → ZMod (p ^ n)) (hE : IsLocallyUniform fun ω α => E α ω) :
    let x := shearedDigitFiltration S n b E i j
    (∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') ∧ (∀ s : ℤ, radialNorm (x s) ^ 2 = sumConeSelfPairing p n b) ∧
    (∀ r, (N.card : ℝ) ^ 2 * sumConeSelfPairing p n b - 2 * N.card * restrictedProfileDiffSum p n (b i) (b j) ≤
      radialNorm (realPlaceFourierKernel p N (extendFamilyToOnePoint x) r) ^ 2) ∧
    ∀ s : ℤ, dist (realPlaceFourierKernel p N (extendFamilyToOnePoint x) ((s : ZMod p) : OnePoint (ZMod p))) ((N.card : ℝ≥0) • x s) ≤
      2 * exclSet * T := by
  have hCardinalityLowerBoundOrEq : (Fintype.card (Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit)) : ℝ) ≤ T := by
    rw [Fintype.card_congr (ReindexShearPair.reindexCoordinates hij)]; exact hcard
  have h := sheared_family_fourierKernel_estimate S (σ₀ := {x : I // x ≠ i ∧ x ≠ j}) (σ₁ := Unit) (lo := min 1 exclSet) (hi := exclSet) ()
    (fun α => b (ReindexShearPair.reindexCoordinates hij α)) N hW hT hn hCardinalityLowerBoundOrEq (fun α => hb _) (fun α => profile_le_max_bound _) (fun α => hsupp _)
    hint hInftyNotMemN hk (ReindexShearPair.gap_support_lower_bound_min_one b hsupp profile_gap_bounds) (lt_min one_pos hTermLowerNonneg) (min_le_right _ _) le_rfl
    (fun α => E (ReindexShearPair.reindexCoordinates hij α)) (ReindexShearPair.uniform_family_comp_equiv _ hE)
  have hnorm : sumConeSelfPairing p n (fun α => b (ReindexShearPair.reindexCoordinates hij α)) = sumConeSelfPairing p n b := by
    unfold sumConeSelfPairing
    exact Fintype.sum_equiv (ReindexShearPair.reindexCoordinates hij) _ _ fun _ => rfl
  dsimp only at h ⊢
  rw [ReindexShearPair.shear_family_comp_reindex S b hij hb E hE, hnorm] at h
  exact h

/-- Bounds the distance between the Fourier kernel at infinity of a sheared family and the scaled swapped filtration. -/
theorem dist_fourier_infty_swap_le (hW : HasExplicitDigitIntervalCriteria) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (profile_le_max_bound : ∀ α m μ, (b α m μ : ℝ) ≤ exclSet)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (hInftyNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (profile_gap_bounds : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ exclSet ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    (hTermLowerNonneg : 0 < exclSet) (E : I → DigitSampleSpace → ZMod (p ^ n)) (hE : IsLocallyUniform fun ω α => E α ω) :
    dist (realPlaceFourierKernel p N (extendFamilyToOnePoint (shearedDigitFiltration S n b E i j)) OnePoint.infty)
      ((N.card : ℝ≥0) • Cone.assembleDigitBox S n b fun ω α => E (Equiv.swap i j α) ω) ≤ 2 * exclSet * T := by
  have hCardinalityLowerBoundOrEq : (Fintype.card (Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit)) : ℝ) ≤ T := by
    rw [Fintype.card_congr (ReindexShearPair.reindexCoordinates hij)]; exact hcard
  have h := dist_fourier_infty_swap_option_le S (σ₀ := {x : I // x ≠ i ∧ x ≠ j}) (σ₁ := Unit) (lo := min 1 exclSet) (hi := exclSet) ()
    (fun α => b (ReindexShearPair.reindexCoordinates hij α)) N hW hT hn hCardinalityLowerBoundOrEq (fun α => hb _) (fun α => profile_le_max_bound _) (fun α => hsupp _)
    hint hInftyNotMemN hk (ReindexShearPair.gap_support_lower_bound_min_one b hsupp profile_gap_bounds) (lt_min one_pos hTermLowerNonneg) (min_le_right _ _) le_rfl
    (fun α => E (ReindexShearPair.reindexCoordinates hij α)) (ReindexShearPair.uniform_family_comp_equiv _ hE)
  have hNormSqLePairing : (Cone.assembleDigitBox S n (fun α => b (ReindexShearPair.reindexCoordinates hij α)) fun ω α =>
      E (ReindexShearPair.reindexCoordinates hij (Equiv.swap none (some (.inr ())) α)) ω) =
      Cone.assembleDigitBox S n b fun ω α => E (Equiv.swap i j α) ω := by
    rw [← Cone.multi_filtration_reindex_equiv S (ReindexShearPair.reindexCoordinates hij) hb
      (ReindexShearPair.uniform_family_comp_equiv (Equiv.swap i j) hE)]
    congr 1
    funext ω α
    rw [ReindexShearPair.reindex_comp_swap_option]
  rw [ReindexShearPair.shear_family_comp_reindex S b hij hb E hE, hNormSqLePairing] at h
  exact h

end ShuktaAnalysis.Field
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FinitePointPairing
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IntNodeLift

theorem nodeMatrix_intCast_entry_bound (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, upperUnipotentShearMatrix ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [upperUnipotentShearMatrix], by omega⟩
  · exact ⟨-c, by simp [upperUnipotentShearMatrix], by simp⟩
  · exact ⟨0, by simp [upperUnipotentShearMatrix], by omega⟩
  · exact ⟨1, by simp [upperUnipotentShearMatrix], by omega⟩

theorem house_int_cast_eq_natAbs (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

/-- Constructs integral node matrix data from integer node parameters and an existing projective node family. -/
def mkIntegralNodeData (w : ShuktaAnalyticData L) {k : ℕ} (cN : Fin k → ℤ) (D : PolynomialFiltrations.DivisorFiltrationData w.W.M k)
    (hg : ∀ v, D.g v = toF (upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.IsFinitelyGeneratedFiltration (D.z v)) (hk : 1 ≤ k) :
    w.IntegralNumberFieldNodeFamily k where
  toDivisorFiltrationData := D
  integralNodeMatrices v := upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L)
  cast := hg
  one v := by simp [upperUnipotentShearMatrix, Matrix.det_fin_two]
  fin := hfin
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    obtain ⟨x, hx, hxc⟩ := nodeMatrix_intCast_entry_bound (L := L) (cN v) i l
    rw [hx, house_int_cast_eq_natAbs]
    have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
      (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    exact_mod_cast h1

end IntNodeLift

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FinitePointPairing
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.FinitePointPairing
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {n : ℕ} {T exclSet suppCut τ tauCap ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {indexedStep : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → 𝓞 L}
  {cN : Fin k → ℤ} {D : PolynomialFiltrations.DivisorFiltrationData w.W.M k}

open Classical in
theorem prime_fiber_inserted_node_norm_sq_ge (hI : GaloisProjectiveNodeInput w ω n T exclSet suppCut τ tauCap ε e₁ R B j indexedStep b k V cN D) (h3 : 3 * τ ≤ tauCap)
    {P : Nat.Primes} (hSelectedWitnessCondition : P ∈ ω.S) (fiberCoords : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n))
    (hResidueApproxSpecification : w.IsApproximateGaloisResidueFamily P n τ fiberCoords V) (hinj : Function.Injective fun v => (cN v : ZMod (P : ℕ)))
    (hSelectedPrimeReducedNodeDistLe : ∀ v, dist (w.reducedSubspaceHom P (D.z v)) (w.toRationalShuktaData.assembleDigitBox P n b
      (shearResidueTuple fiberCoords (none, indexedStep) (some (.inr j), indexedStep) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (u : 𝓞 L) (hu : ∀ v, w.readIndexedCoordinate P 1 (indexedStep • u - ((cN v : ℤ) : 𝓞 L)) ≠ 0)
    {t : ℝ} (hAlmostEverywhereCondition : 1 ≤ t) (ht : t ≤ exclSet) {Θ : Type} [Fintype Θ] (Z : DigitSampleSpace → Θ) (integerNodeProjectiveConv : IsLocallyUniform Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : uniformEventProb (fun o => κ (Z o) ≠ V none o + u * V (some (.inr j)) o) ≤ tauCap / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (hjNotMemActive : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, IsDeterminedBy (V (some γ)) Z)
    (E₁ : w.IntegralNumberFieldNodeFamily (k + 1)) (hExtMatInit : ∀ v : Fin k, E₁.integralNodeMatrices v.castSucc = upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L))
    (hExtMatLast : E₁.integralNodeMatrices (Fin.last k) = upperUnipotentShearMatrix (indexedStep • u)) (hExtFiltInit : ∀ v : Fin k, E₁.z v.castSucc = D.z v)
    (hy : dist (w.reducedSubspaceHom P (E₁.z (Fin.last k))) (t.toNNReal • kernelPartitionFiltration (w.A.res P) Z) ≤ 3)
    (hUniformPointwiseBound : ∀ hP : P ∈ w.CoordinateSubspace, ∀ nd : Fin (k + 1) → OnePoint (primeFieldAlgClosure P), Function.Injective nd →
      (∀ v, mappedFirstRowForm (w.ι P hP) (E₁.integralNodeMatrices v) (PolynomialFiltrations.toRealCoordinates (nd v)) = 0) → ∀ (z : OnePoint (primeFieldAlgClosure P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.reducedSubspaceHom P (E₁.z v)) → ∀ (s : OnePoint (primeFieldAlgClosure P)) (p : L × L), p ≠ 0 →
        radialNorm (projectiveConv (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ radialNorm ((E₁.h w.W.mass).evaluationFiber p) ^ 2 + 1) :
    2 * k * galoisPairingTarget n b j indexedStep A₀ t - globalProjectiveErrorTerm exclSet T tauCap e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      radialNorm ((E₁.h w.W.mass).evaluationFiber (0, 1)) ^ 2 - radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ^ 2 := by
  let p : ℕ := P
  have : Fact p.Prime := ⟨P.2⟩
  have h7 := ω.seven_le_supported_prime P hSelectedWitnessCondition
  have hP := hI.hω (Finset.mem_coe.2 hSelectedWitnessCondition)
  let S := w.sys P h7
  let i := ((none : Option (σ₀ ⊕ σ₁)), indexedStep)
  let j₁ := (some (Sum.inr j : σ₀ ⊕ σ₁), indexedStep)
  have hk := hI.hk
  have hT := hI.hT
  have hIndexPos : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hWeightNonneg := hI.hτ
  have tau_le_tau_cap := hI.tau_le_tau_cap
  have hM := hI.hundred_le_max_bound
  have hTermLowerNonneg : 0 ≤ exclSet := by linarith
  have hTargetNonzero : 0 ≤ T := by linarith
  have hProjectionConeOrCardBound : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card (α := L ≃ₐ[ℚ] L),
      IsGalois.card_aut_eq_finrank, Module.finrank_eq_card_basis w.b, mul_comm]
    exact_mod_cast hI.hcard
  have hProfileSuppPrime (α m μ) (h : b α m μ ≠ 0) := (hI.hsupp α m μ h).imp_right
    (fun hμ => hμ.trans_le (hI.supp_cut_le_prime P hSelectedWitnessCondition))
  have he₀ := dist_nonneg.trans (hSelectedPrimeReducedNodeDistLe ⟨0, by omega⟩)
  let κ' (γ : σ₀ ⊕ σ₁) := Function.extend Z (V (some γ)) 0
  have hκ' (γ) (hγ : γ ∈ A₀) (o) := (Function.FactorsThrough.extend_apply (hA γ hγ) 0 o).symm
  obtain ⟨s, hs, E', hRotatedCoordsUnif, -, -, hShearedFiltrationEq, hRotatedPivotProb, hOffGalProbLe, hSupportingCondition⟩ :=
    exists_aligned_galois_shear_approx w hP h7 n j indexedStep b hI.heq hI.hb V fiberCoords hResidueApproxSpecification u Z κ (τ' := tauCap / 3) hκ A₀ κ' hκ'
  let K (α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) θ :=
    w.readIndexedCoordinate P n (α.2 • α.1.elim (κ θ) (fun γ => κ' γ θ))
  obtain ⟨averageBoxPrefix, hOneLeSqrtN, hInsertedProbLe⟩ :
      ∃ a : ℤ, (a : ZMod (p ^ 1)) = w.readIndexedCoordinate P 1 (indexedStep • u) ∧
        uniformEventProb (fun o => optionShearLinearComb E' i j₁ (some a) o ≠ K i (Z o)) ≤ 2 * τ + tauCap / 3 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · let m := ((w.readIndexedCoordinate P 1 (indexedStep • u)).val : ℤ)
      refine ⟨m, by dsimp only [m]; rw [Int.cast_natCast, ZMod.natCast_zmod_val], ?_⟩
      have hsub : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero _)
      have heq (o) : ¬(optionShearLinearComb E' i j₁ (some m) o ≠ K i (Z o)) :=
        fun h => h (Subsingleton.elim _ _)
      simp only [uniformEventProb, heq, Set.setOf_false, MeasureTheory.measureReal_empty]
      linarith only [hWeightNonneg, tau_le_tau_cap]
    · refine ⟨s, ?_, hRotatedPivotProb⟩
      rw [← w.cast_prime_power_residue hP hn, ← hs, map_intCast]
  have hComponentRelation : ∀ v, ((averageBoxPrefix : ℤ) : ZMod p) ≠ ((cN v : ℤ) : ZMod p) := by
    intro v h
    apply hu v
    rw [map_sub, ← hOneLeSqrtN, w.prime_power_residue_intCast hP 1 (cN v), ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, pow_one]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (averageBoxPrefix - cN v) p).1 (by push_cast; rw [h, sub_self])
  let a := optionIntToProjectivePoint p (some averageBoxPrefix)
  set ConstraintSlot : Finset (OnePoint (ZMod p)) :=
    Finset.univ.image fun v => ((cN v : ZMod p) : OnePoint (ZMod p)) with hConstructionEq
  have hIndexedClassesInjective : Function.Injective fun v => ((cN v : ZMod p) : OnePoint (ZMod p)) :=
    fun a a' h => hinj (OnePoint.coe_injective h)
  have hNcard : ConstraintSlot.card = k := by
    rw [hConstructionEq, Finset.card_image_of_injective _ hIndexedClassesInjective]
    simp
  have hInftyNotMemN : (OnePoint.infty : OnePoint (ZMod p)) ∉ ConstraintSlot := by simp [hConstructionEq]
  have hIntNodeNeInserted : ∀ v, ((cN v : ZMod p) : OnePoint (ZMod p)) ≠ a := by
    intro v h
    exact hComponentRelation v (OnePoint.coe_injective h).symm
  have hInsertedNotMem : a ∉ ConstraintSlot := by
    rw [hConstructionEq, Finset.mem_image]
    rintro ⟨v, -, h⟩
    exact hIntNodeNeInserted v h
  have hAuxiliaryWitnessSpec : i ∉ finitePointIndexSet A₀ indexedStep := by simp [finitePointIndexSet, i]
  have hPivotPairNotMem : j₁ ∉ finitePointIndexSet A₀ indexedStep := by simp [finitePointIndexSet, j₁, hjNotMemActive]
  have ht₀ : 0 ≤ t := by linarith
  have hTwiceTauLe : 2 * τ + tauCap / 3 ≤ tauCap := by linarith only [h3]
  have hActiveCoordsProbLe : ∀ α ∈ finitePointIndexSet A₀ indexedStep,
      uniformEventProb (fun o => E' α o ≠ K α (Z o)) ≤ tauCap := by
    rintro ⟨α, g⟩ hα
    simp only [finitePointIndexSet, Finset.mem_union, Finset.mem_product, Finset.mem_image, Finset.mem_univ, and_true,
      Finset.mem_filter, true_and, Prod.mk.injEq] at hα
    rcases hα with ⟨γ, hγ, rfl⟩ | ⟨g', hg, rfl, rfl⟩
    · exact (hSupportingCondition γ hγ g).trans tau_le_tau_cap
    · exact (hOffGalProbLe g' hg).trans hTwiceTauLe
  have hW := w.explicit_digit_interval_criteria
  have hT₁ : 1 ≤ T := by linarith
  have hn := hI.hn P hSelectedWitnessCondition
  obtain ⟨hcong, hnorm, -, -⟩ := shear_family_fourier_norm_bounds S b ConstraintSlot (i := i)
    (j := j₁) hW hT₁ hn
    (by simp [i, j₁]) hProjectionConeOrCardBound hI.hb hI.profile_le_max_bound hProfileSuppPrime hI.hint hInftyNotMemN (hNcard ▸ hk)
    (hNcard ▸ hI.profile_gap_bounds) (by linarith only [hI.hundred_le_max_bound]) E' hRotatedCoordsUnif
  set x := shearedDigitFiltration S n b E' i
    j₁ with hScalarArgumentDef
  have hFiberInsertAtInfty := prime_fiber_shear_insert_pairing_ge S b ConstraintSlot (i := i)
    (j := j₁) hW hT₁ hn (by simp [i, j₁]) hProjectionConeOrCardBound
    hI.hb hI.profile_le_max_bound hProfileSuppPrime hI.hint hInftyNotMemN (hNcard ▸ hk) (hNcard ▸ hI.profile_gap_bounds)
    (le_trans hWeightNonneg tau_le_tau_cap) hI.tau_cap_small E' hRotatedCoordsUnif (some averageBoxPrefix) hInsertedNotMem Z integerNodeProjectiveConv hΘ (finitePointIndexSet A₀ indexedStep) hAuxiliaryWitnessSpec hPivotPairNotMem
    (K i) K
    (hInsertedProbLe.trans hTwiceTauLe) hActiveCoordsProbLe t.toNNReal (by rwa [Real.coe_toNNReal _ ht₀]) OnePoint.infty
  rw [hNcard, localPairingTarget_finite_eq_galois w.explicit_digit_interval_criteria b j indexedStep hI.hb hProfileSuppPrime hI.heq (fun m μ => (hI.hint m μ).1) A₀
    ht₀] at hFiberInsertAtInfty
  have hx0 : radialNorm (x 0) ≤ exclSet * T := by
    have h := Cone.radial_norm_digit_box_le S hI.hb (ϱ := exclSet.toNNReal) (F := fun o α => E' α o)
      (fun α μ _ => (Real.le_toNNReal_iff_coe_le hTermLowerNonneg).2 (hI.profile_le_max_bound α 0 μ)) hRotatedCoordsUnif
    have hx : x 0 = Cone.assembleDigitBox S n b (fun o α => E' α o) := by
      simp [x, shearedDigitFiltration, shearResidueTuple]
    rw [hx]
    rw [Real.coe_toNNReal _ hTermLowerNonneg] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hTermLowerNonneg)
    rw [← Real.sqrt_mul_self hTargetNonzero]
    apply Real.sqrt_le_sqrt
    rw [mul_assoc]
    exact mul_le_mul hProjectionConeOrCardBound hn
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))) hTargetNonzero
  let f := extendFamilyToOnePoint (p := p) x
  have hShearPointNormLe (v) : radialNorm (f v) ≤ exclSet * T := by
    cases v using OnePoint.rec with
    | infty => simp [f, extendFamilyToOnePoint, radialNorm] <;> positivity
    | coe v =>
      have e := (pow_left_inj₀ (radial_norm_nonneg (x v.val)) (radial_norm_nonneg (x 0)) two_ne_zero).1
        ((hnorm v.val).trans (hnorm 0).symm)
      change radialNorm (x v.val) ≤ _
      rwa [e]
  let ρ : OnePoint (ZMod p) ↪ OnePoint (primeFieldAlgClosure P) := Shukta.DigitFiltrations.primePointEmbedding p
  let nd : Fin k → OnePoint (primeFieldAlgClosure P) := fun v => ρ ((cN v : ZMod p) : OnePoint (ZMod p))
  let extNodes : Fin (k + 1) → OnePoint (primeFieldAlgClosure P) := fun v => Fin.lastCases (ρ (a)) nd v
  have hnd : Function.Injective nd := ρ.injective.comp hIndexedClassesInjective
  have hNodesNeInserted : ∀ v, nd v ≠ ρ (a) := fun v h => hIntNodeNeInserted v (ρ.injective h)
  have hExtNodesInj : Function.Injective extNodes := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' => simp only [extNodes, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h.symm (hNodesNeInserted u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last => simp only [extNodes, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h (hNodesNeInserted u)
      | cast u' => simp only [extNodes, Fin.lastCases_castSucc] at h; rw [hnd h]
  have hN : Finset.univ.image nd = ConstraintSlot.map ρ := by
    rw [hConstructionEq, Finset.map_eq_image, Finset.image_image]
    rfl
  have hExtNodeImageEq : Finset.univ.image extNodes = (insert (a) ConstraintSlot).map ρ := by
    rw [Finset.map_insert, ← hN]
    ext r
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ', extNodes,
      Fin.lastCases_castSucc, Fin.lastCases_last]
    tauto
  have hIntMatKernel : ∀ c : ℤ, mappedFirstRowForm (w.ι P hP) (upperUnipotentShearMatrix ((c : ℤ) : 𝓞 L))
      (PolynomialFiltrations.toRealCoordinates (ρ ((c : ZMod p) : OnePoint (ZMod p)))) = 0 := by
    intro c
    simp [ρ, Shukta.DigitFiltrations.primePointEmbedding, mappedFirstRowForm, PolynomialFiltrations.toRealCoordinates, upperUnipotentShearMatrix]
  have hι : w.ι P hP (indexedStep • u) = (averageBoxPrefix : primeFieldAlgClosure P) := by
    rw [w.residue_embedding_eq_level_one, ← w.prime_power_residue_eq_tower_hom hP, ← hOneLeSqrtN,
      ← ZMod.cast_eq_val]
    exact ZMod.cast_intCast (dvd_pow_self p one_ne_zero) _
  have hInsertedNodeKernel : mappedFirstRowForm (w.ι P hP) (upperUnipotentShearMatrix (indexedStep • u)) (PolynomialFiltrations.toRealCoordinates (ρ (a))) = 0 := by
    simp [ρ, Shukta.DigitFiltrations.primePointEmbedding, mappedFirstRowForm, PolynomialFiltrations.toRealCoordinates, upperUnipotentShearMatrix, a, optionIntToProjectivePoint, hι]
  set baseIntData := IntNodeLift.mkIntegralNodeData w cN D hI.hg hI.hfin (by omega) with hBaseIntDataDef
  have hBaseNodeKernel : ∀ v, mappedFirstRowForm (w.ι P hP) (baseIntData.integralNodeMatrices v) (PolynomialFiltrations.toRealCoordinates (nd v)) = 0 := fun v => hIntMatKernel (cN v)
  have hExtNodeKernel : ∀ v, mappedFirstRowForm (w.ι P hP) (E₁.integralNodeMatrices v) (PolynomialFiltrations.toRealCoordinates (extNodes v)) = 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => rw [hExtMatLast]; simp only [extNodes, Fin.lastCases_last]; exact hInsertedNodeKernel
    | cast v => rw [hExtMatInit v]; simp only [extNodes, Fin.lastCases_castSucc]; exact hIntMatKernel (cN v)
  let baseReducedNodes : OnePoint (primeFieldAlgClosure P) → (w.A.res P).M.F := Function.extend nd (fun v => w.reducedSubspaceHom P (D.z v)) 0
  have hDivisorNodeValues : ∀ v, baseReducedNodes (nd v) = w.reducedSubspaceHom P (baseIntData.z v) := fun v => hnd.extend_apply _ _ _
  let extReducedNodes : OnePoint (primeFieldAlgClosure P) → (w.A.res P).M.F := Function.extend extNodes (fun v => w.reducedSubspaceHom P (E₁.z v)) 0
  have hContextFixedOnRight : ∀ v, extReducedNodes (extNodes v) = w.reducedSubspaceHom P (E₁.z v) := fun v => hExtNodesInj.extend_apply _ _ _
  have hBaseGlobalNormSqLe : radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ^ 2 ≤ radialNorm (projectiveConv p (Finset.univ.image nd) baseReducedNodes (ρ OnePoint.infty)) ^ 2 :=
    (projectiveConv_norm_sq_prime_comparison w ω hI.hω baseIntData).1 P hP nd hnd hBaseNodeKernel baseReducedNodes hDivisorNodeValues (ρ OnePoint.infty) (0, 1) (by simp)
  have hExtConvUpper := hUniformPointwiseBound hP extNodes hExtNodesInj hExtNodeKernel extReducedNodes hContextFixedOnRight (ρ OnePoint.infty) (0, 1) (by simp)
  set F₁ := t.toNNReal • kernelPartitionFiltration (w.core P).W' Z with hCorePartFiltDef
  let digitMonomialProduct : OnePoint (primeFieldAlgClosure P) → (w.A.res P).M.F := fun r => (w.core P).levelSliceRel (extendFamilyToOnePoint x (Function.invFun ρ r))
  let f' := Function.update f a F₁
  let extCoreNodes : OnePoint (primeFieldAlgClosure P) → (w.A.res P).M.F := fun r =>
    (w.core P).levelSliceRel (Function.update (extendFamilyToOnePoint x) (a) F₁ (Function.invFun ρ r))
  have hCoreNodeValue : ∀ v, digitMonomialProduct (nd v) = (w.core P).levelSliceRel (x (cN v)) := by
    intro v
    simp only [digitMonomialProduct, nd]
    rw [Function.leftInverse_invFun ρ.injective]
    show (w.core P).levelSliceRel (x (((cN v : ZMod p).val : ℕ) : ℤ)) = _
    rw [hcong _ (cN v) ((ZMod.intCast_eq_intCast_iff _ _ _).1 (by simp))]
  have hNodewiseApproximationBound : ∀ v, dist (w.reducedSubspaceHom P (D.z v)) (digitMonomialProduct (nd v)) ≤ e₁ := by
    intro v
    have e : (w.core P).levelSliceRel (x (cN v)) = w.toRationalShuktaData.assembleDigitBox P n b (shearResidueTuple E' i
        j₁ (cN v : ZMod (p ^ n))) := by
      rw [ShuktaAnalysis.ShuktaAnalyticData.multidigit_assembly_eq_core_image w.toRationalShuktaData P h7]
      rfl
    rw [hCoreNodeValue, e, hShearedFiltrationEq]
    exact hSelectedPrimeReducedNodeDistLe v
  have hExtCoreNodeInit : ∀ v, extCoreNodes (extNodes v.castSucc) = digitMonomialProduct (nd v) := by
    intro v
    simp only [extCoreNodes, digitMonomialProduct, extNodes, Fin.lastCases_castSucc, nd]
    rw [Function.leftInverse_invFun ρ.injective, Function.update_of_ne (hIntNodeNeInserted v)]
  have hF₁ : (w.core P).levelSliceRel F₁ = t.toNNReal • kernelPartitionFiltration (w.A.res P) Z := by
    rw [hCorePartFiltDef, Core.core_map_smul, Core.core_map_partitionFiltration _ integerNodeProjectiveConv.1]
  have hChosenWitnessMem : dist (projectiveConv p (Finset.univ.image nd) baseReducedNodes (ρ OnePoint.infty))
      (projectiveConv p (Finset.univ.image nd) digitMonomialProduct (ρ OnePoint.infty)) ≤ k * e₁ := by
    refine (dist_projective_conv_le _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => hnd h]
    calc ∑ v, dist (baseReducedNodes (nd v)) (digitMonomialProduct (nd v)) ≤ ∑ _v : Fin k, e₁ :=
          Finset.sum_le_sum fun v _ => by rw [hDivisorNodeValues]; exact hNodewiseApproximationBound v
      _ = k * e₁ := by simp
  have hSupportedWitnessEstimate : dist (projectiveConv p (Finset.univ.image extNodes) extReducedNodes (ρ OnePoint.infty))
      (projectiveConv p (Finset.univ.image extNodes) extCoreNodes (ρ OnePoint.infty)) ≤ k * e₁ + 3 := by
    refine (dist_projective_conv_le _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => hExtNodesInj h, Fin.sum_univ_castSucc]
    refine add_le_add ?_ ?_
    · calc ∑ v : Fin k, dist (extReducedNodes (extNodes v.castSucc)) (extCoreNodes (extNodes v.castSucc)) ≤ ∑ _v : Fin k, e₁ :=
            Finset.sum_le_sum fun v _ => by rw [hContextFixedOnRight, hExtCoreNodeInit, hExtFiltInit]; exact hNodewiseApproximationBound v
        _ = k * e₁ := by simp
    · rw [hContextFixedOnRight]
      simp only [extCoreNodes, extNodes, Fin.lastCases_last]
      rw [Function.leftInverse_invFun ρ.injective, Function.update_self, hF₁]
      exact hy
  let G := w.core P
  let lift (g : OnePoint (ZMod p) → G.W'.M.F) := G.levelSliceRel ∘ g ∘ Function.invFun ρ
  let C (N : Finset (OnePoint (primeFieldAlgClosure P))) (z : OnePoint (primeFieldAlgClosure P) → (w.A.res P).M.F) :=
    projectiveConv p N z (ρ OnePoint.infty)
  let ker (N) (g : OnePoint (ZMod p) → G.W'.M.F) := realPlaceFourierKernel p N g OnePoint.infty
  have hLift (N) (g : OnePoint (ZMod p) → G.W'.M.F) : radialNorm (ker N g) = radialNorm (C (N.map ρ) (lift g)) := by
    have h := projective_conv_map_hom p (N.map ρ) (g ∘ Function.invFun ρ) (ρ OnePoint.infty) G.φ (G.subspaceRank Unit)
    change C (N.map ρ) (lift g) = G.levelSliceRel (ker N g) at h
    rw [h, (G.core_map_preserves_pairing_norm _ 0).2]
  have hBaseFourierNormEq : radialNorm (ker ConstraintSlot f) =
      radialNorm (C (Finset.univ.image nd) digitMonomialProduct) := by
    rw [hN]
    exact hLift _ _
  have hExtFourierNormEq : radialNorm (ker (insert a ConstraintSlot) f') =
      radialNorm (C (Finset.univ.image extNodes) extCoreNodes) := by
    rw [hExtNodeImageEq]
    exact hLift _ _
  have hFirstEntropyBound : Shukta.DigitFiltrations.H Z ≤ 2 * T := by
    refine (entropy_le_log_fintype_card integerNodeProjectiveConv.1).trans ?_
    rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith only [hT]
    · exact (Real.log_le_log (by exact_mod_cast h0) hΘ).trans (by rw [Real.log_exp])
  have hScaleComparisonBound : √(2 * T) ≤ T := by
    rw [Real.sqrt_le_left (by linarith only [hT])]; nlinarith only [hT]
  have hCorePartNormLe : radialNorm F₁ ≤ t * T := by
    rw [hCorePartFiltDef, radial_norm_smul, Real.coe_toNNReal _ (by linarith only [hAlmostEverywhereCondition])]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hAlmostEverywhereCondition])
    calc radialNorm (kernelPartitionFiltration (w.core P).W' Z) = √(radialNorm (kernelPartitionFiltration (w.core P).W' Z) ^ 2) := (Real.sqrt_sq (radial_norm_nonneg _)).symm
      _ = √(Shukta.DigitFiltrations.H Z) := by rw [norm_sq_partitionFiltration integerNodeProjectiveConv.1]
      _ ≤ √(2 * T) := Real.sqrt_le_sqrt hFirstEntropyBound
      _ ≤ T := hScaleComparisonBound
  have hBaseFourierNormLe : radialNorm (ker ConstraintSlot f) ≤ k * (exclSet * T) := by
    refine (PrimeNodeReduction.radialNorm_fourier_kernel_le_sum _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun u _ => hShearPointNormLe u).trans ?_
    rw [hNcard, nsmul_eq_mul]
  have hExtFourierNormLe : radialNorm (realPlaceFourierKernel p (insert (a) ConstraintSlot)
      (Function.update (extendFamilyToOnePoint x) (a) F₁) OnePoint.infty) ≤ k * (exclSet * T) + t * T := by
    refine (PrimeNodeReduction.radialNorm_fourier_kernel_le_sum _ _ _).trans ?_
    rw [Finset.sum_insert hInsertedNotMem, Function.update_self, add_comm]
    refine add_le_add ?_ hCorePartNormLe
    refine (Finset.sum_le_card_nsmul ConstraintSlot _ (exclSet * T) fun u hu => ?_).trans ?_
    · rw [Function.update_of_ne (by rintro rfl; exact hInsertedNotMem hu)]; exact hShearPointNormLe u
    · rw [hNcard, nsmul_eq_mul]
  change radialNorm (ker ConstraintSlot f) ^ 2 + _ - _ ≤ radialNorm (ker (insert a ConstraintSlot) f') ^ 2 at hFiberInsertAtInfty
  rw [hBaseFourierNormEq] at hFiberInsertAtInfty hBaseFourierNormLe
  rw [hExtFourierNormEq] at hFiberInsertAtInfty hExtFourierNormLe
  set A := radialNorm (C (Finset.univ.image extNodes) extReducedNodes) with hA
  set A' := radialNorm (C (Finset.univ.image extNodes) extCoreNodes) with hA'
  set B₀ := radialNorm (C (Finset.univ.image nd) baseReducedNodes) with hB₀
  set B' := radialNorm (C (Finset.univ.image nd) digitMonomialProduct) with hB'
  have hCombinedProfileOrPowerBound : A' - (k * e₁ + 3) ≤ A := by
    have := dist_triangle (C (Finset.univ.image extNodes) extCoreNodes) (C (Finset.univ.image extNodes) extReducedNodes) 0
    rw [dist_comm] at hSupportedWitnessEstimate
    simp only [hA, hA', C, radialNorm] at this ⊢
    linarith
  have hBudgetSlack : B₀ ≤ B' + k * e₁ := by
    have := dist_triangle (C (Finset.univ.image nd) baseReducedNodes) (C (Finset.univ.image nd) digitMonomialProduct) 0
    simp only [hB₀, hB', C, radialNorm] at this ⊢
    linarith
  have hK : (1 : ℝ) ≤ k := by linarith only [hIndexPos]
  have hQ : 0 ≤ exclSet * T := by positivity
  have hCombinedNormSumLe : (k : ℝ) * (exclSet * T) + t * T ≤ 2 * k * (exclSet * T) := by
    have : t * T ≤ exclSet * T := mul_le_mul_of_nonneg_right ht hTargetNonzero
    nlinarith only [this, hK, hQ]
  have hδ : (k : ℝ) * e₁ + 3 ≤ k * (e₁ + 3) := by nlinarith only [hK]
  have hExtNormSqLower := PrimeNodeReduction.sq_sub_two_mul_le_sq_of_sub_le (radial_norm_nonneg _) (radial_norm_nonneg _) (by positivity) hCombinedProfileOrPowerBound hExtFourierNormLe
  have hBaseNormSqUpper := PrimeNodeReduction.sq_le_sq_add_two_mul_of_le_add (radial_norm_nonneg _) hBudgetSlack hBaseFourierNormLe (by positivity)
  have h1 : 2 * ((k : ℝ) * (exclSet * T) + t * T) * (k * e₁ + 3) ≤ 4 * k ^ 2 * (e₁ + 3) * (exclSet * T) := by
    have := mul_le_mul hCombinedNormSumLe hδ (by positivity) (by positivity)
    nlinarith only [this]
  have h2' : ((k : ℝ) * e₁) ^ 2 ≤ k ^ 2 * (e₁ + 3) * (exclSet * T) := by
    have hLowerBoundLeFinsetInf : exclSet ≤ exclSet * T := by nlinarith only [hT, hI.hundred_le_max_bound]
    have : e₁ * e₁ ≤ (e₁ + 3) * (exclSet * T) := mul_le_mul (by linarith) (hI.he₁.trans hLowerBoundLeFinsetInf) he₀ (by linarith)
    have hCastUpper : (0 : ℝ) ≤ k ^ 2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left this hCastUpper]
  have hPullbackComparison : 2 * ((k : ℝ) * (exclSet * T)) * (k * e₁) ≤ 2 * k ^ 2 * (e₁ + 3) * (exclSet * T) := by
    have : (k : ℝ) ^ 2 * e₁ * (exclSet * T) ≤ k ^ 2 * (e₁ + 3) * (exclSet * T) := by
      have := mul_le_mul_of_nonneg_left (by linarith : e₁ ≤ e₁ + 3) (by positivity : (0 : ℝ) ≤ k ^ 2 * (exclSet * T))
      linarith only [this]
    linarith only [this]
  have hExclusionSqErrorNonneg : 0 ≤ 10 * exclSet ^ 2 * T := by positivity
  have hExclusionLinearErrorNonneg : 0 ≤ (k : ℝ) ^ 2 * (e₁ + 3) * (exclSet * T) := by positivity
  unfold globalProjectiveErrorTerm
  linarith only [hExtConvUpper, hBaseGlobalNormSqLe, hExtNormSqLower, hBaseNormSqUpper, hFiberInsertAtInfty, h1, h2', hPullbackComparison, hExclusionSqErrorNonneg, hExclusionLinearErrorNonneg]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.FinitePointPairing
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {n : ℕ} {T exclSet suppCut τ tauCap ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {indexedStep : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → 𝓞 L}
  {cN : Fin k → ℤ} {D : PolynomialFiltrations.DivisorFiltrationData w.W.M k}

open Classical in
/-- Constructs an approximating filtration achieving the global projective pairing lower bound at a finite algebraic node. -/
theorem exists_finite_node_pairing_lower_bound (hI : GaloisProjectiveNodeInput w ω n T exclSet suppCut τ tauCap ε e₁ R B j indexedStep b k V cN D)
    (h3 : 3 * τ ≤ tauCap) (u : 𝓞 L)
    (hu : ∀ v, indexedStep • u ≠ ((cN v : ℤ) : 𝓞 L)) (hTimeScaleRelation : Real.log (1 + NumberField.house (u : L)) ≤ T ^ 2)
    {t : ℝ} (hAlmostEverywhereCondition : 1 ≤ t) (ht : t ≤ exclSet) {Θ : Type} [Fintype Θ] (Z : DigitSampleSpace → Θ) (integerNodeProjectiveConv : IsLocallyUniform Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : uniformEventProb (fun o => κ (Z o) ≠ V none o + u * V (some (.inr j)) o) ≤ tauCap / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (hjNotMemActive : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, IsDeterminedBy (V (some γ)) Z) :
    ∃ y : w.W.M.F, IsBoundedIntegralFiltration y (filtrationRankCutoff exclSet T) ∧ dist y (t.toNNReal • kernelPartitionFiltration w.W Z) ≤ 3 ∧
      k * galoisPairingTarget n b j indexedStep A₀ t - 2 * globalProjectiveErrorTerm exclSet T tauCap e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
        D.divisorFiltration.finiteJetPairing (toF (upperUnipotentShearMatrix (indexedStep • u))) y (filtrationRankCutoff exclSet T) := by
  have hT := hI.hT
  have hk := hI.hk
  have hundred_le_max_bound := hI.hundred_le_max_bound
  have hIndexPos : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hTargetNonzero : (0 : ℝ) < T := by linarith only [hT]
  have hR1 : 1 ≤ R := by nlinarith only [hI.cutoff_sq_le_R, sq_nonneg (exclSet * T)]
  have hB0 : 0 ≤ B := le_trans (w.number_field_filtration_degree_nonneg (hI.hfin ⟨0, by omega⟩)) (hI.hD _)
  have hComparisonLowerBound : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    have : 0 < Fintype.card (Option (σ₀ ⊕ σ₁)) := Fintype.card_pos
    exact_mod_cast this
  have hChosenConstantNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hBasisCardLeT : (Fintype.card w.D : ℝ) ≤ T := by
    have := hI.hcard
    nlinarith only [this, hComparisonLowerBound, hChosenConstantNonneg]
  have hFirstEntropyBound : Shukta.DigitFiltrations.H Z ≤ 2 * T := by
    rw [integerNodeProjectiveConv.H]
    rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith only [hT]
    · have h1 : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast h0
      calc Real.log (Fintype.card Θ) ≤ Real.log (Real.exp (2 * T)) := Real.log_le_log h1 hΘ
        _ = 2 * T := Real.log_exp _
  have hComplexSumBound : √(2 * T) ^ 2 = 2 * T := Real.sq_sqrt (by linarith only [hT])
  have hs0 : 0 ≤ √(2 * T) := Real.sqrt_nonneg _
  have hσ : (1 : ℝ) ≤ √(2 * T) := by nlinarith only [hComplexSumBound, hs0, hT]
  have hScaleComparisonBound : √(2 * T) ≤ T := by nlinarith only [hComplexSumBound, hs0, hT]
  have hParameterLowerBound : Shukta.DigitFiltrations.H Z ≤ √(2 * T) ^ 2 := by rw [hComplexSumBound]; exact hFirstEntropyBound
  have hSqrtTwoTMulTPos : 0 < √(2 * T) * t := by positivity
  have log_node_abs_le_sq : Real.log (√(2 * T) * t) ≤ √(2 * T) * t - 1 := Real.log_le_sub_one_of_pos hSqrtTwoTMulTPos
  have hceil : exclSet ^ 2 * T ^ 2 ≤ (filtrationRankCutoff exclSet T : ℝ) := Nat.le_ceil _
  have hApproxRankLeR : (filtrationRankCutoff exclSet T : ℝ) ≤ R := by
    have := Nat.ceil_lt_add_one (show 0 ≤ exclSet ^ 2 * T ^ 2 by positivity)
    unfold filtrationRankCutoff
    linarith only [this, hI.cutoff_sq_le_R]
  have hR₀ : t * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * t)) + 3 ≤ (filtrationRankCutoff exclSet T : ℝ) := by
    have h1 : t * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * t)) ≤ t * 20 * √(2 * T) * (√(2 * T) * t) := by
      apply mul_le_mul_of_nonneg_left (by linarith only [log_node_abs_le_sq])
      positivity
    have h2 : t * 20 * √(2 * T) * (√(2 * T) * t) = 40 * t ^ 2 * T := by nlinarith only [hComplexSumBound]
    have h3 : t ^ 2 ≤ exclSet ^ 2 := by nlinarith only [ht, hAlmostEverywhereCondition]
    have h4 : 40 * exclSet ^ 2 * T + 3 ≤ exclSet ^ 2 * T ^ 2 := by
      have hCorrespondenceTransfer : 40 * T + 1 ≤ T ^ 2 := by nlinarith only [hT]
      have hRelTendstoZero : 3 ≤ exclSet ^ 2 := by nlinarith only [hundred_le_max_bound]
      have := mul_le_mul_of_nonneg_left hCorrespondenceTransfer (sq_nonneg exclSet)
      nlinarith only [this, hRelTendstoZero]
    nlinarith only [h1, h2, h3, h4, hceil, hT]
  obtain ⟨y, hyf, hyI, hyh, hApproximationIdentity, -, hPrincipalGeneratorMem⟩ := exists_finitely_gen_approx_partition w integerNodeProjectiveConv.1 hσ hParameterLowerBound hAlmostEverywhereCondition hR₀
  have hApproxHeightLeR : w.numberFieldFiltrationDegree y ≤ R := by
    have hQuantityNonneg : 0 ≤ t * √(2 * T) + t + 1 := by positivity
    have h1 : w.fieldConstant * (t * √(2 * T) + t + 1) ≤ T * (t * √(2 * T) + t + 1) :=
      mul_le_mul_of_nonneg_right hI.data_const_le_T hQuantityNonneg
    have h2 : t * √(2 * T) ≤ exclSet * T := mul_le_mul ht hScaleComparisonBound hs0 (by linarith only [hundred_le_max_bound])
    have h3 : T * (t * √(2 * T) + t + 1) ≤ T * (exclSet * T + exclSet + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [h2, ht]) hTargetNonzero.le
    have h4 : T * (exclSet * T + exclSet + 1) ≤ exclSet ^ 2 * T ^ 2 := by
      have hExclMulTNonneg : 0 ≤ exclSet * T := by nlinarith only [hT, hundred_le_max_bound]
      have ha := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ exclSet by linarith only [hundred_le_max_bound]) hExclMulTNonneg
      have hb : exclSet ≤ exclSet * T := by nlinarith only [hT, hundred_le_max_bound]
      have hc : 1 ≤ exclSet * T := by nlinarith only [hT, hundred_le_max_bound]
      have hLinearLeQuad : exclSet * T + exclSet + 1 ≤ exclSet ^ 2 * T := by nlinarith only [ha, hb, hc]
      have := mul_le_mul_of_nonneg_left hLinearLeQuad hTargetNonzero.le
      nlinarith only [this]
    linarith only [hyh, h1, h3, h4, hI.cutoff_sq_le_R]
  have hHouseEstimate := FinitePointPairing.house_smul_ringOfIntegers indexedStep u
  obtain ⟨E₁, hZeroComparison, hlast, hz, hExtRankInit, hExtFiltLast, hBudgetTermNonneg, hDerivedNonnegOrComparison⟩ := FinitePointPairing.exists_extended_integral_node_config w cN D hI.hg hI.hfin hT hk hR1 hB0
    hI.hR hI.hD hI.log_node_abs_le_sq hI.data_const_le_T hBasisCardLeT hI.hΛ (indexedStep • u) hu (by rw [hHouseEstimate]; exact hTimeScaleRelation) y hyf hyI hApproxRankLeR hApproxHeightLeR
  have hNodeDiffHouseLe : ∀ v, Real.log (1 + NumberField.house (((indexedStep • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L)) ≤ 2 * T ^ 2 := by
    intro v
    have hFiltrationNormNonneg := NumberField.house_nonneg ((u : L))
    have hc0 : 0 ≤ |(cN v : ℝ)| := abs_nonneg _
    have hle : NumberField.house (((indexedStep • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) ≤
        NumberField.house (u : L) + |(cN v : ℝ)| := by
      have e : (((indexedStep • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) = ((indexedStep • u : 𝓞 L) : L) + (((-cN v : ℤ)) : L) := by
        simp only [NumberField.RingOfIntegers.coe_eq_algebraMap, map_sub, map_intCast, Int.cast_neg]
        ring
      rw [e]
      refine (NumberField.house_add_le _ _).trans (le_of_eq ?_)
      rw [hHouseEstimate, NumberField.house_intCast]
      push_cast
      rw [abs_neg]
    have hpos : 0 < 1 + NumberField.house (((indexedStep • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) := by
      have := NumberField.house_nonneg (((indexedStep • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L)
      linarith only [this]
    have h1 : 1 + NumberField.house (((indexedStep • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) ≤
        (1 + NumberField.house (u : L)) * (1 + |(cN v : ℝ)|) := by nlinarith only [hle, hFiltrationNormNonneg, hc0]
    calc Real.log (1 + NumberField.house (((indexedStep • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L))
        ≤ Real.log ((1 + NumberField.house (u : L)) * (1 + |(cN v : ℝ)|)) := Real.log_le_log hpos h1
      _ = Real.log (1 + NumberField.house (u : L)) + Real.log (1 + |(cN v : ℝ)|) :=
          Real.log_mul (by positivity) (by positivity)
      _ ≤ 2 * T ^ 2 := by linarith only [hTimeScaleRelation, hI.log_node_abs_le_sq v]
  have hcol := ω.exceptional_weight_finset_forall (Finset.univ : Finset (Fin k))
    (fun _ => 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ) _ fun v _ =>
      small_exceptional_weight_mod_prime_nz w hI.hω (sub_ne_zero.2 (hu v)) (by positivity) (hNodeDiffHouseLe v)
  have hAllNodesGoodWeight := ω.exceptional_weight_finset_forall (Finset.univ : Finset (Fin k)) (fun _ => ε) _ fun v _ => hI.node_prime_approx v
  have hDiffExceptWeightLe : ∑ _v : Fin k, 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ ≤ 1 / 8 := by
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
    have hΛ := hI.hΛ
    rw [← hX] at hΛ
    have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
    have hFiveHundredLeX : 500 ≤ X := by rw [hX]; nlinarith only [hIndexPos, hS]
    have hImageOrSizeBound : T ≤ X := by rw [hX]; nlinarith only [hIndexPos, hS, hR1, hB0, hT]
    have hNodeCountLeX : (k : ℝ) ≤ X := by rw [hX]; nlinarith only [hIndexPos, hS]
    have hs : ∑ _v : Fin k, 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ =
        (k : ℝ) * (2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1)) / ω.Λ := by
      simp [mul_div_assoc]
    rw [hs, div_le_iff₀ ω.prime_weight_normalizer_pos]
    have h1 : (k : ℝ) * (2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1)) ≤ X * (2 * X * (3 * X ^ 2)) := by
      have hTermwiseComparison : 2 * T ^ 2 + 1 ≤ 3 * X ^ 2 := by nlinarith only [hImageOrSizeBound, hT]
      have hA : 2 * (Fintype.card w.D : ℝ) ≤ 2 * X := by linarith only [hBasisCardLeT, hImageOrSizeBound]
      have hB : 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) ≤ 2 * X * (3 * X ^ 2) :=
        mul_le_mul hA hTermwiseComparison (by positivity) (by positivity)
      exact mul_le_mul hNodeCountLeX hB (by positivity) (by positivity)
    have h2 : 8 * (X * (2 * X * (3 * X ^ 2))) ≤ X ^ 90 := by
      have e : 8 * (X * (2 * X * (3 * X ^ 2))) = 48 * X ^ 4 := by ring
      have h5 : X ^ 5 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [hFiveHundredLeX]) (by norm_num)
      have h4 : 0 ≤ X ^ 4 := by positivity
      have hOutputRelation : X ^ 5 = X * X ^ 4 := by ring
      rw [e]
      nlinarith only [h5, h4, hOutputRelation, hFiveHundredLeX]
    linarith only [h1, h2, hΛ]
  have hSampleOrCouplingBound : ε + ∑ _v : Fin k, ε + ∑ _v : Fin k, 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ +
      2 * (Fintype.card w.D : ℝ) * integralNodeErrorWeight w E₁ / ω.Λ < 1 := by
    have hs : ∑ _v : Fin k, ε = (k : ℝ) * ε := by simp
    have hε := hI.hε
    rw [hs]
    rcases le_or_gt 0 ε with h0 | h0
    · nlinarith only [hε, hDerivedNonnegOrComparison, h0, hDiffExceptWeightLe]
    · have : (k : ℝ) * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
      linarith only [this, hDerivedNonnegOrComparison, h0, hDiffExceptWeightLe]
  obtain ⟨P, hSelectedWitnessCondition, ⟨⟨hinj, hSelectedPrimeReducedNodeDistLe⟩, hNodeDiffNonzero⟩, hPrimeConvUpper⟩ :=
    PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exists ω (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω hI.nodes_inj_mod_most_primes hAllNodesGoodWeight) hcol)
      (ShuktaAnalysis.Field.GaloisShuktaAnalysis.projectiveConv_norm_sq_prime_comparison w ω hI.hω E₁).2) hSampleOrCouplingBound
  obtain ⟨fiberCoords, hResidueApproxSpecification⟩ := hI.exists_mod_approx P hSelectedWitnessCondition
  have hPrimeDistErrNonneg : 0 ≤ e₁ := le_trans dist_nonneg (hSelectedPrimeReducedNodeDistLe ⟨0, by omega⟩ (Finset.mem_univ _) fiberCoords hResidueApproxSpecification)
  have hPairingComparison := FinitePointPairing.prime_fiber_inserted_node_norm_sq_ge hI h3 hSelectedWitnessCondition fiberCoords hResidueApproxSpecification hinj (fun v => hSelectedPrimeReducedNodeDistLe v (Finset.mem_univ _) fiberCoords hResidueApproxSpecification) u
    (fun v => hNodeDiffNonzero v (Finset.mem_univ _)) hAlmostEverywhereCondition ht Z integerNodeProjectiveConv hΘ κ hκ A₀ hjNotMemActive hA E₁ hZeroComparison hlast hz
    (by rw [hExtFiltLast]; exact hPrincipalGeneratorMem P (hI.hω hSelectedWitnessCondition)) hPrimeConvUpper
  have hActionFixesReference : ∀ v : Fin k, E₁.g v.castSucc = D.g v := fun v => by rw [E₁.cast, hZeroComparison, hI.hg]
  have hnc := ShuktaAnalysis.half_norm_sq_increment_sub_le_pairing D E₁.toDivisorFiltrationData hActionFixesReference hz hExtRankInit (p := ((0 : L), (1 : L))) (by simp)
  have hgl : E₁.g (Fin.last k) = toF (upperUnipotentShearMatrix (indexedStep • u)) := by rw [E₁.cast, hlast]
  rw [hgl, hExtFiltLast, hBudgetTermNonneg] at hnc
  have hny : radialNorm y ≤ 3 + exclSet * √(2 * T) := by
    have hF0 : 0 ≤ radialNorm (kernelPartitionFiltration w.W Z) := MetricCone.radial_norm_nonneg _
    have hF : radialNorm (kernelPartitionFiltration w.W Z) ^ 2 = Shukta.DigitFiltrations.H Z := norm_sq_partitionFiltration integerNodeProjectiveConv.1
    have hFs : radialNorm (kernelPartitionFiltration w.W Z) ≤ √(2 * T) := by
      rw [← Real.sqrt_sq hF0]
      exact Real.sqrt_le_sqrt (by rw [hF]; exact hFirstEntropyBound)
    have hPositiveOrNonneg : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ (by linarith only [hAlmostEverywhereCondition])
    have hn : radialNorm (t.toNNReal • kernelPartitionFiltration w.W Z) ≤ exclSet * √(2 * T) := by
      rw [MetricCone.radial_norm_smul, hPositiveOrNonneg]
      exact mul_le_mul ht hFs hF0 (by linarith only [hundred_le_max_bound])
    have hDistanceComparison := dist_triangle y (t.toNNReal • kernelPartitionFiltration w.W Z) 0
    simp only [radialNorm] at hDistanceComparison hn ⊢
    linarith only [hDistanceComparison, hn, hApproximationIdentity]
  have hNodeNormNonneg : 0 ≤ radialNorm y := MetricCone.radial_norm_nonneg _
  have hApproxNormSqLe : radialNorm y ^ 2 ≤ 18 + 4 * exclSet ^ 2 * T := by
    have h1 : radialNorm y ^ 2 ≤ (3 + exclSet * √(2 * T)) ^ 2 := pow_le_pow_left₀ hNodeNormNonneg hny 2
    have h2 : (3 + exclSet * √(2 * T)) ^ 2 ≤ 2 * 9 + 2 * (exclSet ^ 2 * √(2 * T) ^ 2) := by
      nlinarith only [sq_nonneg (3 - exclSet * √(2 * T))]
    rw [hComplexSumBound] at h2
    linarith only [h1, h2]
  have hFiberErrNonneg : 0 ≤ projectiveFanoErrorTerm exclSet T tauCap (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold projectiveFanoErrorTerm fanoBound
    positivity
  have hNextHoldEBudgetLe : 10 * exclSet ^ 2 * T + 1 ≤ globalProjectiveErrorTerm exclSet T tauCap e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold globalProjectiveErrorTerm
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * exclSet * T := by
      have : 0 ≤ e₁ + 3 := by linarith only [hPrimeDistErrNonneg]
      have : 0 ≤ exclSet := by linarith only [hundred_le_max_bound]
      positivity
    linarith only [hFiberErrNonneg, this]
  have hLowerBoundLeFinsetInf : 10 ^ 6 ≤ exclSet ^ 2 * T := by nlinarith only [hundred_le_max_bound, hT]
  have hD : radialNorm ((E₁.h w.W.mass).evaluationFiber ((0 : L), (1 : L))) ^ 2 = radialNorm (E₁.toDivisorFiltrationData.divisorFiltration.evaluationFiber ((0 : L), (1 : L))) ^ 2 := rfl
  rw [← hD] at hnc
  have hA : (radialNorm ((E₁.h w.W.mass).evaluationFiber ((0 : L), (1 : L))) ^ 2 - radialNorm (D.divisorFiltration.evaluationFiber ((0 : L), (1 : L))) ^ 2) / 2 -
      radialNorm y ^ 2 ≤ D.divisorFiltration.finiteJetPairing (toF (upperUnipotentShearMatrix (indexedStep • u))) y (filtrationRankCutoff exclSet T) := hnc
  have hG : 2 * k * galoisPairingTarget n b j indexedStep A₀ t - globalProjectiveErrorTerm exclSet T tauCap e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      radialNorm ((E₁.h w.W.mass).evaluationFiber ((0 : L), (1 : L))) ^ 2 - radialNorm (D.divisorFiltration.evaluationFiber ((0 : L), (1 : L))) ^ 2 := hPairingComparison
  refine ⟨y, hyI, hApproximationIdentity, ?_⟩
  linarith only [hG, hA, hApproxNormSqLe, hNextHoldEBudgetLe, hLowerBoundLeFinsetInf]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.InftyNodePairing
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Unimodular 2x2 matrix over the ring of integers whose first-row kernel is the point at infinity. -/
def inftyNodeMatrix : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0]

theorem toF_inftyNodeMatrix_eq : (toF (inftyNodeMatrix (L := L)) : Matrix (Fin 2) (Fin 2) L) = PolynomialFiltrations.projectiveChartMatrix (OnePoint.infty : OnePoint L) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toF, inftyNodeMatrix, PolynomialFiltrations.projectiveChartMatrix]

private theorem infty_node_matrix_entry_bound (i l : Fin 2) : ∃ x : ℤ, inftyNodeMatrix (L := L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨0, by simp [inftyNodeMatrix], by omega⟩
  · exact ⟨1, by simp [inftyNodeMatrix], by omega⟩
  · exact ⟨-1, by simp [inftyNodeMatrix], by omega⟩
  · exact ⟨0, by simp [inftyNodeMatrix], by omega⟩

private theorem int_node_matrix_entry_bound (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, upperUnipotentShearMatrix ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [upperUnipotentShearMatrix], by omega⟩
  · exact ⟨-c, by simp [upperUnipotentShearMatrix], by simp⟩
  · exact ⟨0, by simp [upperUnipotentShearMatrix], by omega⟩
  · exact ⟨1, by simp [upperUnipotentShearMatrix], by omega⟩

private theorem house_int_cast_natAbs (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

/-- Extends a projective node family by appending the infinity node matrix and a given filtration. -/
private def snocInftyNodeData (w : ShuktaAnalyticData L) {k : ℕ} (cN : Fin k → ℤ) (D : PolynomialFiltrations.DivisorFiltrationData w.W.M k)
    (hg : ∀ v, D.g v = toF (upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L))) (y : w.W.M.F) {R₁ : ℕ} (hyI : IsBoundedIntegralFiltration y R₁) :
    PolynomialFiltrations.DivisorFiltrationData w.W.M (k + 1) where
  g := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) L) D.g (toF (inftyNodeMatrix (L := L)))
  det v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [toF_inftyNodeMatrix_eq, PolynomialFiltrations.projectiveChartMatrix, Matrix.det_fin_two]
    · simpa using D.det v
  pairwise_distinct_directions := by
    intro v v'
    refine Fin.lastCases ?_ (fun u => ?_) v <;> refine Fin.lastCases ?_ (fun u' => ?_) v' <;> intro h
    · exact absurd rfl h
    · simp [hg, toF_inftyNodeMatrix_eq, PolynomialFiltrations.projectiveChartMatrix, upperUnipotentShearMatrix]
    · simp [hg, toF_inftyNodeMatrix_eq, PolynomialFiltrations.projectiveChartMatrix, upperUnipotentShearMatrix]
    · simpa using D.pairwise_distinct_directions (fun e => h (by rw [e]))
  z := Fin.snoc (α := fun _ => w.W.M.F) D.z y
  R := Fin.snoc (α := fun _ => ℕ) D.R R₁
  int v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simpa using hyI
    · simpa using D.int v

/-- Extends integral node matrix data by appending the infinity node matrix and an approximating filtration. -/
private def snocInftyIntegralData (w : ShuktaAnalyticData L) {k : ℕ} (cN : Fin k → ℤ) (D : PolynomialFiltrations.DivisorFiltrationData w.W.M k)
    (hg : ∀ v, D.g v = toF (upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.IsFinitelyGeneratedFiltration (D.z v)) (hk : 1 ≤ k)
    (y : w.W.M.F) (hyf : w.IsFinitelyGeneratedFiltration y) {R₁ : ℕ} (hyI : IsBoundedIntegralFiltration y R₁) : w.IntegralNumberFieldNodeFamily (k + 1) where
  toDivisorFiltrationData := snocInftyNodeData w cN D hg y hyI
  integralNodeMatrices := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) (𝓞 L)) (fun v => upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L)) inftyNodeMatrix
  cast v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [snocInftyNodeData]
    · simp [snocInftyNodeData, hg]
  one v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [inftyNodeMatrix, Matrix.det_fin_two]
    · simp [upperUnipotentShearMatrix, Matrix.det_fin_two]
  fin v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simpa [snocInftyNodeData] using hyf
    · simpa [snocInftyNodeData] using hfin v
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    have hSizeComparedToOne : 1 ≤ ∑ v, ((cN v).natAbs + 1) := le_trans (by omega) (Finset.single_le_sum
      (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
    refine Fin.lastCases ?_ (fun v => ?_) v
    · obtain ⟨x, hx, hx1⟩ := infty_node_matrix_entry_bound (L := L) i l
      simp only [Fin.snoc_last]
      rw [hx, house_int_cast_natAbs]
      exact_mod_cast hx1.trans hSizeComparedToOne
    · obtain ⟨x, hx, hxc⟩ := int_node_matrix_entry_bound (L := L) (cN v) i l
      simp only [Fin.snoc_castSucc]
      rw [hx, house_int_cast_natAbs]
      have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
        (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
      exact_mod_cast h1

private theorem exceptional_prime_weight_le_quarter (w : ShuktaAnalyticData L) {ω : PrimeWeightDistribution} {m : ℕ} (E : w.IntegralNumberFieldNodeFamily m) {T X : ℝ} (hT : 100 ≤ T)
    (hFiveHundredLeX : 500 ≤ X) (hImageOrSizeBound : T ≤ X) (hAggregateEquality : (E.totalWindowRadius : ℝ) ≤ X) (hFiberWitnessBounds : ∑ v, w.numberFieldFiltrationDegree (E.z v) ≤ X)
    (hLogHBound : Real.log (E.H : ℝ) ≤ X + X ^ 2) (data_const_le_T : w.fieldConstant ≤ T) (hBasisCardLeT : (Fintype.card w.D : ℝ) ≤ T)
    (hΛ : X ^ 90 ≤ ω.Λ) : 2 * (Fintype.card w.D : ℝ) * integralNodeErrorWeight w E / ω.Λ ≤ 1 / 4 := by
  have hRadiusCastNonneg : (0 : ℝ) ≤ (E.totalWindowRadius : ℝ) := Nat.cast_nonneg _
  have hSizeComparedToOne : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have hLogFactorNonneg : 0 ≤ Real.log (2 * (E.H : ℝ) * (E.totalWindowRadius : ℝ)) := by
    rcases eq_or_lt_of_le hRadiusCastNonneg with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
    · have h1 : (1 : ℝ) ≤ (E.totalWindowRadius : ℝ) := by
        have : 0 < E.totalWindowRadius := by exact_mod_cast h0
        exact_mod_cast this
      exact Real.log_nonneg (by nlinarith only [h1, hSizeComparedToOne])
  have hCoordinateCountBound : Real.log (2 * (E.H : ℝ) * (E.totalWindowRadius : ℝ)) ≤ 2 * X ^ 2 := by
    rcases eq_or_lt_of_le hRadiusCastNonneg with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
      positivity
    · rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) (by linarith only [hSizeComparedToOne])]
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have h3 := Real.log_le_sub_one_of_pos h0
      nlinarith only [h2, h3, hLogHBound, hAggregateEquality, hFiveHundredLeX]
  have hQuantityNonneg : 0 ≤ X := by linarith only [hFiveHundredLeX]
  have hSupportingCondition : 0 ≤ (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.totalWindowRadius : ℝ)) := by positivity
  have hA : (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.totalWindowRadius : ℝ)) ≤ X ^ 2 * (2 * X ^ 2) :=
    (mul_le_mul_of_nonneg_left hCoordinateCountBound (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hRadiusCastNonneg hAggregateEquality 2) (by positivity))
  have hLogErrorTermLe : w.fieldConstant * (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.totalWindowRadius : ℝ)) ≤ X * (2 * X ^ 4) := by
    rw [mul_assoc]
    have h1 := mul_le_mul_of_nonneg_right data_const_le_T hSupportingCondition
    have h2 := mul_le_mul hImageOrSizeBound (show (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.totalWindowRadius : ℝ)) ≤ 2 * X ^ 4 by
      nlinarith only [hA]) hSupportingCondition hQuantityNonneg
    linarith only [h1, h2]
  have hI : ∑ v, w.numberFieldFiltrationDegree (E.z v) + w.fieldConstant * (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.totalWindowRadius : ℝ)) ≤
      X + 2 * X ^ 5 := by nlinarith only [hLogErrorTermLe, hFiberWitnessBounds]
  have hE : integralNodeErrorWeight w E = 2 * (E.totalWindowRadius : ℝ) * (∑ v, w.numberFieldFiltrationDegree (E.z v) +
      w.fieldConstant * (E.totalWindowRadius : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.totalWindowRadius : ℝ))) := rfl
  have hB1 : integralNodeErrorWeight w E ≤ 2 * X * (X + 2 * X ^ 5) := by
    rw [hE]
    have h1 := mul_le_mul_of_nonneg_left hI (show 0 ≤ 2 * (E.totalWindowRadius : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right (show 2 * (E.totalWindowRadius : ℝ) ≤ 2 * X by linarith only [hAggregateEquality])
      (show 0 ≤ X + 2 * X ^ 5 by positivity)
    linarith only [h1, h2]
  have hChosenConstantNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hRelTendstoZero : (Fintype.card w.D : ℝ) * integralNodeErrorWeight w E ≤ X * (2 * X * (X + 2 * X ^ 5)) :=
    (mul_le_mul_of_nonneg_left hB1 hChosenConstantNonneg).trans
      (mul_le_mul_of_nonneg_right (hBasisCardLeT.trans hImageOrSizeBound) (by positivity))
  have hPolyBoundLeXPow8 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) ≤ X ^ 8 := by
    have h7 : 0 ≤ X ^ 7 := by positivity
    have hMaskWidthLe : X ^ 3 ≤ X ^ 7 := pow_le_pow_right₀ (by linarith only [hFiveHundredLeX]) (by norm_num)
    have e1 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) = 16 * X ^ 3 + 32 * X ^ 7 := by ring
    have e2 : X ^ 8 = X * X ^ 7 := by ring
    rw [e1, e2]
    nlinarith only [h7, hMaskWidthLe, hFiveHundredLeX]
  have hPow8LePow90 : X ^ 8 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [hFiveHundredLeX]) (by norm_num)
  rw [div_le_iff₀ ω.prime_weight_normalizer_pos]
  linarith only [hRelTendstoZero, hPolyBoundLeXPow8, hPow8LePow90, hΛ]

/-- Constructs extended integral node data with the infinity node appended and small exceptional prime weight. -/
theorem exists_infty_ext_integral_node_data (w : ShuktaAnalyticData L) {ω : PrimeWeightDistribution} {k : ℕ} (cN : Fin k → ℤ) (D : PolynomialFiltrations.DivisorFiltrationData w.W.M k)
    (hg : ∀ v, D.g v = toF (upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.IsFinitelyGeneratedFiltration (D.z v)) {T R B : ℝ}
    (hT : 100 ≤ T) (hk : 3 ≤ k) (hR1 : 1 ≤ R) (hB0 : 0 ≤ B) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hD : ∀ v, w.numberFieldFiltrationDegree (D.z v) ≤ B) (log_node_abs_le_sq : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2) (data_const_le_T : w.fieldConstant ≤ T)
    (hBasisCardLeT : (Fintype.card w.D : ℝ) ≤ T) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ)
    (y : w.W.M.F) (hyf : w.IsFinitelyGeneratedFiltration y) {R₁ : ℕ} (hyI : IsBoundedIntegralFiltration y R₁) (hR₁ : (R₁ : ℝ) ≤ R) (hyh : w.numberFieldFiltrationDegree y ≤ R) :
    ∃ E : w.IntegralNumberFieldNodeFamily (k + 1), (∀ v : Fin k, E.integralNodeMatrices v.castSucc = upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L)) ∧
      E.integralNodeMatrices (Fin.last k) = inftyNodeMatrix ∧ (∀ v : Fin k, E.z v.castSucc = D.z v) ∧
      (∀ v : Fin k, E.R v.castSucc = D.R v) ∧ E.z (Fin.last k) = y ∧ E.R (Fin.last k) = R₁ ∧
      2 * (Fintype.card w.D : ℝ) * integralNodeErrorWeight w E / ω.Λ ≤ 1 / 4 := by
  set E := snocInftyIntegralData w cN D hg hfin (by omega) y hyf hyI with hEnergyDef
  refine ⟨E, fun v => by simp [hEnergyDef, snocInftyIntegralData], by simp [hEnergyDef, snocInftyIntegralData],
    fun v => by simp [hEnergyDef, snocInftyIntegralData, snocInftyNodeData], fun v => by simp [hEnergyDef, snocInftyIntegralData, snocInftyNodeData],
    by simp [hEnergyDef, snocInftyIntegralData, snocInftyNodeData], by simp [hEnergyDef, snocInftyIntegralData, snocInftyNodeData], ?_⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← hX] at hΛ
  have hIndexPos : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
  have hFiveHundredLeX : 500 ≤ X := by rw [hX]; nlinarith only [hIndexPos, hS]
  have hOneLeFourMSqWdS : ∀ y : ℝ, 0 ≤ y → y ≤ R + B + T + 100 → ((k : ℝ) + 1) * y ≤ X := fun y hy0 hy => by
    rw [hX]
    exact mul_le_mul (by linarith only) hy hy0 (by linarith only [hS])
  have hImageOrSizeBound : T ≤ X := by
    have := hOneLeFourMSqWdS T (by linarith only [hT]) (by linarith only [hR1, hB0]); nlinarith only [this, hIndexPos, hT]
  have hNodeCountLeX : (k : ℝ) ≤ X := by
    have := hOneLeFourMSqWdS 1 zero_le_one (by linarith only [hS]); linarith only [this]
  have hExtRankSumEq : (E.totalWindowRadius : ℝ) = ∑ v, (D.R v : ℝ) + R₁ := by
    simp [PolynomialFiltrations.DivisorFiltrationData.totalWindowRadius, hEnergyDef, snocInftyIntegralData, snocInftyNodeData, Fin.sum_univ_castSucc]
  have hAggregateEquality : (E.totalWindowRadius : ℝ) ≤ X := by
    have h1 : ∑ v, (D.R v : ℝ) ≤ k * R := by
      calc ∑ v, (D.R v : ℝ) ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => hR v
        _ = k * R := by simp
    have h2 := hOneLeFourMSqWdS R (by linarith only [hR1]) (by linarith only [hB0, hT])
    rw [hExtRankSumEq]
    linarith only [h1, h2, hR₁]
  have hExtHeightSumEq : ∑ v, w.numberFieldFiltrationDegree (E.z v) = ∑ v, w.numberFieldFiltrationDegree (D.z v) + w.numberFieldFiltrationDegree y := by
    simp [hEnergyDef, snocInftyIntegralData, snocInftyNodeData, Fin.sum_univ_castSucc]
  have hFiberWitnessBounds : ∑ v, w.numberFieldFiltrationDegree (E.z v) ≤ X := by
    have h1 : ∑ v, w.numberFieldFiltrationDegree (D.z v) ≤ k * B := by
      calc ∑ v, w.numberFieldFiltrationDegree (D.z v) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => hD v
        _ = k * B := by simp
    have h2 := hOneLeFourMSqWdS (R + B) (by linarith only [hR1, hB0]) (by linarith only [hT])
    rw [hExtHeightSumEq]
    nlinarith only [h1, h2, hyh, hIndexPos, hB0, hR1]
  have hHeightBound : (E.H : ℝ) ≤ k * Real.exp (T ^ 2) := by
    show (((∑ v, ((cN v).natAbs + 1) : ℕ)) : ℝ) ≤ _
    push_cast
    calc ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ ∑ _v : Fin k, Real.exp (T ^ 2) := Finset.sum_le_sum fun v _ => by
          have h1 : (0 : ℝ) < 1 + |(cN v : ℝ)| := by positivity
          have h2 := (Real.log_le_iff_le_exp h1).1 (log_node_abs_le_sq v)
          rw [Nat.cast_natAbs, Int.cast_abs]
          linarith only [h2]
      _ = k * Real.exp (T ^ 2) := by simp
  have hSizeComparedToOne : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have hLogHBound : Real.log (E.H : ℝ) ≤ X + X ^ 2 := by
    have h1 := Real.log_le_log (by linarith only [hSizeComparedToOne]) hHeightBound
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k by positivity)
    have h3 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) hImageOrSizeBound 2
    linarith only [h1, h2, h3, hNodeCountLeX]
  exact exceptional_prime_weight_le_quarter w E hT hFiveHundredLeX hImageOrSizeBound hAggregateEquality hFiberWitnessBounds hLogHBound data_const_le_T hBasisCardLeT hΛ

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.InftyNodePairing
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.InftyNodePairing
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Constructs a finitely generated filtration approximating a scaled partition filtration with explicit height and norm bounds. -/
theorem exists_approx_partition_with_norm_bound (w : ShuktaAnalyticData L) {T exclSet t : ℝ} (hT : 100 ≤ T) (hundred_le_max_bound : 100 ≤ exclSet) (data_const_le_T : w.fieldConstant ≤ T)
    (hAlmostEverywhereCondition : 1 ≤ t) (ht : t ≤ exclSet) {Θ : Type} [Fintype Θ] (Z : DigitSampleSpace → Θ) (integerNodeProjectiveConv : IsLocallyUniform Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) :
    ∃ y : w.W.M.F, w.IsFinitelyGeneratedFiltration y ∧ IsBoundedIntegralFiltration y (filtrationRankCutoff exclSet T) ∧ w.numberFieldFiltrationDegree y ≤ exclSet ^ 2 * T ^ 2 ∧
      dist y (t.toNNReal • kernelPartitionFiltration w.W Z) ≤ 3 ∧
      (∀ P ∈ w.CoordinateSubspace, dist (w.reducedSubspaceHom P y) (t.toNNReal • kernelPartitionFiltration (w.A.res P) Z) ≤ 3) ∧
      radialNorm y ^ 2 ≤ 10 * exclSet ^ 2 * T := by
  have hSummationOrLowerBound : (1 : ℝ) ≤ T := by linarith
  have hTargetNonzero : (0 : ℝ) < T := by linarith
  have hLocalDependence : Loc Z := integerNodeProjectiveConv.1
  have hFirstEntropyBound : Shukta.DigitFiltrations.H Z ≤ 2 * T := by
    rw [IsLocallyUniform.H integerNodeProjectiveConv]
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card Θ)).eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; linarith
    · exact (Real.log_le_iff_le_exp h0).mpr hΘ
  have hParameterLowerBound : Shukta.DigitFiltrations.H Z ≤ T ^ 2 := by nlinarith
  have hLogScaleLeTime : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hTargetNonzero).trans (by linarith)
  have hLogTLeExcl : Real.log t ≤ exclSet := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have log_node_abs_le_sq : Real.log (T * t) ≤ T + exclSet := by
    rw [Real.log_mul (by linarith) (by linarith)]; linarith
  have hR₀ : t * 20 * T * (1 + Real.log (T * t)) + 3 ≤ (filtrationRankCutoff exclSet T : ℝ) := by
    have h1 : t * 20 * T * (1 + Real.log (T * t)) ≤ exclSet * 20 * T * (1 + T + exclSet) := by
      have hPositiveLimitOrScale : 0 ≤ 1 + Real.log (T * t) := by
        have := Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ T * t); linarith
      calc t * 20 * T * (1 + Real.log (T * t)) ≤ exclSet * 20 * T * (1 + Real.log (T * t)) := by
            apply mul_le_mul_of_nonneg_right _ hPositiveLimitOrScale
            nlinarith
        _ ≤ exclSet * 20 * T * (1 + T + exclSet) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
    have h2 : exclSet * 20 * T * (1 + T + exclSet) + 3 ≤ exclSet ^ 2 * T ^ 2 := by
      have a1 : 20 * exclSet * T ^ 2 ≤ exclSet ^ 2 * T ^ 2 / 5 := by
        have := mul_le_mul_of_nonneg_right hundred_le_max_bound (by positivity : (0:ℝ) ≤ exclSet * T ^ 2)
        nlinarith [this]
      have a2 : 20 * exclSet ^ 2 * T ≤ exclSet ^ 2 * T ^ 2 / 5 := by
        have := mul_le_mul_of_nonneg_right hT (by positivity : (0:ℝ) ≤ exclSet ^ 2 * T)
        nlinarith [this]
      have a3 : 20 * exclSet * T + 3 ≤ exclSet ^ 2 * T ^ 2 / 5 := by
        have hbt : 10000 ≤ exclSet * T := by nlinarith
        have := mul_le_mul_of_nonneg_right hbt (by positivity : (0:ℝ) ≤ exclSet * T)
        nlinarith [this]
      nlinarith
    have h3 : exclSet ^ 2 * T ^ 2 ≤ (filtrationRankCutoff exclSet T : ℝ) := Nat.le_ceil _
    linarith
  obtain ⟨y, hf, hint, hD, hd, -, hP⟩ := exists_finitely_gen_approx_partition w hLocalDependence hSummationOrLowerBound hParameterLowerBound hAlmostEverywhereCondition hR₀
  refine ⟨y, hf, hint, ?_, hd, hP, ?_⟩
  · have hX : 0 ≤ t * T + t + 1 := by positivity
    have e1 : w.fieldConstant * (t * T + t + 1) ≤ T * (t * T + t + 1) := mul_le_mul_of_nonneg_right data_const_le_T hX
    have e2 : T * (t * T + t + 1) ≤ exclSet ^ 2 * T ^ 2 := by
      have val_table_size_le_pow : t * T ≤ exclSet * T := mul_le_mul_of_nonneg_right ht hTargetNonzero.le
      have two_mul_denom_lt_pow : exclSet * T + exclSet + 1 ≤ exclSet ^ 2 * T := by nlinarith
      nlinarith
    linarith
  · have hLineNormSq : radialNorm (kernelPartitionFiltration w.W Z) ^ 2 = Shukta.DigitFiltrations.H Z := norm_sq_partitionFiltration hLocalDependence
    have hInputPartitionNormLeScale : radialNorm (kernelPartitionFiltration w.W Z) ≤ 2 * √T := by
      have h0 : 0 ≤ radialNorm (kernelPartitionFiltration w.W Z) := dist_nonneg
      have hs : (2 * √T) ^ 2 = 4 * T := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
      nlinarith [Real.sqrt_nonneg T]
    have hny : radialNorm y ≤ 3 + t * (2 * √T) := by
      have h1 : radialNorm y ≤ dist y (t.toNNReal • kernelPartitionFiltration w.W Z) + radialNorm (t.toNNReal • kernelPartitionFiltration w.W Z) :=
        dist_triangle _ _ _
      rw [MetricCone.radial_norm_smul, Real.coe_toNNReal _ (by linarith)] at h1
      have : t * radialNorm (kernelPartitionFiltration w.W Z) ≤ t * (2 * √T) := mul_le_mul_of_nonneg_left hInputPartitionNormLeScale (by linarith)
      linarith
    have hy0 : 0 ≤ radialNorm y := dist_nonneg
    have hScaleComparisonBound : √T ^ 2 = T := Real.sq_sqrt (by linarith)
    have hb : t * (2 * √T) ≤ exclSet * (2 * √T) := mul_le_mul_of_nonneg_right ht (by positivity)
    have hsq : (3 + exclSet * (2 * √T)) ^ 2 ≤ 10 * exclSet ^ 2 * T := by
      nlinarith [Real.sqrt_nonneg T, sq_nonneg (3 - exclSet * (2 * √T)), Real.sqrt_le_sqrt (show (100:ℝ) ≤ T from hT)]
    nlinarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.InftyNodePairing
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.InftyNodePairing
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
/-- Active index set pairing active base indices with all Galois embeddings and the pivot with off-step embeddings. -/
def inftyActiveIndexSet {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] (A₀ : Finset (σ₀ ⊕ σ₁)) (j : σ₁) (indexedStep : L ≃ₐ[ℚ] L) :
    Finset (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) :=
  (A₀.image some) ×ˢ Finset.univ ∪ (Finset.univ.filter (· ≠ indexedStep)).image fun τ'' => (some (.inr j), τ'')

open Classical in
/-- Identifies the prime-fiber profile functional on the infinity active index set with the global pairing functional. -/
theorem profile_functional_eq_infty_active (hW : HasExplicitDigitIntervalCriteria) {p n : ℕ} [Fact p.Prime] {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁]
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (j : σ₁) (indexedStep : L ≃ₐ[ℚ] L)
    (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (hs : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hle : ∀ m μ, b (some (.inr j), indexedStep) m μ ≤ b (none, indexedStep) m μ) (A₀ : Finset (σ₀ ⊕ σ₁))
    (hjNotMemActive : .inr j ∉ A₀) {t : ℝ} (ht : 0 ≤ t) :
    localPairingTarget p n b (none, indexedStep) (some (.inr j), indexedStep) (inftyActiveIndexSet A₀ j indexedStep) t.toNNReal = galoisPairingTarget n b j indexedStep A₀ t := by
  have hz : ∀ α m μ, μ ∉ Set.Ioo (1 : ℝ) p → b α m μ = 0 := fun α m μ hμ => by
    by_contra h
    exact hμ (hs α m μ h)
  have hTotalValuationComparison : ∀ α, Cone.totalValuation p n (b α) = logTotalValuation n (b α) := by
    intro α
    unfold Cone.totalValuation logTotalValuation
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ShuktaAnalysis.restrictToDigitInterval_eq_self_of_support hW (hs α m), Shukta.DigitFiltrationSynthesis.digitWeightMass, ShuktaAnalysis.integral_logDigitMeasure_eq_setIntegral]
    refine ShuktaAnalysis.setIntegral_Ico_inv_mul_eq_Ioi_div fun μ hμ => ?_
    simp [hz α m μ hμ]
  have hDigitPairingTermNonneg : ∀ m, Shukta.DigitFiltrationSynthesis.digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p fun μ => b (none, indexedStep) m μ - b (some (.inr j), indexedStep) m μ)
      (ShuktaAnalysis.restrictToDigitInterval p fun μ => min t.toNNReal μ.toNNReal) =
      ∫ μ in Set.Ioi (0 : ℝ), ((b (none, indexedStep) m μ : ℝ) - b (some (.inr j), indexedStep) m μ) * min t μ / μ := by
    intro m
    rw [Shukta.DigitFiltrationSynthesis.digitWeightPairing, ShuktaAnalysis.integral_logDigitMeasure_eq_setIntegral, ShuktaAnalysis.setIntegral_Ico_inv_mul_eq_Ioi_div]
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ hμ0 => ?_
      by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
      · simp only [ShuktaAnalysis.restrictToDigitInterval, hW.1 p, Set.indicator_of_mem hμ]
        rw [NNReal.coe_sub (hle m μ), NNReal.coe_min, Real.coe_toNNReal _ ht,
          Real.coe_toNNReal _ (Set.mem_Ioi.1 hμ0).le]
      · simp [hz _ m μ hμ, ShuktaAnalysis.restrictToDigitInterval, hW.1 p, Set.indicator_of_notMem hμ]
    · intro μ hμ
      simp [ShuktaAnalysis.restrictToDigitInterval, hW.1 p, Set.indicator_of_notMem hμ]
  have hA : ∑ α ∈ inftyActiveIndexSet A₀ j indexedStep, Cone.totalValuation p n (b α) =
      ∑ γ ∈ A₀, ∑ τ' : L ≃ₐ[ℚ] L, logTotalValuation n (b (some γ, τ')) +
        ∑ τ'' ∈ Finset.univ.filter (· ≠ indexedStep), logTotalValuation n (b (some (.inr j), τ'')) := by
    unfold inftyActiveIndexSet
    rw [Finset.sum_union]
    · rw [Finset.sum_product, Finset.sum_image, Finset.sum_image]
      · congr 1
        · exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun τ _ => hTotalValuationComparison _
        · exact Finset.sum_congr rfl fun τ _ => hTotalValuationComparison _
      all_goals
        intro x _ y _ h
        simpa using h
    · rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [Finset.mem_product, Finset.mem_image] at h1 h2
      obtain ⟨⟨γ, hLimitBoundOrWitness, hγ⟩, -⟩ := h1
      obtain ⟨τ'', -, h⟩ := h2
      subst h
      simp only [Option.some.injEq] at hγ
      subst hγ
      exact hjNotMemActive hLimitBoundOrWitness
  have hsplit : ∑ τ' : L ≃ₐ[ℚ] L, logTotalValuation n (b (some (.inr j), τ')) =
      logTotalValuation n (b (some (.inr j), indexedStep)) +
        ∑ τ'' ∈ Finset.univ.filter (· ≠ indexedStep), logTotalValuation n (b (some (.inr j), τ'')) := by
    have hf : Finset.univ.filter (· ≠ indexedStep) = Finset.univ.erase indexedStep := by
      ext
      simp
    rw [hf]
    exact (Finset.add_sum_erase _ (fun τ => logTotalValuation n (b (some (.inr j), τ))) (Finset.mem_univ indexedStep)).symm
  unfold localPairingTarget galoisPairingTarget
  rw [Real.coe_toNNReal _ ht, hA, hTotalValuationComparison, hsplit]
  rw [Finset.sum_congr rfl fun m _ => hDigitPairingTermNonneg m]
  ring

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.InftyNodePairing
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.InftyNodePairing
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace InftyFiberHelpers

theorem uniform_prob_le_add_of_imp_or {A B C : DigitSampleSpace → Prop} {a c : ℝ} (h : ∀ o, A o → B o ∨ C o) (hB : uniformEventProb B ≤ a)
    (hC : uniformEventProb C ≤ c) : uniformEventProb A ≤ a + c :=
  (ShuktaAnalysis.digit_family_reduction_compat h).trans ((ShuktaAnalysis.FiniteResidueProbabilities.uniform_event_prob_union_le B C).trans (add_le_add hB hC))

theorem nodeMatrix_intCast_entry_bound (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, upperUnipotentShearMatrix ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [upperUnipotentShearMatrix], by omega⟩
  · exact ⟨-c, by simp [upperUnipotentShearMatrix], by simp⟩
  · exact ⟨0, by simp [upperUnipotentShearMatrix], by omega⟩
  · exact ⟨1, by simp [upperUnipotentShearMatrix], by omega⟩

theorem house_int_cast_eq_abs (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

def mkIntegralNodeData (w : ShuktaAnalyticData L) {k : ℕ} (cN : Fin k → ℤ) (D : PolynomialFiltrations.DivisorFiltrationData w.W.M k)
    (hg : ∀ v, D.g v = toF (upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.IsFinitelyGeneratedFiltration (D.z v)) (hk : 1 ≤ k) :
    w.IntegralNumberFieldNodeFamily k where
  toDivisorFiltrationData := D
  integralNodeMatrices v := upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L)
  cast := hg
  one v := by simp [upperUnipotentShearMatrix, Matrix.det_fin_two]
  fin := hfin
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    obtain ⟨x, hx, hxc⟩ := nodeMatrix_intCast_entry_bound (L := L) (cN v) i l
    rw [hx, house_int_cast_eq_abs]
    have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
      (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    exact_mod_cast h1

/-- Relates the radial norm of the prime-fiber Fourier kernel to the projective convolution in the algebraic closure. -/
theorem radialNorm_fourier_eq_projectiveConv (w : ShuktaAnalyticData L) (P : Nat.Primes) [Fact (P : ℕ).Prime] (C : Finset (OnePoint (ZMod P)))
    (Z : OnePoint (ZMod P) → (w.core P).W'.M.F) (r : OnePoint (ZMod P)) :
    radialNorm (realPlaceFourierKernel (P : ℕ) C Z r) = radialNorm (projectiveConv (P : ℕ) (C.map (Shukta.DigitFiltrations.primePointEmbedding (P : ℕ)))
      (fun s => (w.core P).levelSliceRel (Z (Function.invFun (Shukta.DigitFiltrations.primePointEmbedding (P : ℕ)) s))) (Shukta.DigitFiltrations.primePointEmbedding (P : ℕ) r)) := by
  rw [← ((w.core P).core_map_preserves_pairing_norm (realPlaceFourierKernel (P : ℕ) C Z r) 0).2]
  unfold realPlaceFourierKernel Core.levelSliceRel
  rw [projective_conv_map_hom]

open Classical in
theorem mem_inftyActiveIndexSet_cases {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] {A₀ : Finset (σ₀ ⊕ σ₁)} {j : σ₁} {indexedStep : L ≃ₐ[ℚ] L}
    {α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)} (h : α ∈ inftyActiveIndexSet A₀ j indexedStep) :
    (∃ γ ∈ A₀, α.1 = some γ) ∨ (α.1 = some (.inr j) ∧ α.2 ≠ indexedStep) := by
  unfold inftyActiveIndexSet at h
  rcases Finset.mem_union.1 h with h | h
  · obtain ⟨γ, hγ, he⟩ := Finset.mem_image.1 (Finset.mem_product.1 h).1
    exact Or.inl ⟨γ, hγ, he.symm⟩
  · obtain ⟨τ₂, hτ₂, rfl⟩ := Finset.mem_image.1 h
    exact Or.inr ⟨rfl, (Finset.mem_filter.1 hτ₂).2⟩

theorem none_step_not_mem_inftyActive {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] (A₀ : Finset (σ₀ ⊕ σ₁)) (j : σ₁)
    (indexedStep : L ≃ₐ[ℚ] L) : ((none : Option (σ₀ ⊕ σ₁)), indexedStep) ∉ inftyActiveIndexSet A₀ j indexedStep := fun h => by
  rcases mem_inftyActiveIndexSet_cases h with ⟨γ, -, he⟩ | ⟨he, -⟩ <;> simp at he

theorem pivot_step_not_mem_inftyActive {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] {A₀ : Finset (σ₀ ⊕ σ₁)} {j : σ₁}
    (hjNotMemActive : .inr j ∉ A₀) (indexedStep : L ≃ₐ[ℚ] L) :
    ((some (.inr j) : Option (σ₀ ⊕ σ₁)), indexedStep) ∉ inftyActiveIndexSet A₀ j indexedStep := fun h => by
  rcases mem_inftyActiveIndexSet_cases h with ⟨γ, hγ, he⟩ | ⟨-, hl⟩
  · exact hjNotMemActive (Option.some_injective _ he ▸ hγ)
  · exact hl rfl

end InftyFiberHelpers

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.InftyNodePairing
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.InftyNodePairing
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {n : ℕ} {T exclSet suppCut τ tauCap ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {indexedStep : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → 𝓞 L}
  {cN : Fin k → ℤ} {D : PolynomialFiltrations.DivisorFiltrationData w.W.M k}

open Classical in
/-- Proves the single-prime lower bound on the squared norm increment from inserting the infinity node. -/
theorem prime_fiber_infty_node_norm_sq_ge (hI : GaloisProjectiveNodeInput w ω n T exclSet suppCut τ tauCap ε e₁ R B j indexedStep b k V cN D) (h3 : 3 * τ ≤ tauCap)
    {P : Nat.Primes} (hSelectedWitnessCondition : P ∈ ω.S) (fiberCoords : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ n))
    (hResidueApproxSpecification : w.IsApproximateGaloisResidueFamily P n τ fiberCoords V) (hinj : Function.Injective fun v => (cN v : ZMod (P : ℕ)))
    (hSelectedPrimeReducedNodeDistLe : ∀ v, dist (w.reducedSubspaceHom P (D.z v)) (w.toRationalShuktaData.assembleDigitBox P n b
      (shearResidueTuple fiberCoords (none, indexedStep) (some (.inr j), indexedStep) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {t : ℝ} (hAlmostEverywhereCondition : 1 ≤ t) (ht : t ≤ exclSet) {Θ : Type} [Fintype Θ] (Z : DigitSampleSpace → Θ) (integerNodeProjectiveConv : IsLocallyUniform Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : uniformEventProb (fun o => κ (Z o) ≠ V (some (.inr j)) o) ≤ tauCap / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (hjNotMemActive : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, IsDeterminedBy (V (some γ)) Z)
    (E₁ : w.IntegralNumberFieldNodeFamily (k + 1)) (hExtMatInit : ∀ v : Fin k, E₁.integralNodeMatrices v.castSucc = upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L))
    (hExtMatLast : E₁.integralNodeMatrices (Fin.last k) = inftyNodeMatrix) (hExtFiltInit : ∀ v : Fin k, E₁.z v.castSucc = D.z v)
    (hy : dist (w.reducedSubspaceHom P (E₁.z (Fin.last k))) (t.toNNReal • kernelPartitionFiltration (w.A.res P) Z) ≤ 3)
    (hUniformPointwiseBound : ∀ hP : P ∈ w.CoordinateSubspace, ∀ nd : Fin (k + 1) → OnePoint (primeFieldAlgClosure P), Function.Injective nd →
      (∀ v, mappedFirstRowForm (w.ι P hP) (E₁.integralNodeMatrices v) (PolynomialFiltrations.toRealCoordinates (nd v)) = 0) → ∀ (z : OnePoint (primeFieldAlgClosure P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.reducedSubspaceHom P (E₁.z v)) → ∀ (s : OnePoint (primeFieldAlgClosure P)) (p : L × L), p ≠ 0 →
        radialNorm (projectiveConv (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ radialNorm ((E₁.h w.W.mass).evaluationFiber p) ^ 2 + 1) :
    2 * k * galoisPairingTarget n b j indexedStep A₀ t - globalProjectiveErrorTerm exclSet T tauCap e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      radialNorm ((E₁.h w.W.mass).evaluationFiber (0, 1)) ^ 2 - radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ^ 2 := by
  have hk := hI.hk
  have hT := hI.hT
  have hPrimeInCoordinateSupport : P ∈ w.CoordinateSubspace := hI.hω (Finset.mem_coe.2 hSelectedWitnessCondition)
  have hSupportedPrimeAtLeastSeven : 7 ≤ (P : ℕ) := ω.seven_le_supported_prime P hSelectedWitnessCondition
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hGalCardEqBasisCard : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    have h1 : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
      rw [← Nat.card_eq_fintype_card]
      exact IsGalois.card_aut_eq_finrank ℚ L
    rw [h1, Module.finrank_eq_card_basis w.b]
  have hProjectionConeOrCardBound : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    rw [Fintype.card_prod]
    push_cast
    rw [hGalCardEqBasisCard, mul_comm]
    exact hI.hcard
  have he₀ : 0 ≤ e₁ := le_trans dist_nonneg (hSelectedPrimeReducedNodeDistLe ⟨0, by omega⟩)
  have hWeightNonneg := hI.hτ
  have hTauCapNonneg : 0 ≤ tauCap := hWeightNonneg.trans hI.tau_le_tau_cap
  have hTauLeThirdCap : τ ≤ tauCap / 3 := by linarith only [h3]
  set N' : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with hPrimeNodesDef
  have hIndexedClassesInjective : Function.Injective fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a a' h => hinj (OnePoint.coe_injective h)
  have hPrimeNodesCard : N'.card = k := by
    rw [hPrimeNodesDef, Finset.card_image_of_injective _ hIndexedClassesInjective]
    simp
  have hInftyNotMemN : (OnePoint.infty : OnePoint (ZMod (P : ℕ))) ∉ N' := by simp [hPrimeNodesDef]
  have hProfileSuppPrime : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) :=
    fun α m μ h => ⟨(hI.hsupp α m μ h).1, lt_of_lt_of_le (hI.hsupp α m μ h).2 (hI.supp_cut_le_prime P hSelectedWitnessCondition)⟩
  have hJointUniformResidues : IsLocallyUniform fun o (α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => fiberCoords α o := by convert hResidueApproxSpecification.1
  obtain ⟨hcong, hnorm, -, -⟩ := shear_family_fourier_norm_bounds (w.sys P hSupportedPrimeAtLeastSeven) b N' (i := ((none : Option (σ₀ ⊕ σ₁)), indexedStep))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), indexedStep)) w.explicit_digit_interval_criteria (by linarith only [hT]) (hI.hn P hSelectedWitnessCondition)
    (by simp) hProjectionConeOrCardBound hI.hb hI.profile_le_max_bound hProfileSuppPrime hI.hint hInftyNotMemN (by rw [hPrimeNodesCard]; exact hk)
    (by rw [hPrimeNodesCard]; exact hI.profile_gap_bounds) (by linarith only [hI.hundred_le_max_bound]) fiberCoords hJointUniformResidues
  set x := shearedDigitFiltration (w.sys P hSupportedPrimeAtLeastSeven) n b fiberCoords ((none : Option (σ₀ ⊕ σ₁)), indexedStep)
    ((some (.inr j) : Option (σ₀ ⊕ σ₁)), indexedStep) with hScalarArgumentDef
  let f : σ₀ ⊕ σ₁ → Θ → 𝓞 L := fun γ θ => if h : ∃ o, Z o = θ then V (some γ) h.choose else 0
  have hf : ∀ γ ∈ A₀, ∀ o, V (some γ) o = f γ (Z o) := by
    intro γ hγ o
    have h : ∃ o', Z o' = Z o := ⟨o, rfl⟩
    simp only [f]
    rw [dif_pos h]
    exact hA γ hγ o h.choose h.choose_spec.symm
  let kappaSingleLevel : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → Θ → ZMod ((P : ℕ) ^ n) := fun α θ =>
    if α.1 = some (.inr j) then w.readIndexedCoordinate P n (α.2 • κ θ) else α.1.elim 0 fun γ => w.readIndexedCoordinate P n (α.2 • f γ θ)
  let idxType : Θ → ZMod ((P : ℕ) ^ n) := fun θ => w.readIndexedCoordinate P n (indexedStep • κ θ)
  have hPivotGalProbLe : ∀ τ'', uniformEventProb (fun o => fiberCoords (some (.inr j), τ'') o ≠ w.readIndexedCoordinate P n (τ'' • κ (Z o))) ≤ tauCap := by
    intro τ''
    refine (InftyFiberHelpers.uniform_prob_le_add_of_imp_or (B := fun o => fiberCoords (some (.inr j), τ'') o ≠ w.readIndexedCoordinate P n (τ'' • V (some (.inr j)) o))
      (C := fun o => κ (Z o) ≠ V (some (.inr j)) o) ?_ (hResidueApproxSpecification.2 _ _) hκ).trans (by linarith only [hTauLeThirdCap, hTauCapNonneg])
    intro o h
    by_contra hc
    push_neg at hc
    exact h (by rw [hc.1, hc.2])
  have hL : uniformEventProb (fun o => optionShearLinearComb fiberCoords ((none : Option (σ₀ ⊕ σ₁)), indexedStep) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), indexedStep)
      none o ≠ idxType (Z o)) ≤ tauCap := hPivotGalProbLe indexedStep
  have hAuxiliaryWitnessSpec := InftyFiberHelpers.none_step_not_mem_inftyActive A₀ j indexedStep
  have hPivotPairNotMem := InftyFiberHelpers.pivot_step_not_mem_inftyActive hjNotMemActive indexedStep
  have hActiveCoordsProbLe : ∀ α ∈ inftyActiveIndexSet A₀ j indexedStep, uniformEventProb (fun o => fiberCoords α o ≠ kappaSingleLevel α (Z o)) ≤ tauCap := by
    rintro ⟨a, τ''⟩ hα
    rcases InftyFiberHelpers.mem_inftyActiveIndexSet_cases hα with ⟨γ, hγ, ha⟩ | ⟨ha, hl⟩
    · simp only at ha
      subst ha
      have hSideCondition : (some γ : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := fun he => hjNotMemActive (Option.some_injective _ he ▸ hγ)
      have hPredCoordEq : ∀ o, kappaSingleLevel (some γ, τ'') (Z o) = w.readIndexedCoordinate P n (τ'' • V (some γ) o) := fun o => by
        simp only [kappaSingleLevel, if_neg hSideCondition, Option.elim_some]
        rw [hf γ hγ o]
      refine le_trans (ShuktaAnalysis.digit_family_reduction_compat fun o h => ?_) ((hResidueApproxSpecification.2 (some γ) τ'').trans (by linarith only [hTauLeThirdCap, hTauCapNonneg]))
      rwa [hPredCoordEq o] at h
    · simp only at ha
      subst ha
      set τ₂ := τ''
      have hPredCoordEq : ∀ o, kappaSingleLevel (some (.inr j), τ₂) (Z o) = w.readIndexedCoordinate P n (τ₂ • κ (Z o)) := fun o => by
        simp only [kappaSingleLevel, if_pos rfl]
      refine le_trans (ShuktaAnalysis.digit_family_reduction_compat fun o h => ?_) (hPivotGalProbLe τ₂)
      rwa [hPredCoordEq o] at h
  have hPositiveOrNonneg : (0 : ℝ) ≤ t := by linarith only [hAlmostEverywhereCondition]
  have hFiberInsertBound := prime_fiber_shear_insert_pairing_ge (w.sys P hSupportedPrimeAtLeastSeven) b N' (i := ((none : Option (σ₀ ⊕ σ₁)), indexedStep))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), indexedStep)) w.explicit_digit_interval_criteria (by linarith only [hT]) (hI.hn P hSelectedWitnessCondition) (by simp) hProjectionConeOrCardBound
    hI.hb hI.profile_le_max_bound hProfileSuppPrime hI.hint hInftyNotMemN (by rw [hPrimeNodesCard]; exact hk) (by rw [hPrimeNodesCard]; exact hI.profile_gap_bounds) hTauCapNonneg hI.tau_cap_small
    fiberCoords hJointUniformResidues none (by simpa [optionIntToProjectivePoint] using hInftyNotMemN) Z integerNodeProjectiveConv hΘ (inftyActiveIndexSet A₀ j indexedStep) hAuxiliaryWitnessSpec hPivotPairNotMem idxType kappaSingleLevel hL hActiveCoordsProbLe t.toNNReal
    (by rw [Real.coe_toNNReal _ hPositiveOrNonneg]; exact ht)
  have wi' := hFiberInsertBound OnePoint.infty
  have hgm := profile_functional_eq_infty_active w.explicit_digit_interval_criteria (p := (P : ℕ)) (n := n) b j indexedStep hI.hb hProfileSuppPrime (fun m μ => (hI.hint m μ).1) A₀ hjNotMemActive
    hPositiveOrNonneg
  have hgp : optionIntToProjectivePoint (P : ℕ) none = OnePoint.infty := rfl
  have hInftyFunctionalEq : localPairingTarget (P : ℕ) n b ((none : Option (σ₀ ⊕ σ₁)), indexedStep) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), indexedStep)
      (inftyActiveIndexSet A₀ j indexedStep) t.toNNReal = galoisPairingTarget n b j indexedStep A₀ t := by
    exact hgm
  rw [hInftyFunctionalEq, hPrimeNodesCard, hgp] at wi'
  have hCoreSliceShearEq : ∀ v, (w.core P).levelSliceRel (x (cN v)) = w.toRationalShuktaData.assembleDigitBox P n b (shearResidueTuple fiberCoords ((none : Option (σ₀ ⊕ σ₁)), indexedStep)
      ((some (.inr j) : Option (σ₀ ⊕ σ₁)), indexedStep) (cN v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    rw [ShuktaAnalysis.ShuktaAnalyticData.multidigit_assembly_eq_core_image w.toRationalShuktaData P hSupportedPrimeAtLeastSeven]
    rfl
  have hShearValModEq : ∀ v, x (((cN v : ZMod P)).val : ℤ) = x (cN v) := fun v =>
    hcong _ _ ((ZMod.intCast_eq_intCast_iff _ _ _).mp (by simp))
  have hTermLowerNonneg : 0 ≤ exclSet := by linarith only [hI.hundred_le_max_bound]
  have hTargetNonzero : 0 ≤ T := by linarith only [hT]
  have hx0 : radialNorm (x 0) ≤ exclSet * T := by
    have hF : (fun o α => shearResidueTuple fiberCoords ((none : Option (σ₀ ⊕ σ₁)), indexedStep)
        ((some (.inr j) : Option (σ₀ ⊕ σ₁)), indexedStep) (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) α o) =
        fun o α => fiberCoords α o := by
      funext o α
      simp [shearResidueTuple]
    have h1 := Cone.radial_norm_digit_box_le (w.sys P hSupportedPrimeAtLeastSeven) hI.hb (ϱ := exclSet.toNNReal) (F := fun o α => fiberCoords α o)
      (fun α μ _ => (Real.le_toNNReal_iff_coe_le hTermLowerNonneg).2 (hI.profile_le_max_bound α 0 μ)) (by convert hResidueApproxSpecification.1)
    have hShearZeroEqBase : x 0 = Cone.assembleDigitBox (w.sys P hSupportedPrimeAtLeastSeven) n b fun o α => fiberCoords α o := by
      rw [hScalarArgumentDef, shearedDigitFiltration, hF]
    rw [hShearZeroEqBase]
    refine h1.trans ?_
    rw [Real.coe_toNNReal _ hTermLowerNonneg]
    refine mul_le_mul_of_nonneg_left ?_ hTermLowerNonneg
    have hDigitLogNonneg : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    calc √((Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * n * Real.log ((P : ℕ) : ℝ)) ≤ √(T * T) := by
          apply Real.sqrt_le_sqrt
          rw [mul_assoc]
          exact mul_le_mul hProjectionConeOrCardBound (hI.hn P hSelectedWitnessCondition) hDigitLogNonneg hTargetNonzero
      _ = T := Real.sqrt_mul_self hTargetNonzero
  have hxs : ∀ s, radialNorm (x s) ≤ exclSet * T := by
    intro s
    have e : radialNorm (x s) = radialNorm (x 0) :=
      (pow_left_inj₀ (radial_norm_nonneg _) (radial_norm_nonneg _) two_ne_zero).1 (by rw [hnorm s, hnorm 0])
    rw [e]
    exact hx0
  have hEmbedInftyEq : Shukta.DigitFiltrations.primePointEmbedding (P : ℕ) (K := primeFieldAlgClosure P) (OnePoint.infty : OnePoint (ZMod P)) = OnePoint.infty := by
    simp [Shukta.DigitFiltrations.primePointEmbedding]
  have hIntNodeEmbedEq : ∀ v, ShuktaAnalysis.PrimeNodeReduction.intNodesToAlgClosure P cN v =
      Shukta.DigitFiltrations.primePointEmbedding (P : ℕ) ((cN v : ZMod P) : OnePoint (ZMod P)) := fun v =>
    (ShuktaAnalysis.PrimeNodeReduction.primePointEmbedding_int_cast P (cN v)).symm
  have hIntNodesInj : Function.Injective (ShuktaAnalysis.PrimeNodeReduction.intNodesToAlgClosure P cN) := fun a a' h => by
    rw [hIntNodeEmbedEq, hIntNodeEmbedEq] at h
    exact hIndexedClassesInjective ((Shukta.DigitFiltrations.primePointEmbedding (P : ℕ)).injective h)
  have hInvEmbedIntNode : ∀ v, Function.invFun (Shukta.DigitFiltrations.primePointEmbedding (P : ℕ) (K := primeFieldAlgClosure P)) (ShuktaAnalysis.PrimeNodeReduction.intNodesToAlgClosure P cN v) =
      ((cN v : ZMod P) : OnePoint (ZMod P)) := fun v => by
    rw [hIntNodeEmbedEq]; exact Function.leftInverse_invFun (Shukta.DigitFiltrations.primePointEmbedding (P : ℕ)).injective _
  have hInvEmbedInfty : Function.invFun (Shukta.DigitFiltrations.primePointEmbedding (P : ℕ) (K := primeFieldAlgClosure P)) OnePoint.infty = OnePoint.infty := by
    rw [← hEmbedInftyEq]; exact Function.leftInverse_invFun (Shukta.DigitFiltrations.primePointEmbedding (P : ℕ)).injective _
  have hBaseNodeMapEq : N'.map (Shukta.DigitFiltrations.primePointEmbedding (P : ℕ)) = Finset.univ.image (ShuktaAnalysis.PrimeNodeReduction.intNodesToAlgClosure P cN) := by
    rw [hPrimeNodesDef, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (hIntNodeEmbedEq v).symm
  have hInftyNodeMapEq : (insert OnePoint.infty N').map (Shukta.DigitFiltrations.primePointEmbedding (P : ℕ)) =
      Finset.univ.image (ShuktaAnalysis.PrimeNodeReduction.intNodesSnocInfty P cN) := by
    rw [Finset.map_insert, hBaseNodeMapEq]
    ext s
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ',
      ShuktaAnalysis.PrimeNodeReduction.intNodesSnocInfty, Fin.lastCases_castSucc, Fin.lastCases_last, hEmbedInftyEq]
    tauto
  set z : OnePoint (primeFieldAlgClosure P) → (w.A.res P).M.F :=
    Function.extend (ShuktaAnalysis.PrimeNodeReduction.intNodesToAlgClosure P cN) (fun v => w.reducedSubspaceHom P (D.z v)) 0 with hConstructedFiltrationDef
  have hz : ∀ v, z (ShuktaAnalysis.PrimeNodeReduction.intNodesToAlgClosure P cN v) = w.reducedSubspaceHom P (D.z v) := fun v => hIntNodesInj.extend_apply _ _ v
  set liftedFiltration := Function.update z OnePoint.infty (w.reducedSubspaceHom P (E₁.z (Fin.last k))) with hLiftedFiltDef
  have hIntNodesNeInfty : ∀ v, ShuktaAnalysis.PrimeNodeReduction.intNodesToAlgClosure P cN v ≠ OnePoint.infty := fun v => OnePoint.coe_ne_infty _
  have hzI : ∀ v, liftedFiltration (ShuktaAnalysis.PrimeNodeReduction.intNodesSnocInfty P cN v) = w.reducedSubspaceHom P (E₁.z v) := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [hLiftedFiltDef, ShuktaAnalysis.PrimeNodeReduction.intNodesSnocInfty]
    | cast u => simp [hLiftedFiltDef, ShuktaAnalysis.PrimeNodeReduction.intNodesSnocInfty, Function.update_of_ne (hIntNodesNeInfty u), hz, hExtFiltInit]
  set F₁ := t.toNNReal • kernelPartitionFiltration (w.core P).W' Z with hCorePartFiltDef
  set digitMonomialProduct : OnePoint (primeFieldAlgClosure P) → (w.A.res P).M.F := fun s =>
    (w.core P).levelSliceRel (extendFamilyToOnePoint x (Function.invFun (Shukta.DigitFiltrations.primePointEmbedding (P : ℕ)) s)) with hfw
  set inftyCoreNodes : OnePoint (primeFieldAlgClosure P) → (w.A.res P).M.F := fun s =>
    (w.core P).levelSliceRel (Function.update (extendFamilyToOnePoint x) OnePoint.infty F₁ (Function.invFun (Shukta.DigitFiltrations.primePointEmbedding (P : ℕ)) s))
    with hInftyCoreNodesDef
  have hBaseCoreAtNode : ∀ v, digitMonomialProduct (ShuktaAnalysis.PrimeNodeReduction.intNodesToAlgClosure P cN v) = w.toRationalShuktaData.assembleDigitBox P n b (shearResidueTuple fiberCoords
      ((none : Option (σ₀ ⊕ σ₁)), indexedStep) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), indexedStep) (cN v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    simp only [hfw, hInvEmbedIntNode]
    rw [← hCoreSliceShearEq, ← hShearValModEq]
    rfl
  have hInftyCoreInit : ∀ v, inftyCoreNodes (ShuktaAnalysis.PrimeNodeReduction.intNodesSnocInfty P cN v.castSucc) = digitMonomialProduct (ShuktaAnalysis.PrimeNodeReduction.intNodesToAlgClosure P cN v) := by
    intro v
    simp only [hInftyCoreNodesDef, hfw, ShuktaAnalysis.PrimeNodeReduction.intNodesSnocInfty, Fin.lastCases_castSucc, hInvEmbedIntNode]
    rw [Function.update_of_ne (OnePoint.coe_ne_infty _)]
  have hFactorZLoc : Loc Z := integerNodeProjectiveConv.1
  have hSnocInftyInj : Function.Injective (ShuktaAnalysis.PrimeNodeReduction.intNodesSnocInfty P cN) := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' => simp [ShuktaAnalysis.PrimeNodeReduction.intNodesSnocInfty] at h; exact absurd h.symm (hIntNodesNeInfty u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last => simp [ShuktaAnalysis.PrimeNodeReduction.intNodesSnocInfty] at h; exact absurd h (hIntNodesNeInfty u)
      | cast u' => simp only [ShuktaAnalysis.PrimeNodeReduction.intNodesSnocInfty, Fin.lastCases_castSucc] at h; rw [hIntNodesInj h]
  have hChosenWitnessMem : dist (projectiveConv (P : ℕ) (Finset.univ.image (ShuktaAnalysis.PrimeNodeReduction.intNodesToAlgClosure P cN)) z OnePoint.infty)
      (projectiveConv (P : ℕ) (Finset.univ.image (ShuktaAnalysis.PrimeNodeReduction.intNodesToAlgClosure P cN)) digitMonomialProduct OnePoint.infty) ≤ k * e₁ := by
    refine (dist_projective_conv_le _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => hIntNodesInj h]
    calc ∑ v, dist (z (ShuktaAnalysis.PrimeNodeReduction.intNodesToAlgClosure P cN v)) (digitMonomialProduct (ShuktaAnalysis.PrimeNodeReduction.intNodesToAlgClosure P cN v)) ≤ ∑ _v : Fin k, e₁ :=
          Finset.sum_le_sum fun v _ => by rw [hz, hBaseCoreAtNode]; exact hSelectedPrimeReducedNodeDistLe v
      _ = k * e₁ := by simp
  have hF₁ : (w.core P).levelSliceRel F₁ = t.toNNReal • kernelPartitionFiltration (w.A.res P) Z := by
    rw [hCorePartFiltDef, Core.core_map_smul, Core.core_map_partitionFiltration _ hFactorZLoc]
  have hSupportedWitnessEstimate : dist (projectiveConv (P : ℕ) (Finset.univ.image (ShuktaAnalysis.PrimeNodeReduction.intNodesSnocInfty P cN)) liftedFiltration OnePoint.infty)
      (projectiveConv (P : ℕ) (Finset.univ.image (ShuktaAnalysis.PrimeNodeReduction.intNodesSnocInfty P cN)) inftyCoreNodes OnePoint.infty) ≤ k * e₁ + 3 := by
    refine (dist_projective_conv_le _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => hSnocInftyInj h, Fin.sum_univ_castSucc]
    refine add_le_add ?_ ?_
    · calc ∑ v : Fin k, dist (liftedFiltration (ShuktaAnalysis.PrimeNodeReduction.intNodesSnocInfty P cN v.castSucc))
            (inftyCoreNodes (ShuktaAnalysis.PrimeNodeReduction.intNodesSnocInfty P cN v.castSucc)) ≤ ∑ _v : Fin k, e₁ :=
            Finset.sum_le_sum fun v _ => by rw [hzI, hInftyCoreInit, hExtFiltInit, hBaseCoreAtNode]; exact hSelectedPrimeReducedNodeDistLe v
        _ = k * e₁ := by simp
    · rw [hzI]
      simp only [hInftyCoreNodesDef, ShuktaAnalysis.PrimeNodeReduction.intNodesSnocInfty, Fin.lastCases_last, hInvEmbedInfty, Function.update_self]
      rw [hF₁]; exact hy
  have hShearPointNormLe : ∀ u, radialNorm (extendFamilyToOnePoint x u) ≤ exclSet * T := by
    intro u
    induction u using OnePoint.rec with
    | infty => simp only [extendFamilyToOnePoint, OnePoint.elim_infty]; rw [radialNorm, dist_self]; positivity
    | coe a => exact hxs _
  have hFirstEntropyBound : Shukta.DigitFiltrations.H Z ≤ 2 * T := by
    refine (entropy_le_log_fintype_card hFactorZLoc).trans ?_
    rcases eq_or_ne (Fintype.card Θ : ℝ) 0 with h0 | h0
    · rw [h0, Real.log_zero]; linarith only [hT]
    · exact (Real.log_le_log (lt_of_le_of_ne (Nat.cast_nonneg _) h0.symm) hΘ).trans (by rw [Real.log_exp])
  have hCorePartNormLe : radialNorm F₁ ≤ t * √(2 * T) := by
    rw [hCorePartFiltDef, radial_norm_smul, Real.coe_toNNReal _ hPositiveOrNonneg]
    refine mul_le_mul_of_nonneg_left ?_ hPositiveOrNonneg
    calc radialNorm (kernelPartitionFiltration (w.core P).W' Z) = √(radialNorm (kernelPartitionFiltration (w.core P).W' Z) ^ 2) := (Real.sqrt_sq (radial_norm_nonneg _)).symm
      _ = √(Shukta.DigitFiltrations.H Z) := by rw [norm_sq_partitionFiltration hFactorZLoc]
      _ ≤ √(2 * T) := Real.sqrt_le_sqrt hFirstEntropyBound
  have hBaseFourierNormLe : radialNorm (realPlaceFourierKernel (P : ℕ) N' (extendFamilyToOnePoint x) OnePoint.infty) ≤ k * (exclSet * T) := by
    refine (ShuktaAnalysis.PrimeNodeReduction.radialNorm_fourier_kernel_le_sum _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun u _ => hShearPointNormLe u).trans ?_
    rw [hPrimeNodesCard, nsmul_eq_mul]
  have hExtFourierNormLe : radialNorm (realPlaceFourierKernel (P : ℕ) (insert OnePoint.infty N') (Function.update (extendFamilyToOnePoint x) OnePoint.infty F₁)
      OnePoint.infty) ≤ k * (exclSet * T) + t * √(2 * T) := by
    refine (ShuktaAnalysis.PrimeNodeReduction.radialNorm_fourier_kernel_le_sum _ _ _).trans ?_
    rw [Finset.sum_insert hInftyNotMemN, Function.update_self, add_comm]
    refine add_le_add ?_ hCorePartNormLe
    refine (Finset.sum_le_card_nsmul N' _ (exclSet * T) fun u hu => ?_).trans ?_
    · rw [Function.update_of_ne (by rintro rfl; exact hInftyNotMemN hu)]; exact hShearPointNormLe u
    · rw [hPrimeNodesCard, nsmul_eq_mul]
  have hBaseFourierNormEq : radialNorm (realPlaceFourierKernel (P : ℕ) N' (extendFamilyToOnePoint x) OnePoint.infty) =
      radialNorm (projectiveConv (P : ℕ) (Finset.univ.image (ShuktaAnalysis.PrimeNodeReduction.intNodesToAlgClosure P cN)) digitMonomialProduct OnePoint.infty) := by
    rw [InftyFiberHelpers.radialNorm_fourier_eq_projectiveConv w P, hBaseNodeMapEq, hEmbedInftyEq]
  have hExtFourierNormEq : radialNorm (realPlaceFourierKernel (P : ℕ) (insert OnePoint.infty N') (Function.update (extendFamilyToOnePoint x) OnePoint.infty F₁)
      OnePoint.infty) = radialNorm (projectiveConv (P : ℕ) (Finset.univ.image (ShuktaAnalysis.PrimeNodeReduction.intNodesSnocInfty P cN)) inftyCoreNodes OnePoint.infty) := by
    rw [InftyFiberHelpers.radialNorm_fourier_eq_projectiveConv w P, hInftyNodeMapEq, hEmbedInftyEq]
  rw [hBaseFourierNormEq, hExtFourierNormEq] at wi'
  rw [hBaseFourierNormEq] at hBaseFourierNormLe
  rw [hExtFourierNormEq] at hExtFourierNormLe
  set E := InftyFiberHelpers.mkIntegralNodeData w cN D hI.hg hI.hfin (by omega) with hEnergyDef
  have hCoordinateFormula : ∀ v, mappedFirstRowForm (w.ι P hPrimeInCoordinateSupport) (E.integralNodeMatrices v) (PolynomialFiltrations.toRealCoordinates (ShuktaAnalysis.PrimeNodeReduction.intNodesToAlgClosure P cN v)) = 0 := by
    intro v
    simp [hEnergyDef, InftyFiberHelpers.mkIntegralNodeData, ShuktaAnalysis.PrimeNodeReduction.intNodesToAlgClosure, mappedFirstRowForm, PolynomialFiltrations.toRealCoordinates, upperUnipotentShearMatrix]
  have hInftyExtKernel : ∀ v, mappedFirstRowForm (w.ι P hPrimeInCoordinateSupport) (E₁.integralNodeMatrices v) (PolynomialFiltrations.toRealCoordinates (ShuktaAnalysis.PrimeNodeReduction.intNodesSnocInfty P cN v)) = 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => rw [hExtMatLast]; simp [ShuktaAnalysis.PrimeNodeReduction.intNodesSnocInfty, mappedFirstRowForm, PolynomialFiltrations.toRealCoordinates, inftyNodeMatrix]
    | cast u => rw [hExtMatInit]; simp [ShuktaAnalysis.PrimeNodeReduction.intNodesSnocInfty, ShuktaAnalysis.PrimeNodeReduction.intNodesToAlgClosure, mappedFirstRowForm, PolynomialFiltrations.toRealCoordinates, upperUnipotentShearMatrix]
  have hBaseGlobalNormSqLe : radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ^ 2 ≤
      radialNorm (projectiveConv (P : ℕ) (Finset.univ.image (ShuktaAnalysis.PrimeNodeReduction.intNodesToAlgClosure P cN)) z OnePoint.infty) ^ 2 :=
    (projectiveConv_norm_sq_prime_comparison w ω hI.hω E).1 P hPrimeInCoordinateSupport (ShuktaAnalysis.PrimeNodeReduction.intNodesToAlgClosure P cN) hIntNodesInj hCoordinateFormula z hz OnePoint.infty (0, 1)
      (by simp)
  have hExtConvUpper := hUniformPointwiseBound hPrimeInCoordinateSupport (ShuktaAnalysis.PrimeNodeReduction.intNodesSnocInfty P cN) hSnocInftyInj hInftyExtKernel liftedFiltration hzI OnePoint.infty (0, 1) (by simp)
  set projConvNorm := radialNorm (projectiveConv (P : ℕ) (Finset.univ.image (ShuktaAnalysis.PrimeNodeReduction.intNodesSnocInfty P cN)) liftedFiltration OnePoint.infty)
  set extCoreConvNorm := radialNorm (projectiveConv (P : ℕ) (Finset.univ.image (ShuktaAnalysis.PrimeNodeReduction.intNodesSnocInfty P cN)) inftyCoreNodes OnePoint.infty)
  set hSecondFiltrationCompatibility := radialNorm (projectiveConv (P : ℕ) (Finset.univ.image (ShuktaAnalysis.PrimeNodeReduction.intNodesToAlgClosure P cN)) z OnePoint.infty)
  set baseCoreConvNorm := radialNorm (projectiveConv (P : ℕ) (Finset.univ.image (ShuktaAnalysis.PrimeNodeReduction.intNodesToAlgClosure P cN)) digitMonomialProduct OnePoint.infty)
  have hCombinedProfileOrPowerBound : extCoreConvNorm - (k * e₁ + 3) ≤ projConvNorm := by
    have := dist_triangle (projectiveConv (P : ℕ) (Finset.univ.image (ShuktaAnalysis.PrimeNodeReduction.intNodesSnocInfty P cN)) inftyCoreNodes OnePoint.infty)
      (projectiveConv (P : ℕ) (Finset.univ.image (ShuktaAnalysis.PrimeNodeReduction.intNodesSnocInfty P cN)) liftedFiltration OnePoint.infty) 0
    rw [dist_comm] at hSupportedWitnessEstimate
    simp only [projConvNorm, extCoreConvNorm, radialNorm] at this ⊢
    linarith
  have hBudgetSlack : hSecondFiltrationCompatibility ≤ baseCoreConvNorm + k * e₁ := by
    have := dist_triangle (projectiveConv (P : ℕ) (Finset.univ.image (ShuktaAnalysis.PrimeNodeReduction.intNodesToAlgClosure P cN)) z OnePoint.infty)
      (projectiveConv (P : ℕ) (Finset.univ.image (ShuktaAnalysis.PrimeNodeReduction.intNodesToAlgClosure P cN)) digitMonomialProduct OnePoint.infty) 0
    simp only [hSecondFiltrationCompatibility, baseCoreConvNorm, radialNorm] at this ⊢
    linarith
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hQ : 0 ≤ exclSet * T := by positivity
  have hScaleComparisonBound : √(2 * T) ≤ T := by
    rw [Real.sqrt_le_left hTargetNonzero]; nlinarith only [hT]
  have hCombinedNormSumLe : (k : ℝ) * (exclSet * T) + t * √(2 * T) ≤ 2 * k * (exclSet * T) := by
    have : t * √(2 * T) ≤ exclSet * T := mul_le_mul ht hScaleComparisonBound (Real.sqrt_nonneg _) hTermLowerNonneg
    nlinarith only [this, hK, hQ]
  have hδ : (k : ℝ) * e₁ + 3 ≤ k * (e₁ + 3) := by nlinarith only [hK]
  have hExtNormSqLower := ShuktaAnalysis.PrimeNodeReduction.sq_sub_two_mul_le_sq_of_sub_le (radial_norm_nonneg _) (radial_norm_nonneg _) (by positivity) hCombinedProfileOrPowerBound hExtFourierNormLe
  have hBaseNormSqUpper := ShuktaAnalysis.PrimeNodeReduction.sq_le_sq_add_two_mul_of_le_add (radial_norm_nonneg _) hBudgetSlack hBaseFourierNormLe (by positivity)
  have h1 : 2 * ((k : ℝ) * (exclSet * T) + t * √(2 * T)) * (k * e₁ + 3) ≤ 4 * k ^ 2 * (e₁ + 3) * (exclSet * T) := by
    have := mul_le_mul hCombinedNormSumLe hδ (by positivity) (by positivity)
    nlinarith only [this]
  have h2' : ((k : ℝ) * e₁) ^ 2 ≤ k ^ 2 * (e₁ + 3) * (exclSet * T) := by
    have hLowerBoundLeFinsetInf : exclSet ≤ exclSet * T := by nlinarith only [hT, hI.hundred_le_max_bound]
    have : e₁ * e₁ ≤ (e₁ + 3) * (exclSet * T) := mul_le_mul (by linarith) (hI.he₁.trans hLowerBoundLeFinsetInf) he₀ (by linarith)
    have hCastUpper : (0 : ℝ) ≤ k ^ 2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left this hCastUpper]
  have hPullbackComparison : 2 * ((k : ℝ) * (exclSet * T)) * (k * e₁) ≤ 2 * k ^ 2 * (e₁ + 3) * (exclSet * T) := by
    have : (k : ℝ) ^ 2 * e₁ * (exclSet * T) ≤ k ^ 2 * (e₁ + 3) * (exclSet * T) := by
      have := mul_le_mul_of_nonneg_left (by linarith : e₁ ≤ e₁ + 3) (by positivity : (0 : ℝ) ≤ k ^ 2 * (exclSet * T))
      linarith only [this]
    linarith only [this]
  have hExclusionSqErrorNonneg : 0 ≤ 10 * exclSet ^ 2 * T := by positivity
  have hExclusionLinearErrorNonneg : 0 ≤ (k : ℝ) ^ 2 * (e₁ + 3) * (exclSet * T) := by positivity
  unfold globalProjectiveErrorTerm
  linarith only [hExtConvUpper, hBaseGlobalNormSqLe, hExtNormSqLower, hBaseNormSqUpper, wi', h1, h2', hPullbackComparison, hExclusionSqErrorNonneg, hExclusionLinearErrorNonneg]

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.InftyNodePairing
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.InftyNodeExt
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis ShuktaAnalysis.Field.GaloisShuktaAnalysis.InftyNodePairing

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {n : ℕ} {T exclSet suppCut τ tauCap ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {indexedStep : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → 𝓞 L}
  {cN : Fin k → ℤ} {D : PolynomialFiltrations.DivisorFiltrationData w.W.M k}

theorem node_data_ext {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {m : ℕ} (D₁ D₂ : PolynomialFiltrations.DivisorFiltrationData M m) (hg : D₁.g = D₂.g)
    (hz : D₁.z = D₂.z) (hR : D₁.R = D₂.R) : D₁ = D₂ := by
  cases D₁; cases D₂; cases hg; cases hz; cases hR; rfl

open Classical in
theorem insert_node_norm_sq_lower_bound (hI : GaloisProjectiveNodeInput w ω n T exclSet suppCut τ tauCap ε e₁ R B j indexedStep b k V cN D)
    (h3 : 3 * τ ≤ tauCap)
    {t : ℝ} (hAlmostEverywhereCondition : 1 ≤ t) (ht : t ≤ exclSet) {Θ : Type} [Fintype Θ] (Z : DigitSampleSpace → Θ) (integerNodeProjectiveConv : IsLocallyUniform Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : uniformEventProb (fun o => κ (Z o) ≠ V (some (.inr j)) o) ≤ tauCap / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (hjNotMemActive : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, IsDeterminedBy (V (some γ)) Z) :
    ∃ y : w.W.M.F, IsBoundedIntegralFiltration y (filtrationRankCutoff exclSet T) ∧ dist y (t.toNNReal • kernelPartitionFiltration w.W Z) ≤ 3 ∧
      radialNorm y ^ 2 ≤ globalProjectiveErrorTerm exclSet T tauCap e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ∧
      ∀ extNodeData : PolynomialFiltrations.DivisorFiltrationData w.W.M (k + 1), (∀ v : Fin k, extNodeData.g v.castSucc = D.g v) →
        (∀ v : Fin k, extNodeData.z v.castSucc = D.z v) → (∀ v : Fin k, extNodeData.R v.castSucc = D.R v) →
        extNodeData.g (Fin.last k) = PolynomialFiltrations.projectiveChartMatrix (OnePoint.infty : OnePoint L) → extNodeData.z (Fin.last k) = y →
        extNodeData.R (Fin.last k) = filtrationRankCutoff exclSet T →
        2 * k * galoisPairingTarget n b j indexedStep A₀ t -
            globalProjectiveErrorTerm exclSet T tauCap e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
          radialNorm (extNodeData.divisorFiltration.evaluationFiber (0, 1)) ^ 2 - radialNorm (D.divisorFiltration.evaluationFiber (0, 1)) ^ 2 := by
  classical
  have hT := hI.hT
  have hIndexPos : 0 < k := by have := hI.hk; omega
  have hScaleProductBound : (3 : ℝ) ≤ k := by exact_mod_cast hI.hk
  have idempotent_sub_one_mem_prime_pow : ε < 1 := by
    by_contra h
    push_neg at h
    have h1 := hI.hε
    nlinarith
  have hPrimeDistErrNonneg : 0 ≤ e₁ := by
    obtain ⟨P, hP, hQ⟩ := PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exists ω (hI.node_prime_approx ⟨0, hIndexPos⟩) idempotent_sub_one_mem_prime_pow
    obtain ⟨E, hE⟩ := hI.exists_mod_approx P hP
    exact dist_nonneg.trans (hQ E hE)
  obtain ⟨y, hyf, hyI, hyh, hdy, hPlaceCompat, hny⟩ := exists_approx_partition_with_norm_bound w hI.hT hI.hundred_le_max_bound hI.data_const_le_T hAlmostEverywhereCondition ht Z integerNodeProjectiveConv hΘ
  have hFiberErrNonneg : 0 ≤ projectiveFanoErrorTerm exclSet T tauCap (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold projectiveFanoErrorTerm fanoBound; positivity
  have hTermLowerNonneg : 0 ≤ exclSet := by linarith [hI.hundred_le_max_bound]
  refine ⟨y, hyI, hdy, ?_, ?_⟩
  · unfold globalProjectiveErrorTerm
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * exclSet * T := by
      have : 0 ≤ e₁ + 3 := by linarith
      have : (0 : ℝ) ≤ T := by linarith
      positivity
    linarith
  intro extNodeData hMemDepthDifference hDivisorNodeValues hRMulYModPos hgl hExtFiltLast hBudgetTermNonneg
  have cutoff_sq_le_R := hI.cutoff_sq_le_R
  have hR1 : 1 ≤ R := by nlinarith [sq_nonneg (exclSet * T)]
  have hB0 : 0 ≤ B := (ShuktaAnalysis.Field.Ext.number_field_filtration_degree_nonneg _ (hI.hfin ⟨0, hIndexPos⟩)).trans (hI.hD ⟨0, hIndexPos⟩)
  have hBasisCardLeT : (Fintype.card w.D : ℝ) ≤ T := by
    have h1 := hI.hcard
    have h2 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
      exact_mod_cast Fintype.card_pos (α := Option (σ₀ ⊕ σ₁))
    have h3 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  have hR₁ : (filtrationRankCutoff exclSet T : ℝ) ≤ R := by
    unfold filtrationRankCutoff
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ exclSet ^ 2 * T ^ 2 by positivity)
    linarith
  have hFiltHeightLeR : w.numberFieldFiltrationDegree y ≤ R := by linarith
  obtain ⟨E₁, hExtMatInit, hExtMatLast, hExtFiltInit, hExtDataRankInit, hExtDataFiltLast, hExtDataRankLast, hDerivedNonnegOrComparison⟩ :=
    exists_infty_ext_integral_node_data w cN D hI.hg hI.hfin hI.hT hI.hk hR1 hB0 hI.hR hI.hD hI.log_node_abs_le_sq hI.data_const_le_T hBasisCardLeT hI.hΛ y hyf hyI hR₁ hFiltHeightLeR
  obtain ⟨-, hStructureIdentity⟩ := projectiveConv_norm_sq_prime_comparison w ω hI.hω E₁
  have hPointwiseSquaredBound := PrimeWeightDistribution.exceptional_weight_finset_forall ω Finset.univ (fun _ => ε) _ fun v _ => hI.node_prime_approx v
  have hc := PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω hI.nodes_inj_mod_most_primes hPointwiseSquaredBound) hStructureIdentity
  have hsum : (∑ _v : Fin k, ε) = k * ε := by simp
  obtain ⟨P, hSelectedWitnessCondition, ⟨hNodesModPInj, hSelectedPrimeReducedNodeDistLe⟩, hPrimeConvUpper⟩ := PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exists ω hc (by
    rw [hsum]
    have h1 := hI.hε
    have hε0 : 0 ≤ ε := by
      have h := hI.nodes_inj_mod_most_primes
      unfold PrimeWeightDistribution.HasSmallExceptionalPrimeWeight at h
      exact (Finset.sum_nonneg fun P _ => ω.nonneg P).trans h
    nlinarith)
  have hPrimeInCoordinateSupport : P ∈ w.CoordinateSubspace := hI.hω hSelectedWitnessCondition
  obtain ⟨fiberCoords, hResidueApproxSpecification⟩ := hI.exists_mod_approx P hSelectedWitnessCondition
  have key := prime_fiber_infty_node_norm_sq_ge hI h3 hSelectedWitnessCondition fiberCoords hResidueApproxSpecification hNodesModPInj (fun v => hSelectedPrimeReducedNodeDistLe v (Finset.mem_univ v) fiberCoords hResidueApproxSpecification) hAlmostEverywhereCondition ht Z
    integerNodeProjectiveConv hΘ κ hκ A₀ hjNotMemActive hA E₁ hExtMatInit hExtMatLast hExtFiltInit (by rw [hExtDataFiltLast]; exact hPlaceCompat P hPrimeInCoordinateSupport)
    (fun hP nd hnd hCoordinateFormula z hz s p hp => hPrimeConvUpper hP nd hnd hCoordinateFormula z hz s p hp)
  have hCoordinateRepresentation : E₁.toDivisorFiltrationData = extNodeData := by
    apply node_data_ext
    · funext v
      induction v using Fin.lastCases with
      | last => rw [E₁.cast, hExtMatLast, hgl, toF_inftyNodeMatrix_eq]
      | cast v => rw [E₁.cast, hExtMatInit, hMemDepthDifference, hI.hg]
    · funext v
      induction v using Fin.lastCases with
      | last => rw [hExtDataFiltLast, hExtFiltLast]
      | cast v => rw [hExtFiltInit, hDivisorNodeValues]
    · funext v
      induction v using Fin.lastCases with
      | last => rw [hExtDataRankLast, hBudgetTermNonneg]
      | cast v => rw [hExtDataRankInit, hRMulYModPos]
  have hh : E₁.h w.W.mass = extNodeData.divisorFiltration := by rw [← hCoordinateRepresentation]
  rw [hh] at key
  exact key

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.InftyNodeExt
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {n : ℕ} {T exclSet suppCut τ tauCap ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {indexedStep : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → 𝓞 L}
  {cN : Fin k → ℤ} {D : PolynomialFiltrations.DivisorFiltrationData w.W.M k}

open Classical in
/-- Constructs an approximating filtration achieving the global projective pairing lower bound at the infinity node. -/
theorem exists_infty_node_pairing_lower_bound (hI : GaloisProjectiveNodeInput w ω n T exclSet suppCut τ tauCap ε e₁ R B j indexedStep b k V cN D)
    (h3 : 3 * τ ≤ tauCap)
    {t : ℝ} (hAlmostEverywhereCondition : 1 ≤ t) (ht : t ≤ exclSet) {Θ : Type} [Fintype Θ] (Z : DigitSampleSpace → Θ) (integerNodeProjectiveConv : IsLocallyUniform Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : uniformEventProb (fun o => κ (Z o) ≠ V (some (.inr j)) o) ≤ tauCap / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (hjNotMemActive : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, IsDeterminedBy (V (some γ)) Z) :
    ∃ y : w.W.M.F, IsBoundedIntegralFiltration y (filtrationRankCutoff exclSet T) ∧ dist y (t.toNNReal • kernelPartitionFiltration w.W Z) ≤ 3 ∧
      k * galoisPairingTarget n b j indexedStep A₀ t - 2 * globalProjectiveErrorTerm exclSet T tauCap e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
        D.divisorFiltration.finiteJetPairing (PolynomialFiltrations.projectiveChartMatrix (OnePoint.infty : OnePoint L)) y (filtrationRankCutoff exclSet T) := by
  obtain ⟨y, hyI, hApproximationIdentity, hSecondFiltrationEstimate, hPairingComparison⟩ := InftyNodeExt.insert_node_norm_sq_lower_bound hI h3 hAlmostEverywhereCondition ht Z integerNodeProjectiveConv hΘ κ hκ A₀ hjNotMemActive hA
  refine ⟨y, hyI, hApproximationIdentity, ?_⟩
  have hap : ∀ v, D.g v 0 0 * PolynomialFiltrations.projectiveChartMatrix (OnePoint.infty : OnePoint L) 0 1 ≠
      D.g v 0 1 * PolynomialFiltrations.projectiveChartMatrix (OnePoint.infty : OnePoint L) 0 0 := by
    intro v
    simp [hI.hg v, toF, upperUnipotentShearMatrix, PolynomialFiltrations.projectiveChartMatrix, Matrix.map_apply]
  let extNodeData : PolynomialFiltrations.DivisorFiltrationData w.W.M (k + 1) :=
    { g := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) L) D.g (PolynomialFiltrations.projectiveChartMatrix OnePoint.infty)
      det := fun v => by
        induction v using Fin.lastCases with
        | last => simp [PolynomialFiltrations.projectiveChartMatrix, Matrix.det_fin_two]
        | cast v => simpa using D.det v
      pairwise_distinct_directions := fun v u hvu => by
        induction v using Fin.lastCases with
        | last =>
          induction u using Fin.lastCases with
          | last => exact absurd rfl hvu
          | cast u =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            intro h
            exact hap u (by linear_combination -h)
        | cast v =>
          induction u using Fin.lastCases with
          | last => simpa using hap v
          | cast u =>
            simp only [Fin.snoc_castSucc]
            exact D.pairwise_distinct_directions fun h => hvu (by rw [h])
      z := Fin.snoc (α := fun _ => w.W.M.F) D.z y
      R := Fin.snoc (α := fun _ => ℕ) D.R (filtrationRankCutoff exclSet T)
      int := fun v => by
        induction v using Fin.lastCases with
        | last => simpa using hyI
        | cast v => simpa using D.int v }
  have hp : ((0 : L), (1 : L)) ≠ 0 := by simp
  have hci := half_norm_sq_increment_sub_le_pairing D extNodeData (fun v => by simp [extNodeData]) (fun v => by simp [extNodeData])
    (fun v => by simp [extNodeData]) hp
  have hg := hPairingComparison extNodeData (fun v => by simp [extNodeData]) (fun v => by simp [extNodeData]) (fun v => by simp [extNodeData])
    (by simp [extNodeData]) (by simp [extNodeData]) (by simp [extNodeData])
  have hgl : extNodeData.g (Fin.last k) = PolynomialFiltrations.projectiveChartMatrix OnePoint.infty := by simp [extNodeData]
  have hExtFiltLast : extNodeData.z (Fin.last k) = y := by simp [extNodeData]
  have hBudgetTermNonneg : extNodeData.R (Fin.last k) = filtrationRankCutoff exclSet T := by simp [extNodeData]
  rw [hgl, hExtFiltLast, hBudgetTermNonneg] at hci
  have hy0 : 0 ≤ radialNorm y ^ 2 := sq_nonneg _
  linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.GaloisNodeAssembly
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {FirstLabelType SecondLabelType : Type} [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
  {N : ℕ} [NeZero N] {coordinateModuli : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (coordinateModuli γ)]

namespace AssemblyParamBounds

theorem exp_log_width_le_one_add {c c' : ℕ} (hc : 2000 * (c' + 100) ≤ c) : (62 + (c' + 7)) * 90 ≤ c := by
  have h1 : 62 + (c' + 7) ≤ c' + 100 := by
    rw [Nat.add_comm 62 (c' + 7), Nat.add_assoc]; exact Nat.add_le_add_left (by norm_num) c'
  have h2 : (62 + (c' + 7)) * 90 ≤ (c' + 100) * 2000 := Nat.mul_le_mul h1 (by norm_num)
  exact h2.trans (by rw [Nat.mul_comm]; exact hc)

theorem norm_sq_placed_le_target_mass_add {T β R₀ supportBits : ℝ} {c c' : ℕ} (hT : 100 ≤ T) (hOneLeScale : 1 ≤ β) (hKAddTwoLeTPow62 : supportBits + 2 ≤ T ^ 62)
    (hIndexPos : 0 ≤ supportBits) (hZeroCondition : 0 ≤ R₀) (hR0LeThreeBetaTPow6 : R₀ ≤ 3 * β * T ^ 6) (hc : 2000 * (c' + 100) ≤ c) :
    ((supportBits + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)) ^ 90 ≤ (β * T) ^ c := by
  have hPointwiseFormula : (62 + (c' + 7)) * 90 ≤ c := exp_log_width_le_one_add hc
  have hTerminalRelation : 6 ≤ c' + 6 := Nat.le_add_left 6 c'
  have hIndepReducedPair : c' ≤ c' + 6 := Nat.le_add_right c' 6
  have hTargetNonzero : (0 : ℝ) < T := by linarith
  have hSummationOrLowerBound : (1 : ℝ) ≤ T := by linarith
  have hOneLeBetaMulScaleT : 1 ≤ β * T := one_le_mul_of_one_le_of_one_le hOneLeScale hSummationOrLowerBound
  have hImageOrSizeBound : T ≤ β * T := le_mul_of_one_le_left hTargetNonzero.le hOneLeScale
  have hBetaPow6MulTPow6 : β ^ 6 * T ^ 6 = (β * T) ^ 6 := by ring
  have hBetaLeBetaPow6 : β ≤ β ^ 6 := le_self_pow₀ hOneLeScale (by norm_num)
  have hBetaSqLePow6 : β ^ 2 ≤ β ^ 6 := pow_le_pow_right₀ hOneLeScale (by norm_num)
  have hTPow6Pos : 0 < T ^ 6 := by positivity
  have hA : (β * T ^ 2) ^ 2 * T ^ 2 ≤ (β * T) ^ 6 := by
    rw [← hBetaPow6MulTPow6]
    have : (β * T ^ 2) ^ 2 * T ^ 2 = β ^ 2 * T ^ 6 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hBetaSqLePow6 hTPow6Pos.le
  have hR : R₀ ≤ 3 * (β * T) ^ 6 := by
    have : 3 * β * T ^ 6 ≤ 3 * (β * T) ^ 6 := by
      rw [← hBetaPow6MulTPow6, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBetaLeBetaPow6 hTPow6Pos.le) (by norm_num)
    exact hR0LeThreeBetaTPow6.trans this
  have hOneLeBetaTPow6 : (1 : ℝ) ≤ (β * T) ^ 6 := one_le_pow₀ hOneLeBetaMulScaleT
  have hBetaTLePow6 : β * T ≤ (β * T) ^ 6 := le_self_pow₀ hOneLeBetaMulScaleT (by norm_num)
  have hCombinedCoefficientBound : (β * T) ^ 6 ≤ (β * T) ^ (c' + 6) := pow_le_pow_right₀ hOneLeBetaMulScaleT hTerminalRelation
  have hpc : (β * T) ^ c' ≤ (β * T) ^ (c' + 6) := pow_le_pow_right₀ hOneLeBetaMulScaleT hIndepReducedPair
  have hPrimeAtLeastSeven : (β * T) ^ (c' + 7) = (β * T) ^ (c' + 6) * (β * T) := pow_succ _ _
  have hS : ((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100 ≤ (β * T) ^ (c' + 7) := by
    have hPositiveMargin : 8 * (β * T) ^ (c' + 6) ≤ (β * T) ^ (c' + 6) * (β * T) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hPrimeAtLeastSeven]; linarith
  have hS0 : 0 ≤ ((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100 := by positivity
  have hKAddTwoLeBetaTPow62 : supportBits + 2 ≤ (β * T) ^ 62 := hKAddTwoLeTPow62.trans (pow_le_pow_left₀ hTargetNonzero.le hImageOrSizeBound 62)
  have hProductEstimate : (supportBits + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100) ≤
      (β * T) ^ (62 + (c' + 7)) := by
    rw [pow_add]; exact mul_le_mul hKAddTwoLeBetaTPow62 hS hS0 (by positivity)
  calc _ ≤ ((β * T) ^ (62 + (c' + 7))) ^ 90 := pow_le_pow_left₀ (by positivity) hProductEstimate 90
    _ = (β * T) ^ ((62 + (c' + 7)) * 90) := (pow_mul _ _ _).symm
    _ ≤ (β * T) ^ c := pow_le_pow_right₀ hOneLeBetaMulScaleT hPointwiseFormula

theorem matrix_defect_le_complement {T e τ : ℝ} {c : ℕ} (hT : 100 ≤ T) (he0 : 0 < e) (hTimeErrorComparison : e ≤ 1 / T) (he : e ≤ (T ^ c)⁻¹)
    (hτ : τ ≤ (e / T) ^ 4) (hc : 900 ≤ c) : τ / 4 ≤ (T ^ 900)⁻¹ := by
  have hTargetNonzero : (0 : ℝ) < T := by linarith
  have hSummationOrLowerBound : (1 : ℝ) ≤ T := by linarith
  have hInvTBound : 1 / T ≤ 1 := by rw [div_le_one hTargetNonzero]; exact hSummationOrLowerBound
  have hEDivTLeOne : e / T ≤ 1 := (div_le_self he0.le hSummationOrLowerBound).trans (hTimeErrorComparison.trans hInvTBound)
  have h1 : (e / T) ^ 4 ≤ e / T := pow_le_of_le_one (by positivity) hEDivTLeOne (by norm_num)
  have h2 : e / T ≤ e := div_le_self he0.le hSummationOrLowerBound
  have h3 : (T ^ c)⁻¹ ≤ (T ^ 900)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hSummationOrLowerBound hc)
  linarith

theorem eight_mul_inv_pow_900_le_half {T x : ℝ} (hT : 100 ≤ T) (hx : x ≤ T) : 8 * x * (T ^ 900)⁻¹ ≤ 1 / 2 := by
  have hTargetNonzero : (0 : ℝ) < T := by linarith
  have hSummationOrLowerBound : (1 : ℝ) ≤ T := by linarith
  have hSixteenTLePow900 : 16 * T ≤ T ^ 900 :=
    calc 16 * T ≤ T * T := mul_le_mul_of_nonneg_right (by linarith) hTargetNonzero.le
      _ = T ^ 2 := (_root_.sq T).symm
      _ ≤ T ^ 900 := pow_le_pow_right₀ hSummationOrLowerBound (by norm_num)
  have hp0 : 0 < T ^ 900 := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hp0]
  linarith

theorem add_two_le_pow_62_of_le_pow_61 {T supportBits : ℝ} (hT : 100 ≤ T) (hKLeTPow61 : supportBits ≤ T ^ 61) : supportBits + 2 ≤ T ^ 62 := by
  have hTargetNonzero : (0 : ℝ) < T := by linarith
  have h1 : 100 * T ^ 61 ≤ T ^ 62 := by
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
  have h2 : (1 : ℝ) ≤ T ^ 61 := one_le_pow₀ (by linarith)
  linarith

theorem subgrad_le_of_step_shift_bound {T supportBits : ℝ} (hT : 100 ≤ T) (hKAddTwoLeTPow62 : supportBits + 2 ≤ T ^ 62) : (supportBits + 2) * (T ^ 190)⁻¹ ≤ 1 / 2 := by
  have hTargetNonzero : (0 : ℝ) < T := by linarith
  have hSummationOrLowerBound : (1 : ℝ) ≤ T := by linarith
  have hp0 : 0 < T ^ 190 := by positivity
  have hHundredLeTPow128 : 100 ≤ T ^ 128 := hT.trans (le_self_pow₀ hSummationOrLowerBound (by norm_num))
  have hsplit : T ^ 190 = T ^ 62 * T ^ 128 := by rw [← pow_add]
  have hOffDirectionBound : 2 * T ^ 62 ≤ T ^ 190 := by
    rw [hsplit]
    calc 2 * T ^ 62 ≤ T ^ 128 * T ^ 62 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = T ^ 62 * T ^ 128 := mul_comm _ _
  rw [← div_eq_mul_inv, div_le_iff₀ hp0]
  linarith

theorem log_one_add_abs_le_sq_of_le_pow_62 {T x : ℝ} (hT : 100 ≤ T) (hx : 1 + |x| ≤ T ^ 62) : Real.log (1 + |x|) ≤ T ^ 2 := by
  have hTargetNonzero : (0 : ℝ) < T := by linarith
  have hpos : 0 < 1 + |x| := by positivity
  calc Real.log (1 + |x|) ≤ Real.log (T ^ 62) := Real.log_le_log hpos hx
    _ = 62 * Real.log T := by rw [Real.log_pow]; norm_num
    _ ≤ 62 * T := by have := Real.log_le_sub_one_of_pos hTargetNonzero; linarith
    _ ≤ T * T := mul_le_mul_of_nonneg_right (by linarith) hTargetNonzero.le
    _ = T ^ 2 := (_root_.sq T).symm

end AssemblyParamBounds

open Classical in
/-- Verifies the full Galois node-pairing hypothesis package from scale parameters and prime-local node approximations. -/
theorem mk_galois_node_pairing_hypotheses {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (hScaleIntegralRegime : w.HasAccurateFieldWindow c sc g)
    (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) (cN : Fin k → ℤ)
    (hinj : Function.Injective cN) (hrange : ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1) (D : PolynomialFiltrations.DivisorFiltrationData w.W.M k)
    (hg : ∀ v, D.g v = toF (upperUnipotentShearMatrix ((cN v : ℤ) : 𝓞 L))) (hR : ∀ v, D.R v = shearProfileData.R₀) (hfin : ∀ v, w.IsFinitelyGeneratedFiltration (D.z v))
    (hD : ∀ v, w.numberFieldFiltrationDegree (D.z v) ≤ (g.β * sc.T) ^ c')
    (node_prime_approx : ∀ v, sc.ω.HasSmallExceptionalPrimeWeight (sc.T ^ 190)⁻¹ fun P =>
      ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.IsApproximateGaloisResidueFamily P sc.n (sc.τ / 4) E shearProfileData.V →
        dist (w.reducedSubspaceHom P (D.z v)) (w.toRationalShuktaData.assembleDigitBox P sc.n shearProfileData.b
          (shearResidueTuple E (none, shearProfileData.τ) (some (.inr shearProfileData.j), shearProfileData.τ) (cN v : ZMod ((P : ℕ) ^ sc.n)))) ≤
          g.β * (sc.T ^ 190)⁻¹) :
    GaloisProjectiveNodeInput w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) ((g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + shearProfileData.R₀) ((g.β * sc.T) ^ c') shearProfileData.j shearProfileData.τ shearProfileData.b k shearProfileData.V cN D ∧
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_scale
  have hTargetNonzero : (0 : ℝ) < sc.T := by linarith
  have hSummationOrLowerBound : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨⟨he, -⟩, -, hGridSpacingBound, hScalePowLeBeta, hScalePowLeLo, hScalePowLeLambda, -, -, -⟩ := hScaleIntegralRegime.1
  have hω : w.HasFiniteSupportBound sc.ω := hScaleIntegralRegime.2.2.1.prime_support_in_coordinates
  have hAnalyticConstantPowBound : w.fieldConstant ^ 10 ≤ sc.T := hScaleIntegralRegime.2.2.2
  have hSecondaryRatePos : 2 ≤ c := by omega
  have hSixtyTwoLeC : 62 ≤ c := by omega
  have hTwoHundredLeC : 200 ≤ c := by omega
  have hNineHundredLeC : 900 ≤ c := by omega
  have hc1 : 1 < c := by omega
  have hStrictNondegeneracy : 0 < g.β := g.base_scale_pos
  have hOneLeScale : 1 ≤ g.β := (one_le_pow₀ hSummationOrLowerBound).trans hScalePowLeBeta
  have hOneLeBetaMulScaleT : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeScale hSummationOrLowerBound
  have hNormScaleNonneg : 0 < shearProfileData.MatchesOrbitActivity := lt_of_lt_of_le hStrictNondegeneracy shearProfileData.beta_le_scale
  have hTPow60LeK : sc.T ^ 60 ≤ k := hk ▸ Nat.le_ceil _
  have hKLeTPow61 : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ sc.T ^ 60)
    have h2 : 100 * sc.T ^ 60 ≤ sc.T ^ 61 := by
      rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
    have h3 : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ hSummationOrLowerBound
    rw [hk]; linarith only [h1, h2, h3]
  have three_le_node_count : 3 ≤ k := by
    have h1 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ hSummationOrLowerBound (by norm_num)
    have : (3 : ℝ) ≤ k := by linarith only [h1, hTPow60LeK, hT]
    exact_mod_cast this
  have hIndexPos : 0 < k := by omega
  have hKAddTwoLeTPow62 : (k : ℝ) + 2 ≤ sc.T ^ 62 := AssemblyParamBounds.add_two_le_pow_62_of_le_pow_61 hT hKLeTPow61
  have hTPow62LeBetaTPowC : sc.T ^ 62 ≤ (g.β * sc.T) ^ c :=
    (pow_le_pow_left₀ hTargetNonzero.le (le_mul_of_one_le_left hTargetNonzero.le hOneLeScale) 62).trans (pow_le_pow_right₀ hOneLeBetaMulScaleT hSixtyTwoLeC)
  have hhi : 2 * g.β * sc.T ≤ g.β * sc.T ^ 2 := by
    have : 2 * sc.T ≤ sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) hTargetNonzero.le
    have h := mul_le_mul_of_nonneg_left this hStrictNondegeneracy.le
    rw [_root_.sq]; linarith
  obtain ⟨-, -, -, -, -, hR0LeThreeBetaTPow6, hCastUpper, -, -⟩ := ShuktaAnalysis.ScaleParamBounds.scale_param_budget_bounds (c := c) (k := k) (hi := 2 * g.β * sc.T)
    hTwoHundredLeC hT hScalePowLeBeta hNormScaleNonneg.le shearProfileData.scale_le_beta_mul_sq sc.entropy_drop_pos he hhi hTPow60LeK
  have hGridTopLtLo : g.β * Real.exp (g.K * g.η) < sc.lo := by
    have h1 : 1 < g.β * sc.T := one_lt_mul_of_le_of_lt hOneLeScale (by linarith)
    calc g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hGridSpacingBound hStrictNondegeneracy.le
      _ < (g.β * sc.T) ^ c := lt_self_pow₀ h1 hc1
      _ ≤ sc.lo := hScalePowLeLo
  have hCardinalityPos := ShuktaAnalysis.scaled_profile_family_bounds shearProfileData.prefixAggregate shearProfileData.is_step_profile shearProfileData.le_one (suppCut := sc.lo) hNormScaleNonneg.le hOneLeScale hGridTopLtLo
  have hScaleStepRel := ShuktaAnalysis.scaled_profile_family_bounds shearProfileData.prefixAggregate shearProfileData.is_step_profile shearProfileData.le_one (suppCut := g.β * sc.T + 1) (MatchesOrbitActivity := 1) zero_le_one hOneLeScale
    (by have := mul_le_mul_of_nonneg_left hGridSpacingBound hStrictNondegeneracy.le; linarith)
  have hProfileSuppLtGrid : ∀ α m μ, shearProfileData.a α m μ ≠ 0 → μ < g.β * sc.T + 1 := by
    intro α m μ hSideCondition
    refine (hScaleStepRel.2.2 α m μ ?_).2
    show (1 : ℝ).toNNReal * shearProfileData.a α m μ ≠ 0
    simpa using hSideCondition
  have hRawGapBounds : ∀ m μ, (shearProfileData.a (none, shearProfileData.τ) m μ : ℝ) - shearProfileData.a (some (.inr shearProfileData.j), shearProfileData.τ) m μ ≠ 0 →
      (0 ≤ μ ∧ μ ≤ 2 * g.β * sc.T) ∧
        g.β / sc.T ^ 2 ≤ shearProfileData.MatchesOrbitActivity * ((shearProfileData.a (none, shearProfileData.τ) m μ : ℝ) - shearProfileData.a (some (.inr shearProfileData.j), shearProfileData.τ) m μ) ∧
        shearProfileData.MatchesOrbitActivity * ((shearProfileData.a (none, shearProfileData.τ) m μ : ℝ) - shearProfileData.a (some (.inr shearProfileData.j), shearProfileData.τ) m μ) ≤ μ := by
    intro m μ hSideCondition
    obtain ⟨h1, h2⟩ := shearProfileData.scaledMidpointDistance m μ hSideCondition
    have hμ : μ < g.β * sc.T + 1 := by
      by_cases ha : shearProfileData.a (none, shearProfileData.τ) m μ = 0
      · have hb : shearProfileData.a (some (.inr shearProfileData.j), shearProfileData.τ) m μ ≠ 0 := by
          intro hb; apply hSideCondition; rw [ha, hb]; simp
        exact hProfileSuppLtGrid _ m μ hb
      · exact hProfileSuppLtGrid _ m μ ha
    have : 0 < g.β / sc.T ^ 2 := by positivity
    exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩
  have hsg := ShuktaAnalysis.scaled_profile_interlacing_and_gap (n := sc.n) (i := ((none : Option (σ₀ ⊕ σ₁)), shearProfileData.τ))
    (j := (some (Sum.inr shearProfileData.j), shearProfileData.τ)) (exclSet := g.β * sc.T ^ 2) (lo := 0) (hi := 2 * g.β * sc.T) hNormScaleNonneg hhi
    hIndexPos hCastUpper shearProfileData.int hRawGapBounds
  have hProdIndexCardLeT : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
    have hd : (Fintype.card w.D : ℝ) = Module.finrank ℚ L := by
      exact_mod_cast (Module.finrank_eq_card_basis w.b).symm
    have hg' : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
      rw [Fintype.card_eq_nat_card]; exact IsGalois.card_aut_eq_finrank ℚ L
    rw [Fintype.card_prod, Nat.cast_mul, hg', ← hd, mul_comm]
    exact shearProfileData.card
  have hundred_le_max_bound : (100 : ℝ) ≤ g.β * sc.T ^ 2 := by
    have h1 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ hSummationOrLowerBound (by norm_num)
    have h2 : sc.T ^ 2 ≤ g.β * sc.T ^ 2 := le_mul_of_one_le_left (by positivity) hOneLeScale
    linarith
  have nodes_inj_mod_most_primes : sc.ω.HasSmallExceptionalPrimeWeight (sc.T ^ 190)⁻¹ fun P => Function.Injective fun v => (cN v : ZMod P) := by
    refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono _ (PrimeWeightDistribution.exceptional_weight_zero_of_support _ fun P hP => ?_) (by positivity) fun _ _ h => h
    intro v v' hChannelOrSizeRelation
    have hLoLePrime : sc.lo ≤ (P : ℝ) := (sc.has_bounded_filtration_support P hP).1
    have hExtensionCompatibility : (k : ℝ) + 2 < ((P : ℕ) : ℝ) := by
      have h1 : sc.T ^ 62 < (g.β * sc.T) ^ c + 1 := by linarith
      have : (k : ℝ) + 2 < sc.lo + 1 := by linarith
      have hOffDirectionBound : (k : ℝ) + 2 < sc.T ^ 62 + 1 := by linarith
      have hlo : sc.T ^ 62 ≤ sc.lo := hTPow62LeBetaTPowC.trans hScalePowLeLo
      have hKAddTwoLeLo : (k : ℝ) + 2 ≤ sc.lo := hKAddTwoLeTPow62.trans hlo
      have hKAddTwoLtThree : (k : ℝ) + 2 < (k : ℝ) + 3 := by linarith
      have hKAddThreeLeTPow62 : (k : ℝ) + 3 ≤ sc.T ^ 62 := by
        have h1 : 100 * sc.T ^ 61 ≤ sc.T ^ 62 := by
          rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
        have h2 : (1 : ℝ) ≤ sc.T ^ 61 := one_le_pow₀ hSummationOrLowerBound
        linarith
      linarith
    have hKAddTwoLtPrime : (k : ℤ) + 2 < ((P : ℕ) : ℤ) := by exact_mod_cast hExtensionCompatibility
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hChannelOrSizeRelation
    have h0 : cN v' - cN v = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd hd ?_
      obtain ⟨a1, a2⟩ := hrange v
      obtain ⟨val_table_size_le_pow, two_mul_denom_lt_pow⟩ := hrange v'
      rw [abs_lt]; constructor <;> omega
    exact hinj (by omega)
  have log_node_abs_le_sq : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ sc.T ^ 2 := by
    intro v
    obtain ⟨h1, h2⟩ := hrange v
    have hNormalizationStep : -((k : ℝ) + 2) ≤ (cN v : ℝ) := by exact_mod_cast h1
    have h2' : (cN v : ℝ) ≤ -1 := by exact_mod_cast h2
    have habs : |(cN v : ℝ)| ≤ k + 2 := by rw [abs_le]; constructor <;> linarith
    have hKAddThreeLeTPow62 : (k : ℝ) + 3 ≤ sc.T ^ 62 := by
      have h1 : 100 * sc.T ^ 61 ≤ sc.T ^ 62 := by
        rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
      have h2 : (1 : ℝ) ≤ sc.T ^ 61 := one_le_pow₀ hSummationOrLowerBound
      linarith
    exact AssemblyParamBounds.log_one_add_abs_le_sq_of_le_pow_62 hT (by linarith)
  have data_const_le_T : w.fieldConstant ≤ sc.T := by
    by_cases h : 1 ≤ w.fieldConstant
    · exact (le_self_pow₀ h (by norm_num)).trans hAnalyticConstantPowBound
    · push Not at h; linarith
  have hn : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T := by
    intro P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    calc sc.n * Real.log P ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.has_bounded_filtration_support P hP).2) (Nat.cast_nonneg _)
      _ ≤ sc.T := sc.depth_mul_log_endpoint_le
  have hV : ∀ α, Loc (shearProfileData.V α) := by
    intro α
    cases α with
    | none => exact w.local_lift_modular_basis_variable 1 (X := shearProfileData.X) (shearProfileData.unitIntervalMeasure.1.comp Prod.fst)
    | some γ => exact w.local_lift_modular_basis_variable 1 (shearProfileData.uniform_coord_U γ).1
  have heq : ∀ τ', τ' ≠ shearProfileData.τ → shearProfileData.b (none, τ') = shearProfileData.b (some (.inr shearProfileData.j), τ') := by
    intro τ' h
    show (fun m μ => shearProfileData.MatchesOrbitActivity.toNNReal * shearProfileData.a (none, τ') m μ) =
      fun m μ => shearProfileData.MatchesOrbitActivity.toNNReal * shearProfileData.a (some (.inr shearProfileData.j), τ') m μ
    rw [shearProfileData.eq τ' h]
  have hExtRankInit : ∀ v, (D.R v : ℝ) ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + shearProfileData.R₀ := by
    intro v
    rw [hR v]; have : 0 ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 := by positivity
    linarith
  have he₁ : g.β * (sc.T ^ 190)⁻¹ ≤ g.β * sc.T ^ 2 :=
    mul_le_mul_of_nonneg_left ((inv_le_one_of_one_le₀ (one_le_pow₀ hSummationOrLowerBound)).trans (one_le_pow₀ hSummationOrLowerBound)) hStrictNondegeneracy.le
  have cutoff_sq_le_R : (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + shearProfileData.R₀ := by
    have := Nat.cast_nonneg (α := ℝ) shearProfileData.R₀; linarith
  have hτ : 0 ≤ sc.τ / 4 := by have := sc.mismatch_tolerance_pos; linarith
  have tau_le_tau_cap := AssemblyParamBounds.matrix_defect_le_complement hT sc.entropy_drop_pos sc.error_le_scale_bound he sc.mismatch_le_error_ratio_pow hNineHundredLeC
  exact ⟨{
    hT := hT
    hn := hn
    hcard := shearProfileData.card
    hb := hCardinalityPos.1
    hundred_le_max_bound := hundred_le_max_bound
    profile_le_max_bound := fun i m μ => (hCardinalityPos.2.1 i m μ).trans shearProfileData.scale_le_beta_mul_sq
    he₁ := he₁
    cutoff_sq_le_R := cutoff_sq_le_R
    hsupp := hCardinalityPos.2.2
    supp_cut_le_prime := fun P hP => (sc.has_bounded_filtration_support P hP).1
    hint := hsg.1
    hk := three_le_node_count
    profile_gap_bounds := hsg.2.2
    heq := heq
    hV := hV
    hω := hω
    data_const_le_T := data_const_le_T
    exists_mod_approx := ShuktaAnalyticData.exists_prime_mod_approx_for_setup hSecondaryRatePos hScaleIntegralRegime hω shearProfileData
    hτ := hτ
    tau_le_tau_cap := tau_le_tau_cap
    tau_cap_small := AssemblyParamBounds.eight_mul_inv_pow_900_le_half hT hProdIndexCardLeT
    hc := hinj
    hneg := hrange
    log_node_abs_le_sq := log_node_abs_le_sq
    nodes_inj_mod_most_primes := nodes_inj_mod_most_primes
    hg := hg
    hR := hExtRankInit
    hfin := hfin
    hD := hD
    node_prime_approx := node_prime_approx
    hε := AssemblyParamBounds.subgrad_le_of_step_shift_bound hT hKAddTwoLeTPow62
    hΛ := (AssemblyParamBounds.norm_sq_placed_le_target_mass_add hT hOneLeScale hKAddTwoLeTPow62 (Nat.cast_nonneg k) (Nat.cast_nonneg shearProfileData.R₀) hR0LeThreeBetaTPow6 hc).trans hScalePowLeLambda }, hProdIndexCardLeT⟩

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.GaloisNodeAssembly
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {n : ℕ} {T exclSet suppCut τ tauCap ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {indexedStep : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → 𝓞 L}
  {cN : Fin k → ℤ} {D : PolynomialFiltrations.DivisorFiltrationData w.W.M k}

private theorem profile_l2_energy_bounds {n : ℕ} {σ : Type} [Fintype σ] {b : σ → ℕ → ℝ → ℝ≥0} {exclSet T suppCut : ℝ}
    (profile_le_max_bound : ∀ α m μ, (b α m μ : ℝ) ≤ exclSet)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < suppCut) (hcard : (Fintype.card σ : ℝ) ≤ T)
    (hNLogUpperLeT : 1 < suppCut → n * Real.log suppCut ≤ T) (hT : 0 ≤ T) (hTermLowerNonneg : 0 ≤ exclSet) :
    0 ≤ sumLogSelfPairing n b ∧ √(sumLogSelfPairing n b) ≤ exclSet * T := by
  classical
  have hPointwiseTermControl : ∀ α m, 0 ≤ ∫ μ in Set.Ioi (0 : ℝ), (b α m μ : ℝ) * b α m μ / μ := by
    intro α m
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  have hnn : 0 ≤ sumLogSelfPairing n b := by
    unfold sumLogSelfPairing logProfilePairing
    exact Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun m _ => hPointwiseTermControl α m
  refine ⟨hnn, ?_⟩
  have hLowerBoundLeFinsetInf : 0 ≤ exclSet * T := mul_nonneg hTermLowerNonneg hT
  rw [← Real.sqrt_sq hLowerBoundLeFinsetInf]
  apply Real.sqrt_le_sqrt
  rcases le_or_gt suppCut 1 with hlo | hlo
  · have hz : ∀ α m μ, b α m μ = 0 := by
      intro α m μ
      by_contra h
      have := hsupp α m μ h
      linarith [this.1, this.2]
    have h0 : sumLogSelfPairing n b = 0 := by
      unfold sumLogSelfPairing logProfilePairing
      simp [hz]
    rw [h0]
    positivity
  · have hL : 0 ≤ Real.log suppCut := Real.log_nonneg hlo.le
    have hInvIntegrableOnIoo : MeasureTheory.IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioo 1 suppCut) := by
      have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc 1 suppCut) :=
        continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le one_pos hx.1)
      exact (hc.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have hgi : MeasureTheory.Integrable (fun μ : ℝ => exclSet ^ 2 * (Set.Ioo 1 suppCut).indicator (fun x => x⁻¹) μ)
        (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
      (((MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 hInvIntegrableOnIoo).restrict).const_mul _
    have hBoundIntegralEq : ∫ μ in Set.Ioi (0 : ℝ), exclSet ^ 2 * (Set.Ioo 1 suppCut).indicator (fun x => x⁻¹) μ =
        exclSet ^ 2 * Real.log suppCut := by
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator measurableSet_Ioo,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.2 (show Set.Ioo (1 : ℝ) suppCut ⊆ Set.Ioi 0 from fun x hx => lt_trans one_pos hx.1),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlo.le,
        integral_inv_of_pos one_pos (lt_trans one_pos hlo), div_one]
    have hint : ∀ α m, ∫ μ in Set.Ioi (0 : ℝ), (b α m μ : ℝ) * b α m μ / μ ≤ exclSet ^ 2 * Real.log suppCut := by
      intro α m
      rw [← hBoundIntegralEq]
      refine MeasureTheory.integral_mono_of_nonneg ?_ hgi ?_
      · exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ =>
          div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
      · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ => ?_
        by_cases hm : μ ∈ Set.Ioo 1 suppCut
        · simp only [Set.indicator, hm, ite_true]
          have h0 : (0 : ℝ) ≤ b α m μ := NNReal.coe_nonneg _
          have h1 := profile_le_max_bound α m μ
          have hinv : 0 ≤ μ⁻¹ := inv_nonneg.2 (le_of_lt hμ)
          have hsq : (b α m μ : ℝ) * b α m μ ≤ exclSet ^ 2 := by nlinarith
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hsq hinv
        · have hWitnessSecondCondition : b α m μ = 0 := by
            by_contra h
            exact hm (hsupp α m μ h)
          simp [Set.indicator, hm, hWitnessSecondCondition]
    have hLatBound : 0 ≤ (n : ℝ) * Real.log suppCut := mul_nonneg (Nat.cast_nonneg _) hL
    calc sumLogSelfPairing n b ≤ ∑ _α : σ, ∑ _m ∈ Finset.range n, exclSet ^ 2 * Real.log suppCut := by
          unfold sumLogSelfPairing logProfilePairing
          exact Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun m _ => hint α m
      _ = (Fintype.card σ : ℝ) * (exclSet ^ 2 * ((n : ℝ) * Real.log suppCut)) := by
          simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ T * (exclSet ^ 2 * T) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left (hNLogUpperLeT hlo) (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) hLatBound) hT
      _ = (exclSet * T) ^ 2 := by ring


private theorem prod_index_card_le_of_hyp (hI : GaloisProjectiveNodeInput w ω n T exclSet suppCut τ tauCap ε e₁ R B j indexedStep b k V cN D) :
    (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
  have hG : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, Module.finrank_eq_card_basis w.b]
  have h := hI.hcard
  rw [Fintype.card_prod, hG]
  push_cast
  linarith only [h]

/-- Bounds the total profile L2 energy and each node filtration radial norm under the Galois pairing hypotheses. -/
theorem node_filtration_norm_le_profile_l2 (hI : GaloisProjectiveNodeInput w ω n T exclSet suppCut τ tauCap ε e₁ R B j indexedStep b k V cN D) :
    0 ≤ sumLogSelfPairing n b ∧ √(sumLogSelfPairing n b) ≤ exclSet * T ∧ ∀ v, radialNorm (D.z v) ≤ √(sumLogSelfPairing n b) + e₁ := by
  classical
  have hT := hI.hT
  have hProdCardLeT := prod_index_card_le_of_hyp hI
  obtain ⟨P₀, hChosenPrimeSupported, -⟩ := PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exists ω
    (PrimeWeightDistribution.exceptional_weight_zero_of_support ω (Q := fun _ => True) fun _ _ => trivial) (by norm_num)
  have hnb := profile_l2_energy_bounds hI.profile_le_max_bound hI.hsupp hProdCardLeT (fun h1 => le_trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith only [h1]) (hI.supp_cut_le_prime P₀ hChosenPrimeSupported)) (Nat.cast_nonneg n))
    (hI.hn P₀ hChosenPrimeSupported)) (by linarith only [hT]) (by linarith only [hI.hundred_le_max_bound])
  refine ⟨hnb.1, hnb.2, ?_⟩
  intro v
  have idempotent_sub_one_mem_prime_pow : ε + ε < 1 := by
    rcases le_or_gt ε 0 with h0 | h0
    · linarith only [h0]
    · have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hI.hk
      have h5 : 5 * ε ≤ (k + 2) * ε := mul_le_mul_of_nonneg_right (by linarith only [hk']) h0.le
      linarith only [h5, hI.hε]
  obtain ⟨P, hSelectedWitnessCondition, hPrimeDistApprox, hPrimeNodesInj⟩ := PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exists ω (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω (hI.node_prime_approx v) hI.nodes_inj_mod_most_primes) idempotent_sub_one_mem_prime_pow
  obtain ⟨E, hE⟩ := hI.exists_mod_approx P hSelectedWitnessCondition
  have hd := hPrimeDistApprox E hE
  have hPrimeInCoordinateSupport : P ∈ w.CoordinateSubspace := hI.hω hSelectedWitnessCondition
  have hr : radialNorm (w.reducedSubspaceHom P (D.z v)) = radialNorm (D.z v) := (w.reduced_subspace_hom_mean_norm hPrimeInCoordinateSupport (D.z v)).2
  set X := w.toRationalShuktaData.assembleDigitBox P n b (shearResidueTuple E (none, indexedStep) (some (.inr j), indexedStep) (cN v : ZMod ((P : ℕ) ^ n))) with hX
  have hBaseCardLeNodeBound : radialNorm X ≤ √(sumLogSelfPairing n b) := by
    by_cases h7 : 7 ≤ (P : ℕ)
    · have hPrimeFactOrLogFact : Fact (P : ℕ).Prime := ⟨P.2⟩
      set N : Finset (OnePoint (ZMod (P : ℕ))) :=
        Finset.univ.image fun u : Fin k => ((cN u : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with hDiscretizationSizeDef
      have hCorrectionLinearSystem : N.card = k := by
        rw [hDiscretizationSizeDef, Finset.card_image_of_injective _ (fun x y h => hPrimeNodesInj (OnePoint.coe_injective h)),
          Finset.card_univ, Fintype.card_fin]
      have hInftyNotMemN : OnePoint.infty ∉ N := by
        simp [hDiscretizationSizeDef]
      have hProfileSuppLtPrime : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ) := fun α m μ h =>
        ⟨(hI.hsupp α m μ h).1, lt_of_lt_of_le (hI.hsupp α m μ h).2 (hI.supp_cut_le_prime P hSelectedWitnessCondition)⟩
      have hij : ((none, indexedStep) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), indexedStep) := by simp
      have hwb := shear_family_fourier_norm_bounds (w.sys P h7) b N w.explicit_digit_interval_criteria (by linarith only [hT]) (hI.hn P hSelectedWitnessCondition) hij hProdCardLeT
        hI.hb hI.profile_le_max_bound hProfileSuppLtPrime hI.hint hInftyNotMemN (by rw [hCorrectionLinearSystem]; exact hI.hk) (by rw [hCorrectionLinearSystem]; exact hI.profile_gap_bounds)
        (by linarith only [hI.hundred_le_max_bound]) E (by convert hE.1)
      have h2 := hwb.2.1 (cN v)
      rw [(localProfileNorms_eq_globalProfileNorms w.explicit_digit_interval_criteria b hI.hb hProfileSuppLtPrime).1] at h2
      have hRatioFactorization : X = (w.core P).levelSliceRel (shearedDigitFiltration (w.sys P h7) n b E (none, indexedStep) (some (.inr j), indexedStep) (cN v)) := by
        rw [hX, ShuktaAnalyticData.multidigit_assembly_eq_core_image w.toRationalShuktaData P h7]
        rfl
      rw [hRatioFactorization]
      refine le_of_eq (((w.core P).core_map_preserves_pairing_norm _ 0).2.trans ?_)
      rw [← h2, Real.sqrt_sq (radial_norm_nonneg _)]
    · have h0 : X = 0 := by
        rw [hX]
        unfold ShuktaAnalysis.ShuktaAnalyticData.assembleDigitBox
        exact finset_box_fold_eq_zero fun α _ => by simp [ShuktaAnalysis.ShuktaAnalyticData.specialFiberDigitFiltration, h7]
      rw [h0]
      exact (show radialNorm _ = (0 : ℝ) from dist_self _).le.trans (Real.sqrt_nonneg _)
  calc radialNorm (D.z v) = radialNorm (w.reducedSubspaceHom P (D.z v)) := hr.symm
    _ ≤ dist (w.reducedSubspaceHom P (D.z v)) X + radialNorm X := dist_triangle _ _ _
    _ ≤ e₁ + √(sumLogSelfPairing n b) := add_le_add hd hBaseCardLeNodeBound
    _ = √(sumLogSelfPairing n b) + e₁ := add_comm _ _

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end
