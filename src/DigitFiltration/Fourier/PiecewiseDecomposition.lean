module

public import DigitFiltration.Fourier.PartitionedKernels
public import DigitFiltration.Windows.GeometricApproximation
public import DigitFiltration.Assembly.FractionalSteps
public import DigitFiltration.Windows.AnalyticSetup
public import DigitFiltration.Windows.StandardFrames
public import DigitFiltration.Profiles.GaussianMomentBoundsPart2
public import DigitFiltration.Lifts.AdaptedResidueBases
public import DigitFiltration.Fourier.PrimePowerShearEdges
public import DigitFiltration.Assembly.TruncationAndStability
public import DigitFiltration.Assembly.ProfileOrder
public import DigitFiltration.Equivariance.PrimePowerActions
public import DigitFiltration.Projective.SlicesAndFlats

/-! Decomposes interlaced profiles into weighted steps and residual profiles and evaluates the Fourier kernel of a shear at infinity. -/

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone.PartitionedFourierApproximation
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J] {ι : Type} [Fintype ι]

theorem coe_ciInf_on_set_le_of_bound {U : Set ℝ} {f : ℝ → ℝ≥0} {t : ℝ} (ht : 0 ≤ t) (h : ∀ μ ∈ U, (f μ : ℝ) ≤ t) :
    ((⨅ μ : U, f μ : ℝ≥0) : ℝ) ≤ t := by
  rcases isEmpty_or_nonempty U with hU | ⟨⟨μ, hμ⟩⟩
  · rw [NNReal.iInf_empty]
    simpa using ht
  · exact (NNReal.coe_le_coe.2 (ciInf_le (OrderBot.bddBelow _) (⟨μ, hμ⟩ : U))).trans (h μ hμ)

theorem ciInf_on_set_le_of_mem {U : Set ℝ} {f : ℝ → ℝ≥0} {μ : ℝ} (hμ : μ ∈ U) : (⨅ μ : U, f μ : ℝ≥0) ≤ f μ :=
  ciInf_le (OrderBot.bddBelow _) (⟨μ, hμ⟩ : U)

theorem integrable_of_bounded_log_digit {f : ℝ → ℝ} (hf : Measurable f) (B : ℝ) (hB : ∀ μ, |f μ| ≤ B) :
    Integrable f (logDigitMeasure p) :=
  (integrable_const B).mono' hf.aestronglyMeasurable (.of_forall hB)

/-- On a narrow relative band, the rescaled set-weight self-pairing lies between explicit multiples of the scaled first moment. -/
theorem band_weight_pairing_between_moments {U : Set ℝ} (hU : MeasurableSet U) {lo δ' : ℝ} (hlo : 0 < lo) (base_error_le_comparison_error : 0 ≤ δ')
    (hSetContainedInBand : U ⊆ Set.Icc lo ((1 + δ') * lo)) {r : ℝ} (hr : 0 ≤ r) :
    r * digitWeightMass p (restrictedIdentityWeight U) * (1 - δ') ≤ r / ((1 + δ') * lo) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) ∧
      r / ((1 + δ') * lo) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) ≤ r * digitWeightMass p (restrictedIdentityWeight U) := by
  have hhi : 0 < (1 + δ') * lo := by positivity
  have hg : Measurable fun μ => (restrictedIdentityWeight U μ : ℝ) := (measurable_real_toNNReal.indicator hU).coe_nnreal_real
  have hb : ∀ μ, (restrictedIdentityWeight U μ : ℝ) ≤ (1 + δ') * lo := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp only [restrictedIdentityWeight, Set.indicator_of_mem hμ]
      rw [Real.coe_toNNReal _ (by linarith [(hSetContainedInBand hμ).1])]
      exact (hSetContainedInBand hμ).2
    · simp only [restrictedIdentityWeight, Set.indicator_of_notMem hμ, NNReal.coe_zero]
      exact hhi.le
  have hI1 : Integrable (fun μ => (restrictedIdentityWeight U μ : ℝ)) (logDigitMeasure p) :=
    integrable_of_bounded_log_digit hg _ fun μ => by rw [abs_of_nonneg (NNReal.coe_nonneg _)]; exact hb μ
  have hI2 : Integrable (fun μ => (restrictedIdentityWeight U μ : ℝ) * restrictedIdentityWeight U μ) (logDigitMeasure p) :=
    integrable_of_bounded_log_digit (hg.mul hg) (((1 + δ') * lo) * ((1 + δ') * lo)) fun μ => by
      rw [abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
      exact mul_le_mul (hb μ) (hb μ) (NNReal.coe_nonneg _) hhi.le
  have e1 : r * digitWeightMass p (restrictedIdentityWeight U) * (1 - δ') = ∫ μ, r * (restrictedIdentityWeight U μ : ℝ) * (1 - δ') ∂logDigitMeasure p := by
    rw [integral_mul_const, integral_const_mul]
    rfl
  have e2 : r / ((1 + δ') * lo) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) =
      ∫ μ, r / ((1 + δ') * lo) * ((restrictedIdentityWeight U μ : ℝ) * restrictedIdentityWeight U μ) ∂logDigitMeasure p := by
    rw [integral_const_mul]
    rfl
  have hFirstDerivedBound : r * digitWeightMass p (restrictedIdentityWeight U) = ∫ μ, r * (restrictedIdentityWeight U μ : ℝ) ∂logDigitMeasure p := by
    rw [integral_const_mul]
    rfl
  rw [e1, e2, hFirstDerivedBound]
  constructor
  · refine integral_mono ((hI1.const_mul r).mul_const _) (hI2.const_mul _) fun μ => ?_
    by_cases hμ : μ ∈ U
    · simp only [restrictedIdentityWeight, Set.indicator_of_mem hμ]
      have hBandLowerEndpointLePoint := (hSetContainedInBand hμ).1
      rw [Real.coe_toNNReal _ (by linarith)]
      have h1 : (1 - δ') * ((1 + δ') * lo) ≤ μ := by nlinarith [mul_nonneg (mul_self_nonneg δ') hlo.le]
      rw [div_mul_eq_mul_div, le_div_iff₀ hhi]
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hr (by linarith : (0 : ℝ) ≤ μ))]
    · simp [restrictedIdentityWeight, Set.indicator_of_notMem hμ]
  · refine integral_mono (hI2.const_mul _) (hI1.const_mul r) fun μ => ?_
    by_cases hμ : μ ∈ U
    · simp only [restrictedIdentityWeight, Set.indicator_of_mem hμ]
      have hBandLowerEndpointLePoint := (hSetContainedInBand hμ).1
      have hSetPointLeUpperEndpoint := (hSetContainedInBand hμ).2
      rw [Real.coe_toNNReal _ (by linarith)]
      rw [div_mul_eq_mul_div, div_le_iff₀ hhi]
      nlinarith [mul_le_mul_of_nonneg_left hSetPointLeUpperEndpoint (mul_nonneg hr (by linarith : (0 : ℝ) ≤ μ))]
    · simp [restrictedIdentityWeight, Set.indicator_of_notMem hμ]

theorem fourier_pairing_lower_bound (hW : HasExplicitDigitIntervalCriteria) {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {lo δ' : ℝ} (hlo : 0 < lo)
    (base_error_le_comparison_error : 0 ≤ δ') (hSetContainedInBand : U ⊆ Set.Icc lo ((1 + δ') * lo)) {m : ℕ} (hm : m < n) {v : OnePoint (ZMod p)}
    (statusFlagWeight : v ∉ N') {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0}
    (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) {extraDigitWeight : ℝ → ℝ≥0} (hExtraWeightLeDigitParameter : ∀ μ ∈ U, (extraDigitWeight μ : ℝ) ≤ μ)
    (hExtraWeightGapBound : ∀ μ ∈ U, c m μ + extraDigitWeight μ ≤ a m μ)
    (hProjectionPreserves : (∃ t : ℝ≥0, ∀ μ ∈ openDigitInterval p, extraDigitWeight μ ≤ t ∧ t ≤ a (n - 1) μ) ∨
      ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) :
    limitTowerPairing p n (a + c) (buildLocalModel m (restrictedIdentityWeight U)) + digitWeightPairing p (restrictToDigitInterval p (c m)) (restrictedIdentityWeight U) +
        ((⨅ μ : U, extraDigitWeight μ : ℝ≥0) : ℝ) * digitWeightMass p (restrictedIdentityWeight U) *
          (1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ - (2 * n + 3) * δ') ≤
      CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (assemblePrimePowerDigitFiltration S n a L ⊞₂ assemblePrimePowerDigitFiltration S n c L') (normalizedStepFourierKernel S n N' U m E₁ E₂) := by
  set r : ℝ≥0 := ⨅ μ : U, extraDigitWeight μ with hRemainderFormula
  set hi : ℝ := (1 + δ') * lo with bandUpperEndpointDef
  have hhi : 0 < hi := by positivity
  have hEndpointsOrdered : lo ≤ hi := by nlinarith
  have hGapInfimumLeBandUpper : (r : ℝ) ≤ hi := coe_ciInf_on_set_le_of_bound hhi.le fun μ hμ => (hExtraWeightLeDigitParameter μ hμ).trans (hSetContainedInBand hμ).2
  have hℓ : 0 ≤ digitWeightMass p (restrictedIdentityWeight U) := integral_nonneg fun μ => NNReal.coe_nonneg _
  have hScaledSetMomentNonneg : 0 ≤ (r : ℝ) * digitWeightMass p (restrictedIdentityWeight U) := mul_nonneg r.coe_nonneg hℓ
  have hn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  have hε : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
  rcases hProjectionPreserves with ⟨t, ht⟩ | hint
  · have hra : ∀ μ ∈ openDigitInterval p, r ≤ a (n - 1) μ := fun μ hμ =>
      le_trans (by exact_mod_cast coe_ciInf_on_set_le_of_bound (U := U) (f := extraDigitWeight) t.coe_nonneg fun μ' hμ' =>
        NNReal.coe_le_coe.2 (ht μ' (hUI hμ')).1) (ht μ hμ).2
    have hCardMulLoEq : ∀ μ ∈ U, c m μ + r ≤ a m μ := fun μ hμ =>
      (add_le_add le_rfl (ciInf_on_set_le_of_mem (f := extraDigitWeight) hμ)).trans (hExtraWeightGapBound μ hμ)
    refine le_trans ?_ (off_node_slope_ge_const_gap_valuation S hW hU hUI hlo hSetContainedInBand hm hk hE statusFlagWeight hF ha hc hGapInfimumLeBandUpper hra hCardMulLoEq)
    have h1 : 0 ≤ 1 - lo / hi := by
      rw [sub_nonneg, div_le_one hhi]
      exact hEndpointsOrdered
    have h2 : 1 - lo / hi ≤ δ' := by
      rw [sub_le_comm, le_div_iff₀ hhi]
      nlinarith [mul_nonneg (mul_self_nonneg δ') hlo.le]
    have key : 1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ - (2 * n + 3) * δ' ≤
        1 - 3 * (N'.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * m + 1),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * n + 3 - (2 * m + 1)) base_error_le_comparison_error,
        mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * n + 2 - 3) hε]
    nlinarith [mul_le_mul_of_nonneg_left key hScaledSetMomentNonneg]
  · set θ : ℝ≥0 := r / hi.toNNReal with constGapScaleDef
    have hCutoffScaleRelation : (θ : ℝ) = r / hi := by
      rw [constGapScaleDef, NNReal.coe_div, Real.coe_toNNReal _ hhi.le]
    have hθ : θ ≤ 1 := by
      rw [← NNReal.coe_le_coe, hCutoffScaleRelation, NNReal.coe_one, div_le_one hhi]
      exact hGapInfimumLeBandUpper
    have hScaledDigitWeightLeGap : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ := by
      intro μ hμ
      have hBandLowerEndpointLePoint := (hSetContainedInBand hμ).1
      have hSetPointLeUpperEndpoint := (hSetContainedInBand hμ).2
      have h1 : θ * μ.toNNReal ≤ r := by
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, hCutoffScaleRelation, Real.coe_toNNReal _ (by linarith)]
        rw [div_mul_eq_mul_div, div_le_iff₀ hhi]
        exact mul_le_mul_of_nonneg_left hSetPointLeUpperEndpoint r.coe_nonneg
      exact h1.trans ((ciInf_on_set_le_of_mem hμ).trans (le_tsub_of_add_le_left (hExtraWeightGapBound μ hμ)))
    refine le_trans ?_ (off_node_slope_ge_step_gap_valuation S hW hU hUI hlo hSetContainedInBand hm hk hE statusFlagWeight hF ha hc hint hθ hScaledDigitWeightLeGap)
    obtain ⟨hX1, hX2⟩ := band_weight_pairing_between_moments (p := p) hU hlo base_error_le_comparison_error hSetContainedInBand r.coe_nonneg
    rw [← bandUpperEndpointDef, ← hCutoffScaleRelation] at hX1 hX2
    set F : ℝ := 1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ with lossFactorDef
    have hModifiedTermAtOne : F ≤ 1 := by nlinarith
    have hd : 0 ≤ (r : ℝ) * digitWeightMass p (restrictedIdentityWeight U) * ((2 * n + 3) * δ') := mul_nonneg hScaledSetMomentNonneg (by positivity)
    by_cases hF0 : 0 ≤ F
    · have h3 := mul_le_mul_of_nonneg_right hX1 hF0
      have h4 : (r : ℝ) * digitWeightMass p (restrictedIdentityWeight U) * δ' * F ≤ (r : ℝ) * digitWeightMass p (restrictedIdentityWeight U) * δ' :=
        mul_le_of_le_one_right (mul_nonneg hScaledSetMomentNonneg base_error_le_comparison_error) hModifiedTermAtOne
      have h5 : (r : ℝ) * digitWeightMass p (restrictedIdentityWeight U) * δ' ≤ (r : ℝ) * digitWeightMass p (restrictedIdentityWeight U) * ((2 * n + 3) * δ') :=
        mul_le_mul_of_nonneg_left (by nlinarith) hScaledSetMomentNonneg
      nlinarith
    · have h3 := mul_le_mul_of_nonpos_right hX2 (le_of_lt (not_le.1 hF0))
      nlinarith


private theorem tower_pairing_decomp {κ : Type} (t : Finset κ) (w : κ → ℝ≥0) {b c φ : ℕ → ℝ → ℝ≥0} {g : κ → ℕ → ℝ → ℝ≥0}
    (hb : IsBoundedDecreasingDigitProfile n b) (hφ : IsBoundedDecreasingDigitProfile n φ)
    (hg : ∀ q ∈ t, ∀ i, IsDigitWeight p (restrictToDigitInterval p (g q i)))
    (h : ∀ i, restrictToDigitInterval p (c i) = ∑ q ∈ t, w q • restrictToDigitInterval p (g q i) + restrictToDigitInterval p (φ i)) :
    limitTowerPairing p n b c = ∑ q ∈ t, (w q : ℝ) * limitTowerPairing p n b (g q) + limitTowerPairing p n b φ := by
  simp_rw [limitTowerPairing, Finset.mul_sum, Finset.sum_comm (s := t), ← Finset.sum_add_distrib, h]
  refine Finset.sum_congr rfl fun i _ => ?_
  have bd := DigitCutoffIdentities.is_digit_weight_restrict_profile (p := p) hb i
  rw [digit_weight_pairing_add_right (ProjectiveProfileDecomposition.is_digit_weight_finset_sum t _ fun q hq => (hg q hq i).smul _) (DigitCutoffIdentities.is_digit_weight_restrict_profile hφ i) bd,
    ProjectiveProfileDecomposition.digitWeightPairing_sum_smul t _ _ (fun q hq => hg q hq i) bd]

/-- The pairing against the lower profile splits into the residual profile pairing and the cell-weighted sum of its cutoff step pairings. -/
theorem lower_profile_pairing_eq_residual_sum (hW : HasExplicitDigitIntervalCriteria) (hA : IsBoundedDecreasingDigitProfile n A) (hC : IsBoundedDecreasingDigitProfile n C)
    (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {δ' : ℝ} {κ : Type} {f : κ → ℝ → ℝ}
    {U : ι → Set ℝ} (hU : IsFineDigitPartition p δ' f U) {b : ℕ → ℝ → ℝ≥0} (hb : IsBoundedDecreasingDigitProfile n b) :
    limitTowerPairing p n b C = limitTowerPairing p n b (residualLowerDigitProfile n U A C) +
      ∑ q ∈ Finset.range n ×ˢ Finset.univ,
        (cellGapInfimum n U A C q.1 q.2 : ℝ) * limitTowerPairing p n b (buildLocalModel q.1 (restrictedIdentityWeight (U q.2))) := by
  obtain ⟨hpos, hUI, -⟩ := fine_partition_pos_subset_gap_zero (A := A) (C := C) (n := n) hU
  refine (tower_pairing_decomp _ (fun q : ℕ × ι => cellGapInfimum n U A C q.1 q.2) (g := fun q : ℕ × ι => buildLocalModel q.1 (restrictedIdentityWeight (U q.2))) hb
    (residual_lower_profile_bounded_decreasing hC hU.1 hU.2.1 hpos hU.2.2.1 hAC)
    (fun q _ => DigitCutoffIdentities.is_digit_weight_restrict_profile (set_step_profile_of_explicit_interval (n := q.1) hW (hU.1 q.2) (hUI q.2) le_rfl)) fun j => ?_).trans (add_comm _ _)
  rw [add_comm]
  funext μ
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, restrictToDigitInterval]
  by_cases hμ : μ ∈ openDigitInterval p
  · simp only [Set.indicator_of_mem hμ]
    rw [← residual_profile_add_tail_eq_lower hU.2.1 hpos hU.2.2.1 hAC j μ]
    unfold profileWithDigitWeightTail cellWeightedDigitProfile
    rw [Finset.sum_product, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [buildLocalModel]
    split_ifs <;> simp
  · simp [Set.indicator_of_notMem hμ]


private theorem cell_gap_osc (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {J : Type} {ρ : J → ℕ → ℝ → ℝ≥0} {δ' : ℝ} {U : ι → Set ℝ}
    (hU : IsFineDigitPartition p δ' (partitionTestFunctions p n A C ρ) U) {m : ℕ} (hm : m < n) {i : ι} {μ : ℝ} (hi : μ ∈ U i) :
    (A m μ : ℝ) - C m μ ≤ (cellGapInfimum n U A C m i + δ') * μ := by
  have hUI : ∀ i, U i ⊆ openDigitInterval p := fun i => (Set.subset_iUnion U i).trans hU.2.2.1.le
  have hμ := hUI i hi
  have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
  refine (div_le_iff₀ (by linarith [hμ.1])).1 (sub_le_iff_le_add.1 ?_)
  simp only [cellGapInfimum, hm, ↓reduceIte, NNReal.coe_iInf]
  refine le_ciInf fun ⟨x, hx⟩ => ?_
  have ho := hU.2.2.2.2 (Sum.inl ⟨m, hm⟩) i μ hi x hx
  simp only [partitionTestFunctions, Sum.elim_inl, Set.indicator_of_mem hμ, Set.indicator_of_mem (hUI i hx)] at ho
  rw [NNReal.coe_div, NNReal.coe_sub (hAC m x (hUI i hx)).1, Real.coe_toNNReal _ (by linarith [(hUI i hx).1])]
  linarith [(abs_le.1 ho).2]

/-- Pairing a bounded digit weight against the gap is bounded by the cellwise gap infimum sum plus an error linear in the partition mesh. -/
theorem digit_gap_pairing_le_cell_sum_add_error (hA : IsBoundedDecreasingDigitProfile n A) (hC : IsBoundedDecreasingDigitProfile n C)
    (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {J : Type} [Fintype J]
    {ρ : J → ℕ → ℝ → ℝ≥0} {δ' : ℝ} (base_error_le_comparison_error : 0 ≤ δ') {U : ι → Set ℝ} (hU : IsFineDigitPartition p δ' (partitionTestFunctions p n A C ρ) U)
    {m : ℕ} (hm : m < n) {g : ℝ → ℝ≥0} (hg : Measurable g) {B : ℝ≥0} (hB : ∀ μ, g μ ≤ B) :
    digitWeightPairing p (restrictToDigitInterval p g) (restrictToDigitInterval p (A m - C m)) ≤
      ∑ i, (cellGapInfimum n U A C m i : ℝ) * digitWeightPairing p (restrictToDigitInterval p g) (restrictedIdentityWeight (U i)) +
        δ' * (B * p * (logDigitMeasure p).real Set.univ) := by
  classical
  have hUI : ∀ i, U i ⊆ openDigitInterval p := fun i => (Set.subset_iUnion U i).trans hU.2.2.1.le
  obtain ⟨K, hBA⟩ := hA.2.1
  have hgr : ∀ μ, (restrictToDigitInterval p g μ : ℝ) ≤ B := fun μ => by
    exact_mod_cast (Set.indicator_le_self _ g μ).trans (hB μ)
  have mg := (hg.indicator (measurable_set_digit_interval (p := p))).coe_nnreal_real
  have iU : ∀ i, Integrable (fun μ => (restrictToDigitInterval p g μ : ℝ) * (restrictedIdentityWeight (U i) μ : ℝ)) (logDigitMeasure p) := fun i =>
    integrable_of_bounded_log_digit (mg.mul (measurable_real_toNNReal.indicator (hU.1 i)).coe_nnreal_real) (B * p) fun μ => by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul (hgr μ) (by exact_mod_cast ProjectiveAssemblyLinearity.set_digit_weight_le_prime (hUI i) μ) (by positivity) (by positivity)
  have hS : Integrable (fun μ => ∑ i, (cellGapInfimum n U A C m i : ℝ) *
      ((restrictToDigitInterval p g μ : ℝ) * (restrictedIdentityWeight (U i) μ : ℝ))) (logDigitMeasure p) :=
    integrable_finsetSum _ fun i _ => (iU i).const_mul _
  unfold digitWeightPairing
  calc ∫ μ, (restrictToDigitInterval p g μ : ℝ) * (restrictToDigitInterval p (A m - C m) μ : ℝ) ∂logDigitMeasure p
      ≤ ∫ μ, (∑ i, (cellGapInfimum n U A C m i : ℝ) * ((restrictToDigitInterval p g μ : ℝ) * (restrictedIdentityWeight (U i) μ : ℝ)) +
          δ' * (B * p)) ∂logDigitMeasure p := by
        refine integral_mono (integrable_of_bounded_log_digit (mg.mul ((((hA.1 m).sub (hC.1 m)).indicator measurable_set_digit_interval).coe_nnreal_real)) (B * K) fun μ => ?_) (hS.add (integrable_const _)) fun μ => ?_
        · rw [abs_of_nonneg (by positivity)]
          exact mul_le_mul (hgr μ) (NNReal.coe_le_coe.2 ((Set.indicator_le_self (openDigitInterval p) (A m - C m) μ).trans (tsub_le_self.trans (hBA m μ)))) (by positivity) (by positivity)
        by_cases hμ : μ ∈ openDigitInterval p
        · obtain ⟨i, hi⟩ : ∃ i, μ ∈ U i := Set.mem_iUnion.1 (hU.2.2.1 ▸ hμ)
          have hμ0 : 0 < μ := by linarith [hμ.1]
          rw [Finset.sum_eq_single i (fun k _ hk => by simp only [restrictedIdentityWeight, Set.indicator_of_notMem fun h => Set.disjoint_left.1 (hU.2.1 hk) h hi, NNReal.coe_zero, mul_zero]) (by simp)]
          simp only [restrictToDigitInterval, Set.indicator_of_mem hμ, restrictedIdentityWeight, Set.indicator_of_mem hi, Real.coe_toNNReal _ hμ0.le, Pi.sub_apply, NNReal.coe_sub (hAC m μ hμ).1]
          nlinarith [mul_le_mul_of_nonneg_left (cell_gap_osc hAC hU hm hi) (g μ).coe_nonneg, mul_le_mul_of_nonneg_left (mul_le_mul (NNReal.coe_le_coe.2 (hB μ)) hμ.2.le hμ0.le B.coe_nonneg) base_error_le_comparison_error]
        · simp only [restrictToDigitInterval, Set.indicator_of_notMem hμ, NNReal.coe_zero, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
          positivity
    _ = _ := by
        rw [integral_add hS (integrable_const _), integral_finsetSum _ fun i _ => (iU i).const_mul _, integral_const]
        simp only [integral_const_mul, smul_eq_mul]
        ring

/-- A discounted gap pairing is bounded by cellwise infimum terms and an explicit mesh error depending on depth, prime, and profile bound. -/
theorem gap_pairing_le_infimum_sum_add_error (hA : IsBoundedDecreasingDigitProfile n A) (hC : IsBoundedDecreasingDigitProfile n C)
    (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {hProfileUniformBound : ℝ≥0} (hBA : ∀ m μ, A m μ ≤ hProfileUniformBound)
    {J : Type} [Fintype J] {ρ : J → ℕ → ℝ → ℝ≥0}
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ openDigitInterval p, (ρ j m μ : ℝ) ≤ μ) {δ' : ℝ} (base_error_le_comparison_error : 0 ≤ δ') {U : ι → Set ℝ}
    (hU : IsFineDigitPartition p δ' (partitionTestFunctions p n A C ρ) U) {m : ℕ} (hm : m < n) (j : J) {ε : ℝ} (hε0 : 0 ≤ ε) :
    (1 - 4 * n * ε) * digitWeightPairing p (restrictToDigitInterval p (ρ j m)) (restrictToDigitInterval p (A m - C m)) ≤
      ∑ i, (cellGapInfimum n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) * digitWeightMass p (restrictedIdentityWeight (U i)) *
          (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) +
        δ' * (((1 + 4 * n) * (p ^ 2 + hProfileUniformBound * p) + (2 * n + 3) * hProfileUniformBound * p ^ 2) * (logDigitMeasure p).real Set.univ) := by
  classical
  obtain ⟨hMeasurableCells, parts_disjoint, hUc, -, hosc⟩ := id hU
  have hUI : ∀ i, U i ⊆ openDigitInterval p := fun i => (Set.subset_iUnion U i).trans hUc.le
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hB0 : (0 : ℝ) ≤ hProfileUniformBound := hProfileUniformBound.2
  set w : ι → ℝ := fun i => (cellGapInfimum n U A C m i : ℝ) with hw
  set r : ι → ℝ := fun i => ((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) with hr
  set s : ℝ → ℝ := fun μ => ∑ i, w i * (r i * (restrictedIdentityWeight (U i) μ : ℝ)) with hs
  set f : ℝ → ℝ := fun μ => (restrictToDigitInterval p (ρ j m) μ : ℝ) * (restrictToDigitInterval p (A m - C m) μ : ℝ) with hf
  have hP : ∀ μ, 0 ≤ s μ ∧ s μ ≤ f μ ∧ f μ ≤ s μ + δ' * (p ^ 2 + hProfileUniformBound) ∧ f μ ≤ hProfileUniformBound * p := by
    intro μ
    by_cases hμ : μ ∈ openDigitInterval p
    · obtain ⟨i, hi⟩ : ∃ i, μ ∈ U i := Set.mem_iUnion.1 (hUc ▸ hμ)
      have hμ0 : 0 < μ := by linarith [hμ.1]
      have hsμ : s μ = w i * (r i * μ) := by
        simp only [hs]
        rw [Finset.sum_eq_single i (fun k _ hk => by simp only [restrictedIdentityWeight, Set.indicator_of_notMem fun h => Set.disjoint_left.1 (parts_disjoint hk) h hi, NNReal.coe_zero, mul_zero]) (by simp)]
        simp only [restrictedIdentityWeight, Set.indicator_of_mem hi, Real.coe_toNNReal _ hμ0.le]
      have hCA := (hAC m μ hμ).1
      have hfμ : f μ = (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) := by
        simp only [hf, restrictToDigitInterval, Set.indicator_of_mem hμ, Pi.sub_apply, NNReal.coe_sub hCA]
      have hw1 : w i * μ ≤ (A m μ : ℝ) - C m μ := by
        have h1 := NNReal.coe_le_coe.2 (cell_gap_infimum_mul_le_gap (A := A) (C := C) hm hi hμ0)
        rwa [NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le, NNReal.coe_sub hCA] at h1
      have h2 := cell_gap_osc hAC hU hm hi
      have hr1 : r i ≤ ρ j m μ := NNReal.coe_le_coe.2 (ciInf_le (OrderBot.bddBelow _) (⟨μ, hi⟩ : U i))
      have h3 : (ρ j m μ : ℝ) - δ' ≤ r i := by
        have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
        simp only [hr, NNReal.coe_iInf]
        refine le_ciInf fun ⟨x, hx⟩ => ?_
        have ho := hosc (Sum.inr (j, ⟨m, hm⟩)) i μ hi x hx
        simp only [partitionTestFunctions, Sum.elim_inr, Set.indicator_of_mem hμ, Set.indicator_of_mem (hUI i hx)] at ho
        linarith [(abs_le.1 ho).2]
      have hρμ : (ρ j m μ : ℝ) ≤ μ := (hρ j m).2 μ hμ
      have hAB : (A m μ : ℝ) - C m μ ≤ hProfileUniformBound := by
        linarith [NNReal.coe_le_coe.2 (hBA m μ), (C m μ).2]
      have hg0 : (0 : ℝ) ≤ (A m μ : ℝ) - C m μ := by linarith [NNReal.coe_le_coe.2 hCA]
      have hr0 : 0 ≤ r i := NNReal.coe_nonneg _
      rw [hsμ, hfμ]
      refine ⟨mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg hr0 hμ0.le), by nlinarith [mul_le_mul hr1 hw1 (mul_nonneg (NNReal.coe_nonneg _) hμ0.le) (NNReal.coe_nonneg (ρ j m μ))], ?_,
        by nlinarith [mul_le_mul (hρμ.trans hμ.2.le) hAB hg0 (by linarith)]⟩
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : (ρ j m μ : ℝ) ≤ r i + δ') hg0, mul_le_mul_of_nonneg_left h2 hr0,
        mul_le_mul_of_nonneg_left hAB base_error_le_comparison_error,
        mul_le_mul_of_nonneg_left (mul_le_mul (hr1.trans (hρμ.trans hμ.2.le)) hμ.2.le hμ0.le (by linarith)) base_error_le_comparison_error]
    · have h0 : f μ = 0 := by simp only [hf, restrictToDigitInterval, Set.indicator_of_notMem hμ, NNReal.coe_zero, zero_mul]
      have hs0 : s μ = 0 := Finset.sum_eq_zero fun i _ => by
        simp only [restrictedIdentityWeight, Set.indicator_of_notMem fun h => hμ (hUI i h), NNReal.coe_zero, mul_zero]
      rw [h0, hs0]
      exact ⟨le_rfl, le_rfl, by positivity, by positivity⟩
  have iS : ∀ i, Integrable (fun μ => w i * (r i * (restrictedIdentityWeight (U i) μ : ℝ))) (logDigitMeasure p) := fun i =>
    ((integrable_of_bounded_log_digit (measurable_real_toNNReal.indicator (hMeasurableCells i)).coe_nnreal_real p fun μ => by
      rw [NNReal.abs_eq]; exact_mod_cast ProjectiveAssemblyLinearity.set_digit_weight_le_prime (hUI i) μ).const_mul _).const_mul _
  have hsI : Integrable s (logDigitMeasure p) := integrable_finsetSum _ fun i _ => iS i
  have hfI : Integrable f (logDigitMeasure p) :=
    integrable_of_bounded_log_digit ((((hρ j m).1.indicator measurable_set_digit_interval).coe_nnreal_real).mul
      ((((hA.1 m).sub (hC.1 m)).indicator measurable_set_digit_interval).coe_nnreal_real)) _ fun μ => by
        rw [abs_of_nonneg ((hP μ).1.trans (hP μ).2.1)]; exact (hP μ).2.2.2
  have h1 := integral_mono hsI hfI fun μ => (hP μ).2.1
  have h2 := integral_mono hfI (hsI.add (integrable_const (δ' * (p ^ 2 + hProfileUniformBound)))) fun μ => (hP μ).2.2.1
  have h3 := integral_mono hfI (integrable_const ((hProfileUniformBound : ℝ) * p)) fun μ => (hP μ).2.2.2
  have h4 : 0 ≤ ∫ μ, s μ ∂logDigitMeasure p := integral_nonneg fun μ => (hP μ).1
  simp only [Pi.add_apply] at h2
  rw [integral_add hsI (integrable_const _), integral_const, smul_eq_mul] at h2
  rw [integral_const, smul_eq_mul] at h3
  set M : ℝ := (logDigitMeasure p).real Set.univ with hM
  have hM0 : 0 ≤ M := measureReal_nonneg
  have he : (p : ℝ) ^ 2 + hProfileUniformBound ≤ (1 + 4 * n) * (p ^ 2 + hProfileUniformBound * p) := by
    nlinarith [le_mul_of_one_le_right hB0 hp1, mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * n) (by positivity : (0 : ℝ) ≤ p ^ 2 + hProfileUniformBound * p)]
  have hsum : ∑ i, (cellGapInfimum n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) * digitWeightMass p (restrictedIdentityWeight (U i)) *
      (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) = (1 - (2 * n + 2) * ε - (2 * n + 3) * δ') * ∫ μ, s μ ∂logDigitMeasure p := by
    rw [hs, integral_finsetSum _ fun i _ => iS i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul]
    simp only [hw, hr, digitWeightMass]
    ring
  have hL : digitWeightPairing p (restrictToDigitInterval p (ρ j m)) (restrictToDigitInterval p (A m - C m)) = ∫ μ, f μ ∂logDigitMeasure p := rfl
  rw [hL, hsum]
  nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * n) hε0) (sub_nonneg.2 h1), mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * n - 2) hε0) h4,
    mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity : (0 : ℝ) ≤ (2 * n + 3) * δ'),
    mul_le_mul_of_nonneg_left (by nlinarith : (p : ℝ) ≤ p ^ 2) (by positivity : (0 : ℝ) ≤ (2 * n + 3) * δ' * hProfileUniformBound * M),
    mul_le_mul_of_nonneg_left he (mul_nonneg base_error_le_comparison_error hM0)]

theorem digit_pairing_restrict_add_left {f g h : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) {firstWeightBound secondWeightBound baseScaleDatum : ℝ} (hbf : ∀ μ ∈ openDigitInterval p, (f μ : ℝ) ≤ firstWeightBound) (hbg : ∀ μ ∈ openDigitInterval p, (g μ : ℝ) ≤ secondWeightBound)
    (hRemainingWitnessProperty : ∀ μ, (h μ : ℝ) ≤ baseScaleDatum) :
    digitWeightPairing p (restrictToDigitInterval p (f + g)) h = digitWeightPairing p (restrictToDigitInterval p f) h + digitWeightPairing p (restrictToDigitInterval p g) h := by
  have hint : ∀ {u : ℝ → ℝ≥0} {restrictedWeightBound : ℝ}, Measurable u → (∀ μ ∈ openDigitInterval p, (u μ : ℝ) ≤ restrictedWeightBound) →
      Integrable (fun μ => (restrictToDigitInterval p u μ : ℝ) * h μ) (logDigitMeasure p) := by
    intro u restrictedWeightBound hu hbu
    refine integrable_of_bounded_log_digit ((hu.indicator measurable_set_digit_interval).coe_nnreal_real.mul hh.coe_nnreal_real) (max restrictedWeightBound 0 * baseScaleDatum)
      fun μ => ?_
    rw [abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
    have h1 : (restrictToDigitInterval p u μ : ℝ) ≤ max restrictedWeightBound 0 := by
      by_cases hμ : μ ∈ openDigitInterval p
      · simp only [restrictToDigitInterval, Set.indicator_of_mem hμ]
        exact (hbu μ hμ).trans (le_max_left _ _)
      · simp only [restrictToDigitInterval, Set.indicator_of_notMem hμ, NNReal.coe_zero]
        exact le_max_right _ _
    exact mul_le_mul h1 (hRemainingWitnessProperty μ) (NNReal.coe_nonneg _) (le_max_right _ _)
  have hDecompositionEq : restrictToDigitInterval p (f + g) = restrictToDigitInterval p f + restrictToDigitInterval p g := Set.indicator_add' _ _ _
  unfold digitWeightPairing
  rw [hDecompositionEq]
  simp only [Pi.add_apply, NNReal.coe_add, add_mul]
  exact integral_add (hint hf hbf) (hint hg hbg)

/-- A corrected gap valuation is bounded by the residual profile pairing and weighted cell contributions with a prescribed approximation error. -/
theorem adjusted_gap_valuation_le_cell_sum (hW : HasExplicitDigitIntervalCriteria) (hA : IsBoundedDecreasingDigitProfile n A) (hC : IsBoundedDecreasingDigitProfile n C)
    (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {hProfileUniformBound : ℝ≥0} (hBA : ∀ m μ, A m μ ≤ hProfileUniformBound)
    {J : Type} [Fintype J] {hSupportedConeStructure : J → ℕ → ℝ → ℝ≥0} {testLowerProfileBound : ℝ≥0} (hTestLowerProfilesUniformBound : ∀ j m μ, hSupportedConeStructure j m μ ≤ testLowerProfileBound)
    {ρ : J → ℕ → ℝ → ℝ≥0} (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ openDigitInterval p, (ρ j m μ : ℝ) ≤ μ) {δ' : ℝ}
    (base_error_le_comparison_error : 0 ≤ δ') {U : ι → Set ℝ} (hU : IsFineDigitPartition p δ' (partitionTestFunctions p n A C ρ) U) (j : J)
    {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n (hSupportedConeStructure j)) {ε δ : ℝ} (hε0 : 0 ≤ ε)
    (hRequiredEstimate : δ' * (n * (testLowerProfileBound * p * (logDigitMeasure p).real Set.univ +
      ((1 + 4 * n) * (p ^ 2 + hProfileUniformBound * p) + (2 * n + 3) * hProfileUniformBound * p ^ 2) * (logDigitMeasure p).real Set.univ)) ≤ δ) :
    limitTowerPairing p n (a + hSupportedConeStructure j) C +
        ∑ m ∈ Finset.range n, digitWeightPairing p (restrictToDigitInterval p (hSupportedConeStructure j m + ρ j m)) (restrictToDigitInterval p (A m - C m)) -
        4 * n * ε * ∑ m ∈ Finset.range n, digitWeightPairing p (restrictToDigitInterval p (ρ j m)) (restrictToDigitInterval p (A m - C m)) ≤
      limitTowerPairing p n (a + hSupportedConeStructure j) (residualLowerDigitProfile n U A C) +
        ∑ q ∈ Finset.range n ×ˢ Finset.univ, (cellGapInfimum n U A C q.1 q.2 : ℝ) *
          (limitTowerPairing p n (a + hSupportedConeStructure j) (buildLocalModel q.1 (restrictedIdentityWeight (U q.2))) + digitWeightPairing p (restrictToDigitInterval p (hSupportedConeStructure j q.1)) (restrictedIdentityWeight (U q.2)) +
            ((⨅ μ : U q.2, ρ j q.1 μ : ℝ≥0) : ℝ) * digitWeightMass p (restrictedIdentityWeight (U q.2)) *
              (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) + δ := by
  have hb := add_bounded_decreasing_digit_profiles ha hc
  rw [lower_profile_pairing_eq_residual_sum hW hA hC hAC hU hb]
  have hsplit : ∀ m ∈ Finset.range n, digitWeightPairing p (restrictToDigitInterval p (hSupportedConeStructure j m + ρ j m)) (restrictToDigitInterval p (A m - C m)) =
      digitWeightPairing p (restrictToDigitInterval p (hSupportedConeStructure j m)) (restrictToDigitInterval p (A m - C m)) + digitWeightPairing p (restrictToDigitInterval p (ρ j m)) (restrictToDigitInterval p (A m - C m)) := fun m _ =>
    digit_pairing_restrict_add_left (hc.1 m) (hρ j m).1 (((hA.1 m).sub (hC.1 m)).indicator measurable_set_digit_interval) (firstWeightBound := testLowerProfileBound) (secondWeightBound := p)
      (baseScaleDatum := hProfileUniformBound) (fun μ _ => by exact_mod_cast hTestLowerProfilesUniformBound j m μ)
      (fun μ hμ => ((hρ j m).2 μ hμ).trans hμ.2.le) fun μ => NNReal.coe_le_coe.2 ((Set.indicator_le_self (openDigitInterval p) (A m - C m) μ).trans (tsub_le_self.trans (hBA m μ)))
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have s1 := Finset.sum_le_sum fun m hm => digit_gap_pairing_le_cell_sum_add_error hA hC hAC base_error_le_comparison_error hU (Finset.mem_range.1 hm) (hc.1 m) (hTestLowerProfilesUniformBound j m)
  have s2 := Finset.sum_le_sum fun m hm => gap_pairing_le_infimum_sum_add_error hA hC hAC hBA hρ base_error_le_comparison_error hU (Finset.mem_range.1 hm) j hε0
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s1 s2
  rw [← Finset.mul_sum] at s2
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_product]
  linarith

/-- The cellwise gap coefficients times set-weight energies sum to at most the integrated first moment of the original digit gap. -/
theorem cell_gap_energy_sum_le_gap_moment (hA : IsBoundedDecreasingDigitProfile n A) (hC : IsBoundedDecreasingDigitProfile n C)
    (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {δ' : ℝ} {κ : Type} {f : κ → ℝ → ℝ}
    {U : ι → Set ℝ} (hU : IsFineDigitPartition p δ' f U) :
    ∑ q ∈ Finset.range n ×ˢ Finset.univ,
        (cellGapInfimum n U A C q.1 q.2 : ℝ) * digitWeightPairing p (restrictedIdentityWeight (U q.2)) (restrictedIdentityWeight (U q.2)) ≤
      ∑ m ∈ Finset.range n, ∫ μ in openDigitInterval p, ((A m μ : ℝ) - C m μ) * μ ∂logDigitMeasure p := by
  obtain ⟨hMeasurableCells, parts_disjoint, hUc, -, -⟩ := hU
  have hUI : ∀ i, U i ⊆ openDigitInterval p := fun i => hUc ▸ Set.subset_iUnion U i
  obtain ⟨hWitnessEstimate, ⟨hProfileUniformBound, hBA⟩, -, -⟩ := hA
  obtain ⟨hLowerProfileMeasurable, ⟨lowerProfileBound, hBC⟩, -, -⟩ := hC
  have hgi : ∀ m i, IntegrableOn (fun μ => ((A m μ : ℝ) - C m μ) * μ) (U i) (logDigitMeasure p) := fun m i =>
    (integrable_const (((hProfileUniformBound : ℝ) + lowerProfileBound) * p)).mono'
      (((hWitnessEstimate m).coe_nnreal_real.sub (hLowerProfileMeasurable m).coe_nnreal_real).mul measurable_id).aestronglyMeasurable
      (ae_restrict_of_forall_mem (hMeasurableCells i) fun μ hμ => by
        have := hUI i hμ
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < μ by linarith [this.1])]
        exact mul_le_mul (abs_le.2 ⟨by linarith [NNReal.coe_le_coe.2 (hBC m μ), (A m μ).coe_nonneg], by linarith [NNReal.coe_le_coe.2 (hBA m μ), (C m μ).coe_nonneg]⟩)
          this.2.le (by linarith [this.1]) (by positivity))
  have hPartitionTermEstimate : ∀ m ∈ Finset.range n, ∀ i, (cellGapInfimum n U A C m i : ℝ) * digitWeightPairing p (restrictedIdentityWeight (U i)) (restrictedIdentityWeight (U i)) ≤
      ∫ μ in U i, ((A m μ : ℝ) - C m μ) * μ ∂logDigitMeasure p := by
    intro m hm i
    rw [Finset.mem_range] at hm
    unfold digitWeightPairing
    rw [← integral_const_mul, ← integral_indicator (hMeasurableCells i)]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity) ?_
      (Filter.Eventually.of_forall fun μ => ?_)
    · rw [integrable_indicator_iff (hMeasurableCells i)]
      exact hgi m i
    · by_cases hμ : μ ∈ U i
      · have hpos : 0 < μ := by linarith [(hUI i hμ).1]
        rw [Set.indicator_of_mem hμ]
        simp only [restrictedIdentityWeight, Set.indicator_of_mem hμ, Real.coe_toNNReal _ hpos.le]
        have h2 : (cellGapInfimum n U A C m i : ℝ) * μ ≤ (A m μ : ℝ) - C m μ := by
          have h1 := NNReal.coe_le_coe.2 (cell_gap_infimum_mul_le_gap (A := A) (C := C) hm hμ hpos)
          rwa [NNReal.coe_mul, Real.coe_toNNReal _ hpos.le, NNReal.coe_sub (hAC m μ (hUI i hμ)).1] at h1
        calc (cellGapInfimum n U A C m i : ℝ) * (μ * μ) = (cellGapInfimum n U A C m i : ℝ) * μ * μ := by ring
          _ ≤ ((A m μ : ℝ) - C m μ) * μ := mul_le_mul_of_nonneg_right h2 hpos.le
      · rw [Set.indicator_of_notMem hμ]
        simp [restrictedIdentityWeight, Set.indicator_of_notMem hμ]
  rw [Finset.sum_product]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [← hUc, integral_iUnion_fintype hMeasurableCells parts_disjoint fun i => hgi m i]
  exact Finset.sum_le_sum fun i _ => hPartitionTermEstimate m hm i


/-- Over disjoint test nodes, adjusted profile valuations bound the aggregate slope pairing from below after accounting for the integrated gap and accumulated mesh error. -/
theorem sum_off_node_slope_pairing_lower (hW : HasExplicitDigitIntervalCriteria) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : IsBoundedDecreasingDigitProfile n A)
    (hC : IsBoundedDecreasingDigitProfile n C) (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (testUpperProfiles hSupportedConeStructure ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, IsBoundedDecreasingDigitProfile n (testUpperProfiles j)) (hHeckeValueNeZero : ∀ j, IsBoundedDecreasingDigitProfile n (hSupportedConeStructure j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ openDigitInterval p, (ρ j m μ : ℝ) ≤ μ)
    (hTestGapDominatesExtraWeight : ∀ j m, ∀ μ ∈ openDigitInterval p, C m μ < A m μ → hSupportedConeStructure j m μ + ρ j m μ ≤ testUpperProfiles j m μ)
    (hProjectionPreserves : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ openDigitInterval p, ρ j m μ ≤ t ∧ t ≤ testUpperProfiles j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ openDigitInterval p, hSupportedConeStructure j m μ ≤ testUpperProfiles j m μ ∧ testUpperProfiles j (m + 1) μ ≤ hSupportedConeStructure j m μ) {δ : ℝ} (hδ : 0 < δ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), IsFineDigitPartition p δ' (partitionTestFunctions p n A C ρ) U →
      ∀ (N : Finset (OnePoint (ZMod p))), Disjoint N N' → ∀ (nodeTestProfileIndex : OnePoint (ZMod p) → J)
        (L L' : OnePoint (ZMod p) → DigitSampleSpace → ZMod (p ^ n)), (∀ v ∈ N, IsProjectiveAdaptedBasis E₁ E₂ v (L v) (L' v)) →
        ∑ v ∈ N, (limitTowerPairing p n (testUpperProfiles (nodeTestProfileIndex v) + hSupportedConeStructure (nodeTestProfileIndex v)) C +
            ∑ m ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (hSupportedConeStructure (nodeTestProfileIndex v) m + ρ (nodeTestProfileIndex v) m)) (ShuktaAnalysis.restrictToDigitInterval p (A m - C m)) -
            4 * n * (N'.card : ℝ)⁻¹ *
              ∑ m ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (ρ (nodeTestProfileIndex v) m)) (ShuktaAnalysis.restrictToDigitInterval p (A m - C m))) -
          ∑ m ∈ Finset.range n, ∫ μ in openDigitInterval p, ((A m μ : ℝ) - C m μ) * μ ∂logDigitMeasure p - N.card * δ ≤
        CompletedFamilyFiltration.divisorDegree (N.map (primePointEmbedding (K := PrimeFieldClosure p) p))
          (fun v => assemblePrimePowerDigitFiltration S n (testUpperProfiles (nodeTestProfileIndex (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v))) (L (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) ⊞₂
            assemblePrimePowerDigitFiltration S n (hSupportedConeStructure (nodeTestProfileIndex (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v))) (L' (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v))) (partitionedStepFourierKernel S n N' U A C E₁ E₂) := open Function CompletedFamilyFiltration in by
  obtain ⟨hProfileUniformBound, hBA⟩ := hA.2.1
  choose localUpperBound hBc using fun j => (hHeckeValueNeZero j).2.1
  set testLowerProfileBound : ℝ≥0 := ∑ j, localUpperBound j with testLowerBoundSumDef
  have hTestLowerProfilesUniformBound : ∀ j m μ, hSupportedConeStructure j m μ ≤ testLowerProfileBound := fun j m μ =>
    (hBc j m μ).trans (Finset.single_le_sum (f := localUpperBound) (fun _ _ => zero_le) (Finset.mem_univ j))
  set Λ : ℝ := (logDigitMeasure p).real Set.univ with digitMeasureMassDef
  have hPenaltyNonneg : 0 ≤ Λ := measureReal_nonneg
  have hε0 : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
  set cellErrorCoefficient : ℝ := (1 + 4 * n) * (p ^ 2 + hProfileUniformBound * p) + (2 * n + 3) * hProfileUniformBound * p ^ 2 with cellErrorCoefficientDef
  set StatusCodeIndex : ℝ := n * (testLowerProfileBound * p * Λ + cellErrorCoefficient * Λ) with partitionErrorConstantDef
  have hCoordinateControl : 0 ≤ StatusCodeIndex := by positivity
  refine ⟨δ / (StatusCodeIndex + 1), by positivity, fun δ' base_error_nonneg hMeshBelowThreshold ι _ U hU N hNN' nodeTestProfileIndex L L' hLimitPullbackEq => ?_⟩
  have hRequiredEstimate : δ' * StatusCodeIndex ≤ δ := by
    refine (mul_le_mul_of_nonneg_right hMeshBelowThreshold hCoordinateControl).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨hpos, hUI, hγ⟩ := fine_partition_pos_subset_gap_zero (A := A) (C := C) (n := n) hU
  have hφ := residual_lower_profile_bounded_decreasing hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  have hinv : ∀ v, invFun (primePointEmbedding (K := PrimeFieldClosure p) p) (primePointEmbedding p v) = v := fun v =>
    Function.leftInverse_invFun (primePointEmbedding p).injective v
  unfold partitionedStepFourierKernel
  refine le_trans ?_ ((assembled_cell_kernel_properties S hW hN' hE hU.1 hU.2.1 hUI (cellGapInfimum n U A C) hγ hφ).2.2.2
    (N.map (primePointEmbedding p)) _)
  set auxResidueFiltration : ℝ := 1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ - (2 * n + 3) * δ' with slopeLossFactorDef
  set nodeCellSlopeLowerBound : OnePoint (ZMod p) → ℕ × ι → ℝ := fun v q =>
    limitTowerPairing p n (testUpperProfiles (nodeTestProfileIndex v) + hSupportedConeStructure (nodeTestProfileIndex v)) (buildLocalModel q.1 (restrictedIdentityWeight (U q.2))) +
      digitWeightPairing p (restrictToDigitInterval p (hSupportedConeStructure (nodeTestProfileIndex v) q.1)) (restrictedIdentityWeight (U q.2)) +
      ((⨅ μ : U q.2, ρ (nodeTestProfileIndex v) q.1 μ : ℝ≥0) : ℝ) * digitWeightMass p (restrictedIdentityWeight (U q.2)) * auxResidueFiltration with cellGapBonusDef
  have hPartitionTermEstimate : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (cellGapInfimum n U A C q.1 q.2 : ℝ) * (∑ v ∈ N, nodeCellSlopeLowerBound v q - digitWeightPairing p (restrictedIdentityWeight (U q.2)) (restrictedIdentityWeight (U q.2))) ≤
        (cellGapInfimum n U A C q.1 q.2 : ℝ) * divisorDegree (N.map (primePointEmbedding p))
          (fun v => assemblePrimePowerDigitFiltration S n (testUpperProfiles (nodeTestProfileIndex (invFun (primePointEmbedding p) v)))
              (L (invFun (primePointEmbedding p) v)) ⊞₂
            assemblePrimePowerDigitFiltration S n (hSupportedConeStructure (nodeTestProfileIndex (invFun (primePointEmbedding p) v)))
              (L' (invFun (primePointEmbedding p) v))) (normalizedStepFourierKernel S n N' (U q.2) q.1 E₁ E₂) := by
    rintro ⟨m, i⟩ hq
    have hm : m < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ cellGapInfimum n U A C m i from zero_le) with h0 | hDerivedCaseBound
    · simp [← h0]
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    unfold divisorDegree
    rw [Finset.sum_map]
    have hDiagonalOrDecayFormula := normalized_step_kernel_defect_le S hW (hU.1 i) (hUI i) hm hN' hE (E₁ := E₁) (E₂ := E₂)
    have hκ : 0 ≤ digitWeightPairing p (restrictedIdentityWeight (U i)) (restrictedIdentityWeight (U i)) :=
      integral_nonneg fun μ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    have hKernelDefectUpper : (normalizedStepFourierKernel S n N' (U i) m E₁ E₂).degreeDefect ≤ digitWeightPairing p (restrictedIdentityWeight (U i)) (restrictedIdentityWeight (U i)) := by
      refine hDiagonalOrDecayFormula.trans ?_
      nlinarith
    have statusFlagWeight : ∀ v ∈ N, nodeCellSlopeLowerBound v (m, i) ≤ asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v)
        (assemblePrimePowerDigitFiltration S n (testUpperProfiles (nodeTestProfileIndex (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) (primePointEmbedding (K := PrimeFieldClosure p) p v))))
            (L (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) (primePointEmbedding (K := PrimeFieldClosure p) p v))) ⊞₂
          assemblePrimePowerDigitFiltration S n (hSupportedConeStructure (nodeTestProfileIndex (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) (primePointEmbedding (K := PrimeFieldClosure p) p v))))
            (L' (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) (primePointEmbedding (K := PrimeFieldClosure p) p v))))
        (normalizedStepFourierKernel S n N' (U i) m E₁ E₂) := by
      intro v statusFlagWeight
      rw [hinv v]
      obtain ⟨lo, hlo, hSetContainedInBand⟩ := hU.2.2.2.1 i
      refine fourier_pairing_lower_bound S hW hN' hE (hU.1 i) (hUI i) hlo base_error_nonneg.le hSetContainedInBand hm
        (Finset.disjoint_left.1 hNN' statusFlagWeight) (hLimitPullbackEq v statusFlagWeight) (haJ _) (hHeckeValueNeZero _)
        (fun μ hμ => (hρ _ _).2 μ (hUI i hμ)) (fun μ hμ => ?_) ?_
      · refine hTestGapDominatesExtraWeight _ m μ (hUI i hμ) ?_
        have h1 := cell_gap_infimum_mul_le_gap (A := A) (C := C) (U := U) hm hμ (hpos i μ hμ)
        have h2 : 0 < cellGapInfimum n U A C m i * μ.toNNReal :=
          mul_pos hDerivedCaseBound (Real.toNNReal_pos.2 (hpos i μ hμ))
        exact tsub_pos_iff_lt.1 (h2.trans_le h1)
      · rcases hProjectionPreserves (nodeTestProfileIndex v) with ⟨t, ht⟩ | hint
        · exact Or.inl ⟨t, fun μ hμ => ht m μ hμ⟩
        · exact Or.inr hint
    have := Finset.sum_le_sum statusFlagWeight
    simp only [nodeCellSlopeLowerBound] at this ⊢
    linarith
  have hcst : ∑ v ∈ N, limitTowerPairing p n (testUpperProfiles (nodeTestProfileIndex v) + hSupportedConeStructure (nodeTestProfileIndex v)) (residualLowerDigitProfile n U A C) ≤
      divisorDegree (N.map (primePointEmbedding p))
          (fun v => assemblePrimePowerDigitFiltration S n (testUpperProfiles (nodeTestProfileIndex (invFun (primePointEmbedding p) v)))
              (L (invFun (primePointEmbedding p) v)) ⊞₂
            assemblePrimePowerDigitFiltration S n (hSupportedConeStructure (nodeTestProfileIndex (invFun (primePointEmbedding p) v)))
              (L' (invFun (primePointEmbedding p) v)))
        (constantLift (IsAdmissibleReindexing.frobeniusAction (PrimeFieldClosure p) p) (projectiveDigitPair S n (residualLowerDigitProfile n U A C) (residualLowerDigitProfile n U A C) E₁ E₂
          ((0 : ZMod p) : OnePoint (ZMod p)))) := by
    rw [filtration_objective_const, Finset.sum_map]
    refine Finset.sum_le_sum fun v statusFlagWeight => ?_
    simp only [hinv v]
    have h := profile_overlap_le_adapted_pairing S (haJ (nodeTestProfileIndex v)) (hHeckeValueNeZero (nodeTestProfileIndex v)) hφ hφ (fun m μ _ => ⟨le_rfl, hφ.2.2.1 m μ⟩) hE (hLimitPullbackEq v statusFlagWeight)
      ((0 : ZMod p) : OnePoint (ZMod p))
    have h0 : ∑ m ∈ Finset.range n, digitWeightPairing p (restrictToDigitInterval p (testUpperProfiles (nodeTestProfileIndex v) m ⊓ hSupportedConeStructure (nodeTestProfileIndex v) m))
        (restrictToDigitInterval p (residualLowerDigitProfile n U A C m - residualLowerDigitProfile n U A C m)) = 0 :=
      Finset.sum_eq_zero fun m _ => by simp [digitWeightPairing, restrictToDigitInterval]
    linarith
  have hNodewiseApproximationBound : ∀ v ∈ N,
      limitTowerPairing p n (testUpperProfiles (nodeTestProfileIndex v) + hSupportedConeStructure (nodeTestProfileIndex v)) C +
          ∑ m ∈ Finset.range n, digitWeightPairing p (restrictToDigitInterval p (hSupportedConeStructure (nodeTestProfileIndex v) m + ρ (nodeTestProfileIndex v) m)) (restrictToDigitInterval p (A m - C m)) -
          4 * n * (N'.card : ℝ)⁻¹ *
            ∑ m ∈ Finset.range n, digitWeightPairing p (restrictToDigitInterval p (ρ (nodeTestProfileIndex v) m)) (restrictToDigitInterval p (A m - C m)) ≤
        limitTowerPairing p n (testUpperProfiles (nodeTestProfileIndex v) + hSupportedConeStructure (nodeTestProfileIndex v)) (residualLowerDigitProfile n U A C) +
          ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (cellGapInfimum n U A C q.1 q.2 : ℝ) * nodeCellSlopeLowerBound v q + δ :=
    fun v _ => adjusted_gap_valuation_le_cell_sum hW hA hC hAC hBA hTestLowerProfilesUniformBound hρ base_error_nonneg.le hU (nodeTestProfileIndex v) (haJ (nodeTestProfileIndex v)) (hHeckeValueNeZero (nodeTestProfileIndex v)) hε0 hRequiredEstimate
  have hNormPreservation := cell_gap_energy_sum_le_gap_moment hA hC hAC hU
  have hsum := Finset.sum_le_sum hPartitionTermEstimate
  simp only [mul_sub, Finset.sum_sub_distrib] at hsum
  have hswap : ∑ v ∈ N, ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (cellGapInfimum n U A C q.1 q.2 : ℝ) * nodeCellSlopeLowerBound v q =
      ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (cellGapInfimum n U A C q.1 q.2 : ℝ) * ∑ v ∈ N, nodeCellSlopeLowerBound v q := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
  have node_prime_approx := Finset.sum_le_sum hNodewiseApproximationBound
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hswap] at node_prime_approx
  linarith

end ShuktaAnalysis.Cone.PartitionedFourierApproximation
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone.ProjectiveProfileDecomposition
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] (N : Finset (OnePoint (ZMod p)))

/-- Computes the piecewise-constant excess coefficient on a partition piece from normalized profile gaps. -/
def piecewiseExcessCoeff (ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0) (m : ℕ) (i : ι) : ℝ≥0 :=
  Real.toNNReal ((∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i)) - 2)

/-- Rescales the piecewise excess coefficients by 1 - 2/|N| for levels below n and sets higher levels to zero. -/
def normalizedExcessWeight (n : ℕ) (ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0) : ℕ → ι → ℝ≥0 :=
  fun m i => if m < n then piecewiseExcessCoeff N ω m i / (1 - 2 * (N.card : ℝ≥0)⁻¹) else 0

/-- Defines the residual nonnegative digit profile obtained by subtracting weighted excess tails from the lower combined profile. -/
def residualDigitProfile (n : ℕ) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0) :
    ℕ → ℝ → ℝ≥0 :=
  fun j μ => lowerFourierDigitProfile N a c j μ - ((N.card : ℝ≥0)⁻¹ * cellWeightedDigitProfile U γ j μ +
    ∑ m ∈ (Finset.range n).filter (j < ·), cellWeightedDigitProfile U γ m μ)

theorem excess_sub_eq_piecewiseExcessCoeff_mul {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}
    {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0} (hω : ∀ v ∈ N, ∀ m i, ∀ μ ∈ U i, a v m μ - c v m μ = ω v m i * μ.toNNReal)
    (m : ℕ) (i : ι) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ∈ U i) :
    scaledDiagonalScore N (a - c) m μ = piecewiseExcessCoeff N ω m i * μ.toNNReal := by
  unfold scaledDiagonalScore piecewiseExcessCoeff
  have hd : ∀ v ∈ N, (((a - c) v m μ : ℝ≥0) : ℝ) = ω v m i * μ := by
    intro v statusFlagWeight
    have : (a - c) v m μ = a v m μ - c v m μ := rfl
    rw [this, hω v statusFlagWeight m i μ hμ, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  have hsum : ∑ v ∈ N, (2 * min (((a - c) v m μ : ℝ≥0) : ℝ) μ - ((a - c) v m μ : ℝ≥0)) =
      μ * ∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v statusFlagWeight => ?_
    rw [hd v statusFlagWeight]
    have : min ((ω v m i : ℝ) * μ) μ = min (ω v m i : ℝ) 1 * μ := by
      rw [min_mul_of_nonneg _ _ hμ0.le, one_mul]
    rw [this]
    ring
  rw [hsum, show μ * (∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i)) - 2 * μ =
      μ * ((∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i)) - 2) by ring, Real.toNNReal_mul hμ0.le, mul_comm]

/-- Bundles the interlacing, measurability, and piecewise-linear gap hypotheses on a family of digit profiles. -/
structure PiecewiseProfileHypothesis (n : ℕ) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (U : ι → Set ℝ)
    (ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0) : Prop where
  hW : HasExplicitDigitIntervalCriteria
  ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v)
  hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v)
  hac : ∀ v i, ∀ μ ∈ openDigitInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ
  hk : 3 ≤ N.card
  parts_disjoint : Pairwise (Function.onFun Disjoint U)
  hUc : ⋃ i, U i = openDigitInterval p
  hω : ∀ v ∈ N, ∀ m i, ∀ μ ∈ U i, a v m μ - c v m μ = ω v m i * μ.toNNReal

theorem two_mul_inv_card_lt_one (hk : 3 ≤ N.card) : (2 : ℝ≥0) * (N.card : ℝ≥0)⁻¹ < 1 := by
  rw [← NNReal.coe_lt_coe]
  push_cast
  have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  rw [← div_eq_mul_inv, div_lt_one (by linarith)]
  linarith

theorem coe_one_sub_two_mul_inv_card (hk : 3 ≤ N.card) :
    ((1 - 2 * (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 1 - 2 * (N.card : ℝ)⁻¹ := by
  rw [NNReal.coe_sub (two_mul_inv_card_lt_one N hk).le]
  push_cast
  ring

variable {N} {n : ℕ} {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}
  {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0}

theorem scaled_excessStepProfile_eq_excess (H : PiecewiseProfileHypothesis N n a c U ω) (m : ℕ) {μ : ℝ} (hμ : μ ∈ openDigitInterval p) :
    (1 - 2 * (N.card : ℝ≥0)⁻¹) * cellWeightedDigitProfile U (normalizedExcessWeight N n ω) m μ = scaledDiagonalScore N (a - c) m μ := by
  have hμ1 : 1 < μ := hμ.1
  obtain ⟨i, hi⟩ : ∃ i, μ ∈ U i := by
    rw [← H.hUc] at hμ
    exact Set.mem_iUnion.1 hμ
  rw [PartitionedFourierApproximation.cell_weighted_profile_apply_of_mem H.parts_disjoint _ m hi]
  by_cases hm : m < n
  · rw [excess_sub_eq_piecewiseExcessCoeff_mul N H.hω m i (by linarith) hi]
    simp only [normalizedExcessWeight, if_pos hm]
    have hSideCondition : (1 - 2 * (N.card : ℝ≥0)⁻¹) ≠ 0 := (tsub_pos_of_lt (two_mul_inv_card_lt_one N H.hk)).ne'
    rw [← mul_assoc]
    congr 1
    rw [mul_div_assoc', mul_comm (1 - 2 * (N.card : ℝ≥0)⁻¹) (piecewiseExcessCoeff N ω m i), mul_div_assoc, div_self hSideCondition, mul_one]
  · have h0 : ∀ v, (((a - c) v m μ : ℝ≥0) : ℝ) = 0 := by
      intro v
      have ha0 : a v m = 0 := (H.ha v).2.2.2 m (not_lt.1 hm)
      have hc0 : c v m = 0 := (H.hc v).2.2.2 m (not_lt.1 hm)
      show ((a v m μ - c v m μ : ℝ≥0) : ℝ) = 0
      rw [ha0, hc0]
      simp
    simp only [normalizedExcessWeight, if_neg hm, zero_mul, mul_zero]
    symm
    unfold scaledDiagonalScore
    apply Real.toNNReal_of_nonpos
    simp only [h0, min_eq_left (by linarith : (0 : ℝ) ≤ μ), mul_zero, sub_zero, Finset.sum_const_zero]
    linarith

theorem excess_sub_le_sum_add (H : PiecewiseProfileHypothesis N n a c U ω) (j : ℕ) {μ : ℝ} (hμ : μ ∈ openDigitInterval p) :
    (scaledDiagonalScore N (a - c) j μ : ℝ) ≤ ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ) := by
  have hμ1 : 1 < μ := hμ.1
  refine (scaled_diagonal_score_le_weight_sum N (a - c) j (by linarith) H.hk).trans (Finset.sum_le_sum fun v _ => ?_)
  have : (((a - c) v j μ : ℝ≥0) : ℝ) ≤ a v j μ := NNReal.coe_le_coe.2 tsub_le_self
  have h2 : (0 : ℝ) ≤ c v j μ := NNReal.coe_nonneg _
  linarith

theorem lowerCombinedProfile_coe_eq (H : PiecewiseProfileHypothesis N n a c U ω) (j : ℕ) {μ : ℝ} (hμ : μ ∈ openDigitInterval p) :
    (lowerFourierDigitProfile N a c j μ : ℝ) = ((∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) - scaledDiagonalScore N (a - c) j μ) / 2 := by
  have hle : scaledDiagonalScore N (a - c) j μ ≤ ∑ v ∈ N, (a v j μ + c v j μ) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    exact excess_sub_le_sum_add H j hμ
  unfold lowerFourierDigitProfile restrictToDigitInterval
  rw [Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_sub hle]
  push_cast
  ring

theorem upperCombinedProfile_coe_eq (H : PiecewiseProfileHypothesis N n a c U ω) (j : ℕ) {μ : ℝ} (hμ : μ ∈ openDigitInterval p) :
    (upperFourierDigitProfile N a c j μ : ℝ) = ((∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) + scaledDiagonalScore N (a - c) j μ) / 2 := by
  unfold upperFourierDigitProfile restrictToDigitInterval
  rw [Set.indicator_of_mem hμ, NNReal.coe_div]
  push_cast
  ring


theorem profileResidualSeq_antitone_and_nonneg (H : PiecewiseProfileHypothesis N n a c U ω) {μ : ℝ} (hμ : μ ∈ openDigitInterval p) (j : ℕ) :
    residualProfileSeq n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (scaledDiagonalScore N (a - c) j μ : ℝ)) (fun j => (cellWeightedDigitProfile U (normalizedExcessWeight N n ω) j μ : ℝ)) (j + 1) ≤ residualProfileSeq n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (scaledDiagonalScore N (a - c) j μ : ℝ)) (fun j => (cellWeightedDigitProfile U (normalizedExcessWeight N n ω) j μ : ℝ)) j ∧
      0 ≤ residualProfileSeq n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (scaledDiagonalScore N (a - c) j μ : ℝ)) (fun j => (cellWeightedDigitProfile U (normalizedExcessWeight N n ω) j μ : ℝ)) j := by
  have hμ1 : 1 < μ := hμ.1
  have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast H.hk
  have hTransformNondegenerate : ∀ j, (1 - 2 * (N.card : ℝ)⁻¹) * (cellWeightedDigitProfile U (normalizedExcessWeight N n ω) j μ : ℝ) = scaledDiagonalScore N (a - c) j μ := by
    intro j
    rw [← coe_one_sub_two_mul_inv_card N H.hk, ← NNReal.coe_mul, scaled_excessStepProfile_eq_excess H j hμ]
  have hTauLeGap : ∀ j, (cellWeightedDigitProfile U (normalizedExcessWeight N n ω) j μ : ℝ) ≤ ∑ v ∈ N, ((a v j μ : ℝ) - c v j μ) := by
    intro j
    have hb := card_mul_excess_le_sum N (a - c) j (by linarith : (0 : ℝ) < μ) H.hk
    have hs : ∑ v ∈ N, (((a - c) v j μ : ℝ≥0) : ℝ) = ∑ v ∈ N, ((a v j μ : ℝ) - c v j μ) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      show ((a v j μ - c v j μ : ℝ≥0) : ℝ) = _
      rw [NNReal.coe_sub ((H.hac v j μ hμ).1)]
    rw [hs] at hb
    have e := hTransformNondegenerate j
    have hIndexScalePositive : (0 : ℝ) < N.card := by linarith
    have e2 : (N.card : ℝ) * (scaledDiagonalScore N (a - c) j μ : ℝ) = (N.card - 2) * (cellWeightedDigitProfile U (normalizedExcessWeight N n ω) j μ : ℝ) := by
      rw [← e]
      field_simp
    rw [e2] at hb
    exact le_of_mul_le_mul_left hb (by linarith)
  have hz : ∀ j, n ≤ j → (∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) = 0 ∧ (scaledDiagonalScore N (a - c) j μ : ℝ) = 0 ∧
      (cellWeightedDigitProfile U (normalizedExcessWeight N n ω) j μ : ℝ) = 0 := by
    intro j hj
    have ht : cellWeightedDigitProfile U (normalizedExcessWeight N n ω) j μ = 0 := by
      simp [cellWeightedDigitProfile, normalizedExcessWeight, not_lt.2 hj]
    refine ⟨?_, ?_, by rw [ht]; rfl⟩
    · refine Finset.sum_eq_zero fun v _ => ?_
      rw [(H.ha v).2.2.2 j hj, (H.hc v).2.2.2 j hj]
      simp
    · rw [← hTransformNondegenerate j, ht]
      simp
  exact residualProfileSeq_antitone_and_nonneg n (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => ∑ v ∈ N, ((a v j μ : ℝ) - c v j μ)) (fun j => (scaledDiagonalScore N (a - c) j μ : ℝ)) (fun j => (cellWeightedDigitProfile U (normalizedExcessWeight N n ω) j μ : ℝ)) hTransformNondegenerate (fun j => NNReal.coe_nonneg _) hTauLeGap
    (sum_profile_gap_add_succ_le N (fun v j => H.hac v j μ hμ)) hz j


/-- Bounds the excess tail sum by the lower combined profile and identifies the residual profile with the real sequence. -/
theorem excessTail_le_lowerCombined_and_coe_eq (H : PiecewiseProfileHypothesis N n a c U ω) {μ : ℝ} (hμ : μ ∈ openDigitInterval p) (j : ℕ) :
    ((N.card : ℝ≥0)⁻¹ * cellWeightedDigitProfile U (normalizedExcessWeight N n ω) j μ + ∑ m ∈ (Finset.range n).filter (j < ·), cellWeightedDigitProfile U (normalizedExcessWeight N n ω) m μ) ≤ lowerFourierDigitProfile N a c j μ ∧
      ((residualDigitProfile N n a c U (normalizedExcessWeight N n ω)) j μ : ℝ) = residualProfileSeq n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (scaledDiagonalScore N (a - c) j μ : ℝ)) (fun j => (cellWeightedDigitProfile U (normalizedExcessWeight N n ω) j μ : ℝ)) j := by
  have hr := (profileResidualSeq_antitone_and_nonneg H hμ j).2
  unfold residualProfileSeq at hr
  have hle : ((N.card : ℝ≥0)⁻¹ * cellWeightedDigitProfile U (normalizedExcessWeight N n ω) j μ + ∑ m ∈ (Finset.range n).filter (j < ·), cellWeightedDigitProfile U (normalizedExcessWeight N n ω) m μ) ≤ lowerFourierDigitProfile N a c j μ := by
    rw [← NNReal.coe_le_coe, lowerCombinedProfile_coe_eq H j hμ]
    push_cast
    linarith
  refine ⟨hle, ?_⟩
  unfold residualDigitProfile residualProfileSeq
  rw [NNReal.coe_sub hle, lowerCombinedProfile_coe_eq H j hμ]
  push_cast
  ring

theorem reconstructed_add_scaled_eq_lower (H : PiecewiseProfileHypothesis N n a c U ω) {μ : ℝ} (hμ : μ ∈ openDigitInterval p) (j : ℕ) :
    profileWithDigitWeightTail n U (normalizedExcessWeight N n ω) (residualDigitProfile N n a c U (normalizedExcessWeight N n ω)) j μ + (N.card : ℝ≥0)⁻¹ * cellWeightedDigitProfile U (normalizedExcessWeight N n ω) j μ =
      lowerFourierDigitProfile N a c j μ := by
  have hle := (excessTail_le_lowerCombined_and_coe_eq H hμ j).1
  unfold profileWithDigitWeightTail residualDigitProfile
  rw [add_assoc, add_comm (∑ m ∈ (Finset.range n).filter (j < ·), cellWeightedDigitProfile U (normalizedExcessWeight N n ω) m μ),
    tsub_add_cancel_of_le hle]

theorem lowerCombinedProfile_eq_zero_of_ge (H : PiecewiseProfileHypothesis N n a c U ω) {j : ℕ} (hj : n ≤ j) : lowerFourierDigitProfile N a c j = 0 := by
  funext μ
  have ha0 : ∀ v, a v j = 0 := fun v => (H.ha v).2.2.2 j hj
  have hc0 : ∀ v, c v j = 0 := fun v => (H.hc v).2.2.2 j hj
  simp [lowerFourierDigitProfile, restrictToDigitInterval, Set.indicator_apply, ha0, hc0]

theorem measurable_lowerCombinedProfile (H : PiecewiseProfileHypothesis N n a c U ω) (j : ℕ) : Measurable (lowerFourierDigitProfile N a c j) := by
  have hProfileRegularityBound : ∀ v, Measurable (a v j) := fun v => (H.ha v).1 j
  have hShiftOrSizeBound : ∀ v, Measurable (c v j) := fun v => (H.hc v).1 j
  have hInterpolantDistances : ∀ v, Measurable fun μ => (((a - c) v j μ : ℝ≥0) : ℝ) :=
    fun v => ((hProfileRegularityBound v).sub (hShiftOrSizeBound v)).coe_nnreal_real
  have hg : Measurable (scaledDiagonalScore N (a - c) j) := by
    unfold scaledDiagonalScore
    refine Measurable.real_toNNReal (Measurable.sub (Finset.measurable_sum _ fun v _ => ?_)
      (measurable_const.mul measurable_id))
    exact (measurable_const.mul ((hInterpolantDistances v).min measurable_id)).sub (hInterpolantDistances v)
  unfold lowerFourierDigitProfile restrictToDigitInterval
  refine Measurable.indicator ?_ measurable_set_digit_interval
  exact ((Finset.measurable_sum _ fun v _ => (hProfileRegularityBound v).add (hShiftOrSizeBound v)).sub hg).div_const _

theorem measurable_excessStepProfile {U : ι → Set ℝ} (hMeasurableCells : ∀ i, MeasurableSet (U i)) (γ : ℕ → ι → ℝ≥0) (m : ℕ) :
    Measurable (cellWeightedDigitProfile U γ m) := by
  unfold cellWeightedDigitProfile
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_real_toNNReal.indicator (hMeasurableCells i))

/-- Proves that the residual digit profile is a bounded decreasing digit profile of depth n. -/
theorem residualDigitProfile_boundedDecreasing (H : PiecewiseProfileHypothesis N n a c U ω) (hMeasurableCells : ∀ i, MeasurableSet (U i)) :
    IsBoundedDecreasingDigitProfile n (residualDigitProfile N n a c U (normalizedExcessWeight N n ω)) := by
  classical
  choose profileUpperBound hCellCircuitBounds using fun v => (H.ha v).2.1
  choose localUpperBound hBc using fun v => (H.hc v).2.1
  refine ⟨fun j => ?_, ⟨∑ v ∈ N, (profileUpperBound v + localUpperBound v), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold residualDigitProfile
    exact (measurable_lowerCombinedProfile H j).sub ((measurable_const.mul (measurable_excessStepProfile hMeasurableCells _ j)).add
      (Finset.measurable_sum _ fun m _ => measurable_excessStepProfile hMeasurableCells _ m))
  · unfold residualDigitProfile lowerFourierDigitProfile restrictToDigitInterval
    refine tsub_le_self.trans ?_
    rw [Set.indicator_apply]
    split_ifs
    · refine (NNReal.half_le_self _).trans (tsub_le_self.trans (Finset.sum_le_sum fun v _ => ?_))
      exact add_le_add (hCellCircuitBounds v j μ) (hBc v j μ)
    · exact bot_le
  · by_cases hμ : μ ∈ openDigitInterval p
    · rw [← NNReal.coe_le_coe, (excessTail_le_lowerCombined_and_coe_eq H hμ (j + 1)).2, (excessTail_le_lowerCombined_and_coe_eq H hμ j).2]
      exact (profileResidualSeq_antitone_and_nonneg H hμ j).1
    · have : lowerFourierDigitProfile N a c (j + 1) μ = 0 := by
        simp [lowerFourierDigitProfile, restrictToDigitInterval, Set.indicator_of_notMem hμ]
      simp [residualDigitProfile, this]
  · funext μ
    simp [residualDigitProfile, lowerCombinedProfile_eq_zero_of_ge H hj]


theorem sum_product_step_basis_eq_tail_add {γ : ℕ → ι → ℝ≥0} (hγ : ∀ m, n ≤ m → γ m = 0) (t : ℝ≥0) (i : ℕ) (μ : ℝ)
    (f : Set ℝ → ℕ → ℝ≥0 → ℕ → ℝ → ℝ≥0)
    (hf : ∀ V m j, f V m t j = if j < m then restrictedIdentityWeight V else if j = m then t • restrictedIdentityWeight V else 0) :
    ∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 * f (U q.2) q.1 t i μ =
      ∑ m ∈ (Finset.range n).filter (i < ·), cellWeightedDigitProfile U γ m μ + t * cellWeightedDigitProfile U γ i μ := by
  classical
  rw [Finset.sum_product]
  have inner : ∀ m, ∑ i' : ι, γ m i' * f (U i') m t i μ =
      (if i < m then cellWeightedDigitProfile U γ m μ else 0) + (if i = m then t * cellWeightedDigitProfile U γ m μ else 0) := by
    intro m
    simp only [hf]
    by_cases h1 : i < m
    · have h2 : i ≠ m := by omega
      simp [h1, h2, cellWeightedDigitProfile]
    · by_cases h2 : i = m
      · subst h2
        simp [cellWeightedDigitProfile, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl fun m _ => inner m, Finset.sum_add_distrib, ← Finset.sum_filter]
  congr 1
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · have : n ≤ i := by simpa using h
    simp [cellWeightedDigitProfile, hγ i this]

/-- Decomposes the restricted upper combined profile into elementary step profiles plus the residual profile. -/
theorem restrict_upperCombinedProfile_eq_sum (H : PiecewiseProfileHypothesis N n a c U ω) (i : ℕ) :
    restrictToDigitInterval p (upperFourierDigitProfile N a c i) = ∑ q ∈ Finset.range n ×ˢ Finset.univ,
      (normalizedExcessWeight N n ω) q.1 q.2 • restrictToDigitInterval p (upperSplitDigitProfile (U q.2) q.1 (N.card : ℝ≥0)⁻¹ i) + restrictToDigitInterval p ((residualDigitProfile N n a c U (normalizedExcessWeight N n ω)) i) := by
  have hγ : ∀ m, n ≤ m → (normalizedExcessWeight N n ω) m = 0 := fun m hm => funext fun _ => ite_eq_right (not_lt.2 hm)
  funext μ
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hμ : μ ∈ openDigitInterval p
  · simp only [restrictToDigitInterval, Set.indicator_of_mem hμ]
    have hs := sum_product_step_basis_eq_tail_add (U := U) hγ (1 - (N.card : ℝ≥0)⁻¹) i μ (fun V m _ => upperSplitDigitProfile V m (N.card : ℝ≥0)⁻¹)
      (fun V m j => by simp only [upperSplitDigitProfile])
    rw [hs]
    have hr := (excessTail_le_lowerCombined_and_coe_eq H hμ i).2
    have hTransformNondegenerate := scaled_excessStepProfile_eq_excess H i hμ
    have hInvCardLeOne : (N.card : ℝ≥0)⁻¹ ≤ 1 := by
      have := two_mul_inv_card_lt_one N H.hk
      rw [← NNReal.coe_le_coe, ← NNReal.coe_lt_coe] at *
      push_cast at *
      linarith [inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) N.card)]
    rw [← NNReal.coe_inj]
    push_cast [NNReal.coe_sub hInvCardLeOne]
    have hScaledExcessEq : (1 - 2 * (N.card : ℝ)⁻¹) * (cellWeightedDigitProfile U (normalizedExcessWeight N n ω) i μ : ℝ) = (scaledDiagonalScore N (a - c) i μ : ℝ) := by
      rw [← coe_one_sub_two_mul_inv_card N H.hk, ← NNReal.coe_mul, hTransformNondegenerate]
    rw [upperCombinedProfile_coe_eq H i hμ, hr]
    unfold residualProfileSeq
    push_cast
    linear_combination (-1 : ℝ) * hScaledExcessEq
  · simp [restrictToDigitInterval, Set.indicator_of_notMem hμ]

/-- Decomposes the restricted lower combined profile into elementary step profiles plus the residual profile. -/
theorem restrict_lowerCombinedProfile_eq_sum (H : PiecewiseProfileHypothesis N n a c U ω) (i : ℕ) :
    restrictToDigitInterval p (lowerFourierDigitProfile N a c i) = ∑ q ∈ Finset.range n ×ˢ Finset.univ,
      (normalizedExcessWeight N n ω) q.1 q.2 • restrictToDigitInterval p (lowerSplitDigitProfile (U q.2) q.1 (N.card : ℝ≥0)⁻¹ i) + restrictToDigitInterval p ((residualDigitProfile N n a c U (normalizedExcessWeight N n ω)) i) := by
  have hγ : ∀ m, n ≤ m → (normalizedExcessWeight N n ω) m = 0 := fun m hm => funext fun _ => ite_eq_right (not_lt.2 hm)
  funext μ
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hμ : μ ∈ openDigitInterval p
  · simp only [restrictToDigitInterval, Set.indicator_of_mem hμ]
    have hs := sum_product_step_basis_eq_tail_add (U := U) hγ (N.card : ℝ≥0)⁻¹ i μ (fun V m _ => lowerSplitDigitProfile V m (N.card : ℝ≥0)⁻¹)
      (fun V m j => by simp only [lowerSplitDigitProfile])
    rw [hs]
    have e := reconstructed_add_scaled_eq_lower H hμ i
    unfold profileWithDigitWeightTail at e
    rw [← e]
    ring
  · simp [restrictToDigitInterval, Set.indicator_of_notMem hμ]

theorem restrict_upper_add_lower_eq_sum (H : PiecewiseProfileHypothesis N n a c U ω) (i : ℕ) :
    restrictToDigitInterval p (upperFourierDigitProfile N a c i) + restrictToDigitInterval p (lowerFourierDigitProfile N a c i) =
      ∑ v ∈ N, (restrictToDigitInterval p (a v i) + restrictToDigitInterval p (c v i)) := by
  funext μ
  simp only [Pi.add_apply, Finset.sum_apply]
  by_cases hμ : μ ∈ openDigitInterval p
  · simp only [restrictToDigitInterval, Set.indicator_of_mem hμ]
    rw [← NNReal.coe_inj]
    push_cast
    rw [upperCombinedProfile_coe_eq H i hμ, lowerCombinedProfile_coe_eq H i hμ]
    ring
  · simp [restrictToDigitInterval, Set.indicator_of_notMem hμ]

end ShuktaAnalysis.Cone.ProjectiveProfileDecomposition
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone.ProjectiveProfileDecomposition
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations

theorem sum_pairing_le_finset_box_pairing {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {σ : Type} (t : Finset σ) (f : σ → X)
    (z : X) : ∑ q ∈ t, conePairing (f q) z ≤ conePairing (finsetBoxFold t f) z := by
  simpa only [cone_pairing_comm z] using ProjectiveAssemblyLinearity.sum_pairing_le_finset_box_pairing z t f

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}

omit [W.IsDense] in
/-- Proves Pythagorean additivity of squared radial norms for lattice convolutions of independent centered filtrations. -/
theorem radialNorm_sq_conv_of_indep [W.IsDense] {Γ Δ : Type} {Z₁ : DigitSampleSpace → Γ} {Z₂ : DigitSampleSpace → Δ} (hi : Indep Z₁ Z₂) {x y : W.M.F}
    (hx : IsNonpositiveOnFixedPoints x) (hx₁ : IsFixedOverVariable Z₁ x) (hy : IsFixedOverVariable Z₂ y) : radialNorm (x ⊞₂ y) ^ 2 = radialNorm x ^ 2 + radialNorm y ^ 2 := by
  have h := (box_product_identities_of_indep hi hx DigitCombination.replication_bound_zero (by rw [box_zero_right]; exact hx) hx₁ (ShiftedLatticeFiltration.zero_fixed_by_stabilizer Z₁) hy
    (ShiftedLatticeFiltration.zero_fixed_by_stabilizer Z₂)).1
  rw [box_zero_right] at h
  simpa [radialNorm] using h

end ShuktaAnalysis.Cone.ProjectiveProfileDecomposition
end
end
end

section
@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

variable {ι : Type} [Fintype ι]

/-- Constructs a piecewise-constant projective convolution decomposition matching the combined upper and lower digit profiles. -/
theorem exists_piecewise_projective_decomp (hW : HasExplicitDigitIntervalCriteria) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v))
    (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v)) (hac : ∀ v i, ∀ μ ∈ openDigitInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {U : ι → Set ℝ} (hMeasurableCells : ∀ i, MeasurableSet (U i))
    (parts_disjoint : Pairwise (Function.onFun Disjoint U)) (hUc : ⋃ i, U i = openDigitInterval p)
    (hconst : ∀ v ∈ N, ∀ m i, ∃ ω : ℝ≥0, ∀ μ ∈ U i, a v m μ - c v m μ = ω * μ.toNNReal)
    {Δ : Type} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Indep (commonRefinement E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, IsFixedOverVariable Z (y v)) :
    ∃ (γ : ℕ → ι → ℝ≥0) (φ : ℕ → ℝ → ℝ≥0), (∀ m, n ≤ m → γ m = 0) ∧ IsBoundedDecreasingDigitProfile n φ ∧
      (∀ m, ∀ μ ∈ openDigitInterval p, (1 - 2 * (N.card : ℝ≥0)⁻¹) * cellWeightedDigitProfile U γ m μ = scaledDiagonalScore N (a - c) m μ ∧
        profileWithDigitWeightTail n U γ φ m μ + (N.card : ℝ≥0)⁻¹ * cellWeightedDigitProfile U γ m μ = lowerFourierDigitProfile N a c m μ) ∧
      (cellStepFourierAssembly S n N U γ φ E₁ E₂ ⊞₂ primePointComplexFourierKernel N y).HasFiniteFiltrationDegree ∧
      (∀ s : OnePoint (ZMod p), (cellStepFourierAssembly S n N U γ φ E₁ E₂ ⊞₂ primePointComplexFourierKernel N y).evaluationFiber (primePointEmbedding (K := PrimeFieldClosure p) p s) =
        projectiveDigitPair S n (upperFourierDigitProfile N a c) (lowerFourierDigitProfile N a c) E₁ E₂ s ⊞₂ realPlaceFourierKernel p N y s) ∧
      ∀ s : OnePoint (ZMod p), radialNorm (projectiveDigitPair S n (upperFourierDigitProfile N a c) (lowerFourierDigitProfile N a c) E₁ E₂ s ⊞₂ realPlaceFourierKernel p N y s) ^ 2 ≤
        (∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) * CompletedFamilyFiltration.divisorDegree (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => projectiveDigitPair S n (a (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) (c (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂ y (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) (normalizedStepFourierKernel S n N (U q.2) q.1 E₁ E₂)) +
          CompletedFamilyFiltration.divisorDegree (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => projectiveDigitPair S n (a (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) (c (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂ y (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) (CompletedFamilyFiltration.constantLift (IsAdmissibleReindexing.frobeniusAction (PrimeFieldClosure p) p) (projectiveDigitPair S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) +
          CompletedFamilyFiltration.divisorDegree (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => projectiveDigitPair S n (a (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) (c (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂ y (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) (primePointComplexFourierKernel N y) := open ProjectiveProfileDecomposition ProjectiveAssemblyLinearity CompletedFamilyFiltration in by
  classical
  choose wt hwt using hconst
  let ω v m i := if h : v ∈ N then wt v h m i else 0
  have H : PiecewiseProfileHypothesis N n a c U ω :=
    ⟨hW, ha, hc, hac, hk, parts_disjoint, hUc, fun v hv m i => by simpa [ω, hv] using hwt v hv m i⟩
  let γ := normalizedExcessWeight N n ω
  let φ := residualDigitProfile N n a c U γ
  have hγ m (hm : n ≤ m) : γ m = 0 := funext fun _ => ite_eq_right (not_lt.2 hm)
  have hφ : IsBoundedDecreasingDigitProfile n φ := residualDigitProfile_boundedDecreasing H hMeasurableCells
  have hUI i := hUc ▸ Set.subset_iUnion U i
  obtain ⟨hfin, -, heval, -⟩ := assembled_cell_kernel_properties S hW hk hE hMeasurableCells parts_disjoint hUI γ hγ hφ
  have hsplit := inv_node_card_le_one_sub_inv hk
  have hA := upper_fourier_profile_bounded_decreasing (N := N) hW ha hc hac
  have hC := lower_fourier_profile_bounded_decreasing (N := N) hW ha hc hac
  have hCA i μ hμ := (fourier_profiles_interleave (N := N) hW ha hc hac i μ hμ).1
  let t := Finset.range n ×ˢ (Finset.univ : Finset ι)
  have ht {q} : q ∈ t → q.1 < n := by simp [t]
  have hEval s : (cellStepFourierAssembly S n N U γ φ E₁ E₂).evaluationFiber (primePointEmbedding p s) =
      projectiveDigitPair S n (upperFourierDigitProfile N a c) (lowerFourierDigitProfile N a c) E₁ E₂ s := by
    rw [heval s]
    congr 1 <;> funext m μ
    all_goals
      by_cases hμ : μ ∈ openDigitInterval p
      swap
      · simp [profileWithDigitWeightTail, φ, residualDigitProfile, upperFourierDigitProfile, lowerFourierDigitProfile,
          restrictToDigitInterval, hμ,
          PartitionedFourierApproximation.cell_weighted_profile_eq_zero_outside γ _ fun i hi => hμ (hUI i hi)]
    · apply tsub_eq_of_eq_add
      apply NNReal.eq
      have e1 := congrArg NNReal.toReal (scaled_excessStepProfile_eq_excess H m hμ)
      have e2 := congrArg NNReal.toReal (reconstructed_add_scaled_eq_lower H hμ m)
      push_cast [coe_one_sub_two_mul_inv_card N hk, upperCombinedProfile_coe_eq H m hμ,
        lowerCombinedProfile_coe_eq H m hμ] at e1 e2 ⊢
      linear_combination e1 + e2
    · exact reconstructed_add_scaled_eq_lower H hμ m
  have hfix s : IsFixedOverVariable Z (realPlaceFourierKernel p N y s) := by
    refine FlatWindowPairing.projective_conv_fixed_by_stabilizer (fun v hv => ?_) _
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
    simpa only [ProjectiveDigit.invFun_prime_field_point_apply] using hy w hw
  have hRep := @FiniteGradedFamilyFiltration.projective_assembly_replication_fixed p _ W _ D S n E₁ E₂
  have hPairingZero {b d} hb hd s {x : W.M.F} (hx : IsFixedOverVariable Z x) :=
    let h := @hRep b d hb hd hE s
    (cone_pairing_comm x _).trans (pairing_eq_zero_of_indep integerNodeProjectiveConv h.1 h.2 hx)
  refine ⟨γ, φ, hγ, hφ, fun m μ hμ => ⟨scaled_excessStepProfile_eq_excess H m hμ, reconstructed_add_scaled_eq_lower H hμ m⟩,
    hfin.box (prime_point_complex_kernel_properties N y).fin, fun s => ?_, fun s => ?_⟩
  · rw [eval_box_of_inner_le]
    all_goals rw [hEval, prime_point_complex_kernel_eval]
    rw [cone_pairing_comm, hPairingZero hA hC s (hfix s), cone_pairing_comm]
    unfold cellStepFourierAssembly
    refine (pairing_sum_le_pairing_box _ _ _).trans' (add_nonneg ?_ ?_)
    · refine (ProjectiveAssemblyLinearity.sum_pairing_le_finset_box_pairing _ t _).trans' (Finset.sum_nonneg fun q hq => ?_)
      simp only [normalizedStepFourierKernel, cone_pairing_smul_right]
      refine mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (NNReal.coe_nonneg _) ?_)
      have hpre := @ProjectiveAssemblyLinearity.is_bounded_decreasing_prefix_profile p n (U q.2) (hMeasurableCells q.2) (hUI q.2)
      exact (Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun w _ => hPairingZero (hpre (ht hq)) (hpre (ht hq).le) w (hy v hv)).ge.trans
        (sum_cross_pairing_le_complex_kernels N y _)
    · rw [cone_pairing_comm]
      exact (Finset.sum_eq_zero fun w hw => hPairingZero hφ hφ _ (hy w hw)).ge.trans (sum_pairing_le_complex_kernel_lift N y _)
  have hUpperStep q (hq : q ∈ t) := upper_split_profile_bounded_decreasing (ε := (N.card : ℝ≥0)⁻¹) (hMeasurableCells q.2) (hUI q.2) (ht hq)
  have hLowerStep q (hq : q ∈ t) := lower_split_profile_bounded_decreasing (hMeasurableCells q.2) (hUI q.2) (ht hq) (hsplit.trans tsub_le_self)
  have dw := @DigitCutoffIdentities.is_digit_weight_restrict_profile p _ n
  have hResidualPairing : limitTowerPairing p n (upperFourierDigitProfile N a c) φ + limitTowerPairing p n (lowerFourierDigitProfile N a c) φ =
      ∑ v ∈ N, (limitTowerPairing p n (a v) φ + limitTowerPairing p n (c v) φ) := by
    simp_rw [limitTowerPairing, digit_weight_pairing_symm _ (restrictToDigitInterval p (φ _)), ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd := dw hφ i
    have ha' v := dw (ha v) i
    have hc' v := dw (hc v) i
    simp_rw [← digit_weight_pairing_add_right (dw hA i) (dw hC i) hd, restrict_upper_add_lower_eq_sum H i,
      DigitProfileExtraction.digit_weight_pairing_sum_of_weights hd N (fun v => (ha' v).add (hc' v)),
      digit_weight_pairing_add_right (ha' _) (hc' _) hd]
  have hRepAC := hRep hA hC hE s
  rw [radialNorm_sq_conv_of_indep integerNodeProjectiveConv hRepAC.1 hRepAC.2 (hfix s),
    ← cone_pairing_self, pairing_projective_digit_pair_same S hA hA hC hC hCA hCA hE s]
  rw [PartitionedFourierApproximation.tower_pairing_decomp t (fun q => γ q.1 q.2) hA hφ (fun q hq => dw (hUpperStep q hq)) (restrict_upperCombinedProfile_eq_sum H),
    PartitionedFourierApproximation.tower_pairing_decomp t (fun q => γ q.1 q.2) hC hφ (fun q hq => dw (hLowerStep q hq)) (restrict_lowerCombinedProfile_eq_sum H),
    add_add_add_comm, hResidualPairing, ← Finset.sum_add_distrib]
  simp_rw [← mul_add]
  gcongr 3 with q hq
  · by_cases h0 : γ q.1 q.2 = 0
    · simp [h0]
    gcongr 1
    rw [← pairing_projective_digit_pair_same S hA (hUpperStep q hq) hC (hLowerStep q hq) hCA (fun i μ _ => lower_split_profile_le_upper hsplit i μ) hE s]
    refine fourier_profile_pairing_le_kernel_slope S hW (hMeasurableCells q.2) (hUI q.2) (ht hq) hk hE ha hc hac
      (fun v => ω v q.1 q.2) (fun v hv => H.hω v hv q.1 q.2) ?_ integerNodeProjectiveConv hy s
    intro μ hμ
    have hp := one_pos.trans (hUI q.2 hμ).1
    rw [excess_sub_eq_piecewiseExcessCoeff_mul N H.hω _ _ hp hμ]
    refine mul_pos (pos_iff_ne_zero.2 fun h => h0 ?_) (Real.toNNReal_pos.2 hp)
    simp [γ, normalizedExcessWeight, h]
  · simp only [filtration_objective_const, Finset.sum_map, ProjectiveDigit.invFun_prime_field_point_apply]
    gcongr 1 with w hw
    rw [cone_pairing_comm, ← projective_digit_pair_diag_eq_zero_index S hφ hE w]
    refine (le_of_eq ?_).trans (pairing_sum_le_pairing_box _ _ _)
    simp only [cone_pairing_comm (projectiveDigitPair S n φ φ E₁ E₂ w), pairing_projective_digit_pair_same S (ha w) hφ (hc w) hφ (fun i μ hμ => (hac w i μ hμ).1)
      (fun _ _ _ => le_rfl) hE w, hPairingZero hφ hφ w (hy w hw), add_zero]
  · simpa only [← prime_point_complex_kernel_eval N y s, norm_completed_filtration_eval, cone_box_comm,
      Finset.sum_eq_zero (fun v (_ : v ∈ N) => Finset.sum_eq_zero fun w hw => hPairingZero (ha v) (hc v) v (hy w hw)), add_zero] using
      complex_kernel_norm_sq_add_pairing_le N y (fun w => projectiveDigitPair S n (a w) (c w) E₁ E₂ w)

end ShuktaAnalysis.Cone
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

private theorem dist_pairDigitFiltration_le_sqrt_l2 {a c a' c' : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c)
    (ha' : IsBoundedDecreasingDigitProfile n a') (hc' : IsBoundedDecreasingDigitProfile n c') (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (projectiveDigitPair S n a c E₁ E₂ v) (projectiveDigitPair S n a' c' E₁ E₂ v) ≤ √(submoduleDimensionGap p n a a') + √(submoduleDimensionGap p n c c') := by
  have hl := (projective_pair_uniform_and_equivalent (p := p) hE v).1
  have h1 := dist_sq_assemble_prime_power S ha ha' hl.joint_uniform_fst
  have h2 := dist_sq_assemble_prime_power S hc hc' hl.snd
  unfold projectiveDigitPair indexedStep
  refine (MetricCone.dist_box_le_sum_dist _ _ _ _).trans (add_le_add ?_ ?_)
  · rw [← h1, Real.sqrt_sq dist_nonneg]
  · rw [← h2, Real.sqrt_sq dist_nonneg]

/-- Evaluates the squared radial norm of a pair digit filtration convolved with an independent Fourier kernel. -/
private theorem radialNorm_sq_pairDigit_conv_kernel {A C : ℕ → ℝ → ℝ≥0} (hA : IsBoundedDecreasingDigitProfile n A) (hC : IsBoundedDecreasingDigitProfile n C)
    (hCA : ∀ i, ∀ μ ∈ openDigitInterval p, C i μ ≤ A i μ) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {Δ : Type} {Z : DigitSampleSpace → Δ}
    (integerNodeProjectiveConv : Indep (commonRefinement E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedOverVariable Z (y v))
    (s : OnePoint (ZMod p)) :
    radialNorm (projectiveDigitPair S n A C E₁ E₂ s ⊞₂ realPlaceFourierKernel p N y s) ^ 2 = limitTowerPairing p n A A + limitTowerPairing p n C C + radialNorm (realPlaceFourierKernel p N y s) ^ 2 := by
  have hfix : IsFixedOverVariable Z (realPlaceFourierKernel p N y s) := by
    refine FlatWindowPairing.projective_conv_fixed_by_stabilizer (fun v statusFlagWeight => ?_) _
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 statusFlagWeight
    simpa only [ProjectiveDigit.invFun_prime_field_point_apply] using hy w hw
  obtain ⟨h1, h2⟩ := FiniteGradedFamilyFiltration.projective_assembly_replication_fixed S hA hC hE s
  rw [ProjectiveProfileDecomposition.radialNorm_sq_conv_of_indep integerNodeProjectiveConv h1 h2 hfix, ← cone_pairing_self, pairing_projective_digit_pair_same S hA hA hC hC hCA hCA hE s]

private theorem profileL2Sq_le_of_pointwise_sub_le {a a' : ℕ → ℝ → ℝ≥0} {δ : ℝ}
    (h : ∀ m, ∀ μ ∈ openDigitInterval p, |(a m μ : ℝ) - a' m μ| ≤ δ) : submoduleDimensionGap p n a a' ≤ n * δ ^ 2 * (logDigitMeasure p).real (openDigitInterval p) := by
  have key : ∀ i, digitWeightDistSq p (restrictToDigitInterval p (a i)) (restrictToDigitInterval p (a' i)) ≤ δ ^ 2 * (logDigitMeasure p).real (openDigitInterval p) := by
    intro i
    unfold digitWeightDistSq
    have hle : ∀ μ, (((restrictToDigitInterval p (a i) μ : ℝ≥0) : ℝ) - (restrictToDigitInterval p (a' i) μ : ℝ≥0)) ^ 2 ≤
        (openDigitInterval p).indicator (fun _ => δ ^ 2) μ := by
      intro μ
      by_cases hμ : μ ∈ openDigitInterval p
      · simp only [restrictToDigitInterval, Set.indicator_of_mem hμ]
        have := h i μ hμ
        nlinarith [abs_le.1 this, sq_abs ((a i μ : ℝ) - a' i μ)]
      · simp [restrictToDigitInterval, Set.indicator_of_notMem hμ]
    calc ∫ μ, (((restrictToDigitInterval p (a i) μ : ℝ≥0) : ℝ) - (restrictToDigitInterval p (a' i) μ : ℝ≥0)) ^ 2 ∂logDigitMeasure p
        ≤ ∫ μ, (openDigitInterval p).indicator (fun _ => δ ^ 2) μ ∂logDigitMeasure p :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _)
            ((integrable_const (δ ^ 2)).indicator measurable_set_digit_interval) (Filter.Eventually.of_forall hle)
      _ = δ ^ 2 * (logDigitMeasure p).real (openDigitInterval p) := by
          rw [integral_indicator_const _ measurable_set_digit_interval, smul_eq_mul, mul_comm]
  unfold submoduleDimensionGap
  calc ∑ i ∈ Finset.range n, digitWeightDistSq p (restrictToDigitInterval p (a i)) (restrictToDigitInterval p (a' i))
      ≤ ∑ i ∈ Finset.range n, δ ^ 2 * (logDigitMeasure p).real (openDigitInterval p) := Finset.sum_le_sum fun i _ => key i
    _ = n * δ ^ 2 * (logDigitMeasure p).real (openDigitInterval p) := by simp [mul_assoc]

/-- Bounds the squared distance between the Fourier kernel of pair digit filtrations and its combined-profile approximation. -/
theorem dist_sq_fourierKernel_pairDigit_le (hW : HasExplicitDigitIntervalCriteria) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v))
    (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v)) (hac : ∀ v i, ∀ μ ∈ openDigitInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {Δ : Type} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Indep (commonRefinement E₁ E₂) Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedOverVariable Z (y v)) (s : OnePoint (ZMod p)) :
    dist (realPlaceFourierKernel p N (fun v => projectiveDigitPair S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
        (projectiveDigitPair S n (upperFourierDigitProfile N a c) (lowerFourierDigitProfile N a c) E₁ E₂ s ⊞₂ realPlaceFourierKernel p N y s) ^ 2 ≤ fourierProfileEnergyGap p n N a c := open Function CompletedFamilyFiltration in by
  obtain ⟨K, hK⟩ := exists_fourier_profile_stability_bound (N := N) hW ha hc hac
  set L : ℝ := (logDigitMeasure p).real (openDigitInterval p) with hL
  set D : ℝ := dist (realPlaceFourierKernel p N (fun v => projectiveDigitPair S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
    (projectiveDigitPair S n (upperFourierDigitProfile N a c) (lowerFourierDigitProfile N a c) E₁ E₂ s ⊞₂ realPlaceFourierKernel p N y s) with hD
  have key : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      D ≤ (N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) + √(fourierProfileEnergyGap p n N a c + K * δ) + 2 * √(K * δ) ∧
        0 ≤ fourierProfileEnergyGap p n N a c + K * δ := by
    intro δ hδ hδ1
    obtain ⟨ι, hι, U, a', c', hMeasurableCells, parts_disjoint, hUc, -, hst, hint, hLocalPairingEstimate, -, hconst, -⟩ :=
      exists_piecewise_linear_gap_approx (p := p) (n := n) hW ha hc hac hδ (κ := Empty) Empty.elim (fun k => k.elim)
    have ha' : ∀ v, IsBoundedDecreasingDigitProfile n (a' v) := fun v => (hst v).1
    have hc' : ∀ v, IsBoundedDecreasingDigitProfile n (c' v) := fun v => (hst v).2
    obtain ⟨γ, φ, hγ, hφ, -, hfin, hFiberCardOrComparison, hnorm⟩ :=
      exists_piecewise_projective_decomp S hW ha' hc' hint hk hE hMeasurableCells parts_disjoint hUc (fun v _ m i => hconst v m i) integerNodeProjectiveConv hy
    have hUI : ∀ i, U i ⊆ openDigitInterval p := fun i => hUc ▸ Set.subset_iUnion U i
    obtain ⟨hsfin, -, -, hProjInnerLower⟩ := assembled_cell_kernel_properties S hW hk hE hMeasurableCells parts_disjoint hUI γ hγ hφ
    have hWitnessQuantitativeBound := hProjInnerLower (N.map (primePointEmbedding p)) (fun v => projectiveDigitPair S n (a' (invFun (primePointEmbedding p) v)) (c' (invFun (primePointEmbedding p) v)) E₁ E₂ (invFun (primePointEmbedding p) v) ⊞₂ y (invFun (primePointEmbedding p) v))
    have hConvolutionClosed := objective_add_le_box (N.map (primePointEmbedding p)) (fun v => projectiveDigitPair S n (a' (invFun (primePointEmbedding p) v)) (c' (invFun (primePointEmbedding p) v)) E₁ E₂ (invFun (primePointEmbedding p) v) ⊞₂ y (invFun (primePointEmbedding p) v))
      hsfin (prime_point_complex_kernel_properties N y).fin
    have hn := hnorm s
    have H' : IsDegreeRealizingFiltration (N.map (primePointEmbedding p)) (fun v => projectiveDigitPair S n (a' (invFun (primePointEmbedding p) v)) (c' (invFun (primePointEmbedding p) v)) E₁ E₂ (invFun (primePointEmbedding p) v) ⊞₂ y (invFun (primePointEmbedding p) v))
        (primePointComplexFourierKernel N fun v => projectiveDigitPair S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) := prime_point_complex_kernel_properties N (fun v => projectiveDigitPair S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v)
    have hProjEnergyBound := H'.two_objective_sub_norm_sq_le hfin
    rw [← norm_completed_filtration_eval (s := (primePointEmbedding p) s), hFiberCardOrComparison s] at hProjEnergyBound
    have hfd := dist_triple_fiber_scaled_le (cellStepFourierAssembly S n N U γ φ E₁ E₂ ⊞₂ primePointComplexFourierKernel N y)
      (primePointComplexFourierKernel N fun v => projectiveDigitPair S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) (s := (primePointEmbedding p) s)
    rw [hFiberCardOrComparison s, prime_point_complex_kernel_eval] at hfd
    have hNormSqDecomposition : radialNorm (primePointComplexFourierKernel N fun v => projectiveDigitPair S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) =
        radialNorm (realPlaceFourierKernel p N (fun v => projectiveDigitPair S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s) := by
      rw [← prime_point_complex_kernel_eval, norm_completed_filtration_eval]
    rw [hNormSqDecomposition] at hProjEnergyBound
    have hUniformUpperOrConvexity := real_kernel_norm_sq_le_profile_energy S ha' hc' (fun v i μ hμ => (hint v i μ hμ).1) hE integerNodeProjectiveConv hy s
    rw [← fourier_profile_energy_split hW ha' hc' hint] at hUniformUpperOrConvexity
    have hA' := upper_fourier_profile_bounded_decreasing (N := N) hW ha' hc' hint
    have hC' := lower_fourier_profile_bounded_decreasing (N := N) hW ha' hc' hint
    have hT' := radialNorm_sq_pairDigit_conv_kernel S hA' hC' (fun i μ hμ => (fourier_profiles_interleave (N := N) hW ha' hc' hint i μ hμ).1) hE integerNodeProjectiveConv hy s
    have hSecondApproxErr : dist (realPlaceFourierKernel p N (fun v => projectiveDigitPair S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
        (projectiveDigitPair S n (upperFourierDigitProfile N a' c') (lowerFourierDigitProfile N a' c') E₁ E₂ s ⊞₂ realPlaceFourierKernel p N y s) ^ 2 ≤ fourierProfileEnergyGap p n N a' c' := by
      rw [dist_comm]
      have h0 : 0 ≤ dist (projectiveDigitPair S n (upperFourierDigitProfile N a' c') (lowerFourierDigitProfile N a' c') E₁ E₂ s ⊞₂ realPlaceFourierKernel p N y s)
          (realPlaceFourierKernel p N (fun v => projectiveDigitPair S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s) := dist_nonneg
      nlinarith [hfd, hProjEnergyBound, hUniformUpperOrConvexity, hT', hWitnessQuantitativeBound, hConvolutionClosed, hn]
    obtain ⟨hMinimalValueOrErrorBound, hKA, hKC⟩ := hK δ hδ hδ1 a' c' ha' hc' hint hLocalPairingEstimate
    have hLeadingTermCondition : 0 ≤ fourierProfileEnergyGap p n N a c + K * δ := by
      have := abs_le.1 hMinimalValueOrErrorBound
      nlinarith [sq_nonneg (dist (realPlaceFourierKernel p N (fun v => projectiveDigitPair S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
        (projectiveDigitPair S n (upperFourierDigitProfile N a' c') (lowerFourierDigitProfile N a' c') E₁ E₂ s ⊞₂ realPlaceFourierKernel p N y s))]
    refine ⟨?_, hLeadingTermCondition⟩
    have d1 : dist (realPlaceFourierKernel p N (fun v => projectiveDigitPair S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
        (realPlaceFourierKernel p N (fun v => projectiveDigitPair S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s) ≤ (N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) := by
      have h1 := dist_triple_fiber_scaled_le (primePointComplexFourierKernel N fun v => projectiveDigitPair S n (a v) (c v) E₁ E₂ v ⊞₂ y v)
        (primePointComplexFourierKernel N fun v => projectiveDigitPair S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) (s := (primePointEmbedding p) s)
      rw [prime_point_complex_kernel_eval, prime_point_complex_kernel_eval] at h1
      have h2 := (prime_point_complex_kernel_properties N fun v => projectiveDigitPair S n (a v) (c v) E₁ E₂ v ⊞₂ y v).dist_le_of_near_minimizers H'
      rw [Finset.sum_map] at h2
      simp only [ProjectiveDigit.invFun_prime_field_point_apply] at h2
      refine h1.trans (h2.trans ?_)
      have hSecondaryRatePos : ∑ _v ∈ N, 2 * √(n * δ ^ 2 * L) = (N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [← hSecondaryRatePos]
      refine Finset.sum_le_sum fun v _ => ?_
      refine (MetricCone.dist_box_le_sum_dist _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      refine (dist_pairDigitFiltration_le_sqrt_l2 S (ha v) (hc v) (ha' v) (hc' v) hE v).trans ?_
      rw [two_mul]
      exact add_le_add
        (Real.sqrt_le_sqrt (profileL2Sq_le_of_pointwise_sub_le fun m μ hμ => (hLocalPairingEstimate v m μ hμ).1))
        (Real.sqrt_le_sqrt (profileL2Sq_le_of_pointwise_sub_le fun m μ hμ => (hLocalPairingEstimate v m μ hμ).2))
    have d2 : dist (realPlaceFourierKernel p N (fun v => projectiveDigitPair S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
        (projectiveDigitPair S n (upperFourierDigitProfile N a' c') (lowerFourierDigitProfile N a' c') E₁ E₂ s ⊞₂ realPlaceFourierKernel p N y s) ≤
          √(fourierProfileEnergyGap p n N a c + K * δ) := by
      rw [← Real.sqrt_sq dist_nonneg]
      exact Real.sqrt_le_sqrt (hSecondApproxErr.trans (by linarith [(abs_le.1 hMinimalValueOrErrorBound).2]))
    have d3 : dist (projectiveDigitPair S n (upperFourierDigitProfile N a' c') (lowerFourierDigitProfile N a' c') E₁ E₂ s ⊞₂ realPlaceFourierKernel p N y s)
        (projectiveDigitPair S n (upperFourierDigitProfile N a c) (lowerFourierDigitProfile N a c) E₁ E₂ s ⊞₂ realPlaceFourierKernel p N y s) ≤ 2 * √(K * δ) := by
      refine (MetricCone.dist_box_le_sum_dist _ _ _ _).trans ?_
      rw [dist_self, add_zero, two_mul]
      refine (dist_pairDigitFiltration_le_sqrt_l2 S hA' hC' (upper_fourier_profile_bounded_decreasing hW ha hc hac) (lower_fourier_profile_bounded_decreasing hW ha hc hac) hE s).trans ?_
      exact add_le_add (Real.sqrt_le_sqrt hKA) (Real.sqrt_le_sqrt hKC)
    have := dist_triangle4 (realPlaceFourierKernel p N (fun v => projectiveDigitPair S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
      (realPlaceFourierKernel p N (fun v => projectiveDigitPair S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
      (projectiveDigitPair S n (upperFourierDigitProfile N a' c') (lowerFourierDigitProfile N a' c') E₁ E₂ s ⊞₂ realPlaceFourierKernel p N y s)
      (projectiveDigitPair S n (upperFourierDigitProfile N a c) (lowerFourierDigitProfile N a c) E₁ E₂ s ⊞₂ realPlaceFourierKernel p N y s)
    rw [hD]
    linarith
  have hD0 : 0 ≤ D := dist_nonneg
  set F : ℝ → ℝ := fun δ => (max (D - ((N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) + 2 * √(K * δ))) 0) ^ 2 - K * δ
    with hF
  have hFc : Continuous F := by
    rw [hF]
    fun_prop
  have hF0 : F 0 = D ^ 2 := by
    simp [hF, hD0]
  have hlim : Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds (D ^ 2)) := by
    rw [← hF0]
    exact hFc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hEventuallyLocal : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), F δ ≤ fourierProfileEnergyGap p n N a c := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
    obtain ⟨h1, h2⟩ := key δ hδ.1 hδ.2.le
    simp only [hF]
    rcases le_total (D - ((N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) + 2 * √(K * δ))) 0 with hle | hle
    · rw [max_eq_right hle]
      nlinarith
    · rw [max_eq_left hle]
      have hs := Real.sq_sqrt h2
      have hs0 := Real.sqrt_nonneg (fourierProfileEnergyGap p n N a c + K * δ)
      nlinarith
  exact le_of_tendsto hlim hEventuallyLocal


private theorem assemblePrimePower_congr_on_interval {a b : ℕ → ℝ → ℝ≥0} (h : ∀ m, ∀ μ ∈ openDigitInterval p, a m μ = b m μ) (E : DigitSampleSpace → ZMod (p ^ n)) :
    assemblePrimePowerDigitFiltration S n a E = assemblePrimePowerDigitFiltration S n b E := by
  unfold assemblePrimePowerDigitFiltration
  congr 1
  funext m
  congr 1
  funext μ
  simp only [restrictToDigitInterval, Set.indicator]
  split_ifs with hμ
  · simp [h m μ hμ, h (m + 1) μ hμ]
  · rfl

private theorem pairDigitFiltration_congr_on_interval {a b c e : ℕ → ℝ → ℝ≥0} (hab : ∀ m, ∀ μ ∈ openDigitInterval p, a m μ = b m μ)
    (hce : ∀ m, ∀ μ ∈ openDigitInterval p, c m μ = e m μ) (v : OnePoint (ZMod p)) :
    projectiveDigitPair S n a c E₁ E₂ v = projectiveDigitPair S n b e E₁ E₂ v := by
  have h1 : assemblePrimePowerDigitFiltration S n a = assemblePrimePowerDigitFiltration S n b := funext (assemblePrimePower_congr_on_interval S hab)
  have h2 : assemblePrimePowerDigitFiltration S n c = assemblePrimePowerDigitFiltration S n e := funext (assemblePrimePower_congr_on_interval S hce)
  simp only [projectiveDigitPair, h1, h2]

/-- Identifies the Fourier kernel of uniform pair digit filtrations with a scaled shifted pair filtration. -/
theorem fourierKernel_pairDigit_eq_shifted_smul (hW : HasExplicitDigitIntervalCriteria) {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c)
    (hac : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ openDigitInterval p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ))
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {Δ : Type} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Indep (commonRefinement E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, IsFixedOverVariable Z (y v)) (s : OnePoint (ZMod p)) :
    realPlaceFourierKernel p N (fun v => projectiveDigitPair S n a c E₁ E₂ v ⊞₂ y v) s =
      (N.card : ℝ≥0) • projectiveDigitPair S n (a - uniformDigitTransfer N.card a c) (c + uniformDigitTransfer N.card a c) E₁ E₂ s ⊞₂ realPlaceFourierKernel p N y s := by
  have hw := dist_sq_fourierKernel_pairDigit_le S hW (a := fun _ => a) (c := fun _ => c) (fun _ => ha) (fun _ => hc) (fun _ => hac)
    hk hE integerNodeProjectiveConv hy s
  obtain ⟨h0, hAC⟩ := uniform_fourier_profiles_eq_transfers (N := N) hW ha hc hac hk hd
  rw [h0] at hw
  have h2 := le_antisymm hw (sq_nonneg _)
  rw [pow_eq_zero_iff two_ne_zero, dist_eq_zero] at h2
  rw [h2]
  congr 1
  have hIndexPos : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : N.card ≠ 0)
  have hA := upper_fourier_profile_bounded_decreasing (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  have hC := lower_fourier_profile_bounded_decreasing (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  rw [← smul_inv_smul₀ hIndexPos (upperFourierDigitProfile N (fun _ => a) (fun _ => c)), ← smul_inv_smul₀ hIndexPos (lowerFourierDigitProfile N (fun _ => a) (fun _ => c)), ProjectiveAssemblyLinearity.projective_assembly_smul_profiles S (ProjectiveAssemblyLinearity.bounded_decreasing_smul_profile hA _) (ProjectiveAssemblyLinearity.bounded_decreasing_smul_profile hC _) hE]
  congr 1
  refine pairDigitFiltration_congr_on_interval S (fun m μ hμ => ?_) (fun m μ hμ => ?_) s
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    rw [(hAC m μ hμ).1, ← mul_assoc, inv_mul_cancel₀ hIndexPos, one_mul]
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    rw [(hAC m μ hμ).2, ← mul_assoc, inv_mul_cancel₀ hIndexPos, one_mul]



variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : DigitSampleSpace → σ → ZMod (p ^ n)}

private theorem assemblePrimePower_eq_restrict (a : ℕ → ℝ → ℝ≥0) (E : DigitSampleSpace → ZMod (p ^ n)) :
    assemblePrimePowerDigitFiltration S n a E = assemblePrimePowerDigitFiltration S n (fun m => restrictToDigitInterval p (a m)) E := by
  have h m : restrictToDigitInterval p (a m - a (m + 1)) = restrictToDigitInterval p (restrictToDigitInterval p (a m) - restrictToDigitInterval p (a (m + 1))) := by
    funext μ
    simp only [restrictToDigitInterval, Set.indicator, Pi.sub_apply]
    split_ifs <;> simp
  unfold assemblePrimePowerDigitFiltration
  congr 1
  funext m
  rw [h m]

private abbrev RemainingCoordinates (α γ : σ) : Type := {β : σ // β ≠ α ∧ β ≠ γ}

private theorem multiDigitFiltration_split_pair (hA : ∀ β, IsBoundedDecreasingDigitProfile n (A β)) {α γ : σ} (hαγ : α ≠ γ) {G : DigitSampleSpace → σ → ZMod (p ^ n)}
    (hG : IsLocallyUniform G) :
    assembleDigitBox S n A G = (assemblePrimePowerDigitFiltration S n (A α) (fun ω => G ω α) ⊞₂ assemblePrimePowerDigitFiltration S n (A γ) (fun ω => G ω γ)) ⊞₂
      assembleDigitBox S n (fun β : RemainingCoordinates α γ => A β) (fun ω β => G ω β) := by
  obtain ⟨ℒ, hL, hmem, -, -⟩ := S.exists_flat_cone_orthogonal_digit_parts (E := fun β ω => G ω β) hG
  have hu : ∀ β, assemblePrimePowerDigitFiltration S n (A β) (fun ω => G ω β) ∈ ℒ := fun β => hmem β _ (prime_power_assembly_mem_cone S (hA β))
  have huniv : (Finset.univ : Finset σ) =
      insert α (insert γ (Finset.univ.map (Function.Embedding.subtype _ : RemainingCoordinates α γ ↪ σ))) := by
    ext β
    by_cases h1 : β = α
    · simp [h1]
    by_cases h2 : β = γ
    · simp [h2]
    · simp [h1, h2]
  simp only [assembleDigitBox]
  rw [huniv, finset_box_fold_insert_of_mem_cone hL (by simp [hαγ]) (fun i _ => hu i), finset_box_fold_insert_of_mem_cone hL (by simp) (fun i _ => hu i),
    hL.finset_box_map_embedding _ (fun i _ => hu _), ← hL.box_assoc_on_compatible_points (hu α) (hu γ) (hL.finset_box_fold_mem_cone fun i _ => hu _)]
  rfl

private theorem uniform_update_shear (hF : IsLocallyUniform F) {α γ : σ} (hαγ : α ≠ γ) (c : ZMod (p ^ n)) :
    IsLocallyUniform fun ω => Function.update (F ω) α (F ω α + c * F ω γ) := by
  let e : (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) :=
    { toFun := fun g => Function.update g α (g α + c * g γ)
      invFun := fun g => Function.update g α (g α - c * g γ)
      left_inv := fun g => by
        funext β
        by_cases h : β = α
        · rw [h]; simp [Function.update_of_ne hαγ.symm]
        · simp [Function.update_of_ne h]
      right_inv := fun g => by
        funext β
        by_cases h : β = α
        · rw [h]; simp [Function.update_of_ne hαγ.symm]
        · simp [Function.update_of_ne h] }
  exact DigitProbabilityLemmas.locally_uniform_comp_equiv hF e

private theorem multiDigitFiltration_shear_split {B : σ → ℕ → ℝ → ℝ≥0} (hB : ∀ β, IsBoundedDecreasingDigitProfile n (B β)) (hF : IsLocallyUniform F) {α γ : σ}
    (hαγ : α ≠ γ) (v : ZMod p) :
    assembleDigitBox S n B (fun ω => Function.update (F ω) α
      (projectiveLinearDigit (fun ω' => F ω' α) (fun ω' => F ω' γ) (v : OnePoint (ZMod p)) ω)) =
      projectiveDigitPair S n (B α) (B γ) (fun ω => F ω α) (fun ω => F ω γ) v ⊞₂
        assembleDigitBox S n (fun β : RemainingCoordinates α γ => B β) fun ω β => F ω β := by
  have hl : ∀ ω, projectiveLinearDigit (fun ω' => F ω' α) (fun ω' => F ω' γ) (v : OnePoint (ZMod p)) ω =
      F ω α + ((v.val : ℕ) : ZMod (p ^ n)) * F ω γ := fun ω => rfl
  simp only [hl]
  rw [multiDigitFiltration_split_pair S hB hαγ (uniform_update_shear hF hαγ ((v.val : ℕ) : ZMod (p ^ n)))]
  simp only [Function.update_self, Function.update_of_ne hαγ.symm]
  have hr : (fun ω (β : RemainingCoordinates α γ) => Function.update (F ω) α (F ω α + ((v.val : ℕ) : ZMod (p ^ n)) * F ω γ) β) =
      fun ω (β : RemainingCoordinates α γ) => F ω β := by
    funext ω β
    exact Function.update_of_ne β.2.1 _ _
  rw [hr]
  rfl

private theorem restrict_update_pair_restrict {α γ : σ} (a' c' : ℕ → ℝ → ℝ≥0) (β : σ) (i : ℕ) :
    restrictToDigitInterval p (Function.update (Function.update A α (fun m => restrictToDigitInterval p (a' m))) γ
      (fun m => restrictToDigitInterval p (c' m)) β i) = restrictToDigitInterval p (Function.update (Function.update A α a') γ c' β i) := by
  simp only [Function.update_apply]
  split_ifs <;> simp [restrictToDigitInterval, Set.indicator_indicator]

theorem multiDigit_update_pair_restrict {α γ : σ} (a' c' : ℕ → ℝ → ℝ≥0) (G : DigitSampleSpace → σ → ZMod (p ^ n)) :
    assembleDigitBox S n (Function.update (Function.update A α a') γ c') G =
      assembleDigitBox S n (Function.update (Function.update A α (fun m => restrictToDigitInterval p (a' m))) γ
        (fun m => restrictToDigitInterval p (c' m))) G := by
  unfold assembleDigitBox
  congr 1
  funext β
  rw [assemblePrimePower_eq_restrict S, assemblePrimePower_eq_restrict S (Function.update (Function.update A α _) γ _ β)]
  simp only [restrict_update_pair_restrict]

theorem boundedDecreasing_update_pair_restrict (hA : ∀ β, IsBoundedDecreasingDigitProfile n (A β)) {α γ : σ} {a' c' : ℕ → ℝ → ℝ≥0}
    (ha' : IsBoundedDecreasingDigitProfile n fun m => restrictToDigitInterval p (a' m)) (hc' : IsBoundedDecreasingDigitProfile n fun m => restrictToDigitInterval p (c' m)) (β : σ) :
    IsBoundedDecreasingDigitProfile n (Function.update (Function.update A α (fun m => restrictToDigitInterval p (a' m))) γ
      (fun m => restrictToDigitInterval p (c' m)) β) := by
  simp only [Function.update_apply]
  split_ifs
  exacts [hc', ha', hA β]

private theorem kernel_shift_core (hW : HasExplicitDigitIntervalCriteria) (hA : ∀ β, IsBoundedDecreasingDigitProfile n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ openDigitInterval p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ openDigitInterval p, A α m μ = A γ m μ ∨
      (2 * μ / N.card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hN : ∀ v ∈ N, v ≠ OnePoint.infty) (hF : IsLocallyUniform F) {Δ : Type} {Z : DigitSampleSpace → Δ} (hZ : Indep F Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedOverVariable Z (y v)) (s : OnePoint (ZMod p)) {G : DigitSampleSpace → σ → ZMod (p ^ n)}
    (hG : ∀ B, (∀ β, IsBoundedDecreasingDigitProfile n (B β)) → assembleDigitBox S n B G =
      projectiveDigitPair S n (B α) (B γ) (fun ω => F ω α) (fun ω => F ω γ) s ⊞₂ assembleDigitBox S n (fun β : RemainingCoordinates α γ => B β) fun ω β => F ω β) :
    realPlaceFourierKernel p N (fun v => assembleDigitBox S n A (fun ω => Function.update (F ω) α (projectiveLinearDigit (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v) s =
      (N.card : ℝ≥0) • assembleDigitBox S n (Function.update (Function.update A α (A α - uniformDigitTransfer N.card (A α) (A γ))) γ (A γ + uniformDigitTransfer N.card (A α) (A γ))) G ⊞₂ realPlaceFourierKernel p N y s := by
  have hu : IsLocallyUniform (commonRefinement (fun ω (β : RemainingCoordinates α γ) => F ω β) (commonRefinement (fun ω => F ω α) (fun ω => F ω γ))) := by
    let f : (σ → ZMod (p ^ n)) →+ (RemainingCoordinates α γ → ZMod (p ^ n)) × (ZMod (p ^ n) × ZMod (p ^ n)) :=
      { toFun := fun g => (fun β => g β, (g α, g γ)), map_zero' := rfl, map_add' := fun _ _ => rfl }
    refine hF.comp (equal_fiber_sizes_of_surjective_add_hom f ?_)
    rintro ⟨r, x, y⟩
    refine ⟨fun β => if h : β = α then x else if h' : β = γ then y else r ⟨β, h, h'⟩, Prod.ext (funext fun β => ?_) (Prod.ext ?_ ?_)⟩
    · simp [f, β.2.1, β.2.2]
    · simp [f]
    · simp [f, hαγ.symm]
  have hE : IsLocallyUniform (commonRefinement (fun ω => F ω α) (fun ω => F ω γ)) := DigitProbabilityLemmas.locally_uniform_snd_of_pair hu
  have hO : IsLocallyUniform fun ω (β : RemainingCoordinates α γ) => F ω β := DigitProbabilityLemmas.locally_uniform_fst_of_pair hu
  have hind : Indep (commonRefinement (fun ω => F ω α) (fun ω => F ω γ)) (commonRefinement Z (fun ω (β : RemainingCoordinates α γ) => F ω β)) :=
    (Indep.box_assoc_on_compatible_points (hZ.symm.mono (fun _ _ e => e) (fun ω ω' e => by simp only [commonRefinement, e]))
      (locally_uniform_pair_iff.1 hu).2.2).1.symm
  have hOZ : Indep (fun ω (β : RemainingCoordinates α γ) => F ω β) Z := hZ.mono (fun ω ω' e => by simp only [e]) (fun _ _ e => e)
  have hA' : ∀ β : RemainingCoordinates α γ, IsBoundedDecreasingDigitProfile n (A β) := fun β => hA β
  have hfix := digit_box_stabilizer_fixed S hA' hO
  have hR := hfix.mono (DigitProbabilityLemmas.determined_by_pair_right Z (fun ω (β : RemainingCoordinates α γ) => F ω β))
  have hyf : ∀ v ∈ N, IsFixedOverVariable (commonRefinement Z fun ω (β : RemainingCoordinates α γ) => F ω β) (y v) :=
    fun v hv => (hy v hv).mono (DigitProbabilityLemmas.determined_by_pair_left _ _)
  obtain ⟨ha', hc', -⟩ := shifted_uniform_profiles_interleave hW (hA α) (hA γ) hac hk hd
  have hL : ∀ v ∈ N, assembleDigitBox S n A (fun ω => Function.update (F ω) α
      (projectiveLinearDigit (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v =
      projectiveDigitPair S n (A α) (A γ) (fun ω => F ω α) (fun ω => F ω γ) v ⊞₂
        ((assembleDigitBox S n (fun β : RemainingCoordinates α γ => A β) fun ω β => F ω β) ⊞₂ y v) := by
    intro v hv
    induction v using OnePoint.rec with
    | infty => exact absurd rfl (hN _ hv)
    | coe v =>
      rw [multiDigitFiltration_shear_split S hA hF hαγ v]
      obtain ⟨h1, h2⟩ := FiniteGradedFamilyFiltration.projective_assembly_replication_fixed S (hA α) (hA γ) hE (v : OnePoint (ZMod p))
      exact (box_dist_assoc_of_indep hind h1 h2 hR (hyf _ hv)).2.symm
  have hc := fourierKernel_pairDigit_eq_shifted_smul S hW (hA α) (hA γ) hac hk hd hE hind
    (y := fun v => (assembleDigitBox S n (fun β : RemainingCoordinates α γ => A β) fun ω β => F ω β) ⊞₂ y v)
    (fun v hv => HasIteratedValuationContraction.stabilizer_fixed_box hR (hyf v hv)) s
  rw [ProjectiveDigit.fiber_congr_on_finset N _ hL, hc, real_kernel_box_indep_translate N hOZ ((digit_box_replication_family S hA').replication_bound _ hO) hfix hy]
  have hX' : projectiveDigitPair S n (A α - uniformDigitTransfer N.card (A α) (A γ)) (A γ + uniformDigitTransfer N.card (A α) (A γ))
      (fun ω => F ω α) (fun ω => F ω γ) s =
      projectiveDigitPair S n (fun m => restrictToDigitInterval p (A α m - uniformDigitTransfer N.card (A α) (A γ) m))
        (fun m => restrictToDigitInterval p (A γ m + uniformDigitTransfer N.card (A α) (A γ) m))
        (fun ω => F ω α) (fun ω => F ω γ) s := by
    unfold projectiveDigitPair indexedStep
    rw [assemblePrimePower_eq_restrict S (A α - _), assemblePrimePower_eq_restrict S (A γ + _)]
    rfl
  obtain ⟨h1, h2⟩ := FiniteGradedFamilyFiltration.projective_assembly_replication_fixed S ha' hc' hE s
  rw [hX', (box_dist_assoc_of_indep hind (h1.smul _) (HasIteratedValuationContraction.stabilizer_fixed_smul h2 _) (HasIteratedValuationContraction.stabilizer_fixed_smul hR _)
    (PairedFiltrationComparison.fourier_kernel_fixed_over_variable hyf _)).2, ← smul_box_distrib, multiDigit_update_pair_restrict S, hG]
  · simp only [Function.update_self, Function.update_of_ne hαγ]
    congr 3
    congr 1
    funext β
    simp [Function.update_of_ne β.2.1, Function.update_of_ne β.2.2]
  · exact boundedDecreasing_update_pair_restrict hA ha' hc'

/-- Evaluates the Fourier kernel of a multi-coordinate digit filtration sheared along two coordinates. -/
theorem fourierKernel_multiDigit_eq_shifted (hW : HasExplicitDigitIntervalCriteria) (hA : ∀ β, IsBoundedDecreasingDigitProfile n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ openDigitInterval p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ openDigitInterval p, A α m μ = A γ m μ ∨
      (2 * μ / N.card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hN : ∀ v ∈ N, v ≠ OnePoint.infty) (hF : IsLocallyUniform F) {Δ : Type} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Indep F Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedOverVariable Z (y v)) (s : ZMod p) :
    realPlaceFourierKernel p N (fun v => assembleDigitBox S n A (fun ω => Function.update (F ω) α (projectiveLinearDigit (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v) s =
      (N.card : ℝ≥0) • assembleDigitBox S n (Function.update (Function.update A α (A α - uniformDigitTransfer N.card (A α) (A γ))) γ (A γ + uniformDigitTransfer N.card (A α) (A γ))) (fun ω => Function.update (F ω) α (projectiveLinearDigit (fun ω' => F ω' α) (fun ω' => F ω' γ) (s : OnePoint (ZMod p)) ω)) ⊞₂ realPlaceFourierKernel p N y s :=
  kernel_shift_core S hW hA hαγ hac hk hd hN hF integerNodeProjectiveConv hy _ fun _ hB => multiDigitFiltration_shear_split S hB hF hαγ s

/-- Computes the squared radial norm of the Fourier kernel for a sheared multi-coordinate digit filtration. -/
theorem radialNorm_sq_fourierKernel_multiDigit (hW : HasExplicitDigitIntervalCriteria) (hA : ∀ β, IsBoundedDecreasingDigitProfile n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ openDigitInterval p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ openDigitInterval p, A α m μ = A γ m μ ∨
      (2 * μ / N.card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hN : ∀ v ∈ N, v ≠ OnePoint.infty) (hF : IsLocallyUniform F) {Δ : Type} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Indep F Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedOverVariable Z (y v)) (s : ZMod p) :
    radialNorm (realPlaceFourierKernel p N (fun v => assembleDigitBox S n A (fun ω => Function.update (F ω) α (projectiveLinearDigit (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v) s) ^ 2 =
      (N.card : ℝ) ^ 2 * ∑ β, limitTowerPairing p n ((Function.update (Function.update A α (A α - uniformDigitTransfer N.card (A α) (A γ))) γ (A γ + uniformDigitTransfer N.card (A α) (A γ))) β) ((Function.update (Function.update A α (A α - uniformDigitTransfer N.card (A α) (A γ))) γ (A γ + uniformDigitTransfer N.card (A α) (A γ))) β) + radialNorm (realPlaceFourierKernel p N y s) ^ 2 := by
  obtain ⟨ha', hc', -⟩ := shifted_uniform_profiles_interleave hW (hA α) (hA γ) hac hk hd
  have hB := boundedDecreasing_update_pair_restrict (a' := A α - uniformDigitTransfer N.card (A α) (A γ))
    (c' := A γ + uniformDigitTransfer N.card (A α) (A γ)) hA (α := α) (γ := γ) ha' hc'
  have hU : IsLocallyUniform fun ω => Function.update (F ω) α
      (projectiveLinearDigit (fun ω' => F ω' α) (fun ω' => F ω' γ) (s : OnePoint (ZMod p)) ω) :=
    uniform_update_shear hF hαγ ((s.val : ℕ) : ZMod (p ^ n))
  rw [fourierKernel_multiDigit_eq_shifted S hW hA hαγ hac hk hd hN hF integerNodeProjectiveConv hy s, multiDigit_update_pair_restrict S]
  have h0 := pairing_eq_zero_of_indep (integerNodeProjectiveConv.mono (fun ω ω' e => by simp only [projectiveLinearDigit, e]) (fun _ _ e => e)) (((digit_box_replication_family S hB).replication_bound _ hU).smul (N.card : ℝ≥0)) (HasIteratedValuationContraction.stabilizer_fixed_smul (digit_box_stabilizer_fixed S hB hU) _)
    (PairedFiltrationComparison.fourier_kernel_fixed_over_variable hy (s : OnePoint (ZMod p)))
  rw [radial_norm_sq_box, h0, radial_norm_smul, mul_pow, ← FiniteGradedFamilyFiltration.filtration_self_pairing_eq_norm_sq, pairing_digit_box_eq_sum S hB hB hU]
  simp only [limitTowerPairing, restrict_update_pair_restrict, NNReal.coe_natCast]
  ring

end ShuktaAnalysis.Cone
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone.InftyFourierShear
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone.FiniteGradedFamilyFiltration

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : DigitSampleSpace → σ → ZMod (p ^ n)}

omit [W.IsDense] in
theorem uniform_comp_swap (hF : IsLocallyUniform F) (α γ : σ) : IsLocallyUniform fun ω β => F ω (Equiv.swap α γ β) := by
  let e : (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) :=
    { toFun := fun g β => g (Equiv.swap α γ β)
      invFun := fun g β => g (Equiv.swap α γ β)
      left_inv := fun g => by funext β; simp
      right_inv := fun g => by funext β; simp }
  exact DigitProbabilityLemmas.locally_uniform_comp_equiv hF e

/-- Evaluates the Fourier kernel of a sheared multi-coordinate digit filtration at infinity as a rebalanced swapped filtration. -/
theorem fourier_kernel_shear_at_infty (hW : HasExplicitDigitIntervalCriteria) (hA : ∀ β, IsBoundedDecreasingDigitProfile n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ openDigitInterval p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ openDigitInterval p, A α m μ = A γ m μ ∨
      (2 * μ / N.card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hN : ∀ v ∈ N, v ≠ OnePoint.infty) (hF : IsLocallyUniform F) {Δ : Type} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Indep F Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedOverVariable Z (y v)) :
    realPlaceFourierKernel p N (fun v => assembleDigitBox S n A (fun ω => Function.update (F ω) α
        (projectiveLinearDigit (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v) OnePoint.infty =
      (N.card : ℝ≥0) • assembleDigitBox S n (Function.update (Function.update A α (A α - uniformDigitTransfer N.card (A α) (A γ))) γ
        (A γ + uniformDigitTransfer N.card (A α) (A γ))) (fun ω β => F ω (Equiv.swap α γ β)) ⊞₂
        realPlaceFourierKernel p N y OnePoint.infty :=
  kernel_shift_core S hW hA hαγ hac hk hd hN hF integerNodeProjectiveConv hy _ fun _ hB => by
    rw [multiDigitFiltration_split_pair S hB hαγ (uniform_comp_swap hF α γ)]
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
    have hr : (fun ω (β : RemainingCoordinates α γ) => F ω (Equiv.swap α γ β)) = fun ω (β : RemainingCoordinates α γ) => F ω β := by
      funext ω β
      rw [Equiv.swap_apply_of_ne_of_ne β.2.1 β.2.2]
    rw [hr]
    rfl

end ShuktaAnalysis.Cone.InftyFourierShear
end
end
end
