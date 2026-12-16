module

public import DigitFiltration.Fourier.StepRemoval
public import DigitFiltration.Assembly.FractionalSteps
public import DigitFiltration.Projective.CommonSlopeWitnesses
public import DigitFiltration.Fourier.PrimePowerShearEdges
public import DigitFiltration.Assembly.ProfileOrder
public import DigitFiltration.Assembly.TruncationAndStability
public import DigitFiltration.Assembly.AdaptedOverlapPairings

/-! Constructs a finite Fourier kernel from a fine measurable digit partition and estimates its slopes and defect by integrated profile gaps. -/

section
@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone PolynomialFiltrations ShuktaAnalysis.ProjectiveAssemblyLinearity
open Finset CompletedFamilyFiltration ProjectiveAssemblySupport.IsFixedOverVariable

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}
variable {ι : Type} [Fintype ι]

/-- Combines scaled normalized step kernels over digit levels and cells, then adds the constant lift of a balanced base profile. -/
def cellStepFourierAssembly (S : FiltrationMatrixInput D) n (N' : Finset (OnePoint (ZMod p))) (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0)
    (φ : ℕ → ℝ → ℝ≥0) E₁ E₂ :=
  finsetBoxFold (range n ×ˢ univ) (fun q : ℕ × ι ↦ γ q.1 q.2 • normalizedStepFourierKernel S n N' (U q.2) q.1 E₁ E₂) ⊞₂
    constantLift _ (projectiveDigitPair S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))

/-- Sums the set weights of the cells multiplied by their coefficients at the selected digit index. -/
def cellWeightedDigitProfile (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun m μ ↦ ∑ i, γ m i * restrictedIdentityWeight (U i) μ

/-- Adds to a base profile the sum of the weighted cell contributions at strictly later digit indices. -/
def profileWithDigitWeightTail (n : ℕ) (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0) (φ : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun j μ ↦ φ j μ + ∑ m ∈ (range n).filter (j < ·), cellWeightedDigitProfile U γ m μ

/-- The assembled cell kernel is finite, is fixed fiberwise by the joint input stabilizer, and has prescribed evaluations on prime points. -/
theorem assembled_cell_kernel_properties (hW : HasExplicitDigitIntervalCriteria) {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    {U : ι → Set ℝ} (hMeasurableCells : ∀ i, MeasurableSet (U i)) (parts_disjoint : Pairwise (Function.onFun Disjoint U))
    (hUI : ∀ i, U i ⊆ openDigitInterval p) (γ : ℕ → ι → ℝ≥0) (hγ : ∀ m, n ≤ m → γ m = 0) {φ} (hφ : IsBoundedDecreasingDigitProfile n φ) :
    (cellStepFourierAssembly S n N' U γ φ E₁ E₂).HasFiniteFiltrationDegree ∧ (∀ s', IsFixedOverVariable (commonRefinement E₁ E₂) ((cellStepFourierAssembly S n N' U γ φ E₁ E₂).evaluationFiber s')) ∧
      (∀ s : OnePoint (ZMod p), (cellStepFourierAssembly S n N' U γ φ E₁ E₂).evaluationFiber (primePointEmbedding (K := PrimeFieldClosure p) p s) =
        projectiveDigitPair S n (fun m μ ↦ profileWithDigitWeightTail n U γ φ m μ + cellWeightedDigitProfile U γ m μ - (N'.card : ℝ≥0)⁻¹ * cellWeightedDigitProfile U γ m μ)
          (fun m μ ↦ profileWithDigitWeightTail n U γ φ m μ + (N'.card : ℝ≥0)⁻¹ * cellWeightedDigitProfile U γ m μ) E₁ E₂ s) ∧
      ∀ (N : Finset (OnePoint (PrimeFieldClosure p))) (z : OnePoint (PrimeFieldClosure p) → W.M.F),
        (∑ q ∈ range n ×ˢ univ, (γ q.1 q.2 : ℝ) * divisorDegree N z (normalizedStepFourierKernel S n N' (U q.2) q.1 E₁ E₂)) +
            divisorDegree N z (constantLift (IsAdmissibleReindexing.frobeniusAction (PrimeFieldClosure p) p) (projectiveDigitPair S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) ≤
          divisorDegree N z (cellStepFourierAssembly S n N' U γ φ E₁ E₂) := by
  let ε := (N'.card : ℝ≥0)⁻¹
  have ht := FractionalStepPairings.inv_card_le_complement_of_three_le hk
  have he : ε ≤ 1 := ht.trans tsub_le_self
  have hn : (N'.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hle (u : ι) j i μ (_ : μ ∈ openDigitInterval p) :
      buildLocalModel j (restrictedIdentityWeight (U u)) i μ ≤ buildLocalModel (j + 1) (restrictedIdentityWeight (U u)) i μ := by
    unfold buildLocalModel
    split_ifs <;> first | omega | simp
  have hp q {j} (hj : j ≤ n) :=
    ProjectiveAssemblyLinearity.is_bounded_decreasing_prefix_profile (hMeasurableCells q) (hUI q) hj
  unfold cellStepFourierAssembly
  set t := range n ×ˢ (univ : Finset ι)
  set ξ := fun q : ℕ × ι ↦
    γ q.1 q.2 • normalizedStepFourierKernel S n N' (U q.2) q.1 E₁ E₂ with hξ
  set c : FrobeniusFamilyFiltration p W.M := constantLift _ (projectiveDigitPair S n φ φ E₁ E₂ ↑(0 : ZMod p)) with hc
  have hm q (hq : q ∈ t) := mem_range.1 (mem_product.1 hq).1
  have hfin := finset_box_finite_and_slope_sum_le t ξ fun _ _ ↦
    ((prime_point_complex_kernel_properties N' _).fin.smul _).smul _
  have hfc : c.HasFiniteFiltrationDegree := IsQuadraticallyExposed.lifted_point_is_finite _
  have hfb := (hfin ∅ 0).1
  refine ⟨hfb.box hfc, ?_, ?_, ?_⟩
  · intro s' g hg
    refine congrArg (evaluationFiber · s')
      (a₁ := hom (W.act.hom g) (W.subspace_action_preserves_rank g Unit) _) ?_
    rw [embedding_filtration_box, rank_preserving_map_fourier_comparison]
    congr 1
    · refine finset_box_fold_congr_on fun q hq ↦ ?_
      simp only [hξ, normalizedStepFourierKernel, primePointComplexFourierKernel, embedding_filtration_smul, ← projective_support_hom]
      exact congrArg (fun x ↦ _ • _ • complexPlaceFourierKernel p _ x)
        (funext fun _ ↦ fixed_projective_profile_assembly S (hp q.2 (hm q hq)) (hp q.2 (hm q hq).le) hE _ g hg)
    · refine completed_filtration_ext_eval _ _ fun v ↦ ?_
      rw [hom_evaluation_fiber, hc, eval_const_filtration]
      exact fixed_projective_profile_assembly S hφ hφ hE _ g hg
  · intro s
    let v : OnePoint (PrimeFieldClosure p) := primePointEmbedding p s
    let split d (q : ℕ × ι) := lowerSplitDigitProfile (U q.2) q.1 d
    let a := split (1 - ε)
    let b := split ε
    have hba q i μ (_ : μ ∈ openDigitInterval p) : b q i μ ≤ a q i μ :=
      lower_split_profile_le_upper ht i μ
    let η (q : ℕ × ι) := γ q.1 q.2 • projectiveDigitPair S n (a q) (b q) E₁ E₂ s
    have ha q (hq : q ∈ t) : IsBoundedDecreasingDigitProfile n (a q) :=
      upper_split_profile_bounded_decreasing (hMeasurableCells q.2) (hUI q.2) (hm q hq)
    have hb q (hq : q ∈ t) : IsBoundedDecreasingDigitProfile n (b q) :=
      lower_split_profile_bounded_decreasing (hMeasurableCells q.2) (hUI q.2) (hm q hq) he
    have heval q (hq : q ∈ t) : (ξ q).evaluationFiber v = η q := by
      rw [hξ, evaluation_fiber_smul_of_ne_zero,
        normalized_step_kernel_eval_prime_point S hW (hMeasurableCells q.2) (hUI q.2) (hm q hq) hk hE]
      rfl
    obtain ⟨ℒ, hflat, hmem⟩ := exists_flat_subcone_projective_assembly S hE s
    have hη q (hq : q ∈ t) : η q ∈ ℒ := hflat.smul _ _ (hmem _ _ (ha q hq) (hb q hq))
    have hbox := (eval_finset_box_eq_box_eval t ξ v
        ⟨ℒ, hflat, fun q hq ↦ heval q hq ▸ hη q hq⟩ (by
      intro q hq r hr hqr
      rw [heval q hq, heval r hr]
      simp only [hξ, η, cone_pairing_smul_smul]
      gcongr
      have hu := hp q.2 (hm q hq)
      have hv := hp r.2 (hm r hr)
      have hc₁ := hp q.2 (hm q hq).le
      have hd := hp r.2 (hm r hr).le
      simp only [pairing_projective_digit_pair_same S (ha q hq) (ha r hr) (hb q hq) (hb r hr)
        (hba q) (hba r) hE s, normalizedStepFourierKernel, cone_pairing_smul_smul]
      grw [← sum_cross_pairing_le_complex_kernels]
      rw [sum_sum_eq_diagonal_off_diagonal N' _ _ _
        (fun v _ ↦ pairing_projective_digit_pair_same S hu hv hc₁ hd (hle q.2 q.1) (hle r.2 r.1) hE v)
        (fun v _ w _ hvw ↦ pairing_projective_digit_pair_cross S hu hv hc₁ hd (hle q.2 q.1) (hle r.2 r.1) hE hvw)]
      simp only [a, b, split, lower_split_profile_eq_smul_set_weight,
        step_profile_eq_cutoff_smul, profile_pairing_smul_weights_eq_sum, restrict_set_digit_weight_of_subset (hUI q.2),
        restrict_set_digit_weight_of_subset (hUI r.2)]
      by_cases h : q.1 = r.1
      · simp [set_weight_pairing_zero_of_disjoint (parts_disjoint fun e ↦ hqr (Prod.ext h e))]
      · apply le_of_eq
        simp only [mul_add, sum_mul, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> first | omega | (push_cast [NNReal.coe_sub he]; field_simp; ring)
      )).trans (finset_box_fold_congr_on heval)
    have hconst : c.evaluationFiber v = projectiveDigitPair S n φ φ E₁ E₂ s := by
      simp only [c, eval_const_filtration, projective_digit_pair_diag_eq_zero_index S hφ hE]
    rw [eval_box_of_inner_le, hbox, hconst, box_sum_projective_assemblies_eq S hE s t _ _ _ ha hb,
        ← projective_digit_pair_add S (bounded_decreasing_profile_finset_sum t fun q hq ↦ bounded_decreasing_smul_profile (ha q hq) _) hφ
          (bounded_decreasing_profile_finset_sum t fun q hq ↦ bounded_decreasing_smul_profile (hb q hq) _) hφ hE s]
    · have hs d : (∑ q ∈ t, γ q.1 q.2 • split d q) + φ =
          fun j μ ↦ profileWithDigitWeightTail n U γ φ j μ + d * cellWeightedDigitProfile U γ j μ := by
        funext j μ
        simp only [t, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_product,
          split, lowerSplitDigitProfile, ite_apply, Pi.zero_apply, mul_ite, mul_zero, mul_left_comm (γ _ _),
          sum_ite_irrel, ← mul_sum, sum_const_zero, ← cellWeightedDigitProfile.eq_1,
          profileWithDigitWeightTail]
        rw [sum_ite, sum_ite_eq]
        split <;> simp_all [cellWeightedDigitProfile, add_comm, add_left_comm, not_lt]
      rw [hs (1 - ε), hs ε]
      apply congrArg (fun f ↦ projectiveDigitPair S n f _ E₁ E₂ s)
      funext j μ
      rw [tsub_mul, one_mul, add_tsub_assoc_of_le (mul_le_of_le_one_left zero_le he)]
    · rw [hbox, hconst, cone_pairing_comm, DigitCombination.pairing_finset_box_eq_sum hflat (hmem _ _ hφ hφ) hη,
        cone_pairing_comm (finsetBoxFold t ξ) c]
      grw [← sum_pairing_le_finset_box_pairing]
      gcongr with q hq
      simp only [hξ, η, cone_pairing_smul_right, hc]
      gcongr
      grw [← mean_step_pairing_le_kernel_pairing S hW (hMeasurableCells q.2) (hUI q.2) (hm q hq) hk hE]
      apply le_of_eq
      have hsum w := pairing_projective_digit_pair_same S hφ (hp q.2 (hm q hq)) hφ (hp q.2 (hm q hq).le) (fun _ _ _ ↦ le_rfl) (hle q.2 q.1) hE w
      simp only [projective_digit_pair_diag_eq_zero_index S hφ hE] at hsum
      simp only [hsum, sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn,
        pairing_projective_digit_pair_same S hφ (ha q hq) hφ (hb q hq) (fun _ _ _ ↦ le_rfl) (hba q) hE s]
      simp only [a, b, split, lower_split_profile_eq_smul_set_weight, step_profile_eq_cutoff_smul,
        profile_pairing_scaled_weight_sum, restrict_set_digit_weight_of_subset (hUI q.2), ← sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> first | omega | (push_cast [NNReal.coe_sub he]; ring)
  · intro N z
    have hd := (hfin N z).2
    simp only [ξ, filtration_objective_smul] at hd
    exact (add_le_add hd le_rfl).trans (objective_add_le_box N z hfb hfc)

end ShuktaAnalysis.Cone
end
end
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone.ProfileStepRemoval ShuktaAnalysis.ShiftedStepKernelBounds

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

private theorem zero_profile_bounded_decreasing : IsBoundedDecreasingDigitProfile n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ ↦ measurable_const, ⟨0, fun _ _ ↦ le_rfl⟩, fun _ _ ↦ le_rfl, fun _ _ ↦ rfl⟩

omit [W.IsDense] in
/-- Pairing a restricted truncated difference and adding back the scaled subtrahend pairing recovers the original restricted pairing under pointwise domination. -/
private theorem digit_pairing_tsub_add_scaled_eq {f x y : ℝ → ℝ≥0} θ (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hx : Measurable x) (hxb : ∃ B : ℝ≥0, ∀ μ, x μ ≤ B) (hy : Measurable y) (hyb : ∃ B : ℝ≥0, ∀ μ, y μ ≤ B)
    (hle : ∀ μ, θ * x μ ≤ f μ) :
    digitWeightPairing p (restrictToDigitInterval p (f - θ • x)) (restrictToDigitInterval p y) + θ * digitWeightPairing p (restrictToDigitInterval p x) (restrictToDigitInterval p y) =
      digitWeightPairing p (restrictToDigitInterval p f) (restrictToDigitInterval p y) := by
  have hd := hf.sub (hx.const_smul θ)
  have hdb : ∃ B : ℝ≥0, ∀ μ, (f - θ • x) μ ≤ B := by
    obtain ⟨B, hB⟩ := hfb
    exact ⟨B, fun μ ↦ tsub_le_self.trans (hB μ)⟩
  have finite_alphabet_instance := integrable_mul_of_flat_rep (p := p) (is_small_bias_restrict_of_bounded (p := p) hd hdb).1 (is_small_bias_restrict_of_bounded (p := p) hy hyb).1
  have alphabet_auxiliary_instance := integrable_mul_of_flat_rep (p := p) (is_small_bias_restrict_of_bounded (p := p) hx hxb).1 (is_small_bias_restrict_of_bounded (p := p) hy hyb).1
  unfold digitWeightPairing
  rw [← integral_const_mul, ← integral_add finite_alphabet_instance (alphabet_auxiliary_instance.const_mul _)]
  congr 1
  funext μ
  by_cases hμ : μ ∈ openDigitInterval p
  · simp only [restrictToDigitInterval, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [NNReal.coe_sub (hle μ)]
    push_cast
    ring
  · simp [restrictToDigitInterval, Set.indicator_of_notMem hμ]

open Set in
omit [W.IsDense] in
private theorem pairing_unit_indicator_eq_set_moment {U} (hUI : U ⊆ openDigitInterval p) :
    digitWeightPairing p (restrictToDigitInterval p (U.indicator 1)) (restrictToDigitInterval p (restrictedIdentityWeight U)) = digitWeightMass p (restrictedIdentityWeight U) := by
  unfold digitWeightPairing digitWeightMass
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ ↦ ?_)
  by_cases hμ : μ ∈ U
  · simp [restrictToDigitInterval, restrictedIdentityWeight, indicator_of_mem (hUI hμ), indicator_of_mem hμ]
  · simp [restrictToDigitInterval, restrictedIdentityWeight, indicator_of_notMem hμ]


open Set CompletedFamilyFiltration in
/-- A lower bound on a measurable test weight over the band gives a slope pairing bound with a reciprocal-cardinality and relative-width loss. -/
theorem off_node_slope_ge_weighted_step_bound (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {lo hi : ℝ} (hlo : 0 < lo)
    (hSetContainedInBand : U ⊆ Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    {v : OnePoint (ZMod p)} (statusFlagWeight : v ∉ N) {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') {r : ℝ → ℝ≥0} (hr : Measurable r) (hReductionBot : ∃ B : ℝ≥0, ∀ μ, r μ ≤ B) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ hi) (hStructureIdentity : ∀ μ ∈ U, t ≤ r μ) :
    m * digitWeightPairing p (restrictToDigitInterval p r) (restrictedIdentityWeight U) + t * digitWeightMass p (restrictedIdentityWeight U) * (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (assemblePrimePowerDigitFiltration S n (buildLocalModel n r) L) (normalizedStepFourierKernel S n N U m E₁ E₂) := by
  classical
  have hJointUniform := IsProjectiveAdaptedBasis.joint_uniform_of_independent_vectors hE hF
  have hL := IsLocallyUniform.joint_uniform_fst hJointUniform
  have hL' := IsLocallyUniform.snd hJointUniform
  have hgm : Measurable (restrictedIdentityWeight U) := (measurable_real_toNNReal).indicator hU
  have hgb : ∃ B : ℝ≥0, ∀ μ, restrictedIdentityWeight U μ ≤ B := ⟨hi.toNNReal, fun μ ↦ by
    by_cases hμ : μ ∈ U
    · simp only [restrictedIdentityWeight, indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (hSetContainedInBand hμ).2
    · simp [restrictedIdentityWeight, indicator_of_notMem hμ]⟩
  have hUnitIndicatorMeasurable : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := measurable_const.indicator hU
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ ↦ by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have hle : ∀ μ, t * U.indicator (1 : ℝ → ℝ≥0) μ ≤ r μ := fun μ ↦ by
    by_cases hμ : μ ∈ U
    · simpa [hμ] using hStructureIdentity μ hμ
    · simp [hμ]
  set d : ℝ → ℝ≥0 := r - t • U.indicator 1 with differenceWeightDef
  have hdm : Measurable d := hr.sub (hUnitIndicatorMeasurable.const_smul t)
  have hdb : ∃ B : ℝ≥0, ∀ μ, d μ ≤ B := by
    obtain ⟨B, hB⟩ := hReductionBot
    exact ⟨B, fun μ ↦ tsub_le_self.trans (hB μ)⟩
  have hx := bounded_decreasing_full_depth_step (n := n) hUnitIndicatorMeasurable h1b
  have hxt : IsBoundedDecreasingDigitProfile n (t • buildLocalModel n (U.indicator (1 : ℝ → ℝ≥0))) := by
    obtain ⟨hm', ⟨B, hB⟩, hd', hz⟩ := hx
    refine ⟨fun i ↦ (hm' i).const_smul t, ⟨t * B, fun i μ ↦ ?_⟩, fun i μ ↦ ?_, fun i hi ↦ ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hd' i μ) zero_le
    · simp [hz i hi]
  have hd := bounded_decreasing_full_depth_step (n := n) hdm hdb
  have hsplit : buildLocalModel n r = t • buildLocalModel n (U.indicator 1) + buildLocalModel n d := by
    funext i μ
    simp only [buildLocalModel, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · simp only [differenceWeightDef, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [add_tsub_cancel_of_le (hle μ)]
    · simp
  have hb := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ openDigitInterval p, buildLocalModel m (restrictedIdentityWeight U) i μ ≤ buildLocalModel (m + 1) (restrictedIdentityWeight U) i μ ∧
      buildLocalModel (m + 1) (restrictedIdentityWeight U) (i + 1) μ ≤ buildLocalModel m (restrictedIdentityWeight U) i μ := by
    intro i μ _
    simp only [buildLocalModel]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have hFunctionalEquationData : ∀ w, (m : ℝ) * (digitWeightPairing p (restrictToDigitInterval p r) (restrictedIdentityWeight U) - t * digitWeightMass p (restrictedIdentityWeight U)) ≤
      conePairing (assemblePrimePowerDigitFiltration S n (buildLocalModel n d) L)
        (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ w) := by
    intro w
    have h := profile_overlap_le_adapted_pairing S hd zero_profile_bounded_decreasing hb he hint hE hF w
    rw [assemble_prime_power_zero_profile S hL', box_zero_right, add_zero] at h
    have hz : ∀ i ∈ Finset.range n, digitWeightPairing p (restrictToDigitInterval p (buildLocalModel n d i ⊓ (0 : ℕ → ℝ → ℝ≥0) i))
        (restrictToDigitInterval p (buildLocalModel (m + 1) (restrictedIdentityWeight U) i - buildLocalModel m (restrictedIdentityWeight U) i)) = 0 := by
      intro i _
      have h0 : buildLocalModel n d i ⊓ (0 : ℕ → ℝ → ℝ≥0) i = 0 := by
        funext μ
        simp
      rw [h0, restrict_digit_interval_zero, digit_weight_pairing_symm, digit_pairing_right_zero_eq]
    rw [Finset.sum_eq_zero hz, add_zero] at h
    refine le_trans (le_of_eq ?_) h
    have hsub := digit_pairing_tsub_add_scaled_eq (p := p) t hr hReductionBot hUnitIndicatorMeasurable h1b hgm hgb hle
    rw [pairing_unit_indicator_eq_set_moment hUI, restrict_digit_set_weight_eq hUI] at hsub
    unfold limitTowerPairing
    have hs : ∀ i ∈ Finset.range n, digitWeightPairing p (restrictToDigitInterval p (buildLocalModel n d i)) (restrictToDigitInterval p (buildLocalModel m (restrictedIdentityWeight U) i)) =
        if i < m then digitWeightPairing p (restrictToDigitInterval p d) (restrictedIdentityWeight U) else 0 := by
      intro i hi
      have hTorsionOrPointwiseSum : i < n := Finset.mem_range.1 hi
      simp only [buildLocalModel, hTorsionOrPointwiseSum, ite_true]
      split_ifs
      · rw [restrict_digit_set_weight_eq hUI]
      · rw [restrict_digit_interval_zero, digit_pairing_right_zero_eq]
    rw [Finset.sum_congr rfl hs, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hf : (Finset.range n).filter (fun i ↦ i < m) = Finset.range m := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf, Finset.card_range, differenceWeightDef]
    rw [← hsub]
    ring
  set ξ := normalizedStepFourierKernel S n N U m E₁ E₂ with normalizedKernelDef
  have hPositiveNormOrScale : 0 < N.card := by omega
  have hScalarNeZero : (0 : ℝ) < N.card := by exact_mod_cast hPositiveNormOrScale
  have hsum : (N.card : ℝ) * ((m : ℝ) * (digitWeightPairing p (restrictToDigitInterval p r) (restrictedIdentityWeight U) - t * digitWeightMass p (restrictedIdentityWeight U))) ≤
      ∑ w ∈ N, conePairing (assemblePrimePowerDigitFiltration S n (buildLocalModel n d) L)
        (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ w) := by
    have h := Finset.card_nsmul_le_sum N (fun w ↦ conePairing (assemblePrimePowerDigitFiltration S n (buildLocalModel n d) L)
        (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ w)) _ (fun w _ ↦ hFunctionalEquationData w)
    simpa [nsmul_eq_mul] using h
  have hgen := mean_step_pairing_le_kernel_pairing S hW hU hUI hm hk hE (assemblePrimePowerDigitFiltration S n (buildLocalModel n d) L)
  have hGeneratedFamilyBound : (m : ℝ) * (digitWeightPairing p (restrictToDigitInterval p r) (restrictedIdentityWeight U) - t * digitWeightMass p (restrictedIdentityWeight U)) ≤
      conePairing (constantLift _ (assemblePrimePowerDigitFiltration S n (buildLocalModel n d) L)) ξ := by
    have h2 : (N.card : ℝ)⁻¹ * ((N.card : ℝ) * ((m : ℝ) * (digitWeightPairing p (restrictToDigitInterval p r) (restrictedIdentityWeight U) - t * digitWeightMass p (restrictedIdentityWeight U)))) ≤
        (N.card : ℝ)⁻¹ * ∑ w ∈ N, conePairing (assemblePrimePowerDigitFiltration S n (buildLocalModel n d) L)
          (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ w) :=
      mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hScalarNeZero).le
    rw [← mul_assoc, inv_mul_cancel₀ hScalarNeZero.ne', one_mul] at h2
    exact h2.trans hgen
  have hUniformCoreExistence := off_node_slope_ge_band_step_bound S hW hU hUI hlo hSetContainedInBand hm hk hE statusFlagWeight hF ht
  have hConvolutionClosed := slope_pairing_add_le_box ξ (primePointEmbedding (K := PrimeFieldClosure p) p v) (t • assemblePrimePowerDigitFiltration S n (buildLocalModel n (U.indicator 1)) L)
    (assemblePrimePowerDigitFiltration S n (buildLocalModel n d) L)
  rw [hsplit, assemble_prime_power_add S hxt hd hL, assemble_prime_power_smul S hx t hL]
  nlinarith [hConvolutionClosed, hGeneratedFamilyBound, hUniformCoreExistence]

end ShuktaAnalysis.Cone
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations
open ShuktaAnalysis.Cone.ProfileStepRemoval

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

/-- An off-node test with a lower-bounded digit weight yields a slope pairing estimate with explicit cardinality and band-width corrections. -/
theorem slope_ge_band_weight_lower_bound (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {lo hi : ℝ} (hlo : 0 < lo)
    (hSetContainedInBand : U ⊆ Set.Icc lo hi) {m} (hm : m < n) (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    {v : OnePoint (ZMod p)} (statusFlagWeight : v ∉ N) {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') {r : ℝ → ℝ≥0} (hr : Measurable r) (hReductionBot : ∃ B : ℝ≥0, ∀ μ, r μ ≤ B) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ hi) (hStructureIdentity : ∀ μ ∈ U, t ≤ r μ) :
    m * digitWeightPairing p (restrictToDigitInterval p r) (restrictedIdentityWeight U) + t * digitWeightMass p (restrictedIdentityWeight U) * (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (assemblePrimePowerDigitFiltration S n (buildLocalModel n r) L) (normalizedStepFourierKernel S n N U m E₁ E₂) := off_node_slope_ge_weighted_step_bound S hW hU hUI hlo hSetContainedInBand hm hk hE statusFlagWeight hF hr hReductionBot ht hStructureIdentity

open Real CompletedFamilyFiltration in
/-- For interleaved profiles, the slope pairing dominates the crossed valuations plus a scaled profile gap contribution with an explicit cardinality loss. -/
theorem off_node_slope_ge_profile_gap_bound (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {lo hi : ℝ} (hlo : 0 < lo)
    (hSetContainedInBand : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    {v : OnePoint (ZMod p)} (statusFlagWeight : v ∉ N) {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c)
    (hac : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {θ} (hθ : θ ≤ 1)
    (hScaledDigitWeightLeGap : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    limitTowerPairing p n a (buildLocalModel m (restrictedIdentityWeight U)) + limitTowerPairing p n c (buildLocalModel (m + 1) (restrictedIdentityWeight U)) +
        θ * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) * (1 - (2 * n + 2) * (N.card : ℝ)⁻¹) ≤
      asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (assemblePrimePowerDigitFiltration S n a L ⊞₂ assemblePrimePowerDigitFiltration S n c L') (normalizedStepFourierKernel S n N U m E₁ E₂) := by
  classical
  set ξ := normalizedStepFourierKernel S n N U m E₁ E₂ with normalizedKernelDef
  set κ := digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) with energyConstantDef
  set Φ := fun w ↦ projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ w with hSecondMellinNormDef
  set u := projectiveDigitPair S n (upperSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v with splitTestAssemblyDef
  set cellGradeComplement := assemblePrimePowerDigitFiltration S n (fun i μ ↦ a i μ - θ * buildLocalModel (m + 1) (restrictedIdentityWeight U) i μ) L ⊞₂
    assemblePrimePowerDigitFiltration S n (fun i μ ↦ c i μ - θ * buildLocalModel m (restrictedIdentityWeight U) i μ) L' with lowerRemainderAssemblyDef
  set G := limitTowerPairing p n a (buildLocalModel m (restrictedIdentityWeight U)) + limitTowerPairing p n c (buildLocalModel (m + 1) (restrictedIdentityWeight U)) with hIntegrandDef
  have hPositiveNormOrScale : 0 < N.card := by omega
  have hScalarNeZero : (0 : ℝ) < N.card := by exact_mod_cast hPositiveNormOrScale
  have hε0 := inv_pos.mpr hScalarNeZero
  have idempotent_sub_one_mem_prime_pow : (N.card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hEnergyOrPenaltyNonneg : 0 ≤ κ := by
    rw [energyConstantDef]
    exact integral_nonneg fun μ ↦ by positivity
  have hsplit := extract_step_from_profile_pair S hW hU hUI hm hk hE hF ha hc hac hθ hScaledDigitWeightLeGap
  have hConvolutionClosed := slope_pairing_add_le_box (ξ := ξ) (s := primePointEmbedding (K := PrimeFieldClosure p) p v) (z := θ • Φ v) (z' := cellGradeComplement)
  have hlip := slope_pairing_sub_le_dist_mul_norm (ξ := ξ) (s := primePointEmbedding (K := PrimeFieldClosure p) p v) (z := θ • u) (z' := θ • Φ v)
  have hFiberCardOrComparison := step_norm_sq_mul_le_off_point_slope S hW hU hUI hm hk hE statusFlagWeight θ hθ
  have hgen := mean_step_pairing_le_kernel_pairing S hW hU hUI hm hk hE cellGradeComplement
  have hNormPreservation := normalized_step_kernel_norm_sq S hW hU hUI hm hk hE
  have hStepDistanceError := dist_split_assembly_le_step_error S hW hU hUI hm hk hE v
  have hdist : dist (θ • u) (θ • Φ v) ≤ θ * (2 * (N.card : ℝ)⁻¹ * √κ) := by
    rw [dist_scale_cone_points]
    exact mul_le_mul_of_nonneg_left hStepDistanceError θ.2
  have hsum : (N.card : ℝ) * (G - 2 * θ * m * κ) ≤ ∑ w ∈ N, conePairing cellGradeComplement (Φ w) := by
    have h := Finset.card_nsmul_le_sum N (fun w ↦ conePairing cellGradeComplement (Φ w)) (G - 2 * θ * m * κ)
      (fun w hw ↦ step_removed_pairing_lower_bound S hW hU hUI hm hk hE hF ha hc hac hθ hScaledDigitWeightLeGap (fun h ↦ statusFlagWeight (h ▸ hw)))
    simpa [nsmul_eq_mul] using h
  have hGeneratedFamilyBound : G - 2 * θ * m * κ ≤ conePairing (constantLift _ cellGradeComplement) ξ := by
    have :=
      mul_le_mul_of_nonneg_left hsum hε0.le
    rw [← mul_assoc, inv_mul_cancel₀ hScalarNeZero.ne', one_mul] at this
    exact this.trans hgen
  set r := radialNorm ξ with radiusOrDecayDef
  have hr0 : 0 ≤ r := dist_nonneg
  set s := √κ with scaleParameterDef
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hss := sq_sqrt hEnergyOrPenaltyNonneg
  have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  set ε := (N.card : ℝ)⁻¹ with hApproximationErrorDef
  have hX : (2 * m + 1 - 2 * ε + 2 * ε ^ 2) ≤ ((n : ℝ) + ε) ^ 2 := by nlinarith
  have hr : r ≤ ((n : ℝ) + ε) * s := by
    have h2 : r ^ 2 ≤ (((n : ℝ) + ε) * s) ^ 2 := by
      rw [hNormPreservation, mul_pow, hss]
      exact mul_le_mul_of_nonneg_right hX hEnergyOrPenaltyNonneg
    have h3 := sqrt_le_sqrt h2
    rwa [sqrt_sq hr0, sqrt_sq (mul_nonneg (by positivity) hs0)] at h3
  have hParameterPositive := θ.2
  have hNormEstimate : G + θ * κ * (1 - (2 * n + 2) * ε) ≤
      θ * r ^ 2 - θ * (2 * ε * s) * r + (G - 2 * θ * m * κ) := by
    rw [hNormPreservation]
    have key : (θ : ℝ) * (2 * ε * s) * (((n : ℝ) + ε) * s) = θ * κ * (2 * ε * n + 2 * ε ^ 2) := by
      rw [← hss]; ring
    have : θ * (2 * ε * s) * r ≤ θ * (2 * ε * s) * (((n : ℝ) + ε) * s) :=
      mul_le_mul_of_nonneg_left hr (mul_nonneg hParameterPositive (mul_nonneg (mul_nonneg (by norm_num) hε0.le) hs0))
    linarith [key, this]
  rw [hsplit]
  have hdr := mul_le_mul_of_nonneg_right hdist hr0
  linarith [hConvolutionClosed, hlip, hFiberCardOrComparison, hGeneratedFamilyBound, hNormEstimate, hdr]

end ShuktaAnalysis.Cone
namespace ShuktaAnalysis.Cone.PartitionedFourierApproximation
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n}
  {a b c e : ℕ → ℝ → ℝ≥0} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

omit [Fact p.Prime] [W.IsDense] in
theorem add_bounded_decreasing_digit_profiles (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) : IsBoundedDecreasingDigitProfile n (a + b) := by
  obtain ⟨hFirstConstraint, ⟨A, hA⟩, hColumnIntermediateComparison, ha4⟩ := ha
  obtain ⟨hb1, ⟨B, hB⟩, hBetaCubeAtLeastOne, hSourceControl⟩ := hb
  refine ⟨fun m ↦ (hFirstConstraint m).add (hb1 m), ⟨A + B, fun m μ ↦ add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ ↦ add_le_add (hColumnIntermediateComparison m μ) (hBetaCubeAtLeastOne m μ), fun m hm ↦ ?_⟩
  rw [Pi.add_apply, ha4 m hm, hSourceControl m hm, add_zero]

open IsLocallyUniform in
theorem projective_assembly_dist_sq (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hb : IsBoundedDecreasingDigitProfile n b) (he : IsBoundedDecreasingDigitProfile n e)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) v :
    dist (projectiveDigitPair S n a c E₁ E₂ v) (projectiveDigitPair S n b e E₁ E₂ v) ^ 2 = submoduleDimensionGap p n a b + submoduleDimensionGap p n c e := by
  have hl := (projective_pair_uniform_and_equivalent (p := p) hE v).1
  have h1 := joint_uniform_fst hl
  have h2 := snd hl
  have fx := fun {x : ℕ → ℝ → ℝ≥0} (hx : IsBoundedDecreasingDigitProfile n x) ↦ ((S.small_bias_cone_is_flat h1).2 _ (prime_power_assembly_mem_cone S (E := projectiveLinearDigit E₁ E₂ v) hx)).2
  have hLeftFiltrationGenerated := fun {x : ℕ → ℝ → ℝ≥0} (hx : IsBoundedDecreasingDigitProfile n x) ↦ ((S.small_bias_cone_is_flat h2).2 _ (prime_power_assembly_mem_cone S (E := projectiveComplementDigit E₁ E₂ v) hx)).2
  have hsum : IsNonpositiveOnFixedPoints (assemblePrimePowerDigitFiltration S n a (projectiveLinearDigit E₁ E₂ v) ⊞₂ assemblePrimePowerDigitFiltration S n b (projectiveLinearDigit E₁ E₂ v)) := by
    rw [← assemble_prime_power_add S ha hb h1]
    exact (prime_power_digit_replication_family S (add_bounded_decreasing_digit_profiles ha hb)).replication_bound _ h1
  obtain ⟨hd, -, -⟩ := box_product_identities_of_indep (indep_generated_of_disjoint_supports hl) ((prime_power_digit_replication_family S ha).replication_bound _ h1) ((prime_power_digit_replication_family S hb).replication_bound _ h1) hsum
    (fx ha) (fx hb) (hLeftFiltrationGenerated hc) (hLeftFiltrationGenerated he)
  simp only [projectiveDigitPair, indexedStep]
  rw [hd, dist_sq_assemble_prime_power S ha hb h1, dist_sq_assemble_prime_power S hc he h2]

end ShuktaAnalysis.Cone.PartitionedFourierApproximation
namespace ShuktaAnalysis.Cone.PartitionedFourierApproximation
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type} [Fintype ι]

/-- A fine digit partition has disjoint measurable cells covering the digit interval with controlled relative widths and function oscillations. -/
def IsFineDigitPartition (p : ℕ) (δ : ℝ) {κ : Type} (f : κ → ℝ → ℝ) (U : ι → Set ℝ) :=
  (∀ i, MeasurableSet (U i)) ∧ Pairwise (Function.onFun Disjoint U) ∧ (⋃ i, U i) = openDigitInterval p ∧
    (∀ i, ∃ lo : ℝ, 0 < lo ∧ U i ⊆ Set.Icc lo ((1 + δ) * lo)) ∧
    ∀ k i, ∀ μ ∈ U i, ∀ μ' ∈ U i, |f k μ - f k μ'| ≤ δ

/-- A finite family of bounded measurable functions admits a measurable digit partition with controlled relative widths and cellwise oscillations. -/
theorem exists_fine_digit_partition (hW : HasExplicitDigitIntervalCriteria) {δ : ℝ} (hδ : 0 < δ) {κ} [Fintype κ] (f : κ → ℝ → ℝ)
    (hf : ∀ k, Measurable (f k) ∧ ∃ B : ℝ, ∀ μ, |f k μ| ≤ B) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set ℝ), IsFineDigitPartition p δ f U := by
  have h0 : IsBoundedDecreasingDigitProfile 0 (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ ↦ measurable_const, ⟨0, fun _ _ ↦ le_rfl⟩, fun _ _ ↦ le_rfl, fun _ _ ↦ rfl⟩
  obtain ⟨ι, hι, U, -, -, hMeasurableCells, parts_disjoint, hUc, hlo, -, -, -, -, -, hLocalSlopeSupportBounds⟩ :=
    exists_piecewise_linear_gap_approx (p := p) hW (n := 0) (a := fun _ ↦ 0) (c := fun _ ↦ 0) (fun _ ↦ h0) (fun _ ↦ h0)
      (fun _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩) hδ f hf
  exact ⟨ι, hι, U, hMeasurableCells, parts_disjoint, hUc, hlo, hLocalSlopeSupportBounds⟩

/-- Gives the infimum of the normalized digit gap on each cell below the depth and zero at later indices. -/
def cellGapInfimum (n : ℕ) (U : ι → Set ℝ) (A C : ℕ → ℝ → ℝ≥0) m i :=
  if m < n then ⨅ μ : U i, (A m μ - C m μ) / (μ : ℝ).toNNReal else 0

/-- Subtracts the tail of the cellwise gap approximation from the lower digit profile. -/
def residualLowerDigitProfile (n : ℕ) (U : ι → Set ℝ) (A C : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun j μ ↦ C j μ - ∑ m ∈ (Finset.range n).filter (j < ·), cellWeightedDigitProfile U (cellGapInfimum n U A C) m μ

end ShuktaAnalysis.Cone.PartitionedFourierApproximation
namespace ShuktaAnalysis.Cone.PartitionedFourierApproximation
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type} [Fintype ι] {A C : ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}

omit [Fact p.Prime] in
theorem cell_weighted_profile_eq_zero_outside (γ : ℕ → ι → ℝ≥0) (m : ℕ) {μ} (hμ : ∀ i, μ ∉ U i) : cellWeightedDigitProfile U γ m μ = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by simp [restrictedIdentityWeight, Set.indicator_of_notMem (hμ i)]

open Set in
omit [Fact p.Prime] in
theorem cell_weighted_profile_apply_of_mem (parts_disjoint : Pairwise (Function.onFun Disjoint U)) γ m {i} {μ}
    (hμ : μ ∈ U i) : cellWeightedDigitProfile U γ m μ = γ m i * μ.toNNReal := by
  unfold cellWeightedDigitProfile
  rw [Finset.sum_eq_single i]
  · simp [restrictedIdentityWeight, indicator_of_mem hμ]
  · intro j _ hj
    have := fun h ↦ disjoint_left.1 (parts_disjoint hj) h hμ
    simp [restrictedIdentityWeight, indicator_of_notMem this]
  · intro h; exact absurd (Finset.mem_univ i) h

omit [Fact p.Prime] in
theorem cell_gap_infimum_mul_le_gap {m} (hm : m < n) {i} {μ} (hμ : μ ∈ U i) (hpos : 0 < μ) :
    cellGapInfimum n U A C m i * μ.toNNReal ≤ A m μ - C m μ := by
  unfold cellGapInfimum
  rw [if_pos hm]
  have h := ciInf_le (OrderBot.bddBelow (Set.range fun μ : U i ↦ (A m μ - C m μ) / (μ : ℝ).toNNReal))
    (⟨μ, hμ⟩ : U i)
  have hSideCondition : μ.toNNReal ≠ 0 := by simpa using hpos
  calc (⨅ μ : U i, (A m μ - C m μ) / (μ : ℝ).toNNReal) * μ.toNNReal
      ≤ (A m μ - C m μ) / μ.toNNReal * μ.toNNReal := mul_le_mul_of_nonneg_right h zero_le
    _ = A m μ - C m μ := div_mul_cancel₀ _ hSideCondition

open Finset in
omit [Fact p.Prime] in
theorem filter_range_gt_eq_Ico_succ (n j : ℕ) : (range n).filter (j < ·) = Ico (j + 1) n := by
  ext m
  simp only [mem_filter, mem_range, mem_Ico]
  omega

omit [Fact p.Prime] in
theorem cell_gap_profile_le_digit_gap (parts_disjoint : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) m μ :
    cellWeightedDigitProfile U (cellGapInfimum n U A C) m μ ≤ A m μ - C m μ := by
  by_cases hμ : ∃ i, μ ∈ U i
  · obtain ⟨i, hi⟩ := hμ
    rw [cell_weighted_profile_apply_of_mem parts_disjoint _ _ hi]
    by_cases hm : m < n
    · exact cell_gap_infimum_mul_le_gap hm hi (hpos i μ hi)
    · simp [cellGapInfimum, hm]
  · push_neg at hμ
    rw [cell_weighted_profile_eq_zero_outside _ _ hμ]
    exact zero_le

open Finset in
omit [Fact p.Prime] in
theorem tail_bound_of_integral_comparison (parts_disjoint : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ)
    (hUc : (⋃ i, U i) = openDigitInterval p) (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (j : ℕ) (μ : ℝ) :
    ∑ m ∈ (range n).filter (j < ·), cellWeightedDigitProfile U (cellGapInfimum n U A C) m μ ≤ C j μ := by
  by_cases hDigitIntervalMeasurable : μ ∈ openDigitInterval p
  · rw [filter_range_gt_eq_Ico_succ]
    induction h : n - j using Nat.strong_induction_on generalizing j with
    | _ k ih =>
      by_cases hj : j + 1 < n
      · rw [sum_eq_sum_Ico_succ_bot hj]
        have h1 := ih (n - (j + 1)) (by omega) (j + 1) rfl
        have h2 := cell_gap_profile_le_digit_gap (A := A) (C := C) (n := n) parts_disjoint hpos (j + 1) μ
        have h3 := (hAC (j + 1) μ hDigitIntervalMeasurable).1
        have h4 := (hAC j μ hDigitIntervalMeasurable).2
        calc cellWeightedDigitProfile U (cellGapInfimum n U A C) (j + 1) μ + ∑ m ∈ Ico (j + 1 + 1) n, cellWeightedDigitProfile U (cellGapInfimum n U A C) m μ
            ≤ (A (j + 1) μ - C (j + 1) μ) + C (j + 1) μ := add_le_add h2 h1
          _ = A (j + 1) μ := tsub_add_cancel_of_le h3
          _ ≤ C j μ := h4
      · rw [Ico_eq_empty (by omega), sum_empty]
        exact zero_le
  · have hμ := fun i hi ↦ hDigitIntervalMeasurable (hUc ▸ Set.mem_iUnion.2 ⟨i, hi⟩)
    rw [sum_eq_zero fun m _ ↦ cell_weighted_profile_eq_zero_outside _ m hμ]
    exact zero_le

omit [Fact p.Prime] in
/-- The residual lower profile recovers the original lower profile upon adding back the tail of the gap approximation. -/
theorem residual_profile_add_tail_eq_lower (parts_disjoint : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ)
    (hUc : (⋃ i, U i) = openDigitInterval p) (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) j μ :
    profileWithDigitWeightTail n U (cellGapInfimum n U A C) (residualLowerDigitProfile n U A C) j μ = C j μ :=
  tsub_add_cancel_of_le (tail_bound_of_integral_comparison parts_disjoint hpos hUc hAC j μ)

omit [Fact p.Prime] in
theorem measurable_cell_weighted_digit_profile (hMeasurableCells : ∀ i, MeasurableSet (U i)) (γ : ℕ → ι → ℝ≥0) m :
    Measurable (cellWeightedDigitProfile U γ m) := by
  unfold cellWeightedDigitProfile
  exact Finset.measurable_sum _ fun i _ ↦
    measurable_const.mul (Measurable.indicator measurable_real_toNNReal (hMeasurableCells i))

open Finset in
omit [Fact p.Prime] in
/-- The residual lower profile is bounded decreasing when the cells cover the digit interval and the input profiles interleave there. -/
theorem residual_lower_profile_bounded_decreasing (hC : IsBoundedDecreasingDigitProfile n C) (hMeasurableCells : ∀ i, MeasurableSet (U i))
    (parts_disjoint : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) (hUc : (⋃ i, U i) = openDigitInterval p)
    (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) : IsBoundedDecreasingDigitProfile n (residualLowerDigitProfile n U A C) := by
  obtain ⟨hLowerProfileMeasurable, ⟨B, hB⟩, hLowerDigitProfileAntitone, hLowerProfileZeroPastDepth⟩ := hC
  refine ⟨fun j ↦ (hLowerProfileMeasurable j).sub (measurable_sum _ fun m _ ↦ measurable_cell_weighted_digit_profile hMeasurableCells _ m),
    ⟨B, fun j μ ↦ tsub_le_self.trans (hB j μ)⟩, fun j μ ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases hDigitIntervalMeasurable : μ ∈ openDigitInterval p
    · by_cases hj : j + 1 < n
      · unfold residualLowerDigitProfile
        rw [filter_range_gt_eq_Ico_succ n j, sum_eq_sum_Ico_succ_bot hj, ← filter_range_gt_eq_Ico_succ n (j + 1)]
        have hS := tail_bound_of_integral_comparison (n := n) parts_disjoint hpos hUc hAC (j + 1) μ
        have hGapTailLeLowerProfile := tail_bound_of_integral_comparison (n := n) parts_disjoint hpos hUc hAC j μ
        rw [filter_range_gt_eq_Ico_succ n j, sum_eq_sum_Ico_succ_bot hj, ← filter_range_gt_eq_Ico_succ n (j + 1)] at hGapTailLeLowerProfile
        have h2 := cell_gap_profile_le_digit_gap (A := A) (C := C) (n := n) parts_disjoint hpos (j + 1) μ
        have h3 := (hAC (j + 1) μ hDigitIntervalMeasurable).1
        have h4 := (hAC j μ hDigitIntervalMeasurable).2
        rw [le_tsub_iff_right hGapTailLeLowerProfile, ← add_assoc, add_comm (C (j + 1) μ - _) _, add_assoc,
          tsub_add_cancel_of_le hS]
        calc cellWeightedDigitProfile U (cellGapInfimum n U A C) (j + 1) μ + C (j + 1) μ
            ≤ (A (j + 1) μ - C (j + 1) μ) + C (j + 1) μ := add_le_add h2 le_rfl
          _ = A (j + 1) μ := tsub_add_cancel_of_le h3
          _ ≤ C j μ := h4
      · unfold residualLowerDigitProfile
        rw [hLowerProfileZeroPastDepth (j + 1) (by omega)]
        simp
    · have hμ := fun i hi ↦ hDigitIntervalMeasurable (hUc ▸ Set.mem_iUnion.2 ⟨i, hi⟩)
      unfold residualLowerDigitProfile
      simp only [cell_weighted_profile_eq_zero_outside _ _ hμ, sum_const_zero, tsub_zero]
      exact hLowerDigitProfileAntitone j μ
  · funext μ
    unfold residualLowerDigitProfile
    rw [hLowerProfileZeroPastDepth j hj]
    simp

end ShuktaAnalysis.Cone.PartitionedFourierApproximation
end
noncomputable section
namespace ShuktaAnalysis.Cone.PartitionedFourierApproximation
open MeasureTheory Shukta DigitFiltrations DigitFiltrationSynthesis MetricCone PolynomialFiltrations
  CompletedFamilyFiltration Set Finset Real NNReal ENNReal DigitProfilePairing ScaledDiagonalScores

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J] {ι : Type} [Fintype ι]

/-- Indexes the normalized digit gaps and auxiliary profile functions used to control oscillation, restricted to the digit interval. -/
def partitionTestFunctions (p n : ℕ) (A C : ℕ → ℝ → ℝ≥0) {J : Type} (ρ : J → ℕ → ℝ → ℝ≥0) : Fin n ⊕ (J × Fin n) → ℝ → ℝ :=
  Sum.elim (fun m ↦ (openDigitInterval p).indicator fun μ ↦ ((A m μ : ℝ) - C m μ) / μ)
    (fun q ↦ (openDigitInterval p).indicator fun μ ↦ (ρ q.1 q.2 μ : ℝ))

/-- Assembles cellwise normalized step kernels using gap infima and the residual lower profile. -/
def partitionedStepFourierKernel (S : FiltrationMatrixInput D) (n : ℕ) (N' : Finset (OnePoint (ZMod p))) (U : ι → Set ℝ) (A C : ℕ → ℝ → ℝ≥0)
    E₁ E₂ :=
  cellStepFourierAssembly S n N' U (cellGapInfimum n U A C) (residualLowerDigitProfile n U A C) E₁ E₂

omit [Fintype ι] [Fintype J] in
theorem set_step_profile_of_explicit_interval (hW : HasExplicitDigitIntervalCriteria) {V} (hV : MeasurableSet V) (hOuterSetSubsetDigitInterval : V ⊆ openDigitInterval p) {j}
    (hj : j ≤ n) : IsBoundedDecreasingDigitProfile n (buildLocalModel j (restrictedIdentityWeight V)) :=
  ProjectiveAssemblyLinearity.is_bounded_decreasing_prefix_profile hV hOuterSetSubsetDigitInterval hj

/-- Fine partition cells lie inside the positive digit interval and their gap coefficients vanish at indices beyond the depth. -/
theorem fine_partition_pos_subset_gap_zero {δ' : ℝ} {κ : Type} {f : κ → ℝ → ℝ} {U : ι → Set ℝ} (hU : IsFineDigitPartition p δ' f U) :
    (∀ i, ∀ μ ∈ U i, 0 < μ) ∧ (∀ i, U i ⊆ openDigitInterval p) ∧ ∀ m, n ≤ m → cellGapInfimum n U A C m = 0 :=
  let sub := iUnion_subset_iff.mp hU.2.2.1.subset
  ⟨fun i _ h ↦ digit_parameter_pos_of_mem $ sub i h, sub, fun m h ↦ funext fun _ ↦ ite_eq_right h.not_gt⟩

omit [Fintype J] in
/-- The normalized gaps and auxiliary profile functions used to build the partition are measurable and bounded after restriction to the digit interval. -/
theorem partition_test_functions_bounded_meas (hW : HasExplicitDigitIntervalCriteria) (hA : IsBoundedDecreasingDigitProfile n A) (hC : IsBoundedDecreasingDigitProfile n C) (ρ : J → ℕ → ℝ → ℝ≥0)
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ openDigitInterval p, (ρ j m μ : ℝ) ≤ μ) :
    ∀ k, Measurable (partitionTestFunctions p n A C ρ k) ∧ ∃ B : ℝ, ∀ μ, |partitionTestFunctions p n A C ρ k μ| ≤ B := by
  rcases hA with ⟨ma, ⟨a, ha⟩, -⟩
  rcases hC with ⟨mc, ⟨c, hc⟩, -⟩
  simp [openDigitInterval, forall_and] at hρ
  cases hρ
  intro k
  cases k
  all_goals refine' ⟨.indicator (by fun_prop) measurableSet_Ioo, _⟩
  use a + c
  swap
  use p
  all_goals simp [partitionTestFunctions, indicator, apply_ite abs, abs_div, openDigitInterval]
  · grind
  intros
  split
  · grw [div_le_self (abs_nonneg _) (by grind), abs_sub]
    simp
    grw [ha, hc]
  · positivity

/-- The kernel assembled from a sufficiently structured measurable partition and interleaved profiles satisfies the finiteness condition. -/
theorem partitioned_step_kernel_finite (hW : HasExplicitDigitIntervalCriteria) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : IsBoundedDecreasingDigitProfile n A)
    (hC : IsBoundedDecreasingDigitProfile n C) (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (testUpperProfiles hSupportedConeStructure ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, IsBoundedDecreasingDigitProfile n (testUpperProfiles j)) (hHeckeValueNeZero : ∀ j, IsBoundedDecreasingDigitProfile n (hSupportedConeStructure j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ openDigitInterval p, (ρ j m μ : ℝ) ≤ μ)
    (hTestGapDominatesExtraWeight : ∀ j m, ∀ μ ∈ openDigitInterval p, C m μ < A m μ → hSupportedConeStructure j m μ + ρ j m μ ≤ testUpperProfiles j m μ)
    (hProjectionPreserves : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ openDigitInterval p, ρ j m μ ≤ t ∧ t ≤ testUpperProfiles j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ openDigitInterval p, hSupportedConeStructure j m μ ≤ testUpperProfiles j m μ ∧ testUpperProfiles j (m + 1) μ ≤ hSupportedConeStructure j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : IsFineDigitPartition p δ' (partitionTestFunctions p n A C ρ) U) : (partitionedStepFourierKernel S n N' U A C E₁ E₂).HasFiniteFiltrationDegree :=
  let ⟨meas, disj, cov, _⟩ := hU
  let ⟨hp, hi, hg⟩ := fine_partition_pos_subset_gap_zero hU
  (assembled_cell_kernel_properties S hW hN' hE meas disj hi _ hg $
    residual_lower_profile_bounded_decreasing hC meas disj hp cov hAC).1

/-- The fibers of the partitioned kernel are fixed by the stabilizer of its uniform coordinate pair. -/
theorem partitioned_kernel_fibers_fixed (hW : HasExplicitDigitIntervalCriteria) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : IsBoundedDecreasingDigitProfile n A)
    (hC : IsBoundedDecreasingDigitProfile n C) (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (testUpperProfiles hSupportedConeStructure ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, IsBoundedDecreasingDigitProfile n (testUpperProfiles j)) (hHeckeValueNeZero : ∀ j, IsBoundedDecreasingDigitProfile n (hSupportedConeStructure j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ openDigitInterval p, (ρ j m μ : ℝ) ≤ μ)
    (hTestGapDominatesExtraWeight : ∀ j m, ∀ μ ∈ openDigitInterval p, C m μ < A m μ → hSupportedConeStructure j m μ + ρ j m μ ≤ testUpperProfiles j m μ)
    (hProjectionPreserves : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ openDigitInterval p, ρ j m μ ≤ t ∧ t ≤ testUpperProfiles j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ openDigitInterval p, hSupportedConeStructure j m μ ≤ testUpperProfiles j m μ ∧ testUpperProfiles j (m + 1) μ ≤ hSupportedConeStructure j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : IsFineDigitPartition p δ' (partitionTestFunctions p n A C ρ) U) :
    ∀ s : OnePoint (PrimeFieldClosure p), IsFixedOverVariable (commonRefinement E₁ E₂) ((partitionedStepFourierKernel S n N' U A C E₁ E₂).evaluationFiber s) :=
  let ⟨meas, disj, cov, _⟩ := hU
  let ⟨hp, hi, hg⟩ := fine_partition_pos_subset_gap_zero hU
  (assembled_cell_kernel_properties S hW hN' hE meas disj hi _ hg $
    residual_lower_profile_bounded_decreasing hC meas disj hp cov hAC).2.1

/-- The partitioned kernel pairs nonnegatively with the constant lift of any filtration meeting the specified support condition. -/
theorem partitioned_kernel_lift_pairing_nonneg (hW : HasExplicitDigitIntervalCriteria) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : IsBoundedDecreasingDigitProfile n A)
    (hC : IsBoundedDecreasingDigitProfile n C) (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (testUpperProfiles hSupportedConeStructure ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, IsBoundedDecreasingDigitProfile n (testUpperProfiles j)) (hHeckeValueNeZero : ∀ j, IsBoundedDecreasingDigitProfile n (hSupportedConeStructure j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ openDigitInterval p, (ρ j m μ : ℝ) ≤ μ)
    (hTestGapDominatesExtraWeight : ∀ j m, ∀ μ ∈ openDigitInterval p, C m μ < A m μ → hSupportedConeStructure j m μ + ρ j m μ ≤ testUpperProfiles j m μ)
    (hProjectionPreserves : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ openDigitInterval p, ρ j m μ ≤ t ∧ t ≤ testUpperProfiles j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ openDigitInterval p, hSupportedConeStructure j m μ ≤ testUpperProfiles j m μ ∧ testUpperProfiles j (m + 1) μ ≤ hSupportedConeStructure j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : IsFineDigitPartition p δ' (partitionTestFunctions p n A C ρ) U) :
    ∀ u : W.M.F, IsFixedOverFiniteDigits u → 0 ≤ conePairing (constantLift _ u) (partitionedStepFourierKernel S n N' U A C E₁ E₂) := by
  intro u hu
  rcases hU with ⟨meas, disj, cov, -⟩
  have hi := iUnion_subset_iff.1 cov.le
  unfold partitionedStepFourierKernel cellStepFourierAssembly
  grw [← pairing_sum_le_pairing_box, ← pairing_finset_box_fold, inner_const_filtration_eq]
  have residual := residual_lower_profile_bounded_decreasing hC meas disj
    (fun i _ h ↦ digit_parameter_pos_of_mem $ hi i h) cov hAC
  apply add_nonneg
  apply sum_nonneg
  simp [cone_pairing_smul_right]
  intros
  grw [← mean_step_pairing_le_kernel_pairing]
  all_goals try solve_by_elim
  repeat refine' mul_nonneg (by positivity) _
  apply sum_nonneg
  intros
  -- Both the residual term and the cell terms reduce to pairs of assembled filtrations.
  all_goals
    unfold projectiveDigitPair indexedStep
    grw [← pairing_sum_le_pairing_box, cone_pairing_comm u, cone_pairing_comm u]
    refine' add_nonneg
      (assembled_pairing_nonneg S _ (projective_pair_uniform_and_equivalent hE _).1.joint_uniform_fst hu) $
      assembled_pairing_nonneg S _ (projective_pair_uniform_and_equivalent hE _).1.snd hu
  all_goals solve_by_elim [ProjectiveAssemblyLinearity.is_bounded_decreasing_prefix_profile, le_of_lt]

theorem finset_box_defect_le_sum {K} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M} {κ} t
    (ξ : κ → CompletedFamilyFiltration Λ M) : (finsetBoxFold t ξ).extendedFiltrationDegree ≤ ∑ i ∈ t, (ξ i).extendedFiltrationDegree := by
  rw [finsetBoxFold, ← sum_map_toList]
  induction t.toList
  · erw [← zero_smul_cone_point 0, extended_filtration_degree_smul]
    simp
  · simp
    grw [extended_degree_box_le_add]
    gcongr

/-- The defect of the partitioned kernel is bounded by the integrated digit gap weighted by the digit parameter. -/
theorem partitioned_kernel_defect_le_gap (hW : HasExplicitDigitIntervalCriteria) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : IsBoundedDecreasingDigitProfile n A)
    (hC : IsBoundedDecreasingDigitProfile n C) (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (testUpperProfiles hSupportedConeStructure ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, IsBoundedDecreasingDigitProfile n (testUpperProfiles j)) (hHeckeValueNeZero : ∀ j, IsBoundedDecreasingDigitProfile n (hSupportedConeStructure j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ openDigitInterval p, (ρ j m μ : ℝ) ≤ μ)
    (hTestGapDominatesExtraWeight : ∀ j m, ∀ μ ∈ openDigitInterval p, C m μ < A m μ → hSupportedConeStructure j m μ + ρ j m μ ≤ testUpperProfiles j m μ)
    (hProjectionPreserves : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ openDigitInterval p, ρ j m μ ≤ t ∧ t ≤ testUpperProfiles j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ openDigitInterval p, hSupportedConeStructure j m μ ≤ testUpperProfiles j m μ ∧ testUpperProfiles j (m + 1) μ ≤ hSupportedConeStructure j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : IsFineDigitPartition p δ' (partitionTestFunctions p n A C ρ) U) :
    (partitionedStepFourierKernel S n N' U A C E₁ E₂).degreeDefect ≤ ∑ m ∈ Finset.range n, ∫ μ in openDigitInterval p, ((A m μ : ℝ) - C m μ) * μ ∂logDigitMeasure p := by
  rcases hU with ⟨meas, disj, cov, -⟩
  have hi := iUnion_subset_iff.1 cov.le
  refine' le_trans (toReal_mono _ $ le_trans (extended_degree_box_le_add ..) $
    add_le_add_left (finset_box_defect_le_sum ..) _) _
  all_goals simp only [extended_degree_const_filtration, add_zero, sum_ne_top]
  swap
  rw [toReal_sum, sum_product]
  -- The same finiteness bound justifies monotonicity and distribution of toReal.
  all_goals try
    simp
    intros
    apply HasFiniteFiltrationDegree.smul
    apply normalized_step_kernel_finite
    all_goals apply_assumption
  gcongr with m hm
  simp at hm
  rcases hA with ⟨ma, ⟨B, hB⟩, -⟩
  cases hC
  -- Compare the summands with the gap integral on each cell.
  rw [← cov, integral_iUnion_fintype meas disj]
  gcongr with i
  rw [extended_filtration_degree_smul, toReal_mul, ← CompletedFamilyFiltration.degreeDefect]
  grw [normalized_step_kernel_defect_le,
    mul_le_of_le_one_left (digit_weight_pairing_nonneg ..) (sub_le_self _ $ by positivity)]
  all_goals try solve_by_elim
  simp_rw [digitWeightPairing, restrictedIdentityWeight, NNReal.coe_indicator,
    ← indicator_mul, integral_indicator (meas i), ← integral_const_mul]
  apply setIntegral_mono_of_nonneg
  · intros; positivity
  -- The comparison and both integrability goals use the same pointwise gap.
  all_goals
    try
      try intro i
      refine' Integrable.of_bound (by fun_prop) (B * p) $ ae_restrict_of_forall_mem (meas i) _
    intro x hx
    have h := hi i hx
    have h0 := digit_parameter_pos_of_mem h
    rw [← NNReal.coe_sub (hAC m x h).1]
  · erw [← mul_assoc, ← NNReal.coe_mul, coe_toNNReal _ h0.le]
    gcongr
    exact cell_gap_infimum_mul_le_gap hm hx h0
  all_goals
    simp [abs_of_pos h0]
    grw [tsub_le_self, hB, h.2]

end ShuktaAnalysis.Cone.PartitionedFourierApproximation
open MeasureTheory
open scoped NNReal
namespace ShuktaAnalysis.Cone.PartitionedFourierApproximation
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J]

/-- A sufficiently fine partition yields a lower bound for the kernel pairing with every adapted lifted assembly, with loss proportional to the test profile norms. -/
theorem partitioned_kernel_lift_pairing_lower (hW : HasExplicitDigitIntervalCriteria) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : IsBoundedDecreasingDigitProfile n A)
    (hC : IsBoundedDecreasingDigitProfile n C) (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (testUpperProfiles hSupportedConeStructure ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, IsBoundedDecreasingDigitProfile n (testUpperProfiles j)) (hHeckeValueNeZero : ∀ j, IsBoundedDecreasingDigitProfile n (hSupportedConeStructure j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ openDigitInterval p, (ρ j m μ : ℝ) ≤ μ)
    (hTestGapDominatesExtraWeight : ∀ j m, ∀ μ ∈ openDigitInterval p, C m μ < A m μ → hSupportedConeStructure j m μ + ρ j m μ ≤ testUpperProfiles j m μ)
    (hProjectionPreserves : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ openDigitInterval p, ρ j m μ ≤ t ∧ t ≤ testUpperProfiles j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ openDigitInterval p, hSupportedConeStructure j m μ ≤ testUpperProfiles j m μ ∧ testUpperProfiles j (m + 1) μ ≤ hSupportedConeStructure j m μ) {δ : ℝ} (hδ : 0 < δ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), IsFineDigitPartition p δ' (partitionTestFunctions p n A C ρ) U →
      ∀ (a c : ℕ → ℝ → ℝ≥0), IsBoundedDecreasingDigitProfile n a → IsBoundedDecreasingDigitProfile n c → ∀ (v : OnePoint (ZMod p)) (L L' : DigitSampleSpace → ZMod (p ^ n)),
        IsProjectiveAdaptedBasis E₁ E₂ v L L' →
        limitTowerPairing p n (a + c) C + ∑ m ∈ Finset.range n, digitWeightPairing p (restrictToDigitInterval p (a m ⊓ c m)) (restrictToDigitInterval p (A m - C m)) -
            δ * (√(limitTowerPairing p n a a) + √(limitTowerPairing p n c c)) ≤
          conePairing (CompletedFamilyFiltration.constantLift _ (assemblePrimePowerDigitFiltration S n a L ⊞₂ assemblePrimePowerDigitFiltration S n c L')) (partitionedStepFourierKernel S n N' U A C E₁ E₂) := open ProjectiveProfileDecomposition ProfileStepRemoval FractionalStepPairings DigitProfilePairing FlatWindowPairing in by
  classical
  let restrict := restrictToDigitInterval p
  let pair := digitWeightPairing p
  let intervalWeight := restrictedIdentityWeight (openDigitInterval p)
  let weightEnergy := pair intervalWeight intervalWeight
  let s := √(n * weightEnergy)
  refine ⟨δ / (s + 1), by positivity, ?_⟩
  intro d hd hle ι _ U hU a c ha hc v L L' hF
  obtain ⟨hp, hUI, -⟩ := fine_partition_pos_subset_gap_zero (A := A) (C := C) (n := n) hU
  obtain ⟨hM, hdis, hcover, -, hosc⟩ := hU
  let digits := Finset.range n
  let digitCells := digits ×ˢ (Finset.univ : Finset ι)
  let γ := cellGapInfimum n U A C
  let cellWeight i := restrictedIdentityWeight (U i)
  let cellGap m := ∑ i, γ m i • cellWeight i
  let overlap m := restrict (a m ⊓ c m)
  let b m := restrict (a m)
  let gap m := restrict (A m - C m)
  let combined j := restrict ((a + c) j)
  let step (q : ℕ × ι) := buildLocalModel q.1 (cellWeight q.2)
  let residual := residualLowerDigitProfile n U A C
  have hStep i {j} (hj : j ≤ n) := set_step_profile_of_explicit_interval hW (hM i) (hUI i) hj
  have hr := residual_lower_profile_bounded_decreasing hC hM hdis hp hcover hAC
  have hw (i : ι) : IsDigitWeight p (cellWeight i) := IsDigitWeight.identityHom.nonneg_memLp_indicator (hM i)
  have hf m : IsDigitWeight p (overlap m) := (is_small_bias_restrict_of_bounded ((ha.1 m).inf (hc.1 m))
    (ha.2.1.imp fun _ h x ↦ inf_le_left.trans (h m x))).1
  calc
    _ ≤ limitTowerPairing p n (a + c) C + ∑ m ∈ digits, pair (overlap m) (cellGap m) := by
      let G m := pair (b m) (b m)
      have hu : IsDigitWeight p intervalWeight := IsDigitWeight.identityHom.nonneg_memLp_indicator measurableSet_Ioo
      have hMeasure := ProjectorDecomposition.log_measure_compl_interval (p := p)
      have h := Finset.sum_le_sum (s := digits) fun m hm ↦ show pair (overlap m) (gap m) ≤ pair (overlap m) (cellGap m) + d * (√(G m) * √weightEnergy) by
        have hb : IsDigitWeight p (b m) := (is_small_bias_of_profile_slice ha m).1
        have hfg := integrable_mul_of_flat_rep (hf m)
          (is_digit_weight_finset_sum Finset.univ _ fun i _ ↦ (hw i).smul (γ m i))
        have hbu := (integrable_mul_of_flat_rep hb hu).const_mul d
        calc
          _ ≤ pair (overlap m) (cellGap m) + d * pair (b m) intervalWeight := by
            unfold pair digitWeightPairing
            rw [← integral_const_mul, ← integral_add hfg hbu]
            refine integral_mono (integrable_mul_of_flat_rep (hf m)
              (digit_weight_restrict_profile_sub hA hC m).1) (hfg.add hbu) fun x ↦ ?_
            by_cases hx : x ∈ openDigitInterval p
            · have hm := Finset.mem_range.1 hm
              obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcover ▸ hx : x ∈ ⋃ i, U i)
              have hx0 := hp i x hi
              have hinf : ((A m x - C m x : ℝ≥0) : ℝ) / x - d ≤ (γ m i : ℝ) := by
                have : Nonempty (U i) := ⟨⟨x, hi⟩⟩
                simp only [γ, cellGapInfimum, hm, ↓reduceIte, NNReal.coe_iInf]
                refine le_ciInf fun y ↦ ?_
                rw [NNReal.coe_div, Real.coe_toNNReal _ (hp i y y.2).le]
                have h := (abs_le.1 (hosc (.inl ⟨m, hm⟩) i x hi y y.2)).2
                simp only [partitionTestFunctions, Sum.elim_inl, Set.indicator_of_mem hx, Set.indicator_of_mem (hUI i y.2),
                  ← NNReal.coe_sub (hAC m x hx).1, ← NNReal.coe_sub (hAC m y (hUI i y.2)).1] at h
                linarith only [h]
              have he := mul_le_mul_of_nonneg_right hinf hx0.le
              rw [sub_mul, div_mul_cancel₀ _ hx0.ne'] at he
              have hg : (∑ j, γ m j • cellWeight j) x = γ m i * x.toNNReal := by
                rw [← cell_weighted_profile_apply_of_mem hdis γ m hi]
                simp [cellWeight, cellWeightedDigitProfile, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              simp only [hg, overlap, b, gap, restrict, intervalWeight, restrictToDigitInterval, restrictedIdentityWeight,
                Set.indicator_of_mem hx, NNReal.coe_mul, Real.coe_toNNReal _ hx0.le, Pi.sub_apply]
              linarith [mul_le_mul_of_nonneg_left he (NNReal.coe_nonneg ((a m ⊓ c m) x)),
                mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (show (a m ⊓ c m) x ≤ a m x from inf_le_left))
                  (mul_nonneg hd.le hx0.le)]
            · simp [overlap, b, restrict, restrictToDigitInterval, hx]
          _ ≤ _ := by
            gcongr
            simpa only [pair, G, weightEnergy, digitWeightPairing, Real.rpow_two, ← Real.sqrt_eq_rpow, _root_.sq] using
              integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
                (.of_forall fun _ ↦ NNReal.coe_nonneg _) (.of_forall fun _ ↦ NNReal.coe_nonneg _)
                (by simpa using hb.profile_value_bound hMeasure) (by simpa using hu.profile_value_bound hMeasure)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
      have hc := Real.sum_sqrt_mul_sqrt_le digits (f := G) (g := fun _ ↦ weightEnergy)
        (fun _ ↦ integral_nonneg fun _ ↦ by positivity) (fun _ ↦ integral_nonneg fun _ ↦ by positivity)
      simp only [digits, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hc
      change _ ≤ √(limitTowerPairing p n a a) * s at hc
      rw [le_div_iff₀ (by positivity)] at hle
      have hds : d * s ≤ δ := by linarith
      change _ + ∑ m ∈ digits, pair (overlap m) (gap m) - _ ≤ _
      linarith [mul_le_mul_of_nonneg_left hc hd.le,
        mul_le_mul_of_nonneg_right hds (Real.sqrt_nonneg (limitTowerPairing p n a a)),
        mul_nonneg hδ.le (Real.sqrt_nonneg (limitTowerPairing p n c c))]
    _ = ∑ q ∈ digitCells, (γ q.1 q.2 : ℝ) * (limitTowerPairing p n (a + c) (step q) + pair (overlap q.1) (cellWeight q.2)) +
        limitTowerPairing p n (a + c) residual := by
      have hlin j : pair (combined j) (restrict (C j)) =
          ∑ q ∈ digitCells, (γ q.1 q.2 : ℝ) * pair (combined j) (restrict (step q j)) + pair (combined j) (restrict (residual j)) := by
        have he : restrict (C j) = (∑ q ∈ digitCells, γ q.1 q.2 • restrict (step q j)) + restrict (residual j) := by
          funext x
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hx : x ∈ openDigitInterval p
          · simp only [restrict, digitCells, restrictToDigitInterval, Set.indicator_of_mem hx]
            rw [← residual_profile_add_tail_eq_lower (n := n) hdis hp hcover hAC j x, profileWithDigitWeightTail, add_comm]
            simp [Finset.sum_filter, Finset.sum_product, step, buildLocalModel, ite_apply, mul_ite,
              cellWeightedDigitProfile, cellWeight, γ, digits, residual]
          · simp [restrict, restrictToDigitInterval, hx]
        have hB (q : ℕ × ι) (hq : q ∈ digitCells) : IsDigitWeight p (restrict (step q j)) :=
          (is_small_bias_of_profile_slice (hStep q.2 (Finset.mem_range.1 (Finset.mem_product.1 hq).1).le) j).1
        have hF' : IsDigitWeight p (combined j) := by
          simpa [combined, restrict, restrict_digit_interval_add] using
            ((is_small_bias_of_profile_slice (p := p) ha j).1).add (is_small_bias_of_profile_slice hc j).1
        unfold pair
        rw [he, digit_weight_pairing_add_right ?_ (is_small_bias_of_profile_slice hr j).1 hF',
          digitWeightPairing_sum_smul _ _ _ (fun q hq ↦ hB q hq) hF']
        exact is_digit_weight_finset_sum _ _ fun q hq ↦ (hB q hq).smul _
      have hg m := digitWeightPairing_sum_smul Finset.univ (γ m) cellWeight (fun i _ ↦ hw i) (hf m)
      dsimp only [pair, combined, restrict] at hlin
      simp only [limitTowerPairing, pair, hlin, cellGap, hg, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := digitCells)]
      simp only [digitCells, Finset.sum_product]
      ring
    _ ≤ _ := by
      unfold partitionedStepFourierKernel cellStepFourierAssembly
      refine (add_le_add ((Finset.sum_le_sum ?_).trans (pairing_finset_box_fold _ _ _)) ?_).trans
        (pairing_sum_le_pairing_box _ _ _)
      · intro q hq
        rw [cone_pairing_smul_right]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        let m := q.1
        let i := q.2
        have hm : m < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
        let e := step q
        let z := buildLocalModel (m + 1) (cellWeight i)
        have hint j x (_ : x ∈ openDigitInterval p) : e j x ≤ z j x ∧ z (j + 1) x ≤ e j x := by
          constructor <;> dsimp [e, step, z, i, m, buildLocalModel] <;> split_ifs <;> first | omega | simp
        have hgap j : z j - e j = if j = m then cellWeight i else 0 := by
          dsimp [e, step, z, i, m, buildLocalModel]
          split_ifs <;> first | omega | simp
        apply le_trans _ (mean_step_pairing_le_kernel_pairing S hW (hM i) (hUI i) hm hN' hE _)
        have h := Finset.sum_le_sum (s := N') fun y _ ↦
          profile_overlap_le_adapted_pairing S (b := z) (e := e) ha hc
            (hStep i hm) (hStep i hm.le) hint hE hF y
        rw [inv_mul_eq_div, le_div_iff₀ (Nat.cast_pos.2 (by omega)), mul_comm]
        simpa [hgap, apply_ite, hm, cellWeight, mul_add, Finset.sum_const, nsmul_eq_mul, restrict_set_digit_weight_of_subset (hUI i),
          restrict_digit_interval_zero, digit_weight_pairing_right_zero] using h
      · rw [CompletedFamilyFiltration.inner_const_filtration_eq]
        simpa [digitWeightPairing, restrictToDigitInterval] using
          profile_overlap_le_adapted_pairing S ha hc hr hr (fun m x _ ↦ ⟨le_rfl, hr.2.2.1 m x⟩) hE hF ((0 : ZMod p) : OnePoint (ZMod p))

end ShuktaAnalysis.Cone.PartitionedFourierApproximation
end
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone.PartitionedFourierApproximation
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

open ConstantProfileExtraction ProfileStepRemoval IsLocallyUniform in
/-- A constant removable from the upper profile gives an explicit correction to the off-node slope bound from the successive step valuations. -/
theorem off_node_slope_ge_const_gap_valuation (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {lo hi : ℝ} (hlo : 0 < lo)
    (hSetContainedInBand : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    {v : OnePoint (ZMod p)} (statusFlagWeight : v ∉ N) {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) {r : ℝ≥0}
    (hr : (r : ℝ) ≤ hi) (hra : ∀ μ ∈ openDigitInterval p, r ≤ a (n - 1) μ) (hCardMulLoEq : ∀ μ ∈ U, c m μ + r ≤ a m μ) :
    limitTowerPairing p n (a + c) (buildLocalModel m (restrictedIdentityWeight U)) + digitWeightPairing p (restrictToDigitInterval p (c m)) (restrictedIdentityWeight U) +
        r * digitWeightMass p (restrictedIdentityWeight U) * (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (assemblePrimePowerDigitFiltration S n a L ⊞₂ assemblePrimePowerDigitFiltration S n c L') (normalizedStepFourierKernel S n N U m E₁ E₂) := by
  classical
  have hJointUniform := IsProjectiveAdaptedBasis.joint_uniform_of_independent_vectors hE hF
  have hL := joint_uniform_fst hJointUniform
  have hL' := snd hJointUniform
  have hi := indep_generated_of_disjoint_supports hJointUniform
  have hβ := constant_step_bounded_decreasing n r
  have ha' := sub_constant_step_bounded_decreasing ha r
  have hb := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ openDigitInterval p, buildLocalModel m (restrictedIdentityWeight U) i μ ≤ buildLocalModel (m + 1) (restrictedIdentityWeight U) i μ ∧
      buildLocalModel (m + 1) (restrictedIdentityWeight U) (i + 1) μ ≤ buildLocalModel m (restrictedIdentityWeight U) i μ := by
    intro i μ _
    simp only [buildLocalModel]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have hA : assemblePrimePowerDigitFiltration S n a L = assemblePrimePowerDigitFiltration S n (buildLocalModel n (fun _ : ℝ ↦ r)) L ⊞₂ assemblePrimePowerDigitFiltration S n (subConstantDigitStep n r a) L := by
    rw [← assemble_prime_power_add S hβ ha' hL]
    exact congrFun (assemble_digit_filtration_congr_on S fun i μ hμ ↦ profile_eq_const_step_add_residual ha hra i μ hμ) L
  have hNormNonneg : IsBoundedDecreasingDigitProfile n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ ↦ measurable_const, ⟨0, fun _ _ ↦ le_rfl⟩, fun _ _ ↦ le_rfl, fun _ _ ↦ rfl⟩
  have fx := (S.small_bias_cone_is_flat hL).2 _ (prime_power_assembly_mem_cone S hβ (E := L))
  have fx' := (S.small_bias_cone_is_flat hL).2 _ (prime_power_assembly_mem_cone S ha' (E := L))
  have hFirstBasisFiltrationProperties := (S.small_bias_cone_is_flat hL).2 _ (prime_power_assembly_mem_cone S ha (E := L))
  have hLeftFiltrationGenerated := (S.small_bias_cone_is_flat hL').2 _ (prime_power_assembly_mem_cone S hNormNonneg (E := L'))
  have hFixedLeftBox := (S.small_bias_cone_is_flat hL').2 _ (prime_power_assembly_mem_cone S hc (E := L'))
  rw [hA] at hFirstBasisFiltrationProperties
  have hIndependentBoxRearrange := (box_product_identities_of_indep hi fx.1 fx'.1 hFirstBasisFiltrationProperties.1 fx.2 fx'.2 hLeftFiltrationGenerated.2 hFixedLeftBox.2).2.2
  rw [assemble_prime_power_zero_profile S hL', box_zero_right, box_zero_left] at hIndependentBoxRearrange
  have hsplit : assemblePrimePowerDigitFiltration S n a L ⊞₂ assemblePrimePowerDigitFiltration S n c L' = assemblePrimePowerDigitFiltration S n (buildLocalModel n (fun _ : ℝ ↦ r)) L ⊞₂
      (assemblePrimePowerDigitFiltration S n (subConstantDigitStep n r a) L ⊞₂ assemblePrimePowerDigitFiltration S n c L') := by
    rw [hA, hIndependentBoxRearrange]
  have hConvolutionClosed := CompletedFamilyFiltration.slope_pairing_add_le_box (ξ := normalizedStepFourierKernel S n N U m E₁ E₂) (s := primePointEmbedding (K := PrimeFieldClosure p) p v)
    (z := assemblePrimePowerDigitFiltration S n (buildLocalModel n (fun _ : ℝ ↦ r)) L) (z' := assemblePrimePowerDigitFiltration S n (subConstantDigitStep n r a) L ⊞₂ assemblePrimePowerDigitFiltration S n c L')
  have hProfileOrStepWitness := slope_ge_band_weight_lower_bound S hW hU hUI hlo hSetContainedInBand hm hk hE statusFlagWeight hF (r := fun _ : ℝ ↦ r) measurable_const
    ⟨r, fun _ ↦ le_rfl⟩ (t := r) hr (fun _ _ ↦ le_rfl)
  have hgen := mean_step_pairing_le_kernel_pairing S hW hU hUI hm hk hE (assemblePrimePowerDigitFiltration S n (subConstantDigitStep n r a) L ⊞₂ assemblePrimePowerDigitFiltration S n c L')
  have hPositiveNormOrScale : 0 < N.card := by omega
  have hScalarNeZero : (0 : ℝ) < N.card := by exact_mod_cast hPositiveNormOrScale
  have hsum : (N.card : ℝ) * (limitTowerPairing p n (subConstantDigitStep n r a + c) (buildLocalModel m (restrictedIdentityWeight U)) +
      ∑ i ∈ Finset.range n, digitWeightPairing p (restrictToDigitInterval p (subConstantDigitStep n r a i ⊓ c i))
        (restrictToDigitInterval p (buildLocalModel (m + 1) (restrictedIdentityWeight U) i - buildLocalModel m (restrictedIdentityWeight U) i))) ≤
      ∑ w ∈ N, conePairing (assemblePrimePowerDigitFiltration S n (subConstantDigitStep n r a) L ⊞₂ assemblePrimePowerDigitFiltration S n c L')
        (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ w) := by
    have h := Finset.card_nsmul_le_sum N (fun w ↦ conePairing (assemblePrimePowerDigitFiltration S n (subConstantDigitStep n r a) L ⊞₂ assemblePrimePowerDigitFiltration S n c L')
        (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ w)) _
      (fun w _ ↦ profile_overlap_le_adapted_pairing S ha' hc hb he hint hE hF w)
    rw [nsmul_eq_mul] at h
    exact h
  have hGeneratedFamilyBound := mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hScalarNeZero).le
  rw [← mul_assoc, inv_mul_cancel₀ hScalarNeZero.ne', one_mul] at hGeneratedFamilyBound
  have hShiftNonnegative := profile_valuation_eq_after_const_split hW hU hUI ha hc hm hra hCardMulLoEq
  rw [hsplit]
  linarith [hConvolutionClosed, hProfileOrStepWitness, hgen, hGeneratedFamilyBound, hShiftNonnegative]


/-- An interleaved profile gap improves the off-node slope pairing lower bound beyond the adjacent-step valuation by an explicit gap contribution. -/
theorem off_node_slope_ge_step_gap_valuation (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {lo hi : ℝ} (hlo : 0 < lo)
    (hSetContainedInBand : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    {v : OnePoint (ZMod p)} (statusFlagWeight : v ∉ N) {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c)
    (hac : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {θ} (hθ : θ ≤ 1)
    (hScaledDigitWeightLeGap : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    limitTowerPairing p n (a + c) (buildLocalModel m (restrictedIdentityWeight U)) + digitWeightPairing p (restrictToDigitInterval p (c m)) (restrictedIdentityWeight U) +
        θ * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) * (1 - (2 * n + 2) * (N.card : ℝ)⁻¹) ≤
      CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (assemblePrimePowerDigitFiltration S n a L ⊞₂ assemblePrimePowerDigitFiltration S n c L') (normalizedStepFourierKernel S n N U m E₁ E₂) := by
  rw [ConstantProfileExtraction.profile_pairing_adjacent_steps_eq hW hU hUI ha hc hm]
  exact off_node_slope_ge_profile_gap_bound S hW hU hUI hlo hSetContainedInBand hm hk hE statusFlagWeight hF ha hc hac hθ hScaledDigitWeightLeGap


end ShuktaAnalysis.Cone.PartitionedFourierApproximation
end
end
end
