module

public import Shukta.DigitFiltration.PrimePowerShearEdges
public import Shukta.DigitFiltration.DigitWindowTowerLimits
public import Shukta.DigitFiltration.EquivariantProjectiveGeometry
public import Shukta.DigitFiltration.ShearedFourierStepKernels
public import Shukta.DigitFiltration.QuarticDigitBoxEstimates
public import Shukta.DigitFiltration.FractionalProjectiveSteps

/-! Approximates sheared Fourier kernels by finite digit partitions, decomposes profiles into weighted steps and residual gaps, and proves pairing and derivative bounds with explicit errors. -/

section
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
  finsetBoxFold (range n ×ˢ univ) (fun q ↦ γ q.1 q.2 • normalizedStepFourierKernel S n N' (U q.2) q.1 E₁ E₂) ⊞₂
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
  have he : ε ≤ 1 := by bound
  have hn : (N'.card : ℝ) ≠ 0 := by positivity
  have hle (u : ι) j i μ (_ : μ ∈ openDigitInterval p) :
      buildLocalModel j (restrictedIdentityWeight (U u)) i μ ≤ buildLocalModel (j + 1) (restrictedIdentityWeight (U u)) i μ := by
    unfold buildLocalModel
    bound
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
      simp [hξ, normalizedStepFourierKernel, primePointComplexFourierKernel, embedding_filtration_smul, ← projective_support_hom]
      exact congrArg (fun x ↦ _ • _ • complexPlaceFourierKernel p _ x)
        (funext fun _ ↦ fixed_projective_profile_assembly S (hp q.2 (hm q hq)) (hp q.2 (hm q hq).le) hE _ g hg)
    · refine completed_filtration_ext_eval _ _ fun v ↦ ?_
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
      simp [hξ, η, cone_pairing_smul_smul]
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
        split_ifs <;> first | omega | (push_cast [NNReal.coe_sub he]
                                       field_simp
                                       ring)
      )).trans (finset_box_fold_congr_on heval)
    have hconst : c.evaluationFiber v = projectiveDigitPair S n φ φ E₁ E₂ s := by
      simp [c, eval_const_filtration, projective_digit_pair_diag_eq_zero_index S hφ hE]
    rw [eval_box_of_inner_le, hbox, hconst, box_sum_projective_assemblies_eq S hE s t _ _ _ ha hb,
        ← projective_digit_pair_add S (bounded_decreasing_profile_finset_sum t fun q hq ↦ bounded_decreasing_smul_profile (ha q hq) _) hφ
          (bounded_decreasing_profile_finset_sum t fun q hq ↦ bounded_decreasing_smul_profile (hb q hq) _) hφ hE s]
    · have hs d : (∑ q ∈ t, γ q.1 q.2 • split d q) + φ =
          fun j μ ↦ profileWithDigitWeightTail n U γ φ j μ + d * cellWeightedDigitProfile U γ j μ := by
        funext j μ
        simp only [t, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_product, split, lowerSplitDigitProfile, ite_apply, Pi.zero_apply, mul_ite, mul_zero, mul_left_comm (γ _ _), sum_ite_irrel, ← mul_sum, sum_const_zero, profileWithDigitWeightTail]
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
      simp [hξ, η, cone_pairing_smul_right]
      gcongr
      grw [← mean_step_pairing_le_kernel_pairing S hW (hMeasurableCells q.2) (hUI q.2) (hm q hq) hk hE]
      apply le_of_eq
      have hsum w := pairing_projective_digit_pair_same S hφ (hp q.2 (hm q hq)) hφ (hp q.2 (hm q hq).le) (fun _ _ _ ↦ le_rfl) (hle q.2 q.1) hE w
      simp [projective_digit_pair_diag_eq_zero_index S hφ hE] at hsum
      simp only [hsum, sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn,
        pairing_projective_digit_pair_same S hφ (ha q hq) hφ (hb q hq) (fun _ _ _ ↦ le_rfl) (hba q) hE s]
      simp only [a, b, split, lower_split_profile_eq_smul_set_weight, step_profile_eq_cutoff_smul, profile_pairing_scaled_weight_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> first | omega | (push_cast [NNReal.coe_sub he]
                                     ring)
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

/-- Pairing a restricted truncated difference and adding back the scaled subtrahend pairing recovers the original restricted pairing under pointwise domination. -/
private theorem digit_pairing_tsub_add_scaled_eq {f x y : ℝ → ℝ≥0} θ (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hx : Measurable x) (hxb : ∃ B : ℝ≥0, ∀ μ, x μ ≤ B) (hy : Measurable y) (hyb : ∃ B : ℝ≥0, ∀ μ, y μ ≤ B)
    (hle : ∀ μ, θ * x μ ≤ f μ) :
    digitWeightPairing p (restrictToDigitInterval p (f - θ • x)) (restrictToDigitInterval p y) + θ * digitWeightPairing p (restrictToDigitInterval p x) (restrictToDigitInterval p y) =
      digitWeightPairing p (restrictToDigitInterval p f) (restrictToDigitInterval p y) := by
  have hd := hf.sub (hx.const_smul θ)
  have alphabet_auxiliary_instance := integrable_mul_of_flat_rep (p := p) (is_small_bias_restrict_of_bounded (p := p) hx hxb).1 (is_small_bias_restrict_of_bounded (p := p) hy hyb).1
  unfold digitWeightPairing
  rw [← integral_const_mul, ← integral_add (integrable_mul_of_flat_rep (p := p) (is_small_bias_restrict_of_bounded (p := p) hd (by
    obtain ⟨B, hB⟩ := hfb
    exact ⟨B, fun μ ↦ tsub_le_self.trans (hB μ)⟩)).1 (is_small_bias_restrict_of_bounded (p := p) hy hyb).1) (alphabet_auxiliary_instance.const_mul _)]
  congr 1
  funext μ
  by_cases hμ : μ ∈ openDigitInterval p
  · simp [restrictToDigitInterval, Set.indicator_of_mem hμ, Pi.sub_apply, smul_eq_mul]
    rw [NNReal.coe_sub (hle μ)]
    push_cast
    ring
  · simp [restrictToDigitInterval, Set.indicator_of_notMem hμ]

open Set in
private theorem pairing_unit_indicator_eq_set_moment {U} (hUI : U ⊆ openDigitInterval p) :
    digitWeightPairing p (restrictToDigitInterval p (U.indicator 1)) (restrictToDigitInterval p (restrictedIdentityWeight U)) = digitWeightMass p (restrictedIdentityWeight U) := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ ↦ ?_)
  by_cases hμ : μ ∈ U
  · simp [restrictToDigitInterval, indicator_of_mem (hUI hμ), indicator_of_mem hμ]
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
  have hgm : Measurable (restrictedIdentityWeight U) := measurable_real_toNNReal.indicator hU
  have hgb : ∃ B : ℝ≥0, ∀ μ, restrictedIdentityWeight U μ ≤ B := ⟨hi.toNNReal, fun μ ↦ by
    by_cases hμ : μ ∈ U
    · simp [restrictedIdentityWeight, indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (hSetContainedInBand hμ).2
    simp_all [restrictedIdentityWeight]⟩
  have hUnitIndicatorMeasurable : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := by fun_prop
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ ↦ by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have hle : ∀ μ, t * U.indicator (1 : ℝ → ℝ≥0) μ ≤ r μ := fun μ ↦ by
    by_cases hμ : μ ∈ U
    · simp_all
    simp_all
  set d : ℝ → ℝ≥0 := r - t • U.indicator 1 with differenceWeightDef
  have hdm : Measurable d := by fun_prop
  have hx := bounded_decreasing_full_depth_step (n := n) hUnitIndicatorMeasurable h1b
  have hxt : IsBoundedDecreasingDigitProfile n (t • buildLocalModel n (U.indicator (1 : ℝ → ℝ≥0))) := by
    obtain ⟨hm', ⟨B, hB⟩, hd', hz⟩ := hx
    refine ⟨fun i ↦ (hm' i).const_smul t, ⟨t * B, fun i μ ↦ ?_⟩, fun i μ ↦ ?_, fun i hi ↦ ?_⟩
    · exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
    · exact mul_le_mul_of_nonneg_left (hd' i μ) zero_le
    simp_all
  have hd := bounded_decreasing_full_depth_step (n := n) hdm (by
    obtain ⟨B, hB⟩ := hReductionBot
    exact ⟨B, fun μ ↦ tsub_le_self.trans (hB μ)⟩)
  have hsplit : buildLocalModel n r = t • buildLocalModel n (U.indicator 1) + buildLocalModel n d := by
    funext i μ
    simp only [buildLocalModel, Pi.add_apply, Pi.smul_apply]
    aesop
  have hb := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m) (by omega)
  have hFunctionalEquationData : ∀ w, (m : ℝ) * (digitWeightPairing p (restrictToDigitInterval p r) (restrictedIdentityWeight U) - t * digitWeightMass p (restrictedIdentityWeight U)) ≤
      conePairing (assemblePrimePowerDigitFiltration S n (buildLocalModel n d) L)
        (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ w) := by
    intro w
    have h := profile_overlap_le_adapted_pairing S hd zero_profile_bounded_decreasing hb he (by
    intro i μ _
    simp only [buildLocalModel]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega) hE hF w
    rw [assemble_prime_power_zero_profile S hL', box_zero_right, add_zero] at h
    rw [Finset.sum_eq_zero (by
      intro i _
      have h0 : buildLocalModel n d i ⊓ (0 : ℕ → ℝ → ℝ≥0) i = 0 := by
        funext μ
        simp
      rw [h0, restrict_digit_interval_zero, digit_weight_pairing_symm, digit_pairing_right_zero_eq]), add_zero] at h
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
  have hScalarNeZero : (0 : ℝ) < N.card := by exact_mod_cast (by omega)
  have hgen := mean_step_pairing_le_kernel_pairing S hW hU hUI hm hk hE (assemblePrimePowerDigitFiltration S n (buildLocalModel n d) L)
  have hGeneratedFamilyBound : (m : ℝ) * (digitWeightPairing p (restrictToDigitInterval p r) (restrictedIdentityWeight U) - t * digitWeightMass p (restrictedIdentityWeight U)) ≤
      conePairing (constantLift _ (assemblePrimePowerDigitFiltration S n (buildLocalModel n d) L)) ξ := by
    have h2 :=
      mul_le_mul_of_nonneg_left (by
    have h := Finset.card_nsmul_le_sum N (fun w ↦ conePairing (assemblePrimePowerDigitFiltration S n (buildLocalModel n d) L)
        (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ w)) _ (fun w _ ↦ hFunctionalEquationData w)
    simpa [nsmul_eq_mul] using h) (inv_pos.mpr hScalarNeZero).le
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
  have hScalarNeZero : (0 : ℝ) < N.card := by simp_all
  have hε0 := inv_pos.mpr hScalarNeZero
  have idempotent_sub_one_mem_prime_pow : (N.card : ℝ)⁻¹ ≤ 1 := by bound
  have hEnergyOrPenaltyNonneg : 0 ≤ κ := integral_nonneg fun μ ↦ by positivity
  have hsplit := extract_step_from_profile_pair S hW hU hUI hm hk hE hF ha hc hac hθ hScaledDigitWeightLeGap
  have hConvolutionClosed := slope_pairing_add_le_box (ξ := ξ) (s := primePointEmbedding (K := PrimeFieldClosure p) p v) (z := θ • Φ v) (z' := cellGradeComplement)
  have hlip := slope_pairing_sub_le_dist_mul_norm (ξ := ξ) (s := primePointEmbedding (K := PrimeFieldClosure p) p v) (z := θ • u) (z' := θ • Φ v)
  have hFiberCardOrComparison := step_norm_sq_mul_le_off_point_slope S hW hU hUI hm hk hE statusFlagWeight θ hθ
  have hgen := mean_step_pairing_le_kernel_pairing S hW hU hUI hm hk hE cellGradeComplement
  have hNormPreservation := normalized_step_kernel_norm_sq S hW hU hUI hm hk hE
  have hStepDistanceError := dist_split_assembly_le_step_error S hW hU hUI hm hk hE v
  have hdist : dist (θ • u) (θ • Φ v) ≤ θ * (2 * (N.card : ℝ)⁻¹ * √κ) := by
    rw [dist_scale_cone_points]
    nlinarith
  have hsum : (N.card : ℝ) * (G - 2 * θ * m * κ) ≤ ∑ w ∈ N, conePairing cellGradeComplement (Φ w) := by
    have h := Finset.card_nsmul_le_sum N (fun w ↦ conePairing cellGradeComplement (Φ w)) (G - 2 * θ * m * κ)
      (fun w hw ↦ step_removed_pairing_lower_bound S hW hU hUI hm hk hE hF ha hc hac hθ hScaledDigitWeightLeGap (fun h ↦ statusFlagWeight (h ▸ hw)))
    simp_all
  have hGeneratedFamilyBound : G - 2 * θ * m * κ ≤ conePairing (constantLift _ cellGradeComplement) ξ := by
    have :=
      mul_le_mul_of_nonneg_left hsum hε0.le
    rw [← mul_assoc, inv_mul_cancel₀ hScalarNeZero.ne', one_mul] at this
    linarith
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
      bound
    have h3 := sqrt_le_sqrt h2
    rwa [sqrt_sq hr0, sqrt_sq (mul_nonneg (by positivity) hs0)] at h3
  have hNormEstimate : G + θ * κ * (1 - (2 * n + 2) * ε) ≤
      θ * r ^ 2 - θ * (2 * ε * s) * r + (G - 2 * θ * m * κ) := by
    rw [hNormPreservation]
    have key : (θ : ℝ) * (2 * ε * s) * (((n : ℝ) + ε) * s) = θ * κ * (2 * ε * n + 2 * ε ^ 2) := by
      grind
    have : θ * (2 * ε * s) * r ≤ θ * (2 * ε * s) * (((n : ℝ) + ε) * s) :=
      by bound
    linarith
  rw [hsplit]
  have hdr := mul_le_mul_of_nonneg_right hdist hr0
  linarith

end ShuktaAnalysis.Cone
namespace ShuktaAnalysis.Cone.PartitionedFourierApproximation
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n}
  {a b c e : ℕ → ℝ → ℝ≥0} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

theorem add_bounded_decreasing_digit_profiles (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) : IsBoundedDecreasingDigitProfile n (a + b) := by
  obtain ⟨hFirstConstraint, ⟨A, hA⟩, hColumnIntermediateComparison, ha4⟩ := ha
  obtain ⟨hb1, ⟨B, hB⟩, hBetaCubeAtLeastOne, hSourceControl⟩ := hb
  refine ⟨fun m ↦ (hFirstConstraint m).add (hb1 m), ⟨A + B, fun m μ ↦ add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ ↦ add_le_add (hColumnIntermediateComparison m μ) (hBetaCubeAtLeastOne m μ), fun m hm ↦ ?_⟩
  simp_all

open IsLocallyUniform in
theorem projective_assembly_dist_sq (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hb : IsBoundedDecreasingDigitProfile n b) (he : IsBoundedDecreasingDigitProfile n e)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) v :
    dist (projectiveDigitPair S n a c E₁ E₂ v) (projectiveDigitPair S n b e E₁ E₂ v) ^ 2 = submoduleDimensionGap p n a b + submoduleDimensionGap p n c e := by
  have hl := (projective_pair_uniform_and_equivalent (p := p) hE v).1
  have h1 := joint_uniform_fst hl
  have h2 := snd hl
  have fx := fun {x : ℕ → ℝ → ℝ≥0} (hx : IsBoundedDecreasingDigitProfile n x) ↦ ((S.small_bias_cone_is_flat h1).2 _ (prime_power_assembly_mem_cone S (E := projectiveLinearDigit E₁ E₂ v) hx)).2
  have hLeftFiltrationGenerated := fun {x : ℕ → ℝ → ℝ≥0} (hx : IsBoundedDecreasingDigitProfile n x) ↦ ((S.small_bias_cone_is_flat h2).2 _ (prime_power_assembly_mem_cone S (E := projectiveComplementDigit E₁ E₂ v) hx)).2
  obtain ⟨hd, -, -⟩ := box_product_identities_of_indep (indep_generated_of_disjoint_supports hl) ((prime_power_digit_replication_family S ha).replication_bound _ h1) ((prime_power_digit_replication_family S hb).replication_bound _ h1) (by
    rw [← assemble_prime_power_add S ha hb h1]
    exact (prime_power_digit_replication_family S (add_bounded_decreasing_digit_profiles ha hb)).replication_bound _ h1)
    (fx ha) (fx hb) (hLeftFiltrationGenerated hc) (hLeftFiltrationGenerated he)
  simp [projectiveDigitPair, indexedStep]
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

theorem cell_weighted_profile_eq_zero_outside (γ : ℕ → ι → ℝ≥0) (m : ℕ) {μ} (hμ : ∀ i, μ ∉ U i) : cellWeightedDigitProfile U γ m μ = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by simp [restrictedIdentityWeight, Set.indicator_of_notMem (hμ i)]

open Set in
theorem cell_weighted_profile_apply_of_mem (parts_disjoint : Pairwise (Function.onFun Disjoint U)) γ m {i} {μ}
    (hμ : μ ∈ U i) : cellWeightedDigitProfile U γ m μ = γ m i * μ.toNNReal := by
  unfold cellWeightedDigitProfile
  rw [Finset.sum_eq_single i]
  · simp [restrictedIdentityWeight, indicator_of_mem hμ]
  · intro j _ hj
    simp [restrictedIdentityWeight, indicator_of_notMem (fun h ↦ disjoint_left.1 (parts_disjoint hj) h hμ)]
  simp

theorem cell_gap_infimum_mul_le_gap {m} (hm : m < n) {i} {μ} (hμ : μ ∈ U i) (hpos : 0 < μ) :
    cellGapInfimum n U A C m i * μ.toNNReal ≤ A m μ - C m μ := by
  unfold cellGapInfimum
  rw [if_pos hm]
  have h := ciInf_le (OrderBot.bddBelow (Set.range fun μ : U i ↦ (A m μ - C m μ) / (μ : ℝ).toNNReal))
    (⟨μ, hμ⟩ : U i)
  calc (⨅ μ : U i, (A m μ - C m μ) / (μ : ℝ).toNNReal) * μ.toNNReal
      ≤ (A m μ - C m μ) / μ.toNNReal * μ.toNNReal := mul_le_mul_of_nonneg_right h zero_le
    _ = A m μ - C m μ := by simp_all

open Finset in
theorem filter_range_gt_eq_Ico_succ (n j : ℕ) : (range n).filter (j < ·) = Ico (j + 1) n := by
  aesop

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
    simp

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
      simp_all
  · rw [sum_eq_zero fun m _ ↦ cell_weighted_profile_eq_zero_outside _ m (fun i hi ↦ hDigitIntervalMeasurable (hUc ▸ Set.mem_iUnion.2 ⟨i, hi⟩))]
    simp

omit [Fact p.Prime] in
/-- The residual lower profile recovers the original lower profile upon adding back the tail of the gap approximation. -/
theorem residual_profile_add_tail_eq_lower (parts_disjoint : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ)
    (hUc : (⋃ i, U i) = openDigitInterval p) (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) j μ :
    profileWithDigitWeightTail n U (cellGapInfimum n U A C) (residualLowerDigitProfile n U A C) j μ = C j μ :=
  tsub_add_cancel_of_le (tail_bound_of_integral_comparison parts_disjoint hpos hUc hAC j μ)

theorem measurable_cell_weighted_digit_profile (hMeasurableCells : ∀ i, MeasurableSet (U i)) (γ : ℕ → ι → ℝ≥0) m :
    Measurable (cellWeightedDigitProfile U γ m) := Finset.measurable_sum _ fun i _ ↦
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
        simp_all
    · unfold residualLowerDigitProfile
      simp only [cell_weighted_profile_eq_zero_outside _ _ (fun i hi ↦ hDigitIntervalMeasurable (hUc ▸ Set.mem_iUnion.2 ⟨i, hi⟩)), tsub_zero]
      simp_all
  · funext μ
    unfold residualLowerDigitProfile
    simp_all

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
    bound
  linarith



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
  · bound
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
                linarith
              have he := mul_le_mul_of_nonneg_right hinf hx0.le
              rw [sub_mul, div_mul_cancel₀ _ hx0.ne'] at he
              have hg : (∑ j, γ m j • cellWeight j) x = γ m i * x.toNNReal := by
                rw [← cell_weighted_profile_apply_of_mem hdis γ m hi]
                simp [cellWeight, cellWeightedDigitProfile, smul_eq_mul]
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
      linarith [mul_le_mul_of_nonneg_left hc hd.le,
        mul_le_mul_of_nonneg_right hds (Real.sqrt_nonneg (limitTowerPairing p n a a)),
        mul_nonneg hδ.le (Real.sqrt_nonneg (limitTowerPairing p n c c))]
    _ = ∑ q ∈ digitCells, (γ q.1 q.2 : ℝ) * (limitTowerPairing p n (a + c) (step q) + pair (overlap q.1) (cellWeight q.2)) +
        limitTowerPairing p n (a + c) residual := by
      have hlin j : pair (combined j) (restrict (C j)) =
          ∑ q ∈ digitCells, (γ q.1 q.2 : ℝ) * pair (combined j) (restrict (step q j)) + pair (combined j) (restrict (residual j)) := by
        have he : restrict (C j) = (∑ q ∈ digitCells, γ q.1 q.2 • restrict (step q j)) + restrict (residual j) := by
          funext x
          simp 
          by_cases hx : x ∈ openDigitInterval p
          · simp [restrict, digitCells, restrictToDigitInterval, Set.indicator_of_mem hx]
            rw [← residual_profile_add_tail_eq_lower (n := n) hdis hp hcover hAC j x, profileWithDigitWeightTail, add_comm]
            simp [Finset.sum_filter, Finset.sum_product, step, buildLocalModel, ite_apply, cellWeightedDigitProfile, cellWeight, γ, digits, residual]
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
      dsimp only [combined, restrict] at hlin
      simp only [limitTowerPairing, pair, hlin, cellGap, hg, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := digitCells)]
      simp only [digitCells, Finset.sum_product]
      ring
    _ ≤ _ := by
      refine (add_le_add ((Finset.sum_le_sum ?_).trans (pairing_finset_box_fold _ _ _)) ?_).trans
        (pairing_sum_le_pairing_box _ _ _)
      · intro q hq
        rw [cone_pairing_smul_right]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        let m := q.1
        let i := q.2
        have hm : m < n := by aesop
        let e := step q
        let z := buildLocalModel (m + 1) (cellWeight i)
        have hint j x (_ : x ∈ openDigitInterval p) : e j x ≤ z j x ∧ z (j + 1) x ≤ e j x := by
          constructor <;> dsimp [e, step, z, i, m, buildLocalModel] <;> split_ifs <;> first | omega | simp
        have hgap j : z j - e j = if j = m then cellWeight i else 0 := by
          dsimp [e, step, z, i, m, buildLocalModel]
          split_ifs <;> first | omega | simp
        apply le_trans _ (mean_step_pairing_le_kernel_pairing S hW (hM i) (hUI i) hm hN' hE _)
        rw [inv_mul_eq_div, le_div_iff₀ (Nat.cast_pos.2 (by omega)), mul_comm]
        simpa [hgap, apply_ite, hm, cellWeight, mul_add, nsmul_eq_mul, restrict_set_digit_weight_of_subset (hUI i), restrict_digit_interval_zero, digit_weight_pairing_right_zero] using (Finset.sum_le_sum (s := N') fun y _ ↦
          profile_overlap_le_adapted_pairing S (b := z) (e := e) ha hc
            (hStep i hm) (hStep i hm.le) hint hE hF y)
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
  have hβ := constant_step_bounded_decreasing n r
  have ha' := sub_constant_step_bounded_decreasing ha r
  have hb := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m) (by omega)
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
  have hIndependentBoxRearrange := (box_product_identities_of_indep (indep_generated_of_disjoint_supports hJointUniform) fx.1 fx'.1 hFirstBasisFiltrationProperties.1 fx.2 fx'.2 hLeftFiltrationGenerated.2 hFixedLeftBox.2).2.2
  rw [assemble_prime_power_zero_profile S hL', box_zero_right, box_zero_left] at hIndependentBoxRearrange
  have hConvolutionClosed := CompletedFamilyFiltration.slope_pairing_add_le_box (ξ := normalizedStepFourierKernel S n N U m E₁ E₂) (s := primePointEmbedding (K := PrimeFieldClosure p) p v)
    (z := assemblePrimePowerDigitFiltration S n (buildLocalModel n (fun _ : ℝ ↦ r)) L) (z' := assemblePrimePowerDigitFiltration S n (subConstantDigitStep n r a) L ⊞₂ assemblePrimePowerDigitFiltration S n c L')
  have hProfileOrStepWitness := slope_ge_band_weight_lower_bound S hW hU hUI hlo hSetContainedInBand hm hk hE statusFlagWeight hF (r := fun _ : ℝ ↦ r) measurable_const
    ⟨r, fun _ ↦ le_rfl⟩ (t := r) hr (fun _ _ ↦ le_rfl)
  have hgen := mean_step_pairing_le_kernel_pairing S hW hU hUI hm hk hE (assemblePrimePowerDigitFiltration S n (subConstantDigitStep n r a) L ⊞₂ assemblePrimePowerDigitFiltration S n c L')
  have hScalarNeZero : (0 : ℝ) < N.card := by exact_mod_cast (by omega)
  have hsum : (N.card : ℝ) * (limitTowerPairing p n (subConstantDigitStep n r a + c) (buildLocalModel m (restrictedIdentityWeight U)) +
      ∑ i ∈ Finset.range n, digitWeightPairing p (restrictToDigitInterval p (subConstantDigitStep n r a i ⊓ c i))
        (restrictToDigitInterval p (buildLocalModel (m + 1) (restrictedIdentityWeight U) i - buildLocalModel m (restrictedIdentityWeight U) i))) ≤
      ∑ w ∈ N, conePairing (assemblePrimePowerDigitFiltration S n (subConstantDigitStep n r a) L ⊞₂ assemblePrimePowerDigitFiltration S n c L')
        (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ w) := by
    have h := Finset.card_nsmul_le_sum N (fun w ↦ conePairing (assemblePrimePowerDigitFiltration S n (subConstantDigitStep n r a) L ⊞₂ assemblePrimePowerDigitFiltration S n c L')
        (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ w)) _
      (fun w _ ↦ profile_overlap_le_adapted_pairing S ha' hc hb he (by
    intro i μ _
    simp only [buildLocalModel]
    bound) hE hF w)
    grind
  have hGeneratedFamilyBound := mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hScalarNeZero).le
  rw [← mul_assoc, inv_mul_cancel₀ hScalarNeZero.ne', one_mul] at hGeneratedFamilyBound
  have hShiftNonnegative := profile_valuation_eq_after_const_split hW hU hUI ha hc hm hra hCardMulLoEq
  grind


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
  · simp_all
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
  have hg := (measurable_real_toNNReal.indicator hU).coe_nnreal_real
  have hb : ∀ μ, (restrictedIdentityWeight U μ : ℝ) ≤ (1 + δ') * lo := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp only [restrictedIdentityWeight, Set.indicator_of_mem hμ]
      rw [Real.coe_toNNReal _ (by grind)]
      grind
    · simp [restrictedIdentityWeight, Set.indicator_of_notMem hμ, NNReal.coe_zero]
      linarith
  have hI1 : Integrable (fun μ => (restrictedIdentityWeight U μ : ℝ)) (logDigitMeasure p) :=
    integrable_of_bounded_log_digit hg _ fun μ => by aesop
  have hI2 : Integrable (fun μ => (restrictedIdentityWeight U μ : ℝ) * restrictedIdentityWeight U μ) (logDigitMeasure p) :=
    integrable_of_bounded_log_digit (hg.mul hg) (((1 + δ') * lo) * ((1 + δ') * lo)) fun μ => by
      rw [abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
      bound
  simp only [digitWeightMass, digitWeightPairing, ← integral_const_mul, ← integral_mul_const]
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
  set r : ℝ≥0 := ⨅ μ : U, extraDigitWeight μ
  set hi : ℝ := (1 + δ') * lo with bandUpperEndpointDef
  have hhi : 0 < hi := by positivity
  have hEndpointsOrdered : lo ≤ hi := by nlinarith
  have hGapInfimumLeBandUpper : (r : ℝ) ≤ hi := coe_ciInf_on_set_le_of_bound hhi.le fun μ hμ => (hExtraWeightLeDigitParameter μ hμ).trans (hSetContainedInBand hμ).2
  have hℓ : 0 ≤ digitWeightMass p (restrictedIdentityWeight U) := integral_nonneg fun μ => NNReal.coe_nonneg _
  have hScaledSetMomentNonneg : 0 ≤ (r : ℝ) * digitWeightMass p (restrictedIdentityWeight U) := by positivity
  have hn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  have hε : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
  rcases hProjectionPreserves with ⟨t, ht⟩ | hint
  · have hCardMulLoEq : ∀ μ ∈ U, c m μ + r ≤ a m μ := fun μ hμ =>
      (add_le_add le_rfl (ciInf_on_set_le_of_mem (f := extraDigitWeight) hμ)).trans (hExtraWeightGapBound μ hμ)
    refine le_trans ?_ (off_node_slope_ge_const_gap_valuation S hW hU hUI hlo hSetContainedInBand hm hk hE statusFlagWeight hF ha hc hGapInfimumLeBandUpper (fun μ hμ =>
      le_trans (by exact_mod_cast coe_ciInf_on_set_le_of_bound (U := U) (f := extraDigitWeight) t.coe_nonneg fun μ' hμ' =>
        NNReal.coe_le_coe.2 (ht μ' (hUI hμ')).1) (ht μ hμ).2) hCardMulLoEq)
    have h2 : 1 - lo / hi ≤ δ' := by
      rw [sub_le_comm, le_div_iff₀ hhi]
      nlinarith
    bound
  · set θ : ℝ≥0 := r / hi.toNNReal with constGapScaleDef
    have hCutoffScaleRelation : (θ : ℝ) = r / hi := by
      rw [constGapScaleDef, NNReal.coe_div, Real.coe_toNNReal _ hhi.le]
    have hθ : θ ≤ 1 := by
      rw [← NNReal.coe_le_coe, hCutoffScaleRelation, NNReal.coe_one, div_le_one hhi]
      simp_all
    have hScaledDigitWeightLeGap : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ := by
      intro μ hμ
      have hBandLowerEndpointLePoint := (hSetContainedInBand hμ).1
      have hSetPointLeUpperEndpoint := (hSetContainedInBand hμ).2
      have h1 : θ * μ.toNNReal ≤ r := by
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, hCutoffScaleRelation, Real.coe_toNNReal _ (by linarith)]
        rw [div_mul_eq_mul_div, div_le_iff₀ hhi]
        nlinarith
      exact h1.trans ((ciInf_on_set_le_of_mem hμ).trans (le_tsub_of_add_le_left (hExtraWeightGapBound μ hμ)))
    refine le_trans ?_ (off_node_slope_ge_step_gap_valuation S hW hU hUI hlo hSetContainedInBand hm hk hE statusFlagWeight hF ha hc hint hθ hScaledDigitWeightLeGap)
    obtain ⟨hX1, hX2⟩ := band_weight_pairing_between_moments (p := p) hU hlo base_error_le_comparison_error hSetContainedInBand r.coe_nonneg
    rw [← bandUpperEndpointDef, ← hCutoffScaleRelation] at hX1 hX2
    set F : ℝ := 1 - (2 * n + 2) * (N'.card : ℝ)⁻¹
    have hModifiedTermAtOne : F ≤ 1 := by nlinarith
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
  refine (tower_pairing_decomp _ (fun q : ℕ × ι => cellGapInfimum n U A C q.1 q.2) (g := fun q => buildLocalModel q.1 (restrictedIdentityWeight (U q.2))) hb
    (residual_lower_profile_bounded_decreasing hC hU.1 hU.2.1 hpos hU.2.2.1 hAC)
    (fun q _ => DigitCutoffIdentities.is_digit_weight_restrict_profile (set_step_profile_of_explicit_interval (n := q.1) hW (hU.1 q.2) (hUI q.2) le_rfl)) fun j => ?_).trans (add_comm _ _)
  rw [add_comm]
  funext μ
  simp only [Pi.add_apply, Pi.smul_apply, restrictToDigitInterval]
  by_cases hμ : μ ∈ openDigitInterval p
  · simp [Set.indicator_of_mem hμ]
    rw [← residual_profile_add_tail_eq_lower hU.2.1 hpos hU.2.2.1 hAC j μ]
    unfold profileWithDigitWeightTail cellWeightedDigitProfile
    rw [Finset.sum_product, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [buildLocalModel]
    aesop
  simp_all


private theorem cell_gap_osc (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {J : Type} {ρ : J → ℕ → ℝ → ℝ≥0} {δ' : ℝ} {U : ι → Set ℝ}
    (hU : IsFineDigitPartition p δ' (partitionTestFunctions p n A C ρ) U) {m : ℕ} (hm : m < n) {i : ι} {μ : ℝ} (hi : μ ∈ U i) :
    (A m μ : ℝ) - C m μ ≤ (cellGapInfimum n U A C m i + δ') * μ := by
  have hUI := fun i => (Set.subset_iUnion U i).trans hU.2.2.1.le
  have hμ := hUI i hi
  have : Nonempty (U i) := by aesop
  refine (div_le_iff₀ (by linarith [hμ.1])).1 (sub_le_iff_le_add.1 ?_)
  simp only [cellGapInfimum, hm, ↓reduceIte, NNReal.coe_iInf]
  refine le_ciInf fun ⟨x, hx⟩ => ?_
  have ho := hU.2.2.2.2 (Sum.inl ⟨m, hm⟩) i μ hi x hx
  simp [partitionTestFunctions, Set.indicator_of_mem hμ, Set.indicator_of_mem (hUI i hx)] at ho
  rw [NNReal.coe_div, NNReal.coe_sub (hAC m x (hUI i hx)).1, Real.coe_toNNReal _ (by linarith [(hUI i hx).1])]
  grind

/-- Pairing a bounded digit weight against the gap is bounded by the cellwise gap infimum sum plus an error linear in the partition mesh. -/
theorem digit_gap_pairing_le_cell_sum_add_error (hA : IsBoundedDecreasingDigitProfile n A) (hC : IsBoundedDecreasingDigitProfile n C)
    (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {J : Type} [Fintype J]
    {ρ : J → ℕ → ℝ → ℝ≥0} {δ' : ℝ} (base_error_le_comparison_error : 0 ≤ δ') {U : ι → Set ℝ} (hU : IsFineDigitPartition p δ' (partitionTestFunctions p n A C ρ) U)
    {m : ℕ} (hm : m < n) {g : ℝ → ℝ≥0} (hg : Measurable g) {B : ℝ≥0} (hB : ∀ μ, g μ ≤ B) :
    digitWeightPairing p (restrictToDigitInterval p g) (restrictToDigitInterval p (A m - C m)) ≤
      ∑ i, (cellGapInfimum n U A C m i : ℝ) * digitWeightPairing p (restrictToDigitInterval p g) (restrictedIdentityWeight (U i)) +
        δ' * (B * p * (logDigitMeasure p).real Set.univ) := by
  classical
  obtain ⟨K, hBA⟩ := hA.2.1
  have hgr : ∀ μ, (restrictToDigitInterval p g μ : ℝ) ≤ B := fun μ => by
    exact_mod_cast (Set.indicator_le_self _ g μ).trans (hB μ)
  have mg := (hg.indicator (measurable_set_digit_interval (p := p))).coe_nnreal_real
  have iU : ∀ i, Integrable (fun μ => (restrictToDigitInterval p g μ : ℝ) * (restrictedIdentityWeight (U i) μ : ℝ)) (logDigitMeasure p) := fun i =>
    integrable_of_bounded_log_digit (mg.mul (measurable_real_toNNReal.indicator (hU.1 i)).coe_nnreal_real) (B * p) fun μ => by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul (hgr μ) (by exact_mod_cast ProjectiveAssemblyLinearity.set_digit_weight_le_prime ((fun i => (Set.subset_iUnion U i).trans hU.2.2.1.le) i) μ) (by positivity) (by positivity)
  have hS : Integrable (fun μ => ∑ i, (cellGapInfimum n U A C m i : ℝ) *
      ((restrictToDigitInterval p g μ : ℝ) * (restrictedIdentityWeight (U i) μ : ℝ))) (logDigitMeasure p) :=
    by fun_prop
  unfold digitWeightPairing
  calc ∫ μ, (restrictToDigitInterval p g μ : ℝ) * (restrictToDigitInterval p (A m - C m) μ : ℝ) ∂logDigitMeasure p
      ≤ ∫ μ, (∑ i, (cellGapInfimum n U A C m i : ℝ) * ((restrictToDigitInterval p g μ : ℝ) * (restrictedIdentityWeight (U i) μ : ℝ)) +
          δ' * (B * p)) ∂logDigitMeasure p := by
        refine integral_mono (integrable_of_bounded_log_digit (mg.mul ((((hA.1 m).sub (hC.1 m)).indicator measurable_set_digit_interval).coe_nnreal_real)) (B * K) fun μ => ?_) (hS.add (integrable_const _)) fun μ => ?_
        · rw [abs_of_nonneg (by positivity)]
          exact mul_le_mul (hgr μ) (NNReal.coe_le_coe.2 ((Set.indicator_le_self (openDigitInterval p) (A m - C m) μ).trans (tsub_le_self.trans (hBA m μ)))) (by positivity) (by positivity)
        by_cases hμ : μ ∈ openDigitInterval p
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.2.2.1 ▸ hμ)
          have hμ0 : 0 < μ := by linarith [hμ.1]
          rw [Finset.sum_eq_single i (fun k _ hk => by simp [restrictedIdentityWeight, Set.indicator_of_notMem fun h => Set.disjoint_left.1 (hU.2.1 hk) h hi, mul_zero]) (by simp)]
          simp [restrictToDigitInterval, Set.indicator_of_mem hμ, restrictedIdentityWeight, Set.indicator_of_mem hi, Real.coe_toNNReal _ hμ0.le, NNReal.coe_sub (hAC m μ hμ).1]
          nlinarith [mul_le_mul_of_nonneg_left (cell_gap_osc hAC hU hm hi) (g μ).coe_nonneg, mul_le_mul_of_nonneg_left (mul_le_mul (NNReal.coe_le_coe.2 (hB μ)) hμ.2.le hμ0.le B.coe_nonneg) base_error_le_comparison_error]
        · simp only [restrictToDigitInterval, Set.indicator_of_notMem hμ, NNReal.coe_zero, zero_mul, mul_zero]
          positivity
    _ = _ := by
        rw [integral_add hS (integrable_const _), integral_finsetSum _ fun i _ => (iU i).const_mul _, integral_const]
        simp [integral_const_mul]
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
  have hn : (1 : ℝ) ≤ n := by bound
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hB0 : (0 : ℝ) ≤ hProfileUniformBound := hProfileUniformBound.2
  set w : ι → ℝ := fun i => (cellGapInfimum n U A C m i : ℝ)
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
      have hr1 : r i ≤ ρ j m μ := NNReal.coe_le_coe.2 (ciInf_on_set_le_of_mem hi)
      have h3 : (ρ j m μ : ℝ) - δ' ≤ r i := by
        have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
        simp only [hr, NNReal.coe_iInf]
        refine le_ciInf fun ⟨x, hx⟩ => ?_
        have ho := hosc (Sum.inr (j, ⟨m, hm⟩)) i μ hi x hx
        simp only [partitionTestFunctions, Sum.elim_inr, Set.indicator_of_mem hμ, Set.indicator_of_mem (hUI i hx)] at ho
        grind
      have hρμ : (ρ j m μ : ℝ) ≤ μ := (hρ j m).2 μ hμ
      have hAB : (A m μ : ℝ) - C m μ ≤ hProfileUniformBound := by
        linarith [NNReal.coe_le_coe.2 (hBA m μ)]
      have hg0 : (0 : ℝ) ≤ (A m μ : ℝ) - C m μ := by simpa
      have hr0 : 0 ≤ r i := by positivity
      rw [hsμ, hfμ]
      refine ⟨mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg hr0 hμ0.le), by nlinarith, ?_,
        by nlinarith [mul_le_mul (hρμ.trans hμ.2.le) hAB hg0 (by linarith)]⟩
      nlinarith [mul_le_mul_of_nonneg_left h2 hr0, mul_le_mul_of_nonneg_left hAB base_error_le_comparison_error, mul_le_mul_of_nonneg_left (mul_le_mul (hr1.trans (hρμ.trans hμ.2.le)) hμ.2.le hμ0.le (by linarith)) base_error_le_comparison_error]
    · have h0 : f μ = 0 := by simp only [hf, restrictToDigitInterval, Set.indicator_of_notMem hμ, NNReal.coe_zero, zero_mul]
      have hs0 : s μ = 0 := Finset.sum_eq_zero fun i _ => by
        simp only [restrictedIdentityWeight, Set.indicator_of_notMem fun h => hμ (hUI i h), NNReal.coe_zero, mul_zero]
      rw [h0, hs0]
      bound
  have iS : ∀ i, Integrable (fun μ => w i * (r i * (restrictedIdentityWeight (U i) μ : ℝ))) (logDigitMeasure p) := fun i =>
    ((integrable_of_bounded_log_digit (measurable_real_toNNReal.indicator (hMeasurableCells i)).coe_nnreal_real p fun μ => by
      rw [NNReal.abs_eq]
      exact_mod_cast ProjectiveAssemblyLinearity.set_digit_weight_le_prime (hUI i) μ).const_mul _).const_mul _
  have hsI : Integrable s (logDigitMeasure p) := integrable_finsetSum _ fun i _ => iS i
  have hfI : Integrable f (logDigitMeasure p) :=
    integrable_of_bounded_log_digit ((((hρ j m).1.indicator measurable_set_digit_interval).coe_nnreal_real).mul
      ((((hA.1 m).sub (hC.1 m)).indicator measurable_set_digit_interval).coe_nnreal_real)) _ fun μ => by
        rw [abs_of_nonneg ((hP μ).1.trans (hP μ).2.1)]
        exact (hP μ).2.2.2
  have h1 := integral_mono hsI hfI fun μ => (hP μ).2.1
  have h2 := integral_mono hfI (hsI.add (integrable_const (δ' * (p ^ 2 + hProfileUniformBound)))) fun μ => (hP μ).2.2.1
  have h3 := integral_mono hfI (integrable_const ((hProfileUniformBound : ℝ) * p)) fun μ => (hP μ).2.2.2
  have h4 : 0 ≤ ∫ μ, s μ ∂logDigitMeasure p := by positivity
  simp at h2
  rw [integral_add hsI (integrable_const _), integral_const, smul_eq_mul] at h2
  rw [integral_const, smul_eq_mul] at h3
  set M : ℝ := (logDigitMeasure p).real Set.univ
  have hM0 : 0 ≤ M := measureReal_nonneg
  have he : (p : ℝ) ^ 2 + hProfileUniformBound ≤ (1 + 4 * n) * (p ^ 2 + hProfileUniformBound * p) := by
    nlinarith [le_mul_of_one_le_right hB0 hp1]
  have hsum : ∑ i, (cellGapInfimum n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) * digitWeightMass p (restrictedIdentityWeight (U i)) *
      (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) = (1 - (2 * n + 2) * ε - (2 * n + 3) * δ') * ∫ μ, s μ ∂logDigitMeasure p := by
    rw [hs, integral_finsetSum _ fun i _ => iS i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul]
    simp only [hr, digitWeightMass]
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
        simp_all
      · simp only [restrictToDigitInterval, Set.indicator_of_notMem hμ]
        simp
    bound
  have hDecompositionEq : restrictToDigitInterval p (f + g) = restrictToDigitInterval p f + restrictToDigitInterval p g := Set.indicator_add' _ _ _
  unfold digitWeightPairing
  rw [hDecompositionEq]
  simp [Pi.add_apply, add_mul]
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
  rw [lower_profile_pairing_eq_residual_sum hW hA hC hAC hU (add_bounded_decreasing_digit_profiles ha hc), Finset.sum_congr rfl fun m _ =>
    digit_pairing_restrict_add_left (h := restrictToDigitInterval p (A m - C m)) (hc.1 m) (hρ j m).1 (((hA.1 m).sub (hC.1 m)).indicator measurable_set_digit_interval) (firstWeightBound := testLowerProfileBound) (secondWeightBound := p)
      (baseScaleDatum := hProfileUniformBound) (fun μ _ => by simp_all)
      (fun μ hμ => ((hρ j m).2 μ hμ).trans hμ.2.le) fun μ => NNReal.coe_le_coe.2 ((Set.indicator_le_self (openDigitInterval p) (A m - C m) μ).trans (tsub_le_self.trans (hBA m μ))), Finset.sum_add_distrib]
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
  have hUI := fun i => hUc ▸ Set.subset_iUnion U i
  obtain ⟨hWitnessEstimate, ⟨hProfileUniformBound, hBA⟩, -, -⟩ := hA
  obtain ⟨hLowerProfileMeasurable, ⟨lowerProfileBound, hBC⟩, -, -⟩ := hC
  have hgi : ∀ m i, IntegrableOn (fun μ => ((A m μ : ℝ) - C m μ) * μ) (U i) (logDigitMeasure p) := fun m i =>
    (integrable_const (((hProfileUniformBound : ℝ) + lowerProfileBound) * p)).mono'
      (((hWitnessEstimate m).coe_nnreal_real.sub (hLowerProfileMeasurable m).coe_nnreal_real).mul measurable_id).aestronglyMeasurable
      (ae_restrict_of_forall_mem (hMeasurableCells i) fun μ hμ => by
        have := hUI i hμ
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < μ by linarith [this.1])]
        exact mul_le_mul (abs_le.2 ⟨by linarith [NNReal.coe_le_coe.2 (hBC m μ)], by linarith [NNReal.coe_le_coe.2 (hBA m μ)]⟩)
          this.2.le (by linarith [this.1]) (by positivity))
  rw [Finset.sum_product]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [← hUc, integral_iUnion_fintype hMeasurableCells parts_disjoint fun i => hgi m i]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mem_range] at hm
  unfold digitWeightPairing
  rw [← integral_const_mul, ← integral_indicator (hMeasurableCells i)]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity) ?_
    (Filter.Eventually.of_forall fun μ => ?_)
  · rw [integrable_indicator_iff (hMeasurableCells i)]
    simp_all
  · by_cases hμ : μ ∈ U i
    · have hpos : 0 < μ := by linarith [(hUI i hμ).1]
      simp [restrictedIdentityWeight, Set.indicator_of_mem hμ, Real.coe_toNNReal _ hpos.le]
      have h2 : (cellGapInfimum n U A C m i : ℝ) * μ ≤ (A m μ : ℝ) - C m μ := by
        have h1 := NNReal.coe_le_coe.2 (cell_gap_infimum_mul_le_gap (A := A) (C := C) hm hμ hpos)
        rwa [NNReal.coe_mul, Real.coe_toNNReal _ hpos.le, NNReal.coe_sub (hAC m μ (hUI i hμ)).1] at h1
      nlinarith
    · simp [restrictedIdentityWeight, Set.indicator_of_notMem hμ]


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
  set testLowerProfileBound : ℝ≥0 := ∑ j, localUpperBound j
  have hTestLowerProfilesUniformBound : ∀ j m μ, hSupportedConeStructure j m μ ≤ testLowerProfileBound := fun j m μ =>
    (hBc j m μ).trans (Finset.single_le_sum (f := localUpperBound) (fun _ _ => zero_le) (Finset.mem_univ j))
  set Λ : ℝ := (logDigitMeasure p).real Set.univ
  have hPenaltyNonneg : 0 ≤ Λ := measureReal_nonneg
  have hε0 : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
  set cellErrorCoefficient : ℝ := (1 + 4 * n) * (p ^ 2 + hProfileUniformBound * p) + (2 * n + 3) * hProfileUniformBound * p ^ 2
  set StatusCodeIndex : ℝ := n * (testLowerProfileBound * p * Λ + cellErrorCoefficient * Λ)
  have hCoordinateControl : 0 ≤ StatusCodeIndex := by positivity
  refine ⟨δ / (StatusCodeIndex + 1), by positivity, fun δ' base_error_nonneg hMeshBelowThreshold ι _ U hU N hNN' nodeTestProfileIndex L L' hLimitPullbackEq => ?_⟩
  have hRequiredEstimate : δ' * StatusCodeIndex ≤ δ := by
    refine (mul_le_mul_of_nonneg_right hMeshBelowThreshold hCoordinateControl).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨hpos, hUI, hγ⟩ := fine_partition_pos_subset_gap_zero (A := A) (C := C) (n := n) hU
  have hφ := residual_lower_profile_bounded_decreasing hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  have hinv : ∀ v, invFun (primePointEmbedding (K := PrimeFieldClosure p) p) (primePointEmbedding p v) = v := by simp
  unfold partitionedStepFourierKernel
  refine le_trans ?_ ((assembled_cell_kernel_properties S hW hN' hE hU.1 hU.2.1 hUI (cellGapInfimum n U A C) hγ hφ).2.2.2
    (N.map (primePointEmbedding p)) _)
  set auxResidueFiltration : ℝ := 1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ - (2 * n + 3) * δ'
  set nodeCellSlopeLowerBound : OnePoint (ZMod p) → ℕ × ι → ℝ := fun v q =>
    limitTowerPairing p n (testUpperProfiles (nodeTestProfileIndex v) + hSupportedConeStructure (nodeTestProfileIndex v)) (buildLocalModel q.1 (restrictedIdentityWeight (U q.2))) +
      digitWeightPairing p (restrictToDigitInterval p (hSupportedConeStructure (nodeTestProfileIndex v) q.1)) (restrictedIdentityWeight (U q.2)) +
      ((⨅ μ : U q.2, ρ (nodeTestProfileIndex v) q.1 μ : ℝ≥0) : ℝ) * digitWeightMass p (restrictedIdentityWeight (U q.2)) * auxResidueFiltration
  refine le_trans ?_ (add_le_add (Finset.sum_le_sum fun q hq => (?_ : (cellGapInfimum n U A C q.1 q.2 : ℝ) * (∑ v ∈ N, nodeCellSlopeLowerBound v q - digitWeightPairing p (restrictedIdentityWeight (U q.2)) (restrictedIdentityWeight (U q.2))) ≤ _))
    (?_ : ∑ v ∈ N, limitTowerPairing p n (testUpperProfiles (nodeTestProfileIndex v) + hSupportedConeStructure (nodeTestProfileIndex v)) (residualLowerDigitProfile n U A C) ≤ _))
  · have hNodewiseApproximationBound : ∀ v ∈ N, _ ≤
        limitTowerPairing p n (testUpperProfiles (nodeTestProfileIndex v) + hSupportedConeStructure (nodeTestProfileIndex v)) (residualLowerDigitProfile n U A C) +
          ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (cellGapInfimum n U A C q.1 q.2 : ℝ) * nodeCellSlopeLowerBound v q + δ :=
      fun v _ => adjusted_gap_valuation_le_cell_sum hW hA hC hAC hBA hTestLowerProfilesUniformBound hρ base_error_nonneg.le hU (nodeTestProfileIndex v) (haJ (nodeTestProfileIndex v)) (hHeckeValueNeZero (nodeTestProfileIndex v)) hε0 hRequiredEstimate
    have hNormPreservation := cell_gap_energy_sum_le_gap_moment hA hC hAC hU
    have node_prime_approx := Finset.sum_le_sum hNodewiseApproximationBound
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm] at node_prime_approx
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum] at node_prime_approx ⊢
    linarith
  · obtain ⟨m, i⟩ := q
    have hm : m < n := by simp_all
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ cellGapInfimum n U A C m i from zero_le) with h0 | hDerivedCaseBound
    · simp [← h0]
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    unfold divisorDegree
    rw [Finset.sum_map]
    refine sub_le_sub (Finset.sum_le_sum fun v hv => ?_) ((normalized_step_kernel_defect_le S hW (hU.1 i) (hUI i) hm hN' hE).trans (mul_le_of_le_one_left (integral_nonneg fun μ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (by linarith)))
    simp only [hinv]
    obtain ⟨lo, hlo, hSetContainedInBand⟩ := hU.2.2.2.1 i
    refine fourier_pairing_lower_bound S hW hN' hE (hU.1 i) (hUI i) hlo base_error_nonneg.le hSetContainedInBand hm
      (Finset.disjoint_left.1 hNN' hv) (hLimitPullbackEq v hv) (haJ _) (hHeckeValueNeZero _)
      (fun μ hμ => (hρ _ _).2 μ (hUI i hμ)) (fun μ hμ => hTestGapDominatesExtraWeight _ m μ (hUI i hμ) ?_) ?_
    · exact tsub_pos_iff_lt.1 ((mul_pos hDerivedCaseBound (Real.toNNReal_pos.2 (hpos i μ hμ))).trans_le (cell_gap_infimum_mul_le_gap (A := A) (C := C) hm hμ (hpos i μ hμ)))
    exact (hProjectionPreserves _).imp_left fun ⟨t, ht⟩ => ⟨t, ht m⟩
  rw [filtration_objective_const, Finset.sum_map]
  refine Finset.sum_le_sum fun v statusFlagWeight => ?_
  simp
  have h := profile_overlap_le_adapted_pairing S (haJ (nodeTestProfileIndex v)) (hHeckeValueNeZero (nodeTestProfileIndex v)) hφ hφ (fun m μ _ => ⟨le_rfl, hφ.2.2.1 m μ⟩) hE (hLimitPullbackEq v statusFlagWeight)
    ((0 : ZMod p) : OnePoint (ZMod p))
  have h0 : ∑ m ∈ Finset.range n, digitWeightPairing p (restrictToDigitInterval p (testUpperProfiles (nodeTestProfileIndex v) m ⊓ hSupportedConeStructure (nodeTestProfileIndex v) m))
      (restrictToDigitInterval p (residualLowerDigitProfile n U A C m - residualLowerDigitProfile n U A C m)) = 0 :=
    Finset.sum_eq_zero fun m _ => by simp [digitWeightPairing, restrictToDigitInterval]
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
  rw [mul_comm (Real.toNNReal _), ← Real.toNNReal_mul hμ0.le, mul_sub, Finset.mul_sum, mul_comm μ 2]
  congr 2
  refine Finset.sum_congr rfl fun v hv => ?_
  simp only [Pi.sub_apply, hω v hv m i μ hμ, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  linarith [show min ((ω v m i : ℝ) * μ) μ = min (ω v m i : ℝ) 1 * μ by rw [min_mul_of_nonneg _ _ hμ0.le, one_mul]]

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
  have hk' : (3 : ℝ) ≤ N.card := by simp_all
  rw [← div_eq_mul_inv, div_lt_one (by linarith)]
  linarith

variable {N} {n : ℕ} {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}
  {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0}

theorem scaled_excessStepProfile_eq_excess (H : PiecewiseProfileHypothesis N n a c U ω) (m : ℕ) {μ : ℝ} (hμ : μ ∈ openDigitInterval p) :
    (1 - 2 * (N.card : ℝ≥0)⁻¹) * cellWeightedDigitProfile U (normalizedExcessWeight N n ω) m μ = scaledDiagonalScore N (a - c) m μ := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (H.hUc ▸ hμ)
  rw [PartitionedFourierApproximation.cell_weighted_profile_apply_of_mem H.parts_disjoint _ m hi]
  by_cases hm : m < n
  · rw [excess_sub_eq_piecewiseExcessCoeff_mul N H.hω m i (one_pos.trans hμ.1) hi]
    simp only [normalizedExcessWeight, if_pos hm, ← mul_assoc, mul_div_cancel₀ _ (tsub_pos_of_lt (two_mul_inv_card_lt_one N H.hk)).ne']
  · simp [normalizedExcessWeight, hm, (ScaledDiagonalScores.diagonal_score_and_profiles_zero_of_ge (N := N) H.ha H.hc (not_lt.1 hm) hμ).1]

theorem coe_one_sub_two_mul_inv_card (H : PiecewiseProfileHypothesis N n a c U ω) (j : ℕ) {μ : ℝ} (hμ : μ ∈ openDigitInterval p) :
    (1 - 2 * (N.card : ℝ)⁻¹) * (cellWeightedDigitProfile U (normalizedExcessWeight N n ω) j μ : ℝ) = scaledDiagonalScore N (a - c) j μ := by
  rw [← scaled_excessStepProfile_eq_excess H j hμ, NNReal.coe_mul, NNReal.coe_sub (two_mul_inv_card_lt_one N H.hk).le]
  simp

theorem lowerCombinedProfile_coe_eq (j : ℕ) {μ : ℝ} (hμ : μ ∈ openDigitInterval p) :
    (lowerFourierDigitProfile N a c j μ : ℝ) = ((∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) - scaledDiagonalScore N (a - c) j μ) / 2 := by
  unfold lowerFourierDigitProfile restrictToDigitInterval
  rw [Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_sub (ScaledDiagonalScores.diagonal_gap_score_le_profile_mass j (one_pos.trans hμ.1).le)]
  simp

theorem profileResidualSeq_antitone_and_nonneg (H : PiecewiseProfileHypothesis N n a c U ω) {μ : ℝ} (hμ : μ ∈ openDigitInterval p) (j : ℕ) :
    residualProfileSeq n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (scaledDiagonalScore N (a - c) j μ : ℝ)) (fun j => (cellWeightedDigitProfile U (normalizedExcessWeight N n ω) j μ : ℝ)) (j + 1) ≤ residualProfileSeq n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (scaledDiagonalScore N (a - c) j μ : ℝ)) (fun j => (cellWeightedDigitProfile U (normalizedExcessWeight N n ω) j μ : ℝ)) j ∧
      0 ≤ residualProfileSeq n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (scaledDiagonalScore N (a - c) j μ : ℝ)) (fun j => (cellWeightedDigitProfile U (normalizedExcessWeight N n ω) j μ : ℝ)) j := by
  have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast H.hk
  refine residualProfileSeq_antitone_and_nonneg n _ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) - c v j μ)) _ _ (coe_one_sub_two_mul_inv_card H · hμ)
    (fun j => NNReal.coe_nonneg _) (fun j => ?_) (sum_profile_gap_add_succ_le N fun v j => H.hac v j μ hμ) (fun j hj => ?_) j
  · have hb := card_mul_excess_le_sum N (a - c) j (one_pos.trans hμ.1) H.hk
    rw [← coe_one_sub_two_mul_inv_card H j hμ, ← mul_assoc, mul_sub, mul_one, mul_left_comm, mul_inv_cancel₀ (by linarith : (0 : ℝ) < N.card).ne', mul_one] at hb
    simp only [Pi.sub_apply, NNReal.coe_sub (H.hac _ j μ hμ).1] at hb
    exact le_of_mul_le_mul_left hb (by linarith)
  · obtain ⟨h1, h2⟩ := ScaledDiagonalScores.diagonal_score_and_profiles_zero_of_ge (N := N) H.ha H.hc hj hμ
    simp [h1, h2, cellWeightedDigitProfile, normalizedExcessWeight, not_lt.2 hj]

/-- Bounds the excess tail sum by the lower combined profile and identifies the residual profile with the real sequence. -/
theorem excessTail_le_lowerCombined_and_coe_eq (H : PiecewiseProfileHypothesis N n a c U ω) {μ : ℝ} (hμ : μ ∈ openDigitInterval p) (j : ℕ) :
    ((N.card : ℝ≥0)⁻¹ * cellWeightedDigitProfile U (normalizedExcessWeight N n ω) j μ + ∑ m ∈ (Finset.range n).filter (j < ·), cellWeightedDigitProfile U (normalizedExcessWeight N n ω) m μ) ≤ lowerFourierDigitProfile N a c j μ ∧
      ((residualDigitProfile N n a c U (normalizedExcessWeight N n ω)) j μ : ℝ) = residualProfileSeq n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (scaledDiagonalScore N (a - c) j μ : ℝ)) (fun j => (cellWeightedDigitProfile U (normalizedExcessWeight N n ω) j μ : ℝ)) j := by
  have hr := (profileResidualSeq_antitone_and_nonneg H hμ j).2
  unfold residualProfileSeq at hr ⊢
  refine ⟨?_, ?_⟩
  · rw [← NNReal.coe_le_coe, lowerCombinedProfile_coe_eq j hμ]
    push_cast
    linarith
  · unfold residualDigitProfile
    rw [NNReal.coe_sub_def, lowerCombinedProfile_coe_eq j hμ]
    push_cast
    rw [max_eq_left (by linarith)]
    ring

theorem reconstructed_add_scaled_eq_lower (H : PiecewiseProfileHypothesis N n a c U ω) {μ : ℝ} (hμ : μ ∈ openDigitInterval p) (j : ℕ) :
    profileWithDigitWeightTail n U (normalizedExcessWeight N n ω) (residualDigitProfile N n a c U (normalizedExcessWeight N n ω)) j μ + (N.card : ℝ≥0)⁻¹ * cellWeightedDigitProfile U (normalizedExcessWeight N n ω) j μ =
      lowerFourierDigitProfile N a c j μ := by
  unfold profileWithDigitWeightTail residualDigitProfile
  rw [add_assoc, add_comm _ (_ * _), tsub_add_cancel_of_le (excessTail_le_lowerCombined_and_coe_eq H hμ j).1]

/-- Proves that the residual digit profile is a bounded decreasing digit profile of depth n. -/
theorem residualDigitProfile_boundedDecreasing (H : PiecewiseProfileHypothesis N n a c U ω) (hMeasurableCells : ∀ i, MeasurableSet (U i)) :
    IsBoundedDecreasingDigitProfile n (residualDigitProfile N n a c U (normalizedExcessWeight N n ω)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, hz⟩ := lower_fourier_profile_bounded_decreasing (N := N) H.hW H.ha H.hc H.hac
  have hw m : Measurable (cellWeightedDigitProfile U (normalizedExcessWeight N n ω) m) :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_real_toNNReal.indicator (hMeasurableCells i))
  refine ⟨fun j => (hm j).sub ((measurable_const.mul (hw j)).add (Finset.measurable_sum _ fun m _ => hw m)),
    ⟨B, fun j μ => tsub_le_self.trans (hB j μ)⟩, fun j μ => ?_, fun j hj => funext fun μ => by simp [residualDigitProfile, hz j hj]⟩
  by_cases hμ : μ ∈ openDigitInterval p
  · rw [← NNReal.coe_le_coe, (excessTail_le_lowerCombined_and_coe_eq H hμ (j + 1)).2, (excessTail_le_lowerCombined_and_coe_eq H hμ j).2]
    exact (profileResidualSeq_antitone_and_nonneg H hμ j).1
  · simp [residualDigitProfile, lowerFourierDigitProfile, restrictToDigitInterval, Set.indicator_of_notMem hμ]

theorem sum_product_step_basis_eq_tail_add {γ : ℕ → ι → ℝ≥0} (hγ : ∀ m, n ≤ m → γ m = 0) {φ X : ℕ → ℝ → ℝ≥0} (t : ℝ≥0)
    (f : Set ℝ → ℕ → ℕ → ℝ → ℝ≥0)
    (hf : ∀ V m j, f V m j = if j < m then restrictedIdentityWeight V else if j = m then t • restrictedIdentityWeight V else 0)
    (hX : ∀ j, ∀ μ ∈ openDigitInterval p, X j μ = profileWithDigitWeightTail n U γ φ j μ + t * cellWeightedDigitProfile U γ j μ) (i : ℕ) :
    restrictToDigitInterval p (X i) = ∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 • restrictToDigitInterval p (f (U q.2) q.1 i) + restrictToDigitInterval p (φ i) := by
  classical
  funext μ
  by_cases hμ : μ ∈ openDigitInterval p
  · have inner : ∀ m, ∑ i' : ι, γ m i' * f (U i') m i μ =
        (if i < m then cellWeightedDigitProfile U γ m μ else 0) + (if i = m then t * cellWeightedDigitProfile U γ m μ else 0) := by
      intro m
      simp [hf]
      · by_cases h2 : i = m
        · subst h2
          simp [cellWeightedDigitProfile, Finset.mul_sum, smul_eq_mul, mul_left_comm]
        aesop
    simp only [restrictToDigitInterval, Set.indicator_of_mem hμ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hX i μ hμ,
      profileWithDigitWeightTail]
    rw [Finset.sum_product, Finset.sum_congr rfl fun m _ => inner m, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_ite_eq,
      add_comm _ (φ i μ), ← add_assoc]
    split_ifs with h
    · rfl
    · simp [cellWeightedDigitProfile, hγ i (by simp_all)]
  · simp [restrictToDigitInterval, hμ]

theorem restrict_upper_add_lower_eq_sum (H : PiecewiseProfileHypothesis N n a c U ω) (i : ℕ) :
    restrictToDigitInterval p (upperFourierDigitProfile N a c i) + restrictToDigitInterval p (lowerFourierDigitProfile N a c i) =
      ∑ v ∈ N, (restrictToDigitInterval p (a v i) + restrictToDigitInterval p (c v i)) := by
  funext μ
  by_cases hμ : μ ∈ openDigitInterval p
  · simp [restrictToDigitInterval, Set.indicator_of_mem hμ, fourier_profiles_add_eq_input_mass H.ha H.hc H.hac i μ hμ]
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


variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}

omit [W.IsDense] in
/-- Proves Pythagorean additivity of squared radial norms for lattice convolutions of independent centered filtrations. -/
theorem radialNorm_sq_conv_of_indep [W.IsDense] {Γ Δ : Type} {Z₁ : DigitSampleSpace → Γ} {Z₂ : DigitSampleSpace → Δ} (hi : Indep Z₁ Z₂) {x y : W.M.F}
    (hx : IsNonpositiveOnFixedPoints x) (hx₁ : IsFixedOverVariable Z₁ x) (hy : IsFixedOverVariable Z₂ y) : radialNorm (x ⊞₂ y) ^ 2 = radialNorm x ^ 2 + radialNorm y ^ 2 := by
  have h := (box_product_identities_of_indep hi hx DigitCombination.replication_bound_zero (by simp_all) hx₁ (ShiftedLatticeFiltration.zero_fixed_by_stabilizer Z₁) hy
    (ShiftedLatticeFiltration.zero_fixed_by_stabilizer Z₂)).1
  aesop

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
    ⟨hW, ha, hc, hac, hk, parts_disjoint, hUc, fun v hv m i => by aesop⟩
  let γ := normalizedExcessWeight N n ω
  let φ := residualDigitProfile N n a c U γ
  have hγ m (hm : n ≤ m) : γ m = 0 := funext fun _ => ite_eq_right (not_lt.2 hm)
  have hφ : IsBoundedDecreasingDigitProfile n φ := residualDigitProfile_boundedDecreasing H hMeasurableCells
  have hUI i := hUc ▸ Set.subset_iUnion U i
  obtain ⟨hfin, -, heval, -⟩ := assembled_cell_kernel_properties S hW hk hE hMeasurableCells parts_disjoint hUI γ hγ hφ
  have hsplit := inv_node_card_le_one_sub_inv hk
  have hε := hsplit.trans tsub_le_self
  have hA := upper_fourier_profile_bounded_decreasing (N := N) hW ha hc hac
  have hC := lower_fourier_profile_bounded_decreasing (N := N) hW ha hc hac
  have hCA i μ hμ := (fourier_profiles_interleave (N := N) hW ha hc hac i μ hμ).1
  have hup j μ (hμ : μ ∈ openDigitInterval p) : upperFourierDigitProfile N a c j μ =
      profileWithDigitWeightTail n U γ φ j μ + (1 - (N.card : ℝ≥0)⁻¹) * cellWeightedDigitProfile U γ j μ := by
    have e2 := congrArg NNReal.toReal (reconstructed_add_scaled_eq_lower H hμ j)
    apply NNReal.eq
    push_cast [NNReal.coe_sub hε, FourierProfileStability.coe_upper_fourier_profile_of_mem j hμ, lowerCombinedProfile_coe_eq j hμ] at e2 ⊢
    linarith [coe_one_sub_two_mul_inv_card H j hμ]
  let t := Finset.range n ×ˢ (Finset.univ : Finset ι)
  have ht {q} : q ∈ t → q.1 < n := by aesop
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
    · exact tsub_eq_of_eq_add (by rw [hup m μ hμ, add_assoc, ← add_mul, tsub_add_cancel_of_le hε, one_mul])
    · exact reconstructed_add_scaled_eq_lower H hμ m
  have hfix s : IsFixedOverVariable Z (realPlaceFourierKernel p N y s) := by
    refine FlatWindowPairing.projective_conv_fixed_by_stabilizer (fun v hv => ?_) _
    aesop
  have hRep := @FiniteGradedFamilyFiltration.projective_assembly_replication_fixed p _ W _ D S n E₁ E₂
  have hPairingZero {b d} hb hd s {x : W.M.F} (hx : IsFixedOverVariable Z x) :=
    let h := @hRep b d hb hd hE s
    (cone_pairing_comm x _).trans (pairing_eq_zero_of_indep integerNodeProjectiveConv h.1 h.2 hx)
  refine ⟨γ, φ, hγ, hφ, fun m μ hμ => ⟨scaled_excessStepProfile_eq_excess H m hμ, reconstructed_add_scaled_eq_lower H hμ m⟩,
    hfin.box (prime_point_complex_kernel_properties N y).fin, fun s => ?_, fun s => ?_⟩
  · rw [eval_box_of_inner_le]
    all_goals rw [hEval, prime_point_complex_kernel_eval]
    rw [cone_pairing_comm, hPairingZero hA hC s (hfix s), cone_pairing_comm]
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
  have hLowerStep q (hq : q ∈ t) := lower_split_profile_bounded_decreasing (hMeasurableCells q.2) (hUI q.2) (ht hq) hε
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
  rw [PartitionedFourierApproximation.tower_pairing_decomp t (fun q => γ q.1 q.2) hA hφ (fun q hq => dw (hUpperStep q hq))
      (sum_product_step_basis_eq_tail_add hγ _ (fun V m => upperSplitDigitProfile V m (N.card : ℝ≥0)⁻¹) (fun _ _ _ => rfl) hup),
    PartitionedFourierApproximation.tower_pairing_decomp t (fun q => γ q.1 q.2) hC hφ (fun q hq => dw (hLowerStep q hq))
      (sum_product_step_basis_eq_tail_add hγ _ (fun V m => lowerSplitDigitProfile V m (N.card : ℝ≥0)⁻¹) (fun _ _ _ => rfl)
        fun j μ hμ => (reconstructed_add_scaled_eq_lower H hμ j).symm),
    add_add_add_comm, hResidualPairing, ← Finset.sum_add_distrib]
  simp_rw [← mul_add]
  gcongr 3 with q hq
  · by_cases h0 : γ q.1 q.2 = 0
    · simp_all
    gcongr 1
    rw [← pairing_projective_digit_pair_same S hA (hUpperStep q hq) hC (hLowerStep q hq) hCA (fun i μ _ => lower_split_profile_le_upper hsplit i μ) hE s]
    refine fourier_profile_pairing_le_kernel_slope S hW (hMeasurableCells q.2) (hUI q.2) (ht hq) hk hE ha hc hac
      (fun v => ω v q.1 q.2) (fun v hv => H.hω v hv q.1 q.2) ?_ integerNodeProjectiveConv hy s
    intro μ hμ
    have hp := one_pos.trans (hUI q.2 hμ).1
    rw [excess_sub_eq_piecewiseExcessCoeff_mul N H.hω _ _ hp hμ]
    refine mul_pos (pos_iff_ne_zero.2 fun h => h0 ?_) (Real.toNNReal_pos.2 hp)
    simp [γ, normalizedExcessWeight, h]
  · simp [filtration_objective_const, Finset.sum_map, ProjectiveDigit.invFun_prime_field_point_apply]
    gcongr 1 with w hw
    rw [cone_pairing_comm, ← projective_digit_pair_diag_eq_zero_index S hφ hE w]
    refine (le_of_eq ?_).trans (pairing_sum_le_pairing_box _ _ _)
    simp [cone_pairing_comm (projectiveDigitPair S n φ φ E₁ E₂ w), pairing_projective_digit_pair_same S (ha w) hφ (hc w) hφ (fun i μ hμ => (hac w i μ hμ).1)
   (fun _ _ _ => le_rfl) hE w, hPairingZero hφ hφ w (hy w hw), add_zero]
  · simpa only [← prime_point_complex_kernel_eval N y s, norm_completed_filtration_eval, cone_box_comm,
      Finset.sum_eq_zero (fun v _ => Finset.sum_eq_zero fun w hw => hPairingZero (ha v) (hc v) v (hy w hw)), add_zero] using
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
    (ha' : IsBoundedDecreasingDigitProfile n a') (hc' : IsBoundedDecreasingDigitProfile n c') (hE : IsLocallyUniform (commonRefinement E₁ E₂)) v :
    dist (projectiveDigitPair S n a c E₁ E₂ v) (projectiveDigitPair S n a' c' E₁ E₂ v) ≤ √(submoduleDimensionGap p n a a') + √(submoduleDimensionGap p n c c') := by
  have hl := (projective_pair_uniform_and_equivalent (p := p) hE v).1
  have h2 := dist_sq_assemble_prime_power S hc hc' hl.snd
  refine (MetricCone.dist_box_le_sum_dist _ _ _ _).trans (add_le_add ?_ ?_)
  · rw [← (dist_sq_assemble_prime_power S ha ha' hl.joint_uniform_fst), Real.sqrt_sq dist_nonneg]
  · rw [← h2, Real.sqrt_sq dist_nonneg]

/-- Evaluates the squared radial norm of a pair digit filtration convolved with an independent Fourier kernel. -/
private theorem radialNorm_sq_pairDigit_conv_kernel {A C : ℕ → ℝ → ℝ≥0} (hA : IsBoundedDecreasingDigitProfile n A) (hC : IsBoundedDecreasingDigitProfile n C)
    (hCA : ∀ i, ∀ μ ∈ openDigitInterval p, C i μ ≤ A i μ) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {Δ : Type} {Z : DigitSampleSpace → Δ}
    (integerNodeProjectiveConv : Indep (commonRefinement E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedOverVariable Z (y v))
    s :
    radialNorm (projectiveDigitPair S n A C E₁ E₂ s ⊞₂ realPlaceFourierKernel p N y s) ^ 2 = limitTowerPairing p n A A + limitTowerPairing p n C C + radialNorm (realPlaceFourierKernel p N y s) ^ 2 := by
  obtain ⟨h1, h2⟩ := FiniteGradedFamilyFiltration.projective_assembly_replication_fixed S hA hC hE s
  rw [ProjectiveProfileDecomposition.radialNorm_sq_conv_of_indep integerNodeProjectiveConv h1 h2 (by
    refine FlatWindowPairing.projective_conv_fixed_by_stabilizer (fun v statusFlagWeight => ?_) _
    aesop), ← cone_pairing_self, pairing_projective_digit_pair_same S hA hA hC hC hCA hCA hE s]

private theorem profileL2Sq_le_of_pointwise_sub_le {a a' : ℕ → ℝ → ℝ≥0} {δ : ℝ}
    (h : ∀ m, ∀ μ ∈ openDigitInterval p, |(a m μ : ℝ) - a' m μ| ≤ δ) : submoduleDimensionGap p n a a' ≤ n * δ ^ 2 * (logDigitMeasure p).real (openDigitInterval p) := by
  have key i : digitWeightDistSq p (restrictToDigitInterval p (a i)) (restrictToDigitInterval p (a' i)) ≤ δ ^ 2 * (logDigitMeasure p).real (openDigitInterval p) := by
    rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ measurable_set_digit_interval]
    refine integral_mono_of_nonneg (.of_forall fun μ => sq_nonneg _) ((integrable_const _).indicator measurable_set_digit_interval) (.of_forall fun μ => ?_)
    by_cases hμ : μ ∈ openDigitInterval p
    · simp [restrictToDigitInterval, Set.indicator_of_mem hμ]
      nlinarith [abs_le.1 (h i μ hμ)]
    · simp [restrictToDigitInterval, Set.indicator_of_notMem hμ]
  exact (Finset.sum_le_sum fun i _ => key i).trans (by simp [mul_assoc])

/-- Bounds the squared distance between the Fourier kernel of pair digit filtrations and its combined-profile approximation. -/
theorem dist_sq_fourierKernel_pairDigit_le (hW : HasExplicitDigitIntervalCriteria) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v))
    (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v)) (hac : ∀ v i, ∀ μ ∈ openDigitInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {Δ : Type} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Indep (commonRefinement E₁ E₂) Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedOverVariable Z (y v)) (s : OnePoint (ZMod p)) :
    dist (realPlaceFourierKernel p N (fun v => projectiveDigitPair S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
        (projectiveDigitPair S n (upperFourierDigitProfile N a c) (lowerFourierDigitProfile N a c) E₁ E₂ s ⊞₂ realPlaceFourierKernel p N y s) ^ 2 ≤ fourierProfileEnergyGap p n N a c := open Function CompletedFamilyFiltration in by
  obtain ⟨K, hK⟩ := exists_fourier_profile_stability_bound (N := N) hW ha hc hac
  set L : ℝ := (logDigitMeasure p).real (openDigitInterval p)
  set D : ℝ := dist (realPlaceFourierKernel p N (fun v => projectiveDigitPair S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
    (projectiveDigitPair S n (upperFourierDigitProfile N a c) (lowerFourierDigitProfile N a c) E₁ E₂ s ⊞₂ realPlaceFourierKernel p N y s) with hD
  have key : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ t : ℝ, 0 ≤ t ∧ t ^ 2 ≤ fourierProfileEnergyGap p n N a c + K * δ ∧
      D ≤ (N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) + t + 2 * √(K * δ) := by
    intro δ hδ hδ1
    obtain ⟨ι, hι, U, a', c', hMeasurableCells, parts_disjoint, hUc, -, hst, hint, hLocalPairingEstimate, -, hconst, -⟩ :=
      exists_piecewise_linear_gap_approx (p := p) (n := n) hW ha hc hac hδ (κ := Empty) Empty.elim (fun k => k.elim)
    choose ha' hc' using hst
    obtain ⟨γ, φ, hγ, hφ, -, hfin, hev, hnorm⟩ :=
      exists_piecewise_projective_decomp S hW ha' hc' hint hk hE hMeasurableCells parts_disjoint hUc (fun v _ m i => hconst v m i) integerNodeProjectiveConv hy
    obtain ⟨hsfin, -, -, hP⟩ := assembled_cell_kernel_properties S hW hk hE hMeasurableCells parts_disjoint (fun i => hUc ▸ Set.subset_iUnion U i) γ hγ hφ
    have hX := (hnorm s).trans ((add_le_add_left (hP _ _) _).trans (objective_add_le_box _ _ hsfin (prime_point_complex_kernel_properties N y).fin))
    have H' := prime_point_complex_kernel_properties N fun v => projectiveDigitPair S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v
    have h1 := H'.two_objective_sub_norm_sq_le hfin
    rw [← norm_completed_filtration_eval (s := primePointEmbedding p s), hev s, ← norm_completed_filtration_eval (s := primePointEmbedding p s),
      prime_point_complex_kernel_eval] at h1
    have hU := real_kernel_norm_sq_le_profile_energy S ha' hc' (fun v i μ hμ => (hint v i μ hμ).1) hE integerNodeProjectiveConv hy s
    rw [← fourier_profile_energy_split hW ha' hc' hint] at hU
    have hA' := upper_fourier_profile_bounded_decreasing (N := N) hW ha' hc' hint
    have hC' := lower_fourier_profile_bounded_decreasing (N := N) hW ha' hc' hint
    have hT' := radialNorm_sq_pairDigit_conv_kernel S hA' hC' (fun i μ hμ => (fourier_profiles_interleave (N := N) hW ha' hc' hint i μ hμ).1) hE integerNodeProjectiveConv hy s
    obtain ⟨hMin, hKA, hKC⟩ := hK δ hδ hδ1 a' c' ha' hc' hint hLocalPairingEstimate
    refine ⟨_, dist_nonneg, ?_, (dist_triangle4 _ (realPlaceFourierKernel p N (fun v => projectiveDigitPair S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
      (projectiveDigitPair S n (upperFourierDigitProfile N a' c') (lowerFourierDigitProfile N a' c') E₁ E₂ s ⊞₂ realPlaceFourierKernel p N y s) _).trans
        (add_le_add_three ?_ le_rfl ?_)⟩
    · rw [dist_comm, ← hev s, ← prime_point_complex_kernel_eval]
      refine (pow_le_pow_left₀ dist_nonneg (dist_triple_fiber_scaled_le _ _ _) 2).trans ?_
      linarith [(abs_le.1 hMin).2]
    · rw [← prime_point_complex_kernel_eval, ← prime_point_complex_kernel_eval]
      refine (dist_triple_fiber_scaled_le _ _ _).trans (((prime_point_complex_kernel_properties N fun v => projectiveDigitPair S n (a v) (c v) E₁ E₂ v ⊞₂ y v).dist_le_of_near_minimizers H').trans ?_)
      rw [Finset.sum_map]
      simp only [ProjectiveDigit.invFun_prime_field_point_apply]
      refine (Finset.sum_le_card_nsmul _ _ _ fun v _ => ?_).trans_eq (nsmul_eq_mul _ _)
      refine (MetricCone.dist_box_le_sum_dist _ _ _ _).trans ?_
      rw [dist_self, add_zero, two_mul]
      exact (dist_pairDigitFiltration_le_sqrt_l2 S (ha v) (hc v) (ha' v) (hc' v) hE v).trans <| add_le_add
        (Real.sqrt_le_sqrt (profileL2Sq_le_of_pointwise_sub_le fun m μ hμ => (hLocalPairingEstimate v m μ hμ).1))
        (Real.sqrt_le_sqrt (profileL2Sq_le_of_pointwise_sub_le fun m μ hμ => (hLocalPairingEstimate v m μ hμ).2))
    · refine (MetricCone.dist_box_le_sum_dist _ _ _ _).trans ?_
      rw [dist_self, add_zero, two_mul]
      refine (dist_pairDigitFiltration_le_sqrt_l2 S hA' hC' (upper_fourier_profile_bounded_decreasing hW ha hc hac) (lower_fourier_profile_bounded_decreasing hW ha hc hac) hE s).trans ?_
      bound
  have hFc : Continuous fun δ : ℝ => max (D - ((N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) + 2 * √(K * δ))) 0 ^ 2 - K * δ := by
    fun_prop
  refine le_of_tendsto ((hFc.tendsto' 0 _ (by simp [max_eq_left (show 0 ≤ D from dist_nonneg)])).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
  obtain ⟨t, ht0, ht, hle⟩ := key δ hδ.1 hδ.2.le
  rw [sub_le_iff_le_add]
  exact (pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) ht0) 2).trans ht


private theorem assemblePrimePower_congr_on_interval {a b : ℕ → ℝ → ℝ≥0} (h : ∀ m, ∀ μ ∈ openDigitInterval p, a m μ = b m μ) E :
    assemblePrimePowerDigitFiltration S n a E = assemblePrimePowerDigitFiltration S n b E := by
  unfold assemblePrimePowerDigitFiltration
  congr 1
  funext m
  congr 1
  funext μ
  simp [restrictToDigitInterval, Set.indicator]
  aesop

private theorem pairDigitFiltration_congr_on_interval {a b c e : ℕ → ℝ → ℝ≥0} (hab : ∀ m, ∀ μ ∈ openDigitInterval p, a m μ = b m μ)
    (hce : ∀ m, ∀ μ ∈ openDigitInterval p, c m μ = e m μ) v :
    projectiveDigitPair S n a c E₁ E₂ v = projectiveDigitPair S n b e E₁ E₂ v := by
  simp only [projectiveDigitPair, (funext (assemblePrimePower_congr_on_interval S hab)), (funext (assemblePrimePower_congr_on_interval S hce))]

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
  have hIndexPos : (N.card : ℝ≥0) ≠ 0 := by positivity
  rw [← smul_inv_smul₀ hIndexPos (upperFourierDigitProfile N (fun _ => a) (fun _ => c)), ← smul_inv_smul₀ hIndexPos (lowerFourierDigitProfile N (fun _ => a) (fun _ => c)), ProjectiveAssemblyLinearity.projective_assembly_smul_profiles S (ProjectiveAssemblyLinearity.bounded_decreasing_smul_profile (upper_fourier_profile_bounded_decreasing (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)) _) (ProjectiveAssemblyLinearity.bounded_decreasing_smul_profile (lower_fourier_profile_bounded_decreasing (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)) _) hE]
  congr 1
  refine pairDigitFiltration_congr_on_interval S (fun m μ hμ => ?_) (fun m μ hμ => ?_) s
  · simp_all
  simp_all



variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : DigitSampleSpace → σ → ZMod (p ^ n)}

private theorem assemblePrimePower_eq_restrict a E :
    assemblePrimePowerDigitFiltration S n a E = assemblePrimePowerDigitFiltration S n (fun m => restrictToDigitInterval p (a m)) E := by
  have h m : restrictToDigitInterval p (a m - a (m + 1)) = restrictToDigitInterval p (restrictToDigitInterval p (a m) - restrictToDigitInterval p (a (m + 1))) := by
    funext μ
    simp [restrictToDigitInterval, Set.indicator]
    aesop
  unfold assemblePrimePowerDigitFiltration
  simp_all

private abbrev RemainingCoordinates (α γ : σ) : Type := {β : σ // β ≠ α ∧ β ≠ γ}

private theorem multiDigitFiltration_split_pair (hA : ∀ β, IsBoundedDecreasingDigitProfile n (A β)) {α γ : σ} (hαγ : α ≠ γ) {G : DigitSampleSpace → σ → ZMod (p ^ n)}
    (hG : IsLocallyUniform G) :
    assembleDigitBox S n A G = (assemblePrimePowerDigitFiltration S n (A α) (fun ω => G ω α) ⊞₂ assemblePrimePowerDigitFiltration S n (A γ) (fun ω => G ω γ)) ⊞₂
      assembleDigitBox S n (fun β : RemainingCoordinates α γ => A β) (fun ω β => G ω β) := by
  obtain ⟨ℒ, hL, hmem, -, -⟩ := S.exists_flat_cone_orthogonal_digit_parts (E := fun β ω => G ω β) hG
  have hu := fun β => hmem β _ (prime_power_assembly_mem_cone S (hA β))
  have huniv : (Finset.univ : Finset σ) =
      insert α (insert γ (Finset.univ.map (Function.Embedding.subtype _ : RemainingCoordinates α γ ↪ σ))) := by
    ext β
    by_cases h1 : β = α
    · simp_all
    by_cases h2 : β = γ
    · simp_all
    simp_all
  simp [assembleDigitBox]
  rw [huniv, finset_box_fold_insert_of_mem_cone hL (by simp_all) (fun i _ => hu i), finset_box_fold_insert_of_mem_cone hL (by simp) (fun i _ => hu i),
    hL.finset_box_map_embedding _ (fun i _ => hu _), ← hL.box_assoc_on_compatible_points (hu α) (hu γ) (hL.finset_box_fold_mem_cone fun i _ => hu _)]
  rfl

private theorem uniform_update_shear (hF : IsLocallyUniform F) {α γ : σ} (hαγ : α ≠ γ) c :
    IsLocallyUniform fun ω => Function.update (F ω) α (F ω α + c * F ω γ) := by
  let e : (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) :=
    { toFun := fun g => Function.update g α (g α + c * g γ)
      invFun := fun g => Function.update g α (g α - c * g γ)
      left_inv := fun g => by
        funext β
        by_cases h : β = α
        · rw [h]
          simp [Function.update_of_ne hαγ.symm]
        · simp [Function.update_of_ne h]
      right_inv := fun g => by
        funext β
        by_cases h : β = α
        · rw [h]
          simp [Function.update_of_ne hαγ.symm]
        · simp [Function.update_of_ne h] }
  exact DigitProbabilityLemmas.locally_uniform_comp_equiv hF e

private theorem multiDigitFiltration_shear_split {B : σ → ℕ → ℝ → ℝ≥0} (hB : ∀ β, IsBoundedDecreasingDigitProfile n (B β)) (hF : IsLocallyUniform F) {α γ : σ}
    (hαγ : α ≠ γ) (v : ZMod p) :
    assembleDigitBox S n B (fun ω => Function.update (F ω) α
      (projectiveLinearDigit (fun ω' => F ω' α) (fun ω' => F ω' γ) (v : OnePoint (ZMod p)) ω)) =
      projectiveDigitPair S n (B α) (B γ) (fun ω => F ω α) (fun ω => F ω γ) v ⊞₂
        assembleDigitBox S n (fun β : RemainingCoordinates α γ => B β) fun ω β => F ω β := by
  have hl : ∀ ω, projectiveLinearDigit (fun ω' => F ω' α) (fun ω' => F ω' γ) (v : OnePoint (ZMod p)) ω =
      F ω α + ((v.val : ℕ) : ZMod (p ^ n)) * F ω γ := by bound
  simp only [hl]
  rw [multiDigitFiltration_split_pair S hB hαγ (uniform_update_shear hF hαγ ((v.val : ℕ) : ZMod (p ^ n)))]
  simp only [Function.update_self, Function.update_of_ne hαγ.symm]
  have hr : (fun ω (β : RemainingCoordinates α γ) => Function.update (F ω) α (F ω α + ((v.val : ℕ) : ZMod (p ^ n)) * F ω γ) β) =
      fun ω (β : RemainingCoordinates α γ) => F ω β := by
    aesop
  rw [hr]
  rfl

private theorem restrict_update_pair_restrict {α γ : σ} a' c' (β : σ) (i : ℕ) :
    restrictToDigitInterval p (Function.update (Function.update A α (fun m => restrictToDigitInterval p (a' m))) γ
      (fun m => restrictToDigitInterval p (c' m)) β i) = restrictToDigitInterval p (Function.update (Function.update A α a') γ c' β i) := by
  simp [Function.update_apply]
  split_ifs <;> simp [restrictToDigitInterval, Set.indicator_indicator]

theorem multiDigit_update_pair_restrict {α γ : σ} (a' c' : ℕ → ℝ → ℝ≥0) (G : DigitSampleSpace → σ → ZMod (p ^ n)) :
    assembleDigitBox S n (Function.update (Function.update A α a') γ c') G =
      assembleDigitBox S n (Function.update (Function.update A α (fun m => restrictToDigitInterval p (a' m))) γ
        (fun m => restrictToDigitInterval p (c' m))) G := by
  unfold assembleDigitBox
  congr 1
  funext β
  rw [assemblePrimePower_eq_restrict S, assemblePrimePower_eq_restrict S (Function.update (Function.update A α _) γ _ β)]
  simp [restrict_update_pair_restrict]

theorem boundedDecreasing_update_pair_restrict (hA : ∀ β, IsBoundedDecreasingDigitProfile n (A β)) {α γ : σ} {a' c' : ℕ → ℝ → ℝ≥0}
    (ha' : IsBoundedDecreasingDigitProfile n fun m => restrictToDigitInterval p (a' m)) (hc' : IsBoundedDecreasingDigitProfile n fun m => restrictToDigitInterval p (c' m)) (β : σ) :
    IsBoundedDecreasingDigitProfile n (Function.update (Function.update A α (fun m => restrictToDigitInterval p (a' m))) γ
      (fun m => restrictToDigitInterval p (c' m)) β) := by
  grind

private theorem kernel_shift_core (hW : HasExplicitDigitIntervalCriteria) (hA : ∀ β, IsBoundedDecreasingDigitProfile n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ openDigitInterval p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ openDigitInterval p, A α m μ = A γ m μ ∨
      (2 * μ / N.card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hN : ∀ v ∈ N, v ≠ OnePoint.infty) (hF : IsLocallyUniform F) {Δ : Type} {Z : DigitSampleSpace → Δ} (hZ : Indep F Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedOverVariable Z (y v)) s {G : DigitSampleSpace → σ → ZMod (p ^ n)}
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
    · aesop
    · aesop
    aesop
  have hE := DigitProbabilityLemmas.locally_uniform_snd_of_pair hu
  have hO := DigitProbabilityLemmas.locally_uniform_fst_of_pair hu
  have hind :=
    (Indep.box_assoc_on_compatible_points (hZ.symm.mono (fun _ _ e => e) (fun ω ω' e => by simp_all))
      (locally_uniform_pair_iff.1 hu).2.2).1.symm
  have hA' : ∀ β : RemainingCoordinates α γ, IsBoundedDecreasingDigitProfile n (A β) := by simp_all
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
    | infty => simp_all
    | coe v =>
      rw [multiDigitFiltration_shear_split S hA hF hαγ v]
      obtain ⟨h1, h2⟩ := FiniteGradedFamilyFiltration.projective_assembly_replication_fixed S (hA α) (hA γ) hE (v : OnePoint (ZMod p))
      exact (box_dist_assoc_of_indep hind h1 h2 hR (hyf _ hv)).2.symm
  have hc := fourierKernel_pairDigit_eq_shifted_smul S hW (hA α) (hA γ) hac hk hd hE hind
    (y := fun v => (assembleDigitBox S n (fun β : RemainingCoordinates α γ => A β) fun ω β => F ω β) ⊞₂ y v)
    (fun v hv => HasIteratedValuationContraction.stabilizer_fixed_box hR (hyf v hv)) s
  rw [ProjectiveDigit.fiber_congr_on_finset N _ hL, hc, real_kernel_box_indep_translate N (hZ.mono (fun ω ω' e => by simp_all) (fun _ _ e => e)) ((digit_box_replication_family S hA').replication_bound _ hO) hfix hy]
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
  · simp [Function.update_of_ne hαγ]
    grind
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
  rw [radial_norm_sq_box, (pairing_eq_zero_of_indep (integerNodeProjectiveConv.mono (fun ω ω' e => by simp [projectiveLinearDigit, e]) (fun _ _ e => e)) (((digit_box_replication_family S hB).replication_bound _ hU).smul (N.card : ℝ≥0)) (HasIteratedValuationContraction.stabilizer_fixed_smul (digit_box_stabilizer_fixed S hB hU) _)
    (PairedFiltrationComparison.fourier_kernel_fixed_over_variable hy (s : OnePoint (ZMod p)))), radial_norm_smul, mul_pow, ← FiniteGradedFamilyFiltration.filtration_self_pairing_eq_norm_sq, pairing_digit_box_eq_sum S hB hB hU]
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

theorem uniform_comp_swap (hF : IsLocallyUniform F) (α γ : σ) : IsLocallyUniform fun ω β => F ω (Equiv.swap α γ β) := by
  let e : (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) :=
    { toFun := fun g β => g (Equiv.swap α γ β)
      invFun := fun g β => g (Equiv.swap α γ β)
      left_inv := fun g => by funext β
                              simp
      right_inv := fun g => by funext β
                               simp }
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
    have hr : (fun ω (β : RemainingCoordinates α γ) => F ω (Equiv.swap α γ β)) = fun ω (β : RemainingCoordinates α γ) => F ω β := by
      aesop
    aesop

end ShuktaAnalysis.Cone.InftyFourierShear
end
end
end
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ProfileShiftEnergy

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D)
  {n : ℕ} {T exclSet lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

open Fintype ProjectiveDigit Int in
/-- Establishes the norm and approximation estimates for the Fourier kernel of a sheared digit-filtration family. -/
theorem sheared_family_fourierKernel_estimate (hW : HasExplicitDigitIntervalCriteria) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α)) (profile_le_max_bound : ∀ α m μ, (b α m μ : ℝ) ≤ exclSet)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (hInftyNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (profile_gap_bounds : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ exclSet)
    (E : Option (σ₀ ⊕ σ₁) → DigitSampleSpace → ZMod (p ^ n)) (hE : IsLocallyUniform fun ω α ↦ E α ω) :
    let x := shearedDigitFiltration S n b E none (some (.inr j))
    (∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') ∧ (∀ s : ℤ, radialNorm (x s) ^ 2 = sumConeSelfPairing p n b) ∧
    (∀ r, (N.card : ℝ) ^ 2 * sumConeSelfPairing p n b - 2 * N.card * restrictedProfileDiffSum p n (b none) (b (some (.inr j))) ≤
      radialNorm (realPlaceFourierKernel p N (extendFamilyToOnePoint x) r) ^ 2) ∧
    ∀ s : ℤ, dist (realPlaceFourierKernel p N (extendFamilyToOnePoint x) ((s : ZMod p) : OnePoint (ZMod p))) ((N.card : ℝ≥0) • x s) ≤
      2 * exclSet * T := open Function Cone Finset DigitProbability ShiftedLatticeFiltration WeightedDigitAssembly DigitFiltrationSynthesis in by
  generalize hk' : some (Sum.inr j) = k at hint profile_gap_bounds ⊢
  intro x
  have hik : none ≠ k := hk' ▸ nofun
  have hxs (s) : x s = assembleDigitBox S n b (fun ω α ↦ update (fun α ↦ E α ω) none (E none ω + s * E k ω) α) := by
    simp [x, shearedDigitFiltration, shearResidueTuple, update_apply, ite_apply]
  have hU (c) : IsLocallyUniform fun ω α ↦ update (fun α ↦ E α ω) none (E none ω + c * E k ω) α := by
    simpa [update_apply, ite_apply] using uniform_of_fiberwise_coordinate_update hE hik 1 c
  have hper (s s') (h : s ≡ s' [ZMOD p]) : x s = x s' := by
    obtain ⟨t, rfl⟩ := modEq_iff_add_fac.1 h
    rw [hxs, hxs, ← digit_box_eq_of_dominated_shear S hb hik 1 (fun m μ _ ↦ (hint m μ).2) 1 t (hU _)]
    simp [update_of_ne hik.symm, add_mul, add_assoc]
  have hIndexPos := three_pos.trans_le hk
  have hM := fun v (hv : v ∈ N) ↦ ne_of_mem_of_not_mem hv hInftyNotMemN
  have hI := indep_const_of_local hE.1
  have hd := fun m μ (_ : μ ∈ openDigitInterval p) ↦ or_iff_not_imp_left.2 fun h ↦ (profile_gap_bounds m μ (sub_ne_zero.2 (NNReal.coe_injective.ne h))).2
  refine ⟨hper, fun s ↦ by rw [hxs, ← cone_pairing_self, pairing_digit_box_eq_sum S hb hb (hU _)]; rfl, fun r ↦ ?_, fun s ↦ ?_⟩ <;> rw [fiber_congr_on_finset N _ ?_]
  · rw [norm_fiber_eq_of_coordinate N r (0 : ZMod p), radialNorm_sq_fourierKernel_multiDigit S hW hb hik (fun i μ _ ↦ hint i μ) hk hd hM hE hI (fun _ _ ↦ zero_fixed_by_stabilizer _), fiber_zero_family]
    conv_rhs => rw [← sub_add_cancel (∑ β, _) (sumConeSelfPairing p n b), sumConeSelfPairing, ← sum_sub_distrib, Fintype.sum_eq_add none k hik (by simp +contextual)]
    have hg := shift_energy_le_of_mismatch (p := p) hW hIndexPos hlo (hb none) (hb k) hint profile_gap_bounds
    field_simp at hg
    simp [update_of_ne hik, sumConeSelfPairing]
    nlinarith [mul_le_mul_of_nonneg_left hg N.card.cast_nonneg]
  rotate_left
  · rw [hper s (s : ZMod p).val (by simp [← ZMod.intCast_eq_intCast_iff]), fourierKernel_multiDigit_eq_shifted S hW hb hik (fun i μ _ ↦ hint i μ) hk hd hM hE hI (fun _ _ ↦ zero_fixed_by_stabilizer _), fiber_zero_family, box_zero_right, hxs, cast_natCast, dist_scale_cone_points, ← le_div_iff₀' (by positivity)]
    simp only [projectiveLinearDigit]
    have hst := isBoundedDecreasing_profileShift_pair hIndexPos hlo hlh (hb none) (hb k) hint profile_gap_bounds
    have he : 0 ≤ exclSet := by linarith
    apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    rw [dist_sq_digit_box_eq_sum S ?_ hb (hU _)] <;> simp only [update_apply]
    · refine (sum_le_sum fun β _ ↦ profile_dist_sq_le_of_pointwise_bound (C := hi / N.card) fun m μ ↦ ?_).trans ?_
      · have h := profileShift_bounds_and_mul_gap hIndexPos hlo hlh profile_gap_bounds m μ
        apply h.2.1.trans'
        have := NNReal.coe_sub (NNReal.coe_le_coe.1 ((le_add_of_nonneg_right (b k m μ).2).trans h.1))
        split_ifs <;> subst_vars <;> simp [this]
      · simp at hcard ⊢
        field_simp
        nlinarith [mul_le_mul hcard hn (by positivity) (by positivity), pow_le_pow_left₀ (by linarith) hhi 2]
    · intro β
      split_ifs
      exacts [hst.2, hst.1, hb β]
  all_goals
    intro v hv
    cases v using OnePoint.rec
    · cases hInftyNotMemN hv
    · simp [extendFamilyToOnePoint, hxs, projectiveLinearDigit]
end ShuktaAnalysis
end
end
section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations





end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.ProjectiveDerivativeLowerBound
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : DigitSampleSpace → ZMod (p ^ n)}

open PartitionedFourierApproximation FourierProfileStability in
theorem dist_pair_le {a₁ c₁ a₂ c₂ : ℕ → ℝ → ℝ≥0} (ha₁ : IsBoundedDecreasingDigitProfile n a₁) (hc₁ : IsBoundedDecreasingDigitProfile n c₁)
    (ha₂ : IsBoundedDecreasingDigitProfile n a₂) (hc₂ : IsBoundedDecreasingDigitProfile n c₂) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (s : OnePoint (ZMod p)) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ m, ∀ μ ∈ openDigitInterval p, |(a₁ m μ : ℝ) - a₂ m μ| ≤ δ ∧ |(c₁ m μ : ℝ) - c₂ m μ| ≤ δ) :
    dist (projectiveDigitPair S n a₁ c₁ E₁ E₂ s) (projectiveDigitPair S n a₂ c₂ E₁ E₂ s) ≤ √(2 * n * (logDigitMeasure p).real Set.univ) * δ := by
  rw [← Real.sqrt_sq hδ, ← Real.sqrt_mul' _ (sq_nonneg δ)]
  apply Real.le_sqrt_of_sq_le
  rw [projective_assembly_dist_sq S ha₁ hc₁ ha₂ hc₂ hE s]
  have hg {f g : ℕ → ℝ → ℝ≥0} (hfg : ∀ m, ∀ μ ∈ openDigitInterval p, |(f m μ : ℝ) - g m μ| ≤ δ) :=
    profile_dist_sq_le_of_pointwise_bound (n := n) (k := δ / 2) one_pos le_rfl fun m μ hμ => by simpa using hfg m μ hμ
  linarith [hg fun m μ hμ => (h m μ hμ).1, hg fun m μ hμ => (h m μ hμ).2]

theorem sum_dist_pairDigit_conv_le {a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ w, IsBoundedDecreasingDigitProfile n (a w))
    (hc : ∀ w, IsBoundedDecreasingDigitProfile n (c w)) (ha' : ∀ w, IsBoundedDecreasingDigitProfile n (a' w)) (hc' : ∀ w, IsBoundedDecreasingDigitProfile n (c' w))
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hExtensionProperty : ∀ w m, ∀ μ ∈ openDigitInterval p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ) (y : W.M.F) :
    ∑ w ∈ N, dist (projectiveDigitPair S n (a w) (c w) E₁ E₂ w ⊞₂ y) (projectiveDigitPair S n (a' w) (c' w) E₁ E₂ w ⊞₂ y) ≤
      N.card * (√(2 * n * (logDigitMeasure p).real Set.univ) * δ) := by
  simpa using Finset.sum_le_sum (s := N) fun w _ => (dist_box_same_right_le _ _ y).trans
    (dist_pair_le S (ha w) (hc w) (ha' w) (hc' w) hE w hδ (hExtensionProperty w))

open FourierProfileStability in
theorem combined_abs_sub_le {a₁ c₁ a₂ c₂ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {δ : ℝ} (m : ℕ) {μ : ℝ} (hμ : μ ∈ openDigitInterval p)
    (h : ∀ w, |(a₁ w m μ : ℝ) - a₂ w m μ| ≤ δ ∧ |(c₁ w m μ : ℝ) - c₂ w m μ| ≤ δ) :
    |(scaledDiagonalScore N (a₁ - c₁) m μ : ℝ) - scaledDiagonalScore N (a₂ - c₂) m μ| ≤ 2 * N.card * δ ∧
      |(upperFourierDigitProfile N a₁ c₁ m μ : ℝ) - upperFourierDigitProfile N a₂ c₂ m μ| ≤ 2 * N.card * δ ∧
      |(lowerFourierDigitProfile N a₁ c₁ m μ : ℝ) - lowerFourierDigitProfile N a₂ c₂ m μ| ≤ 2 * N.card * δ := by
  have hg : |(scaledDiagonalScore N (a₁ - c₁) m μ : ℝ) - scaledDiagonalScore N (a₂ - c₂) m μ| ≤ 2 * N.card * δ := by
    refine (abs_scaled_diagonal_sub_le_sum_abs _ _ m μ).trans ((Finset.sum_le_card_nsmul _ _ (2 * δ) fun v _ => ?_).trans_eq (by ring))
    simpa [two_mul] using
      (abs_nnreal_tsub_sub_le (a₂ v m μ) (c₂ v m μ) (a₁ v m μ) (c₁ v m μ)).trans (add_le_add (h v).1 (h v).2)
  have hS : |(∑ v ∈ N, ((a₁ v m μ : ℝ) + c₁ v m μ)) - ∑ v ∈ N, ((a₂ v m μ : ℝ) + c₂ v m μ)| ≤ 2 * N.card * δ := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (2 * δ) fun v _ => ?_).trans_eq (by ring))
    grind
  simp only [coe_upper_fourier_profile_of_mem m hμ, coe_lower_fourier_profile_of_mem m hμ]
  exact ⟨hg, by grind, by grind⟩

/-- Bounds the distance between combined-profile pair digit filtrations from pointwise profile perturbations. -/
theorem dist_combinedPairDigit_le_of_pointwise (hW : HasExplicitDigitIntervalCriteria) {a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}
    (ha : ∀ w, IsBoundedDecreasingDigitProfile n (a w)) (hc : ∀ w, IsBoundedDecreasingDigitProfile n (c w))
    (hac : ∀ w m, ∀ μ ∈ openDigitInterval p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ)
    (ha' : ∀ w, IsBoundedDecreasingDigitProfile n (a' w)) (hc' : ∀ w, IsBoundedDecreasingDigitProfile n (c' w))
    (hRatBezout : ∀ w m, ∀ μ ∈ openDigitInterval p, c' w m μ ≤ a' w m μ ∧ a' w (m + 1) μ ≤ c' w m μ)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hExtensionProperty : ∀ w m, ∀ μ ∈ openDigitInterval p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ)
    (s : OnePoint (ZMod p)) :
    dist (projectiveDigitPair S n (upperFourierDigitProfile N a c) (lowerFourierDigitProfile N a c) E₁ E₂ s) (projectiveDigitPair S n (upperFourierDigitProfile N a' c') (lowerFourierDigitProfile N a' c') E₁ E₂ s) ≤
      √(2 * n * (logDigitMeasure p).real Set.univ) * (2 * N.card * δ) :=
  dist_pair_le S (upper_fourier_profile_bounded_decreasing hW ha hc hac) (lower_fourier_profile_bounded_decreasing hW ha hc hac)
    (upper_fourier_profile_bounded_decreasing hW ha' hc' hRatBezout) (lower_fourier_profile_bounded_decreasing hW ha' hc' hRatBezout) hE s
    (by positivity) fun m μ hμ => (combined_abs_sub_le m hμ fun w => hExtensionProperty w m μ hμ).2



theorem mul_totalValuation_le_conePairing_diag {φ : ℕ → ℝ → ℝ≥0} (hφ : IsBoundedDecreasingDigitProfile n φ) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : DigitSampleSpace → Δ'} (hZ' : Indep L Z') :
    t * totalValuation p n φ ≤ conePairing (t • kernelPartitionFiltration W (commonRefinement L Z')) (projectiveDigitPair S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) := by
  rw [cone_pairing_smul_left, ← projective_digit_pair_diag_eq_zero_index S hφ hE v,
    paired_assembly_eq_box_of_adapted_basis S hφ hφ (fun m μ _ => ⟨le_rfl, hφ.2.2.1 m μ⟩) hE hF]
  apply mul_le_mul_of_nonneg_left _ t.2
  have hU := ProjectiveAssemblySupport.IsProjectiveAdaptedBasis.unitIntervalMeasure hF hE
  have hZ := Loc.commonRefinement hZ'.1 hZ'.2.1
  grw [← pairing_sum_le_pairing_box, pairing_joint_partition_eq_valuation S hφ hU.joint_uniform_fst hZ']
  rw [cone_pairing_comm]
  exact le_add_of_nonneg_right (assembled_pairing_nonneg S hφ hU.snd ((partitionFiltration_fixed_by_stabilizer hZ).fixed_over_finite_digits_of_local hZ))

/-- Proves the projective pairing lower bound for an elementary step profile supported on a narrow interval [lo, hi]. -/
theorem projPairing_elementaryStep_lower_bound (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {lo hi : ℝ}
    (hlo : 0 < lo) (hhi : 0 ≤ hi) (hSetContainedInBand : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (statusFlagWeight : v ∉ N) (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : DigitSampleSpace → Δ'}
    (hZ' : Indep L Z') :
    m * (t * digitWeightMass p (restrictedIdentityWeight U)) + ((min t hi.toNNReal : ℝ≥0) : ℝ) * digitWeightMass p (restrictedIdentityWeight U) *
        (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (t • kernelPartitionFiltration W (commonRefinement L Z')) (normalizedStepFourierKernel S n N U m E₁ E₂) := by
  have hL := (ProjectiveAssemblySupport.IsProjectiveAdaptedBasis.unitIntervalMeasure hF hE).joint_uniform_fst
  have hScale := assemble_prime_power_smul S PrimePowerMidpoints.bounded_unit_prefix_profile t hL
  rw [PrimePowerMidpoints.unit_prefix_partition S hW hL,
    show t • buildLocalModel n 1 = buildLocalModel n (fun _ => t) by
      ext i μ
      by_cases hi : i < n <;> simp [buildLocalModel, hi]] at hScale
  rw [(partition_joint_eq_box_of_indep hZ').1, smul_box_distrib, ← hScale]
  have hb := CompletedFamilyFiltration.slope_pairing_add_le_box (normalizedStepFourierKernel S n N U m E₁ E₂) (primePointEmbedding (K := PrimeFieldClosure p) p v)
    (assemblePrimePowerDigitFiltration S n (buildLocalModel n fun _ => t) L) (t • kernelPartitionFiltration W Z')
  have hpos := (mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ =>
    ShiftedStepKernelBounds.partition_pairing_projective_nonneg S hZ'.2.1 t
      (ProjectiveAssemblyLinearity.is_bounded_decreasing_prefix_profile hU hUI (by omega))
      (ProjectiveAssemblyLinearity.is_bounded_decreasing_prefix_profile hU hUI hm.le) hE w)).trans
    (mean_step_pairing_le_kernel_pairing S hW hU hUI hm hk hE (t • kernelPartitionFiltration W Z'))
  have hpb := slope_ge_band_weight_lower_bound S hW hU hUI hlo hSetContainedInBand hm hk hE statusFlagWeight hF (r := fun _ => t) measurable_const
    ⟨t, fun _ => le_rfl⟩ (t := min t hi.toNNReal)
    (by simp_all) (fun _ _ => min_le_left _ _)
  have hmass : digitWeightPairing p (restrictToDigitInterval p fun _ => t) (restrictedIdentityWeight U) =
      t * digitWeightMass p (restrictedIdentityWeight U) := by
    rw [digitWeightPairing, digitWeightMass, ← integral_const_mul]
    congr 1 with μ
    by_cases hμ : μ ∈ U
    · simp [restrictToDigitInterval, Set.indicator_of_mem (hUI hμ)]
    · simp [restrictedIdentityWeight, hμ]
  rw [hmass] at hpb
  linarith


private theorem integrable_scaledDiagonalScore {d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (m : ℕ) (hd : ∀ w, Measurable (d w m)) :
    Integrable (fun μ => (restrictToDigitInterval p (scaledDiagonalScore N d m) μ : ℝ)) (logDigitMeasure p) := by
  simp only [restrictToDigitInterval, NNReal.coe_indicator]
  refine (integrable_indicator_iff measurable_set_digit_interval).2
    (FourierProfileStability.integrable_weighted_tail_of_eventually_le (p := p) ?_ (N.card * p) ?_)
  · unfold scaledDiagonalScore
    fun_prop
  intro μ hμ
  rw [NNReal.abs_eq]
  rw [scaledDiagonalScore, Real.coe_toNNReal', ← nsmul_eq_mul, ← Finset.sum_const]
  refine max_le ((sub_le_self _ (by linarith [hμ.1])).trans (Finset.sum_le_sum fun w _ => ?_)) (by positivity)
  linarith [min_le_left (d w m μ : ℝ) μ, min_le_right (d w m μ : ℝ) μ, hμ.2]

private theorem sum_pairing_le_of_pointwise {f g : ℕ → ℝ → ℝ≥0} {w : ℝ → ℝ≥0}
    (hg : ∀ m, Integrable (fun μ => (ShuktaAnalysis.restrictToDigitInterval p (g m) μ : ℝ)) (logDigitMeasure p))
    (hw : Measurable w) {B D : ℝ} (hB : ∀ μ, (w μ : ℝ) ≤ B) (hD : 0 ≤ D)
    (h : ∀ m, ∀ μ ∈ openDigitInterval p, (f m μ : ℝ) ≤ g m μ + D) :
    ∑ m ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (f m)) w ≤
      (∑ m ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (g m)) w) +
        n * (D * B * (logDigitMeasure p).real Set.univ) := by
  conv =>
    rhs
    arg 2
    rw [← nsmul_eq_mul, ← Finset.card_range n, ← Finset.sum_const]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  have hi := (hg m).mul_bdd hw.coe_nnreal_real.aestronglyMeasurable (.of_forall fun μ => by simpa using hB μ)
  unfold digitWeightPairing
  rw [mul_comm (D * B), ← smul_eq_mul, ← integral_const, ← integral_add hi (integrable_const _)]
  refine integral_mono_of_nonneg (.of_forall fun μ => by positivity) (hi.add (integrable_const _)) (.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ openDigitInterval p
  · simp only [ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_mem hμ]
    calc _ ≤ ((g m μ : ℝ) + D) * w μ := mul_le_mul_of_nonneg_right (h m μ hμ) (w μ).2
      _ ≤ _ := by rw [add_mul]; gcongr; exact hB μ
  · simp [ShuktaAnalysis.restrictToDigitInterval, hμ, mul_nonneg hD ((w μ).2.trans (hB μ))]

section PiecewiseExcessIntegrals

variable {ι : Type} [Fintype ι] {U : ι → Set ℝ}

private theorem restrict_eq_of_eqOn {f g : ℝ → ℝ≥0} (h : ∀ μ ∈ openDigitInterval p, f μ = g μ)
    (hg : ∀ μ ∉ openDigitInterval p, g μ = 0) :
    ShuktaAnalysis.restrictToDigitInterval p f = g :=
  (Set.indicator_congr h).trans (Set.indicator_eq_self.2 fun μ hμ => by_contra fun h => hμ (hg μ h))

private theorem restrict_eq_smul_cell (hUI : ∀ i, U i ⊆ openDigitInterval p) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) (c : ℝ≥0) {g : ℝ → ℝ≥0} (hg : ∀ μ ∈ openDigitInterval p, c * cellWeightedDigitProfile U γ m μ = g μ) :
    ShuktaAnalysis.restrictToDigitInterval p g = c • cellWeightedDigitProfile U γ m :=
  restrict_eq_of_eqOn (fun μ hμ => (hg μ hμ).symm) fun μ hμ => by
    simp [PartitionedFourierApproximation.cell_weighted_profile_eq_zero_outside γ m (fun i h => hμ (hUI i h))]

open ProjectiveProfileDecomposition in
private theorem pairing_cellWeighted (hU : ∀ i, IsDigitWeight p (restrictedIdentityWeight (U i))) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) (c : ℝ≥0) {w : ℝ → ℝ≥0} (hw : IsDigitWeight p w) :
    digitWeightPairing p (c • cellWeightedDigitProfile U γ m) w =
      c * ∑ i, (γ m i : ℝ) * digitWeightPairing p (restrictedIdentityWeight (U i)) w := by
  rw [digit_weight_pairing_symm, digit_weight_pairing_smul_right,
    show cellWeightedDigitProfile U γ m = ∑ i, γ m i • restrictedIdentityWeight (U i) by ext μ; simp [cellWeightedDigitProfile]]
  rw [digitWeightPairing_sum_smul _ _ _ (fun i _ => hU i) hw]
  simp only [digit_weight_pairing_symm w]

/-- Expresses the total valuation of a reconstructed profile as the residual valuation plus weighted excess integrals. -/
theorem totalValuation_eq_residual_add_weighted (hU : ∀ i, IsDigitWeight p (restrictedIdentityWeight (U i))) (hUI : ∀ i, U i ⊆ openDigitInterval p)
    (γ : ℕ → ι → ℝ≥0) {φ : ℕ → ℝ → ℝ≥0} (hφ : IsBoundedDecreasingDigitProfile n φ) (e : ℝ≥0) {C : ℕ → ℝ → ℝ≥0}
    (hC : ∀ m, ∀ μ ∈ openDigitInterval p, profileWithDigitWeightTail n U γ φ m μ + e * cellWeightedDigitProfile U γ m μ = C m μ) :
    totalValuation p n C = totalValuation p n φ + ∑ m ∈ Finset.range n, ((m : ℝ) + e) * digitWeightMass p (cellWeightedDigitProfile U γ m) := by
  have hI m : Integrable (fun μ => (cellWeightedDigitProfile U γ m μ : ℝ)) (logDigitMeasure p) :=
    by simpa only [cellWeightedDigitProfile, NNReal.coe_sum, NNReal.coe_mul] using
      integrable_finsetSum Finset.univ fun i _ => (integrable_digit_weight (hU i)).const_mul (γ m i : ℝ)
  have hj (j : ℕ) : digitWeightMass p (ShuktaAnalysis.restrictToDigitInterval p (C j)) = digitWeightMass p (ShuktaAnalysis.restrictToDigitInterval p (φ j)) +
      ∑ m ∈ (Finset.range n).filter (j < ·), digitWeightMass p (cellWeightedDigitProfile U γ m) + e * digitWeightMass p (cellWeightedDigitProfile U γ j) := by
    have he : ShuktaAnalysis.restrictToDigitInterval p (C j) = ShuktaAnalysis.restrictToDigitInterval p (φ j) +
        ∑ m ∈ (Finset.range n).filter (j < ·), cellWeightedDigitProfile U γ m + e • cellWeightedDigitProfile U γ j := by
      apply restrict_eq_of_eqOn
      · intro μ hμ
        simpa [ShuktaAnalysis.restrictToDigitInterval, hμ, profileWithDigitWeightTail, Finset.sum_apply] using (hC j μ hμ).symm
      · intro μ hμ
        simp [ShuktaAnalysis.restrictToDigitInterval, hμ, Finset.sum_apply,
          PartitionedFourierApproximation.cell_weighted_profile_eq_zero_outside γ _ (fun i h => hμ (hUI i h))]
    have hφI := integrable_digit_weight (is_small_bias_of_profile_slice (p := p) hφ j).1
    have hTail := integrable_finsetSum ((Finset.range n).filter (j < ·)) fun m _ => hI m
    simp only [he, digitWeightMass, Pi.add_apply, Finset.sum_apply, NNReal.coe_add, NNReal.coe_sum,
      Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    erw [integral_add (hφI.add hTail) ((hI j).const_mul _), integral_add' hφI hTail,
      integral_finsetSum _ fun m _ => hI m, integral_const_mul]
  simp only [Cone.totalValuation, hj, add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm' (t' := Finset.range n) (s' := Finset.range)]
  · simp
    ring
  grind

end PiecewiseExcessIntegrals
def restrictedProfileDiffSum (p n : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, digitWeightMass p (ShuktaAnalysis.restrictToDigitInterval p (scaledDiagonalScore N (a - c) m))

/-- Proves a uniform O(δ) projective pairing lower bound across all narrow piecewise approximations of a digit-profile family. -/
theorem exists_const_projPairing_approx_lower (hW : HasExplicitDigitIntervalCriteria) (ha : ∀ w, IsBoundedDecreasingDigitProfile n (a w)) (hc : ∀ w, IsBoundedDecreasingDigitProfile n (c w))
    (hac : ∀ w m, ∀ μ ∈ openDigitInterval p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ) (hk : 3 ≤ N.card)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (statusFlagWeight : v ∉ N) (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : DigitSampleSpace → Δ'}
    (hZ' : Indep L Z') :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ)
      (a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (γ : ℕ → ι → ℝ≥0) (φ : ℕ → ℝ → ℝ≥0),
      (∀ i, MeasurableSet (U i)) → Pairwise (Function.onFun Disjoint U) → (⋃ i, U i) = openDigitInterval p →
      (∀ i, ∃ lo : ℝ, 0 < lo ∧ U i ⊆ Set.Icc lo ((1 + δ) * lo)) →
      (∀ w, IsBoundedDecreasingDigitProfile n (a' w) ∧ IsBoundedDecreasingDigitProfile n (c' w)) →
      (∀ w m, ∀ μ ∈ openDigitInterval p, c' w m μ ≤ a' w m μ ∧ a' w (m + 1) μ ≤ c' w m μ) →
      (∀ w m, ∀ μ ∈ openDigitInterval p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ) →
      (∀ m, n ≤ m → γ m = 0) → IsBoundedDecreasingDigitProfile n φ →
      (∀ m, ∀ μ ∈ openDigitInterval p, (1 - 2 * (N.card : ℝ≥0)⁻¹) * cellWeightedDigitProfile U γ m μ = scaledDiagonalScore N (a' - c') m μ ∧
        profileWithDigitWeightTail n U γ φ m μ + (N.card : ℝ≥0)⁻¹ * cellWeightedDigitProfile U γ m μ = lowerFourierDigitProfile N a' c' m μ) →
      t * totalValuation p n (lowerFourierDigitProfile N a c) +
          ∑ m ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (scaledDiagonalScore N (a - c) m)) (ShuktaAnalysis.restrictToDigitInterval p fun μ => min t μ.toNNReal) +
          N.card * t * conePairing (kernelPartitionFiltration W (commonRefinement L Z')) y₀ - 3 * t * restrictedProfileDiffSum p n N a c / (N.card - 2) - K * δ ≤
        ∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) *
            CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (t • kernelPartitionFiltration W (commonRefinement L Z')) (normalizedStepFourierKernel S n N (U q.2) q.1 E₁ E₂) +
          conePairing (t • kernelPartitionFiltration W (commonRefinement L Z')) (projectiveDigitPair S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) +
          conePairing (t • kernelPartitionFiltration W (commonRefinement L Z')) ((N.card : ℝ≥0) • y₀) := by
  classical
  set k : ℝ := (N.card : ℝ) with hkDef
  set Λ : ℝ := (logDigitMeasure p).real Set.univ
  set G : ℝ := restrictedProfileDiffSum p n N a c with hG
  have hk3 : (3 : ℝ) ≤ k := by simp_all
  have hΛ : 0 ≤ Λ := measureReal_nonneg
  have ht0 : (0 : ℝ) ≤ t := t.2
  refine ⟨10 * t * n * k * Λ + t * (2 * n + 1) * 3 * (G + 2 * k * n * Λ), fun δ hδ hδ1 ι _ U a' c' γ φ hMeasurableCells _ hUc hNarrowParts hst hRatBezout hExtensionProperty _ hφ hrel => ?_⟩
  have hUI : ∀ i, U i ⊆ openDigitInterval p := fun i => hUc ▸ Set.subset_iUnion U i
  have hU i := DigitProfileExtraction.is_digit_weight_of_measurable_subset (hMeasurableCells i) (hUI i)
  choose lo hlo0 hlo using hNarrowParts
  have ha' := fun w => (hst w).1
  have hc' := fun w => (hst w).2
  set e : ℝ := k⁻¹ with he
  have he0 : 0 ≤ e := by positivity
  have hek : e * k = 1 := by grind
  have h3e : 3 * e ≤ 1 := by nlinarith
  have heR : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = e := by simp_all
  have h2e : 2 * (N.card : ℝ≥0)⁻¹ ≤ 1 := by linarith
  have hcR : ((1 - 2 * (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 1 - 2 * e := by
    simp_all
  set hi : ι → ℝ := fun i => (1 + δ) * lo i
  set ℓ : ι → ℝ := fun i => digitWeightMass p (restrictedIdentityWeight (U i)) with hℓ
  set sp : ι → ℝ := fun i => ((min t (hi i).toNNReal : ℝ≥0) : ℝ) with hsp
  have hℓ0 : ∀ i, 0 ≤ ℓ i := fun i => integral_nonneg fun μ => NNReal.coe_nonneg _
  have hti : ∀ i, 0 ≤ sp i ∧ sp i ≤ t := by simp_all
  have hhi0 : ∀ i, 0 ≤ hi i := fun i => by nlinarith [hlo0 i]
  have hρ i : 1 - lo i / hi i ≤ δ := by
    have h := hlo0 i
    rw [sub_le_comm, le_div_iff₀ (by dsimp [hi]; positivity)]
    dsimp [hi]
    nlinarith [mul_nonneg (sq_nonneg δ) (hlo0 i).le]
  set x : W.M.F := t • kernelPartitionFiltration W (commonRefinement L Z') with hx
  set Q := Finset.range n ×ˢ (Finset.univ : Finset ι) with hQ
  let b (q : ℕ × ι) : ℝ := (γ q.1 q.2 : ℝ) * ℓ q.2
  have hb0 q : 0 ≤ b q := mul_nonneg (γ q.1 q.2).2 (hℓ0 q.2)
  have hStepSumLower := Finset.sum_le_sum fun q (hq : q ∈ Q) => show
      t * (q.1 * b q) + (1 - 3 * e) * (sp q.2 * b q) - t * (2 * n + 1) * δ * b q ≤
        (γ q.1 q.2 : ℝ) * CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) x (normalizedStepFourierKernel S n N (U q.2) q.1 E₁ E₂) by
    have hm : q.1 < n := by simp_all
    have hm' : (q.1 : ℝ) ≤ n := by exact_mod_cast hm.le
    obtain ⟨hsp0, hspt⟩ := hti q.2
    have hmass := hℓ0 q.2
    have hb : sp q.2 * ℓ q.2 * ((2 * q.1 + 1) * (1 - lo q.2 / hi q.2)) ≤ t * ℓ q.2 * ((2 * n + 1) * δ) := by
      calc _ ≤ sp q.2 * ℓ q.2 * ((2 * q.1 + 1) * δ) := by gcongr; exact hρ q.2
        _ ≤ _ := by gcongr
    dsimp [b]
    linarith [mul_le_mul_of_nonneg_left (projPairing_elementaryStep_lower_bound S (N := N) hW (hMeasurableCells q.2) (hUI q.2) (hlo0 q.2) (hhi0 q.2) (hlo q.2) hm hk hE statusFlagWeight hF t hZ') (NNReal.coe_nonneg (γ q.1 q.2)), mul_le_mul_of_nonneg_left hb (NNReal.coe_nonneg (γ q.1 q.2))]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hStepSumLower
  set St : ℝ := ∑ q ∈ Q, sp q.2 * b q with hSt
  have hWeightedSum (f : ℕ → ℝ) :
      (∑ q ∈ Q, f q.1 * b q) = ∑ m ∈ Finset.range n, f m * digitWeightMass p (cellWeightedDigitProfile U γ m) := by
    rw [hQ, Finset.sum_product]
    simp only [b, ← Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => congrArg (f m * ·) ?_
    simpa [digitWeightPairing, digitWeightMass, hℓ] using (pairing_cellWeighted hU γ m 1 (w := 1) (IsDigitWeight.const 1)).symm
  have hSum := hWeightedSum fun _ => 1
  simp only [one_mul] at hSum
  rw [hWeightedSum Nat.cast, hSum] at hStepSumLower
  set H : ℝ := ∑ m ∈ Finset.range n, (m : ℝ) * digitWeightMass p (cellWeightedDigitProfile U γ m)
  set S0 : ℝ := ∑ m ∈ Finset.range n, digitWeightMass p (cellWeightedDigitProfile U γ m) with hS0
  have hS00 : 0 ≤ S0 := by
    rw [← hSum]
    exact Finset.sum_nonneg fun q _ => hb0 q
  have hStS0 : St ≤ t * S0 := by
    rw [hSt, ← hSum, Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (hti q.2).2 (hb0 q)
  have hLowerTotalValEq : totalValuation p n (lowerFourierDigitProfile N a' c') = totalValuation p n φ + H + e * S0 := by
    rw [totalValuation_eq_residual_add_weighted hU hUI γ hφ ((N.card : ℝ≥0)⁻¹) (C := lowerFourierDigitProfile N a' c') fun m μ hμ => (hrel m μ hμ).2, heR]
    simp [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, H, hS0]
    ring
  have hG' : restrictedProfileDiffSum p n N a' c' = (1 - 2 * e) * S0 := by
    rw [hS0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [restrict_eq_smul_cell hUI γ m _ fun μ hμ => (hrel m μ hμ).1, ← hcR]
    simp [digitWeightMass, integral_const_mul, NNReal.coe_mul]
  set w := restrictToDigitInterval p fun μ => min t μ.toNNReal
  have hwm : Measurable w := (measurable_const.min measurable_real_toNNReal).indicator measurable_set_digit_interval
  have hwt μ : (w μ : ℝ) ≤ t := NNReal.coe_le_coe.2 ((Set.indicator_le_self (openDigitInterval p) _ μ).trans (min_le_left _ _))
  have hw : IsDigitWeight p w := ⟨hwm, ⟨t, by rintro _ ⟨μ, -, rfl⟩; exact_mod_cast hwt μ⟩⟩
  have hCell (i : ι) : digitWeightPairing p (restrictedIdentityWeight (U i)) w ≤ sp i * ℓ i := by
    rw [hℓ]
    unfold digitWeightPairing digitWeightMass
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun μ => by positivity) ((integrable_digit_weight (hU i)).const_mul _)
      (.of_forall fun μ => ?_)
    by_cases hμ : μ ∈ U i
    · have hm : (w μ : ℝ) ≤ sp i := by
        simpa only [w, sp, restrictToDigitInterval, Set.indicator_of_mem (hUI i hμ), NNReal.coe_le_coe] using
          min_le_min_left t (Real.toNNReal_le_toNNReal (hlo i hμ).2)
      change (restrictedIdentityWeight (U i) μ : ℝ) * (w μ : ℝ) ≤ sp i * (restrictedIdentityWeight (U i) μ : ℝ)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hm (restrictedIdentityWeight (U i) μ).2
    · simp [restrictedIdentityWeight, hμ]
  have hPairingSumUpper : ∑ m ∈ Finset.range n, digitWeightPairing p (restrictToDigitInterval p (scaledDiagonalScore N (a' - c') m)) w ≤
      (1 - 2 * e) * St := by
    rw [hSt, hQ, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [restrict_eq_smul_cell hUI γ m _ fun μ hμ => (hrel m μ hμ).1, pairing_cellWeighted hU γ m _ hw, hcR]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by linarith)
    change _ ≤ sp i * ((γ m i : ℝ) * ℓ i)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hCell i) (γ m i).2
  set D := 2 * k * δ
  set D' := n * (D * Λ) with hD'
  have hD : 0 ≤ D := by positivity
  have hgm {a₁ c₁} (ha₁ : ∀ w, IsBoundedDecreasingDigitProfile n (a₁ w))
      (hc₁ : ∀ w, IsBoundedDecreasingDigitProfile n (c₁ w)) m :=
    integrable_scaledDiagonalScore (N := N) (d := a₁ - c₁) m fun v => ((ha₁ v).1 m).sub ((hc₁ v).1 m)
  have hAbs m μ (hμ : μ ∈ openDigitInterval p) :=
    combined_abs_sub_le (N := N) m hμ fun v => hExtensionProperty v m μ hμ
  have hLowerProfileValLe : totalValuation p n (lowerFourierDigitProfile N a c) ≤ totalValuation p n (lowerFourierDigitProfile N a' c') + D' := by
    simpa [Cone.totalValuation, digitWeightMass, digitWeightPairing, hD'] using
      sum_pairing_le_of_pointwise (n := n) (w := 1) (f := lowerFourierDigitProfile N a c)
        (fun m => integrable_digit_weight (is_small_bias_of_profile_slice (p := p) (lower_fourier_profile_bounded_decreasing hW ha' hc' hRatBezout) m).1)
        measurable_const (B := 1) (fun _ => le_rfl) hD fun m μ hμ =>
          sub_le_iff_le_add'.mp (abs_le.mp (hAbs m μ hμ).2.2).2
  have hDiffMinPairingLe := sum_pairing_le_of_pointwise (n := n) (w := w) (f := scaledDiagonalScore N (a - c))
    (hgm ha' hc') hwm hwt hD fun m μ hμ => sub_le_iff_le_add'.mp (abs_le.mp (hAbs m μ hμ).1).2
  have hApproxGapLe : restrictedProfileDiffSum p n N a' c' ≤ G + D' := by
    simpa [restrictedProfileDiffSum, hG, digitWeightPairing, digitWeightMass, hD'] using
      sum_pairing_le_of_pointwise (n := n) (w := 1) (f := scaledDiagonalScore N (a' - c'))
        (hgm ha hc) measurable_const (B := 1) (fun _ => le_rfl) hD fun m μ hμ => by
          have := (abs_le.mp (hAbs m μ hμ).1).1
          linarith only [this]
  have hPhiPairingLower := mul_totalValuation_le_conePairing_diag S hφ hE hF t hZ'
  have hy : conePairing x ((N.card : ℝ≥0) • y₀) = k * t * conePairing (kernelPartitionFiltration W (commonRefinement L Z')) y₀ := by
    simp [hx, cone_pairing_smul_smul, hkDef, mul_comm]
  have hMargin : e * S0 ≤ G / (k - 2) + D' := by
    rw [div_add' _ _ _ (by linarith), le_div_iff₀ (by linarith)]
    linarith [congrArg (· * S0) hek, mul_nonneg (by positivity : 0 ≤ D') (show 0 ≤ k - 3 by linarith)]
  have hS0Upper : S0 ≤ 3 * (G + 2 * k * n * Λ) := by
    have : D' ≤ 2 * k * n * Λ := by
      rw [hD']
      linarith [mul_le_mul_of_nonneg_left hδ1 (by positivity : (0 : ℝ) ≤ 2 * k * n * Λ)]
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 3 * e) hS00]
  have hError := mul_le_mul_of_nonneg_left hS0Upper (by positivity : (0 : ℝ) ≤ t * (2 * n + 1) * δ)
  have hA1 := mul_le_mul_of_nonneg_left hLowerProfileValLe ht0
  rw [hLowerTotalValEq] at hA1
  rw [div_eq_mul_inv] at hMargin ⊢
  linarith [mul_le_mul_of_nonneg_left hMargin (show (0 : ℝ) ≤ 3 * t by positivity),
    mul_le_mul_of_nonneg_left hStS0 he0, mul_nonneg (mul_nonneg ht0 he0) hS00]


end ShuktaAnalysis.ProjectiveDerivativeLowerBound
end
end
end

section
@[expose] public section

noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime]



namespace ScaleParamBounds


end ScaleParamBounds



end ShuktaAnalysis
end
end
end
@[expose] public section

noncomputable section
namespace ShuktaAnalysis.Cone
open Shukta DigitFiltrations DigitFiltrationSynthesis MetricCone PolynomialFiltrations
  ProjectiveAssemblySupport ProjectiveDerivativeLowerBound CompletedFamilyFiltration
  Finset Function BinomialFiltrationBounds Set Real NNReal

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : DigitSampleSpace → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : DigitSampleSpace → ZMod (p ^ n)}

/-- Projective lift of the two-profile prime-power digit filtrations convolved with a fixed base filtration. -/
def shiftedPairProfileConv (S : FiltrationMatrixInput D) n (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (y₀ : W.M.F) (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) : FrobeniusFamilyFiltration p W.M :=
  primePointComplexFourierKernel N fun w ↦ projectiveDigitPair S n (a w) (c w) E₁ E₂ w ⊞₂ y₀

/-- Sum over digit levels of the log-digit integral of the restricted excess gap profile. -/
def excessGapTotalValuation (p n : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) a c :=
  ∑ m ∈ range n, digitWeightMass p (restrictToDigitInterval p (scaledDiagonalScore N (a - c) m))

/-- Lower-bounds the projective pairing of a shifted pair-profile convolution when the approximation error vanishes. -/
theorem pair_conv_pairing_ge_of_zero_err (hW : HasExplicitDigitIntervalCriteria) (ha : ∀ w, IsBoundedDecreasingDigitProfile n (a w)) (hc : ∀ w, IsBoundedDecreasingDigitProfile n (c w))
    (hac : ∀ w m, ∀ μ ∈ openDigitInterval p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ) (hExcessErrorZero : fourierProfileEnergyGap p n N a c = 0)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (integerNodeProjectiveConv : Indep (commonRefinement E₁ E₂) Z) (hy₀ : IsNonpositiveOnFixedPoints y₀ ∧ IsFixedOverVariable Z y₀) (statusFlagWeight : v ∉ N) (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') t {Δ' : Type} {Z' : DigitSampleSpace → Δ'} (hZ' : Indep L Z') :
    t * totalValuation p n (lowerFourierDigitProfile N a c) +
        ∑ m ∈ range n, digitWeightPairing p (restrictToDigitInterval p (scaledDiagonalScore N (a - c) m)) (restrictToDigitInterval p fun μ ↦ min t μ.toNNReal) +
        N.card * t * conePairing (kernelPartitionFiltration W (commonRefinement L Z')) y₀ - 3 * t * excessGapTotalValuation p n N a c / (N.card - 2) ≤
      asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (t • kernelPartitionFiltration W (commonRefinement L Z')) (shiftedPairProfileConv S n N a c y₀ E₁ E₂) := by
  choose K lowerBound using
    exists_const_projPairing_approx_lower S hW ha hc hac hk hE statusFlagWeight hF t hZ'
  unfold shiftedPairProfileConv excessGapTotalValuation ProjectiveDerivativeLowerBound.restrictedProfileDiffSum at *
  setm _ ≤ asymptoticJetPairing ?s ?x (primePointComplexFourierKernel N ?input)
  have fixed w := const (w ∈ N) hy₀.2

  -- Prove the bound for positive δ first. The final change of goal determines the error function.
  refine' le_of_sub_nonpos $ le_trans (ge_of_tendsto (_ : ContinuousWithinAt _ (Ioi 0) (0 : ℝ)) _) _
  rotate_left 2
  filter_upwards [self_mem_nhdsWithin, Icc_mem_nhdsGT zero_lt_one] with δ pos ⟨nonneg, small⟩
  choose ι finite U a' c' meas disj cover narrow profiles interleave near _ linear _ using
    exists_piecewise_linear_gap_approx hW ha hc hac pos Empty.elim nofun
  choose ha' hc' using id profiles
  choose γ φ tailZero residual gap hfin eval energy using
    exists_piecewise_projective_decomp S hW ha' hc' interleave hk hE meas disj cover
      (fun w _ ↦ linear w) integerNodeProjectiveConv fixed
  choose cellFin _ _ cellBound using
    assembled_cell_kernel_properties S hW hk hE meas disj (cover ▸ subset_iUnion U) γ tailZero residual

  -- Apply the same objective bound before and after inserting the test point.
  have obj M z := objective_add_le_box M z cellFin (prime_point_complex_kernel_properties N fun _ ↦ y₀).fin
  grewrite [← cellBound] at obj
  specialize energy v
  rewrite [← eval, norm_completed_filtration_eval] at energy
  have := le_trans energy (obj ..)
  setm _ ≤ divisorDegree ?M ?z ?trial using this
  classical
  have inserted := obj (insert s M) (update z s x)
  simp +zetaDelta [statusFlagWeight, filtration_objective_insert, mul_add, sum_add_distrib,
    projLift_const_eq_constantLift, pairing_const_family_eq_inner] at inserted

  have support := projective_limit_is_objective_support p M z
  have := support.two_objective_sub_norm_sq_le hfin
  have := (prime_point_complex_kernel_properties N input).dist_le_of_near_minimizers support
  simp [z] at this
  grewrite [dist_comm, sum_dist_pairDigit_conv_le] at this
  specialize @lowerBound ..
  -- Match the cell hypotheses first so that Lean infers both profiles in the correct order.
  rotate_left 10
  assumption'
  setm dist ?approx ?kernel ≤ ?q using this

  -- Zero energy gap identifies the exact fiber. The trial fiber is within 3q of it.
  have := half_norm_sq_sub_le_of_dist (y := trial.evaluationFiber s)
      (le_trans (dist_triple_fiber_scaled_le approx kernel s) this) $ by
    have := dist_sq_fourierKernel_pairDigit_le S hW ha hc hac hk hE integerNodeProjectiveConv fixed v
    simp [hExcessErrorZero] at this
    grw [dist_comm, prime_point_complex_kernel_eval, this, eval, dist_box_same_right_le,
      dist_combinedPairDigit_le_of_pointwise]
    -- Use the pointwise approximation to fix the tolerance δ.
    rotate_right
    assumption'
    ring_nf!
    gcongr
    norm_num
  simp [norm_completed_filtration_eval, div_le_iff₀, ← projLift_const_eq_constantLift] at this inserted
  setm _ ≤ ?R + _ using this
  have : dist trial approx ≤ √R := le_sqrt_of_sq_le $ by linarith
  change _ ≤ K * δ + R + radialNorm x * (√R + q)
  nlinarith [radial_norm_nonneg x, dist_triangle trial approx kernel,
    completed_pairing_sub_le_family_dist trial kernel s x]
  simp
  fun_prop

end ShuktaAnalysis.Cone
end
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.ProfileGapEstimates
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis ShuktaAnalysis.Cone

variable {p n : ℕ} {A C : ℕ → ℝ → ℝ≥0}

/-- Dividing an approximate gap into complementary fractions incurs squared error bounded by the exact split error plus a term linear in the tolerance. -/
theorem split_sq_error_le_of_gap {u τ t δ μ B P : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hPositiveOrNonneg : 0 ≤ t) (hApproxTermLeTrueGap : t ≤ τ)
    (he : τ - t ≤ δ * μ) (total_error_nonneg : 0 ≤ δ) (hδ1 : δ ≤ 1) (hμ : μ ≤ P) (hμ0 : 0 ≤ μ) (hReferenceUpperBoundRelation : τ ≤ B) :
    (t - u * t - τ) ^ 2 + (u * t) ^ 2 ≤ 2 * u ^ 2 * τ ^ 2 + δ * (2 * P * B + P ^ 2) := by
  suffices (τ - t) * (τ - t + 2 * u * t) + 2 * (u * t) ^ 2 ≤
      δ * P * (P + 2 * B) + 2 * (u * τ) ^ 2 by linear_combination this
  gcongr <;> nlinarith

theorem bounded_measurable_sq {f : ℝ → ℝ} (hf : ShiftProfilePairing.IsBoundedMeasurableReal f) : ShiftProfilePairing.IsBoundedMeasurableReal (fun μ => f μ ^ 2) := by
  simpa only [pow_two] using hf.mul hf

/-- Adding a bounded fraction of a measurable gap contribution to the lower profile preserves bounded decrease under interleaving and support conditions. -/
theorem bounded_decreasing_lower_add_scaled_gap (hA : IsBoundedDecreasingDigitProfile n A) (hC : IsBoundedDecreasingDigitProfile n C)
    (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {t : ℕ → ℝ → ℝ≥0} (htm : ∀ m, Measurable (t m))
    (hApproxDigitGapLeTrueGap : ∀ m μ, t m μ ≤ A m μ - C m μ) (hGapProfileZeroOffInterval : ∀ m μ, μ ∉ openDigitInterval p → t m μ = 0) (hGapProfileZeroPastDepth : ∀ m, n ≤ m → t m = 0)
    {s : ℝ≥0} (hs : s ≤ 1) : IsBoundedDecreasingDigitProfile n (fun m μ => C m μ + s * t m μ) := by
  obtain ⟨a, ha⟩ := hA.2.1
  obtain ⟨hm, ⟨c, hc⟩, hmono, hz⟩ := hC
  have bound m μ := add_le_add_right
    ((mul_le_of_le_one_left zero_le hs).trans (hApproxDigitGapLeTrueGap m μ)) (C m μ)
  simp only [add_tsub_eq_max] at bound
  refine ⟨by fun_prop, ⟨max c a, fun m μ => (bound ..).trans (by gcongr <;> solve_by_elim)⟩, fun m μ => ?_, ?_⟩
  · by_cases h : μ ∈ openDigitInterval p
    · exact (bound ..).trans ((max_le (hmono ..) (hAC m μ h).2).trans le_self_add)
    · simp_all
  · intros
    funext
    simp_all


end ShuktaAnalysis.ProfileGapEstimates
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J]

open PartitionedFourierApproximation Finset CompletedFamilyFiltration Function in
/-- There exists a finite Fourier kernel with stabilizer-fixed fibers, approximate projective evaluations, and the required pairing and defect estimates. -/
theorem exists_fourier_kernel_approximation (hW : HasExplicitDigitIntervalCriteria) {N'} (hN' : 3 ≤ N'.card) (hA : IsBoundedDecreasingDigitProfile n A)
    (hC : IsBoundedDecreasingDigitProfile n C) (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    {δ} (hδ : 0 < δ) (testUpperProfiles hSupportedConeStructure ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, IsBoundedDecreasingDigitProfile n (testUpperProfiles j)) (hHeckeValueNeZero : ∀ j, IsBoundedDecreasingDigitProfile n (hSupportedConeStructure j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ openDigitInterval p, (ρ j m μ : ℝ) ≤ μ)
    (hTestGapDominatesExtraWeight : ∀ j m, ∀ μ ∈ openDigitInterval p, C m μ < A m μ → hSupportedConeStructure j m μ + ρ j m μ ≤ testUpperProfiles j m μ)
    (hProjectionPreserves : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ openDigitInterval p, ρ j m μ ≤ t ∧ t ≤ testUpperProfiles j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ openDigitInterval p, hSupportedConeStructure j m μ ≤ testUpperProfiles j m μ ∧ testUpperProfiles j (m + 1) μ ≤ hSupportedConeStructure j m μ) :
    ∃ η : FrobeniusFamilyFiltration p W.M, η.HasFiniteFiltrationDegree ∧
      (∀ s : OnePoint (PrimeFieldClosure p), IsFixedOverVariable (commonRefinement E₁ E₂) (η.evaluationFiber s)) ∧
      (∀ s : OnePoint (ZMod p), dist (η.evaluationFiber (primePointEmbedding (K := PrimeFieldClosure p) p s)) (projectiveDigitPair S n A C E₁ E₂ s) ≤
        (N'.card : ℝ)⁻¹ * √(2 * limitTowerPairing p n (A - C) (A - C)) + δ) ∧
      (∀ (a c : ℕ → ℝ → ℝ≥0), IsBoundedDecreasingDigitProfile n a → IsBoundedDecreasingDigitProfile n c → ∀ (v : OnePoint (ZMod p)) (L L' : DigitSampleSpace → ZMod (p ^ n)),
        IsProjectiveAdaptedBasis E₁ E₂ v L L' →
        limitTowerPairing p n (a + c) C + ∑ m ∈ range n, digitWeightPairing p (restrictToDigitInterval p (a m ⊓ c m)) (restrictToDigitInterval p (A m - C m)) -
            δ * (√(limitTowerPairing p n a a) + √(limitTowerPairing p n c c)) ≤
          conePairing (constantLift _ (assemblePrimePowerDigitFiltration S n a L ⊞₂ assemblePrimePowerDigitFiltration S n c L')) η) ∧
      (∀ u : W.M.F, IsFixedOverFiniteDigits u → 0 ≤ conePairing (constantLift _ u) η) ∧
      (∀ B : DigitBlock, -totalValuation p n A - totalValuation p n C - δ ≤ conePairing (constantLift _ (B.negateInput W)) η) ∧
      η.degreeDefect ≤ ∑ m ∈ range n, ∫ μ in openDigitInterval p, ((A m μ : ℝ) - C m μ) * μ ∂logDigitMeasure p ∧
      ∀ (N : Finset (OnePoint (ZMod p))), Disjoint N N' → ∀ (nodeTestProfileIndex : OnePoint (ZMod p) → J)
        (L L' : OnePoint (ZMod p) → DigitSampleSpace → ZMod (p ^ n)), (∀ v ∈ N, IsProjectiveAdaptedBasis E₁ E₂ v (L v) (L' v)) →
        ∑ v ∈ N, (limitTowerPairing p n (testUpperProfiles (nodeTestProfileIndex v) + hSupportedConeStructure (nodeTestProfileIndex v)) C +
            ∑ m ∈ range n, digitWeightPairing p (restrictToDigitInterval p (hSupportedConeStructure (nodeTestProfileIndex v) m + ρ (nodeTestProfileIndex v) m)) (restrictToDigitInterval p (A m - C m)) -
            4 * n * (N'.card : ℝ)⁻¹ *
              ∑ m ∈ range n, digitWeightPairing p (restrictToDigitInterval p (ρ (nodeTestProfileIndex v) m)) (restrictToDigitInterval p (A m - C m))) -
          ∑ m ∈ range n, ∫ μ in openDigitInterval p, ((A m μ : ℝ) - C m μ) * μ ∂logDigitMeasure p - N.card * δ ≤
        divisorDegree (N.map (primePointEmbedding (K := PrimeFieldClosure p) p))
          (fun v ↦ assemblePrimePowerDigitFiltration S n (testUpperProfiles (nodeTestProfileIndex (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v))) (L (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) ⊞₂
            assemblePrimePowerDigitFiltration S n (hSupportedConeStructure (nodeTestProfileIndex (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v))) (L' (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v))) η := open Real ShiftProfilePairing ProfileGapEstimates NNReal FiniteGradedFamilyFiltration in by
  classical
  -- Choose one partition for all three mesh-dependent estimates.
  obtain ⟨boundA, hB⟩ := hA.2.1
  let k : ℝ := 2 * p * boundA + (p : ℝ) ^ 2
  let M := (logDigitMeasure p).real Set.univ
  let L : ℝ := n * k * M + 1
  obtain ⟨dPair, hdPair, hPair⟩ := partitioned_kernel_lift_pairing_lower S hW hN' hA hC hAC hE testUpperProfiles hSupportedConeStructure ρ haJ hHeckeValueNeZero hρ hTestGapDominatesExtraWeight hProjectionPreserves hδ
  obtain ⟨dSlope, hdSlope, hSlope⟩ := sum_off_node_slope_pairing_lower S hW hN' hA hC hAC hE testUpperProfiles hSupportedConeStructure ρ haJ hHeckeValueNeZero hρ hTestGapDominatesExtraWeight hProjectionPreserves hδ
  let d := min 1 (min (δ ^ 2 / L) (min dPair dSlope))
  have hd : 0 < d := lt_min one_pos (lt_min (by positivity) (lt_min hdPair hdSlope))
  obtain ⟨ι, _, U, hU⟩ := exists_fine_digit_partition (p := p) hW hd (partitionTestFunctions p n A C ρ)
    (partition_test_functions_bounded_meas hW hA hC ρ hρ)
  obtain ⟨hp, hI, hdepth⟩ := fine_partition_pos_subset_gap_zero (A := A) (C := C) (n := n) hU
  set γ := cellGapInfimum n U A C
  obtain ⟨hm, hj, hc, -, ho⟩ := id hU
  have hres := residual_lower_profile_bounded_decreasing hC hm hj hp hc hAC
  set φ := residualLowerDigitProfile n U A C
  have hkernel := assembled_cell_kernel_properties S hW hN' hE hm hj hI γ hdepth hres
  set t := cellWeightedDigitProfile U γ
  have ht := cell_gap_profile_le_digit_gap (A := A) (C := C) (n := n) hj hp
  have hout i μ (hmem : μ ∉ openDigitInterval p) :=
    cell_weighted_profile_eq_zero_outside γ i (fun j hj ↦ hmem (hI j hj))
  have hb {a} (ha : IsBoundedDecreasingDigitProfile n a) i :=
    bounded_measurable_restrict_digit (p := p) (ha.1 i) fun μ _ ↦ ha.2.1.choose_spec i μ
  refine ⟨partitionedStepFourierKernel S n N' U A C E₁ E₂, hkernel.1, hkernel.2.1, ?_,
    hPair _ hd (by simp [d, min_le_iff]) ι U hU,
    partitioned_kernel_lift_pairing_nonneg S hW hN' hA hC hAC hE testUpperProfiles hSupportedConeStructure ρ haJ hHeckeValueNeZero hρ hTestGapDominatesExtraWeight hProjectionPreserves hU, ?_,
    partitioned_kernel_defect_le_gap S hW hN' hA hC hAC hE testUpperProfiles hSupportedConeStructure ρ haJ hHeckeValueNeZero hρ hTestGapDominatesExtraWeight hProjectionPreserves hU,
    hSlope _ hd (by simp [d, min_le_iff]) ι U hU⟩
  · -- Compare the two profiles in the kernel evaluation with the targets.
    intro s
    have hd1 : d ≤ 1 := min_le_left ..
    have hdL : d * L ≤ δ ^ 2 := (le_div_iff₀ (by positivity)).1 (by simp [d, min_le_iff])
    unfold partitionedStepFourierKernel
    rw [hkernel.2.2.1 s]
    have htail : ∀ i μ, profileWithDigitWeightTail n U γ φ i μ = C i μ :=
      residual_profile_add_tail_eq_lower hj hp hc hAC
    simp only [htail]
    set u : ℝ≥0 := (N'.card : ℝ≥0)⁻¹
    have hu : u ≤ 1 := by bound
    have he (i μ) : C i μ + t i μ - u * t i μ = C i μ + (1 - u) * t i μ := by
      rw [tsub_mul, one_mul, add_tsub_assoc_of_le (mul_le_of_le_one_left zero_le hu)]
    simp only [he]
    have hf (v : ℝ≥0) (hv : v ≤ 1) :=
      bounded_decreasing_lower_add_scaled_gap hA hC hAC
        (measurable_cell_weighted_digit_profile hm γ) ht hout
        (fun i hi ↦ by
          ext μ
          simp [cellWeightedDigitProfile, hdepth i hi]) hv
    apply le_of_sq_le_sq _ (by positivity)
    rw [PartitionedFourierApproximation.projective_assembly_dist_sq S (hf _ tsub_le_self) (hf _ hu) hA hC hE s]
    unfold submoduleDimensionGap
    rw [← sum_add_distrib]
    have hs {a c} (ha : IsBoundedDecreasingDigitProfile n a)
        (hc : IsBoundedDecreasingDigitProfile n c) i :=
      bounded_measurable_sq ((hb ha i).subtractProfiles (hb hc i))
    let a := 2 * (u : ℝ) ^ 2
    have hg i := bounded_measurable_restrict_digit (p := p) ((hA.1 i).sub (hC.1 i))
      fun μ _ ↦ tsub_le_self.trans (hB i μ)
    let F i := let w := restrictToDigitInterval p (A i - C i); digitWeightPairing p w w
    trans ∑ i ∈ range n, (a * F i + M • (d * k))
    · refine sum_le_sum fun i hi ↦ ?_
      have hi := mem_range.1 hi
      have h1 := hs (hf (1 - u) tsub_le_self) hA i
      have h2 := hs (hf u hu) hC i
      have h3 := ((hg i).mul (hg i)).integrable_of_moment_or_weight.const_mul (μ := logDigitMeasure p) a
      simp only [digitWeightDistSq, F, digitWeightPairing]
      rw [integral_add_eq_integral_digit_add h1 h2,
        ← integral_const_mul, ← integral_const,
        ← integral_add h3 (integrable_const _)]
      refine integral_mono (h1.add h2).integrable_of_moment_or_weight
        (h3.add (integrable_const _)) fun μ ↦ ?_
      by_cases hmem : μ ∈ openDigitInterval p
      · simp only [restrictToDigitInterval, Set.indicator_of_mem hmem]
        obtain ⟨j, h⟩ := Set.mem_iUnion.1 (hc.symm ▸ hmem : μ ∈ ⋃ i, U i)
        have hpos := hp j μ h
        have hCA := (hAC i μ hmem).1
        have he : (A i μ : ℝ) - C i μ - t i μ ≤ d * μ := by
          simp only [t, cell_weighted_profile_apply_of_mem hj _ _ h, NNReal.coe_mul, coe_toNNReal _ hpos.le]
          rw [sub_le_iff_le_add', ← add_mul, ← div_le_iff₀ hpos, ← sub_le_iff_le_add]
          have : Nonempty (U j) := ⟨⟨μ, h⟩⟩
          simp only [γ, cellGapInfimum, hi, ↓reduceIte, coe_iInf]
          refine le_ciInf fun x ↦ ?_
          rw [NNReal.coe_div, NNReal.coe_sub (hAC i x (hI j x.2)).1,
            coe_toNNReal _ (hp j x x.2).le]
          simpa [partitionTestFunctions, hmem, hI j x.2] using sub_le_comm.1 (abs_le.1 (ho (Sum.inl ⟨i, hi⟩) j μ h x x.2)).2
        push_cast [hu, Pi.sub_apply, NNReal.coe_sub hCA]
        convert split_sq_error_le_of_gap
          (coe_nonneg u) (mod_cast hu) (coe_nonneg _)
          (mod_cast ht i μ) he hd.le hd1
          (one_lt_and_lt_prime_of_digit_mem hW hmem).2.le hpos.le
          ((sub_le_self _ (coe_nonneg _)).trans (coe_le_coe.2 (hB i μ))) using 1 <;> ring
      · simp [restrictToDigitInterval, hmem]
        positivity
    · rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      set T := limitTowerPairing p n (A - C) (A - C)
      change a * T + _ ≤ ((u : ℝ) * √(2 * T) + δ) ^ 2
      dsimp only [L, smul_eq_mul] at hdL ⊢
      nlinarith only [hdL, hd, congrArg ((u : ℝ) ^ 2 * ·) (sq_sqrt (by unfold T limitTowerPairing digitWeightPairing
                                                                       positivity : 0 ≤ 2 * T)),
        show 0 ≤ (u : ℝ) * √(2 * T) * δ by positivity]
  · -- Sum the residual and step valuations to bound the complementary pairing.
    intro B
    unfold partitionedStepFourierKernel cellStepFourierAssembly
    let v := totalValuation p n
    let u := B.negateInput W
    let w i := restrictedIdentityWeight (U i)
    let b i j := buildLocalModel j (w i)
    have hnode {a c} (ha : IsBoundedDecreasingDigitProfile n a)
        (hc : IsBoundedDecreasingDigitProfile n c) x :=
      (Fin.sum_univ_two' v a c) ▸
        (projective_assembly_eq_family_assembly S (E₁ := E₁) (E₂ := E₂) a c x).symm ▸
        neg_total_valuation_le_family_pairing S
          (bounded_decreasing_profile_pair_eval ha hc) (projective_coordinate_pair_uniform hE x) B
    let mass := digitWeightMass p
    let I := range n ×ˢ (univ : Finset ι)
    let P (q : ℕ × ι) := (γ q.1 q.2 : ℝ) * v (b q.2 q.1)
    let H (q : ℕ × ι) := (γ q.1 q.2 : ℝ) * mass (w q.2)
    have hv i m (hm : m < n) : v (b i (m + 1)) = v (b i m) + mass (w i) := by
      unfold v totalValuation
      rw [← sum_ite_eq_of_mem' _ _ (fun _ ↦ mass (w i)) (mem_range.2 hm), ← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      simp [b, buildLocalModel]
      split_ifs <;> first | omega | simp [w, mass, (FractionalStepPairings.restrict_set_digit_weight_of_subset (hI i)), ProfileStepRemoval.restrict_digit_interval_zero, digitWeightMass]
    have hmass (a : ℕ → ℝ → ℝ≥0) : limitTowerPairing p n (buildLocalModel n 1) a = v a :=
      sum_congr rfl fun j hj ↦ by
        simp [buildLocalModel, mem_range.1 hj, digitWeightPairing, digitWeightMass,
          restrictToDigitInterval, ← Set.indicator_mul]
    have hc := lower_profile_pairing_eq_residual_sum hW hA hC hAC hU
      PrimePowerMidpoints.bounded_unit_prefix_profile
    simp_rw [hmass] at hc
    have hx : ∑ q ∈ I, H q = ∑ m ∈ range n, mass (t m) := by
      simp only [I, sum_product, H, mass, digitWeightMass, ← integral_const_mul,
        t, cellWeightedDigitProfile, NNReal.coe_sum]
      exact sum_congr rfl fun m _ ↦ (integral_finsetSum _ fun i _ ↦
        (integrable_digit_weight (DigitProfileExtraction.is_digit_weight_of_measurable_subset (hm i) (hI i))).const_mul (γ m i : ℝ)).symm
    have ha : v C + ∑ m ∈ range n, mass (t m) ≤ v A := by
      apply le_sub_iff_add_le'.1
      unfold v totalValuation
      rw [← sum_sub_distrib]
      refine sum_le_sum fun m _ ↦ ?_
      have hAi := (hb hA m).integrable_of_moment_or_weight (p := p)
      have hCi := (hb hC m).integrable_of_moment_or_weight (p := p)
      simp [mass, digitWeightMass, ← integral_sub hAi hCi]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ coe_nonneg _) (hAi.sub hCi)
        (ae_of_all _ fun μ ↦ ?_)
      by_cases hmem : μ ∈ openDigitInterval p
      · simpa [t, restrictToDigitInterval, hmem, ← NNReal.coe_sub (hAC m μ hmem).1]
          using NNReal.coe_le_coe.2 (ht m μ)
      · simp [t, restrictToDigitInterval, hmem, hout m μ hmem]
    grw [← MetricCone.pairing_sum_le_pairing_box, ← pairing_finset_box_fold, inner_const_filtration_eq]
    trans -(2 * (∑ q ∈ I, P q) + ∑ q ∈ I, H q) + -(v φ + v φ)
    · linarith
    refine add_le_add ?_ (by rw [MetricCone.cone_pairing_comm]; exact hnode hres hres (0 : ZMod p))
    rw [mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
    refine sum_le_sum fun q hq ↦ ?_
    have hi := mem_range.1 (mem_product.1 hq).1
    have hb {j} (hj : j ≤ n) := set_step_profile_of_explicit_interval hW (hm q.2) (hI q.2) hj
    have hs := sum_le_sum (s := N') fun x _ ↦ hnode (hb (Nat.succ_le_of_lt hi)) (hb hi.le) x
    simp only [sum_const, nsmul_eq_mul, cone_pairing_comm _ (B.negateInput W)] at hs
    have h := ((le_inv_mul_iff₀ (Nat.cast_pos.2 (by omega) : (0 : ℝ) < N'.card)).2 hs).trans
      (mean_step_pairing_le_kernel_pairing S hW (hm q.2) (hI q.2) hi hN' hE u)
    rw [hv _ _ hi] at h
    simp only [MetricCone.cone_pairing_smul_right]
    nlinarith

end ShuktaAnalysis.Cone
end
end
section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta DigitFiltrations DigitFiltrationSynthesis MetricCone PolynomialFiltrations
  Cone ShiftDigitProfiles ShiftProfilePairing

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (exteriorLabel : FiltrationMatrixInput D)

/-- Packages a finite Fourier kernel approximating a projective profile assembly with stabilizer invariance, pairing bounds, and a defect bound. -/
structure FourierProfileApproximation (n : ℕ) (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) (A C : ℕ → ℝ → ℝ≥0) (ε δ : ℝ) where
  η : FrobeniusFamilyFiltration p W.M
  has_finite_degree : η.HasFiniteFiltrationDegree
  fibers_fixed_by_input_pair : ∀ s : OnePoint (PrimeFieldClosure p), IsFixedOverVariable (commonRefinement E₁ E₂) (η.evaluationFiber s)
  prime_point_eval_dist_le : ∀ s : OnePoint (ZMod p), dist (η.evaluationFiber (primePointEmbedding (K := PrimeFieldClosure p) p s)) (projectiveDigitPair exteriorLabel n A C E₁ E₂ s) ≤ ε
  adapted_lift_pairing_lower_bound : ∀ (a c : ℕ → ℝ → ℝ≥0), IsBoundedDecreasingDigitProfile n a → IsBoundedDecreasingDigitProfile n c → ∀ (v : OnePoint (ZMod p)) (L L' : DigitSampleSpace → ZMod (p ^ n)),
    IsProjectiveAdaptedBasis E₁ E₂ v L L' →
    limitTowerPairing p n (a + c) C + ∑ m ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (a m ⊓ c m)) (ShuktaAnalysis.restrictToDigitInterval p (A m - C m)) -
        δ * (√(limitTowerPairing p n a a) + √(limitTowerPairing p n c c)) ≤
      conePairing (CompletedFamilyFiltration.constantLift _ (assemblePrimePowerDigitFiltration exteriorLabel n a L ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n c L')) η
  pos : ∀ u : W.M.F, IsFixedOverFiniteDigits u → 0 ≤ conePairing (CompletedFamilyFiltration.constantLift _ u) η
  neg : ∀ B : DigitBlock, -totalValuation p n A - totalValuation p n C - δ ≤ conePairing (CompletedFamilyFiltration.constantLift _ (B.negateInput W)) η
  defect_le_digit_gap_moment : η.degreeDefect ≤ ∑ m ∈ Finset.range n, ∫ μ in openDigitInterval p, ((A m μ : ℝ) - C m μ) * μ ∂logDigitMeasure p

/-- Packages two Fourier kernel approximations with lower bounds on their slope pairings over adapted inputs away from the node set. -/
structure PairedFourierApproximations (n : ℕ) (firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)) (t lam e : ℝ) (k : ℕ) (om : ℕ → ℝ → ℝ≥0)
    (N' : Finset (OnePoint (ZMod p))) (ε₁ δ : ℝ) where
  β : FourierProfileApproximation exteriorLabel n firstDigitInput secondDigitInput (pS t lam e om n) (lowerShiftDigitProfile t lam e om n) ε₁ δ
  b : FourierProfileApproximation exteriorLabel n firstDigitInput secondDigitInput (backwardShiftDigitAverage t lam e om) (forwardShiftDigitAverage e om) ε₁ δ
  upperRayWithBot : ∀ s : OnePoint (ZMod p), s ∉ N' → ∀ L L' : DigitSampleSpace → ZMod (p ^ n), IsProjectiveAdaptedBasis firstDigitInput secondDigitInput s L L' →
    t * shiftWeightedProfilePairing p t lam e om n (truncatedUpperRawProfile t lam e om n) (lowerRawDigitProfile t lam e om n) - t * ε₁ ≤
      CompletedFamilyFiltration.divisorDegree {primePointEmbedding (K := PrimeFieldClosure p) p s}
        (fun _ => t.toNNReal • (assemblePrimePowerDigitFiltration exteriorLabel n (truncatedUpperRawProfile t lam e om n) L ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n (lowerRawDigitProfile t lam e om n) L')) β.η
  upper_kernel_slope_lower_bound : ∀ N : Finset (OnePoint (ZMod p)), Disjoint N N' → N.card = k →
    ∀ L L' : OnePoint (ZMod p) → DigitSampleSpace → ZMod (p ^ n), (∀ v ∈ N, IsProjectiveAdaptedBasis firstDigitInput secondDigitInput v (L v) (L' v)) →
    lam * (limitTowerPairing p n (fun i μ => pS t lam e om n i μ + backwardShiftDigitAverage t lam e om i μ) (pS t lam e om n) +
        limitTowerPairing p n (fun i μ => lowerShiftDigitProfile t lam e om n i μ + forwardShiftDigitAverage e om i μ) (lowerShiftDigitProfile t lam e om n) - ε₁) ≤
      CompletedFamilyFiltration.divisorDegree (N.map (primePointEmbedding (K := PrimeFieldClosure p) p))
        (fun v => t.toNNReal • (assemblePrimePowerDigitFiltration exteriorLabel n (upperEnvelopeDigitProfile t lam e om n) (L (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) ⊞₂
          assemblePrimePowerDigitFiltration exteriorLabel n (lowerEnvelopeDigitProfile t lam e om n) (L' (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)))) β.η
  base_kernel_slope_lower_bound : ∀ N : Finset (OnePoint (ZMod p)), Disjoint N N' → N.card = k →
    ∀ L L' : OnePoint (ZMod p) → DigitSampleSpace → ZMod (p ^ n), (∀ v ∈ N, IsProjectiveAdaptedBasis firstDigitInput secondDigitInput v (L v) (L' v)) →
    lam * (limitTowerPairing p n (backwardShiftDigitAverage t lam e om) (backwardShiftDigitAverage t lam e om) + limitTowerPairing p n (forwardShiftDigitAverage e om) (forwardShiftDigitAverage e om) +
        ShiftedProfileRecurrence.halfPlusError e * (totalValuation p n (backwardShiftDigitAverage t lam e om) + totalValuation p n (forwardShiftDigitAverage e om)) - ε₁) ≤
      CompletedFamilyFiltration.divisorDegree (N.map (primePointEmbedding (K := PrimeFieldClosure p) p))
        (fun v => t.toNNReal • (assemblePrimePowerDigitFiltration exteriorLabel n (augmentedDigitProfile om n) (L (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) ⊞₂
          assemblePrimePowerDigitFiltration exteriorLabel n om (L' (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)))) b.η

/-- The sheared profile score admits an upper bound from the comparison family, norm bounds, and support approximation. -/
theorem sheared_profile_score_le (hw : HasExplicitDigitIntervalCriteria) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : HasShiftProfileConditions t lam e S k i₀ n om) {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)} {N' : Finset (OnePoint (ZMod p))} {ε₁ δ M η : ℝ}
    (T : PairedFourierApproximations exteriorLabel n firstDigitInput secondDigitInput t lam e k om N' ε₁ δ) (hδ : δ ≤ ε₁) (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M)
    (hnp : n * Real.log p ≤ M) (hSM : S ≤ M) (ht : 1 ≤ t) (hη : 0 ≤ η) (hErrorScaleLe : η + ε₁ ≤ 1)
    {s : OnePoint (ZMod p)} (hs : s ∉ N') {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis firstDigitInput secondDigitInput s L L')
    {Δ : Type} [Fintype Δ] {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : IsLocallyUniform (commonRefinement (commonRefinement firstDigitInput secondDigitInput) Z))
    {I₀ : Finset RichIndex} {G : Subgroup DigitRenamingGroup} [Fintype G] (hG : ∀ g ∈ G, renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) (w : FrobeniusFamilyFiltration p W.M)
    (hz : IsDigitSupportApproximation I₀ η ((assemblePrimePowerDigitFiltration exteriorLabel n (augmentedDigitProfile om n) L ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om L') ⊞₂ kernelPartitionFiltration W Z))
    (support_partition_norm_add_one_le : radialNorm (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) ≤ M) (hFullFiltrationConvolution : radialNorm (kernelPartitionFiltration W Z) ≤ M)
    (hProfilePairingLower : ∀ s' : OnePoint (ZMod p), totalValuation p n (pS t lam e om n) + totalValuation p n (lowerShiftDigitProfile t lam e om n) - 6 * η * M ^ 2 ≤
      conePairing (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) (projectiveDigitPair exteriorLabel n (pS t lam e om n) (lowerShiftDigitProfile t lam e om n) firstDigitInput secondDigitInput s')) {θ : ℝ≥0} (hθ : θ ≤ 1) :
    supportComplementSlopeAverage I₀ G s t.toNNReal w θ ((assemblePrimePowerDigitFiltration exteriorLabel n (augmentedDigitProfile om n) L ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om L') ⊞₂ kernelPartitionFiltration W Z) ≤
      supportComplementSlopeAverage I₀ G s t.toNNReal w θ
          ((assemblePrimePowerDigitFiltration exteriorLabel n (truncatedUpperRawProfile t lam e om n) L ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n (lowerRawDigitProfile t lam e om n) L') ⊞₂ kernelPartitionFiltration W Z) -
        t * conePairing T.β.η w + t * radialNorm w * √(200 * M ^ 2 * (η + ε₁)) :=
  open CompletedFamilyFiltration FiniteGradedFamilyFiltration Finset in by
    let augmented := augmentedDigitProfile om n
    let upperShift := pS t lam e om n
    let lowerShift := lowerShiftDigitProfile t lam e om n
    let assemble := assemblePrimePowerDigitFiltration exteriorLabel n
    let box a c := assemble a L ⊞₂ assemble c L'
    let augmentedBox := box augmented om
    let rawBox := box (truncatedUpperRawProfile t lam e om n) (lowerRawDigitProfile t lam e om n)
    let partition := kernelPartitionFiltration W Z
    let supportPartition := kernelPartitionFiltration W (restrictDigitCoordinates I₀)
    let augmentedWithPartition := augmentedBox ⊞₂ partition
    let rawWithPartition := rawBox ⊞₂ partition
    let complement (g : G) := (g : DigitRenamingGroup) • digitSupportComplement W I₀
    let movedComplement g := θ • complement g
    let point := primePointEmbedding (K := PrimeFieldClosure p) p
    let scale (x : W.M.F) := t.toNNReal • x
    let jet (y : FrobeniusFamilyFiltration p W.M) x := y.asymptoticJetPairing (point s) (scale x)
    let β := T.β.η
    let lift : W.M.F → FrobeniusFamilyFiltration p W.M := constantLift _
    let profileValuation := totalValuation p n upperShift + totalValuation p n lowerShift
    let augmentedPairing := shiftWeightedProfilePairing p t lam e om n augmented om
    obtain ⟨hE, ⟨hLoc, -⟩, hind⟩ := locally_uniform_pair_iff.1 integerNodeProjectiveConv
    have hJointUniform := ProjectiveAssemblySupport.IsProjectiveAdaptedBasis.unitIntervalMeasure hF hE
    have ht0 := zero_le_one.trans ht
    have htc := Real.coe_toNNReal t ht0
    have hom := DigitAssemblyMidpoints.bounded_decreasing_profile_mono_depth h.prefixAggregate
      (DigitProfileIntegration.cutoff_le_total_depth h)
    obtain ⟨-, -, hAugmented, hUpperRaw⟩ := scaled_and_augmented_profiles_bounded h
    have hLowerRaw := (interlaced_digit_profiles_bounded h).2.2.1
    obtain ⟨hUpperShift, hLowerShift, -, -⟩ := shift_envelopes_bounded_decreasing h
    have hca m : om m ≤ augmented m := fun μ => by
      unfold augmented augmentedDigitProfile
      split_ifs with hm
      · simp
      · simp [hom.2.2.2 m (not_lt.mp hm)]
    have nbox := @box_assemblies_norm_le_six_mul_sq p _ W _ D exteriorLabel hw n M hM hn hnp
    have hAugmentedNorm := nbox hAugmented hom (fun i μ => by
      unfold augmentedDigitProfile
      split_ifs <;> push_cast <;> linarith [h.profile_height_le_scale i μ])
      (fun i μ => by linarith [h.profile_height_le_scale i μ]) hJointUniform
    obtain ⟨hPairingEstimate, hUpperEnergy, hLowerEnergy⟩ := ShiftProfilePairing.upperRayWithBot (p := p) hw h
    obtain ⟨s', hs'⟩ := (nontrivial_iff_exists_ne s).1 ⟨⟨_, _, OnePoint.coe_ne_infty (0 : ZMod p)⟩⟩
    let reference := projectiveDigitPair exteriorLabel n upperShift lowerShift firstDigitInput secondDigitInput s'
    let radius := radialNorm reference
    have hEnergy : radius ^ 2 = _ :=
      projective_assembly_norm_sq exteriorLabel hUpperShift hLowerShift hE s'
    -- The projective coordinates at infinity swap the two inputs.
    have hDistSq : dist augmentedBox rawBox ^ 2 = radius ^ 2 := by
      rw [dist_comm, hEnergy, hUpperEnergy, hLowerEnergy, add_comm]
      exact projective_assembly_dist_sq exteriorLabel hUpperRaw hLowerRaw hAugmented hom hJointUniform.swap OnePoint.infty
    let fiber := β.evaluationFiber (point s')
    have hfX : dist fiber reference ≤ ε₁ := T.β.prime_point_eval_dist_le s'
    have hε0 := dist_nonneg.trans hfX
    have hEval : radialNorm fiber ≤ radius + ε₁ := by
      dsimp [radius, radialNorm]
      linarith only [dist_triangle fiber reference 0, hfX]
    have hR : radius ≤ 6 * M ^ 2 := by
      have hBudget := shift_digit_profiles_le_budget h
      have hHeight : S + n + 2 ≤ 4 * M := by linarith
      exact nbox hUpperShift hLowerShift (fun i μ => (hBudget i μ).1.trans hHeight)
        (fun i μ => (hBudget i μ).2.1.trans hHeight) (projective_pair_uniform_and_equivalent hE s').1
    have hReferencePairing : conePairing augmentedBox reference = augmentedPairing := by
      have hUpper i := inf_eq_right.2 (hca i)
      dsimp only [augmented] at hUpper
      simpa only [hUpper] using!
        pairing_eq_of_distinct_adapted_points exteriorLabel hAugmented hom hUpperShift hLowerShift
          (fun m μ _ => hca m μ)
          (fun m μ hm => (digit_profile_pairs_interlace h m (ScaledDiagonalScores.digit_parameter_pos_of_mem hm)).1)
          hE hF hs'
    obtain ⟨hL, hL'⟩ := ShiftedStepKernelBounds.adapted_basis_coords_factor hF
    have hzFixed := partitionFiltration_fixed_by_stabilizer (W := W) hLoc
    have hFiberPairing : conePairing augmentedWithPartition fiber = conePairing augmentedBox fiber := by
      dsimp only [augmentedWithPartition]
      rw [cone_box_comm augmentedBox]
      exact DigitCombination.pairing_box_right_of_indep hind.symm (partitionFiltration_replication_bound hLoc) hzFixed
        ((projective_assembly_replication_fixed exteriorLabel hAugmented hom hJointUniform.swap OnePoint.infty).2.mono
          fun x y e => Prod.ext (hL' x y e) (hL x y e))
        (T.β.fibers_fixed_by_input_pair (point s'))
    have hApprox a {B : ℝ} (ha : radialNorm a ≤ B) :=
      (abs_pairing_sub_le_norm_mul_dist a fiber reference).trans
        (mul_le_mul ha hfX dist_nonneg ((radial_norm_nonneg a).trans ha))
    let supportError := 6 * η * M ^ 2 + M * ε₁
    have hSupportPairing : profileValuation - supportError ≤ conePairing supportPartition fiber := by
      linarith only [hProfilePairingLower s', (abs_le.1 (hApprox _ support_partition_norm_add_one_le)).1]
    let comparisonError := ε₁ + 6 * M ^ 2 * ε₁ + θ * (δ + supportError) + 2 * η * (radius + ε₁)
    let budget := 200 * M ^ 2 * (η + ε₁)
    have hBound : (radius + ε₁) ^ 2 - radius ^ 2 + 2 * comparisonError ≤ budget := by
      have hSupport := mul_le_of_le_one_left (show 0 ≤ ε₁ + supportError by positivity)
        (show (θ : ℝ) ≤ 1 by exact_mod_cast hθ)
      have hCoeff : (2 * radius + ε₁ + 4 + 12 * M ^ 2 + 2 * M + 4 * η) * ε₁ ≤ 200 * M ^ 2 * ε₁ := by
        gcongr
        nlinarith only [hR, hM, hε0, hErrorScaleLe, sq_nonneg (M - 1)]
      linear_combination hCoeff + 2 * hSupport + 2 * (θ : ℝ) * hδ +
        4 * η * hR + 164 * mul_nonneg hη (sq_nonneg M)
    have hAdd (u v : W.M.F) := β.slope_pairing_add_le_box (point s) (scale u) (scale v)
    simp only [scale, const_filtration_smul, cone_pairing_smul_left, htc, ← smul_box_distrib] at hAdd
    let slopeError := t * radialNorm w * √budget - t * conePairing β w
    rw [sub_add_eq_add_sub, add_sub_assoc, ← sub_le_iff_le_add']
    unfold supportComplementSlopeAverage
    change _ ≤ slopeError
    rw [← expect_sub_distrib, ← Fintype.expect_const (ι := G) slopeError]
    refine expect_le_expect fun g _ => ?_
    let x := augmentedWithPartition ⊞₂ movedComplement g
    let y := rawWithPartition ⊞₂ movedComplement g
    have hPair : t * (radius ^ 2 - comparisonError) ≤ jet β y - jet β x := by
      have hTwoPoints := two_pairings_sub_degree_le_inner p (point.injective.ne hs'.symm) (scale x) 0 T.β.has_finite_degree
      simp only [completed_filtration_pairing_zero, box_zero_right] at hTwoPoints
      have hEvalLift := β.inner_le_eval_inner (lift (scale x)) (point s')
      simp only [scale, lift, eval_const_filtration, cone_pairing_comm (β.evaluationFiber _),
        cone_pairing_smul_left, htc] at hEvalLift
      have hShift := approx_support_shift_pairing_le (hG g g.2) hz θ (y := fiber)
      have hRawSlope := T.upperRayWithBot s hs L L' hF
      simp [divisorDegree] at hRawSlope
      have hAddComplement := hAdd rawWithPartition (movedComplement g)
      simp only [movedComplement, const_filtration_smul, cone_pairing_smul_left] at hAddComplement
      have hComplement : -profileValuation - δ ≤ conePairing (lift (complement g)) β := by
        obtain ⟨B, u, -, hu, hg⟩ :=
          exists_translated_support_decomposition (W := W) (I₀ := I₀) (g := (g : DigitRenamingGroup)) hLoc
        have hLift x y : lift (x ⊞₂ y) = lift x ⊞₂ lift y :=
          ValuedFiltration.map_box_of_pairing_eq _ _ _ x y (inner_const_filtration_eq ..)
        dsimp only [complement]
        rw [hg, hLift]
        have hb := pairing_sum_le_pairing_box β (lift u) (lift (B.negateInput W))
        simp only [cone_pairing_comm β] at hb
        linarith only [hb, T.β.pos u hu, T.β.neg B]
      linear_combination hTwoPoints + hEvalLift + hRawSlope + hAdd rawBox partition + hAddComplement +
        t * (hShift + hFiberPairing + (abs_le.1 (hApprox _ hAugmentedNorm)).2 + hReferencePairing +
          (θ : ℝ) * (hSupportPairing + hComplement) + 2 * η * hEval +
          T.β.pos partition (hzFixed.fixed_over_finite_digits_of_local hLoc) -
          hPairingEstimate.trans hEnergy.symm)
    have hDS : dist x y ^ 2 ≤ radius ^ 2 := by
      dsimp only [x, y, augmentedWithPartition, rawWithPartition]
      grw [dist_box_le_sum_dist, dist_box_le_sum_dist]
      simp [hDistSq]
    have hNS := pow_le_pow_left₀ (radial_norm_nonneg β) (β.norm_completed_filtration_eval (point s') ▸ hEval) 2
    have hQ : (t * dist x y) ^ 2 + (t * radialNorm β) ^ 2 -
        2 * (t * jet β y - t * jet β x) ≤ t ^ 2 * budget := by
      linear_combination t ^ 2 * (hDS + hNS + hBound) + 2 * t * hPair
    have hS := Real.sqrt_le_sqrt hQ
    rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0] at hS
    have h := (t.toNNReal • β).pairing_sub_ge_inner_sub_error w (point s) (scale x) (scale y)
    simp only [scale, completed_filtration_pairing_smul, cone_pairing_smul_left,
      radial_norm_smul, dist_smul_eq_mul_dist, htc] at h
    linarith only [h, mul_le_mul_of_nonneg_right hS (radial_norm_nonneg w)]

end ShuktaAnalysis
end
end
end
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone ShuktaAnalysis.ShiftDigitProfiles ShuktaAnalysis.ShiftProfilePairing

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (exteriorLabel : FiltrationMatrixInput D)

private theorem dist_box_left_le (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by
  have h := dist_box_le_sum_dist x y x y'
  simp_all

private theorem finite_node_box_eq_shear_assembly {n} a c firstDigitInput secondDigitInput (s : ZMod p) :
    projectiveDigitPair exteriorLabel n a c firstDigitInput secondDigitInput (s : OnePoint (ZMod p)) =
      assemblePrimePowerDigitFiltration exteriorLabel n a (fun o ↦ firstDigitInput o + (((s.val : ℕ) : ℤ) : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n c secondDigitInput := by
  simp only [Int.cast_natCast]
  rfl

private theorem finite_node_box_near_support {n : ℕ} {I₀} {firstDigitInput secondDigitInput} {stabilityMargin ϱ : ℝ}
    (hH : HasLocalShearApproximation exteriorLabel n I₀ ![firstDigitInput, secondDigitInput] stabilityMargin ϱ) {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c)
    (hScaleProductGeOne : ∀ i μ, (a i μ : ℝ) ≤ ϱ) (hSecondProfileLeRadius : ∀ i μ, (c i μ : ℝ) ≤ ϱ) (s : ZMod p) :
    IsDigitSupportApproximation I₀ stabilityMargin (projectiveDigitPair exteriorLabel n a c firstDigitInput secondDigitInput (s : OnePoint (ZMod p))) := by
  have h := hH a c ha hc hScaleProductGeOne hSecondProfileLeRadius ((s.val : ℕ) : ℤ)
  rw [finite_node_box_eq_shear_assembly]
  simp_all

open ShiftedProfileRecurrence in
private theorem midpoint_profiles_sub_const_eq {t lam e S : ℝ} {k i₀ n : ℕ} {om} (h : HasShiftProfileConditions t lam e S k i₀ n om) :
    (fun i μ ↦ upperInterlacedDigitProfile t lam e om n i μ - e.toNNReal) = upperEnvelopeDigitProfile t lam e om n ∧
      (fun i μ ↦ lowerInterlacedDigitProfile t lam e om n i μ - e.toNNReal) = lowerEnvelopeDigitProfile t lam e om n := by
  obtain ⟨hu1, hu2, -, -⟩ := interlaced_digit_profiles_bounded h
  obtain ⟨-, -, hx1, hx2⟩ := shift_envelopes_bounded_decreasing h
  have he := Real.coe_toNNReal _ h.entropy_drop_pos.le
  refine ⟨funext fun i ↦ funext fun μ ↦ ?_, funext fun i ↦ funext fun μ ↦ ?_⟩
  · by_cases hi : i < n
    · by_cases hμ : 0 < μ
      · obtain ⟨-, -, hc, -⟩ := coe_shift_digit_profiles_eq_pointwise h hμ i
        obtain ⟨hMemLocalSubspaceImage, -, huX, -, -⟩ := hc hi
        apply NNReal.eq
        rw [NNReal.coe_sub_def, huX, hMemLocalSubspaceImage, he, ← ((interlaced_sub_error_eq_envelopes (pointwise_shift_conditions_of_profile h hμ) i hi).1)]
        simp [halfPlusError]
        ring
      · have h1 : upperInterlacedDigitProfile t lam e om n i μ = 0 := by simp [upperInterlacedDigitProfile, integerStep, hμ]
        have h2 : upperEnvelopeDigitProfile t lam e om n i μ = 0 := by simp [upperEnvelopeDigitProfile, integerStep, hμ]
        simp_all
    · push Not at hi
      rw [hu1.2.2.2 i hi, hx1.2.2.2 i hi]
      simp
  · by_cases hi : i < n
    · by_cases hμ : 0 < μ
      · obtain ⟨-, -, hc, -⟩ := coe_shift_digit_profiles_eq_pointwise h hμ i
        obtain ⟨-, hLowerInterlacedEnvelopeEq, -, hProfileEvaluationRewrite, -⟩ := hc hi
        apply NNReal.eq
        rw [NNReal.coe_sub_def, hProfileEvaluationRewrite, hLowerInterlacedEnvelopeEq, he, ← ((interlaced_sub_error_eq_envelopes (pointwise_shift_conditions_of_profile h hμ) i hi).2)]
        simp [halfPlusError]
        ring
      · have h1 : lowerInterlacedDigitProfile t lam e om n i μ = 0 := by simp [lowerInterlacedDigitProfile, integerStep, hμ]
        have h2 : lowerEnvelopeDigitProfile t lam e om n i μ = 0 := by simp [lowerEnvelopeDigitProfile, integerStep, hμ]
        simp_all
    · push Not at hi
      rw [hu2.2.2.2 i hi, hx2.2.2.2 i hi]
      simp

/-- Restricting a node box to the error interval is equivalent to assembling both error-adjusted midpoint profiles. -/
private theorem restrict_node_box_eq_adjusted_profiles {t lam e S : ℝ} {k i₀ n : ℕ} {om} (h : HasShiftProfileConditions t lam e S k i₀ n om)
    {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)} (hDualEntire : IsLocallyUniform (commonRefinement firstDigitInput secondDigitInput)) s :
    DigitFiltrations.restrictToDigitInterval W e.toNNReal (projectiveDigitPair exteriorLabel n (upperInterlacedDigitProfile t lam e om n) (lowerInterlacedDigitProfile t lam e om n) firstDigitInput secondDigitInput s) =
      projectiveDigitPair exteriorLabel n (upperEnvelopeDigitProfile t lam e om n) (lowerEnvelopeDigitProfile t lam e om n) firstDigitInput secondDigitInput s := by
  obtain ⟨hu1, hu2, -, -⟩ := interlaced_digit_profiles_bounded h
  have hc := cut_rank_paired_splice_le exteriorLabel hu1 hu2 e.toNNReal (projective_pair_uniform_and_equivalent hDualEntire s).1
  obtain ⟨hX, hY⟩ := midpoint_profiles_sub_const_eq h
  aesop

open Real in
/-- The square-root and linear support errors are bounded by a single square-root term with the stated constant. -/
private theorem sqrt_and_support_errors_le {M x η stabilityMargin} (hM : 1 ≤ M) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hη : 0 ≤ η)
    (support_error_nonneg : 0 ≤ stabilityMargin) (hxd : stabilityMargin + 2 * η ≤ x) :
    √(200 * M ^ 2 * x) + 9 * stabilityMargin + 6 * η ≤ 100 * M ^ 2 * √x := by
  have hs0 := sqrt_nonneg x
  have hss := mul_self_sqrt hx0
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hR : √(200 * M ^ 2 * x) ≤ 15 * M * √x := by
    rw [sqrt_le_left (by positivity)]
    nlinarith
  nlinarith

open Real in
theorem adapted_jet_le_of_proportional_rows (hw : HasExplicitDigitIntervalCriteria) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : HasShiftProfileConditions t lam e S k i₀ n om) {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)} (hDualEntire : IsLocallyUniform (commonRefinement firstDigitInput secondDigitInput))
    {N' : Finset (OnePoint (ZMod p))} {ε₁ δ M η stabilityMargin ϱ : ℝ} (T : PairedFourierApproximations exteriorLabel n firstDigitInput secondDigitInput t lam e k om N' ε₁ δ)
    (hδ : δ ≤ ε₁) (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M) (hnp : n * log p ≤ M) (hSM : S ≤ M) (ht : 1 ≤ t)
    {v : ℤ} (hs : ((v : ZMod p) : OnePoint (ZMod p)) ∉ N') {I₀ : Finset RichIndex} {L L' : DigitSampleSpace → ℤ}
    (shearEdge : PrimePowerShearEdge W n v firstDigitInput secondDigitInput I₀ L L' η) (hη : 0 ≤ η) (support_error_nonneg : 0 ≤ stabilityMargin) (hErrorScaleLe : stabilityMargin + 2 * η + ε₁ ≤ 1)
    (hH : HasLocalShearApproximation exteriorLabel n I₀ ![firstDigitInput, secondDigitInput] stabilityMargin ϱ) (hShiftNonneg : S + n + 2 ≤ ϱ)
    {G : Subgroup DigitRenamingGroup} [Fintype G] (hG : ∀ g ∈ G, renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) w
    (support_partition_norm_add_one_le : radialNorm (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) + 1 ≤ M)
    (hpr : dist (Lift.projectSubgroupFixedPoints G (projFixedOverVariable (restrictDigitCoordinates I₀) (projectiveDigitPair exteriorLabel n (upperInterlacedDigitProfile t lam e om n) (lowerInterlacedDigitProfile t lam e om n) firstDigitInput secondDigitInput
          ((v : ZMod p) : OnePoint (ZMod p))) ⊞₂ e.toNNReal • digitSupportComplement W I₀))
        (projFixedOverVariable (restrictDigitCoordinates I₀) (projFixedOverVariable (restrictDigitCoordinates I₀) (projectiveDigitPair exteriorLabel n (upperInterlacedDigitProfile t lam e om n) (lowerInterlacedDigitProfile t lam e om n) firstDigitInput secondDigitInput
          ((v : ZMod p) : OnePoint (ZMod p))) ⊞₂ e.toNNReal • digitSupportComplement W I₀)) ≤ stabilityMargin) :
    (supportComplementSlopeAverage I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
        ((assemblePrimePowerDigitFiltration exteriorLabel n om (fun o ↦ firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om secondDigitInput) ⊞₂ kernelPartitionFiltration W L) +
      supportComplementSlopeAverage I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
        ((assemblePrimePowerDigitFiltration exteriorLabel n om (fun o ↦ firstDigitInput o + ((v + p : ℤ) : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om secondDigitInput) ⊞₂
          kernelPartitionFiltration W L')) / 2 ≤
      CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p ((v : ZMod p) : OnePoint (ZMod p)))
          (t.toNNReal • projectiveDigitPair exteriorLabel n (upperEnvelopeDigitProfile t lam e om n) (lowerEnvelopeDigitProfile t lam e om n) firstDigitInput secondDigitInput ((v : ZMod p) : OnePoint (ZMod p))) w -
        t * conePairing T.β.η w + t * radialNorm w * (100 * M ^ 2 * √(stabilityMargin + 2 * η + ε₁)) := by
  have hPositiveOrNonneg : (t.toNNReal : ℝ) = t := coe_toNNReal _ (by linarith)
  have he0 := coe_toNNReal _ h.entropy_drop_pos.le
  have hε₁ := le_trans dist_nonneg (T.β.prime_point_eval_dist_le OnePoint.infty)
  have hw0 := radial_norm_nonneg w
  have hScaledKernelNormNonneg : 0 ≤ t * radialNorm w := by positivity
  have hLogarithmicWidthBound : η ≤ 1 := by linarith
  have hCutoffLeDigitCount : i₀ ≤ n := by
    have hNormalizedParameterBound : (0 : ℝ) < 1 / (2 * e) := one_div_pos.mpr (by linarith [h.entropy_drop_pos])
    have : (i₀ : ℝ) ≤ n := by linarith [h.depth_ge_cutoff_add_error_margin]
    simp_all
  have hom : IsBoundedDecreasingDigitProfile n om :=
    ⟨h.prefixAggregate.1, h.prefixAggregate.2.1, h.prefixAggregate.2.2.1, fun m hm ↦ h.prefixAggregate.2.2.2 m (le_trans hCutoffLeDigitCount hm)⟩
  have hθ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1 := by
    linarith [h.error_le_scale_bound]
  have hcast : ((v + p : ℤ) : ZMod p) = (v : ZMod p) := by simp
  have hShiftNonnegAlt : S + n ≤ ϱ := by linarith
  have hProfileCapLeRadius := hShiftNonneg
  obtain ⟨hu1, hu2, -, -⟩ := interlaced_digit_profiles_bounded h
  obtain ⟨-, -, hx1, hx2⟩ := shift_envelopes_bounded_decreasing h
  obtain ⟨hA, hA', hCardAgreement, hShearedEndpointNearSupport⟩ := shearEdge.edge_endpoints_near_support exteriorLabel hH hw h hShiftNonnegAlt hDualEntire
  obtain ⟨hB, hB'⟩ := shearEdge.endpoint_boxes_split_top_digit exteriorLabel hw hom hDualEntire
  obtain ⟨hl, hl'⟩ := shearEdge.exists_smul_subset_copy_eq exteriorLabel hw h hDualEntire
  obtain ⟨integerNodeProjectiveConv, hZ'⟩ := shearEdge.uniform_pair_with_endpoint_top_labels
  obtain ⟨hN, hN'⟩ := shearEdge.top_digit_label_norms_le
  have hProfilePairingLower := shearEdge.edge_support_pairing_lower exteriorLabel hw h hDualEntire hM hn hnp hSM hη
  have hTerminalRelation : 6 * η * M ^ 2 ≤ 6 * (stabilityMargin + 2 * η) * M ^ 2 := by
    nlinarith
  have hUniformNodePairingLower : ∀ s' : OnePoint (ZMod p), totalValuation p n (pS t lam e om n) + totalValuation p n (lowerShiftDigitProfile t lam e om n) -
      6 * (stabilityMargin + 2 * η) * M ^ 2 ≤ conePairing (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) (projectiveDigitPair exteriorLabel n (pS t lam e om n) (lowerShiftDigitProfile t lam e om n) firstDigitInput secondDigitInput s') :=
    by grind
  have hModifiedTermAtOne := integer_shear_is_node_frame firstDigitInput secondDigitInput v
  have hNodeFrameOrNormIdentity : IsProjectiveAdaptedBasis firstDigitInput secondDigitInput ((v : ZMod p) : OnePoint (ZMod p))
      (fun o ↦ firstDigitInput o + ((v + p : ℤ) : ZMod (p ^ n)) * secondDigitInput o) secondDigitInput := by
    have := integer_shear_is_node_frame firstDigitInput secondDigitInput (v + p)
    simp_all
  have hFirstTopLabelNormBound : radialNorm (kernelPartitionFiltration W shearEdge.topDigitLabel) ≤ M := by linarith
  have hShearedTopLabelNormLe : radialNorm (kernelPartitionFiltration W shearEdge.shearedTopDigitLabel) ≤ M := by linarith
  have hSupportPartitionNormLe : radialNorm (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) ≤ M := by linarith
  have hCombinedSupportErrorNonneg : 0 ≤ stabilityMargin + 2 * η := by linarith
  rw [hB] at hA
  rw [hB'] at hA'
  have r1 := sheared_profile_score_le exteriorLabel hw h T hδ hM hn hnp hSM ht hCombinedSupportErrorNonneg hErrorScaleLe hs hModifiedTermAtOne (Z := shearEdge.topDigitLabel) integerNodeProjectiveConv hG w hA hSupportPartitionNormLe hFirstTopLabelNormBound
    hUniformNodePairingLower hθ
  have r2 := sheared_profile_score_le exteriorLabel hw h T hδ hM hn hnp hSM ht hCombinedSupportErrorNonneg hErrorScaleLe hs hNodeFrameOrNormIdentity (Z := shearEdge.shearedTopDigitLabel) hZ' hG w hA' hSupportPartitionNormLe
    hShearedTopLabelNormLe hUniformNodePairingLower hθ
  rw [hl] at r1
  rw [hl'] at r2
  have nonexpansive : ∀ (θ : ℝ≥0) (u u' : W.M.F), supportComplementSlopeAverage I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w θ u ≤
      supportComplementSlopeAverage I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w θ u' + t * radialNorm w * dist u u' := by
    intro θ u u'
    have := support_slope_average_sub_le_dist (I₀ := I₀) (G := G) (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal)
      (w := w) θ u u'
    rw [hPositiveOrNonneg] at this
    linarith
  have e1 := nonexpansive (1 / 2 + e.toNNReal)
    ((assemblePrimePowerDigitFiltration exteriorLabel n om (fun o ↦ firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om secondDigitInput) ⊞₂ kernelPartitionFiltration W L)
    ((assemblePrimePowerDigitFiltration exteriorLabel n om (fun o ↦ firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om secondDigitInput) ⊞₂
      kernelPartitionFiltration W (commonRefinement shearEdge.E₁ shearEdge.R))
  have d1 := (dist_box_left_le (assemblePrimePowerDigitFiltration exteriorLabel n om (fun o ↦ firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) ⊞₂
    assemblePrimePowerDigitFiltration exteriorLabel n om secondDigitInput) _ _).trans shearEdge.tendsto_of_approximation
  rw [hB] at e1 d1
  have e2 := nonexpansive (1 / 2 + e.toNNReal)
    ((assemblePrimePowerDigitFiltration exteriorLabel n om (fun o ↦ firstDigitInput o + ((v + p : ℤ) : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om secondDigitInput) ⊞₂ kernelPartitionFiltration W L')
    ((assemblePrimePowerDigitFiltration exteriorLabel n om (fun o ↦ firstDigitInput o + ((v + p : ℤ) : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om secondDigitInput) ⊞₂
      kernelPartitionFiltration W (commonRefinement (fun o ↦ shearEdge.E₁ o + (p : ZMod (p ^ (n + 1))) * shearEdge.E₂ o) shearEdge.R'))
  have d2 := (dist_box_left_le (assemblePrimePowerDigitFiltration exteriorLabel n om (fun o ↦ firstDigitInput o + ((v + p : ℤ) : ZMod (p ^ n)) * secondDigitInput o) ⊞₂
    assemblePrimePowerDigitFiltration exteriorLabel n om secondDigitInput) _ _).trans shearEdge.opposite_approx_dist_le
  rw [hB'] at e2 d2
  have m := mean_support_score_le_mid_score (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal) (w := w) hG hCardAgreement hShearedEndpointNearSupport
    (1 / 2 + e.toNNReal)
  rw [shearEdge.mid_endpoint_filtrations_eq exteriorLabel hw h hDualEntire, hPositiveOrNonneg] at m
  have f := nonexpansive (1 / 2 + e.toNNReal)
    (projectiveDigitPair exteriorLabel n (upperInterlacedDigitProfile t lam e om n) (lowerInterlacedDigitProfile t lam e om n) firstDigitInput secondDigitInput ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • kernelPartitionFiltration W (fun o ↦ (shearEdge.E₁ o, secondDigitInput o, shearEdge.R o, shearEdge.R' o)))
    (projectiveDigitPair exteriorLabel n (upperInterlacedDigitProfile t lam e om n) (lowerInterlacedDigitProfile t lam e om n) firstDigitInput secondDigitInput ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • kernelPartitionFiltration W (restrictDigitCoordinates I₀))
  have hAugmentedMidpointDistLe : dist (projectiveDigitPair exteriorLabel n (upperInterlacedDigitProfile t lam e om n) (lowerInterlacedDigitProfile t lam e om n) firstDigitInput secondDigitInput ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • kernelPartitionFiltration W (fun o ↦ (shearEdge.E₁ o, secondDigitInput o, shearEdge.R o, shearEdge.R' o)))
      (projectiveDigitPair exteriorLabel n (upperInterlacedDigitProfile t lam e om n) (lowerInterlacedDigitProfile t lam e om n) firstDigitInput secondDigitInput ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • kernelPartitionFiltration W (restrictDigitCoordinates I₀)) ≤ η := by
    refine (dist_box_left_le _ _ _).trans ?_
    rw [dist_scale_cone_points, dist_comm]
    have := shearEdge.joint_partition_dist_le
    push_cast
    linarith
  have hu0 := finite_node_box_near_support exteriorLabel hH hu1 hu2 (fun i μ ↦ (shift_digit_profiles_le_budget h i μ).2.2.2.2.1.trans hProfileCapLeRadius)
    (fun i μ ↦ (shift_digit_profiles_le_budget h i μ).2.2.2.2.2.1.trans hProfileCapLeRadius) (v : ZMod p)
  have hf := support_score_half_step_le (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal) (w := w) hG hu0
    e.toNNReal
  rw [hPositiveOrNonneg] at hf
  have c := support_score_le_fourier_pairing (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal) (w := w) hG ((FiniteGradedFamilyFiltration.projective_assembly_replication_fixed exteriorLabel hu1 hu2 hDualEntire _).2.fixed_over_finite_digits_of_local hDualEntire.1) hu0
    e.toNNReal (by rw [restrict_node_box_eq_adjusted_profiles exteriorLabel h hDualEntire]
                   exact (finite_node_box_near_support exteriorLabel hH hx1 hx2 (fun i μ ↦ (shift_digit_profiles_le_budget h i μ).2.2.1.trans hProfileCapLeRadius)
    (fun i μ ↦ (shift_digit_profiles_le_budget h i μ).2.2.2.1.trans hProfileCapLeRadius) (v : ZMod p))) hpr
  rw [restrict_node_box_eq_adjusted_profiles exteriorLabel h hDualEntire, hPositiveOrNonneg] at c
  have key : t * radialNorm w * √(200 * M ^ 2 * (stabilityMargin + 2 * η + ε₁)) + 9 * (t * radialNorm w * stabilityMargin) + 6 * (t * radialNorm w * η) ≤
      t * radialNorm w * (100 * M ^ 2 * √(stabilityMargin + 2 * η + ε₁)) := by
    calc _ = t * radialNorm w * (√(200 * M ^ 2 * (stabilityMargin + 2 * η + ε₁)) + 9 * stabilityMargin + 6 * η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_and_support_errors_le hM (by linarith : 0 ≤ stabilityMargin + 2 * η + ε₁) hErrorScaleLe hη support_error_nonneg (by linarith)) hScaledKernelNormNonneg
  have hFirstWeightedDistBound := mul_le_mul_of_nonneg_left d1 hScaledKernelNormNonneg
  have hSecondWeightedDistBound := mul_le_mul_of_nonneg_left d2 hScaledKernelNormNonneg
  have df' := mul_le_mul_of_nonneg_left hAugmentedMidpointDistLe hScaledKernelNormNonneg
  linarith

end ShuktaAnalysis
end
end
end
