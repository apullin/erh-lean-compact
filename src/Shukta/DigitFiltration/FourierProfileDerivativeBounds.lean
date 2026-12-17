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

private theorem sum_split_profiles_eq {U : ι → Set ℝ} (γ : ℕ → ι → ℝ≥0) (hγ : ∀ m, n ≤ m → γ m = 0)
    (φ : ℕ → ℝ → ℝ≥0) (d : ℝ≥0) :
    (∑ q ∈ range n ×ˢ univ, γ q.1 q.2 • lowerSplitDigitProfile (U q.2) q.1 d) + φ =
      fun j μ ↦ profileWithDigitWeightTail n U γ φ j μ + d * cellWeightedDigitProfile U γ j μ := by
  funext j μ
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_product, lowerSplitDigitProfile, ite_apply, Pi.zero_apply, mul_ite, mul_zero, mul_left_comm (γ _ _), sum_ite_irrel, ← mul_sum, sum_const_zero, profileWithDigitWeightTail]
  rw [sum_ite, sum_ite_eq]
  split <;> simp_all [cellWeightedDigitProfile, add_comm, add_left_comm, not_lt]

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
    γ q.1 q.2 • normalizedStepFourierKernel S n N' (U q.2) q.1 E₁ E₂ with hxi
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
      simp [hxi, normalizedStepFourierKernel, primePointComplexFourierKernel, embedding_filtration_smul, ← projective_support_hom]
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
      rw [hxi, evaluation_fiber_smul_of_ne_zero,
        normalized_step_kernel_eval_prime_point S hW (hMeasurableCells q.2) (hUI q.2) (hm q hq) hk hE]
      rfl
    obtain ⟨ℒ, hflat, hmem⟩ := exists_flat_subcone_projective_assembly S hE s
    have heta q (hq : q ∈ t) : η q ∈ ℒ := hflat.smul _ _ (hmem _ _ (ha q hq) (hb q hq))
    have hbox := (eval_finset_box_eq_box_eval t ξ v
        ⟨ℒ, hflat, fun q hq ↦ heval q hq ▸ heta q hq⟩ (by
      intro q hq r hr hqr
      rw [heval q hq, heval r hr]
      simp [hxi, η, cone_pairing_smul_smul]
      gcongr
      have hu := hp q.2 (hm q hq)
      have hv := hp r.2 (hm r hr)
      have hc1 := hp q.2 (hm q hq).le
      have hd := hp r.2 (hm r hr).le
      simp only [pairing_projective_digit_pair_same S (ha q hq) (ha r hr) (hb q hq) (hb r hr)
        (hba q) (hba r) hE s, normalizedStepFourierKernel, cone_pairing_smul_smul]
      grw [← sum_cross_pairing_le_complex_kernels]
      rw [sum_sum_eq_diagonal_off_diagonal N' _ _ _
        (fun v _ ↦ pairing_projective_digit_pair_same S hu hv hc1 hd (hle q.2 q.1) (hle r.2 r.1) hE v)
        (fun v _ w _ hvw ↦ pairing_projective_digit_pair_cross S hu hv hc1 hd (hle q.2 q.1) (hle r.2 r.1) hE hvw)]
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
    · have hs d := sum_split_profiles_eq (U := U) γ hγ φ d
      rw [hs (1 - ε), hs ε]
      apply congrArg (fun f ↦ projectiveDigitPair S n f _ E₁ E₂ s)
      funext j μ
      rw [tsub_mul, one_mul, add_tsub_assoc_of_le (mul_le_of_le_one_left zero_le he)]
    · rw [hbox, hconst, cone_pairing_comm, DigitCombination.pairing_finset_box_eq_sum hflat (hmem _ _ hφ hφ) heta,
        cone_pairing_comm (finsetBoxFold t ξ) c]
      grw [← sum_pairing_le_finset_box_pairing]
      gcongr with q hq
      simp [hxi, η, cone_pairing_smul_right]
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

open Set in
private theorem pairing_unit_indicator_eq_set_moment {U} (hUI : U ⊆ openDigitInterval p) {f : ℝ → ℝ≥0}
    {t : ℝ≥0} (hf : ∀ μ ∈ U, f μ = t) :
    digitWeightPairing p (restrictToDigitInterval p f) (restrictedIdentityWeight U) = t * digitWeightMass p (restrictedIdentityWeight U) := by
  rw [digitWeightPairing, digitWeightMass, ← integral_const_mul]
  congr with μ
  by_cases μ ∈ U <;> simp_all [restrictToDigitInterval, restrictedIdentityWeight, hUI _]

open Set CompletedFamilyFiltration in
/-- A lower bound on a measurable test weight over the band gives a slope pairing bound with a reciprocal-cardinality and relative-width loss. -/
theorem off_node_slope_ge_weighted_step_bound (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {lo hi : ℝ} (hlo : 0 < lo)
    (hSetContainedInBand : U ⊆ Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    {v : OnePoint (ZMod p)} (statusFlagWeight : v ∉ N) {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') {r : ℝ → ℝ≥0} (hr : Measurable r) (hReductionBot : ∃ B : ℝ≥0, ∀ μ, r μ ≤ B) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ hi) (hStructureIdentity : ∀ μ ∈ U, t ≤ r μ) :
    m * digitWeightPairing p (restrictToDigitInterval p r) (restrictedIdentityWeight U) + t * digitWeightMass p (restrictedIdentityWeight U) * (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (assemblePrimePowerDigitFiltration S n (buildLocalModel n r) L) (normalizedStepFourierKernel S n N U m E₁ E₂) := open Finset in by
  classical
  have hJointUniform := IsProjectiveAdaptedBasis.joint_uniform_of_independent_vectors hE hF
  have hL := hJointUniform.joint_uniform_fst
  have hL' := hJointUniform.snd
  have hgm : Measurable (restrictedIdentityWeight U) := measurable_real_toNNReal.indicator hU
  have hgb : ∃ B : ℝ≥0, ∀ μ, restrictedIdentityWeight U μ ≤ B := ⟨hi.toNNReal, fun μ ↦ by
    by_cases hmu : μ ∈ U
    · simp [restrictedIdentityWeight, indicator_of_mem hmu]
      exact Real.toNNReal_le_toNNReal (hSetContainedInBand hmu).2
    simp_all [restrictedIdentityWeight]⟩
  have hUnitIndicatorMeasurable : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := by fun_prop
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ ↦ by
    by_cases hmu : μ ∈ U <;> simp [hmu]⟩
  have hle : ∀ μ, t * U.indicator (1 : ℝ → ℝ≥0) μ ≤ r μ := fun μ ↦ by
    by_cases hmu : μ ∈ U <;> simp_all
  set d : ℝ → ℝ≥0 := r - t • U.indicator 1 with differenceWeightDef
  have hdm : Measurable d := by fun_prop
  have hx := bounded_decreasing_full_depth_step (n := n) hUnitIndicatorMeasurable h1b
  have hd := bounded_decreasing_full_depth_step (n := n) hdm (hReductionBot.imp fun B hB μ ↦ tsub_le_self.trans (hB μ))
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
    have h := profile_overlap_le_adapted_pairing S hd (bounded_decreasing_digit_profile_zero n) hb he (by
    intro i μ _
    simp only [buildLocalModel]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega) hE hF w
    rw [assemble_prime_power_zero_profile S hL', box_zero_right, add_zero] at h
    rw [sum_eq_zero (by
      intro i _
      have h0 : buildLocalModel n d i ⊓ (0 : ℕ → ℝ → ℝ≥0) i = 0 := by
        funext μ
        simp
      rw [h0, restrict_digit_interval_zero, digit_weight_pairing_symm, digit_pairing_right_zero_eq]), add_zero] at h
    refine le_trans (le_of_eq ?_) h
    have hw := DigitProfilePairing.digit_weight_restrict_of_bounded (p := p)
      (hUnitIndicatorMeasurable.const_smul t) _ (fun μ ↦ mul_le_mul_of_nonneg_left (h1b.choose_spec μ) zero_le)
    have hd' := (is_small_bias_restrict_of_bounded (p := p) hdm (hReductionBot.imp fun B hB μ ↦ tsub_le_self.trans (hB μ)))
    have hsub := DigitProfilePairing.digit_weight_pairing_add_left (is_small_bias_restrict_of_bounded (p := p) hgm hgb) hd' hw
    rw [← DigitProfilePairing.restrict_digit_interval_add,
      show d + t • U.indicator 1 = r from funext fun μ ↦ tsub_add_cancel_of_le (hle μ),
      restrict_digit_set_weight_eq hUI, pairing_unit_indicator_eq_set_moment hUI
        (f := t • U.indicator 1) (t := t) (fun μ hμ ↦ by simp [hμ])] at hsub
    unfold limitTowerPairing
    have hs : ∀ i ∈ range n, digitWeightPairing p (restrictToDigitInterval p (buildLocalModel n d i)) (restrictToDigitInterval p (buildLocalModel m (restrictedIdentityWeight U) i)) =
        if i < m then digitWeightPairing p (restrictToDigitInterval p d) (restrictedIdentityWeight U) else 0 := by
      intro i hi
      by_cases hh : i < m <;> simp [buildLocalModel, mem_range.1 hi, hh, restrict_digit_set_weight_eq hUI,
        restrict_digit_interval_zero, digit_pairing_right_zero_eq]
    rw [sum_congr rfl hs, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    have hf : (range n).filter (fun i ↦ i < m) = range m := by
      ext i
      simp only [mem_filter, Finset.mem_range]
      omega
    rw [hf, card_range, hsub]
    ring
  have hGeneratedFamilyBound := ((le_inv_mul_iff₀ (Nat.cast_pos.2 (by omega) : (0 : ℝ) < N.card)).2 ((nsmul_eq_mul _ _).symm.trans_le (card_nsmul_le_sum N _ _ fun w _ ↦ hFunctionalEquationData w))).trans (mean_step_pairing_le_kernel_pairing S hW hU hUI hm hk hE _)
  set ξ := normalizedStepFourierKernel S n N U m E₁ E₂
  have hUniformCoreExistence := off_node_slope_ge_band_step_bound S hW hU hUI hlo hSetContainedInBand hm hk hE statusFlagWeight hF ht
  have hConvolutionClosed := slope_pairing_add_le_box ξ (primePointEmbedding (K := PrimeFieldClosure p) p v) (t • assemblePrimePowerDigitFiltration S n (buildLocalModel n (U.indicator 1)) L)
    (assemblePrimePowerDigitFiltration S n (buildLocalModel n d) L)
  rw [hsplit, assemble_prime_power_add S (hx.smul t) hd hL, assemble_prime_power_smul S hx t hL]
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


end ShuktaAnalysis.Cone
namespace ShuktaAnalysis.Cone.PartitionedFourierApproximation
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n}
  {a b c e : ℕ → ℝ → ℝ≥0} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

end ShuktaAnalysis.Cone.PartitionedFourierApproximation
namespace ShuktaAnalysis.Cone.PartitionedFourierApproximation
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type} [Fintype ι]

/-- A fine digit partition has disjoint measurable cells covering the digit interval with controlled relative widths and function oscillations. -/
def IsFineDigitPartition (p : ℕ) (δ : ℝ) {κ : Type} (f : κ → ℝ → ℝ) (U : ι → Set ℝ) :=
  (∀ i, MeasurableSet (U i)) ∧ Pairwise (Function.onFun Disjoint U) ∧ (⋃ i, U i) = openDigitInterval p ∧
    (∀ i, ∃ lo : ℝ, 0 < lo ∧ U i ⊆ Set.Icc lo ((1 + δ) * lo)) ∧
    ∀ k i, ∀ μ ∈ U i, ∀ mu1 ∈ U i, |f k μ - f k mu1| ≤ δ

/-- A finite family of bounded measurable functions admits a measurable digit partition with controlled relative widths and cellwise oscillations. -/
theorem exists_fine_digit_partition (hW : HasExplicitDigitIntervalCriteria) {δ : ℝ} (hdelta : 0 < δ) {κ} [Fintype κ] (f : κ → ℝ → ℝ)
    (hf : ∀ k, Measurable (f k) ∧ ∃ B : ℝ, ∀ μ, |f k μ| ≤ B) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set ℝ), IsFineDigitPartition p δ f U := by
  have h0 := bounded_decreasing_digit_profile_zero 0
  obtain ⟨ι, hiota, U, -, -, hMeasurableCells, parts_disjoint, hUc, hlo, -, -, -, -, -, hLocalSlopeSupportBounds⟩ :=
    exists_piecewise_linear_gap_approx (p := p) hW (fun _ ↦ h0) (fun _ ↦ h0)
      (fun _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩) hdelta f hf
  exact ⟨ι, hiota, U, hMeasurableCells, parts_disjoint, hUc, hlo, hLocalSlopeSupportBounds⟩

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

theorem cell_weighted_profile_eq_zero_outside (γ : ℕ → ι → ℝ≥0) (m : ℕ) {μ} (hmu : ∀ i, μ ∉ U i) : cellWeightedDigitProfile U γ m μ = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by simp [restrictedIdentityWeight, Set.indicator_of_notMem (hmu i)]

open Set in
theorem cell_weighted_profile_apply_of_mem (parts_disjoint : Pairwise (Function.onFun Disjoint U)) γ m {i} {μ}
    (hmu : μ ∈ U i) : cellWeightedDigitProfile U γ m μ = γ m i * μ.toNNReal := by
  unfold cellWeightedDigitProfile
  rw [Finset.sum_eq_single i]
  · simp [restrictedIdentityWeight, indicator_of_mem hmu]
  · intro j _ hj
    simp [restrictedIdentityWeight, indicator_of_notMem (fun h ↦ disjoint_left.1 (parts_disjoint hj) h hmu)]
  simp

theorem cell_gap_infimum_mul_le_gap {m} (hm : m < n) {i} {μ} (hmu : μ ∈ U i) (hpos : 0 < μ) :
    cellGapInfimum n U A C m i * μ.toNNReal ≤ A m μ - C m μ := by
  unfold cellGapInfimum
  rw [if_pos hm]
  exact (mul_le_mul_of_nonneg_right (ciInf_le (OrderBot.bddBelow _) (⟨μ, hmu⟩ : U i)) zero_le).trans_eq (by simp_all)

open Finset in
theorem filter_range_gt_eq_Ico_succ (n j : ℕ) : (range n).filter (j < ·) = Ico (j + 1) n := by
  aesop

theorem cell_gap_profile_le_digit_gap (parts_disjoint : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) m μ :
    cellWeightedDigitProfile U (cellGapInfimum n U A C) m μ ≤ A m μ - C m μ := by
  by_cases hmu : ∃ i, μ ∈ U i
  · obtain ⟨i, hi⟩ := hmu
    rw [cell_weighted_profile_apply_of_mem parts_disjoint _ _ hi]
    by_cases hm : m < n
    · exact cell_gap_infimum_mul_le_gap hm hi (hpos i μ hi)
    · simp [cellGapInfimum, hm]
  · push_neg at hmu
    rw [cell_weighted_profile_eq_zero_outside _ _ hmu]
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
        exact (add_le_add h2 h1).trans ((tsub_add_cancel_of_le (hAC (j + 1) μ hDigitIntervalMeasurable).1).trans_le (hAC j μ hDigitIntervalMeasurable).2)
      simp_all
  · rw [sum_eq_zero fun m _ ↦ cell_weighted_profile_eq_zero_outside _ m (fun i hi ↦ hDigitIntervalMeasurable (hUc ▸ Set.mem_iUnion.2 ⟨i, hi⟩))]
    simp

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
        rw [le_tsub_iff_right hGapTailLeLowerProfile, ← add_assoc, add_comm (C (j + 1) μ - _) _, add_assoc,
          tsub_add_cancel_of_le hS]
        exact (add_le_add h2 le_rfl).trans ((tsub_add_cancel_of_le (hAC (j + 1) μ hDigitIntervalMeasurable).1).trans_le (hAC j μ hDigitIntervalMeasurable).2)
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

/-- Fine partition cells lie inside the positive digit interval and their gap coefficients vanish at indices beyond the depth. -/
theorem fine_partition_pos_subset_gap_zero {dl : ℝ} {κ : Type} {f : κ → ℝ → ℝ} {U : ι → Set ℝ} (hU : IsFineDigitPartition p dl f U) :
    (∀ i, ∀ μ ∈ U i, 0 < μ) ∧ (∀ i, U i ⊆ openDigitInterval p) ∧ ∀ m, n ≤ m → cellGapInfimum n U A C m = 0 :=
  let sub := iUnion_subset_iff.mp hU.2.2.1.subset
  ⟨fun i _ h ↦ digit_parameter_pos_of_mem $ sub i h, sub, fun m h ↦ funext fun _ ↦ ite_eq_right h.not_gt⟩

omit [Fintype J] in
/-- The normalized gaps and auxiliary profile functions used to build the partition are measurable and bounded after restriction to the digit interval. -/
theorem partition_test_functions_bounded_meas (hA : IsBoundedDecreasingDigitProfile n A) (hC : IsBoundedDecreasingDigitProfile n C) (ρ : J → ℕ → ℝ → ℝ≥0)
    (hrho : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ openDigitInterval p, (ρ j m μ : ℝ) ≤ μ) :
    ∀ k, Measurable (partitionTestFunctions p n A C ρ k) ∧ ∃ B : ℝ, ∀ μ, |partitionTestFunctions p n A C ρ k μ| ≤ B := by
  rcases hA with ⟨ma, ⟨a, ha⟩, -⟩
  rcases hC with ⟨mc, ⟨c, hc⟩, -⟩
  simp [openDigitInterval, forall_and] at hrho
  cases hrho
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
theorem partitioned_kernel_lift_pairing_nonneg (hW : HasExplicitDigitIntervalCriteria) {N'} (hN' : 3 ≤ N'.card)
    (hC : IsBoundedDecreasingDigitProfile n C) (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    {dl} {κ : Type} {f : κ → ℝ → ℝ} {U : ι → Set ℝ} (hU : IsFineDigitPartition p dl f U) :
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

/-- The cellwise gap coefficients times set-weight energies sum to at most the integrated first moment of the original digit gap. -/
theorem cell_gap_energy_sum_le_gap_moment (hA : IsBoundedDecreasingDigitProfile n A) (hC : IsBoundedDecreasingDigitProfile n C)
    (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {dl : ℝ} {κ : Type} {f : κ → ℝ → ℝ}
    {U : ι → Set ℝ} (hU : IsFineDigitPartition p dl f U) :
    ∑ q ∈ range n ×ˢ Finset.univ,
        (cellGapInfimum n U A C q.1 q.2 : ℝ) * digitWeightPairing p (restrictedIdentityWeight (U q.2)) (restrictedIdentityWeight (U q.2)) ≤
      ∑ m ∈ range n, ∫ μ in openDigitInterval p, ((A m μ : ℝ) - C m μ) * μ ∂logDigitMeasure p := by
  obtain ⟨hMeasurableCells, parts_disjoint, hUc, -, -⟩ := hU
  have hUI := fun i ↦ hUc ▸ subset_iUnion U i
  obtain ⟨hWitnessEstimate, ⟨hProfileUniformBound, hBA⟩, -, -⟩ := hA
  obtain ⟨hLowerProfileMeasurable, ⟨lowerProfileBound, hBC⟩, -, -⟩ := hC
  have hgi : ∀ m i, IntegrableOn (fun μ ↦ ((A m μ : ℝ) - C m μ) * μ) (U i) (logDigitMeasure p) := fun m i ↦
    (integrable_const (((hProfileUniformBound : ℝ) + lowerProfileBound) * p)).mono'
      (((hWitnessEstimate m).coe_nnreal_real.sub (hLowerProfileMeasurable m).coe_nnreal_real).mul measurable_id).aestronglyMeasurable
      (ae_restrict_of_forall_mem (hMeasurableCells i) fun μ hmu ↦ by
        have := hUI i hmu
        rw [norm_eq_abs, abs_mul, abs_of_pos (show 0 < μ by linarith [this.1])]
        exact mul_le_mul (abs_le.2 ⟨by linarith [NNReal.coe_le_coe.2 (hBC m μ)], by linarith [NNReal.coe_le_coe.2 (hBA m μ)]⟩)
          this.2.le (by linarith [this.1]) (by positivity))
  rw [sum_product]
  refine sum_le_sum fun m hm ↦ ?_
  rw [← hUc, integral_iUnion_fintype hMeasurableCells parts_disjoint fun i ↦ hgi m i]
  refine sum_le_sum fun i _ ↦ ?_
  rw [Finset.mem_range] at hm
  unfold digitWeightPairing
  rw [← integral_const_mul, ← integral_indicator (hMeasurableCells i)]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ ↦ by positivity) ?_
    (Filter.Eventually.of_forall fun μ ↦ ?_)
  · rw [integrable_indicator_iff (hMeasurableCells i)]
    simp_all
  · by_cases hmu : μ ∈ U i
    · have hpos : 0 < μ := by linarith [(hUI i hmu).1]
      simp [restrictedIdentityWeight, indicator_of_mem hmu, coe_toNNReal _ hpos.le]
      have h2 : (cellGapInfimum n U A C m i : ℝ) * μ ≤ (A m μ : ℝ) - C m μ := by
        have h1 := NNReal.coe_le_coe.2 (cell_gap_infimum_mul_le_gap (A := A) (C := C) hm hmu hpos)
        rwa [NNReal.coe_mul, coe_toNNReal _ hpos.le, NNReal.coe_sub (hAC m μ (hUI i hmu)).1] at h1
      nlinarith
    · simp [restrictedIdentityWeight, indicator_of_notMem hmu]

/-- The defect of the partitioned kernel is bounded by the integrated digit gap weighted by the digit parameter. -/
theorem partitioned_kernel_defect_le_gap (hW : HasExplicitDigitIntervalCriteria) {N'} (hN' : 3 ≤ N'.card) (hA : IsBoundedDecreasingDigitProfile n A)
    (hC : IsBoundedDecreasingDigitProfile n C) (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    {dl} {κ : Type} {f : κ → ℝ → ℝ} {U : ι → Set ℝ} (hU : IsFineDigitPartition p dl f U) :
    (partitionedStepFourierKernel S n N' U A C E₁ E₂).degreeDefect ≤ ∑ m ∈ range n, ∫ μ in openDigitInterval p, ((A m μ : ℝ) - C m μ) * μ ∂logDigitMeasure p := by
  obtain ⟨meas, disj, cov, -⟩ := id hU
  have hi := iUnion_subset_iff.1 cov.le
  refine' le_trans (toReal_mono _ $ le_trans (extended_degree_box_le_add ..) $
    add_le_add_left (finset_box_defect_le_sum ..) _) _
  all_goals simp only [extended_degree_const_filtration, add_zero, sum_ne_top]
  swap
  rw [toReal_sum]
  -- The same finiteness bound justifies monotonicity and distribution of toReal.
  all_goals try
    simp
    intros
    apply HasFiniteFiltrationDegree.smul
    apply normalized_step_kernel_finite
    all_goals apply_assumption
  refine (sum_le_sum fun q hq ↦ ?_).trans (cell_gap_energy_sum_le_gap_moment hA hC hAC hU)
  have hm := mem_range.1 (mem_product.1 hq).1
  rw [extended_filtration_degree_smul, toReal_mul, ← CompletedFamilyFiltration.degreeDefect]
  grw [normalized_step_kernel_defect_le S hW (meas q.2) (hi q.2) hm hN' hE,
    mul_le_of_le_one_left (digit_weight_pairing_nonneg ..) (sub_le_self _ $ by positivity)]
  simp

private theorem tower_pairing_decomp {κ : Type} (t : Finset κ) (w : κ → ℝ≥0) {b c φ : ℕ → ℝ → ℝ≥0} {g : κ → ℕ → ℝ → ℝ≥0}
    (hb : IsBoundedDecreasingDigitProfile n b) (hphi : IsBoundedDecreasingDigitProfile n φ)
    (hg : ∀ q ∈ t, ∀ i, IsDigitWeight p (restrictToDigitInterval p (g q i)))
    (h : ∀ i μ, μ ∈ openDigitInterval p → c i μ = ((∑ q ∈ t, w q • g q) + φ) i μ) :
    limitTowerPairing p n b c = ∑ q ∈ t, (w q : ℝ) * limitTowerPairing p n b (g q) + limitTowerPairing p n b φ := by
  have hr i : restrictToDigitInterval p (c i) = ∑ q ∈ t, w q • restrictToDigitInterval p (g q i) + restrictToDigitInterval p (φ i) := by
    funext μ
    by_cases hμ : μ ∈ openDigitInterval p <;>
      simp [restrictToDigitInterval, hμ, h, Finset.sum_apply]
  simp_rw [limitTowerPairing, mul_sum, sum_comm (s := t), ← sum_add_distrib, hr]
  refine sum_congr rfl fun i _ ↦ ?_
  have bd := DigitCutoffIdentities.is_digit_weight_restrict_profile (p := p) hb i
  rw [digit_weight_pairing_add_right (ProjectiveProfileDecomposition.is_digit_weight_finset_sum t _ fun q hq ↦ (hg q hq i).smul _) (DigitCutoffIdentities.is_digit_weight_restrict_profile hphi i) bd,
    ProjectiveProfileDecomposition.digitWeightPairing_sum_smul t _ _ (fun q hq ↦ hg q hq i) bd]

/-- The pairing against the lower profile splits into the residual profile pairing and the cell-weighted sum of its cutoff step pairings. -/
theorem lower_profile_pairing_eq_residual_sum (hW : HasExplicitDigitIntervalCriteria) (hC : IsBoundedDecreasingDigitProfile n C)
    (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {dl : ℝ} {κ : Type} {f : κ → ℝ → ℝ}
    {U : ι → Set ℝ} (hU : IsFineDigitPartition p dl f U) {b : ℕ → ℝ → ℝ≥0} (hb : IsBoundedDecreasingDigitProfile n b) :
    limitTowerPairing p n b C = limitTowerPairing p n b (residualLowerDigitProfile n U A C) +
      ∑ q ∈ Finset.range n ×ˢ Finset.univ,
        (cellGapInfimum n U A C q.1 q.2 : ℝ) * limitTowerPairing p n b (buildLocalModel q.1 (restrictedIdentityWeight (U q.2))) := by
  obtain ⟨hpos, hUI, hγ⟩ := fine_partition_pos_subset_gap_zero (A := A) (C := C) (n := n) hU
  let γ := cellGapInfimum n U A C
  let φ := residualLowerDigitProfile n U A C
  let g (q : ℕ × ι) := buildLocalModel q.1 (restrictedIdentityWeight (U q.2))
  refine (tower_pairing_decomp _ (fun q : ℕ × ι ↦ γ q.1 q.2) (g := g) hb
    (residual_lower_profile_bounded_decreasing hC hU.1 hU.2.1 hpos hU.2.2.1 hAC)
    (fun q _ ↦ DigitCutoffIdentities.is_digit_weight_restrict_profile (ProfileStepRemoval.set_step_profile_of_digit_criteria (n := q.1) hW (hU.1 q.2) (hUI q.2) le_rfl)) fun j μ _ ↦ ?_).trans (add_comm _ _)
  have hg q : lowerSplitDigitProfile (U q.2) q.1 0 = g q := by
    funext i
    simp [g, lowerSplitDigitProfile, buildLocalModel]
  have h := congrFun (congrFun (sum_split_profiles_eq (U := U) γ hγ φ 0) j) μ
  simp only [hg, zero_mul, add_zero] at h
  exact (tsub_add_cancel_of_le (tail_bound_of_integral_comparison hU.2.1 hpos hU.2.2.1 hAC j μ)).symm.trans h.symm

private theorem cell_gap_osc (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {J : Type} {ρ : J → ℕ → ℝ → ℝ≥0} {dl : ℝ} {U : ι → Set ℝ}
    (hU : IsFineDigitPartition p dl (partitionTestFunctions p n A C ρ) U) {m : ℕ} (hm : m < n) {i : ι} {μ : ℝ} (hi : μ ∈ U i) :
    (A m μ : ℝ) - C m μ ≤ (cellGapInfimum n U A C m i + dl) * μ := by
  have hUI := fun i ↦ (subset_iUnion U i).trans hU.2.2.1.le
  have hmu := hUI i hi
  have : Nonempty (U i) := by aesop
  refine (div_le_iff₀ (by linarith [hmu.1])).1 (sub_le_iff_le_add.1 ?_)
  simp only [cellGapInfimum, hm, ↓reduceIte, coe_iInf]
  refine le_ciInf fun ⟨x, hx⟩ ↦ ?_
  have ho := hU.2.2.2.2 (Sum.inl ⟨m, hm⟩) i μ hi x hx
  simp [partitionTestFunctions, indicator_of_mem hmu, indicator_of_mem (hUI i hx)] at ho
  rw [NNReal.coe_div, NNReal.coe_sub (hAC m x (hUI i hx)).1, coe_toNNReal _ (by linarith [(hUI i hx).1])]
  grind

end ShuktaAnalysis.Cone.PartitionedFourierApproximation
open MeasureTheory
open scoped NNReal
namespace ShuktaAnalysis.Cone.PartitionedFourierApproximation
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J]


end ShuktaAnalysis.Cone.PartitionedFourierApproximation
open MeasureTheory
open scoped NNReal BigOperators
namespace ShuktaAnalysis.Cone.PartitionedFourierApproximation
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}


end ShuktaAnalysis.Cone.PartitionedFourierApproximation
end
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone.PartitionedFourierApproximation
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J] {ι : Type} [Fintype ι]

theorem coe_ciInf_on_set_le_of_bound {U : Set ℝ} {f : ℝ → ℝ≥0} {t : ℝ} (ht : 0 ≤ t) (h : ∀ μ ∈ U, (f μ : ℝ) ≤ t) :
    ((⨅ μ : U, f μ : ℝ≥0) : ℝ) ≤ t := by
  rcases isEmpty_or_nonempty U with hU | ⟨⟨μ, hmu⟩⟩
  · simp_all
  · exact (NNReal.coe_le_coe.2 (ciInf_le (OrderBot.bddBelow _) (⟨μ, hmu⟩ : U))).trans (h μ hmu)

theorem ciInf_on_set_le_of_mem {U : Set ℝ} {f : ℝ → ℝ≥0} {μ : ℝ} (hmu : μ ∈ U) : (⨅ μ : U, f μ : ℝ≥0) ≤ f μ :=
  ciInf_le (OrderBot.bddBelow _) (⟨μ, hmu⟩ : U)

theorem integrable_of_bounded_log_digit {f : ℝ → ℝ} (hf : Measurable f) (B : ℝ) (hB : ∀ μ, |f μ| ≤ B) :
    Integrable f (logDigitMeasure p) :=
  (integrable_const B).mono' hf.aestronglyMeasurable (.of_forall hB)


theorem fourier_pairing_lower_bound (hW : HasExplicitDigitIntervalCriteria) {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {lo dl : ℝ} (hlo : 0 < lo)
    (base_error_le_comparison_error : 0 ≤ dl) (hSetContainedInBand : U ⊆ Set.Icc lo ((1 + dl) * lo)) {m : ℕ} (hm : m < n) {v : OnePoint (ZMod p)}
    (statusFlagWeight : v ∉ N') {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0}
    (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) {extraDigitWeight : ℝ → ℝ≥0} (hExtraWeightLeDigitParameter : ∀ μ ∈ U, (extraDigitWeight μ : ℝ) ≤ μ)
    (hExtraWeightGapBound : ∀ μ ∈ U, c m μ + extraDigitWeight μ ≤ a m μ)
    (hProjectionPreserves : (∃ t : ℝ≥0, ∀ μ ∈ openDigitInterval p, extraDigitWeight μ ≤ t ∧ t ≤ a (n - 1) μ) ∨
      ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) :
    limitTowerPairing p n (a + c) (buildLocalModel m (restrictedIdentityWeight U)) + digitWeightPairing p (restrictToDigitInterval p (c m)) (restrictedIdentityWeight U) +
        ((⨅ μ : U, extraDigitWeight μ : ℝ≥0) : ℝ) * digitWeightMass p (restrictedIdentityWeight U) *
          (1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ - (2 * n + 3) * dl) ≤
      CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (assemblePrimePowerDigitFiltration S n a L ⊞₂ assemblePrimePowerDigitFiltration S n c L') (normalizedStepFourierKernel S n N' U m E₁ E₂) := by
  set r : ℝ≥0 := ⨅ μ : U, extraDigitWeight μ
  set hi : ℝ := (1 + dl) * lo with bandUpperEndpointDef
  have hhi : 0 < hi := by positivity
  have hEndpointsOrdered : lo ≤ hi := by nlinarith
  have hGapInfimumLeBandUpper : (r : ℝ) ≤ hi := coe_ciInf_on_set_le_of_bound hhi.le fun μ hmu ↦ (hExtraWeightLeDigitParameter μ hmu).trans (hSetContainedInBand hmu).2
  have hℓ : 0 ≤ digitWeightMass p (restrictedIdentityWeight U) := integral_nonneg fun μ ↦ NNReal.coe_nonneg _
  have hScaledSetMomentNonneg : 0 ≤ (r : ℝ) * digitWeightMass p (restrictedIdentityWeight U) := by positivity
  have hn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  have heps : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
  rcases hProjectionPreserves with ⟨t, ht⟩ | hint
  · have hCardMulLoEq := fun μ hmu ↦
      (add_le_add le_rfl (ciInf_on_set_le_of_mem (f := extraDigitWeight) hmu)).trans (hExtraWeightGapBound μ hmu)
    trans limitTowerPairing p n (a + c) (buildLocalModel m (restrictedIdentityWeight U)) +
      digitWeightPairing p (restrictToDigitInterval p (c m)) (restrictedIdentityWeight U) +
      r * digitWeightMass p (restrictedIdentityWeight U) * (1 - 3 * (N'.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi))
    · have h2 : 1 - lo / hi ≤ dl := by
        rw [sub_le_comm, le_div_iff₀ hhi]
        nlinarith
      bound
    · exact open ConstantProfileExtraction ProfileStepRemoval IsLocallyUniform CompletedFamilyFiltration in by
        have hra μ (hmu : μ ∈ openDigitInterval p) : r ≤ a (n - 1) μ :=
          (NNReal.coe_le_coe.1 (coe_ciInf_on_set_le_of_bound (U := U) t.coe_nonneg
            fun x hx ↦ NNReal.coe_le_coe.2 (ht x (hUI hx)).1)).trans (ht μ hmu).2
        classical
        have hJointUniform := IsProjectiveAdaptedBasis.joint_uniform_of_independent_vectors hE hF
        have hL := joint_uniform_fst hJointUniform
        have hL' := snd hJointUniform
        have hbeta := constant_step_bounded_decreasing n r
        have ha' := sub_constant_step_bounded_decreasing ha r
        have hb := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m + 1) (by omega)
        have he := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m) (by omega)
        have hA : assemblePrimePowerDigitFiltration S n a L = assemblePrimePowerDigitFiltration S n (buildLocalModel n (fun _ : ℝ ↦ r)) L ⊞₂ assemblePrimePowerDigitFiltration S n (subConstantDigitStep n r a) L := by
          rw [← assemble_prime_power_add S hbeta ha' hL]
          exact congrFun (assemble_digit_filtration_congr_on S fun i μ hmu ↦ profile_eq_const_step_add_residual ha hra i μ hmu) L
        have hNormNonneg := bounded_decreasing_digit_profile_zero n
        have fx := (S.small_bias_cone_is_flat hL).2 _ (prime_power_assembly_mem_cone S hbeta (E := L))
        have fx' := (S.small_bias_cone_is_flat hL).2 _ (prime_power_assembly_mem_cone S ha' (E := L))
        have hFirstBasisFiltrationProperties := (S.small_bias_cone_is_flat hL).2 _ (prime_power_assembly_mem_cone S ha (E := L))
        have hLeftFiltrationGenerated := (S.small_bias_cone_is_flat hL').2 _ (prime_power_assembly_mem_cone S hNormNonneg (E := L'))
        have hFixedLeftBox := (S.small_bias_cone_is_flat hL').2 _ (prime_power_assembly_mem_cone S hc (E := L'))
        rw [hA] at hFirstBasisFiltrationProperties
        have hIndependentBoxRearrange := (box_product_identities_of_indep (indep_generated_of_disjoint_supports hJointUniform) fx.1 fx'.1 hFirstBasisFiltrationProperties.1 fx.2 fx'.2 hLeftFiltrationGenerated.2 hFixedLeftBox.2).2.2
        rw [assemble_prime_power_zero_profile S hL', box_zero_right, box_zero_left] at hIndependentBoxRearrange
        have hConvolutionClosed := slope_pairing_add_le_box (normalizedStepFourierKernel S n N' U m E₁ E₂) (primePointEmbedding (K := PrimeFieldClosure p) p v)
          (assemblePrimePowerDigitFiltration S n (buildLocalModel n (fun _ : ℝ ↦ r)) L) (assemblePrimePowerDigitFiltration S n (subConstantDigitStep n r a) L ⊞₂ assemblePrimePowerDigitFiltration S n c L')
        have hProfileOrStepWitness := slope_ge_band_weight_lower_bound S hW hU hUI hlo hSetContainedInBand hm hk hE statusFlagWeight hF (r := fun _ : ℝ ↦ r) measurable_const
          ⟨r, fun _ ↦ le_rfl⟩ (t := r) hGapInfimumLeBandUpper (fun _ _ ↦ le_rfl)
        have hGeneratedFamilyBound := ((le_inv_mul_iff₀ (Nat.cast_pos.2 (by omega) : (0 : ℝ) < N'.card)).2 ((nsmul_eq_mul _ _).symm.trans_le (Finset.card_nsmul_le_sum N' _ _ fun w _ ↦ profile_overlap_le_adapted_pairing S ha' hc hb he (fun i μ _ ↦ by simp only [buildLocalModel]; bound) hE hF w))).trans (mean_step_pairing_le_kernel_pairing S hW hU hUI hm hk hE _)
        have hShiftNonnegative := profile_valuation_eq_after_const_split hW hU hUI ha hc hm hra hCardMulLoEq
        grind
  · set θ : ℝ≥0 := r / hi.toNNReal with constGapScaleDef
    have hCutoffScaleRelation : (θ : ℝ) = r / hi := by
      rw [constGapScaleDef, NNReal.coe_div, Real.coe_toNNReal _ hhi.le]
    have htheta : θ ≤ 1 := by
      rw [← NNReal.coe_le_coe, hCutoffScaleRelation, NNReal.coe_one, div_le_one hhi]
      simp_all
    have hScaledDigitWeightLeGap : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ := by
      intro μ hmu
      have hBandLowerEndpointLePoint := (hSetContainedInBand hmu).1
      have hSetPointLeUpperEndpoint := (hSetContainedInBand hmu).2
      have h1 : θ * μ.toNNReal ≤ r := by
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, hCutoffScaleRelation, Real.coe_toNNReal _ (by linarith)]
        rw [div_mul_eq_mul_div, div_le_iff₀ hhi]
        nlinarith
      exact h1.trans ((ciInf_on_set_le_of_mem hmu).trans (le_tsub_of_add_le_left (hExtraWeightGapBound μ hmu)))
    rw [ConstantProfileExtraction.profile_pairing_adjacent_steps_eq hW hU hUI ha hc hm]
    trans limitTowerPairing p n a (buildLocalModel m (restrictedIdentityWeight U)) +
      limitTowerPairing p n c (buildLocalModel (m + 1) (restrictedIdentityWeight U)) +
      θ * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) *
        (1 - (2 * n + 2) * (N'.card : ℝ)⁻¹)
    · let ℓ := digitWeightMass p (restrictedIdentityWeight U)
      let Q := digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U)
      have hX : (r : ℝ) * ℓ * (1 - dl) ≤ θ * Q ∧ (θ : ℝ) * Q ≤ r * ℓ := open Set in by
        rw [hCutoffScaleRelation]
        dsimp only [ℓ, Q]
        let v μ := (restrictedIdentityWeight U μ : ℝ)
        have hm := (measurable_real_toNNReal.indicator hU).coe_nnreal_real
        have hv μ (hμ : μ ∈ U) : v μ = μ := by
          simp only [v, restrictedIdentityWeight, indicator_of_mem hμ, Real.coe_toNNReal _ (hlo.le.trans (hSetContainedInBand hμ).1)]
        have h0 μ (hμ : μ ∉ U) : v μ = 0 := by simp [v, restrictedIdentityWeight, hμ]
        have hB μ : |v μ| ≤ hi := by
          by_cases hμ : μ ∈ U
          · rw [hv μ hμ, abs_of_nonneg (hlo.le.trans (hSetContainedInBand hμ).1)]
            exact (hSetContainedInBand hμ).2
          · simp [h0 μ hμ, hhi.le]
        have hvI := integrable_of_bounded_log_digit (p := p) hm hi hB
        have hj := hvI.mul_bdd hm.aestronglyMeasurable (.of_forall hB)
        have hp μ : (r : ℝ) * v μ * (1 - dl) ≤ r / hi * (v μ * v μ) ∧ (r : ℝ) / hi * (v μ * v μ) ≤ r * v μ := by
          by_cases hμ : μ ∈ U
          · obtain ⟨hl, hu⟩ := hSetContainedInBand hμ
            have hμ0 := hlo.le.trans hl
            have hL : (1 - dl) * hi ≤ μ := by rw [bandUpperEndpointDef]; nlinarith only [hl, mul_nonneg (sq_nonneg dl) hlo.le]
            rw [hv μ hμ]
            constructor <;> rw [div_mul_eq_mul_div]
            · rw [le_div_iff₀ hhi]
              nlinarith only [mul_le_mul_of_nonneg_left hL (mul_nonneg r.coe_nonneg hμ0)]
            · rw [div_le_iff₀ hhi]
              nlinarith only [mul_le_mul_of_nonneg_left (show μ ≤ hi from hu) (mul_nonneg r.coe_nonneg hμ0)]
          · simp [h0 μ hμ]
        simp only [digitWeightMass, digitWeightPairing, ← integral_const_mul, ← integral_mul_const]
        exact ⟨integral_mono ((hvI.const_mul r).mul_const _) (hj.const_mul _) fun μ ↦ (hp μ).1,
          integral_mono (hj.const_mul _) (hvI.const_mul r) fun μ ↦ (hp μ).2⟩
      obtain ⟨hX1, hX2⟩ := hX
      set F : ℝ := 1 - (2 * n + 2) * (N'.card : ℝ)⁻¹
      have hModifiedTermAtOne : F ≤ 1 := by nlinarith
      nlinarith
    · exact open Real CompletedFamilyFiltration ProfileStepRemoval ShiftedStepKernelBounds in by
        classical
        set ξ := normalizedStepFourierKernel S n N' U m E₁ E₂
        set κ := digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U)
        set Φ := fun w ↦ projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ w
        set u := projectiveDigitPair S n (upperSplitDigitProfile U m (N'.card : ℝ≥0)⁻¹) (lowerSplitDigitProfile U m (N'.card : ℝ≥0)⁻¹) E₁ E₂ v
        set cellGradeComplement := assemblePrimePowerDigitFiltration S n (fun i μ ↦ a i μ - θ * buildLocalModel (m + 1) (restrictedIdentityWeight U) i μ) L ⊞₂
          assemblePrimePowerDigitFiltration S n (fun i μ ↦ c i μ - θ * buildLocalModel m (restrictedIdentityWeight U) i μ) L'
        set G := limitTowerPairing p n a (buildLocalModel m (restrictedIdentityWeight U)) + limitTowerPairing p n c (buildLocalModel (m + 1) (restrictedIdentityWeight U))
        have hScalarNeZero : (0 : ℝ) < N'.card := Nat.cast_pos.2 (by omega)
        have heps0 := inv_pos.mpr hScalarNeZero
        have idempotent_sub_one_mem_prime_pow : (N'.card : ℝ)⁻¹ ≤ 1 := by bound
        have hEnergyOrPenaltyNonneg : 0 ≤ κ := integral_nonneg fun μ ↦ by positivity
        have hsplit := extract_step_from_profile_pair S hW hU hUI hm hk hE hF ha hc hint htheta hScaledDigitWeightLeGap
        have hConvolutionClosed := slope_pairing_add_le_box ξ (primePointEmbedding (K := PrimeFieldClosure p) p v) (θ • Φ v) cellGradeComplement
        have hlip := slope_pairing_sub_le_dist_mul_norm (ξ := ξ) (s := primePointEmbedding (K := PrimeFieldClosure p) p v) (z := θ • u) (z' := θ • Φ v)
        have hFiberCardOrComparison := step_norm_sq_mul_le_off_point_slope S hW hU hUI hm hk hE statusFlagWeight θ htheta
        have hgen := mean_step_pairing_le_kernel_pairing S hW hU hUI hm hk hE cellGradeComplement
        have hNormPreservation := normalized_step_kernel_norm_sq S hW hU hUI hm hk hE
        have hStepDistanceError := dist_split_assembly_le_step_error S hW hU hUI hm hk hE v
        have hdist : dist (θ • u) (θ • Φ v) ≤ θ * (2 * (N'.card : ℝ)⁻¹ * √κ) := by
          rw [dist_scale_cone_points]
          nlinarith
        have hGeneratedFamilyBound := ((le_inv_mul_iff₀ hScalarNeZero).2 ((nsmul_eq_mul _ _).symm.trans_le (Finset.card_nsmul_le_sum N' _ _ fun w hw ↦ step_removed_pairing_lower_bound S hW hU hUI hm hk hE hF ha hc hint htheta hScaledDigitWeightLeGap (fun h ↦ statusFlagWeight (h ▸ hw))))).trans hgen
        set r := radialNorm ξ
        have hr0 : 0 ≤ r := dist_nonneg
        set s := √κ
        have hs0 : 0 ≤ s := sqrt_nonneg _
        have hss := sq_sqrt hEnergyOrPenaltyNonneg
        have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
        set ε := (N'.card : ℝ)⁻¹
        have hX : (2 * m + 1 - 2 * ε + 2 * ε ^ 2) ≤ ((n : ℝ) + ε) ^ 2 := by nlinarith
        have hr : r ≤ ((n : ℝ) + ε) * s := by
          have h2 : r ^ 2 ≤ (((n : ℝ) + ε) * s) ^ 2 := by
            rw [hNormPreservation, mul_pow, hss]
            bound
          exact (sq_le_sq₀ hr0 (mul_nonneg (by positivity) hs0)).1 h2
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


open Set in
/-- Pairing a bounded digit weight against the gap is bounded by the cellwise gap infimum sum plus an error linear in the partition mesh. -/
theorem digit_gap_pairing_le_cell_sum_add_error (hA : IsBoundedDecreasingDigitProfile n A) (hC : IsBoundedDecreasingDigitProfile n C)
    (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {J : Type} [Fintype J]
    {ρ : J → ℕ → ℝ → ℝ≥0} {dl : ℝ} (base_error_le_comparison_error : 0 ≤ dl) {U : ι → Set ℝ} (hU : IsFineDigitPartition p dl (partitionTestFunctions p n A C ρ) U)
    {m : ℕ} (hm : m < n) {g : ℝ → ℝ≥0} (hg : Measurable g) {B : ℝ≥0} (hB : ∀ μ, g μ ≤ B) :
    digitWeightPairing p (restrictToDigitInterval p g) (restrictToDigitInterval p (A m - C m)) ≤
      ∑ i, (cellGapInfimum n U A C m i : ℝ) * digitWeightPairing p (restrictToDigitInterval p g) (restrictedIdentityWeight (U i)) +
        dl * (B * p * (logDigitMeasure p).real univ) := by
  classical
  have hUI i := (subset_iUnion U i).trans hU.2.2.1.le
  have hw := (DigitProfilePairing.digit_weight_restrict_of_bounded (p := p) hg B hB).1
  have iU i := integrable_mul_of_flat_rep hw (DigitProfileExtraction.is_digit_weight_of_measurable_subset (hU.1 i) (hUI i))
  have hS := integrable_finsetSum (Finset.univ : Finset ι) fun i _ ↦ (iU i).const_mul (cellGapInfimum n U A C m i : ℝ)
  have hI := integrable_mul_of_flat_rep hw (DigitProfilePairing.digit_weight_restrict_profile_sub hA hC m).1
  unfold digitWeightPairing
  calc ∫ μ, (restrictToDigitInterval p g μ : ℝ) * (restrictToDigitInterval p (A m - C m) μ : ℝ) ∂logDigitMeasure p
      ≤ ∫ μ, (∑ i, (cellGapInfimum n U A C m i : ℝ) * ((restrictToDigitInterval p g μ : ℝ) * (restrictedIdentityWeight (U i) μ : ℝ)) +
          dl * (B * p)) ∂logDigitMeasure p := by
        refine integral_mono hI (hS.add (integrable_const _)) fun μ ↦ ?_
        by_cases hmu : μ ∈ openDigitInterval p
        · obtain ⟨i, hi⟩ := mem_iUnion.1 (hU.2.2.1 ▸ hmu)
          have hmu0 : 0 < μ := by linarith [hmu.1]
          rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [restrictedIdentityWeight, indicator_of_notMem fun h ↦ disjoint_left.1 (hU.2.1 hk) h hi, mul_zero]) (by simp)]
          simp [restrictToDigitInterval, indicator_of_mem hmu, restrictedIdentityWeight, indicator_of_mem hi, Real.coe_toNNReal _ hmu0.le, NNReal.coe_sub (hAC m μ hmu).1]
          nlinarith [mul_le_mul_of_nonneg_left (cell_gap_osc hAC hU hm hi) (g μ).coe_nonneg, mul_le_mul_of_nonneg_left (mul_le_mul (NNReal.coe_le_coe.2 (hB μ)) hmu.2.le hmu0.le B.coe_nonneg) base_error_le_comparison_error]
        · simp only [restrictToDigitInterval, indicator_of_notMem hmu, NNReal.coe_zero, zero_mul, mul_zero]
          positivity
    _ = _ := by
        rw [integral_add hS (integrable_const _), integral_finsetSum _ fun i _ ↦ (iU i).const_mul _, integral_const]
        simp [integral_const_mul]
        ring

open Set in
/-- A discounted gap pairing is bounded by cellwise infimum terms and an explicit mesh error depending on depth, prime, and profile bound. -/
theorem gap_pairing_le_infimum_sum_add_error (hA : IsBoundedDecreasingDigitProfile n A) (hC : IsBoundedDecreasingDigitProfile n C)
    (hAC : ∀ m, ∀ μ ∈ openDigitInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {hProfileUniformBound : ℝ≥0} (hBA : ∀ m μ, A m μ ≤ hProfileUniformBound)
    {J : Type} [Fintype J] {ρ : J → ℕ → ℝ → ℝ≥0}
    (hrho : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ openDigitInterval p, (ρ j m μ : ℝ) ≤ μ) {dl : ℝ} (base_error_le_comparison_error : 0 ≤ dl) {U : ι → Set ℝ}
    (hU : IsFineDigitPartition p dl (partitionTestFunctions p n A C ρ) U) {m : ℕ} (hm : m < n) (j : J) {ε : ℝ} (heps0 : 0 ≤ ε) :
    (1 - 4 * n * ε) * digitWeightPairing p (restrictToDigitInterval p (ρ j m)) (restrictToDigitInterval p (A m - C m)) ≤
      ∑ i, (cellGapInfimum n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) * digitWeightMass p (restrictedIdentityWeight (U i)) *
          (1 - (2 * n + 2) * ε - (2 * n + 3) * dl)) +
        dl * (((1 + 4 * n) * (p ^ 2 + hProfileUniformBound * p) + (2 * n + 3) * hProfileUniformBound * p ^ 2) * (logDigitMeasure p).real univ) := by
  classical
  obtain ⟨hMeasurableCells, parts_disjoint, hUc, -, hosc⟩ := id hU
  have hUI := fun i ↦ (subset_iUnion U i).trans hUc.le
  have hn : (1 : ℝ) ≤ n := by bound
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hB0 : (0 : ℝ) ≤ hProfileUniformBound := hProfileUniformBound.2
  set w : ι → ℝ := fun i ↦ (cellGapInfimum n U A C m i : ℝ)
  set r : ι → ℝ := fun i ↦ ((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) with hr
  set s : ℝ → ℝ := fun μ ↦ ∑ i, w i * (r i * (restrictedIdentityWeight (U i) μ : ℝ)) with hs
  set f : ℝ → ℝ := fun μ ↦ (restrictToDigitInterval p (ρ j m) μ : ℝ) * (restrictToDigitInterval p (A m - C m) μ : ℝ) with hf
  have hP : ∀ μ, 0 ≤ s μ ∧ s μ ≤ f μ ∧ f μ ≤ s μ + dl * (p ^ 2 + hProfileUniformBound) ∧ f μ ≤ hProfileUniformBound * p := by
    intro μ
    by_cases hmu : μ ∈ openDigitInterval p
    · obtain ⟨i, hi⟩ : ∃ i, μ ∈ U i := mem_iUnion.1 (hUc ▸ hmu)
      have hmu0 : 0 < μ := by linarith [hmu.1]
      have hsmu : s μ = w i * (r i * μ) := by
        simp only [hs]
        rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp only [restrictedIdentityWeight, indicator_of_notMem fun h ↦ disjoint_left.1 (parts_disjoint hk) h hi, NNReal.coe_zero, mul_zero]) (by simp)]
        simp only [restrictedIdentityWeight, indicator_of_mem hi, Real.coe_toNNReal _ hmu0.le]
      have hCA := (hAC m μ hmu).1
      have hfmu : f μ = (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) := by
        simp only [hf, restrictToDigitInterval, indicator_of_mem hmu, Pi.sub_apply, NNReal.coe_sub hCA]
      have hw1 : w i * μ ≤ (A m μ : ℝ) - C m μ := by
        have h1 := NNReal.coe_le_coe.2 (cell_gap_infimum_mul_le_gap (A := A) (C := C) hm hi hmu0)
        rwa [NNReal.coe_mul, Real.coe_toNNReal _ hmu0.le, NNReal.coe_sub hCA] at h1
      have h2 := cell_gap_osc hAC hU hm hi
      have hr1 : r i ≤ ρ j m μ := NNReal.coe_le_coe.2 (ciInf_on_set_le_of_mem hi)
      have h3 : (ρ j m μ : ℝ) - dl ≤ r i := by
        have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
        simp only [hr, NNReal.coe_iInf]
        refine le_ciInf fun ⟨x, hx⟩ ↦ ?_
        have ho := hosc (Sum.inr (j, ⟨m, hm⟩)) i μ hi x hx
        simp only [partitionTestFunctions, Sum.elim_inr, indicator_of_mem hmu, indicator_of_mem (hUI i hx)] at ho
        grind
      have hrhomu := (hrho j m).2 μ hmu
      have hAB : (A m μ : ℝ) - C m μ ≤ hProfileUniformBound := by
        linarith [NNReal.coe_le_coe.2 (hBA m μ)]
      have hg0 : (0 : ℝ) ≤ (A m μ : ℝ) - C m μ := by simpa
      have hr0 : 0 ≤ r i := by positivity
      rw [hsmu, hfmu]
      refine ⟨mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg hr0 hmu0.le), by nlinarith, ?_,
        by nlinarith [mul_le_mul (hrhomu.trans hmu.2.le) hAB hg0 (by linarith)]⟩
      nlinarith [mul_le_mul_of_nonneg_left h2 hr0, mul_le_mul_of_nonneg_left hAB base_error_le_comparison_error, mul_le_mul_of_nonneg_left (mul_le_mul (hr1.trans (hrhomu.trans hmu.2.le)) hmu.2.le hmu0.le (by linarith)) base_error_le_comparison_error]
    · have h0 : f μ = 0 := by simp only [hf, restrictToDigitInterval, indicator_of_notMem hmu, NNReal.coe_zero, zero_mul]
      have hs0 : s μ = 0 := Finset.sum_eq_zero fun i _ ↦ by
        simp only [restrictedIdentityWeight, indicator_of_notMem fun h ↦ hmu (hUI i h), NNReal.coe_zero, mul_zero]
      rw [h0, hs0]
      bound
  have iS i := ((integrable_digit_weight
    (DigitProfileExtraction.is_digit_weight_of_measurable_subset (hMeasurableCells i) (hUI i))).const_mul (r i)).const_mul (w i)
  have hsI : Integrable s (logDigitMeasure p) := integrable_finsetSum _ fun i _ ↦ iS i
  have hfI : Integrable f (logDigitMeasure p) :=
    integrable_of_bounded_log_digit ((((hrho j m).1.indicator measurable_set_digit_interval).coe_nnreal_real).mul
      ((((hA.1 m).sub (hC.1 m)).indicator measurable_set_digit_interval).coe_nnreal_real)) _ fun μ ↦ by
        rw [abs_of_nonneg ((hP μ).1.trans (hP μ).2.1)]
        exact (hP μ).2.2.2
  have h1 := integral_mono hsI hfI fun μ ↦ (hP μ).2.1
  have h2 := integral_mono hfI (hsI.add (integrable_const (dl * (p ^ 2 + hProfileUniformBound)))) fun μ ↦ (hP μ).2.2.1
  have h3 := integral_mono hfI (integrable_const ((hProfileUniformBound : ℝ) * p)) fun μ ↦ (hP μ).2.2.2
  have h4 : 0 ≤ ∫ μ, s μ ∂logDigitMeasure p := by positivity
  simp at h2
  rw [integral_add hsI (integrable_const _), integral_const, smul_eq_mul] at h2
  rw [integral_const, smul_eq_mul] at h3
  set M : ℝ := (logDigitMeasure p).real univ
  have hM0 : 0 ≤ M := measureReal_nonneg
  have he : (p : ℝ) ^ 2 + hProfileUniformBound ≤ (1 + 4 * n) * (p ^ 2 + hProfileUniformBound * p) := by
    nlinarith [le_mul_of_one_le_right hB0 hp1]
  have hsum : ∑ i, (cellGapInfimum n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) * digitWeightMass p (restrictedIdentityWeight (U i)) *
      (1 - (2 * n + 2) * ε - (2 * n + 3) * dl)) = (1 - (2 * n + 2) * ε - (2 * n + 3) * dl) * ∫ μ, s μ ∂logDigitMeasure p := by
    rw [hs, integral_finsetSum _ fun i _ ↦ iS i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, integral_const_mul]
    simp only [hr, digitWeightMass]
    ring
  have hL : digitWeightPairing p (restrictToDigitInterval p (ρ j m)) (restrictToDigitInterval p (A m - C m)) = ∫ μ, f μ ∂logDigitMeasure p := rfl
  rw [hL, hsum]
  have hp2 : (p : ℝ) ≤ p ^ 2 := by nlinarith only [hp1, sq_nonneg (p - 1 : ℝ)]
  have hn2 : (0 : ℝ) ≤ 2 * n - 2 := by linarith
  linear_combination h2 + 4 * n * ε * h1 + (2 * n - 2) * ε * h4 +
    (2 * n + 3) * dl * (h1.trans h3 + hProfileUniformBound * M * hp2) + dl * M * he



end ShuktaAnalysis.Cone.PartitionedFourierApproximation
end
end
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
  fun m i ↦ if m < n then piecewiseExcessCoeff N ω m i / (1 - 2 * (N.card : ℝ≥0)⁻¹) else 0

/-- Defines the residual nonnegative digit profile obtained by subtracting weighted excess tails from the lower combined profile. -/
def residualDigitProfile (n : ℕ) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0) :
    ℕ → ℝ → ℝ≥0 :=
  fun j μ ↦ lowerFourierDigitProfile N a c j μ - ((N.card : ℝ≥0)⁻¹ * cellWeightedDigitProfile U γ j μ +
    ∑ m ∈ (Finset.range n).filter (j < ·), cellWeightedDigitProfile U γ m μ)

open Real in
theorem excess_sub_eq_piecewiseExcessCoeff_mul {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}
    {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0} (hω : ∀ v ∈ N, ∀ m i, ∀ μ ∈ U i, a v m μ - c v m μ = ω v m i * μ.toNNReal)
    (m : ℕ) (i : ι) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ∈ U i) :
    scaledDiagonalScore N (a - c) m μ = piecewiseExcessCoeff N ω m i * μ.toNNReal := by
  unfold scaledDiagonalScore piecewiseExcessCoeff
  rw [mul_comm (toNNReal _), ← toNNReal_mul hμ0.le, mul_sub, Finset.mul_sum, mul_comm μ 2]
  congr 2
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  simp only [Pi.sub_apply, hω v hv m i μ hμ, NNReal.coe_mul, coe_toNNReal _ hμ0.le]
  have h := min_mul_of_nonneg (ω v m i : ℝ) 1 hμ0.le
  simp only [one_mul] at h
  linarith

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
  rw [← div_eq_mul_inv, div_lt_one (by positivity)]
  exact_mod_cast (show 2 < N.card by omega)

variable {N} {n : ℕ} {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}
  {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0}

theorem scaled_excessStepProfile_eq_excess (H : PiecewiseProfileHypothesis N n a c U ω) (m : ℕ) {μ : ℝ} (hμ : μ ∈ openDigitInterval p) :
    (1 - 2 * (N.card : ℝ≥0)⁻¹) * cellWeightedDigitProfile U (normalizedExcessWeight N n ω) m μ = scaledDiagonalScore N (a - c) m μ := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (H.hUc ▸ hμ)
  rw [PartitionedFourierApproximation.cell_weighted_profile_apply_of_mem H.parts_disjoint _ m hi]
  by_cases hm : m < n
  · simp [normalizedExcessWeight, hm, excess_sub_eq_piecewiseExcessCoeff_mul N H.hω m i (one_pos.trans hμ.1) hi,
      ← mul_assoc, mul_div_cancel₀ _ (tsub_pos_of_lt (two_mul_inv_card_lt_one N H.hk)).ne']
  · simp [normalizedExcessWeight, hm, (ScaledDiagonalScores.diagonal_score_and_profiles_zero_of_ge (N := N) H.ha H.hc (not_lt.1 hm) hμ).1]


end ShuktaAnalysis.Cone.ProjectiveProfileDecomposition
end
end
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone.ProjectiveProfileDecomposition
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations


variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}

end ShuktaAnalysis.Cone.ProjectiveProfileDecomposition
end
end
@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

variable {ι : Type} [Fintype ι]

open Finset in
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
        (∑ q ∈ range n ×ˢ univ, (γ q.1 q.2 : ℝ) * CompletedFamilyFiltration.divisorDegree (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) (fun v ↦ projectiveDigitPair S n (a (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) (c (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂ y (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) (normalizedStepFourierKernel S n N (U q.2) q.1 E₁ E₂)) +
          CompletedFamilyFiltration.divisorDegree (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) (fun v ↦ projectiveDigitPair S n (a (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) (c (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂ y (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) (CompletedFamilyFiltration.constantLift (IsAdmissibleReindexing.frobeniusAction (PrimeFieldClosure p) p) (projectiveDigitPair S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) +
          CompletedFamilyFiltration.divisorDegree (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) (fun v ↦ projectiveDigitPair S n (a (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) (c (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂
          (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂ y (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) (primePointComplexFourierKernel N y) := open ProjectiveProfileDecomposition ProjectiveAssemblyLinearity CompletedFamilyFiltration in by
  classical
  choose wt hwt using hconst
  let ω v m i := if h : v ∈ N then wt v h m i else 0
  have H : PiecewiseProfileHypothesis N n a c U ω :=
    ⟨hW, ha, hc, hac, hk, parts_disjoint, hUc, fun v hv m i => by simpa [ω, hv] using hwt v hv m i⟩
  let γ := normalizedExcessWeight N n ω
  let φ := residualDigitProfile N n a c U γ
  have hγ m (hm : n ≤ m) : γ m = 0 := funext fun _ => ite_eq_right (not_lt.2 hm)
  let loss j μ := (N.card : ℝ≥0)⁻¹ * cellWeightedDigitProfile U γ j μ +
    ∑ m ∈ (range n).filter (j < ·), cellWeightedDigitProfile U γ m μ
  have hr {μ} (hμ : μ ∈ openDigitInterval p) :
      (∀ j, loss j μ ≤ lowerFourierDigitProfile N a c j μ) ∧ ∀ j, φ (j + 1) μ ≤ φ j μ := by
    let τ j := (cellWeightedDigitProfile U γ j μ : ℝ)
    let M j := ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)
    let g j := (scaledDiagonalScore N (a - c) j μ : ℝ)
    let r := residualProfileSeq n (N.card : ℝ)⁻¹ M g τ
    have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast H.hk
    have hτ j : (1 - 2 * (N.card : ℝ)⁻¹) * τ j = (scaledDiagonalScore N (a - c) j μ : ℝ) := by
      dsimp only [τ, γ]
      rw [← scaled_excessStepProfile_eq_excess H j hμ, NNReal.coe_mul, NNReal.coe_sub (two_mul_inv_card_lt_one N H.hk).le]
      simp
    have hrs j : r (j + 1) ≤ r j ∧ 0 ≤ r j := by
      refine residualProfileSeq_antitone_and_nonneg n _ (fun j ↦ ∑ v ∈ N, ((a v j μ : ℝ) - c v j μ)) _ _ hτ
        (fun j ↦ NNReal.coe_nonneg _) (fun j ↦ ?_) (sum_profile_gap_add_succ_le N fun v j ↦ H.hac v j μ hμ) (fun j hj ↦ ?_) j
      · have hb := card_mul_excess_le_sum N (a - c) j (one_pos.trans hμ.1) H.hk
        rw [← hτ j, ← mul_assoc, mul_sub, mul_one, mul_left_comm, mul_inv_cancel₀ (by linarith : (0 : ℝ) < N.card).ne', mul_one] at hb
        simp only [Pi.sub_apply, NNReal.coe_sub (H.hac _ j μ hμ).1] at hb
        exact le_of_mul_le_mul_left hb (by linarith)
      · obtain ⟨h1, h2⟩ := ScaledDiagonalScores.diagonal_score_and_profiles_zero_of_ge (N := N) H.ha H.hc hj hμ
        simp [τ, γ, h1, h2, cellWeightedDigitProfile, normalizedExcessWeight, not_lt.2 hj]
    have hr j : r j = (lowerFourierDigitProfile N a c j μ : ℝ) - loss j μ := by
      have hlow := FourierProfileStability.coe_lower_fourier_profile_of_mem (N := N) (a := a) (c := c) j hμ
      rw [max_eq_left (sub_nonneg.2 (by exact_mod_cast ScaledDiagonalScores.diagonal_gap_score_le_profile_mass j (one_pos.trans hμ.1).le))] at hlow
      rw [hlow]
      dsimp only [r, M, g, τ, loss, residualProfileSeq]
      push_cast
      ring
    have hle j : loss j μ ≤ lowerFourierDigitProfile N a c j μ := by
      rw [← NNReal.coe_le_coe]
      linarith [(hrs j).2, hr j]
    have hcoe j : (φ j μ : ℝ) = r j :=
      (NNReal.coe_sub (hle j)).trans (hr j).symm
    exact ⟨hle, fun j ↦ NNReal.coe_le_coe.1 (by simpa only [hcoe] using (hrs j).1)⟩
  have hφ : IsBoundedDecreasingDigitProfile n φ := by
    obtain ⟨hm, ⟨B, hB⟩, -, hz⟩ := lower_fourier_profile_bounded_decreasing (N := N) hW ha hc hac
    have hw := PartitionedFourierApproximation.measurable_cell_weighted_digit_profile hMeasurableCells γ
    refine ⟨fun j ↦ (hm j).sub ((measurable_const.mul (hw j)).add (Finset.measurable_sum _ fun m _ ↦ hw m)),
      ⟨B, fun j μ ↦ tsub_le_self.trans (hB j μ)⟩, fun j μ ↦ ?_, fun j hj ↦ funext fun μ ↦ by simp [φ, residualDigitProfile, hz j hj]⟩
    by_cases hμ : μ ∈ openDigitInterval p
    · exact (hr hμ).2 j
    · simp [φ, residualDigitProfile, lowerFourierDigitProfile, restrictToDigitInterval, hμ]
  have hLow j μ (hμ : μ ∈ openDigitInterval p) :
      profileWithDigitWeightTail n U γ φ j μ + (N.card : ℝ≥0)⁻¹ * cellWeightedDigitProfile U γ j μ = lowerFourierDigitProfile N a c j μ := by
    dsimp only [profileWithDigitWeightTail, φ, residualDigitProfile]
    rw [add_assoc, add_comm _ (_ * _), tsub_add_cancel_of_le ((hr hμ).1 j)]
  have hUI i := hUc ▸ Set.subset_iUnion U i
  obtain ⟨hfin, -, heval, -⟩ := assembled_cell_kernel_properties S hW hk hE hMeasurableCells parts_disjoint hUI γ hγ hφ
  have hsplit := inv_node_card_le_one_sub_inv hk
  have hε := hsplit.trans tsub_le_self
  have hA := upper_fourier_profile_bounded_decreasing (N := N) hW ha hc hac
  have hC := lower_fourier_profile_bounded_decreasing (N := N) hW ha hc hac
  have hCA i μ hμ := (fourier_profiles_interleave (N := N) hW ha hc hac i μ hμ).1
  have hup j μ (hμ : μ ∈ openDigitInterval p) : upperFourierDigitProfile N a c j μ =
      profileWithDigitWeightTail n U γ φ j μ + (1 - (N.card : ℝ≥0)⁻¹) * cellWeightedDigitProfile U γ j μ := by
    have he := two_mul_inv_card_lt_one N hk
    rw [← tsub_add_cancel_of_le (hCA j μ hμ), fourier_profiles_sub_eq_diagonal_score ha hc hac j μ hμ,
      ← scaled_excessStepProfile_eq_excess H j hμ, ← hLow j μ hμ,
      add_left_comm, ← add_mul, two_mul]
    rw [two_mul] at he
    rw [← tsub_tsub_assoc he.le le_self_add, add_tsub_cancel_right]
  let t := range n ×ˢ (univ : Finset ι)
  have ht {q} : q ∈ t → q.1 < n := by aesop
  have hEval s : (cellStepFourierAssembly S n N U γ φ E₁ E₂).evaluationFiber (primePointEmbedding p s) =
      projectiveDigitPair S n (upperFourierDigitProfile N a c) (lowerFourierDigitProfile N a c) E₁ E₂ s := by
    have hUp m μ (hμ : μ ∈ openDigitInterval p) := tsub_eq_of_eq_add (show
        profileWithDigitWeightTail n U γ φ m μ + cellWeightedDigitProfile U γ m μ =
          upperFourierDigitProfile N a c m μ + (N.card : ℝ≥0)⁻¹ * cellWeightedDigitProfile U γ m μ by
      rw [hup m μ hμ, add_assoc, ← add_mul, tsub_add_cancel_of_le hε, one_mul])
    rw [heval s]
    simp only [projectiveDigitPair, assemble_digit_filtration_congr_on S hUp, assemble_digit_filtration_congr_on S hLow]
  have hfix := PairedFiltrationComparison.fourier_kernel_fixed_over_variable hy
  have hRep := @FiniteGradedFamilyFiltration.projective_assembly_replication_fixed p _ W _ D S n E₁ E₂
  have hPairingZero {b d} hb hd s {x : W.M.F} (hx : IsFixedOverVariable Z x) :=
    let h := @hRep b d hb hd hE s
    (cone_pairing_comm x _).trans (pairing_eq_zero_of_indep integerNodeProjectiveConv h.1 h.2 hx)
  refine ⟨γ, φ, hγ, hφ, fun m μ hμ => ⟨scaled_excessStepProfile_eq_excess H m hμ, hLow m μ hμ⟩,
    hfin.box (prime_point_complex_kernel_properties N y).fin, fun s => ?_, fun s => ?_⟩
  · rw [eval_box_of_inner_le]
    all_goals rw [hEval, prime_point_complex_kernel_eval]
    rw [cone_pairing_comm, hPairingZero hA hC s (hfix s), cone_pairing_comm]
    refine (pairing_sum_le_pairing_box _ _ _).trans' (add_nonneg ?_ ?_)
    · refine (ProjectiveAssemblyLinearity.sum_pairing_le_finset_box_pairing _ t _).trans' (sum_nonneg fun q hq => ?_)
      simp only [normalizedStepFourierKernel, cone_pairing_smul_right]
      refine mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (NNReal.coe_nonneg _) ?_)
      have hpre := @ProjectiveAssemblyLinearity.is_bounded_decreasing_prefix_profile p n (U q.2) (hMeasurableCells q.2) (hUI q.2)
      exact (sum_eq_zero fun v hv => sum_eq_zero fun w _ => hPairingZero (hpre (ht hq)) (hpre (ht hq).le) w (hy v hv)).ge.trans
        (sum_cross_pairing_le_complex_kernels N y _)
    · rw [cone_pairing_comm]
      exact (sum_eq_zero fun w hw => hPairingZero hφ hφ _ (hy w hw)).ge.trans (sum_pairing_le_complex_kernel_lift N y _)
  have hUpperStep q (hq : q ∈ t) := upper_split_profile_bounded_decreasing (ε := (N.card : ℝ≥0)⁻¹) (hMeasurableCells q.2) (hUI q.2) (ht hq)
  have hLowerStep q (hq : q ∈ t) := lower_split_profile_bounded_decreasing (hMeasurableCells q.2) (hUI q.2) (ht hq) hε
  have dw := @DigitCutoffIdentities.is_digit_weight_restrict_profile p _ n
  have hResidualPairing : limitTowerPairing p n (upperFourierDigitProfile N a c) φ + limitTowerPairing p n (lowerFourierDigitProfile N a c) φ =
      ∑ v ∈ N, (limitTowerPairing p n (a v) φ + limitTowerPairing p n (c v) φ) := by
    simp_rw [limitTowerPairing, digit_weight_pairing_symm _ (restrictToDigitInterval p (φ _)), ← sum_add_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have hd := dw hφ i
    have ha' v := dw (ha v) i
    have hc' v := dw (hc v) i
    simp_rw [← digit_weight_pairing_add_right (dw hA i) (dw hC i) hd,
      ← digit_weight_pairing_add_right (ha' _) (hc' _) hd,
      ← DigitProfileExtraction.digit_weight_pairing_sum_of_weights hd N (fun v => (ha' v).add (hc' v))]
    congr 1
    ext μ
    by_cases hμ : μ ∈ openDigitInterval p <;>
      simp [restrictToDigitInterval, hμ, fourier_profiles_add_eq_input_mass ha hc hac i μ]
  have hRepAC := hRep hA hC hE s
  simp only [radial_norm_sq_box, pairing_eq_zero_of_indep integerNodeProjectiveConv hRepAC.1 hRepAC.2 (hfix s),
    mul_zero, add_zero, FiniteGradedFamilyFiltration.projective_assembly_norm_sq S hA hC hE s]
  have hs d j μ := congrFun (congrFun (sum_split_profiles_eq (U := U) γ hγ φ d) j) μ
  rw [PartitionedFourierApproximation.tower_pairing_decomp t (fun q => γ q.1 q.2) hA hφ (fun q hq => dw (hUpperStep q hq))
      (fun j μ hμ ↦ (hup j μ hμ).trans (hs _ j μ).symm),
    PartitionedFourierApproximation.tower_pairing_decomp t (fun q => γ q.1 q.2) hC hφ (fun q hq => dw (hLowerStep q hq))
      (fun j μ hμ ↦ (hLow j μ hμ).symm.trans (hs _ j μ).symm),
    add_add_add_comm, hResidualPairing, ← sum_add_distrib]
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
  · simp [filtration_objective_const, sum_map, ProjectiveDigit.invFun_prime_field_point_apply]
    gcongr 1 with w hw
    rw [cone_pairing_comm, ← projective_digit_pair_diag_eq_zero_index S hφ hE w]
    refine (le_of_eq ?_).trans (pairing_sum_le_pairing_box _ _ _)
    simp [cone_pairing_comm (projectiveDigitPair S n φ φ E₁ E₂ w), pairing_projective_digit_pair_same S (ha w) hφ (hc w) hφ (fun i μ hμ => (hac w i μ hμ).1)
   (fun _ _ _ => le_rfl) hE w, hPairingZero hφ hφ w (hy w hw), add_zero]
  · simpa only [← prime_point_complex_kernel_eval N y s, norm_completed_filtration_eval, cone_box_comm,
      sum_eq_zero (fun v _ => sum_eq_zero fun w hw => hPairingZero (ha v) (hc v) v (hy w hw)), add_zero] using
      complex_kernel_norm_sq_add_pairing_le N y (fun w => projectiveDigitPair S n (a w) (c w) E₁ E₂ w)

end ShuktaAnalysis.Cone
end
end
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

private theorem dist_pairDigitFiltration_le_sqrt_l2 {a c a' c' : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c)
    (ha' : IsBoundedDecreasingDigitProfile n a') (hc' : IsBoundedDecreasingDigitProfile n c') (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    v {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ m, ∀ μ ∈ openDigitInterval p, |(a m μ : ℝ) - a' m μ| ≤ δ ∧ |(c m μ : ℝ) - c' m μ| ≤ δ) :
    dist (projectiveDigitPair S n a c E₁ E₂ v) (projectiveDigitPair S n a' c' E₁ E₂ v) ≤ √(2 * n * (logDigitMeasure p).real Set.univ) * δ := by
  rw [← Real.sqrt_sq hδ, ← Real.sqrt_mul' _ (sq_nonneg δ)]
  apply Real.le_sqrt_of_sq_le
  rw [FiniteGradedFamilyFiltration.projective_assembly_dist_sq S ha hc ha' hc' hE v]
  have hg := @FourierProfileStability.profile_dist_sq_le_of_pointwise_bound p _ n
  have h₁ := hg (k := δ / 2) one_pos le_rfl (fun m μ hμ ↦ by simpa using (h m μ hμ).1)
  have h₂ := hg (k := δ / 2) one_pos le_rfl (fun m μ hμ ↦ by simpa using (h m μ hμ).2)
  linarith

/-- Bounds the squared distance between the Fourier kernel of pair digit filtrations and its combined-profile approximation. -/
theorem dist_sq_fourierKernel_pairDigit_le (hW : HasExplicitDigitIntervalCriteria) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v))
    (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v)) (hac : ∀ v i, ∀ μ ∈ openDigitInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {Δ : Type} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Indep (commonRefinement E₁ E₂) Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedOverVariable Z (y v)) (s : OnePoint (ZMod p)) :
    dist (realPlaceFourierKernel p N (fun v ↦ projectiveDigitPair S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
        (projectiveDigitPair S n (upperFourierDigitProfile N a c) (lowerFourierDigitProfile N a c) E₁ E₂ s ⊞₂ realPlaceFourierKernel p N y s) ^ 2 ≤ fourierProfileEnergyGap p n N a c := open Function CompletedFamilyFiltration in by
  obtain ⟨K, hK⟩ := exists_fourier_profile_stability_bound (N := N) hW ha hc hac
  let q := √(2 * n * (logDigitMeasure p).real Set.univ)
  let input (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) v := projectiveDigitPair S n (a v) (c v) E₁ E₂ v ⊞₂ y v
  let output a c := projectiveDigitPair S n (upperFourierDigitProfile N a c) (lowerFourierDigitProfile N a c) E₁ E₂ s ⊞₂ realPlaceFourierKernel p N y s
  let d := dist (realPlaceFourierKernel p N (input a c) s) (output a c)
  let gap := fourierProfileEnergyGap p n N a c
  let f δ := N.card * (q * δ) + √(gap + K * δ) + √(2 * (K * δ))
  have hgap := FiniteGradedFamilyFiltration.node_profile_gap_energy_nonneg (n := n) N a c
  refine ((sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg gap)).2 ?_).trans_eq (Real.sq_sqrt hgap)
  refine ge_of_tendsto (((show Continuous f by unfold f; fun_prop).tendsto' 0 _ (by simp [f])).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
  obtain ⟨ι, hι, U, a', c', hMeasurableCells, parts_disjoint, hUc, -, hst, hint, hLocalPairingEstimate, -, hconst, -⟩ :=
    exists_piecewise_linear_gap_approx (p := p) (n := n) hW ha hc hac hδ.1 (κ := Empty) Empty.elim (fun k ↦ k.elim)
  choose ha' hc' using hst
  obtain ⟨γ, φ, hγ, hφ, -, hfin, hev, hnorm⟩ :=
    exists_piecewise_projective_decomp S hW ha' hc' hint hk hE hMeasurableCells parts_disjoint hUc (fun v _ m i ↦ hconst v m i) integerNodeProjectiveConv hy
  obtain ⟨hsfin, -, -, hP⟩ := assembled_cell_kernel_properties S hW hk hE hMeasurableCells parts_disjoint (fun i ↦ hUc ▸ Set.subset_iUnion U i) γ hγ hφ
  have hX := (hnorm s).trans ((add_le_add_left (hP _ _) _).trans (objective_add_le_box _ _ hsfin (prime_point_complex_kernel_properties N y).fin))
  have H' := prime_point_complex_kernel_properties N (input a' c')
  have h1 := H'.two_objective_sub_norm_sq_le hfin
  rw [← norm_completed_filtration_eval (s := primePointEmbedding p s), hev s, ← norm_completed_filtration_eval (s := primePointEmbedding p s),
    prime_point_complex_kernel_eval] at h1
  have hU := real_kernel_norm_sq_le_profile_energy S ha' hc' (fun v i μ hμ ↦ (hint v i μ hμ).1) hE integerNodeProjectiveConv hy s
  rw [← fourier_profile_energy_split hW ha' hc' hint] at hU
  have hA' := upper_fourier_profile_bounded_decreasing (N := N) hW ha' hc' hint
  have hC' := lower_fourier_profile_bounded_decreasing (N := N) hW ha' hc' hint
  obtain ⟨hR, hF⟩ := FiniteGradedFamilyFiltration.projective_assembly_replication_fixed S hA' hC' hE s
  simp only [radial_norm_sq_box, pairing_eq_zero_of_indep integerNodeProjectiveConv hR hF
    (PairedFiltrationComparison.fourier_kernel_fixed_over_variable hy s), mul_zero, add_zero,
    FiniteGradedFamilyFiltration.projective_assembly_norm_sq S hA' hC' hE s] at h1 hX
  obtain ⟨hMin, hKA, hKC⟩ := hK δ hδ.1 hδ.2.le a' c' ha' hc' hint hLocalPairingEstimate
  refine (dist_triangle4 _ (realPlaceFourierKernel p N (input a' c') s) (output a' c') _).trans
    (add_le_add_three ?_ ?_ ?_)
  · rw [← prime_point_complex_kernel_eval, ← prime_point_complex_kernel_eval]
    refine (dist_triple_fiber_scaled_le _ _ _).trans (((prime_point_complex_kernel_properties N (input a c)).dist_le_of_near_minimizers H').trans ?_)
    rw [Finset.sum_map]
    simp only [ProjectiveDigit.invFun_prime_field_point_apply]
    refine (Finset.sum_le_card_nsmul _ _ _ fun v _ ↦ ?_).trans_eq (nsmul_eq_mul _ _)
    exact (dist_box_same_right_le _ _ _).trans
      (dist_pairDigitFiltration_le_sqrt_l2 S (ha v) (hc v) (ha' v) (hc' v) hE v hδ.1.le (hLocalPairingEstimate v))
  · dsimp only [input, output]
    rw [dist_comm, ← hev s, ← prime_point_complex_kernel_eval]
    dsimp only [input] at h1
    refine (dist_triple_fiber_scaled_le _ _ _).trans (Real.le_sqrt_of_sq_le ?_)
    dsimp [gap]
    linarith [(abs_le.1 hMin).2]
  · refine (dist_box_same_right_le _ _ _).trans (Real.le_sqrt_of_sq_le ?_)
    rw [FiniteGradedFamilyFiltration.projective_assembly_dist_sq S hA' hC'
      (upper_fourier_profile_bounded_decreasing hW ha hc hac) (lower_fourier_profile_bounded_decreasing hW ha hc hac) hE s, two_mul]
    exact add_le_add hKA hKC


variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : DigitSampleSpace → σ → ZMod (p ^ n)}

private abbrev RemainingCoordinates (α γ : σ) : Type := {β : σ // β ≠ α ∧ β ≠ γ}

private theorem multiDigitFiltration_split_pair (hA : ∀ β, IsBoundedDecreasingDigitProfile n (A β)) {α γ : σ} (hαγ : α ≠ γ) {G : DigitSampleSpace → σ → ZMod (p ^ n)}
    (hG : IsLocallyUniform G) :
    assembleDigitBox S n A G = (assemblePrimePowerDigitFiltration S n (A α) (fun ω ↦ G ω α) ⊞₂ assemblePrimePowerDigitFiltration S n (A γ) (fun ω ↦ G ω γ)) ⊞₂
      assembleDigitBox S n (fun β : RemainingCoordinates α γ ↦ A β) (fun ω β ↦ G ω β) := by
  obtain ⟨ℒ, hL, hmem, -, -⟩ := S.exists_flat_cone_orthogonal_digit_parts (E := fun β ω ↦ G ω β) hG
  have hu := fun β ↦ hmem β _ (prime_power_assembly_mem_cone S (hA β))
  have huniv : (Finset.univ : Finset σ) =
      insert α (insert γ (Finset.univ.map (Function.Embedding.subtype _ : RemainingCoordinates α γ ↪ σ))) := by
    ext β
    simp
    tauto
  simp [assembleDigitBox]
  rw [huniv, finset_box_fold_insert_of_mem_cone hL (by simp_all) (fun i _ ↦ hu i), finset_box_fold_insert_of_mem_cone hL (by simp) (fun i _ ↦ hu i),
    hL.finset_box_map_embedding _ (fun i _ ↦ hu _), ← hL.box_assoc_on_compatible_points (hu α) (hu γ) (hL.finset_box_fold_mem_cone fun i _ ↦ hu _)]
  rfl

open Function in
private theorem multiDigitFiltration_shear_split {B : σ → ℕ → ℝ → ℝ≥0} (hB : ∀ β, IsBoundedDecreasingDigitProfile n (B β)) (hF : IsLocallyUniform F) {α γ : σ}
    (hαγ : α ≠ γ) (v : ZMod p) :
    assembleDigitBox S n B (fun ω ↦ update (F ω) α
      (projectiveLinearDigit (fun ω' ↦ F ω' α) (fun ω' ↦ F ω' γ) (v : OnePoint (ZMod p)) ω)) =
      projectiveDigitPair S n (B α) (B γ) (fun ω ↦ F ω α) (fun ω ↦ F ω γ) v ⊞₂
        assembleDigitBox S n (fun β : RemainingCoordinates α γ ↦ B β) fun ω β ↦ F ω β := by
  simp only [projectiveLinearDigit]
  rw [multiDigitFiltration_split_pair S hB hαγ]
  · simp only [update_self, update_of_ne hαγ.symm]
    have hr (ω) (β : RemainingCoordinates α γ) :
        update (F ω) α (F ω α + ↑v.val * F ω γ) β = F ω β := update_of_ne β.2.1 _ _
    simp_rw [hr]
    rfl
  · convert WeightedDigitAssembly.uniform_of_fiberwise_coordinate_update (E := fun β ω ↦ F ω β) hF hαγ 1
      ((v.val : ℕ) : ZMod (p ^ n)) using 1
    funext ω β
    simp [update_apply, ite_apply]

open Function in
private theorem restrict_update_pair_restrict {α γ : σ} a' c' (β : σ) (i : ℕ) :
    restrictToDigitInterval p (update (update A α (fun m ↦ restrictToDigitInterval p (a' m))) γ
      (fun m ↦ restrictToDigitInterval p (c' m)) β i) = restrictToDigitInterval p (update (update A α a') γ c' β i) := by
  simp [update_apply]
  split_ifs <;> simp [restrictToDigitInterval, Set.indicator_indicator]

open Function in
theorem multiDigit_update_pair_restrict {α γ : σ} (a' c' : ℕ → ℝ → ℝ≥0) (G : DigitSampleSpace → σ → ZMod (p ^ n)) :
    assembleDigitBox S n (update (update A α a') γ c') G =
      assembleDigitBox S n (update (update A α (fun m ↦ restrictToDigitInterval p (a' m))) γ
        (fun m ↦ restrictToDigitInterval p (c' m))) G := by
  unfold assembleDigitBox
  congr 1
  funext β
  exact congrFun (assemble_digit_filtration_congr_on S fun i μ hμ ↦ by
    simpa [restrictToDigitInterval, hμ] using congrFun (restrict_update_pair_restrict (p := p) (A := A) (α := α) (γ := γ) a' c' β i).symm μ) _

theorem boundedDecreasing_update_pair_restrict (hA : ∀ β, IsBoundedDecreasingDigitProfile n (A β)) {α γ : σ} {a' c' : ℕ → ℝ → ℝ≥0}
    (ha' : IsBoundedDecreasingDigitProfile n fun m ↦ restrictToDigitInterval p (a' m)) (hc' : IsBoundedDecreasingDigitProfile n fun m ↦ restrictToDigitInterval p (c' m)) (β : σ) :
    IsBoundedDecreasingDigitProfile n (Function.update (Function.update A α (fun m ↦ restrictToDigitInterval p (a' m))) γ
      (fun m ↦ restrictToDigitInterval p (c' m)) β) := by
  grind

open Function in
private theorem kernel_shift_core (hW : HasExplicitDigitIntervalCriteria) (hA : ∀ β, IsBoundedDecreasingDigitProfile n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ openDigitInterval p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ openDigitInterval p, A α m μ = A γ m μ ∨
      (2 * μ / N.card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hN : ∀ v ∈ N, v ≠ OnePoint.infty) (hF : IsLocallyUniform F) {Δ : Type} {Z : DigitSampleSpace → Δ} (hZ : Indep F Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedOverVariable Z (y v)) s {G : DigitSampleSpace → σ → ZMod (p ^ n)}
    (hG : ∀ B, (∀ β, IsBoundedDecreasingDigitProfile n (B β)) → assembleDigitBox S n B G =
      projectiveDigitPair S n (B α) (B γ) (fun ω ↦ F ω α) (fun ω ↦ F ω γ) s ⊞₂ assembleDigitBox S n (fun β : RemainingCoordinates α γ ↦ B β) fun ω β ↦ F ω β) :
    realPlaceFourierKernel p N (fun v ↦ assembleDigitBox S n A (fun ω ↦ update (F ω) α (projectiveLinearDigit (fun ω' ↦ F ω' α) (fun ω' ↦ F ω' γ) v ω)) ⊞₂ y v) s =
      (N.card : ℝ≥0) • assembleDigitBox S n (update (update A α (A α - uniformDigitTransfer N.card (A α) (A γ))) γ (A γ + uniformDigitTransfer N.card (A α) (A γ))) G ⊞₂ realPlaceFourierKernel p N y s := by
  let R := RemainingCoordinates α γ
  let r (ω : DigitSampleSpace) (β : R) := F ω β
  let f (ω : DigitSampleSpace) := F ω α
  let g (ω : DigitSampleSpace) := F ω γ
  let x := assembleDigitBox S n (fun β : R ↦ A β) r
  have hu : IsLocallyUniform (commonRefinement r (commonRefinement f g)) := by
    let L : (σ → ZMod (p ^ n)) →+ (R → ZMod (p ^ n)) × (ZMod (p ^ n) × ZMod (p ^ n)) :=
      ⟨⟨fun z ↦ (fun β ↦ z β, (z α, z γ)), rfl⟩, fun _ _ ↦ rfl⟩
    refine hF.comp (equal_fiber_sizes_of_surjective_add_hom L ?_)
    rintro ⟨q, a, c⟩
    refine ⟨fun β ↦ if h : β = α then a else if h' : β = γ then c else q ⟨β, h, h'⟩,
      Prod.ext (funext fun β ↦ ?_) (Prod.ext ?_ ?_)⟩ <;> aesop
  obtain ⟨hO, hE, hi⟩ := locally_uniform_pair_iff.1 hu
  have hind := (Indep.box_assoc_on_compatible_points (hZ.symm.mono (fun _ _ e ↦ e)
    (fun _ _ e ↦ by simp [r, f, g, e])) hi).1.symm
  have hA' (β : R) := hA β
  have hfix := digit_box_stabilizer_fixed S hA' hO
  have hR := hfix.mono (DigitProbabilityLemmas.determined_by_pair_right Z r)
  have hyf v hv := (hy v hv).mono (DigitProbabilityLemmas.determined_by_pair_left Z r)
  obtain ⟨ha', hc', -⟩ := shifted_uniform_profiles_interleave hW (hA α) (hA γ) hac hk hd
  let a := A α
  let c := A γ
  let b := a - uniformDigitTransfer N.card a c
  let d := c + uniformDigitTransfer N.card a c
  let z v := x ⊞₂ y v
  have hc : realPlaceFourierKernel p N (fun v ↦ projectiveDigitPair S n a c f g v ⊞₂ z v) s =
      (N.card : ℝ≥0) • projectiveDigitPair S n b d f g s ⊞₂ realPlaceFourierKernel p N z s := by
    have ha : IsBoundedDecreasingDigitProfile n a := hA α
    have hc : IsBoundedDecreasingDigitProfile n c := hA γ
    have hw := dist_sq_fourierKernel_pairDigit_le S hW (a := fun _ ↦ a) (c := fun _ ↦ c)
      (fun _ ↦ ha) (fun _ ↦ hc) (fun _ ↦ hac) hk hE hind
      (fun v hv ↦ HasIteratedValuationContraction.stabilizer_fixed_box hR (hyf v hv)) s
    obtain ⟨h0, hAC⟩ := uniform_fourier_profiles_eq_transfers (N := N) hW ha hc hac hk hd
    rw [h0] at hw
    rw [dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm hw (sq_nonneg _)))]
    congr 1
    let k : ℝ≥0 := N.card
    have hk' : k ≠ 0 := by dsimp [k]; positivity
    have hb := upper_fourier_profile_bounded_decreasing (N := N) hW (fun _ ↦ ha) (fun _ ↦ hc) (fun _ ↦ hac)
    have hd' := lower_fourier_profile_bounded_decreasing (N := N) hW (fun _ ↦ ha) (fun _ ↦ hc) (fun _ ↦ hac)
    have h := ProjectiveAssemblyLinearity.projective_assembly_smul_profiles S (hb.smul k⁻¹) (hd'.smul k⁻¹) hE k s
    simp only [smul_inv_smul₀ hk'] at h
    rw [h]
    congr 1
    simp only [projectiveDigitPair, indexedStep]
    congr 1 <;> exact congrFun (assemble_digit_filtration_congr_on S (fun m μ hμ ↦ by simp_all [k, b, d])) _
  refine (ProjectiveDigit.fiber_congr_on_finset N s ?_).trans (hc.trans ?_)
  · intro v hv
    induction v using OnePoint.rec with
    | infty => simp_all
    | coe v =>
      rw [multiDigitFiltration_shear_split S hA hF hαγ v]
      obtain ⟨h1, h2⟩ := FiniteGradedFamilyFiltration.projective_assembly_replication_fixed S (hA α) (hA γ) hE (v : OnePoint (ZMod p))
      exact (box_dist_assoc_of_indep hind h1 h2 hR (hyf _ hv)).2.symm
  let cut (a : ℕ → ℝ → ℝ≥0) m := restrictToDigitInterval p (a m)
  have hb : projectiveDigitPair S n b d f g s = projectiveDigitPair S n (cut b) (cut d) f g s :=
    by
      simp only [projectiveDigitPair, indexedStep]
      congr 1 <;> exact congrFun (assemble_digit_filtration_congr_on S
        (fun _ _ hμ ↦ by simp [cut, restrictToDigitInterval, hμ])) _
  obtain ⟨h1, h2⟩ := FiniteGradedFamilyFiltration.projective_assembly_replication_fixed S (a := cut b) (c := cut d) ha' hc' hE s
  rw [real_kernel_box_indep_translate N (hZ.mono (fun _ _ e ↦ by simp [r, e]) (fun _ _ e ↦ e))
    ((digit_box_replication_family S hA').replication_bound _ hO) hfix hy, hb,
    (box_dist_assoc_of_indep hind (h1.smul _) (HasIteratedValuationContraction.stabilizer_fixed_smul h2 _)
      (HasIteratedValuationContraction.stabilizer_fixed_smul hR _) (PairedFiltrationComparison.fourier_kernel_fixed_over_variable hyf _)).2,
    ← smul_box_distrib, multiDigit_update_pair_restrict S, hG]
  · simp [x, r, f, g, b, d, cut]
    grind
  · exact boundedDecreasing_update_pair_restrict hA ha' hc'

end ShuktaAnalysis.Cone
namespace ShuktaAnalysis.Cone.InftyFourierShear
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone.FiniteGradedFamilyFiltration

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : DigitSampleSpace → σ → ZMod (p ^ n)}

open Equiv in
theorem uniform_comp_swap (hF : IsLocallyUniform F) (α γ : σ) : IsLocallyUniform fun ω β ↦ F ω (swap α γ β) :=
  DigitProbabilityLemmas.locally_uniform_comp_equiv hF (piCongrLeft' _ (swap α γ).symm)

open OnePoint in
/-- Evaluates the Fourier kernel of a sheared multi-coordinate digit filtration at infinity as a rebalanced swapped filtration. -/
theorem fourier_kernel_shear_at_infty (hW : HasExplicitDigitIntervalCriteria) (hA : ∀ β, IsBoundedDecreasingDigitProfile n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ openDigitInterval p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ openDigitInterval p, A α m μ = A γ m μ ∨
      (2 * μ / N.card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hN : ∀ v ∈ N, v ≠ infty) (hF : IsLocallyUniform F) {Δ : Type} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Indep F Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedOverVariable Z (y v)) :
    realPlaceFourierKernel p N (fun v ↦ assembleDigitBox S n A (fun ω ↦ Function.update (F ω) α
        (projectiveLinearDigit (fun ω' ↦ F ω' α) (fun ω' ↦ F ω' γ) v ω)) ⊞₂ y v) infty =
      (N.card : ℝ≥0) • assembleDigitBox S n (Function.update (Function.update A α (A α - uniformDigitTransfer N.card (A α) (A γ))) γ
        (A γ + uniformDigitTransfer N.card (A α) (A γ))) (fun ω β ↦ F ω (Equiv.swap α γ β)) ⊞₂
        realPlaceFourierKernel p N y infty :=
  kernel_shift_core S hW hA hαγ hac hk hd hN hF integerNodeProjectiveConv hy _ fun _ hB ↦ by
    rw [multiDigitFiltration_split_pair S hB hαγ (uniform_comp_swap hF α γ)]
    have hr : (fun ω (β : RemainingCoordinates α γ) ↦ F ω (Equiv.swap α γ β)) = fun ω (β : RemainingCoordinates α γ) ↦ F ω β := by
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
  have hShift (s : ZMod p) := kernel_shift_core S hW hb hik (fun i μ _ ↦ hint i μ) hk hd hM hE hI
    (fun _ _ ↦ zero_fixed_by_stabilizer _) (↑s) (fun _ hb ↦ multiDigitFiltration_shear_split S hb hE hik s)
  refine ⟨hper, fun s ↦ by rw [hxs, ← cone_pairing_self, pairing_digit_box_eq_sum S hb hb (hU _)]; rfl, fun r ↦ ?_, fun s ↦ ?_⟩ <;> rw [fiber_congr_on_finset N _ ?_]
  · obtain ⟨ha', hc', -⟩ := shifted_uniform_profiles_interleave hW (hb none) (hb k) (fun i μ _ ↦ hint i μ) hk hd
    have hG := hU ((0 : ZMod p).val : ZMod (p ^ n))
    have hB := boundedDecreasing_update_pair_restrict hb (α := none) (γ := k) ha' hc'
    rw [norm_fiber_eq_of_coordinate N r (0 : ZMod p), hShift 0, fiber_zero_family, box_zero_right,
      radial_norm_smul, mul_pow]
    simp only [projectiveLinearDigit, NNReal.coe_natCast]
    rw [multiDigit_update_pair_restrict S, ← cone_pairing_self]
    erw [pairing_digit_box_eq_sum S hB hB hG]
    simp only [limitTowerPairing, restrict_update_pair_restrict]
    conv_rhs => rw [← sub_add_cancel (∑ β, _) (sumConeSelfPairing p n b), sumConeSelfPairing, ← sum_sub_distrib, Fintype.sum_eq_add none k hik (by simp +contextual [limitTowerPairing])]
    have hg := shift_energy_le_of_mismatch (p := p) hW hIndexPos hlo (hb none) (hb k) hint profile_gap_bounds
    field_simp at hg
    simp [update_of_ne hik, sumConeSelfPairing, limitTowerPairing, Pi.sub_def, Pi.add_def] at hg ⊢
    nlinarith [mul_le_mul_of_nonneg_left hg N.card.cast_nonneg]
  rotate_left
  · rw [hper s (s : ZMod p).val (by simp [← ZMod.intCast_eq_intCast_iff]), hShift (s : ZMod p), fiber_zero_family, box_zero_right, hxs, cast_natCast, dist_scale_cone_points, ← le_div_iff₀' (by positivity)]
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
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.ProjectiveDerivativeLowerBound
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : DigitSampleSpace → ZMod (p ^ n)}

open FourierProfileStability Finset in
theorem combined_abs_sub_le {a₁ c₁ a₂ c₂ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {δ : ℝ} (m : ℕ) {μ : ℝ} (hμ : μ ∈ openDigitInterval p)
    (h : ∀ w, |(a₁ w m μ : ℝ) - a₂ w m μ| ≤ δ ∧ |(c₁ w m μ : ℝ) - c₂ w m μ| ≤ δ) :
    |(scaledDiagonalScore N (a₁ - c₁) m μ : ℝ) - scaledDiagonalScore N (a₂ - c₂) m μ| ≤ 2 * N.card * δ ∧
      |(upperFourierDigitProfile N a₁ c₁ m μ : ℝ) - upperFourierDigitProfile N a₂ c₂ m μ| ≤ 2 * N.card * δ ∧
      |(lowerFourierDigitProfile N a₁ c₁ m μ : ℝ) - lowerFourierDigitProfile N a₂ c₂ m μ| ≤ 2 * N.card * δ := by
  have hsum {f : OnePoint (ZMod p) → ℝ} (hf : ∀ v ∈ N, f v ≤ 2 * δ) :
      ∑ v ∈ N, f v ≤ 2 * N.card * δ :=
    (sum_le_card_nsmul N f (2 * δ) hf).trans_eq (by ring)
  have hg := (abs_scaled_diagonal_sub_le_sum_abs (N := N) (a₁ - c₁) (a₂ - c₂) m μ).trans (hsum fun v _ ↦ by
    simpa [two_mul] using
      (abs_nnreal_tsub_sub_le (a₂ v m μ) (c₂ v m μ) (a₁ v m μ) (c₁ v m μ)).trans (add_le_add (h v).1 (h v).2))
  have hS : |(∑ v ∈ N, ((a₁ v m μ : ℝ) + c₁ v m μ)) - ∑ v ∈ N, ((a₂ v m μ : ℝ) + c₂ v m μ)| ≤ 2 * N.card * δ := by
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (hsum fun v _ ↦ by grind)
  simp only [coe_upper_fourier_profile_of_mem m hμ, coe_lower_fourier_profile_of_mem m hμ]
  grind

open Finset in
private theorem sum_pairing_le_of_pointwise {f g : ℕ → ℝ → ℝ≥0} {w : ℝ → ℝ≥0}
    (hg : ∀ m, Integrable (fun μ ↦ (restrictToDigitInterval p (g m) μ : ℝ)) (logDigitMeasure p))
    (hw : Measurable w) {B D : ℝ} (hB : ∀ μ, (w μ : ℝ) ≤ B) (hD : 0 ≤ D)
    (h : ∀ m, ∀ μ ∈ openDigitInterval p, (f m μ : ℝ) ≤ g m μ + D) :
    ∑ m ∈ range n, digitWeightPairing p (restrictToDigitInterval p (f m)) w ≤
      (∑ m ∈ range n, digitWeightPairing p (restrictToDigitInterval p (g m)) w) +
        n * (D * B * (logDigitMeasure p).real Set.univ) := by
  conv =>
    rhs
    arg 2
    rw [← nsmul_eq_mul, ← card_range n, ← sum_const]
  rw [← sum_add_distrib]
  refine sum_le_sum fun m _ ↦ ?_
  have hi := (hg m).mul_bdd hw.coe_nnreal_real.aestronglyMeasurable (.of_forall fun μ ↦ by simpa using hB μ)
  unfold digitWeightPairing
  rw [mul_comm (D * B), ← smul_eq_mul, ← integral_const, ← integral_add hi (integrable_const _)]
  refine integral_mono_of_nonneg (.of_forall fun μ ↦ by positivity) (hi.add (integrable_const _)) (.of_forall fun μ ↦ ?_)
  by_cases hμ : μ ∈ openDigitInterval p
  · simp only [restrictToDigitInterval, Set.indicator_of_mem hμ]
    calc _ ≤ ((g m μ : ℝ) + D) * w μ := mul_le_mul_of_nonneg_right (h m μ hμ) (w μ).2
      _ ≤ _ := by rw [add_mul]; gcongr; exact hB μ
  · simp [restrictToDigitInterval, hμ, mul_nonneg hD ((w μ).2.trans (hB μ))]

section PiecewiseExcessIntegrals

variable {ι : Type} [Fintype ι] {U : ι → Set ℝ}

open ProjectiveProfileDecomposition in
private theorem pairing_cellWeighted (hU : ∀ i, IsDigitWeight p (restrictedIdentityWeight (U i))) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) (c : ℝ≥0) {w : ℝ → ℝ≥0} (hw : IsDigitWeight p w) :
    digitWeightPairing p (c • cellWeightedDigitProfile U γ m) w =
      c * ∑ i, (γ m i : ℝ) * digitWeightPairing p (restrictedIdentityWeight (U i)) w := by
  rw [digit_weight_pairing_symm, digit_weight_pairing_smul_right,
    show cellWeightedDigitProfile U γ m = ∑ i, γ m i • restrictedIdentityWeight (U i) by ext μ; simp [cellWeightedDigitProfile]]
  rw [digitWeightPairing_sum_smul _ _ _ (fun i _ ↦ hU i) hw]
  simp only [digit_weight_pairing_symm w]

open Finset in
private theorem sum_weighted_cell_masses (hU : ∀ i, IsDigitWeight p (restrictedIdentityWeight (U i)))
    (γ : ℕ → ι → ℝ≥0) (n : ℕ) (f : ℕ → ℝ) :
    (∑ q ∈ range n ×ˢ univ, f q.1 * ((γ q.1 q.2 : ℝ) * digitWeightMass p (restrictedIdentityWeight (U q.2)))) =
      ∑ m ∈ range n, f m * digitWeightMass p (cellWeightedDigitProfile U γ m) := by
  rw [sum_product]
  refine sum_congr rfl fun m _ ↦ ?_
  have h := pairing_cellWeighted hU γ m 1 (IsDigitWeight.const (p := p) 1)
  simpa [digitWeightPairing, digitWeightMass, mul_sum] using congrArg (f m * ·) h.symm

/-- Expresses the total valuation of a reconstructed profile as the residual valuation plus weighted excess integrals. -/
theorem totalValuation_eq_residual_add_weighted (hU : ∀ i, IsDigitWeight p (restrictedIdentityWeight (U i))) (hUI : ∀ i, U i ⊆ openDigitInterval p)
    (γ : ℕ → ι → ℝ≥0) {φ : ℕ → ℝ → ℝ≥0} (hφ : IsBoundedDecreasingDigitProfile n φ) (e : ℝ≥0) {C : ℕ → ℝ → ℝ≥0}
    (hC : ∀ m, ∀ μ ∈ openDigitInterval p, profileWithDigitWeightTail n U γ φ m μ + e * cellWeightedDigitProfile U γ m μ = C m μ) :
    totalValuation p n C = totalValuation p n φ + ∑ m ∈ Finset.range n, ((m : ℝ) + e) * digitWeightMass p (cellWeightedDigitProfile U γ m) := by
  have hI m : Integrable (fun μ ↦ (cellWeightedDigitProfile U γ m μ : ℝ)) (logDigitMeasure p) :=
    by simpa only [cellWeightedDigitProfile, NNReal.coe_sum, NNReal.coe_mul] using
      integrable_finsetSum Finset.univ fun i _ ↦ (integrable_digit_weight (hU i)).const_mul (γ m i : ℝ)
  have hj (j : ℕ) : digitWeightMass p (restrictToDigitInterval p (C j)) = digitWeightMass p (restrictToDigitInterval p (φ j)) +
      ∑ m ∈ (Finset.range n).filter (j < ·), digitWeightMass p (cellWeightedDigitProfile U γ m) + e * digitWeightMass p (cellWeightedDigitProfile U γ j) := by
    have he : restrictToDigitInterval p (C j) = restrictToDigitInterval p (φ j) +
        ∑ m ∈ (Finset.range n).filter (j < ·), cellWeightedDigitProfile U γ m + e • cellWeightedDigitProfile U γ j := by
      ext μ
      by_cases hμ : μ ∈ openDigitInterval p
      · simp [restrictToDigitInterval, hμ, profileWithDigitWeightTail, Finset.sum_apply, ← hC j]
      · simp [restrictToDigitInterval, hμ, Finset.sum_apply,
          PartitionedFourierApproximation.cell_weighted_profile_eq_zero_outside γ _ (fun i h ↦ hμ (hUI i h))]
    have hφI := integrable_digit_weight (is_small_bias_of_profile_slice (p := p) hφ j).1
    have hTail := integrable_finsetSum ((Finset.range n).filter (j < ·)) fun m _ ↦ hI m
    simp only [he, digitWeightMass, Pi.add_apply, Finset.sum_apply, NNReal.coe_add, NNReal.coe_sum,
      Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    erw [integral_add (hφI.add hTail) ((hI j).const_mul _), integral_add' hφI hTail,
      integral_finsetSum _ fun m _ ↦ hI m, integral_const_mul]
  simp only [Cone.totalValuation, hj, add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm' (t' := Finset.range n) (s' := Finset.range)]
  · simp
    ring
  grind

end PiecewiseExcessIntegrals
open Finset in
/-- Proves a uniform O(δ) projective pairing lower bound across all narrow piecewise approximations of a digit-profile family. -/
theorem exists_const_projPairing_approx_lower (hW : HasExplicitDigitIntervalCriteria) (ha : ∀ w, IsBoundedDecreasingDigitProfile n (a w)) (hc : ∀ w, IsBoundedDecreasingDigitProfile n (c w))
    (hk : 3 ≤ N.card)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (statusFlagWeight : v ∉ N) (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : DigitSampleSpace → Δ'}
    (hZ' : Indep L Z') :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ)
      a' c' γ φ,
      (∀ i, MeasurableSet (U i)) → (⋃ i, U i) = openDigitInterval p →
      (∀ i, ∃ lo : ℝ, 0 < lo ∧ U i ⊆ Set.Icc lo ((1 + δ) * lo)) →
      (∀ w, IsBoundedDecreasingDigitProfile n (a' w) ∧ IsBoundedDecreasingDigitProfile n (c' w)) →
      (∀ w m, ∀ μ ∈ openDigitInterval p, c' w m μ ≤ a' w m μ ∧ a' w (m + 1) μ ≤ c' w m μ) →
      (∀ w m, ∀ μ ∈ openDigitInterval p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ) →
      IsBoundedDecreasingDigitProfile n φ →
      (∀ m, ∀ μ ∈ openDigitInterval p, (1 - 2 * (N.card : ℝ≥0)⁻¹) * cellWeightedDigitProfile U γ m μ = scaledDiagonalScore N (a' - c') m μ ∧
        profileWithDigitWeightTail n U γ φ m μ + (N.card : ℝ≥0)⁻¹ * cellWeightedDigitProfile U γ m μ = lowerFourierDigitProfile N a' c' m μ) →
      t * totalValuation p n (lowerFourierDigitProfile N a c) +
          ∑ m ∈ range n, digitWeightPairing p (restrictToDigitInterval p (scaledDiagonalScore N (a - c) m)) (restrictToDigitInterval p fun μ ↦ min t μ.toNNReal) - 3 * t * totalValuation p n (scaledDiagonalScore N (a - c)) / (N.card - 2) - K * δ ≤
        ∑ q ∈ range n ×ˢ univ, (γ q.1 q.2 : ℝ) *
            CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (t • kernelPartitionFiltration W (commonRefinement L Z')) (normalizedStepFourierKernel S n N (U q.2) q.1 E₁ E₂) +
          conePairing (t • kernelPartitionFiltration W (commonRefinement L Z')) (projectiveDigitPair S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) := by
  classical
  set k : ℝ := (N.card : ℝ) with hkDef
  set Λ : ℝ := (logDigitMeasure p).real Set.univ
  set G : ℝ := totalValuation p n (scaledDiagonalScore N (a - c)) with hG
  have hk3 : (3 : ℝ) ≤ k := by simp_all
  have hΛ : 0 ≤ Λ := measureReal_nonneg
  have ht0 : (0 : ℝ) ≤ t := t.2
  refine ⟨10 * t * n * k * Λ + t * (2 * n + 1) * 3 * (G + 2 * k * n * Λ), fun δ hδ hδ1 ι _ U a' c' γ φ hMeasurableCells hUc hNarrowParts hst hRatBezout hExtensionProperty hφ hrel ↦ ?_⟩
  have hUI := fun i ↦ hUc ▸ Set.subset_iUnion U i
  have hU i := DigitProfileExtraction.is_digit_weight_of_measurable_subset (hMeasurableCells i) (hUI i)
  choose lo hlo0 hlo using hNarrowParts
  have ha' := fun w ↦ (hst w).1
  have hc' := fun w ↦ (hst w).2
  set e : ℝ := k⁻¹ with he
  have he0 : 0 ≤ e := by positivity
  have hek : e * k = 1 := inv_mul_cancel₀ (by linarith)
  have h3e : 3 * e ≤ 1 := by nlinarith
  have heR : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = e := by simp [he, hkDef]
  have hcR : ((1 - 2 * (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 1 - 2 * e := by
    simp [NNReal.coe_sub (ProjectiveProfileDecomposition.two_mul_inv_card_lt_one N hk).le, heR]
  set hi : ι → ℝ := fun i ↦ (1 + δ) * lo i
  set ℓ : ι → ℝ := fun i ↦ digitWeightMass p (restrictedIdentityWeight (U i)) with hℓ
  let sp i : ℝ := (min t (hi i).toNNReal : ℝ≥0)
  have hℓ0 : ∀ i, 0 ≤ ℓ i := fun i => integral_nonneg fun μ => NNReal.coe_nonneg _
  have hti i : sp i ≤ t := NNReal.coe_le_coe.2 (min_le_left _ _)
  have hsp0 i : 0 ≤ sp i := NNReal.coe_nonneg _
  have hhi i : 0 < hi i := mul_pos (by linarith) (hlo0 i)
  have hρ i : 1 - lo i / hi i ≤ δ := by
    rw [sub_le_comm, le_div_iff₀ (hhi i)]
    dsimp [hi]
    nlinarith [mul_nonneg (sq_nonneg δ) (hlo0 i).le]
  let x := t • kernelPartitionFiltration W (commonRefinement L Z')
  have step m i (hm : m < n) :
      m * (t * ℓ i) + sp i * ℓ i * (1 - 3 * e - (2 * m + 1) * (1 - lo i / hi i)) ≤
        CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding p v) x
          (normalizedStepFourierKernel S n N (U i) m E₁ E₂) := by
    have hL := (ProjectiveAssemblySupport.IsProjectiveAdaptedBasis.unitIntervalMeasure hF hE).joint_uniform_fst
    have hScale := assemble_prime_power_smul S PrimePowerMidpoints.bounded_unit_prefix_profile t hL
    rw [PrimePowerMidpoints.unit_prefix_partition S hW hL,
      show t • buildLocalModel n 1 = buildLocalModel n (fun _ ↦ t) by
        ext i μ
        by_cases hi : i < n <;> simp [buildLocalModel, hi]] at hScale
    dsimp only [x]
    rw [(partition_joint_eq_box_of_indep hZ').1, smul_box_distrib, ← hScale]
    have hb := CompletedFamilyFiltration.slope_pairing_add_le_box (normalizedStepFourierKernel S n N (U i) m E₁ E₂) (primePointEmbedding (K := PrimeFieldClosure p) p v)
      (assemblePrimePowerDigitFiltration S n (buildLocalModel n fun _ ↦ t) L) (t • kernelPartitionFiltration W Z')
    have hpos := (mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ ↦
      ShiftedStepKernelBounds.partition_pairing_projective_nonneg S hZ'.2.1 t
        (ProjectiveAssemblyLinearity.is_bounded_decreasing_prefix_profile (hMeasurableCells i) (hUI i) (by omega))
        (ProjectiveAssemblyLinearity.is_bounded_decreasing_prefix_profile (hMeasurableCells i) (hUI i) hm.le) hE w)).trans
      (mean_step_pairing_le_kernel_pairing S hW (hMeasurableCells i) (hUI i) hm hk hE (t • kernelPartitionFiltration W Z'))
    have hpb := slope_ge_band_weight_lower_bound S hW (hMeasurableCells i) (hUI i) (hlo0 i) (hlo i) hm hk hE statusFlagWeight hF (r := fun _ ↦ t) measurable_const
      ⟨t, fun _ ↦ le_rfl⟩ (t := min t (hi i).toNNReal)
      ((NNReal.coe_le_coe.2 (min_le_right _ _)).trans_eq (Real.coe_toNNReal _ (hhi i).le)) (fun _ _ ↦ min_le_left _ _)
    rw [pairing_unit_indicator_eq_set_moment (hUI i) (f := fun _ ↦ t) (fun _ _ ↦ rfl)] at hpb
    dsimp only [ℓ, sp, e, k, x]
    linarith
  set Q := range n ×ˢ (univ : Finset ι) with hQ
  let b (q : ℕ × ι) : ℝ := (γ q.1 q.2 : ℝ) * ℓ q.2
  have hb0 q : 0 ≤ b q := mul_nonneg (γ q.1 q.2).2 (hℓ0 q.2)
  have hStepSumLower := sum_le_sum fun q (hq : q ∈ Q) => show
      t * (q.1 * b q) + (1 - 3 * e) * (sp q.2 * b q) - t * (2 * n + 1) * δ * b q ≤
        (γ q.1 q.2 : ℝ) * CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) x (normalizedStepFourierKernel S n N (U q.2) q.1 E₁ E₂) by
    have hm : q.1 < n := by simp_all
    have hm' : (q.1 : ℝ) ≤ n := by exact_mod_cast hm.le
    have := hsp0 q.2
    have := hti q.2
    have hmass := hℓ0 q.2
    have hb : sp q.2 * ℓ q.2 * ((2 * q.1 + 1) * (1 - lo q.2 / hi q.2)) ≤ t * ℓ q.2 * ((2 * n + 1) * δ) := by
      calc _ ≤ sp q.2 * ℓ q.2 * ((2 * q.1 + 1) * δ) := by gcongr; exact hρ q.2
        _ ≤ _ := by gcongr
    dsimp [b]
    linarith [mul_le_mul_of_nonneg_left (step q.1 q.2 hm) (NNReal.coe_nonneg (γ q.1 q.2)), mul_le_mul_of_nonneg_left hb (NNReal.coe_nonneg (γ q.1 q.2))]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hStepSumLower
  set St : ℝ := ∑ q ∈ Q, sp q.2 * b q with hSt
  let M m := digitWeightMass p (cellWeightedDigitProfile U γ m)
  have hWeightedSum := sum_weighted_cell_masses hU γ n
  have hSum := hWeightedSum fun _ => 1
  simp only [one_mul] at hSum
  rw [hWeightedSum Nat.cast, hSum] at hStepSumLower
  set H : ℝ := ∑ m ∈ range n, (m : ℝ) * M m
  set S0 : ℝ := ∑ m ∈ range n, M m with hS0
  have hS00 : 0 ≤ S0 := by
    rw [← hSum]
    exact sum_nonneg fun q _ => hb0 q
  have hStS0 : St ≤ t * S0 := by
    rw [hSt, ← hSum, mul_sum]
    exact sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (hti q.2) (hb0 q)
  have hLowerTotalValEq := totalValuation_eq_residual_add_weighted hU hUI γ hφ _ fun m μ hμ => (hrel m μ hμ).2
  simp only [heR, add_mul, sum_add_distrib, ← mul_sum] at hLowerTotalValEq
  change _ = _ + (H + e * S0) at hLowerTotalValEq
  have hScore m : restrictToDigitInterval p (scaledDiagonalScore N (a' - c') m) =
      (1 - 2 * (N.card : ℝ≥0)⁻¹) • cellWeightedDigitProfile U γ m := by
    funext μ
    by_cases hμ : μ ∈ openDigitInterval p
    · exact (Set.indicator_of_mem hμ _).trans (hrel m μ hμ).1.symm
    · simp [restrictToDigitInterval, hμ, PartitionedFourierApproximation.cell_weighted_profile_eq_zero_outside γ m
        (fun i h ↦ hμ (hUI i h))]
  have hG' : totalValuation p n (scaledDiagonalScore N (a' - c')) = (1 - 2 * e) * S0 := by
    simp [Cone.totalValuation, hScore, digitWeightMass, NNReal.coe_mul, integral_const_mul, ← mul_sum, hcR, S0, M]
  set w := restrictToDigitInterval p fun μ => min t μ.toNNReal
  have hwt μ : (w μ : ℝ) ≤ t := NNReal.coe_le_coe.2 ((Set.indicator_le_self (openDigitInterval p) _ μ).trans (min_le_left _ _))
  have hw : IsDigitWeight p w := ((IsDigitWeight.const t).min measurable_real_toNNReal).nonneg_memLp_indicator measurable_set_digit_interval
  have hCell i : digitWeightPairing p (restrictedIdentityWeight (U i)) w ≤ sp i * ℓ i := by
    rw [hℓ]
    unfold digitWeightPairing digitWeightMass
    rw [← integral_const_mul]
    refine integral_mono (integrable_mul_of_flat_rep (hU i) hw) ((integrable_digit_weight (hU i)).const_mul _) fun μ ↦ ?_
    by_cases hμ : μ ∈ U i
    · dsimp only
      rw [mul_comm]
      gcongr
      simpa only [w, sp, restrictToDigitInterval, Set.indicator_of_mem (hUI i hμ), NNReal.coe_le_coe] using min_le_min_left t (Real.toNNReal_le_toNNReal (hlo i hμ).2)
    · simp [restrictedIdentityWeight, hμ]
  have hPairingSumUpper : ∑ m ∈ range n, digitWeightPairing p (restrictToDigitInterval p (scaledDiagonalScore N (a' - c') m)) w ≤
      (1 - 2 * e) * St := by
    rw [hSt, hQ, sum_product, mul_sum]
    refine sum_le_sum fun m _ => ?_
    rw [hScore m, pairing_cellWeighted hU γ m _ hw, hcR]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by linarith)
    change _ ≤ sp i * ((γ m i : ℝ) * ℓ i)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hCell i) (γ m i).2
  set D := 2 * k * δ
  let D' := n * (D * Λ)
  have hD : 0 ≤ D := by positivity
  have hgm {a₁ c₁} (ha₁ : ∀ w, IsBoundedDecreasingDigitProfile n (a₁ w))
      (hc₁ : ∀ w, IsBoundedDecreasingDigitProfile n (c₁ w)) m :
      Integrable (fun μ ↦ (restrictToDigitInterval p (scaledDiagonalScore N (a₁ - c₁) m) μ : ℝ)) (logDigitMeasure p) := by
    choose B hB using fun w ↦ (ha₁ w).2.1
    refine (ShiftProfilePairing.bounded_measurable_restrict_digit (p := p)
      (B := ∑ w ∈ N, B w) (γ := scaledDiagonalScore N (a₁ - c₁) m) ?_ ?_).integrable_of_moment_or_weight
    · have hd w : Measurable ((a₁ - c₁) w m) := ((ha₁ w).1 m).sub ((hc₁ w).1 m)
      unfold scaledDiagonalScore
      fun_prop
    intro μ hμ
    rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    exact (ScaledDiagonalScores.scaled_diagonal_score_le_weight_sum _ m (one_pos.trans hμ.1).le).trans
      (sum_le_sum fun w _ ↦ NNReal.coe_le_coe.2 (tsub_le_self.trans (hB w m μ)))
  have hAbs m μ (hμ : μ ∈ openDigitInterval p) :=
    combined_abs_sub_le (N := N) m hμ fun v => hExtensionProperty v m μ hμ
  have hLowerProfileValLe : totalValuation p n (lowerFourierDigitProfile N a c) ≤ totalValuation p n (lowerFourierDigitProfile N a' c') + D' := by
    simpa [Cone.totalValuation, digitWeightMass, digitWeightPairing, D'] using
      sum_pairing_le_of_pointwise (n := n) (w := 1) (f := lowerFourierDigitProfile N a c)
        (fun m => integrable_digit_weight (DigitCutoffIdentities.is_digit_weight_restrict_profile (lower_fourier_profile_bounded_decreasing hW ha' hc' hRatBezout) m))
        measurable_const (B := 1) (fun _ => le_rfl) hD fun m μ hμ =>
          sub_le_iff_le_add'.1 (abs_le.1 (hAbs m μ hμ).2.2).2
  have hDiffMinPairingLe := sum_pairing_le_of_pointwise (n := n) (w := w) (f := scaledDiagonalScore N (a - c))
    (hgm ha' hc') hw.1 hwt hD fun m μ hμ => sub_le_iff_le_add'.1 (abs_le.1 (hAbs m μ hμ).1).2
  have hApproxGapLe : totalValuation p n (scaledDiagonalScore N (a' - c')) ≤ G + D' := by
    simpa [Cone.totalValuation, hG, digitWeightPairing, digitWeightMass, D'] using
      sum_pairing_le_of_pointwise (n := n) (w := 1) (f := scaledDiagonalScore N (a' - c'))
        (hgm ha hc) measurable_const (B := 1) (fun _ => le_rfl) hD fun m μ hμ =>
          neg_le_sub_iff_le_add.1 (abs_le.1 (hAbs m μ hμ).1).1
  have hPhiPairingLower : t * totalValuation p n φ ≤
      conePairing x (projectiveDigitPair S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) := by
    dsimp only [x]
    rw [cone_pairing_smul_left, ← projective_digit_pair_diag_eq_zero_index S hφ hE v,
      paired_assembly_eq_box_of_adapted_basis S hφ hφ (fun m μ _ ↦ ⟨le_rfl, hφ.2.2.1 m μ⟩) hE hF]
    apply mul_le_mul_of_nonneg_left _ t.2
    have hU := ProjectiveAssemblySupport.IsProjectiveAdaptedBasis.unitIntervalMeasure hF hE
    have hZ := Loc.commonRefinement hZ'.1 hZ'.2.1
    grw [← pairing_sum_le_pairing_box, pairing_joint_partition_eq_valuation S hφ hU.joint_uniform_fst hZ']
    rw [cone_pairing_comm]
    exact le_add_of_nonneg_right (assembled_pairing_nonneg S hφ hU.snd ((partitionFiltration_fixed_by_stabilizer hZ).fixed_over_finite_digits_of_local hZ))
  have hMargin : e * S0 ≤ G / (k - 2) + D' := by
    rw [div_add' _ _ _ (by linarith), le_div_iff₀ (by linarith)]
    linarith [congrArg (· * S0) hek, mul_nonneg (by positivity : 0 ≤ D') (show 0 ≤ k - 3 by linarith)]
  have hS0Upper : S0 ≤ 3 * (G + 2 * k * n * Λ) := by
    have : D' ≤ 2 * k * n * Λ := by
      dsimp [D', D]
      calc _ ≤ n * (2 * k * 1 * Λ) := by gcongr
        _ = _ := by ring
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 3 * e) hS00]
  have hError := mul_le_mul_of_nonneg_left hS0Upper (by positivity : (0 : ℝ) ≤ t * (2 * n + 1) * δ)
  rw [hLowerTotalValEq] at hLowerProfileValLe
  rw [div_eq_mul_inv] at hMargin ⊢
  linarith [mul_le_mul_of_nonneg_left hLowerProfileValLe ht0,
    mul_le_mul_of_nonneg_left hMargin (by positivity : 0 ≤ 3 * (t : ℝ)),
    mul_le_mul_of_nonneg_left hStS0 he0, mul_nonneg (mul_nonneg ht0 he0) hS00]


end ShuktaAnalysis.ProjectiveDerivativeLowerBound
end
end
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
    exists_const_projPairing_approx_lower S hW ha hc hk hE statusFlagWeight hF t hZ'
  rw [show excessGapTotalValuation p n N a c = totalValuation p n (scaledDiagonalScore N (a - c)) from rfl]
  unfold shiftedPairProfileConv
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
  have hsum := sum_le_sum (s := N) fun w _ ↦ (dist_box_same_right_le _ _ y₀).trans
    (dist_pairDigitFiltration_le_sqrt_l2 S (ha w) (hc w) (ha' w) (hc' w) hE w nonneg (near w))
  simp only [sum_const, nsmul_eq_mul] at hsum
  simp [z] at this
  grewrite [dist_comm, hsum] at this
  have lowerBound := @lowerBound δ pos small ι finite U a' c' γ φ meas cover narrow profiles interleave near residual gap
  setm dist ?approx ?kernel ≤ ?q using this

  -- Zero energy gap identifies the exact fiber. The trial fiber is within 3q of it.
  have := half_norm_sq_sub_le_of_dist (y := trial.evaluationFiber s)
      (le_trans (dist_triple_fiber_scaled_le approx kernel s) this) $ by
    have := dist_sq_fourierKernel_pairDigit_le S hW ha hc hac hk hE integerNodeProjectiveConv fixed v
    simp [hExcessErrorZero] at this
    have hdist := dist_pairDigitFiltration_le_sqrt_l2 S (upper_fourier_profile_bounded_decreasing (N := N) hW ha hc hac)
      (lower_fourier_profile_bounded_decreasing hW ha hc hac)
      (upper_fourier_profile_bounded_decreasing hW ha' hc' interleave)
      (lower_fourier_profile_bounded_decreasing hW ha' hc' interleave) hE v
      (δ := 2 * N.card * δ) (by positivity) fun m μ hμ ↦ (combined_abs_sub_le m hμ fun w ↦ near w m μ hμ).2
    grw [dist_comm, prime_point_complex_kernel_eval, this, eval, dist_box_same_right_le, hdist]
    ring_nf!
    gcongr
    norm_num
  simp [norm_completed_filtration_eval, div_le_iff₀, ← projLift_const_eq_constantLift,
    cone_pairing_smul_smul, mul_comm (t : ℝ)] at this inserted
  setm _ ≤ ?R + _ using this
  have : dist trial approx ≤ √R := le_sqrt_of_sq_le $ by linarith
  change _ ≤ K * δ + R + radialNorm x * (√R + q)
  nlinarith [radial_norm_nonneg x, dist_triangle trial approx kernel,
    completed_pairing_sub_le_family_dist trial kernel s x]
  simp
  fun_prop

end ShuktaAnalysis.Cone
open MeasureTheory
open scoped NNReal BigOperators
namespace ShuktaAnalysis.ProfileGapEstimates
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis ShuktaAnalysis.Cone

variable {p n : ℕ} {A C : ℕ → ℝ → ℝ≥0}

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
  let restrict := restrictToDigitInterval p
  let pair := digitWeightPairing p
  let intervalWeight := restrictedIdentityWeight (openDigitInterval p)
  let weightEnergy := pair intervalWeight intervalWeight
  let s := √(n * weightEnergy)
  let dPair := δ / (s + 1)
  have hdPair : 0 < dPair := by dsimp [dPair]; positivity
  choose localUpperBound hBc using fun j ↦ (hHeckeValueNeZero j).2.1
  set testLowerProfileBound : ℝ≥0 := ∑ j, localUpperBound j
  have hTestLowerProfilesUniformBound := fun j m μ ↦
    (hBc j m μ).trans (single_le_sum (f := localUpperBound) (fun _ _ ↦ zero_le) (mem_univ j))
  set cellErrorCoefficient : ℝ := (1 + 4 * n) * (p ^ 2 + boundA * p) + (2 * n + 3) * boundA * p ^ 2
  set StatusCodeIndex : ℝ := n * (testLowerProfileBound * p * M + cellErrorCoefficient * M)
  have hCoordinateControl : 0 ≤ StatusCodeIndex := by positivity
  let dSlope := δ / (StatusCodeIndex + 1)
  have hdSlope : 0 < dSlope := by dsimp [dSlope]; positivity
  let d := min 1 (min (δ ^ 2 / L) (min dPair dSlope))
  have hd : 0 < d := lt_min one_pos (lt_min (by positivity) (lt_min hdPair hdSlope))
  obtain ⟨ι, _, U, hU⟩ := exists_fine_digit_partition (p := p) hW hd (partitionTestFunctions p n A C ρ)
    (partition_test_functions_bounded_meas hA hC ρ hρ)
  obtain ⟨hp, hI, hdepth⟩ := fine_partition_pos_subset_gap_zero (A := A) (C := C) (n := n) hU
  set γ := cellGapInfimum n U A C
  obtain ⟨hm, hj, hc, -, -⟩ := id hU
  have hres := residual_lower_profile_bounded_decreasing hC hm hj hp hc hAC
  set φ := residualLowerDigitProfile n U A C
  have htail i μ : profileWithDigitWeightTail n U γ φ i μ = C i μ :=
    tsub_add_cancel_of_le (tail_bound_of_integral_comparison hj hp hc hAC i μ)
  have hkernel := assembled_cell_kernel_properties S hW hN' hE hm hj hI γ hdepth hres
  set t := cellWeightedDigitProfile U γ
  have ht := cell_gap_profile_le_digit_gap (A := A) (C := C) (n := n) hj hp
  have hout i μ (hmem : μ ∉ openDigitInterval p) :=
    cell_weighted_profile_eq_zero_outside γ i (fun j hj ↦ hmem (hI j hj))
  have hb {a} (ha : IsBoundedDecreasingDigitProfile n a) i :=
    bounded_measurable_restrict_digit (p := p) (ha.1 i) fun μ _ ↦ ha.2.1.choose_spec i μ
  refine ⟨partitionedStepFourierKernel S n N' U A C E₁ E₂, hkernel.1, hkernel.2.1, ?_,
    ?_,
    partitioned_kernel_lift_pairing_nonneg S hW hN' hC hAC hE hU, ?_,
    partitioned_kernel_defect_le_gap S hW hN' hA hC hAC hE hU,
    ?_⟩
  · -- Compare the two profiles in the kernel evaluation with the targets.
    intro s
    have hd1 : d ≤ 1 := min_le_left ..
    have hdL : d * L ≤ δ ^ 2 := (le_div_iff₀ (by positivity)).1
      ((min_le_right ..).trans (min_le_left ..))
    unfold partitionedStepFourierKernel
    rw [hkernel.2.2.1 s]
    simp only [htail]
    set u : ℝ≥0 := (N'.card : ℝ≥0)⁻¹
    have hu : u ≤ 1 := by bound
    have he (i μ) : C i μ + t i μ - u * t i μ = C i μ + (1 - u) * t i μ := by
      rw [tsub_mul, one_mul, add_tsub_assoc_of_le (mul_le_of_le_one_left zero_le hu)]
    simp only [he]
    have hf (v : ℝ≥0) (hv : v ≤ 1) : IsBoundedDecreasingDigitProfile n (fun m μ ↦ C m μ + v * t m μ) := by
      obtain ⟨hmC, ⟨B, hBC⟩, hmono, hz⟩ := hC
      have hBound m μ := add_le_add_right ((mul_le_of_le_one_left zero_le hv).trans (ht m μ)) (C m μ)
      simp only [add_tsub_eq_max] at hBound
      refine ⟨fun m ↦ (hmC m).add (measurable_const.mul (measurable_cell_weighted_digit_profile hm γ m)),
        ⟨max B boundA, fun m μ ↦ (hBound m μ).trans (max_le_max (hBC m μ) (hB m μ))⟩, fun m μ ↦ ?_,
        fun m hj ↦ funext fun μ ↦ by simp [t, cellWeightedDigitProfile, hdepth m hj, hz m hj]⟩
      by_cases hμ : μ ∈ openDigitInterval p
      · exact (hBound (m + 1) μ).trans ((max_le (hmono m μ) (hAC m μ hμ).2).trans le_self_add)
      · simp [t, hout _ _ hμ, hmono m μ]
    apply le_of_sq_le_sq _ (by positivity)
    rw [FiniteGradedFamilyFiltration.projective_assembly_dist_sq S (hf _ tsub_le_self) (hf _ hu) hA hC hE s]
    unfold submoduleDimensionGap
    rw [← sum_add_distrib]
    have hs {a c} (ha : IsBoundedDecreasingDigitProfile n a)
        (hc : IsBoundedDecreasingDigitProfile n c) i :=
      let h := (hb ha i).subtractProfiles (hb hc i)
      by simpa only [← pow_two] using h.mul h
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
          linarith [cell_gap_osc hAC hU hi h]
        push_cast [hu, Pi.sub_apply, NNReal.coe_sub hCA]
        set τ : ℝ := (A i μ : ℝ) - C i μ
        set z : ℝ := (t i μ : ℝ)
        have hμ := (one_lt_and_lt_prime_of_digit_mem hW hmem).2.le
        have hτ : τ ≤ boundA := (sub_le_self _ (coe_nonneg _)).trans (coe_le_coe.2 (hB i μ))
        have htz : z ≤ τ := by
          rw [show τ = ((A i μ - C i μ : ℝ≥0) : ℝ) from (NNReal.coe_sub hCA).symm]
          exact mod_cast ht i μ
        have hz : 0 ≤ z := by positivity
        have hu' : (u : ℝ) ≤ 1 := by exact_mod_cast hu
        have hErr : τ - z ≤ d * p := he.trans (mul_le_mul_of_nonneg_left hμ hd.le)
        have ht' : (u : ℝ) * z ≤ boundA :=
          (mul_le_of_le_one_left hz hu').trans (htz.trans hτ)
        have hErr' : τ - z ≤ p := hErr.trans (mul_le_of_le_one_left (by positivity) hd1)
        have h1 : τ - z + 2 * u * z ≤ p + 2 * boundA := by
          linarith only [hErr', ht']
        have h2 := mul_le_mul hErr h1 (add_nonneg (sub_nonneg.2 htz) (by positivity)) (by positivity)
        have h3 := pow_le_pow_left₀ (mul_nonneg (NNReal.coe_nonneg u) hz)
          (mul_le_mul_of_nonneg_left htz (NNReal.coe_nonneg u)) 2
        have h := add_le_add h2 (mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 2))
        dsimp only [a, k, τ, z] at *
        linear_combination h
      · simp [restrictToDigitInterval, hmem]
        positivity
    · rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      set T := limitTowerPairing p n (A - C) (A - C)
      change a * T + _ ≤ ((u : ℝ) * √(2 * T) + δ) ^ 2
      dsimp only [L, smul_eq_mul] at hdL ⊢
      nlinarith only [hdL, hd, congrArg ((u : ℝ) ^ 2 * ·) (sq_sqrt (by unfold T limitTowerPairing digitWeightPairing
                                                                       positivity : 0 ≤ 2 * T)),
        show 0 ≤ (u : ℝ) * √(2 * T) * δ by positivity]
  · exact open ProjectiveProfileDecomposition ProfileStepRemoval FractionalStepPairings DigitProfilePairing FlatWindowPairing in by
      intro a c ha hc v L L' hF
      have hle : d ≤ δ / (s + 1) :=
        (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
      let digits := range n
      let digitCells := digits ×ˢ (univ : Finset ι)
      let cellWeight i := restrictedIdentityWeight (U i)
      let cellGap m := ∑ i, γ m i • cellWeight i
      let overlap m := restrict (a m ⊓ c m)
      let b m := restrict (a m)
      let gap m := restrict (A m - C m)
      let step (q : ℕ × ι) := buildLocalModel q.1 (cellWeight q.2)
      let residual := residualLowerDigitProfile n U A C
      have hStep i {j} (hj : j ≤ n) := set_step_profile_of_digit_criteria hW (hU.1 i) (hI i) hj
      have hw (i : ι) : IsDigitWeight p (cellWeight i) := IsDigitWeight.identityHom.nonneg_memLp_indicator (hU.1 i)
      have hf m : IsDigitWeight p (overlap m) := (is_small_bias_restrict_of_bounded ((ha.1 m).inf (hc.1 m))
        (ha.2.1.imp fun _ h x ↦ inf_le_left.trans (h m x))).1
      calc
        _ ≤ limitTowerPairing p n (a + c) C + ∑ m ∈ digits, pair (overlap m) (cellGap m) := by
          let G m := pair (b m) (b m)
          have hu : IsDigitWeight p intervalWeight := IsDigitWeight.identityHom.nonneg_memLp_indicator measurableSet_Ioo
          have hMeasure := ProjectorDecomposition.log_measure_compl_interval (p := p)
          have h := sum_le_sum (s := digits) fun m hm ↦ show pair (overlap m) (gap m) ≤ pair (overlap m) (cellGap m) + d * (√(G m) * √weightEnergy) by
            have hb : IsDigitWeight p (b m) := (is_small_bias_of_profile_slice ha m).1
            have hfg := integrable_mul_of_flat_rep (hf m)
              (is_digit_weight_finset_sum univ _ fun i _ ↦ (hw i).smul (γ m i))
            have hbu := (integrable_mul_of_flat_rep hb hu).const_mul d
            calc
              _ ≤ pair (overlap m) (cellGap m) + d * pair (b m) intervalWeight := by
                unfold pair digitWeightPairing
                rw [← integral_const_mul, ← integral_add hfg hbu]
                refine integral_mono (integrable_mul_of_flat_rep (hf m)
                  (digit_weight_restrict_profile_sub hA hC m).1) (hfg.add hbu) fun x ↦ ?_
                by_cases hx : x ∈ openDigitInterval p
                · have hm := mem_range.1 hm
                  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.2.2.1 ▸ hx : x ∈ ⋃ i, U i)
                  have hx0 := hp i x hi
                  have he := cell_gap_osc hAC hU hm hi
                  have hg : (∑ j, γ m j • cellWeight j) x = γ m i * x.toNNReal := by
                    rw [← cell_weighted_profile_apply_of_mem hj γ m hi]
                    simp [cellWeight, cellWeightedDigitProfile, smul_eq_mul]
                  simp only [hg, overlap, b, gap, restrict, intervalWeight, restrictToDigitInterval, restrictedIdentityWeight,
                    Set.indicator_of_mem hx, NNReal.coe_mul, Real.coe_toNNReal _ hx0.le, Pi.sub_apply, NNReal.coe_sub (hAC m x hx).1]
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
          rw [sum_add_distrib, ← mul_sum] at h
          have hc := Real.sum_sqrt_mul_sqrt_le digits (f := G) (g := fun _ ↦ weightEnergy)
            (fun _ ↦ integral_nonneg fun _ ↦ by positivity) (fun _ ↦ integral_nonneg fun _ ↦ by positivity)
          simp only [digits, sum_const, card_range, nsmul_eq_mul] at hc
          change _ ≤ √(limitTowerPairing p n a a) * s at hc
          rw [le_div_iff₀ (by positivity)] at hle
          have hds : d * s ≤ δ := by linarith
          linarith [mul_le_mul_of_nonneg_left hc hd.le,
            mul_le_mul_of_nonneg_right hds (Real.sqrt_nonneg (limitTowerPairing p n a a)),
            mul_nonneg hδ.le (Real.sqrt_nonneg (limitTowerPairing p n c c))]
        _ = ∑ q ∈ digitCells, (γ q.1 q.2 : ℝ) * (limitTowerPairing p n (a + c) (step q) + pair (overlap q.1) (cellWeight q.2)) +
            limitTowerPairing p n (a + c) residual := by
          have hg m := digitWeightPairing_sum_smul univ (γ m) cellWeight (fun i _ ↦ hw i) (hf m)
          rw [lower_profile_pairing_eq_residual_sum hW hC hAC hU (ha.add hc)]
          simp only [pair, cellGap, hg, γ, step, residual, cellWeight, mul_add, mul_sum, sum_add_distrib, digitCells, digits, sum_product]
          ring
        _ ≤ _ := by
          refine (add_le_add ((sum_le_sum ?_).trans (pairing_finset_box_fold _ _ _)) ?_).trans
            (pairing_sum_le_pairing_box _ _ _)
          · intro q hq
            rw [cone_pairing_smul_right]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            let m := q.1
            let i := q.2
            have hm : m < n := mem_range.1 (mem_product.1 hq).1
            let e := step q
            let z := buildLocalModel (m + 1) (cellWeight i)
            have hint j x (_ : x ∈ openDigitInterval p) : e j x ≤ z j x ∧ z (j + 1) x ≤ e j x := by
              constructor <;> dsimp [e, step, z, i, m, buildLocalModel] <;> split_ifs <;> first | omega | simp
            have hgap j : z j - e j = if j = m then cellWeight i else 0 := by
              dsimp [e, step, z, i, m, buildLocalModel]
              split_ifs <;> first | omega | simp
            apply le_trans _ (mean_step_pairing_le_kernel_pairing S hW (hU.1 i) (hI i) hm hN' hE _)
            rw [inv_mul_eq_div, le_div_iff₀ (Nat.cast_pos.2 (by omega)), mul_comm]
            simpa [hgap, apply_ite, hm, cellWeight, mul_add, nsmul_eq_mul, restrict_set_digit_weight_of_subset (hI i), restrict_digit_interval_zero, digit_weight_pairing_right_zero] using (sum_le_sum (s := N') fun y _ ↦
              profile_overlap_le_adapted_pairing S (b := z) (e := e) ha hc
                (hStep i hm) (hStep i hm.le) hint hE hF y)
          · rw [CompletedFamilyFiltration.inner_const_filtration_eq]
            simpa [digitWeightPairing, restrictToDigitInterval] using
              profile_overlap_le_adapted_pairing S ha hc hres hres (fun m x _ ↦ ⟨le_rfl, hres.2.2.1 m x⟩) hE hF ((0 : ZMod p) : OnePoint (ZMod p))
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
    let H (q : ℕ × ι) := (γ q.1 q.2 : ℝ) * mass (w q.2)
    let P (q : ℕ × ι) := (q.1 : ℝ) * H q
    have hv i m (hm : m ≤ n) : v (b i m) = m * mass (w i) := by
      have hr : (range n).filter (· < m) = range m := by ext j; simp; omega
      have h0 : digitWeightMass p (restrictToDigitInterval p 0) = 0 := by simp [restrictToDigitInterval, digitWeightMass]
      simp [v, Cone.totalValuation, b, buildLocalModel, apply_ite (restrictToDigitInterval p), apply_ite (digitWeightMass p),
        h0, w, mass, FractionalStepPairings.restrict_set_digit_weight_of_subset (hI i), sum_ite, hr, nsmul_eq_mul]
    have hUw i := DigitProfileExtraction.is_digit_weight_of_measurable_subset (hm i) (hI i)
    have hsum := ProjectiveDerivativeLowerBound.sum_weighted_cell_masses hUw γ n
    have hx := hsum fun _ ↦ 1
    simp only [one_mul] at hx
    have hψ : v C = v φ + ∑ m ∈ range n, (m : ℝ) * mass (t m) := by
      simpa using ProjectiveDerivativeLowerBound.totalValuation_eq_residual_add_weighted hUw hI γ hres 0
        (C := C) fun m μ _ ↦ by simp [htail]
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
    grw [← pairing_sum_le_pairing_box, ← pairing_finset_box_fold, inner_const_filtration_eq]
    trans -(2 * (∑ q ∈ I, P q) + ∑ q ∈ I, H q) + -(v φ + v φ)
    · rw [hx, show ∑ q ∈ I, P q = _ from hsum Nat.cast]
      linarith only [ha, hψ, hδ]
    refine add_le_add ?_ (by rw [cone_pairing_comm]; exact hnode hres hres (0 : ZMod p))
    rw [mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
    refine sum_le_sum fun q hq ↦ ?_
    have hi := mem_range.1 (mem_product.1 hq).1
    have hb {j} (hj : j ≤ n) := ProfileStepRemoval.set_step_profile_of_digit_criteria hW (hm q.2) (hI q.2) hj
    have hs := sum_le_sum (s := N') fun x _ ↦ hnode (hb (Nat.succ_le_of_lt hi)) (hb hi.le) x
    simp only [sum_const, nsmul_eq_mul, cone_pairing_comm _ (B.negateInput W)] at hs
    have h := ((le_inv_mul_iff₀ (Nat.cast_pos.2 (by omega) : (0 : ℝ) < N'.card)).2 hs).trans
      (mean_step_pairing_le_kernel_pairing S hW (hm q.2) (hI q.2) hi hN' hE u)
    rw [hv _ _ (Nat.succ_le_of_lt hi), hv _ _ hi.le] at h
    simp only [cone_pairing_smul_right, P, H]
    push_cast at h
    linear_combination (γ q.1 q.2 : ℝ) * h
  · intro N hNN' nodeTestProfileIndex L L' hLimitPullbackEq
    have heps0 : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
    have hMeshBelowThreshold : d ≤ dSlope :=
      (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
    change d ≤ δ / (StatusCodeIndex + 1) at hMeshBelowThreshold
    have hRequiredEstimate : d * StatusCodeIndex ≤ δ := by
      refine (mul_le_mul_of_nonneg_right hMeshBelowThreshold hCoordinateControl).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith only [hδ]
    have hinv : ∀ v, invFun (primePointEmbedding (K := PrimeFieldClosure p) p) (primePointEmbedding p v) = v := by simp
    unfold partitionedStepFourierKernel
    refine le_trans ?_ (hkernel.2.2.2
      (N.map (primePointEmbedding p)) _)
    set auxResidueFiltration : ℝ := 1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ - (2 * n + 3) * d
    set nodeCellSlopeLowerBound : OnePoint (ZMod p) → ℕ × ι → ℝ := fun v q ↦
      limitTowerPairing p n (testUpperProfiles (nodeTestProfileIndex v) + hSupportedConeStructure (nodeTestProfileIndex v)) (buildLocalModel q.1 (restrictedIdentityWeight (U q.2))) +
        digitWeightPairing p (restrictToDigitInterval p (hSupportedConeStructure (nodeTestProfileIndex v) q.1)) (restrictedIdentityWeight (U q.2)) +
        ((⨅ μ : U q.2, ρ (nodeTestProfileIndex v) q.1 μ : ℝ≥0) : ℝ) * digitWeightMass p (restrictedIdentityWeight (U q.2)) * auxResidueFiltration
    refine le_trans ?_ (add_le_add (sum_le_sum fun q hq ↦ (?_ : (cellGapInfimum n U A C q.1 q.2 : ℝ) * (∑ v ∈ N, nodeCellSlopeLowerBound v q - digitWeightPairing p (restrictedIdentityWeight (U q.2)) (restrictedIdentityWeight (U q.2))) ≤ _))
      (?_ : ∑ v ∈ N, limitTowerPairing p n (testUpperProfiles (nodeTestProfileIndex v) + hSupportedConeStructure (nodeTestProfileIndex v)) (residualLowerDigitProfile n U A C) ≤ _))
    · have hNodewiseApproximationBound : ∀ v ∈ N, _ ≤
          limitTowerPairing p n (testUpperProfiles (nodeTestProfileIndex v) + hSupportedConeStructure (nodeTestProfileIndex v)) (residualLowerDigitProfile n U A C) +
            ∑ q ∈ range n ×ˢ (univ : Finset ι), (cellGapInfimum n U A C q.1 q.2 : ℝ) * nodeCellSlopeLowerBound v q + δ :=
        fun v _ ↦ by
          let j := nodeTestProfileIndex v
          show limitTowerPairing p n (testUpperProfiles j + hSupportedConeStructure j) C +
              ∑ m ∈ range n, digitWeightPairing p (restrictToDigitInterval p (hSupportedConeStructure j m + ρ j m)) (restrictToDigitInterval p (A m - C m)) -
              4 * n * (N'.card : ℝ)⁻¹ * ∑ m ∈ range n, digitWeightPairing p (restrictToDigitInterval p (ρ j m)) (restrictToDigitInterval p (A m - C m)) ≤ _
          have hc := hHeckeValueNeZero j
          have ha := haJ j
          have hρw m : IsDigitWeight p (restrictToDigitInterval p (ρ j m)) := by
            refine ⟨(hρ j m).1.indicator measurable_set_digit_interval, ⟨p, ?_⟩⟩
            rintro _ ⟨μ, -, rfl⟩
            by_cases hμ : μ ∈ openDigitInterval p
            · simp [restrictToDigitInterval, hμ, ← NNReal.coe_le_coe, ((hρ j m).2 μ hμ).trans hμ.2.le]
            · simp [restrictToDigitInterval, hμ]
          have hAdd m :
              digitWeightPairing p (restrictToDigitInterval p (hSupportedConeStructure j m + ρ j m)) (restrictToDigitInterval p (A m - C m)) =
                digitWeightPairing p (restrictToDigitInterval p (hSupportedConeStructure j m)) (restrictToDigitInterval p (A m - C m)) +
                  digitWeightPairing p (restrictToDigitInterval p (ρ j m)) (restrictToDigitInterval p (A m - C m)) := by
            rw [DigitProfilePairing.restrict_digit_interval_add, ProjectiveProfileDecomposition.digit_weight_pairing_symm,
              digit_weight_pairing_add_right (DigitCutoffIdentities.is_digit_weight_restrict_profile hc m) (hρw m)
                (DigitProfilePairing.digit_weight_restrict_profile_sub hA hC m).1]
            simp only [ProjectiveProfileDecomposition.digit_weight_pairing_symm (restrictToDigitInterval p (A m - C m))]
          rw [lower_profile_pairing_eq_residual_sum hW hC hAC hU (ha.add hc), sum_congr rfl fun m _ ↦ hAdd m, sum_add_distrib]
          have s1 := sum_le_sum fun m hm ↦ digit_gap_pairing_le_cell_sum_add_error hA hC hAC hd.le hU (mem_range.1 hm) (hc.1 m) (hTestLowerProfilesUniformBound j m)
          have s2 := sum_le_sum fun m hm ↦ gap_pairing_le_infimum_sum_add_error hA hC hAC hB hρ hd.le hU (mem_range.1 hm) j heps0
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at s1 s2
          rw [← mul_sum] at s2
          simp only [nodeCellSlopeLowerBound, mul_add, sum_add_distrib, sum_product]
          linarith only [s1, s2, hRequiredEstimate]
      have hNormPreservation := cell_gap_energy_sum_le_gap_moment hA hC hAC hU
      have node_prime_approx := sum_le_sum hNodewiseApproximationBound
      rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm] at node_prime_approx
      simp only [mul_sub, sum_sub_distrib, mul_sum] at node_prime_approx ⊢
      linarith only [node_prime_approx, hNormPreservation]
    · obtain ⟨m, i⟩ := q
      have hm : m < n := mem_range.1 (mem_product.1 hq).1
      obtain h0 | hDerivedCaseBound := eq_zero_or_pos (cellGapInfimum n U A C m i)
      · simp [γ, h0]
      refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
      unfold divisorDegree
      rw [sum_map]
      refine sub_le_sub (sum_le_sum fun v hv ↦ ?_) ((normalized_step_kernel_defect_le S hW (hU.1 i) (hI i) hm hN' hE).trans (mul_le_of_le_one_left (integral_nonneg fun μ ↦ mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (by linarith)))
      simp only [hinv]
      obtain ⟨lo, hlo, hSetContainedInBand⟩ := hU.2.2.2.1 i
      refine fourier_pairing_lower_bound S hW hN' hE (hU.1 i) (hI i) hlo hd.le hSetContainedInBand hm
        (disjoint_left.1 hNN' hv) (hLimitPullbackEq v hv) (haJ _) (hHeckeValueNeZero _)
        (fun μ hmu ↦ (hρ _ _).2 μ (hI i hmu)) (fun μ hmu ↦ hTestGapDominatesExtraWeight _ m μ (hI i hmu) ?_) ?_
      · exact tsub_pos_iff_lt.1 ((mul_pos hDerivedCaseBound (Real.toNNReal_pos.2 (hp i μ hmu))).trans_le (cell_gap_infimum_mul_le_gap (A := A) (C := C) hm hmu (hp i μ hmu)))
      exact (hProjectionPreserves _).imp_left fun ⟨t, ht⟩ ↦ ⟨t, ht m⟩
    rw [filtration_objective_const, sum_map]
    refine sum_le_sum fun v statusFlagWeight ↦ ?_
    simp
    have h := profile_overlap_le_adapted_pairing S (haJ (nodeTestProfileIndex v)) (hHeckeValueNeZero (nodeTestProfileIndex v)) hres hres (fun m μ _ ↦ ⟨le_rfl, hres.2.2.1 m μ⟩) hE (hLimitPullbackEq v statusFlagWeight)
      ((0 : ZMod p) : OnePoint (ZMod p))
    simpa [ProfileStepRemoval.restrict_digit_interval_zero, FlatWindowPairing.digit_weight_pairing_right_zero] using h

end ShuktaAnalysis.Cone
end
end
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta DigitFiltrations DigitFiltrationSynthesis MetricCone PolynomialFiltrations
  Cone ShiftDigitProfiles ShiftProfilePairing

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (exteriorLabel : FiltrationMatrixInput D)

open CompletedFamilyFiltration in
/-- Packages a finite Fourier kernel approximating a projective profile assembly with stabilizer invariance, pairing bounds, and a defect bound. -/
structure FourierProfileApproximation (n : ℕ) (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) (A C : ℕ → ℝ → ℝ≥0) (ε δ : ℝ) where
  η : FrobeniusFamilyFiltration p W.M
  has_finite_degree : η.HasFiniteFiltrationDegree
  fibers_fixed_by_input_pair : ∀ s : OnePoint (PrimeFieldClosure p), IsFixedOverVariable (commonRefinement E₁ E₂) (η.evaluationFiber s)
  prime_point_eval_dist_le : ∀ s : OnePoint (ZMod p), dist (η.evaluationFiber (primePointEmbedding (K := PrimeFieldClosure p) p s)) (projectiveDigitPair exteriorLabel n A C E₁ E₂ s) ≤ ε
  adapted_lift_pairing_lower_bound : ∀ (a c : ℕ → ℝ → ℝ≥0), IsBoundedDecreasingDigitProfile n a → IsBoundedDecreasingDigitProfile n c → ∀ (v : OnePoint (ZMod p)) (L L' : DigitSampleSpace → ZMod (p ^ n)),
    IsProjectiveAdaptedBasis E₁ E₂ v L L' →
    limitTowerPairing p n (a + c) C + ∑ m ∈ Finset.range n, digitWeightPairing p (restrictToDigitInterval p (a m ⊓ c m)) (restrictToDigitInterval p (A m - C m)) -
        δ * (√(limitTowerPairing p n a a) + √(limitTowerPairing p n c c)) ≤
      conePairing (constantLift _ (assemblePrimePowerDigitFiltration exteriorLabel n a L ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n c L')) η
  pos : ∀ u : W.M.F, IsFixedOverFiniteDigits u → 0 ≤ conePairing (constantLift _ u) η
  neg : ∀ B : DigitBlock, -totalValuation p n A - totalValuation p n C - δ ≤ conePairing (constantLift _ (B.negateInput W)) η
  defect_le_digit_gap_moment : η.degreeDefect ≤ ∑ m ∈ Finset.range n, ∫ μ in openDigitInterval p, ((A m μ : ℝ) - C m μ) * μ ∂logDigitMeasure p

open Function in
/-- Packages two Fourier kernel approximations with lower bounds on their slope pairings over adapted inputs away from the node set. -/
structure PairedFourierApproximations (n : ℕ) (firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)) (t lam e : ℝ) (k : ℕ) (om : ℕ → ℝ → ℝ≥0)
    (N' : Finset (OnePoint (ZMod p))) (ε₁ δ : ℝ) where
  β : FourierProfileApproximation exteriorLabel n firstDigitInput secondDigitInput (pS t lam e om n) (lowerShiftDigitProfile t lam e om n) ε₁ δ
  b : FourierProfileApproximation exteriorLabel n firstDigitInput secondDigitInput (backwardShiftDigitAverage t lam e om) (forwardShiftDigitAverage e om) ε₁ δ
  upperRayWithBot : ∀ s : OnePoint (ZMod p), s ∉ N' → ∀ L L' : DigitSampleSpace → ZMod (p ^ n), IsProjectiveAdaptedBasis firstDigitInput secondDigitInput s L L' →
    t * shiftWeightedProfilePairing p t lam e om n (truncatedUpperRawProfile t lam e om n) (lowerRawDigitProfile t lam e om n) - t * ε₁ ≤
      CompletedFamilyFiltration.divisorDegree {primePointEmbedding (K := PrimeFieldClosure p) p s}
        (fun _ ↦ t.toNNReal • (assemblePrimePowerDigitFiltration exteriorLabel n (truncatedUpperRawProfile t lam e om n) L ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n (lowerRawDigitProfile t lam e om n) L')) β.η
  upper_kernel_slope_lower_bound : ∀ N : Finset (OnePoint (ZMod p)), Disjoint N N' → N.card = k →
    ∀ L L' : OnePoint (ZMod p) → DigitSampleSpace → ZMod (p ^ n), (∀ v ∈ N, IsProjectiveAdaptedBasis firstDigitInput secondDigitInput v (L v) (L' v)) →
    lam * (limitTowerPairing p n (fun i μ ↦ pS t lam e om n i μ + backwardShiftDigitAverage t lam e om i μ) (pS t lam e om n) +
        limitTowerPairing p n (fun i μ ↦ lowerShiftDigitProfile t lam e om n i μ + forwardShiftDigitAverage e om i μ) (lowerShiftDigitProfile t lam e om n) - ε₁) ≤
      CompletedFamilyFiltration.divisorDegree (N.map (primePointEmbedding (K := PrimeFieldClosure p) p))
        (fun v ↦ t.toNNReal • (assemblePrimePowerDigitFiltration exteriorLabel n (upperEnvelopeDigitProfile t lam e om n) (L (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) ⊞₂
          assemblePrimePowerDigitFiltration exteriorLabel n (lowerEnvelopeDigitProfile t lam e om n) (L' (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)))) β.η
  base_kernel_slope_lower_bound : ∀ N : Finset (OnePoint (ZMod p)), Disjoint N N' → N.card = k →
    ∀ L L' : OnePoint (ZMod p) → DigitSampleSpace → ZMod (p ^ n), (∀ v ∈ N, IsProjectiveAdaptedBasis firstDigitInput secondDigitInput v (L v) (L' v)) →
    lam * (limitTowerPairing p n (backwardShiftDigitAverage t lam e om) (backwardShiftDigitAverage t lam e om) + limitTowerPairing p n (forwardShiftDigitAverage e om) (forwardShiftDigitAverage e om) +
        ShiftedProfileRecurrence.halfPlusError e * (totalValuation p n (backwardShiftDigitAverage t lam e om) + totalValuation p n (forwardShiftDigitAverage e om)) - ε₁) ≤
      CompletedFamilyFiltration.divisorDegree (N.map (primePointEmbedding (K := PrimeFieldClosure p) p))
        (fun v ↦ t.toNNReal • (assemblePrimePowerDigitFiltration exteriorLabel n (augmentedDigitProfile om n) (L (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) ⊞₂
          assemblePrimePowerDigitFiltration exteriorLabel n om (L' (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)))) b.η

open Real in
/-- The sheared profile score admits an upper bound from the comparison family, norm bounds, and support approximation. -/
theorem sheared_profile_score_le (hw : HasExplicitDigitIntervalCriteria) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : HasShiftProfileConditions t lam e S k i₀ n om) {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)} {N' : Finset (OnePoint (ZMod p))} {ε₁ δ M η : ℝ}
    (T : PairedFourierApproximations exteriorLabel n firstDigitInput secondDigitInput t lam e k om N' ε₁ δ) (hδ : δ ≤ ε₁) (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M)
    (hnp : n * log p ≤ M) (hSM : S ≤ M) (ht : 1 ≤ t) (hη : 0 ≤ η) (hErrorScaleLe : η + ε₁ ≤ 1)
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
    have htc := coe_toNNReal t ht0
    have hom := DigitAssemblyMidpoints.bounded_decreasing_profile_mono_depth h.prefixAggregate
      (DigitProfileIntegration.cutoff_le_total_depth h)
    obtain ⟨-, -, hAugmented, hUpperRaw⟩ := scaled_and_augmented_profiles_bounded h
    have hLowerRaw := (interlaced_digit_profiles_bounded h).2.2.1
    obtain ⟨hUpperShift, hLowerShift, -, -⟩ := shift_envelopes_bounded_decreasing h
    have hca m : om m ≤ augmented m := fun μ ↦ by
      unfold augmented augmentedDigitProfile
      split_ifs with hm
      · simp
      · simp [hom.2.2.2 m (not_lt.mp hm)]
    have nbox := @box_assemblies_norm_le_six_mul_sq p _ W _ D exteriorLabel hw n M hM hn hnp
    have hAugmentedNorm := nbox hAugmented hom (fun i μ ↦ by
      unfold augmentedDigitProfile
      split_ifs <;> push_cast <;> linarith [h.profile_height_le_scale i μ])
      (fun i μ ↦ by linarith [h.profile_height_le_scale i μ]) hJointUniform
    obtain ⟨hPairingEstimate, hUpperEnergy, hLowerEnergy⟩ := upperRayWithBot (p := p) hw h
    obtain ⟨s', hs'⟩ := (nontrivial_iff_exists_ne s).1 ⟨⟨_, _, OnePoint.coe_ne_infty (0 : ZMod p)⟩⟩
    let reference := projectiveDigitPair exteriorLabel n upperShift lowerShift firstDigitInput secondDigitInput s'
    let radius := radialNorm reference
    have hEnergy :=
      projective_assembly_norm_sq exteriorLabel hUpperShift hLowerShift hE s'
    -- The projective coordinates at infinity swap the two inputs.
    have hDistSq : dist augmentedBox rawBox ^ 2 = radius ^ 2 := by
      rw [dist_comm, hEnergy, hUpperEnergy, hLowerEnergy, add_comm]
      exact projective_assembly_dist_sq exteriorLabel hUpperRaw hLowerRaw hAugmented hom hJointUniform.swap OnePoint.infty
    let fiber := β.evaluationFiber (point s')
    have hfX := T.β.prime_point_eval_dist_le s'
    have hε0 := dist_nonneg.trans hfX
    have hEval : radialNorm fiber ≤ radius + ε₁ := by
      dsimp [radius, radialNorm]
      linarith only [dist_triangle fiber reference 0, hfX]
    have hR : radius ≤ 6 * M ^ 2 := by
      have hBudget := shift_digit_profiles_le_budget h
      have hHeight : S + n + 2 ≤ 4 * M := by linarith
      exact nbox hUpperShift hLowerShift (fun i μ ↦ (hBudget i μ).1.trans hHeight)
        (fun i μ ↦ (hBudget i μ).2.1.trans hHeight) (projective_pair_uniform_and_equivalent hE s').1
    have hReferencePairing : conePairing augmentedBox reference = augmentedPairing := by
      have hUpper i := inf_eq_right.2 (hca i)
      dsimp only [augmented] at hUpper
      simpa only [hUpper] using!
        pairing_eq_of_distinct_adapted_points exteriorLabel hAugmented hom hUpperShift hLowerShift
          (fun m μ _ ↦ hca m μ)
          (fun m μ hm ↦ (digit_profile_pairs_interlace h m (ScaledDiagonalScores.digit_parameter_pos_of_mem hm)).1)
          hE hF hs'
    obtain ⟨hL, hL'⟩ := ShiftedStepKernelBounds.adapted_basis_coords_factor hF
    have hzFixed := partitionFiltration_fixed_by_stabilizer (W := W) hLoc
    have hFiberPairing : conePairing augmentedWithPartition fiber = conePairing augmentedBox fiber := by
      dsimp only [augmentedWithPartition]
      rw [cone_box_comm augmentedBox]
      exact DigitCombination.pairing_box_right_of_indep hind.symm (partitionFiltration_replication_bound hLoc) hzFixed
        ((projective_assembly_replication_fixed exteriorLabel hAugmented hom hJointUniform.swap OnePoint.infty).2.mono
          fun x y e ↦ Prod.ext (hL' x y e) (hL x y e))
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
    refine expect_le_expect fun g _ ↦ ?_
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
    have hS := sqrt_le_sqrt hQ
    rw [sqrt_mul (sq_nonneg t), sqrt_sq ht0] at hS
    have h := (t.toNNReal • β).pairing_sub_ge_inner_sub_error w (point s) (scale x) (scale y)
    simp only [scale, completed_filtration_pairing_smul, cone_pairing_smul_left,
      radial_norm_smul, dist_smul_eq_mul_dist, htc] at h
    linarith only [h, mul_le_mul_of_nonneg_right hS (radial_norm_nonneg w)]

end ShuktaAnalysis
end
end
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone ShuktaAnalysis.ShiftDigitProfiles ShuktaAnalysis.ShiftProfilePairing

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (exteriorLabel : FiltrationMatrixInput D)

open ShiftedProfileRecurrence in
private theorem midpoint_profiles_sub_const_eq {t lam e S : ℝ} {k i₀ n : ℕ} {om} (h : HasShiftProfileConditions t lam e S k i₀ n om) :
    (fun i μ ↦ upperInterlacedDigitProfile t lam e om n i μ - e.toNNReal) = upperEnvelopeDigitProfile t lam e om n ∧
      (fun i μ ↦ lowerInterlacedDigitProfile t lam e om n i μ - e.toNNReal) = lowerEnvelopeDigitProfile t lam e om n := by
  obtain ⟨hu, hl, -, -⟩ := interlaced_digit_profiles_bounded h
  obtain ⟨-, -, hx, hy⟩ := shift_envelopes_bounded_decreasing h
  have he := Real.coe_toNNReal _ h.entropy_drop_pos.le
  constructor <;> funext i μ <;> by_cases hi : n ≤ i
  all_goals try solve | simp [hu.2.2.2 i hi, hl.2.2.2 i hi, hx.2.2.2 i hi, hy.2.2.2 i hi]
  all_goals
    by_cases hμ : 0 < μ
    · obtain ⟨a, b, c, d, -⟩ := (coe_shift_digit_profiles_eq_pointwise h hμ i).2.2.1 (by omega)
      have q := interlaced_sub_error_eq_envelopes (pointwise_shift_conditions_of_profile h hμ) i (by omega)
      apply NNReal.eq
      first | rw [NNReal.coe_sub_def, c, a, he, ← q.1] | rw [NNReal.coe_sub_def, d, b, he, ← q.2]
      simp [halfPlusError]
      ring
    · simp [upperInterlacedDigitProfile, lowerInterlacedDigitProfile,
        upperEnvelopeDigitProfile, lowerEnvelopeDigitProfile, integerStep, hμ]

open Real in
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
  let s : OnePoint (ZMod p) := (v : ZMod p)
  let θ : ℝ≥0 := 1 / 2 + e.toNNReal
  let ε := stabilityMargin + 2 * η
  let K := t * radialNorm w
  have ht0 : (t.toNNReal : ℝ) = t := coe_toNNReal _ (by linarith)
  have hε₁ := dist_nonneg.trans (T.β.prime_point_eval_dist_le OnePoint.infty)
  have hK : 0 ≤ K := mul_nonneg (zero_le_one.trans ht) (radial_norm_nonneg w)
  have hom := DigitAssemblyMidpoints.bounded_decreasing_profile_mono_depth h.prefixAggregate
    (DigitProfileIntegration.cutoff_le_total_depth h)
  have hθ : θ ≤ 1 := by dsimp [θ]; linarith [h.error_le_scale_bound, coe_toNNReal e h.entropy_drop_pos.le]
  obtain ⟨hu, hc, -, -⟩ := interlaced_digit_profiles_bounded h
  obtain ⟨-, -, hx, hy⟩ := shift_envelopes_bounded_decreasing h
  obtain ⟨ha, ha', hd, he⟩ := shearEdge.edge_endpoints_near_support exteriorLabel hH hw h (by linarith) hDualEntire
  obtain ⟨hb, hb'⟩ := shearEdge.endpoint_boxes_split_top_digit exteriorLabel hw hom hDualEntire
  obtain ⟨hl, hl'⟩ := shearEdge.exists_smul_subset_copy_eq exteriorLabel hw h hDualEntire
  obtain ⟨hZ, hZ'⟩ := shearEdge.uniform_pair_with_endpoint_top_labels
  obtain ⟨hN, hN'⟩ := shearEdge.top_digit_label_norms_le
  have hρ : 6 * η * M ^ 2 ≤ 6 * ε * M ^ 2 := by dsimp [ε]; nlinarith
  have hLower s' := (sub_le_sub_left hρ _).trans
    (shearEdge.edge_support_pairing_lower exteriorLabel hw h hDualEntire hM hn hnp hSM hη s')
  have score {A B : DigitSampleSpace → ZMod (p ^ n)} hF {Δ : Type} [Fintype Δ]
      {Z : DigitSampleSpace → Δ} hU hNear hNorm :=
    sheared_profile_score_le exteriorLabel hw h T hδ hM hn hnp hSM ht (η := ε) (by dsimp [ε]; linarith) hErrorScaleLe
      (s := s) hs (L := A) (L' := B) hF (Z := Z) hU hG w hNear (by linarith) hNorm hLower hθ
  rw [hb] at ha
  rw [hb'] at ha'
  have r1 := score (integer_shear_is_node_frame firstDigitInput secondDigitInput v) hZ ha (by linarith)
  have r2 := score (by simpa [s] using integer_shear_is_node_frame firstDigitInput secondDigitInput (v + p)) hZ' ha' (by linarith)
  rw [hl] at r1
  rw [hl'] at r2
  let endpoint (j : ℤ) := assemblePrimePowerDigitFiltration exteriorLabel n om
    (fun o ↦ firstDigitInput o + (j : ZMod (p ^ n)) * secondDigitInput o) ⊞₂
      assemblePrimePowerDigitFiltration exteriorLabel n om secondDigitInput
  have lip (u z z' : W.M.F) (hd : dist z z' ≤ η) :
      supportComplementSlopeAverage I₀ G s t.toNNReal w θ (u ⊞₂ z) -
        supportComplementSlopeAverage I₀ G s t.toNNReal w θ (u ⊞₂ z') ≤ K * η := by
    have hDist := (dist_box_le_sum_dist u z u z').trans (by simpa using hd)
    have hlip := support_slope_average_sub_le_dist (I₀ := I₀) (G := G) (s := s)
      (t := t.toNNReal) (w := w) θ (u ⊞₂ z) (u ⊞₂ z')
    rw [ht0] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left hDist hK)
  have e1 := lip (endpoint v) _ _ shearEdge.tendsto_of_approximation
  have e2 := lip (endpoint (v + p)) _ _ shearEdge.opposite_approx_dist_le
  dsimp only [endpoint] at e1 e2
  rw [hb] at e1
  rw [hb'] at e2
  have m := mean_support_score_le_mid_score (s := s) (t := t.toNNReal) (w := w) hG hd he θ
  rw [shearEdge.mid_endpoint_filtrations_eq exteriorLabel hw h hDualEntire, ht0] at m
  let pair a c := projectiveDigitPair exteriorLabel n a c firstDigitInput secondDigitInput s
  let u := pair (upperInterlacedDigitProfile t lam e om n) (lowerInterlacedDigitProfile t lam e om n)
  have f := lip u ((1 / 2 : ℝ≥0) • kernelPartitionFiltration W (fun o ↦ (shearEdge.E₁ o, secondDigitInput o, shearEdge.R o, shearEdge.R' o)))
    ((1 / 2 : ℝ≥0) • kernelPartitionFiltration W (restrictDigitCoordinates I₀)) (by
      rw [dist_scale_cone_points, dist_comm]
      push_cast
      linarith [shearEdge.joint_partition_dist_le])
  have caps := shift_digit_profiles_le_budget h
  have near {a c} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c)
      (hA : ∀ i μ, (a i μ : ℝ) ≤ ϱ) (hC : ∀ i μ, (c i μ : ℝ) ≤ ϱ) :
      IsDigitSupportApproximation I₀ stabilityMargin (pair a c) := by
    have hh := hH a c ha hc hA hC (((v : ZMod p).val : ℕ) : ℤ)
    simpa [pair, s, projectiveDigitPair, indexedStep, projectiveLinearDigit, projectiveComplementDigit] using hh
  have hu0 := near hu hc (fun i μ ↦ (caps i μ).2.2.2.2.1.trans hShiftNonneg)
    (fun i μ ↦ (caps i μ).2.2.2.2.2.1.trans hShiftNonneg)
  have hf := support_score_half_step_le (s := s) (t := t.toNNReal) (w := w) hG hu0 e.toNNReal
  rw [ht0] at hf
  obtain ⟨hX, hY⟩ := midpoint_profiles_sub_const_eq h
  have hcut := cut_rank_paired_splice_le exteriorLabel hu hc e.toNNReal (projective_pair_uniform_and_equivalent hDualEntire s).1
  rw [hX, hY] at hcut
  change DigitFiltrations.restrictToDigitInterval W e.toNNReal u =
    pair (upperEnvelopeDigitProfile t lam e om n) (lowerEnvelopeDigitProfile t lam e om n) at hcut
  have c := support_score_le_fourier_pairing (s := s) (t := t.toNNReal) (w := w) hG
    ((FiniteGradedFamilyFiltration.projective_assembly_replication_fixed exteriorLabel hu hc hDualEntire s).2.fixed_over_finite_digits_of_local hDualEntire.1) hu0
    e.toNNReal (hcut.symm ▸ near hx hy (fun i μ ↦ (caps i μ).2.2.1.trans hShiftNonneg)
      (fun i μ ↦ (caps i μ).2.2.2.1.trans hShiftNonneg)) hpr
  rw [hcut, ht0] at c
  let q := ε + ε₁
  have hq : 0 ≤ q := by dsimp [q, ε]; positivity
  have hR : √(200 * M ^ 2 * q) ≤ 15 * M * √q := by
    rw [sqrt_le_left (by positivity), mul_pow, mul_pow, sq_sqrt hq]
    gcongr
    norm_num
  have hErr : √(200 * M ^ 2 * q) + 9 * stabilityMargin + 6 * η ≤ 100 * M ^ 2 * √q := by
    have := mul_self_sqrt hq
    have : M ≤ M ^ 2 := by nlinarith
    dsimp [q, ε] at *
    nlinarith [sqrt_nonneg (stabilityMargin + 2 * η + ε₁)]
  have hErr := mul_le_mul_of_nonneg_left hErr hK
  dsimp only [q] at hErr
  dsimp only [K, θ, s, ε, u, pair] at r1 r2 e1 e2 f m hf c hErr
  linarith only [r1, r2, e1, e2, f, m, hf, c, hErr]

end ShuktaAnalysis
end
end
end
