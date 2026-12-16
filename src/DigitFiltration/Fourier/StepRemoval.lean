module

public import DigitFiltration.Assembly.FractionalSteps
public import DigitFiltration.Assembly.TruncationAndStability
public import Filtration.Geometry.CatZeroSpaces
public import DigitFiltration.Profiles.LogarithmicPairings
public import DigitFiltration.Assembly.AdaptedOverlapPairings
public import DigitFiltration.Shears.CarrylessComparison
public import DigitFiltration.Lifts.AdaptedResidueBases
public import DigitFiltration.Assembly.FlatDigitBoxes

/-! Estimates normalized Fourier step kernels, removes constant contributions from profiles, and identifies shear midpoints by clipped profiles. -/

section
@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone PolynomialFiltrations ShuktaAnalysis.DigitProfileExtraction

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

theorem normalized_step_kernel_finite (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) : (normalizedStepFourierKernel S n N U m E₁ E₂).HasFiniteFiltrationDegree :=
  (prime_point_complex_kernel_properties N _).fin.smul _

/-- The normalized complex step kernel evaluates at an embedded prime point to the split-profile assembly with reciprocal-cardinality split. -/
theorem normalized_step_kernel_eval_prime_point (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) s :
    (normalizedStepFourierKernel S n N U m E₁ E₂).evaluationFiber (primePointEmbedding (K := PrimeFieldClosure p) p s) =
      projectiveDigitPair S n (upperSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s := open CompletedFamilyFiltration FractionalStepPairings in by
  rw [normalizedStepFourierKernel, evaluation_fiber_smul_of_ne_zero,
    complex_step_kernel_eval_split S hW hU hUI hm hk hE, smul_smul,
    inv_projective_card_mul_card hk, one_smul]

/-- The squared norm of the normalized step kernel is the set-weight self-pairing times the explicit split-step coefficient. -/
theorem normalized_step_kernel_norm_sq (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) :
    radialNorm (normalizedStepFourierKernel S n N U m E₁ E₂) ^ 2 = (2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := open CompletedFamilyFiltration FractionalStepPairings in by
  rw [← norm_completed_filtration_eval _ $ primePointEmbedding p OnePoint.infty,
    normalized_step_kernel_eval_prime_point S hW hU hUI hm hk hE, inv_card_split_assembly_norm_sq S hU hUI hm hk hE]

/-- The normalized step kernel's pairing with a constant lift dominates the mean of the corresponding pairings with the projective steps. -/
theorem mean_step_pairing_le_kernel_pairing (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) r :
    (N.card : ℝ)⁻¹ * ∑ w ∈ N, conePairing r (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ w) ≤ conePairing (CompletedFamilyFiltration.constantLift _ r) (normalizedStepFourierKernel S n N U m E₁ E₂) := by
  rw [normalizedStepFourierKernel, cone_pairing_smul_right,
    Finset.sum_congr rfl $ fun _ _ ↦ cone_pairing_comm r _]
  push_cast
  gcongr
  exact sum_pairing_le_complex_kernel_lift N _ r

/-- The defect of the normalized step kernel is bounded by the set-weight self-pairing times one minus twice the reciprocal node count. -/
theorem normalized_step_kernel_defect_le (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) : (normalizedStepFourierKernel S n N U m E₁ E₂).degreeDefect ≤ (1 - 2 * (N.card : ℝ)⁻¹) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := open CompletedFamilyFiltration FractionalStepPairings in by
  have hq : (N.card : ℝ) ≠ 0 := by
    norm_cast
    omega
  have h := Finset.sum_le_sum fun v (_ : v ∈ N) ↦ step_kernel_slope_pairing_at_point S hW hU hUI hm hk hE v
  rw [Finset.sum_const, nsmul_eq_mul] at h
  rw [normalizedStepFourierKernel, CompletedFamilyFiltration.degreeDefect, extended_filtration_degree_smul,
    ENNReal.toReal_mul, ENNReal.coe_toReal, ← CompletedFamilyFiltration.degreeDefect, complex_step_kernel_defect_eq_sum,
    complex_step_kernel_norm_sq S hW hU hUI hm hk hE]
  push_cast
  grw [h]
  apply le_of_eq
  field_simp
  ring

open Finset in
/-- A weighted sum of step slope pairings has an explicit lower bound with a loss controlled by the reciprocal node count. -/
theorem weighted_step_slope_sum_lower_bound (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (θ : OnePoint (ZMod p) → ℝ≥0) (hθ : ∀ v ∈ N, θ v ≤ 1) :
    (∑ v ∈ N, (θ v : ℝ)) * (2 * m + 1 - (N.card : ℝ)⁻¹) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) - (1 - 2 * (N.card : ℝ)⁻¹) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) ≤
      ∑ v ∈ N, CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (θ v • projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v) (normalizedStepFourierKernel S n N U m E₁ E₂) - (normalizedStepFourierKernel S n N U m E₁ E₂).degreeDefect := open CompletedFamilyFiltration FractionalStepPairings in by
  have hq : (N.card : ℝ) ≠ 0 := by
    norm_cast
    omega
  simp only [normalizedStepFourierKernel, completed_filtration_pairing_smul, NNReal.coe_inv, NNReal.coe_natCast, ← mul_sum]
  rw [CompletedFamilyFiltration.degreeDefect, extended_filtration_degree_smul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ← CompletedFamilyFiltration.degreeDefect, complex_step_kernel_defect_eq_sum, complex_step_kernel_norm_sq S hW hU hUI hm hk hE]
  push_cast
  let z v := projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U))
    (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v
  let K := primePointComplexFourierKernel N z
  have hs := sum_le_sum fun v (hv : v ∈ N) ↦ by
    have hb := step_kernel_slope_pairing_at_point S hW hU hUI hm hk hE v
    have ht : (θ v : ℝ) ≤ 1 := mod_cast hθ v hv
    have hc := slope_pairing_has_pairing_properties K (primePointEmbedding p v) 0 (z v) (θ v) ⟨(θ v).2, ht⟩
    simp [completed_filtration_pairing_zero,
      ConeCalculus.geodesic_interpolate_zero_left _ (hθ v hv)] at hc
    exact (add_le_add_left (mul_le_mul_of_nonpos_left hb (sub_nonpos.mpr ht))
      (asymptoticJetPairing (primePointEmbedding p v) (z v) K)).trans (by simpa [sub_mul, z, K] using hc)
  dsimp only [z, K] at hs
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib,
    sum_const, nsmul_eq_mul, mul_one] at hs
  linear_combination (norm := field_simp) (N.card : ℝ)⁻¹ * hs
  ring_nf
  rfl

open Finset Function Nat in
/-- The Fourier profile assembly paired with a split step is bounded by the corresponding aggregate slope pairing under the normalized gap and independence conditions. -/
theorem fourier_profile_pairing_le_kernel_slope (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v))
    (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v)) (hac : ∀ v i, ∀ μ ∈ openDigitInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (ω : OnePoint (ZMod p) → ℝ≥0) (hω : ∀ v ∈ N, ∀ μ ∈ U, a v m μ - c v m μ = ω v * μ.toNNReal)
    (hg : ∀ μ ∈ U, 0 < scaledDiagonalScore N (a - c) m μ) {Δ} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Indep (commonRefinement E₁ E₂) Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedOverVariable Z (y v)) s :
    conePairing (projectiveDigitPair S n (upperFourierDigitProfile N a c) (lowerFourierDigitProfile N a c) E₁ E₂ s)
             (projectiveDigitPair S n (upperSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      CompletedFamilyFiltration.divisorDegree (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) (fun v ↦ projectiveDigitPair S n (a (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v))
        (c (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) E₁ E₂ (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂
          y (invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) (normalizedStepFourierKernel S n N U m E₁ E₂) := open CompletedFamilyFiltration FractionalStepPairings in by
  classical
  simp only [divisorDegree, sum_map, ProjectiveDigit.invFun_prime_field_point_apply]
  let w := restrictedIdentityWeight U
  let k := digitWeightPairing p w w
  let T (f : ℕ → _) i := digitWeightPairing p (restrictToDigitInterval p (f i)) w
  let F f := ∑ i ∈ range m, T f i
  let d := (N.card : ℝ)⁻¹
  let P f g := projectiveDigitPair S n f g E₁ E₂
  let K := normalizedStepFourierKernel S n N U m E₁ E₂
  let e := primePointEmbedding (K := PrimeFieldClosure p) p
  let J v x := asymptoticJetPairing (e v) x K
  let t v := min (ω v) 1
  let u := buildLocalModel (m + 1) w
  let l := buildLocalModel m w
  have su := step_succ_set_weight_cutoff_coeff (U := U) m
  have sl := step_set_weight_cutoff_coeff (U := U) m
  have bu := bounded_decreasing_of_cutoff_coeffs hU hUI hm 1 le_rfl su
  have bl := bounded_decreasing_of_cutoff_coeffs hU hUI hm 0 zero_le sl
  have hlu i μ (_ : μ ∈ openDigitInterval p) := cutoff_profile_le_of_coeff_le sl su le_rfl zero_le i μ
  have mean := mean_step_pairing_le_kernel_pairing S hW hU hUI hm hk hE
  have hq : (N.card : ℝ) ≠ 0 := by
    norm_cast
    omega
  have cut f (q : ℝ≥0) {g} (h : _) : limitTowerPairing p n f g = F f + q * T f m :=
    profile_pairing_fractional_cutoff_eq hUI hm f q h
  have hs := sum_le_sum fun v (hv : v ∈ N) ↦ show J v (t v • P u l v) +
      F (a v) + F (c v) - 2 * m * t v * k +
      d * (T (a v) m - t v * k) + (1 - d) * T (c v) m ≤ J v (P (a v) (c v) v ⊞₂ y v) from by
    obtain ⟨ha', hc', hca, has, hcs⟩ := extract_step_from_profile_pair hU hUI hm (ha v) (hc v) (hac v) (hω v hv)
    set a' := a v - t v • u
    set c' := c v - t v • l
    have ht : t v ≤ 1 := min_le_right _ _
    have hx := projective_digit_pair_add S (bounded_decreasing_scaled_set_step hU hUI hm ht) ha'
      (bounded_decreasing_scaled_set_step hU hUI hm.le ht) hc' hE v
    rw [has, hcs, projective_assembly_scale_both S bu bl (t v) hE] at hx
    have hy0 : 0 ≤ conePairing (constantLift _ (y v)) K := by
      have h := mean (y v)
      rwa [sum_eq_zero (fun j _ ↦ ?_), mul_zero] at h
      have hfix := projective_assembly_replication_and_fix S bu bl hE j
      rw [cone_pairing_comm]
      exact pairing_eq_zero_of_indep integerNodeProjectiveConv hfix.1 hfix.2 (hy v hv)
    have peel {f g j} (bg : IsBoundedDecreasingDigitProfile n g)
        (hfg : t v • buildLocalModel j w + g = f) i :
        T f i = T g i + ↑(if i < j then t v else 0) * k := by
      obtain ⟨B, hB⟩ := bg.2.1
      exact pairing_restrict_of_set_weight_add hU hUI (bg.1 i) ⟨B, hB i⟩ _ $ by
        rw [← hfg]
        split_ifs <;> simp [buildLocalModel, w, *]
    have peelSum {f g j} (bg : IsBoundedDecreasingDigitProfile n g)
        (hfg : t v • buildLocalModel j w + g = f) (hj : m ≤ j) :
        F f = F g + m * (t v * k) := by
      unfold F
      rw [sum_congr rfl (fun i hi ↦ (peel bg hfg i).trans (by rw [ite_eq_left ((mem_range.mp hi).trans_le hj)])),
        sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    have hmean := mean (P a' c' v)
    rw [← add_sum_erase _ _ hv,
      pairing_projective_digit_pair_same S ha' bu hc' bl hca hlu hE v,
      sum_congr rfl (fun j hj ↦ pairing_projective_digit_pair_cross S ha' bu hc' bl hca hlu hE
        (ne_of_mem_erase hj).symm),
      sum_const, nsmul_eq_mul, card_erase_of_mem hv,
      cast_sub (by omega), cast_one] at hmean
    simp [cut _ 1 su, cut _ 0 sl] at hmean
    simp [peelSum ha' has (le_succ _), peelSum hc' hcs le_rfl,
      peel (g := a') ha' has m, peel (g := c') hc' hcs m]
    have h1 := slope_pairing_add_le_box K (e v) (P (a v) (c v) v) (y v)
    have h2 := slope_pairing_add_le_box K (e v) (t v • P u l v) (P a' c' v)
    rw [← hx] at h2
    dsimp only [J, P, K, d] at hmean h1 h2 hy0 ⊢
    linear_combination (norm := field_simp) hmean + h1 + h2 + hy0
    ring_nf
    rfl
  have hi := inv_projective_card_le_one hk
  have us := upper_split_profile_cutoff_coeff (U := U) m (↑N.card)⁻¹
  have ls := lower_split_profile_cutoff_coeff (U := U) m (↑N.card)⁻¹
  rw [pairing_projective_digit_pair_same S (upper_fourier_profile_bounded_decreasing hW ha hc hac)
    (bounded_decreasing_of_cutoff_coeffs hU hUI hm _ tsub_le_self us)
    (lower_fourier_profile_bounded_decreasing hW ha hc hac)
    (bounded_decreasing_of_cutoff_coeffs hU hUI hm _ hi ls)
    (fun i μ hμ ↦ (fourier_profiles_interleave hW ha hc hac i μ hμ).1)
    (fun i μ _ ↦ cutoff_profile_le_of_coeff_le ls us le_rfl (inv_card_le_complement_of_three_le hk) i μ)
    hE s, cut _ _ us, cut _ _ ls, NNReal.coe_sub hi]
  push_cast
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul] at hs
  have bands := fourier_profiles_pairing_add_eq_sum (N := N) hW hU hUI ha hc hac
  have hf := sum_congr (s₁ := range m) rfl fun i _ ↦ bands i
  rw [sum_comm] at hf
  have hm' := bands m
  simp only [sum_add_distrib] at hf hm'
  linear_combination hs + hf + (1 / 2) * hm' +
    (1 / 2 - d) * fourier_gap_pairing_eq_clipped_sum hU hUI ha hc hac ω hω hg +
    weighted_step_slope_sum_lower_bound S hW hU hUI hm hk hE t (fun _ _ ↦ min_le_right _ _)

end ShuktaAnalysis.Cone
end
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone.ProfileStepRemoval
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} {a c : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

omit [W.IsDense] in
theorem set_digit_weight_le_prime (hW : HasExplicitDigitIntervalCriteria) {U} (hUI : U ⊆ openDigitInterval p) μ : restrictedIdentityWeight U μ ≤ p := by
  by_cases hμ : μ ∈ U
  · have h := hUI hμ
    rw [hW.1 p] at h
    simp only [restrictedIdentityWeight, Set.indicator_of_mem hμ]
    rw [Real.toNNReal_le_iff_le_coe]
    simpa using h.2.le
  · simp [restrictedIdentityWeight, Set.indicator_of_notMem hμ]

omit [W.IsDense] in
theorem set_step_profile_of_digit_criteria (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {j}
    (hj : j ≤ n) : IsBoundedDecreasingDigitProfile n (buildLocalModel j (restrictedIdentityWeight U)) := by
  refine ⟨fun i ↦ ?_, ⟨p, fun i μ ↦ ?_⟩, fun i μ ↦ ?_, fun i hi ↦ ?_⟩
  · unfold buildLocalModel; split_ifs
    · exact measurable_real_toNNReal.indicator hU
    · exact measurable_const
  · unfold buildLocalModel; split_ifs
    · exact set_digit_weight_le_prime hW hUI μ
    · exact zero_le
  · unfold buildLocalModel; split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le | omega
  · unfold buildLocalModel; rw [if_neg (by omega)]

omit [W.IsDense] in
theorem upper_profile_sub_succ_step_decreasing (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ} (hm : m < n)
    (ha : IsBoundedDecreasingDigitProfile n a) (hac : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hScaledDigitWeightLeGap : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    IsBoundedDecreasingDigitProfile n (fun i μ ↦ a i μ - θ * buildLocalModel (m + 1) (restrictedIdentityWeight U) i μ) := by
  have hb := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m + 1) (by omega)
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun i ↦ (ha.1 i).sub (measurable_const.mul (hb.1 i)), ⟨B, fun i μ ↦ tsub_le_self.trans (hB i μ)⟩,
    fun i μ ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [buildLocalModel]
    by_cases hμ : μ ∈ U
    · have hg : restrictedIdentityWeight U μ = μ.toNNReal := Set.indicator_of_mem hμ _
      by_cases h1 : i + 1 < m + 1
      · rw [if_pos h1, if_pos (by omega : i < m + 1)]
        exact tsub_le_tsub_right (ha.2.2.1 i μ) _
      · by_cases h2 : i < m + 1
        · have hIntegralImaginaryPart : i = m := by omega
          subst hIntegralImaginaryPart
          rw [if_neg h1, if_pos h2,   Pi.zero_apply, mul_zero, tsub_zero, hg]
          exact (hac i μ (hUI hμ)).2.trans
            (le_tsub_of_add_le_left   ((le_tsub_iff_right (hac i μ (hUI hμ)).1).mp (hScaledDigitWeightLeGap μ hμ)))
        · rw [if_neg h1, if_neg h2]
          simp only [Pi.zero_apply, mul_zero, tsub_zero]
          exact ha.2.2.1 i μ
    · have hg : restrictedIdentityWeight U μ = 0 := Set.indicator_of_notMem hμ _
      split_ifs <;> simp only [hg, Pi.zero_apply, mul_zero, tsub_zero] <;> exact ha.2.2.1 i μ
  · funext μ
    simp [ha.2.2.2 i hi]

omit [W.IsDense] in
theorem lower_profile_sub_step_decreasing (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ} (hm : m < n)
    (hc : IsBoundedDecreasingDigitProfile n c) (hac : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hScaledDigitWeightLeGap : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    IsBoundedDecreasingDigitProfile n (fun i μ ↦ c i μ - θ * buildLocalModel m (restrictedIdentityWeight U) i μ) := by
  have hb := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m) (by omega)
  obtain ⟨B, hB⟩ := hc.2.1
  refine ⟨fun i ↦ (hc.1 i).sub (measurable_const.mul (hb.1 i)), ⟨B, fun i μ ↦ tsub_le_self.trans (hB i μ)⟩,
    fun i μ ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [buildLocalModel]
    by_cases hμ : μ ∈ U
    · have hg : restrictedIdentityWeight U μ = μ.toNNReal := Set.indicator_of_mem hμ _
      by_cases h1 : i + 1 < m
      · rw [if_pos h1, if_pos (by omega : i < m)]
        exact tsub_le_tsub_right (hc.2.2.1 i μ) _
      · by_cases h2 : i < m
        · have hIntegralImaginaryPart : i + 1 = m := by omega
          rw [if_neg h1, if_pos h2, Pi.zero_apply, mul_zero, tsub_zero, hg]
          have h3 := (hac m μ (hUI hμ)).1
          have h4 := (hac i μ (hUI hμ)).2
          rw [hIntegralImaginaryPart] at h4
          have h5 :=
            le_tsub_of_add_le_left ((le_tsub_iff_right h3).mp (hScaledDigitWeightLeGap μ hμ))
          rw [hIntegralImaginaryPart]
          exact h5.trans (tsub_le_tsub_right h4 _)
        · rw [if_neg h1, if_neg h2]
          simp only [Pi.zero_apply, mul_zero, tsub_zero]
          exact hc.2.2.1 i μ
    · have hg : restrictedIdentityWeight U μ = 0 := Set.indicator_of_notMem hμ _
      split_ifs <;> simp only [hg, Pi.zero_apply, mul_zero, tsub_zero] <;> exact hc.2.2.1 i μ
  · funext μ
    simp [hc.2.2.2 i hi]

open Set in
omit [W.IsDense] in
theorem restrict_scaled_set_weight_eq_self {U} (hUI : U ⊆ openDigitInterval p) (t : ℝ≥0) : restrictToDigitInterval p (t • restrictedIdentityWeight U) = t • restrictedIdentityWeight U := by
  funext μ
  by_cases hμ : μ ∈ openDigitInterval p
  · simp [restrictToDigitInterval, indicator_of_mem hμ]
  · have hμU := fun h ↦ hμ (hUI h)
    simp [restrictToDigitInterval, indicator_of_notMem hμ, restrictedIdentityWeight, indicator_of_notMem hμU]

omit [W.IsDense] in
/-- The squared distance between scaled set weights on the digit interval is the squared coefficient difference times the original self-pairing. -/
theorem restricted_scaled_set_dist_sq {U} (hUI : U ⊆ openDigitInterval p) (t t' : ℝ≥0) :
    digitWeightDistSq p (restrictToDigitInterval p (t • restrictedIdentityWeight U)) (restrictToDigitInterval p (t' • restrictedIdentityWeight U)) = ((t : ℝ) - t') ^ 2 * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := by
  rw [restrict_scaled_set_weight_eq_self hUI, restrict_scaled_set_weight_eq_self hUI]
  unfold digitWeightDistSq digitWeightPairing
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

omit [W.IsDense] in
theorem upper_split_dist_sq_succ_step {U} (hUI : U ⊆ openDigitInterval p) {m} (hm : m < n) {ε} (hε : ε ≤ 1) :
    submoduleDimensionGap p n (upperSplitDigitProfile U m ε) (buildLocalModel (m + 1) (restrictedIdentityWeight U)) = (ε : ℝ) ^ 2 * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := by
  unfold submoduleDimensionGap
  rw [Finset.sum_eq_single m]
  · have h1 : upperSplitDigitProfile U m ε m = (1 - ε) • restrictedIdentityWeight U := by simp [upperSplitDigitProfile]
    have h2 : buildLocalModel (m + 1) (restrictedIdentityWeight U) m = (1 : ℝ≥0) •  restrictedIdentityWeight U := by simp [buildLocalModel]
    rw [h1, h2, restricted_scaled_set_dist_sq hUI, NNReal.coe_sub hε]
    push_cast
    ring
  · intro i _ hi
    have h : upperSplitDigitProfile U m ε i = buildLocalModel (m + 1) (restrictedIdentityWeight U) i := by
      simp only [upperSplitDigitProfile, buildLocalModel]
      split_ifs <;> first | rfl | omega
    rw [h]
    unfold digitWeightDistSq
    simp
  · intro h
    exact absurd (Finset.mem_range.mpr hm) h

omit [W.IsDense] in
theorem lower_split_dist_sq_step {U} (hUI : U ⊆ openDigitInterval p) {m} (hm : m < n) ε :
    submoduleDimensionGap p n (lowerSplitDigitProfile U m ε) (buildLocalModel m (restrictedIdentityWeight U)) = (ε : ℝ) ^ 2 * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := by
  unfold submoduleDimensionGap
  rw [Finset.sum_eq_single m]
  · have h1 : lowerSplitDigitProfile U m ε m = ε • restrictedIdentityWeight U := by simp [lowerSplitDigitProfile]
    have h2 : buildLocalModel m (restrictedIdentityWeight U) m = (0 : ℝ≥0) •  restrictedIdentityWeight U := by simp [buildLocalModel]
    rw [h1, h2, restricted_scaled_set_dist_sq hUI]
    push_cast
    ring
  · intro i _ hi
    have h : lowerSplitDigitProfile U m ε i = buildLocalModel m (restrictedIdentityWeight U) i := by
      simp only [lowerSplitDigitProfile, buildLocalModel]
      split_ifs <;> first | rfl | omega
    rw [h]
    unfold digitWeightDistSq
    simp
  · intro h
    exact absurd (Finset.mem_range.mpr hm) h

omit [W.IsDense] in
theorem upper_split_profile_decreasing_of_mem (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m}
    (hm : m < n) ε : IsBoundedDecreasingDigitProfile n (upperSplitDigitProfile U m ε) := by
  have hg := measurable_real_toNNReal.indicator hU
  have hle : ∀ μ, (1 - ε) * restrictedIdentityWeight U μ ≤ restrictedIdentityWeight U μ := fun μ ↦
    (mul_le_mul_of_nonneg_right tsub_le_self zero_le).trans_eq (one_mul _)
  refine ⟨fun i ↦ ?_, ⟨p, fun i μ ↦ ?_⟩, fun i μ ↦ ?_, fun i hi ↦ ?_⟩
  · unfold upperSplitDigitProfile; split_ifs
    · exact hg
    · exact hg.const_smul _
    · exact measurable_const
  · unfold upperSplitDigitProfile; split_ifs
    · exact set_digit_weight_le_prime hW hUI μ
    · exact (hle μ).trans (set_digit_weight_le_prime hW hUI μ)
    · exact zero_le
  · unfold upperSplitDigitProfile
    split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first | exact le_rfl | exact zero_le | exact hle μ | omega
  · unfold upperSplitDigitProfile; rw [if_neg (by omega), if_neg (by omega)]

omit [W.IsDense] in
theorem lower_split_profile_decreasing_of_bound (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m}
    (hm : m < n) {ε} (hε : ε ≤ 1) : IsBoundedDecreasingDigitProfile n (lowerSplitDigitProfile U m ε) := by
  have hg := measurable_real_toNNReal.indicator hU
  have hle : ∀ μ, ε * restrictedIdentityWeight U μ ≤ restrictedIdentityWeight U μ := fun μ ↦
    (mul_le_mul_of_nonneg_right hε zero_le).trans_eq (one_mul _)
  refine ⟨fun i ↦ ?_, ⟨p, fun i μ ↦ ?_⟩, fun i μ ↦ ?_, fun i hi ↦ ?_⟩
  · unfold lowerSplitDigitProfile; split_ifs
    · exact hg
    · exact hg.const_smul _
    · exact measurable_const
  · unfold lowerSplitDigitProfile; split_ifs
    · exact set_digit_weight_le_prime hW hUI μ
    · exact (hle μ).trans (set_digit_weight_le_prime hW hUI μ)
    · exact zero_le
  · unfold lowerSplitDigitProfile
    split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first | exact le_rfl | exact zero_le | exact hle μ | omega
  · unfold lowerSplitDigitProfile; rw [if_neg (by omega), if_neg (by omega)]

omit [W.IsDense] in
theorem restrict_is_digit_weight_of_criteria (hW : HasExplicitDigitIntervalCriteria) {f : ℝ → ℝ≥0} (hf : Measurable f) {B : ℝ≥0} (hB : ∀ μ, f μ ≤ B) :
    IsDigitWeight p (restrictToDigitInterval p f) := by
  have hDigitIntervalMeasurable : MeasurableSet (openDigitInterval p) := by rw [hW.1 p]; exact measurableSet_Ioo
  refine ⟨hf.indicator hDigitIntervalMeasurable, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ openDigitInterval p
  · simp only [restrictToDigitInterval, Set.indicator_of_mem hμ]; exact hB μ
  · simp only [restrictToDigitInterval, Set.indicator_of_notMem hμ]; exact zero_le

omit [W.IsDense] in
theorem digit_pairing_right_scale_eq f g (t : ℝ≥0) : digitWeightPairing p f (t • g) = t * digitWeightPairing p f g := by
  unfold digitWeightPairing
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

omit [W.IsDense] in
theorem digit_pairing_right_zero_eq f : digitWeightPairing p f 0 = 0 := by
  unfold digitWeightPairing; simp

omit [W.IsDense] in
theorem restrict_digit_interval_zero : restrictToDigitInterval p 0 = 0 := by
  funext μ; simp [restrictToDigitInterval]

omit [W.IsDense] in
theorem digit_weight_pairing_symm f g : digitWeightPairing p f g = digitWeightPairing p g f := by
  unfold digitWeightPairing; congr 1; funext μ; ring

open Set in
omit [W.IsDense] in
/-- Removing scaled cutoff weights shifts the digit pairing by an explicit self-pairing correction before the cutoff. -/
theorem digit_pairing_eq_after_step_removal (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ} (hm : m < n)
    (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hac : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hScaledDigitWeightLeGap : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) i :
    digitWeightPairing p (restrictToDigitInterval p ((fun μ ↦ a i μ - θ * buildLocalModel (m + 1) (restrictedIdentityWeight U) i μ) + fun μ ↦ c i μ - θ * buildLocalModel m (restrictedIdentityWeight U) i μ))
            (restrictToDigitInterval p (buildLocalModel m (restrictedIdentityWeight U) i)) +
      digitWeightPairing p (restrictToDigitInterval p ((fun μ ↦ a i μ - θ * buildLocalModel (m + 1) (restrictedIdentityWeight U) i μ) ⊓ fun μ ↦ c i μ - θ * buildLocalModel m (restrictedIdentityWeight U) i μ))
        (restrictToDigitInterval p (buildLocalModel (m + 1) (restrictedIdentityWeight U) i - buildLocalModel m (restrictedIdentityWeight U) i)) =
      digitWeightPairing p (restrictToDigitInterval p (a i)) (restrictToDigitInterval p (buildLocalModel m (restrictedIdentityWeight U) i)) + digitWeightPairing p (restrictToDigitInterval p (c i)) (restrictToDigitInterval p (buildLocalModel (m + 1) (restrictedIdentityWeight U) i)) -
        (if i < m then 2 * θ * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) else 0) := by
  classical
  have hcg : restrictToDigitInterval p (restrictedIdentityWeight U) = restrictedIdentityWeight U := by simpa using restrict_scaled_set_weight_eq_self hUI (1 : ℝ≥0)
  have hg0 : ∀ μ, μ ∉ U → restrictedIdentityWeight U μ = 0 := fun μ h ↦ indicator_of_notMem h _
  have hgU : ∀ μ, μ ∈ U → restrictedIdentityWeight U μ = μ.toNNReal := fun μ h ↦ indicator_of_mem h _
  have hanti : ∀ μ, Antitone fun k ↦ a k μ := fun μ ↦ antitone_nat_of_succ_le fun k ↦ ha.2.2.1 k μ
  have hSetIndicatorIsDigitWeight : IsDigitWeight p (restrictedIdentityWeight U) := ⟨measurable_real_toNNReal.indicator hU, ⟨p, by rintro _ ⟨μ, -, rfl⟩; exact set_digit_weight_le_prime hW hUI μ⟩⟩
  obtain ⟨profileUpperBound, hCellCircuitBounds⟩ := ha.2.1
  obtain ⟨localUpperBound, hBc⟩ := hc.2.1
  rcases lt_trichotomy i m with h | h | h
  · have he : buildLocalModel m (restrictedIdentityWeight U) i = restrictedIdentityWeight U := by simp [buildLocalModel, h]
    have hb : buildLocalModel (m + 1) (restrictedIdentityWeight U) i = restrictedIdentityWeight U := by simp [buildLocalModel, show i < m + 1 by omega]
    rw [he, hb, tsub_self, restrict_digit_interval_zero, digit_pairing_right_zero_eq,             add_zero, if_pos h, hcg]
    rw [digit_weight_pairing_symm _ (restrictedIdentityWeight U), digit_weight_pairing_symm _ (restrictedIdentityWeight U),    digit_weight_pairing_symm _ (restrictedIdentityWeight U)]
    have hsum : restrictToDigitInterval p (a i) + restrictToDigitInterval p (c i) =
        restrictToDigitInterval p ((fun μ ↦ a i μ - θ * restrictedIdentityWeight U μ) + fun μ ↦ c i μ - θ * restrictedIdentityWeight U μ) + (2 * θ) • restrictedIdentityWeight U := by
      funext μ
      by_cases hμ : μ ∈ openDigitInterval p
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, restrictToDigitInterval, indicator_of_mem hμ]
        have h1 : θ * restrictedIdentityWeight U μ ≤ a i μ := by
          by_cases hμU : μ ∈ U
          · rw [hgU μ hμU]; exact (hScaledDigitWeightLeGap μ hμU).trans  (tsub_le_self.trans (hanti μ (by omega)))
          · rw [hg0 μ hμU, mul_zero]; exact zero_le
        have h2 : θ * restrictedIdentityWeight U μ ≤ c i μ := by
          by_cases hμU : μ ∈ U
          · rw [hgU μ hμU]
            exact (hScaledDigitWeightLeGap μ hμU).trans (tsub_le_self.trans ((hanti μ (by omega : i + 1 ≤ m)).trans (hac i μ hμ).2))
          · rw [hg0 μ hμU, mul_zero]; exact zero_le
        rw [two_mul, add_mul, add_add_add_comm, tsub_add_cancel_of_le h1, tsub_add_cancel_of_le h2]
      · have hμU := fun h' ↦ hμ (hUI h')
        simp [restrictToDigitInterval, indicator_of_notMem hμ, hg0 μ hμU]
    have hca : IsDigitWeight p (restrictToDigitInterval p (a i)) := restrict_is_digit_weight_of_criteria hW (ha.1 i) (hCellCircuitBounds i)
    have hcc : IsDigitWeight p (restrictToDigitInterval p (c i)) := restrict_is_digit_weight_of_criteria hW (hc.1 i) (hBc i)
    have hX : IsDigitWeight p (restrictToDigitInterval p ((fun μ ↦ a i μ - θ * restrictedIdentityWeight U μ) + fun μ ↦ c i μ - θ * restrictedIdentityWeight U μ)) :=
      restrict_is_digit_weight_of_criteria hW (((ha.1 i).sub (measurable_const.mul    hSetIndicatorIsDigitWeight.1)).add ((hc.1 i).sub (measurable_const.mul hSetIndicatorIsDigitWeight.1)))
        (B := profileUpperBound + localUpperBound) fun μ ↦ add_le_add (tsub_le_self.trans (hCellCircuitBounds i μ)) (tsub_le_self.trans (hBc i μ))
    have e1 := digit_weight_pairing_add_right hca hcc hSetIndicatorIsDigitWeight
    rw [hsum, digit_weight_pairing_add_right hX (hSetIndicatorIsDigitWeight.smul _) hSetIndicatorIsDigitWeight, digit_pairing_right_scale_eq] at e1
    push_cast at e1
    linarith
  · subst h
    have he : buildLocalModel i (restrictedIdentityWeight U) i = 0 := by simp [buildLocalModel]
    have hb : buildLocalModel (i + 1) (restrictedIdentityWeight U) i = restrictedIdentityWeight U := by simp [buildLocalModel]
    rw [he, hb, tsub_zero, restrict_digit_interval_zero, digit_pairing_right_zero_eq, digit_pairing_right_zero_eq, zero_add, zero_add, if_neg (lt_irrefl i),
      sub_zero, hcg]
    congr 1
    funext μ
    by_cases hμ : μ ∈ openDigitInterval p
    · simp only [Pi.inf_apply, Pi.zero_apply, mul_zero, tsub_zero, restrictToDigitInterval, indicator_of_mem hμ]
      apply min_eq_right
      by_cases hμU : μ ∈ U
      · rw [hgU μ hμU]
        exact le_tsub_of_add_le_left ((le_tsub_iff_right (hac i μ hμ).1).mp (hScaledDigitWeightLeGap μ hμU))
      · rw [hg0 μ hμU, mul_zero, tsub_zero]; exact (hac i μ hμ).1
    · simp [restrictToDigitInterval, indicator_of_notMem hμ]
  · have he : buildLocalModel m (restrictedIdentityWeight U) i = 0 := by simp [buildLocalModel, show ¬ i < m by omega]
    have hb : buildLocalModel (m + 1) (restrictedIdentityWeight U) i = 0 := by simp [buildLocalModel, show ¬ i < m + 1 by omega]
    rw [he, hb, if_neg (by omega)]
    simp [restrict_digit_interval_zero, digit_pairing_right_zero_eq]

open Matrix Fin in
omit [W.IsDense] in
theorem IsProjectiveAdaptedBasis.joint_uniform_of_independent_vectors {v : OnePoint (ZMod p)} {L L' : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') : IsLocallyUniform (commonRefinement L L') := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  refine IsLocallyUniform.uniform_of_same_fibers hE fun ω ω' ↦ ?_
  constructor
  · intro h
    simp only [commonRefinement, Prod.mk.injEq] at h ⊢
    simp [windowLogLinearForm, sum_univ_two, h.1, h.2]
  · intro h
    simp only [commonRefinement, windowLogLinearForm, sum_univ_two, Prod.mk.injEq, cons_val_zero, cons_val_one] at h ⊢
    have hx : g.mulVec ![E₁ ω, E₂ ω] = g.mulVec ![E₁ ω', E₂ ω'] := by
      ext i
      fin_cases i <;> simp [mulVec, dotProduct, sum_univ_two, h.1, h.2]
    have h2 := congrArg (fun x ↦ g⁻¹.mulVec x) hx
    simp only [mulVec_mulVec, nonsing_inv_mul g hg, one_mulVec] at h2
    exact ⟨by simpa using congrFun h2 0, by simpa using congrFun h2 1⟩

open Finset in
/-- Outside the kernel's node set, the slope pairing against a scaled test bounds the corresponding scaled squared norm of the normalized step kernel. -/
theorem step_norm_sq_mul_le_off_point_slope (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {v} (statusFlagWeight : v ∉ N) (θ : ℝ≥0) (hθ : θ ≤ 1) :
    θ * radialNorm (normalizedStepFourierKernel S n N U m E₁ E₂) ^ 2 ≤
      CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v)
        (θ • projectiveDigitPair S n (upperSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v)
        (normalizedStepFourierKernel S n N U m E₁ E₂) := by
  classical
  rcases eq_or_ne θ 0 with rfl | hParameterPositive
  · simp [CompletedFamilyFiltration.completed_filtration_pairing_zero]
  set u := projectiveDigitPair S n (upperSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v with splitTestAssemblyDef
  set Φ' : OnePoint (PrimeFieldClosure p) → W.M.F := fun w ↦ projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂
    (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) w) with hLineLimitFormula
  set H := complexPlaceFourierKernel p (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) Φ' with comparisonObjectDef
  have hξ : normalizedStepFourierKernel S n N U m E₁ E₂ = (N.card : ℝ≥0)⁻¹ • H := rfl
  have hIndexPos : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  have h2 : 2 ≤ (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)).card := by rw [card_map]; omega
  have hs : primePointEmbedding (K := PrimeFieldClosure p) p v ∉ N.map (primePointEmbedding (K := PrimeFieldClosure p) p) := by
    rw [mem_map' ]; exact statusFlagWeight
  have hle : (N.card : ℝ) ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_div]
    exact le_div_self (by positivity) (by positivity) (by exact_mod_cast hθ)
  have hRatePos : ((N.map (primePointEmbedding (K := PrimeFieldClosure p) p)).card : ℝ) - 2 ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
    rw [card_map]; linarith
  have h0 := div_ne_zero hIndexPos hParameterPositive
  have hct := div_support_inner_le_off_point_pairing p (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) Φ' h2 hs ((N.card : ℝ≥0) / θ) hRatePos h0
    (normalizedStepFourierKernel S n N U m E₁ E₂)
  have hFiberCardOrComparison : projectiveConv p (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) Φ' (primePointEmbedding (K := PrimeFieldClosure p) p v) =
      (N.card : ℝ≥0) • u := real_kernel_step_eq_of_measurable_set S hW hU hUI hm hk hE v
  have e1 : ((N.card : ℝ≥0) / θ)⁻¹ • ((N.card : ℝ≥0) • u) = θ • u := by
    rw [smul_smul, inv_div, div_mul_cancel₀ _ hIndexPos]
  rw [hFiberCardOrComparison, e1] at hct
  refine le_trans (le_of_eq ?_) hct
  rw [hξ, cone_pairing_smul_right, cone_pairing_self, radial_norm_smul]
  have hDiagonalProductValLe : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have hRealSplitScaleFormula : (0 : ℝ) < θ := by exact_mod_cast pos_iff_ne_zero.mpr hParameterPositive
  push_cast
  field_simp
  ring

open Real in
/-- The distance between a split assembly and the unmodified step is bounded by twice the reciprocal node count times the set-weight norm. -/
theorem dist_split_assembly_le_step_error (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) v :
    dist (projectiveDigitPair S n (upperSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v)
        (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v) ≤
      2 * (N.card : ℝ)⁻¹ * √(digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U)) := by
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hb := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m) (by omega)
  have hDerivedFiniteness := upper_split_profile_decreasing_of_mem hW hU hUI hm (N.card : ℝ≥0)⁻¹
  have hAdmissibleLowerSplitProfile := lower_split_profile_decreasing_of_bound hW hU hUI hm hε
  have hl := (projective_pair_uniform_and_equivalent (p := p) hE v).1
  have h1 := IsLocallyUniform.joint_uniform_fst hl
  have h2 := IsLocallyUniform.snd hl
  have hEnergyOrPenaltyNonneg : 0 ≤ digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := integral_nonneg fun μ ↦ by positivity
  have hε0 : (0 : ℝ) ≤ ((N.card : ℝ≥0)⁻¹ : ℝ≥0) := NNReal.coe_nonneg _
  have key : ∀ {x y : W.M.F}, dist x y ^ 2 = (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) →
      dist x y ≤ (N.card : ℝ)⁻¹ * √(digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U)) := by
    intro x y h
    rw [← sqrt_sq dist_nonneg, h, sqrt_mul (sq_nonneg _), sqrt_sq hε0]
    push_cast
    exact le_rfl
  unfold projectiveDigitPair indexedStep
  refine (dist_box_le_sum_dist _ _ _ _).trans ?_
  have d1 := key (by rw [dist_sq_assemble_prime_power S hDerivedFiniteness hb h1, upper_split_dist_sq_succ_step hUI hm hε])
  have d2 := key (by rw [dist_sq_assemble_prime_power S hAdmissibleLowerSplitProfile he h2, lower_split_dist_sq_step hUI hm])
  linarith


open Set IsLocallyUniform in
theorem extract_step_from_profile_pair (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L')
    (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hac : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hθ : θ ≤ 1) (hScaledDigitWeightLeGap : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    assemblePrimePowerDigitFiltration S n a L ⊞₂ assemblePrimePowerDigitFiltration S n c L' =
      θ • projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v ⊞₂
        (assemblePrimePowerDigitFiltration S n (fun i μ ↦ a i μ - θ * buildLocalModel (m + 1) (restrictedIdentityWeight U) i μ) L ⊞₂
          assemblePrimePowerDigitFiltration S n (fun i μ ↦ c i μ - θ * buildLocalModel m (restrictedIdentityWeight U) i μ) L') := by
  classical
  have hJointUniform := IsProjectiveAdaptedBasis.joint_uniform_of_independent_vectors hE hF
  have hL := joint_uniform_fst hJointUniform
  have hL' := snd hJointUniform
  have hi := indep_generated_of_disjoint_supports hJointUniform
  have hb := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ openDigitInterval p, buildLocalModel m (restrictedIdentityWeight U) i μ ≤ buildLocalModel (m + 1) (restrictedIdentityWeight U) i μ ∧
      buildLocalModel (m + 1) (restrictedIdentityWeight U) (i + 1) μ ≤ buildLocalModel m (restrictedIdentityWeight U) i μ := by
    intro i μ _
    simp only [buildLocalModel]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have ha' := upper_profile_sub_succ_step_decreasing hW hU hUI hm ha hac hScaledDigitWeightLeGap
  have hc' := lower_profile_sub_step_decreasing hW hU hUI hm hc hac hScaledDigitWeightLeGap
  have hMappedStepMeasurable : ∀ {j : ℕ}, IsBoundedDecreasingDigitProfile n (buildLocalModel j (restrictedIdentityWeight U)) → IsBoundedDecreasingDigitProfile n (θ • buildLocalModel j (restrictedIdentityWeight U)) := by
    intro j h
    obtain ⟨B, hB⟩ := h.2.1
    refine ⟨fun i ↦ (h.1 i).const_smul θ, ⟨θ * B, fun i μ ↦ ?_⟩, fun i μ ↦ ?_, fun i hi ↦ ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
    · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (h.2.2.1 i μ) zero_le
    · rw [Pi.smul_apply, h.2.2.2 i hi, _root_.smul_zero]
  have hUpperReferenceProfile := hMappedStepMeasurable hb
  have hLowerReferenceProfile := hMappedStepMeasurable he
  have hanti : ∀ μ, Antitone fun k ↦ a k μ := fun μ ↦ antitone_nat_of_succ_le fun k ↦ ha.2.2.1 k μ
  have hA : assemblePrimePowerDigitFiltration S n a L = assemblePrimePowerDigitFiltration S n (θ • buildLocalModel (m + 1) (restrictedIdentityWeight U)) L ⊞₂
      assemblePrimePowerDigitFiltration S n (fun i μ ↦ a i μ - θ * buildLocalModel (m + 1) (restrictedIdentityWeight U) i μ) L := by
    rw [← assemble_prime_power_add S hUpperReferenceProfile ha' hL]
    refine congrFun (assemble_digit_filtration_congr_on S fun i μ hμ ↦ ?_) L
    show a i μ = θ * buildLocalModel (m + 1) (restrictedIdentityWeight U) i μ + (a i μ - θ * buildLocalModel (m + 1) (restrictedIdentityWeight U) i μ)
    rw [add_tsub_cancel_of_le]
    simp only [buildLocalModel]
    split_ifs with h
    · by_cases hμU : μ ∈ U
      · rw [show restrictedIdentityWeight U μ = μ.toNNReal from indicator_of_mem hμU _]
        exact (hScaledDigitWeightLeGap μ hμU).trans (tsub_le_self.trans (hanti μ (by omega : i ≤ m)))
      · rw [show restrictedIdentityWeight U μ = 0 from indicator_of_notMem hμU _, mul_zero]; exact zero_le
    · rw [Pi.zero_apply, mul_zero]; exact zero_le
  have hC : assemblePrimePowerDigitFiltration S n c L' = assemblePrimePowerDigitFiltration S n (θ • buildLocalModel m (restrictedIdentityWeight U)) L' ⊞₂
      assemblePrimePowerDigitFiltration S n (fun i μ ↦ c i μ - θ * buildLocalModel m (restrictedIdentityWeight U) i μ) L' := by
    rw [← assemble_prime_power_add S hLowerReferenceProfile hc' hL']
    refine congrFun (assemble_digit_filtration_congr_on S fun i μ hμ ↦ ?_) L'
    show c i μ = θ * buildLocalModel m (restrictedIdentityWeight U) i μ + (c i μ - θ * buildLocalModel m (restrictedIdentityWeight U) i μ)
    rw [add_tsub_cancel_of_le]
    simp only [buildLocalModel]
    split_ifs with h
    · by_cases hμU : μ ∈ U
      · rw [show restrictedIdentityWeight U μ = μ.toNNReal from indicator_of_mem hμU _]
        exact (hScaledDigitWeightLeGap μ hμU).trans (tsub_le_self.trans ((hanti μ (by omega : i + 1 ≤ m)).trans (hac i μ hμ).2))
      · rw [show restrictedIdentityWeight U μ = 0 from indicator_of_notMem hμU _, mul_zero]; exact zero_le
    · rw [Pi.zero_apply, mul_zero]; exact zero_le
  have fx := (S.small_bias_cone_is_flat hL).2 _ (prime_power_assembly_mem_cone S hUpperReferenceProfile (E := L))
  have fx' := (S.small_bias_cone_is_flat hL).2 _ (prime_power_assembly_mem_cone S ha' (E := L))
  have hFirstBasisFiltrationProperties := (S.small_bias_cone_is_flat hL).2 _ (prime_power_assembly_mem_cone S ha (E := L))
  have hLeftFiltrationGenerated := (S.small_bias_cone_is_flat hL').2 _ (prime_power_assembly_mem_cone S hLowerReferenceProfile (E := L'))
  have hFixedLeftBox := (S.small_bias_cone_is_flat hL').2 _ (prime_power_assembly_mem_cone S hc' (E := L'))
  rw [paired_assembly_eq_box_of_adapted_basis S hb he hint hE hF, smul_box_distrib, ← assemble_prime_power_smul S hb θ hL, ← assemble_prime_power_smul S he θ hL', hA, hC]
  rw [hA] at hFirstBasisFiltrationProperties
  exact (box_product_identities_of_indep hi fx.1 fx'.1 hFirstBasisFiltrationProperties.1 fx.2 fx'.2 hLeftFiltrationGenerated.2 hFixedLeftBox.2).2.2.symm

open Finset in
/-- The pairing of the step remainders with an off-point step is bounded below by crossed profile valuations less the cost of step removal. -/
theorem step_removed_pairing_lower_bound (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L')
    (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hac : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hθ : θ ≤ 1) (hScaledDigitWeightLeGap : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) {w} (hw : w ≠ v) :
    limitTowerPairing p n a (buildLocalModel m (restrictedIdentityWeight U)) + limitTowerPairing p n c (buildLocalModel (m + 1) (restrictedIdentityWeight U)) - 2 * θ * m * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) ≤
      conePairing (assemblePrimePowerDigitFiltration S n (fun i μ ↦ a i μ - θ * buildLocalModel (m + 1) (restrictedIdentityWeight U) i μ) L ⊞₂
               assemblePrimePowerDigitFiltration S n (fun i μ ↦ c i μ - θ * buildLocalModel m (restrictedIdentityWeight U) i μ) L')
        (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ w) := by
  classical
  have hb := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ openDigitInterval p, buildLocalModel m (restrictedIdentityWeight U) i μ ≤ buildLocalModel (m + 1) (restrictedIdentityWeight U) i μ ∧
      buildLocalModel (m + 1) (restrictedIdentityWeight U) (i + 1) μ ≤ buildLocalModel m (restrictedIdentityWeight U) i μ := by
    intro i μ _
    simp only [buildLocalModel]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have ha' := upper_profile_sub_succ_step_decreasing hW hU hUI hm ha hac hScaledDigitWeightLeGap
  have hc' := lower_profile_sub_step_decreasing hW hU hUI hm hc hac hScaledDigitWeightLeGap
  refine le_trans (le_of_eq ?_) (profile_overlap_le_adapted_pairing S ha' hc' hb he hint hE hF w)
  have hShiftNonnegative := sum_congr rfl fun i (_ : i ∈ range n) ↦ digit_pairing_eq_after_step_removal hW hU hUI hm ha hc hac hScaledDigitWeightLeGap i
  have hs : ∑ i ∈ range n, (if i < m then 2 * (θ : ℝ) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) else 0) =
      2 * θ * m * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := by
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    have : (range n).filter (fun i ↦ i < m) = range m := by
      ext i; simp only [mem_filter, mem_range]; omega
    rw [this, card_range]; ring
  rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, hs] at hShiftNonnegative
  unfold limitTowerPairing
  exact hShiftNonnegative.symm

end ShuktaAnalysis.Cone.ProfileStepRemoval
namespace ShuktaAnalysis.Cone.PartitionedFourierApproximation.ConstantProfileExtraction
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space
open ShuktaAnalysis.Cone.ProfileStepRemoval

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

/-- Subtracts a constant weight from each profile level below the specified cutoff using truncated subtraction. -/
def subConstantDigitStep (n : ℕ) (r : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ ↦ a i μ - buildLocalModel n (fun _ : ℝ ↦ r) i μ

theorem constant_step_bounded_decreasing (n : ℕ) (r : ℝ≥0) : IsBoundedDecreasingDigitProfile n (buildLocalModel n (fun _ : ℝ ↦ r)) := by
  refine ⟨fun i ↦ ?_, ⟨r, fun i μ ↦ ?_⟩, fun i μ ↦ ?_, fun i hi ↦ ?_⟩
  · unfold buildLocalModel; split_ifs
    · exact measurable_const
    · exact measurable_const
  · unfold buildLocalModel; split_ifs
    · exact le_rfl
    · exact zero_le
  · unfold buildLocalModel; split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le | omega
  · unfold buildLocalModel; rw [if_neg (by omega)]

theorem constant_step_apply_of_lt {r : ℝ≥0} {i : ℕ} (hi : i < n) (μ : ℝ) : buildLocalModel n (fun _ : ℝ ↦ r) i μ = r := by
  simp only [buildLocalModel, if_pos hi]

theorem sub_constant_step_bounded_decreasing (ha : IsBoundedDecreasingDigitProfile n a) (r : ℝ≥0) : IsBoundedDecreasingDigitProfile n (subConstantDigitStep n r a) := by
  have hβ := constant_step_bounded_decreasing n r
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun i ↦ (ha.1 i).sub (hβ.1 i), ⟨B, fun i μ ↦ tsub_le_self.trans (hB i μ)⟩, fun i μ ↦ ?_,
    fun i hi ↦ ?_⟩
  · unfold subConstantDigitStep
    by_cases h : i + 1 < n
    · rw [constant_step_apply_of_lt h, constant_step_apply_of_lt (by omega)]
      exact tsub_le_tsub_right (ha.2.2.1 i μ) r
    · rw [ha.2.2.2 (i + 1) (by omega), Pi.zero_apply, zero_tsub]
      exact zero_le
  · funext μ
    simp [subConstantDigitStep, ha.2.2.2 i hi]

/-- A constant below the terminal profile weight can be split off on the digit interval, leaving the truncated difference as the remainder. -/
theorem profile_eq_const_step_add_residual (ha : IsBoundedDecreasingDigitProfile n a) {r : ℝ≥0} (hra : ∀ μ ∈ openDigitInterval p, r ≤ a (n - 1) μ) (i : ℕ) :
    ∀ μ ∈ openDigitInterval p, a i μ = (buildLocalModel n (fun _ : ℝ ↦ r) + subConstantDigitStep n r a) i μ := by
  intro μ hμ
  have hanti : Antitone fun k ↦ a k μ := antitone_nat_of_succ_le fun k ↦ ha.2.2.1 k μ
  show a i μ = buildLocalModel n (fun _ : ℝ ↦ r) i μ + (a i μ - buildLocalModel n (fun _ : ℝ ↦ r) i μ)
  rw [add_tsub_cancel_of_le]
  by_cases h : i < n
  · rw [constant_step_apply_of_lt h]
    exact (hra μ hμ).trans (hanti (by omega : i ≤ n - 1))
  · simp only [buildLocalModel, if_neg h, Pi.zero_apply]
    exact zero_le

theorem set_weight_admissible_of_digit_criteria (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) :
    IsDigitWeight p (restrictedIdentityWeight U) :=
  ⟨measurable_real_toNNReal.indicator hU, ⟨p, by rintro _ ⟨μ, -, rfl⟩; exact set_digit_weight_le_prime hW hUI μ⟩⟩

theorem digit_pairing_restrict_add_left (hW : HasExplicitDigitIntervalCriteria) {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {B B' : ℝ≥0}
    (hfB : ∀ μ, f μ ≤ B) (hgB : ∀ μ, g μ ≤ B') {γ} (hγ : IsDigitWeight p γ) :
    digitWeightPairing p (restrictToDigitInterval p (f + g)) γ = digitWeightPairing p (restrictToDigitInterval p f) γ + digitWeightPairing p (restrictToDigitInterval p g) γ := by
  have h : restrictToDigitInterval p (f + g) = restrictToDigitInterval p f + restrictToDigitInterval p g := by
    funext μ
    by_cases hμ : μ ∈ openDigitInterval p
    · simp [restrictToDigitInterval, Set.indicator_of_mem hμ]
    · simp [restrictToDigitInterval, Set.indicator_of_notMem hμ]
  rw [h, digit_weight_pairing_symm (restrictToDigitInterval p f + restrictToDigitInterval p g) γ, digit_weight_pairing_add_right (restrict_is_digit_weight_of_criteria hW hf hfB) (restrict_is_digit_weight_of_criteria hW hg hgB) hγ,
    digit_weight_pairing_symm γ (restrictToDigitInterval p f), digit_weight_pairing_symm γ (restrictToDigitInterval p g)]

/-- The pairing of a profile sum with a cutoff step plus the lower terminal contribution equals the separate pairings at consecutive cutoffs. -/
theorem digit_pairing_add_succ_step_eq (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) (ha : IsBoundedDecreasingDigitProfile n a)
    (hc : IsBoundedDecreasingDigitProfile n c) m i :
    digitWeightPairing p (restrictToDigitInterval p ((a + c) i)) (restrictToDigitInterval p (buildLocalModel m (restrictedIdentityWeight U) i)) +
            (if i = m then digitWeightPairing p (restrictToDigitInterval p (c i)) (restrictedIdentityWeight U) else 0) =
      digitWeightPairing p (restrictToDigitInterval p (a i)) (restrictToDigitInterval p (buildLocalModel m (restrictedIdentityWeight U) i)) +
        digitWeightPairing p (restrictToDigitInterval p (c i)) (restrictToDigitInterval p (buildLocalModel (m + 1) (restrictedIdentityWeight U) i)) := by
  have hγ := set_weight_admissible_of_digit_criteria hW hU hUI
  have hcg : restrictToDigitInterval p (restrictedIdentityWeight U) = restrictedIdentityWeight U := by simpa using restrict_scaled_set_weight_eq_self hUI (1 : ℝ≥0)
  obtain ⟨profileUpperBound, hCellCircuitBounds⟩ := ha.2.1
  obtain ⟨localUpperBound, hBc⟩ := hc.2.1
  rcases lt_trichotomy i m with h | h | h
  · rw [show buildLocalModel m (restrictedIdentityWeight U) i = restrictedIdentityWeight U by simp [buildLocalModel, h],
      show buildLocalModel (m + 1) (restrictedIdentityWeight U) i = restrictedIdentityWeight U by simp [buildLocalModel, show i < m + 1 by omega], hcg, if_neg h.ne,
      add_zero, Pi.add_apply]
    exact digit_pairing_restrict_add_left hW (ha.1 i) (hc.1 i) (hCellCircuitBounds i) (hBc i) hγ
  · subst h
    rw [show buildLocalModel i (restrictedIdentityWeight U) i = 0 by simp [buildLocalModel], show buildLocalModel (i + 1) (restrictedIdentityWeight U) i = restrictedIdentityWeight U by simp [buildLocalModel],
      if_pos rfl, hcg, restrict_digit_interval_zero]
    simp only [digit_pairing_right_zero_eq, zero_add]
  · rw [show buildLocalModel m (restrictedIdentityWeight U) i = 0 by simp [buildLocalModel, show ¬ i < m by omega],
      show buildLocalModel (m + 1) (restrictedIdentityWeight U) i = 0 by simp [buildLocalModel, show ¬ i < m + 1 by omega], if_neg h.ne', restrict_digit_interval_zero]
    simp only [digit_pairing_right_zero_eq, add_zero]

open Finset in
/-- The valuation against consecutive steps splits into the combined profile valuation below the cutoff and one extra lower-profile digit pairing. -/
theorem profile_pairing_adjacent_steps_eq (hW : HasExplicitDigitIntervalCriteria) {U} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p)
    (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) {m} (hm : m < n) :
    limitTowerPairing p n (a + c) (buildLocalModel m (restrictedIdentityWeight U)) + digitWeightPairing p (restrictToDigitInterval p (c m)) (restrictedIdentityWeight U) =
      limitTowerPairing p n a (buildLocalModel m (restrictedIdentityWeight U)) + limitTowerPairing p n c (buildLocalModel (m + 1) (restrictedIdentityWeight U)) := by
  have h := sum_congr rfl fun i (_ : i ∈ range n) ↦ digit_pairing_add_succ_step_eq hW hU hUI ha hc m i
  simp only [sum_add_distrib] at h
  rw [sum_ite_eq' (range n) m, if_pos (mem_range.2 hm)] at h
  unfold limitTowerPairing
  exact h

open Set in
/-- Removing a constant from the upper profile splits the per-digit step pairing into the removed constant term and the residual overlap terms. -/
theorem digit_pairing_eq_after_const_split (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) (ha : IsBoundedDecreasingDigitProfile n a)
    (hc : IsBoundedDecreasingDigitProfile n c) {m : ℕ} (hm : m < n) {r : ℝ≥0} (hra : ∀ μ ∈ openDigitInterval p, r ≤ a (n - 1) μ)
    (hCardMulLoEq : ∀ μ ∈ U, c m μ + r ≤ a m μ) (i : ℕ) :
    digitWeightPairing p (restrictToDigitInterval p ((a + c) i)) (restrictToDigitInterval p (buildLocalModel m (restrictedIdentityWeight U) i)) +
            (if i = m then digitWeightPairing p (restrictToDigitInterval p (c i)) (restrictedIdentityWeight U) else 0) =
      (if i < m then digitWeightPairing p (restrictToDigitInterval p (fun _ : ℝ ↦ r)) (restrictedIdentityWeight U) else 0) +
        (digitWeightPairing p (restrictToDigitInterval p ((subConstantDigitStep n r a + c) i)) (restrictToDigitInterval p (buildLocalModel m (restrictedIdentityWeight U) i)) +
          digitWeightPairing p (restrictToDigitInterval p (subConstantDigitStep n r a i ⊓ c i))
            (restrictToDigitInterval p (buildLocalModel (m + 1) (restrictedIdentityWeight U) i - buildLocalModel m (restrictedIdentityWeight U) i))) := by
  have hγ := set_weight_admissible_of_digit_criteria hW hU hUI
  have hcg : restrictToDigitInterval p (restrictedIdentityWeight U) = restrictedIdentityWeight U := by simpa using restrict_scaled_set_weight_eq_self hUI (1 : ℝ≥0)
  have ha' := sub_constant_step_bounded_decreasing ha r
  obtain ⟨profileUpperBound, hCellCircuitBounds⟩ := ha'.2.1
  obtain ⟨localUpperBound, hBc⟩ := hc.2.1
  rcases lt_trichotomy i m with h | h | h
  · have hTorsionOrPointwiseSum : i < n := by omega
    rw [show buildLocalModel m (restrictedIdentityWeight U) i = restrictedIdentityWeight U by simp [buildLocalModel, h],
      show buildLocalModel (m + 1) (restrictedIdentityWeight U) i = restrictedIdentityWeight U by simp [buildLocalModel, show i < m + 1 by omega], tsub_self, restrict_digit_interval_zero,
      if_neg h.ne, if_pos h]
    simp only [digit_pairing_right_zero_eq,         hcg, add_zero]
    have hsum : restrictToDigitInterval p ((a + c) i) = restrictToDigitInterval p ((fun _ : ℝ ↦ r) + (subConstantDigitStep n r a + c) i) := by
      funext μ
      by_cases hμ : μ ∈ openDigitInterval p
      · simp only [restrictToDigitInterval, indicator_of_mem hμ, Pi.add_apply]
        rw [profile_eq_const_step_add_residual             ha hra i μ hμ]
        simp only [Pi.add_apply, constant_step_apply_of_lt hTorsionOrPointwiseSum, add_assoc]
      · simp [restrictToDigitInterval, indicator_of_notMem hμ]
    rw [hsum]
    exact digit_pairing_restrict_add_left hW measurable_const ((ha'.1 i).add (hc.1 i)) (fun _ ↦ le_rfl) (B' := profileUpperBound + localUpperBound)
      (fun μ ↦ add_le_add (hCellCircuitBounds i μ) (hBc i μ)) hγ
  · subst h
    rw [show buildLocalModel i (restrictedIdentityWeight U) i = 0 by simp [buildLocalModel], show buildLocalModel (i + 1) (restrictedIdentityWeight U) i = restrictedIdentityWeight U by simp [buildLocalModel],
      tsub_zero, if_pos rfl, if_neg (lt_irrefl i), hcg, restrict_digit_interval_zero]
    simp only [digit_pairing_right_zero_eq, zero_add]
    unfold digitWeightPairing
    congr 1
    funext μ
    by_cases hμU : μ ∈ U
    · have hμ := hUI hμU
      have hle : c i μ ≤ subConstantDigitStep n r a i μ := by
        unfold subConstantDigitStep
        rw [constant_step_apply_of_lt hm]
        exact le_tsub_of_add_le_right (hCardMulLoEq μ hμU)
      simp only [restrictToDigitInterval, indicator_of_mem hμ, Pi.inf_apply]
      rw [inf_eq_right.2 hle]
    · simp [restrictedIdentityWeight, indicator_of_notMem hμU]
  · rw [show buildLocalModel m (restrictedIdentityWeight U) i = 0 by simp [buildLocalModel, show ¬ i < m by omega],
      show buildLocalModel (m + 1) (restrictedIdentityWeight U) i = 0 by simp [buildLocalModel, show ¬ i < m + 1 by omega], if_neg h.ne',
      if_neg (by omega : ¬ i < m), tsub_self, restrict_digit_interval_zero]
    simp only [digit_pairing_right_zero_eq, add_zero]

open Finset in
/-- Removing a constant from the upper profile splits the step valuation into a constant contribution and the residual profile and overlap pairings. -/
theorem profile_valuation_eq_after_const_split (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p)
    (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) {m : ℕ} (hm : m < n) {r : ℝ≥0} (hra : ∀ μ ∈ openDigitInterval p, r ≤ a (n - 1) μ)
    (hCardMulLoEq : ∀ μ ∈ U, c m μ + r ≤ a m μ) :
    limitTowerPairing p n (a + c) (buildLocalModel m (restrictedIdentityWeight U)) + digitWeightPairing p (restrictToDigitInterval p (c m)) (restrictedIdentityWeight U) =
      m * digitWeightPairing p (restrictToDigitInterval p (fun _ : ℝ ↦ r)) (restrictedIdentityWeight U) +
        (limitTowerPairing p n (subConstantDigitStep n r a + c) (buildLocalModel m (restrictedIdentityWeight U)) +
          ∑ i ∈ range n, digitWeightPairing p (restrictToDigitInterval p (subConstantDigitStep n r a i ⊓ c i))
            (restrictToDigitInterval p (buildLocalModel (m + 1) (restrictedIdentityWeight U) i - buildLocalModel m (restrictedIdentityWeight U) i))) := by
  have h := sum_congr rfl fun i (_ : i ∈ range n) ↦ digit_pairing_eq_after_const_split hW hU hUI ha hc hm hra hCardMulLoEq i
  have hs : ∑ i ∈ range n, (if i < m then digitWeightPairing p (restrictToDigitInterval p (fun _ : ℝ ↦ r)) (restrictedIdentityWeight U) else 0) =
      m * digitWeightPairing p (restrictToDigitInterval p (fun _ : ℝ ↦ r)) (restrictedIdentityWeight U) := by
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    have : (range n).filter (fun i ↦ i < m) = range m := by
      ext i; simp only [mem_filter, mem_range]; omega
    rw [this, card_range]
  simp only [sum_add_distrib] at h
  rw [sum_ite_eq' (range n) m, if_pos (mem_range.2 hm), hs] at h
  unfold limitTowerPairing
  exact h

end ShuktaAnalysis.Cone.PartitionedFourierApproximation.ConstantProfileExtraction
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : DigitSampleSpace → ZMod (p ^ n)}

/-- Keeps digit zero and clips each subsequent value from above by its average with the preceding value of the second profile. -/
def midpointLowerProfile (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0
  | 0 => a 0
  | m + 1 => fun μ ↦ min (a (m + 1) μ) ((a (m + 1) μ + c m μ) / 2)

/-- Raises the second profile at each digit to at least its average with the next value of the first profile. -/
def midpointUpperProfile (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun m μ ↦ max (c m μ) ((a (m + 1) μ + c m μ) / 2)

/-- Sums the squared logarithmic digit norms of the positive gaps between the shifted first profile and the second profile. -/
def shiftedDigitGapEnergy (p n : ℕ) [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) :=
  ∑ m ∈ Finset.range n, digitWeightPairing p (restrictToDigitInterval p (a (m + 1) - c m)) (restrictToDigitInterval p (a (m + 1) - c m))

private theorem bounded_midpoint_lower_profile (ha : IsBoundedDecreasingDigitProfile (n + 1) a) (hc : IsBoundedDecreasingDigitProfile n c) : IsBoundedDecreasingDigitProfile (n + 1) (midpointLowerProfile a c) := by
  obtain ⟨hLiftValueMemClosure, ⟨A, hA⟩, hUpperProfileAntitone, hProfileVanishes⟩ := ha
  obtain ⟨hBoxCompatibility, -, ac, zc⟩ := hc
  refine ⟨fun m ↦ ?_, ⟨A, fun m μ ↦ ?_⟩, fun m μ ↦ ?_, fun m hm ↦ ?_⟩
  · cases m with
    | zero => exact hLiftValueMemClosure 0
    | succ m => exact (hLiftValueMemClosure (m + 1)).min (((hLiftValueMemClosure (m + 1)).add (hBoxCompatibility m)).div_const 2)
  · cases m with
    | zero => exact hA 0 μ
    | succ m => exact (min_le_left _ _).trans (hA (m + 1) μ)
  · cases m with
    | zero => exact (min_le_left _ _).trans (hUpperProfileAntitone 0 μ)
    | succ m =>
      exact min_le_min (hUpperProfileAntitone (m + 1) μ) (by gcongr; exacts [hUpperProfileAntitone (m + 1) μ, ac m μ])
  · cases m with
    | zero => omega
    | succ m =>
      funext μ
      simp [midpointLowerProfile, hProfileVanishes (m + 1) hm]

private theorem bounded_midpoint_upper_profile (ha : IsBoundedDecreasingDigitProfile (n + 1) a) (hc : IsBoundedDecreasingDigitProfile n c) : IsBoundedDecreasingDigitProfile (n + 1) (midpointUpperProfile a c) := by
  obtain ⟨hLiftValueMemClosure, ⟨A, hA⟩, hUpperProfileAntitone, hProfileVanishes⟩ := ha
  obtain ⟨hBoxCompatibility, ⟨C, hC⟩, ac, zc⟩ := hc
  refine ⟨fun m ↦ (hBoxCompatibility m).max (((hLiftValueMemClosure (m + 1)).add (hBoxCompatibility m)).div_const 2), ⟨A + C, fun m μ ↦ ?_⟩,
    fun m μ ↦ ?_, fun m hm ↦ ?_⟩
  · refine max_le ((hC m μ).trans le_add_self) ?_
    calc (a (m + 1) μ + c m μ) / 2 ≤ a (m + 1) μ + c m μ := half_le_self (by positivity)
      _ ≤ A + C := add_le_add (hA _ μ) (hC m μ)
  · exact max_le_max (ac m μ) (by gcongr; exacts [hUpperProfileAntitone (m + 1) μ, ac m μ])
  · funext μ
    simp [midpointUpperProfile, zc m (by omega), hProfileVanishes (m + 1) (by omega)]

private theorem midpoint_lower_succ_le_upper (a c : ℕ → ℝ → ℝ≥0) m μ : midpointLowerProfile a c (m + 1) μ ≤ midpointUpperProfile a c m μ :=
  (min_le_right _ _).trans (le_max_right _ _)

variable {E₁ E₂ : DigitSampleSpace → ZMod (p ^ (n + 1))}

open Finset in
/-- The sum of the two squared profile displacements equals half the shifted digit gap energy. -/
private theorem midpoint_profile_dist_sq_sum (ha : IsBoundedDecreasingDigitProfile (n + 1) a) (hc : IsBoundedDecreasingDigitProfile n c) :
    submoduleDimensionGap p (n + 1) a (midpointLowerProfile a c) + submoduleDimensionGap p (n + 1) c (midpointUpperProfile a c) = shiftedDigitGapEnergy p n a c / 2 := by
  have key : ∀ m, digitWeightDistSq p (restrictToDigitInterval p (a (m + 1))) (restrictToDigitInterval p (midpointLowerProfile a c (m + 1))) =
      digitWeightPairing p (restrictToDigitInterval p (a (m + 1) - c m)) (restrictToDigitInterval p (a (m + 1) - c m)) / 4 ∧
      digitWeightDistSq p (restrictToDigitInterval p (c m)) (restrictToDigitInterval p (midpointUpperProfile a c m)) =
      digitWeightPairing p (restrictToDigitInterval p (a (m + 1) - c m)) (restrictToDigitInterval p (a (m + 1) - c m)) / 4 := by
    intro m
    constructor
    · simp only [digitWeightDistSq, digitWeightPairing]
      rw [← integral_div]
      congr 1
      funext μ
      by_cases h : μ ∈ openDigitInterval p
      · simp only [restrictToDigitInterval, Set.indicator_of_mem h, Pi.sub_apply, midpointLowerProfile]
        rw [DigitAssemblyMidpoints.sq_sub_min_average_eq_tsub_sq_div_four]
        ring
      · simp [restrictToDigitInterval, h]
    · simp only [digitWeightDistSq, digitWeightPairing]
      rw [← integral_div]
      congr 1
      funext μ
      by_cases h : μ ∈ openDigitInterval p
      · simp only [restrictToDigitInterval, Set.indicator_of_mem h, Pi.sub_apply, midpointUpperProfile]
        rw [DigitAssemblyMidpoints.sq_sub_max_average_eq_tsub_sq_div_four]
        ring
      · simp [restrictToDigitInterval, h]
  have h0 : digitWeightDistSq p (restrictToDigitInterval p (a 0)) (restrictToDigitInterval p (midpointLowerProfile a c 0)) = 0 := by
    simp [midpointLowerProfile, digitWeightDistSq]
  have hn : digitWeightDistSq p (restrictToDigitInterval p (c n)) (restrictToDigitInterval p (midpointUpperProfile a c n)) = 0 := by
    have h1 := hc.2.2.2 n le_rfl
    have h2 := ha.2.2.2 (n + 1) le_rfl
    have h3 : midpointUpperProfile a c n = 0 := by
      funext μ
      simp [midpointUpperProfile, h1, h2]
    simp [digitWeightDistSq, h1, h3, restrictToDigitInterval]
  unfold submoduleDimensionGap shiftedDigitGapEnergy
  rw [sum_range_succ', sum_range_succ, h0, hn, add_zero, add_zero, ← sum_add_distrib,
    sum_div]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [(key m).1, (key m).2]
  ring

/-- The clipped profiles give the same box sum after a unit shear divisible by the prime. -/
private theorem clipped_profile_box_eq_shear (ha : IsBoundedDecreasingDigitProfile (n + 1) a) (hc : IsBoundedDecreasingDigitProfile n c) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    assemblePrimePowerDigitFiltration S (n + 1) (midpointLowerProfile a c) (fun ω ↦ β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂
        assemblePrimePowerDigitFiltration S (n + 1) (midpointUpperProfile a c) E₂ =
      assemblePrimePowerDigitFiltration S (n + 1) (midpointLowerProfile a c) E₁ ⊞₂ assemblePrimePowerDigitFiltration S (n + 1) (midpointUpperProfile a c) E₂ := by
  have h := assemble_box_eq_of_unit_shear S (bounded_midpoint_lower_profile ha hc) (bounded_midpoint_upper_profile ha hc) 1
    (fun m μ _ ↦ by simpa using midpoint_lower_succ_le_upper a c m μ) β (κ : ZMod (p ^ (n + 1))) hE
  simpa using h

open DigitAssemblyMidpoints in
/-- Both endpoint box sums have squared distance equal to half the shifted digit gap energy from the clipped box sum. -/
private theorem shear_dist_sq_to_midpoint_profiles (ha : IsBoundedDecreasingDigitProfile (n + 1) a) (hc : IsBoundedDecreasingDigitProfile n c) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    dist (assemblePrimePowerDigitFiltration S (n + 1) a E₁ ⊞₂ assemblePrimePowerDigitFiltration S (n + 1) c E₂)
        (assemblePrimePowerDigitFiltration S (n + 1) (midpointLowerProfile a c) E₁ ⊞₂ assemblePrimePowerDigitFiltration S (n + 1) (midpointUpperProfile a c) E₂) ^ 2 = shiftedDigitGapEnergy p n a c / 2 ∧
      dist (assemblePrimePowerDigitFiltration S (n + 1) a (fun ω ↦ β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ assemblePrimePowerDigitFiltration S (n + 1) c E₂)
        (assemblePrimePowerDigitFiltration S (n + 1) (midpointLowerProfile a c) E₁ ⊞₂ assemblePrimePowerDigitFiltration S (n + 1) (midpointUpperProfile a c) E₂) ^ 2 = shiftedDigitGapEnergy p n a c / 2 := by
  have hc1 := bounded_decreasing_profile_mono_depth hc (Nat.le_succ n)
  have hA := bounded_midpoint_lower_profile ha hc
  have hC := bounded_midpoint_upper_profile ha hc
  constructor
  · rw [box_assembly_dist_sq_eq_profile_sum S ha hA hc1 hC hE, midpoint_profile_dist_sq_sum ha hc]
  · rw [← clipped_profile_box_eq_shear S ha hc hE β κ,
      box_assembly_dist_sq_eq_profile_sum S ha hA hc1 hC (WeightedDigitAssembly.joint_uniform_add_left hE β _), midpoint_profile_dist_sq_sum ha hc]

/-- Twice the shifted profile gap energy bounds the squared distance between the original and sheared box sums from below. -/
private theorem two_gap_energy_le_shear_dist_sq (ha : IsBoundedDecreasingDigitProfile (n + 1) a) (hc : IsBoundedDecreasingDigitProfile n c) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    2 * shiftedDigitGapEnergy p n a c ≤
      dist (assemblePrimePowerDigitFiltration S (n + 1) a E₁ ⊞₂ assemblePrimePowerDigitFiltration S (n + 1) c E₂)
        (assemblePrimePowerDigitFiltration S (n + 1) a (fun ω ↦ β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ assemblePrimePowerDigitFiltration S (n + 1) c E₂) ^ 2 := by
  unfold shiftedDigitGapEnergy
  exact PrimeDigitShears.prime_shear_dist_sq_ge_gap_energy S ha hc hE β κ

/-- The midpoint of the original and sheared box sums is assembled from the two clipped digit profiles. -/
theorem mid_shear_box_eq_clipped_profiles (ha : IsBoundedDecreasingDigitProfile (n + 1) a) (hc : IsBoundedDecreasingDigitProfile n c) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    mid (assemblePrimePowerDigitFiltration S (n + 1) a E₁ ⊞₂ assemblePrimePowerDigitFiltration S (n + 1) c E₂)
        (assemblePrimePowerDigitFiltration S (n + 1) a (fun ω ↦ β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ assemblePrimePowerDigitFiltration S (n + 1) c E₂) =
      assemblePrimePowerDigitFiltration S (n + 1) (midpointLowerProfile a c) E₁ ⊞₂ assemblePrimePowerDigitFiltration S (n + 1) (midpointUpperProfile a c) E₂ := by
  have h := shear_dist_sq_to_midpoint_profiles S ha hc hE β κ
  exact DigitAssemblyMidpoints.mid_eq_of_equal_dist_sq_and_lower h.1 h.2 (two_gap_energy_le_shear_dist_sq S ha hc hE β κ)













end ShuktaAnalysis.Cone
end
end
end
