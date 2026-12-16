module

public import DigitFiltration.Assembly.TruncationAndStability
public import DigitFiltration.Lifts.PlaneWindowEstimates
public import DigitFiltration.Lifts.FiniteComparisonFrames
public import DigitFiltration.Windows.SmallBiasCones
public import DigitFiltration.Windows.GeometricApproximation
public import Filtration.Geometry.CatZeroSpaces
public import DigitFiltration.Windows.AnalyticSetup
public import DigitFiltration.Lifts.AdaptedResidueBases
public import DigitFiltration.Replication.IndependentCones
public import DigitFiltration.Probability.FreshBlockSampling
public import DigitFiltration.Probability.SampleSpaces
public import DigitFiltration.Shears.CarrylessComparison
public import DigitFiltration.Probability.PartitionComplements
public import DigitFiltration.Profiles.FiberFieldExpansion
public import DigitFiltration.Assembly.ProfileOrder
public import DigitFiltration.Profiles.SingleDigitSystems

/-! Computes pairings of fractional projective steps and identifies their real and complex Fourier evaluations with split-profile assemblies. -/

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime]

theorem inv_node_card_le_one_sub_inv {N : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N.card) :
    (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := by
  have h1 : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N.card))
  rw [← NNReal.coe_le_coe, NNReal.coe_sub h1]
  have three_le_node_count : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have : (N.card : ℝ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) three_le_node_count
  push_cast
  linarith

/-- A digit weight is supported when it is measurable, uniformly bounded, and zero outside the digit interval. -/
def IsIntervalSupportedDigitWeight (p : ℕ) (γ : ℝ → ℝ≥0) : Prop :=
  Measurable γ ∧ (∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) ∧ ∀ μ ∉ openDigitInterval p, γ μ = 0

theorem IsIntervalSupportedDigitWeight.add {γ γ' : ℝ → ℝ≥0} (h : IsIntervalSupportedDigitWeight p γ) (h' : IsIntervalSupportedDigitWeight p γ') : IsIntervalSupportedDigitWeight p (γ + γ') := by
  obtain ⟨hm, ⟨B, hB⟩, statusFlagWeight⟩ := h
  obtain ⟨hm', ⟨B', hB'⟩, hv'⟩ := h'
  refine ⟨hm.add hm', ⟨B + B', fun μ ↦ add_le_add (hB μ) (hB' μ)⟩, fun μ hμ ↦ ?_⟩
  simp [statusFlagWeight μ hμ, hv' μ hμ]

theorem IsIntervalSupportedDigitWeight.joinVal {ι : Type} {t : Finset ι} {γ : ι → ℝ → ℝ≥0} (h : ∀ i ∈ t, IsIntervalSupportedDigitWeight p (γ i)) :
    IsIntervalSupportedDigitWeight p (∑ i ∈ t, γ i) :=
  Finset.sum_induction _ (IsIntervalSupportedDigitWeight p) (fun _ _ ↦ IsIntervalSupportedDigitWeight.add) ⟨measurable_const, ⟨0, fun _ ↦ le_rfl⟩, fun _ _ ↦ rfl⟩ h

theorem IsIntervalSupportedDigitWeight.subtractProfiles {γ γ' : ℝ → ℝ≥0} (h : IsIntervalSupportedDigitWeight p γ) (h' : Measurable γ') : IsIntervalSupportedDigitWeight p (γ - γ') := by
  obtain ⟨hm, ⟨B, hB⟩, statusFlagWeight⟩ := h
  refine ⟨hm.sub h', ⟨B, fun μ ↦ (tsub_le_self).trans (hB μ)⟩, fun μ hμ ↦ ?_⟩
  simp [statusFlagWeight μ hμ]

theorem is_supported_digit_weight_of_set (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) :
    IsIntervalSupportedDigitWeight p (restrictedIdentityWeight U) := by
  exact ⟨measurable_set_digit_weight hU, ⟨p, set_digit_weight_le_prime_of_criteria hW hUI⟩, fun μ hμ ↦ digit_weight_profile_comparison fun h ↦ hμ (hUI h)⟩

theorem is_supported_digit_weight_scaled_window {η l : ℝ} (hCharacterizingCondition : truncateAtLevel η l ⊆ openDigitInterval p) : IsIntervalSupportedDigitWeight p ((lo η l).toNNReal • windowIndicator η l) := by
  have hA := is_supported_digit_weight_window hCharacterizingCondition
  have h1 : ∀ μ, windowIndicator η l μ ≤ 1 := fun μ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) fun _ ↦ zero_le
  refine ⟨hA.1.1.const_smul _, ⟨(lo η l).toNNReal, fun μ ↦ ?_⟩, fun μ hμ ↦ ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_right zero_le (h1 μ)
  · simp [hA.2 μ hμ]

variable {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} {m : ℕ}

/-- Uses a fixed weight below the cutoff, a scaled weight at the cutoff, and zero at all later indices. -/
private def fractionalCutoffProfile (m : ℕ) (d : ℝ≥0) (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i ↦ if i < m then γ else if i = m then d • γ else 0

private theorem fractional_cutoff_bounded_decreasing {γ : ℝ → ℝ≥0} (hγ : IsIntervalSupportedDigitWeight p γ) {n m : ℕ} (hm : m < n) {d : ℝ≥0} (hd : d ≤ 1) :
    IsBoundedDecreasingDigitProfile n (fractionalCutoffProfile m d γ) := by
  obtain ⟨hg, ⟨B, hB⟩, -⟩ := hγ
  refine ⟨fun i ↦ ?_, ⟨B, fun i μ ↦ ?_⟩, fun i μ ↦ ?_, fun i hi ↦ ?_⟩ <;> unfold fractionalCutoffProfile <;> split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
    first | omega | exact hg | exact hg.const_smul _ | exact measurable_const | exact hB μ | exact (mul_le_of_le_one_left zero_le hd).trans (hB μ) | exact zero_le |
      exact le_rfl | exact mul_le_of_le_one_left zero_le hd | rfl

private theorem fractional_cutoff_profile_add (m : ℕ) (d : ℝ≥0) (γ γ' : ℝ → ℝ≥0) :
    fractionalCutoffProfile m d (γ + γ') = fractionalCutoffProfile m d γ + fractionalCutoffProfile m d γ' := by
  funext i
  simp only [Pi.add_apply]
  unfold fractionalCutoffProfile
  split_ifs <;> simp [smul_add]

private theorem fractional_cutoff_profile_zero (m : ℕ) (d : ℝ≥0) : fractionalCutoffProfile m d 0 = 0 := by
  funext i
  unfold fractionalCutoffProfile
  split_ifs <;> simp

private theorem fractional_cutoff_profile_mono_coeff {m : ℕ} {γ : ℝ → ℝ≥0} {d d' : ℝ≥0} (h : d ≤ d') (i : ℕ) (μ : ℝ) :
    fractionalCutoffProfile m d γ i μ ≤ fractionalCutoffProfile m d' γ i μ := by
  unfold fractionalCutoffProfile
  split_ifs
  · exact le_rfl
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
  · exact le_rfl

private theorem adjacent_steps_convex_combo_eq_cutoff {m : ℕ} {γ : ℝ → ℝ≥0} {c d : ℝ≥0} (hcd : c + d = 1) :
    c • buildLocalModel m γ + d • buildLocalModel (m + 1) γ = fractionalCutoffProfile m d γ := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply]
  unfold buildLocalModel fractionalCutoffProfile
  split_ifs <;> first | omega | rw [← add_smul, hcd, one_smul] | simp

private theorem step_succ_eq_fractional_cutoff_one (m : ℕ) (γ : ℝ → ℝ≥0) : buildLocalModel (m + 1) γ = fractionalCutoffProfile m 1 γ := by
  funext i
  unfold buildLocalModel fractionalCutoffProfile
  split_ifs <;> first | omega | simp

private theorem step_profile_eq_fractional_cutoff_zero (m : ℕ) (γ : ℝ → ℝ≥0) : buildLocalModel m γ = fractionalCutoffProfile m 0 γ := by
  funext i
  unfold buildLocalModel fractionalCutoffProfile
  split_ifs <;> first | omega | simp

private theorem digit_weight_pairing_smul_both (c d : ℝ≥0) (γ γ' : ℝ → ℝ≥0) :
    digitWeightPairing p (c • γ) (d • γ') = (c : ℝ) * d * digitWeightPairing p γ γ' := by
  unfold digitWeightPairing
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem digit_weight_dist_sq_smul_both (c : ℝ≥0) (γ γ' : ℝ → ℝ≥0) :
    digitWeightDistSq p (c • γ) (c • γ') = (c : ℝ) ^ 2 * digitWeightDistSq p γ γ' := by
  unfold digitWeightDistSq
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem digit_weight_dist_sq_zero_zero : digitWeightDistSq p 0 0 = 0 := by
  unfold digitWeightDistSq
  simp

private theorem digit_pairing_integral_nonneg (γ γ' : ℝ → ℝ≥0) : 0 ≤ digitWeightPairing p γ γ' :=
  integral_nonneg fun μ ↦ by positivity

private theorem fractional_cutoff_zero_off_interval {m : ℕ} {d : ℝ≥0} {γ : ℝ → ℝ≥0} (h : ∀ μ ∉ openDigitInterval p, γ μ = 0) (i : ℕ) :
    ∀ μ ∉ openDigitInterval p, fractionalCutoffProfile m d γ i μ = 0 := fun μ hμ ↦ by
  unfold fractionalCutoffProfile
  split_ifs <;> simp [h μ hμ]

/-- Pairing fractional cutoff profiles with a common cutoff multiplies the digit-weight pairing by the cutoff plus the product of the terminal coefficients. -/
private theorem fractional_profiles_pairing_eq {n m : ℕ} {γ γ' : ℝ → ℝ≥0} (hγ : IsIntervalSupportedDigitWeight p γ) (hγ' : IsIntervalSupportedDigitWeight p γ') (hm : m < n)
    (d d' : ℝ≥0) : limitTowerPairing p n (fractionalCutoffProfile m d γ) (fractionalCutoffProfile m d' γ') = ((m : ℝ) + (d : ℝ) * d') * digitWeightPairing p γ γ' := by
  unfold limitTowerPairing
  have hi : ∀ i, digitWeightPairing p (restrictToDigitInterval p (fractionalCutoffProfile m d γ i)) (restrictToDigitInterval p (fractionalCutoffProfile m d' γ' i)) =
      (if i < m then 1 else if i = m then (d : ℝ) * d' else 0) * digitWeightPairing p γ γ' := fun i ↦ by
    rw [restrict_supported_digit_weight (fractional_cutoff_zero_off_interval hγ.2.2 i), restrict_supported_digit_weight (fractional_cutoff_zero_off_interval hγ'.2.2 i)]
    unfold fractionalCutoffProfile
    split_ifs <;> simp [digit_weight_pairing_smul_both, digit_weight_pairing_zero_zero]
  simp_rw [hi]
  rw [← Finset.sum_mul, sum_cutoff_profile_eq_mul_add hm]
  ring

/-- The squared distance between fractional cutoff profiles scales the squared digit-weight distance by the cutoff plus the squared terminal fraction. -/
private theorem fractional_profiles_dist_sq_eq {n m : ℕ} {γ γ' : ℝ → ℝ≥0} (hγ : IsIntervalSupportedDigitWeight p γ) (hγ' : IsIntervalSupportedDigitWeight p γ') (hm : m < n)
    (d : ℝ≥0) : submoduleDimensionGap p n (fractionalCutoffProfile m d γ) (fractionalCutoffProfile m d γ') = ((m : ℝ) + (d : ℝ) ^ 2) * digitWeightDistSq p γ γ' := by
  unfold submoduleDimensionGap
  have hi : ∀ i, digitWeightDistSq p (restrictToDigitInterval p (fractionalCutoffProfile m d γ i)) (restrictToDigitInterval p (fractionalCutoffProfile m d γ' i)) =
      (if i < m then 1 else if i = m then (d : ℝ) ^ 2 else 0) * digitWeightDistSq p γ γ' := fun i ↦ by
    rw [restrict_supported_digit_weight (fractional_cutoff_zero_off_interval hγ.2.2 i), restrict_supported_digit_weight (fractional_cutoff_zero_off_interval hγ'.2.2 i)]
    unfold fractionalCutoffProfile
    split_ifs <;> simp [digit_weight_dist_sq_smul_both, digit_weight_dist_sq_zero_zero]
  simp_rw [hi]
  rw [← Finset.sum_mul, sum_cutoff_profile_eq_mul_add hm]
  ring

/-- Assembles a projective filtration whose upper cutoff is one above its lower cutoff, using the same digit weight. -/
def projectiveStepFiltration (S : FiltrationMatrixInput D) (n m : ℕ) (γ : ℝ → ℝ≥0) (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) (v : OnePoint (ZMod p)) : W.M.F :=
  projectiveDigitPair S n (buildLocalModel (m + 1) γ) (buildLocalModel m γ) E₁ E₂ v

/-- Mixes adjacent step profiles with complementary coefficients to assemble a fractional step at a projective point. -/
def fractionalProjectiveStep (S : FiltrationMatrixInput D) (n m : ℕ) (ε : ℝ≥0) (γ : ℝ → ℝ≥0) (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    W.M.F :=
  projectiveDigitPair S n (ε • buildLocalModel m γ + (1 - ε) • buildLocalModel (m + 1) γ) ((1 - ε) • buildLocalModel m γ + ε • buildLocalModel (m + 1) γ) E₁ E₂ v

private theorem projective_step_eq_fractional_profiles (γ : ℝ → ℝ≥0) (v : OnePoint (ZMod p)) :
    projectiveStepFiltration S n m γ E₁ E₂ v = projectiveDigitPair S n (fractionalCutoffProfile m 1 γ) (fractionalCutoffProfile m 0 γ) E₁ E₂ v := by
  unfold projectiveStepFiltration
  rw [step_succ_eq_fractional_cutoff_one, step_profile_eq_fractional_cutoff_zero]

private theorem fractional_step_eq_cutoff_profiles {ε : ℝ≥0} (hε : ε ≤ 1) (γ : ℝ → ℝ≥0) (v : OnePoint (ZMod p)) :
    fractionalProjectiveStep S n m ε γ E₁ E₂ v = projectiveDigitPair S n (fractionalCutoffProfile m (1 - ε) γ) (fractionalCutoffProfile m ε γ) E₁ E₂ v := by
  unfold fractionalProjectiveStep
  rw [adjacent_steps_convex_combo_eq_cutoff (add_tsub_cancel_of_le hε), adjacent_steps_convex_combo_eq_cutoff (tsub_add_cancel_of_le hε)]

private theorem projective_assembly_zero_profiles (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (v : OnePoint (ZMod p)) : projectiveDigitPair S n 0 0 E₁ E₂ v = 0 := by
  obtain ⟨hL, -, -⟩ := projective_pair_uniform_and_equivalent (p := p) hE v
  unfold projectiveDigitPair indexedStep
  rw [assemble_prime_power_zero_profile S hL.joint_uniform_fst, assemble_prime_power_zero_profile S hL.snd, box_zero_right]

private theorem projective_step_eq_fractional_zero (γ : ℝ → ℝ≥0) (v : OnePoint (ZMod p)) :
    projectiveStepFiltration S n m γ E₁ E₂ v = fractionalProjectiveStep S n m 0 γ E₁ E₂ v := by
  rw [projective_step_eq_fractional_profiles, fractional_step_eq_cutoff_profiles S zero_le, tsub_zero]

theorem split_set_assembly_eq_fractional_step (U : Set ℝ) {ε : ℝ≥0} (hε : ε ≤ 1) (v : OnePoint (ZMod p)) :
    projectiveDigitPair S n (upperSplitDigitProfile U m ε) (lowerSplitDigitProfile U m ε) E₁ E₂ v = fractionalProjectiveStep S n m ε (restrictedIdentityWeight U) E₁ E₂ v := by
  rw [fractional_step_eq_cutoff_profiles S hε]
  rfl

/-- At a fixed projective point, adding two supported digit weights in the fractional step gives the box sum of their separate steps. -/
theorem fractional_step_add_weight {γ γ' : ℝ → ℝ≥0} (hγ : IsIntervalSupportedDigitWeight p γ) (hγ' : IsIntervalSupportedDigitWeight p γ') (hm : m < n) {ε : ℝ≥0}
    (hε : ε ≤ 1) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (v : OnePoint (ZMod p)) :
    fractionalProjectiveStep S n m ε (γ + γ') E₁ E₂ v = fractionalProjectiveStep S n m ε γ E₁ E₂ v ⊞₂ fractionalProjectiveStep S n m ε γ' E₁ E₂ v := by
  rw [fractional_step_eq_cutoff_profiles S hε, fractional_step_eq_cutoff_profiles S hε, fractional_step_eq_cutoff_profiles S hε, fractional_cutoff_profile_add, fractional_cutoff_profile_add]
  exact projective_digit_pair_add S (fractional_cutoff_bounded_decreasing hγ hm tsub_le_self) (fractional_cutoff_bounded_decreasing hγ' hm tsub_le_self) (fractional_cutoff_bounded_decreasing hγ hm hε)
    (fractional_cutoff_bounded_decreasing hγ' hm hε) hE v

/-- For supported digit weights, a projective step on their sum equals the box sum of their projective steps. -/
theorem projective_step_add_weight {γ γ' : ℝ → ℝ≥0} (hγ : IsIntervalSupportedDigitWeight p γ) (hγ' : IsIntervalSupportedDigitWeight p γ') (hm : m < n)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (v : OnePoint (ZMod p)) :
    projectiveStepFiltration S n m (γ + γ') E₁ E₂ v = projectiveStepFiltration S n m γ E₁ E₂ v ⊞₂ projectiveStepFiltration S n m γ' E₁ E₂ v := by
  simp only [projective_step_eq_fractional_zero]
  exact fractional_step_add_weight S hγ hγ' hm zero_le hE v

/-- The pairing of two fractional steps at the same point factors into the weight pairing and an explicit coefficient in the cutoff and split fraction. -/
theorem fractional_step_pairing_eq {γ γ' : ℝ → ℝ≥0} (hγ : IsIntervalSupportedDigitWeight p γ) (hγ' : IsIntervalSupportedDigitWeight p γ') (hm : m < n) {ε : ℝ≥0}
    (hε : ε ≤ 1 - ε) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (v : OnePoint (ZMod p)) :
    conePairing (fractionalProjectiveStep S n m ε γ E₁ E₂ v) (fractionalProjectiveStep S n m ε γ' E₁ E₂ v) =
      (2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2) * digitWeightPairing p γ γ' := by
  have idempotent_sub_one_mem_prime_pow : ε ≤ 1 := hε.trans tsub_le_self
  rw [fractional_step_eq_cutoff_profiles S idempotent_sub_one_mem_prime_pow, fractional_step_eq_cutoff_profiles S idempotent_sub_one_mem_prime_pow,
    pairing_projective_digit_pair_same S (fractional_cutoff_bounded_decreasing hγ hm tsub_le_self) (fractional_cutoff_bounded_decreasing hγ' hm tsub_le_self) (fractional_cutoff_bounded_decreasing hγ hm idempotent_sub_one_mem_prime_pow)
      (fractional_cutoff_bounded_decreasing hγ' hm idempotent_sub_one_mem_prime_pow) (fun i μ _ ↦ fractional_cutoff_profile_mono_coeff hε i μ) (fun i μ _ ↦ fractional_cutoff_profile_mono_coeff hε i μ) hE v,
    fractional_profiles_pairing_eq hγ hγ' hm, fractional_profiles_pairing_eq hγ hγ' hm]
  ring

/-- The squared distance between fractional steps at a fixed point is an explicit multiple of the squared distance between their weights. -/
theorem fractional_projective_step_dist_sq {γ γ' : ℝ → ℝ≥0} (hγ : IsIntervalSupportedDigitWeight p γ) (hγ' : IsIntervalSupportedDigitWeight p γ') (hm : m < n) {ε : ℝ≥0}
    (hε : ε ≤ 1) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (fractionalProjectiveStep S n m ε γ E₁ E₂ v) (fractionalProjectiveStep S n m ε γ' E₁ E₂ v) ^ 2 =
      (2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2) * digitWeightDistSq p γ γ' := by
  rw [fractional_step_eq_cutoff_profiles S hε, fractional_step_eq_cutoff_profiles S hε,
    FiniteGradedFamilyFiltration.projective_assembly_dist_sq S (fractional_cutoff_bounded_decreasing hγ hm tsub_le_self) (fractional_cutoff_bounded_decreasing hγ hm hε)
      (fractional_cutoff_bounded_decreasing hγ' hm tsub_le_self) (fractional_cutoff_bounded_decreasing hγ' hm hε) hE v,
    fractional_profiles_dist_sq_eq hγ hγ' hm, fractional_profiles_dist_sq_eq hγ hγ' hm]
  ring

/-- The squared distance between projective steps with the same cutoff is the squared digit-weight distance multiplied by twice the cutoff plus one. -/
theorem projective_step_dist_sq {γ γ' : ℝ → ℝ≥0} (hγ : IsIntervalSupportedDigitWeight p γ) (hγ' : IsIntervalSupportedDigitWeight p γ') (hm : m < n)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (projectiveStepFiltration S n m γ E₁ E₂ v) (projectiveStepFiltration S n m γ' E₁ E₂ v) ^ 2 = (2 * m + 1) * digitWeightDistSq p γ γ' := by
  rw [projective_step_eq_fractional_zero, projective_step_eq_fractional_zero, fractional_projective_step_dist_sq S hγ hγ' hm zero_le hE v]
  norm_num

/-- The sum of pairings with fractional steps is bounded by the pairing with the fractional step formed from the sum of their weights. -/
theorem sum_pairing_le_fractional_step_sum {ι : Type} (t : Finset ι) {γ : ι → ℝ → ℝ≥0} (hγ : ∀ i ∈ t, IsIntervalSupportedDigitWeight p (γ i))
    (hm : m < n) {ε : ℝ≥0} (hε : ε ≤ 1) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (u : W.M.F) (v : OnePoint (ZMod p)) :
    ∑ i ∈ t, conePairing u (fractionalProjectiveStep S n m ε (γ i) E₁ E₂ v) ≤ conePairing u (fractionalProjectiveStep S n m ε (∑ i ∈ t, γ i) E₁ E₂ v) := by
  classical
  revert hγ
  refine Finset.induction_on t (fun _ ↦ ?_) (fun a s ha ih h ↦ ?_)
  · rw [Finset.sum_empty, Finset.sum_empty, fractional_step_eq_cutoff_profiles S hε, fractional_cutoff_profile_zero, fractional_cutoff_profile_zero, projective_assembly_zero_profiles S hE v,
      cone_pairing_zero_right]
  · have hs : ∀ i ∈ s, IsIntervalSupportedDigitWeight p (γ i) := fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      fractional_step_add_weight S (h a (Finset.mem_insert_self a s)) (IsIntervalSupportedDigitWeight.joinVal hs) hm hε hE v]
    linarith [ih hs, pairing_sum_le_pairing_box u (fractionalProjectiveStep S n m ε (γ a) E₁ E₂ v) (fractionalProjectiveStep S n m ε (∑ i ∈ s, γ i) E₁ E₂ v)]

theorem projective_step_pairing_nonneg {γ γ' : ℝ → ℝ≥0} (hγ : IsIntervalSupportedDigitWeight p γ) (hγ' : IsIntervalSupportedDigitWeight p γ') (hm : m < n)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (w v : OnePoint (ZMod p)) :
    0 ≤ conePairing (projectiveStepFiltration S n m γ E₁ E₂ w) (projectiveStepFiltration S n m γ' E₁ E₂ v) := by
  rw [projective_step_eq_fractional_profiles, projective_step_eq_fractional_profiles]
  have hA : ∀ i, ∀ μ ∈ openDigitInterval p, fractionalCutoffProfile m 0 γ i μ ≤ fractionalCutoffProfile m 1 γ i μ := fun i μ _ ↦ fractional_cutoff_profile_mono_coeff zero_le i μ
  have hB : ∀ i, ∀ μ ∈ openDigitInterval p, fractionalCutoffProfile m 0 γ' i μ ≤ fractionalCutoffProfile m 1 γ' i μ := fun i μ _ ↦ fractional_cutoff_profile_mono_coeff zero_le i μ
  have := digit_pairing_integral_nonneg (p := p) γ γ'
  rcases eq_or_ne w v with rfl | hwv
  · rw [pairing_projective_digit_pair_same S (fractional_cutoff_bounded_decreasing hγ hm le_rfl) (fractional_cutoff_bounded_decreasing hγ' hm le_rfl) (fractional_cutoff_bounded_decreasing hγ hm zero_le)
      (fractional_cutoff_bounded_decreasing hγ' hm zero_le) hA hB hE w, fractional_profiles_pairing_eq hγ hγ' hm, fractional_profiles_pairing_eq hγ hγ' hm]
    positivity
  · rw [pairing_projective_digit_pair_cross S (fractional_cutoff_bounded_decreasing hγ hm le_rfl) (fractional_cutoff_bounded_decreasing hγ' hm le_rfl) (fractional_cutoff_bounded_decreasing hγ hm zero_le)
      (fractional_cutoff_bounded_decreasing hγ' hm zero_le) hA hB hE hwv, fractional_profiles_pairing_eq hγ hγ' hm, fractional_profiles_pairing_eq hγ hγ' hm]
    positivity

theorem reduce_first_projective_coordinate {n j : ℕ} (hj : j ≤ n) (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    reducedSubspaceHom p j ∘ projectiveLinearDigit E₁ E₂ v = projectiveLinearDigit (reducedSubspaceHom p j ∘ E₁) (reducedSubspaceHom p j ∘ E₂) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s =>
    funext ω
    simp only [Function.comp, projectiveLinearDigit]
    rw [zmod_truncate_add hj, zmod_truncate_mul hj]
    congr 2
    unfold reducedSubspaceHom
    rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj)]

theorem reduce_second_projective_coordinate {n j : ℕ} (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    reducedSubspaceHom p j ∘ projectiveComplementDigit E₁ E₂ v = projectiveComplementDigit (p := p) (reducedSubspaceHom p j ∘ E₁) (reducedSubspaceHom p j ∘ E₂) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s => rfl

variable {N : Finset (OnePoint (ZMod p))}

theorem bounded_decreasing_profile_of_step {j : ℕ} (hj : j ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {B : ℝ≥0}
    (hB : ∀ μ, γ μ ≤ B) : IsBoundedDecreasingDigitProfile n (buildLocalModel j γ) := by
  refine ⟨fun i ↦ ?_, ⟨B, fun i μ ↦ ?_⟩, fun i μ ↦ ?_, fun i hi ↦ ?_⟩ <;> unfold buildLocalModel <;> split_ifs <;>
    first | exact hγ | exact measurable_const | exact hB μ | exact zero_le | exact le_rfl | rfl | omega

theorem bounded_decreasing_profile_smul {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (t : ℝ≥0) : IsBoundedDecreasingDigitProfile n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i ↦ (hm i).const_smul t, ⟨t * B, fun i μ ↦ ?_⟩, fun i μ ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  · rw [Pi.smul_apply, hz i hi, _root_.smul_zero]

/-- The assembled successor step of a flat-window weight equals the scaled reduced filtration at that successor level. -/
theorem assemble_window_succ_eq_reduced {η l : ℝ} (h : DigitFiltrations.FlatLocus p η l) (hCharacterizingCondition : truncateAtLevel η l ⊆ openDigitInterval p) (L : IsFiniteStepPresentation D η l)
    {j : ℕ} (hj : j ≤ n) {w : DigitSampleSpace → ZMod (p ^ n)} (hw : IsLocallyUniform w) :
    assemblePrimePowerDigitFiltration S n (buildLocalModel j ((lo η l).toNNReal • windowIndicator η l)) w = (lo η l).toNNReal • L.G j (reducedSubspaceHom p j ∘ w) := by
  obtain ⟨hmeas, hB, hz⟩ := is_supported_digit_weight_scaled_window hCharacterizingCondition
  rw [assemble_prefix_eq_partial_digit S hmeas hB hj hw, restrict_supported_digit_weight hz, S.partial_digit_weight_smul (is_supported_digit_weight_window hCharacterizingCondition) _ hj hw]
  congr 1
  exact S.link η l h hCharacterizingCondition L j (reducedSubspaceHom p j ∘ w) (PrimePowerLiftAssembly.lower_truncation_uniform hj hw)

/-- The assembled flat-window step equals the scaled lift to the next digit level on the reduced input. -/
theorem assemble_window_step_eq_lifted {η l : ℝ} (h : DigitFiltrations.FlatLocus p η l) (hCharacterizingCondition : truncateAtLevel η l ⊆ openDigitInterval p) (L : IsFiniteStepPresentation D η l)
    (hm : m < n) {w : DigitSampleSpace → ZMod (p ^ n)} (hw : IsLocallyUniform w) :
    assemblePrimePowerDigitFiltration S n (buildLocalModel m ((lo η l).toNNReal • windowIndicator η l)) w =
      (lo η l).toNNReal • (L.G m).up (m + 1) (reducedSubspaceHom p (m + 1) ∘ w) := by
  rw [assemble_window_succ_eq_reduced S h hCharacterizingCondition L hm.le hw]
  show _ = _ • L.G m (reducedSubspaceHom p m ∘ (reducedSubspaceHom p (m + 1) ∘ w))
  congr 2
  funext ω
  exact (zmod_truncate_truncate (Nat.le_succ m) hm _).symm

/-- Assembly of a weighted combination of adjacent flat-window steps equals the scaled box sum of the two corresponding reduced filtrations. -/
theorem assemble_window_mixed_steps_eq {η l : ℝ} (h : DigitFiltrations.FlatLocus p η l) (hCharacterizingCondition : truncateAtLevel η l ⊆ openDigitInterval p) (L : IsFiniteStepPresentation D η l)
    (hm : m < n) {w : DigitSampleSpace → ZMod (p ^ n)} (hw : IsLocallyUniform w) (ε ε' : ℝ≥0) :
    assemblePrimePowerDigitFiltration S n (ε • buildLocalModel m ((lo η l).toNNReal • windowIndicator η l) + ε' • buildLocalModel (m + 1) ((lo η l).toNNReal • windowIndicator η l)) w =
      (lo η l).toNNReal • (ε • (L.G m).up (m + 1) (reducedSubspaceHom p (m + 1) ∘ w) ⊞₂ ε' • L.G (m + 1) (reducedSubspaceHom p (m + 1) ∘ w)) := by
  obtain ⟨hmeas, ⟨_, hComparisonUpperBound⟩, -⟩ := is_supported_digit_weight_scaled_window hCharacterizingCondition
  have hb := bounded_decreasing_profile_of_step (n := n) hm.le hmeas hComparisonUpperBound
  have hb' := bounded_decreasing_profile_of_step (n := n) (j := m + 1) hm hmeas hComparisonUpperBound
  rw [assemble_prime_power_add S (bounded_decreasing_profile_smul hb ε) (bounded_decreasing_profile_smul hb' ε') hw, assemble_prime_power_smul S hb ε hw, assemble_prime_power_smul S hb' ε' hw,
    assemble_window_step_eq_lifted S h hCharacterizingCondition L hm hw, assemble_window_succ_eq_reduced S h hCharacterizingCondition L hm hw, smul_box_distrib, smul_smul, smul_smul,
    smul_smul, smul_smul, mul_comm ε, mul_comm ε']

/-- The distance from a flat-window real kernel to the node-count-scaled fractional step is bounded by an explicit window width error. -/
theorem window_kernel_dist_fractional_step {η l : ℝ} (h : DigitFiltrations.FlatLocus p η l) (hCharacterizingCondition : truncateAtLevel η l ⊆ openDigitInterval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (s : OnePoint (ZMod p)) :
    dist (realPlaceFourierKernel p N (projectiveStepFiltration S n m ((lo η l).toNNReal • windowIndicator η l) E₁ E₂) s)
        ((N.card : ℝ≥0) • fractionalProjectiveStep S n m (N.card : ℝ≥0)⁻¹ ((lo η l).toNNReal • windowIndicator η l) E₁ E₂ s) ≤
      lo η l * (η * √(2 * windowLogWidth η)) := by
  obtain ⟨L⟩ := exists_filtration_representation (D := D) h
  obtain ⟨O, hFirstWitness, -, -⟩ := L.step m
  have hPointwiseCompatibility : IsLocallyUniform (commonRefinement (reducedSubspaceHom p (m + 1) ∘ E₁) (reducedSubspaceHom p (m + 1) ∘ E₂)) := PrimePowerLiftAssembly.joint_uniform_reduce_prime_power_pair hm hm hE
  have hlo : 0 < lo η l := by
    unfold lo
    have := h.scale_at_least_one; have := h.width_lt_one_quarter
    nlinarith
  have hPointwiseFormula : 2 * Real.exp (windowLogWidth η) ≤ (N.card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
    have h4 := h.width_lt_one_quarter
    have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
    unfold windowLogWidth
    rw [Real.exp_log (div_pos (by linarith [h.width_pos]) (by linarith)), NNReal.coe_one, mul_one, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith [h.width_pos]
  have key := SuccessorFiltrationRealization.Lift.interpolated_window_lift_plane_bound h (L.good m) hPointwiseCompatibility N hFirstWitness (α := 1) le_rfl hPointwiseFormula s
  have hNormalizedApproximationBound := key.2.2
  simp only [tsub_self, zero_smul_cone_point, one_smul, box_zero_left, tsub_tsub_cancel_of_le ((inv_node_card_le_one_sub_inv hk).trans tsub_le_self)] at hNormalizedApproximationBound
  have node_prime_approx : projectiveStepFiltration S n m ((lo η l).toNNReal • windowIndicator η l) E₁ E₂ = fun v ↦ (lo η l).toNNReal •
      indexedStep (L.G (m + 1)) ((L.G m).up (m + 1)) (reducedSubspaceHom p (m + 1) ∘ E₁) (reducedSubspaceHom p (m + 1) ∘ E₂) v := by
    funext v
    have hU := (projective_pair_uniform_and_equivalent (p := p) hE v).1
    unfold projectiveStepFiltration projectiveDigitPair indexedStep
    rw [assemble_window_succ_eq_reduced S h hCharacterizingCondition L hm hU.joint_uniform_fst, assemble_window_step_eq_lifted S h hCharacterizingCondition L hm hU.snd, smul_box_distrib,
      reduce_first_projective_coordinate hm, reduce_second_projective_coordinate]
  have hU := (projective_pair_uniform_and_equivalent (p := p) hE s).1
  have hFractionalStepComparison : fractionalProjectiveStep S n m (N.card : ℝ≥0)⁻¹ ((lo η l).toNNReal • windowIndicator η l) E₁ E₂ s =
      (lo η l).toNNReal • indexedStep (fun E ↦ (N.card : ℝ≥0)⁻¹ • (L.G m).up (m + 1) E ⊞₂ (1 - (N.card : ℝ≥0)⁻¹) • L.G (m + 1) E)
          (fun E ↦ (1 - (N.card : ℝ≥0)⁻¹) • (L.G m).up (m + 1) E ⊞₂ (N.card : ℝ≥0)⁻¹ • L.G (m + 1) E)
          (reducedSubspaceHom p (m + 1) ∘ E₁) (reducedSubspaceHom p (m + 1) ∘ E₂) s := by
    unfold fractionalProjectiveStep projectiveDigitPair indexedStep
    rw [assemble_window_mixed_steps_eq S h hCharacterizingCondition L hm (IsLocallyUniform.joint_uniform_fst hU), assemble_window_mixed_steps_eq S h hCharacterizingCondition L hm (IsLocallyUniform.snd hU), ← smul_box_distrib,
      reduce_first_projective_coordinate hm, reduce_second_projective_coordinate]
  rw [node_prime_approx, hFractionalStepComparison, smul_smul]
  set X := realPlaceFourierKernel p N (fun v ↦ (lo η l).toNNReal •
    indexedStep (L.G (m + 1)) ((L.G m).up (m + 1)) (reducedSubspaceHom p (m + 1) ∘ E₁) (reducedSubspaceHom p (m + 1) ∘ E₂) v) s
  set c : ℝ≥0 := (N.card : ℝ≥0) * (lo η l).toNNReal with hc
  have hcpos : 0 < c := mul_pos (by exact_mod_cast (by omega : 0 < N.card)) (Real.toNNReal_pos.mpr hlo)
  have hX : X = c • (c⁻¹ • X) := by rw [smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
  rw [hX, dist_smul_eq_mul_dist]
  have hCardMulLoEq : (c : ℝ) = N.card * lo η l := by
    rw [hc, NNReal.coe_mul, Real.coe_toNNReal _ hlo.le, NNReal.coe_natCast]
  have hIndexScalePositive : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  refine (mul_le_mul_of_nonneg_left hNormalizedApproximationBound c.coe_nonneg).trans_eq ?_
  rw [hCardMulLoEq, div_eq_mul_inv]
  linear_combination lo η l * (η * √(2 * windowLogWidth η)) * mul_inv_cancel₀ hIndexScalePositive.ne'

open FlatWindowPairing in
/-- For an open subset of the digit interval, the real kernel of projective steps equals the cardinality-scaled fractional step with reciprocal split. -/
theorem real_kernel_step_eq_of_open_set (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ openDigitInterval p) (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (s : OnePoint (ZMod p)) :
    realPlaceFourierKernel p N (projectiveStepFiltration S n m (restrictedIdentityWeight U) E₁ E₂) s = (N.card : ℝ≥0) • fractionalProjectiveStep S n m (N.card : ℝ≥0)⁻¹ (restrictedIdentityWeight U) E₁ E₂ s := by
  have h3 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have hε := inv_node_card_le_one_sub_inv hk
  have idempotent_sub_one_mem_prime_pow : (N.card : ℝ≥0)⁻¹ ≤ 1 := hε.trans tsub_le_self
  refine eq_of_norm_sq_le_and_pairing_ge ?_ ?_
  · rw [← split_set_assembly_eq_fractional_step S U idempotent_sub_one_mem_prime_pow s, split_profile_assembly_norm_sq S hW hU.measurableSet hUI hm hε hE (N.card : ℝ≥0) s]
    refine (step_real_kernel_norm_sq_upper S hW hU.measurableSet hUI hm hk hE s).trans_eq ?_
    have : (N.card : ℝ) ≠ 0 := ne_of_gt (by linarith)
    rw [NNReal.coe_sub idempotent_sub_one_mem_prime_pow]
    push_cast
    field_simp
    ring
  have ha : (0 : ℝ) < ((1 - (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) :=
    lt_of_lt_of_le (by rw [NNReal.coe_inv]; exact inv_pos.mpr (by push_cast; linarith)) (NNReal.coe_le_coe.mpr hε)
  set k : ℝ≥0 := (N.card : ℝ≥0)
  set ε : ℝ≥0 := k⁻¹
  set c : ℝ := 2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2
  have hc : 0 < c := by linarith [sq_pos_of_pos ha, sq_nonneg (ε : ℝ), (by positivity : (0 : ℝ) ≤ 2 * m)]
  have hRestrictedComparison : IsIntervalSupportedDigitWeight p (restrictedIdentityWeight U) := is_supported_digit_weight_of_set hW hU.measurableSet hUI
  set ξ := realPlaceFourierKernel p N (projectiveStepFiltration S n m (restrictedIdentityWeight U) E₁ E₂) s with hξ
  set A : ℝ := 12 * radialNorm ξ + 8 with hA
  apply norm_sq_le_pairing_of_approximation (max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)))
  intro t hPositiveOrNonneg hAlmostEverywhereCondition
  obtain ⟨η, Λ, hη, hSeparatedFlatWindows, hsub, hWindowApproximationError⟩ := exists_open_weight_window_approx S.seven_le_prime hU hUI (pow_pos hPositiveOrNonneg 2)
  have hI : ∀ l ∈ Λ, truncateAtLevel η l ⊆ openDigitInterval p := fun l hl ↦ (hsub l hl).trans hUI
  have hPl : ∀ l ∈ Λ, IsIntervalSupportedDigitWeight p (encodedInput η l) := fun l hl ↦ is_supported_digit_weight_scaled_window (hI l hl)
  have hWindowWeightSumSupported : IsIntervalSupportedDigitWeight p (∑ l ∈ Λ, encodedInput η l) := IsIntervalSupportedDigitWeight.joinVal (t := Λ) hPl
  have hP0 : ∀ l, 0 ≤ digitWeightPairing p (encodedInput η l) (encodedInput η l) := fun l ↦ digit_pairing_integral_nonneg _ _
  have hnorm : ∀ γ, IsIntervalSupportedDigitWeight p γ → radialNorm (k • fractionalProjectiveStep S n m ε γ E₁ E₂ s) ^ 2 = (k : ℝ) ^ 2 * c * digitWeightPairing p γ γ := fun γ hγ ↦ by
    rw [radial_norm_smul, mul_pow, ← cone_pairing_self, fractional_step_pairing_eq S hγ hγ hm hε hE s]
    ring
  have hWindowTermPairingLower : ∀ l ∈ Λ, (k : ℝ) ^ 2 * c * digitWeightPairing p (encodedInput η l) (encodedInput η l) -
      A * t * digitWeightPairing p (encodedInput η l) (encodedInput η l) ≤
      conePairing ξ (k • fractionalProjectiveStep S n m ε (encodedInput η l) E₁ E₂ s) := by
    intro l hl
    have embedTransportSlot := hSeparatedFlatWindows.par l hl
    have hle : encodedInput η l ≤ restrictedIdentityWeight U := window_weight_le_set_weight (hsub l hl)
    have hSplitApproximation : IsIntervalSupportedDigitWeight p (restrictedIdentityWeight U - encodedInput η l) := IsIntervalSupportedDigitWeight.subtractProfiles hRestrictedComparison (hPl l hl).1
    have hsplit : projectiveStepFiltration S n m (restrictedIdentityWeight U) E₁ E₂ = fun v ↦
        projectiveStepFiltration S n m (encodedInput η l) E₁ E₂ v ⊞₂ projectiveStepFiltration S n m (restrictedIdentityWeight U - encodedInput η l) E₁ E₂ v := by
      funext v
      rw [← projective_step_add_weight S (hPl l hl) hSplitApproximation hm hE v, add_tsub_cancel_of_le hle]
    have hWindowKernelPerturbationPairing := real_kernel_box_pairing_lower_bound N (projectiveStepFiltration S n m (encodedInput η l) E₁ E₂)
      (projectiveStepFiltration S n m (restrictedIdentityWeight U - encodedInput η l) E₁ E₂) s
    rw [← hsplit, ← hξ] at hWindowKernelPerturbationPairing
    have hZeroOrNonnegativeSum := Finset.sum_nonneg fun v (_ : v ∈ N) ↦ Finset.sum_nonneg fun w (_ : w ∈ N) ↦ projective_step_pairing_nonneg S (hPl l hl) hSplitApproximation hm hE w v
    have hLocalPairingEstimate : dist (realPlaceFourierKernel p N (projectiveStepFiltration S n m (encodedInput η l) E₁ E₂) s)
        (k • fractionalProjectiveStep S n m ε (encodedInput η l) E₁ E₂ s) ≤ lo η l * (η * √(2 * windowLogWidth η)) :=
      window_kernel_dist_fractional_step S embedTransportSlot (hI l hl) hm hk hE s
    have key := pairing_ge_of_dist_le_and_self_le (u := ξ) (by linarith) hLocalPairingEstimate
    have hRequiredEstimate := flat_window_errors_le_self_pairing embedTransportSlot hPositiveOrNonneg hAlmostEverywhereCondition hη.le
    have hTransportedMembership : 0 ≤ windowLogWidth η := by
      rw [← embedTransportSlot.integrals_window_indicator_moments.1]
      exact integral_nonneg fun μ ↦ by positivity
    have hPositiveMultiplicity : 0 ≤ lo η l := by
      unfold lo
      exact mul_nonneg (by linarith [embedTransportSlot.scale_at_least_one]) (by linarith [embedTransportSlot.width_lt_one_quarter])
    have hWindowLowerEndpointLe : lo η l ≤ l := by
      unfold lo
      nlinarith [embedTransportSlot.scale_at_least_one, embedTransportSlot.width_pos]
    have total_error_nonneg : 0 ≤ lo η l * (η * √(2 * windowLogWidth η)) :=
      mul_nonneg hPositiveMultiplicity (mul_nonneg embedTransportSlot.width_pos.le (Real.sqrt_nonneg _))
    have hEndpointUpperComparison : lo η l ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ hPositiveMultiplicity hWindowLowerEndpointLe 2
    have hWindowDistErrorSqLe : (lo η l * (η * √(2 * windowLogWidth η))) ^ 2 ≤ 2 * (η * l) ^ 2 * windowLogWidth η := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
      linarith [mul_le_mul_of_nonneg_right hEndpointUpperComparison (mul_nonneg (sq_nonneg η) (by linarith : 0 ≤ 2 * windowLogWidth η))]
    have hδ : lo η l * (η * √(2 * windowLogWidth η)) ≤ 4 * t * digitWeightPairing p (encodedInput η l) (encodedInput η l) :=
      ((le_abs_self _).trans (Real.abs_le_sqrt hWindowDistErrorSqLe)).trans hRequiredEstimate.1
    have hδ2 := hWindowDistErrorSqLe.trans hRequiredEstimate.2
    have h1 := mul_le_mul_of_nonneg_left hδ (radial_norm_nonneg ξ)
    have hNormPreservation := hnorm _ (hPl l hl)
    rw [hA]
    linarith
  have hPairingSumUpperBound : ∑ l ∈ Λ, conePairing ξ (k • fractionalProjectiveStep S n m ε (encodedInput η l) E₁ E₂ s) ≤
      conePairing ξ (k • fractionalProjectiveStep S n m ε (∑ l ∈ Λ, encodedInput η l) E₁ E₂ s) := by
    simp_rw [cone_pairing_smul_right]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_pairing_le_fractional_step_sum S Λ (γ := fun l ↦ encodedInput η l) hPl hm idempotent_sub_one_mem_prime_pow hE ξ s) (NNReal.coe_nonneg k)
  have hUniformPointwiseBound : ((k : ℝ) ^ 2 * c - A * t) * ∑ l ∈ Λ, digitWeightPairing p (encodedInput η l) (encodedInput η l) ≤
      conePairing ξ (k • fractionalProjectiveStep S n m ε (∑ l ∈ Λ, encodedInput η l) E₁ E₂ s) := by
    refine Eq.trans_le ?_ ((Finset.sum_le_sum hWindowTermPairingLower).trans hPairingSumUpperBound)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hS0 : 0 ≤ ∑ l ∈ Λ, digitWeightPairing p (encodedInput η l) (encodedInput η l) :=
    Finset.sum_nonneg fun l _ ↦ hP0 l
  refine ⟨k • fractionalProjectiveStep S n m ε (∑ l ∈ Λ, encodedInput η l) E₁ E₂ s, ?_, ?_⟩
  ·
    rw [dist_scale_cone_points]
    have hd : dist (fractionalProjectiveStep S n m ε (∑ l ∈ Λ, encodedInput η l) E₁ E₂ s)
        (fractionalProjectiveStep S n m ε (restrictedIdentityWeight U) E₁ E₂ s) ≤ √c * t := by
      rw [dist_comm]
      refine (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg c) hPositiveOrNonneg.le)).1 ?_
      rw [fractional_projective_step_dist_sq S hRestrictedComparison hWindowWeightSumSupported hm idempotent_sub_one_mem_prime_pow hE s, mul_pow, Real.sq_sqrt hc.le]
      exact mul_le_mul_of_nonneg_left hWindowApproximationError.le hc.le
    exact (mul_le_mul_of_nonneg_left hd k.2).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hPositiveOrNonneg.le)
  ·
    rw [hnorm _ hWindowWeightSumSupported, disjoint_window_sum_self_pairing hSeparatedFlatWindows hI]
    refine le_trans ?_ hUniformPointwiseBound
    have hAuxiliaryScaleInequality : 0 < (k : ℝ) ^ 2 * c := by positivity
    have hC : A / ((k : ℝ) ^ 2 * c) ≤ max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)) := le_max_right _ _
    rw [div_le_iff₀ hAuxiliaryScaleInequality] at hC
    have hScaleLeThreshold := mul_le_mul_of_nonneg_right hC hPositiveOrNonneg.le
    have hCS := mul_le_mul_of_nonneg_right hScaleLeThreshold hS0
    nlinarith

/-- A measurable subset of the digit interval has an open superset inside the interval with arbitrarily small excess logarithmic measure. -/
theorem exists_open_digit_superset_small_diff (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ V, IsOpen V ∧ U ⊆ V ∧ V ⊆ openDigitInterval p ∧ (logDigitMeasure p).real (V \ U) < ρ := by
  haveI := ProjectorDecomposition.log_digit_measure_finite (p := p)
  obtain ⟨V₀, hMeasurableSetSubsetOpen, hOpenNeighborhood, -, hlt⟩ :=
    hU.exists_isOpen_diff_lt (μ := logDigitMeasure p) (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr hρ).ne'
  exact ⟨V₀ ∩ openDigitInterval p, hOpenNeighborhood.inter isOpen_Ioo, fun x hx ↦ ⟨hMeasurableSetSubsetOpen hx, hUI hx⟩, Set.inter_subset_right,
    ENNReal.toReal_lt_of_lt_ofReal ((measure_mono (Set.diff_subset_diff_left Set.inter_subset_left)).trans_lt hlt)⟩

theorem set_digit_weight_dist_sq_le_measure (hW : HasExplicitDigitIntervalCriteria) {U V : Set ℝ} (hU : MeasurableSet U) (hV : MeasurableSet V) (hUV : U ⊆ V)
    (hOuterSetSubsetDigitInterval : V ⊆ openDigitInterval p) :
    digitWeightDistSq p (restrictedIdentityWeight V) (restrictedIdentityWeight U) ≤ (p : ℝ) ^ 2 * (logDigitMeasure p).real (V \ U) := by
  haveI := ProjectorDecomposition.log_digit_measure_finite (p := p)
  unfold digitWeightDistSq
  rw [show (p : ℝ) ^ 2 * (logDigitMeasure p).real (V \ U) = ∫ μ, (V \ U).indicator (fun _ ↦ (p : ℝ) ^ 2) μ ∂logDigitMeasure p by
    rw [integral_indicator_const _ (hV.diff hU), smul_eq_mul, mul_comm]]
  refine integral_mono_of_nonneg (.of_forall fun μ ↦ sq_nonneg _) ((integrable_const _).indicator (hV.diff hU)) (.of_forall fun μ ↦ ?_)
  by_cases hμU : μ ∈ U
  · simp [restrictedIdentityWeight, hμU, hUV hμU]
  by_cases hμV : μ ∈ V
  · have h1 := hOuterSetSubsetDigitInterval hμV
    rw [Set.indicator_of_mem (show μ ∈ V \ U from ⟨hμV, hμU⟩)]
    simp only [restrictedIdentityWeight, Set.indicator_of_mem hμV, Set.indicator_of_notMem hμU, Real.coe_toNNReal _ (by linarith [h1.1] : 0 ≤ μ), NNReal.coe_zero, sub_zero]
    nlinarith [h1.1, h1.2]
  · simp [restrictedIdentityWeight, hμU, hμV]

end ShuktaAnalysis.Cone
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

/-- For a measurable digit set, the real kernel of adjacent cutoff assemblies equals the cardinality-scaled split-profile assembly. -/
theorem real_kernel_step_eq_of_measurable_set (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (s : OnePoint (ZMod p)) :
    realPlaceFourierKernel p N (fun v ↦ projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v) s =
      (N.card : ℝ≥0) • projectiveDigitPair S n (upperSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s := by
  have idempotent_sub_one_mem_prime_pow : (N.card : ℝ≥0)⁻¹ ≤ 1 := (inv_node_card_le_one_sub_inv hk).trans tsub_le_self
  have hAdmissibleWeightBound := is_supported_digit_weight_of_set hW hU hUI
  rw [split_set_assembly_eq_fractional_step S U idempotent_sub_one_mem_prime_pow s]
  show realPlaceFourierKernel p N (projectiveStepFiltration S n m (restrictedIdentityWeight U) E₁ E₂) s = _
  refine eq_of_forall_dist_le fun δ hδ ↦ ?_
  set ρ : ℝ := (δ / (2 * N.card)) ^ 2 / (2 * m + 2) with hρd
  have hρ : 0 < ρ := by positivity
  have hp0 : (0 : ℝ) < (p : ℝ) ^ 2 := by
    have := (Fact.out : p.Prime).pos
    positivity
  obtain ⟨V, hVo, hUV, hVI, hVU⟩ := exists_open_digit_superset_small_diff hW hU hUI (div_pos hρ hp0)
  have hd := set_digit_weight_dist_sq_le_measure hW hU hVo.measurableSet hUV hVI
  rw [lt_div_iff₀ hp0] at hVU
  have hV := is_supported_digit_weight_of_set hW hVo.measurableSet hVI
  have hb : 0 ≤ δ / (2 * N.card) := by positivity
  have hR : (2 * m + 2) * ρ = (δ / (2 * N.card)) ^ 2 := by
    rw [hρd]
    field_simp
  have h0 : 0 ≤ digitWeightDistSq p (restrictedIdentityWeight V) (restrictedIdentityWeight U) := integral_nonneg fun _ ↦ sq_nonneg _
  have e1 : ((1 - (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (by exact_mod_cast tsub_le_self)
  have e2 : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (by exact_mod_cast idempotent_sub_one_mem_prime_pow)
  have node : ∀ v, dist (projectiveStepFiltration S n m (restrictedIdentityWeight U) E₁ E₂ v) (projectiveStepFiltration S n m (restrictedIdentityWeight V) E₁ E₂ v) ≤ δ / (2 * N.card) := fun v ↦ by
    refine (sq_le_sq₀ dist_nonneg hb).1 ?_
    rw [dist_comm, projective_step_dist_sq S hV hAdmissibleWeightBound hm hE v, ← hR]
    nlinarith
  have hF : dist (fractionalProjectiveStep S n m (N.card : ℝ≥0)⁻¹ (restrictedIdentityWeight V) E₁ E₂ s)
      (fractionalProjectiveStep S n m (N.card : ℝ≥0)⁻¹ (restrictedIdentityWeight U) E₁ E₂ s) ≤ δ / (2 * N.card) := by
    refine (sq_le_sq₀ dist_nonneg hb).1 ?_
    rw [fractional_projective_step_dist_sq S hV hAdmissibleWeightBound hm idempotent_sub_one_mem_prime_pow hE s, ← hR]
    nlinarith
  refine (dist_triangle _ (realPlaceFourierKernel p N (projectiveStepFiltration S n m (restrictedIdentityWeight V) E₁ E₂) s) _).trans ?_
  calc _ ≤ ∑ _v ∈ N, δ / (2 * N.card) + (N.card : ℝ≥0) * (δ / (2 * N.card)) := by
        refine add_le_add ((ProjectiveDigit.dist_fiber_le_sum_dist N s).trans (Finset.sum_le_sum fun v _ ↦ node v)) ?_
        rw [real_kernel_step_eq_of_open_set S hW hVo hVI hm hk hE s, dist_scale_cone_points]
        exact mul_le_mul_of_nonneg_left hF (NNReal.coe_nonneg _)
    _ = δ := by
        rw [Finset.sum_const, nsmul_eq_mul, NNReal.coe_natCast]
        field_simp
        ring

end ShuktaAnalysis.Cone
namespace ShuktaAnalysis.Cone.FractionalStepPairings
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone

variable {p : ℕ} [Fact p.Prime] {U : Set ℝ}

theorem restrict_set_digit_weight_of_subset (hUI : U ⊆ openDigitInterval p) : restrictToDigitInterval p (restrictedIdentityWeight U) = restrictedIdentityWeight U :=
  restrict_supported_digit_weight fun _ hμ ↦ digit_weight_profile_comparison fun h ↦ hμ (hUI h)

theorem restrict_digit_interval_smul (c : ℝ≥0) (γ : ℝ → ℝ≥0) : restrictToDigitInterval p (c • γ) = c • restrictToDigitInterval p γ := by
  funext μ
  by_cases hμ : μ ∈ openDigitInterval p <;> simp [restrictToDigitInterval, hμ]

/-- Pairing two profiles built from fixed weights factors into the sum of their scalar coefficient products and the pairing of the restricted weights. -/
theorem profile_pairing_smul_weights_eq_sum (hUI : U ⊆ openDigitInterval p) (n : ℕ) {f g : ℕ → ℝ → ℝ≥0} (cf cg : ℕ → ℝ≥0) (hf : ∀ i, f i = cf i • restrictedIdentityWeight U)
    (hg : ∀ i, g i = cg i • restrictedIdentityWeight U) :
    limitTowerPairing p n f g = (∑ i ∈ Finset.range n, (cf i * cg i : ℝ)) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := by
  simp only [limitTowerPairing, Finset.sum_mul, hf, hg, restrict_digit_interval_smul, restrict_set_digit_weight_of_subset hUI, digit_weight_pairing_smul_both]

theorem set_weight_measurable_and_le_prime (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) :
    Measurable (restrictedIdentityWeight U) ∧ ∀ μ, restrictedIdentityWeight U μ ≤ (p : ℝ≥0) :=
  ⟨measurable_real_toNNReal.indicator hU, fun _ ↦ Set.indicator_apply_le' (fun hμ ↦ Real.toNNReal_le_iff_le_coe.2 (by exact_mod_cast (hUI hμ).2.le)) fun _ ↦ zero_le⟩

/-- Antitone coefficients bounded by one and vanishing past the depth give a bounded decreasing profile when applied to a measurable set weight. -/
theorem bounded_decreasing_of_antitone_coeffs (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {n : ℕ} {f : ℕ → ℝ → ℝ≥0} (cf : ℕ → ℝ≥0)
    (hf : ∀ i, f i = cf i • restrictedIdentityWeight U) (hc1 : ∀ i, cf i ≤ 1) (hUniformFamilyEstimate : ∀ i, cf (i + 1) ≤ cf i)
    (hz : ∀ i, n ≤ i → cf i = 0) : IsBoundedDecreasingDigitProfile n f := by
  obtain ⟨hmeas, hComparisonUpperBound⟩ := set_weight_measurable_and_le_prime hU hUI
  refine ⟨fun i ↦ ?_, ⟨p, fun i μ ↦ ?_⟩, fun i μ ↦ ?_, fun i hi ↦ ?_⟩ <;> simp only [hf, Pi.smul_apply, smul_eq_mul]
  · exact hmeas.const_smul _
  · exact (mul_le_of_le_one_left zero_le (hc1 i)).trans (hComparisonUpperBound μ)
  · exact mul_le_mul_of_nonneg_right (hUniformFamilyEstimate i) zero_le
  · rw [hz i hi, zero_smul]

theorem sum_cutoff_coeff_products_eq {m n : ℕ} (hm : m < n) (x₀ x₁ y₀ y₁ : ℝ≥0) :
    ∑ i ∈ Finset.range n, (((if i < m then x₀ else if i = m then x₁ else 0 : ℝ≥0) : ℝ) *
      ((if i < m then y₀ else if i = m then y₁ else 0 : ℝ≥0) : ℝ)) = m * ((x₀ : ℝ) * y₀) + (x₁ : ℝ) * y₁ := by
  rw [← sum_cutoff_profile_eq_mul_add hm]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

theorem step_succ_set_weight_cutoff_coeff (m i : ℕ) :
    buildLocalModel (m + 1) (restrictedIdentityWeight U) i = (if i < m then 1 else if i = m then 1 else 0 : ℝ≥0) • restrictedIdentityWeight U := by
  unfold buildLocalModel
  split_ifs <;> first | omega | simp

theorem step_set_weight_cutoff_coeff (m i : ℕ) :
    buildLocalModel m (restrictedIdentityWeight U) i = (if i < m then 1 else if i = m then 0 else 0 : ℝ≥0) • restrictedIdentityWeight U := by
  unfold buildLocalModel
  split_ifs <;> first | omega | simp

theorem upper_split_profile_cutoff_coeff (m : ℕ) (ε : ℝ≥0) (i : ℕ) :
    upperSplitDigitProfile U m ε i = (if i < m then 1 else if i = m then 1 - ε else 0 : ℝ≥0) • restrictedIdentityWeight U := by
  unfold upperSplitDigitProfile
  split_ifs <;> first | omega | simp

theorem lower_split_profile_cutoff_coeff (m : ℕ) (ε : ℝ≥0) (i : ℕ) :
    lowerSplitDigitProfile U m ε i = (if i < m then 1 else if i = m then ε else 0 : ℝ≥0) • restrictedIdentityWeight U := by
  unfold lowerSplitDigitProfile
  split_ifs <;> first | omega | simp

theorem bounded_decreasing_of_cutoff_coeffs (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m n : ℕ} (hm : m < n) {f : ℕ → ℝ → ℝ≥0}
    (x₁ : ℝ≥0) (hx : x₁ ≤ 1) (hf : ∀ i, f i = (if i < m then 1 else if i = m then x₁ else 0 : ℝ≥0) • restrictedIdentityWeight U) :
    IsBoundedDecreasingDigitProfile n f := by
  refine bounded_decreasing_of_antitone_coeffs hU hUI _ hf (fun i ↦ ?_) (fun i ↦ ?_) (fun i hi ↦ ?_) <;> split_ifs <;> first | omega | simp [hx]

open CompleteCAT0Space PolynomialFiltrations

variable {N : Finset (OnePoint (ZMod p))}

theorem inv_projective_card_mul_card (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ * N.card = 1 :=
  inv_mul_cancel₀ (by exact_mod_cast (show N.card ≠ 0 by omega))

theorem inv_projective_card_le_one (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ ≤ 1 :=
  (inv_node_card_le_one_sub_inv hk).trans tsub_le_self

theorem inv_card_le_complement_of_three_le (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ :=
  inv_node_card_le_one_sub_inv hk

theorem cutoff_profile_le_of_coeff_le {m : ℕ} {f g : ℕ → ℝ → ℝ≥0} {x₀ x₁ y₀ y₁ : ℝ≥0}
    (hf : ∀ i, f i = (if i < m then x₀ else if i = m then x₁ else 0 : ℝ≥0) • restrictedIdentityWeight U)
    (hg : ∀ i, g i = (if i < m then y₀ else if i = m then y₁ else 0 : ℝ≥0) • restrictedIdentityWeight U) (h₀ : x₀ ≤ y₀) (h₁ : x₁ ≤ y₁) :
    ∀ i μ, f i μ ≤ g i μ := by
  intro i μ
  simp only [hf, hg, Pi.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by split_ifs <;> first | assumption | exact le_rfl) zero_le

variable {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n m : ℕ} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

/-- At the same point the step and its reciprocal-cardinality split pair to an explicit multiple of the set-weight self-pairing. -/
theorem step_split_pairing_eq (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (v : OnePoint (ZMod p)) :
    conePairing (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v)
             (projectiveDigitPair S n (upperSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v) =
      (2 * m + 1 - (N.card : ℝ)⁻¹) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := by
  have idempotent_sub_one_mem_prime_pow := inv_projective_card_le_one hk
  have hb := bounded_decreasing_of_cutoff_coeffs hU hUI hm 1 le_rfl (step_succ_set_weight_cutoff_coeff m)
  have he := bounded_decreasing_of_cutoff_coeffs hU hUI hm 0 (zero_le') (step_set_weight_cutoff_coeff m)
  have hB := bounded_decreasing_of_cutoff_coeffs hU hUI hm (1 - (N.card : ℝ≥0)⁻¹) tsub_le_self (upper_split_profile_cutoff_coeff m _)
  have hPointwiseCompatibility := bounded_decreasing_of_cutoff_coeffs hU hUI hm (N.card : ℝ≥0)⁻¹ idempotent_sub_one_mem_prime_pow (lower_split_profile_cutoff_coeff m _)
  have h1 := cutoff_profile_le_of_coeff_le (step_set_weight_cutoff_coeff (U := U) m) (step_succ_set_weight_cutoff_coeff (U := U) m) le_rfl (zero_le')
  have h2 := cutoff_profile_le_of_coeff_le (lower_split_profile_cutoff_coeff (U := U) m (N.card : ℝ≥0)⁻¹) (upper_split_profile_cutoff_coeff (U := U) m _) le_rfl (inv_card_le_complement_of_three_le hk)
  rw [pairing_projective_digit_pair_same S hb hB he hPointwiseCompatibility (fun i μ _ ↦ h1 i μ) (fun i μ _ ↦ h2 i μ) hE,
    profile_pairing_smul_weights_eq_sum hUI n _ _ (step_succ_set_weight_cutoff_coeff m) (upper_split_profile_cutoff_coeff m _), profile_pairing_smul_weights_eq_sum hUI n _ _ (step_set_weight_cutoff_coeff m) (lower_split_profile_cutoff_coeff m _),
    sum_cutoff_coeff_products_eq hm, sum_cutoff_coeff_products_eq hm, NNReal.coe_sub idempotent_sub_one_mem_prime_pow]
  push_cast
  ring

/-- The reciprocal-cardinality split gives an explicit squared norm coefficient multiplying the set-weight self-pairing. -/
theorem inv_card_split_assembly_norm_sq (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (s : OnePoint (ZMod p)) :
    radialNorm (projectiveDigitPair S n (upperSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) ^ 2 =
      (2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := by
  have idempotent_sub_one_mem_prime_pow := inv_projective_card_le_one hk
  have hB := bounded_decreasing_of_cutoff_coeffs hU hUI hm (1 - (N.card : ℝ≥0)⁻¹) tsub_le_self (upper_split_profile_cutoff_coeff m _)
  have hPointwiseCompatibility := bounded_decreasing_of_cutoff_coeffs hU hUI hm (N.card : ℝ≥0)⁻¹ idempotent_sub_one_mem_prime_pow (lower_split_profile_cutoff_coeff m _)
  have h2 := cutoff_profile_le_of_coeff_le (lower_split_profile_cutoff_coeff (U := U) m (N.card : ℝ≥0)⁻¹) (upper_split_profile_cutoff_coeff (U := U) m _) le_rfl (inv_card_le_complement_of_three_le hk)
  rw [← cone_pairing_self, pairing_projective_digit_pair_same S hB hB hPointwiseCompatibility hPointwiseCompatibility (fun i μ _ ↦ h2 i μ) (fun i μ _ ↦ h2 i μ) hE,
    profile_pairing_smul_weights_eq_sum hUI n _ _ (upper_split_profile_cutoff_coeff m _) (upper_split_profile_cutoff_coeff m _), profile_pairing_smul_weights_eq_sum hUI n _ _ (lower_split_profile_cutoff_coeff m _) (lower_split_profile_cutoff_coeff m _),
    sum_cutoff_coeff_products_eq hm, sum_cutoff_coeff_products_eq hm, NNReal.coe_sub idempotent_sub_one_mem_prime_pow]
  push_cast
  ring

/-- The prime-point evaluation of the complex step kernel is the cardinality-scaled split-profile assembly. -/
theorem complex_step_kernel_eval_split (hW : HasExplicitDigitIntervalCriteria) (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (v : OnePoint (ZMod p)) :
    (primePointComplexFourierKernel N fun v ↦ projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v).evaluationFiber (primePointEmbedding (K := PrimeFieldClosure p) p v) = (N.card : ℝ≥0) • projectiveDigitPair S n (upperSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v := by
  rw [prime_point_complex_kernel_eval, real_kernel_step_eq_of_measurable_set S hW hU hUI hm hk hE v]

/-- The squared norm of the complex step kernel is the cardinality squared times the explicitly evaluated split-step energy. -/
theorem complex_step_kernel_norm_sq (hW : HasExplicitDigitIntervalCriteria) (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) :
    radialNorm (primePointComplexFourierKernel N fun v ↦ projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v) ^ 2 = (N.card : ℝ) ^ 2 *
      ((2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U)) := by
  rw [← CompletedFamilyFiltration.norm_completed_filtration_eval _ (primePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p))), complex_step_kernel_eval_split S hW hU hUI hm hk hE,
    radial_norm_smul, mul_pow, inv_card_split_assembly_norm_sq S hU hUI hm hk hE]
  push_cast
  ring

/-- Computes the slope pairing of the complex step kernel with the step filtration at an embedded prime point. -/
theorem step_kernel_slope_pairing_at_point (hW : HasExplicitDigitIntervalCriteria) (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (v : OnePoint (ZMod p)) :
    CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v) (primePointComplexFourierKernel N fun v ↦ projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v) ≤
      (N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U)) := by
  refine (CompletedFamilyFiltration.slope_pairing_le_fiber_pairing _ _ _).trans_eq ?_
  rw [complex_step_kernel_eval_split S hW hU hUI hm hk hE, cone_pairing_smul_right, step_split_pairing_eq S hU hUI hm hk hE]
  push_cast
  ring

/-- The defect of the complex step kernel equals the sum of the slope pairings at its embedded prime points. -/
theorem complex_step_kernel_defect_eq_sum :
    (primePointComplexFourierKernel N fun v ↦ projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v).degreeDefect = ∑ v ∈ N, CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v) (primePointComplexFourierKernel N fun v ↦ projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v) - radialNorm (primePointComplexFourierKernel N fun v ↦ projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v) ^ 2 := by
  have h := (prime_point_complex_kernel_properties N fun v ↦ projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v).eq
  unfold CompletedFamilyFiltration.divisorDegree at h
  rw [Finset.sum_map] at h
  simp only [ProjectiveDigit.invFun_prime_field_point_apply] at h
  linarith

end ShuktaAnalysis.Cone.FractionalStepPairings
namespace ShuktaAnalysis.Cone.ProjectiveAssemblySupport
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D)
  {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

theorem IsFixedOverVariable.fixed_projective_profile_assembly (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (v : OnePoint (ZMod p)) : IsFixedOverVariable (commonRefinement E₁ E₂) (projectiveDigitPair S n a c E₁ E₂ v) := by
  have hl := (projective_pair_uniform_and_equivalent (p := p) hE v).1
  refine EntropyProjection.stabilizer_fixed_box ((assemble_prime_power_eq_reduction S ha le_rfl hl.joint_uniform_fst).1.mono fun ω ω' h ↦ ?_)
    ((assemble_prime_power_eq_reduction S hc le_rfl hl.snd).1.mono fun ω ω' h ↦ ?_) <;>
    simp only [commonRefinement, Prod.mk.injEq] at h <;> cases v <;> simp [projectiveLinearDigit, projectiveComplementDigit, h]

end ShuktaAnalysis.Cone.ProjectiveAssemblySupport
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations CompletedFamilyFiltration

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] (η : FrobeniusFamilyFiltration p W.M) (s : OnePoint (PrimeFieldClosure p))

theorem slope_pairing_smul_of_fibers_fixed {g : DigitRenamingGroup} (hg : ∀ s', g • η.evaluationFiber s' = η.evaluationFiber s') (z : W.M.F) :
    asymptoticJetPairing s (g • z) η = asymptoticJetPairing s z η := by
  have hη : η.hom (W.act.hom g) (W.subspace_action_preserves_rank g Unit) = η :=
    completed_filtration_ext_eval _ _ fun s' ↦ by rw [hom_evaluation_fiber]; exact hg s'
  conv_lhs => rw [← hη]
  exact slope_pairing_map_eq η s z (W.act.hom g) (W.subspace_action_preserves_rank g Unit)

theorem slope_pairing_superlevel_convex (a : ℝ) : IsGeodesicConvex {w : W.M.F | a ≤ asymptoticJetPairing s w η} := fun x hx y hy t ht ↦
  le_trans (by nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 (show a ≤ _ from hx)), mul_nonneg ht.1 (sub_nonneg.2 (show a ≤ _ from hy))])
    (slope_pairing_has_pairing_properties η s x y t ht)

/-- Self-comparison of an equivariant replication family implies that its constant lift pairs nonnegatively with the kernel fixed by a local input. -/
theorem replication_lift_pairing_nonneg {Δ Γ : Type} [Fintype Γ] [AddCommGroup Γ] {T : DigitSampleSpace → Δ} (hT : Loc T) (hη : ∀ s', IsFixedOverVariable T (η.evaluationFiber s'))
    {R : (DigitSampleSpace → Γ) → W.M.F} (hR : IsEquivariantReplicationFamily R) (hAggregateEquality : Le R R) {E : DigitSampleSpace → Γ} (hE : IsLocallyUniform E) :
    0 ≤ conePairing (CompletedFamilyFiltration.constantLift _ (R E)) η := by
  haveI : Infinite (OnePoint (PrimeFieldClosure p)) := Infinite.of_injective _ OnePoint.coe_injective
  refine ge_of_tendsto (tendsto_eval_inner_cofinite _ η) (.of_forall fun s' ↦ ?_)
  rw [eval_const_filtration]
  exact pairing_invariant_nonneg_of_self_le hR hAggregateEquality hE ((hη s').fixed_over_finite_digits_of_local hT)

/-- For a local input fixing the kernel fibers, projection onto its fixed locus increases the slope pairing of a supported filtration. -/
theorem slope_pairing_le_local_projection {Δ Γ : Type} {T : DigitSampleSpace → Δ} {A : DigitSampleSpace → Γ} (hT : Loc T) (hA : Loc A) (hη : ∀ s', IsFixedOverVariable T (η.evaluationFiber s'))
    {u : W.M.F} (hu : IsFixedOverVariable (commonRefinement A T) u) : asymptoticJetPairing s u η ≤ asymptoticJetPairing s (projFixedOverVariable T u) η := by
  obtain ⟨I₁, hI₁⟩ := hA
  obtain ⟨I₂, hI₂⟩ := hT
  refine StabilizerProjection.proj_stabilizer_mem_of_orbit_mem (I₀ := ∅) (Finset.disjoint_empty_right _) (hI₂.mono (Finset.coe_subset.2 Finset.subset_union_right))
    (hu.fixed_off_of_depends_on (I := I₁ ∪ I₂) fun x y hxy ↦ Prod.ext (hI₁ fun i hi ↦ hxy i (Finset.mem_union_left _ hi)) (hI₂ fun i hi ↦ hxy i (Finset.mem_union_right _ hi)))
    (A := {w | asymptoticJetPairing s u η ≤ asymptoticJetPairing s w η})
    ⟨isClosed_le continuous_const (LipschitzWith.continuous (K := (radialNorm η).toNNReal) (LipschitzWith.of_dist_le_mul fun z z' ↦ ?_)), slope_pairing_superlevel_convex η s _, u, Set.mem_setOf.2 le_rfl⟩
    fun g J hg _ _ ↦ Set.mem_setOf.2 (slope_pairing_smul_of_fibers_fixed η s (fun s' ↦ hη s' g hg) u).ge
  have h2 := slope_pairing_sub_le_dist_mul_norm η s z' z
  rw [dist_comm z' z] at h2
  rw [Real.dist_eq, abs_le, Real.coe_toNNReal _ (radial_norm_nonneg η)]
  constructor <;> linarith [slope_pairing_sub_le_dist_mul_norm η s z z']

/-- For independent input and remainder variables, the slope pairing is monotone under the comparison of equivariant replication families. -/
theorem slope_pairing_le_of_replication_order {Δ Γ Θ : Type} [Fintype Γ] [AddCommGroup Γ] {T : DigitSampleSpace → Δ} (hT : Loc T) (hη : ∀ s', IsFixedOverVariable T (η.evaluationFiber s'))
    {L : DigitSampleSpace → Γ} {Y : DigitSampleSpace → Θ} (hL : IsLocallyUniform L) (hReferenceIndependence : Indep L Y) (hFirstCoordinateFactorsThroughTest : IsDeterminedBy L T) (hSecondCoordinateControl : IsDeterminedBy Y T)
    {x R : (DigitSampleSpace → Γ) → W.M.F} (hx : IsEquivariantReplicationFamily x) (hR : IsEquivariantReplicationFamily R) (hxR : IsEquivariantReplicationFamily fun E ↦ x E ⊞₂ R E) (hle : Le x R)
    (hAggregateEquality : Le R R) {z' : W.M.F} (hz' : IsNonpositiveOnFixedPoints z') (hIndependentRemainderFixed : IsFixedOverVariable Y z') :
    CompletedFamilyFiltration.asymptoticJetPairing s (x L ⊞₂ z') η ≤ CompletedFamilyFiltration.asymptoticJetPairing s (R L ⊞₂ z') η := by
  have hfix : ∀ {correctionSampleType : Type} {Z : DigitSampleSpace → correctionSampleType} {u v : W.M.F}, IsFixedOverVariable Z u → IsFixedOverVariable Z v → IsFixedOverVariable Z (u ⊞₂ v) :=
    fun hu hv ↦ (fixed_over_variable_is_closed_cone _).1.box _ hu _ hv
  obtain ⟨A, hA, hScaledSizeLeGroupCard⟩ := exists_uniform_indep_of_local Γ hT
  have hPairFactorsThroughTestInput : IsDeterminedBy (commonRefinement L Y) T := fun ω ω' h ↦ Prod.ext (hFirstCoordinateFactorsThroughTest ω ω' h) (hSecondCoordinateControl ω ω' h)
  have hReferenceRelation : Indep A L := hScaledSizeLeGroupCard.mono (fun _ _ h ↦ h) hFirstCoordinateFactorsThroughTest
  have hAugmentedPairIndependentOfRemainder : Indep (commonRefinement A L) Y := ((hScaledSizeLeGroupCard.mono (fun _ _ h ↦ h) hPairFactorsThroughTestInput).box_assoc_on_compatible_points hReferenceIndependence).1
  have hDifferenceAndBaseUniform : IsLocallyUniform (commonRefinement (fun ω ↦ L ω + -A ω) A) := (locally_uniform_pair_iff.2 ⟨hL, hA, hReferenceRelation.symm⟩).joint_uniform_add_fiberwise fun a ↦ -a
  have hDifferenceCoordinateUniform : IsLocallyUniform (fun ω ↦ L ω + -A ω) := hDifferenceAndBaseUniform.joint_uniform_fst
  have hV : ∀ {u : W.M.F}, IsFixedOverVariable A u → IsFixedOverVariable (commonRefinement A L) u := fun h ↦ h.mono fun _ _ h ↦ congrArg Prod.fst h
  have hFixedByLeftOfJointPair : ∀ {u : W.M.F}, IsFixedOverVariable L u → IsFixedOverVariable (commonRefinement A L) u := fun h ↦ h.mono fun _ _ h ↦ congrArg Prod.snd h
  have hDifferenceFixedByJointPair : ∀ {u : W.M.F}, IsFixedOverVariable (fun ω ↦ L ω + -A ω) u → IsFixedOverVariable (commonRefinement A L) u := fun h ↦
    h.mono fun ω ω' h ↦ congrArg (fun q : Γ × Γ ↦ q.2 + -q.1) h
  have hTestCont := hR.eqv.idempotent_fixes_image hDifferenceCoordinateUniform
  have planeQuantizationCutoff := hR.replication_bound _ hDifferenceCoordinateUniform
  have e1 : x L ⊞₂ R (fun ω ↦ L ω + -A ω) = x A ⊞₂ R (fun ω ↦ L ω + -A ω) := by
    simpa using hle A (fun ω ↦ L ω + -A ω) hDifferenceAndBaseUniform.swap
  have e2 : R L ⊞₂ R A = R (fun ω ↦ L ω + -A ω) ⊞₂ R A := by
    simpa using hAggregateEquality (fun ω ↦ L ω + -A ω) A hDifferenceAndBaseUniform
  have s1 := slope_pairing_add_le_box η s (x L ⊞₂ z') (R fun ω ↦ L ω + -A ω)
  have p1 := replication_lift_pairing_nonneg η hT hη hR hAggregateEquality hDifferenceCoordinateUniform
  have r1 : (x L ⊞₂ z') ⊞₂ R (fun ω ↦ L ω + -A ω) = z' ⊞₂ (x A ⊞₂ R fun ω ↦ L ω + -A ω) := by
    rw [cone_box_comm (x L) z', ← (box_dist_assoc_of_indep hAugmentedPairIndependentOfRemainder.symm hz' hIndependentRemainderFixed (hFixedByLeftOfJointPair (hx.eqv.idempotent_fixes_image hL)) (hDifferenceFixedByJointPair hTestCont)).2, e1]
  have s2 := slope_pairing_add_le_box η s (z' ⊞₂ (x A ⊞₂ R fun ω ↦ L ω + -A ω)) (R A)
  have p2 := replication_lift_pairing_nonneg η hT hη hR hAggregateEquality hA
  have r2 : (z' ⊞₂ (x A ⊞₂ R fun ω ↦ L ω + -A ω)) ⊞₂ R A = (x A ⊞₂ R A) ⊞₂ (z' ⊞₂ R L) := by
    rw [← (box_dist_assoc_of_indep hAugmentedPairIndependentOfRemainder.symm hz' hIndependentRemainderFixed (hfix (hV (hx.eqv.idempotent_fixes_image hA)) (hDifferenceFixedByJointPair hTestCont)) (hV (hR.eqv.idempotent_fixes_image hA))).2,
      cone_box_comm (x A), ← (box_dist_assoc_of_indep hDifferenceAndBaseUniform.indep_generated_of_disjoint_supports planeQuantizationCutoff hTestCont (hx.eqv.idempotent_fixes_image hA) (hR.eqv.idempotent_fixes_image hA)).2,
      cone_box_comm (x A) (R A), (box_dist_assoc_of_indep hDifferenceAndBaseUniform.indep_generated_of_disjoint_supports planeQuantizationCutoff hTestCont (hR.eqv.idempotent_fixes_image hA) (hx.eqv.idempotent_fixes_image hA)).2, ← e2,
      ← (box_dist_assoc_of_indep hReferenceRelation.symm (hR.replication_bound _ hL) (hR.eqv.idempotent_fixes_image hL) (hR.eqv.idempotent_fixes_image hA) (hx.eqv.idempotent_fixes_image hA)).2,
      (box_dist_assoc_of_indep hAugmentedPairIndependentOfRemainder.symm hz' hIndependentRemainderFixed (hFixedByLeftOfJointPair (hR.eqv.idempotent_fixes_image hL)) (hV (hfix (hR.eqv.idempotent_fixes_image hA) (hx.eqv.idempotent_fixes_image hA)))).2,
      cone_box_comm (z' ⊞₂ R L), cone_box_comm (R A) (x A)]
  have hu : IsFixedOverVariable T (z' ⊞₂ R L) := hfix (hIndependentRemainderFixed.mono hSecondCoordinateControl) ((hR.eqv.idempotent_fixes_image hL).mono hFirstCoordinateFactorsThroughTest)
  have hInstantiatedEstimate := slope_pairing_le_local_projection η s hT hA.1 hη (hfix ((hxR.eqv.idempotent_fixes_image hA).mono fun _ _ h ↦ congrArg Prod.fst h)
    (hu.mono fun _ _ h ↦ congrArg Prod.snd h))
  rw [proj_box_eq_proj_right_of_indep hScaledSizeLeGroupCard (fun _ _ h ↦ h) (hxR.replication_bound A hA) (hxR.eqv.idempotent_fixes_image hA) hu,
    (show projFixedOverVariable T (z' ⊞₂ R L) = z' ⊞₂ R L from proj_eq_self_of_mem_closed_convex ((fixed_over_variable_is_closed_cone T).1.is_nonempty_closed_geodesic_convex (fixed_over_variable_is_closed_cone T).2) hu)] at hInstantiatedEstimate
  rw [r1] at s1
  rw [r2] at s2
  rw [cone_box_comm (R L) z']
  linarith

open Shukta.DigitFiltrations.DigitProbabilityLemmas

/-- An equivariant replicated term changes the slope pairing by at most a partition pairing and a square-root averaging error under stabilizing shifts. -/
theorem slope_pairing_shift_comparison {N : ℕ} (hN : 1 ≤ N) {Γ Γ' : Type} [Fintype Γ] [AddCommGroup Γ] {L : DigitSampleSpace → Γ'} {Y : DigitSampleSpace → Γ}
    {independentCopies : DigitSampleSpace → Fin N → Γ} (hYW : IsLocallyUniform (commonRefinement Y independentCopies)) (hIndependentInputFamilies : Indep L (commonRefinement Y independentCopies)) {z : W.M.F} (hz : IsNonpositiveOnFixedPoints z)
    (hBaseFiltrationFixedByInput : IsFixedOverVariable L z) {e : (DigitSampleSpace → Γ) → W.M.F} (he : IsEquivariantReplicationFamily e) (c : ℝ≥0) (σ : Fin N → DigitRenamingGroup)
    (hShiftsFixTestInput : ∀ j, renameDigits (σ j) L = L) (hShiftsTranslateCoordinate : ∀ j, renameDigits (σ j) Y = fun ω ↦ Y ω + independentCopies ω j)
    (hShiftsFixKernelFibers : ∀ j s', σ j • η.evaluationFiber s' = η.evaluationFiber s') :
    CompletedFamilyFiltration.asymptoticJetPairing s (z ⊞₂ e Y) η - c * conePairing (kernelPartitionFiltration W Y) (e Y) - radialNorm (e Y) * dist η (CompletedFamilyFiltration.constantLift _ (c • kernelPartitionFiltration W independentCopies)) / √(N : ℝ) ≤
      CompletedFamilyFiltration.asymptoticJetPairing s z η := by
  classical
  obtain ⟨hY, hW, hBaseShiftFamilyIndependent⟩ := locally_uniform_pair_iff.1 hYW
  have hT : IsLocallyUniform (fun ω j ↦ Y ω + independentCopies ω j) ∧ Indep (fun ω j ↦ Y ω + independentCopies ω j) Y :=
    Indep.shearTransform hW hBaseShiftFamilyIndependent.symm fun y ↦ Equiv.addLeft fun _ ↦ y
  have hS : ∀ k : Fin N, IsLocallyUniform (fun ω ↦ Y ω + independentCopies ω k) ∧ Indep (fun ω ↦ Y ω + independentCopies ω k) independentCopies := fun k ↦
    Indep.shearTransform hY hBaseShiftFamilyIndependent fun w ↦ Equiv.addRight (w k)
  have hU : ∀ k (h : k < N), Indep (fun ω ↦ Y ω + independentCopies ω ⟨k, h⟩)
      (fun ω (j : {j : Fin N // (j : ℕ) < k}) ↦ Y ω + independentCopies ω j.1) := fun k h ↦
    ((locally_uniform_pair_iff (E := fun ω ↦ Y ω + independentCopies ω ⟨k, h⟩) (E' := fun ω (j : {j : Fin N // j ≠ ⟨k, h⟩}) ↦ Y ω + independentCopies ω j)).1
      (locally_uniform_comp_equiv hT.1 (Equiv.piSplitAt ⟨k, h⟩ fun _ ↦ Γ))).2.2.mono (determined_by_refl _) fun ω ω' h' ↦ funext fun j ↦ congrFun h' ⟨j.1, Fin.ne_of_lt j.2⟩
  have hApproxWeightOrInputCompatibility : ∀ k : Fin N, IsDeterminedBy (fun ω ↦ Y ω + independentCopies ω k) (commonRefinement Y independentCopies) := fun k ω ω' h ↦
    congrArg (fun q : Γ × (Fin N → Γ) ↦ q.1 + q.2 k) h
  have hShiftedFamilyReplicationBound : ∀ k, IsNonpositiveOnFixedPoints (σ k • e Y) := fun k ↦ by
    rw [he.eqv (σ k) Y hY, hShiftsTranslateCoordinate k]; exact he.replication_bound _ (hS k).1
  have hTranslatedFamilyFixedByInput : ∀ k, IsFixedOverVariable (fun ω ↦ Y ω + independentCopies ω k) (σ k • e Y) := fun k ↦
    hShiftsTranslateCoordinate k ▸ (he.eqv.idempotent_fixes_image hY).smul (σ k)
  have hShiftPreservesRadialNorm : ∀ k, radialNorm (σ k • e Y) = radialNorm (e Y) := fun k ↦ by
    unfold radialNorm
    conv_lhs => rw [← digit_smul_zero (σ k)]
    exact _root_.dist_smul (σ k) (e Y) 0
  have hJointPartitionShiftPairingEq : ∀ k, conePairing (kernelPartitionFiltration W (commonRefinement Y independentCopies)) (σ k • e Y) = conePairing (kernelPartitionFiltration W Y) (e Y) := fun k ↦ by
    have hc : kernelPartitionFiltration W (commonRefinement Y independentCopies) = kernelPartitionFiltration W (commonRefinement (fun ω ↦ Y ω + independentCopies ω k) independentCopies) := by
      exact partitionFiltration_eq_of_mutual_factor (fun ω ω' h ↦ by simpa [commonRefinement] using congrArg (fun q : Γ × (Fin N → Γ) ↦ (q.1 - q.2 k, q.2)) h)
        fun ω ω' h ↦ congrArg (fun q : Γ × (Fin N → Γ) ↦ (q.1 + q.2 k, q.2)) h
    rw [hc, cone_pairing_comm, (pairing_joint_full_of_indep (W := W) (hS k).2 (hTranslatedFamilyFixedByInput k)).1, ← hShiftsTranslateCoordinate k, ← smul_partitionFiltration (σ k) hY.1, pairing_smul_eq,
      cone_pairing_comm]
  have hReplicationBoundUnderScaling : ∀ (a : ℝ≥0) {y : W.M.F}, IsNonpositiveOnFixedPoints y → IsNonpositiveOnFixedPoints (a • y) := fun a y hy q hq ↦ by
    rw [cone_pairing_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos a.coe_nonneg (hy q hq)
  have hZeroFixedByAnyInput : ∀ {Δ : Type} (Z : DigitSampleSpace → Δ), IsFixedOverVariable Z (0 : W.M.F) := fun Z g _ ↦ digit_smul_zero g
  obtain ⟨e', hBasisEmbeddingOrPos⟩ : ∃ f : ℕ → W.M.F, ∀ k (h : k < N), f k = σ ⟨k, h⟩ • e Y :=
    ⟨fun k ↦ if h : k < N then σ ⟨k, h⟩ • e Y else 0, fun k h ↦ by simp [h]⟩
  have key : ∀ k, k ≤ N →
      IsFixedOverVariable (commonRefinement Y independentCopies) (MetricCone.iteratedBoxSum e' k) ∧
      IsFixedOverVariable (fun ω (j : {j : Fin N // (j : ℕ) < k}) ↦ Y ω + independentCopies ω j.1) (MetricCone.iteratedBoxSum e' k) ∧
      radialNorm (MetricCone.iteratedBoxSum e' k) ^ 2 = k * radialNorm (e Y) ^ 2 ∧
      conePairing (kernelPartitionFiltration W (commonRefinement Y independentCopies)) (MetricCone.iteratedBoxSum e' k) = k * conePairing (kernelPartitionFiltration W Y) (e Y) ∧
      MetricCone.iteratedBoxSum (fun i ↦ z ⊞₂ e' i) k = (k : ℝ≥0) • z ⊞₂ MetricCone.iteratedBoxSum e' k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [MetricCone.iteratedBoxSum, hZeroFixedByAnyInput, radial_norm_zero, cone_pairing_zero_right, zero_smul_cone_point, box_zero_right]
    | succ k ih =>
      intro hk
      have h : k < N := hk
      obtain ⟨finite_alphabet_instance, alphabet_auxiliary_instance, fintype_source_slots, scaled_second_core_le_second_limit, second_cubic_cost_le_core_period⟩ := ih h.le
      have hRescaledTermFormula : e' k = σ ⟨k, h⟩ • e Y := hBasisEmbeddingOrPos k h
      have hShiftedSummandFixedByJoint : IsFixedOverVariable (commonRefinement Y independentCopies) (e' k) := hRescaledTermFormula ▸ (hTranslatedFamilyFixedByInput _).mono (hApproxWeightOrInputCompatibility _)
      simp only [MetricCone.iteratedBoxSum]
      refine ⟨(fixed_over_variable_is_closed_cone _).1.box _ finite_alphabet_instance _ hShiftedSummandFixedByJoint, ?_, ?_, ?_, ?_⟩
      · exact (fixed_over_variable_is_closed_cone _).1.box _ (alphabet_auxiliary_instance.mono fun ω ω' h' ↦ funext fun j ↦ congrFun h' ⟨j.1, Nat.lt_succ_of_lt j.2⟩) _
          (hRescaledTermFormula ▸ (hTranslatedFamilyFixedByInput _).mono fun ω ω' h' ↦ congrFun h' ⟨⟨k, h⟩, Nat.lt_succ_self k⟩)
      · have h0 : conePairing (MetricCone.iteratedBoxSum e' k) (e' k) = 0 := by
          rw [cone_pairing_comm, hRescaledTermFormula]
          exact pairing_eq_zero_of_indep (hU k h) (hShiftedFamilyReplicationBound _) (hTranslatedFamilyFixedByInput _) alphabet_auxiliary_instance
        rw [radial_norm_sq_box, fintype_source_slots, h0, hRescaledTermFormula, hShiftPreservesRadialNorm]
        push_cast; ring
      · rw [pairing_partition_box_eq_add (W := W) hYW finite_alphabet_instance hShiftedSummandFixedByJoint, scaled_second_core_le_second_limit, hRescaledTermFormula, hJointPartitionShiftPairingEq]
        push_cast; ring
      · have hb := smul_box_smul_same (k : ℝ≥0) 1 z
        rw [one_smul] at hb
        have hN2 : IsNonpositiveOnFixedPoints ((k : ℝ≥0) • z ⊞₂ z) := by rw [hb]; exact hReplicationBoundUnderScaling _ hz
        have hp := (box_product_identities_of_indep hIndependentInputFamilies (hReplicationBoundUnderScaling k hz) hz hN2 ((fixed_over_variable_is_closed_cone L).1.smul _ _ hBaseFiltrationFixedByInput) hBaseFiltrationFixedByInput finite_alphabet_instance hShiftedSummandFixedByJoint).2.2
        rw [second_cubic_cost_le_core_period, hp, hb]
        push_cast; rfl
  obtain ⟨hFiniteBoxWitness, -, hSn, hBranchFiberMembership, hbx⟩ := key N le_rfl
  have hSampleCountComparison : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  obtain ⟨X, hX⟩ : ∃ X, X = (N : ℝ≥0)⁻¹ • MetricCone.iteratedBoxSum e' N := ⟨_, rfl⟩
  have hm : inductiveMean (fun k ↦ z ⊞₂ e' k) (N - 1) = z ⊞₂ X := by
    rw [hX, inductive_mean_eq_smul_iterated_box, show ((N - 1 : ℕ) : ℝ≥0) + 1 = N by norm_cast; omega,
      Nat.sub_add_cancel hN, hbx, smul_box_distrib, smul_smul, inv_mul_cancel₀ (by exact_mod_cast (show N ≠ 0 by omega)), one_smul]
  have hcon : asymptoticJetPairing s (z ⊞₂ e Y) η ≤ asymptoticJetPairing s (z ⊞₂ X) η := by
    rw [← hm]
    refine inductive_mean_mem_convex (slope_pairing_superlevel_convex η s _) (N - 1) fun i hi ↦ Set.mem_setOf.2 ?_
    have hi' : i < N := by omega
    rw [show z ⊞₂ e' i = σ ⟨i, hi'⟩ • (z ⊞₂ e Y) by rw [smul_box_eq, hBaseFiltrationFixedByInput _ (hShiftsFixTestInput _), hBasisEmbeddingOrPos i hi'],
      slope_pairing_smul_of_fibers_fixed η s (hShiftsFixKernelFibers _)]
  have hAveragedShiftBoxFixed : IsFixedOverVariable (commonRefinement Y independentCopies) X := hX ▸ (fixed_over_variable_is_closed_cone _).1.smul _ _ hFiniteBoxWitness
  have hShiftPartitionFixedByJoint : IsFixedOverVariable (commonRefinement Y independentCopies) (kernelPartitionFiltration W independentCopies) := (partitionFiltration_fixed_by_stabilizer hW.1).mono (determined_by_pair_right Y independentCopies)
  have hdist : dist (z ⊞₂ X) z = radialNorm (e Y) / √(N : ℝ) := by
    have h1 := (box_dist_assoc_of_indep hIndependentInputFamilies hz hBaseFiltrationFixedByInput hAveragedShiftBoxFixed (hZeroFixedByAnyInput _)).1
    rw [box_zero_right] at h1
    rw [h1]
    show radialNorm X = _
    rw [hX, radial_norm_smul, ← Real.sqrt_sq (radial_norm_nonneg (MetricCone.iteratedBoxSum e' N)), hSn, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (radial_norm_nonneg _),
      NNReal.coe_inv, NNReal.coe_natCast, ← mul_assoc, inv_mul_eq_div, Real.sqrt_div_self, inv_mul_eq_div]
  have hPowLeAvailableWidth : conePairing z (kernelPartitionFiltration W independentCopies) = 0 := pairing_eq_zero_of_indep hIndependentInputFamilies hz hBaseFiltrationFixedByInput hShiftPartitionFixedByJoint
  have hShiftPartitionPairingDropsBase : conePairing (z ⊞₂ X) (kernelPartitionFiltration W independentCopies) = conePairing X (kernelPartitionFiltration W independentCopies) := by
    have hp := (box_product_identities_of_indep hIndependentInputFamilies hz (fun q _ ↦ by rw [cone_pairing_zero_left]) (by rwa [box_zero_right]) hBaseFiltrationFixedByInput (hZeroFixedByAnyInput _) hAveragedShiftBoxFixed hShiftPartitionFixedByJoint).2.1
    rwa [box_zero_left, cone_pairing_zero_right, zero_add] at hp
  have hBasePartitionBoxPairingNonneg : 0 ≤ conePairing (kernelPartitionFiltration W Y) (MetricCone.iteratedBoxSum e' N) := by
    refine Eq.trans_le ?_ (sum_pairing_le_iterated_box_pairing (kernelPartitionFiltration W Y) e' N)
    refine (Finset.sum_eq_zero fun i hi ↦ ?_).symm
    have hi' := Finset.mem_range.1 hi
    rw [hBasisEmbeddingOrPos i hi', cone_pairing_comm]
    exact pairing_eq_zero_of_indep (hT.2.mono (fun ω ω' h ↦ congrFun h _) (determined_by_refl Y)) (hShiftedFamilyReplicationBound _) (hTranslatedFamilyFixedByInput _) (partitionFiltration_fixed_by_stabilizer hY.1)
  have hIntegratedFormula : conePairing X (kernelPartitionFiltration W independentCopies) ≤ conePairing (kernelPartitionFiltration W Y) (e Y) := by
    subst hX
    have hb := pairing_sum_le_pairing_box ((N : ℝ≥0)⁻¹ • MetricCone.iteratedBoxSum e' N) (kernelPartitionFiltration W Y) (kernelPartitionFiltration W independentCopies)
    rw [← (partition_joint_eq_box_of_indep (W := W) hBaseShiftFamilyIndependent).1, cone_pairing_comm _ (kernelPartitionFiltration W (commonRefinement Y independentCopies)), cone_pairing_comm _ (kernelPartitionFiltration W Y),
      cone_pairing_smul_right, cone_pairing_smul_right, hBranchFiberMembership, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_cancel_left₀ hSampleCountComparison] at hb
    have : 0 ≤ (N : ℝ)⁻¹ * conePairing (kernelPartitionFiltration W Y) (MetricCone.iteratedBoxSum e' N) := mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) hBasePartitionBoxPairingNonneg
    linarith
  have hq := slope_pairing_mixed_sub_le_dist η (CompletedFamilyFiltration.constantLift _ (c • kernelPartitionFiltration W independentCopies)) s (z ⊞₂ X) z
  rw [pairing_const_family_eq_inner, pairing_const_family_eq_inner, cone_pairing_smul_right, cone_pairing_smul_right, hShiftPartitionPairingDropsBase, hPowLeAvailableWidth, hdist, div_mul_eq_mul_div] at hq
  linarith [mul_le_mul_of_nonneg_left hIntegratedFormula c.coe_nonneg]

end ShuktaAnalysis.Cone
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

/-- A finite family of measurable functions bounded on a set has a finite measurable partition on which each function's floor is constant. -/
private theorem exists_measurable_floor_partition {T : Type} [Fintype T] {S : Set ℝ} (hS : MeasurableSet S) (g : T → ℝ → ℝ)
    (hg : ∀ t, Measurable (g t)) (hB : ∀ t, ∃ B : ℝ, ∀ μ ∈ S, |g t μ| ≤ B) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set ℝ), (∀ i, MeasurableSet (U i)) ∧
      Pairwise (Function.onFun Disjoint U) ∧ (⋃ i, U i) = S ∧ ∀ t i, ∃ z : ℤ, ∀ μ ∈ U i, ⌊g t μ⌋ = z := by
  classical
  choose B hB using hB
  let K := fun t ↦ ⌈B t⌉₊ + 1
  refine ⟨(t : T) → Fin (2 * K t), inferInstance, fun σ ↦ S ∩ ⋂ t, (fun μ ↦ ⌊g t μ⌋) ⁻¹' {((σ t : ℕ) : ℤ) - K t},
    fun σ ↦ hS.inter (.iInter fun t ↦ (Int.measurable_floor.comp (hg t)) (measurableSet_singleton _)), ?_, ?_,
    fun t σ ↦ ⟨((σ t : ℕ) : ℤ) - K t, fun μ hμ ↦ by simpa only [Set.mem_preimage, Set.mem_singleton_iff] using Set.mem_iInter.1 hμ.2 t⟩⟩
  · intro σ τ h
    rw [Function.onFun, Set.disjoint_left]
    refine fun μ h1 h2 ↦ h (funext fun t ↦ Fin.ext ?_)
    have e1 := Set.mem_iInter.1 h1.2 t
    have e2 := Set.mem_iInter.1 h2.2 t
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at e1 e2
    omega
  refine Set.ext fun μ ↦ ⟨fun h ↦ (Set.mem_iUnion.1 h).choose_spec.1, fun hμ ↦ ?_⟩
  have h t : -(K t : ℤ) ≤ ⌊g t μ⌋ ∧ ⌊g t μ⌋ < K t := by
    have := abs_le.1 (hB t μ hμ)
    have := Nat.le_ceil (B t)
    rw [Int.le_floor, Int.floor_lt]
    simp only [K]
    push_cast
    constructor <;> linarith
  refine Set.mem_iUnion.2 ⟨fun t ↦ ⟨(⌊g t μ⌋ + K t).toNat, by have := h t; omega⟩, hμ, Set.mem_iInter.2 fun t ↦ ?_⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  have := h t
  omega

/-- Interleaved profiles admit uniformly close approximants whose gaps decrease and are proportional to the digit parameter on narrow cells of controlled oscillation. -/
theorem exists_piecewise_linear_gap_approx (hW : HasExplicitDigitIntervalCriteria) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v))
    (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v)) (hac : ∀ v i, ∀ μ ∈ openDigitInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    {δ : ℝ} (hδ : 0 < δ) {κ : Type} [Fintype κ] (f : κ → ℝ → ℝ)
    (hf : ∀ k, Measurable (f k) ∧ ∃ B : ℝ, ∀ μ, |f k μ| ≤ B) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set ℝ) (a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0),
      (∀ i, MeasurableSet (U i)) ∧ Pairwise (Function.onFun Disjoint U) ∧ (⋃ i, U i) = openDigitInterval p ∧
      (∀ i, ∃ lo : ℝ, 0 < lo ∧ U i ⊆ Set.Icc lo ((1 + δ) * lo)) ∧
      (∀ v, IsBoundedDecreasingDigitProfile n (a' v) ∧ IsBoundedDecreasingDigitProfile n (c' v)) ∧
      (∀ v i, ∀ μ ∈ openDigitInterval p, c' v i μ ≤ a' v i μ ∧ a' v (i + 1) μ ≤ c' v i μ) ∧
      (∀ v m, ∀ μ ∈ openDigitInterval p, |(a v m μ : ℝ) - a' v m μ| ≤ δ ∧ |(c v m μ : ℝ) - c' v m μ| ≤ δ) ∧
      (∀ v m, ∀ μ ∈ openDigitInterval p, a' v m μ - c' v m μ ≤ a v m μ - c v m μ) ∧
      (∀ v m i, ∃ ω : ℝ≥0, ∀ μ ∈ U i, a' v m μ - c' v m μ = ω * μ.toNNReal) ∧
      ∀ k i, ∀ μ ∈ U i, ∀ μ' ∈ U i, |f k μ - f k μ'| ≤ δ := by
  classical
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hDigitIntervalMeasurable : MeasurableSet (openDigitInterval p) := measurableSet_Ioo
  have hmem : ∀ μ ∈ openDigitInterval p, 1 < μ ∧ μ < p := fun μ h ↦ h
  set η : ℝ := δ / p with hErrorScaleDef
  have hη : 0 < η := div_pos hδ (by linarith)
  have hMeshTimesDigitLtTolerance : ∀ μ ∈ openDigitInterval p, η * μ < δ := fun μ hμ ↦
    (mul_lt_mul_of_pos_left (hmem μ hμ).2 hη).trans_eq (div_mul_cancel₀ δ (ne_of_gt (by linarith)))
  let d := fun v m μ ↦ a v m μ - c v m μ
  let r := fun v m μ ↦
    (⌊(d v m μ : ℝ) / (η * μ)⌋₊ : ℝ≥0) * (η * μ).toNNReal
  let a' := fun v m μ ↦
    if μ ∈ openDigitInterval p then c v m μ + r v m μ else a v m μ
  have hdm : ∀ v m, Measurable (d v m) := fun v m ↦ ((ha v).1 m).sub ((hc v).1 m)
  have hrm : ∀ v m, Measurable (r v m) := fun v m ↦
    (measurable_from_nat.comp (((hdm v m).coe_nnreal_real.div
      (measurable_const.mul measurable_id)).nat_floor)).mul
      ((measurable_const.mul measurable_id).real_toNNReal)
  have hNormOrOrbitWitness : ∀ v m, ∀ μ ∈ openDigitInterval p, c v m μ + r v m μ ≤ a v m μ ∧
      (a v m μ : ℝ) - ((c v m μ + r v m μ : ℝ≥0) : ℝ) < η * μ := by
    intro v m μ hμ
    have ht : 0 < η * μ := mul_pos hη (by linarith [(hmem μ hμ).1])
    have hd : (d v m μ : ℝ) = a v m μ - c v m μ := NNReal.coe_sub (hac v m μ hμ).1
    have hr : (r v m μ : ℝ) = (⌊(d v m μ : ℝ) / (η * μ)⌋₊ : ℝ) * (η * μ) := by
      simp only [r, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ ht.le]
    have h1 := (le_div_iff₀ ht).1 (Nat.floor_le (div_nonneg (NNReal.coe_nonneg (d v m μ)) ht.le))
    have h2 := (div_lt_iff₀ ht).1 (Nat.lt_floor_add_one ((d v m μ : ℝ) / (η * μ)))
    rw [← NNReal.coe_le_coe, NNReal.coe_add]
    constructor <;> linarith
  have hVanishing : ∀ v m, n ≤ m → ∀ μ, a v m μ = 0 ∧ c v m μ = 0 ∧ r v m μ = 0 := by
    intro v m hm μ
    have h1 := congrFun ((ha v).2.2.2 m hm) μ
    have h2 := congrFun ((hc v).2.2.2 m hm) μ
    simp only [Pi.zero_apply] at h1 h2
    refine ⟨h1, h2, ?_⟩
    simp [r, d, h1, h2]
  have hUpperApproxLeOriginal : ∀ v m μ, a' v m μ ≤ a v m μ := fun v m μ ↦ by
    simp only [a']
    split_ifs with h
    exacts [(hNormOrOrbitWitness v m μ h).1, le_rfl]
  obtain ⟨ι, hι, U, hMeasurableCells, parts_disjoint, hPartitionCoverOrFactorization, hFloorConstantOnCells⟩ := exists_measurable_floor_partition (S := openDigitInterval p) hDigitIntervalMeasurable
    (T := Option ((OnePoint (ZMod p) × Fin n) ⊕ κ))
    (fun t μ ↦ t.elim ((μ - 1) / δ)
      (Sum.elim (fun w ↦ (d w.1 w.2 μ : ℝ) / (η * μ)) (fun k ↦ f k μ / δ)))
    (by
      rintro (_ | (⟨v, m⟩ | k))
      · exact (measurable_id.sub_const 1).div_const δ
      · exact (hdm v m).coe_nnreal_real.div (measurable_const.mul measurable_id)
      · exact (hf k).1.div_const δ)
    (by
      rintro (_ | (⟨v, m⟩ | k))
      · refine ⟨p / δ, fun μ hμ ↦ ?_⟩
        have h := hmem μ hμ
        show |(μ - 1) / δ| ≤ p / δ
        rw [abs_of_nonneg (div_nonneg (by linarith) hδ.le)]
        exact div_le_div_of_nonneg_right (by linarith) hδ.le
      · obtain ⟨B, hB⟩ := (ha v).2.1
        refine ⟨B / η, fun μ hμ ↦ ?_⟩
        have h := hmem μ hμ
        show |(d v m μ : ℝ) / (η * μ)| ≤ B / η
        have ht : 0 < η * μ := mul_pos hη (by linarith)
        rw [abs_of_nonneg (div_nonneg (NNReal.coe_nonneg _) ht.le), div_le_div_iff₀ ht hη]
        nlinarith [(show (d v m μ : ℝ) ≤ B from NNReal.coe_le_coe.2 (tsub_le_self.trans (hB m μ))), mul_nonneg hη.le B.coe_nonneg]
      · obtain ⟨B, hB⟩ := (hf k).2
        refine ⟨B / δ, fun μ _ ↦ ?_⟩
        show |f k μ / δ| ≤ B / δ
        rw [abs_div, abs_of_pos hδ]
        exact div_le_div_of_nonneg_right (hB μ) hδ.le)
  have hUI : ∀ i, U i ⊆ openDigitInterval p := fun i ↦ hPartitionCoverOrFactorization ▸ Set.subset_iUnion U i
  refine ⟨ι, hι, U, a', c, hMeasurableCells, parts_disjoint, hPartitionCoverOrFactorization, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨z, hz⟩ := hFloorConstantOnCells none i
    by_cases hNormNonneg : 0 ≤ z
    · have hNonnegWitnessOrNormBound : (0 : ℝ) ≤ z := by exact_mod_cast hNormNonneg
      refine ⟨1 + δ * z, by positivity, fun μ hμ ↦ ?_⟩
      have h : ⌊(μ - 1) / δ⌋ = z := hz  μ hμ
      rw [Int.floor_eq_iff, le_div_iff₀ hδ, div_lt_iff₀ hδ] at h
      have hMeshFloorProductNonneg : 0 ≤ δ * z := mul_nonneg hδ.le hNonnegWitnessOrNormBound
      constructor <;> nlinarith
    · refine ⟨1, one_pos, fun μ hμ ↦ (hNormNonneg ?_).elim⟩
      rw [← hz μ hμ]
      exact Int.floor_nonneg.2 (div_nonneg (by linarith [(hmem μ (hUI i hμ)).1]) hδ.le)
  · intro v
    refine ⟨⟨fun m ↦ ?_, ?_, fun m μ ↦ ?_, fun m hm ↦ ?_⟩, hc v⟩
    · exact Measurable.ite hDigitIntervalMeasurable (((hc v).1 m).add (hrm v m)) ((ha v).1 m)
    · obtain ⟨B, hB⟩ := (ha v).2.1
      exact ⟨B, fun m μ ↦ (hUpperApproxLeOriginal v m μ).trans (hB m μ)⟩
    · simp only [a']
      split_ifs with h
      · exact (hNormOrOrbitWitness v (m + 1) μ h).1.trans ((hac v m μ h).2.trans le_self_add)
      · exact (ha v).2.2.1 m μ
    · funext μ
      obtain ⟨h1, h2, h3⟩ := hVanishing v m hm μ
      simp only [a', h1, h2, h3, Pi.zero_apply]
      split_ifs <;> simp
  · intro v i μ hμ
    simp only [a', hμ, ↓reduceIte]
    exact ⟨le_self_add, (hNormOrOrbitWitness v (i + 1) μ hμ).1.trans (hac v i μ hμ).2⟩
  · intro v m μ hμ
    refine ⟨?_, by simp [hδ.le]⟩
    simp only [a', hμ, ↓reduceIte]
    have h := hNormOrOrbitWitness v m μ hμ
    rw [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h.1))]
    linarith [hMeshTimesDigitLtTolerance μ hμ, h.2]
  · intro v m μ _
    exact tsub_le_tsub_right (hUpperApproxLeOriginal v m μ) _
  · intro v m i
    by_cases hm : m < n
    · obtain ⟨z, hz⟩ := hFloorConstantOnCells (some (.inl (v, ⟨m, hm⟩))) i
      refine ⟨(z.toNat : ℝ≥0) * η.toNNReal, fun μ hμ ↦ ?_⟩
      have h : ⌊(d v m μ : ℝ) / (η * μ)⌋ = z := hz μ hμ
      simp only [a', hUI i hμ, ↓reduceIte, add_tsub_cancel_left, r]
      rw [← Int.floor_toNat, h, Real.toNNReal_mul hη.le]
      ring
    · refine ⟨0, fun μ _ ↦ ?_⟩
      obtain ⟨h1, h2, h3⟩ := hVanishing v m (not_lt.1 hm) μ
      simp only [a', h1, h2, h3]
      split_ifs <;> simp
  · intro k i μ hμ μ' hμ'
    obtain ⟨z, hz⟩ := hFloorConstantOnCells (some (.inr k)) i
    have h1 : ⌊f k μ / δ⌋ = z := hz μ hμ
    have h2 : ⌊f k μ' / δ⌋ = z := hz μ' hμ'
    have h := Int.abs_sub_lt_one_of_floor_eq_floor (h1.trans h2.symm)
    rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at h
    exact h.le

end ShuktaAnalysis.Cone
end
open scoped BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrations.DigitProbabilityLemmas

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

/-- A uniform variable refining another uniform variable can be recovered up to fibers by adjoining an independent finite coordinate to the coarser variable. -/
theorem exists_indep_uniform_fiber_coordinate {Z : DigitSampleSpace → Γ} {E : DigitSampleSpace → Δ} (integerNodeProjectiveConv : IsLocallyUniform Z) (hE : IsLocallyUniform E) (h : IsDeterminedBy E Z) :
    ∃ (m : ℕ) (Y : DigitSampleSpace → Fin m), Indep E Y ∧ IsDeterminedBy (commonRefinement E Y) Z ∧ IsDeterminedBy Z (commonRefinement E Y) := by
  classical
  have hs : Function.Surjective Z := IsLocallyUniform.surjective integerNodeProjectiveConv
  let f : Γ → Δ := fun a ↦ E (Function.surjInv hs a)
  have hPrimalCompletionAgreement : ∀ ω, E ω = f (Z ω) := fun ω ↦ h _ _ (Function.surjInv_eq hs (Z ω)).symm
  have hΓ : 0 < Fintype.card Γ := Fintype.card_pos_iff.2 ⟨Z (Classical.arbitrary DigitSampleSpace)⟩
  have hΔ : 0 < Fintype.card Δ := Fintype.card_pos_iff.2 ⟨E (Classical.arbitrary DigitSampleSpace)⟩
  have hFiberCardOrComparison : ∀ d, Fintype.card {a // f a = d} * Fintype.card Δ = Fintype.card Γ := by
    intro d
    have h1 : uniformEventProb (fun ω ↦ E ω = d) = 1 / Fintype.card Δ := hE.2 d
    simp only [hPrimalCompletionAgreement] at h1
    rw [event_prob_of_locally_uniform integerNodeProjectiveConv (fun a ↦ f a = d), SharedLabelAssignment.uniformEventProb,
      div_eq_div_iff (Nat.cast_pos.2 hΓ).ne' (Nat.cast_pos.2 hΔ).ne', one_mul] at h1
    rw [Fintype.card_subtype]
    exact_mod_cast h1
  set m := Fintype.card Γ / Fintype.card Δ
  let Φ := (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight fun d ↦ Fintype.equivFinOfCardEq (Nat.eq_div_of_mul_eq_left hΔ.ne' (hFiberCardOrComparison d))).trans
    (Equiv.sigmaEquivProd Δ (Fin m)))
  refine ⟨m, fun ω ↦ (Φ (Z ω)).2, ?_, fun ω ω' hω ↦ Prod.ext (h _ _ hω) (congrArg (fun z ↦ (Φ z).2) hω),
    fun ω ω' hω ↦ Φ.injective (Prod.ext ((hPrimalCompletionAgreement ω).symm.trans ((Prod.ext_iff.1 hω).1.trans (hPrimalCompletionAgreement ω'))) (Prod.ext_iff.1 hω).2)⟩
  exact (locally_uniform_pair_iff.1 (by
    rw [show commonRefinement E (fun ω ↦ (Φ (Z ω)).2) = fun ω ↦ Φ (Z ω) from funext fun ω ↦ Prod.ext (hPrimalCompletionAgreement ω) rfl]
    exact DigitProbabilityLemmas.locally_uniform_comp_equiv integerNodeProjectiveConv Φ)).2.2

end ShuktaAnalysis.Cone
end
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrations.DigitProbabilityLemmas Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : DigitSampleSpace → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : DigitSampleSpace → σ → ZMod (p ^ n)}

omit [W.IsDense] in
theorem is_fixed_over_variable_box {Γ : Type} {Z : DigitSampleSpace → Γ} {x y : W.M.F} (hx : IsFixedOverVariable Z x) (hy : IsFixedOverVariable Z y) : IsFixedOverVariable Z (x ⊞₂ y) := by
  intro g hg
  rw [smul_box_eq, hx g hg, hy g hg]

/-- A list box of stabilizer-fixed filtrations is fixed and pairs with the uniform partition filtration as the sum of the individual pairings. -/
theorem fixed_list_box_and_partition_pairing {Γ : Type} [Fintype Γ] {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : IsLocallyUniform Z) {ι : Type} (u : ι → W.M.F) (l : List ι)
    (hl : ∀ i ∈ l, IsFixedOverVariable Z (u i)) :
    IsFixedOverVariable Z ((l.map u).foldr (· ⊞₂ ·) 0) ∧
      conePairing (kernelPartitionFiltration W Z) ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i ↦ conePairing (kernelPartitionFiltration W Z) (u i)).sum := by
  induction l with
  | nil => exact ⟨fun g _ ↦ digit_smul_zero g, by simp⟩
  | cons i l ih =>
    have hi := hl i (List.mem_cons_self ..)
    obtain ⟨h₁, h₂⟩ := ih fun j hj ↦ hl j (List.mem_cons_of_mem _ hj)
    refine ⟨is_fixed_over_variable_box hi h₁, ?_⟩
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    rw [pairing_partition_box_eq_add integerNodeProjectiveConv hi h₁, h₂]

/-- The pairing of a uniform family assembly with the complementary support filtration is bounded below by the negative total valuation. -/
theorem neg_total_valuation_le_family_pairing (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) (hF : IsLocallyUniform F) (B : DigitBlock) :
    -(∑ α, totalValuation p n (A α)) ≤ conePairing (assembleDigitBox S n A F) (B.negateInput W) := by
  classical
  have hFamilyCoordinateUniform : ∀ α, IsLocallyUniform fun ω ↦ F ω α := fun α ↦ ((locally_uniform_pi_iff (E := fun α ω ↦ F ω α)).1 hF).1 α
  obtain ⟨K, hK⟩ := hF.1.renameDigits B.g⁻¹
  set J := B.I ∪ (K \ B.I)
  set T := renameDigits B.g (restrictDigitCoordinates J)
  set B' : DigitBlock := ⟨B.g, J⟩
  set X := assembleDigitBox S n A F
  have hneg : B.negateInput W = (⟨B.g, K \ B.I⟩ : DigitBlock).top W ⊞₂ B'.negateInput W :=
    ((FiniteDigitModels.disjoint_renamed_subblocks B.g Finset.disjoint_sdiff).endpointBounds (W := W)).2.2
  have step₁ := pairing_sum_le_pairing_box X ((⟨B.g, K \ B.I⟩ : DigitBlock).top W) (B'.negateInput W)
  rw [← hneg] at step₁
  have hloc : Loc (renameDigits B.g (restrictDigitCoordinates (K \ B.I))) := (local_restrict_digit_coordinates _).renameDigits B.g
  have step₂ : 0 ≤ conePairing X ((⟨B.g, K \ B.I⟩ : DigitBlock).top W) := by
    rw [cone_pairing_comm]
    refine le_trans (Finset.sum_nonneg fun α _ ↦ ?_) (pairing_finset_box_fold _ Finset.univ _)
    rw [cone_pairing_comm]
    refine assembled_pairing_nonneg S (hA α) (hFamilyCoordinateUniform α) ?_
    rw [DigitBlock.partition_filtration_eq_box_complement, smul_partitionFiltration B.g (local_restrict_digit_coordinates _)]
    exact (partitionFiltration_fixed_by_stabilizer hloc).fixed_over_finite_digits_of_local hloc
  have hIs : B'.Is T := by
    have h₀ : (DigitBlock.replicatedSupport (J)).Is (restrictDigitCoordinates (J)) :=
      DigitProbabilityLemmas.realizes_base_block_iff_ker_eq.2 (ker_restrict_digit_coordinates _)
    simpa [DigitBlock.move, DigitBlock.replicatedSupport] using DigitProbabilityLemmas.realizes_moved_digit_block h₀ B.g
  have hKL : K ⊆ J := by
    simp only [J, Finset.union_sdiff_self_eq_union]
    exact Finset.subset_union_right
  have key : ∀ ν ν' : DigitSampleSpace, restrictDigitCoordinates (J) ν = restrictDigitCoordinates (J) ν' →
      renameDigits B.g⁻¹ F ν = renameDigits B.g⁻¹ F ν' := by
    intro ν ν' hν
    have hRestrictedSupportCoordsEq : restrictDigitCoordinates K ν = restrictDigitCoordinates K ν' := funext fun k ↦ congrFun hν ⟨k.1, hKL k.2⟩
    rw [← apply_fill_restrict_of_depends_on hK ν, ← apply_fill_restrict_of_depends_on hK ν', hRestrictedSupportCoordsEq]
  have hFamilyFactorsThroughSupport : IsDeterminedBy F T := fun ω ω' hω ↦ by
    rw [← rename_digits_mul_inv_cancel B.g F]
    exact key _ _ hω
  have hSupportPairingSumNonneg : conePairing X (B'.top W) + conePairing X (B'.negateInput W) = 0 :=
    ((DigitBlock.opposite_pairs (W := W) _).is_split_along_iff_pairing_sum_zero _).1
      (DigitBlock.compatible_of_block_supported (((digit_box_stabilizer_fixed S hA hF).mono hFamilyFactorsThroughSupport).on hIs.ge))
  have hTransportedSupportUniform : IsLocallyUniform T := (locally_uniform_restrict_digits _).renameDigits B.g
  have hPiCoordMap : ∀ α, IsDeterminedBy (fun ω ↦ F ω α) T :=
    fun α ω ω' h ↦ congrFun (hFamilyFactorsThroughSupport ω ω' h) α
  have hSupportTopPairingEqValuation : conePairing X (B'.top W) = ∑ α, totalValuation p n (A α) := by
    rw [hIs.top, cone_pairing_comm]
    have h := (fixed_list_box_and_partition_pairing hTransportedSupportUniform (fun α ↦ assemblePrimePowerDigitFiltration S n (A α) fun ω ↦ F ω α) (Finset.univ : Finset σ).toList
      fun α _ ↦ ((prime_power_digit_replication_family S (hA α)).eqv.idempotent_fixes_image (hFamilyCoordinateUniform α)).mono (hPiCoordMap α)).2
    show conePairing _ (finsetBoxFold Finset.univ fun α ↦ assemblePrimePowerDigitFiltration S n (A α) fun ω ↦ F ω α) = _
    rw [finsetBoxFold, h, Finset.sum_map_toList]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    obtain ⟨m, Y, hind, h₁, h₂⟩ := exists_indep_uniform_fiber_coordinate hTransportedSupportUniform (hFamilyCoordinateUniform α) (hPiCoordMap α)
    rw [partitionFiltration_eq_of_mutual_factor h₂ h₁]
    exact pairing_joint_partition_eq_valuation S (hA α) (hFamilyCoordinateUniform α) hind
  linarith

end ShuktaAnalysis.Cone
namespace ShuktaAnalysis.Cone.DigitAssemblyMidpoints
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space

theorem bounded_decreasing_profile_mono_depth {n n' : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (h : n ≤ n') : IsBoundedDecreasingDigitProfile n' a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm ↦ ha.2.2.2 m (h.trans hm)⟩

theorem sq_sub_min_average_eq_tsub_sq_div_four (x y : ℝ≥0) :
    ((x : ℝ) - ((min x ((x + y) / 2) : ℝ≥0) : ℝ)) ^ 2 = ((x - y : ℝ≥0) : ℝ) ^ 2 / 4 := by
  rw [NNReal.coe_min, NNReal.coe_sub_def]
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat, min_def, max_def]
  split_ifs <;> first | ring1 | nlinarith

theorem sq_sub_max_average_eq_tsub_sq_div_four (x y : ℝ≥0) :
    ((y : ℝ) - ((max y ((x + y) / 2) : ℝ≥0) : ℝ)) ^ 2 = ((x - y : ℝ≥0) : ℝ) ^ 2 / 4 := by
  rw [NNReal.coe_max, NNReal.coe_sub_def]
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat, max_def]
  split_ifs <;> first | ring1 | nlinarith

/-- A point at equal squared distance from both endpoints is their midpoint when the endpoint distance attains the corresponding CAT(0) lower bound. -/
theorem mid_eq_of_equal_dist_sq_and_lower {X : Type*} [MetricSpace X] [CompleteCAT0Space X] {x x' z : X} {g : ℝ} (h₁ : dist x z ^ 2 = g / 2)
    (h₂ : dist x' z ^ 2 = g / 2) (h₃ : 2 * g ≤ dist x x' ^ 2) : mid x x' = z := by
  have hGeodesicComparison := dist_sq_geodesic_interpolate_le x x' z (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [dist_comm z x, dist_comm z x', h₁, h₂] at hGeodesicComparison
  have hsq : dist z (geodesicInterpolate x x' (1 / 2)) ^ 2 ≤ 0 := by nlinarith
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hsq (sq_nonneg _)))).symm

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}

/-- The squared distance of two boxes assembled on the same jointly uniform inputs is the sum of their two profile distances squared. -/
theorem box_assembly_dist_sq_eq_profile_sum {a a' c c' : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (ha' : IsBoundedDecreasingDigitProfile n a') (hc : IsBoundedDecreasingDigitProfile n c)
    (hc' : IsBoundedDecreasingDigitProfile n c') {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E₁ E₂)) :
    dist (assemblePrimePowerDigitFiltration S n a E₁ ⊞₂ assemblePrimePowerDigitFiltration S n c E₂) (assemblePrimePowerDigitFiltration S n a' E₁ ⊞₂ assemblePrimePowerDigitFiltration S n c' E₂) ^ 2 =
      submoduleDimensionGap p n a a' + submoduleDimensionGap p n c c' := by
  have f₁ := S.small_bias_cone_is_flat (n := n) hE.joint_uniform_fst
  have f₂ := S.small_bias_cone_is_flat (n := n) hE.snd
  have m₁ := prime_power_assembly_mem_cone S (E := E₁) ha
  have m₁' := prime_power_assembly_mem_cone S (E := E₁) ha'
  rw [(box_product_identities_of_indep hE.indep_generated_of_disjoint_supports (f₁.2 _ m₁).1 (f₁.2 _ m₁').1 (f₁.2 _ (f₁.1.box _ m₁ _ m₁')).1
    (f₁.2 _ m₁).2 (f₁.2 _ m₁').2 (f₂.2 _ (prime_power_assembly_mem_cone S (E := E₂) hc)).2 (f₂.2 _ (prime_power_assembly_mem_cone S (E := E₂) hc')).2).1,
    dist_sq_assemble_prime_power S ha ha' hE.joint_uniform_fst, dist_sq_assemble_prime_power S hc hc' hE.snd]

end ShuktaAnalysis.Cone.DigitAssemblyMidpoints
namespace ShuktaAnalysis.Cone.TwoCoordinateDigitModels
open Shukta Shukta.DigitFiltrations MetricCone CompleteCAT0Space SpecialFiberModel

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] (D : SingleDigitFiltrationSystem W)

/-- A uniform pair of prime-field digits extends to a digit filtration model realizing every supported nonzero two-coordinate vector with the original measure. -/
theorem exists_digit_model_of_uniform_pair {e f : DigitSampleSpace → ZMod p} (he : IsLocallyUniform (commonRefinement e f)) :
    ∃ B : DigitFiltrationModel p W.M, B.m = D.m ∧ ∀ γ (d : DigitVector p), IsDigitWeight p γ → d ≠ 0 → HasInitialDigitSupport p 2 d →
      B.F γ d = D.specialFiberSingleDigitFiltration γ fun ω ↦ ∑ α : Fin 2, d α * (![e, f] : Fin 2 → DigitSampleSpace → ZMod p) α ω := by
  have hE : IsLocallyUniform fun ω α ↦ (![e, f] : Fin 2 → DigitSampleSpace → ZMod p) α ω := uniform_pair_of_uniform_frame.2 he
  obtain ⟨B, hm, hF, -⟩ := D.exists_digitModel_of_uniform_frame hE hE.exists_block_of_uniform.choose_spec
  exact ⟨B, hm, hF⟩

end ShuktaAnalysis.Cone.TwoCoordinateDigitModels
namespace ShuktaAnalysis.Cone.ProjectiveAssemblySupport
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D)
  {n : ℕ} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

theorem IsProjectiveAdaptedBasis.unitIntervalMeasure {v : OnePoint (ZMod p)} {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L')
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) : IsLocallyUniform (commonRefinement L L') := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  exact FiniteDigitModels.joint_uniform_of_unit_pair_matrix hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)

end ShuktaAnalysis.Cone.ProjectiveAssemblySupport
namespace ShuktaAnalysis.Cone.FiniteGradedFamilyFiltration
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {n : ℕ}


theorem node_profile_gap_energy_nonneg (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) :
    0 ≤ fourierProfileEnergyGap p n N a c := by
  unfold fourierProfileEnergyGap
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ ↦ ?_)
  refine setIntegral_nonneg measurableSet_Ioo fun μ hμ ↦ ?_
  have h := scaled_diagonal_score_le_scaled_limit (N := N) (a - c) m hμ
  have h0 : (0 : ℝ) ≤ scaledDiagonalScore N (a - c) m μ := NNReal.coe_nonneg _
  have h1 : (scaledDiagonalScore N (a - c) m μ : ℝ) ≤ scaledLimitDigitScore N (a - c) m μ := by exact_mod_cast h
  nlinarith

end ShuktaAnalysis.Cone.FiniteGradedFamilyFiltration
end
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone.ProjectiveProfileDecomposition

variable {p : ℕ} [Fact p.Prime] (N : Finset (OnePoint (ZMod p)))

/-- Bounds N.card times the profile excess by (N.card - 2) times the sum of individual profiles. -/
theorem card_mul_excess_le_sum (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : 0 < μ)
    (hk : 3 ≤ N.card) :
    (N.card : ℝ) * scaledDiagonalScore N d m μ ≤ (N.card - 2) * ∑ v ∈ N, (d v m μ : ℝ) := by
  have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have hD : 0 ≤ ∑ v ∈ N, (d v m μ : ℝ) := Finset.sum_nonneg fun v _ ↦ NNReal.coe_nonneg _
  set X : ℝ := (∑ v ∈ N, (2 * min (d v m μ : ℝ) μ - d v m μ)) - 2 * μ with hX
  have hg : (scaledDiagonalScore N d m μ : ℝ) = max X 0 := by
    simp only [scaledDiagonalScore, Real.coe_toNNReal', hX]
  rw [hg, mul_max_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ N.card), mul_zero]
  have h1 := Finset.sum_le_sum fun v (_ : v ∈ N) ↦ (by linarith [min_le_left (d v m μ : ℝ) μ] : 2 * min (d v m μ : ℝ) μ - d v m μ ≤ d v m μ)
  have h2 := Finset.sum_le_sum fun v (_ : v ∈ N) ↦ (by linarith [min_le_left (d v m μ : ℝ) μ, min_le_right (d v m μ : ℝ) μ] : 2 * min (d v m μ : ℝ) μ - d v m μ ≤ μ)
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  exact max_le (by nlinarith) (by nlinarith)

theorem scaled_diagonal_score_le_weight_sum (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : 0 < μ) (hk : 3 ≤ N.card) :
    (scaledDiagonalScore N d m μ : ℝ) ≤ ∑ v ∈ N, (d v m μ : ℝ) := by
  have h := card_mul_excess_le_sum N d m hμ hk
  have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have hD : 0 ≤ ∑ v ∈ N, (d v m μ : ℝ) := Finset.sum_nonneg fun v _ ↦ NNReal.coe_nonneg _
  nlinarith

theorem sum_profile_gap_add_succ_le {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {μ : ℝ}
    (hac : ∀ v j, c v j μ ≤ a v j μ ∧ a v (j + 1) μ ≤ c v j μ) (j : ℕ) :
    (∑ v ∈ N, ((a v j μ : ℝ) - c v j μ)) + ∑ v ∈ N, ((a v (j + 1) μ : ℝ) - c v (j + 1) μ) ≤
      (∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) - ∑ v ∈ N, ((a v (j + 1) μ : ℝ) + c v (j + 1) μ) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun v _ ↦ by linarith [NNReal.coe_le_coe.2 (hac v j).2]

end ShuktaAnalysis.Cone.ProjectiveProfileDecomposition
end
open scoped BigOperators
namespace ShuktaAnalysis.Cone.ProjectiveProfileDecomposition

/-- Defines the real-valued residual profile sequence after subtracting weighted excess tail sums. -/
noncomputable def residualProfileSeq (n : ℕ) (ε : ℝ) (S g τ : ℕ → ℝ) (j : ℕ) : ℝ :=
  (S j - g j) / 2 - ε * τ j - ∑ m ∈ (Finset.range n).filter (j < ·), τ m

theorem sum_filter_gt_eq_add_succ (n : ℕ) (τ : ℕ → ℝ) (hτ : ∀ j, n ≤ j → τ j = 0) (j : ℕ) :
    ∑ m ∈ (Finset.range n).filter (j < ·), τ m =
      τ (j + 1) + ∑ m ∈ (Finset.range n).filter (j + 1 < ·), τ m := by
  rw [Finset.sum_filter, Finset.sum_filter]
  by_cases hj : j + 1 < n
  · have hmem : j + 1 ∈ Finset.range n := Finset.mem_range.2 hj
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
    simp only [lt_add_iff_pos_right, if_true, lt_self_iff_false, if_false, zero_add, Nat.lt_succ_self]
    congr 1
    exact Finset.sum_congr rfl fun m hm ↦ by have := Finset.ne_of_mem_erase hm; split_ifs <;> first | rfl | omega
  · rw [hτ (j + 1) (by omega), zero_add]
    exact Finset.sum_congr rfl fun m hm ↦ by have := Finset.mem_range.1 hm; split_ifs <;> first | rfl | omega

/-- Proves that the residual profile sequence is nonincreasing and nonnegative under interlacing bounds. -/
theorem residualProfileSeq_antitone_and_nonneg (n : ℕ) {ε : ℝ} (S D g τ : ℕ → ℝ) (hTransformNondegenerate : ∀ j, (1 - 2 * ε) * τ j = g j)
    (hWeightNonneg : ∀ j, 0 ≤ τ j) (hTauLeGap : ∀ j, τ j ≤ D j) (hAdjacentProfileControl : ∀ j, D j + D (j + 1) ≤ S j - S (j + 1))
    (hz : ∀ j, n ≤ j → S j = 0 ∧ g j = 0 ∧ τ j = 0) (j : ℕ) :
    residualProfileSeq n ε S g τ (j + 1) ≤ residualProfileSeq n ε S g τ j ∧ 0 ≤ residualProfileSeq n ε S g τ j := by
  have hmono : ∀ j, residualProfileSeq n ε S g τ (j + 1) ≤ residualProfileSeq n ε S g τ j := fun j ↦ by
    unfold residualProfileSeq
    rw [sum_filter_gt_eq_add_succ n τ (fun j hj ↦ (hz j hj).2.2) j]
    nlinarith [hTransformNondegenerate j, hTransformNondegenerate (j + 1), hTauLeGap j, hTauLeGap (j + 1), hAdjacentProfileControl j]
  have hnn : ∀ k j, n ≤ j + k → 0 ≤ residualProfileSeq n ε S g τ j := fun k ↦ by
    induction k with
    | zero =>
      intro j hj
      obtain ⟨hS, hg, ht⟩ := hz j hj
      rw [residualProfileSeq, Finset.sum_eq_zero fun m hm ↦ ?_, hS, hg, ht]
      · simp
      · simp only [Finset.mem_filter, Finset.mem_range] at hm
        omega
    | succ k ih => exact fun j hj ↦ (ih (j + 1) (by omega)).trans (hmono j)
  exact ⟨hmono j, hnn n j (by omega)⟩

end ShuktaAnalysis.Cone.ProjectiveProfileDecomposition
end
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone.ProjectiveProfileDecomposition
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis

variable {p : ℕ} [Fact p.Prime]

theorem digit_weight_pairing_symm (γ γ' : ℝ → ℝ≥0) : digitWeightPairing p γ γ' = digitWeightPairing p γ' γ := by
  unfold digitWeightPairing
  congr 1
  funext μ
  ring

theorem digit_weight_pairing_smul_right (δ γ : ℝ → ℝ≥0) (t : ℝ≥0) : digitWeightPairing p δ (t • γ) = t * digitWeightPairing p δ γ := by
  unfold digitWeightPairing
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem is_digit_weight_finset_sum {κ : Type} (t : Finset κ) (f : κ → ℝ → ℝ≥0) (hf : ∀ q ∈ t, IsDigitWeight p (f q)) :
    IsDigitWeight p (∑ q ∈ t, f q) :=
  Finset.sum_induction _ (IsDigitWeight p) (fun _ _ ↦ IsDigitWeight.add) (IsDigitWeight.const (p := p) 0) hf

theorem digitWeightPairing_sum_smul {κ : Type} (t : Finset κ) (w : κ → ℝ≥0) (f : κ → ℝ → ℝ≥0) (hf : ∀ q ∈ t, IsDigitWeight p (f q))
    {δ : ℝ → ℝ≥0} (hδ : IsDigitWeight p δ) :
    digitWeightPairing p δ (∑ q ∈ t, w q • f q) = ∑ q ∈ t, (w q : ℝ) * digitWeightPairing p δ (f q) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [digitWeightPairing]
  | insert q t hq ih =>
    rw [Finset.sum_insert hq, Finset.sum_insert hq, digit_weight_pairing_add_right ((hf q (Finset.mem_insert_self q t)).smul (w q))
      (is_digit_weight_finset_sum t _ fun r hr ↦ (hf r (Finset.mem_insert_of_mem hr)).smul (w r)) hδ, digit_weight_pairing_smul_right,
      ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr)]

end ShuktaAnalysis.Cone.ProjectiveProfileDecomposition
namespace ShuktaAnalysis.Cone.ProjectiveAssemblySupport
open Shukta Shukta.DigitFiltrations MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p)))

theorem fourierKernel_const_eq_card_smul (y : M.F) (s : OnePoint (ZMod p)) : realPlaceFourierKernel p N (fun _ ↦ y) s = (N.card : ℝ≥0) • y := by
  have h := real_kernel_box_translate_of_pairing N (z := fun _ ↦ (0 : M.F)) (V := y) s (by simp [ProjectiveDigit.fiber_zero_family N s])
  simpa [ProjectiveDigit.fiber_zero_family N s] using h

theorem projLift_const_eq_constantLift (y : M.F) : primePointComplexFourierKernel N (fun _ ↦ y) = CompletedFamilyFiltration.constantLift _ ((N.card : ℝ≥0) • y) := by
  refine ((prime_point_complex_kernel_properties N (fun _ ↦ y)).saturated_eq_of_le_of_rank_le (by
    rw [CompletedFamilyFiltration.HasFiniteFiltrationDegree, CompletedFamilyFiltration.extended_degree_const_filtration]
    exact ENNReal.zero_ne_top) ?_).symm
  have hn : radialNorm (primePointComplexFourierKernel N fun _ ↦ y) = (N.card : ℝ) * radialNorm y := by
    unfold primePointComplexFourierKernel
    rw [norm_projective_support_eq_section_norm p _ _ (primePointEmbedding (K := PrimeFieldClosure p) p (OnePoint.infty))]
    have e := fourierKernel_const_eq_card_smul N y OnePoint.infty
    unfold realPlaceFourierKernel at e
    rw [e, radial_norm_smul]
    simp
  rw [CompletedFamilyFiltration.filtration_objective_const, Finset.sum_const, Finset.card_map, hn,
    ← cone_pairing_self (CompletedFamilyFiltration.constantLift _ ((N.card : ℝ≥0) • y)), CompletedFamilyFiltration.inner_const_filtration_eq, cone_pairing_smul_smul, cone_pairing_smul_right, cone_pairing_self]
  simp only [nsmul_eq_mul, NNReal.coe_natCast]
  nlinarith [sq_nonneg ((N.card : ℝ) * radialNorm y)]

end ShuktaAnalysis.Cone.ProjectiveAssemblySupport
namespace ShuktaAnalysis.Cone.ProjectiveAssemblySupport
open Shukta Shukta.DigitFiltrations MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)}

theorem filtration_objective_insert {N' : Finset (OnePoint (PrimeFieldClosure p))} {s : OnePoint (PrimeFieldClosure p)} (hs : s ∉ N')
    (z : OnePoint (PrimeFieldClosure p) → M.F) (x : M.F) (ξ : FrobeniusFamilyFiltration p M) [DecidableEq (OnePoint (PrimeFieldClosure p))] :
    CompletedFamilyFiltration.divisorDegree (insert s N') (Function.update z s x) ξ = CompletedFamilyFiltration.divisorDegree N' z ξ + CompletedFamilyFiltration.asymptoticJetPairing s x ξ := by
  unfold CompletedFamilyFiltration.divisorDegree
  rw [Finset.sum_insert hs, Function.update_self]
  have h : ∑ w ∈ N', CompletedFamilyFiltration.asymptoticJetPairing w (Function.update z s x w) ξ = ∑ w ∈ N', CompletedFamilyFiltration.asymptoticJetPairing w (z w) ξ :=
    Finset.sum_congr rfl fun w hw ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hw hs)]
  rw [h]
  ring

end ShuktaAnalysis.Cone.ProjectiveAssemblySupport
end
end
end
