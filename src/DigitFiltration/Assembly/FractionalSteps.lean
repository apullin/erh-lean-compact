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

/-- A digit weight is supported when it is measurable, uniformly bounded, and zero outside the digit interval. -/
def IsIntervalSupportedDigitWeight (p : ℕ) (γ : ℝ → ℝ≥0) : Prop :=
  Measurable γ ∧ (∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) ∧ ∀ μ ∉ openDigitInterval p, γ μ = 0

theorem IsIntervalSupportedDigitWeight.add {γ γ' : ℝ → ℝ≥0} (h : IsIntervalSupportedDigitWeight p γ) (h' : IsIntervalSupportedDigitWeight p γ') : IsIntervalSupportedDigitWeight p (γ + γ') := by
  obtain ⟨hm, ⟨B, hB⟩, statusFlagWeight⟩ := h
  obtain ⟨hm', ⟨B', hB'⟩, hv'⟩ := h'
  refine ⟨hm.add hm', ⟨B + B', fun μ ↦ add_le_add (hB μ) (hB' μ)⟩, fun μ hμ ↦ ?_⟩
  simp [statusFlagWeight μ hμ, hv' μ hμ]

theorem IsIntervalSupportedDigitWeight.joinVal {ι : Type} {t : Finset ι} {γ : ι → ℝ → ℝ≥0} (h : ∀ i ∈ t, IsIntervalSupportedDigitWeight p (γ i)) :
    IsIntervalSupportedDigitWeight p (∑ i ∈ t, γ i) := by
  classical
  revert h
  refine Finset.induction_on t (fun _ ↦ ?_) (fun a s ha ih h ↦ ?_)
  · refine ⟨?_, ⟨0, fun μ ↦ ?_⟩, fun μ _ ↦ ?_⟩
    · simp only [Finset.sum_empty]
      exact measurable_const
    · simp
    · simp
  · rw [Finset.sum_insert ha]
    exact IsIntervalSupportedDigitWeight.add (h a (Finset.mem_insert_self a s)) (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem IsIntervalSupportedDigitWeight.subtractProfiles {γ γ' : ℝ → ℝ≥0} (h : IsIntervalSupportedDigitWeight p γ) (h' : Measurable γ') : IsIntervalSupportedDigitWeight p (γ - γ') := by
  obtain ⟨hm, ⟨B, hB⟩, statusFlagWeight⟩ := h
  refine ⟨hm.sub h', ⟨B, fun μ ↦ (tsub_le_self).trans (hB μ)⟩, fun μ hμ ↦ ?_⟩
  simp [statusFlagWeight μ hμ]

theorem is_supported_digit_weight_of_set (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) :
    IsIntervalSupportedDigitWeight p (restrictedIdentityWeight U) := by
  exact ⟨measurable_set_digit_weight hU, ⟨p, set_digit_weight_le_prime_of_criteria hW hUI⟩, fun μ hμ ↦ digit_weight_profile_comparison fun h ↦ hμ (hUI h)⟩

theorem is_supported_digit_weight_scaled_window {η l : ℝ} (hCharacterizingCondition : truncateAtLevel η l ⊆ openDigitInterval p) : IsIntervalSupportedDigitWeight p ((lo η l).toNNReal • windowIndicator η l) := by
  have hA := is_supported_digit_weight_window hCharacterizingCondition
  have h1 : ∀ μ, windowIndicator η l μ ≤ 1 := fun μ ↦ by
    unfold windowIndicator
    by_cases hμ : μ ∈ truncateAtLevel η l
    · simp [Set.indicator_of_mem hμ]
    · simp [Set.indicator_of_notMem hμ]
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
  refine ⟨fun i ↦ ?_, ⟨B, fun i μ ↦ ?_⟩, fun i μ ↦ ?_, fun i hi ↦ ?_⟩
  · unfold fractionalCutoffProfile; split_ifs
    · exact hg
    · exact hg.const_smul _
    · exact measurable_const
  · unfold fractionalCutoffProfile; split_ifs
    · exact hB μ
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact (mul_le_of_le_one_left zero_le hd).trans (hB μ)
    · exact zero_le
  · unfold fractionalCutoffProfile; split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first | omega | exact le_rfl | exact zero_le | exact mul_le_of_le_one_left zero_le hd
  · unfold fractionalCutoffProfile; funext μ; simp [show ¬ i < m by omega, show i ≠ m by omega]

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
    split_ifs
    · ring
    · rw [digit_weight_pairing_smul_both]
    · rw [digit_weight_pairing_zero_zero]; ring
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
    split_ifs
    · ring
    · rw [digit_weight_dist_sq_smul_both]
    · rw [digit_weight_dist_sq_zero_zero]; ring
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

theorem split_set_assembly_eq_fractional_step (U : Set ℝ) {ε : ℝ≥0} (hε : ε ≤ 1) (v : OnePoint (ZMod p)) :
    projectiveDigitPair S n (upperSplitDigitProfile U m ε) (lowerSplitDigitProfile U m ε) E₁ E₂ v = fractionalProjectiveStep S n m ε (restrictedIdentityWeight U) E₁ E₂ v := by
  rw [fractional_step_eq_cutoff_profiles S hε]
  rfl

/-- For supported digit weights, a projective step on their sum equals the box sum of their projective steps. -/
theorem projective_step_add_weight {γ γ' : ℝ → ℝ≥0} (hγ : IsIntervalSupportedDigitWeight p γ) (hγ' : IsIntervalSupportedDigitWeight p γ') (hm : m < n)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (v : OnePoint (ZMod p)) :
    projectiveStepFiltration S n m (γ + γ') E₁ E₂ v = projectiveStepFiltration S n m γ E₁ E₂ v ⊞₂ projectiveStepFiltration S n m γ' E₁ E₂ v := by
  rw [projective_step_eq_fractional_profiles, projective_step_eq_fractional_profiles, projective_step_eq_fractional_profiles, fractional_cutoff_profile_add, fractional_cutoff_profile_add]
  exact projective_digit_pair_add S (fractional_cutoff_bounded_decreasing hγ hm le_rfl) (fractional_cutoff_bounded_decreasing hγ' hm le_rfl) (fractional_cutoff_bounded_decreasing hγ hm zero_le)
    (fractional_cutoff_bounded_decreasing hγ' hm zero_le) hE v

/-- At a fixed projective point, adding two supported digit weights in the fractional step gives the box sum of their separate steps. -/
theorem fractional_step_add_weight {γ γ' : ℝ → ℝ≥0} (hγ : IsIntervalSupportedDigitWeight p γ) (hγ' : IsIntervalSupportedDigitWeight p γ') (hm : m < n) {ε : ℝ≥0}
    (hε : ε ≤ 1) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (v : OnePoint (ZMod p)) :
    fractionalProjectiveStep S n m ε (γ + γ') E₁ E₂ v = fractionalProjectiveStep S n m ε γ E₁ E₂ v ⊞₂ fractionalProjectiveStep S n m ε γ' E₁ E₂ v := by
  rw [fractional_step_eq_cutoff_profiles S hε, fractional_step_eq_cutoff_profiles S hε, fractional_step_eq_cutoff_profiles S hε, fractional_cutoff_profile_add, fractional_cutoff_profile_add]
  exact projective_digit_pair_add S (fractional_cutoff_bounded_decreasing hγ hm tsub_le_self) (fractional_cutoff_bounded_decreasing hγ' hm tsub_le_self) (fractional_cutoff_bounded_decreasing hγ hm hε)
    (fractional_cutoff_bounded_decreasing hγ' hm hε) hE v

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
  rw [projective_step_eq_fractional_profiles, projective_step_eq_fractional_profiles,
    FiniteGradedFamilyFiltration.projective_assembly_dist_sq S (fractional_cutoff_bounded_decreasing hγ hm le_rfl) (fractional_cutoff_bounded_decreasing hγ hm zero_le)
      (fractional_cutoff_bounded_decreasing hγ' hm le_rfl) (fractional_cutoff_bounded_decreasing hγ' hm zero_le) hE v,
    fractional_profiles_dist_sq_eq hγ hγ' hm, fractional_profiles_dist_sq_eq hγ hγ' hm]
  push_cast
  ring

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
  have hAuxiliaryNumericBound : ∀ i, ∀ μ ∈ openDigitInterval p, fractionalCutoffProfile m 0 γ i μ ≤ fractionalCutoffProfile m 1 γ i μ := fun i μ _ ↦ fractional_cutoff_profile_mono_coeff zero_le i μ
  have hLowerToUpperCutoffComparison : ∀ i, ∀ μ ∈ openDigitInterval p, fractionalCutoffProfile m 0 γ' i μ ≤ fractionalCutoffProfile m 1 γ' i μ := fun i μ _ ↦ fractional_cutoff_profile_mono_coeff zero_le i μ
  by_cases hwv : w = v
  · subst hwv
    rw [pairing_projective_digit_pair_same S (fractional_cutoff_bounded_decreasing hγ hm le_rfl) (fractional_cutoff_bounded_decreasing hγ' hm le_rfl) (fractional_cutoff_bounded_decreasing hγ hm zero_le)
      (fractional_cutoff_bounded_decreasing hγ' hm zero_le) hAuxiliaryNumericBound hLowerToUpperCutoffComparison hE w, fractional_profiles_pairing_eq hγ hγ' hm, fractional_profiles_pairing_eq hγ hγ' hm]
    have := digit_pairing_integral_nonneg (p := p) γ γ'
    positivity
  · rw [pairing_projective_digit_pair_cross S (fractional_cutoff_bounded_decreasing hγ hm le_rfl) (fractional_cutoff_bounded_decreasing hγ' hm le_rfl) (fractional_cutoff_bounded_decreasing hγ hm zero_le)
      (fractional_cutoff_bounded_decreasing hγ' hm zero_le) hAuxiliaryNumericBound hLowerToUpperCutoffComparison hE hwv, fractional_profiles_pairing_eq hγ hγ' hm, fractional_profiles_pairing_eq hγ hγ' hm]
    have := digit_pairing_integral_nonneg (p := p) γ γ'
    positivity

end ShuktaAnalysis.Cone
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime]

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

/-- A scaled window indicator is measurable, bounded by its lower endpoint, and supported in the digit interval when its window lies there. -/
theorem window_weight_measurable_bounded_zero {η l : ℝ} (hCharacterizingCondition : truncateAtLevel η l ⊆ openDigitInterval p) :
    Measurable ((lo η l).toNNReal • windowIndicator η l) ∧ (∀ μ, ((lo η l).toNNReal • windowIndicator η l) μ ≤ (lo η l).toNNReal) ∧
      ∀ μ ∉ openDigitInterval p, ((lo η l).toNNReal • windowIndicator η l) μ = 0 := by
  refine ⟨(measurable_const.indicator measurableSet_Ioo).const_smul _, fun μ ↦ ?_, fun μ hμ ↦ ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, windowIndicator]
    by_cases h : μ ∈ truncateAtLevel η l
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  · have : μ ∉ truncateAtLevel η l := fun h ↦ hμ (hCharacterizingCondition h)
    simp [windowIndicator, Set.indicator_of_notMem this]

variable {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ} {N : Finset (OnePoint (ZMod p))}
  {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

/-- A projective assembly on adjacent flat window cutoffs equals the scaled indexed step on the reduced inputs. -/
theorem window_projective_assembly_eq_indexed {η l : ℝ} (h : DigitFiltrations.FlatLocus p η l) (hCharacterizingCondition : truncateAtLevel η l ⊆ openDigitInterval p) (L : IsFiniteStepPresentation D η l) {m : ℕ}
    (hm : m < n) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (v : OnePoint (ZMod p)) :
    projectiveDigitPair S n (buildLocalModel (m + 1) ((lo η l).toNNReal • windowIndicator η l)) (buildLocalModel m ((lo η l).toNNReal • windowIndicator η l)) E₁ E₂ v =
      (lo η l).toNNReal • indexedStep (L.G (m + 1)) ((L.G m).up (m + 1)) (reducedSubspaceHom p (m + 1) ∘ E₁) (reducedSubspaceHom p (m + 1) ∘ E₂) v := by
  obtain ⟨hmeas, hComparisonUpperBound, hWindowWeightZeroOutside⟩ := window_weight_measurable_bounded_zero hCharacterizingCondition
  have hU := (projective_pair_uniform_and_equivalent (p := p) hE v).1
  have h1 : IsLocallyUniform (projectiveLinearDigit E₁ E₂ v) := IsLocallyUniform.joint_uniform_fst hU
  have h2 : IsLocallyUniform (projectiveComplementDigit E₁ E₂ v) := IsLocallyUniform.snd hU
  unfold projectiveDigitPair indexedStep
  rw [assemble_prefix_eq_partial_digit S hmeas ⟨_, hComparisonUpperBound⟩ hm h1, assemble_prefix_eq_partial_digit S hmeas ⟨_, hComparisonUpperBound⟩ hm.le h2, restrict_supported_digit_weight hWindowWeightZeroOutside,
    S.partial_digit_weight_smul (is_supported_digit_weight_window hCharacterizingCondition) _ hm h1, S.partial_digit_weight_smul (is_supported_digit_weight_window hCharacterizingCondition) _ hm.le h2, smul_box_distrib]
  congr 2
  · show S.Z (windowIndicator η l) (m + 1) (reducedSubspaceHom p (m + 1) ∘ projectiveLinearDigit E₁ E₂ v) = _
    rw [reduce_first_projective_coordinate hm, S.link η l h hCharacterizingCondition L (m + 1) _ (by rw [← reduce_first_projective_coordinate hm]; exact PrimePowerLiftAssembly.lower_truncation_uniform hm h1)]
  · show S.Z (windowIndicator η l) m (reducedSubspaceHom p m ∘ projectiveComplementDigit E₁ E₂ v) = L.G m (reducedSubspaceHom p m ∘ projectiveComplementDigit (reducedSubspaceHom p (m + 1) ∘ E₁) (reducedSubspaceHom p (m + 1) ∘ E₂) v)
    rw [S.link η l h hCharacterizingCondition L m _ (PrimePowerLiftAssembly.lower_truncation_uniform hm.le h2)]
    congr 1
    induction v using OnePoint.rec with
    | infty => funext ω; exact (zmod_truncate_truncate (Nat.le_succ m) hm _).symm
    | coe s => funext ω; exact (zmod_truncate_truncate (Nat.le_succ m) hm _).symm

end ShuktaAnalysis.Cone
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} {m : ℕ}

theorem bounded_decreasing_profile_of_step {j : ℕ} (hj : j ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {B : ℝ≥0}
    (hB : ∀ μ, γ μ ≤ B) : IsBoundedDecreasingDigitProfile n (buildLocalModel j γ) := by
  refine ⟨fun i ↦ ?_, ⟨B, fun i μ ↦ ?_⟩, fun i μ ↦ ?_, fun i hi ↦ ?_⟩
  · unfold buildLocalModel; split_ifs
    · exact hγ
    · exact measurable_const
  · unfold buildLocalModel; split_ifs
    · exact hB μ
    · exact zero_le
  · unfold buildLocalModel; split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · exact zero_le
    · exact le_rfl
  · unfold buildLocalModel; funext μ; simp [show ¬ i < j by omega]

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
    (hm : m < n) {w : DigitSampleSpace → ZMod (p ^ n)} (hw : IsLocallyUniform w) :
    assemblePrimePowerDigitFiltration S n (buildLocalModel (m + 1) ((lo η l).toNNReal • windowIndicator η l)) w =
      (lo η l).toNNReal • L.G (m + 1) (reducedSubspaceHom p (m + 1) ∘ w) := by
  obtain ⟨hmeas, hComparisonUpperBound, hWindowWeightZeroOutside⟩ := window_weight_measurable_bounded_zero hCharacterizingCondition
  rw [assemble_prefix_eq_partial_digit S hmeas ⟨_, hComparisonUpperBound⟩ hm hw, restrict_supported_digit_weight hWindowWeightZeroOutside, S.partial_digit_weight_smul (is_supported_digit_weight_window hCharacterizingCondition) _ hm hw]
  congr 1
  show S.Z (windowIndicator η l) (m + 1) (reducedSubspaceHom p (m + 1) ∘ w) = _
  rw [S.link η l h hCharacterizingCondition L (m + 1) _ (PrimePowerLiftAssembly.lower_truncation_uniform hm hw)]

/-- The assembled flat-window step equals the scaled lift to the next digit level on the reduced input. -/
theorem assemble_window_step_eq_lifted {η l : ℝ} (h : DigitFiltrations.FlatLocus p η l) (hCharacterizingCondition : truncateAtLevel η l ⊆ openDigitInterval p) (L : IsFiniteStepPresentation D η l)
    (hm : m < n) {w : DigitSampleSpace → ZMod (p ^ n)} (hw : IsLocallyUniform w) :
    assemblePrimePowerDigitFiltration S n (buildLocalModel m ((lo η l).toNNReal • windowIndicator η l)) w =
      (lo η l).toNNReal • (L.G m).up (m + 1) (reducedSubspaceHom p (m + 1) ∘ w) := by
  obtain ⟨hmeas, hComparisonUpperBound, hWindowWeightZeroOutside⟩ := window_weight_measurable_bounded_zero hCharacterizingCondition
  rw [assemble_prefix_eq_partial_digit S hmeas ⟨_, hComparisonUpperBound⟩ hm.le hw, restrict_supported_digit_weight hWindowWeightZeroOutside, S.partial_digit_weight_smul (is_supported_digit_weight_window hCharacterizingCondition) _ hm.le hw]
  congr 1
  show S.Z (windowIndicator η l) m (reducedSubspaceHom p m ∘ w) = L.G m (reducedSubspaceHom p m ∘ (reducedSubspaceHom p (m + 1) ∘ w))
  rw [S.link η l h hCharacterizingCondition L m _ (PrimePowerLiftAssembly.lower_truncation_uniform hm.le hw)]
  congr 1
  funext ω
  exact (zmod_truncate_truncate (Nat.le_succ m) hm _).symm

/-- Assembly of a weighted combination of adjacent flat-window steps equals the scaled box sum of the two corresponding reduced filtrations. -/
theorem assemble_window_mixed_steps_eq {η l : ℝ} (h : DigitFiltrations.FlatLocus p η l) (hCharacterizingCondition : truncateAtLevel η l ⊆ openDigitInterval p) (L : IsFiniteStepPresentation D η l)
    (hm : m < n) {w : DigitSampleSpace → ZMod (p ^ n)} (hw : IsLocallyUniform w) (ε ε' : ℝ≥0) :
    assemblePrimePowerDigitFiltration S n (ε • buildLocalModel m ((lo η l).toNNReal • windowIndicator η l) + ε' • buildLocalModel (m + 1) ((lo η l).toNNReal • windowIndicator η l)) w =
      (lo η l).toNNReal • (ε • (L.G m).up (m + 1) (reducedSubspaceHom p (m + 1) ∘ w) ⊞₂ ε' • L.G (m + 1) (reducedSubspaceHom p (m + 1) ∘ w)) := by
  obtain ⟨hmeas, hComparisonUpperBound, -⟩ := window_weight_measurable_bounded_zero hCharacterizingCondition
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
    have h0 := h.width_pos
    have h4 := h.width_lt_one_quarter
    have hpos : 0 < (1 + η / 2) / (1 - η / 4) := div_pos (by linarith) (by linarith)
    have hle : (1 + η / 2) / (1 - η / 4) ≤ 3 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
    unfold windowLogWidth
    rw [Real.exp_log hpos, NNReal.coe_one, mul_one]
    linarith
  have key := SuccessorFiltrationRealization.Lift.interpolated_window_lift_plane_bound h (L.good m) hPointwiseCompatibility N hFirstWitness (α := 1) le_rfl hPointwiseFormula s
  have hNormalizedApproximationBound : dist (((N.card : ℝ≥0) * (lo η l).toNNReal)⁻¹ • realPlaceFourierKernel p N (fun v ↦ (lo η l).toNNReal •
        indexedStep (fun E ↦ (1 - 1 : ℝ≥0) • (L.G m).up (m + 1) E ⊞₂ (1 : ℝ≥0) • L.G (m + 1) E) ((L.G m).up (m + 1))
          (reducedSubspaceHom p (m + 1) ∘ E₁) (reducedSubspaceHom p (m + 1) ∘ E₂) v) s)
        (indexedStep (fun E ↦ (1 - (1 - (N.card : ℝ≥0)⁻¹)) • (L.G m).up (m + 1) E ⊞₂ (1 - (N.card : ℝ≥0)⁻¹) • L.G (m + 1) E)
          (fun E ↦ (1 - (N.card : ℝ≥0)⁻¹) • (L.G m).up (m + 1) E ⊞₂ (N.card : ℝ≥0)⁻¹ • L.G (m + 1) E)
          (reducedSubspaceHom p (m + 1) ∘ E₁) (reducedSubspaceHom p (m + 1) ∘ E₂) s) ≤ η * √(2 * windowLogWidth η) / N.card := key.2.2
  have hIntegrandFormula : (fun E ↦ (1 - 1 : ℝ≥0) • (L.G m).up (m + 1) E ⊞₂ (1 : ℝ≥0) • L.G (m + 1) E) = L.G (m + 1) := by
    funext E
    simp
  rw [hIntegrandFormula] at hNormalizedApproximationBound
  have idempotent_sub_one_mem_prime_pow : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N.card))
  rw [tsub_tsub_cancel_of_le idempotent_sub_one_mem_prime_pow] at hNormalizedApproximationBound
  have node_prime_approx : projectiveStepFiltration S n m ((lo η l).toNNReal • windowIndicator η l) E₁ E₂ = fun v ↦ (lo η l).toNNReal •
      indexedStep (L.G (m + 1)) ((L.G m).up (m + 1)) (reducedSubspaceHom p (m + 1) ∘ E₁) (reducedSubspaceHom p (m + 1) ∘ E₂) v := by
    funext v
    exact window_projective_assembly_eq_indexed S h hCharacterizingCondition L hm hE v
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
  calc (c : ℝ) * dist (c⁻¹ • X) _ ≤ c * (η * √(2 * windowLogWidth η) / N.card) :=
        mul_le_mul_of_nonneg_left hNormalizedApproximationBound c.coe_nonneg
    _ = lo η l * (η * √(2 * windowLogWidth η)) := by
        rw [hCardMulLoEq, div_eq_mul_inv]
        have hinv : (N.card : ℝ) * (N.card : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hIndexScalePositive.ne'
        linear_combination (lo η l * (η * √(2 * windowLogWidth η))) * hinv

/-- For an open set, the scaled fractional step's squared norm is bounded by its pairing with the real kernel of the corresponding projective step. -/
theorem norm_sq_le_open_set_kernel_pairing (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ openDigitInterval p) (hm : m < n)
    (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (s : OnePoint (ZMod p)) :
    radialNorm ((N.card : ℝ≥0) • fractionalProjectiveStep S n m (N.card : ℝ≥0)⁻¹ (restrictedIdentityWeight U) E₁ E₂ s) ^ 2 ≤
      conePairing (realPlaceFourierKernel p N (projectiveStepFiltration S n m (restrictedIdentityWeight U) E₁ E₂) s) ((N.card : ℝ≥0) • fractionalProjectiveStep S n m (N.card : ℝ≥0)⁻¹ (restrictedIdentityWeight U) E₁ E₂ s) := by
  have h3 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have hIndexPos : (0 : ℝ) < (N.card : ℝ≥0) := by push_cast; linarith
  have hε2 : (N.card : ℝ≥0)⁻¹ + (N.card : ℝ≥0)⁻¹ ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [← two_mul, mul_inv_le_iff₀ (by linarith)]
    linarith
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := le_tsub_of_add_le_left hε2
  have idempotent_sub_one_mem_prime_pow : (N.card : ℝ≥0)⁻¹ ≤ 1 := le_trans le_self_add hε2
  have hε0 : (0 : ℝ) < ((N.card : ℝ≥0)⁻¹ : ℝ≥0) := by
    rw [NNReal.coe_inv]; exact inv_pos.mpr hIndexPos
  have ha : (0 : ℝ) < ((1 - (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) :=
    lt_of_lt_of_le hε0 (NNReal.coe_le_coe.mpr hε)
  set k : ℝ≥0 := (N.card : ℝ≥0)
  set ε : ℝ≥0 := k⁻¹
  set c : ℝ := 2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2
  have hc : 0 < c := by
    have h1 := sq_pos_of_pos ha
    have h2 : (0 : ℝ) ≤ 2 * m := by positivity
    have h4 := sq_nonneg (ε : ℝ)
    linarith
  have hMeasurableCells : MeasurableSet U := hU.measurableSet
  have hRestrictedComparison : IsIntervalSupportedDigitWeight p (restrictedIdentityWeight U) := is_supported_digit_weight_of_set hW hMeasurableCells hUI
  set ξ := realPlaceFourierKernel p N (projectiveStepFiltration S n m (restrictedIdentityWeight U) E₁ E₂) s with hξ
  set A : ℝ := 12 * radialNorm ξ + 8 with hA
  apply FlatWindowPairing.norm_sq_le_pairing_of_approximation (max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)))
  intro t hPositiveOrNonneg hAlmostEverywhereCondition
  obtain ⟨η, Λ, hη, hSeparatedFlatWindows, hsub, hWindowApproximationError⟩ := exists_open_weight_window_approx S.seven_le_prime hU hUI (pow_pos hPositiveOrNonneg 2)
  have hI : ∀ l ∈ Λ, truncateAtLevel η l ⊆ openDigitInterval p := fun l hl ↦ (hsub l hl).trans hUI
  have hPl : ∀ l ∈ Λ, IsIntervalSupportedDigitWeight p (FlatWindowPairing.encodedInput η l) := fun l hl ↦ is_supported_digit_weight_scaled_window (hI l hl)
  have hWindowWeightSumSupported : IsIntervalSupportedDigitWeight p (∑ l ∈ Λ, FlatWindowPairing.encodedInput η l) := IsIntervalSupportedDigitWeight.joinVal (t := Λ) hPl
  have hWindowApproxDistSqLt : digitWeightDistSq p (restrictedIdentityWeight U) (∑ l ∈ Λ, FlatWindowPairing.encodedInput η l) < t ^ 2 := hWindowApproximationError
  have hP0 : ∀ l, 0 ≤ digitWeightPairing p (FlatWindowPairing.encodedInput η l) (FlatWindowPairing.encodedInput η l) := fun l ↦
    integral_nonneg fun μ ↦ by positivity
  have hWindowTermPairingLower : ∀ l ∈ Λ, (k : ℝ) ^ 2 * c * digitWeightPairing p (FlatWindowPairing.encodedInput η l) (FlatWindowPairing.encodedInput η l) -
      A * t * digitWeightPairing p (FlatWindowPairing.encodedInput η l) (FlatWindowPairing.encodedInput η l) ≤
      conePairing ξ (k • fractionalProjectiveStep S n m ε (FlatWindowPairing.encodedInput η l) E₁ E₂ s) := by
    intro l hl
    have embedTransportSlot := hSeparatedFlatWindows.par l hl
    have hle : FlatWindowPairing.encodedInput η l ≤ restrictedIdentityWeight U := FlatWindowPairing.window_weight_le_set_weight (hsub l hl)
    have hSplitApproximation : IsIntervalSupportedDigitWeight p (restrictedIdentityWeight U - FlatWindowPairing.encodedInput η l) := IsIntervalSupportedDigitWeight.subtractProfiles hRestrictedComparison (hPl l hl).1
    have hsplit : projectiveStepFiltration S n m (restrictedIdentityWeight U) E₁ E₂ = fun v ↦
        projectiveStepFiltration S n m (FlatWindowPairing.encodedInput η l) E₁ E₂ v ⊞₂ projectiveStepFiltration S n m (restrictedIdentityWeight U - FlatWindowPairing.encodedInput η l) E₁ E₂ v := by
      funext v
      rw [← projective_step_add_weight S (hPl l hl) hSplitApproximation hm hE v, add_tsub_cancel_of_le hle]
    have hWindowKernelPerturbationPairing := real_kernel_box_pairing_lower_bound N (projectiveStepFiltration S n m (FlatWindowPairing.encodedInput η l) E₁ E₂)
      (projectiveStepFiltration S n m (restrictedIdentityWeight U - FlatWindowPairing.encodedInput η l) E₁ E₂) s
    rw [← hsplit, ← hξ] at hWindowKernelPerturbationPairing
    have hZeroOrNonnegativeSum : 0 ≤ ∑ v ∈ N, ∑ w ∈ N,
        conePairing (projectiveStepFiltration S n m (FlatWindowPairing.encodedInput η l) E₁ E₂ w) (projectiveStepFiltration S n m (restrictedIdentityWeight U - FlatWindowPairing.encodedInput η l) E₁ E₂ v) :=
      Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun w _ ↦ projective_step_pairing_nonneg S (hPl l hl) hSplitApproximation hm hE w v
    have hLocalPairingEstimate : dist (realPlaceFourierKernel p N (projectiveStepFiltration S n m (FlatWindowPairing.encodedInput η l) E₁ E₂) s)
        (k • fractionalProjectiveStep S n m ε (FlatWindowPairing.encodedInput η l) E₁ E₂ s) ≤ lo η l * (η * √(2 * windowLogWidth η)) :=
      window_kernel_dist_fractional_step S embedTransportSlot (hI l hl) hm hk hE s
    have key := FlatWindowPairing.pairing_ge_of_dist_le_and_self_le (u := ξ) (by linarith) hLocalPairingEstimate
    have hRequiredEstimate := FlatWindowPairing.flat_window_errors_le_self_pairing embedTransportSlot hPositiveOrNonneg hAlmostEverywhereCondition hη.le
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
      calc (lo η l * (η * √(2 * windowLogWidth η))) ^ 2 = lo η l ^ 2 * (η ^ 2 * (2 * windowLogWidth η)) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
        _ ≤ l ^ 2 * (η ^ 2 * (2 * windowLogWidth η)) :=
            mul_le_mul_of_nonneg_right hEndpointUpperComparison (mul_nonneg (sq_nonneg _) (by linarith))
        _ = 2 * (η * l) ^ 2 * windowLogWidth η := by ring
    have hδ : lo η l * (η * √(2 * windowLogWidth η)) ≤ 4 * t * digitWeightPairing p (FlatWindowPairing.encodedInput η l) (FlatWindowPairing.encodedInput η l) :=
      ((le_abs_self _).trans (Real.abs_le_sqrt hWindowDistErrorSqLe)).trans hRequiredEstimate.1
    have hδ2 := hWindowDistErrorSqLe.trans hRequiredEstimate.2
    have h1 := mul_le_mul_of_nonneg_left hδ (radial_norm_nonneg ξ)
    have hNormPreservation : radialNorm (k • fractionalProjectiveStep S n m ε (FlatWindowPairing.encodedInput η l) E₁ E₂ s) ^ 2 =
        (k : ℝ) ^ 2 * c * digitWeightPairing p (FlatWindowPairing.encodedInput η l) (FlatWindowPairing.encodedInput η l) := by
      rw [radial_norm_smul, mul_pow, ← cone_pairing_self, fractional_step_pairing_eq S (hPl l hl) (hPl l hl) hm hε hE s]
      ring
    rw [hA]
    linarith
  have hPairingSumUpperBound : ∑ l ∈ Λ, conePairing ξ (k • fractionalProjectiveStep S n m ε (FlatWindowPairing.encodedInput η l) E₁ E₂ s) ≤
      conePairing ξ (k • fractionalProjectiveStep S n m ε (∑ l ∈ Λ, FlatWindowPairing.encodedInput η l) E₁ E₂ s) := by
    simp_rw [cone_pairing_smul_right]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_pairing_le_fractional_step_sum S Λ (γ := fun l ↦ FlatWindowPairing.encodedInput η l) hPl hm idempotent_sub_one_mem_prime_pow hE ξ s) (NNReal.coe_nonneg k)
  have hAssembledNormFormula : radialNorm (k • fractionalProjectiveStep S n m ε (∑ l ∈ Λ, FlatWindowPairing.encodedInput η l) E₁ E₂ s) ^ 2 =
      (k : ℝ) ^ 2 * c * ∑ l ∈ Λ, digitWeightPairing p (FlatWindowPairing.encodedInput η l) (FlatWindowPairing.encodedInput η l) := by
    rw [radial_norm_smul, mul_pow, ← cone_pairing_self, fractional_step_pairing_eq S hWindowWeightSumSupported hWindowWeightSumSupported hm hε hE s, FlatWindowPairing.disjoint_window_sum_self_pairing hSeparatedFlatWindows hI]
    ring
  have hUniformPointwiseBound : ((k : ℝ) ^ 2 * c - A * t) * ∑ l ∈ Λ, digitWeightPairing p (FlatWindowPairing.encodedInput η l) (FlatWindowPairing.encodedInput η l) ≤
      conePairing ξ (k • fractionalProjectiveStep S n m ε (∑ l ∈ Λ, FlatWindowPairing.encodedInput η l) E₁ E₂ s) := by
    refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum hWindowTermPairingLower).trans hPairingSumUpperBound)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hS0 : 0 ≤ ∑ l ∈ Λ, digitWeightPairing p (FlatWindowPairing.encodedInput η l) (FlatWindowPairing.encodedInput η l) :=
    Finset.sum_nonneg fun l _ ↦ hP0 l
  refine ⟨k • fractionalProjectiveStep S n m ε (∑ l ∈ Λ, FlatWindowPairing.encodedInput η l) E₁ E₂ s, ?_, ?_⟩
  ·
    rw [dist_scale_cone_points]
    have hSecondComparisonInequality := fractional_projective_step_dist_sq S hRestrictedComparison hWindowWeightSumSupported hm idempotent_sub_one_mem_prime_pow hE s
    have hsq := Real.sq_sqrt hc.le
    have hs0 := Real.sqrt_nonneg c
    have hd : dist (fractionalProjectiveStep S n m ε (∑ l ∈ Λ, FlatWindowPairing.encodedInput η l) E₁ E₂ s)
        (fractionalProjectiveStep S n m ε (restrictedIdentityWeight U) E₁ E₂ s) ≤ √c * t := by
      rw [dist_comm]
      by_contra hlt
      push_neg at hlt
      have hst : 0 ≤ √c * t := mul_nonneg hs0 hPositiveOrNonneg.le
      have hmul := mul_lt_mul'' hlt hlt hst hst
      have hct : c * digitWeightDistSq p (restrictedIdentityWeight U) (∑ l ∈ Λ, FlatWindowPairing.encodedInput η l) < c * t ^ 2 :=
        mul_lt_mul_of_pos_left hWindowApproxDistSqLt hc
      nlinarith
    calc (k : ℝ) * dist (fractionalProjectiveStep S n m ε (∑ l ∈ Λ, FlatWindowPairing.encodedInput η l) E₁ E₂ s)
          (fractionalProjectiveStep S n m ε (restrictedIdentityWeight U) E₁ E₂ s) ≤ k * (√c * t) := mul_le_mul_of_nonneg_left hd (NNReal.coe_nonneg k)
      _ = (k * √c) * t := by ring
      _ ≤ max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)) * t := mul_le_mul_of_nonneg_right (le_max_left _ _) hPositiveOrNonneg.le
  ·
    rw [hAssembledNormFormula]
    refine le_trans ?_ hUniformPointwiseBound
    have hAuxiliaryScaleInequality : 0 < (k : ℝ) ^ 2 * c := by positivity
    have hC : A / ((k : ℝ) ^ 2 * c) ≤ max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)) := le_max_right _ _
    rw [div_le_iff₀ hAuxiliaryScaleInequality] at hC
    have hScaleLeThreshold := mul_le_mul_of_nonneg_right hC hPositiveOrNonneg.le
    have hCS := mul_le_mul_of_nonneg_right hScaleLeThreshold hS0
    nlinarith

end ShuktaAnalysis.Cone
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime]

theorem isOpen_digit_interval_of_criteria (hW : HasExplicitDigitIntervalCriteria) : IsOpen (openDigitInterval p) := by
  rw [hW.1 p]
  exact isOpen_Ioo

/-- A measurable subset of the digit interval has an open superset inside the interval with arbitrarily small excess logarithmic measure. -/
theorem exists_open_digit_superset_small_diff (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ V, IsOpen V ∧ U ⊆ V ∧ V ⊆ openDigitInterval p ∧ (logDigitMeasure p).real (V \ U) < ρ := by
  haveI := ProjectorDecomposition.log_digit_measure_finite (p := p)
  obtain ⟨V₀, hMeasurableSetSubsetOpen, hOpenNeighborhood, -, hlt⟩ :=
    hU.exists_isOpen_diff_lt (μ := logDigitMeasure p) (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr hρ).ne'
  refine ⟨V₀ ∩ openDigitInterval p, hOpenNeighborhood.inter (isOpen_digit_interval_of_criteria hW), fun x hx ↦ ⟨hMeasurableSetSubsetOpen hx, hUI hx⟩, Set.inter_subset_right, ?_⟩
  have hle : logDigitMeasure p ((V₀ ∩ openDigitInterval p) \ U) ≤ logDigitMeasure p (V₀ \ U) :=
    measure_mono (Set.diff_subset_diff_left Set.inter_subset_left)
  exact ENNReal.toReal_lt_of_lt_ofReal (hle.trans_lt hlt)

/-- Both orders of the squared weight distance for nested digit sets are bounded by the prime squared times their difference measure. -/
theorem set_digit_weight_dist_sq_le_measure (hW : HasExplicitDigitIntervalCriteria) {U V : Set ℝ} (hU : MeasurableSet U) (hV : MeasurableSet V) (hUV : U ⊆ V)
    (hOuterSetSubsetDigitInterval : V ⊆ openDigitInterval p) :
    digitWeightDistSq p (restrictedIdentityWeight V) (restrictedIdentityWeight U) ≤ (p : ℝ) ^ 2 * (logDigitMeasure p).real (V \ U) ∧
      digitWeightDistSq p (restrictedIdentityWeight U) (restrictedIdentityWeight V) ≤ (p : ℝ) ^ 2 * (logDigitMeasure p).real (V \ U) := by
  haveI := ProjectorDecomposition.log_digit_measure_finite (p := p)
  have hPointwiseRewrite : ∀ μ, ((restrictedIdentityWeight V μ : ℝ) - restrictedIdentityWeight U μ) ^ 2 ≤ (V \ U).indicator (fun _ ↦ (p : ℝ) ^ 2) μ := by
    intro μ
    by_cases hμU : μ ∈ U
    · have hOuterSetMembership := hUV hμU
      rw [Set.indicator_of_notMem fun h ↦ h.2 hμU]
      unfold restrictedIdentityWeight
      rw [Set.indicator_of_mem hμU, Set.indicator_of_mem hOuterSetMembership]
      simp
    · by_cases hOuterSetMembership : μ ∈ V
      · rw [Set.indicator_of_mem (show μ ∈ V \ U from ⟨hOuterSetMembership, hμU⟩)]
        unfold restrictedIdentityWeight
        rw [Set.indicator_of_notMem hμU, Set.indicator_of_mem hOuterSetMembership]
        have h1 := one_lt_and_lt_prime_of_digit_mem hW (hOuterSetSubsetDigitInterval hOuterSetMembership)
        rw [Real.coe_toNNReal _ (by linarith [h1.1])]
        simp only [NNReal.coe_zero, sub_zero]
        nlinarith [h1.1, h1.2]
      · rw [Set.indicator_of_notMem fun h ↦ hOuterSetMembership h.1]
        unfold restrictedIdentityWeight
        rw [Set.indicator_of_notMem hμU, Set.indicator_of_notMem hOuterSetMembership]
        simp
  have hint : Integrable ((V \ U).indicator fun _ ↦ (p : ℝ) ^ 2) (logDigitMeasure p) :=
    (integrable_const _).indicator (hV.diff hU)
  have rayClassCharacterData : ∫ μ, (V \ U).indicator (fun _ ↦ (p : ℝ) ^ 2) μ ∂logDigitMeasure p = (p : ℝ) ^ 2 * (logDigitMeasure p).real (V \ U) := by
    rw [integral_indicator_const _ (hV.diff hU), smul_eq_mul, mul_comm]
  constructor
  · unfold digitWeightDistSq
    rw [← rayClassCharacterData]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ ↦ sq_nonneg _) hint
      (Filter.Eventually.of_forall hPointwiseRewrite)
  · unfold digitWeightDistSq
    rw [← rayClassCharacterData]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ ↦ sq_nonneg _) hint
      (Filter.Eventually.of_forall fun μ ↦ ?_)
    show ((restrictedIdentityWeight U μ : ℝ) - restrictedIdentityWeight V μ) ^ 2 ≤ _
    rw [show ((restrictedIdentityWeight U μ : ℝ) - restrictedIdentityWeight V μ) ^ 2 = ((restrictedIdentityWeight V μ : ℝ) - restrictedIdentityWeight U μ) ^ 2 by ring]
    exact hPointwiseRewrite μ

theorem inv_node_card_le_one_sub_inv {N : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N.card) :
    (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := by
  have h1 : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N.card))
  rw [← NNReal.coe_le_coe, NNReal.coe_sub h1]
  have three_le_node_count : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have : (N.card : ℝ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) three_le_node_count
  push_cast
  linarith

variable {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} {m : ℕ} {U : Set ℝ}

/-- For an open subset of the digit interval, the real kernel of projective steps equals the cardinality-scaled fractional step with reciprocal split. -/
theorem real_kernel_step_eq_of_open_set (hW : HasExplicitDigitIntervalCriteria) {V : Set ℝ} (hV : IsOpen V) (hOuterSetSubsetDigitInterval : V ⊆ openDigitInterval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (s : OnePoint (ZMod p)) :
    realPlaceFourierKernel p N (projectiveStepFiltration S n m (restrictedIdentityWeight V) E₁ E₂) s = (N.card : ℝ≥0) • fractionalProjectiveStep S n m (N.card : ℝ≥0)⁻¹ (restrictedIdentityWeight V) E₁ E₂ s := by
  have hε := inv_node_card_le_one_sub_inv hk
  have idempotent_sub_one_mem_prime_pow : (N.card : ℝ≥0)⁻¹ ≤ 1 := hε.trans tsub_le_self
  refine FlatWindowPairing.eq_of_norm_sq_le_and_pairing_ge ?_ (norm_sq_le_open_set_kernel_pairing S hW hV hOuterSetSubsetDigitInterval hm hk hE s)
  have hUniformUpperOrConvexity := step_real_kernel_norm_sq_upper S hW hV.measurableSet hOuterSetSubsetDigitInterval hm hk hE s
  rw [← split_set_assembly_eq_fractional_step S V idempotent_sub_one_mem_prime_pow s, split_profile_assembly_norm_sq S hW hV.measurableSet hOuterSetSubsetDigitInterval hm hε hE (N.card : ℝ≥0) s]
  refine hUniformUpperOrConvexity.trans (le_of_eq ?_)
  have hIndexPos : (N.card : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
    exact this.ne'
  rw [NNReal.coe_sub idempotent_sub_one_mem_prime_pow]
  push_cast
  field_simp
  ring

theorem fourier_pairing_lower_bound (hW : HasExplicitDigitIntervalCriteria) (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (s : OnePoint (ZMod p)) :
    radialNorm ((N.card : ℝ≥0) • projectiveDigitPair S n (upperSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) ^ 2 ≤
      conePairing (realPlaceFourierKernel p N (fun v ↦ projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v) s)
        ((N.card : ℝ≥0) • projectiveDigitPair S n (upperSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) := by
  have hε := inv_node_card_le_one_sub_inv hk
  have idempotent_sub_one_mem_prime_pow : (N.card : ℝ≥0)⁻¹ ≤ 1 := hε.trans tsub_le_self
  have hIndexPos : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  have hAdmissibleWeightBound := is_supported_digit_weight_of_set hW hU hUI
  have key : realPlaceFourierKernel p N (projectiveStepFiltration S n m (restrictedIdentityWeight U) E₁ E₂) s =
      (N.card : ℝ≥0) • fractionalProjectiveStep S n m (N.card : ℝ≥0)⁻¹ (restrictedIdentityWeight U) E₁ E₂ s := by
    refine eq_of_forall_dist_le fun δ hδ ↦ ?_
    set ρ : ℝ := (δ / (2 * N.card)) ^ 2 / (2 * m + 2) with chosenRhoDef
    have hρ : 0 < ρ := by positivity
    have hp0 : (0 : ℝ) < (p : ℝ) ^ 2 := by
      have := (Fact.out : p.Prime).pos
      positivity
    obtain ⟨V, hVo, hUV, hOuterSetSubsetDigitInterval, hBaseInFrameFlat⟩ := exists_open_digit_superset_small_diff hW hU hUI (div_pos hρ hp0)
    obtain ⟨hOuterToInnerWeightDistBound, hInnerToOuterWeightDistBound⟩ := set_digit_weight_dist_sq_le_measure hW hU hVo.measurableSet hUV hOuterSetSubsetDigitInterval
    have hScaledPairingBound : (p : ℝ) ^ 2 * (logDigitMeasure p).real (V \ U) ≤ ρ := by
      rw [lt_div_iff₀ hp0] at hBaseInFrameFlat
      linarith
    have hWindowTargetPairingBound := is_supported_digit_weight_of_set hW hVo.measurableSet hOuterSetSubsetDigitInterval
    have hb : 0 ≤ δ / (2 * N.card) := by positivity
    have hRightRadiusPos : (2 * m + 2) * ρ = (δ / (2 * N.card)) ^ 2 := by
      rw [chosenRhoDef]
      field_simp
    have node_prime_approx : ∀ v, dist (projectiveStepFiltration S n m (restrictedIdentityWeight U) E₁ E₂ v) (projectiveStepFiltration S n m (restrictedIdentityWeight V) E₁ E₂ v) ≤ δ / (2 * N.card) := by
      intro v
      refine (sq_le_sq₀ dist_nonneg hb).1 ?_
      rw [projective_step_dist_sq S hAdmissibleWeightBound hWindowTargetPairingBound hm hE v, ← hRightRadiusPos]
      have h0 : 0 ≤ digitWeightDistSq p (restrictedIdentityWeight U) (restrictedIdentityWeight V) := integral_nonneg fun _ ↦ sq_nonneg _
      nlinarith [hInnerToOuterWeightDistBound, hScaledPairingBound]
    have hFractionalStepComparison : dist (fractionalProjectiveStep S n m (N.card : ℝ≥0)⁻¹ (restrictedIdentityWeight V) E₁ E₂ s)
        (fractionalProjectiveStep S n m (N.card : ℝ≥0)⁻¹ (restrictedIdentityWeight U) E₁ E₂ s) ≤ δ / (2 * N.card) := by
      refine (sq_le_sq₀ dist_nonneg hb).1 ?_
      rw [fractional_projective_step_dist_sq S hWindowTargetPairingBound hAdmissibleWeightBound hm idempotent_sub_one_mem_prime_pow hE s, ← hRightRadiusPos]
      have h0 : 0 ≤ digitWeightDistSq p (restrictedIdentityWeight V) (restrictedIdentityWeight U) := integral_nonneg fun _ ↦ sq_nonneg _
      have e1 : ((1 - (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 ≤ 1 := by
        have : ((1 - (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast tsub_le_self
        nlinarith [NNReal.coe_nonneg (1 - (N.card : ℝ≥0)⁻¹)]
      have e2 : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 ≤ 1 := by
        have : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast idempotent_sub_one_mem_prime_pow
        nlinarith [NNReal.coe_nonneg (N.card : ℝ≥0)⁻¹]
      nlinarith [hOuterToInnerWeightDistBound, hScaledPairingBound]
    calc dist (realPlaceFourierKernel p N (projectiveStepFiltration S n m (restrictedIdentityWeight U) E₁ E₂) s)
          ((N.card : ℝ≥0) • fractionalProjectiveStep S n m (N.card : ℝ≥0)⁻¹ (restrictedIdentityWeight U) E₁ E₂ s)
        ≤ dist (realPlaceFourierKernel p N (projectiveStepFiltration S n m (restrictedIdentityWeight U) E₁ E₂) s) (realPlaceFourierKernel p N (projectiveStepFiltration S n m (restrictedIdentityWeight V) E₁ E₂) s) +
            dist (realPlaceFourierKernel p N (projectiveStepFiltration S n m (restrictedIdentityWeight V) E₁ E₂) s)
              ((N.card : ℝ≥0) • fractionalProjectiveStep S n m (N.card : ℝ≥0)⁻¹ (restrictedIdentityWeight U) E₁ E₂ s) := dist_triangle _ _ _
      _ ≤ ∑ _v ∈ N, δ / (2 * N.card) + (N.card : ℝ≥0) * (δ / (2 * N.card)) := by
          refine add_le_add ((ProjectiveDigit.dist_fiber_le_sum_dist N s).trans (Finset.sum_le_sum fun v _ ↦ node_prime_approx v)) ?_
          rw [real_kernel_step_eq_of_open_set S hW hVo hOuterSetSubsetDigitInterval hm hk hE s, dist_scale_cone_points]
          exact mul_le_mul_of_nonneg_left hFractionalStepComparison (NNReal.coe_nonneg _)
      _ = δ := by
          rw [Finset.sum_const, nsmul_eq_mul, NNReal.coe_natCast]
          field_simp
          ring
  rw [← split_set_assembly_eq_fractional_step S U idempotent_sub_one_mem_prime_pow s] at key
  have hDerivedComparison : realPlaceFourierKernel p N (fun v ↦ projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v) s =
      (N.card : ℝ≥0) • projectiveDigitPair S n (upperSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s := key
  rw [hDerivedComparison, cone_pairing_self]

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
  have h3 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have hε2 : (N.card : ℝ≥0)⁻¹ + (N.card : ℝ≥0)⁻¹ ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [← two_mul, mul_inv_le_iff₀ (by linarith)]
    linarith
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := le_tsub_of_add_le_left hε2
  have idempotent_sub_one_mem_prime_pow : (N.card : ℝ≥0)⁻¹ ≤ 1 := le_trans le_self_add hε2
  apply FlatWindowPairing.eq_of_norm_sq_le_and_pairing_ge
  · rw [split_profile_assembly_norm_sq S hW hU hUI hm hε hE]
    refine (step_real_kernel_norm_sq_upper S hW hU hUI hm hk hE s).trans (le_of_eq ?_)
    rw [NNReal.coe_sub idempotent_sub_one_mem_prime_pow]
    push_cast
    field_simp
    ring
  · exact fourier_pairing_lower_bound S hW hU hUI hm hk hE s

end ShuktaAnalysis.Cone
namespace ShuktaAnalysis.Cone.FractionalStepPairings
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone

variable {p : ℕ} [Fact p.Prime] {U : Set ℝ}

theorem restrict_set_digit_weight_of_subset (hUI : U ⊆ openDigitInterval p) : restrictToDigitInterval p (restrictedIdentityWeight U) = restrictedIdentityWeight U := by
  funext μ
  by_cases hμ : μ ∈ U
  · simp [restrictToDigitInterval, Set.indicator_of_mem (hUI hμ)]
  · simp [restrictToDigitInterval, restrictedIdentityWeight, hμ]

theorem restrict_digit_interval_smul (c : ℝ≥0) (γ : ℝ → ℝ≥0) : restrictToDigitInterval p (c • γ) = c • restrictToDigitInterval p γ := by
  funext μ
  by_cases hμ : μ ∈ openDigitInterval p <;> simp [restrictToDigitInterval, hμ]

theorem digit_pairing_smul_left_smul_right (a b : ℝ≥0) (γ γ' : ℝ → ℝ≥0) : digitWeightPairing p (a • γ) (b • γ') = a * b * digitWeightPairing p γ γ' := by
  unfold digitWeightPairing
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

/-- Pairing two profiles built from fixed weights factors into the sum of their scalar coefficient products and the pairing of the restricted weights. -/
theorem profile_pairing_smul_weights_eq_sum (hUI : U ⊆ openDigitInterval p) (n : ℕ) {f g : ℕ → ℝ → ℝ≥0} (cf cg : ℕ → ℝ≥0) (hf : ∀ i, f i = cf i • restrictedIdentityWeight U)
    (hg : ∀ i, g i = cg i • restrictedIdentityWeight U) :
    limitTowerPairing p n f g = (∑ i ∈ Finset.range n, (cf i * cg i : ℝ)) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := by
  unfold limitTowerPairing
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hf, hg, restrict_digit_interval_smul, restrict_digit_interval_smul, restrict_set_digit_weight_of_subset hUI, digit_pairing_smul_left_smul_right]

theorem sum_range_constant_then_terminal (A B : ℝ) {m n : ℕ} (hm : m < n) :
    ∑ i ∈ Finset.range n, (if i < m then A else if i = m then B else 0) = m * A + B := by
  obtain ⟨t, rfl⟩ : ∃ t, n = m + 1 + t := ⟨n - m - 1, by omega⟩
  induction t with
  | zero =>
    rw [Nat.add_zero, Finset.sum_range_succ, if_neg (lt_irrefl m), if_pos rfl]
    have : ∑ i ∈ Finset.range m, (if i < m then A else if i = m then B else 0) = ∑ _i ∈ Finset.range m, A :=
      Finset.sum_congr rfl fun i hi ↦ if_pos (Finset.mem_range.1 hi)
    rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  | succ t ih =>
    rw [← Nat.add_assoc, Finset.sum_range_succ, ih (by omega), if_neg (by omega), if_neg (by omega), add_zero]

theorem set_weight_measurable_and_le_prime (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) :
    Measurable (restrictedIdentityWeight U) ∧ ∀ μ, restrictedIdentityWeight U μ ≤ (p : ℝ≥0) := by
  refine ⟨measurable_real_toNNReal.indicator hU, fun μ ↦ ?_⟩
  by_cases hμ : μ ∈ U
  · have h := (hUI hμ).2
    simp only [restrictedIdentityWeight, Set.indicator_of_mem hμ]
    rw [Real.toNNReal_le_iff_le_coe]
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    push_cast
    linarith
  · simp [restrictedIdentityWeight, hμ]

/-- Antitone coefficients bounded by one and vanishing past the depth give a bounded decreasing profile when applied to a measurable set weight. -/
theorem bounded_decreasing_of_antitone_coeffs (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {n : ℕ} {f : ℕ → ℝ → ℝ≥0} (cf : ℕ → ℝ≥0)
    (hf : ∀ i, f i = cf i • restrictedIdentityWeight U) (hc1 : ∀ i, cf i ≤ 1) (hUniformFamilyEstimate : ∀ i, cf (i + 1) ≤ cf i)
    (hz : ∀ i, n ≤ i → cf i = 0) : IsBoundedDecreasingDigitProfile n f := by
  obtain ⟨hmeas, hComparisonUpperBound⟩ := set_weight_measurable_and_le_prime hU hUI
  refine ⟨fun i ↦ ?_, ⟨p, fun i μ ↦ ?_⟩, fun i μ ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hf]; exact hmeas.const_smul _
  · rw [hf, Pi.smul_apply, smul_eq_mul]
    calc cf i * restrictedIdentityWeight U μ ≤ 1 * p := mul_le_mul (hc1 i) (hComparisonUpperBound μ) (by positivity) zero_le_one
      _ = p := one_mul _
  · rw [hf, hf, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hUniformFamilyEstimate i) (by positivity)
  · rw [hf, hz i hi, zero_smul]

theorem sum_cutoff_coeff_products_eq {m n : ℕ} (hm : m < n) (x₀ x₁ y₀ y₁ : ℝ≥0) :
    ∑ i ∈ Finset.range n, (((if i < m then x₀ else if i = m then x₁ else 0 : ℝ≥0) : ℝ) *
      ((if i < m then y₀ else if i = m then y₁ else 0 : ℝ≥0) : ℝ)) = m * ((x₀ : ℝ) * y₀) + (x₁ : ℝ) * y₁ := by
  rw [← sum_range_constant_then_terminal ((x₀ : ℝ) * y₀) ((x₁ : ℝ) * y₁) hm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h]
  · simp
  · simp [not_lt.2 h.le, h.ne']

theorem step_succ_set_weight_cutoff_coeff (m i : ℕ) :
    buildLocalModel (m + 1) (restrictedIdentityWeight U) i = (if i < m then 1 else if i = m then 1 else 0 : ℝ≥0) • restrictedIdentityWeight U := by
  unfold buildLocalModel
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h, Nat.lt_succ_of_lt h]
  · simp
  · simp [not_lt.2 h.le, h.ne', show ¬ i < m + 1 by omega]

theorem step_set_weight_cutoff_coeff (m i : ℕ) :
    buildLocalModel m (restrictedIdentityWeight U) i = (if i < m then 1 else if i = m then 0 else 0 : ℝ≥0) • restrictedIdentityWeight U := by
  unfold buildLocalModel
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h]
  · simp
  · simp [not_lt.2 h.le, h.ne']

theorem upper_split_profile_cutoff_coeff (m : ℕ) (ε : ℝ≥0) (i : ℕ) :
    upperSplitDigitProfile U m ε i = (if i < m then 1 else if i = m then 1 - ε else 0 : ℝ≥0) • restrictedIdentityWeight U := by
  unfold upperSplitDigitProfile
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h]
  · simp
  · simp [not_lt.2 h.le, h.ne']

theorem lower_split_profile_cutoff_coeff (m : ℕ) (ε : ℝ≥0) (i : ℕ) :
    lowerSplitDigitProfile U m ε i = (if i < m then 1 else if i = m then ε else 0 : ℝ≥0) • restrictedIdentityWeight U := by
  unfold lowerSplitDigitProfile
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h]
  · simp
  · simp [not_lt.2 h.le, h.ne']

theorem bounded_decreasing_of_cutoff_coeffs (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m n : ℕ} (hm : m < n) {f : ℕ → ℝ → ℝ≥0}
    (x₁ : ℝ≥0) (hx : x₁ ≤ 1) (hf : ∀ i, f i = (if i < m then 1 else if i = m then x₁ else 0 : ℝ≥0) • restrictedIdentityWeight U) :
    IsBoundedDecreasingDigitProfile n f := by
  refine bounded_decreasing_of_antitone_coeffs hU hUI _ hf (fun i ↦ ?_) (fun i ↦ ?_) (fun i hi ↦ ?_)
  · split_ifs <;> simp [hx]
  · rcases lt_trichotomy (i + 1) m with h | h | h
    · simp [h, show i < m by omega]
    · simp [h, show i < m by omega, hx]
    · simp [not_lt.2 h.le, h.ne']
  · simp [show ¬ i < m by omega, show i ≠ m by omega]

end ShuktaAnalysis.Cone.FractionalStepPairings
namespace ShuktaAnalysis.Cone.FractionalStepPairings
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {U : Set ℝ} {N : Finset (OnePoint (ZMod p))}

theorem inv_projective_card_mul_card (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ * N.card = 1 :=
  inv_mul_cancel₀ (by exact_mod_cast (show N.card ≠ 0 by omega))

theorem inv_projective_card_le_one (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ ≤ 1 := by
  have h1 : (1 : ℝ≥0) ≤ N.card := by exact_mod_cast (show 1 ≤ N.card by omega)
  calc (N.card : ℝ≥0)⁻¹ = (N.card : ℝ≥0)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (N.card : ℝ≥0)⁻¹ * N.card := by gcongr
    _ = 1 := inv_projective_card_mul_card hk

theorem inv_card_le_complement_of_three_le (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := by
  have h3 : (3 : ℝ≥0) ≤ N.card := by exact_mod_cast hk
  have h : (N.card : ℝ≥0)⁻¹ * 3 ≤ 1 := by
    calc (N.card : ℝ≥0)⁻¹ * 3 ≤ (N.card : ℝ≥0)⁻¹ * N.card := by gcongr
      _ = 1 := inv_projective_card_mul_card hk
  apply le_tsub_of_add_le_right
  calc (N.card : ℝ≥0)⁻¹ + (N.card : ℝ≥0)⁻¹ ≤ (N.card : ℝ≥0)⁻¹ * 3 := by
        rw [mul_comm, show (3 : ℝ≥0) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
        exact le_add_of_nonneg_right zero_le'
    _ ≤ 1 := h

theorem cutoff_profile_le_of_coeff_le {m : ℕ} {f g : ℕ → ℝ → ℝ≥0} {x₀ x₁ y₀ y₁ : ℝ≥0}
    (hf : ∀ i, f i = (if i < m then x₀ else if i = m then x₁ else 0 : ℝ≥0) • restrictedIdentityWeight U)
    (hg : ∀ i, g i = (if i < m then y₀ else if i = m then y₁ else 0 : ℝ≥0) • restrictedIdentityWeight U) (h₀ : x₀ ≤ y₀) (h₁ : x₁ ≤ y₁) :
    ∀ i μ, f i μ ≤ g i μ := by
  intro i μ
  rw [hf, hg, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  split_ifs
  · exact h₀
  · exact h₁
  · exact le_rfl

variable {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n m : ℕ} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

/-- At the same point the step and its reciprocal-cardinality split pair to an explicit multiple of the set-weight self-pairing. -/
theorem step_split_pairing_eq (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (v : OnePoint (ZMod p)) :
    conePairing (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v)
             (projectiveDigitPair S n (upperSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v) =
      (2 * m + 1 - (N.card : ℝ)⁻¹) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := by
  have idempotent_sub_one_mem_prime_pow := inv_projective_card_le_one hk
  have hb := bounded_decreasing_of_cutoff_coeffs hU hUI hm 1 le_rfl (step_succ_set_weight_cutoff_coeff (U := U) m)
  have he := bounded_decreasing_of_cutoff_coeffs hU hUI hm 0 (zero_le') (step_set_weight_cutoff_coeff (U := U) m)
  have hB := bounded_decreasing_of_cutoff_coeffs hU hUI hm (1 - (N.card : ℝ≥0)⁻¹) tsub_le_self (upper_split_profile_cutoff_coeff (U := U) m _)
  have hPointwiseCompatibility := bounded_decreasing_of_cutoff_coeffs hU hUI hm (N.card : ℝ≥0)⁻¹ idempotent_sub_one_mem_prime_pow (lower_split_profile_cutoff_coeff (U := U) m _)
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
  have hB := bounded_decreasing_of_cutoff_coeffs hU hUI hm (1 - (N.card : ℝ≥0)⁻¹) tsub_le_self (upper_split_profile_cutoff_coeff (U := U) m _)
  have hPointwiseCompatibility := bounded_decreasing_of_cutoff_coeffs hU hUI hm (N.card : ℝ≥0)⁻¹ idempotent_sub_one_mem_prime_pow (lower_split_profile_cutoff_coeff (U := U) m _)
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
  refine (CompletedFamilyFiltration.slope_pairing_le_fiber_pairing _ _ _).trans (le_of_eq ?_)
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

theorem reduced_hom_full_depth_comp_eq (E : DigitSampleSpace → ZMod (p ^ n)) : reducedSubspaceHom p n ∘ E = E := by
  funext ω
  simp [reducedSubspaceHom]

theorem IsFixedOverVariable.fixed_assemble_prime_power_filtration {E : DigitSampleSpace → ZMod (p ^ n)} (ha : IsBoundedDecreasingDigitProfile n a) (hE : IsLocallyUniform E) : IsFixedOverVariable E (assemblePrimePowerDigitFiltration S n a E) := by
  have h := (assemble_prime_power_eq_reduction S ha le_rfl hE).1
  rwa [reduced_hom_full_depth_comp_eq] at h

theorem projective_line_determined_by_pair (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    IsDeterminedBy (projectiveLinearDigit E₁ E₂ v) (commonRefinement E₁ E₂) := by
  intro ω ω' h
  simp only [commonRefinement, Prod.mk.injEq] at h
  cases v with
  | infty => simp [projectiveLinearDigit, h.2]
  | coe s => simp [projectiveLinearDigit, h.1, h.2]

theorem second_projective_coord_factors (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    IsDeterminedBy (projectiveComplementDigit (p := p) E₁ E₂ v) (commonRefinement E₁ E₂) := by
  intro ω ω' h
  simp only [commonRefinement, Prod.mk.injEq] at h
  cases v with
  | infty => simp [projectiveComplementDigit, h.1]
  | coe s => simp [projectiveComplementDigit, h.2]

theorem IsFixedOverVariable.fixed_projective_profile_assembly (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (v : OnePoint (ZMod p)) : IsFixedOverVariable (commonRefinement E₁ E₂) (projectiveDigitPair S n a c E₁ E₂ v) := by
  have hl := (projective_pair_uniform_and_equivalent (p := p) hE v).1
  exact EntropyProjection.stabilizer_fixed_box ((IsFixedOverVariable.fixed_assemble_prime_power_filtration S ha hl.joint_uniform_fst).mono (projective_line_determined_by_pair E₁ E₂ v))
    ((IsFixedOverVariable.fixed_assemble_prime_power_filtration S hc hl.snd).mono (second_projective_coord_factors E₁ E₂ v))

end ShuktaAnalysis.Cone.ProjectiveAssemblySupport
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] (η : FrobeniusFamilyFiltration p W.M) (s : OnePoint (PrimeFieldClosure p))

theorem slope_pairing_smul_of_fibers_fixed {g : DigitRenamingGroup} (hg : ∀ s', g • η.evaluationFiber s' = η.evaluationFiber s') (z : W.M.F) :
    CompletedFamilyFiltration.asymptoticJetPairing s (g • z) η = CompletedFamilyFiltration.asymptoticJetPairing s z η := by
  have hη : η.hom (W.act.hom g) (W.subspace_action_preserves_rank g Unit) = η :=
    CompletedFamilyFiltration.completed_filtration_ext_eval _ _ fun s' ↦ by rw [CompletedFamilyFiltration.hom_evaluation_fiber]; exact hg s'
  conv_lhs => rw [← hη]
  exact CompletedFamilyFiltration.slope_pairing_map_eq η s z (W.act.hom g) (W.subspace_action_preserves_rank g Unit)

theorem continuous_local_pairing : Continuous fun z : W.M.F ↦ CompletedFamilyFiltration.asymptoticJetPairing s z η := by
  refine LipschitzWith.continuous (K := (radialNorm η).toNNReal) (LipschitzWith.of_dist_le_mul fun z z' ↦ ?_)
  have h1 := CompletedFamilyFiltration.slope_pairing_sub_le_dist_mul_norm η s z z'
  have h2 := CompletedFamilyFiltration.slope_pairing_sub_le_dist_mul_norm η s z' z
  rw [dist_comm z' z] at h2
  rw [Real.dist_eq, abs_le, Real.coe_toNNReal _ (show (0 : ℝ) ≤ radialNorm η from dist_nonneg)]
  constructor <;> linarith

/-- For a finitely supported filtration, invariance of the slope pairing under the input stabilizer gives a lower bound on its value at the stabilizer projection. -/
theorem slope_pairing_le_stabilizer_projection {Δ : Type} {T : DigitSampleSpace → Δ} {I : Finset RichIndex} (hT : DependsOn T (I : Set RichIndex)) {u : W.M.F}
    (hu : IsFixedOffCoordinates I u) (hinv : ∀ g : DigitRenamingGroup, renameDigits g T = T → CompletedFamilyFiltration.asymptoticJetPairing s (g • u) η = CompletedFamilyFiltration.asymptoticJetPairing s u η) :
    CompletedFamilyFiltration.asymptoticJetPairing s u η ≤ CompletedFamilyFiltration.asymptoticJetPairing s (projFixedOverVariable T u) η := by
  refine StabilizerProjection.proj_stabilizer_mem_of_orbit_mem (I₀ := ∅) (Finset.disjoint_empty_right _) hT hu
    (A := {w | CompletedFamilyFiltration.asymptoticJetPairing s u η ≤ CompletedFamilyFiltration.asymptoticJetPairing s w η}) ⟨isClosed_le continuous_const (continuous_local_pairing η s), ?_, ⟨u, show CompletedFamilyFiltration.asymptoticJetPairing s u η ≤ CompletedFamilyFiltration.asymptoticJetPairing s u η from le_rfl⟩⟩ ?_
  · intro x hx y hy t ht
    have hx' : CompletedFamilyFiltration.asymptoticJetPairing s u η ≤ CompletedFamilyFiltration.asymptoticJetPairing s x η := hx
    have hy' : CompletedFamilyFiltration.asymptoticJetPairing s u η ≤ CompletedFamilyFiltration.asymptoticJetPairing s y η := hy
    refine le_trans ?_ (CompletedFamilyFiltration.slope_pairing_has_pairing_properties η s x y t ht)
    nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hx'), mul_nonneg ht.1 (sub_nonneg.2 hy')]
  · intro g J hg _ _
    exact le_of_eq (hinv g hg).symm

end ShuktaAnalysis.Cone
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations
open Shukta.DigitFiltrations.DigitProbabilityLemmas

section IsScalarShiftCompat
variable {N : ℕ} {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {Y : DigitSampleSpace → Γ} {independentCopies : DigitSampleSpace → Fin N → Γ}

omit [AddCommGroup Γ] in
theorem indep_coord_complement_of_joint_uniform {T : DigitSampleSpace → Fin N → Γ} (hT : IsLocallyUniform T) (k : Fin N) :
    Indep (fun ω ↦ T ω k) (fun ω (j : {j : Fin N // j ≠ k}) ↦ T ω j) :=
  ((locally_uniform_pair_iff (E := fun ω ↦ T ω k) (E' := fun ω (j : {j : Fin N // j ≠ k}) ↦ T ω j)).1
    (locally_uniform_comp_equiv hT (Equiv.piSplitAt k fun _ ↦ Γ))).2.2

/-- A common additive shift of a jointly uniform coordinate family stays uniform and is independent of the base shift variable. -/
theorem joint_uniform_translate_indep_base (hYW : IsLocallyUniform (commonRefinement Y independentCopies)) :
    IsLocallyUniform (fun ω j ↦ Y ω + independentCopies ω j) ∧ Indep (fun ω j ↦ Y ω + independentCopies ω j) Y := by
  obtain ⟨-, hW, hi⟩ := locally_uniform_pair_iff.1 hYW
  exact Indep.shearTransform hW hi.symm fun y ↦ Equiv.addLeft fun _ ↦ y

/-- A single translated coordinate is uniform and independent of the entire unshifted coordinate family. -/
theorem uniform_single_shift_indep_family (hYW : IsLocallyUniform (commonRefinement Y independentCopies)) (k : Fin N) :
    IsLocallyUniform (fun ω ↦ Y ω + independentCopies ω k) ∧ Indep (fun ω ↦ Y ω + independentCopies ω k) independentCopies := by
  obtain ⟨hY, -, hi⟩ := locally_uniform_pair_iff.1 hYW
  exact Indep.shearTransform hY hi fun w ↦ Equiv.addRight (w k)

end IsScalarShiftCompat

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] (η : FrobeniusFamilyFiltration p W.M) (s : OnePoint (PrimeFieldClosure p))

/-- Many shifts fixing the kernel fibers bound the change in slope pairing by a partition term and an error inversely proportional to the square root count. -/
theorem scalar_shift_slope_pairing_bound {N : ℕ} (hN : 1 ≤ N) {Γ Γ' : Type} [Fintype Γ] [AddCommGroup Γ] {L : DigitSampleSpace → Γ'} {Y : DigitSampleSpace → Γ}
    {independentCopies : DigitSampleSpace → Fin N → Γ} (hYW : IsLocallyUniform (commonRefinement Y independentCopies)) (hIndependentInputFamilies : Indep L (commonRefinement Y independentCopies)) {z : W.M.F} (hz : IsNonpositiveOnFixedPoints z)
    (hBaseFiltrationFixedByInput : IsFixedOverVariable L z) {e : (DigitSampleSpace → Γ) → W.M.F} (he : IsEquivariantReplicationFamily e) (c : ℝ≥0) (σ : Fin N → DigitRenamingGroup)
    (hShiftsFixTestInput : ∀ j, renameDigits (σ j) L = L) (hShiftsTranslateCoordinate : ∀ j, renameDigits (σ j) Y = fun ω ↦ Y ω + independentCopies ω j)
    (hShiftsFixKernelFibers : ∀ j s', σ j • η.evaluationFiber s' = η.evaluationFiber s') :
    CompletedFamilyFiltration.asymptoticJetPairing s (z ⊞₂ e Y) η - c * conePairing (kernelPartitionFiltration W Y) (e Y) - radialNorm (e Y) * dist η (CompletedFamilyFiltration.constantLift _ (c • kernelPartitionFiltration W independentCopies)) / √(N : ℝ) ≤
      CompletedFamilyFiltration.asymptoticJetPairing s z η := by
  classical
  obtain ⟨hY, hW, hBaseShiftFamilyIndependent⟩ := locally_uniform_pair_iff.1 hYW
  have hBaseVariableLocal : Loc Y := hY.1
  have hShiftFamilyLocal : Loc independentCopies := hW.1
  have hT : IsLocallyUniform (fun ω j ↦ Y ω + independentCopies ω j) := (joint_uniform_translate_indep_base hYW).1
  have hShiftedCoordIndependentOfBase : ∀ k : Fin N, Indep (fun ω ↦ Y ω + independentCopies ω k) Y := fun k ↦
    (joint_uniform_translate_indep_base hYW).2.mono (fun ω ω' h ↦ congrFun h k) (determined_by_refl Y)
  have hShiftedCoordIndependentOfFamily : ∀ k : Fin N, Indep (fun ω ↦ Y ω + independentCopies ω k) independentCopies := fun k ↦ (uniform_single_shift_indep_family hYW k).2
  have hU : ∀ k (h : k < N), Indep (fun ω ↦ Y ω + independentCopies ω ⟨k, h⟩)
      (fun ω (j : {j : Fin N // (j : ℕ) < k}) ↦ Y ω + independentCopies ω j.1) := fun k h ↦
    (indep_coord_complement_of_joint_uniform hT ⟨k, h⟩).mono (determined_by_refl _) fun ω ω' h' ↦ funext fun j ↦
      congrFun h' ⟨j.1, fun hj ↦ by have hj2 := j.2; rw [hj] at hj2; exact lt_irrefl _ hj2⟩
  have hApproxWeightOrInputCompatibility : ∀ k : Fin N, IsDeterminedBy (fun ω ↦ Y ω + independentCopies ω k) (commonRefinement Y independentCopies) := fun k ω ω' h ↦ by
    have h1 : Y ω = Y ω' := congrArg Prod.fst h
    have h2 : independentCopies ω = independentCopies ω' := congrArg Prod.snd h
    show Y ω + independentCopies ω k = Y ω' + independentCopies ω' k
    rw [h1, h2]
  have hShiftActionFormula : ∀ k, σ k • e Y = e (fun ω ↦ Y ω + independentCopies ω k) := fun k ↦ by
    rw [he.eqv (σ k) Y hY, hShiftsTranslateCoordinate k]
  have hShiftedFamilyReplicationBound : ∀ k, IsNonpositiveOnFixedPoints (σ k • e Y) := fun k ↦ by
    rw [hShiftActionFormula k]; exact he.replication_bound _ (uniform_single_shift_indep_family hYW k).1
  have hTranslatedFamilyFixedByInput : ∀ k, IsFixedOverVariable (fun ω ↦ Y ω + independentCopies ω k) (σ k • e Y) := fun k ↦ by
    have h := (he.eqv.idempotent_fixes_image hY).smul (σ k)
    rwa [hShiftsTranslateCoordinate k] at h
  have hShiftPreservesRadialNorm : ∀ k, radialNorm (σ k • e Y) = radialNorm (e Y) := fun k ↦ by
    have h := pairing_smul_eq (σ k) (e Y) (e Y)
    rw [cone_pairing_self, cone_pairing_self] at h
    exact (pow_left_inj₀ (radial_norm_nonneg _) (radial_norm_nonneg _) two_ne_zero).1 h
  have hJointPartitionShiftPairingEq : ∀ k, conePairing (kernelPartitionFiltration W (commonRefinement Y independentCopies)) (σ k • e Y) = conePairing (kernelPartitionFiltration W Y) (e Y) := fun k ↦ by
    have hc : kernelPartitionFiltration W (commonRefinement Y independentCopies) = kernelPartitionFiltration W (commonRefinement (fun ω ↦ Y ω + independentCopies ω k) independentCopies) := by
      refine partitionFiltration_eq_of_mutual_factor (fun ω ω' h ↦ ?_) (fun ω ω' h ↦ ?_)
      · have h1 : Y ω + independentCopies ω k = Y ω' + independentCopies ω' k := congrArg Prod.fst h
        have h2 : independentCopies ω = independentCopies ω' := congrArg Prod.snd h
        rw [h2] at h1
        exact Prod.ext (add_right_cancel h1) h2
      · have h1 : Y ω = Y ω' := congrArg Prod.fst h
        have h2 : independentCopies ω = independentCopies ω' := congrArg Prod.snd h
        exact Prod.ext (show Y ω + independentCopies ω k = Y ω' + independentCopies ω' k by rw [h1, h2]) h2
    rw [hc, cone_pairing_comm, (pairing_joint_full_of_indep (W := W) (hShiftedCoordIndependentOfFamily k) (hTranslatedFamilyFixedByInput k)).1, ← hShiftsTranslateCoordinate k, ← smul_partitionFiltration (σ k) hBaseVariableLocal, pairing_smul_eq,
      cone_pairing_comm]
  have hReplicationBoundUnderScaling : ∀ (a : ℝ≥0) {y : W.M.F}, IsNonpositiveOnFixedPoints y → IsNonpositiveOnFixedPoints (a • y) := fun a y hy q hq ↦ by
    rw [cone_pairing_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos a.coe_nonneg (hy q hq)
  have hZeroFiltrationReplicationBound : IsNonpositiveOnFixedPoints (0 : W.M.F) := fun q _ ↦ by rw [cone_pairing_zero_left]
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
      simp only [MetricCone.iteratedBoxSum, Nat.cast_zero, zero_mul, radial_norm_zero, cone_pairing_zero_right, zero_smul_cone_point,
        box_zero_right]
      exact ⟨hZeroFixedByAnyInput _, hZeroFixedByAnyInput _, by norm_num, trivial, trivial⟩
    | succ k ih =>
      intro hk
      have h : k < N := hk
      obtain ⟨finite_alphabet_instance, alphabet_auxiliary_instance, fintype_source_slots, scaled_second_core_le_second_limit, second_cubic_cost_le_core_period⟩ := ih h.le
      have hRescaledTermFormula : e' k = σ ⟨k, h⟩ • e Y := hBasisEmbeddingOrPos k h
      have hShiftedSummandFixedByJoint : IsFixedOverVariable (commonRefinement Y independentCopies) (e' k) := hRescaledTermFormula ▸ (hTranslatedFamilyFixedByInput _).mono (hApproxWeightOrInputCompatibility _)
      show IsFixedOverVariable (commonRefinement Y independentCopies) (MetricCone.iteratedBoxSum e' k ⊞₂ e' k) ∧
        IsFixedOverVariable (fun ω (j : {j : Fin N // (j : ℕ) < k + 1}) ↦ Y ω + independentCopies ω j.1) (MetricCone.iteratedBoxSum e' k ⊞₂ e' k) ∧
        radialNorm (MetricCone.iteratedBoxSum e' k ⊞₂ e' k) ^ 2 = ((k + 1 : ℕ) : ℝ) * radialNorm (e Y) ^ 2 ∧
        conePairing (kernelPartitionFiltration W (commonRefinement Y independentCopies)) (MetricCone.iteratedBoxSum e' k ⊞₂ e' k) = ((k + 1 : ℕ) : ℝ) * conePairing (kernelPartitionFiltration W Y) (e Y) ∧
        MetricCone.iteratedBoxSum (fun i ↦ z ⊞₂ e' i) k ⊞₂ (z ⊞₂ e' k) = ((k + 1 : ℕ) : ℝ≥0) • z ⊞₂ (MetricCone.iteratedBoxSum e' k ⊞₂ e' k)
      refine ⟨(fixed_over_variable_is_closed_cone _).1.box _ finite_alphabet_instance _ hShiftedSummandFixedByJoint, ?_, ?_, ?_, ?_⟩
      · refine (fixed_over_variable_is_closed_cone _).1.box _ (alphabet_auxiliary_instance.mono fun ω ω' h' ↦ funext fun j ↦ ?_) _ ?_
        · exact congrFun h' ⟨j.1, Nat.lt_succ_of_lt j.2⟩
        · rw [hRescaledTermFormula]
          exact (hTranslatedFamilyFixedByInput _).mono fun ω ω' h' ↦ congrFun h' ⟨⟨k, h⟩, Nat.lt_succ_self k⟩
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
  have hScalarNeZero : (N : ℝ≥0) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hSampleCountComparison : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hm : inductiveMean (fun k ↦ z ⊞₂ e' k) (N - 1) = z ⊞₂ (N : ℝ≥0)⁻¹ • MetricCone.iteratedBoxSum e' N := by
    rw [inductive_mean_eq_smul_iterated_box, show ((N - 1 : ℕ) : ℝ≥0) + 1 = N by
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hN],
      Nat.sub_add_cancel hN, hbx, smul_box_distrib, smul_smul, inv_mul_cancel₀ hScalarNeZero, one_smul]
  have hcon : CompletedFamilyFiltration.asymptoticJetPairing s (z ⊞₂ e Y) η ≤ CompletedFamilyFiltration.asymptoticJetPairing s (z ⊞₂ (N : ℝ≥0)⁻¹ • MetricCone.iteratedBoxSum e' N) η := by
    rw [← hm]
    have hK : IsGeodesicConvex {w : W.M.F | CompletedFamilyFiltration.asymptoticJetPairing s (z ⊞₂ e Y) η ≤ CompletedFamilyFiltration.asymptoticJetPairing s w η} := by
      intro a ha b hb t ht
      have ha' : CompletedFamilyFiltration.asymptoticJetPairing s (z ⊞₂ e Y) η ≤ CompletedFamilyFiltration.asymptoticJetPairing s a η := ha
      have hb' : CompletedFamilyFiltration.asymptoticJetPairing s (z ⊞₂ e Y) η ≤ CompletedFamilyFiltration.asymptoticJetPairing s b η := hb
      show CompletedFamilyFiltration.asymptoticJetPairing s (z ⊞₂ e Y) η ≤ CompletedFamilyFiltration.asymptoticJetPairing s (geodesicInterpolate a b t) η
      refine le_trans ?_ (CompletedFamilyFiltration.slope_pairing_has_pairing_properties η s a b t ht)
      nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 ha'), mul_nonneg ht.1 (sub_nonneg.2 hb')]
    refine inductive_mean_mem_convex hK (N - 1) fun i hi ↦ ?_
    have hi' : i < N := by omega
    show CompletedFamilyFiltration.asymptoticJetPairing s (z ⊞₂ e Y) η ≤ CompletedFamilyFiltration.asymptoticJetPairing s (z ⊞₂ e' i) η
    have hx : z ⊞₂ e' i = σ ⟨i, hi'⟩ • (z ⊞₂ e Y) := by rw [smul_box_eq, hBaseFiltrationFixedByInput _ (hShiftsFixTestInput _), hBasisEmbeddingOrPos i hi']
    rw [hx, slope_pairing_smul_of_fibers_fixed η s (hShiftsFixKernelFibers _)]
  have hAveragedShiftBoxFixed : IsFixedOverVariable (commonRefinement Y independentCopies) ((N : ℝ≥0)⁻¹ • MetricCone.iteratedBoxSum e' N) := (fixed_over_variable_is_closed_cone _).1.smul _ _ hFiniteBoxWitness
  have hShiftPartitionFixedByJoint : IsFixedOverVariable (commonRefinement Y independentCopies) (kernelPartitionFiltration W independentCopies) := (partitionFiltration_fixed_by_stabilizer hShiftFamilyLocal).mono (determined_by_pair_right Y independentCopies)
  have hdist : dist (z ⊞₂ (N : ℝ≥0)⁻¹ • MetricCone.iteratedBoxSum e' N) z = radialNorm (e Y) / √(N : ℝ) := by
    have h1 := (box_dist_assoc_of_indep hIndependentInputFamilies hz hBaseFiltrationFixedByInput hAveragedShiftBoxFixed (hZeroFixedByAnyInput _)).1
    rw [box_zero_right] at h1
    rw [h1]
    show radialNorm ((N : ℝ≥0)⁻¹ • MetricCone.iteratedBoxSum e' N) = _
    have hs : radialNorm (MetricCone.iteratedBoxSum e' N) = √(N : ℝ) * radialNorm (e Y) := by
      rw [← Real.sqrt_sq (radial_norm_nonneg (MetricCone.iteratedBoxSum e' N)), hSn, Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (radial_norm_nonneg _)]
    have hOrderOrSquareRelation : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hr0 : √(N : ℝ) ≠ 0 := fun h0 ↦ hSampleCountComparison (by rw [← hOrderOrSquareRelation, h0, zero_mul])
    rw [radial_norm_smul, hs, NNReal.coe_inv, NNReal.coe_natCast]
    generalize √(N : ℝ) = r at hOrderOrSquareRelation hr0 ⊢
    rw [← hOrderOrSquareRelation]
    field_simp
  have hPowLeAvailableWidth : conePairing z (kernelPartitionFiltration W independentCopies) = 0 := pairing_eq_zero_of_indep hIndependentInputFamilies hz hBaseFiltrationFixedByInput hShiftPartitionFixedByJoint
  have hShiftPartitionPairingDropsBase : conePairing (z ⊞₂ (N : ℝ≥0)⁻¹ • MetricCone.iteratedBoxSum e' N) (kernelPartitionFiltration W independentCopies) = conePairing ((N : ℝ≥0)⁻¹ • MetricCone.iteratedBoxSum e' N) (kernelPartitionFiltration W independentCopies) := by
    have hp := (box_product_identities_of_indep hIndependentInputFamilies hz hZeroFiltrationReplicationBound (by rwa [box_zero_right]) hBaseFiltrationFixedByInput (hZeroFixedByAnyInput _) hAveragedShiftBoxFixed hShiftPartitionFixedByJoint).2.1
    rwa [box_zero_left, cone_pairing_zero_right, zero_add] at hp
  have hBasePartitionBoxPairingNonneg : 0 ≤ conePairing (kernelPartitionFiltration W Y) (MetricCone.iteratedBoxSum e' N) := by
    refine le_trans (le_of_eq ?_) (sum_pairing_le_iterated_box_pairing (kernelPartitionFiltration W Y) e' N)
    refine (Finset.sum_eq_zero fun i hi ↦ ?_).symm
    have hi' := Finset.mem_range.1 hi
    rw [hBasisEmbeddingOrPos i hi', cone_pairing_comm]
    exact pairing_eq_zero_of_indep (hShiftedCoordIndependentOfBase _) (hShiftedFamilyReplicationBound _) (hTranslatedFamilyFixedByInput _) (partitionFiltration_fixed_by_stabilizer hBaseVariableLocal)
  have hIntegratedFormula : conePairing ((N : ℝ≥0)⁻¹ • MetricCone.iteratedBoxSum e' N) (kernelPartitionFiltration W independentCopies) ≤ conePairing (kernelPartitionFiltration W Y) (e Y) := by
    have hb := pairing_sum_le_pairing_box ((N : ℝ≥0)⁻¹ • MetricCone.iteratedBoxSum e' N) (kernelPartitionFiltration W Y) (kernelPartitionFiltration W independentCopies)
    rw [← (partition_joint_eq_box_of_indep (W := W) hBaseShiftFamilyIndependent).1, cone_pairing_comm _ (kernelPartitionFiltration W (commonRefinement Y independentCopies)), cone_pairing_comm _ (kernelPartitionFiltration W Y),
      cone_pairing_smul_right, cone_pairing_smul_right, hBranchFiberMembership, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_cancel_left₀ hSampleCountComparison] at hb
    have : 0 ≤ (N : ℝ)⁻¹ * conePairing (kernelPartitionFiltration W Y) (MetricCone.iteratedBoxSum e' N) := mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) hBasePartitionBoxPairingNonneg
    linarith
  have hq := CompletedFamilyFiltration.slope_pairing_mixed_sub_le_dist η (CompletedFamilyFiltration.constantLift _ (c • kernelPartitionFiltration W independentCopies)) s (z ⊞₂ (N : ℝ≥0)⁻¹ • MetricCone.iteratedBoxSum e' N) z
  rw [CompletedFamilyFiltration.pairing_const_family_eq_inner, CompletedFamilyFiltration.pairing_const_family_eq_inner, cone_pairing_smul_right, cone_pairing_smul_right, hShiftPartitionPairingDropsBase, hPowLeAvailableWidth, hdist] at hq
  have hc : (c : ℝ) * conePairing ((N : ℝ≥0)⁻¹ • MetricCone.iteratedBoxSum e' N) (kernelPartitionFiltration W independentCopies) ≤ c * conePairing (kernelPartitionFiltration W Y) (e Y) :=
    mul_le_mul_of_nonneg_left hIntegratedFormula c.coe_nonneg
  have hr : radialNorm (e Y) / √(N : ℝ) * dist η (CompletedFamilyFiltration.constantLift _ (c • kernelPartitionFiltration W independentCopies)) =
      radialNorm (e Y) * dist η (CompletedFamilyFiltration.constantLift _ (c • kernelPartitionFiltration W independentCopies)) / √(N : ℝ) := by ring
  linarith

end ShuktaAnalysis.Cone
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] (η : FrobeniusFamilyFiltration p W.M) (s : OnePoint (PrimeFieldClosure p))

theorem fiberwise_fixed_slope_pairing_action {g : DigitRenamingGroup} (hg : ∀ s', g • η.evaluationFiber s' = η.evaluationFiber s') (z : W.M.F) :
    CompletedFamilyFiltration.asymptoticJetPairing s (g • z) η = CompletedFamilyFiltration.asymptoticJetPairing s z η :=
  slope_pairing_smul_of_fibers_fixed η s hg z

/-- Self-comparison of an equivariant replication family implies that its constant lift pairs nonnegatively with the kernel fixed by a local input. -/
theorem replication_lift_pairing_nonneg {Δ Γ : Type} [Fintype Γ] [AddCommGroup Γ] {T : DigitSampleSpace → Δ} (hT : Loc T) (hη : ∀ s', IsFixedOverVariable T (η.evaluationFiber s'))
    {R : (DigitSampleSpace → Γ) → W.M.F} (hR : IsEquivariantReplicationFamily R) (hAggregateEquality : Le R R) {E : DigitSampleSpace → Γ} (hE : IsLocallyUniform E) :
    0 ≤ conePairing (CompletedFamilyFiltration.constantLift _ (R E)) η := by
  haveI : Infinite (OnePoint (PrimeFieldClosure p)) :=
    Infinite.of_injective (fun x : PrimeFieldClosure p ↦ (x : OnePoint (PrimeFieldClosure p))) OnePoint.coe_injective
  refine ge_of_tendsto (CompletedFamilyFiltration.tendsto_eval_inner_cofinite (CompletedFamilyFiltration.constantLift _ (R E)) η) (Filter.Eventually.of_forall fun s' ↦ ?_)
  rw [CompletedFamilyFiltration.eval_const_filtration]
  exact pairing_invariant_nonneg_of_self_le hR hAggregateEquality hE ((hη s').fixed_over_finite_digits_of_local hT)

/-- For a local input fixing the kernel fibers, projection onto its fixed locus increases the slope pairing of a supported filtration. -/
theorem slope_pairing_le_local_projection {Δ : Type} {T : DigitSampleSpace → Δ} (hT : Loc T) (hη : ∀ s', IsFixedOverVariable T (η.evaluationFiber s')) {u : W.M.F} (hu : IsFixedOverFiniteDigits u) :
    CompletedFamilyFiltration.asymptoticJetPairing s u η ≤ CompletedFamilyFiltration.asymptoticJetPairing s (projFixedOverVariable T u) η := by
  obtain ⟨I₁, hI₁⟩ := hT
  obtain ⟨I₂, hI₂⟩ := hu
  have hRenamedCoordinateSupport : DependsOn (commonRefinement T (restrictDigitCoordinates I₂)) ((I₁ ∪ I₂ : Finset RichIndex) : Set RichIndex) := by
    intro x y hxy
    show (T x, restrictDigitCoordinates I₂ x) = (T y, restrictDigitCoordinates I₂ y)
    refine Prod.ext (hI₁ fun i hi ↦ hxy i ?_) (funext fun i ↦ hxy i ?_)
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hi))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ i.2)
  have hCopySupportControl : IsFixedOffCoordinates (I₁ ∪ I₂) u := (hI₂.mono fun ω ω' h ↦ congrArg Prod.snd h).fixed_off_of_depends_on hRenamedCoordinateSupport
  have hInputDependsOnCombinedSupport : DependsOn T ((I₁ ∪ I₂ : Finset RichIndex) : Set RichIndex) :=
    hI₁.mono (by rw [Finset.coe_union]; exact Set.subset_union_left)
  exact slope_pairing_le_stabilizer_projection η s hInputDependsOnCombinedSupport hCopySupportControl fun g hg ↦ fiberwise_fixed_slope_pairing_action η s (fun s' ↦ hη s' g hg) u

/-- For independent input and remainder variables, the slope pairing is monotone under the comparison of equivariant replication families. -/
theorem slope_pairing_le_of_replication_order {Δ Γ Θ : Type} [Fintype Γ] [AddCommGroup Γ] {T : DigitSampleSpace → Δ} (hT : Loc T) (hη : ∀ s', IsFixedOverVariable T (η.evaluationFiber s'))
    {L : DigitSampleSpace → Γ} {Y : DigitSampleSpace → Θ} (hL : IsLocallyUniform L) (hReferenceIndependence : Indep L Y) (hFirstCoordinateFactorsThroughTest : IsDeterminedBy L T) (hSecondCoordinateControl : IsDeterminedBy Y T)
    {x R : (DigitSampleSpace → Γ) → W.M.F} (hx : IsEquivariantReplicationFamily x) (hR : IsEquivariantReplicationFamily R) (hxR : IsEquivariantReplicationFamily fun E ↦ x E ⊞₂ R E) (hle : Le x R)
    (hAggregateEquality : Le R R) {z' : W.M.F} (hz' : IsNonpositiveOnFixedPoints z') (hIndependentRemainderFixed : IsFixedOverVariable Y z') :
    CompletedFamilyFiltration.asymptoticJetPairing s (x L ⊞₂ z') η ≤ CompletedFamilyFiltration.asymptoticJetPairing s (R L ⊞₂ z') η := by
  have hfix : ∀ {correctionSampleType : Type} {Z : DigitSampleSpace → correctionSampleType} {u v : W.M.F}, IsFixedOverVariable Z u → IsFixedOverVariable Z v → IsFixedOverVariable Z (u ⊞₂ v) :=
    fun hu statusFlagWeight ↦ (fixed_over_variable_is_closed_cone _).1.box _ hu _ statusFlagWeight
  obtain ⟨A, hA, hScaledSizeLeGroupCard⟩ := exists_uniform_indep_of_local Γ hT
  have hPairFactorsThroughTestInput : IsDeterminedBy (commonRefinement L Y) T := fun ω ω' h ↦ Prod.ext (hFirstCoordinateFactorsThroughTest ω ω' h) (hSecondCoordinateControl ω ω' h)
  have hReferenceRelation : Indep A L := hScaledSizeLeGroupCard.mono (fun _ _ h ↦ h) hFirstCoordinateFactorsThroughTest
  have hAugmentedPairIndependentOfRemainder : Indep (commonRefinement A L) Y := ((hScaledSizeLeGroupCard.mono (fun _ _ h ↦ h) hPairFactorsThroughTestInput).box_assoc_on_compatible_points hReferenceIndependence).1
  have hDifferenceAndBaseUniform : IsLocallyUniform (commonRefinement (fun ω ↦ L ω + -A ω) A) := (locally_uniform_pair_iff.2 ⟨hL, hA, hReferenceRelation.symm⟩).joint_uniform_add_fiberwise fun a ↦ -a
  have hDifferenceCoordinateUniform : IsLocallyUniform (fun ω ↦ L ω + -A ω) := hDifferenceAndBaseUniform.joint_uniform_fst
  have hV : ∀ {u : W.M.F}, IsFixedOverVariable A u → IsFixedOverVariable (commonRefinement A L) u := fun h ↦ h.mono fun _ _ h ↦ congrArg Prod.fst h
  have hFixedByLeftOfJointPair : ∀ {u : W.M.F}, IsFixedOverVariable L u → IsFixedOverVariable (commonRefinement A L) u := fun h ↦ h.mono fun _ _ h ↦ congrArg Prod.snd h
  have hDifferenceFixedByJointPair : ∀ {u : W.M.F}, IsFixedOverVariable (fun ω ↦ L ω + -A ω) u → IsFixedOverVariable (commonRefinement A L) u := fun h ↦ h.mono fun ω ω' h ↦ by
    have h1 : A ω = A ω' := congrArg Prod.fst h
    have h2 : L ω = L ω' := congrArg Prod.snd h
    show L ω + -A ω = L ω' + -A ω'
    rw [h1, h2]
  have hCorrespondenceTransfer : ∀ {correctionSampleType : Type} {Z : DigitSampleSpace → correctionSampleType} {u : W.M.F}, IsDeterminedBy Z T → IsFixedOverVariable Z u → IsFixedOverVariable T u := fun integerNodeProjectiveConv h ↦ h.mono integerNodeProjectiveConv
  have hTestCont := hR.eqv.idempotent_fixes_image hDifferenceCoordinateUniform
  have planeQuantizationCutoff := hR.replication_bound _ hDifferenceCoordinateUniform
  have scaledConv := hR.replication_bound _ hL
  have e1 : x L ⊞₂ R (fun ω ↦ L ω + -A ω) = x A ⊞₂ R (fun ω ↦ L ω + -A ω) := by
    have h := hle A (fun ω ↦ L ω + -A ω) hDifferenceAndBaseUniform.swap
    have hsum : (fun ω ↦ A ω + (L ω + -A ω)) = L := funext fun ω ↦ by abel
    rwa [hsum] at h
  have e2 : R L ⊞₂ R A = R (fun ω ↦ L ω + -A ω) ⊞₂ R A := by
    have h := hAggregateEquality (fun ω ↦ L ω + -A ω) A hDifferenceAndBaseUniform
    have hsum : (fun ω ↦ L ω + -A ω + A ω) = L := funext fun ω ↦ by abel
    rwa [hsum] at h
  have s1 := CompletedFamilyFiltration.slope_pairing_add_le_box η s (x L ⊞₂ z') (R fun ω ↦ L ω + -A ω)
  have p1 := replication_lift_pairing_nonneg η hT hη hR hAggregateEquality hDifferenceCoordinateUniform
  have r1 : (x L ⊞₂ z') ⊞₂ R (fun ω ↦ L ω + -A ω) = z' ⊞₂ (x A ⊞₂ R fun ω ↦ L ω + -A ω) := by
    rw [cone_box_comm (x L) z', ← (box_dist_assoc_of_indep hAugmentedPairIndependentOfRemainder.symm hz' hIndependentRemainderFixed (hFixedByLeftOfJointPair (hx.eqv.idempotent_fixes_image hL)) (hDifferenceFixedByJointPair hTestCont)).2, e1]
  have s2 := CompletedFamilyFiltration.slope_pairing_add_le_box η s (z' ⊞₂ (x A ⊞₂ R fun ω ↦ L ω + -A ω)) (R A)
  have p2 := replication_lift_pairing_nonneg η hT hη hR hAggregateEquality hA
  have r2 : (z' ⊞₂ (x A ⊞₂ R fun ω ↦ L ω + -A ω)) ⊞₂ R A = (x A ⊞₂ R A) ⊞₂ (z' ⊞₂ R L) := by
    rw [← (box_dist_assoc_of_indep hAugmentedPairIndependentOfRemainder.symm hz' hIndependentRemainderFixed (hfix (hV (hx.eqv.idempotent_fixes_image hA)) (hDifferenceFixedByJointPair hTestCont)) (hV (hR.eqv.idempotent_fixes_image hA))).2,
      cone_box_comm (x A), ← (box_dist_assoc_of_indep hDifferenceAndBaseUniform.indep_generated_of_disjoint_supports planeQuantizationCutoff hTestCont (hx.eqv.idempotent_fixes_image hA) (hR.eqv.idempotent_fixes_image hA)).2,
      cone_box_comm (x A) (R A), (box_dist_assoc_of_indep hDifferenceAndBaseUniform.indep_generated_of_disjoint_supports planeQuantizationCutoff hTestCont (hR.eqv.idempotent_fixes_image hA) (hx.eqv.idempotent_fixes_image hA)).2, ← e2,
      ← (box_dist_assoc_of_indep hReferenceRelation.symm scaledConv (hR.eqv.idempotent_fixes_image hL) (hR.eqv.idempotent_fixes_image hA) (hx.eqv.idempotent_fixes_image hA)).2,
      (box_dist_assoc_of_indep hAugmentedPairIndependentOfRemainder.symm hz' hIndependentRemainderFixed (hFixedByLeftOfJointPair (hR.eqv.idempotent_fixes_image hL)) (hV (hfix (hR.eqv.idempotent_fixes_image hA) (hx.eqv.idempotent_fixes_image hA)))).2,
      cone_box_comm (z' ⊞₂ R L), cone_box_comm (R A) (x A)]
  have hu : IsFixedOverVariable T (z' ⊞₂ R L) := hfix (hCorrespondenceTransfer hSecondCoordinateControl hIndependentRemainderFixed) (hCorrespondenceTransfer hFirstCoordinateFactorsThroughTest (hR.eqv.idempotent_fixes_image hL))
  have hAuxiliaryJointInputLocal : Loc (commonRefinement A T) := by
    obtain ⟨I₁, h₁⟩ := hA.1
    obtain ⟨I₂, h₂⟩ := hT
    refine ⟨I₁ ∪ I₂, fun ω ω' h ↦ Prod.ext (h₁ fun i hi ↦ h i ?_) (h₂ fun i hi ↦ h i ?_)⟩
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hi))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hi))
  have hfst : ∀ {u : W.M.F}, IsFixedOverVariable A u → IsFixedOverVariable (commonRefinement A T) u := fun h ↦ h.mono fun _ _ h ↦ congrArg Prod.fst h
  have hsnd : ∀ {u : W.M.F}, IsFixedOverVariable T u → IsFixedOverVariable (commonRefinement A T) u := fun h ↦ h.mono fun _ _ h ↦ congrArg Prod.snd h
  have hConcatenatedDefectFormula : IsFixedOverFiniteDigits ((x A ⊞₂ R A) ⊞₂ (z' ⊞₂ R L)) := (hfix (hfst (hxR.eqv.idempotent_fixes_image hA)) (hsnd hu)).fixed_over_finite_digits_of_local hAuxiliaryJointInputLocal
  have hInstantiatedEstimate := slope_pairing_le_local_projection η s hT hη hConcatenatedDefectFormula
  rw [proj_box_eq_proj_right_of_indep hScaledSizeLeGroupCard (fun _ _ h ↦ h) (hxR.replication_bound A hA) (hxR.eqv.idempotent_fixes_image hA) hu,
    (show projFixedOverVariable T (z' ⊞₂ R L) = z' ⊞₂ R L from proj_eq_self_of_mem_closed_convex ((fixed_over_variable_is_closed_cone T).1.is_nonempty_closed_geodesic_convex (fixed_over_variable_is_closed_cone T).2) hu)] at hInstantiatedEstimate
  rw [r1] at s1
  rw [r2] at s2
  rw [cone_box_comm (R L) z']
  linarith

/-- An equivariant replicated term changes the slope pairing by at most a partition pairing and a square-root averaging error under stabilizing shifts. -/
theorem slope_pairing_shift_comparison {N : ℕ} (hN : 1 ≤ N) {Γ Γ' : Type} [Fintype Γ] [AddCommGroup Γ] {L : DigitSampleSpace → Γ'} {Y : DigitSampleSpace → Γ}
    {independentCopies : DigitSampleSpace → Fin N → Γ} (hYW : IsLocallyUniform (commonRefinement Y independentCopies)) (hIndependentInputFamilies : Indep L (commonRefinement Y independentCopies)) {z : W.M.F} (hz : IsNonpositiveOnFixedPoints z)
    (hBaseFiltrationFixedByInput : IsFixedOverVariable L z) {e : (DigitSampleSpace → Γ) → W.M.F} (he : IsEquivariantReplicationFamily e) (c : ℝ≥0) (σ : Fin N → DigitRenamingGroup)
    (hShiftsFixTestInput : ∀ j, renameDigits (σ j) L = L) (hShiftsTranslateCoordinate : ∀ j, renameDigits (σ j) Y = fun ω ↦ Y ω + independentCopies ω j)
    (hShiftsFixKernelFibers : ∀ j s', σ j • η.evaluationFiber s' = η.evaluationFiber s') :
    CompletedFamilyFiltration.asymptoticJetPairing s (z ⊞₂ e Y) η - c * conePairing (kernelPartitionFiltration W Y) (e Y) - radialNorm (e Y) * dist η (CompletedFamilyFiltration.constantLift _ (c • kernelPartitionFiltration W independentCopies)) / √(N : ℝ) ≤
      CompletedFamilyFiltration.asymptoticJetPairing s z η :=
  scalar_shift_slope_pairing_bound η s hN hYW hIndependentInputFamilies hz hBaseFiltrationFixedByInput he c σ hShiftsFixTestInput hShiftsTranslateCoordinate hShiftsFixKernelFibers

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
  let K : T → ℕ := fun t ↦ ⌈B t⌉₊ + 1
  refine ⟨(t : T) → Fin (2 * K t), inferInstance,
    fun σ ↦ S ∩ ⋂ t, (fun μ ↦ ⌊g t μ⌋) ⁻¹' {((σ t : ℕ) : ℤ) - K t}, ?_, ?_, ?_, ?_⟩
  · intro σ
    exact hS.inter (MeasurableSet.iInter fun t ↦ (Int.measurable_floor.comp (hg t)) (measurableSet_singleton _))
  · intro σ τ hSideCondition
    rw [Function.onFun, Set.disjoint_left]
    intro μ h1 h2
    apply hSideCondition
    funext t
    have e1 := Set.mem_iInter.1 h1.2 t
    have e2 := Set.mem_iInter.1 h2.2 t
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at e1 e2
    apply Fin.ext
    omega
  · ext μ
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨σ, h⟩
      exact h.1
    · intro hμ
      have hlo : ∀ t, 0 ≤ ⌊g t μ⌋ + (K t : ℤ) := by
        intro t
        have h1 := (abs_le.1 (hB t μ hμ)).1
        have h2 := Int.lt_floor_add_one (g t μ)
        have h3 := Nat.le_ceil (B t)
        have : (-(K t : ℝ)) < ⌊g t μ⌋ := by simp only [K]; push_cast; linarith
        have : -(K t : ℤ) < ⌊g t μ⌋ := by exact_mod_cast this
        omega
      have hhi : ∀ t, ⌊g t μ⌋ < (K t : ℤ) := by
        intro t
        have h1 := (abs_le.1 (hB t μ hμ)).2
        have h2 := Int.floor_le (g t μ)
        have h3 := Nat.le_ceil (B t)
        have : (⌊g t μ⌋ : ℝ) < K t := by simp only [K]; push_cast; linarith
        exact_mod_cast this
      refine ⟨fun t ↦ ⟨(⌊g t μ⌋ + K t).toNat, by have := hlo t; have := hhi t; omega⟩, hμ, ?_⟩
      refine Set.mem_iInter.2 fun t ↦ ?_
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      have := hlo t
      omega
  · intro t σ
    refine ⟨((σ t : ℕ) : ℤ) - K t, fun μ hμ ↦ ?_⟩
    have e := Set.mem_iInter.1 hμ.2 t
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using e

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
  have hmem : ∀ μ ∈ openDigitInterval p, 1 < μ ∧ μ < p := fun μ h ↦ by rw [hW.1 p] at h; exact h
  set η : ℝ := δ / p with hErrorScaleDef
  have hη : 0 < η := div_pos hδ (by linarith)
  have hMeshTimesDigitLtTolerance : ∀ μ ∈ openDigitInterval p, η * μ < δ := by
    intro μ hμ
    have h1 : η * μ < η * p := mul_lt_mul_of_pos_left (hmem μ hμ).2 hη
    have h2 : η * p = δ := by rw [hErrorScaleDef]; field_simp
    linarith
  let d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0 := fun v m μ ↦ a v m μ - c v m μ
  let r : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0 := fun v m μ ↦
    (⌊(d v m μ : ℝ) / (η * μ)⌋₊ : ℝ≥0) * (η * μ).toNNReal
  let a' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0 := fun v m μ ↦
    if μ ∈ openDigitInterval p then c v m μ + r v m μ else a v m μ
  have hdm : ∀ v m, Measurable (d v m) := fun v m ↦ ((ha v).1 m).sub ((hc v).1 m)
  have hrm : ∀ v m, Measurable (r v m) := fun v m ↦
    (measurable_from_nat.comp (((hdm v m).coe_nnreal_real.div
      (measurable_const.mul measurable_id)).nat_floor)).mul
      ((measurable_const.mul measurable_id).real_toNNReal)
  have hNormOrOrbitWitness : ∀ v m, ∀ μ ∈ openDigitInterval p, c v m μ + r v m μ ≤ a v m μ ∧
      (a v m μ : ℝ) - ((c v m μ + r v m μ : ℝ≥0) : ℝ) < η * μ := by
    intro v m μ hμ
    have hca := (hac v m μ hμ).1
    have ht : 0 < η * μ := mul_pos hη (by linarith [(hmem μ hμ).1])
    have hd : (d v m μ : ℝ) = a v m μ - c v m μ := NNReal.coe_sub hca
    have hr : (r v m μ : ℝ) = (⌊(d v m μ : ℝ) / (η * μ)⌋₊ : ℝ) * (η * μ) := by
      simp only [r, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ ht.le]
    have hx : 0 ≤ (d v m μ : ℝ) / (η * μ) := div_nonneg (NNReal.coe_nonneg _) ht.le
    have h1 := Nat.floor_le hx
    have h2 := Nat.lt_floor_add_one ((d v m μ : ℝ) / (η * μ))
    have hNormalizationStep : (⌊(d v m μ : ℝ) / (η * μ)⌋₊ : ℝ) * (η * μ) ≤ d v m μ := by
      have := mul_le_mul_of_nonneg_right h1 ht.le
      rwa [div_mul_cancel₀ _ ht.ne'] at this
    have h2' : (d v m μ : ℝ) < ((⌊(d v m μ : ℝ) / (η * μ)⌋₊ : ℝ) + 1) * (η * μ) := by
      have := mul_lt_mul_of_pos_right h2 ht
      rwa [div_mul_cancel₀ _ ht.ne'] at this
    constructor
    · rw [← NNReal.coe_le_coe, NNReal.coe_add]
      linarith
    · rw [NNReal.coe_add]
      linarith
  have hVanishing : ∀ v m, n ≤ m → ∀ μ, a v m μ = 0 ∧ c v m μ = 0 ∧ r v m μ = 0 := by
    intro v m hm μ
    have h1 := congrFun ((ha v).2.2.2 m hm) μ
    have h2 := congrFun ((hc v).2.2.2 m hm) μ
    simp only [Pi.zero_apply] at h1 h2
    refine ⟨h1, h2, ?_⟩
    simp [r, d, h1, h2]
  have hUpperApproxLeOriginal : ∀ v m μ, a' v m μ ≤ a v m μ := by
    intro v m μ
    simp only [a']
    split_ifs with h
    · exact (hNormOrOrbitWitness v m μ h).1
    · exact le_rfl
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
        refine ⟨B / (η * 1), fun μ hμ ↦ ?_⟩
        have h := hmem μ hμ
        show |(d v m μ : ℝ) / (η * μ)| ≤ B / (η * 1)
        have hChosenWitnessMem : (d v m μ : ℝ) ≤ B := by
          have : d v m μ ≤ B := (tsub_le_self).trans (hB m μ)
          exact_mod_cast this
        have hMeshTimesDigitPos : 0 < η * μ := mul_pos hη (by linarith [h.1])
        rw [abs_of_nonneg (div_nonneg (NNReal.coe_nonneg _) hMeshTimesDigitPos.le)]
        have hB0 : (0 : ℝ) ≤ B := B.2
        calc (d v m μ : ℝ) / (η * μ) ≤ B / (η * μ) := div_le_div_of_nonneg_right hChosenWitnessMem hMeshTimesDigitPos.le
          _ ≤ B / (η * 1) := div_le_div_of_nonneg_left hB0 (by positivity)
              (mul_le_mul_of_nonneg_left h.1.le hη.le)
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
    · refine ⟨1, one_pos, fun μ hμ ↦ ?_⟩
      exfalso
      have h : ⌊(μ - 1) / δ⌋ = z := hz μ hμ
      have h2 := (hmem μ (hUI i hμ)).1
      have : 0 ≤ ⌊(μ - 1) / δ⌋ := Int.floor_nonneg.2 (div_nonneg (by linarith) hδ.le)
      omega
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
    have h1 : ((c v m μ + r v m μ : ℝ≥0) : ℝ) ≤ a v m μ := by exact_mod_cast h.1
    rw [abs_of_nonneg (by linarith)]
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
  set f : Γ → Δ := fun a ↦ E (Function.surjInv hs a) with hf
  have hPrimalCompletionAgreement : ∀ ω, E ω = f (Z ω) := fun ω ↦ h _ _ (Function.surjInv_eq hs (Z ω)).symm
  have hΓ : 0 < Fintype.card Γ := Fintype.card_pos_iff.2 ⟨Z (Classical.arbitrary DigitSampleSpace)⟩
  have hΔ : 0 < Fintype.card Δ := Fintype.card_pos_iff.2 ⟨E (Classical.arbitrary DigitSampleSpace)⟩
  have hFiberCardOrComparison : ∀ d, Fintype.card {a // f a = d} * Fintype.card Δ = Fintype.card Γ := by
    intro d
    have h1 : uniformEventProb (fun ω ↦ E ω = d) = 1 / Fintype.card Δ := hE.2 d
    have hFunctionEquality : (fun ω ↦ E ω = d) = fun ω ↦ f (Z ω) = d := funext fun ω ↦ by rw [hPrimalCompletionAgreement ω]
    rw [hFunctionEquality, event_prob_of_locally_uniform integerNodeProjectiveConv (fun a ↦ f a = d), SharedLabelAssignment.uniformEventProb] at h1
    rw [Fintype.card_subtype]
    have hSourceCardRealPos : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast hΓ
    have hTargetCardRealPos : (0 : ℝ) < Fintype.card Δ := by exact_mod_cast hΔ
    rw [div_eq_div_iff hSourceCardRealPos.ne' hTargetCardRealPos.ne', one_mul] at h1
    exact_mod_cast h1
  set m := Fintype.card Γ / Fintype.card Δ
  have hm : ∀ d, Fintype.card {a // f a = d} = m := fun d ↦ Nat.eq_div_of_mul_eq_left hΔ.ne' (hFiberCardOrComparison d)
  let e : ∀ d, {a // f a = d} ≃ Fin m := fun d ↦ Fintype.equivFinOfCardEq (hm d)
  let Φ : Γ ≃ Δ × Fin m :=
    (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaEquivProd Δ (Fin m)))
  have hΦ : ∀ a, (Φ a).1 = f a := fun a ↦ rfl
  refine ⟨m, fun ω ↦ (Φ (Z ω)).2, ?_, ?_, ?_⟩
  · have hp : commonRefinement E (fun ω ↦ (Φ (Z ω)).2) = fun ω ↦ Φ (Z ω) := by
      funext ω
      exact Prod.ext (by rw [hΦ]; exact hPrimalCompletionAgreement ω) rfl
    have hu : IsLocallyUniform (commonRefinement E fun ω ↦ (Φ (Z ω)).2) := by
      rw [hp]
      exact DigitProbabilityLemmas.locally_uniform_comp_equiv integerNodeProjectiveConv Φ
    exact (locally_uniform_pair_iff.1 hu).2.2
  · intro ω ω' hω
    have : E ω = E ω' := h _ _ hω
    simp only [commonRefinement, Prod.mk.injEq]
    exact ⟨this, by rw [hω]⟩
  · intro ω ω' hω
    simp only [commonRefinement, Prod.mk.injEq] at hω
    apply Φ.injective
    refine Prod.ext ?_ hω.2
    rw [hΦ, hΦ, ← hPrimalCompletionAgreement, ← hPrimalCompletionAgreement]
    exact hω.1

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
  have hd : Disjoint B.I (K \ B.I) := Finset.disjoint_sdiff
  have hsplit := FiniteDigitModels.disjoint_renamed_subblocks B.g hd
  have hneg : B.negateInput W = (⟨B.g, K \ B.I⟩ : DigitBlock).top W ⊞₂ (⟨B.g, B.I ∪ (K \ B.I)⟩ : DigitBlock).negateInput W :=
    (hsplit.endpointBounds (W := W)).2.2
  have step₁ : conePairing (assembleDigitBox S n A F) ((⟨B.g, K \ B.I⟩ : DigitBlock).top W) +
      conePairing (assembleDigitBox S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : DigitBlock).negateInput W) ≤ conePairing (assembleDigitBox S n A F) (B.negateInput W) := by
    rw [hneg]
    exact pairing_sum_le_pairing_box _ _ _
  have hloc : Loc (renameDigits B.g (restrictDigitCoordinates (K \ B.I))) := (local_restrict_digit_coordinates _).renameDigits B.g
  have hConcatenatedDefectFormula : IsFixedOverFiniteDigits ((⟨B.g, K \ B.I⟩ : DigitBlock).top W) := by
    rw [DigitBlock.partition_filtration_eq_box_complement, smul_partitionFiltration B.g (local_restrict_digit_coordinates _)]
    exact (partitionFiltration_fixed_by_stabilizer hloc).fixed_over_finite_digits_of_local hloc
  have step₂ : 0 ≤ conePairing (assembleDigitBox S n A F) ((⟨B.g, K \ B.I⟩ : DigitBlock).top W) := by
    rw [cone_pairing_comm]
    refine le_trans ?_ (pairing_finset_box_fold _ Finset.univ _)
    refine Finset.sum_nonneg fun α _ ↦ ?_
    rw [cone_pairing_comm]
    exact assembled_pairing_nonneg S (hA α) (hFamilyCoordinateUniform α) hConcatenatedDefectFormula
  have hIs : (⟨B.g, B.I ∪ (K \ B.I)⟩ : DigitBlock).Is (renameDigits B.g (restrictDigitCoordinates (B.I ∪ (K \ B.I)))) := by
    have h₀ : (DigitBlock.replicatedSupport (B.I ∪ (K \ B.I))).Is (restrictDigitCoordinates (B.I ∪ (K \ B.I))) :=
      DigitProbabilityLemmas.realizes_base_block_iff_ker_eq.2 (ker_restrict_digit_coordinates _)
    simpa [DigitBlock.move, DigitBlock.replicatedSupport] using DigitProbabilityLemmas.realizes_moved_digit_block h₀ B.g
  have hKL : K ⊆ B.I ∪ (K \ B.I) := fun k hk ↦ by
    by_cases h : k ∈ B.I
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hk, h⟩)
  have key : ∀ ν ν' : DigitSampleSpace, restrictDigitCoordinates (B.I ∪ (K \ B.I)) ν = restrictDigitCoordinates (B.I ∪ (K \ B.I)) ν' →
      renameDigits B.g⁻¹ F ν = renameDigits B.g⁻¹ F ν' := by
    intro ν ν' hν
    have hRestrictedSupportCoordsEq : restrictDigitCoordinates K ν = restrictDigitCoordinates K ν' := funext fun k ↦ congrFun hν ⟨k.1, hKL k.2⟩
    rw [← apply_fill_restrict_of_depends_on hK ν, ← apply_fill_restrict_of_depends_on hK ν', hRestrictedSupportCoordsEq]
  have hFamilyFactorsThroughSupport : IsDeterminedBy F (renameDigits B.g (restrictDigitCoordinates (B.I ∪ (K \ B.I)))) := by
    intro ω ω' hω
    calc F ω = renameDigits B.g (renameDigits B.g⁻¹ F) ω := by rw [rename_digits_mul_inv_cancel]
      _ = renameDigits B.g⁻¹ F (B.g.1.symm ω) := rfl
      _ = renameDigits B.g⁻¹ F (B.g.1.symm ω') := key _    _ hω
      _ = renameDigits B.g (renameDigits B.g⁻¹ F) ω' := rfl
      _ = F ω' := by rw [rename_digits_mul_inv_cancel]
  have hDeterminedOnWitnessBlock : (⟨B.g, B.I ∪ (K \ B.I)⟩ : DigitBlock).IsFinitelySupportedSubspace (assembleDigitBox S n A F) :=
    ((digit_box_stabilizer_fixed S hA hF).mono hFamilyFactorsThroughSupport).on hIs.ge
  have hSupportPairingSumNonneg : conePairing (assembleDigitBox S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : DigitBlock).top W) +
      conePairing (assembleDigitBox S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : DigitBlock).negateInput W) = 0 :=
    ((DigitBlock.opposite_pairs (W := W) _).is_split_along_iff_pairing_sum_zero _).1 (DigitBlock.compatible_of_block_supported hDeterminedOnWitnessBlock)
  have hTransportedSupportUniform : IsLocallyUniform (renameDigits B.g (restrictDigitCoordinates (B.I ∪ (K \ B.I)))) := (locally_uniform_restrict_digits _).renameDigits B.g
  have hPiCoordMap : ∀ α, IsDeterminedBy (fun ω ↦ F ω α) (renameDigits B.g (restrictDigitCoordinates (B.I ∪ (K \ B.I)))) :=
    fun α ω ω' h ↦ congrFun (hFamilyFactorsThroughSupport ω ω' h) α
  have hTotalValuationComparison : ∀ α, conePairing (kernelPartitionFiltration W (renameDigits B.g (restrictDigitCoordinates (B.I ∪ (K \ B.I))))) (assemblePrimePowerDigitFiltration S n (A α) fun ω ↦ F ω α) =
      totalValuation p n (A α) := by
    intro α
    obtain ⟨m, Y, hind, h₁, h₂⟩ := exists_indep_uniform_fiber_coordinate hTransportedSupportUniform (hFamilyCoordinateUniform α) (hPiCoordMap α)
    rw [partitionFiltration_eq_of_mutual_factor h₂ h₁]
    exact pairing_joint_partition_eq_valuation S (hA α) (hFamilyCoordinateUniform α) hind
  have hSupportTopPairingEqValuation : conePairing (assembleDigitBox S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : DigitBlock).top W) = ∑ α, totalValuation p n (A α) := by
    rw [hIs.top, cone_pairing_comm]
    have hfix : ∀ α ∈ (Finset.univ : Finset σ).toList, IsFixedOverVariable (renameDigits B.g (restrictDigitCoordinates (B.I ∪ (K \ B.I))))
        (assemblePrimePowerDigitFiltration S n (A α) fun ω ↦ F ω α) :=
      fun α _ ↦ ((prime_power_digit_replication_family S (hA α)).eqv.idempotent_fixes_image (hFamilyCoordinateUniform α)).mono (hPiCoordMap α)
    have h := (fixed_list_box_and_partition_pairing hTransportedSupportUniform (fun α ↦ assemblePrimePowerDigitFiltration S n (A α) fun ω ↦ F ω α) _ hfix).2
    show conePairing _ (finsetBoxFold Finset.univ fun α ↦ assemblePrimePowerDigitFiltration S n (A α) fun ω ↦ F ω α) = _
    rw [finsetBoxFold, h, Finset.sum_map_toList]
    exact Finset.sum_congr rfl fun α _ ↦ hTotalValuationComparison α
  linarith

end ShuktaAnalysis.Cone
namespace ShuktaAnalysis.Cone.DigitAssemblyMidpoints
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space

theorem bounded_decreasing_profile_mono_depth {n n' : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (h : n ≤ n') : IsBoundedDecreasingDigitProfile n' a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm ↦ ha.2.2.2 m (h.trans hm)⟩

theorem sq_sub_min_average_eq_tsub_sq_div_four (x y : ℝ≥0) :
    ((x : ℝ) - ((min x ((x + y) / 2) : ℝ≥0) : ℝ)) ^ 2 = ((x - y : ℝ≥0) : ℝ) ^ 2 / 4 := by
  rw [NNReal.coe_min, NNReal.coe_sub_def]
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
  rcases le_total (x : ℝ) y with h | h
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    ring

theorem sq_sub_max_average_eq_tsub_sq_div_four (x y : ℝ≥0) :
    ((y : ℝ) - ((max y ((x + y) / 2) : ℝ≥0) : ℝ)) ^ 2 = ((x - y : ℝ≥0) : ℝ) ^ 2 / 4 := by
  rw [NNReal.coe_max, NNReal.coe_sub_def]
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
  rcases le_total (x : ℝ) y with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring

/-- A point at equal squared distance from both endpoints is their midpoint when the endpoint distance attains the corresponding CAT(0) lower bound. -/
theorem mid_eq_of_equal_dist_sq_and_lower {X : Type*} [MetricSpace X] [CompleteCAT0Space X] {x x' z : X} {g : ℝ} (h₁ : dist x z ^ 2 = g / 2)
    (h₂ : dist x' z ^ 2 = g / 2) (h₃ : 2 * g ≤ dist x x' ^ 2) : mid x x' = z := by
  have hGeodesicComparison := dist_sq_geodesic_interpolate_le x x' z (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [dist_comm z x, dist_comm z x', h₁, h₂] at hGeodesicComparison
  have hsq : dist z (geodesicInterpolate x x' (1 / 2)) ^ 2 ≤ 0 := by nlinarith
  have h0 : dist z (geodesicInterpolate x x' (1 / 2)) = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hsq (sq_nonneg _))
  exact (dist_eq_zero.1 h0).symm

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}

/-- The squared distance of two boxes assembled on the same jointly uniform inputs is the sum of their two profile distances squared. -/
theorem box_assembly_dist_sq_eq_profile_sum {a a' c c' : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (ha' : IsBoundedDecreasingDigitProfile n a') (hc : IsBoundedDecreasingDigitProfile n c)
    (hc' : IsBoundedDecreasingDigitProfile n c') {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E₁ E₂)) :
    dist (assemblePrimePowerDigitFiltration S n a E₁ ⊞₂ assemblePrimePowerDigitFiltration S n c E₂) (assemblePrimePowerDigitFiltration S n a' E₁ ⊞₂ assemblePrimePowerDigitFiltration S n c' E₂) ^ 2 =
      submoduleDimensionGap p n a a' + submoduleDimensionGap p n c c' := by
  have h₁ : IsLocallyUniform E₁ := hE.joint_uniform_fst
  have h₂ : IsLocallyUniform E₂ := hE.snd
  have f₁ := S.small_bias_cone_is_flat (n := n) h₁
  have f₂ := S.small_bias_cone_is_flat (n := n) h₂
  have m₁ := prime_power_assembly_mem_cone S (E := E₁) ha
  have m₁' := prime_power_assembly_mem_cone S (E := E₁) ha'
  have m₂ := prime_power_assembly_mem_cone S (E := E₂) hc
  have m₂' := prime_power_assembly_mem_cone S (E := E₂) hc'
  obtain ⟨d, -, -⟩ := box_product_identities_of_indep (IsLocallyUniform.indep_generated_of_disjoint_supports hE) (f₁.2 _ m₁).1 (f₁.2 _ m₁').1 (f₁.2 _ (f₁.1.box _ m₁ _ m₁')).1
    (f₁.2 _ m₁).2 (f₁.2 _ m₁').2 (f₂.2 _ m₂).2 (f₂.2 _ m₂').2
  rw [d, dist_sq_assemble_prime_power S ha ha' h₁, dist_sq_assemble_prime_power S hc hc' h₂]

end ShuktaAnalysis.Cone.DigitAssemblyMidpoints
namespace ShuktaAnalysis.Cone.TwoCoordinateDigitModels
open Shukta Shukta.DigitFiltrations MetricCone CompleteCAT0Space SpecialFiberModel

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] (D : SingleDigitFiltrationSystem W)

/-- A uniform pair of prime-field digits extends to a digit filtration model realizing every supported nonzero two-coordinate vector with the original measure. -/
theorem exists_digit_model_of_uniform_pair {e f : DigitSampleSpace → ZMod p} (he : IsLocallyUniform (commonRefinement e f)) :
    ∃ B : DigitFiltrationModel p W.M, B.m = D.m ∧ ∀ γ (d : DigitVector p), IsDigitWeight p γ → d ≠ 0 → HasInitialDigitSupport p 2 d →
      B.F γ d = D.specialFiberSingleDigitFiltration γ fun ω ↦ ∑ α : Fin 2, d α * (![e, f] : Fin 2 → DigitSampleSpace → ZMod p) α ω := by
  have hE : IsLocallyUniform fun ω α ↦ (![e, f] : Fin 2 → DigitSampleSpace → ZMod p) α ω := uniform_pair_of_uniform_frame.2 he
  obtain ⟨uniformDigitBlock, hUniformDigitBlock⟩ := IsLocallyUniform.exists_block_of_uniform hE
  obtain ⟨B, hm, hF, -⟩ := D.exists_digitModel_of_uniform_frame hE hUniformDigitBlock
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
  refine setIntegral_nonneg (by unfold openDigitInterval; exact measurableSet_Ioo) fun μ hμ ↦ ?_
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
  rw [hg]
  rcases le_total X 0 with h | h
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left h]
    have h1 : X ≤ (∑ v ∈ N, (d v m μ : ℝ)) - 2 * μ := by
      have : ∑ v ∈ N, (2 * min (d v m μ : ℝ) μ - d v m μ) ≤ ∑ v ∈ N, (d v m μ : ℝ) :=
        Finset.sum_le_sum fun v _ ↦ by
          have := min_le_left (d v m μ : ℝ) μ
          linarith
      linarith
    have h2 : X ≤ (N.card - 2) * μ := by
      have : ∑ v ∈ N, (2 * min (d v m μ : ℝ) μ - d v m μ) ≤ ∑ _v ∈ N, μ :=
        Finset.sum_le_sum fun v _ ↦ by
          rcases le_total (d v m μ : ℝ) μ with h' | h'
          · rw [min_eq_left h']
            linarith
          · rw [min_eq_right h']
            linarith
      rw [Finset.sum_const, nsmul_eq_mul] at this
      linarith
    have h3 : (N.card - 2 : ℝ) * X ≤ (N.card - 2) * ((∑ v ∈ N, (d v m μ : ℝ)) - 2 * μ) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    nlinarith

theorem scaled_diagonal_score_le_weight_sum (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : 0 < μ) (hk : 3 ≤ N.card) :
    (scaledDiagonalScore N d m μ : ℝ) ≤ ∑ v ∈ N, (d v m μ : ℝ) := by
  have h := card_mul_excess_le_sum N d m hμ hk
  have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have hD : 0 ≤ ∑ v ∈ N, (d v m μ : ℝ) := Finset.sum_nonneg fun v _ ↦ NNReal.coe_nonneg _
  have hg : 0 ≤ (scaledDiagonalScore N d m μ : ℝ) := NNReal.coe_nonneg _
  nlinarith

theorem sum_profile_gap_add_succ_le {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {μ : ℝ}
    (hac : ∀ v j, c v j μ ≤ a v j μ ∧ a v (j + 1) μ ≤ c v j μ) (j : ℕ) :
    (∑ v ∈ N, ((a v j μ : ℝ) - c v j μ)) + ∑ v ∈ N, ((a v (j + 1) μ : ℝ) - c v (j + 1) μ) ≤
      (∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) - ∑ v ∈ N, ((a v (j + 1) μ : ℝ) + c v (j + 1) μ) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have h := (hac v j).2
  have h' : (a v (j + 1) μ : ℝ) ≤ c v j μ := by exact_mod_cast h
  linarith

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
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' : m ≠ j + 1 := Finset.ne_of_mem_erase hm
    by_cases h : j < m
    · have : j + 1 < m := by omega
      simp [h, this]
    · have : ¬ j + 1 < m := by omega
      simp [h, this]
  · rw [hτ (j + 1) (by omega), zero_add]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' := Finset.mem_range.1 hm
    have h1 : ¬ j < m := by omega
    have h2 : ¬ j + 1 < m := by omega
    simp [h1, h2]

/-- Proves that the residual profile sequence is nonincreasing and nonnegative under interlacing bounds. -/
theorem residualProfileSeq_antitone_and_nonneg (n : ℕ) {ε : ℝ} (S D g τ : ℕ → ℝ) (hTransformNondegenerate : ∀ j, (1 - 2 * ε) * τ j = g j)
    (hWeightNonneg : ∀ j, 0 ≤ τ j) (hTauLeGap : ∀ j, τ j ≤ D j) (hAdjacentProfileControl : ∀ j, D j + D (j + 1) ≤ S j - S (j + 1))
    (hz : ∀ j, n ≤ j → S j = 0 ∧ g j = 0 ∧ τ j = 0) (j : ℕ) :
    residualProfileSeq n ε S g τ (j + 1) ≤ residualProfileSeq n ε S g τ j ∧ 0 ≤ residualProfileSeq n ε S g τ j := by
  have hTauZeroGe : ∀ j, n ≤ j → τ j = 0 := fun j hj ↦ (hz j hj).2.2
  have hmono : ∀ j, residualProfileSeq n ε S g τ (j + 1) ≤ residualProfileSeq n ε S g τ j := by
    intro j
    unfold residualProfileSeq
    rw [sum_filter_gt_eq_add_succ n τ hTauZeroGe j]
    have h1 := hTransformNondegenerate j
    have h2 := hTransformNondegenerate (j + 1)
    have h3 := hTauLeGap j
    have h4 := hTauLeGap (j + 1)
    have h5 := hAdjacentProfileControl j
    nlinarith
  have hbase : ∀ j, n ≤ j → residualProfileSeq n ε S g τ j = 0 := by
    intro j hj
    unfold residualProfileSeq
    obtain ⟨hS, hg, ht⟩ := hz j hj
    have : (Finset.range n).filter (j < ·) = ∅ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and, not_lt]
      intro hm
      omega
    rw [this, Finset.sum_empty, hS, hg, ht]
    ring
  have hnn : ∀ k j, n ≤ j + k → 0 ≤ residualProfileSeq n ε S g τ j := by
    intro k
    induction k with
    | zero => intro j hj; rw [hbase j (by omega)]
    | succ k ih =>
      intro j hj
      exact le_trans (ih (j + 1) (by omega)) (hmono j)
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

theorem digit_pairing_right_zero_eq (δ : ℝ → ℝ≥0) : digitWeightPairing p δ 0 = 0 := by
  unfold digitWeightPairing
  simp

theorem is_digit_weight_finset_sum {κ : Type} (t : Finset κ) (f : κ → ℝ → ℝ≥0) (hf : ∀ q ∈ t, IsDigitWeight p (f q)) :
    IsDigitWeight p (∑ q ∈ t, f q) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact IsDigitWeight.const (p := p) 0
  | insert q t hq ih =>
    rw [Finset.sum_insert hq]
    exact (hf q (Finset.mem_insert_self q t)).add (ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr))

theorem digitWeightPairing_sum_smul {κ : Type} (t : Finset κ) (w : κ → ℝ≥0) (f : κ → ℝ → ℝ≥0) (hf : ∀ q ∈ t, IsDigitWeight p (f q))
    {δ : ℝ → ℝ≥0} (hδ : IsDigitWeight p δ) :
    digitWeightPairing p δ (∑ q ∈ t, w q • f q) = ∑ q ∈ t, (w q : ℝ) * digitWeightPairing p δ (f q) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using digit_pairing_right_zero_eq (p := p) δ
  | insert q t hq ih =>
    rw [Finset.sum_insert hq, Finset.sum_insert hq]
    have hq' := hf q (Finset.mem_insert_self q t)
    have ht : ∀ r ∈ t, IsDigitWeight p (f r) := fun r hr ↦ hf r (Finset.mem_insert_of_mem hr)
    rw [digit_weight_pairing_add_right (hq'.smul (w q)) (is_digit_weight_finset_sum t _ fun r hr ↦ (ht r hr).smul (w r)) hδ, digit_weight_pairing_smul_right,
      ih ht]

end ShuktaAnalysis.Cone.ProjectiveProfileDecomposition
namespace ShuktaAnalysis.Cone.ProjectiveAssemblySupport
open Shukta Shukta.DigitFiltrations MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p)))

theorem fourierKernel_const_eq_card_smul (y : M.F) (s : OnePoint (ZMod p)) : realPlaceFourierKernel p N (fun _ ↦ y) s = (N.card : ℝ≥0) • y := by
  have h := real_kernel_box_translate_of_pairing N (z := fun _ ↦ (0 : M.F)) (V := y) s (by simp [ProjectiveDigit.fiber_zero_family N s])
  simpa [ProjectiveDigit.fiber_zero_family N s] using h

theorem projLift_const_eq_constantLift (y : M.F) : primePointComplexFourierKernel N (fun _ ↦ y) = CompletedFamilyFiltration.constantLift _ ((N.card : ℝ≥0) • y) := by
  have H := prime_point_complex_kernel_properties N (fun _ ↦ y)
  have hfin : (CompletedFamilyFiltration.constantLift (IsAdmissibleReindexing.frobeniusAction (PrimeFieldClosure p) p) ((N.card : ℝ≥0) • y)).HasFiniteFiltrationDegree := by
    unfold CompletedFamilyFiltration.HasFiniteFiltrationDegree
    rw [CompletedFamilyFiltration.extended_degree_const_filtration]
    exact ENNReal.zero_ne_top
  refine (H.saturated_eq_of_le_of_rank_le hfin ?_).symm
  have hn : radialNorm (primePointComplexFourierKernel N fun _ ↦ y) = (N.card : ℝ) * radialNorm y := by
    unfold primePointComplexFourierKernel
    rw [norm_projective_support_eq_section_norm p _ _ (primePointEmbedding (K := PrimeFieldClosure p) p (OnePoint.infty))]
    have e := fourierKernel_const_eq_card_smul N y OnePoint.infty
    unfold realPlaceFourierKernel at e
    rw [e, radial_norm_smul]
    simp
  rw [CompletedFamilyFiltration.filtration_objective_const, Finset.sum_const, Finset.card_map, hn,
    ← cone_pairing_self (CompletedFamilyFiltration.constantLift (IsAdmissibleReindexing.frobeniusAction (PrimeFieldClosure p) p) ((N.card : ℝ≥0) • y)), CompletedFamilyFiltration.inner_const_filtration_eq, cone_pairing_smul_smul, cone_pairing_smul_right, cone_pairing_self]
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
