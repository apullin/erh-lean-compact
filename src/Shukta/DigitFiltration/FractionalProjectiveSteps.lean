module

public import Shukta.DigitFiltration.QuarticDigitBoxEstimates
public import Shukta.DigitFiltration.DigitWindowTowerLimits
public import Shukta.DigitFiltration.EquivariantProjectiveGeometry
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Shukta.DigitFiltration.ShearMatchedResidueLifts
public import Shukta.DigitFiltration.PrimePowerDigitShears
import Shukta.DigitFiltration.OrthogonalDigitDecompositions

/-! Computes fractional step pairings and Fourier evaluations, identifies weighted profile sums with convolution, and bounds logarithmic pairing and theta-step errors under swaps and shears. -/

section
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
  rw [← NNReal.coe_le_coe, NNReal.coe_sub (inv_le_one_of_one_le₀ (by bound))]
  have three_le_node_count : (3 : ℝ) ≤ N.card := by simp_all
  have := inv_anti₀ (by norm_num) three_le_node_count
  push_cast
  linarith

/-- A digit weight is supported when it is measurable, uniformly bounded, and zero outside the digit interval. -/
def IsIntervalSupportedDigitWeight (p : ℕ) (γ : ℝ → ℝ≥0) : Prop :=
  Measurable γ ∧ (∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) ∧ ∀ μ ∉ openDigitInterval p, γ μ = 0

theorem IsIntervalSupportedDigitWeight.add {γ γ' : ℝ → ℝ≥0} (h : IsIntervalSupportedDigitWeight p γ) (h' : IsIntervalSupportedDigitWeight p γ') : IsIntervalSupportedDigitWeight p (γ + γ') := by
  obtain ⟨hm, ⟨B, hB⟩, statusFlagWeight⟩ := h
  obtain ⟨hm', ⟨B', hB'⟩, hv'⟩ := h'
  refine ⟨hm.add hm', ⟨B + B', fun μ ↦ add_le_add (hB μ) (hB' μ)⟩, fun μ hμ ↦ ?_⟩
  simp_all

theorem IsIntervalSupportedDigitWeight.joinVal {ι : Type} {t : Finset ι} {γ : ι → ℝ → ℝ≥0} (h : ∀ i ∈ t, IsIntervalSupportedDigitWeight p (γ i)) :
    IsIntervalSupportedDigitWeight p (∑ i ∈ t, γ i) :=
  Finset.sum_induction _ (IsIntervalSupportedDigitWeight p) (fun _ _ ↦ IsIntervalSupportedDigitWeight.add) ⟨measurable_const, ⟨0, fun _ ↦ le_rfl⟩, fun _ _ ↦ rfl⟩ h

theorem IsIntervalSupportedDigitWeight.subtractProfiles {γ γ' : ℝ → ℝ≥0} (h : IsIntervalSupportedDigitWeight p γ) (h' : Measurable γ') : IsIntervalSupportedDigitWeight p (γ - γ') := by
  obtain ⟨hm, ⟨B, hB⟩, statusFlagWeight⟩ := h
  refine ⟨hm.sub h', ⟨B, fun μ ↦ tsub_le_self.trans (hB μ)⟩, fun μ hμ ↦ ?_⟩
  simp_all

theorem is_supported_digit_weight_of_set (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) :
    IsIntervalSupportedDigitWeight p (restrictedIdentityWeight U) := ⟨measurable_set_digit_weight hU, ⟨p, set_digit_weight_le_prime_of_criteria hW hUI⟩, fun μ hμ ↦ digit_weight_profile_comparison fun h ↦ hμ (hUI h)⟩

theorem is_supported_digit_weight_scaled_window {η l : ℝ} (hCharacterizingCondition : truncateAtLevel η l ⊆ openDigitInterval p) : IsIntervalSupportedDigitWeight p ((lo η l).toNNReal • windowIndicator η l) := by
  have hA := is_supported_digit_weight_window hCharacterizingCondition
  refine ⟨hA.1.1.const_smul _, ⟨(lo η l).toNNReal, fun μ ↦ ?_⟩, fun μ hμ ↦ ?_⟩
  · exact mul_le_of_le_one_right zero_le ((fun μ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) fun _ ↦ zero_le) μ)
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
      exact le_rfl | nlinarith | rfl

private theorem fractional_cutoff_profile_add (m : ℕ) (d : ℝ≥0) γ γ' :
    fractionalCutoffProfile m d (γ + γ') = fractionalCutoffProfile m d γ + fractionalCutoffProfile m d γ' := by
  funext i
  unfold fractionalCutoffProfile
  aesop

private theorem fractional_cutoff_profile_zero (m : ℕ) (d : ℝ≥0) : fractionalCutoffProfile m d 0 = 0 := by
  funext i
  unfold fractionalCutoffProfile
  simp

private theorem fractional_cutoff_profile_mono_coeff {m : ℕ} {γ : ℝ → ℝ≥0} {d d' : ℝ≥0} (h : d ≤ d') (i : ℕ) (μ : ℝ) :
    fractionalCutoffProfile m d γ i μ ≤ fractionalCutoffProfile m d' γ i μ := by
  unfold fractionalCutoffProfile
  split_ifs
  · simp
  · simp 
    gcongr
  simp

private theorem adjacent_steps_convex_combo_eq_cutoff {m : ℕ} {γ : ℝ → ℝ≥0} {c d : ℝ≥0} (hcd : c + d = 1) :
    c • buildLocalModel m γ + d • buildLocalModel (m + 1) γ = fractionalCutoffProfile m d γ := by
  funext i
  simp 
  unfold buildLocalModel fractionalCutoffProfile
  split_ifs <;> first | omega | rw [← add_smul, hcd, one_smul] | simp

private theorem step_succ_eq_fractional_cutoff_one (m : ℕ) γ : buildLocalModel (m + 1) γ = fractionalCutoffProfile m 1 γ := by
  funext i
  unfold buildLocalModel fractionalCutoffProfile
  split_ifs <;> first | omega | simp

private theorem step_profile_eq_fractional_cutoff_zero (m : ℕ) γ : buildLocalModel m γ = fractionalCutoffProfile m 0 γ := by
  unfold buildLocalModel fractionalCutoffProfile
  simp

private theorem digit_weight_pairing_smul_both (c d : ℝ≥0) γ γ' :
    digitWeightPairing p (c • γ) (d • γ') = (c : ℝ) * d * digitWeightPairing p γ γ' := by
  unfold digitWeightPairing
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp 
  ring

private theorem digit_weight_dist_sq_smul_both (c : ℝ≥0) γ γ' :
    digitWeightDistSq p (c • γ) (c • γ') = (c : ℝ) ^ 2 * digitWeightDistSq p γ γ' := by
  unfold digitWeightDistSq
  rw [← integral_const_mul]
  simp 
  ring

private theorem digit_weight_dist_sq_zero_zero : digitWeightDistSq p 0 0 = 0 := by
  unfold digitWeightDistSq
  simp

private theorem digit_pairing_integral_nonneg γ γ' : 0 ≤ digitWeightPairing p γ γ' :=
  integral_nonneg fun μ ↦ by positivity

private theorem fractional_cutoff_zero_off_interval {m : ℕ} {d : ℝ≥0} {γ : ℝ → ℝ≥0} (h : ∀ μ ∉ openDigitInterval p, γ μ = 0) (i : ℕ) :
    ∀ μ ∉ openDigitInterval p, fractionalCutoffProfile m d γ i μ = 0 := fun μ hμ ↦ by
  unfold fractionalCutoffProfile
  aesop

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

private theorem projective_step_eq_fractional_profiles γ v :
    projectiveStepFiltration S n m γ E₁ E₂ v = projectiveDigitPair S n (fractionalCutoffProfile m 1 γ) (fractionalCutoffProfile m 0 γ) E₁ E₂ v := by
  unfold projectiveStepFiltration
  rw [step_succ_eq_fractional_cutoff_one, step_profile_eq_fractional_cutoff_zero]

private theorem fractional_step_eq_cutoff_profiles {ε : ℝ≥0} (hε : ε ≤ 1) γ v :
    fractionalProjectiveStep S n m ε γ E₁ E₂ v = projectiveDigitPair S n (fractionalCutoffProfile m (1 - ε) γ) (fractionalCutoffProfile m ε γ) E₁ E₂ v := by
  unfold fractionalProjectiveStep
  rw [adjacent_steps_convex_combo_eq_cutoff (add_tsub_cancel_of_le hε), adjacent_steps_convex_combo_eq_cutoff (tsub_add_cancel_of_le hε)]

private theorem projective_assembly_zero_profiles (hE : IsLocallyUniform (commonRefinement E₁ E₂)) v : projectiveDigitPair S n 0 0 E₁ E₂ v = 0 := by
  obtain ⟨hL, -, -⟩ := projective_pair_uniform_and_equivalent (p := p) hE v
  unfold projectiveDigitPair indexedStep
  rw [assemble_prime_power_zero_profile S hL.joint_uniform_fst, assemble_prime_power_zero_profile S hL.snd, box_zero_right]

private theorem projective_step_eq_fractional_zero γ v :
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
  simp [projective_step_eq_fractional_zero]
  exact fractional_step_add_weight S hγ hγ' hm zero_le hE v

/-- The pairing of two fractional steps at the same point factors into the weight pairing and an explicit coefficient in the cutoff and split fraction. -/
theorem fractional_step_pairing_eq {γ γ' : ℝ → ℝ≥0} (hγ : IsIntervalSupportedDigitWeight p γ) (hγ' : IsIntervalSupportedDigitWeight p γ') (hm : m < n) {ε : ℝ≥0}
    (hε : ε ≤ 1 - ε) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (v : OnePoint (ZMod p)) :
    conePairing (fractionalProjectiveStep S n m ε γ E₁ E₂ v) (fractionalProjectiveStep S n m ε γ' E₁ E₂ v) =
      (2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2) * digitWeightPairing p γ γ' := by
  have idempotent_sub_one_mem_prime_pow := hε.trans tsub_le_self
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
  · have hs := fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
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
  · exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  simp_all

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
  have hPointwiseCompatibility := PrimePowerLiftAssembly.joint_uniform_reduce_prime_power_pair hm hm hE
  have hlo : 0 < lo η l := by
    unfold lo
    have := h.scale_at_least_one
    have := h.width_lt_one_quarter
    nlinarith
  have key := SuccessorFiltrationRealization.Lift.interpolated_window_lift_plane_bound h (L.good m) hPointwiseCompatibility N hFirstWitness (α := 1) le_rfl (by
    have h4 := h.width_lt_one_quarter
    have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
    unfold windowLogWidth
    rw [Real.exp_log (div_pos (by linarith [h.width_pos]) (by linarith)), NNReal.coe_one, mul_one, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith) s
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
  have hcpos : 0 < c := by positivity
  have hX : X = c • (c⁻¹ • X) := by rw [smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
  rw [hX, dist_smul_eq_mul_dist]
  have hCardMulLoEq : (c : ℝ) = N.card * lo η l := by
    rw [hc, NNReal.coe_mul, Real.coe_toNNReal _ hlo.le, NNReal.coe_natCast]
  have hIndexScalePositive : (0 : ℝ) < N.card := by nlinarith
  refine (mul_le_mul_of_nonneg_left hNormalizedApproximationBound c.coe_nonneg).trans_eq ?_
  grind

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
    lt_of_lt_of_le (by positivity) (NNReal.coe_le_coe.mpr hε)
  set k : ℝ≥0 := (N.card : ℝ≥0)
  set ε : ℝ≥0 := k⁻¹
  set c : ℝ := 2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2
  have hc : 0 < c := by positivity
  have hRestrictedComparison : IsIntervalSupportedDigitWeight p (restrictedIdentityWeight U) := is_supported_digit_weight_of_set hW hU.measurableSet hUI
  set ξ := realPlaceFourierKernel p N (projectiveStepFiltration S n m (restrictedIdentityWeight U) E₁ E₂) s with hξ
  set A : ℝ := 12 * radialNorm ξ + 8 with hA
  apply norm_sq_le_pairing_of_approximation (max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)))
  intro t hPositiveOrNonneg hAlmostEverywhereCondition
  obtain ⟨η, Λ, hη, hSeparatedFlatWindows, hsub, hWindowApproximationError⟩ := exists_open_weight_window_approx S.seven_le_prime hU hUI (pow_pos hPositiveOrNonneg 2)
  have hI : ∀ l ∈ Λ, truncateAtLevel η l ⊆ openDigitInterval p := by grind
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
      positivity
    have hPositiveMultiplicity : 0 ≤ lo η l := by
      unfold lo
      exact mul_nonneg (by linarith [embedTransportSlot.scale_at_least_one]) (by nlinarith)
    have hWindowLowerEndpointLe : lo η l ≤ l := by
      unfold lo
      nlinarith [embedTransportSlot.scale_at_least_one, embedTransportSlot.width_pos]
    have total_error_nonneg : 0 ≤ lo η l * (η * √(2 * windowLogWidth η)) :=
      mul_nonneg hPositiveMultiplicity (mul_nonneg embedTransportSlot.width_pos.le (Real.sqrt_nonneg _))
    have hWindowDistErrorSqLe : (lo η l * (η * √(2 * windowLogWidth η))) ^ 2 ≤ 2 * (η * l) ^ 2 * windowLogWidth η := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
      linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hPositiveMultiplicity hWindowLowerEndpointLe 2) (mul_nonneg (sq_nonneg η) (by linarith : 0 ≤ 2 * windowLogWidth η))]
    have hδ2 := hWindowDistErrorSqLe.trans hRequiredEstimate.2
    have h1 := mul_le_mul_of_nonneg_left (((le_abs_self _).trans (Real.abs_le_sqrt hWindowDistErrorSqLe)).trans hRequiredEstimate.1) (radial_norm_nonneg ξ)
    grind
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
    field_simp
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
      nlinarith
    exact (mul_le_mul_of_nonneg_left hd k.2).trans (by rw [← mul_assoc]
                                                       simp_all)
  ·
    rw [hnorm _ hWindowWeightSumSupported, disjoint_window_sum_self_pairing hSeparatedFlatWindows hI]
    refine le_trans ?_ hUniformPointwiseBound
    have hAuxiliaryScaleInequality : 0 < (k : ℝ) ^ 2 * c := by positivity
    have hC : A / ((k : ℝ) ^ 2 * c) ≤ max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)) := le_max_right _ _
    rw [div_le_iff₀ hAuxiliaryScaleInequality] at hC
    have hScaleLeThreshold := mul_le_mul_of_nonneg_right hC hPositiveOrNonneg.le
    nlinarith

/-- A measurable subset of the digit interval has an open superset inside the interval with arbitrarily small excess logarithmic measure. -/
theorem exists_open_digit_superset_small_diff (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ V, IsOpen V ∧ U ⊆ V ∧ V ⊆ openDigitInterval p ∧ (logDigitMeasure p).real (V \ U) < ρ := by
  obtain ⟨V₀, hMeasurableSetSubsetOpen, hOpenNeighborhood, -, hlt⟩ :=
    hU.exists_isOpen_diff_lt (μ := logDigitMeasure p) (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr hρ).ne'
  exact ⟨V₀ ∩ openDigitInterval p, hOpenNeighborhood.inter isOpen_Ioo, fun x hx ↦ ⟨hMeasurableSetSubsetOpen hx, hUI hx⟩, Set.inter_subset_right,
    ENNReal.toReal_lt_of_lt_ofReal ((measure_mono (Set.diff_subset_diff_left Set.inter_subset_left)).trans_lt hlt)⟩

theorem set_digit_weight_dist_sq_le_measure (hW : HasExplicitDigitIntervalCriteria) {U V : Set ℝ} (hU : MeasurableSet U) (hV : MeasurableSet V) (hUV : U ⊆ V)
    (hOuterSetSubsetDigitInterval : V ⊆ openDigitInterval p) :
    digitWeightDistSq p (restrictedIdentityWeight V) (restrictedIdentityWeight U) ≤ (p : ℝ) ^ 2 * (logDigitMeasure p).real (V \ U) := by
  rw [show (p : ℝ) ^ 2 * (logDigitMeasure p).real (V \ U) = ∫ μ, (V \ U).indicator (fun _ ↦ (p : ℝ) ^ 2) μ ∂logDigitMeasure p by
    rw [integral_indicator_const _ (hV.diff hU), smul_eq_mul, mul_comm]]
  refine integral_mono_of_nonneg (.of_forall fun μ ↦ sq_nonneg _) ((integrable_const _).indicator (hV.diff hU)) (.of_forall fun μ ↦ ?_)
  by_cases hμU : μ ∈ U
  · simp [restrictedIdentityWeight, hμU, hUV hμU]
  by_cases hμV : μ ∈ V
  · have h1 := hOuterSetSubsetDigitInterval hμV
    rw [Set.indicator_of_mem (show μ ∈ V \ U from ⟨hμV, hμU⟩)]
    simp [restrictedIdentityWeight, Set.indicator_of_mem hμV, Set.indicator_of_notMem hμU, Real.coe_toNNReal _ (by linarith [h1.1] : 0 ≤ μ), NNReal.coe_zero]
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
  have idempotent_sub_one_mem_prime_pow := (inv_node_card_le_one_sub_inv hk).trans tsub_le_self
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
    grind
  have e1 : ((1 - (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 ≤ 1 := by simp
  have e2 : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 ≤ 1 := by bound
  have node : ∀ v, dist (projectiveStepFiltration S n m (restrictedIdentityWeight U) E₁ E₂ v) (projectiveStepFiltration S n m (restrictedIdentityWeight V) E₁ E₂ v) ≤ δ / (2 * N.card) := fun v ↦ by
    refine (sq_le_sq₀ dist_nonneg hb).1 ?_
    rw [dist_comm, projective_step_dist_sq S hV hAdmissibleWeightBound hm hE v, ← hR]
    nlinarith
  refine (dist_triangle _ (realPlaceFourierKernel p N (projectiveStepFiltration S n m (restrictedIdentityWeight V) E₁ E₂) s) _).trans ?_
  calc _ ≤ ∑ _v ∈ N, δ / (2 * N.card) + (N.card : ℝ≥0) * (δ / (2 * N.card)) := by
        refine add_le_add ((ProjectiveDigit.dist_fiber_le_sum_dist N s).trans (Finset.sum_le_sum fun v _ ↦ node v)) ?_
        rw [real_kernel_step_eq_of_open_set S hW hVo hVI hm hk hE s, dist_scale_cone_points]
        exact mul_le_mul_of_nonneg_left (by
    refine (sq_le_sq₀ dist_nonneg hb).1 ?_
    rw [fractional_projective_step_dist_sq S hV hAdmissibleWeightBound hm idempotent_sub_one_mem_prime_pow hE s, ← hR]
    nlinarith) (NNReal.coe_nonneg _)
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
  simp [limitTowerPairing, Finset.sum_mul, hf, hg, restrict_digit_interval_smul, restrict_set_digit_weight_of_subset hUI, digit_weight_pairing_smul_both]

theorem set_weight_measurable_and_le_prime (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) :
    Measurable (restrictedIdentityWeight U) ∧ ∀ μ, restrictedIdentityWeight U μ ≤ (p : ℝ≥0) :=
  ⟨measurable_real_toNNReal.indicator hU, fun _ ↦ Set.indicator_apply_le' (fun hμ ↦ Real.toNNReal_le_iff_le_coe.2 (by exact_mod_cast (hUI hμ).2.le)) fun _ ↦ zero_le⟩

/-- Antitone coefficients bounded by one and vanishing past the depth give a bounded decreasing profile when applied to a measurable set weight. -/
theorem bounded_decreasing_of_antitone_coeffs (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {n : ℕ} {f : ℕ → ℝ → ℝ≥0} (cf : ℕ → ℝ≥0)
    (hf : ∀ i, f i = cf i • restrictedIdentityWeight U) (hc1 : ∀ i, cf i ≤ 1) (hUniformFamilyEstimate : ∀ i, cf (i + 1) ≤ cf i)
    (hz : ∀ i, n ≤ i → cf i = 0) : IsBoundedDecreasingDigitProfile n f := by
  obtain ⟨hmeas, hComparisonUpperBound⟩ := set_weight_measurable_and_le_prime hU hUI
  refine ⟨fun i ↦ ?_, ⟨p, fun i μ ↦ ?_⟩, fun i μ ↦ ?_, fun i hi ↦ ?_⟩ <;> simp only [hf, Pi.smul_apply, smul_eq_mul]
  · fun_prop
  · exact (mul_le_of_le_one_left zero_le (hc1 i)).trans (hComparisonUpperBound μ)
  · bound
  simp_all

theorem sum_cutoff_coeff_products_eq {m n : ℕ} (hm : m < n) (x₀ x₁ y₀ y₁ : ℝ≥0) :
    ∑ i ∈ Finset.range n, (((if i < m then x₀ else if i = m then x₁ else 0 : ℝ≥0) : ℝ) *
      ((if i < m then y₀ else if i = m then y₁ else 0 : ℝ≥0) : ℝ)) = m * ((x₀ : ℝ) * y₀) + (x₁ : ℝ) * y₁ := by
  rw [← sum_cutoff_profile_eq_mul_add hm]
  exact Finset.sum_congr rfl fun i _ ↦ by aesop

theorem step_succ_set_weight_cutoff_coeff (m i : ℕ) :
    buildLocalModel (m + 1) (restrictedIdentityWeight U) i = (if i < m then 1 else if i = m then 1 else 0 : ℝ≥0) • restrictedIdentityWeight U := by
  unfold buildLocalModel
  split_ifs <;> first | omega | simp

theorem step_set_weight_cutoff_coeff (m i : ℕ) :
    buildLocalModel m (restrictedIdentityWeight U) i = (if i < m then 1 else if i = m then 0 else 0 : ℝ≥0) • restrictedIdentityWeight U := by
  aesop

theorem upper_split_profile_cutoff_coeff (m : ℕ) (ε : ℝ≥0) (i : ℕ) :
    upperSplitDigitProfile U m ε i = (if i < m then 1 else if i = m then 1 - ε else 0 : ℝ≥0) • restrictedIdentityWeight U := by
  aesop

theorem lower_split_profile_cutoff_coeff (m : ℕ) (ε : ℝ≥0) (i : ℕ) :
    lowerSplitDigitProfile U m ε i = (if i < m then 1 else if i = m then ε else 0 : ℝ≥0) • restrictedIdentityWeight U := by
  aesop

theorem bounded_decreasing_of_cutoff_coeffs (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m n : ℕ} (hm : m < n) {f : ℕ → ℝ → ℝ≥0}
    (x₁ : ℝ≥0) (hx : x₁ ≤ 1) (hf : ∀ i, f i = (if i < m then 1 else if i = m then x₁ else 0 : ℝ≥0) • restrictedIdentityWeight U) :
    IsBoundedDecreasingDigitProfile n f := by
  refine bounded_decreasing_of_antitone_coeffs hU hUI _ hf (fun i ↦ ?_) (fun i ↦ ?_) (fun i hi ↦ ?_) <;> split_ifs <;> first | omega | simp [hx]

open CompleteCAT0Space PolynomialFiltrations

variable {N : Finset (OnePoint (ZMod p))}

theorem inv_projective_card_mul_card (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ * N.card = 1 :=
  by field_simp

theorem inv_projective_card_le_one (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ ≤ 1 :=
  by bound

theorem inv_card_le_complement_of_three_le (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ :=
  inv_node_card_le_one_sub_inv hk

theorem cutoff_profile_le_of_coeff_le {m : ℕ} {f g : ℕ → ℝ → ℝ≥0} {x₀ x₁ y₀ y₁ : ℝ≥0}
    (hf : ∀ i, f i = (if i < m then x₀ else if i = m then x₁ else 0 : ℝ≥0) • restrictedIdentityWeight U)
    (hg : ∀ i, g i = (if i < m then y₀ else if i = m then y₁ else 0 : ℝ≥0) • restrictedIdentityWeight U) (h₀ : x₀ ≤ y₀) (h₁ : x₁ ≤ y₁) :
    ∀ i μ, f i μ ≤ g i μ := by
  simp [hf, hg, Pi.smul_apply, smul_eq_mul]
  bound

variable {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n m : ℕ} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

/-- At the same point the step and its reciprocal-cardinality split pair to an explicit multiple of the set-weight self-pairing. -/
theorem step_split_pairing_eq (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (v : OnePoint (ZMod p)) :
    conePairing (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v)
             (projectiveDigitPair S n (upperSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v) =
      (2 * m + 1 - (N.card : ℝ)⁻¹) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := by
  have idempotent_sub_one_mem_prime_pow := inv_projective_card_le_one hk
  have hB := bounded_decreasing_of_cutoff_coeffs hU hUI hm (1 - (N.card : ℝ≥0)⁻¹) tsub_le_self (upper_split_profile_cutoff_coeff m _)
  have hPointwiseCompatibility := bounded_decreasing_of_cutoff_coeffs hU hUI hm (N.card : ℝ≥0)⁻¹ idempotent_sub_one_mem_prime_pow (lower_split_profile_cutoff_coeff m _)
  have h1 := cutoff_profile_le_of_coeff_le (step_set_weight_cutoff_coeff (U := U) m) (step_succ_set_weight_cutoff_coeff (U := U) m) le_rfl zero_le'
  have h2 := cutoff_profile_le_of_coeff_le (lower_split_profile_cutoff_coeff (U := U) m (N.card : ℝ≥0)⁻¹) (upper_split_profile_cutoff_coeff (U := U) m _) le_rfl (inv_card_le_complement_of_three_le hk)
  rw [pairing_projective_digit_pair_same S (bounded_decreasing_of_cutoff_coeffs hU hUI hm 1 le_rfl (step_succ_set_weight_cutoff_coeff m)) hB (bounded_decreasing_of_cutoff_coeffs hU hUI hm 0 zero_le' (step_set_weight_cutoff_coeff m)) hPointwiseCompatibility (fun i μ _ ↦ h1 i μ) (fun i μ _ ↦ h2 i μ) hE,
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
  simp

/-- Computes the slope pairing of the complex step kernel with the step filtration at an embedded prime point. -/
theorem step_kernel_slope_pairing_at_point (hW : HasExplicitDigitIntervalCriteria) (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (v : OnePoint (ZMod p)) :
    CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v) (primePointComplexFourierKernel N fun v ↦ projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v) ≤
      (N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U)) := by
  refine (CompletedFamilyFiltration.slope_pairing_le_fiber_pairing _ _ _).trans_eq ?_
  rw [complex_step_kernel_eval_split S hW hU hUI hm hk hE, cone_pairing_smul_right, step_split_pairing_eq S hU hUI hm hk hE]
  simp

/-- The defect of the complex step kernel equals the sum of the slope pairings at its embedded prime points. -/
theorem complex_step_kernel_defect_eq_sum :
    (primePointComplexFourierKernel N fun v ↦ projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v).degreeDefect = ∑ v ∈ N, CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v) (primePointComplexFourierKernel N fun v ↦ projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v) - radialNorm (primePointComplexFourierKernel N fun v ↦ projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v) ^ 2 := by
  have h := (prime_point_complex_kernel_properties N fun v ↦ projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v).eq
  unfold CompletedFamilyFiltration.divisorDegree at h
  simp at h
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
    completed_filtration_ext_eval _ _ fun s' ↦ by aesop
  conv_lhs => rw [← hη]
  exact slope_pairing_map_eq η s z (W.act.hom g) (W.subspace_action_preserves_rank g Unit)

theorem slope_pairing_superlevel_convex (a : ℝ) : IsGeodesicConvex {w : W.M.F | a ≤ asymptoticJetPairing s w η} := fun x hx y hy t ht ↦
  le_trans (by nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 (show a ≤ _ from hx)), mul_nonneg ht.1 (sub_nonneg.2 (show a ≤ _ from hy))])
    (slope_pairing_has_pairing_properties η s x y t ht)

/-- Self-comparison of an equivariant replication family implies that its constant lift pairs nonnegatively with the kernel fixed by a local input. -/
theorem replication_lift_pairing_nonneg {Δ Γ : Type} [Fintype Γ] [AddCommGroup Γ] {T : DigitSampleSpace → Δ} (hT : Loc T) (hη : ∀ s', IsFixedOverVariable T (η.evaluationFiber s'))
    {R : (DigitSampleSpace → Γ) → W.M.F} (hR : IsEquivariantReplicationFamily R) (hAggregateEquality : Le R R) {E : DigitSampleSpace → Γ} (hE : IsLocallyUniform E) :
    0 ≤ conePairing (CompletedFamilyFiltration.constantLift _ (R E)) η := by
  refine ge_of_tendsto (tendsto_eval_inner_cofinite _ η) (.of_forall fun s' ↦ ?_)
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
  have hReferenceRelation : Indep A L := hScaledSizeLeGroupCard.mono (fun _ _ h ↦ h) hFirstCoordinateFactorsThroughTest
  have hAugmentedPairIndependentOfRemainder : Indep (commonRefinement A L) Y := ((hScaledSizeLeGroupCard.mono (fun _ _ h ↦ h) (by grind [IsDeterminedBy])).box_assoc_on_compatible_points hReferenceIndependence).1
  have hDifferenceAndBaseUniform := (locally_uniform_pair_iff.2 ⟨hL, hA, hReferenceRelation.symm⟩).joint_uniform_add_fiberwise fun a ↦ -a
  have hDifferenceCoordinateUniform := hDifferenceAndBaseUniform.joint_uniform_fst
  have hV : ∀ {u : W.M.F}, IsFixedOverVariable A u → IsFixedOverVariable (commonRefinement A L) u := fun h ↦ h.mono fun _ _ h ↦ congrArg Prod.fst h
  have hFixedByLeftOfJointPair : ∀ {u : W.M.F}, IsFixedOverVariable L u → IsFixedOverVariable (commonRefinement A L) u := fun h ↦ h.mono fun _ _ h ↦ congrArg Prod.snd h
  have hDifferenceFixedByJointPair : ∀ {u : W.M.F}, IsFixedOverVariable (fun ω ↦ L ω + -A ω) u → IsFixedOverVariable (commonRefinement A L) u := fun h ↦
    h.mono fun ω ω' h ↦ congrArg (fun q ↦ q.2 + -q.1) h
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
  have hu := hfix (hIndependentRemainderFixed.mono hSecondCoordinateControl) ((hR.eqv.idempotent_fixes_image hL).mono hFirstCoordinateFactorsThroughTest)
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
  have hT :=
    Indep.shearTransform hW hBaseShiftFamilyIndependent.symm fun y ↦ Equiv.addLeft fun _ ↦ y
  have hS : ∀ k : Fin N, IsLocallyUniform (fun ω ↦ Y ω + independentCopies ω k) ∧ Indep (fun ω ↦ Y ω + independentCopies ω k) independentCopies := fun k ↦
    Indep.shearTransform hY hBaseShiftFamilyIndependent fun w ↦ Equiv.addRight (w k)
  have hU : ∀ k (h : k < N), Indep (fun ω ↦ Y ω + independentCopies ω ⟨k, h⟩)
      (fun ω (j : {j : Fin N // (j : ℕ) < k}) ↦ Y ω + independentCopies ω j.1) := fun k h ↦
    ((locally_uniform_pair_iff (E := fun ω ↦ Y ω + independentCopies ω ⟨k, h⟩) (E' := fun ω (j : {j : Fin N // j ≠ ⟨k, h⟩}) ↦ Y ω + independentCopies ω j)).1
      (locally_uniform_comp_equiv hT.1 (Equiv.piSplitAt ⟨k, h⟩ fun _ ↦ Γ))).2.2.mono (determined_by_refl _) fun ω ω' h' ↦ funext fun j ↦ congrFun h' ⟨j.1, Fin.ne_of_lt j.2⟩
  have hApproxWeightOrInputCompatibility : ∀ k : Fin N, IsDeterminedBy (fun ω ↦ Y ω + independentCopies ω k) (commonRefinement Y independentCopies) := fun k ω ω' h ↦
    congrArg (fun q ↦ q.1 + q.2 k) h
  have hShiftedFamilyReplicationBound : ∀ k, IsNonpositiveOnFixedPoints (σ k • e Y) := fun k ↦ by
    rw [he.eqv (σ k) Y hY, hShiftsTranslateCoordinate k]
    exact he.replication_bound _ (hS k).1
  have hTranslatedFamilyFixedByInput := fun k ↦
    hShiftsTranslateCoordinate k ▸ (he.eqv.idempotent_fixes_image hY).smul (σ k)
  have hShiftPreservesRadialNorm : ∀ k, radialNorm (σ k • e Y) = radialNorm (e Y) := fun k ↦ by
    unfold radialNorm
    conv_lhs => rw [← digit_smul_zero (σ k)]
    simp
  have hJointPartitionShiftPairingEq : ∀ k, conePairing (kernelPartitionFiltration W (commonRefinement Y independentCopies)) (σ k • e Y) = conePairing (kernelPartitionFiltration W Y) (e Y) := fun k ↦ by
    rw [(partitionFiltration_eq_of_mutual_factor (fun ω ω' h ↦ by aesop)
        fun ω ω' h ↦ congrArg (fun q ↦ (q.1 + q.2 k, q.2)) h), cone_pairing_comm, (pairing_joint_full_of_indep (W := W) (hS k).2 (hTranslatedFamilyFixedByInput k)).1, ← hShiftsTranslateCoordinate k, ← smul_partitionFiltration (σ k) hY.1, pairing_smul_eq,
      cone_pairing_comm]
  have hReplicationBoundUnderScaling : ∀ (a : ℝ≥0) {y : W.M.F}, IsNonpositiveOnFixedPoints y → IsNonpositiveOnFixedPoints (a • y) := fun a y hy q hq ↦ by
    rw [cone_pairing_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos a.coe_nonneg (hy q hq)
  have hZeroFixedByAnyInput : ∀ {Δ : Type} (Z : DigitSampleSpace → Δ), IsFixedOverVariable Z (0 : W.M.F) := fun Z g _ ↦ digit_smul_zero g
  obtain ⟨e', hBasisEmbeddingOrPos⟩ : ∃ f : ℕ → W.M.F, ∀ k (h : k < N), f k = σ ⟨k, h⟩ • e Y :=
    ⟨fun k ↦ if h : k < N then σ ⟨k, h⟩ • e Y else 0, fun k h ↦ by simp_all⟩
  have key : ∀ k, k ≤ N →
      IsFixedOverVariable (commonRefinement Y independentCopies) (MetricCone.iteratedBoxSum e' k) ∧
      IsFixedOverVariable (fun ω (j : {j : Fin N // (j : ℕ) < k}) ↦ Y ω + independentCopies ω j.1) (MetricCone.iteratedBoxSum e' k) ∧
      radialNorm (MetricCone.iteratedBoxSum e' k) ^ 2 = k * radialNorm (e Y) ^ 2 ∧
      conePairing (kernelPartitionFiltration W (commonRefinement Y independentCopies)) (MetricCone.iteratedBoxSum e' k) = k * conePairing (kernelPartitionFiltration W Y) (e Y) ∧
      MetricCone.iteratedBoxSum (fun i ↦ z ⊞₂ e' i) k = (k : ℝ≥0) • z ⊞₂ MetricCone.iteratedBoxSum e' k := by
    intro k
    induction k with
    | zero =>
      simp [MetricCone.iteratedBoxSum, hZeroFixedByAnyInput, radial_norm_zero, cone_pairing_zero_right, zero_smul_cone_point]
    | succ k ih =>
      intro hk
      have h : k < N := hk
      obtain ⟨finite_alphabet_instance, alphabet_auxiliary_instance, fintype_source_slots, scaled_second_core_le_second_limit, second_cubic_cost_le_core_period⟩ := ih h.le
      have hRescaledTermFormula := hBasisEmbeddingOrPos k h
      have hShiftedSummandFixedByJoint := hRescaledTermFormula ▸ (hTranslatedFamilyFixedByInput _).mono (hApproxWeightOrInputCompatibility _)
      simp only [MetricCone.iteratedBoxSum]
      refine ⟨(fixed_over_variable_is_closed_cone _).1.box _ finite_alphabet_instance _ hShiftedSummandFixedByJoint, ?_, ?_, ?_, ?_⟩
      · exact (fixed_over_variable_is_closed_cone _).1.box _ (alphabet_auxiliary_instance.mono fun ω ω' h' ↦ funext fun j ↦ congrFun h' ⟨j.1, Nat.lt_succ_of_lt j.2⟩) _
          (hRescaledTermFormula ▸ (hTranslatedFamilyFixedByInput _).mono fun ω ω' h' ↦ congrFun h' ⟨⟨k, h⟩, Nat.lt_succ_self k⟩)
      · have h0 : conePairing (MetricCone.iteratedBoxSum e' k) (e' k) = 0 := by
          rw [cone_pairing_comm, hRescaledTermFormula]
          exact pairing_eq_zero_of_indep (hU k h) (hShiftedFamilyReplicationBound _) (hTranslatedFamilyFixedByInput _) alphabet_auxiliary_instance
        rw [radial_norm_sq_box, fintype_source_slots, h0, hRescaledTermFormula, hShiftPreservesRadialNorm]
        grind
      · rw [pairing_partition_box_eq_add (W := W) hYW finite_alphabet_instance hShiftedSummandFixedByJoint, scaled_second_core_le_second_limit, hRescaledTermFormula, hJointPartitionShiftPairingEq]
        grind
      · have hb := smul_box_smul_same (k : ℝ≥0) 1 z
        rw [one_smul] at hb
        have hp := (box_product_identities_of_indep hIndependentInputFamilies (hReplicationBoundUnderScaling k hz) hz (by simp_all) ((fixed_over_variable_is_closed_cone L).1.smul _ _ hBaseFiltrationFixedByInput) hBaseFiltrationFixedByInput finite_alphabet_instance hShiftedSummandFixedByJoint).2.2
        simp_all
  obtain ⟨hFiniteBoxWitness, -, hSn, hBranchFiberMembership, hbx⟩ := key N le_rfl
  have hSampleCountComparison : (N : ℝ) ≠ 0 := by positivity
  obtain ⟨X, hX⟩ : ∃ X, X = (N : ℝ≥0)⁻¹ • MetricCone.iteratedBoxSum e' N := by simp
  have hm : inductiveMean (fun k ↦ z ⊞₂ e' k) (N - 1) = z ⊞₂ X := by
    rw [hX, inductive_mean_eq_smul_iterated_box, show ((N - 1 : ℕ) : ℝ≥0) + 1 = N by norm_cast
                                                                                     omega,
      Nat.sub_add_cancel hN, hbx, smul_box_distrib, smul_smul, inv_mul_cancel₀ (by simp_all), one_smul]
  have hcon : asymptoticJetPairing s (z ⊞₂ e Y) η ≤ asymptoticJetPairing s (z ⊞₂ X) η := by
    rw [← hm]
    refine inductive_mean_mem_convex (slope_pairing_superlevel_convex η s _) (N - 1) fun i hi ↦ Set.mem_setOf.2 ?_
    have hi' : i < N := by omega
    rw [show z ⊞₂ e' i = σ ⟨i, hi'⟩ • (z ⊞₂ e Y) by rw [smul_box_eq, hBaseFiltrationFixedByInput _ (hShiftsFixTestInput _), hBasisEmbeddingOrPos i hi'],
      slope_pairing_smul_of_fibers_fixed η s (hShiftsFixKernelFibers _)]
  have hAveragedShiftBoxFixed := hX ▸ (fixed_over_variable_is_closed_cone _).1.smul _ _ hFiniteBoxWitness
  have hShiftPartitionFixedByJoint : IsFixedOverVariable (commonRefinement Y independentCopies) (kernelPartitionFiltration W independentCopies) := (partitionFiltration_fixed_by_stabilizer hW.1).mono (determined_by_pair_right Y independentCopies)
  have hdist : dist (z ⊞₂ X) z = radialNorm (e Y) / √(N : ℝ) := by
    have h1 := (box_dist_assoc_of_indep hIndependentInputFamilies hz hBaseFiltrationFixedByInput hAveragedShiftBoxFixed (hZeroFixedByAnyInput _)).1
    rw [box_zero_right] at h1
    rw [h1]
    show radialNorm X = _
    rw [hX, radial_norm_smul, ← Real.sqrt_sq (radial_norm_nonneg (MetricCone.iteratedBoxSum e' N)), hSn, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (radial_norm_nonneg _),
      NNReal.coe_inv, NNReal.coe_natCast, ← mul_assoc, inv_mul_eq_div, Real.sqrt_div_self, inv_mul_eq_div]
  have hShiftPartitionPairingDropsBase : conePairing (z ⊞₂ X) (kernelPartitionFiltration W independentCopies) = conePairing X (kernelPartitionFiltration W independentCopies) := by
    have hp := (box_product_identities_of_indep hIndependentInputFamilies hz (fun q _ ↦ by rw [cone_pairing_zero_left]) (by rwa [box_zero_right]) hBaseFiltrationFixedByInput (hZeroFixedByAnyInput _) hAveragedShiftBoxFixed hShiftPartitionFixedByJoint).2.1
    rwa [box_zero_left, cone_pairing_zero_right, zero_add] at hp
  have hIntegratedFormula : conePairing X (kernelPartitionFiltration W independentCopies) ≤ conePairing (kernelPartitionFiltration W Y) (e Y) := by
    subst hX
    have hb := pairing_sum_le_pairing_box ((N : ℝ≥0)⁻¹ • MetricCone.iteratedBoxSum e' N) (kernelPartitionFiltration W Y) (kernelPartitionFiltration W independentCopies)
    rw [← (partition_joint_eq_box_of_indep (W := W) hBaseShiftFamilyIndependent).1, cone_pairing_comm _ (kernelPartitionFiltration W (commonRefinement Y independentCopies)), cone_pairing_comm _ (kernelPartitionFiltration W Y),
      cone_pairing_smul_right, cone_pairing_smul_right, hBranchFiberMembership, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_cancel_left₀ hSampleCountComparison] at hb
    have : 0 ≤ (N : ℝ)⁻¹ * conePairing (kernelPartitionFiltration W Y) (MetricCone.iteratedBoxSum e' N) := mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (by
    refine Eq.trans_le ?_ (sum_pairing_le_iterated_box_pairing (kernelPartitionFiltration W Y) e' N)
    refine (Finset.sum_eq_zero fun i hi ↦ ?_).symm
    have hi' := Finset.mem_range.1 hi
    rw [hBasisEmbeddingOrPos i hi', cone_pairing_comm]
    exact pairing_eq_zero_of_indep (hT.2.mono (fun ω ω' h ↦ congrFun h _) (determined_by_refl Y)) (hShiftedFamilyReplicationBound _) (hTranslatedFamilyFixedByInput _) (partitionFiltration_fixed_by_stabilizer hY.1))
    linarith
  have hq := slope_pairing_mixed_sub_le_dist η (CompletedFamilyFiltration.constantLift _ (c • kernelPartitionFiltration W independentCopies)) s (z ⊞₂ X) z
  rw [pairing_const_family_eq_inner, pairing_const_family_eq_inner, cone_pairing_smul_right, cone_pairing_smul_right, hShiftPartitionPairingDropsBase, (pairing_eq_zero_of_indep hIndependentInputFamilies hz hBaseFiltrationFixedByInput hShiftPartitionFixedByJoint), hdist, div_mul_eq_mul_div] at hq
  nlinarith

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
    fun t σ ↦ ⟨((σ t : ℕ) : ℤ) - K t, fun μ hμ ↦ by simp_all⟩⟩
  · intro σ τ h
    rw [Function.onFun, Set.disjoint_left]
    refine fun μ h1 h2 ↦ h (funext fun t ↦ Fin.ext ?_)
    simp_all
  refine Set.ext fun μ ↦ ⟨fun h ↦ (Set.mem_iUnion.1 h).choose_spec.1, fun hμ ↦ ?_⟩
  have h t : -(K t : ℤ) ≤ ⌊g t μ⌋ ∧ ⌊g t μ⌋ < K t := by
    have := Nat.le_ceil (B t)
    rw [Int.le_floor, Int.floor_lt]
    simp [K]
    grind
  refine Set.mem_iUnion.2 ⟨fun t ↦ ⟨(⌊g t μ⌋ + K t).toNat, by grind⟩, hμ, Set.mem_iInter.2 fun t ↦ ?_⟩
  grind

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
  have hη : 0 < η := by positivity
  have hMeshTimesDigitLtTolerance : ∀ μ ∈ openDigitInterval p, η * μ < δ := fun μ hμ ↦
    (mul_lt_mul_of_pos_left (hmem μ hμ).2 hη).trans_eq (div_mul_cancel₀ δ (ne_of_gt (by linarith)))
  let d := fun v m μ ↦ a v m μ - c v m μ
  let r := fun v m μ ↦
    (⌊(d v m μ : ℝ) / (η * μ)⌋₊ : ℝ≥0) * (η * μ).toNNReal
  let a' := fun v m μ ↦
    if μ ∈ openDigitInterval p then c v m μ + r v m μ else a v m μ
  have hdm : ∀ v m, Measurable (d v m) := fun v m ↦ ((ha v).1 m).sub ((hc v).1 m)
  have hrm : ∀ v m, Measurable (r v m) := by fun_prop
  have hNormOrOrbitWitness : ∀ v m, ∀ μ ∈ openDigitInterval p, c v m μ + r v m μ ≤ a v m μ ∧
      (a v m μ : ℝ) - ((c v m μ + r v m μ : ℝ≥0) : ℝ) < η * μ := by
    intro v m μ hμ
    have ht : 0 < η * μ := mul_pos hη (by grind)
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
    aesop
  have hUpperApproxLeOriginal : ∀ v m μ, a' v m μ ≤ a v m μ := by grind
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
        bound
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
        bound)
  have hUI : ∀ i, U i ⊆ openDigitInterval p := fun i ↦ hPartitionCoverOrFactorization ▸ Set.subset_iUnion U i
  refine ⟨ι, hι, U, a', c, hMeasurableCells, parts_disjoint, hPartitionCoverOrFactorization, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨z, hz⟩ := hFloorConstantOnCells none i
    by_cases hNormNonneg : 0 ≤ z
    · refine ⟨1 + δ * z, by positivity, fun μ hμ ↦ ?_⟩
      have h : ⌊(μ - 1) / δ⌋ = z := hz  μ hμ
      rw [Int.floor_eq_iff, le_div_iff₀ hδ, div_lt_iff₀ hδ] at h
      have hMeshFloorProductNonneg : 0 ≤ δ * z := mul_nonneg hδ.le (by exact_mod_cast hNormNonneg)
      constructor <;> nlinarith
    · refine ⟨1, one_pos, fun μ hμ ↦ (hNormNonneg ?_).elim⟩
      rw [← hz μ hμ]
      exact Int.floor_nonneg.2 (div_nonneg (by grind) hδ.le)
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
    grind
  · bound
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
      simp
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
  have hs := IsLocallyUniform.surjective integerNodeProjectiveConv
  let f : Γ → Δ := fun a ↦ E (Function.surjInv hs a)
  have hPrimalCompletionAgreement : ∀ ω, E ω = f (Z ω) := fun ω ↦ h _ _ (Function.surjInv_eq hs (Z ω)).symm
  have hΔ : 0 < Fintype.card Δ := Fintype.card_pos_iff.2 ⟨E (Classical.arbitrary DigitSampleSpace)⟩
  have hFiberCardOrComparison : ∀ d, Fintype.card {a // f a = d} * Fintype.card Δ = Fintype.card Γ := by
    intro d
    have h1 := hE.2 d
    simp only [hPrimalCompletionAgreement] at h1
    rw [event_prob_of_locally_uniform integerNodeProjectiveConv (fun a ↦ f a = d), SharedLabelAssignment.uniformEventProb,
      div_eq_div_iff (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨Z (Classical.arbitrary DigitSampleSpace)⟩)).ne' (Nat.cast_pos.2 hΔ).ne', one_mul] at h1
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
    simp 
    rw [pairing_partition_box_eq_add integerNodeProjectiveConv hi h₁, h₂]

/-- The pairing of a uniform family assembly with the complementary support filtration is bounded below by the negative total valuation. -/
theorem neg_total_valuation_le_family_pairing (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) (hF : IsLocallyUniform F) (B : DigitBlock) :
    -(∑ α, totalValuation p n (A α)) ≤ conePairing (assembleDigitBox S n A F) (B.negateInput W) := by
  classical
  have hFamilyCoordinateUniform := fun α ↦ ((locally_uniform_pi_iff (E := fun α ω ↦ F ω α)).1 hF).1 α
  obtain ⟨K, hK⟩ := hF.1.renameDigits B.g⁻¹
  set J := B.I ∪ (K \ B.I)
  set T := renameDigits B.g (restrictDigitCoordinates J)
  set B' : DigitBlock := ⟨B.g, J⟩
  set X := assembleDigitBox S n A F
  have step₁ := pairing_sum_le_pairing_box X ((⟨B.g, K \ B.I⟩ : DigitBlock).top W) (B'.negateInput W)
  rw [← (((FiniteDigitModels.disjoint_renamed_subblocks B.g Finset.disjoint_sdiff).endpointBounds (W := W)).2.2)] at step₁
  have hloc : Loc (renameDigits B.g (restrictDigitCoordinates (K \ B.I))) := (local_restrict_digit_coordinates _).renameDigits B.g
  have step₂ : 0 ≤ conePairing X ((⟨B.g, K \ B.I⟩ : DigitBlock).top W) := by
    rw [cone_pairing_comm]
    refine le_trans (Finset.sum_nonneg fun α _ ↦ ?_) (pairing_finset_box_fold _ Finset.univ _)
    rw [cone_pairing_comm]
    refine assembled_pairing_nonneg S (hA α) (hFamilyCoordinateUniform α) ?_
    exact (partitionFiltration_fixed_by_stabilizer hloc).fixed_over_finite_digits_of_local hloc
  have hIs : B'.Is T := by
    bound
  have hKL : K ⊆ J := by
    aesop
  have key : ∀ ν ν' : DigitSampleSpace, restrictDigitCoordinates J ν = restrictDigitCoordinates J ν' →
      renameDigits B.g⁻¹ F ν = renameDigits B.g⁻¹ F ν' := by
    intro ν ν' hν
    have hRestrictedSupportCoordsEq : restrictDigitCoordinates K ν = restrictDigitCoordinates K ν' := funext fun k ↦ congrFun hν ⟨k.1, hKL k.2⟩
    rw [← apply_fill_restrict_of_depends_on hK ν, ← apply_fill_restrict_of_depends_on hK ν', hRestrictedSupportCoordsEq]
  have hFamilyFactorsThroughSupport : IsDeterminedBy F T := fun ω ω' hω ↦ by
    rw [← rename_digits_mul_inv_cancel B.g F]
    aesop
  have hSupportPairingSumNonneg :=
    ((DigitBlock.opposite_pairs (W := W) _).is_split_along_iff_pairing_sum_zero _).1
      (DigitBlock.compatible_of_block_supported (((digit_box_stabilizer_fixed S hA hF).mono hFamilyFactorsThroughSupport).on hIs.ge))
  have hTransportedSupportUniform : IsLocallyUniform T := (locally_uniform_restrict_digits _).renameDigits B.g
  have hPiCoordMap :=
    fun α ω ω' h ↦ congrFun (hFamilyFactorsThroughSupport ω ω' h) α
  have hSupportTopPairingEqValuation : conePairing X (B'.top W) = ∑ α, totalValuation p n (A α) := by
    rw [hIs.top, cone_pairing_comm]
    show conePairing _ (finsetBoxFold Finset.univ fun α ↦ assemblePrimePowerDigitFiltration S n (A α) fun ω ↦ F ω α) = _
    rw [finsetBoxFold, ((fixed_list_box_and_partition_pairing hTransportedSupportUniform (fun α ↦ assemblePrimePowerDigitFiltration S n (A α) fun ω ↦ F ω α) (Finset.univ : Finset σ).toList
      fun α _ ↦ ((prime_power_digit_replication_family S (hA α)).eqv.idempotent_fixes_image (hFamilyCoordinateUniform α)).mono (hPiCoordMap α)).2), Finset.sum_map_toList]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    obtain ⟨m, Y, hind, h₁, h₂⟩ := exists_indep_uniform_fiber_coordinate hTransportedSupportUniform (hFamilyCoordinateUniform α) (hPiCoordMap α)
    rw [partitionFiltration_eq_of_mutual_factor h₂ h₁]
    exact pairing_joint_partition_eq_valuation S (hA α) (hFamilyCoordinateUniform α) hind
  linarith

end ShuktaAnalysis.Cone
namespace ShuktaAnalysis.Cone.DigitAssemblyMidpoints
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space

theorem bounded_decreasing_profile_mono_depth {n n' : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (h : n ≤ n') : IsBoundedDecreasingDigitProfile n' a :=
  by grind [IsBoundedDecreasingDigitProfile]

theorem sq_sub_min_average_eq_tsub_sq_div_four (x y : ℝ≥0) :
    ((x : ℝ) - ((min x ((x + y) / 2) : ℝ≥0) : ℝ)) ^ 2 = ((x - y : ℝ≥0) : ℝ) ^ 2 / 4 := by
  rw [NNReal.coe_min, NNReal.coe_sub_def]
  simp 
  grind

theorem sq_sub_max_average_eq_tsub_sq_div_four (x y : ℝ≥0) :
    ((y : ℝ) - ((max y ((x + y) / 2) : ℝ≥0) : ℝ)) ^ 2 = ((x - y : ℝ≥0) : ℝ) ^ 2 / 4 := by
  rw [NNReal.coe_max, NNReal.coe_sub_def]
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat, max_def]
  grind

/-- A point at equal squared distance from both endpoints is their midpoint when the endpoint distance attains the corresponding CAT(0) lower bound. -/
theorem mid_eq_of_equal_dist_sq_and_lower {X : Type*} [MetricSpace X] [CompleteCAT0Space X] {x x' z : X} {g : ℝ} (h₁ : dist x z ^ 2 = g / 2)
    (h₂ : dist x' z ^ 2 = g / 2) (h₃ : 2 * g ≤ dist x x' ^ 2) : mid x x' = z := by
  have hGeodesicComparison := dist_sq_geodesic_interpolate_le x x' z (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [dist_comm z x, dist_comm z x', h₁, h₂] at hGeodesicComparison
  have hsq : dist z (geodesicInterpolate x x' (1 / 2)) ^ 2 ≤ 0 := by nlinarith
  simp_all [mid]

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
  have hE := uniform_pair_of_uniform_frame.2 he
  obtain ⟨B, hm, hF, -⟩ := D.exists_digitModel_of_uniform_frame hE hE.exists_block_of_uniform.choose_spec
  grind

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
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ ↦ ?_)
  refine setIntegral_nonneg measurableSet_Ioo fun μ hμ ↦ ?_
  have h := scaled_diagonal_score_le_scaled_limit (N := N) (a - c) m hμ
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
  have hk' : (3 : ℝ) ≤ N.card := by simp_all
  have hD : 0 ≤ ∑ v ∈ N, (d v m μ : ℝ) := by positivity
  set X : ℝ := (∑ v ∈ N, (2 * min (d v m μ : ℝ) μ - d v m μ)) - 2 * μ with hX
  have hg : (scaledDiagonalScore N d m μ : ℝ) = max X 0 := rfl
  rw [hg, mul_max_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ N.card), mul_zero]
  have h1 := Finset.sum_le_sum fun v (_ : v ∈ N) ↦ (by grind : 2 * min (d v m μ : ℝ) μ - d v m μ ≤ d v m μ)
  have h2 := Finset.sum_le_sum fun v (_ : v ∈ N) ↦ (by grind : 2 * min (d v m μ : ℝ) μ - d v m μ ≤ μ)
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  exact max_le (by nlinarith) (by nlinarith)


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
  · have hmem := Finset.mem_range.2 hj
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
    simp only [lt_add_iff_pos_right, lt_self_iff_false, if_false, zero_add]
    congr 1
    exact Finset.sum_congr rfl fun m hm ↦ by grind
  grind

/-- Proves that the residual profile sequence is nonincreasing and nonnegative under interlacing bounds. -/
theorem residualProfileSeq_antitone_and_nonneg (n : ℕ) {ε : ℝ} (S D g τ : ℕ → ℝ) (hTransformNondegenerate : ∀ j, (1 - 2 * ε) * τ j = g j)
    (hWeightNonneg : ∀ j, 0 ≤ τ j) (hTauLeGap : ∀ j, τ j ≤ D j) (hAdjacentProfileControl : ∀ j, D j + D (j + 1) ≤ S j - S (j + 1))
    (hz : ∀ j, n ≤ j → S j = 0 ∧ g j = 0 ∧ τ j = 0) (j : ℕ) :
    residualProfileSeq n ε S g τ (j + 1) ≤ residualProfileSeq n ε S g τ j ∧ 0 ≤ residualProfileSeq n ε S g τ j := by
  have hmono : ∀ j, residualProfileSeq n ε S g τ (j + 1) ≤ residualProfileSeq n ε S g τ j := fun j ↦ by
    unfold residualProfileSeq
    rw [sum_filter_gt_eq_add_succ n τ (fun j hj ↦ (hz j hj).2.2) j]
    grind
  have hnn : ∀ k j, n ≤ j + k → 0 ≤ residualProfileSeq n ε S g τ j := fun k ↦ by
    induction k with
    | zero =>
      intro j hj
      obtain ⟨hS, hg, ht⟩ := hz j hj
      rw [residualProfileSeq, Finset.sum_eq_zero fun m hm ↦ ?_, hS, hg, ht]
      · simp
      grind
    | succ k ih => grind
  bound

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
  grind

theorem digit_weight_pairing_smul_right (δ γ : ℝ → ℝ≥0) (t : ℝ≥0) : digitWeightPairing p δ (t • γ) = t * digitWeightPairing p δ γ := by
  unfold digitWeightPairing
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp 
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
  simpa [ProjectiveDigit.fiber_zero_family N s] using (real_kernel_box_translate_of_pairing N (z := fun _ ↦ (0 : M.F)) (V := y) s (by simp [ProjectiveDigit.fiber_zero_family N s]))

theorem projLift_const_eq_constantLift (y : M.F) : primePointComplexFourierKernel N (fun _ ↦ y) = CompletedFamilyFiltration.constantLift _ ((N.card : ℝ≥0) • y) := by
  refine ((prime_point_complex_kernel_properties N (fun _ ↦ y)).saturated_eq_of_le_of_rank_le (by
    rw [CompletedFamilyFiltration.HasFiniteFiltrationDegree, CompletedFamilyFiltration.extended_degree_const_filtration]
    simp) ?_).symm
  have hn : radialNorm (primePointComplexFourierKernel N fun _ ↦ y) = (N.card : ℝ) * radialNorm y := by
    unfold primePointComplexFourierKernel
    rw [norm_projective_support_eq_section_norm p _ _ (primePointEmbedding (K := PrimeFieldClosure p) p OnePoint.infty)]
    have e := fourierKernel_const_eq_card_smul N y OnePoint.infty
    unfold realPlaceFourierKernel at e
    rw [e, radial_norm_smul]
    simp
  rw [CompletedFamilyFiltration.filtration_objective_const, Finset.sum_const, Finset.card_map, hn,
    ← cone_pairing_self (CompletedFamilyFiltration.constantLift _ ((N.card : ℝ≥0) • y)), CompletedFamilyFiltration.inner_const_filtration_eq, cone_pairing_smul_smul, cone_pairing_smul_right, cone_pairing_self]
  simp 
  linarith

end ShuktaAnalysis.Cone.ProjectiveAssemblySupport
namespace ShuktaAnalysis.Cone.ProjectiveAssemblySupport
open Shukta Shukta.DigitFiltrations MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)}

theorem filtration_objective_insert {N' : Finset (OnePoint (PrimeFieldClosure p))} {s : OnePoint (PrimeFieldClosure p)} (hs : s ∉ N')
    (z : OnePoint (PrimeFieldClosure p) → M.F) (x : M.F) (ξ : FrobeniusFamilyFiltration p M) [DecidableEq (OnePoint (PrimeFieldClosure p))] :
    CompletedFamilyFiltration.divisorDegree (insert s N') (Function.update z s x) ξ = CompletedFamilyFiltration.divisorDegree N' z ξ + CompletedFamilyFiltration.asymptoticJetPairing s x ξ := by
  unfold CompletedFamilyFiltration.divisorDegree
  rw [Finset.sum_insert hs, Function.update_self]
  rw [(Finset.sum_congr rfl fun w hw ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hw hs)])]
  ring

end ShuktaAnalysis.Cone.ProjectiveAssemblySupport
end
end
end
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone
open IntervalProfileBounds Cone List Core

theorem IsBoundedDecreasingDigitProfile.add {n : ℕ} {a b} (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) : IsBoundedDecreasingDigitProfile n (a + b) :=
  bounded_decreasing_digit_profile_add ha hb

theorem IsBoundedDecreasingDigitProfile.smul {n : ℕ} {a} (ha : IsBoundedDecreasingDigitProfile n a) (t : ℝ≥0) : IsBoundedDecreasingDigitProfile n (t • a) :=
  bounded_profile_comp_monotone ha
    (monotone_mul_left_of_nonneg zero_le) (mul_zero t) (by fun_prop)

variable (w : ShuktaAnalyticData)

/-- The special fiber filtration of a weighted profile sum equals the convolution sum of the weighted special fiber filtrations. -/
theorem ShuktaAnalyticData.fiber_digit_filtration_weighted_sum (P : Nat.Primes) {n : ℕ} {ι : Type} (s : Finset ι) (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0)
    (ha : ∀ i ∈ s, IsBoundedDecreasingDigitProfile n (a i)) {E : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform E) :
    w.specialFiberDigitFiltration P n (fun m μ ↦ ∑ i ∈ s, c i * a i m μ) E = finsetBoxFold s fun i ↦ c i • w.specialFiberDigitFiltration P n (a i) E := by
  by_cases h : 7 ≤ (P : ℕ)
  · convert_to w.specialFiberDigitFiltration P n (s.toList.map fun i ↦ c i • a i).sum E = _ using 2
    · simp [funext_iff, Finset.sum_map_toList, Finset.sum_apply, smul_eq_mul]
    simp only [specialFiberDigitFiltration, dite_eq_left h, finsetBoxFold, ← Finset.mem_toList] at ha ⊢
    generalize s.toList = l at ha ⊢
    -- Track boundedness of each tail so that the assembly addition theorem applies.
    suffices IsBoundedDecreasingDigitProfile n (l.map fun i ↦ c i • a i).sum ∧ _ from this.2
    induction l with
    | nil =>
      simp [IsBoundedDecreasingDigitProfile, measurable_zero,
        assemble_prime_power_zero_profile _ hE, core_map_zero]
    | cons i l ih =>
      rw [forall_mem_cons] at ha
      have := ih ha.2
      simp_all [IsBoundedDecreasingDigitProfile.add, IsBoundedDecreasingDigitProfile.smul,
        assemble_prime_power_add, assemble_prime_power_smul, core_map_box, core_map_smul]
  · simp [specialFiberDigitFiltration, h, finset_box_fold_eq_zero]

end ShuktaAnalysis
end
end
section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone

/-- A weighted sum bound for a nonnegative prime function bounds the exceptional weight above any positive threshold. -/
theorem PrimeWeightDistribution.exceptional_weight_le_of_weighted_sum (ω : PrimeWeightDistribution) {f : Nat.Primes → ℝ} (hf : ∀ P, 0 ≤ f P) {B K : ℝ}
    (hK : 0 < K) (hB : ∑ P ∈ ω.S, ω.w P * f P ≤ B) : ω.HasSmallExceptionalPrimeWeight (B / K) fun P => f P ≤ K := open Finset in by
  rw [PrimeWeightDistribution.HasSmallExceptionalPrimeWeight, sum_filter, le_div_iff₀ hK, sum_mul]
  exact (sum_le_sum fun P _ => by split_ifs <;> nlinarith [ω.nonneg P, hf P]).trans hB

variable {σ : Type} [Fintype σ] [DecidableEq σ]


/-- Uniform residues at larger moduli admit jointly uniform reductions at the smaller modulus with coordinatewise error bounded by the modulus ratio. -/
theorem exists_uniform_approx_mod_reduction {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → DigitSampleSpace → ZMod (q α)}
    (hX : IsLocallyUniform fun o α => X α o) {m : ℕ} [NeZero m] (hm : ∀ α, m ≤ q α) :
    ∃ E : σ → DigitSampleSpace → ZMod m, IsLocallyUniform (fun o α => E α o) ∧
      ∀ α, uniformEventProb (fun o => E α o ≠ reduceIntVariable m (liftModularBasisVector (X α)) o) ≤ (m : ℝ) / q α := by
  have h0 : Loc (fun _ : DigitSampleSpace => ()) := ⟨∅, fun _ _ _ => rfl⟩
  obtain ⟨E, Q, hS, -, hpr⟩ := exists_uniform_remainder_quotient_split hX h0 ⟨hX.1, h0, fun c z => by simp [uniformEventProb]⟩ hm
  refine ⟨E, ?_, fun α => ?_⟩
  · exact hS.comp (fun c => by
      rw [Nat.card_congr (⟨fun x α => (x.1 α).2, fun b => ⟨fun α => (c α, b α), rfl⟩, fun ⟨x, hx⟩ => by aesop, fun b => rfl⟩ :
          {x : (α : σ) → ZMod m × Fin (q α / m) // (fun α => (x α).1) = c} ≃ ((α : σ) → Fin (q α / m))),
        Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun α _ => by rw [Fintype.card_prod, mul_comm])
  · refine (measureReal_mono (fun o ho heq => ?_) (measure_ne_top _ _)).trans (hpr α)
    apply ho
    simp only [reduceIntVariable, liftModularBasisVector] at heq ⊢
    simp_all

/-- Profiles taking values at most one have squared digit distance bounded by the depth times the logarithm of the prime. -/
theorem Cone.digit_profile_dist_sq_le_depth_log (p n : ℕ) [Fact p.Prime] {A B : ℕ → ℝ → ℝ≥0} (hA : ∀ m μ, A m μ ≤ 1)
    (hB : ∀ m μ, B m μ ≤ 1) : Cone.submoduleDimensionGap p n A B ≤ n * Real.log p := by
  have key (a b : ℝ≥0) (ha : a ≤ 1) (hb : b ≤ 1) : ((a : ℝ) - b) ^ 2 ≤ 1 := by
    nlinarith
  exact (Finset.sum_le_card_nsmul _ _ (Real.log p) fun i _ => (integral_mono_of_nonneg (ae_of_all _ fun μ => sq_nonneg _) (integrable_const 1) (ae_of_all _ fun μ => key _ _ ((Set.indicator_le_self _ _ μ).trans (hA i μ)) ((Set.indicator_le_self _ _ μ).trans (hB i μ)))).trans (by simp [ProjectiveNodeScores.log_digit_measure_real_univ])).trans (by simp)

/-- The squared distance between special fiber digit boxes with common uniform residues equals the sum of digit profile distances. -/
theorem ShuktaAnalyticData.dist_sq_special_fiber_digit_box (w : ShuktaAnalyticData) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) (hB : ∀ α, IsBoundedDecreasingDigitProfile n (B α))
    {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o α => E α o) :
    dist (w.assembleDigitBox P n A E) (w.assembleDigitBox P n B E) ^ 2 = ∑ α, Cone.submoduleDimensionGap (P : ℕ) n (A α) (B α) := by
  have h (C) : w.assembleDigitBox P n C E = (w.core P).levelSliceRel (Cone.assembleDigitBox (w.sys P hP) n C fun o α => E α o) := by
    simp [ShuktaAnalyticData.assembleDigitBox, ShuktaAnalyticData.specialFiberDigitFiltration, dif_pos hP]
    exact (DigitReplication.map_filtration_finset_box _ _ _ _).symm
  rw [h, h, (w.core P).isometry_core_filtration_map.dist_eq]
  exact Cone.dist_sq_digit_box_eq_sum (w.sys P hP) hA hB hE

end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone

theorem bin_entropy_le_three_mul_rpow {τ : ℝ} (h₀ : 0 ≤ τ) (h₁ : τ ≤ 1) : Real.binEntropy τ ≤ 3 * τ ^ ((3 : ℝ) / 4) := by
  rcases h₀.eq_or_lt with rfl | hτ
  · simp
  have hThreeQuarterBound : τ ^ ((3 : ℝ) / 4) = τ * τ ^ (-(1 : ℝ) / 4) := by
    rw [show (3 : ℝ) / 4 = 1 + (-(1 : ℝ) / 4) by norm_num, Real.rpow_add hτ, Real.rpow_one]
  have hneg : 0 < τ ^ (-(1 : ℝ) / 4) := by positivity
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have log_node_abs_le_sq : -Real.log τ ≤ 2 * τ ^ (-(1 : ℝ) / 4) := by
    have h := Real.log_le_sub_one_of_pos (x := τ ^ (-(1 : ℝ) / 4) / Real.exp 1) (by positivity)
    rw [Real.log_div hneg.ne' (Real.exp_pos 1).ne', Real.log_exp, Real.log_rpow hτ] at h
    nlinarith [div_le_div_of_nonneg_left hneg.le (by norm_num) he]
  have hA : -(τ * Real.log τ) ≤ 2 * τ ^ ((3 : ℝ) / 4) := by
    nlinarith
  have hB : -((1 - τ) * Real.log (1 - τ)) ≤ τ := by
    rcases h₁.eq_or_lt with rfl | hlt
    · simp
    have h1 : 0 < 1 - τ := by linarith
    have h2 := Real.one_sub_inv_le_log_of_pos h1
    have h3 : (1 - τ) * (1 - (1 - τ)⁻¹) = -τ := by grind
    nlinarith
  have hC : τ ≤ τ ^ ((3 : ℝ) / 4) := by
    have := Real.rpow_le_rpow_of_exponent_ge hτ h₁ (show (3 : ℝ) / 4 ≤ 1 by norm_num)
    simp_all
  have hWeightedDefectFormulaOrBound : Real.binEntropy τ = -(τ * Real.log τ) + -((1 - τ) * Real.log (1 - τ)) := by
    simp [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog]
    ring
  linarith

theorem entropy_budget_le {A : DigitSampleSpace → Prop} {τ' L : ℝ} (hq : uniformEventProb A ≤ τ') (hL : 0 ≤ L) :
    Real.binEntropy (uniformEventProb A) + uniformEventProb A * L ≤ 3 * τ' ^ ((3 : ℝ) / 4) + τ' * L := by
  have h0 := DigitProbabilityLemmas.uniform_event_prob_nonneg A
  linarith [bin_entropy_le_three_mul_rpow h0 (DigitProbabilityLemmas.finite_entropy_formula A),
    Real.rpow_le_rpow h0 hq (by norm_num : (0 : ℝ) ≤ 3 / 4), mul_le_mul_of_nonneg_right hq hL]

/-- The entropy mismatch radius multiplied by four times the squared scale is bounded by the inverse fourth power under the stated small-error conditions. -/
theorem entropy_mismatch_budget_le_inv_pow {S τ' h : ℝ} (hS : 100 ≤ S) (hMismatchToleranceNonneg : 0 ≤ τ') (hτ : τ' ≤ 5 * matrixDefectLogSum S) (hh₀ : 0 ≤ h)
    (hh : h ≤ S) : 4 * S * S * entropyMismatchRadius τ' h ≤ S⁻¹ ^ 4 := by
  set u := S⁻¹
  have hu0 : 0 < u := by positivity
  have hu1 := inv_anti₀ (by norm_num) hS
  have hτ5 : τ' ≤ 5 * u ^ 20 := hτ
  have hr : τ' ^ ((3 : ℝ) / 4) ≤ 5 * u ^ 15 := by
    refine (Real.rpow_le_rpow hMismatchToleranceNonneg hτ5 (by norm_num)).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast u 20, ← Real.rpow_mul hu0.le]
    norm_num
    gcongr
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (3 : ℝ) / 4 ≤ 1)).trans_eq (Real.rpow_one 5)
  have hτh : τ' * h ≤ 5 * u ^ 19 := by
    calc _ ≤ 5 * u ^ 20 * S := by nlinarith
      _ = 5 * u ^ 19 := by grind
  calc _ ≤ 4 * S * S * (u ^ 6 / 4) := by
        gcongr
        rw [entropyMismatchRadius, Real.sqrt_le_left (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 3) (pow_pos hu0 12).le, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 7) (pow_pos hu0 12).le]
    _ = u ^ 4 := by grind

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Coordinatewise mismatch of jointly uniform residues gives a digit box distance bound in terms of profile height, family size, and entropy. -/
theorem ShuktaAnalyticData.dist_digit_box_le_of_mismatch_prob (w : ShuktaAnalyticData) (P : Nat.Primes) {n : ℕ} {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsBoundedDecreasingDigitProfile n (a α))
    {ϱ : ℝ} (hShiftNonneg : ∀ α m μ, (a α m μ : ℝ) ≤ ϱ) {E E' : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o α => E α o)
    (hPointwiseCompatibility : IsLocallyUniform fun o α => E' α o) {τ' : ℝ} (hMismatchToleranceNonneg : 0 ≤ τ') (hτ₁ : τ' ≤ 1) (hτ : ∀ α, uniformEventProb (fun o => E α o ≠ E' α o) ≤ τ') :
    dist (w.assembleDigitBox P n a E) (w.assembleDigitBox P n a E') ≤ 4 * ϱ * Fintype.card σ * entropyMismatchRadius τ' (n * Real.log P) := by
  have hu := (locally_uniform_pi_iff.1 hE).1
  have hu' := (locally_uniform_pi_iff.1 hPointwiseCompatibility).1
  refine (dist_finset_box_fold_le_sum _ _ _).trans ((Finset.sum_le_card_nsmul _ _ (4 * ϱ * entropyMismatchRadius τ' (n * Real.log P))
    fun α _ => ?_).trans_eq (by grind))
  have hLiftNonneg := le_trans (a α 0 0).2 (hShiftNonneg α 0 0)
  have hIndexPos : 0 ≤ entropyMismatchRadius τ' (n * Real.log P) := Real.sqrt_nonneg _
  unfold ShuktaAnalyticData.specialFiberDigitFiltration
  split_ifs with h7
  · rw [(Core.isometry_core_filtration_map _).dist_eq]
    have hm := Cone.dist_assemble_le_sqrt_diff_entropy (S := w.sys P h7) (ha α) (ϱ := ϱ.toNNReal)
      (fun μ _ => (Real.le_toNNReal_iff_coe_le hLiftNonneg).2 (hShiftNonneg α 0 μ)) (hu α) (hu' α)
    rw [Real.coe_toNNReal _ hLiftNonneg] at hm
    refine hm.trans ?_
    gcongr
    have hloc : Loc fun o => E α o - E' α o :=
      ((hu α).1.commonRefinement (hu' α).1).comp fun x => x.1 - x.2
    have hF := entropy_le_of_prob_ne_constant hloc 0
    rw [(DigitProbabilityLemmas.fin_prob_congr fun o => sub_ne_zero), ZMod.card, Nat.cast_pow, Real.log_pow] at hF
    exact Real.sqrt_le_sqrt (hF.trans (entropy_budget_le (hτ α) (mul_nonneg n.cast_nonneg (Real.log_natCast_nonneg _))))
  · rw [dist_self]
    positivity

end Family

/-- The distance between two local partition filtrations is bounded by their mismatch probability and a common bound on the number of labels. -/
theorem dist_partition_le_of_mismatch_prob {K : Type} [Field K] (W : FilteredSubspaceSystem K) {Γ : Type} {Z Z' : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z)
    (hZ' : Loc Z') {N : ℕ} (hN : (Set.range Z).ncard ≤ N) (hN' : (Set.range Z').ncard ≤ N) {τ' : ℝ} (hMismatchToleranceNonneg : 0 ≤ τ')
    (hτ₁ : τ' ≤ 1) (hτ : uniformEventProb (fun o => Z o ≠ Z' o) ≤ τ') :
    dist (kernelPartitionFiltration W Z) (kernelPartitionFiltration W Z') ≤ 2 * entropyMismatchRadius τ' (Real.log N) := by
  have hq : ∀ {A B : DigitSampleSpace → Γ}, Loc A → Loc B → (Set.range A).ncard ≤ N → uniformEventProb (fun o => A o ≠ B o) ≤ τ' →
      H (commonRefinement A B) - H B ≤ 3 * τ' ^ ((3 : ℝ) / 4) + τ' * Real.log N :=
    fun hA hB hN hAB => (joint_sub_entropy_le_error_bound hA hB hN).trans (entropy_budget_le hAB (Real.log_natCast_nonneg N))
  refine (dist_partition_le_joint_entropy integerNodeProjectiveConv hZ').trans ?_
  rw [entropyMismatchRadius, two_mul]
  exact add_le_add (Real.sqrt_le_sqrt (hq integerNodeProjectiveConv hZ' hN hτ))
    (Real.sqrt_le_sqrt ((le_antisymm (entropy_le_of_fiber_imp (integerNodeProjectiveConv.commonRefinement hZ') fun _ _ h => congrArg Prod.swap h)
      (entropy_le_of_fiber_imp (hZ'.commonRefinement integerNodeProjectiveConv) fun _ _ h => congrArg Prod.swap h)) ▸ hq hZ' integerNodeProjectiveConv hN' ((DigitProbabilityLemmas.fin_prob_congr fun o => ne_comm).trans_le hτ)))

end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.DigitProfileIntegration
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis ShiftDigitProfiles Cone ShiftProfilePairing

variable {p : ℕ} [Fact p.Prime] {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

omit [Fact p.Prime] in
theorem projective_grid_center_pos (hw : HasExplicitDigitIntervalCriteria) {μ : ℝ} (hμ : μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval p) : 0 < μ := one_pos.trans hμ.1


/-- Requires a nonnegative real-valued weight to be measurable and uniformly bounded. -/
def IsBoundedMeasurableWeight (γ : ℝ → ℝ≥0) : Prop := Measurable γ ∧ ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B

omit [Fact p.Prime] in
theorem IsBoundedMeasurableWeight.bounded_measurable_real_restrict {γ : ℝ → ℝ≥0} (h : IsBoundedMeasurableWeight γ) : IsBoundedMeasurableReal (fun μ => (restrictToDigitInterval p γ μ : ℝ)) :=
  bounded_measurable_restrict_digit h.1 fun μ _ => h.2.choose_spec μ

theorem IsBoundedMeasurableWeight.add {f g : ℝ → ℝ≥0} (hf : IsBoundedMeasurableWeight f) (hg : IsBoundedMeasurableWeight g) : IsBoundedMeasurableWeight (fun μ => f μ + g μ) :=
  ⟨hf.1.add hg.1, _, fun μ => add_le_add (hf.2.choose_spec μ) (hg.2.choose_spec μ)⟩

theorem IsBoundedMeasurableWeight.subtractProfiles {f g : ℝ → ℝ≥0} (hf : IsBoundedMeasurableWeight f) (hg : IsBoundedMeasurableWeight g) : IsBoundedMeasurableWeight (fun μ => f μ - g μ) :=
  ⟨hf.1.sub hg.1, _, fun μ => tsub_le_self.trans (hf.2.choose_spec μ)⟩

theorem IsBoundedMeasurableWeight.const_mul_of_profile_bound {f : ℝ → ℝ≥0} (hf : IsBoundedMeasurableWeight f) (c : ℝ≥0) : IsBoundedMeasurableWeight (fun μ => c * f μ) := by
  obtain ⟨hf, B, hB⟩ := hf
  exact ⟨measurable_const.mul hf, c * B, fun μ => by bound⟩

theorem IsBoundedMeasurableWeight.prefixAggregate {m : ℕ} {a : ℕ → ℝ → ℝ≥0} (h : IsBoundedDecreasingDigitProfile m a) (i : ℕ) : IsBoundedMeasurableWeight (a i) :=
  ⟨h.1 i, h.2.1.choose, fun μ => h.2.1.choose_spec i μ⟩

theorem IsBoundedMeasurableWeight.asymptoticSlope (t : ℝ) : IsBoundedMeasurableWeight (fun μ => (min μ t).toNNReal) :=
  ⟨(measurable_id.min measurable_const).real_toNNReal, t.toNNReal, fun _ =>
    Real.toNNReal_le_toNNReal (min_le_right _ _)⟩

omit [Fact p.Prime] in
theorem bounded_measurable_restrict_positive_part (hw : HasExplicitDigitIntervalCriteria) : IsBoundedMeasurableReal (fun μ => (restrictToDigitInterval p (fun μ => μ.toNNReal) μ : ℝ)) :=
  bounded_measurable_restrict_digit measurable_id.real_toNNReal (B := (p : ℝ).toNNReal) fun _ hμ =>
    Real.toNNReal_le_toNNReal (hμ.2.le)

theorem cutoff_le_total_depth (h : HasShiftProfileConditions t lam e S k i₀ n om) : i₀ ≤ n := by
  have h1 := h.depth_ge_cutoff_add_error_margin
  have h2 : 0 < 1 / (2 * e) := by have := h.entropy_drop_pos
                                  positivity
  exact_mod_cast (by linarith : (i₀ : ℝ) ≤ n)


theorem long_scale_pos (h : HasShiftProfileConditions t lam e S k i₀ n om) : 0 < lam := by
  rw [h.long_scale_eq_count_mul_short]
  exact mul_pos (Nat.cast_pos.2 h.k_pos) h.interval_scale_pos

theorem short_scale_mul_ratio_eq_min (h : HasShiftProfileConditions t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) :
    t * ShiftDigitProfiles.shortScaleRatio t μ = min μ t := by
  have ht := h.interval_scale_pos
  unfold ShiftDigitProfiles.shortScaleRatio cappedScaleRatio
  rw [max_eq_left hμ.le, mul_min_of_nonneg _ _ ht.le, mul_one, mul_div_cancel₀ _ ht.ne', min_comm]

theorem long_scale_mul_ratio_eq (h : HasShiftProfileConditions t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) :
    lam * ShiftDigitProfiles.longScaleRatio lam μ = μ := by
  unfold ShiftDigitProfiles.longScaleRatio positiveScaleRatio
  rw [max_eq_left hμ.le, mul_div_cancel₀ _ (long_scale_pos h).ne']


end ShuktaAnalysis.DigitProfileIntegration
end
end
end

section
@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.ShiftProfilePairing
open Shukta.DigitFiltrationSynthesis ShiftDigitProfiles Cone DigitProfileIntegration

/-- Adds one to each weight below the depth, scales by the given nonnegative factor, and sets later weights to zero. -/
def scaledAugmentedProfile (t : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => if i < n then t.toNNReal * (om i μ + 1) else 0

/-- Multiplies every digit weight by the nonnegative part of the supplied scale. -/
def scaledDigitProfile (t : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun i μ => t.toNNReal * om i μ

/-- Increases the digit weights below the depth by one and sets the remaining weights to zero. -/
def augmentedDigitProfile (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 := fun i μ => if i < n then om i μ + 1 else 0

/-- Truncates the upper raw profile at the digit depth. -/
def truncatedUpperRawProfile (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => if i < n then upperRawDigitProfile t lam e om n i μ else 0

def asymptoticSlope (t : ℝ) : ℝ → ℝ≥0 := fun μ => (min μ t).toNNReal

/-- Takes the nonnegative real part of its real input. -/
def positivePartWeight : ℝ → ℝ≥0 := fun μ => μ.toNNReal

/-- Applies the backward clipped profile average using the increment determined by the two scales. -/
def backwardShiftDigitAverage (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := ShuktaAnalysis.backwardAverageProfile (adjacentProfileIncrement t lam) e om

/-- Applies the forward clipped average to the digit profile. -/
def forwardShiftDigitAverage (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := ShuktaAnalysis.forwardAverageProfile e om

/-- Takes the nonnegative difference between the upper and lower shift digit profiles. -/
def shiftProfileGap (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => pS t lam e om n i μ - lowerShiftDigitProfile t lam e om n i μ

/-- Scales the shift gap plus the difference of the backward and forward averages. -/
def scaledEnvelopeGap (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => lam.toNNReal * (shiftProfileGap t lam e om n i μ + backwardShiftDigitAverage t lam e om i μ - forwardShiftDigitAverage e om i μ)

/-- Pairs the sum of two profiles with the lower shift and adds the pairing of the second profile with the shift gap. -/
def shiftWeightedProfilePairing (p : ℕ) [Fact p.Prime] (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  limitTowerPairing p n (fun i μ => a i μ + c i μ) (lowerShiftDigitProfile t lam e om n) +
    ∑ i ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (c i)) (ShuktaAnalysis.restrictToDigitInterval p (shiftProfileGap t lam e om n i))

variable {p : ℕ} [Fact p.Prime] {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

private lemma coe_shift_gap_eq_defect (h : HasShiftProfileConditions t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (shiftProfileGap t lam e om n i μ : ℝ) = ShiftedProfileRecurrence.matrixDefectLogSum e (ShiftDigitProfiles.shortScaleRatio t μ) (ShiftDigitProfiles.longScaleRatio lam μ) (ShiftDigitProfiles.realProfileSlice om μ) i := by
  obtain ⟨hp, hq, -⟩ := coe_shift_digit_profiles_eq_pointwise h hμ i
  rw [shiftProfileGap, NNReal.coe_sub_def, hp, hq, ShiftedProfileRecurrence.p, add_sub_cancel_left]
  exact max_eq_left (sub_nonneg.mpr (ShiftedProfileRecurrence.local_scale_factor_le_shift_budget i))

/-- The scaled, augmented, and truncated upper profiles satisfy the common bounded decreasing profile condition. -/
theorem scaled_and_augmented_profiles_bounded (h : HasShiftProfileConditions t lam e S k i₀ n om) :
    IsBoundedDecreasingDigitProfile n (scaledAugmentedProfile t om n) ∧ IsBoundedDecreasingDigitProfile n (scaledDigitProfile t om) ∧ IsBoundedDecreasingDigitProfile n (augmentedDigitProfile om n) ∧ IsBoundedDecreasingDigitProfile n (truncatedUpperRawProfile t lam e om n) := by
  obtain ⟨hm, ⟨_, hB⟩, ha, -⟩ := h.prefixAggregate
  have trim {f : ℕ → ℝ → ℝ≥0} (hf : ∀ i, Measurable (f i)) {C : ℝ≥0}
      (hb : ∀ i μ, f i μ ≤ C) (hd : ∀ i μ, f (i + 1) μ ≤ f i μ) :
      IsBoundedDecreasingDigitProfile n (fun i μ => if i < n then f i μ else 0) := by
    refine ⟨fun i => (hf i).ite (.const _) measurable_const,
      ⟨C, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => funext fun μ => ite_eq_right hi.not_gt⟩ <;>
      grind only [zero_le]
  have hA :=
    trim (fun i => (hm i).add measurable_const) (fun i μ => add_le_add_left (hB i μ) 1)
      (fun i μ => add_le_add_left (ha i μ) 1)
  obtain ⟨-, -, -, hf, ⟨_, hC⟩, hF, -⟩ := interlaced_digit_profiles_bounded h
  refine ⟨?_, bounded_decreasing_profile_smul
    (DigitAssemblyMidpoints.bounded_decreasing_profile_mono_depth h.prefixAggregate (cutoff_le_total_depth h)) _, hA, trim hf hC hF⟩
  convert bounded_decreasing_profile_smul hA t.toNNReal using 1
  aesop

local macro "bm_disch" : tactic => `(tactic| (
  try delta asymptoticSlope positivePartWeight backwardShiftDigitAverage forwardShiftDigitAverage shiftProfileGap scaledEnvelopeGap
  repeat' first
    | assumption
    | exact bounded_measurable_restrict_positive_part ‹_›
    | apply IsBoundedMeasurableReal.joinVal
    | apply IsBoundedMeasurableReal.add
    | apply IsBoundedMeasurableReal.subtractProfiles
    | apply IsBoundedMeasurableReal.const_mul_of_profile_bound
    | apply IsBoundedMeasurableReal.mul
    | intro i
    | apply IsBoundedMeasurableWeight.bounded_measurable_real_restrict
    | apply IsBoundedMeasurableWeight.asymptoticSlope
    | apply IsBoundedMeasurableWeight.add
    | apply IsBoundedMeasurableWeight.subtractProfiles
    | apply IsBoundedMeasurableWeight.const_mul_of_profile_bound
    | apply IsBoundedMeasurableWeight.prefixAggregate))

theorem eventually_le_rank_bound (hw : HasExplicitDigitIntervalCriteria) (h : HasShiftProfileConditions t lam e S k i₀ n om) :
    (k : ℝ) * (limitTowerPairing p n (fun i μ => scaledAugmentedProfile t om n i μ + scaledDigitProfile t om i μ) (forwardShiftDigitAverage e om) +
        ∑ i ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (fun μ => scaledDigitProfile t om i μ + asymptoticSlope t μ))
          (ShuktaAnalysis.restrictToDigitInterval p (fun μ => backwardShiftDigitAverage t lam e om i μ - forwardShiftDigitAverage e om i μ))) -
      ∑ i ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (fun μ => backwardShiftDigitAverage t lam e om i μ - forwardShiftDigitAverage e om i μ)) (ShuktaAnalysis.restrictToDigitInterval p positivePartWeight) -
      lam * ShiftedProfileRecurrence.halfPlusError e * (totalValuation p n (backwardShiftDigitAverage t lam e om) + totalValuation p n (forwardShiftDigitAverage e om)) =
    lam * (limitTowerPairing p n (backwardShiftDigitAverage t lam e om) (backwardShiftDigitAverage t lam e om) + limitTowerPairing p n (forwardShiftDigitAverage e om) (forwardShiftDigitAverage e om)) :=
  open IsBoundedMeasurableWeight Finset ShiftedProfileRecurrence in by
    obtain ⟨hA, hC, -, -⟩ := scaled_and_augmented_profiles_bounded h
    obtain ⟨hbx, hby⟩ := shift_averages_bounded_decreasing h
    simp (disch := bm_disch) only
      [limitTowerPairing, totalValuation, digitWeightMass, digitWeightPairing, sum_integral_eq_digit_integral_sum,
        ShiftProfilePairing.integrable_mul_of_flat_rep, integral_add_eq_integral_digit_add, integral_sub_eq_integral_digit_sub]
    congr 1 with μ
    simp only [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    by_cases hμ : μ ∈ openDigitInterval p
    · have h0 := projective_grid_center_pos hw hμ
      have H := pointwise_shift_conditions_of_profile h h0
      have hs := sum_shift_average_pairings_eq_squares H
      rw [← sub_eq_zero, ← sum_sub_distrib] at hs ⊢
      rw [← mul_zero lam, ← hs, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.1 hi
      have hle := (forward_shift_average_interlaces H i).1
      have hav := coe_shift_averages_eq_pointwise t lam e om i μ
      simp [restrictToDigitInterval, hμ, realProfileSlice, scaledAugmentedProfile, scaledDigitProfile,
        asymptoticSlope, positivePartWeight, hi', NNReal.coe_sub_def, max_eq_left (sub_nonneg.mpr hle),
        h0.le, h.interval_scale_pos.le, backwardShiftDigitAverage, forwardShiftDigitAverage, hav.1, hav.2,
        (Real.coe_toNNReal μ h0.le).trans (long_scale_mul_ratio_eq h h0).symm]
      rw [← short_scale_mul_ratio_eq_min h h0, h.long_scale_eq_count_mul_short]
      ring
    · simp [restrictToDigitInterval, hμ]

theorem upperRayWithBot (hw : HasExplicitDigitIntervalCriteria) (h : HasShiftProfileConditions t lam e S k i₀ n om) :
    shiftWeightedProfilePairing p t lam e om n (truncatedUpperRawProfile t lam e om n) (lowerRawDigitProfile t lam e om n) - shiftWeightedProfilePairing p t lam e om n (augmentedDigitProfile om n) om =
      limitTowerPairing p n (pS t lam e om n) (pS t lam e om n) + limitTowerPairing p n (lowerShiftDigitProfile t lam e om n) (lowerShiftDigitProfile t lam e om n) ∧
    limitTowerPairing p n (pS t lam e om n) (pS t lam e om n) = submoduleDimensionGap p n (lowerRawDigitProfile t lam e om n) om ∧
    limitTowerPairing p n (lowerShiftDigitProfile t lam e om n) (lowerShiftDigitProfile t lam e om n) = submoduleDimensionGap p n (truncatedUpperRawProfile t lam e om n) (augmentedDigitProfile om n) :=
  open IsBoundedMeasurableWeight Finset ShiftedProfileRecurrence in by
    obtain ⟨hp, hq, -, -⟩ := shift_envelopes_bounded_decreasing h
    obtain ⟨-, -, hc, -⟩ := interlaced_digit_profiles_bounded h
    obtain ⟨-, -, hO, hA⟩ := scaled_and_augmented_profiles_bounded h
    have ho := h.prefixAggregate
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [shiftWeightedProfilePairing, limitTowerPairing, submoduleDimensionGap,
        ← sum_add_distrib, ← sum_sub_distrib] <;>
      refine sum_congr rfl fun i hi => ?_ <;>
      simp (disch := bm_disch) only
        [digitWeightPairing, digitWeightDistSq, integral_add_eq_integral_digit_add, integral_sub_eq_integral_digit_sub] <;>
      congr 1 with μ <;>
      by_cases hμ : μ ∈ openDigitInterval p <;>
      simp [restrictToDigitInterval, hμ]
    all_goals
      have h0 := projective_grid_center_pos hw hμ
      have hi' := mem_range.1 hi
      obtain ⟨hp, hq, hx, ha⟩ := coe_shift_digit_profiles_eq_pointwise h h0 i
      simp only [truncatedUpperRawProfile, augmentedDigitProfile, ite_eq_left hi', NNReal.coe_add, NNReal.coe_one,
        hp, hq, (hx hi').2.2.2.2, ha hi'.le, coe_shift_gap_eq_defect h i h0,
        a', c', ShiftedProfileRecurrence.p, realProfileSlice]
      ring

/-- The shift gap pairs equally with the capped linear weight and the full linear weight. -/
theorem pairing_capped_weight_gap_eq_linear (hw : HasExplicitDigitIntervalCriteria) (h : HasShiftProfileConditions t lam e S k i₀ n om) :
    ∑ i ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (asymptoticSlope t)) (ShuktaAnalysis.restrictToDigitInterval p (shiftProfileGap t lam e om n i)) =
      ∑ i ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (shiftProfileGap t lam e om n i)) (ShuktaAnalysis.restrictToDigitInterval p positivePartWeight) := by
  unfold digitWeightPairing
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1 with μ
  by_cases hμ : μ ∈ openDigitInterval p <;> simp [restrictToDigitInterval, hμ]
  have h0 := projective_grid_center_pos hw hμ
  simp [asymptoticSlope, positivePartWeight, h.interval_scale_pos.le]
  rw [coe_shift_gap_eq_defect h i h0, mul_comm, mul_eq_mul_left_iff]
  by_cases hlt : t < μ
  · have hD := (NNReal.coe_nonneg _).trans (coe_shift_gap_eq_defect h i h0).le
    have hd := ShiftedProfileRecurrence.matrix_defect_le_complement (pointwise_shift_conditions_of_profile h h0) i
    have ht := h.interval_scale_pos
    have hs := short_scale_mul_ratio_eq_min h h0
    rw [min_eq_right hlt.le] at hs
    right
    nlinarith
  simp_all

/-- The envelope pairing with the lower shift and gap equals the sum of the two shifted pairings after the linear correction. -/
theorem envelope_pairing_eq_shift_pairing (hw : HasExplicitDigitIntervalCriteria) (h : HasShiftProfileConditions t lam e S k i₀ n om) :
    (k : ℝ) * t * (limitTowerPairing p n (fun i μ => upperEnvelopeDigitProfile t lam e om n i μ + lowerEnvelopeDigitProfile t lam e om n i μ) (lowerShiftDigitProfile t lam e om n) +
        ∑ i ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (upperEnvelopeDigitProfile t lam e om n i)) (ShuktaAnalysis.restrictToDigitInterval p (shiftProfileGap t lam e om n i))) -
      ∑ i ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (shiftProfileGap t lam e om n i)) (ShuktaAnalysis.restrictToDigitInterval p positivePartWeight) =
    lam * (limitTowerPairing p n (fun i μ => pS t lam e om n i μ + backwardShiftDigitAverage t lam e om i μ) (pS t lam e om n) +
      limitTowerPairing p n (fun i μ => lowerShiftDigitProfile t lam e om n i μ + forwardShiftDigitAverage e om i μ) (lowerShiftDigitProfile t lam e om n)) :=
  open IsBoundedMeasurableWeight ShiftedProfileRecurrence Finset in by
    obtain ⟨hp, hq, hx, hy⟩ := shift_envelopes_bounded_decreasing h
    obtain ⟨hbx, hby⟩ := shift_averages_bounded_decreasing h
    simp only [limitTowerPairing, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    simp (disch := bm_disch) only
      [digitWeightPairing, ShiftProfilePairing.integrable_mul_of_flat_rep, integral_add_eq_integral_digit_add, integral_sub_eq_integral_digit_sub]
    congr 1 with μ
    by_cases hμ : μ ∈ openDigitInterval p <;> simp [restrictToDigitInterval, hμ]
    have h0 := projective_grid_center_pos hw hμ
    obtain ⟨hp', hq', hxy, -⟩ := coe_shift_digit_profiles_eq_pointwise h h0 i
    obtain ⟨hUpper, hLower, -⟩ := hxy (mem_range.1 hi)
    have hτ := (NNReal.coe_nonneg _).trans (coe_shift_gap_eq_defect h i h0).le
    have hav := coe_shift_averages_eq_pointwise t lam e om i μ
    simp [hUpper, hLower, hq', hp', coe_shift_gap_eq_defect h i h0, positivePartWeight, (Real.coe_toNNReal μ h0.le).trans (long_scale_mul_ratio_eq h h0).symm, backwardShiftDigitAverage, forwardShiftDigitAverage, hav.1, hav.2]
    rw [← h.long_scale_eq_count_mul_short]
    unfold upperShiftEnvelope lowerShiftEnvelope ShiftedProfileRecurrence.p
    rcases hτ.eq_or_lt with hz | hz
    · grind
    · rw [(local_factor_eq_ratio_of_defect_pos (pointwise_shift_conditions_of_profile h h0) i (mem_range.1 hi) hz).1]
      ring

/-- The squared pairings of the scaled envelope sum and gap recover the sum of the two shifted profile energies. -/
theorem profile_pairing_sum_sq_identity (hw : HasExplicitDigitIntervalCriteria) (h : HasShiftProfileConditions t lam e S k i₀ n om) :
    limitTowerPairing p n (fun i μ => lam.toNNReal * (upperEnvelopeDigitProfile t lam e om n i μ + lowerEnvelopeDigitProfile t lam e om n i μ))
        (fun i μ => lam.toNNReal * (upperEnvelopeDigitProfile t lam e om n i μ + lowerEnvelopeDigitProfile t lam e om n i μ)) / 2 +
      limitTowerPairing p n (scaledEnvelopeGap t lam e om n) (scaledEnvelopeGap t lam e om n) / 2 =
    lam ^ 2 * (limitTowerPairing p n (fun i μ => pS t lam e om n i μ + backwardShiftDigitAverage t lam e om i μ)
        (fun i μ => pS t lam e om n i μ + backwardShiftDigitAverage t lam e om i μ) +
      limitTowerPairing p n (fun i μ => lowerShiftDigitProfile t lam e om n i μ + forwardShiftDigitAverage e om i μ) (fun i μ => lowerShiftDigitProfile t lam e om n i μ + forwardShiftDigitAverage e om i μ)) :=
  open IsBoundedMeasurableWeight ShiftedProfileRecurrence Finset in by
    obtain ⟨hp, hq, hx, hy⟩ := shift_envelopes_bounded_decreasing h
    obtain ⟨hbx, hby⟩ := shift_averages_bounded_decreasing h
    simp only [limitTowerPairing, div_eq_inv_mul, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    simp (disch := bm_disch) only
      [digitWeightPairing, ShiftProfilePairing.integrable_mul_of_flat_rep, integral_add_eq_integral_digit_add]
    congr 1 with μ
    by_cases hμ : μ ∈ openDigitInterval p
    · have h0 := projective_grid_center_pos hw hμ
      obtain ⟨hp', hq', hxy, -⟩ := coe_shift_digit_profiles_eq_pointwise h h0 i
      obtain ⟨hUpper, hLower, -⟩ := hxy (mem_range.1 hi)
      have hav := coe_shift_averages_eq_pointwise t lam e om i μ
      have hle := (forward_shift_average_interlaces (pointwise_shift_conditions_of_profile h h0) i).1
      simp [restrictToDigitInterval, Set.indicator_of_mem hμ, scaledEnvelopeGap, NNReal.coe_mul, NNReal.coe_sub_def, hUpper, hLower, hq', hp', backwardShiftDigitAverage, forwardShiftDigitAverage, hav.1, hav.2, Real.coe_toNNReal _ (long_scale_pos h).le]
      rw [max_eq_left, coe_shift_gap_eq_defect h i h0, upperShiftEnvelope, lowerShiftEnvelope, ShiftedProfileRecurrence.p]
      · ring
      linarith
    · simp [restrictToDigitInterval, hμ]

end ShuktaAnalysis.ShiftProfilePairing
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.DigitProfilePairing
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space ShuktaAnalysis.Cone ShuktaAnalysis.Cone.Order

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0}


theorem sum_range_tail_sub_telescope {f : ℕ → ℝ} (k N : ℕ) :
    ∑ j ∈ Finset.range N, (if k ≤ j then f j - f (j + 1) else 0) = f k - f (max k N) := by
  have h : ∀ j, (if k ≤ j then f j - f (j + 1) else 0) = f (max k j) - f (max k (j + 1)) := by
    grind
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_range_sub' (fun j => f (max k j)) N]
  simp

/-- The overlaps of intervals from two decreasing sequences ending at zero sum to the minimum of the corresponding tail heights. -/
theorem sum_interval_overlap_tails_eq_min {u v : ℕ → ℝ≥0} (hu : Antitone u) (hv : Antitone v) {N : ℕ}
    (hu0 : u N = 0) (hv0 : v N = 0) (k k' : ℕ) :
    ∑ j ∈ Finset.range N, ∑ j' ∈ Finset.range N,
      (if k ≤ j ∧ k' ≤ j' then Order.IntervalOverlap.intervalOverlapLength (u (j + 1)) (u j) (v (j' + 1)) (v j') else 0) =
      min (u k) (v k') := open Finset in by
  have inner : ∀ j, ((∑ j' ∈ range N,
      (if k ≤ j ∧ k' ≤ j' then Order.IntervalOverlap.intervalOverlapLength (u (j + 1)) (u j) (v (j' + 1)) (v j') else 0) : ℝ≥0) : ℝ) =
      if k ≤ j then ((min (u j) (v k') : ℝ≥0) : ℝ) - ((min (u (j + 1)) (v k') : ℝ≥0) : ℝ) else 0 := by
    intro j
    rw [NNReal.coe_sum]
    split_ifs with hj
    · have h : ∀ j', (((if k ≤ j ∧ k' ≤ j' then Order.IntervalOverlap.intervalOverlapLength (u (j + 1)) (u j) (v (j' + 1)) (v j')
            else 0 : ℝ≥0)) : ℝ) =
          if k' ≤ j' then ((min (u j) (v j') - u (j + 1) : ℝ≥0) : ℝ) -
            ((min (u j) (v (j' + 1)) - u (j + 1) : ℝ≥0) : ℝ) else 0 := fun j' => by
        by_cases hj' : k' ≤ j' <;> simp [hj, hj', Order.IntervalOverlap.coe_overlap_eq_sub_min_sub (hv (Nat.le_succ j'))]
      rw [sum_congr rfl fun j' _ => h j', sum_range_tail_sub_telescope, le_zero_iff.1 ((hv (le_max_right k' N)).trans hv0.le)]
      have h1 := NNReal.coe_le_coe.2 (hu (Nat.le_succ j))
      simp [NNReal.coe_sub_def, NNReal.coe_zero]
      grind
    · exact sum_eq_zero fun j' _ => by simp_all
  apply NNReal.coe_injective
  rw [NNReal.coe_sum, sum_congr rfl fun j _ => inner j, sum_range_tail_sub_telescope, le_zero_iff.1 ((hu (le_max_right k N)).trans hu0.le)]
  simp

/-- Taking a tail in each index of the overlap array gives the minimum of the two corresponding restricted profile heights. -/
theorem profile_overlap_tail_sum_eq_min (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (k k' : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if k ≤ j ∧ k' ≤ j' then digitProfileOverlap p a c j j' μ else 0) =
      min (paddedDigitProfile p a c k μ) (paddedDigitProfile p c a k' μ) :=
  sum_interval_overlap_tails_eq_min (antitone_padded_digit_profile ha μ) (antitone_padded_digit_profile hc μ) (padded_profile_at_depth_succ ha μ) (padded_profile_at_depth_succ hc μ) k k'

/-- The joint tail sum of the profile overlap weights equals the minimum of the two restricted weights at the given digit. -/
theorem profile_overlap_joint_tail_eq_min (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (i : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j ∧ i < j' then digitProfileOverlap p a c j j' μ else 0) = min (ShuktaAnalysis.restrictToDigitInterval p (a i) μ) (ShuktaAnalysis.restrictToDigitInterval p (c i) μ) := by
  simpa [paddedDigitProfile] using profile_overlap_tail_sum_eq_min (p := p) ha hc (i + 1) (i + 1) μ

/-- The left tail of the overlap array sums to the corresponding digit weight of the first profile. -/
theorem profile_overlap_sum_left_tail (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (i : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j then digitProfileOverlap p a c j j' μ else 0) = ShuktaAnalysis.restrictToDigitInterval p (a i) μ := by
  simpa [paddedDigitProfile] using (profile_overlap_tail_sum_eq_min (p := p) ha hc (i + 1) 0 μ).trans
    (min_eq_left ((antitone_padded_digit_profile ha μ (Nat.zero_le _)).trans (padded_digit_profile_zero_comm μ).le))

/-- The right tail of the overlap array sums to the corresponding digit weight of the second profile. -/
theorem profile_overlap_sum_right_tail (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (i : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j' then digitProfileOverlap p a c j j' μ else 0) = ShuktaAnalysis.restrictToDigitInterval p (c i) μ := by
  simpa [paddedDigitProfile] using (profile_overlap_tail_sum_eq_min (p := p) ha hc 0 (i + 1) μ).trans
    (min_eq_right ((antitone_padded_digit_profile hc μ (Nat.zero_le _)).trans (padded_digit_profile_zero_comm μ).ge))




theorem digit_weight_pairing_nonneg (γ γ' : ℝ → ℝ≥0) : 0 ≤ digitWeightPairing p γ γ' :=
  integral_nonneg fun μ => by positivity
theorem restrict_digit_eq_of_zero_outside {γ : ℝ → ℝ≥0} (h : ∀ μ ∉ openDigitInterval p, γ μ = 0) : restrictToDigitInterval p γ = γ :=
  Set.indicator_eq_self.2 fun μ hμ => by_contra fun h' => hμ (h μ h')

theorem digit_weight_restrict_of_bounded {f : ℝ → ℝ≥0} (hf : Measurable f) (B : ℝ≥0) (hB : ∀ μ, f μ ≤ B) :
    IsSupportedDigitWeight p (ShuktaAnalysis.restrictToDigitInterval p f) := Cone.is_small_bias_restrict_of_bounded hf ⟨B, hB⟩

theorem digit_weight_restrict_profile (ha : IsBoundedDecreasingDigitProfile n a) (i : ℕ) : IsSupportedDigitWeight p (ShuktaAnalysis.restrictToDigitInterval p (a i)) := is_small_bias_of_profile_slice ha i

theorem digit_weight_restrict_profile_sub (hb : IsBoundedDecreasingDigitProfile n b) (he : IsBoundedDecreasingDigitProfile n e) (i : ℕ) :
    IsSupportedDigitWeight p (ShuktaAnalysis.restrictToDigitInterval p (b i - e i)) := by
  obtain ⟨B, hB⟩ := hb.2.1
  exact digit_weight_restrict_of_bounded ((hb.1 i).sub (he.1 i)) B fun μ => tsub_le_self.trans (hB i μ)

theorem restrict_digit_interval_add (f g : ℝ → ℝ≥0) : ShuktaAnalysis.restrictToDigitInterval p (f + g) = ShuktaAnalysis.restrictToDigitInterval p f + ShuktaAnalysis.restrictToDigitInterval p g :=
  Set.indicator_add _ f g
theorem restrict_digit_add_tsub_of_le {f g : ℝ → ℝ≥0} (h : ∀ μ ∈ openDigitInterval p, g μ ≤ f μ) :
    ShuktaAnalysis.restrictToDigitInterval p f = ShuktaAnalysis.restrictToDigitInterval p g + ShuktaAnalysis.restrictToDigitInterval p (f - g) := by
  rw [← restrict_digit_interval_add]
  exact Set.indicator_congr fun μ hμ => (add_tsub_cancel_of_le (h μ hμ)).symm
theorem supported_digit_weight_pairing_add_right {δ γ γ' : ℝ → ℝ≥0} (hδ : IsSupportedDigitWeight p δ) (hγ : IsSupportedDigitWeight p γ) (hγ' : IsSupportedDigitWeight p γ') :
    digitWeightPairing p δ (γ + γ') = digitWeightPairing p δ γ + digitWeightPairing p δ γ' :=
  digit_weight_pairing_add_right hγ.1 hγ'.1 hδ.1

/-- Pairing a step profile with another profile sums the weight pairings over digits below the step cutoff. -/
theorem profile_pairing_step_left_eq_sum {γ : ℝ → ℝ≥0} (hγ : IsSupportedDigitWeight p γ) (k : ℕ) (f : ℕ → ℝ → ℝ≥0) :
    limitTowerPairing p n (buildLocalModel k γ) f = ∑ i ∈ Finset.range n, if i < k then digitWeightPairing p γ (restrictToDigitInterval p (f i)) else 0 := by
  simp [limitTowerPairing, buildLocalModel]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [restrict_digit_eq_of_zero_outside hγ.2]
  · simp [restrictToDigitInterval, digitWeightPairing]

theorem digit_weight_pairing_add_left {δ γ γ' : ℝ → ℝ≥0} (hδ : IsSupportedDigitWeight p δ) (hγ : IsSupportedDigitWeight p γ) (hγ' : IsSupportedDigitWeight p γ') :
    digitWeightPairing p (γ + γ') δ = digitWeightPairing p γ δ + digitWeightPairing p γ' δ := by
  rw [FlatWindowPairing.digit_weight_pairing_comm, supported_digit_weight_pairing_add_right hδ hγ hγ', FlatWindowPairing.digit_weight_pairing_comm, FlatWindowPairing.digit_weight_pairing_comm δ]

/-- Crossed pairings of two ordered profile pairs sum to at most their parallel pairings. -/
theorem profile_pairing_cross_le_parallel {x y : ℕ → ℝ → ℝ≥0} (hx : IsBoundedDecreasingDigitProfile n x) (hy : IsBoundedDecreasingDigitProfile n y) (hb : IsBoundedDecreasingDigitProfile n b)
    (he : IsBoundedDecreasingDigitProfile n e) (hyx : ∀ i, ∀ μ ∈ openDigitInterval p, y i μ ≤ x i μ) (hSecondProfileDominated : ∀ i, ∀ μ ∈ openDigitInterval p, e i μ ≤ b i μ) :
    limitTowerPairing p n x e + limitTowerPairing p n y b ≤ limitTowerPairing p n x b + limitTowerPairing p n y e := open Finset in by
  unfold limitTowerPairing
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [restrict_digit_add_tsub_of_le (hSecondProfileDominated i), supported_digit_weight_pairing_add_right (digit_weight_restrict_profile hx i) (digit_weight_restrict_profile he i) (digit_weight_restrict_profile_sub hb he i),
    supported_digit_weight_pairing_add_right (digit_weight_restrict_profile hy i) (digit_weight_restrict_profile he i) (digit_weight_restrict_profile_sub hb he i), restrict_digit_add_tsub_of_le (hyx i),
    digit_weight_pairing_add_left (digit_weight_restrict_profile_sub hb he i) (digit_weight_restrict_profile hy i) (digit_weight_restrict_profile_sub hx hy i)]
  linarith [digit_weight_pairing_nonneg (p := p) (restrictToDigitInterval p (x i - y i)) (restrictToDigitInterval p (b i - e i))]

/-- For ordered profiles, the crossed valuation sum equals the valuation against the lower profile plus a digitwise overlap correction. -/
theorem profile_pairing_swap_eq_add_overlap (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hb : IsBoundedDecreasingDigitProfile n b) (he : IsBoundedDecreasingDigitProfile n e)
    (hca : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ) (hSecondProfileDominated : ∀ i, ∀ μ ∈ openDigitInterval p, e i μ ≤ b i μ) :
    limitTowerPairing p n a e + limitTowerPairing p n c b =
      limitTowerPairing p n (a + c) e + ∑ m ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (a m ⊓ c m)) (ShuktaAnalysis.restrictToDigitInterval p (b m - e m)) := open Finset in by
  unfold limitTowerPairing
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [show restrictToDigitInterval p (a i ⊓ c i) = restrictToDigitInterval p (c i) from Set.indicator_congr fun μ hμ => inf_eq_right.2 (hca i μ hμ),
    Pi.add_apply, restrict_digit_interval_add, digit_weight_pairing_add_left (digit_weight_restrict_profile he i) (digit_weight_restrict_profile ha i) (digit_weight_restrict_profile hc i),
    restrict_digit_add_tsub_of_le (hSecondProfileDominated i), supported_digit_weight_pairing_add_right (digit_weight_restrict_profile hc i) (digit_weight_restrict_profile he i) (digit_weight_restrict_profile_sub hb he i)]
  ring

theorem digit_weight_ite_zero {γ : ℝ → ℝ≥0} (hγ : IsSupportedDigitWeight p γ) (P : Prop) [Decidable P] :
    IsSupportedDigitWeight p (fun μ => if P then γ μ else 0) := by
  split_ifs
  exacts [hγ, IsSupportedDigitWeight.inducedConstruction]

theorem digit_weight_pairing_ite_zero_right (δ γ : ℝ → ℝ≥0) (P : Prop) [Decidable P] :
    digitWeightPairing p (fun μ => if P then γ μ else 0) δ = if P then digitWeightPairing p γ δ else 0 := by
  split_ifs
  exacts [rfl, by simp [digitWeightPairing]]

theorem sum_sum_digit_weight_pairing_right {δ : ℝ → ℝ≥0} (hδ : IsSupportedDigitWeight p δ) (s t : Finset ℕ) (g : ℕ → ℕ → ℝ → ℝ≥0)
    (hg : ∀ j j', IsSupportedDigitWeight p (g j j')) :
    ∑ j ∈ s, ∑ j' ∈ t, digitWeightPairing p (g j j') δ = digitWeightPairing p (fun μ => ∑ j ∈ s, ∑ j' ∈ t, g j j' μ) δ := open Finset in by
  simp [FlatWindowPairing.digit_weight_pairing_comm _ δ]
  rw [← sum_product' (f := fun j j' => digitWeightPairing p δ (g j j')),
    ← FlatWindowPairing.digit_weight_pairing_finset_sum_right hδ (fun x _ => hg x.1 x.2)]
  congr 1
  funext μ
  rw [Finset.sum_apply, ← sum_product' (f := fun j j' => g j j' μ)]

/-- The left, right, and joint overlap tails evaluate the sum of valuations of the longer and shorter step profiles. -/
theorem overlap_valuation_eq_of_tail_formulas (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hb : IsBoundedDecreasingDigitProfile n b) (he : IsBoundedDecreasingDigitProfile n e)
    (hSecondProfileDominated : ∀ i, ∀ μ ∈ openDigitInterval p, e i μ ≤ b i μ)
    (hI1 : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j then digitProfileOverlap p a c j j' μ else 0) = ShuktaAnalysis.restrictToDigitInterval p (a i) μ)
    (hI2 : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j' then digitProfileOverlap p a c j j' μ else 0) = ShuktaAnalysis.restrictToDigitInterval p (c i) μ)
    (hJointTailEstimate : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j ∧ i < j' then digitProfileOverlap p a c j j' μ else 0) = min (ShuktaAnalysis.restrictToDigitInterval p (a i) μ) (ShuktaAnalysis.restrictToDigitInterval p (c i) μ)) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (limitTowerPairing p n (buildLocalModel (max j j') (digitProfileOverlap p a c j j')) e + limitTowerPairing p n (buildLocalModel (min j j') (digitProfileOverlap p a c j j')) b) =
      limitTowerPairing p n (a + c) e + ∑ m ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (a m ⊓ c m)) (ShuktaAnalysis.restrictToDigitInterval p (b m - e m)) := open Finset in by
  have hγ : ∀ j j', IsSupportedDigitWeight p (digitProfileOverlap p a c j j') := is_small_bias_profile_overlap ha hc
  have key : ∀ j j', limitTowerPairing p n (buildLocalModel (max j j') (digitProfileOverlap p a c j j')) e +
      limitTowerPairing p n (buildLocalModel (min j j') (digitProfileOverlap p a c j j')) b =
      ∑ i ∈ range n, (digitWeightPairing p (fun μ => if i < j then digitProfileOverlap p a c j j' μ else 0) (restrictToDigitInterval p (e i)) +
        digitWeightPairing p (fun μ => if i < j' then digitProfileOverlap p a c j j' μ else 0) (restrictToDigitInterval p (e i)) +
        digitWeightPairing p (fun μ => if i < j ∧ i < j' then digitProfileOverlap p a c j j' μ else 0) (restrictToDigitInterval p (b i - e i))) := by
    intro j j'
    rw [profile_pairing_step_left_eq_sum (hγ j j'), profile_pairing_step_left_eq_sum (hγ j j'), ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [digit_weight_pairing_ite_zero_right]
    rw [restrict_digit_add_tsub_of_le (hSecondProfileDominated i),
      supported_digit_weight_pairing_add_right (hγ j j') (digit_weight_restrict_profile he i) (digit_weight_restrict_profile_sub hb he i)]
    grind
  rw [sum_congr rfl fun j _ => sum_congr rfl fun j' _ => key j j', sum_congr rfl fun j _ => sum_comm, sum_comm]
  unfold limitTowerPairing
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_add_distrib]
  rw [sum_sum_digit_weight_pairing_right (digit_weight_restrict_profile he i) _ _ _ fun j j' => digit_weight_ite_zero (hγ j j') (i < j),
    sum_sum_digit_weight_pairing_right (digit_weight_restrict_profile he i) _ _ _ fun j j' => digit_weight_ite_zero (hγ j j') (i < j'),
    sum_sum_digit_weight_pairing_right (digit_weight_restrict_profile_sub hb he i) _ _ _ fun j j' => digit_weight_ite_zero (hγ j j') (i < j ∧ i < j'),
    funext (hI1 i), funext (hI2 i), Pi.add_apply, restrict_digit_interval_add,
    digit_weight_pairing_add_left (digit_weight_restrict_profile he i) (digit_weight_restrict_profile ha i) (digit_weight_restrict_profile hc i)]
  congr 2
  funext μ
  rw [hJointTailEstimate i μ]
  simp [restrict_digit_interval_apply]
  aesop


end ShuktaAnalysis.DigitProfilePairing
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.DigitProfileExtraction
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

theorem scaled_step_set_weight_apply (U : Set ℝ) (t : ℝ≥0) (j i : ℕ) (μ : ℝ) :
    (t • buildLocalModel j (restrictedIdentityWeight U)) i μ = if i < j then t * restrictedIdentityWeight U μ else 0 := by
  unfold buildLocalModel
  aesop

theorem measurable_scaled_step_set_weight {U : Set ℝ} (hU : MeasurableSet U) (t : ℝ≥0) (j i : ℕ) :
    Measurable ((t • buildLocalModel j (restrictedIdentityWeight U)) i) := by
  rw [funext (scaled_step_set_weight_apply U t j i)]
  split_ifs
  exacts [(measurable_real_toNNReal.indicator hU).const_mul t, measurable_const]
theorem bounded_decreasing_profile_sub_const {a f : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hf : ∀ i, Measurable (f i))
    (hUniformFamilyEstimate : ∀ i μ, a (i + 1) μ - f (i + 1) μ ≤ a i μ - f i μ) : IsBoundedDecreasingDigitProfile n (a - f) := by
  obtain ⟨hm, ⟨B, hB⟩, -, hz⟩ := ha
  refine ⟨fun i => (hm i).sub (hf i), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩, hUniformFamilyEstimate, fun i hi => ?_⟩
  simp_all

/-- A digit gap permits removal of scaled adjacent steps, with bounded decreasing remainders and quantitative control of their order. -/
theorem extract_step_from_profile_pair {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ} (hm : m < n)
    {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c)
    (hac : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {ω : ℝ≥0}
    (hω : ∀ μ ∈ U, a m μ - c m μ = ω * μ.toNNReal) :
    IsBoundedDecreasingDigitProfile n (a - min ω 1 • buildLocalModel (m + 1) (restrictedIdentityWeight U)) ∧ IsBoundedDecreasingDigitProfile n (c - min ω 1 • buildLocalModel m (restrictedIdentityWeight U)) ∧
      (∀ i, ∀ μ ∈ openDigitInterval p, (c - min ω 1 • buildLocalModel m (restrictedIdentityWeight U)) i μ ≤ (a - min ω 1 • buildLocalModel (m + 1) (restrictedIdentityWeight U)) i μ) ∧
      min ω 1 • buildLocalModel (m + 1) (restrictedIdentityWeight U) + (a - min ω 1 • buildLocalModel (m + 1) (restrictedIdentityWeight U)) = a ∧
      min ω 1 • buildLocalModel m (restrictedIdentityWeight U) + (c - min ω 1 • buildLocalModel m (restrictedIdentityWeight U)) = c := by
  set θ := min ω 1
  have hanti : ∀ μ {i j : ℕ}, i ≤ j → a j μ ≤ a i μ := fun μ i j h =>
    antitone_nat_of_succ_le (f := fun k => a k μ) (fun k => ha.2.2.1 k μ) h
  have hw : ∀ μ, μ ∉ U → restrictedIdentityWeight U μ = 0 := fun μ hμ => Set.indicator_of_notMem hμ _
  have hClippedCoefficientLe : θ ≤ ω := min_le_left _ _
  have key : ∀ μ ∈ U, c m μ + θ * restrictedIdentityWeight U μ ≤ a m μ := by
    intro μ hμ
    have hca := (hac m μ (hUI hμ)).1
    calc c m μ + θ * restrictedIdentityWeight U μ ≤ c m μ + (a m μ - c m μ) := add_le_add le_rfl (by
      rw [hω μ hμ, restrictedIdentityWeight, Set.indicator_of_mem hμ]
      nlinarith)
      _ = a m μ := add_tsub_cancel_of_le hca
  have h4 : ∀ i, ∀ μ ∈ U, i ≤ m → θ * restrictedIdentityWeight U μ ≤ a i μ := fun i μ hμ hi =>
    (le_add_self.trans (key μ hμ)).trans (hanti μ hi)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine bounded_decreasing_profile_sub_const ha (measurable_scaled_step_set_weight hU _ _) fun i μ => ?_
    rw [scaled_step_set_weight_apply, scaled_step_set_weight_apply]
    by_cases hμ : μ ∈ U
    · split_ifs with h1 h2 h2
      · bound
      · omega
      · obtain rfl : i = m := by omega
        simpa using le_tsub_of_add_le_right ((add_le_add (hac i μ (hUI hμ)).2 le_rfl).trans (key μ hμ))
      simp_all
    simp_all
  · refine bounded_decreasing_profile_sub_const hc (measurable_scaled_step_set_weight hU _ _) fun i μ => ?_
    rw [scaled_step_set_weight_apply, scaled_step_set_weight_apply]
    by_cases hμ : μ ∈ U
    · split_ifs with h1 h2 h2
      · exact tsub_le_tsub_right (hc.2.2.1 i μ) _
      · omega
      · obtain rfl : m = i + 1 := by omega
        simpa using le_tsub_of_add_le_right ((key μ hμ).trans (hac i μ (hUI hμ)).2)
      · simpa using hc.2.2.1 i μ
    · simpa [hw μ hμ] using hc.2.2.1 i μ
  · intro i μ hμI
    simp only [Pi.sub_apply]
    rw [scaled_step_set_weight_apply, scaled_step_set_weight_apply]
    by_cases hμ : μ ∈ U
    · split_ifs with h1 h2 h2
      · exact tsub_le_tsub_right (hac i μ hμI).1 _
      · omega
      · obtain rfl : i = m := by omega
        simpa using le_tsub_of_add_le_right (key μ hμ)
      simp_all
    simp_all
  · funext i μ
    simp only [Pi.add_apply, Pi.sub_apply]
    refine add_tsub_cancel_of_le ?_
    rw [scaled_step_set_weight_apply]
    split_ifs with hi
    · by_cases hμ : μ ∈ U <;> simp_all
    simp
  · funext i μ
    simp only [Pi.add_apply, Pi.sub_apply]
    refine add_tsub_cancel_of_le ?_
    rw [scaled_step_set_weight_apply]
    split_ifs with hi
    · by_cases hμ : μ ∈ U
      · grind
      simp_all
    · exact zero_le


theorem digit_weight_pairing_symm (f g : ℝ → ℝ≥0) : digitWeightPairing p f g = digitWeightPairing p g f :=
  FlatWindowPairing.digit_weight_pairing_comm f g

theorem is_digit_weight_restrict_bounded {f : ℝ → ℝ≥0} (hf : Measurable f) (hb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) :
    IsDigitWeight p (restrictToDigitInterval p f) := (is_small_bias_restrict_of_bounded hf hb).1

theorem is_digit_weight_of_measurable_subset {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) : IsDigitWeight p (restrictedIdentityWeight U) :=
  IsDigitWeight.identityHom.nonneg_memLp_indicator hU

theorem is_digit_weight_finset_sum_of_forall {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ≥0} (hf : ∀ i, IsDigitWeight p (f i)) :
    IsDigitWeight p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsDigitWeight.const (p := p) 0
  | insert j s hj ih => rw [Finset.sum_insert hj]
                        exact (hf j).add ih

theorem digit_weight_pairing_sum_of_weights {ι : Type} {δ : ℝ → ℝ≥0} (hδ : IsDigitWeight p δ) (s : Finset ι) {f : ι → ℝ → ℝ≥0}
    (hf : ∀ i, IsDigitWeight p (f i)) : digitWeightPairing p δ (∑ i ∈ s, f i) = ∑ i ∈ s, digitWeightPairing p δ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [digitWeightPairing]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, digit_weight_pairing_add_right (hf j) (is_digit_weight_finset_sum_of_forall s hf) hδ, ih]

theorem bounded_decreasing_scaled_set_step {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {j : ℕ} (hj : j ≤ n)
    {t : ℝ≥0} (ht : t ≤ 1) : IsBoundedDecreasingDigitProfile n (t • buildLocalModel j (restrictedIdentityWeight U)) := by
  refine FractionalStepPairings.bounded_decreasing_of_antitone_coeffs hU hUI (fun i => if i < j then t else 0) (fun i => ?_) (fun i => ?_) (fun i => ?_)
    (fun i hi => ?_)
  · unfold buildLocalModel
    simp
  · aesop
  · bound
  grind

/-- Pairing against a fractional cutoff profile gives a sum of digit pairings below the cutoff plus its weighted terminal pairing. -/
theorem profile_pairing_fractional_cutoff_eq {U : Set ℝ} (hUI : U ⊆ openDigitInterval p) {m : ℕ} (hm : m < n) (f : ℕ → ℝ → ℝ≥0) (x₁ : ℝ≥0)
    {g : ℕ → ℝ → ℝ≥0} (hg : ∀ i, g i = (if i < m then 1 else if i = m then x₁ else 0 : ℝ≥0) • restrictedIdentityWeight U) :
    limitTowerPairing p n f g = ∑ i ∈ Finset.range m, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (f i)) (restrictedIdentityWeight U) + x₁ * digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (f m)) (restrictedIdentityWeight U) := open Finset in by
  unfold limitTowerPairing
  have hsplit : ∀ i ∈ range n, digitWeightPairing p (restrictToDigitInterval p (f i)) (restrictToDigitInterval p (g i)) =
      (if i < m then digitWeightPairing p (restrictToDigitInterval p (f i)) (restrictedIdentityWeight U) else 0) +
        (if i = m then x₁ * digitWeightPairing p (restrictToDigitInterval p (f i)) (restrictedIdentityWeight U) else 0) := by
    intro i _
    rw [hg i, FractionalStepPairings.restrict_digit_interval_smul, FractionalStepPairings.restrict_set_digit_weight_of_subset hUI, ProjectiveProfileDecomposition.digit_weight_pairing_smul_right]
    aesop
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_ite_eq' (range n) m,
    if_pos (mem_range.2 hm), ← sum_filter]
  congr 2
  grind

/-- Peeling a scalar multiple of the set weight off a restricted function contributes the same scalar times the set-weight self-pairing. -/
theorem pairing_restrict_of_set_weight_add {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {f f' : ℝ → ℝ≥0}
    (hf' : Measurable f') (hb : ∃ B : ℝ≥0, ∀ μ, f' μ ≤ B) (t : ℝ≥0) (h : f = t • restrictedIdentityWeight U + f') :
    digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p f) (restrictedIdentityWeight U) = digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p f') (restrictedIdentityWeight U) + t * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := by
  have hc : restrictToDigitInterval p f = t • restrictedIdentityWeight U + restrictToDigitInterval p f' := by
    funext μ
    by_cases hμ : μ ∈ openDigitInterval p
    · simp_all [restrictToDigitInterval]
    · have hμU : μ ∉ U := by grind
      simp [restrictToDigitInterval, Set.indicator_of_notMem hμ, restrictedIdentityWeight, hμU]
  have hγ := is_digit_weight_of_measurable_subset hU hUI
  rw [hc, digit_weight_pairing_symm, digit_weight_pairing_add_right (hγ.smul t) (is_digit_weight_restrict_bounded hf' hb) hγ, ProjectiveProfileDecomposition.digit_weight_pairing_smul_right, digit_weight_pairing_symm (restrictedIdentityWeight U) (restrictToDigitInterval p f')]
  ring

theorem assemble_prime_power_fixed_by_input {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) {E : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform E) :
    IsFixedOverVariable E (assemblePrimePowerDigitFiltration S n a E) := by
  have h := (assemble_prime_power_eq_reduction S ha le_rfl hE).1
  have hr : reducedSubspaceHom p n ∘ E = E := by
    funext ω
    simp [reducedSubspaceHom]
  simp_all

theorem projective_assembly_replication_and_fix {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (v : OnePoint (ZMod p)) : IsNonpositiveOnFixedPoints (projectiveDigitPair S n a c E₁ E₂ v) ∧ IsFixedOverVariable (commonRefinement E₁ E₂) (projectiveDigitPair S n a c E₁ E₂ v) := by
  have hl := (projective_pair_uniform_and_equivalent (p := p) hE v).1
  refine ⟨PairedFiltrationComparison.pair_box_nonpositive_on_fixed (prime_power_digit_replication_family S ha) (prime_power_digit_replication_family S hc) hl,
    EntropyProjection.stabilizer_fixed_box ((assemble_prime_power_fixed_by_input S ha hl.joint_uniform_fst).mono ?_) ((assemble_prime_power_fixed_by_input S hc hl.snd).mono ?_)⟩ <;>
  · intro ω ω' h
    simp only [commonRefinement, Prod.mk.injEq] at h
    cases v <;> simp [projectiveLinearDigit, projectiveComplementDigit, h.1, h.2]
theorem projective_assembly_scale_both {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (t : ℝ≥0)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (v : OnePoint (ZMod p)) :
    projectiveDigitPair S n (t • a) (t • c) E₁ E₂ v = t • projectiveDigitPair S n a c E₁ E₂ v := by
  obtain ⟨hL, -, -⟩ := projective_pair_uniform_and_equivalent (p := p) hE v
  unfold projectiveDigitPair indexedStep
  rw [assemble_prime_power_smul S ha t hL.joint_uniform_fst, assemble_prime_power_smul S hc t hL.snd, MetricCone.smul_box_distrib]

end ShuktaAnalysis.DigitProfileExtraction
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.DigitProfileExtraction
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {N : Finset (OnePoint (ZMod p))}

/-- Pairing the two Fourier profiles against a set weight conserves the sum of the input pairings. -/
theorem fourier_profiles_pairing_add_eq_sum (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p)
    {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v))
    (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v)) (hac : ∀ v i, ∀ μ ∈ openDigitInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) (i : ℕ) :
    digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (upperFourierDigitProfile N a c i)) (restrictedIdentityWeight U) + digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (lowerFourierDigitProfile N a c i)) (restrictedIdentityWeight U) =
      ∑ v ∈ N, (digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (a v i)) (restrictedIdentityWeight U) + digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (c v i)) (restrictedIdentityWeight U)) := by
  have hγ := is_digit_weight_of_measurable_subset hU hUI
  have H : ∀ {b : ℕ → ℝ → ℝ≥0}, IsBoundedDecreasingDigitProfile n b → IsDigitWeight p (restrictToDigitInterval p (b i)) :=
    fun h => (DigitProfilePairing.digit_weight_restrict_profile h i).1
  simp [digit_weight_pairing_symm _ (restrictedIdentityWeight U)]
  rw [← digit_weight_pairing_add_right (H (upper_fourier_profile_bounded_decreasing hW ha hc hac (N := N))) (H (lower_fourier_profile_bounded_decreasing hW ha hc hac (N := N))) hγ,
    ← Finset.sum_congr rfl fun v _ => digit_weight_pairing_add_right (H (ha v)) (H (hc v)) hγ, ← digit_weight_pairing_sum_of_weights hγ _ fun v => (H (ha v)).add (H (hc v))]
  congr 1
  ext μ
  by_cases hμ : μ ∈ openDigitInterval p <;> simp [restrictToDigitInterval, hμ, fourier_profiles_add_eq_input_mass ha hc hac i μ]

theorem set_weight_pairing_congr_on_pos {U : Set ℝ} {f f' : ℝ → ℝ≥0} (h : ∀ μ ∈ U, 0 < μ → f μ = f' μ) :
    digitWeightPairing p f (restrictedIdentityWeight U) = digitWeightPairing p f' (restrictedIdentityWeight U) := by
  unfold digitWeightPairing restrictedIdentityWeight
  congr 1
  ext μ
  by_cases hμ : μ ∈ U
  · rcases lt_or_ge 0 μ with hp | hp <;> simp [hμ, h μ hμ, hp, Real.toNNReal_of_nonpos]
  simp_all
theorem digit_pairing_add_scaled_set_weight {U : Set ℝ} (hU : MeasurableSet U) {f : ℝ → ℝ≥0} (hf : IsDigitWeight p f) (t : ℝ≥0) :
    digitWeightPairing p (f + t • restrictedIdentityWeight U) (restrictedIdentityWeight U) = digitWeightPairing p f (restrictedIdentityWeight U) + t * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := by
  have hγ : IsDigitWeight p (restrictedIdentityWeight U) := IsDigitWeight.identityHom.nonneg_memLp_indicator hU
  rw [digit_weight_pairing_symm, digit_weight_pairing_add_right hf (hγ.smul t) hγ, digit_weight_pairing_symm _ f]
  simp [digitWeightPairing, smul_eq_mul, NNReal.coe_mul, ← integral_const_mul, mul_left_comm]

theorem is_digit_weight_sum_and_pairing_eq {U : Set ℝ} (hU : MeasurableSet U) {ι : Type} {f : ι → ℝ → ℝ≥0}
    (hf : ∀ v, IsDigitWeight p (f v)) (s : Finset ι) :
    IsDigitWeight p (∑ v ∈ s, f v) ∧ digitWeightPairing p (∑ v ∈ s, f v) (restrictedIdentityWeight U) = ∑ v ∈ s, digitWeightPairing p (f v) (restrictedIdentityWeight U) := by
  refine ⟨is_digit_weight_finset_sum_of_forall s hf, ?_⟩
  rw [digit_weight_pairing_symm, digit_weight_pairing_sum_of_weights (δ := restrictedIdentityWeight U) (IsDigitWeight.identityHom.nonneg_memLp_indicator hU) s hf]
  exact Finset.sum_congr rfl fun v _ => digit_weight_pairing_symm _ _

/-- A positive diagonal score expresses the pairing difference of the Fourier profiles through the sum of the clipped normalized input gaps. -/
theorem fourier_gap_pairing_eq_clipped_sum {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ}
    {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v))
    (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v)) (hac : ∀ v i, ∀ μ ∈ openDigitInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (ω : OnePoint (ZMod p) → ℝ≥0) (hω : ∀ v ∈ N, ∀ μ ∈ U, a v m μ - c v m μ = ω v * μ.toNNReal)
    (hg : ∀ μ ∈ U, 0 < scaledDiagonalScore N (a - c) m μ) :
    digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (upperFourierDigitProfile N a c m)) (restrictedIdentityWeight U) + ∑ v ∈ N, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (a v m)) (restrictedIdentityWeight U) +
            2 * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) =
      digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (lowerFourierDigitProfile N a c m)) (restrictedIdentityWeight U) + ∑ v ∈ N, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (c v m)) (restrictedIdentityWeight U) +
        2 * (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := open Finset in by
  classical
  set Θ : ℝ≥0 := ∑ v ∈ N, min (ω v) 1 with hΘ
  set Ω : ℝ≥0 := ∑ v ∈ N, ω v with hSampleInhabitation
  have hcp : ∀ v, IsDigitWeight p (restrictToDigitInterval p (c v m)) := fun v => (DigitProfilePairing.digit_weight_restrict_profile (hc v) m).1
  by_cases h0 : ∃ μ ∈ U, 0 < μ
  swap
  · push_neg at h0
    have hz : restrictedIdentityWeight U = 0 := funext fun μ => by
      simp_all [restrictedIdentityWeight]
    simp [hz, digitWeightPairing]
  obtain ⟨μ₀, hScoreWitnessMemSet, hμ₀⟩ := h0
  have hVectorSupportBound : ∀ μ ∈ U, 0 < μ → ∀ v ∈ N, a v m μ = c v m μ + ω v * μ.toNNReal := by
    intro μ hμ _ v statusFlagWeight
    have h := tsub_add_cancel_of_le (hac v m μ (hUI hμ)).1
    grind
  have profile_gap_bounds : ∀ μ ∈ U, 0 < μ →
      ((scaledDiagonalScore N (a - c) m μ : ℝ≥0) : ℝ) = μ * (2 * (Θ : ℝ) - Ω - 2) ∧ 0 < 2 * (Θ : ℝ) - Ω - 2 := by
    intro μ hμ hpos
    have hX : (∑ v ∈ N, (2 * min (((a - c) v m μ : ℝ≥0) : ℝ) μ - ((a - c) v m μ : ℝ≥0))) - 2 * μ =
        μ * (2 * (Θ : ℝ) - Ω - 2) := by
      have statusFlagWeight : ∀ v ∈ N, (2 * min (((a - c) v m μ : ℝ≥0) : ℝ) μ - ((a - c) v m μ : ℝ≥0)) =
          2 * (((min (ω v) 1 : ℝ≥0) : ℝ) * μ) - (ω v : ℝ) * μ := by
        intro v statusFlagWeight
        have e : (((a - c) v m μ : ℝ≥0) : ℝ) = (ω v : ℝ) * μ := by
          simp only [Pi.sub_apply]
          rw [hω v statusFlagWeight μ hμ, NNReal.coe_mul, Real.coe_toNNReal _ hpos.le]
        rw [e, NNReal.coe_min, NNReal.coe_one, min_mul_of_nonneg _ _ hpos.le, one_mul]
      rw [sum_congr rfl statusFlagWeight, sum_sub_distrib, ← mul_sum, ← sum_mul, ← sum_mul,
        hΘ, hSampleInhabitation, NNReal.coe_sum, NNReal.coe_sum]
      ring
    have hg' := hg μ hμ
    unfold scaledDiagonalScore at hg' ⊢
    rw [hX] at hg' ⊢
    have hPositiveProductOrScale : 0 < μ * (2 * (Θ : ℝ) - Ω - 2) := Real.toNNReal_pos.1 hg'
    exact ⟨Real.coe_toNNReal _ hPositiveProductOrScale.le, pos_of_mul_pos_right hPositiveProductOrScale hpos.le⟩
  have hpos := (profile_gap_bounds μ₀ hScoreWitnessMemSet hμ₀).2
  have hClippedWeightSumLe : Θ ≤ Ω := by bound
  have hClippedWeightSumRealLe : (Θ : ℝ) ≤ Ω := by exact_mod_cast hClippedWeightSumLe
  have hClippedMassAtLeastOne : 1 ≤ Θ := by
    linarith
  have hClippedWeightLeTotalAddOne : Θ ≤ Ω + 1 := by linarith
  have hS : ∀ μ ∈ U, 0 < μ → ((∑ v ∈ N, (a v m μ + c v m μ) : ℝ≥0) : ℝ) =
      2 * ((∑ v ∈ N, c v m μ : ℝ≥0) : ℝ) + Ω * μ := by
    intro μ hμ hp
    rw [sum_congr rfl fun v statusFlagWeight => by rw [hVectorSupportBound μ hμ hp v statusFlagWeight]]
    push_cast
    rw [sum_add_distrib, sum_add_distrib, ← sum_mul, Real.coe_toNNReal _ hp.le, hSampleInhabitation,
      NNReal.coe_sum]
    ring
  have hFactorSupportOrRestriction : ∀ μ ∈ U, 0 < μ → restrictToDigitInterval p (upperFourierDigitProfile N a c m) μ =
      (∑ v ∈ N, restrictToDigitInterval p (c v m)) μ + ((Θ - 1) • restrictedIdentityWeight U) μ := by
    intro μ hμ hp
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [restrictToDigitInterval, upperFourierDigitProfile, Set.indicator_of_mem (hUI hμ), restrictedIdentityWeight, Set.indicator_of_mem hμ]
    apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_add, hS μ hμ hp, (profile_gap_bounds μ hμ hp).1, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_sub hClippedMassAtLeastOne, Real.coe_toNNReal _ hp.le, NNReal.coe_sum]
    push_cast
    ring
  have hCe : ∀ μ ∈ U, 0 < μ → restrictToDigitInterval p (lowerFourierDigitProfile N a c m) μ =
      (∑ v ∈ N, restrictToDigitInterval p (c v m)) μ + ((Ω + 1 - Θ) • restrictedIdentityWeight U) μ := by
    intro μ hμ hp
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [restrictToDigitInterval, lowerFourierDigitProfile, Set.indicator_of_mem (hUI hμ), restrictedIdentityWeight, Set.indicator_of_mem hμ]
    apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_sub (by
      rw [← NNReal.coe_le_coe, hS μ hμ hp, (profile_gap_bounds μ hμ hp).1]
      nlinarith), hS μ hμ hp, (profile_gap_bounds μ hμ hp).1, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_sub hClippedWeightLeTotalAddOne, Real.coe_toNNReal _ hp.le, NNReal.coe_sum]
    push_cast
    ring
  have hae : ∀ v ∈ N, digitWeightPairing p (restrictToDigitInterval p (a v m)) (restrictedIdentityWeight U) = digitWeightPairing p (restrictToDigitInterval p (c v m)) (restrictedIdentityWeight U) + ω v * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := by
    intro v statusFlagWeight
    rw [← digit_pairing_add_scaled_set_weight hU (hcp v) (ω v)]
    refine set_weight_pairing_congr_on_pos fun μ hμ hp => ?_
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [restrictToDigitInterval, Set.indicator_of_mem (hUI hμ), restrictedIdentityWeight, Set.indicator_of_mem hμ]
    simp_all
  have hsum := is_digit_weight_sum_and_pairing_eq (U := U) hU hcp N
  rw [set_weight_pairing_congr_on_pos (f' := (∑ v ∈ N, restrictToDigitInterval p (c v m)) + (Θ - 1) • restrictedIdentityWeight U) hFactorSupportOrRestriction,
    set_weight_pairing_congr_on_pos (f' := (∑ v ∈ N, restrictToDigitInterval p (c v m)) + (Ω + 1 - Θ) • restrictedIdentityWeight U) hCe, digit_pairing_add_scaled_set_weight hU hsum.1, digit_pairing_add_scaled_set_weight hU hsum.1, hsum.2,
    sum_congr rfl hae, sum_add_distrib, ← sum_mul, NNReal.coe_sub hClippedMassAtLeastOne,
    NNReal.coe_sub hClippedWeightLeTotalAddOne, NNReal.coe_add, hΘ, hSampleInhabitation, NNReal.coe_sum, NNReal.coe_sum]
  push_cast
  ring

end ShuktaAnalysis.DigitProfileExtraction
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense]

/-- Averages the slope pairing of a scaled filtration over its orbit under a finite subgroup. -/
def orbitSlopeAverage (G : Subgroup DigitRenamingGroup) [Fintype G] (s : OnePoint (ZMod p)) (t : ℝ≥0) (w : FrobeniusFamilyFiltration p W.M) (z : W.M.F) : ℝ :=
  𝔼 g : G, CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p s) (t • ((g : DigitRenamingGroup) • z)) w

/-- Averages slope pairings after adding the scaled subgroup translates of the digit support complement to a fixed input. -/
def supportComplementSlopeAverage (I₀ : Finset RichIndex) (G : Subgroup DigitRenamingGroup) [Fintype G] (s : OnePoint (ZMod p)) (t : ℝ≥0) (w : FrobeniusFamilyFiltration p W.M)
    (θ : ℝ≥0) (u : W.M.F) : ℝ :=
  𝔼 g : G, CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p s) (t • (u ⊞₂ θ • ((g : DigitRenamingGroup) • digitSupportComplement W I₀))) w

variable {I₀ : Finset RichIndex} {G : Subgroup DigitRenamingGroup} [Fintype G] {s : OnePoint (ZMod p)} {t : ℝ≥0} {w : FrobeniusFamilyFiltration p W.M}

theorem geodesic_concave_orbit_slope_average : IsGeodesicConcave (orbitSlopeAverage G s t w) := open Finset in by
  intro x y τ hτ
  unfold orbitSlopeAverage
  rw [mul_expect, mul_expect, ← expect_add_distrib]
  refine expect_le_expect fun g _ => ?_
  rw [CompleteCAT0Space.smul_geodesic_interpolate (g : DigitRenamingGroup) x y hτ, MetricCone.smul_geodesic_interpolate t _ _ hτ]
  exact CompletedFamilyFiltration.slope_pairing_has_pairing_properties w _ _ _ τ hτ

theorem orbit_slope_average_smul_of_mem {g : DigitRenamingGroup} (hg : g ∈ G) (z : W.M.F) : orbitSlopeAverage G s t w (g • z) = orbitSlopeAverage G s t w z := by
  unfold orbitSlopeAverage
  simp_rw [smul_smul]
  refine Fintype.expect_equiv (Equiv.mulRight ⟨g, hg⟩) _ _ fun h => ?_
  simp

/-- The difference of two orbit slope averages is bounded by the input distance times the scale and the kernel norm. -/
theorem orbit_slope_average_sub_le_dist (z z' : W.M.F) :
    orbitSlopeAverage G s t w z - orbitSlopeAverage G s t w z' ≤ t * radialNorm w * dist z z' := open Finset in by
  unfold orbitSlopeAverage
  rw [← expect_sub_distrib]
  refine (expect_le_expect fun g _ => ?_).trans (expect_const univ_nonempty _).le
  have h := CompletedFamilyFiltration.slope_pairing_sub_le_dist_mul_norm w (primePointEmbedding (K := PrimeFieldClosure p) p s) (t • ((g : DigitRenamingGroup) • z)) (t • ((g : DigitRenamingGroup) • z'))
  rw [dist_scale_cone_points, _root_.dist_smul] at h
  linarith

theorem orbit_slope_average_le_at_lift (z : W.M.F) : orbitSlopeAverage G s t w z ≤ orbitSlopeAverage G s t w (Lift.projectSubgroupFixedPoints G z) := by
  haveI : IsIsometricSMul G W.M.F := ⟨fun g => isometry_smul W.M.F (g : DigitRenamingGroup)⟩
  have hlip : LipschitzWith (t * (radialNorm w).toNNReal) (orbitSlopeAverage G s t w) := .of_dist_le_mul fun a b => by
    rw [Real.dist_eq, abs_sub_le_iff, NNReal.coe_mul, Real.coe_toNNReal _ (radial_norm_nonneg w)]
    exact ⟨orbit_slope_average_sub_le_dist a b, (orbit_slope_average_sub_le_dist b a).trans_eq (by rw [dist_comm])⟩
  have hm := CompleteCAT0Space.weighted_barycenter_mem Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g : G => g • z) (by simp) (by simp) (by
    refine ⟨isClosed_le continuous_const hlip.continuous, fun x hx y hy τ hτ => ?_,
      ⟨z, le_rfl⟩⟩
    have hc := geodesic_concave_orbit_slope_average (G := G) (s := s) (t := t) (w := w) x y τ hτ
    have ha := mul_le_mul_of_nonneg_left (Set.mem_setOf_eq ▸ hx) (sub_nonneg.2 hτ.2)
    have hb := mul_le_mul_of_nonneg_left (Set.mem_setOf_eq ▸ hy) hτ.1
    grind)
    fun g _ => (orbit_slope_average_smul_of_mem g.2 z).ge
  rw [CompleteCAT0Space.barycenter_orbit_eq_proj_fixedPoints] at hm
  have hfix : MulAction.fixedPoints G W.M.F = {y | ∀ g ∈ G, g • y = y} := by
    aesop
  grind

/-- The difference of two shifted support slope averages is bounded by the input distance times the scale and the kernel norm. -/
theorem support_slope_average_sub_le_dist (θ : ℝ≥0) (u u' : W.M.F) :
    supportComplementSlopeAverage I₀ G s t w θ u - supportComplementSlopeAverage I₀ G s t w θ u' ≤ t * radialNorm w * dist u u' := by
  unfold supportComplementSlopeAverage
  rw [← Finset.expect_sub_distrib]
  calc _ ≤ 𝔼 _g : G, (t * radialNorm w * dist u u' : ℝ) := Finset.expect_le_expect fun g _ => by
        set a := θ • ((g : DigitRenamingGroup) • digitSupportComplement W I₀)
        have h := CompletedFamilyFiltration.slope_pairing_sub_le_dist_mul_norm w (primePointEmbedding (K := PrimeFieldClosure p) p s) (t • (u ⊞₂ a)) (t • (u' ⊞₂ a))
        rw [dist_scale_cone_points] at h
        have h2 := dist_box_le_sum_dist u a u' a
        rw [dist_self, add_zero] at h2
        calc _ ≤ (t : ℝ) * dist (u ⊞₂ a) (u' ⊞₂ a) * radialNorm w := h
          _ ≤ (t : ℝ) * dist u u' * radialNorm w :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 t.2) (MetricCone.radial_norm_nonneg w)
          _ = _ := by ring
    _ = _ := by simp

/-- When the group and filtration fix the digit support input, averaging support shifts agrees with the orbit average of the translated filtration. -/
theorem support_slope_average_eq_orbit_average (hG : ∀ g ∈ G, renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) {u : W.M.F} (hu : IsFixedOverVariable (restrictDigitCoordinates I₀) u) (θ : ℝ≥0) :
    supportComplementSlopeAverage I₀ G s t w θ u = orbitSlopeAverage G s t w (u ⊞₂ θ • digitSupportComplement W I₀) :=
  Finset.expect_congr rfl fun g _ => by rw [box_support_complement_action_eq (hG g g.2) hu θ]

end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space ShuktaAnalysis.Cone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (exteriorLabel : FiltrationMatrixInput D)

/-- A uniformly bounded weight has restricted self-pairing at most the squared bound times the logarithm of the prime. -/
theorem restrict_weight_self_pairing_le_sq_log {B : ℝ} (hB : 0 ≤ B) {f : ℝ → ℝ≥0} (hf : ∀ μ, (f μ : ℝ) ≤ B) :
    digitWeightPairing p (restrictToDigitInterval p f) (restrictToDigitInterval p f) ≤ B ^ 2 * Real.log p := by
  have hle : ∀ μ, ((restrictToDigitInterval p f μ : ℝ≥0) : ℝ) ≤ B := fun μ =>
    (NNReal.coe_le_coe.2 (Set.indicator_le_self _ f μ)).trans (hf μ)
  calc _ ≤ ∫ _μ, B ^ 2 ∂logDigitMeasure p := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
          (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
        rw [sq]
        bound
    _ = B ^ 2 * Real.log p := by
        rw [integral_const, smul_eq_mul, ProjectiveNodeScores.log_digit_measure_real_univ, mul_comm]

/-- The self-pairing of a uniformly bounded profile is bounded by the depth times the squared profile bound and the logarithm of the prime. -/
theorem profile_self_pairing_le_depth_sq_log {n : ℕ} {B : ℝ} (hB : 0 ≤ B) {a : ℕ → ℝ → ℝ≥0} (ha : ∀ i μ, (a i μ : ℝ) ≤ B) :
    limitTowerPairing p n a a ≤ n * (B ^ 2 * Real.log p) := by
  calc _ ≤ ∑ _i ∈ Finset.range n, B ^ 2 * Real.log p :=
        Finset.sum_le_sum fun i _ => restrict_weight_self_pairing_le_sq_log hB (ha i)
    _ = n * (B ^ 2 * Real.log p) := by simp

/-- A uniform pointwise profile bound of four times the scale gives an assembly norm-square bound of sixteen times the squared scale and logarithmic digit mass. -/
theorem assembly_norm_sq_le_profile_sup_bound {n : ℕ} {M : ℝ} (hM : 0 ≤ M) {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a)
    (ha4 : ∀ i μ, (a i μ : ℝ) ≤ 4 * M) {L : DigitSampleSpace → ZMod (p ^ n)} (hL : IsLocallyUniform L) :
    radialNorm (assemblePrimePowerDigitFiltration exteriorLabel n a L) ^ 2 ≤ 16 * M ^ 2 * (n * Real.log p) := by
  rw [← cone_pairing_self, pairing_assemble_prime_power exteriorLabel ha ha hL]
  calc limitTowerPairing p n a a ≤ n * ((4 * M) ^ 2 * Real.log p) := profile_self_pairing_le_depth_sq_log (by linarith) ha4
    _ = 16 * M ^ 2 * (n * Real.log p) := by ring

theorem assembled_digit_filtration_fixed {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) {L : DigitSampleSpace → ZMod (p ^ n)} (hL : IsLocallyUniform L) :
    IsFixedOverVariable L (assemblePrimePowerDigitFiltration exteriorLabel n a L) := by
  refine IsFixedOverVariable.mono (assemble_prime_power_eq_reduction exteriorLabel ha le_rfl hL).1 ?_
  grind [IsDeterminedBy]

/-- Two assemblies with jointly uniform inputs and bounded profiles have box norm at most six times the square of the common scale bound. -/
theorem box_assemblies_norm_le_six_mul_sq (hw : HasExplicitDigitIntervalCriteria) {n : ℕ} {M : ℝ} (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M)
    {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (ha4 : ∀ i μ, (a i μ : ℝ) ≤ 4 * M)
    (hProfileCoeffUpperBound : ∀ i μ, (c i μ : ℝ) ≤ 4 * M) {L L' : DigitSampleSpace → ZMod (p ^ n)} (hL : IsLocallyUniform (commonRefinement L L')) :
    radialNorm (assemblePrimePowerDigitFiltration exteriorLabel n a L ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n c L') ≤ 6 * M ^ 2 := by
  obtain ⟨hL₁, hL₂, hI⟩ := locally_uniform_pair_iff.1 hL
  have hNormNonzeroOrSign : 0 ≤ M := by linarith
  have h0 :=
    pairing_eq_zero_of_indep hI ((prime_power_digit_replication_family exteriorLabel ha).replication_bound L hL₁) (assembled_digit_filtration_fixed exteriorLabel ha hL₁) (assembled_digit_filtration_fixed exteriorLabel hc hL₂)
  have hx := assembly_norm_sq_le_profile_sup_bound exteriorLabel hNormNonzeroOrSign ha ha4 hL₁
  have hy := assembly_norm_sq_le_profile_sup_bound exteriorLabel hNormNonzeroOrSign hc hProfileCoeffUpperBound hL₂
  have h3 : M ^ 3 ≤ M ^ 4 := by bound
  exact (pow_le_pow_iff_left₀ (radial_norm_nonneg _) (by positivity) two_ne_zero).1 (by
    rw [radial_norm_sq_box, h0]
    nlinarith)

end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.PrimeDigitShears
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- Packs a least significant prime-field digit and a higher residue into a residue of one greater prime-power depth. -/
def prependPrimeDigit (n : ℕ) (t : ZMod p) (r : ZMod (p ^ n)) : ZMod (p ^ (n + 1)) :=
  (t.val : ZMod (p ^ (n + 1))) + up p n r

theorem first_digit_prepend (t : ZMod p) (r : ZMod (p ^ n)) : zmodBaseDigit p 0 (prependPrimeDigit n t r) = t := by
  unfold prependPrimeDigit
  rw [(drop_digit_and_low_digit_add_shift n _ r).2]
  unfold zmodBaseDigit
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((ZMod.val_lt t).trans_le (Nat.le_self_pow n.succ_ne_zero p)), pow_zero, Nat.div_one, ZMod.natCast_zmod_val]

theorem drop_first_digit_prepend (t : ZMod p) (r : ZMod (p ^ n)) : dropLowestDigit p n (prependPrimeDigit n t r) = r := by
  unfold prependPrimeDigit
  rw [(drop_digit_and_low_digit_add_shift n _ r).1]
  unfold dropLowestDigit
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((ZMod.val_lt t).trans_le (Nat.le_self_pow n.succ_ne_zero p)), Nat.div_eq_of_lt (ZMod.val_lt t), Nat.cast_zero, zero_add]


theorem first_digit_of_unit_ne_zero (β : (ZMod (p ^ (n + 1)))ˣ) : zmodBaseDigit p 0 (β : ZMod (p ^ (n + 1))) ≠ 0 :=
  (is_unit_iff_lowest_digit_ne_zero _).1 β.isUnit

theorem eq_of_reduced_eq_and_top_digit_eq {y y' : ZMod (p ^ (n + 1))} (h : reducedSubspaceHom p n y = reducedSubspaceHom p n y') (h' : zmodBaseDigit p n y = zmodBaseDigit p n y') :
    y = y' := by
  have (y : ZMod (p ^ (n + 1))) : y.val = (reducedSubspaceHom p n y).val + p ^ n * (zmodBaseDigit p n y).val := by
    unfold reducedSubspaceHom zmodBaseDigit
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by grind)), Nat.mod_add_div]
  exact ZMod.val_injective _ (by simp_all)

variable {E₁ E₂ : DigitSampleSpace → ZMod (p ^ (n + 1))}

/-- Moving the top digit of the second component to its first position preserves joint uniformity with the first component. -/
theorem joint_uniform_move_top_digit_to_front (hE : IsLocallyUniform (commonRefinement E₁ E₂)) :
    IsLocallyUniform (commonRefinement E₁ fun ω => prependPrimeDigit n (zmodBaseDigit p n (E₂ ω)) (reducedSubspaceHom p n (E₂ ω))) := by
  refine hE.uniform_of_same_fibers fun ω ω' => ?_
  simp only [Prod.mk.injEq]
  exact and_congr_right fun _ => ⟨fun h => by simp_all, fun h => eq_of_reduced_eq_and_top_digit_eq (by simpa [drop_first_digit_prepend] using congrArg (dropLowestDigit p n) h)
    (by simpa [first_digit_prepend] using congrArg (zmodBaseDigit p 0) h)⟩

/-- Splitting the second component of a uniform prime-power pair into its residue and top digit preserves joint uniformity. -/
theorem joint_uniform_split_top_digit (hE : IsLocallyUniform (commonRefinement E₁ E₂)) : IsLocallyUniform (commonRefinement (commonRefinement E₁ (reducedSubspaceHom p n ∘ E₂)) (zmodBaseDigit p n ∘ E₂)) := by
  have hb : Function.Bijective fun x : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) =>
      ((x.1, reducedSubspaceHom p n x.2), zmodBaseDigit p n x.2) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, ?_⟩
    · simp at h
      exact Prod.ext h.1.1 (eq_of_reduced_eq_and_top_digit_eq h.1.2 h.2)
    · simp 
      ring
  exact DigitProbabilityLemmas.locally_uniform_comp_equiv hE (Equiv.ofBijective _ hb)

/-- A unit shear using the repacked second input preserves joint uniformity with both the top digit and lower residue of that input. -/
theorem joint_uniform_sheared_digit_split (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    IsLocallyUniform (commonRefinement (commonRefinement (fun ω => (β : ZMod (p ^ (n + 1))) * E₁ ω +
      (κ : ZMod (p ^ (n + 1))) * prependPrimeDigit n (zmodBaseDigit p n (E₂ ω)) (reducedSubspaceHom p n (E₂ ω))) (zmodBaseDigit p n ∘ E₂)) (reducedSubspaceHom p n ∘ E₂)) := by
  have hb : Function.Bijective fun x : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) =>
      (((β : ZMod (p ^ (n + 1))) * x.1 + (κ : ZMod (p ^ (n + 1))) * prependPrimeDigit n (zmodBaseDigit p n x.2) (reducedSubspaceHom p n x.2),
        zmodBaseDigit p n x.2), reducedSubspaceHom p n x.2) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, ?_⟩
    · simp at h
      have h2 := eq_of_reduced_eq_and_top_digit_eq h.2 h.1.2
      aesop
    · simp 
      ring
  exact DigitProbabilityLemmas.locally_uniform_comp_equiv hE (Equiv.ofBijective _ hb)

theorem prime_shear_factors_through_reduction (β κ : ZMod (p ^ (n + 1))) :
    IsDeterminedBy (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) (commonRefinement E₁ (reducedSubspaceHom p n ∘ E₂)) := by
  have hk (y : ZMod (p ^ (n + 1))) : (p : ZMod (p ^ (n + 1))) * κ * y = κ * up p n (reducedSubspaceHom p n y) := by
    rw [shift_digit_truncation_eq_mul_base]
    ring
  grind [IsDeterminedBy]

end ShuktaAnalysis.PrimeDigitShears
end
end
end
section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.PrimeDigitShears
open Shukta Shukta.DigitFiltrations MetricCone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] (D : SingleDigitFiltrationSystem W) {n : ℕ}


/-- Equal-weight special-fiber boxes are unchanged by shearing one coordinate of a uniform pair by a nonzero multiple of the other. -/
theorem special_fiber_equal_weights_shear_box {e f : DigitSampleSpace → ZMod p} (he : IsLocallyUniform (commonRefinement e f)) {κ : ZMod p} (hκ : κ ≠ 0) {β : ℝ → ℝ≥0}
    (hβ : IsDigitWeight p β) :
    D.specialFiberSingleDigitFiltration β e ⊞₂ D.specialFiberSingleDigitFiltration β f = D.specialFiberSingleDigitFiltration β (fun ω => e ω + κ * f ω) ⊞₂ D.specialFiberSingleDigitFiltration β f ∧
      D.specialFiberSingleDigitFiltration β e ⊞₂ D.specialFiberSingleDigitFiltration β (fun ω => e ω + κ * f ω) = D.specialFiberSingleDigitFiltration β e ⊞₂ D.specialFiberSingleDigitFiltration β f := open OnePoint in by
  obtain ⟨B, -, F⟩ := Cone.TwoCoordinateDigitModels.exists_digit_model_of_uniform_pair D he
  have L s := F β _ hβ (projective_vector_ne_zero s) (by
    intro i hi
    rw [Finset.mem_range]
    by_contra! h
    apply Finsupp.mem_support_iff.mp hi
    induction s using OnePoint.rec <;>
      simp [projectiveDigitVector, Shukta.DigitFiltrations.e, show 0 ≠ i by omega, show 1 ≠ i by omega])
  have P {s t : OnePoint (ZMod p)} (h : s ≠ t) := (ProjectiveDigit.plane_pair_eq_box_of_ne B hβ h).1
  have a := P $ coe_ne_infty (0 : ZMod p)
  simpa [ProjectiveDigit.windowLogLinearForm, ↓L, projectiveDigitVector, Shukta.DigitFiltrations.e, Fin.sum_univ_two] using
    And.intro (a.symm.trans $ P $ coe_ne_infty κ) ((P $ coe_injective.ne hκ.symm).symm.trans a)

section Sums

variable {K : Set W.M.F} {u v : ℕ → DigitSampleSpace → ZMod p} (hK : IsFlatSubcone K) (hm : ∀ i < n, ∀ γ, IsDigitWeight p γ → D.specialFiberSingleDigitFiltration γ (u i) ∈ K)
  (hm' : ∀ i < n, ∀ γ, IsDigitWeight p γ → D.specialFiberSingleDigitFiltration γ (v i) ∈ K) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, IsDigitWeight p (β i)) (hβ' : ∀ i, IsDigitWeight p (β' i))

omit [W.IsDense] in
include hK hm hβ in
theorem special_fiber_digit_box_mem_flat : (finsetBoxFold (Finset.range n) fun i => D.specialFiberSingleDigitFiltration (β i) (u i)) ∈ K :=
  hK.finset_box_fold_mem_cone fun i hi => hm i (Finset.mem_range.1 hi) _ $ hβ i

include hK hm hβ hβ' in
theorem joinVal_add_distrib (hu : ∀ i < n, IsLocallyUniform (u i)) :
    (finsetBoxFold (Finset.range n) fun i => D.specialFiberSingleDigitFiltration (β i + β' i) (u i)) =
      (finsetBoxFold (Finset.range n) fun i => D.specialFiberSingleDigitFiltration (β i) (u i)) ⊞₂ finsetBoxFold (Finset.range n) fun i => D.specialFiberSingleDigitFiltration (β' i) (u i) := open Finset in by
  rw [← hK.finset_box_fold_pointwise_box (fun i hi => hm i (mem_range.1 hi) _ $ hβ i)
    (fun i hi => hm i (mem_range.1 hi) _ $ hβ' i)]
  exact finset_box_fold_congr_on fun i hi => D.add (hβ i) (hβ' i) $ hu i $ mem_range.1 hi

omit [W.IsDense] in
include hK hm hm' hβ hβ' in
/-- Within a flat subcone, the box sum of digitwise boxes equals the box of the two separate digit sums. -/
theorem box_sum_digitwise_box_eq_box_sums :
    (finsetBoxFold (Finset.range n) fun i => D.specialFiberSingleDigitFiltration (β i) (u i) ⊞₂ D.specialFiberSingleDigitFiltration (β' i) (v i)) =
      (finsetBoxFold (Finset.range n) fun i => D.specialFiberSingleDigitFiltration (β i) (u i)) ⊞₂ finsetBoxFold (Finset.range n) fun i => D.specialFiberSingleDigitFiltration (β' i) (v i) :=
  open Finset in hK.finset_box_fold_pointwise_box (fun i hi => hm i (mem_range.1 hi) _ $ hβ i)
    fun i hi => hm' i (mem_range.1 hi) _ $ hβ' i

omit [W.IsDense] in
include hK hm hm' hβ hβ' in
/-- The pairing of two finite digit box sums in a common flat subcone is the double sum of the individual pairings. -/
theorem pairing_digit_boxes_eq_double_sum :
    conePairing (finsetBoxFold (Finset.range n) fun i => D.specialFiberSingleDigitFiltration (β i) (u i)) (finsetBoxFold (Finset.range n) fun j => D.specialFiberSingleDigitFiltration (β' j) (v j)) =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, conePairing (D.specialFiberSingleDigitFiltration (β' j) (v j)) (D.specialFiberSingleDigitFiltration (β i) (u i)) := open Finset in by
  rw [hK.pairing_finset_box_fold (special_fiber_digit_box_mem_flat D hK hm hβ) (fun j hj => hm' j (mem_range.1 hj) _ $ hβ' j)]
  refine sum_congr rfl fun j hj => ?_
  rw [cone_pairing_comm, hK.pairing_finset_box_fold (hm' j (mem_range.1 hj) _ $ hβ' j)
    (fun i hi => hm i (mem_range.1 hi) _ $ hβ i)]

include hK hm hβ hβ' in
/-- For pairwise independent digits in a flat subcone, two boxes built from the same digit family pair by integrating only the corresponding weight products. -/
theorem pairing_digit_boxes_eq_integral_sum (hu : ∀ i < n, IsLocallyUniform (u i)) (hind : ∀ i < n, ∀ j < n, i ≠ j → Indep (u i) (u j)) :
    conePairing (finsetBoxFold (Finset.range n) fun i => D.specialFiberSingleDigitFiltration (β i) (u i)) (finsetBoxFold (Finset.range n) fun j => D.specialFiberSingleDigitFiltration (β' j) (u j)) =
      ∑ i ∈ Finset.range n, ∫ μ, (β i μ * β' i μ : ℝ) ∂D.m := open Finset in by
  rw [pairing_digit_boxes_eq_double_sum D hK hm hm hβ hβ']
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  have hjj := hu j hj'
  rw [sum_eq_single_of_mem j hj, cone_pairing_comm, D.cone_pairing_eq_joint_moment (hβ j) (hβ' j) hjj]
  intro i hi h
  replace hi := mem_range.1 hi
  have r := D.is_equivariant_replication_family (hβ' j)
  exact pairing_eq_zero_of_indep (hind j hj' i hi h.symm) (r.replication_bound _ hjj)
    (r.eqv.idempotent_fixes_image hjj) $ (D.eqv _ (hβ i)).idempotent_fixes_image $ hu i hi

include hK hm hm' hβ hβ' in
/-- Digit box sums in a common flat subcone pair to zero when every digit in one input family is independent of every digit in the other. -/
theorem pairing_digit_boxes_eq_zero_of_indep (hu : ∀ i < n, IsLocallyUniform (u i)) (statusFlagWeight : ∀ i < n, IsLocallyUniform (v i))
    (hind : ∀ i < n, ∀ j < n, Indep (v j) (u i)) :
    conePairing (finsetBoxFold (Finset.range n) fun i => D.specialFiberSingleDigitFiltration (β i) (u i)) (finsetBoxFold (Finset.range n) fun j => D.specialFiberSingleDigitFiltration (β' j) (v j)) =
      0 := open Finset in by
  rw [pairing_digit_boxes_eq_double_sum D hK hm hm' hβ hβ']
  refine sum_eq_zero fun j hj => sum_eq_zero fun i hi => ?_
  replace hj := mem_range.1 hj
  replace hi := mem_range.1 hi
  have r := D.is_equivariant_replication_family (hβ' j)
  have l := statusFlagWeight j hj
  exact pairing_eq_zero_of_indep (hind i hi j hj) (r.replication_bound _ l)
    (r.eqv.idempotent_fixes_image l) $ (D.eqv _ (hβ i)).idempotent_fixes_image $ hu i hi

end Sums

/-- The squared distance under a nontrivial coordinate shear is twice the sum of the integrated squared positive weight gaps. -/
theorem digit_shear_box_dist_sq {E₁ V : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E₁ V)) {b k : ZMod p} (hb : b ≠ 0)
    (hk : k ≠ 0) {α γ : ℕ → ℝ → ℝ≥0} (hα : ∀ i, IsDigitWeight p (α i)) (hγ : ∀ i, IsDigitWeight p (γ i)) :
    dist (finsetBoxFold (Finset.range n) (fun i => D.specialFiberSingleDigitFiltration (α i) (zmodBaseDigit p i ∘ E₁)) ⊞₂
          finsetBoxFold (Finset.range n) fun i => D.specialFiberSingleDigitFiltration (γ i) (zmodBaseDigit p i ∘ V))
        (finsetBoxFold (Finset.range n) (fun i => D.specialFiberSingleDigitFiltration (α i) fun ω => b * zmodBaseDigit p i (E₁ ω) + k * zmodBaseDigit p i (V ω)) ⊞₂
          finsetBoxFold (Finset.range n) fun i => D.specialFiberSingleDigitFiltration (γ i) (zmodBaseDigit p i ∘ V)) ^ 2 =
      ∑ i ∈ Finset.range n, 2 * ∫ μ, ((α i μ - γ i μ : ℝ≥0) : ℝ) ^ 2 ∂D.m := open Finset in by
  let c := b⁻¹ * k
  have hc := mul_ne_zero (inv_ne_zero hb) hk
  let X := ℕ → DigitSampleSpace → ZMod p
  let x : X := fun i => zmodBaseDigit p i ∘ E₁
  let y : X := fun i => zmodBaseDigit p i ∘ V
  let z : X := fun i t => x i t + c * y i t
  let A (u v : X) (a : Fin 2 × Fin n) := ![u,v] a.1 a.2
  let U (u v : X) := IsLocallyUniform fun t a => A u v a t
  have ⟨u,v,w⟩ : U x y ∧ U z y ∧ U x z := by
    refine ⟨?_, ?_, ?_⟩ <;> apply hE.uniform_joint_digit_frame.uniform_of_same_fibers <;>
      intro s t <;> simp [funext_iff, Prod.forall, Fin.forall_fin_two, A, z, x, y]
    all_goals intro h
              simp [h, c, mul_right_inj' hc]
  have frame {a d : X} (h : U a d) :=
    let S := (D.flat (E := A a d) h).choose_spec
    let m r i (hi : i < n) g := S.2.1 g (r, ⟨i, hi⟩)
    let l r i (hi : i < n) := IsLocallyUniform.trivialObject (E := A a d) h (r, ⟨i, hi⟩)
    let pair := @CoordinateShears.uniform_pair_of_uniform_frame _ _ _ _ _ _ (A a d) h
    let ind r i (hi : i < n) j (hj : j < n) (ne : i ≠ j) :=
      (@pair (r, ⟨i,hi⟩) (r, ⟨j,hj⟩) (by simp_all)).indep_generated_of_disjoint_supports
    let both i (hi : i < n) j (hj : j < n) :=
      @pair (0, ⟨i,hi⟩) (1, ⟨j,hj⟩) (by simp)
    And.intro S.1 $ And.intro (m 0) $ And.intro (m 1) $ And.intro (l 0) $ And.intro (l 1) $
      And.intro (ind 0) $ And.intro (ind 1) both
  dsimp [A] at frame
  obtain ⟨H,m,o,l,t,i,j,q⟩ := frame u
  obtain ⟨J,r,s,f,_,a,_,d⟩ := frame v
  obtain ⟨I,g,h,_,_,_,_,e⟩ := frame w
  let F (u : X) (w : ℕ → ℝ → ℝ≥0) := finsetBoxFold (range n) fun i => D.specialFiberSingleDigitFiltration (w i) (u i)
  let P := α ⊓ γ
  let Q := α - γ
  have M i := (hα i).min (hγ i).1
  have R i := (hα i).subtractProfiles (hγ i).1
  have S i := (hγ i).subtractProfiles (hα i).1
  have xm := special_fiber_digit_box_mem_flat D H m M
  have xd := special_fiber_digit_box_mem_flat D H m R
  have ym := special_fiber_digit_box_mem_flat D H o M
  have yd := special_fiber_digit_box_mem_flat D H o R
  have yr := special_fiber_digit_box_mem_flat D H o S
  have yg := special_fiber_digit_box_mem_flat D H o hγ
  have zm := special_fiber_digit_box_mem_flat D J r M
  have zd := special_fiber_digit_box_mem_flat D J r R
  have ym' := special_fiber_digit_box_mem_flat D J s M
  have yr' := special_fiber_digit_box_mem_flat D J s S
  have yg' := special_fiber_digit_box_mem_flat D J s hγ
  have sx := joinVal_add_distrib D H m R M l
  have sz := joinVal_add_distrib D J r R M f
  have sy := joinVal_add_distrib D H o M S t
  have ex i : α i - γ i + (α i ⊓ γ i) = α i := funext fun _ => tsub_add_min
  have ey i : α i ⊓ γ i + (γ i - α i) = γ i := by
    rw [add_comm, inf_comm]
    exact funext fun _ => tsub_add_min
  simp [ex] at sx sz
  simp [ey] at sy
  have G : F x P ⊞₂ F y γ = F z P ⊞₂ F y γ := by
    unfold F
    erw [sy, ← H.box_assoc_on_compatible_points xm ym yr, ← J.box_assoc_on_compatible_points zm ym' yr',
      ← box_sum_digitwise_box_eq_box_sums D H m o M M, ← box_sum_digitwise_box_eq_box_sums D J r s M M]
    congr 1
    exact finset_box_fold_congr_on fun i hi =>
      (special_fiber_equal_weights_shear_box D (q i (mem_range.1 hi) i (mem_range.1 hi)) hc (M i)).1
  have T : F x Q ⊞₂ F z Q = F x Q ⊞₂ F y Q := by
    unfold F
    erw [← box_sum_digitwise_box_eq_box_sums D I g h R R, ← box_sum_digitwise_box_eq_box_sums D H m o R R]
    exact finset_box_fold_congr_on fun i hi =>
      (special_fiber_equal_weights_shear_box D (q i (mem_range.1 hi) i (mem_range.1 hi)) hc (R i)).2
  have shift := model_dist_eq_of_pairing_add (F x P ⊞₂ F y γ) (F x Q) (F z Q) (by
    erw [T, H.add _ xd _ yd _ (H.box _ xm _ yg)]
    congr 1
    erw [cone_pairing_comm, H.add _ xm _ yg _ yd,
      pairing_digit_boxes_eq_zero_of_indep D H o m R M t l (fun i hi j hj => (q j hj i hi).indep_generated_of_disjoint_supports),
      pairing_digit_boxes_eq_integral_sum D H o R hγ t j, zero_add, G, cone_pairing_comm, J.add _ zm _ yg' _ zd,
      pairing_digit_boxes_eq_zero_of_indep D J r s R hγ f t (fun i hi j hj => (d i hi j hj).indep_generated_of_disjoint_supports.symm),
      pairing_digit_boxes_eq_integral_sum D J r R M f a, add_zero]
    refine sum_congr rfl fun i _ => ?_
    congr 1
    funext u
    rcases le_total (α i u) (γ i u) with hu|hu
    · simp [tsub_eq_zero_of_le hu]
    · simp [inf_eq_right.mpr hu]) 1
  rw [one_smul] at shift
  have norm : F (fun i t => b * x i t + k * y i t) α = F z α := by
    refine finset_box_fold_congr_on fun i hi => ?_
    simpa [z,c,mul_add, ← mul_assoc, hb] using D.toActionUnit (hα i) (f i (mem_range.1 hi)) hb
  unfold F at norm G shift
  erw [norm, sx, sz, H.box_assoc_on_compatible_points xd xm yg, J.box_assoc_on_compatible_points zd zm yg',
    ← G, shift, dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, ← cone_pairing_self,
    pairing_digit_boxes_eq_integral_sum D H m R R l i, pairing_digit_boxes_eq_integral_sum D J r R R f a,
    pairing_digit_boxes_eq_zero_of_indep D I g h R R l f (fun i hi j hj => (e i hi j hj).indep_generated_of_disjoint_supports.symm),
    mul_zero, sub_zero, ← two_mul, mul_sum]
  simp [sq]

end ShuktaAnalysis.PrimeDigitShears
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.PrimeDigitShears
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space ShuktaAnalysis.Cone


variable {p : ℕ} [Fact p.Prime]

theorem is_digit_weight_restrict_bounded {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (i : ℕ) : IsDigitWeight p (restrictToDigitInterval p (a i)) :=
  (DigitProfilePairing.digit_weight_restrict_profile ha i).1

theorem joint_uniform_digit_pair {m : ℕ} {E V : DigitSampleSpace → ZMod (p ^ m)} (hE : IsLocallyUniform (commonRefinement E V)) {i : ℕ} (hi : i < m) :
    IsLocallyUniform (commonRefinement (zmodBaseDigit p i ∘ E) (zmodBaseDigit p i ∘ V)) := by
  refine uniform_pair_of_uniform_frame.1 ?_
  convert (IsLocallyUniform.of_reindexing (IsLocallyUniform.uniform_joint_digit_frame hE) (i := fun α : Fin 2 => (α, (⟨i, hi⟩ : Fin m)))
    (fun α β h => (Prod.ext_iff.1 h).1)) using 1
  funext ω α
  fin_cases α <;> rfl

theorem uniform_field_combo_of_left_ne_zero {e f : DigitSampleSpace → ZMod p} (hE : IsLocallyUniform (commonRefinement e f)) {b : ZMod p} (hb : b ≠ 0) (k : ZMod p) :
    IsLocallyUniform fun ω => b * e ω + k * f ω := by
  simpa using IsLocallyUniform.trivialObject (PrimeLocalFiltrationGeometry.PrimeLocalCoordinateShears.joint_uniform_add_left (E := ![e, f]) (α := 0) (γ := 1) (IsLocallyUniform.uniform_fin_two_tuple_of_pair hE) (by decide)
    (Ne.isUnit hb) k) 0

variable {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {a c : ℕ → ℝ → ℝ≥0} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ (n + 1))}

/-- The squared distance under a shear divisible by the prime bounds twice the self-pairing energy of the shifted positive profile gaps. -/
theorem prime_shear_dist_sq_ge_gap_energy (ha : IsBoundedDecreasingDigitProfile (n + 1) a) (hc : IsBoundedDecreasingDigitProfile n c) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    2 * ∑ m ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (a (m + 1) - c m)) (ShuktaAnalysis.restrictToDigitInterval p (a (m + 1) - c m)) ≤
      dist (assemblePrimePowerDigitFiltration S (n + 1) a E₁ ⊞₂ assemblePrimePowerDigitFiltration S (n + 1) c E₂)
        (assemblePrimePowerDigitFiltration S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ assemblePrimePowerDigitFiltration S (n + 1) c E₂) ^ 2 := open Finset in by
  have hp : 3 ≤ p := le_trans (by norm_num) S.seven_le_prime
  obtain ⟨A, hA⟩ := ha.2.1
  set ϱ : ℝ≥0 := A + 1
  have hA' μ : a 0 μ ≤ ϱ := (hA 0 μ).trans le_self_add
  set T := zmodBaseDigit p n ∘ E₂ with hT
  set R := reducedSubspaceHom p n ∘ E₂ with hR
  set V := fun ω => prependPrimeDigit n (T ω) (R ω) with hV
  set L : DigitSampleSpace → ZMod (p ^ (n + 1)) := fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω with hL
  set L' := fun ω => (β : ZMod (p ^ (n + 1))) * E₁ ω + κ * V ω with hL'
  set F : W.M.F := ϱ • kernelPartitionFiltration W T with hF
  set P₁ := assemblePrimePowerDigitFiltration S (n + 1) a E₁
  set P₂ := assemblePrimePowerDigitFiltration S (n + 1) c E₂
  set P₃ := assemblePrimePowerDigitFiltration S (n + 1) a L
  set P₄ := assemblePrimePowerDigitFiltration S (n + 1) a L'
  have hE₁ : IsLocallyUniform E₁ := hE.joint_uniform_fst
  have H₁ := joint_uniform_split_top_digit (n := n) hE
  have H₂ := joint_uniform_sheared_digit_split (n := n) hE β κ
  have H₃ : IsLocallyUniform (commonRefinement E₁ V) := joint_uniform_move_top_digit_to_front (n := n) hE
  have hT₁ : IsLocallyUniform T := H₁.snd
  have hR₁ : IsLocallyUniform R := H₁.joint_uniform_fst.snd
  have hL₁ : IsLocallyUniform L := (WeightedDigitAssembly.joint_uniform_add_left hE β _).joint_uniform_fst
  have hL'₁ : IsLocallyUniform L' := H₂.joint_uniform_fst.joint_uniform_fst
  have Ra := prime_power_digit_replication_family S ha
  have h₁ : IsFixedOverVariable E₁ P₁ := Ra.eqv.idempotent_fixes_image hE₁
  obtain ⟨h₂, e₂⟩ : IsFixedOverVariable R P₂ ∧ P₂ = assemblePrimePowerDigitFiltration S n c R := assemble_prime_power_eq_reduction S hc (Nat.le_succ n) hE.snd
  have h₃ : IsFixedOverVariable L P₃ := Ra.eqv.idempotent_fixes_image hL₁
  have h₄ : IsFixedOverVariable L' P₄ := Ra.eqv.idempotent_fixes_image hL'₁
  have hFT : IsFixedOverVariable T F := ((partitionFiltration_is_equivariant_family (W := W)).eqv.smul ϱ).idempotent_fixes_image hT₁
  have hFn : IsNonpositiveOnFixedPoints F := (partitionFiltration_is_equivariant_family.replication_bound T hT₁).smul ϱ
  have dE : IsDeterminedBy E₁ (commonRefinement E₁ R) := fun _ _ h => congrArg Prod.fst h
  have dR : IsDeterminedBy R (commonRefinement E₁ R) := fun _ _ h => congrArg Prod.snd h
  have dL : IsDeterminedBy L (commonRefinement E₁ R) := prime_shear_factors_through_reduction _ _
  have iT : Indep T (commonRefinement E₁ R) := H₁.indep_generated_of_disjoint_supports.symm
  have hJ : (fun ω => L ω + (κ : ZMod (p ^ (n + 1))) * ((T ω).val : ZMod (p ^ (n + 1)))) = L' := by
    funext ω
    simp only [hL, hL', hV, prependPrimeDigit]
    rw [show (p : ZMod (p ^ (n + 1))) * κ * E₂ ω = κ * ((p : ZMod (p ^ (n + 1))) * E₂ ω) by ring, ← shift_digit_truncation_eq_mul_base]
    grind
  have shift := assemble_box_partition_shift_eq S (fun t : ZMod p => (κ : ZMod (p ^ (n + 1))) * (t.val : ZMod (p ^ (n + 1)))) ha (fun μ _ => hA' μ) hL₁ (H₁.indep_generated_of_disjoint_supports.mono dL fun _ _ h => h)
  rw [hJ] at shift
  have hS : F ⊞₂ (P₃ ⊞₂ P₂) = P₄ ⊞₂ (F ⊞₂ P₂) := by
    rw [(box_dist_assoc_of_indep iT hFn hFT (h₃.mono dL) (h₂.mono dR)).2, cone_box_comm F P₃, ← shift]
    have h1 := (box_dist_assoc_of_indep (H₂.indep_generated_of_disjoint_supports.symm : Indep R (commonRefinement L' T)) ((prime_power_digit_replication_family S ⟨hc.1, hc.2.1, hc.2.2.1, fun m hm => hc.2.2.2 m (by omega)⟩).replication_bound E₂ hE.snd) h₂ (hFT.mono fun _ _ h => congrArg Prod.snd h) (h₄.mono fun _ _ h => congrArg Prod.fst h)).2
    calc (P₄ ⊞₂ F) ⊞₂ P₂ = P₂ ⊞₂ (F ⊞₂ P₄) := by rw [cone_box_comm, cone_box_comm P₄ F]
      _ = (P₂ ⊞₂ F) ⊞₂ P₄ := h1
      _ = P₄ ⊞₂ (F ⊞₂ P₂) := by rw [cone_box_comm, cone_box_comm P₂ F]
  set ϖ : ℕ → ℝ → ℝ≥0 := fun i => if i = 0 then (fun _ => ϱ) else restrictToDigitInterval p (c (i - 1)) with hϖ
  have hϖw : ∀ i, IsDigitWeight p (ϖ i) := by
    rintro (_ | i)
    · simpa [hϖ] using IsDigitWeight.const (p := p) ϱ
    · simpa [hϖ] using is_digit_weight_restrict_bounded hc i
  have hV0 : zmodBaseDigit p 0 ∘ V = T := funext fun ω => first_digit_prepend _ _
  have hJU : IsLocallyUniform fun ω α => ![E₁, V] α ω := IsLocallyUniform.uniform_fin_two_tuple_of_pair H₃
  obtain ⟨𝒦, hCone⟩ := exists_digit_frame_flat D hJU
  have carrylessPairSum : F ⊞₂ weightedDigitFiltration D n (fun i => restrictToDigitInterval p (c i)) R = weightedDigitFiltration D (n + 1) ϖ V := by
    unfold weightedDigitFiltration
    rw [DigitCombination.finset_box_range_succ_head hCone.flat fun i hi => by simpa using hCone.specialFiberSingleDigitFiltration (hϖw i) 1 i hi, hV0]
    congr 1
    · simp only [hF, hϖ, ite_true]
      rw [show (fun _ : ℝ => ϱ) = ϱ • (fun _ : ℝ => (1 : ℝ≥0)) by funext
                                                                  simp,
        SingleDigitFiltrationSystem.smul D (γ := fun _ => 1) (IsDigitWeight.const 1) hT₁]
      rw [show (fun _ : ℝ => (1 : ℝ≥0)) = 1 from rfl, D.one T hT₁]
    · refine finset_box_fold_congr_on fun i _ => ?_
      rw [show zmodBaseDigit p (i + 1) ∘ V = zmodBaseDigit p i ∘ R from funext fun ω => by
        simp only [Function.comp_apply, hV]
        rw [← digit_drop_lowest_digit, drop_first_digit_prepend]]
      simp [hϖ]
  have hRP : IsFixedOverVariable R (assemblePrimePowerDigitFiltration S n c R) := by simp_all
  have n1 : DigitFiltrations.IsReductionCompatible (truncationSumFiltration W (n + 1) V) (F ⊞₂ P₂) (weightedDigitFiltration D (n + 1) ϖ V) := by
    rw [show truncationSumFiltration W (n + 1) V = ((n : ℝ≥0) / ϱ) • F ⊞₂ truncationSumFiltration W n R by
      rw [(truncation_sum_succ H₃.snd).1, hV0, show dropLowestDigit p n ∘ V = R from funext fun ω => drop_first_digit_prepend _ _, hF, smul_smul, div_mul_cancel₀ _ (by positivity : ϱ ≠ 0)],
      e₂, ← carrylessPairSum]
    exact DigitCombination.segment_relation_box_indep_factor (iT.mono (fun _ _ h => h) dR) hFn hFT (truncation_sum_nonnegative_fixed hR₁).2 hRP
      ((weighted_digit_filtration_regular (D := D) (is_digit_weight_restrict_bounded hc)).eqv.idempotent_fixes_image hR₁) ((n : ℝ≥0) / ϱ) (assembled_filtration_dominated_by_model S hc hR₁)
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero n) (Fact.out : p.Prime).one_lt⟩
  set g := !![(β : ZMod (p ^ (n + 1))), (κ : ZMod (p ^ (n + 1))); 0, 1] with hg
  set g₁ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (n + 1))) := !![1, 0; 0, 1] with hg₁
  have r0 : windowLogLinearForm (g 0) ![E₁, V] = L' ∧ windowLogLinearForm (g 1) ![E₁, V] = V ∧ windowLogLinearForm (g₁ 0) ![E₁, V] = E₁ ∧ windowLogLinearForm (g₁ 1) ![E₁, V] = V := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> funext ω <;> simp [windowLogLinearForm, Fin.sum_univ_two, hg, hg₁, hL']
  have h00 : zmodBaseDigit p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by simp [zmodBaseDigit]
  have h01 : zmodBaseDigit p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by simp [zmodBaseDigit, ZMod.val_one]
  have r1 : ∀ i, linearCombinationAtDigit i (g 0) ![E₁, V] = (fun ω => zmodBaseDigit p 0 (β : ZMod (p ^ (n + 1))) * zmodBaseDigit p i (E₁ ω) +
      zmodBaseDigit p 0 (κ : ZMod (p ^ (n + 1))) * zmodBaseDigit p i (V ω)) ∧ linearCombinationAtDigit i (g 1) ![E₁, V] = zmodBaseDigit p i ∘ V ∧
      linearCombinationAtDigit i (g₁ 0) ![E₁, V] = zmodBaseDigit p i ∘ E₁ ∧ linearCombinationAtDigit i (g₁ 1) ![E₁, V] = zmodBaseDigit p i ∘ V := fun i => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> funext ω <;> simp [linearCombinationAtDigit, windowLogLinearForm, Fin.sum_univ_two, hg, hg₁, h00, h01]
  have hFV : IsFixedOverVariable V (F ⊞₂ P₂) := is_fixed_over_variable_box (hFT.mono fun ω ω' h => by simpa [hV, first_digit_prepend] using congrArg (zmodBaseDigit p 0) h)
    (h₂.mono fun ω ω' h => by simpa [hV, drop_first_digit_prepend] using congrArg (dropLowestDigit p n) h)
  set γ : Fin 2 → ℕ → ℝ → ℝ≥0 := ![fun i => restrictToDigitInterval p (a i), ϖ] with hγdef
  have hγ : ∀ α i, IsDigitWeight p (γ α i) := by
    intro α i
    fin_cases α
    · exact is_digit_weight_restrict_bounded ha i
    · exact hϖw i
  have hChainXPrime := substitutionPullback hJU g ((Matrix.isUnit_iff_isUnit_det _).2 (by simp_all)) γ hγ ![P₄, F ⊞₂ P₂]
    (Fin.forall_fin_two.2 ⟨by simp_all, by simp_all⟩)
    (Fin.forall_fin_two.2 ⟨by simpa [r0, hγdef] using assembled_filtration_dominated_by_model S ha hL'₁, by simp_all⟩) hp
  have hChainX := substitutionPullback hJU g₁ ((Matrix.isUnit_iff_isUnit_det _).2 (by simp_all)) γ hγ ![P₁, F ⊞₂ P₂]
    (Fin.forall_fin_two.2 ⟨by simp_all, by simpa [r0] using hFV⟩)
    (Fin.forall_fin_two.2 ⟨by simpa [r0, hγdef] using assembled_filtration_dominated_by_model S ha hE₁, by simp_all⟩) hp
  rw [FiniteDigitModels.finset_box_fold_split_two, FiniteDigitModels.finset_box_fold_split_two] at hChainX hChainXPrime
  simp only [r1, hγdef, Matrix.cons_val_zero, Matrix.cons_val_one] at hChainX hChainXPrime
  set Y := finsetBoxFold (range (n + 1)) (fun i => D.specialFiberSingleDigitFiltration (restrictToDigitInterval p (a i)) (zmodBaseDigit p i ∘ E₁)) ⊞₂
    finsetBoxFold (range (n + 1)) (fun i => D.specialFiberSingleDigitFiltration (ϖ i) (zmodBaseDigit p i ∘ V)) with hY
  set Y' := finsetBoxFold (range (n + 1)) (fun i => D.specialFiberSingleDigitFiltration (restrictToDigitInterval p (a i)) fun ω =>
      zmodBaseDigit p 0 (β : ZMod (p ^ (n + 1))) * zmodBaseDigit p i (E₁ ω) + zmodBaseDigit p 0 (κ : ZMod (p ^ (n + 1))) * zmodBaseDigit p i (V ω)) ⊞₂
    finsetBoxFold (range (n + 1)) (fun i => D.specialFiberSingleDigitFiltration (ϖ i) (zmodBaseDigit p i ∘ V)) with hY'
  obtain ⟨B, hB⟩ := IsLocallyUniform.exists_block_of_uniform hJU
  obtain ⟨oppositeFiltration, opposite_pairs, -, -, -, dictionaryKeyBits⟩ := frame_truncation_has_opposite (W := W) hJU hB
  have hRightSummandCompatible : IsBoxCone {x | ValuedFiltration.IsSplitAlongFiltration (frameTruncationSum W (n + 1) ![E₁, V]) oppositeFiltration x} :=
    ⟨by simpa using opposite_pairs.is_split_along_smul opposite_pairs.is_split_along_opposite_left 0, fun c _ hx => opposite_pairs.is_split_along_smul hx c, fun _ hx _ hy => opposite_pairs.is_split_along_box hx hy⟩
  have hM : ∀ i < n + 1, ∀ (δ : ℝ → ℝ≥0), IsDigitWeight p δ → ∀ f : DigitSampleSpace → ZMod p, IsLocallyUniform f →
      IsDeterminedBy f (fun ω α => zmodBaseDigit p i (![E₁, V] α ω)) →
      ValuedFiltration.IsSplitAlongFiltration (frameTruncationSum W (n + 1) ![E₁, V]) oppositeFiltration (D.specialFiberSingleDigitFiltration δ f) :=
    fun i hi δ hδ f hf hfo => dictionaryKeyBits i hi _ (((D.is_equivariant_replication_family hδ).eqv.idempotent_fixes_image hf).mono hfo)
  have hU : ∀ i < n + 1, IsLocallyUniform (commonRefinement (zmodBaseDigit p i ∘ E₁) (zmodBaseDigit p i ∘ V)) := fun i hi => joint_uniform_digit_pair H₃ hi
  have hPairOrthShifted := hRightSummandCompatible.finsetBoxFold (s := range (n + 1)) (u := fun i => D.specialFiberSingleDigitFiltration (ϖ i) (zmodBaseDigit p i ∘ V)) fun i hi => hM i (mem_range.1 hi) _ (hϖw i) _ (hU i (mem_range.1 hi)).snd fun ω ω' h => by simpa using congrFun h 1
  calc _ = dist Y Y' ^ 2 := by
        rw [show dist Y Y' ^ 2 = _ from digit_shear_box_dist_sq D H₃ (first_digit_of_unit_ne_zero β) (first_digit_of_unit_ne_zero κ) (is_digit_weight_restrict_bounded ha) hϖw,
          SingleDigitFiltrationSystem.digit_measure_eq_logDigitMeasure D hp, sum_range_succ', mul_sum]
        have h0 : ∫ μ, ((restrictToDigitInterval p (a 0) μ - ϖ 0 μ : ℝ≥0) : ℝ) ^ 2 ∂logDigitMeasure p = 0 := by
          have : ∀ μ, restrictToDigitInterval p (a 0) μ - ϖ 0 μ = 0 := fun μ =>
            tsub_eq_zero_of_le ((Set.indicator_le_self _ _ μ).trans (hA' μ))
          simp [this]
        rw [h0, mul_zero, add_zero]
        refine sum_congr rfl fun m _ => ?_
        congr 1
        unfold digitWeightPairing
        congr 1
        funext μ
        simp only [hϖ, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        by_cases h : μ ∈ openDigitInterval p
        · simp [restrictToDigitInterval, Set.indicator_of_mem h, sq]
        · simp [restrictToDigitInterval, Set.indicator_of_notMem h]
    _ ≤ dist (P₁ ⊞₂ (F ⊞₂ P₂)) (P₄ ⊞₂ (F ⊞₂ P₂)) ^ 2 := pow_le_pow_left₀ dist_nonneg ((show commonRayDistance (frameTruncationSum W (n + 1) ![E₁, V]) (P₁ ⊞₂ (F ⊞₂ P₂)) (P₄ ⊞₂ (F ⊞₂ P₂)) = dist Y Y' by
    rw [hChainX.ray_dist_eq_transport_dist, ray_dist_comm, hChainXPrime.ray_dist_eq_transport_dist, ray_dist_comm]
    exact ray_dist_eq_dist_of_compatible opposite_pairs
      (opposite_pairs.is_split_along_box (hRightSummandCompatible.finsetBoxFold fun i hi => hM i (mem_range.1 hi) _ (is_digit_weight_restrict_bounded ha i) _
        (hU i (mem_range.1 hi)).joint_uniform_fst fun ω ω' h => by simpa using congrFun h 0) hPairOrthShifted)
      (opposite_pairs.is_split_along_box (hRightSummandCompatible.finsetBoxFold fun i hi => hM i (mem_range.1 hi) _ (is_digit_weight_restrict_bounded ha i) _
        (uniform_field_combo_of_left_ne_zero (hU i (mem_range.1 hi)) (first_digit_of_unit_ne_zero β) _) fun ω ω' h => by
          have h0 := congrFun h 0
          have h1 := congrFun h 1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
          grind) hPairOrthShifted)) ▸ ray_dist_le_dist _ _ _) 2
    _ = dist (P₁ ⊞₂ P₂) (P₃ ⊞₂ P₂) ^ 2 := by
      rw [← hS, (box_dist_assoc_of_indep hE.indep_generated_of_disjoint_supports (Ra.replication_bound E₁ hE₁) h₁ (hFT.mono fun _ _ h => by simp [T, h]) (h₂.mono fun _ _ h => by simp [R, h])).2,
        cone_box_comm P₁ F, ← (box_dist_assoc_of_indep iT hFn hFT (h₁.mono dE) (h₂.mono dR)).2,
        (box_dist_assoc_of_indep iT hFn hFT (is_fixed_over_variable_box (h₁.mono dE) (h₂.mono dR)) (is_fixed_over_variable_box (h₃.mono dL) (h₂.mono dR))).1]

end ShuktaAnalysis.PrimeDigitShears
end
end
end

section
@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations

variable {Γ Δ : Type}

/-- A predictor with bounded disagreement and alphabet size gives a squared-modulus bound on conditional entropy. -/
theorem conditional_entropy_le_modulus_sq {X : DigitSampleSpace → Γ} {X' : DigitSampleSpace → Δ} (hX : Loc X) (hX' : Loc X') (φ : Δ → Γ) (t : Finset Γ)
    (ht : ∀ o, X o ∈ t) {τ h : ℝ} (hτ : 0 ≤ τ) (hπ : (uniformEventProb fun o => X o ≠ φ (X' o)) ≤ τ)
    (hh : Real.log t.card ≤ h) : √(H (commonRefinement X X') - H X') ≤ entropyMismatchRadius τ h := by
  have h0 := DigitProbability.uniform_event_prob_nonneg fun o => X o ≠ φ (X' o)
  obtain ⟨I, hI, hI'⟩ := DigitProbability.tight_of_eventual_support_bound hX hX'
  have hp := DigitProbabilityLemmas.depends_on_pair_same_set hI hI'
  refine Real.sqrt_le_sqrt (le_trans ?_ (add_le_add ((bin_entropy_le_three_mul_rpow h0 (DigitProbability.finite_entropy_formula _)).trans (by gcongr))
    (mul_le_mul hπ hh (Real.log_nonneg (by exact_mod_cast Finset.card_pos.2 ⟨_, ht fun _ => 0⟩)) hτ)))
  erw [DigitProbabilityLemmas.entropy_eq_finite_coordinate_entropy hp, DigitProbabilityLemmas.entropy_eq_finite_coordinate_entropy hI',
    DigitProbabilityLemmas.prob_comp_eq_finite_uniform_prob hp fun q => q.1 ≠ φ q.2]
  exact SharedLabelAssignment.cond_entropy_le_fano_of_range_subset (X ∘ extendFromDenseImage I) (X' ∘ extendFromDenseImage I) φ t fun _ => ht _

/-- Two predictors with bounded disagreement give a distance bound between their associated partition filtrations. -/
theorem partition_dist_le_of_two_predictors {K : Type} [Field K] (W : FilteredSubspaceSystem K) {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Loc Z)
    (hZ' : Loc Z') (f : Δ → Γ) (g : Γ → Δ) (s : Finset Γ) (s' : Finset Δ) (hs : ∀ o, Z o ∈ s)
    (hs' : ∀ o, Z' o ∈ s') {τ h : ℝ} (hMismatchToleranceNonneg : 0 ≤ τ) (hf : (uniformEventProb fun o => Z o ≠ f (Z' o)) ≤ τ)
    (hg : (uniformEventProb fun o => Z' o ≠ g (Z o)) ≤ τ) (hh : Real.log s.card ≤ h) (hh' : Real.log s'.card ≤ h) :
    dist (kernelPartitionFiltration W Z) (kernelPartitionFiltration W Z') ≤ 2 * entropyMismatchRadius τ h := by
  have h2 := conditional_entropy_le_modulus_sq hZ' integerNodeProjectiveConv g s' hs' hMismatchToleranceNonneg hg hh'
  rw [show H (commonRefinement Z' Z) = H (commonRefinement Z Z') from
    le_antisymm (entropy_le_of_fiber_imp (DigitProbability.loc_map_pair integerNodeProjectiveConv hZ' Prod.mk) fun _ _ h => by simp_all)
      (entropy_le_of_fiber_imp (DigitProbability.loc_map_pair hZ' integerNodeProjectiveConv Prod.mk) fun _ _ h => by simp_all)] at h2
  linarith [dist_partition_le_joint_entropy (W := W) integerNodeProjectiveConv hZ', conditional_entropy_le_modulus_sq integerNodeProjectiveConv hZ' f s hs hMismatchToleranceNonneg hf hh]
end ShuktaAnalysis
end
end
end

section
@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations






/-- The alphabet product indexed by the standard finite coordinate set has cardinality equal to the base size times the squared auxiliary size. -/
theorem card_rich_index_alphabet_product {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') :
    Fintype.card ((m : tripleTensorSupport H N') → Fin (AlphabetFamily.size (m : RichIndex))) = H * (N' * N') := open Finset in by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [prod_coe_sort (tripleTensorSupport H N') fun m => AlphabetFamily.size m]
  unfold tripleTensorSupport
  rw [prod_insert (by
      rw [mem_insert, mem_singleton]
      rintro (h | h) <;> have := congrArg (Prod.snd : ℕ × ℕ → ℕ) h <;> simp [digitCoordinate] at this),
    prod_insert (by
      tauto), prod_singleton]
  have e0 : AlphabetFamily.size (digitCoordinate H 0) = H := by show H - 2 + 2 = H
                                                                omega
  have e1 : AlphabetFamily.size (digitCoordinate N' 1) = N' := by show N' - 2 + 2 = N'
                                                                  omega
  aesop



end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W}

/-- Every integer shear of the coordinate pair gives a digit box sum within the specified tolerance of the finite-coordinate filtration cone. -/
def HasLocalShearApproximation (S : FiltrationMatrixInput D) (n : ℕ) (I₀ : Finset RichIndex) (E : Fin 2 → DigitSampleSpace → ZMod (p ^ n)) (η ϱ : ℝ) : Prop :=
  ∀ a c : ℕ → ℝ → ℝ≥0, IsBoundedDecreasingDigitProfile n a → IsBoundedDecreasingDigitProfile n c → (∀ i μ, (a i μ : ℝ) ≤ ϱ) → (∀ i μ, (c i μ : ℝ) ≤ ϱ) →
    ∀ v : ℤ, IsDigitSupportApproximation I₀ η (assemblePrimePowerDigitFiltration S n a (fun o => E 0 o + (v : ZMod (p ^ n)) * E 1 o) ⊞₂ assemblePrimePowerDigitFiltration S n c (E 1))

theorem closed_ball_nonempty_closed_convex {X : Type*} [MetricSpace X] [CompleteCAT0Space X] (x : X) {r : ℝ} (hr : 0 ≤ r) :
    CompleteCAT0Space.IsNonemptyClosedGeodesicConvex (Metric.closedBall x r) := by
  refine ⟨Metric.isClosed_closedBall, fun y hy z hz t ht => ?_, x, Metric.mem_closedBall_self hr⟩
  rw [Metric.mem_closedBall, dist_comm] at hy hz ⊢
  nlinarith [CompleteCAT0Space.dist_sq_geodesic_interpolate_le y z x ht, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hy 2) (sub_nonneg.2 ht.2),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hz 2) ht.1, mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg (dist y z))]

/-- A local prime-power variable that is rarely nonzero has entropy bounded by a binary entropy term and a support-size term. -/
theorem entropy_le_of_small_nonzero_prob {n : ℕ} {errorTerm : DigitSampleSpace → ZMod (p ^ n)} (hD : Loc errorTerm) {τ : ℝ} (hτ : τ ≤ 1 / 8)
    (hq : uniformEventProb (fun o => errorTerm o ≠ 0) ≤ 4 * τ) :
    H errorTerm ≤ Real.binEntropy (4 * τ) + 4 * τ * (n * Real.log p) := by
  have h := entropy_le_of_prob_ne_constant hD (0 : ZMod (p ^ n))
  have hScalarSignOrAnnihilation : 0 ≤ uniformEventProb (fun o => errorTerm o ≠ 0) := DigitProbability.uniform_event_prob_nonneg _
  have hcard : Real.log (Fintype.card (ZMod (p ^ n)) : ℝ) = n * Real.log p := by
    simp
  have hmono :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hScalarSignOrAnnihilation, by linarith⟩ ⟨by linarith, by linarith⟩ hq
  have log_node_abs_le_sq : 0 ≤ (n : ℝ) * Real.log p :=
    by positivity
  nlinarith

/-- A local coordinate coupling provides a uniform approximation bound for all integer shears of bounded digit profiles. -/
theorem local_shear_approx_of_coupling (S : FiltrationMatrixInput D) {n : ℕ} {I₀ : Finset RichIndex} {V : Fin 2 → DigitSampleSpace → ℤ}
    (hV : ∀ i, DependsOn (V i) (I₀ : Set RichIndex)) {E : Fin 2 → DigitSampleSpace → ZMod (p ^ n)} {τ : ℝ} (hE : IsApproximateUniformResidueFamily τ E V)
    (hτ : τ ≤ 1 / 8) {ϱ : ℝ} (hShiftNonneg : 0 ≤ ϱ) :
    HasLocalShearApproximation S n I₀ E (8 * ϱ * Real.sqrt (Real.binEntropy (4 * τ) + 4 * τ * (n * Real.log p))) ϱ := open Finset in by
  intro a c ha hc hab hcb v
  have hP : IsLocallyUniform (commonRefinement (E 0) (E 1)) := DigitProbabilityLemmas.locally_uniform_comp_equiv hE.1 (finTwoArrowEquiv _)
  set L := fun o => E 0 o + (v : ZMod (p ^ n)) * E 1 o with scalarOrMapDef
  have hL : IsLocallyUniform L := (hP.joint_uniform_add_fiberwise fun y => (v : ZMod (p ^ n)) * y).joint_uniform_fst
  have hRealTermsNonneg : IsLocallyUniform (E 1) := hP.snd
  set B := Real.binEntropy (4 * τ) + 4 * τ * (n * Real.log p)
  have hShiftNonnegAlt : ((ϱ.toNNReal : ℝ≥0) : ℝ) = ϱ := Real.coe_toNNReal _ hShiftNonneg
  have hWeightNonneg : 0 ≤ τ := le_trans (DigitProbability.uniform_event_prob_nonneg _) (hE.2 0)
  have hConjugatedMem : ∀ g : DigitRenamingGroup, renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀ → ∀ α,
      uniformEventProb (fun o => E α o ≠ renameDigits g (E α) o) ≤ 2 * τ := by
    intro g hg α
    have hV' :=
      congrFun (DigitProjectionLemmas.rename_eq_of_fixes_determining_variable (DigitProjectionLemmas.determined_by_restrict_of_depends_on (hV α)) hg)
    have hloc : Loc (fun o => E α o ≠ reduceIntVariable (p ^ n) (V α) o) :=
      DigitProbability.loc_map_pair ((locally_uniform_pi_iff.1 hE.1).1 α).1 ⟨I₀, hV α⟩ (fun x y => x ≠ (y : ZMod (p ^ n)))
    have hC : uniformEventProb (fun o => renameDigits g (E α) o ≠ reduceIntVariable (p ^ n) (V α) o) =
        uniformEventProb (fun o => E α o ≠ reduceIntVariable (p ^ n) (V α) o) := by
      rw [← digit_event_prob_rename g hloc]
      congr 1
      grind [reduceIntVariable]
    calc uniformEventProb (fun o => E α o ≠ renameDigits g (E α) o)
        ≤ uniformEventProb (fun o => E α o ≠ reduceIntVariable (p ^ n) (V α) o) + uniformEventProb (fun o => renameDigits g (E α) o ≠ reduceIntVariable (p ^ n) (V α) o) :=
          DigitProbability.eventProb_le_add_of_covered fun o h1 h2 h3 => h3 ((not_not.1 h1).trans (not_not.1 h2).symm)
      _ ≤ 2 * τ := by linarith [hE.2 α]
  have hIndexedEstimate : ∀ {b : ℕ → ℝ → ℝ≥0}, IsBoundedDecreasingDigitProfile n b → (∀ i μ, (b i μ : ℝ) ≤ ϱ) →
      ∀ {F F' : DigitSampleSpace → ZMod (p ^ n)}, IsLocallyUniform F → IsLocallyUniform F' → uniformEventProb (fun o => F o - F' o ≠ 0) ≤ 4 * τ →
      dist (assemblePrimePowerDigitFiltration S n b F) (assemblePrimePowerDigitFiltration S n b F') ≤ 4 * ϱ * √B := by
    intro b hb hUpperProfileInitialBound F F' hF hF' hq
    have h := dist_bound_of_difference_entropy (Cone.prime_power_digit_replication_family S hb).eqv (app_le_app_iff_of_order_reflecting.1 (Cone.assemble_le_smul_partition S hb fun μ _ => by
        rw [← NNReal.coe_le_coe, hShiftNonnegAlt]
        simp_all)) hF hF'
    rw [hShiftNonnegAlt] at h
    linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (entropy_le_of_small_nonzero_prob (DigitProbability.loc_map_pair hF.1 hF'.1 fun x y => x - y) hτ hq))
      (by linarith : (0 : ℝ) ≤ 4 * ϱ)]
  have hNormOrOrbitWitness : ∀ g : DigitRenamingGroup, renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀ →
      dist (assemblePrimePowerDigitFiltration S n a L ⊞₂ assemblePrimePowerDigitFiltration S n c (E 1)) (g • (assemblePrimePowerDigitFiltration S n a L ⊞₂ assemblePrimePowerDigitFiltration S n c (E 1))) ≤
        8 * ϱ * √B := by
    intro g hg
    have h0 := hConjugatedMem g hg 0
    have h1 := hConjugatedMem g hg 1
    rw [smul_box_eq, (Cone.prime_power_digit_replication_family S ha).eqv g L hL, (Cone.prime_power_digit_replication_family S hc).eqv g (E 1) hRealTermsNonneg]
    have := hIndexedEstimate hc hcb hRealTermsNonneg (hRealTermsNonneg.renameDigits g) ((DigitProbabilityLemmas.fin_prob_congr fun o => sub_ne_zero).trans_le (by linarith))
    exact (dist_box_le_sum_dist _ _ _ _).trans (by linarith [hIndexedEstimate ha hab hL (hL.renameDigits g) (by
      calc uniformEventProb (fun o => L o - renameDigits g L o ≠ 0)
          ≤ uniformEventProb (fun o => E 0 o ≠ renameDigits g (E 0) o) + uniformEventProb (fun o => E 1 o ≠ renameDigits g (E 1) o) :=
            DigitProbability.eventProb_le_add_of_covered fun o hReindexedWeightCondition hNormalizationStep h => h (by
              simp_all)
        _ ≤ 4 * τ := by linarith)])
  have hEtaPos : 0 ≤ 8 * ϱ * √B := by positivity
  obtain ⟨J, shift_scale_tendsto_atTop⟩ := hE.1.1
  have hJ' : DependsOn (fun o α => E α o) ((I₀ ∪ J : Finset RichIndex) : Set RichIndex) :=
    shift_scale_tendsto_atTop.mono (coe_subset.2 subset_union_right)
  have hmem := StabilizerProjection.proj_stabilizer_mem_of_orbit_mem (I₀ := ∅) (disjoint_empty_right _)
    ((DigitProjectionLemmas.depends_on_restrict_digit_coordinates I₀).mono (coe_subset.2 subset_union_left)) ((fixed_off_is_closed_cone (X := W.M.F) (I₀ ∪ J)).1.box _ (((Cone.prime_power_digit_replication_family S ha).eqv.idempotent_fixes_image hL).fixed_off_of_depends_on (fun x y hxy => by
    have h := congrArg (fun e => e 0 + (v : ZMod (p ^ n)) * e 1) (hJ' hxy)
    simpa [scalarOrMapDef] using h)) _
      (((Cone.prime_power_digit_replication_family S hc).eqv.idempotent_fixes_image hRealTermsNonneg).fixed_off_of_depends_on fun x y hxy => congrFun (hJ' hxy) 1))
    (closed_ball_nonempty_closed_convex _ hEtaPos) (fun g _ hg _ _ => by
      rw [Metric.mem_closedBall, dist_comm]
      exact hNormOrOrbitWitness g hg)
  exact (dist_comm _ _).trans_le hmem

end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense]
variable {I₀ : Finset RichIndex} {G : Subgroup DigitRenamingGroup} [Fintype G] {s : OnePoint (ZMod p)} {t : ℝ≥0} {w : FrobeniusFamilyFiltration p W.M}

/-- The mean endpoint score is bounded above by the midpoint score plus an error from the support tolerance. -/
theorem mean_support_score_le_mid_score (hG : ∀ g ∈ G, renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) {η : ℝ} {u u' : W.M.F} (hu : IsDigitSupportApproximation I₀ η u)
    (hu' : IsDigitSupportApproximation I₀ η u') (θ : ℝ≥0) :
    (supportComplementSlopeAverage I₀ G s t w θ u + supportComplementSlopeAverage I₀ G s t w θ u') / 2 ≤
      supportComplementSlopeAverage I₀ G s t w θ (mid u u') + 2 * η * (t * radialNorm w) := by
  have hv := EntropyProjection.stabilizer_fixed_project (restrictDigitCoordinates I₀) u
  have hv' := EntropyProjection.stabilizer_fixed_project (restrictDigitCoordinates I₀) u'
  set v := projFixedOverVariable (restrictDigitCoordinates I₀) u
  set v' := projFixedOverVariable (restrictDigitCoordinates I₀) u'
  have hu0 : dist u v ≤ η := hu
  have hu1 : dist u' v' ≤ η := hu'
  have hm : IsFixedOverVariable (restrictDigitCoordinates I₀) (mid v v') :=
    (IsBoxCone.is_nonempty_closed_geodesic_convex (fixed_over_variable_is_closed_cone _).1 (fixed_over_variable_is_closed_cone _).2).convex v hv v' hv' (1 / 2) ⟨by norm_num, by norm_num⟩
  have h3 : (supportComplementSlopeAverage I₀ G s t w θ v + supportComplementSlopeAverage I₀ G s t w θ v') / 2 ≤
      supportComplementSlopeAverage I₀ G s t w θ (mid v v') := by
    have hmid : mid v v' ⊞₂ θ • digitSupportComplement W I₀ = mid (v ⊞₂ θ • digitSupportComplement W I₀) (v' ⊞₂ θ • digitSupportComplement W I₀) := by
      simpa only [one_smul] using mid_box_translated_support_eq (W := W) (hG 1 G.one_mem) hv hv' θ
    rw [support_slope_average_eq_orbit_average hG hv θ, support_slope_average_eq_orbit_average hG hv' θ, support_slope_average_eq_orbit_average hG hm θ, hmid]
    unfold CompleteCAT0Space.mid
    linarith [geodesic_concave_orbit_slope_average (G := G) (s := s) (t := t) (w := w) (v ⊞₂ θ • digitSupportComplement W I₀)
      (v' ⊞₂ θ • digitSupportComplement W I₀) (1 / 2) ⟨by norm_num, by norm_num⟩]
  have h5 : dist (mid v v') (mid u u') ≤ η := by
    rw [mid_eq_half_smul_box, mid_eq_half_smul_box, dist_scale_cone_points]
    push_cast
    linarith [dist_box_le_sum_dist v v' u u', dist_comm v u, dist_comm v' u']
  have hL : 0 ≤ (t : ℝ) * radialNorm w := mul_nonneg t.2 (radial_norm_nonneg w)
  have k := support_slope_average_sub_le_dist (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) θ
  linarith [k u v, k u' v', k (mid v v') (mid u u'), mul_le_mul_of_nonneg_left hu0 hL, mul_le_mul_of_nonneg_left hu1 hL, mul_le_mul_of_nonneg_left h5 hL]

/-- Adding half the support partition and shifting the score parameter increases the score by at most the support error. -/
theorem support_score_half_step_le (hG : ∀ g ∈ G, renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) {η : ℝ} {u : W.M.F} (hu : IsDigitSupportApproximation I₀ η u)
    (e : ℝ≥0) :
    supportComplementSlopeAverage I₀ G s t w (1 / 2 + e) (u ⊞₂ (1 / 2 : ℝ≥0) • kernelPartitionFiltration W (restrictDigitCoordinates I₀)) ≤
      supportComplementSlopeAverage I₀ G s t w e u + 2 * η * (t * radialNorm w) := by
  set v := projFixedOverVariable (restrictDigitCoordinates I₀) u
  set q := (1 / 2 : ℝ≥0) • kernelPartitionFiltration W (restrictDigitCoordinates I₀) with hq
  have e1 : supportComplementSlopeAverage I₀ G s t w (1 / 2 + e) (v ⊞₂ q) = supportComplementSlopeAverage I₀ G s t w e v :=
    Finset.expect_congr rfl fun g _ => by rw [hq, half_partition_box_cancel_support (hG g g.2) (EntropyProjection.stabilizer_fixed_project (restrictDigitCoordinates I₀) u) e]
  have hd := dist_box_le_sum_dist u q v q
  rw [dist_self, add_zero] at hd
  have hL : 0 ≤ (t : ℝ) * radialNorm w := mul_nonneg t.2 (radial_norm_nonneg w)
  have k := support_slope_average_sub_le_dist (I₀ := I₀) (G := G) (s := s) (t := t) (w := w)
  linarith [k (1 / 2 + e) (u ⊞₂ q) (v ⊞₂ q), k e v u, mul_le_mul_of_nonneg_left (hd.trans hu) hL, mul_le_mul_of_nonneg_left ((dist_comm v u).trans_le hu) hL]

/-- A support-controlled filtration score is bounded using its Fourier pairing and projection error. -/
theorem support_score_le_fourier_pairing (hG : ∀ g ∈ G, renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) {η : ℝ} {u : W.M.F} (hu : IsFixedOverFiniteDigits u)
    (hη : IsDigitSupportApproximation I₀ η u) (e : ℝ≥0) (hx : IsDigitSupportApproximation I₀ η (Shukta.DigitFiltrations.restrictToDigitInterval W e u))
    (hpr : dist (Lift.projectSubgroupFixedPoints G (projFixedOverVariable (restrictDigitCoordinates I₀) u ⊞₂ e • digitSupportComplement W I₀)) (projFixedOverVariable (restrictDigitCoordinates I₀) (projFixedOverVariable (restrictDigitCoordinates I₀) u ⊞₂ e • digitSupportComplement W I₀)) ≤ η) :
    supportComplementSlopeAverage I₀ G s t w e u ≤ CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p s) (t • Shukta.DigitFiltrations.restrictToDigitInterval W e u) w + 5 * η * (t * radialNorm w) := by
  have hv := EntropyProjection.stabilizer_fixed_project (restrictDigitCoordinates I₀) u
  set v := projFixedOverVariable (restrictDigitCoordinates I₀) u
  have hDecompositionEq : Shukta.DigitFiltrations.restrictToDigitInterval W e v = projFixedOverVariable (restrictDigitCoordinates I₀) (v ⊞₂ e • digitSupportComplement W I₀) := by
    rw [threshold_indicator_eq_Ioc_difference (DigitProbabilityLemmas.realizes_base_block_iff_ker_eq.2 (ker_restrict_digit_coordinates I₀)) hv e]
    simp [DigitBlock.negateInput, DigitBlock.replicatedSupport]
  have h5 : orbitSlopeAverage G s t w (projFixedOverVariable (restrictDigitCoordinates I₀) (v ⊞₂ e • digitSupportComplement W I₀)) =
      CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p s) (t • Shukta.DigitFiltrations.restrictToDigitInterval W e v) w := by
    rw [← hDecompositionEq]
    unfold orbitSlopeAverage
    simp only [fun g : G => (restrict_fixed_by_local_variable (DigitProbabilityLemmas.local_restrict_digit_coordinates I₀) hv e) g (hG g g.2)]
    simp
  have hT := CompletedFamilyFiltration.slope_pairing_sub_le_dist_mul_norm w (primePointEmbedding (K := PrimeFieldClosure p) p s)
    (t • Shukta.DigitFiltrations.restrictToDigitInterval W e v) (t • Shukta.DigitFiltrations.restrictToDigitInterval W e u)
  rw [dist_scale_cone_points] at hT
  have hL : 0 ≤ (t : ℝ) * radialNorm w := mul_nonneg t.2 (radial_norm_nonneg w)
  linarith [support_slope_average_sub_le_dist (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) e u v, support_slope_average_eq_orbit_average (s := s) (t := t) (w := w) hG hv e,
    orbit_slope_average_le_at_lift (G := G) (s := s) (t := t) (w := w) (v ⊞₂ e • digitSupportComplement W I₀),
    orbit_slope_average_sub_le_dist (G := G) (s := s) (t := t) (w := w) (Lift.projectSubgroupFixedPoints G (v ⊞₂ e • digitSupportComplement W I₀))
      (projFixedOverVariable (restrictDigitCoordinates I₀) (v ⊞₂ e • digitSupportComplement W I₀)),
    mul_le_mul_of_nonneg_left hη hL, mul_le_mul_of_nonneg_left hpr hL, mul_le_mul_of_nonneg_left ((dist_restrict_le_of_finite_support (IsFixedOverVariable.fixed_over_finite_digits_of_local hv (DigitProbabilityLemmas.local_restrict_digit_coordinates I₀)) hu e).trans
    ((dist_comm v u).trans_le hη)) hL, mul_nonneg hL (dist_nonneg.trans hη)]
end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone

variable (w : ShuktaAnalyticData)


theorem uniform_coordinate_of_joint_uniform {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {E : σ → DigitSampleSpace → ZMod m}
    (hE : IsLocallyUniform fun ω α => E α ω) (α : σ) : IsLocallyUniform (E α) := (locally_uniform_pi_iff.1 hE).1 α


theorem finset_box_sum_const_zero {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {ι : Type} (s : Finset ι) :
    finsetBoxFold s (fun _ => (0 : X)) = 0 := finset_box_fold_eq_zero fun _ _ => rfl

theorem Core.level_slice_finset_box_sum {K : Type} [Field K] {W : FilteredSubspaceSystem K} (c : Core W) {ι : Type} (s : Finset ι)
    (u : ι → c.W'.M.F) : c.levelSliceRel (finsetBoxFold s u) = finsetBoxFold s fun i => c.levelSliceRel (u i) := by
  unfold finsetBoxFold
  induction s.toList <;> simp_all [c.core_map_zero, c.core_map_box]

theorem joint_uniform_implies_independent {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {E : σ → DigitSampleSpace → ZMod m}
    (hE : IsLocallyUniform fun ω α => E α ω) : IsIndependentDigitFamily E := (locally_uniform_pi_iff.1 hE).2

/-- The box sum of selected special-fiber digit filtrations equals the full sum when every omitted profile is zero. -/
theorem ShuktaAnalyticData.special_fiber_box_sum_eq_full {σ : Type} [Fintype σ] [DecidableEq σ] {ι : Type} [DecidableEq ι]
    (P : Nat.Primes) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (ha : ∀ α, IsBoundedDecreasingDigitProfile n (a α))
    (E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : IsLocallyUniform fun ω α => E α ω) (s : Finset ι) (e : ι → σ)
    (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0) :
    finsetBoxFold s (fun i => w.specialFiberDigitFiltration P n (a (e i)) (E (e i))) = finsetBoxFold Finset.univ fun α => w.specialFiberDigitFiltration P n (a α) (E α) := open Finset in by
  by_cases h7 : 7 ≤ (P : ℕ)
  · simp [ShuktaAnalyticData.specialFiberDigitFiltration, dif_pos h7]
    rw [← Core.level_slice_finset_box_sum, ← Core.level_slice_finset_box_sum]
    congr 1
    have hu := (locally_uniform_pi_iff.1 hE).1
    set u := fun α => assemblePrimePowerDigitFiltration (w.sys P h7) n (a α) (E α)
    have R α := Cone.prime_power_digit_replication_family (w.sys P h7) (ha α)
    obtain ⟨K, hK, hm, -⟩ := exists_flat_cone_of_indep_family (locally_uniform_pi_iff.1 hE).2 (x := u) fun α =>
      ⟨(R α).replication_bound _ (hu α), (R α).eqv.idempotent_fixes_image (hu α)⟩
    refine hK.ext (hK.finset_box_fold_mem_cone fun i _ => hm _) (hK.finset_box_fold_mem_cone fun i _ => hm i) fun z hz => ?_
    rw [hK.pairing_finset_box_fold (u := fun i => u (e i)) hz fun i _ => hm _, hK.pairing_finset_box_fold hz fun i _ => hm i,
      ← sum_image (f := fun α => conePairing z (u α)) he]
    refine sum_subset (subset_univ _) fun α _ hα => ?_
    rw [show u α = 0 by simp [u, ha0 α fun i hi h => hα (mem_image.2 ⟨i, hi, h⟩)]
                        exact Cone.assemble_prime_power_zero_profile (w.sys P h7) (hu α),
      cone_pairing_zero_right]
  · simp [ShuktaAnalyticData.specialFiberDigitFiltration, dif_neg h7, finset_box_sum_const_zero]
end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.ProjectiveNodeScores
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis Classical

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Sums the digit profiles of all sample indices that have a given class. -/
def pushDigitProfiles (A : ι → ℕ → ℝ → ℝ≥0) (x : ι → OnePoint (ZMod p)) (v : OnePoint (ZMod p)) : ℕ → ℝ → ℝ≥0 :=
  fun m μ => ∑ i, if x i = v then A i m μ else 0

private theorem continuous_limit_score N :
    Continuous fun ω : OnePoint (ZMod p) → ℝ≥0 => limitScore N ω := by
  refine (LipschitzWith.of_dist_le_mul (K := (N.card : ℝ≥0)) fun ω ω' => ?_).continuous
  calc |(limitScore N ω : ℝ) - limitScore N ω'| ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := abs_limit_score_sub_le N ω ω'
    _ ≤ ∑ v ∈ N, dist ω ω' := Finset.sum_le_sum fun v _ => dist_le_pi_dist ω ω' v
    _ = (N.card : ℝ≥0) * dist ω ω' := by simp

private theorem measurable_scores (N : Finset (OnePoint (ZMod p))) g
    (m : ℕ) (hg : ∀ v, Measurable (g v m)) :
    Measurable (fun μ => Cone.scaledLimitDigitScore N g m μ) ∧ Measurable fun μ => Cone.scaledDiagonalScore N g m μ := ⟨measurable_real_toNNReal.mul ((continuous_limit_score N).measurable.comp
    (measurable_pi_iff.mpr fun v => (hg v).div measurable_real_toNNReal)), measurable_real_toNNReal.comp ((Finset.measurable_sum _ fun v _ =>
      (measurable_const.mul ((hg v).coe_nnreal_real.min measurable_id)).sub (hg v).coe_nnreal_real).sub (measurable_const.mul measurable_id))⟩

/-- The difference of squared digit scores at a positive slope is the squared slope times the normalized weight score gap. -/
private theorem digit_score_gap_eq_scaled_weight_gap B (m : ℕ) {μ : ℝ} (hμ : 0 < μ) (x : ι → OnePoint (ZMod p)) :
    (Cone.scaledLimitDigitScore (sampleClassImage x) (pushDigitProfiles B x) m μ : ℝ) ^ 2 -
        (Cone.scaledDiagonalScore (sampleClassImage x) (pushDigitProfiles B x) m μ : ℝ) ^ 2 =
      μ ^ 2 * squaredNormExcess (fun i => B i m μ / μ.toNNReal) x := open Finset in by
  have hc := Real.coe_toNNReal _ hμ.le
  have hp : push (fun i => B i m μ / μ.toNNReal) x = fun v => pushDigitProfiles B x v m μ / μ.toNNReal := by
    funext v
    simp [pushDigitProfiles, sum_div]
    refine sum_congr rfl fun i _ => ?_
    aesop
  have h2 : (Cone.scaledDiagonalScore (sampleClassImage x) (pushDigitProfiles B x) m μ : ℝ) =
      μ * max (diagonalLimitScore (sampleClassImage x) (push (fun i => B i m μ / μ.toNNReal) x)) 0 := by
    simp only [Cone.scaledDiagonalScore, diagonalLimitScore, hp, NNReal.coe_div, hc, Real.coe_toNNReal']
    rw [mul_max_of_nonneg _ _ hμ.le, mul_zero, mul_sub, mul_sum]
    congr 2
    · refine sum_congr rfl fun v _ => ?_
      rw [mul_sub, ← mul_assoc, mul_comm μ 2, mul_assoc, mul_comm μ (min _ _), min_mul_of_nonneg _ _ hμ.le,
        div_mul_cancel₀ _ hμ.ne', one_mul, mul_div_cancel₀ _ hμ.ne']
    linarith
  rw [h2, squaredNormExcess, hp]
  simp [Cone.scaledLimitDigitScore, hc]
  ring

private theorem sum_push_at_sample_classes w (x : ι → OnePoint (ZMod p)) :
    ∑ v ∈ sampleClassImage x, push w x v = ∑ i, w i := by
  simp [push]
  rw [Finset.sum_comm]
  simp [sampleClassImage]

private theorem score_gap_le_total_weight_sq w (x : ι → OnePoint (ZMod p)) : squaredNormExcess w x ≤ (∑ i, (w i : ℝ)) ^ 2 := by
  have hD : (limitScore (sampleClassImage x) (push w x) : ℝ) ≤ ∑ i, (w i : ℝ) := by
    have h := limit_score_le_sum_weights (sampleClassImage x) (push w x)
    rw [sum_push_at_sample_classes] at h
    linarith
  unfold squaredNormExcess
  nlinarith

variable {T : ι → Type} [∀ i, Fintype (T i)] (cls : ∀ i, T i → OnePoint (ZMod p)) (π : ∀ i, T i → ℝ≥0)

/-- The expected integrated profile gap on injective class tuples is controlled by the digit count, logarithmic measure, and atom bound. -/
theorem expected_profile_gap_energy_le (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ}
    (hRhoNonneg : 0 ≤ ρ)
    (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ) (n : ℕ) (A C : ι → ℕ → ℝ → ℝ≥0)
    (hA : ∀ i m, Measurable (A i m)) (hC : ∀ i m, Measurable (C i m)) (hDigitIntervalMeasurable : ∀ μ ∈ openDigitInterval p, 1 ≤ μ ∧ μ < p)
    {t l : ℝ} (hd : ∀ i m, ∀ μ ∈ openDigitInterval p, ((A i m μ - C i m μ : ℝ≥0) : ℝ) ≤ t)
    (hl : ∀ m, ∀ μ ∈ openDigitInterval p, ∑ i, ((A i m μ - C i m μ : ℝ≥0) : ℝ) ≤ l) (hBarycenterTranslationEq : l ≤ 2 * p) :
    ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then
          ShuktaAnalysis.Cone.fourierProfileEnergyGap p n (sampleClassImage fun j => cls j (τ j)) (pushDigitProfiles A fun j => cls j (τ j))
            (pushDigitProfiles C fun j => cls j (τ j)) else 0) ≤
      (1 / 2) * n * Real.log p * (t ^ 2 + (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2) := open Finset in by
  have hI : MeasurableSet (openDigitInterval p) := measurableSet_Ioo
  have := is_finite_measure_log_digit_measure (p := p)
  set K := t ^ 2 + (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2
  set F : ℕ → (ι → OnePoint (ZMod p)) → ℝ → ℝ := fun m x μ =>
    (Cone.scaledLimitDigitScore (sampleClassImage x) (pushDigitProfiles A x - pushDigitProfiles C x) m μ : ℝ) ^ 2 -
      (Cone.scaledDiagonalScore (sampleClassImage x) (pushDigitProfiles A x - pushDigitProfiles C x) m μ : ℝ) ^ 2 with hFdef
  have hCell : ∀ x, Cone.fourierProfileEnergyGap p n (sampleClassImage x) (pushDigitProfiles A x) (pushDigitProfiles C x) =
      (1 / 2) * ∑ m ∈ range n, ∫ μ in openDigitInterval p, F m x μ ∂logDigitMeasure p := by bound
  have hF : ∀ m x, Function.Injective x → ∀ μ ∈ openDigitInterval p,
      F m x μ = μ ^ 2 * squaredNormExcess (fun i => (A i m μ - C i m μ) / μ.toNNReal) x := by
    intro m x hx μ hμ
    have : pushDigitProfiles A x - pushDigitProfiles C x = pushDigitProfiles (fun i m μ => A i m μ - C i m μ) x := by
      funext v m μ
      by_cases h : ∃ i, x i = v
      · obtain ⟨i, rfl⟩ := h
        simp [pushDigitProfiles, hx.eq_iff]
      simp_all [pushDigitProfiles]
    simp [hFdef, this]
    exact digit_score_gap_eq_scaled_weight_gap _ m (by grind) x
  have hg : ∀ (x : ι → OnePoint (ZMod p)) (m : ℕ) (v : OnePoint (ZMod p)), Measurable ((pushDigitProfiles A x - pushDigitProfiles C x) v m) := by
    intro x m v
    have hP : ∀ B : ι → ℕ → ℝ → ℝ≥0, (∀ i m, Measurable (B i m)) → Measurable (pushDigitProfiles B x v m) := by
      intro B hB
      exact measurable_sum _ fun i _ => by aesop
    exact (hP A hA).sub (hP C hC)
  have hInt : ∀ m (τ : ∀ j, T j), Integrable (fun μ => (∏ j, (π j (τ j) : ℝ)) *
      (if Function.Injective (fun j => cls j (τ j)) then F m (fun j => cls j (τ j)) μ else 0))
      ((logDigitMeasure p).restrict (openDigitInterval p)) := by
    intro m τ
    by_cases hinj : Function.Injective (fun j => cls j (τ j))
    · simp [hinj]
      refine ((integrable_const (l ^ 2)).mono' ?_ ?_).const_mul _
      · exact (((measurable_scores _ _ m (hg (fun j => cls j (τ j)) m)).1.coe_nnreal_real.pow_const 2).sub
          ((measurable_scores _ _ m (hg (fun j => cls j (τ j)) m)).2.coe_nnreal_real.pow_const 2)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem hI] with μ hμ
        have hμ0 : 0 < μ := by grind
        rw [hF m _ hinj μ hμ, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (squared_norm_excess_nonneg _ _))]
        calc
          _ ≤ μ ^ 2 * (∑ i, (((A i m μ - C i m μ) / μ.toNNReal : ℝ≥0) : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left (score_gap_le_total_weight_sq _ _) (sq_nonneg _)
          _ = (∑ i, ((A i m μ - C i m μ : ℝ≥0) : ℝ)) ^ 2 := by
            simp [Real.coe_toNNReal _ hμ0.le, ← sum_div]
            field_simp
          _ ≤ l ^ 2 := pow_le_pow_left₀ (sum_nonneg fun i _ => NNReal.coe_nonneg _) (hl m μ hμ) 2
    simp_all
  have e1 : ∀ m ∈ range n, (∫ μ in openDigitInterval p, (∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
      (if Function.Injective (fun j => cls j (τ j)) then F m (fun j => cls j (τ j)) μ else 0)) ∂logDigitMeasure p) =
      ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) * (if Function.Injective (fun j => cls j (τ j)) then
        (∫ μ in openDigitInterval p, F m (fun j => cls j (τ j)) μ ∂logDigitMeasure p) else 0) := by
    intro m _
    rw [integral_finset_sum _ fun τ _ => hInt m τ]
    refine sum_congr rfl fun τ _ => ?_
    rw [integral_const_mul]
    bound
  have hK0 : 0 ≤ K := by positivity
  have hν : (logDigitMeasure p).real (openDigitInterval p) ≤ Real.log p :=
    (measureReal_mono (Set.subset_univ _)).trans_eq log_digit_measure_real_univ
  calc
    _ = (1 / 2) * ∑ m ∈ range n, ∫ μ in openDigitInterval p, (∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then F m (fun j => cls j (τ j)) μ else 0)) ∂logDigitMeasure p := by
      rw [sum_congr rfl e1, sum_comm, mul_sum]
      refine sum_congr rfl fun τ _ => ?_
      rw [hCell]
      split_ifs
      · rw [mul_sum, mul_sum, mul_sum]
        field_simp
      simp
    _ ≤ (1 / 2) * ∑ m ∈ range n, (∫ _ in openDigitInterval p, K ∂logDigitMeasure p) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun m _ => ?_) (by norm_num)
      refine integral_mono_ae (integrable_finset_sum _ fun τ _ => hInt m τ) (integrable_const K) ?_
      filter_upwards [ae_restrict_mem hI] with μ hμ
      obtain ⟨h1, h2⟩ := hDigitIntervalMeasurable μ hμ
      have hμ0 : 0 < μ := by linarith
      set w : ι → ℝ≥0 := fun i => (A i m μ - C i m μ) / μ.toNNReal with hw
      have hwc : ∀ i, (w i : ℝ) = (A i m μ - C i m μ : ℝ≥0) / μ := fun i => by simp [hw, (Real.coe_toNNReal _ hμ0.le)]
      have hS0 : 0 ≤ ∑ i, ((A i m μ - C i m μ : ℝ≥0) : ℝ) := by positivity
      have hsum : ∑ i, (w i : ℝ) = (∑ i, ((A i m μ - C i m μ : ℝ≥0) : ℝ)) / μ := by simp [hwc, sum_div]
      have hB := expected_score_gap_le_atom_bound w cls π hπ hρ (a := t / μ)
        (fun i => by rw [hwc]
                     bound)
        (by rw [hsum]
            exact (div_le_self hS0 h1).trans ((hl m μ hμ).trans hBarycenterTranslationEq))
      calc _ ≤ ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) * (μ ^ 2 * squaredNormExcess w fun j => cls j (τ j)) := by
            refine sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun j _ => (π j (τ j)).2)
            split_ifs with hinj
            · grind
            · exact mul_nonneg (sq_nonneg _) (squared_norm_excess_nonneg w _)
        _ = μ ^ 2 * ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) * squaredNormExcess w fun j => cls j (τ j) := by
            rw [mul_sum]
            grind
        _ ≤ μ ^ 2 * ((t / μ) ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * (∑ i, (w i : ℝ)) ^ 2) :=
            by nlinarith
        _ = t ^ 2 + (μ / p) ^ 2 * (Fintype.card ι : ℝ) ^ 2 +
              ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * (∑ i, ((A i m μ - C i m μ : ℝ≥0) : ℝ)) ^ 2 := by
            grind
        _ ≤ t ^ 2 + 1 * (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2 := by
            bound
        _ = t ^ 2 + (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2 := by ring
    _ = (1 / 2) * n * ((logDigitMeasure p).real (openDigitInterval p) * K) := by
      simp 
      ring
    _ ≤ (1 / 2) * n * (Real.log p * K) := by gcongr
    _ = _ := by ring

end ShuktaAnalysis.ProjectiveNodeScores
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.DigitPairingBounds
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis

variable {p : ℕ} [Fact p.Prime]


theorem digit_pairing_le_bound_mul_log {f g : ℝ → ℝ≥0} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ μ ∈ openDigitInterval p, (f μ : ℝ) ≤ B)
    (hg : ∀ μ ∈ openDigitInterval p, (g μ : ℝ) ≤ 1) : digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p f) (ShuktaAnalysis.restrictToDigitInterval p g) ≤ B * Real.log p := by
  have hc : ∫ _μ, B ∂logDigitMeasure p = B * Real.log p := by
    simp [integral_const, ProjectiveNodeScores.log_digit_measure_real_univ]
    ring
  rw [← hc]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
    (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ openDigitInterval p
  · simp [restrictToDigitInterval, Set.indicator_of_mem hμ]
    nlinarith [hf μ hμ, hg μ hμ]
  · simp [restrictToDigitInterval, Set.indicator_of_notMem hμ, hB]

theorem restricted_digit_pairing_congr_real_mul {f g f' g' : ℝ → ℝ≥0} (h : ∀ μ ∈ openDigitInterval p, (f μ : ℝ) * g μ = f' μ * g' μ) :
    digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p f) (ShuktaAnalysis.restrictToDigitInterval p g) = digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p f') (ShuktaAnalysis.restrictToDigitInterval p g') := by
  unfold digitWeightPairing
  congr 1
  funext μ
  by_cases hμ : μ ∈ openDigitInterval p
  · simp [restrictToDigitInterval]
    simp_all
  · simp [restrictToDigitInterval, Set.indicator_of_notMem hμ]

end ShuktaAnalysis.DigitPairingBounds
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace ShuktaAnalyticData
variable (w : ShuktaAnalyticData) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ}
include hP

theorem multidigit_assembly_eq_core_image (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) :
    w.assembleDigitBox P n a E = (w.core P).levelSliceRel (Cone.assembleDigitBox (w.sys P hP) n a fun o α => E α o) := by
  unfold ShuktaAnalyticData.assembleDigitBox Cone.assembleDigitBox
  rw [Core.level_slice_finset_box_sum]
  grind [specialFiberDigitFiltration]

theorem assemble_digit_box_add {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsBoundedDecreasingDigitProfile n (a α)) (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α))
    {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o α => E α o) :
    w.assembleDigitBox P n (a + b) E = w.assembleDigitBox P n a E ⊞₂ w.assembleDigitBox P n b E := by
  simp only [multidigit_assembly_eq_core_image w P hP, Cone.assemble_digit_box_add (w.sys P hP) ha hb hE, Core.core_map_box]

theorem assemble_digit_box_smul {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsBoundedDecreasingDigitProfile n (a α)) (t : ℝ≥0)
    {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o α => E α o) :
    w.assembleDigitBox P n (t • a) E = t • w.assembleDigitBox P n a E := by
  simp only [multidigit_assembly_eq_core_image w P hP, Cone.assemble_digit_box_smul (w.sys P hP) ha t hE, Core.core_map_smul]

theorem multidigit_assembly_zero_profile {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o α => E α o) :
    w.assembleDigitBox P n (0 : σ → ℕ → ℝ → ℝ≥0) E = 0 := by
  rw [multidigit_assembly_eq_core_image w P hP, show Cone.assembleDigitBox (w.sys P hP) n (0 : σ → ℕ → ℝ → ℝ≥0) (fun o α => E α o) = 0 from finset_box_fold_eq_zero fun α _ => Cone.assemble_prime_power_zero_profile (w.sys P hP) ((locally_uniform_pi_iff.1 hE).1 α), Core.core_map_zero]

theorem move_multidigit_assembly {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsBoundedDecreasingDigitProfile n (a α)) (g : DigitRenamingGroup)
    {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o α => E α o) :
    g • w.assembleDigitBox P n a E = w.assembleDigitBox P n a fun α => renameDigits g (E α) := by
  simp only [multidigit_assembly_eq_core_image w P hP, ← Core.core_map_action]
  congr 1
  exact (Cone.digit_box_replication_family (w.sys P hP) ha).eqv g _ hE

theorem assemble_digit_box_sum_index {τ : Type} [Fintype τ] [DecidableEq τ] {a : σ ⊕ τ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsBoundedDecreasingDigitProfile n (a α))
    {E : σ ⊕ τ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o α => E α o) :
    w.assembleDigitBox P n a E = w.assembleDigitBox P n (fun α => a (Sum.inl α)) (fun α => E (Sum.inl α)) ⊞₂
      w.assembleDigitBox P n (fun α => a (Sum.inr α)) (fun α => E (Sum.inr α)) := by
  simp only [multidigit_assembly_eq_core_image w P hP, Cone.assemble_digit_box_sum_index (w.sys P hP) ha hE, Core.core_map_box]

theorem multidigit_assembly_mean_zero {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsBoundedDecreasingDigitProfile n (a α)) {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hE : IsLocallyUniform fun o α => E α o) : (w.assembleDigitBox P n a E).slopeMoment = 0 := by
  rw [multidigit_assembly_eq_core_image w P hP, ((w.core P).core_map_preserves_law_mean _).2]
  exact IsNonpositiveOnFixedPoints.slopeMoment ((Cone.digit_box_replication_family (w.sys P hP) ha).replication_bound _ hE)

theorem radial_norm_digit_box_le {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsBoundedDecreasingDigitProfile n (a α)) {ϱ : ℝ≥0}
    (h : ∀ α, ∀ μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval (P : ℕ), a α 0 μ ≤ ϱ) {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hE : IsLocallyUniform fun o α => E α o) :
    radialNorm (w.assembleDigitBox P n a E) ≤ ϱ * Real.sqrt (Fintype.card σ * n * Real.log P) := by
  rw [multidigit_assembly_eq_core_image w P hP, ((w.core P).core_map_preserves_pairing_norm _ 0).2]
  exact Cone.radial_norm_digit_box_le (w.sys P hP) ha h hE

/-- The even moments of the assembled filtration are integrable and satisfy the Gaussian double-factorial bound. -/
theorem multidigit_assembly_even_moments {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsBoundedDecreasingDigitProfile n (a α)) {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hE : IsLocallyUniform fun o α => E α o) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ (2 * k)) (w.assembleDigitBox P n a E).slopeMeasure ∧
      ∫ t, t ^ (2 * k) ∂(w.assembleDigitBox P n a E).slopeMeasure ≤
        (Nat.doubleFactorial (2 * k - 1) : ℝ) * radialNorm (w.assembleDigitBox P n a E) ^ (2 * k) := by
  rw [multidigit_assembly_eq_core_image w P hP, ((w.core P).core_map_preserves_law_mean _).1, ((w.core P).core_map_preserves_pairing_norm _ 0).2]
  exact Cone.digit_box_even_moment_le_gaussian (w.sys P hP) ha hE k

theorem digit_box_eq_of_dominated_shear {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsBoundedDecreasingDigitProfile n (a α)) {α γ : σ} (hαγ : α ≠ γ) (i : Fin 2)
    (h : ∀ m, ∀ μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval (P : ℕ), a α (m + i) μ ≤ a γ m μ) (β : (ZMod ((P : ℕ) ^ n))ˣ)
    (χ : ZMod ((P : ℕ) ^ n)) {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o α => E α o) :
    w.assembleDigitBox P n a (Function.update E α fun o => β * E α o + ((P : ℕ) : ZMod ((P : ℕ) ^ n)) ^ (i : ℕ) * χ * E γ o) =
      w.assembleDigitBox P n a E := by
  rw [multidigit_assembly_eq_core_image w P hP, multidigit_assembly_eq_core_image w P hP, ← Cone.digit_box_eq_of_dominated_shear (w.sys P hP) ha hαγ i h β χ hE]
  congr 2
  funext o β'
  by_cases hb : β' = α <;> simp_all

theorem dist_sq_digit_box_eq_sum {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsBoundedDecreasingDigitProfile n (a α)) (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α))
    {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o α => E α o) :
    dist (w.assembleDigitBox P n a E) (w.assembleDigitBox P n b E) ^ 2 = ∑ α, Cone.submoduleDimensionGap (P : ℕ) n (a α) (b α) :=
  w.dist_sq_special_fiber_digit_box hP ha hb hE
end ShuktaAnalyticData

end ShuktaAnalysis
end
end
end


section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis

namespace AdjacentProfileAveraging

theorem profile_succ_le_support_shift {γ : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : om (i + 1) ≤ finPredSaturating γ om i := by
  unfold finPredSaturating
  split_ifs with h
  · subst h
    linarith [hom (Nat.zero_le 1), le_max_right γ 0]
  · exact hom (by omega)

theorem lower_theta_profile_le_upper {γ e : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : forwardAverageProfile e om i ≤ backwardAverageProfile γ e om i := max_le_max (by linarith [profile_succ_le_support_shift (γ := γ) hom i]) le_rfl

theorem upper_theta_profile_antitone_step {γ e : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : backwardAverageProfile γ e om (i + 1) ≤ backwardAverageProfile γ e om i := by
  have h1 : finPredSaturating γ om (i + 1) = om i := rfl
  exact max_le_max (by linarith [profile_succ_le_support_shift (γ := γ) hom i]) le_rfl

theorem lower_theta_profile_antitone_step {e : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : forwardAverageProfile e om (i + 1) ≤ forwardAverageProfile e om i := by
  unfold forwardAverageProfile
  bound

theorem upper_theta_profile_vanishes_past {γ e : ℝ} (he : 0 ≤ e) {om : ℕ → ℝ} {i₀ : ℕ} (hz : ∀ j, i₀ ≤ j → om j = 0) {i : ℕ}
    (hi : i₀ + 1 ≤ i) : backwardAverageProfile γ e om i = 0 := by
  unfold backwardAverageProfile finPredSaturating
  grind

theorem lower_theta_profile_vanishes_past {e : ℝ} (he : 0 ≤ e) {om : ℕ → ℝ} {i₀ : ℕ} (hz : ∀ j, i₀ ≤ j → om j = 0) {i : ℕ}
    (hi : i₀ ≤ i) : forwardAverageProfile e om i = 0 := by
  unfold forwardAverageProfile
  grind

theorem backward_average_le_weight_bound_add_one {γ e C : ℝ} {om : ℕ → ℝ} (hC : ∀ j, om j ≤ C) (hγ : γ ≤ 1) (he : 0 ≤ e) (hGrowthOrNonneg : 0 ≤ C) (i : ℕ) :
    backwardAverageProfile γ e om i ≤ C + 1 := by
  unfold backwardAverageProfile finPredSaturating
  grind

theorem forward_average_le_weight_bound_add_one {e C : ℝ} {om : ℕ → ℝ} (hC : ∀ j, om j ≤ C) (he : 0 ≤ e) (hGrowthOrNonneg : 0 ≤ C) (i : ℕ) :
    forwardAverageProfile e om i ≤ C + 1 := by
  unfold forwardAverageProfile
  grind

theorem theta_iterate_succ (γ e : ℝ) (N : ℕ) : geometricIteration γ e (N + 1) = thetaSeries γ e (geometricIteration γ e N) :=
  Function.iterate_succ_apply' _ _ _

theorem theta_iterate_succ_vanishes_past {γ e : ℝ} (he : 0 ≤ e) {r i₀ : ℕ} (hz : ∀ j, i₀ ≤ j → geometricIteration γ e r j = 0) {i : ℕ}
    (hi : i₀ + 1 ≤ i) : geometricIteration γ e (r + 1) i = 0 := by
  rw [theta_iterate_succ]
  unfold thetaSeries
  rw [upper_theta_profile_vanishes_past he hz hi, lower_theta_profile_vanishes_past he hz (by omega)]
  norm_num

end AdjacentProfileAveraging

theorem coe_theta_iterate_apply (γ : ℝ → ℝ) (e : ℝ) (N i : ℕ) (μ : ℝ) : ((geometricIteration γ e N i μ : ℝ≥0) : ℝ) = AdjacentProfileAveraging.geometricIteration (γ μ) e N i :=
  Real.coe_toNNReal _ (AdjacentProfileAveraging.theta_iterate_nonneg _ _ _ _)

theorem coe_upper_theta_profile_apply (γ : ℝ → ℝ) (e : ℝ) (N i : ℕ) (μ : ℝ) :
    ((backwardAverageProfile γ e (geometricIteration γ e N) i μ : ℝ≥0) : ℝ) = AdjacentProfileAveraging.backwardAverageProfile (γ μ) e (AdjacentProfileAveraging.geometricIteration (γ μ) e N) i := by
  simp [backwardAverageProfile, coe_theta_iterate_apply]
  simp [AdjacentProfileAveraging.backwardAverageProfile]

theorem coe_lower_theta_profile_apply (γ : ℝ → ℝ) (e : ℝ) (N i : ℕ) (μ : ℝ) :
    ((forwardAverageProfile e (geometricIteration γ e N) i μ : ℝ≥0) : ℝ) = AdjacentProfileAveraging.forwardAverageProfile e (AdjacentProfileAveraging.geometricIteration (γ μ) e N) i := by
  simp [forwardAverageProfile, coe_theta_iterate_apply]
  simp [AdjacentProfileAveraging.forwardAverageProfile]

theorem theta_profile_average_eq_next_iterate (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) :
    (fun i μ => (backwardAverageProfile γ e (geometricIteration γ e N) i μ + forwardAverageProfile e (geometricIteration γ e N) i μ) / 2) = geometricIteration γ e (N + 1) := by
  funext i μ
  apply NNReal.coe_injective
  rw [NNReal.coe_div, NNReal.coe_add, coe_upper_theta_profile_apply, coe_lower_theta_profile_apply, coe_theta_iterate_apply, AdjacentProfileAveraging.theta_iterate_succ]
  rfl

theorem theta_iterate_zero (γ : ℝ → ℝ) (e : ℝ) : geometricIteration γ e 0 = 0 :=
  funext fun _ => funext fun _ => Real.toNNReal_zero

theorem lower_theta_iterate_le_upper {γ : ℝ → ℝ} {e : ℝ} (he : 0 ≤ e) (N : ℕ) :
    forwardAverageProfile e (geometricIteration γ e N) ≤ backwardAverageProfile γ e (geometricIteration γ e N) := by
  intro i μ
  rw [← NNReal.coe_le_coe, coe_upper_theta_profile_apply, coe_lower_theta_profile_apply]
  exact AdjacentProfileAveraging.lower_theta_profile_le_upper (AdjacentProfileAveraging.theta_iterate_antitone he N) i

/-- Measurable, bounded, decreasing real slices with finite support give a bounded decreasing digit profile after truncating at zero. -/
theorem bounded_profile_of_real_slices {g : ℝ → ℕ → ℝ} {n : ℕ} {C : ℝ} (hm : ∀ i, Measurable fun μ => g μ i)
    (hC : ∀ i μ, g μ i ≤ C) (ha : ∀ μ i, g μ (i + 1) ≤ g μ i) (hz : ∀ μ i, n ≤ i → g μ i = 0) :
    IsBoundedDecreasingDigitProfile n (fun i μ => (g μ i).toNNReal) := by
  refine ⟨fun i => (hm i).real_toNNReal, ⟨C.toNNReal, fun i μ => Real.toNNReal_le_toNNReal (hC i μ)⟩,
    fun i μ => Real.toNNReal_le_toNNReal (ha μ i), fun i hi => ?_⟩
  aesop

theorem upper_theta_profile_eq_pointwise (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) :
    backwardAverageProfile γ e (geometricIteration γ e N) = fun i μ => (AdjacentProfileAveraging.backwardAverageProfile (γ μ) e (AdjacentProfileAveraging.geometricIteration (γ μ) e N) i).toNNReal := by
  funext i μ
  rw [← coe_upper_theta_profile_apply γ e N i μ, Real.toNNReal_coe]

theorem lower_theta_profile_eq_pointwise (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) :
    forwardAverageProfile e (geometricIteration γ e N) = fun i μ => (AdjacentProfileAveraging.forwardAverageProfile e (AdjacentProfileAveraging.geometricIteration (γ μ) e N) i).toNNReal := by
  funext i μ
  rw [← coe_lower_theta_profile_apply γ e N i μ, Real.toNNReal_coe]

theorem real_theta_iterate_vanishes_of_nnreal {γ : ℝ → ℝ} {e : ℝ} {r i₀ : ℕ} (hz : ∀ i, i₀ ≤ i → ∀ μ, geometricIteration γ e r i μ = 0) (μ : ℝ) :
    ∀ j, i₀ ≤ j → AdjacentProfileAveraging.geometricIteration (γ μ) e r j = 0 := by
  intro j hj
  rw [← coe_theta_iterate_apply, hz j hj μ, NNReal.coe_zero]

theorem upper_theta_iterate_profile_bounded {γ : ℝ → ℝ} (hDigitWeightMeasurable : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {r i₀ n : ℕ}
    (hi₀ : i₀ + 1 ≤ n) (hz : ∀ i, i₀ ≤ i → ∀ μ, geometricIteration γ e r i μ = 0) : IsBoundedDecreasingDigitProfile n (backwardAverageProfile γ e (geometricIteration γ e r)) := by
  have hr := AdjacentProfileAveraging.measurable_theta_iterate hDigitWeightMeasurable e r
  rw [upper_theta_profile_eq_pointwise]
  exact bounded_profile_of_real_slices (C := r / 4 + 1) (fun i => by
      unfold AdjacentProfileAveraging.backwardAverageProfile AdjacentProfileAveraging.finPredSaturating
      split_ifs <;> fun_prop)
    (fun i μ => AdjacentProfileAveraging.backward_average_le_weight_bound_add_one (fun j => AdjacentProfileAveraging.theta_iterate_le_count_div_four (hγ μ) he r j) (hγ μ) he (by positivity) i)
    (fun μ i => AdjacentProfileAveraging.upper_theta_profile_antitone_step (AdjacentProfileAveraging.theta_iterate_antitone he r) i)
    (fun μ i hi => AdjacentProfileAveraging.upper_theta_profile_vanishes_past he (real_theta_iterate_vanishes_of_nnreal hz μ) (by omega))

theorem lower_theta_iterate_profile_bounded {γ : ℝ → ℝ} (hDigitWeightMeasurable : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {r i₀ n : ℕ}
    (hi₀ : i₀ + 1 ≤ n) (hz : ∀ i, i₀ ≤ i → ∀ μ, geometricIteration γ e r i μ = 0) : IsBoundedDecreasingDigitProfile n (forwardAverageProfile e (geometricIteration γ e r)) := by
  have hr := AdjacentProfileAveraging.measurable_theta_iterate hDigitWeightMeasurable e r
  rw [lower_theta_profile_eq_pointwise]
  exact bounded_profile_of_real_slices (C := r / 4 + 1) (fun i => by
      unfold AdjacentProfileAveraging.forwardAverageProfile
      fun_prop)
    (fun i μ => AdjacentProfileAveraging.forward_average_le_weight_bound_add_one (fun j => AdjacentProfileAveraging.theta_iterate_le_count_div_four (hγ μ) he r j) he (by positivity) i)
    (fun μ i => AdjacentProfileAveraging.lower_theta_profile_antitone_step (AdjacentProfileAveraging.theta_iterate_antitone he r) i)
    (fun μ i hi => AdjacentProfileAveraging.lower_theta_profile_vanishes_past he (real_theta_iterate_vanishes_of_nnreal hz μ) (by omega))

theorem theta_iterate_bounded_digit_profile {γ : ℝ → ℝ} (hDigitWeightMeasurable : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {N m n : ℕ}
    (hm : m ≤ n) (hz : ∀ μ j, m ≤ j → AdjacentProfileAveraging.geometricIteration (γ μ) e N j = 0) : IsBoundedDecreasingDigitProfile n (geometricIteration γ e N) :=
  bounded_profile_of_real_slices (C := N / 4) (fun i => AdjacentProfileAveraging.measurable_theta_iterate hDigitWeightMeasurable e N i)
    (fun i μ => AdjacentProfileAveraging.theta_iterate_le_count_div_four (hγ μ) he N i)
    (fun μ i => AdjacentProfileAveraging.theta_iterate_antitone he N (Nat.le_succ i)) (fun μ i hi => hz μ i (by omega))

theorem theta_iterate_support_succ_of_history {γ : ℝ → ℝ} {e : ℝ} (he : 0 ≤ e) {N i₀ : ℕ}
    (hz : ∀ r < N, ∀ i, i₀ ≤ i → ∀ μ, geometricIteration γ e r i μ = 0) : ∀ μ j, i₀ + 1 ≤ j → AdjacentProfileAveraging.geometricIteration (γ μ) e N j = 0 := by
  intro μ j hj
  cases N with
  | zero => rfl
  | succ r => exact AdjacentProfileAveraging.theta_iterate_succ_vanishes_past he (real_theta_iterate_vanishes_of_nnreal (hz r (by omega)) μ) hj

open Shukta Shukta.DigitFiltrations MetricCone

theorem dist_le_radial_norm_sum {X : Type} [MetricSpace X] [MetricCone X] (u v : X) : dist u v ≤ radialNorm u + radialNorm v :=
  dist_triangle_right u v 0

end ShuktaAnalysis
end
end
end
section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone
namespace PairedProfileSymmetry




section ShuktaAnalyticData
variable (w : ShuktaAnalyticData) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ}
include hP

end ShuktaAnalyticData


end PairedProfileSymmetry
end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone
namespace PairedProfileSymmetry








end PairedProfileSymmetry
end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (exteriorLabel : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D) {n : ℕ}
variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem closed_ball_is_geodesically_convex {X : Type*} [MetricSpace X] [CompleteCAT0Space X] (x : X) {r : ℝ} (hr : 0 ≤ r) :
    CompleteCAT0Space.IsNonemptyClosedGeodesicConvex (Metric.closedBall x r) := by
  refine ⟨Metric.isClosed_closedBall, ?_, ⟨x, Metric.mem_closedBall_self hr⟩⟩
  intro y hy z hz t ht
  rw [Metric.mem_closedBall] at hy hz ⊢
  have h := CompleteCAT0Space.dist_sq_geodesic_interpolate_le y z x ht
  have hy2 : dist x y ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]
    bound
  have hz2 : dist x z ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]
    bound
  have hPositiveOrNonneg := ht.1
  have hAlmostEverywhereCondition := sub_nonneg.2 ht.2
  have hm : 0 ≤ t * (1 - t) * dist y z ^ 2 := by positivity
  rw [dist_comm]
  nlinarith

/-- The distance between two assemblies of the same profiles is controlled by coordinate disagreement, the profile cap, and the entropy modulus. -/
private theorem multidigit_dist_le_mismatch_modulus {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) {ϱ : ℝ≥0}
    (hShiftNonneg : ∀ α i μ, A α i μ ≤ ϱ) {F F' : DigitSampleSpace → σ → ZMod (p ^ n)} (hF : IsLocallyUniform F) (hF' : IsLocallyUniform F') {τ'' : ℝ}
    (hτ : ∀ α, uniformEventProb (fun o => F o α ≠ F' o α) ≤ τ'') :
    dist (Cone.assembleDigitBox exteriorLabel n A F) (Cone.assembleDigitBox exteriorLabel n A F') ≤
      4 * ϱ * Fintype.card σ * entropyMismatchRadius τ'' (n * Real.log p) := by
  have hu := (locally_uniform_pi_iff (E := fun α o => F o α)).1 hF
  have hu' := (locally_uniform_pi_iff (E := fun α o => F' o α)).1 hF'
  have hPointwiseTermControl : ∀ α, dist (assemblePrimePowerDigitFiltration exteriorLabel n (A α) fun o => F o α) (assemblePrimePowerDigitFiltration exteriorLabel n (A α) fun o => F' o α) ≤
      4 * ϱ * entropyMismatchRadius τ'' (n * Real.log p) := by
    intro α
    have hm := Cone.dist_assemble_le_sqrt_diff_entropy (S := exteriorLabel) (hA α) (ϱ := ϱ) (fun μ _ => hShiftNonneg α 0 μ) (hu.1 α) (hu'.1 α)
    refine hm.trans ?_
    gcongr
    have hloc : Loc fun o => F o α - F' o α :=
      ((hu.1 α).1.commonRefinement (hu'.1 α).1).comp fun x => x.1 - x.2
    have hH := entropy_le_of_prob_ne_constant hloc 0
    rw [(DigitProbabilityLemmas.fin_prob_congr fun o => sub_ne_zero), ZMod.card, Nat.cast_pow, Real.log_pow] at hH
    have h0 := DigitProbabilityLemmas.uniform_event_prob_nonneg (fun o => F o α ≠ F' o α)
    have h1 := DigitProbabilityLemmas.finite_entropy_formula (fun o => F o α ≠ F' o α)
    have hb := bin_entropy_le_three_mul_rpow h0 h1
    have hr : (uniformEventProb fun o => F o α ≠ F' o α) ^ ((3 : ℝ) / 4) ≤ τ'' ^ ((3 : ℝ) / 4) :=
      by bound
    have hl : 0 ≤ (n : ℝ) * Real.log p :=
      by positivity
    apply Real.sqrt_le_sqrt
    nlinarith [mul_le_mul_of_nonneg_right (hτ α) hl]
  calc dist (Cone.assembleDigitBox exteriorLabel n A F) (Cone.assembleDigitBox exteriorLabel n A F')
      ≤ ∑ α ∈ Finset.univ, dist (assemblePrimePowerDigitFiltration exteriorLabel n (A α) fun o => F o α) (assemblePrimePowerDigitFiltration exteriorLabel n (A α) fun o => F' o α) :=
        dist_finset_box_fold_le_sum _ _ _
    _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), 4 * ϱ * entropyMismatchRadius τ'' (n * Real.log p) :=
        by bound
    _ = 4 * ϱ * Fintype.card σ * entropyMismatchRadius τ'' (n * Real.log p) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- A local predictor for the modular coordinates controls the distance from the assembly to its partition projection. -/
theorem multidigit_projection_dist_le_coupling {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) {ϱ : ℝ≥0}
    (hShiftNonneg : ∀ α i μ, A α i μ ≤ ϱ) {F : DigitSampleSpace → σ → ZMod (p ^ n)} (hF : IsLocallyUniform F) {Γ : Type} {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z)
    {f : σ → Γ → ZMod (p ^ n)} {τ' : ℝ} (hMismatchToleranceNonneg : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4)
    (hf : ∀ α, uniformEventProb (fun o => F o α ≠ f α (Z o)) ≤ τ') :
    dist (Cone.assembleDigitBox exteriorLabel n A F) (projFixedOverVariable Z (Cone.assembleDigitBox exteriorLabel n A F)) ≤
      4 * ϱ * Fintype.card σ * entropyMismatchRadius (2 * τ') (n * Real.log p) := by
  have hu := (locally_uniform_pi_iff (E := fun α o => F o α)).1 hF
  have hEtaPos : 0 ≤ 4 * (ϱ : ℝ) * Fintype.card σ * entropyMismatchRadius (2 * τ') (n * Real.log p) :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hConjugatedMem : ∀ g : DigitRenamingGroup, renameDigits g Z = Z → ∀ α, uniformEventProb (fun o => F o α ≠ renameDigits g F o α) ≤ 2 * τ' := by
    intro g hg α
    have hZ' : ∀ o, Z (g.1.symm o) = Z o := fun o => congrFun hg o
    have hC : uniformEventProb (fun o => renameDigits g F o α ≠ f α (Z o)) = uniformEventProb (fun o => F o α ≠ f α (Z o)) := by
      rw [← digit_event_prob_rename g (DigitProbability.loc_map_pair (hu.1 α).1 integerNodeProjectiveConv (fun x y => x ≠ f α y))]
      congr 1
      aesop
    calc uniformEventProb (fun o => F o α ≠ renameDigits g F o α)
        ≤ uniformEventProb (fun o => F o α ≠ f α (Z o)) + uniformEventProb (fun o => renameDigits g F o α ≠ f α (Z o)) :=
          DigitProbability.eventProb_le_add_of_covered fun o h1 h2 h3 => h3 ((not_not.1 h1).trans (not_not.1 h2).symm)
      _ ≤ 2 * τ' := by linarith [hf α]
  obtain ⟨I, hI⟩ := integerNodeProjectiveConv
  obtain ⟨J, shift_scale_tendsto_atTop⟩ := hF.1
  have hCopySupportControl : IsFixedOffCoordinates (I ∪ J) (Cone.assembleDigitBox exteriorLabel n A F) := (Cone.digit_box_stabilizer_fixed exteriorLabel hA hF).fixed_off_of_depends_on (shift_scale_tendsto_atTop.mono (Finset.coe_subset.2 Finset.subset_union_right))
  have hmem := StabilizerProjection.proj_stabilizer_mem_of_orbit_mem (I₀ := ∅) (Finset.disjoint_empty_right _) (hI.mono (Finset.coe_subset.2 Finset.subset_union_left)) hCopySupportControl
    (closed_ball_is_geodesically_convex (Cone.assembleDigitBox exteriorLabel n A F) hEtaPos) (fun g _ hg _ _ => by
      rw [Metric.mem_closedBall, (Cone.digit_box_replication_family exteriorLabel hA).eqv g F hF, dist_comm]
      exact multidigit_dist_le_mismatch_modulus exteriorLabel hA hShiftNonneg hF (hF.renameDigits g) (hConjugatedMem g hg))
  rw [dist_comm]
  simp_all

end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone

variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']



section Core
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (exteriorLabel : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D) {n : ℕ}



end Core










end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone Shukta.DigitFiltrations.DigitProbabilityLemmas
namespace PairedProfileSymmetry



end PairedProfileSymmetry
end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.ThetaStepEstimates
open Shukta Shukta.DigitFiltrations MetricCone











end ShuktaAnalysis.ThetaStepEstimates
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace IsSplitCodimOne


variable {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]


end IsSplitCodimOne
end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (exteriorLabel : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D) {n : ℕ}
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem bounded_decreasing_profile_min_const {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (θ : ℝ≥0) : IsBoundedDecreasingDigitProfile n fun i μ => min (a i μ) θ := by
  refine ⟨fun m => (ha.1 m).min measurable_const, ⟨θ, fun m μ => min_le_right _ _⟩,
    fun m μ => min_le_min_right θ (ha.2.2.1 m μ), fun m hm => ?_⟩
  funext μ
  simp [ha.2.2.2 m hm]

theorem bounded_decreasing_profile_tsub {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (θ : ℝ≥0) : IsBoundedDecreasingDigitProfile n fun i μ => a i μ - θ := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => (ha.1 m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (ha.2.2.1 m μ) θ, fun m hm => ?_⟩
  funext μ
  simp [ha.2.2.2 m hm]

theorem dist_box_same_right_le {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] (x x' y : X) :
    dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by
  simpa using dist_box_le_sum_dist x y x' y

/-- A filtration supported on disjoint digits is compatible with the given partition filtration and its support complement. -/
theorem compatible_complement_of_disjoint {J J' : Finset RichIndex} (hd : Disjoint J J') {z : W.M.F} (hz : IsFixedOffCoordinates J' z) :
    ValuedFiltration.IsSplitAlongFiltration (kernelPartitionFiltration W (restrictDigitCoordinates J)) (digitSupportComplement W J) z := by
  have hneg : IsNonpositiveOnFixedPoints (digitSupportComplement W J) := admissible_realization_replication_bound (digit_complement_input_admissible J)
  refine ((partition_and_support_complement_opposite J).is_split_along_iff_pairing_sum_zero z).2 ?_
  rw [cone_pairing_comm z, cone_pairing_comm z, pairing_eq_zero_of_disjoint_support hd (partitionFiltration_replication_bound (DigitProbabilityLemmas.local_restrict_digit_coordinates J)) (IsFixedOverVariable.fixed_off_of_depends_on (partitionFiltration_fixed_by_stabilizer (DigitProbabilityLemmas.local_restrict_digit_coordinates J)) (DigitProbabilityLemmas.depends_on_restrict_digit_coordinates J)) hz, pairing_eq_zero_of_disjoint_support hd hneg (DigitIntervalProjection.digit_complement_supported J) hz]
  simp

/-- For filtrations supported on disjoint digit sets, convolution with the corresponding partitions and support complements cancels the added terms. -/
theorem box_cancel_disjoint_digit_complements {I I' : Finset RichIndex} (hd : Disjoint I I') {x y : W.M.F} (hx : IsFixedOffCoordinates I x)
    (hy : IsFixedOffCoordinates I' y) (θ T : ℝ≥0) :
    (((x ⊞₂ T • kernelPartitionFiltration W (restrictDigitCoordinates I)) ⊞₂ (y ⊞₂ θ • kernelPartitionFiltration W (restrictDigitCoordinates I'))) ⊞₂ T • digitSupportComplement W I) ⊞₂ θ • digitSupportComplement W I' = x ⊞₂ y := by
  have ho := (partition_and_support_complement_opposite (W := W) I).smul T
  have ho' := (partition_and_support_complement_opposite (W := W) I').smul θ
  have hPairingSymmetryRewrite := (partition_and_support_complement_opposite I).is_split_along_scale_pair (IsFixedOffCoordinates.pairwise_split hx) T
  have hFirstModelCompatible :=
    (partition_and_support_complement_opposite I).is_split_along_scale_pair (compatible_complement_of_disjoint hd ((fixed_off_is_closed_cone I').1.box _ hy _ ((fixed_off_is_closed_cone I').1.smul θ _ (IsFixedOverVariable.fixed_off_of_depends_on (partitionFiltration_fixed_by_stabilizer (DigitProbabilityLemmas.local_restrict_digit_coordinates I')) (DigitProbabilityLemmas.depends_on_restrict_digit_coordinates I'))))) T
  have hSplitAlongScaledComplementPartition :=
    (partition_and_support_complement_opposite I').is_split_along_scale_pair (compatible_complement_of_disjoint hd.symm hx) θ
  have ky' := (partition_and_support_complement_opposite I').is_split_along_scale_pair (IsFixedOffCoordinates.pairwise_split hy) θ
  have h1 : (x ⊞₂ T • kernelPartitionFiltration W (restrictDigitCoordinates I)) ⊞₂ (y ⊞₂ θ • kernelPartitionFiltration W (restrictDigitCoordinates I')) =
      (x ⊞₂ (y ⊞₂ θ • kernelPartitionFiltration W (restrictDigitCoordinates I'))) ⊞₂ T • kernelPartitionFiltration W (restrictDigitCoordinates I) := by
    rw [cone_box_comm (x ⊞₂ _) _, ← ho.box_assoc_of_split_along hFirstModelCompatible hPairingSymmetryRewrite, cone_box_comm _ x]
  rw [h1, ho.box_box_opposite_cancel (ho.is_split_along_box hPairingSymmetryRewrite hFirstModelCompatible), ← ho'.box_assoc_of_split_along hSplitAlongScaledComplementPartition ky', ho'.box_box_opposite_cancel (ho'.is_split_along_box hSplitAlongScaledComplementPartition ky')]


/-- Convolving the sum digit filtration with the two partition terms separates the capped and remaining digit profiles. -/
theorem box_sum_digits_eq_split_box {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) {θ T : ℝ≥0}
    (hT : ∀ α, ∀ μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval p, A α 0 μ ≤ T) {Θ correctionSampleType : Type} [Fintype Θ] [Fintype correctionSampleType]
    {F F' : DigitSampleSpace → σ → ZMod (p ^ n)} {Q : DigitSampleSpace → Θ} {Q' : DigitSampleSpace → correctionSampleType} (hU : IsLocallyUniform (commonRefinement (commonRefinement F Q) (commonRefinement F' Q'))) :
    (Cone.assembleDigitBox exteriorLabel n A (fun o => F o + F' o) ⊞₂ θ • kernelPartitionFiltration W (commonRefinement F' Q')) ⊞₂ T • kernelPartitionFiltration W (commonRefinement F Q) =
      (Cone.assembleDigitBox exteriorLabel n (fun α i μ => min (A α i μ) θ) F ⊞₂ T • kernelPartitionFiltration W (commonRefinement F Q)) ⊞₂
        (Cone.assembleDigitBox exteriorLabel n (fun α i μ => A α i μ - θ) F' ⊞₂ θ • kernelPartitionFiltration W (commonRefinement F' Q')) := by
  have hFirstCodeUniform := hU.joint_uniform_fst
  have hSecondCodeUniform := hU.snd
  have hF := hFirstCodeUniform.joint_uniform_fst
  have hF' := hSecondCodeUniform.joint_uniform_fst
  have hQ := hFirstCodeUniform.snd
  have hQ' := hSecondCodeUniform.snd
  have hP : IsLocallyUniform (commonRefinement (commonRefinement F F') (commonRefinement Q Q')) := by
    have := DigitProbabilityLemmas.locally_uniform_comp_equiv hU (Equiv.prodProdProdComm _ _ _ _)
    simp_all
  have hJointDigitsUniform := hP.joint_uniform_fst
  have hFirstTagIndepOthers : Indep Q (commonRefinement (commonRefinement F F') Q') := IsLocallyUniform.indep_generated_of_disjoint_supports (DigitProbabilityLemmas.locally_uniform_comp_equiv hU
      { toFun := fun x => (x.1.2, ((x.1.1, x.2.1), x.2.2))
        invFun := fun y => ((y.2.1.1, y.1), (y.2.1.2, y.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
  have hSecondTagIndepPair : Indep Q' (commonRefinement F F') := by
    have h3 := IsLocallyUniform.indep_generated_of_disjoint_supports (DigitProbabilityLemmas.locally_uniform_comp_equiv hU
      { toFun := fun x => (x.2.2, ((x.1.1, x.2.1), x.1.2))
        invFun := fun y => ((y.2.1.1, y.2.2), (y.2.1.2, y.1))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
    exact h3.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  have hFirstFactorsThroughPair : IsDeterminedBy F (commonRefinement F F') := by grind [IsDeterminedBy]
  have hSecondFactorsThroughPair : IsDeterminedBy F' (commonRefinement F F') := by simp [IsDeterminedBy]
  have hPairFactorsThroughTriple : IsDeterminedBy (commonRefinement F F') (commonRefinement (commonRefinement F F') Q') := fun _ _ h => congrArg Prod.fst h
  have hTagFactorsThroughTriple : IsDeterminedBy Q' (commonRefinement (commonRefinement F F') Q') := fun _ _ h => congrArg Prod.snd h
  have hsum : IsDeterminedBy (fun o => F o + F' o) (commonRefinement F F') := by grind [IsDeterminedBy]
  rw [(partition_joint_eq_box_of_indep (IsLocallyUniform.indep_generated_of_disjoint_supports hFirstCodeUniform)).1, (partition_joint_eq_box_of_indep (IsLocallyUniform.indep_generated_of_disjoint_supports hSecondCodeUniform)).1, smul_box_distrib, smul_box_distrib]
  have hDigitSplitIdentity := Cone.family_filtration_add_eq_cap_box_excess exteriorLabel hA hT hJointDigitsUniform (θ := θ)
  set m := Cone.assembleDigitBox exteriorLabel n A (fun o => F o + F' o) with hm
  set c := Cone.assembleDigitBox exteriorLabel n (fun α i μ => min (A α i μ) θ) F with hc
  set l := Cone.assembleDigitBox exteriorLabel n (fun α i μ => A α i μ - θ) F' with hl
  have hTruncationDetermined : IsFixedOverVariable (commonRefinement F F') m := (Cone.digit_box_stabilizer_fixed exteriorLabel hA (EntropyProjection.joint_uniform_add_keep_second hJointDigitsUniform)).mono hsum
  have hTestCont : IsFixedOverVariable (commonRefinement F F') c := (Cone.digit_box_stabilizer_fixed exteriorLabel (fun α => bounded_decreasing_profile_min_const (hA α) θ) hF).mono hFirstFactorsThroughPair
  have fl : IsFixedOverVariable (commonRefinement F F') l := (Cone.digit_box_stabilizer_fixed exteriorLabel (fun α => bounded_decreasing_profile_tsub (hA α) θ) hF').mono hSecondFactorsThroughPair
  have hScaledFirstPartitionFixed : IsFixedOverVariable (commonRefinement F F') (T • kernelPartitionFiltration W F) := (DigitFiltrationStabilizerProjection.stabilizer_fixed_smul (partitionFiltration_fixed_by_stabilizer hF.1) T).mono hFirstFactorsThroughPair
  have hScaledSecondPartitionFixed : IsFixedOverVariable (commonRefinement F F') (θ • kernelPartitionFiltration W F') := (DigitFiltrationStabilizerProjection.stabilizer_fixed_smul (partitionFiltration_fixed_by_stabilizer hF'.1) θ).mono hSecondFactorsThroughPair
  have hAtomlessLaw : IsNonpositiveOnFixedPoints (T • kernelPartitionFiltration W Q) := (partitionFiltration_replication_bound hQ.1).smul T
  have nb : IsNonpositiveOnFixedPoints (θ • kernelPartitionFiltration W Q') := (partitionFiltration_replication_bound hQ'.1).smul θ
  have fa : IsFixedOverVariable Q (T • kernelPartitionFiltration W Q) := DigitFiltrationStabilizerProjection.stabilizer_fixed_smul (partitionFiltration_fixed_by_stabilizer hQ.1) T
  have fb : IsFixedOverVariable Q' (θ • kernelPartitionFiltration W Q') := DigitFiltrationStabilizerProjection.stabilizer_fixed_smul (partitionFiltration_fixed_by_stabilizer hQ'.1) θ
  have up : ∀ {x : W.M.F}, IsFixedOverVariable (commonRefinement F F') x → IsFixedOverVariable (commonRefinement (commonRefinement F F') Q') x := fun h => h.mono hPairFactorsThroughTriple
  have hSecondTagFixed := fb.mono hTagFactorsThroughTriple
  have L1 : m ⊞₂ (θ • kernelPartitionFiltration W F' ⊞₂ θ • kernelPartitionFiltration W Q') = θ • kernelPartitionFiltration W Q' ⊞₂ (m ⊞₂ θ • kernelPartitionFiltration W F') := by
    rw [cone_box_comm (θ • kernelPartitionFiltration W F') (θ • kernelPartitionFiltration W Q')]
    exact (DigitFiltrationStabilizerProjection.projection_norm_comparison hSecondTagIndepPair nb fb hTruncationDetermined hScaledSecondPartitionFixed).symm
  have L2 : (θ • kernelPartitionFiltration W Q' ⊞₂ (m ⊞₂ θ • kernelPartitionFiltration W F')) ⊞₂ (T • kernelPartitionFiltration W F ⊞₂ T • kernelPartitionFiltration W Q) =
      T • kernelPartitionFiltration W Q ⊞₂ ((θ • kernelPartitionFiltration W Q' ⊞₂ (m ⊞₂ θ • kernelPartitionFiltration W F')) ⊞₂ T • kernelPartitionFiltration W F) := by
    rw [cone_box_comm (T • kernelPartitionFiltration W F) (T • kernelPartitionFiltration W Q)]
    exact (DigitFiltrationStabilizerProjection.projection_norm_comparison hFirstTagIndepOthers hAtomlessLaw fa
      (DigitFiltrationStabilizerProjection.stabilizer_fixed_box hSecondTagFixed (up (DigitFiltrationStabilizerProjection.stabilizer_fixed_box hTruncationDetermined hScaledSecondPartitionFixed))) (up hScaledFirstPartitionFixed)).symm
  have hBlockLengthSuccLe :=
    ((box_dist_assoc_of_indep hSecondTagIndepPair nb fb (DigitFiltrationStabilizerProjection.stabilizer_fixed_box hTruncationDetermined hScaledSecondPartitionFixed) hScaledFirstPartitionFixed).2).symm
  have hRadiusBoundOrEq : c ⊞₂ (T • kernelPartitionFiltration W F ⊞₂ T • kernelPartitionFiltration W Q) = T • kernelPartitionFiltration W Q ⊞₂ (c ⊞₂ T • kernelPartitionFiltration W F) := by
    rw [cone_box_comm (T • kernelPartitionFiltration W F) (T • kernelPartitionFiltration W Q)]
    exact (DigitFiltrationStabilizerProjection.projection_norm_comparison hFirstTagIndepOthers hAtomlessLaw fa (up hTestCont) (up hScaledFirstPartitionFixed)).symm
  have hComposedRewrite : l ⊞₂ (θ • kernelPartitionFiltration W F' ⊞₂ θ • kernelPartitionFiltration W Q') = θ • kernelPartitionFiltration W Q' ⊞₂ (l ⊞₂ θ • kernelPartitionFiltration W F') := by
    rw [cone_box_comm (θ • kernelPartitionFiltration W F') (θ • kernelPartitionFiltration W Q')]
    exact (DigitFiltrationStabilizerProjection.projection_norm_comparison hSecondTagIndepPair nb fb fl hScaledSecondPartitionFixed).symm
  rw [L1, L2, hBlockLengthSuccLe, hRadiusBoundOrEq, hComposedRewrite, (((box_dist_assoc_of_indep hFirstTagIndepOthers hAtomlessLaw fa (up (DigitFiltrationStabilizerProjection.stabilizer_fixed_box hTestCont hScaledFirstPartitionFixed))
      (DigitFiltrationStabilizerProjection.stabilizer_fixed_box hSecondTagFixed (up (DigitFiltrationStabilizerProjection.stabilizer_fixed_box fl hScaledSecondPartitionFixed)))).2).symm), ((DigitFiltrationStabilizerProjection.projection_norm_comparison hSecondTagIndepPair nb fb (DigitFiltrationStabilizerProjection.stabilizer_fixed_box hTestCont hScaledFirstPartitionFixed) (DigitFiltrationStabilizerProjection.stabilizer_fixed_box fl hScaledSecondPartitionFixed)).symm), hDigitSplitIdentity]


/-- Partition and projection approximation errors control the distance between the corrected digit sum filtration and the convolution of its split profiles. -/
theorem dist_split_box_le_of_approx_partitions {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) {θ T : ℝ≥0}
    (hT : ∀ α, ∀ μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval p, A α 0 μ ≤ T) {I I' : Finset RichIndex} (hd : Disjoint I I') {Γ Γ' : Type}
    {Z : DigitSampleSpace → Γ} {X' : DigitSampleSpace → Γ'} (integerNodeProjectiveConv : IsDeterminedBy Z (restrictDigitCoordinates I)) (hZ' : IsDeterminedBy (restrictDigitCoordinates I) Z) (hX : IsDeterminedBy X' (restrictDigitCoordinates I'))
    (hX' : IsDeterminedBy (restrictDigitCoordinates I') X') {Θ correctionSampleType : Type} [Fintype Θ] [Fintype correctionSampleType] {F F' : DigitSampleSpace → σ → ZMod (p ^ n)}
    {Q : DigitSampleSpace → Θ} {Q' : DigitSampleSpace → correctionSampleType} (hU : IsLocallyUniform (commonRefinement (commonRefinement F Q) (commonRefinement F' Q'))) {η₁ η₂ : ℝ}
    (h₁ : dist (kernelPartitionFiltration W Z) (kernelPartitionFiltration W (commonRefinement F Q)) ≤ η₁) (h₁' : dist (kernelPartitionFiltration W X') (kernelPartitionFiltration W (commonRefinement F' Q')) ≤ η₁)
    (h₂ : dist (Cone.assembleDigitBox exteriorLabel n (fun α i μ => min (A α i μ) θ) F)
      (projFixedOverVariable Z (Cone.assembleDigitBox exteriorLabel n (fun α i μ => min (A α i μ) θ) F)) ≤ η₂)
    (h₂' : dist (Cone.assembleDigitBox exteriorLabel n (fun α i μ => A α i μ - θ) F')
      (projFixedOverVariable X' (Cone.assembleDigitBox exteriorLabel n (fun α i μ => A α i μ - θ) F')) ≤ η₂) :
    dist ((((Cone.assembleDigitBox exteriorLabel n A (fun o => F o + F' o) ⊞₂ θ • kernelPartitionFiltration W X') ⊞₂ T • kernelPartitionFiltration W Z) ⊞₂ T • digitSupportComplement W I) ⊞₂
        θ • digitSupportComplement W I')
      (Cone.assembleDigitBox exteriorLabel n (fun α i μ => min (A α i μ) θ) F ⊞₂ Cone.assembleDigitBox exteriorLabel n (fun α i μ => A α i μ - θ) F') ≤
      (2 * θ + 2 * T) * η₁ + 4 * η₂ := by
  have hDigitSplitIdentity := box_sum_digits_eq_split_box exteriorLabel hA hT hU (θ := θ)
  set m := Cone.assembleDigitBox exteriorLabel n A (fun o => F o + F' o) with hm
  set c := Cone.assembleDigitBox exteriorLabel n (fun α i μ => min (A α i μ) θ) F with hc
  set l := Cone.assembleDigitBox exteriorLabel n (fun α i μ => A α i μ - θ) F' with hl
  have hpc : IsFixedOffCoordinates I (projFixedOverVariable Z c) :=
    IsFixedOverVariable.fixed_off_of_depends_on (EntropyProjection.stabilizer_fixed_project Z c) (DigitProjectionLemmas.depends_on_of_fiber_determination integerNodeProjectiveConv (DigitProbabilityLemmas.depends_on_restrict_digit_coordinates I))
  have hPrimeScaledLevelCondition : IsFixedOffCoordinates I' (projFixedOverVariable X' l) :=
    IsFixedOverVariable.fixed_off_of_depends_on (EntropyProjection.stabilizer_fixed_project X' l) (DigitProjectionLemmas.depends_on_of_fiber_determination hX (DigitProbabilityLemmas.depends_on_restrict_digit_coordinates I'))
  have hDistAfterCommonBox := box_cancel_disjoint_digit_complements hd hpc hPrimeScaledLevelCondition θ T
  rw [← (partitionFiltration_eq_of_mutual_factor integerNodeProjectiveConv hZ'), ← (partitionFiltration_eq_of_mutual_factor hX hX')] at hDistAfterCommonBox
  have d1 : dist ((((m ⊞₂ θ • kernelPartitionFiltration W X') ⊞₂ T • kernelPartitionFiltration W Z) ⊞₂ T • digitSupportComplement W I) ⊞₂ θ • digitSupportComplement W I')
      ((((m ⊞₂ θ • kernelPartitionFiltration W (commonRefinement F' Q')) ⊞₂ T • kernelPartitionFiltration W (commonRefinement F Q)) ⊞₂ T • digitSupportComplement W I) ⊞₂ θ • digitSupportComplement W I') ≤
      θ * η₁ + T * η₁ := by
    refine (dist_box_same_right_le _ _ _).trans ((dist_box_same_right_le _ _ _).trans ((dist_box_le_sum_dist _ _ _ _).trans ?_))
    refine add_le_add ((dist_box_le_sum_dist _ _ _ _).trans ?_) ?_
    · rw [dist_self, zero_add, MetricCone.dist_scale_cone_points]
      nlinarith
    · rw [MetricCone.dist_scale_cone_points]
      nlinarith
  have d2 : dist ((((c ⊞₂ T • kernelPartitionFiltration W (commonRefinement F Q)) ⊞₂ (l ⊞₂ θ • kernelPartitionFiltration W (commonRefinement F' Q'))) ⊞₂ T • digitSupportComplement W I) ⊞₂ θ • digitSupportComplement W I')
      ((((c ⊞₂ T • kernelPartitionFiltration W Z) ⊞₂ (l ⊞₂ θ • kernelPartitionFiltration W X')) ⊞₂ T • digitSupportComplement W I) ⊞₂ θ • digitSupportComplement W I') ≤
      T * η₁ + θ * η₁ := by
    refine (dist_box_same_right_le _ _ _).trans ((dist_box_same_right_le _ _ _).trans ((dist_box_le_sum_dist _ _ _ _).trans ?_))
    refine add_le_add ((dist_box_le_sum_dist _ _ _ _).trans ?_) ((dist_box_le_sum_dist _ _ _ _).trans ?_)
    · rw [dist_self, zero_add, MetricCone.dist_scale_cone_points, dist_comm]
      nlinarith
    · rw [dist_self, zero_add, MetricCone.dist_scale_cone_points, dist_comm]
      nlinarith
  have d3 : dist ((((c ⊞₂ T • kernelPartitionFiltration W Z) ⊞₂ (l ⊞₂ θ • kernelPartitionFiltration W X')) ⊞₂ T • digitSupportComplement W I) ⊞₂ θ • digitSupportComplement W I')
      ((((projFixedOverVariable Z c ⊞₂ T • kernelPartitionFiltration W Z) ⊞₂ (projFixedOverVariable X' l ⊞₂ θ • kernelPartitionFiltration W X')) ⊞₂ T • digitSupportComplement W I) ⊞₂ θ • digitSupportComplement W I') ≤
      η₂ + η₂ := by
    refine (dist_box_same_right_le _ _ _).trans ((dist_box_same_right_le _ _ _).trans ((dist_box_le_sum_dist _ _ _ _).trans ?_))
    exact add_le_add ((dist_box_same_right_le _ _ _).trans h₂) ((dist_box_same_right_le _ _ _).trans h₂')
  have twice_branch_width_le_support_capacity : dist (projFixedOverVariable Z c ⊞₂ projFixedOverVariable X' l) (c ⊞₂ l) ≤ η₂ + η₂ := by
    refine (dist_box_le_sum_dist _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [dist_comm]
      simp_all
    · rw [dist_comm]
      simp_all
  rw [hDigitSplitIdentity] at d1
  rw [hDistAfterCommonBox] at d3
  have key := (dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add d1 d2) ((dist_triangle _ _ _).trans (add_le_add d3 twice_branch_width_le_support_capacity)))
  linarith

end ShuktaAnalysis
end
end
end
end
