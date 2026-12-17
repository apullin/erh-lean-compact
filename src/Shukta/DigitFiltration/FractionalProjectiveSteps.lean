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

theorem is_supported_digit_weight_of_set {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) :
    IsIntervalSupportedDigitWeight p (restrictedIdentityWeight U) := ⟨measurable_set_digit_weight hU, ⟨p, fun _ ↦ Set.indicator_apply_le' (fun hμ ↦ Real.toNNReal_le_iff_le_coe.2 (by exact_mod_cast (hUI hμ).2.le)) fun _ ↦ zero_le⟩, fun μ hμ ↦ digit_weight_profile_comparison fun h ↦ hμ (hUI h)⟩

theorem is_supported_digit_weight_scaled_window {η l : ℝ} (hCharacterizingCondition : truncateAtLevel η l ⊆ openDigitInterval p) : IsIntervalSupportedDigitWeight p ((lo η l).toNNReal • windowIndicator η l) := by
  have hA := is_supported_digit_weight_window hCharacterizingCondition
  refine ⟨hA.1.1.const_smul _, ⟨(lo η l).toNNReal, fun μ ↦ ?_⟩, fun μ hμ ↦ ?_⟩
  · exact mul_le_of_le_one_right zero_le (Set.indicator_apply_le' (fun _ ↦ le_rfl) fun _ ↦ zero_le)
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
  split_ifs <;> simp
  gcongr

private theorem adjacent_steps_convex_combo_eq_cutoff {m : ℕ} {γ : ℝ → ℝ≥0} {c d : ℝ≥0} (hcd : c + d = 1) :
    c • buildLocalModel m γ + d • buildLocalModel (m + 1) γ = fractionalCutoffProfile m d γ := by
  funext i
  simp 
  unfold buildLocalModel fractionalCutoffProfile
  split_ifs <;> first | omega | rw [← add_smul, hcd, one_smul] | simp

private theorem digit_weight_pairing_smul_both (c d : ℝ≥0) γ γ' :
    digitWeightPairing p (c • γ) (d • γ') = (c : ℝ) * d * digitWeightPairing p γ γ' := by
  unfold digitWeightPairing
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp 
  ring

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

/-- Assembles a projective filtration whose upper cutoff is one above its lower cutoff, using the same digit weight. -/
def projectiveStepFiltration (S : FiltrationMatrixInput D) (n m : ℕ) (γ : ℝ → ℝ≥0) (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) (v : OnePoint (ZMod p)) : W.M.F :=
  projectiveDigitPair S n (buildLocalModel (m + 1) γ) (buildLocalModel m γ) E₁ E₂ v

/-- Mixes adjacent step profiles with complementary coefficients to assemble a fractional step at a projective point. -/
def fractionalProjectiveStep (S : FiltrationMatrixInput D) (n m : ℕ) (ε : ℝ≥0) (γ : ℝ → ℝ≥0) (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    W.M.F :=
  projectiveDigitPair S n (ε • buildLocalModel m γ + (1 - ε) • buildLocalModel (m + 1) γ) ((1 - ε) • buildLocalModel m γ + ε • buildLocalModel (m + 1) γ) E₁ E₂ v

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
  simp [projectiveStepFiltration, fractionalProjectiveStep]

theorem split_set_assembly_eq_fractional_step (U : Set ℝ) {ε : ℝ≥0} (hε : ε ≤ 1) (v : OnePoint (ZMod p)) :
    projectiveDigitPair S n (upperSplitDigitProfile U m ε) (lowerSplitDigitProfile U m ε) E₁ E₂ v = fractionalProjectiveStep S n m ε (restrictedIdentityWeight U) E₁ E₂ v := by
  rw [fractional_step_eq_cutoff_profiles S hε]
  rfl

/-- At a fixed projective point, adding two supported digit weights in the fractional step gives the box sum of their separate steps. -/
theorem fractional_step_add_weight {γ γ' : ℝ → ℝ≥0} (hγ : IsIntervalSupportedDigitWeight p γ) (hγ' : IsIntervalSupportedDigitWeight p γ') (hm : m < n) {ε : ℝ≥0}
    (hε : ε ≤ 1) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (v : OnePoint (ZMod p)) :
    fractionalProjectiveStep S n m ε (γ + γ') E₁ E₂ v = fractionalProjectiveStep S n m ε γ E₁ E₂ v ⊞₂ fractionalProjectiveStep S n m ε γ' E₁ E₂ v := by
  simp only [fractional_step_eq_cutoff_profiles S hε, fractional_cutoff_profile_add]
  exact projective_digit_pair_add S (fractional_cutoff_bounded_decreasing hγ hm tsub_le_self) (fractional_cutoff_bounded_decreasing hγ' hm tsub_le_self) (fractional_cutoff_bounded_decreasing hγ hm hε)
    (fractional_cutoff_bounded_decreasing hγ' hm hε) hE v

/-- The pairing of two fractional steps at the same point factors into the weight pairing and an explicit coefficient in the cutoff and split fraction. -/
theorem fractional_step_pairing_eq {γ γ' : ℝ → ℝ≥0} (hγ : IsIntervalSupportedDigitWeight p γ) (hγ' : IsIntervalSupportedDigitWeight p γ') (hm : m < n) {ε ε' : ℝ≥0}
    (hε : ε ≤ 1 - ε) (hε' : ε' ≤ 1 - ε') (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (v : OnePoint (ZMod p)) :
    conePairing (fractionalProjectiveStep S n m ε γ E₁ E₂ v) (fractionalProjectiveStep S n m ε' γ' E₁ E₂ v) =
      (2 * m + ((1 - ε : ℝ≥0) : ℝ) * ((1 - ε' : ℝ≥0) : ℝ) + ε * ε') * digitWeightPairing p γ γ' := by
  rw [fractional_step_eq_cutoff_profiles S (hε.trans tsub_le_self), fractional_step_eq_cutoff_profiles S (hε'.trans tsub_le_self),
    pairing_projective_digit_pair_same S (fractional_cutoff_bounded_decreasing hγ hm tsub_le_self) (fractional_cutoff_bounded_decreasing hγ' hm tsub_le_self) (fractional_cutoff_bounded_decreasing hγ hm (hε.trans tsub_le_self))
      (fractional_cutoff_bounded_decreasing hγ' hm (hε'.trans tsub_le_self)) (fun i μ _ ↦ fractional_cutoff_profile_mono_coeff hε i μ) (fun i μ _ ↦ fractional_cutoff_profile_mono_coeff hε' i μ) hE v,
    fractional_profiles_pairing_eq hγ hγ' hm, fractional_profiles_pairing_eq hγ hγ' hm]
  ring

/-- The squared distance between fractional steps at a fixed point is an explicit multiple of the squared distance between their weights. -/
theorem fractional_projective_step_dist_sq {γ γ' : ℝ → ℝ≥0} (hγ : IsIntervalSupportedDigitWeight p γ) (hγ' : IsIntervalSupportedDigitWeight p γ') (hm : m < n) {ε : ℝ≥0}
    (hε : ε ≤ 1) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (fractionalProjectiveStep S n m ε γ E₁ E₂ v) (fractionalProjectiveStep S n m ε γ' E₁ E₂ v) ^ 2 =
      (2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2) * digitWeightDistSq p γ γ' := by
  have key : ∀ d, submoduleDimensionGap p n (fractionalCutoffProfile m d γ) (fractionalCutoffProfile m d γ') = (m + d ^ 2) * digitWeightDistSq p γ γ' := fun d ↦ by
    rw [add_mul, ← sum_cutoff_profile_eq_mul_add hm]
    apply Finset.sum_congr rfl
    intro i _
    rw [restrict_supported_digit_weight (fractional_cutoff_zero_off_interval hγ.2.2 i), restrict_supported_digit_weight (fractional_cutoff_zero_off_interval hγ'.2.2 i)]
    unfold fractionalCutoffProfile
    split_ifs <;> simp [digitWeightDistSq, integral_const_mul, ← mul_sub, mul_pow]
  rw [fractional_step_eq_cutoff_profiles, fractional_step_eq_cutoff_profiles, FiniteGradedFamilyFiltration.projective_assembly_dist_sq, key, key]
  ring
  all_goals simp [@fractional_cutoff_bounded_decreasing p, *]

/-- The sum of pairings with fractional steps is bounded by the pairing with the fractional step formed from the sum of their weights. -/
theorem sum_pairing_le_fractional_step_sum {ι : Type} (t : Finset ι) {γ : ι → ℝ → ℝ≥0} (hγ : ∀ i ∈ t, IsIntervalSupportedDigitWeight p (γ i))
    (hm : m < n) {ε : ℝ≥0} (hε : ε ≤ 1) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (u : W.M.F) (v : OnePoint (ZMod p)) :
    ∑ i ∈ t, conePairing u (fractionalProjectiveStep S n m ε (γ i) E₁ E₂ v) ≤ conePairing u (fractionalProjectiveStep S n m ε (∑ i ∈ t, γ i) E₁ E₂ v) := by
  classical
  revert hγ
  refine Finset.induction_on t (fun _ ↦ ?_) (fun a s ha ih h ↦ ?_)
  · simp [fractional_step_eq_cutoff_profiles S hε, fractional_cutoff_profile_zero, projective_assembly_zero_profiles S hE v, cone_pairing_zero_right]
  · have hs := fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      fractional_step_add_weight S (h a (Finset.mem_insert_self a s)) (IsIntervalSupportedDigitWeight.joinVal hs) hm hε hE v]
    linarith [ih hs, pairing_sum_le_pairing_box u (fractionalProjectiveStep S n m ε (γ a) E₁ E₂ v) (fractionalProjectiveStep S n m ε (∑ i ∈ s, γ i) E₁ E₂ v)]

theorem projective_step_pairing_nonneg {γ γ' : ℝ → ℝ≥0} (hγ : IsIntervalSupportedDigitWeight p γ) (hγ' : IsIntervalSupportedDigitWeight p γ') (hm : m < n)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (w v : OnePoint (ZMod p)) :
    0 ≤ conePairing (projectiveStepFiltration S n m γ E₁ E₂ w) (projectiveStepFiltration S n m γ' E₁ E₂ v) := by
  have := digit_pairing_integral_nonneg (p := p) γ γ'
  rcases eq_or_ne w v with rfl | hwv
  · rw [projective_step_eq_fractional_zero, projective_step_eq_fractional_zero, fractional_step_pairing_eq S hγ hγ' hm zero_le zero_le hE w]
    positivity
  simp only [projective_step_eq_fractional_zero, fractional_step_eq_cutoff_profiles S zero_le, tsub_zero]
  rw [pairing_projective_digit_pair_cross S (fractional_cutoff_bounded_decreasing hγ hm le_rfl) (fractional_cutoff_bounded_decreasing hγ' hm le_rfl) (fractional_cutoff_bounded_decreasing hγ hm zero_le)
    (fractional_cutoff_bounded_decreasing hγ' hm zero_le) (fun i μ _ ↦ fractional_cutoff_profile_mono_coeff zero_le i μ) (fun i μ _ ↦ fractional_cutoff_profile_mono_coeff zero_le i μ) hE hwv,
    fractional_profiles_pairing_eq hγ hγ' hm, fractional_profiles_pairing_eq hγ hγ' hm]
  positivity

theorem reduce_first_projective_coordinate {n j : ℕ} (hj : j ≤ n) (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    reducedSubspaceHom p j ∘ projectiveLinearDigit E₁ E₂ v = projectiveLinearDigit (reducedSubspaceHom p j ∘ E₁) (reducedSubspaceHom p j ∘ E₂) v := by
  cases v
  · rfl
  funext ω
  simp only [Function.comp, projectiveLinearDigit]
  rw [zmod_truncate_add hj, zmod_truncate_mul hj]
  congr 2
  unfold reducedSubspaceHom
  rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj)]

theorem reduce_second_projective_coordinate {n j : ℕ} (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    reducedSubspaceHom p j ∘ projectiveComplementDigit E₁ E₂ v = projectiveComplementDigit (p := p) (reducedSubspaceHom p j ∘ E₁) (reducedSubspaceHom p j ∘ E₂) v := by
  cases v <;> rfl

variable {N : Finset (OnePoint (ZMod p))}

theorem bounded_decreasing_profile_of_step {j : ℕ} (hj : j ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {B : ℝ≥0}
    (hB : ∀ μ, γ μ ≤ B) : IsBoundedDecreasingDigitProfile n (buildLocalModel j γ) :=
  is_bounded_decreasing_prefix_profile hγ ⟨B, hB⟩ hj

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
  have hlo := ProjectiveLiftEstimates.lower_endpoint_pos_and_le_upper h
  have hNormalizedApproximationBound := (SuccessorFiltrationRealization.Lift.interpolated_window_lift_plane_bound h (L.good m) hPointwiseCompatibility N hFirstWitness (α := 1) le_rfl (by
    have h4 := h.width_lt_one_quarter
    have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
    unfold windowLogWidth
    rw [Real.exp_log (div_pos (by linarith [h.width_pos]) (by linarith)), NNReal.coe_one, mul_one, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith) s).2.2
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
  set c : ℝ≥0 := (N.card : ℝ≥0) * (lo η l).toNNReal with hc
  have hcpos : 0 < c := by positivity
  rw [← smul_inv_smul₀ hcpos.ne' (realPlaceFourierKernel p N _ s), dist_smul_eq_mul_dist]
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
  have idempotent_sub_one_mem_prime_pow := hε.trans tsub_le_self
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
  have hRestrictedComparison := is_supported_digit_weight_of_set hU.measurableSet hUI
  set ξ := realPlaceFourierKernel p N (projectiveStepFiltration S n m (restrictedIdentityWeight U) E₁ E₂) s with hξ
  set A : ℝ := 12 * radialNorm ξ + 8 with hA
  apply norm_sq_le_pairing_of_approximation (max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)))
  intro t hPositiveOrNonneg hAlmostEverywhereCondition
  obtain ⟨η, Λ, hη, hSeparatedFlatWindows, hsub, hWindowApproximationError⟩ := exists_open_weight_window_approx S.seven_le_prime hU hUI (pow_pos hPositiveOrNonneg 2)
  have hI : ∀ l ∈ Λ, truncateAtLevel η l ⊆ openDigitInterval p := by grind
  have hPl : ∀ l ∈ Λ, IsIntervalSupportedDigitWeight p (encodedInput η l) := fun l hl ↦ is_supported_digit_weight_scaled_window (hI l hl)
  have hWindowWeightSumSupported := IsIntervalSupportedDigitWeight.joinVal (t := Λ) hPl
  have hnorm : ∀ γ, IsIntervalSupportedDigitWeight p γ → radialNorm (k • fractionalProjectiveStep S n m ε γ E₁ E₂ s) ^ 2 = (k : ℝ) ^ 2 * c * digitWeightPairing p γ γ := fun γ hγ ↦ by
    rw [radial_norm_smul, mul_pow, ← cone_pairing_self, fractional_step_pairing_eq S hγ hγ hm hε hε hE s]
    ring
  have hWindowTermPairingLower : ∀ l ∈ Λ, (k : ℝ) ^ 2 * c * digitWeightPairing p (encodedInput η l) (encodedInput η l) -
      A * t * digitWeightPairing p (encodedInput η l) (encodedInput η l) ≤
      conePairing ξ (k • fractionalProjectiveStep S n m ε (encodedInput η l) E₁ E₂ s) := by
    intro l hl
    have embedTransportSlot := hSeparatedFlatWindows.par l hl
    have hle := window_weight_le_set_weight (hsub l hl)
    have hSplitApproximation := IsIntervalSupportedDigitWeight.subtractProfiles hRestrictedComparison (hPl l hl).1
    have hsplit : projectiveStepFiltration S n m (restrictedIdentityWeight U) E₁ E₂ = fun v ↦
        projectiveStepFiltration S n m (encodedInput η l) E₁ E₂ v ⊞₂ projectiveStepFiltration S n m (restrictedIdentityWeight U - encodedInput η l) E₁ E₂ v := by
      funext v
      simp only [projective_step_eq_fractional_zero]
      rw [← fractional_step_add_weight S (hPl l hl) hSplitApproximation hm zero_le hE v, add_tsub_cancel_of_le hle]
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
    have hPositiveMultiplicity := (ProjectiveLiftEstimates.lower_endpoint_pos_and_le_upper embedTransportSlot).le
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
  have hUniformPointwiseBound : ((k : ℝ) ^ 2 * c - A * t) * ∑ l ∈ Λ, digitWeightPairing p (encodedInput η l) (encodedInput η l) ≤
      conePairing ξ (k • fractionalProjectiveStep S n m ε (∑ l ∈ Λ, encodedInput η l) E₁ E₂ s) := by
    refine Eq.trans_le ?_ ((Finset.sum_le_sum hWindowTermPairingLower).trans (by
      simp_rw [cone_pairing_smul_right]
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_pairing_le_fractional_step_sum S Λ (γ := fun l ↦ encodedInput η l) hPl hm idempotent_sub_one_mem_prime_pow hE ξ s) (NNReal.coe_nonneg k)))
    rw [Finset.mul_sum]
    field_simp
  have hS0 : 0 ≤ ∑ l ∈ Λ, digitWeightPairing p (encodedInput η l) (encodedInput η l) :=
    Finset.sum_nonneg fun l _ ↦ digit_pairing_integral_nonneg _ _
  refine ⟨k • fractionalProjectiveStep S n m ε (∑ l ∈ Λ, encodedInput η l) E₁ E₂ s, ?_, ?_⟩
  ·
    rw [dist_scale_cone_points]
    refine (mul_le_mul_of_nonneg_left ((sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg c) hPositiveOrNonneg.le)).1 ?_) k.2).trans ?_
    · rw [dist_comm, fractional_projective_step_dist_sq S hRestrictedComparison hWindowWeightSumSupported hm idempotent_sub_one_mem_prime_pow hE s, mul_pow, Real.sq_sqrt hc.le]
      nlinarith
    rw [← mul_assoc]
    simp_all
  ·
    rw [hnorm _ hWindowWeightSumSupported, disjoint_window_sum_self_pairing hSeparatedFlatWindows hI]
    refine le_trans ?_ hUniformPointwiseBound
    have hAuxiliaryScaleInequality : 0 < (k : ℝ) ^ 2 * c := by positivity
    have hC : A / ((k : ℝ) ^ 2 * c) ≤ max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)) := le_max_right _ _
    rw [div_le_iff₀ hAuxiliaryScaleInequality] at hC
    have hScaleLeThreshold := mul_le_mul_of_nonneg_right hC hPositiveOrNonneg.le
    nlinarith

/-- A measurable subset of the digit interval has an open superset inside the interval with arbitrarily small excess logarithmic measure. -/
theorem exists_open_digit_superset_small_diff {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ V, IsOpen V ∧ U ⊆ V ∧ V ⊆ openDigitInterval p ∧ (logDigitMeasure p).real (V \ U) < ρ := by
  obtain ⟨V₀, hMeasurableSetSubsetOpen, hOpenNeighborhood, -, hlt⟩ :=
    hU.exists_isOpen_diff_lt (μ := logDigitMeasure p) (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr hρ).ne'
  exact ⟨V₀ ∩ openDigitInterval p, hOpenNeighborhood.inter isOpen_Ioo, fun x hx ↦ ⟨hMeasurableSetSubsetOpen hx, hUI hx⟩, Set.inter_subset_right,
    ENNReal.toReal_lt_of_lt_ofReal ((measure_mono (Set.diff_subset_diff_left Set.inter_subset_left)).trans_lt hlt)⟩

theorem set_digit_weight_dist_sq_le_measure {U V : Set ℝ} (hU : MeasurableSet U) (hV : MeasurableSet V) (hUV : U ⊆ V)
    (hOuterSetSubsetDigitInterval : V ⊆ openDigitInterval p) :
    digitWeightDistSq p (restrictedIdentityWeight V) (restrictedIdentityWeight U) ≤ (p : ℝ) ^ 2 * (logDigitMeasure p).real (V \ U) := by
  rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ (hV.diff hU)]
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
  have hAdmissibleWeightBound := is_supported_digit_weight_of_set hU hUI
  rw [split_set_assembly_eq_fractional_step S U idempotent_sub_one_mem_prime_pow s]
  show realPlaceFourierKernel p N (projectiveStepFiltration S n m (restrictedIdentityWeight U) E₁ E₂) s = _
  refine eq_of_forall_dist_le fun δ hδ ↦ ?_
  set ρ : ℝ := (δ / (2 * N.card)) ^ 2 / (2 * m + 2) with hρd
  have hρ : 0 < ρ := by positivity
  have hp0 : (0 : ℝ) < (p : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) 2
  obtain ⟨V, hVo, hUV, hVI, hVU⟩ := exists_open_digit_superset_small_diff hU hUI (div_pos hρ hp0)
  have hd := set_digit_weight_dist_sq_le_measure hU hVo.measurableSet hUV hVI
  rw [lt_div_iff₀ hp0] at hVU
  have hV := is_supported_digit_weight_of_set hVo.measurableSet hVI
  have hb : 0 ≤ δ / (2 * N.card) := by positivity
  have hR : (2 * m + 2) * ρ = (δ / (2 * N.card)) ^ 2 := by
    grind
  have e1 : ((1 - (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 ≤ 1 := by simp
  have e2 : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 ≤ 1 := by bound
  refine (dist_triangle _ (realPlaceFourierKernel p N (projectiveStepFiltration S n m (restrictedIdentityWeight V) E₁ E₂) s) _).trans ?_
  calc _ ≤ ∑ _v ∈ N, δ / (2 * N.card) + (N.card : ℝ≥0) * (δ / (2 * N.card)) := by
        refine add_le_add ((ProjectiveDigit.dist_fiber_le_sum_dist N s).trans (Finset.sum_le_sum fun v _ ↦ (sq_le_sq₀ dist_nonneg hb).1 ?_)) ?_
        · rw [dist_comm, projective_step_eq_fractional_zero, projective_step_eq_fractional_zero, fractional_projective_step_dist_sq S hV hAdmissibleWeightBound hm zero_le hE v, ← hR]
          norm_num
          nlinarith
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

/-- Antitone coefficients bounded by one and vanishing past the depth give a bounded decreasing profile when applied to a measurable set weight. -/
theorem bounded_decreasing_of_antitone_coeffs (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {n : ℕ} {f : ℕ → ℝ → ℝ≥0} (cf : ℕ → ℝ≥0)
    (hf : ∀ i, f i = cf i • restrictedIdentityWeight U) (hc1 : ∀ i, cf i ≤ 1) (hUniformFamilyEstimate : ∀ i, cf (i + 1) ≤ cf i)
    (hz : ∀ i, n ≤ i → cf i = 0) : IsBoundedDecreasingDigitProfile n f := by
  obtain ⟨hmeas, ⟨B, hB⟩, -⟩ := is_supported_digit_weight_of_set hU hUI
  refine ⟨fun i ↦ ?_, ⟨B, fun i μ ↦ ?_⟩, fun i μ ↦ ?_, fun i hi ↦ ?_⟩ <;> simp only [hf, Pi.smul_apply, smul_eq_mul]
  · fun_prop
  · exact (mul_le_of_le_one_left zero_le (hc1 i)).trans (hB μ)
  · bound
  simp_all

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

/-- The reciprocal-cardinality split gives an explicit squared norm coefficient multiplying the set-weight self-pairing. -/
theorem inv_card_split_assembly_norm_sq (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (s : OnePoint (ZMod p)) :
    radialNorm (projectiveDigitPair S n (upperSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) ^ 2 =
      (2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := by
  have h := inv_node_card_le_one_sub_inv hk
  rw [split_set_assembly_eq_fractional_step S U (h.trans tsub_le_self) s, ← cone_pairing_self, fractional_step_pairing_eq S (is_supported_digit_weight_of_set hU hUI) (is_supported_digit_weight_of_set hU hUI) hm h h hE s,
    NNReal.coe_sub (h.trans tsub_le_self)]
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
  have h := inv_node_card_le_one_sub_inv hk
  refine (CompletedFamilyFiltration.slope_pairing_le_fiber_pairing _ _ _).trans_eq ?_
  rw [complex_step_kernel_eval_split S hW hU hUI hm hk hE, cone_pairing_smul_right, split_set_assembly_eq_fractional_step S U (h.trans tsub_le_self) v]
  change _ * conePairing (projectiveStepFiltration S n m _ E₁ E₂ v) _ = _
  rw [projective_step_eq_fractional_zero, fractional_step_pairing_eq S (is_supported_digit_weight_of_set hU hUI) (is_supported_digit_weight_of_set hU hUI) hm zero_le h hE v,
    NNReal.coe_sub (h.trans tsub_le_self), tsub_zero]
  push_cast
  ring

/-- The defect of the complex step kernel equals the sum of the slope pairings at its embedded prime points. -/
theorem complex_step_kernel_defect_eq_sum :
    (primePointComplexFourierKernel N fun v ↦ projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v).degreeDefect = ∑ v ∈ N, CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v) (primePointComplexFourierKernel N fun v ↦ projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v) - radialNorm (primePointComplexFourierKernel N fun v ↦ projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v) ^ 2 := by
  have h := (prime_point_complex_kernel_properties N (projectiveStepFiltration S n m (restrictedIdentityWeight U) E₁ E₂)).eq
  unfold CompletedFamilyFiltration.divisorDegree projectiveStepFiltration at h
  simp at h
  linarith

end ShuktaAnalysis.Cone.FractionalStepPairings
namespace ShuktaAnalysis.Cone.ProjectiveAssemblySupport
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D)
  {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

theorem IsFixedOverVariable.fixed_projective_profile_assembly (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (v : OnePoint (ZMod p)) : IsFixedOverVariable (commonRefinement E₁ E₂) (projectiveDigitPair S n a c E₁ E₂ v) :=
  (FiniteGradedFamilyFiltration.projective_assembly_replication_fixed S ha hc hE v).2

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
    ⟨isClosed_le continuous_const (LipschitzWith.of_le_add_mul' (radialNorm η) fun z z' ↦ by linarith [slope_pairing_sub_le_dist_mul_norm η s z z', slope_pairing_sub_le_dist_mul_norm η s z' z, dist_comm z z']).continuous, slope_pairing_superlevel_convex η s _, u, Set.mem_setOf.2 le_rfl⟩
    fun g J hg _ _ ↦ Set.mem_setOf.2 (slope_pairing_smul_of_fibers_fixed η s (fun s' ↦ hη s' g hg) u).ge

/-- For independent input and remainder variables, the slope pairing is monotone under the comparison of equivariant replication families. -/
theorem slope_pairing_le_of_replication_order {Δ Γ Θ : Type} [Fintype Γ] [AddCommGroup Γ] {T : DigitSampleSpace → Δ} (hT : Loc T) (hη : ∀ s', IsFixedOverVariable T (η.evaluationFiber s'))
    {L : DigitSampleSpace → Γ} {Y : DigitSampleSpace → Θ} (hL : IsLocallyUniform L) (hReferenceIndependence : Indep L Y) (hFirstCoordinateFactorsThroughTest : IsDeterminedBy L T) (hSecondCoordinateControl : IsDeterminedBy Y T)
    {x R : (DigitSampleSpace → Γ) → W.M.F} (hx : IsEquivariantReplicationFamily x) (hR : IsEquivariantReplicationFamily R) (hxR : IsEquivariantReplicationFamily fun E ↦ x E ⊞₂ R E) (hle : Le x R)
    (hAggregateEquality : Le R R) {z' : W.M.F} (hz' : IsNonpositiveOnFixedPoints z') (hIndependentRemainderFixed : IsFixedOverVariable Y z') :
    CompletedFamilyFiltration.asymptoticJetPairing s (x L ⊞₂ z') η ≤ CompletedFamilyFiltration.asymptoticJetPairing s (R L ⊞₂ z') η := by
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
    rw [← (box_dist_assoc_of_indep hAugmentedPairIndependentOfRemainder.symm hz' hIndependentRemainderFixed (EntropyProjection.stabilizer_fixed_box (hV (hx.eqv.idempotent_fixes_image hA)) (hDifferenceFixedByJointPair hTestCont)) (hV (hR.eqv.idempotent_fixes_image hA))).2,
      cone_box_comm (x A), ← (box_dist_assoc_of_indep hDifferenceAndBaseUniform.indep_generated_of_disjoint_supports planeQuantizationCutoff hTestCont (hx.eqv.idempotent_fixes_image hA) (hR.eqv.idempotent_fixes_image hA)).2,
      cone_box_comm (x A) (R A), (box_dist_assoc_of_indep hDifferenceAndBaseUniform.indep_generated_of_disjoint_supports planeQuantizationCutoff hTestCont (hR.eqv.idempotent_fixes_image hA) (hx.eqv.idempotent_fixes_image hA)).2, ← e2,
      ← (box_dist_assoc_of_indep hReferenceRelation.symm (hR.replication_bound _ hL) (hR.eqv.idempotent_fixes_image hL) (hR.eqv.idempotent_fixes_image hA) (hx.eqv.idempotent_fixes_image hA)).2,
      (box_dist_assoc_of_indep hAugmentedPairIndependentOfRemainder.symm hz' hIndependentRemainderFixed (hFixedByLeftOfJointPair (hR.eqv.idempotent_fixes_image hL)) (hV (EntropyProjection.stabilizer_fixed_box (hR.eqv.idempotent_fixes_image hA) (hx.eqv.idempotent_fixes_image hA)))).2,
      cone_box_comm (z' ⊞₂ R L), cone_box_comm (R A) (x A)]
  have hu := EntropyProjection.stabilizer_fixed_box (hIndependentRemainderFixed.mono hSecondCoordinateControl) ((hR.eqv.idempotent_fixes_image hL).mono hFirstCoordinateFactorsThroughTest)
  have hInstantiatedEstimate := slope_pairing_le_local_projection η s hT hA.1 hη (EntropyProjection.stabilizer_fixed_box ((hxR.eqv.idempotent_fixes_image hA).mono fun _ _ h ↦ congrArg Prod.fst h)
    (hu.mono fun _ _ h ↦ congrArg Prod.snd h))
  rw [proj_box_eq_proj_right_of_indep hScaledSizeLeGroupCard (fun _ _ h ↦ h) (hxR.replication_bound A hA) (hxR.eqv.idempotent_fixes_image hA) hu,
    HasIteratedValuationContraction.project_eq_self_of_stabilizer_fixed hu] at hInstantiatedEstimate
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
  have hJointPartitionShiftPairingEq : ∀ k, conePairing (kernelPartitionFiltration W (commonRefinement Y independentCopies)) (σ k • e Y) = conePairing (kernelPartitionFiltration W Y) (e Y) := fun k ↦ by
    rw [(partitionFiltration_eq_of_mutual_factor (fun ω ω' h ↦ by aesop)
        fun ω ω' h ↦ congrArg (fun q ↦ (q.1 + q.2 k, q.2)) h), cone_pairing_comm, (pairing_joint_full_of_indep (W := W) (hS k).2 (hTranslatedFamilyFixedByInput k)).1, ← hShiftsTranslateCoordinate k, ← smul_partitionFiltration (σ k) hY.1, pairing_smul_eq,
      cone_pairing_comm]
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
      simp [MetricCone.iteratedBoxSum, ShiftedLatticeFiltration.zero_fixed_by_stabilizer, radial_norm_zero, cone_pairing_zero_right, zero_smul_cone_point]
    | succ k ih =>
      intro hk
      have h : k < N := hk
      obtain ⟨finite_alphabet_instance, alphabet_auxiliary_instance, fintype_source_slots, scaled_second_core_le_second_limit, second_cubic_cost_le_core_period⟩ := ih h.le
      have hRescaledTermFormula := hBasisEmbeddingOrPos k h
      have hShiftedSummandFixedByJoint := hRescaledTermFormula ▸ (hTranslatedFamilyFixedByInput _).mono (hApproxWeightOrInputCompatibility _)
      simp only [MetricCone.iteratedBoxSum]
      refine ⟨EntropyProjection.stabilizer_fixed_box finite_alphabet_instance hShiftedSummandFixedByJoint, ?_, ?_, ?_, ?_⟩
      · exact EntropyProjection.stabilizer_fixed_box (alphabet_auxiliary_instance.mono fun ω ω' h' ↦ funext fun j ↦ congrFun h' ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
          (hRescaledTermFormula ▸ (hTranslatedFamilyFixedByInput _).mono fun ω ω' h' ↦ congrFun h' ⟨⟨k, h⟩, Nat.lt_succ_self k⟩)
      · have h0 : conePairing (MetricCone.iteratedBoxSum e' k) (e' k) = 0 := by
          rw [cone_pairing_comm, hRescaledTermFormula]
          exact pairing_eq_zero_of_indep (hU k h) (hShiftedFamilyReplicationBound _) (hTranslatedFamilyFixedByInput _) alphabet_auxiliary_instance
        rw [radial_norm_sq_box, fintype_source_slots, h0, hRescaledTermFormula, ProjectiveLiftEstimates.renaming_preserves_filtration_norm]
        grind
      · rw [pairing_partition_box_eq_add (W := W) hYW finite_alphabet_instance hShiftedSummandFixedByJoint, scaled_second_core_le_second_limit, hRescaledTermFormula, hJointPartitionShiftPairingEq]
        grind
      · have hb := smul_box_smul_same (k : ℝ≥0) 1 z
        rw [one_smul] at hb
        have hp := (box_product_identities_of_indep hIndependentInputFamilies (hz.smul k) hz (by simp_all [hz.smul]) (HasIteratedValuationContraction.stabilizer_fixed_smul hBaseFiltrationFixedByInput _) hBaseFiltrationFixedByInput finite_alphabet_instance hShiftedSummandFixedByJoint).2.2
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
  have hAveragedShiftBoxFixed := hX ▸ HasIteratedValuationContraction.stabilizer_fixed_smul hFiniteBoxWitness _
  have hShiftPartitionFixedByJoint : IsFixedOverVariable (commonRefinement Y independentCopies) (kernelPartitionFiltration W independentCopies) := (partitionFiltration_fixed_by_stabilizer hW.1).mono (determined_by_pair_right Y independentCopies)
  have hdist : dist (z ⊞₂ X) z = radialNorm (e Y) / √(N : ℝ) := by
    have h1 := (box_dist_assoc_of_indep hIndependentInputFamilies hz hBaseFiltrationFixedByInput hAveragedShiftBoxFixed (ShiftedLatticeFiltration.zero_fixed_by_stabilizer _)).1
    rw [box_zero_right] at h1
    rw [h1]
    show radialNorm X = _
    rw [hX, radial_norm_smul, ← Real.sqrt_sq (radial_norm_nonneg (MetricCone.iteratedBoxSum e' N)), hSn, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (radial_norm_nonneg _),
      NNReal.coe_inv, NNReal.coe_natCast, ← mul_assoc, inv_mul_eq_div, Real.sqrt_div_self, inv_mul_eq_div]
  have hShiftPartitionPairingDropsBase : conePairing (z ⊞₂ X) (kernelPartitionFiltration W independentCopies) = conePairing X (kernelPartitionFiltration W independentCopies) := by
    have hp := (box_product_identities_of_indep hIndependentInputFamilies hz (fun q _ ↦ by rw [cone_pairing_zero_left]) (by rwa [box_zero_right]) hBaseFiltrationFixedByInput (ShiftedLatticeFiltration.zero_fixed_by_stabilizer _) hAveragedShiftBoxFixed hShiftPartitionFixedByJoint).2.1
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
  obtain ⟨ι, hι, U, hMeasurableCells, parts_disjoint, hPartitionCoverOrFactorization, hFloorConstantOnCells⟩ := exists_measurable_floor_partition (S := openDigitInterval p) measurableSet_Ioo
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
    · exact Measurable.ite measurableSet_Ioo (((hc v).1 m).add (hrm v m)) ((ha v).1 m)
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
  have hloc := (local_restrict_digit_coordinates (K \ B.I)).renameDigits B.g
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
    refine (relation_finset_box_fold (r := fun x a ↦ IsFixedOverVariable T x ∧ conePairing (kernelPartitionFiltration W T) x = a) ⟨fun g _ ↦ digit_smul_zero g, by simp⟩
      (fun x a y b hx hy ↦ ⟨EntropyProjection.stabilizer_fixed_box hx.1 hy.1, by rw [pairing_partition_box_eq_add hTransportedSupportUniform hx.1 hy.1, hx.2, hy.2]⟩)
      fun α _ ↦ ⟨((prime_power_digit_replication_family S (hA α)).eqv.idempotent_fixes_image (hFamilyCoordinateUniform α)).mono (hPiCoordMap α), ?_⟩).2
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
  simpa [assembleDigitBox, FiniteDigitModels.finset_box_fold_split_two, Fin.sum_univ_two] using dist_sq_digit_box_eq_sum S (FiniteGradedFamilyFiltration.bounded_decreasing_profile_pair_eval ha hc)
    (FiniteGradedFamilyFiltration.bounded_decreasing_profile_pair_eval ha' hc') (uniform_pair_of_uniform_frame.2 hE)

end ShuktaAnalysis.Cone.DigitAssemblyMidpoints
namespace ShuktaAnalysis.Cone.TwoCoordinateDigitModels
open Shukta Shukta.DigitFiltrations MetricCone CompleteCAT0Space SpecialFiberModel

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] (D : SingleDigitFiltrationSystem W)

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
  simpa using digit_weight_pairing_smul_both 1 t δ γ

theorem is_digit_weight_finset_sum {κ : Type} (t : Finset κ) (f : κ → ℝ → ℝ≥0) (hf : ∀ q ∈ t, IsDigitWeight p (f q)) :
    IsDigitWeight p (∑ q ∈ t, f q) :=
  WeightedDigitAssembly.is_digit_weight_finset_sum hf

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
  rw [ProjectiveSupportLimits.filtration_objective_insert hs (fun v hv ↦ Function.update_of_ne (ne_of_mem_of_not_mem hv hs) x z) ξ, Function.update_self, add_comm]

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
  rcases h₀.eq_or_lt with rfl | ht
  · simp
  have h := Real.log_le_sub_one_of_pos (x := τ ^ (-(1:ℝ)/4) / 2) (by positivity)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow ht] at h
  have hl : -Real.log τ ≤ 2 * τ ^ (-(1:ℝ)/4) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have he := Real.rpow_le_rpow_of_exponent_ge ht h₁ (by norm_num : (3:ℝ)/4 ≤ 1)
  rw [Real.rpow_one] at he
  have eq : τ ^ ((3:ℝ)/4) = τ * τ ^ (-(1:ℝ)/4) := by
    rw [show (3:ℝ)/4 = 1 + -(1:ℝ)/4 by norm_num, Real.rpow_add ht, Real.rpow_one]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog]
  nlinarith [Real.negMulLog_le_one_sub_self (sub_nonneg.mpr h₁)]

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

private theorem multidigit_dist_le_mismatch_modulus {p n : ℕ} [Fact p.Prime]
    {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W}
    (S : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D) {a : ℕ → ℝ → ℝ≥0}
    (ha : IsBoundedDecreasingDigitProfile n a) {r : ℝ≥0} (hr : ∀ μ, a 0 μ ≤ r)
    {E F : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform E) (hF : IsLocallyUniform F)
    {τ : ℝ} (h : uniformEventProb (fun o ↦ E o ≠ F o) ≤ τ) :
    dist (assemblePrimePowerDigitFiltration S n a E) (assemblePrimePowerDigitFiltration S n a F) ≤
      4 * r * entropyMismatchRadius τ (n * Real.log p) := by
  refine (Cone.dist_assemble_le_sqrt_diff_entropy (S := S) ha (fun μ _ ↦ hr μ) hE hF).trans ?_
  gcongr
  have e := entropy_le_of_prob_ne_constant (DigitProbability.loc_map_pair hE.1 hF.1 fun x y ↦ x - y) 0
  rw [DigitProbabilityLemmas.fin_prob_congr fun _ ↦ sub_ne_zero, ZMod.card, Nat.cast_pow, Real.log_pow] at e
  exact Real.sqrt_le_sqrt (e.trans (entropy_budget_le h (by positivity)))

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
    simpa [Real.coe_toNNReal _ hLiftNonneg] using
      multidigit_dist_le_mismatch_modulus (w.sys P h7) (ha α) (r := ϱ.toNNReal)
        (fun μ ↦ (Real.le_toNNReal_iff_coe_le hLiftNonneg).2 (hShiftNonneg α 0 μ)) (hu α) (hu' α) (hτ α)
  · rw [dist_self]
    positivity

end Family

/-- The distance between two local partition filtrations is bounded by their mismatch probability and a common bound on the number of labels. -/
theorem dist_partition_le_of_mismatch_prob {K : Type} [Field K] (W : FilteredSubspaceSystem K) {Γ : Type} {Z Z' : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z)
    (hZ' : Loc Z') {N : ℕ} (hN : (Set.range Z).ncard ≤ N) (hN' : (Set.range Z').ncard ≤ N) {τ' : ℝ} (hMismatchToleranceNonneg : 0 ≤ τ')
    (hτ₁ : τ' ≤ 1) (hτ : uniformEventProb (fun o => Z o ≠ Z' o) ≤ τ') :
    dist (kernelPartitionFiltration W Z) (kernelPartitionFiltration W Z') ≤ 2 * entropyMismatchRadius τ' (Real.log N) := by
  have hq {A B : DigitSampleSpace → Γ} (hA : Loc A) (hB : Loc B) (hN : (Set.range A).ncard ≤ N)
      (hAB : uniformEventProb (fun o ↦ A o ≠ B o) ≤ τ') :=
    (joint_sub_entropy_le_error_bound hA hB hN).trans (entropy_budget_le hAB (Real.log_natCast_nonneg N))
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
  have := h.entropy_drop_pos
  exact_mod_cast le_trans (le_trans (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (by positivity))) h.depth_ge_cutoff_add_error_margin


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
  simp [longScaleRatio, positiveScaleRatio, hμ.le, mul_div_cancel₀ _ (long_scale_pos h).ne']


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


theorem sum_range_tail_sub_telescope {N : ℕ} (k : ℕ) (f : ℕ → ℝ≥0) (hz : f (max k N) = 0)
    {g : ℕ → ℝ≥0} (h : ∀ i, (g i : ℝ) = if k ≤ i then (f i : ℝ) - f (i+1) else 0) :
    ((∑ i ∈ Finset.range N, g i : ℝ≥0) : ℝ) = f k := by
  rw [NNReal.coe_sum, Finset.sum_congr rfl fun i _ ↦ show _ = (f (max k i) : ℝ) - f (max k (i+1)) by
    rw [h]; grind, Finset.sum_range_sub' (fun i ↦ (f (max k i) : ℝ)) N]
  simp [hz]

/-- Taking a tail in each index of the overlap array gives the minimum of the two corresponding restricted profile heights. -/
theorem profile_overlap_tail_sum_eq_min (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (k k' : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if k ≤ j ∧ k' ≤ j' then digitProfileOverlap p a c j j' μ else 0) =
      min (paddedDigitProfile p a c k μ) (paddedDigitProfile p c a k' μ) := by
  let u j := paddedDigitProfile p a c j μ
  let v j := paddedDigitProfile p c a j μ
  have hu : Antitone u := antitone_padded_digit_profile ha μ
  have hv : Antitone v := antitone_padded_digit_profile hc μ
  have h0 : u (max k (n+1)) = 0 := le_zero_iff.mp ((hu (le_max_right ..)).trans (padded_profile_at_depth_succ ha μ).le)
  have h1 : v (max k' (n+1)) = 0 := le_zero_iff.mp ((hv (le_max_right ..)).trans (padded_profile_at_depth_succ hc μ).le)
  apply NNReal.coe_injective
  refine sum_range_tail_sub_telescope k (fun j ↦ min (u j) (v k')) (by simp [h0]) fun j ↦ ?_
  split_ifs with hj
  · refine (sum_range_tail_sub_telescope k' (fun i ↦ min (u j) (v i) - u (j+1)) (by simp [h1]) ?_).trans ?_
    · intro i
      by_cases hi : k' ≤ i <;> simp [hj, hi, digitProfileOverlap, IntervalOverlap.coe_overlap_eq_sub_min_sub (hv (Nat.le_succ i)), u, v]
    have := NNReal.coe_le_coe.2 (hu (Nat.le_succ j))
    simp [NNReal.coe_sub_def]
    grind
  simp [hj]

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
  digit_pairing_integral_nonneg γ γ'
theorem restrict_digit_eq_of_zero_outside {γ : ℝ → ℝ≥0} (h : ∀ μ ∉ openDigitInterval p, γ μ = 0) : restrictToDigitInterval p γ = γ :=
  Set.indicator_eq_self.2 fun μ hμ => by_contra fun h' => hμ (h μ h')

theorem digit_weight_restrict_of_bounded {f : ℝ → ℝ≥0} (hf : Measurable f) (B : ℝ≥0) (hB : ∀ μ, f μ ≤ B) :
    IsSupportedDigitWeight p (ShuktaAnalysis.restrictToDigitInterval p f) := Cone.is_small_bias_restrict_of_bounded hf ⟨B, hB⟩

theorem digit_weight_restrict_profile (ha : IsBoundedDecreasingDigitProfile n a) (i : ℕ) : IsSupportedDigitWeight p (ShuktaAnalysis.restrictToDigitInterval p (a i)) := is_small_bias_of_profile_slice ha i

theorem digit_weight_restrict_profile_sub (hb : IsBoundedDecreasingDigitProfile n b) (he : IsBoundedDecreasingDigitProfile n e) (i : ℕ) :
    IsSupportedDigitWeight p (ShuktaAnalysis.restrictToDigitInterval p (b i - e i)) :=
  is_small_bias_restrict_of_bounded ((hb.1 i).sub (he.1 i)) ⟨_, fun μ ↦ tsub_le_self.trans (hb.2.1.choose_spec i μ)⟩

theorem restrict_digit_interval_add (f g : ℝ → ℝ≥0) : ShuktaAnalysis.restrictToDigitInterval p (f + g) = ShuktaAnalysis.restrictToDigitInterval p f + ShuktaAnalysis.restrictToDigitInterval p g :=
  Set.indicator_add _ f g
theorem restrict_digit_add_tsub_of_le {f g : ℝ → ℝ≥0} (h : ∀ μ ∈ openDigitInterval p, g μ ≤ f μ) :
    ShuktaAnalysis.restrictToDigitInterval p f = ShuktaAnalysis.restrictToDigitInterval p g + ShuktaAnalysis.restrictToDigitInterval p (f - g) := by
  rw [← restrict_digit_interval_add]
  exact Set.indicator_congr fun μ hμ => (add_tsub_cancel_of_le (h μ hμ)).symm
theorem supported_digit_weight_pairing_add_right {δ γ γ' : ℝ → ℝ≥0} (hδ : IsSupportedDigitWeight p δ) (hγ : IsSupportedDigitWeight p γ) (hγ' : IsSupportedDigitWeight p γ') :
    digitWeightPairing p δ (γ + γ') = digitWeightPairing p δ γ + digitWeightPairing p δ γ' :=
  digit_weight_pairing_add_right hγ.1 hγ'.1 hδ.1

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
  have H := is_small_bias_profile_overlap (p := p) ha hc
  let g := digitProfileOverlap p a c
  unfold limitTowerPairing
  simp only [← sum_add_distrib]
  rw [sum_congr rfl fun _ _ ↦ sum_comm, sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  have he' := digit_weight_restrict_profile (p := p) he i
  have hd := digit_weight_restrict_profile_sub (p := p) hb he i
  have tail (P : ℕ → ℕ → Prop) [DecidableRel P] {d} (D : IsSupportedDigitWeight p d) :
      digitWeightPairing p (fun μ ↦ ∑ j ∈ range (n+1), ∑ k ∈ range (n+1), if P j k then g j k μ else 0) d =
      ∑ j ∈ range (n+1), ∑ k ∈ range (n+1), if P j k then digitWeightPairing p (g j k) d else 0 := by
    have h := ProjectiveProfileDecomposition.digitWeightPairing_sum_smul
      (range (n+1) ×ˢ range (n+1)) (fun x ↦ if P x.1 x.2 then 1 else 0)
      (fun x ↦ g x.1 x.2) (fun x _ ↦ (H x.1 x.2).1) D.1
    simp [sum_product, ite_smul, apply_ite, ite_mul, FlatWindowPairing.digit_weight_pairing_comm d] at h
    rw [← h]
    congr 1
    ext
    simp [Finset.sum_apply, ite_apply]
  have h := tail (fun j k ↦ i < j ∧ i < k) hd
  simp only [g, hJointTailEstimate] at h
  have hmin : restrictToDigitInterval p (a i ⊓ c i) = fun μ ↦ min (restrictToDigitInterval p (a i) μ) (restrictToDigitInterval p (c i) μ) :=
    funext fun μ ↦ by simp [restrict_digit_interval_apply]; aesop
  rw [Pi.add_apply, restrict_digit_interval_add,
    digit_weight_pairing_add_left he' (digit_weight_restrict_profile ha i) (digit_weight_restrict_profile hc i),
    ← funext (hI1 i), ← funext (hI2 i), tail (fun j _ ↦ i < j) he', tail (fun _ k ↦ i < k) he', hmin, h]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
  have add := supported_digit_weight_pairing_add_right (H j k) he' hd
  rw [restrict_digit_add_tsub_of_le (hSecondProfileDominated i)]
  simp only [g, buildLocalModel]
  have z (f) : digitWeightPairing p (restrictToDigitInterval p 0) f = 0 := by simp [restrictToDigitInterval, digitWeightPairing]
  split_ifs <;> simp only [restrict_digit_eq_of_zero_outside (H j k).2, z, add] <;> grind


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

theorem bounded_decreasing_profile_sub_const {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a)
    {U : Set ℝ} (hU : MeasurableSet U) (t : ℝ≥0) (j : ℕ)
    (h : ∀ i, i + 1 = j → ∀ μ ∈ U, a j μ + t * μ.toNNReal ≤ a i μ) :
    let f := t • buildLocalModel j (restrictedIdentityWeight U)
    IsBoundedDecreasingDigitProfile n (a - f) ∧ f + (a - f) = a := by
  obtain ⟨B,hB⟩ := ha.2.1
  refine ⟨⟨fun i ↦ (ha.1 i).sub ?_, ⟨B, fun i μ ↦ tsub_le_self.trans (hB i μ)⟩, ?_, ?_⟩,
    add_tsub_cancel_of_le ?_⟩
  · simp only [Pi.smul_apply, buildLocalModel]
    split <;> exact Measurable.const_smul (by first | exact measurable_set_digit_weight hU | exact measurable_const) _
  · intro i μ
    have hi := ha.2.2.1 i μ
    simp only [Pi.sub_apply, scaled_step_set_weight_apply]
    by_cases he : i + 1 = j
    · subst j
      by_cases hu : μ ∈ U
      · simpa [restrictedIdentityWeight, hu] using le_tsub_of_add_le_right (h i rfl μ hu)
      simpa [restrictedIdentityWeight, hu]
    split_ifs <;> first | exact tsub_le_tsub_right hi _ | omega
  · intro i hi
    simp [ha.2.2.2 i hi]
  · intro i μ
    rw [scaled_step_set_weight_apply]
    split_ifs with hi
    · by_cases hu : μ ∈ U
      · simp [restrictedIdentityWeight, hu]
        exact (le_add_self.trans (h (j-1) (by omega) μ hu)).trans (Order.digit_profile_slice_antitone ha μ (by omega : i ≤ j-1))
      simp [restrictedIdentityWeight, hu]
    exact zero_le

/-- A digit gap permits removal of scaled adjacent steps, with bounded decreasing remainders and quantitative control of their order. -/
theorem extract_step_from_profile_pair {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ} (hm : m < n)
    {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c)
    (hac : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {ω : ℝ≥0}
    (hω : ∀ μ ∈ U, a m μ - c m μ = ω * μ.toNNReal) :
    IsBoundedDecreasingDigitProfile n (a - min ω 1 • buildLocalModel (m + 1) (restrictedIdentityWeight U)) ∧ IsBoundedDecreasingDigitProfile n (c - min ω 1 • buildLocalModel m (restrictedIdentityWeight U)) ∧
      (∀ i, ∀ μ ∈ openDigitInterval p, (c - min ω 1 • buildLocalModel m (restrictedIdentityWeight U)) i μ ≤ (a - min ω 1 • buildLocalModel (m + 1) (restrictedIdentityWeight U)) i μ) ∧
      min ω 1 • buildLocalModel (m + 1) (restrictedIdentityWeight U) + (a - min ω 1 • buildLocalModel (m + 1) (restrictedIdentityWeight U)) = a ∧
      min ω 1 • buildLocalModel m (restrictedIdentityWeight U) + (c - min ω 1 • buildLocalModel m (restrictedIdentityWeight U)) = c := by
  have key (μ) (hμ : μ ∈ U) : c m μ + min ω 1 * μ.toNNReal ≤ a m μ := by
    have := (hac m μ (hUI hμ)).1
    grw [min_le_left, ← hω μ hμ, add_tsub_cancel_of_le this]
  obtain ⟨A,B⟩ := bounded_decreasing_profile_sub_const ha hU (min ω 1) (m+1) fun i hi μ hu ↦ by
    obtain rfl := Nat.succ.inj hi
    exact (add_le_add_left (hac i μ (hUI hu)).2 _).trans (key μ hu)
  obtain ⟨C,D⟩ := bounded_decreasing_profile_sub_const hc hU (min ω 1) m fun i hi μ hu ↦
    (key μ hu).trans (hi ▸ (hac i μ (hUI hu)).2)
  refine ⟨A,C,?_,B,D⟩
  intro i μ hμ
  have hi := (hac i μ hμ).1
  simp only [Pi.sub_apply, scaled_step_set_weight_apply]
  by_cases he : i = m
  · subst i
    by_cases hu : μ ∈ U
    · simpa [restrictedIdentityWeight, hu] using le_tsub_of_add_le_right (key μ hu)
    simpa [restrictedIdentityWeight, hu]
  split_ifs <;> first | exact tsub_le_tsub_right hi _ | omega

theorem is_digit_weight_of_measurable_subset {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) : IsDigitWeight p (restrictedIdentityWeight U) :=
  IsDigitWeight.identityHom.nonneg_memLp_indicator hU

theorem digit_weight_pairing_sum_of_weights {ι : Type} {δ : ℝ → ℝ≥0} (hδ : IsDigitWeight p δ) (s : Finset ι) {f : ι → ℝ → ℝ≥0}
    (hf : ∀ i, IsDigitWeight p (f i)) : digitWeightPairing p δ (∑ i ∈ s, f i) = ∑ i ∈ s, digitWeightPairing p δ (f i) :=
  by simpa using ProjectiveProfileDecomposition.digitWeightPairing_sum_smul s (fun _ ↦ 1) f (fun i _ ↦ hf i) hδ

theorem bounded_decreasing_scaled_set_step {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {j : ℕ} (hj : j ≤ n)
    {t : ℝ≥0} (ht : t ≤ 1) : IsBoundedDecreasingDigitProfile n (t • buildLocalModel j (restrictedIdentityWeight U)) := by
  obtain ⟨hm, ⟨_, hB⟩, -⟩ := is_supported_digit_weight_of_set hU hUI
  exact bounded_decreasing_profile_smul (bounded_decreasing_profile_of_step hj hm hB) t

/-- Pairing against a fractional cutoff profile gives a sum of digit pairings below the cutoff plus its weighted terminal pairing. -/
theorem profile_pairing_fractional_cutoff_eq {U : Set ℝ} (hUI : U ⊆ openDigitInterval p) {m : ℕ} (hm : m < n) (f : ℕ → ℝ → ℝ≥0) (x₁ : ℝ≥0)
    {g : ℕ → ℝ → ℝ≥0} (hg : ∀ i, g i = (if i < m then 1 else if i = m then x₁ else 0 : ℝ≥0) • restrictedIdentityWeight U) :
    limitTowerPairing p n f g = ∑ i ∈ Finset.range m, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (f i)) (restrictedIdentityWeight U) + x₁ * digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (f m)) (restrictedIdentityWeight U) := open Finset in by
  unfold limitTowerPairing
  simp_rw [hg, FractionalStepPairings.restrict_digit_interval_smul,
    FractionalStepPairings.restrict_set_digit_weight_of_subset hUI, ProjectiveProfileDecomposition.digit_weight_pairing_smul_right]
  rw [← sum_subset (range_mono hm)]
  · rw [sum_range_succ]
    simp only [lt_self_iff_false, ↓reduceIte]
    congr 1
    exact sum_congr rfl fun i hi ↦ by simp [mem_range.mp hi]
  intro i hi hi'
  simp at hi'
  simp [show ¬i < m by omega, show i ≠ m by omega]

/-- Peeling a scalar multiple of the set weight off a restricted function contributes the same scalar times the set-weight self-pairing. -/
theorem pairing_restrict_of_set_weight_add {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {f f' : ℝ → ℝ≥0}
    (hf' : Measurable f') (hb : ∃ B : ℝ≥0, ∀ μ, f' μ ≤ B) (t : ℝ≥0) (h : f = t • restrictedIdentityWeight U + f') :
    digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p f) (restrictedIdentityWeight U) = digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p f') (restrictedIdentityWeight U) + t * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := by
  have hγ := is_digit_weight_of_measurable_subset hU hUI
  rw [h, DigitProfilePairing.restrict_digit_interval_add, FractionalStepPairings.restrict_digit_interval_smul,
    FractionalStepPairings.restrict_set_digit_weight_of_subset hUI, ProjectiveProfileDecomposition.digit_weight_pairing_symm,
    digit_weight_pairing_add_right (hγ.smul t) (is_small_bias_restrict_of_bounded hf' hb).1 hγ,
    ProjectiveProfileDecomposition.digit_weight_pairing_smul_right, add_comm,
    ProjectiveProfileDecomposition.digit_weight_pairing_symm _ (restrictToDigitInterval p f')]

theorem projective_assembly_replication_and_fix {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (v : OnePoint (ZMod p)) : IsNonpositiveOnFixedPoints (projectiveDigitPair S n a c E₁ E₂ v) ∧ IsFixedOverVariable (commonRefinement E₁ E₂) (projectiveDigitPair S n a c E₁ E₂ v) :=
  Cone.FiniteGradedFamilyFiltration.projective_assembly_replication_fixed S ha hc hE v

theorem projective_assembly_scale_both {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (t : ℝ≥0)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (v : OnePoint (ZMod p)) :
    projectiveDigitPair S n (t • a) (t • c) E₁ E₂ v = t • projectiveDigitPair S n a c E₁ E₂ v :=
  Cone.FiniteGradedFamilyFiltration.projective_assembly_smul_profiles S ha hc t hE v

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
  simp [ProjectiveProfileDecomposition.digit_weight_pairing_symm _ (restrictedIdentityWeight U)]
  rw [← digit_weight_pairing_add_right (H (upper_fourier_profile_bounded_decreasing hW ha hc hac (N := N))) (H (lower_fourier_profile_bounded_decreasing hW ha hc hac (N := N))) hγ,
    ← Finset.sum_congr rfl fun v _ => digit_weight_pairing_add_right (H (ha v)) (H (hc v)) hγ, ← digit_weight_pairing_sum_of_weights hγ _ fun v => (H (ha v)).add (H (hc v))]
  congr 1
  ext μ
  by_cases hμ : μ ∈ openDigitInterval p <;> simp [restrictToDigitInterval, hμ, fourier_profiles_add_eq_input_mass ha hc hac i μ]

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
  have hw : HasExplicitDigitIntervalCriteria :=
    ⟨fun _ ↦ rfl, fun _ _ _ ↦ by constructor <;> rintro ⟨a,b,c,d,e⟩ <;> exact ⟨a,b,c,d,e⟩⟩
  have hu := upper_fourier_profile_bounded_decreasing hw ha hc hac (N := N)
  have hl := lower_fourier_profile_bounded_decreasing hw ha hc hac (N := N)
  have hγ := is_digit_weight_of_measurable_subset hU hUI
  have H {f} (h : IsDigitWeight p f) :
      Integrable (fun μ ↦ (f μ * restrictedIdentityWeight U μ : ℝ)) (logDigitMeasure p) := by
    simpa using (h.mul hγ).integrable_of_moment_or_weight ProjectorDecomposition.log_measure_compl_interval
  have F {b} (hb : IsBoundedDecreasingDigitProfile n b) :=
    H (DigitProfilePairing.digit_weight_restrict_profile hb m).1
  simp (disch := repeat' first
    | intro i | exact F (ha _) | exact F (hc _) | exact F hu | exact F hl | exact H hγ
    | apply Integrable.fun_add | apply integrable_finsetSum | apply Integrable.const_mul) only
    [digitWeightPairing, ← integral_const_mul, ← integral_finsetSum, ← integral_add]
  congr 1 with μ
  by_cases hμ : μ ∈ U
  case neg => simp [restrictedIdentityWeight, hμ]
  have hm := hUI hμ
  have hp := (one_pos.trans hm.1).le
  have hd := fourier_profiles_sub_eq_diagonal_score (N := N) ha hc hac m μ hm
  have hg' := hg μ hμ
  have hs := tsub_pos_iff_lt.mp (hd.symm ▸ hg')
  rw [scaledDiagonalScore, Real.toNNReal_pos] at hg'
  rw [← NNReal.coe_inj, NNReal.coe_sub hs.le, scaledDiagonalScore, Real.coe_toNNReal _ hg'.le] at hd
  simp [restrictToDigitInterval, restrictedIdentityWeight, hμ, hm, hp, ← sum_mul]
  rw [sum_congr rfl fun v hv ↦ show _ = 2 * (↑(min (ω v) 1) * μ) - ((a v m μ : ℝ) - c v m μ) by
    simp only [Pi.sub_apply, NNReal.coe_min, NNReal.coe_one, min_mul_of_nonneg _ _ hp, one_mul]
    rw [hω v hv μ hμ, NNReal.coe_mul, Real.coe_toNNReal _ hp, ← NNReal.coe_sub (hac v m μ hm).1, hω v hv μ hμ, NNReal.coe_mul, Real.coe_toNNReal _ hp],
    sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul] at hd
  simp only [NNReal.coe_min, NNReal.coe_one] at hd
  linear_combination μ * hd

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

/-- The difference of two orbit slope averages is bounded by the input distance times the scale and the kernel norm. -/
theorem orbit_slope_average_sub_le_dist (z z' : W.M.F) :
    orbitSlopeAverage G s t w z - orbitSlopeAverage G s t w z' ≤ t * radialNorm w * dist z z' := open Finset in by
  unfold orbitSlopeAverage
  rw [← expect_sub_distrib]
  refine (expect_le_expect fun g _ => ?_).trans (expect_const univ_nonempty _).le
  refine (CompletedFamilyFiltration.slope_pairing_sub_le_dist_mul_norm ..).trans ?_
  rw [dist_scale_cone_points, _root_.dist_smul]
  exact le_of_eq (mul_right_comm ..)

theorem orbit_slope_average_le_at_lift (z : W.M.F) : orbitSlopeAverage G s t w z ≤ orbitSlopeAverage G s t w (Lift.projectSubgroupFixedPoints G z) := by
  haveI : IsIsometricSMul G W.M.F := ⟨fun g => isometry_smul W.M.F (g : DigitRenamingGroup)⟩
  have hlip : LipschitzWith (t * (radialNorm w).toNNReal) (orbitSlopeAverage G s t w) := .of_dist_le_mul fun a b => by
    rw [Real.dist_eq, abs_sub_le_iff, NNReal.coe_mul, Real.coe_toNNReal _ (radial_norm_nonneg w)]
    exact ⟨orbit_slope_average_sub_le_dist a b, (orbit_slope_average_sub_le_dist b a).trans_eq (by rw [dist_comm])⟩
  have inv (g : G) : orbitSlopeAverage G s t w ((g : DigitRenamingGroup) • z) = orbitSlopeAverage G s t w z := by
    unfold orbitSlopeAverage
    simp_rw [smul_smul]
    exact Fintype.expect_equiv (Equiv.mulRight g) _ _ fun h ↦ by simp
  have hm := CompleteCAT0Space.weighted_barycenter_mem Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g : G => g • z) (by simp) (by simp) (by
    refine ⟨isClosed_le continuous_const hlip.continuous, fun x hx y hy τ hτ => ?_,
      ⟨z, le_rfl⟩⟩
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    apply le_trans _ (geodesic_concave_orbit_slope_average x y τ hτ)
    nlinarith [hτ.1,hτ.2])
    fun g _ ↦ (inv g).ge
  rw [CompleteCAT0Space.barycenter_orbit_eq_proj_fixedPoints] at hm
  have hfix : MulAction.fixedPoints G W.M.F = {y | ∀ g ∈ G, g • y = y} := by
    aesop
  grind

/-- The difference of two shifted support slope averages is bounded by the input distance times the scale and the kernel norm. -/
theorem support_slope_average_sub_le_dist (θ : ℝ≥0) (u u' : W.M.F) :
    supportComplementSlopeAverage I₀ G s t w θ u - supportComplementSlopeAverage I₀ G s t w θ u' ≤ t * radialNorm w * dist u u' := by
  unfold supportComplementSlopeAverage
  rw [← Finset.expect_sub_distrib]
  refine (Finset.expect_le_expect fun g _ ↦ ?_).trans (Finset.expect_const Finset.univ_nonempty _).le
  refine (CompletedFamilyFiltration.slope_pairing_sub_le_dist_mul_norm ..).trans ?_
  rw [dist_scale_cone_points, mul_right_comm]
  have := radial_norm_nonneg w
  grw [dist_box_le_sum_dist, dist_self, add_zero] <;> positivity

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

/-- Two assemblies with jointly uniform inputs and bounded profiles have box norm at most six times the square of the common scale bound. -/
theorem box_assemblies_norm_le_six_mul_sq (hw : HasExplicitDigitIntervalCriteria) {n : ℕ} {M : ℝ} (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M)
    {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (ha4 : ∀ i μ, (a i μ : ℝ) ≤ 4 * M)
    (hProfileCoeffUpperBound : ∀ i μ, (c i μ : ℝ) ≤ 4 * M) {L L' : DigitSampleSpace → ZMod (p ^ n)} (hL : IsLocallyUniform (commonRefinement L L')) :
    radialNorm (assemblePrimePowerDigitFiltration exteriorLabel n a L ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n c L') ≤ 6 * M ^ 2 := by
  have h0 : 0 ≤ 4 * M := by positivity
  have h := Cone.radial_norm_digit_box_le exteriorLabel
    (Cone.FiniteGradedFamilyFiltration.bounded_decreasing_profile_pair_eval ha hc)
    (ϱ := (4 * M).toNNReal) (by
      intro i μ _
      rw [Real.le_toNNReal_iff_coe_le h0]
      fin_cases i
      exacts [ha4 .., hProfileCoeffUpperBound ..]) hL.uniform_fin_two_tuple_of_pair
  rw [assembleDigitBox, FiniteDigitModels.finset_box_fold_split_two, Real.coe_toNNReal _ h0, Fintype.card_fin] at h
  refine h.trans ?_
  norm_num only
  rw [mul_assoc 2]
  have h1 : Real.sqrt (2 * (n * Real.log p)) ≤ 3 / 2 * M := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  nlinarith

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

theorem first_digit_prepend (t : ZMod p) (r : ZMod (p ^ n)) :
    zmodBaseDigit p 0 (prependPrimeDigit n t r) = t ∧ dropLowestDigit p n (prependPrimeDigit n t r) = r := by
  unfold prependPrimeDigit
  rw [(drop_digit_and_low_digit_add_shift n _ r).1, (drop_digit_and_low_digit_add_shift n _ r).2]
  simp only [zmodBaseDigit, dropLowestDigit, ZMod.val_natCast, pow_zero, Nat.div_one, Nat.cast_zero, zero_add, and_self, ZMod.natCast_zmod_val,
    Nat.mod_eq_of_lt ((ZMod.val_lt t).trans_le (Nat.le_self_pow n.succ_ne_zero p)), Nat.div_eq_of_lt (ZMod.val_lt t)]

theorem eq_of_reduced_eq_and_top_digit_eq {y y' : ZMod (p ^ (n + 1))} (h : reducedSubspaceHom p n y = reducedSubspaceHom p n y') (h' : zmodBaseDigit p n y = zmodBaseDigit p n y') :
    y = y' := by
  refine DigitCombination.zmod_eq_of_all_digits_eq fun i hi ↦ ?_
  rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl|hi
  · exact h'
  exact (DigitCombination.truncate_eq_iff_low_digits_eq (Nat.le_succ n)).mp h i hi

variable {E₁ E₂ : DigitSampleSpace → ZMod (p ^ (n + 1))}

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


section Sums

variable {K : Set W.M.F} {u v : ℕ → DigitSampleSpace → ZMod p} (hK : IsFlatSubcone K) (hm : ∀ i < n, ∀ γ, IsDigitWeight p γ → D.specialFiberSingleDigitFiltration γ (u i) ∈ K)
  (hm' : ∀ i < n, ∀ γ, IsDigitWeight p γ → D.specialFiberSingleDigitFiltration γ (v i) ∈ K) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, IsDigitWeight p (β i)) (hβ' : ∀ i, IsDigitWeight p (β' i))

end Sums

/-- The squared distance under a nontrivial coordinate shear is twice the sum of the integrated squared positive weight gaps. -/
theorem digit_shear_box_dist_sq {E₁ V : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E₁ V)) {b k : ZMod p} (hb : b ≠ 0)
    (hk : k ≠ 0) {α γ : ℕ → ℝ → ℝ≥0} (hα : ∀ i, IsDigitWeight p (α i)) (hγ : ∀ i, IsDigitWeight p (γ i)) :
    dist (finsetBoxFold (Finset.range n) (fun i => D.specialFiberSingleDigitFiltration (α i) (zmodBaseDigit p i ∘ E₁)) ⊞₂
          finsetBoxFold (Finset.range n) fun i => D.specialFiberSingleDigitFiltration (γ i) (zmodBaseDigit p i ∘ V))
        (finsetBoxFold (Finset.range n) (fun i => D.specialFiberSingleDigitFiltration (α i) fun ω => b * zmodBaseDigit p i (E₁ ω) + k * zmodBaseDigit p i (V ω)) ⊞₂
          finsetBoxFold (Finset.range n) fun i => D.specialFiberSingleDigitFiltration (γ i) (zmodBaseDigit p i ∘ V)) ^ 2 =
      ∑ i ∈ Finset.range n, 2 * ∫ μ, ((α i μ - γ i μ : ℝ≥0) : ℝ) ^ 2 ∂D.m := open Finset FiniteDigitModels in by
  let z := carrylessLinearPairCombination b k E₁ V
  have hz := carryless_linear_pair_uniform_of_ne hb k hE
  have swap : carrylessLinearPairCombination k b V E₁ = z := by
    funext w
    simp [z, carrylessLinearPairCombination, add_comm]
  have hx := carryless_linear_pair_uniform_of_ne hk b (joint_uniform_swap hE)
  rw [swap] at hx
  let F := weightedDigitFiltration D n
  let P := α ⊓ γ
  let Q := α - γ
  have M i : IsDigitWeight p (P i) := (hα i).min (hγ i).1
  have R i : IsDigitWeight p (Q i) := (hα i).subtractProfiles (hγ i).1
  have Z i : IsDigitWeight p ((0 : ℕ → ℝ → ℝ≥0) i) := IsDigitWeight.const 0
  have A {x} (h : IsLocallyUniform (commonRefinement x V)) := weighted_pair_add_box_and_pairing D R Z M hγ h
  have add : Q + P = α := funext fun i ↦ funext fun μ ↦ tsub_add_min
  have B := weighted_digits_box_carryless_shear D M hγ (fun _ _ _ ↦ inf_le_right) hE hb k
  have C := weighted_digits_box_carryless_shear D R R (fun _ _ _ ↦ le_rfl) (joint_uniform_swap hE) hk b
  rw [swap, cone_box_comm, cone_box_comm _ (F Q E₁)] at C
  have a := A hE
  have d := A hz
  simp only [add, zero_add, weighted_digit_filtration_zero D hE.snd, box_zero_right,
    cone_pairing_zero_left, add_zero] at a d
  have diff := model_dist_eq_of_pairing_add (F P E₁ ⊞₂ F γ V) (F Q E₁) (F Q z) (by
    dsimp only [F]
    rw [C, (weighted_pair_add_box_and_pairing D M hγ R R hE).2,
      cone_pairing_comm (F P E₁ ⊞₂ F γ V) (F Q E₁), a.2, ← B, cone_pairing_comm _ (F Q z), d.2, cone_pairing_comm (F P E₁)]
    congr 1
    rw [(weighted_digits_add_smul_pairing hγ R 1 hE.snd).2.2,
      (weighted_digits_add_smul_pairing R M 1 hz.joint_uniform_fst).2.2]
    refine sum_congr rfl fun i _ ↦ ?_
    congr 1
    funext μ
    rcases le_total (α i μ) (γ i μ) with h|h <;> simp [Q, P, tsub_eq_zero_of_le h, inf_eq_right.mpr h, mul_comm]) 1
  rw [one_smul] at diff
  have hd : F α z = finsetBoxFold (range n) (fun i ↦ D.specialFiberSingleDigitFiltration (α i)
      fun ω ↦ b * zmodBaseDigit p i (E₁ ω) + k * zmodBaseDigit p i (V ω)) :=
    DigitFiltrations.finset_box_fold_congr_on fun i hi ↦ congrArg _ (digit_carryless_linear_pair_combination b k E₁ V (mem_range.mp hi))
  have r := weighted_digit_filtration_regular (D := D) (j := n) R
  have he := hE.joint_uniform_fst
  have h := hz.joint_uniform_fst
  erw [← hd, a.1, d.1, B, diff, dist_sq_eq_norm_sq_sub_pairing,
    ← cone_pairing_self, ← cone_pairing_self,
    (weighted_digits_add_smul_pairing R R 1 he).2.2,
    (weighted_digits_add_smul_pairing R R 1 h).2.2,
    pairing_eq_zero_of_indep hx.indep_generated_of_disjoint_supports.symm (r.replication_bound _ he)
      (r.eqv.idempotent_fixes_image he) (r.eqv.idempotent_fixes_image h),
    mul_zero, sub_zero, ← two_mul, mul_sum]
  simp [Q, sq]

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
  have hV0 : zmodBaseDigit p 0 ∘ V = T := funext fun ω ↦ (first_digit_prepend _ _).1
  have hVR : dropLowestDigit p n ∘ V = R := funext fun ω ↦ (first_digit_prepend _ _).2
  have H₃ : IsLocallyUniform (commonRefinement E₁ V) := by
    refine hE.uniform_of_same_fibers fun x y ↦ ?_
    simp only [commonRefinement, Prod.mk.injEq]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by simp [V,T,R,h], fun h ↦
      eq_of_reduced_eq_and_top_digit_eq (by simpa [V, R, first_digit_prepend] using congrArg (dropLowestDigit p n) h)
        (by simpa [V, T, first_digit_prepend] using congrArg (zmodBaseDigit p 0) h)⟩
  let e := Equiv.ofBijective _ (bijective_low_digit_and_drop (p := p) n)
  have H₁ : IsLocallyUniform (commonRefinement (commonRefinement E₁ R) T) := by
    rw [← hVR, ← hV0]
    exact DigitProbabilityLemmas.locally_uniform_comp_equiv H₃
      (((Equiv.refl _).prodCongr (e.trans (Equiv.prodComm ..))).trans (Equiv.prodAssoc ..).symm)
  have H₂ : IsLocallyUniform (commonRefinement (commonRefinement L' T) R) := by
    rw [← hVR, ← hV0]
    exact DigitProbabilityLemmas.locally_uniform_comp_equiv (WeightedDigitAssembly.joint_uniform_add_left H₃ β κ)
      (((Equiv.refl _).prodCongr e).trans (Equiv.prodAssoc ..).symm)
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
  have mk x : (p : ZMod (p ^ (n+1))) * κ * E₂ x = κ * up p n (R x) := by
    unfold R
    rw [Function.comp_apply, shift_digit_truncation_eq_mul_base]
    ring
  have dL : IsDeterminedBy L (commonRefinement E₁ R) := by grind [IsDeterminedBy]
  have iT : Indep T (commonRefinement E₁ R) := H₁.indep_generated_of_disjoint_supports.symm
  have hJ : (fun ω => L ω + (κ : ZMod (p ^ (n + 1))) * ((T ω).val : ZMod (p ^ (n + 1)))) = L' := by
    funext x
    simp only [hL, hL', hV, prependPrimeDigit, mk]
    ring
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
    · simpa [hϖ] using (DigitProfilePairing.digit_weight_restrict_profile (p := p) hc i).1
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
        rw [← digit_drop_lowest_digit, (first_digit_prepend _ _).2]]
      simp [hϖ]
  have n1 : DigitFiltrations.IsReductionCompatible (truncationSumFiltration W (n + 1) V) (F ⊞₂ P₂) (weightedDigitFiltration D (n + 1) ϖ V) := by
    rw [show truncationSumFiltration W (n + 1) V = ((n : ℝ≥0) / ϱ) • F ⊞₂ truncationSumFiltration W n R by
      rw [(truncation_sum_succ H₃.snd).1, hV0, hVR, hF, smul_smul, div_mul_cancel₀ _ (by positivity : ϱ ≠ 0)],
      e₂, ← carrylessPairSum]
    exact DigitCombination.segment_relation_box_indep_factor (iT.mono (fun _ _ h => h) dR) hFn hFT (truncation_sum_nonnegative_fixed hR₁).2 (e₂ ▸ h₂)
      ((weighted_digit_filtration_regular (D := D) (fun i ↦ (DigitProfilePairing.digit_weight_restrict_profile hc i).1)).eqv.idempotent_fixes_image hR₁) ((n : ℝ≥0) / ϱ) (assembled_filtration_dominated_by_model S hc hR₁)
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero n) (Fact.out : p.Prime).one_lt⟩
  have h00 : zmodBaseDigit p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by simp [zmodBaseDigit]
  have h01 : zmodBaseDigit p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by simp [zmodBaseDigit, ZMod.val_one]
  have hFV : IsFixedOverVariable V (F ⊞₂ P₂) := EntropyProjection.stabilizer_fixed_box
    (hFT.mono (hV0 ▸ DigitCombination.determined_by_of_comp (zmodBaseDigit p 0) V))
    (h₂.mono (hVR ▸ DigitCombination.determined_by_of_comp (dropLowestDigit p n) V))
  have wa i := (DigitProfilePairing.digit_weight_restrict_profile (p := p) ha i).1
  let γ : Fin 2 → ℕ → ℝ → ℝ≥0 := ![fun i ↦ restrictToDigitInterval p (a i), ϖ]
  have hw : ∀ α i, IsDigitWeight p (γ α i) := Fin.forall_fin_two.2 ⟨wa, hϖw⟩
  have chain (b : (ZMod (p ^ (n+1)))ˣ) (k : ZMod (p ^ (n+1))) :=
    let g := !![(b : ZMod (p ^ (n+1))), k; 0, 1]
    let U := fun ω ↦ (b : ZMod (p ^ (n+1))) * E₁ ω + k * V ω
    let hu := (WeightedDigitAssembly.joint_uniform_add_left H₃ b k).joint_uniform_fst
    have e : windowLogLinearForm (g 0) ![E₁, V] = U := by funext; simp [windowLogLinearForm, Fin.sum_univ_two, g, U]
    have f : windowLogLinearForm (g 1) ![E₁, V] = V := by funext; simp [windowLogLinearForm, Fin.sum_univ_two, g]
    substitutionPullback hJU g ((Matrix.isUnit_iff_isUnit_det _).2 (by simp [g])) γ hw
      ![assemblePrimePowerDigitFiltration S (n+1) a U, F ⊞₂ P₂]
      (Fin.forall_fin_two.2 ⟨by rw [e]; exact Ra.eqv.idempotent_fixes_image hu, by rw [f]; exact hFV⟩)
      (Fin.forall_fin_two.2 ⟨by rw [e]; exact assembled_filtration_dominated_by_model S ha hu, by rw [f]; exact n1⟩) hp
  have X := chain 1 0
  have Y := chain β κ
  have lin (b : Fin 2 → ZMod p) (u : Fin 2 → DigitSampleSpace → ZMod p) :
      windowLogLinearForm b u = fun ω ↦ b 0 * u 0 ω + b 1 * u 1 ω := by
    funext; simp [windowLogLinearForm, Fin.sum_univ_two]
  simp [FiniteDigitModels.finset_box_fold_split_two, linearCombinationAtDigit, lin,
    Fin.sum_univ_two, γ, h00, h01] at X Y
  obtain ⟨B, hB⟩ := IsLocallyUniform.exists_block_of_uniform hJU
  obtain ⟨oppositeFiltration, opposite_pairs, -, -, -, dictionaryKeyBits⟩ := frame_truncation_has_opposite (W := W) hJU hB
  have hRightSummandCompatible := FiniteDigitModels.opposite_compatible_set_is_cone opposite_pairs
  have hM i (hi : i < n+1) {δ} (hδ : IsDigitWeight p δ) {f : DigitSampleSpace → ZMod p}
      (hf : IsLocallyUniform f) (hfo : IsDeterminedBy f (fun ω α ↦ zmodBaseDigit p i (![E₁,V] α ω))) :=
    dictionaryKeyBits i hi _ (((D.eqv _ hδ).idempotent_fixes_image hf).mono hfo)
  have hU i (hi : i < n+1) := FiniteDigitModels.uniform_digit_of_lt_length H₃ hi
  have hPairOrthShifted := hRightSummandCompatible.finsetBoxFold (s := range (n + 1)) (u := fun i => D.specialFiberSingleDigitFiltration (ϖ i) (zmodBaseDigit p i ∘ V)) fun i hi => hM i (mem_range.1 hi) (hϖw i) (hU i (mem_range.1 hi)).snd fun ω ω' h => by simpa using congrFun h 1
  have hb := (is_unit_iff_lowest_digit_ne_zero _).1 β.isUnit
  have hk := (is_unit_iff_lowest_digit_ne_zero _).1 κ.isUnit
  have near := ray_dist_le_dist (frameTruncationSum W (n+1) ![E₁,V]) (P₁ ⊞₂ (F ⊞₂ P₂)) (P₄ ⊞₂ (F ⊞₂ P₂))
  rw [X.ray_dist_eq_transport_dist, ray_dist_comm, Y.ray_dist_eq_transport_dist, ray_dist_comm] at near
  erw [ray_dist_eq_dist_of_compatible opposite_pairs
      (opposite_pairs.is_split_along_box (hRightSummandCompatible.finsetBoxFold fun i hi => hM i (mem_range.1 hi) (wa i)
        (hU i (mem_range.1 hi)).joint_uniform_fst fun ω ω' h => by simpa using congrFun h 0) hPairOrthShifted)
      (opposite_pairs.is_split_along_box (hRightSummandCompatible.finsetBoxFold fun i hi => hM i (mem_range.1 hi) (wa i)
        (uniform_field_combo_of_left_ne_zero (hU i (mem_range.1 hi)) hb (zmodBaseDigit p 0 (κ : ZMod (p ^ (n+1))))) fun ω ω' h => by
          have h0 := congrFun h 0
          have h1 := congrFun h 1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
          grind) hPairOrthShifted)] at near
  refine le_trans (le_of_eq ?_) ((pow_le_pow_left₀ dist_nonneg near 2).trans_eq ?_)
  · erw [digit_shear_box_dist_sq D H₃ hb hk wa hϖw,
        SingleDigitFiltrationSystem.digit_measure_eq_logDigitMeasure D hp, sum_range_succ', mul_sum]
    have h0 μ : restrictToDigitInterval p (a 0) μ - ϖ 0 μ = 0 :=
      tsub_eq_zero_of_le ((Set.indicator_le_self _ _ μ).trans (hA' μ))
    simp only [h0, NNReal.coe_zero, zero_pow (by decide : 2 ≠ 0), integral_zero, mul_zero, add_zero]
    refine sum_congr rfl fun m _ => ?_
    congr 1
    unfold digitWeightPairing
    congr 1
    funext μ
    simp only [hϖ, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    by_cases h : μ ∈ openDigitInterval p
    · simp [restrictToDigitInterval, Set.indicator_of_mem h, sq]
    · simp [restrictToDigitInterval, Set.indicator_of_notMem h]
  ·
      rw [← hS, (box_dist_assoc_of_indep hE.indep_generated_of_disjoint_supports (Ra.replication_bound E₁ hE₁) h₁ (hFT.mono fun _ _ h => by simp [T, h]) (h₂.mono fun _ _ h => by simp [R, h])).2,
        cone_box_comm P₁ F, ← (box_dist_assoc_of_indep iT hFn hFT (h₁.mono dE) (h₂.mono dR)).2,
        (box_dist_assoc_of_indep iT hFn hFT (EntropyProjection.stabilizer_fixed_box (h₁.mono dE) (h₂.mono dR)) (EntropyProjection.stabilizer_fixed_box (h₃.mono dL) (h₂.mono dR))).1]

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
  obtain ⟨I, hI, hI'⟩ := DigitProbability.tight_of_eventual_support_bound hX hX'
  have hp := DigitProbabilityLemmas.depends_on_pair_same_set hI hI'
  have ht0 : 0 ≤ Real.log t.card := Real.log_nonneg (by exact_mod_cast Finset.card_pos.2 ⟨_, ht fun _ ↦ 0⟩)
  refine Real.sqrt_le_sqrt (le_trans ?_ ((entropy_budget_le hπ ht0).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh hτ))))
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
    le_antisymm (entropy_le_of_fiber_imp (integerNodeProjectiveConv.commonRefinement hZ') fun _ _ h ↦ congrArg Prod.swap h)
      (entropy_le_of_fiber_imp (hZ'.commonRefinement integerNodeProjectiveConv) fun _ _ h ↦ congrArg Prod.swap h)] at h2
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
  rw [prod_insert (by grind [digitCoordinate]), prod_insert (by grind [digitCoordinate]), prod_singleton]
  simp [AlphabetFamily.size, digitCoordinate, Nat.sub_add_cancel hH, Nat.sub_add_cancel hN]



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

private theorem mismatch_rename_le {Γ Δ : Type} {X : DigitSampleSpace → Γ} {Z : DigitSampleSpace → Δ}
    (hX : Loc X) (hZ : Loc Z) (f : Δ → Γ) {τ : ℝ}
    (h : uniformEventProb (fun o ↦ X o ≠ f (Z o)) ≤ τ) (g : DigitRenamingGroup) (hg : renameDigits g Z = Z) :
    uniformEventProb (fun o ↦ X o ≠ renameDigits g X o) ≤ 2 * τ := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add h ((digit_event_prob_rename g
    (DigitProbability.loc_map_pair hX hZ fun x z ↦ x ≠ f z)).trans_le h))
  refine DigitProbability.eventProb_le_add_of_covered fun o a b ↦ ?_
  change ¬(renameDigits g X o ≠ f (renameDigits g Z o)) at b
  rw [hg] at b
  grind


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
  have hConjugatedMem (g : DigitRenamingGroup) (hg : renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) α :=
    mismatch_rename_le ((locally_uniform_pi_iff.mp hE.1).1 α).1 ⟨I₀,hV α⟩
      (fun z : ℤ ↦ (z : ZMod (p ^ n))) (hE.2 α) g
      (DigitProjectionLemmas.rename_eq_of_fixes_determining_variable
        (DigitProjectionLemmas.determined_by_restrict_of_depends_on (hV α)) hg)
  have hIndexedEstimate : ∀ {b : ℕ → ℝ → ℝ≥0}, IsBoundedDecreasingDigitProfile n b → (∀ i μ, (b i μ : ℝ) ≤ ϱ) →
      ∀ {F F' : DigitSampleSpace → ZMod (p ^ n)}, IsLocallyUniform F → IsLocallyUniform F' → uniformEventProb (fun o => F o - F' o ≠ 0) ≤ 4 * τ →
      dist (assemblePrimePowerDigitFiltration S n b F) (assemblePrimePowerDigitFiltration S n b F') ≤ 4 * ϱ * √B := by
    intro b hb hUpperProfileInitialBound F F' hF hF' hq
    have d := Cone.dist_assemble_le_sqrt_diff_entropy (S := S) hb (ϱ := ϱ.toNNReal)
      (fun μ _ ↦ (Real.le_toNNReal_iff_coe_le hShiftNonneg).2 (hUpperProfileInitialBound 0 μ)) hF hF'
    rw [Real.coe_toNNReal _ hShiftNonneg] at d
    refine d.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
    have e := entropy_le_of_prob_ne_constant (DigitProbability.loc_map_pair hF.1 hF'.1 fun x y ↦ x - y) 0
    rw [ZMod.card, Nat.cast_pow, Real.log_pow] at e
    have h0 := DigitProbability.uniform_event_prob_nonneg (fun o ↦ F o - F' o ≠ 0)
    exact e.trans (add_le_add (Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩
      ⟨by linarith,by linarith⟩ hq) (mul_le_mul_of_nonneg_right hq (by positivity)))
  have hEtaPos : 0 ≤ 8 * ϱ * √B := by positivity
  obtain ⟨J, shift_scale_tendsto_atTop⟩ := hE.1.1
  have hJ' : DependsOn (fun o α => E α o) ((I₀ ∪ J : Finset RichIndex) : Set RichIndex) :=
    shift_scale_tendsto_atTop.mono (coe_subset.2 subset_union_right)
  refine (dist_comm _ _).trans_le ( StabilizerProjection.proj_stabilizer_mem_of_orbit_mem (I₀ := ∅) (disjoint_empty_right _)
    ((DigitProjectionLemmas.depends_on_restrict_digit_coordinates I₀).mono (coe_subset.2 subset_union_left)) ((fixed_off_is_closed_cone (X := W.M.F) (I₀ ∪ J)).1.box _ (((Cone.prime_power_digit_replication_family S ha).eqv.idempotent_fixes_image hL).fixed_off_of_depends_on (fun x y hxy => by
    have h := congrArg (fun e => e 0 + (v : ZMod (p ^ n)) * e 1) (hJ' hxy)
    simpa [scalarOrMapDef] using h)) _
      (((Cone.prime_power_digit_replication_family S hc).eqv.idempotent_fixes_image hRealTermsNonneg).fixed_off_of_depends_on fun x y hxy => congrFun (hJ' hxy) 1))
    (closed_ball_nonempty_closed_convex _ hEtaPos) fun g _ hg _ _ ↦ ?_)
  rw [Metric.mem_closedBall, dist_comm]
  have h0 := hConjugatedMem g hg 0
  have h1 := hConjugatedMem g hg 1
  have := le_trans (DigitProbability.uniform_event_prob_nonneg _) (hE.2 0)
  rw [smul_box_eq, (Cone.prime_power_digit_replication_family S ha).eqv g L hL,
    (Cone.prime_power_digit_replication_family S hc).eqv g _ hRealTermsNonneg]
  refine (dist_box_le_sum_dist ..).trans ((add_le_add
    (hIndexedEstimate ha hab hL (hL.renameDigits g) ?_)
    (hIndexedEstimate hc hcb hRealTermsNonneg (hRealTermsNonneg.renameDigits g)
      ((DigitProbabilityLemmas.fin_prob_congr fun _ ↦ sub_ne_zero).trans_le (by linarith)))).trans_eq (by ring))
  refine le_trans (DigitProbability.eventProb_le_add_of_covered ?_) ((add_le_add h0 h1).trans_eq (by ring))
  intro o a b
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
  have hConjugatedMem g hg i := mismatch_rename_le (hu.1 i).1 integerNodeProjectiveConv (f i) (hf i) g hg
  obtain ⟨I, hI⟩ := integerNodeProjectiveConv
  obtain ⟨J, shift_scale_tendsto_atTop⟩ := hF.1
  have hCopySupportControl : IsFixedOffCoordinates (I ∪ J) (Cone.assembleDigitBox exteriorLabel n A F) := (Cone.digit_box_stabilizer_fixed exteriorLabel hA hF).fixed_off_of_depends_on (shift_scale_tendsto_atTop.mono (Finset.coe_subset.2 Finset.subset_union_right))
  have hmem := StabilizerProjection.proj_stabilizer_mem_of_orbit_mem (I₀ := ∅) (Finset.disjoint_empty_right _) (hI.mono (Finset.coe_subset.2 Finset.subset_union_left)) hCopySupportControl
    (closed_ball_nonempty_closed_convex (Cone.assembleDigitBox exteriorLabel n A F) hEtaPos) (fun g _ hg _ _ => by
      rw [Metric.mem_closedBall, (Cone.digit_box_replication_family exteriorLabel hA).eqv g F hF, dist_comm]
      refine (dist_finset_box_fold_le_sum _ _ _).trans ((Finset.sum_le_card_nsmul _ _
        (4 * ϱ * entropyMismatchRadius (2 * τ') (n * Real.log p)) fun i _ ↦ ?_).trans_eq (by grind))
      exact multidigit_dist_le_mismatch_modulus exteriorLabel (hA i) (hShiftNonneg i 0)
        (hu.1 i) ((hu.1 i).renameDigits g) (hConjugatedMem g hg i))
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
