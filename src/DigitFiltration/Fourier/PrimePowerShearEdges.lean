module

public import DigitFiltration.Fourier.StepRemoval
public import DigitFiltration.Profiles.GaussianMomentBoundsPart2
public import DigitFiltration.Shears.CarrylessComparison
public import DigitFiltration.Windows.SmallBiasCones
public import DigitFiltration.Assembly.FractionalSteps
public import DigitFiltration.Assembly.TruncationAndStability
public import DigitFiltration.Assembly.AdaptedOverlapPairings
public import DigitFiltration.Assembly.ProfileOrder
public import DigitFiltration.Lifts.PlaneWindowEstimates
public import DigitFiltration.Replication.IndependentCones
public import Amplification.Theta.ProfileInterlacing
public import DigitFiltration.Profiles.LogarithmicPairings
public import Amplification.Windows.InterpolationScales
public import PrimeEstimate.QuarticSmoothing
public import DigitFiltration.Equivariance.PrimePowerActions

/-! Proves linearity of projective assembly, bounds slopes of shifted Fourier kernels, and lifts shear midpoints using top digits and auxiliary labels. -/

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.ProjectiveAssemblyLinearity
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

omit [Fact p.Prime] in
theorem set_digit_weight_le_prime {U : Set ℝ} (hUI : U ⊆ openDigitInterval p) (μ : ℝ) : restrictedIdentityWeight U μ ≤ (p : ℝ≥0) :=
  Set.indicator_apply_le' (fun hμ => Real.toNNReal_le_iff_le_coe.2 (by exact_mod_cast (hUI hμ).2.le))
    fun _ => zero_le

omit [Fact p.Prime] in
theorem restrict_set_digit_weight_of_subset {U : Set ℝ} (hUI : U ⊆ openDigitInterval p) : ShuktaAnalysis.restrictToDigitInterval p (restrictedIdentityWeight U) = restrictedIdentityWeight U := by
  simp only [ShuktaAnalysis.restrictToDigitInterval, restrictedIdentityWeight, Set.indicator_indicator, Set.inter_eq_right.mpr hUI]

theorem bounded_decreasing_smul_profile {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (t : ℝ≥0) : IsBoundedDecreasingDigitProfile n (t • a) :=
  Cone.bounded_decreasing_profile_smul ha t

theorem bounded_decreasing_digit_profile_add {a b : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) : IsBoundedDecreasingDigitProfile n (a + b) :=
  Cone.FiniteGradedFamilyFiltration.bounded_decreasing_digit_profile_add ha hb

theorem bounded_decreasing_profile_finset_sum {κ : Type} (t : Finset κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ i ∈ t, IsBoundedDecreasingDigitProfile n (a i)) :
    IsBoundedDecreasingDigitProfile n (∑ i ∈ t, a i) :=
  Finset.sum_induction _ (IsBoundedDecreasingDigitProfile n) (fun _ _ => bounded_decreasing_digit_profile_add)
    (Cone.DigitProfileTruncation.bounded_decreasing_digit_profile_zero n) ha

omit [Fact p.Prime] in
theorem is_bounded_decreasing_prefix_profile {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {j : ℕ} (hj : j ≤ n) :
    IsBoundedDecreasingDigitProfile n (buildLocalModel j (restrictedIdentityWeight U)) :=
  Cone.bounded_decreasing_profile_of_step hj (measurable_real_toNNReal.indicator hU) (set_digit_weight_le_prime hUI)

omit [Fact p.Prime] in
private theorem bounded_split_profile {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p)
    {m : ℕ} (hm : m < n) {c : ℝ≥0} (hc : c ≤ 1) :
    IsBoundedDecreasingDigitProfile n (fun i => if i < m then restrictedIdentityWeight U
      else if i = m then c • restrictedIdentityWeight U else 0) := by
  have hg := measurable_real_toNNReal.indicator hU
  have hle (μ : ℝ) : (c • restrictedIdentityWeight U) μ ≤ restrictedIdentityWeight U μ :=
    mul_le_of_le_one_left zero_le hc
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩ <;> dsimp only <;> split_ifs <;>
    first | omega | rfl | exact hg | exact hg.const_smul _ | exact measurable_const
          | exact set_digit_weight_le_prime hUI μ | exact (hle μ).trans (set_digit_weight_le_prime hUI μ)
          | exact hle μ | exact zero_le

omit [Fact p.Prime] in
theorem upper_split_profile_bounded_decreasing {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ} (hm : m < n)
    {ε : ℝ≥0} : IsBoundedDecreasingDigitProfile n (upperSplitDigitProfile U m ε) :=
  bounded_split_profile hU hUI hm tsub_le_self

omit [Fact p.Prime] in
theorem lower_split_profile_bounded_decreasing {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ} (hm : m < n)
    {ε : ℝ≥0} (hε : ε ≤ 1) : IsBoundedDecreasingDigitProfile n (lowerSplitDigitProfile U m ε) :=
  bounded_split_profile hU hUI hm hε

theorem sum_pairing_le_finset_box_pairing {X σ : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] (z : X) (s : Finset σ)
    (u : σ → X) : ∑ i ∈ s, conePairing z (u i) ≤ conePairing z (finsetBoxFold s u) :=
  Shukta.DigitFiltrations.pairing_finset_box_fold z s u

/-- At a fixed projective point all bounded decreasing profile assemblies on the same uniform pair lie in a common flat subcone. -/
theorem exists_flat_subcone_projective_assembly (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (s : OnePoint (ZMod p)) :
    ∃ ℒ : Set W.M.F, IsFlatSubcone ℒ ∧
      ∀ a c : ℕ → ℝ → ℝ≥0, IsBoundedDecreasingDigitProfile n a → IsBoundedDecreasingDigitProfile n c → projectiveDigitPair S n a c E₁ E₂ s ∈ ℒ := by
  obtain ⟨ℒ, hCommonFlatSubcone, hG, -⟩ := FlatWindowPairing.exists_measure_of_antitone_slices S (projective_pair_uniform_and_equivalent (p := p) hE s).1
  refine ⟨ℒ, hCommonFlatSubcone, fun a c ha hc => ?_⟩
  exact hCommonFlatSubcone.box _
    (hCommonFlatSubcone.finset_box_fold_mem_cone fun m hm =>
      (hG (is_small_bias_of_profile_difference ha m) (Finset.mem_range.1 hm)).1) _
    (hCommonFlatSubcone.finset_box_fold_mem_cone fun m hm =>
      (hG (is_small_bias_of_profile_difference hc m) (Finset.mem_range.1 hm)).2)

theorem projective_assembly_smul_profiles {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (t : ℝ≥0) (s : OnePoint (ZMod p)) : projectiveDigitPair S n (t • a) (t • c) E₁ E₂ s = t • projectiveDigitPair S n a c E₁ E₂ s :=
  Cone.FiniteGradedFamilyFiltration.projective_assembly_smul_profiles S ha hc t hE s

/-- A weighted finite box sum of projective assemblies at a common point equals the assembly of the two weighted profile sums. -/
theorem box_sum_projective_assemblies_eq {κ : Type} (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (s : OnePoint (ZMod p)) (t : Finset κ)
    (w : κ → ℝ≥0) (a c : κ → ℕ → ℝ → ℝ≥0) (ha : ∀ i ∈ t, IsBoundedDecreasingDigitProfile n (a i)) (hc : ∀ i ∈ t, IsBoundedDecreasingDigitProfile n (c i)) :
    finsetBoxFold t (fun i => w i • projectiveDigitPair S n (a i) (c i) E₁ E₂ s) =
      projectiveDigitPair S n (∑ i ∈ t, w i • a i) (∑ i ∈ t, w i • c i) E₁ E₂ s := by
  classical
  obtain ⟨ℒ, hCommonFlatSubcone, hmem⟩ := exists_flat_subcone_projective_assembly S hE s
  induction t using Finset.induction_on with
  | empty =>
    have hl := (projective_pair_uniform_and_equivalent (p := p) hE s).1
    simp [projectiveDigitPair, indexedStep, assemble_prime_power_zero_profile S hl.joint_uniform_fst,
      assemble_prime_power_zero_profile S hl.snd, box_zero_right]
  | insert i t hi ih =>
    have ha' := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hc' := fun j hj => hc j (Finset.mem_insert_of_mem hj)
    have hai := ha i (Finset.mem_insert_self i t)
    have hci := hc i (Finset.mem_insert_self i t)
    rw [finset_box_fold_insert_of_mem_cone hCommonFlatSubcone hi (fun j hj => hCommonFlatSubcone.smul _ _ (hmem _ _ (ha j hj) (hc j hj))),
      ih ha' hc', Finset.sum_insert hi, Finset.sum_insert hi,
      projective_digit_pair_add S (bounded_decreasing_smul_profile hai _) (bounded_decreasing_profile_finset_sum t fun j hj => bounded_decreasing_smul_profile (ha' j hj) _)
        (bounded_decreasing_smul_profile hci _) (bounded_decreasing_profile_finset_sum t fun j hj => bounded_decreasing_smul_profile (hc' j hj) _) hE s,
      projective_assembly_smul_profiles S hai hci hE]

theorem embedding_filtration_box {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M M' : RankedSubspaceSystem.{0} K}
    (φ : M.toSubspaceSystem.Hom M'.toSubspaceSystem) (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := M') (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A) (ξ η : CompletedFamilyFiltration Λ M) :
    CompletedFamilyFiltration.hom φ hφ (ξ ⊞₂ η) = CompletedFamilyFiltration.hom φ hφ ξ ⊞₂ CompletedFamilyFiltration.hom φ hφ η :=
  ValuedFiltration.map_box_of_preserves_inf _ _ _ (CompletedSubspaceFamily.completed_family_hom_inf φ hφ) ξ η

theorem embedding_filtration_smul {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M M' : RankedSubspaceSystem.{0} K}
    (φ : M.toSubspaceSystem.Hom M'.toSubspaceSystem) (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := M') (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A) (t : ℝ≥0)
    (ξ : CompletedFamilyFiltration Λ M) : CompletedFamilyFiltration.hom φ hφ (t • ξ) = t • CompletedFamilyFiltration.hom φ hφ ξ :=
  ValuedFiltration.map_valuation_preserving_smul _ _ _ t ξ

theorem rank_preserving_map_fourier_comparison {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M M' : RankedSubspaceSystem.{0} K}
    (φ : M.toSubspaceSystem.Hom M'.toSubspaceSystem) (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := M') (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A) {σ : Type}
    (s : Finset σ) (u : σ → CompletedFamilyFiltration Λ M) : CompletedFamilyFiltration.hom φ hφ (finsetBoxFold s u) = finsetBoxFold s fun i => CompletedFamilyFiltration.hom φ hφ (u i) := by
  unfold finsetBoxFold
  simp only [List.foldr_map]
  have hz : CompletedFamilyFiltration.hom φ hφ (0 : CompletedFamilyFiltration Λ M) = 0 :=
    ValuedFiltration.map_valuation_preserving_zero _ _ _
  simpa [hz] using (List.foldr_hom (CompletedFamilyFiltration.hom φ hφ)
    (fun i y => (embedding_filtration_box φ hφ (u i) y).symm)
    (l := s.toList) (init := 0)).symm

theorem digit_pairing_of_two_scaled_weights (c d : ℝ≥0) (g g' : ℝ → ℝ≥0) : digitWeightPairing p (c • g) (d • g') = c * d * digitWeightPairing p g g' := by
  simp [digitWeightPairing, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  grind

theorem profile_pairing_smul_weights_eq_sum (α β : ℕ → ℝ≥0) (g g' : ℝ → ℝ≥0) :
    limitTowerPairing p n (fun k => α k • g) (fun k => β k • g') =
      (∑ k ∈ Finset.range n, (α k : ℝ) * β k) * digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p g) (ShuktaAnalysis.restrictToDigitInterval p g') := by
  simp [limitTowerPairing, Cone.FractionalStepPairings.restrict_digit_interval_smul, digit_pairing_of_two_scaled_weights, Finset.sum_mul]

theorem profile_pairing_scaled_weight_sum (a : ℕ → ℝ → ℝ≥0) (β : ℕ → ℝ≥0) (g : ℝ → ℝ≥0) :
    limitTowerPairing p n a (fun k => β k • g) = ∑ k ∈ Finset.range n, (β k : ℝ) * digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (a k)) (ShuktaAnalysis.restrictToDigitInterval p g) := by
  simp [limitTowerPairing, Cone.FractionalStepPairings.restrict_digit_interval_smul,
    Cone.ProjectiveProfileDecomposition.digit_weight_pairing_smul_right]

theorem set_weight_pairing_zero_of_disjoint {U U' : Set ℝ} (h : Disjoint U U') : digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U') = 0 := by
  have h0 : ∀ μ, (restrictedIdentityWeight U μ : ℝ) * restrictedIdentityWeight U' μ = 0 := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp [restrictedIdentityWeight, (Set.disjoint_left.1 h hμ)]
    · simp [restrictedIdentityWeight, hμ]
  simp [digitWeightPairing, h0]

theorem step_profile_eq_cutoff_smul (j : ℕ) (g : ℝ → ℝ≥0) :
    buildLocalModel j g = fun k => (if k < j then (1 : ℝ≥0) else 0) • g := by
  aesop


theorem lower_split_profile_eq_smul_set_weight (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) :
    lowerSplitDigitProfile U m ε = fun k => (if k < m then (1 : ℝ≥0) else if k = m then ε else 0) • restrictedIdentityWeight U := by
  aesop

/-- A double sum with constant diagonal and off-diagonal values splits according to the counts of diagonal and off-diagonal ordered pairs. -/
theorem sum_sum_eq_diagonal_off_diagonal {α : Type} (t : Finset α) (f : α → α → ℝ) (A B : ℝ) (hA : ∀ v ∈ t, f v v = A)
    (hB : ∀ v ∈ t, ∀ w ∈ t, v ≠ w → f v w = B) :
    ∑ v ∈ t, ∑ w ∈ t, f v w = t.card * A + t.card * (t.card - 1) * B := by
  classical
  have h : ∀ v ∈ t, ∑ w ∈ t, f v w = A + (t.card - 1) * B := by
    intro v statusFlagWeight
    have h1 : 1 ≤ t.card := by grind
    rw [← Finset.add_sum_erase t _ statusFlagWeight, hA v statusFlagWeight,
      Finset.sum_congr rfl fun w hw => hB v statusFlagWeight w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm,
      Finset.sum_const, Finset.card_erase_of_mem statusFlagWeight, nsmul_eq_mul]
    simp_all
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  ring

end ShuktaAnalysis.ProjectiveAssemblyLinearity
namespace ShuktaAnalysis.DigitCutoffIdentities
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}




theorem is_digit_weight_restrict_profile {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (i : ℕ) : IsDigitWeight p (ShuktaAnalysis.restrictToDigitInterval p (a i)) :=
  (Cone.is_small_bias_of_profile_slice ha i).1


end ShuktaAnalysis.DigitCutoffIdentities
namespace ShuktaAnalysis.ShiftedStepKernelBounds
open ShuktaAnalysis.Cone Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone.ProfileStepRemoval ProjectiveAssemblyLinearity

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

theorem restrict_digit_set_weight_eq {U : Set ℝ} (hUI : U ⊆ openDigitInterval p) : ShuktaAnalysis.restrictToDigitInterval p (restrictedIdentityWeight U) = restrictedIdentityWeight U :=
  restrict_set_digit_weight_of_subset hUI

theorem bounded_decreasing_full_depth_step {γ : ℝ → ℝ≥0} (hm : Measurable γ) (hb : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) :
    IsBoundedDecreasingDigitProfile n (buildLocalModel n γ) := by
  obtain ⟨_, hB⟩ := hb
  exact Cone.bounded_decreasing_profile_of_step le_rfl hm hB

theorem indicator_full_depth_step {U : Set ℝ} (hU : MeasurableSet U) : IsBoundedDecreasingDigitProfile n (buildLocalModel n (U.indicator 1)) :=
  bounded_decreasing_full_depth_step (measurable_const.indicator hU) ⟨1, fun μ => by by_cases hμ : μ ∈ U <;> simp [hμ]⟩

/-- Each of the two adapted basis coordinates factors through the original coordinate pair. -/
theorem adapted_basis_coords_factor {v : OnePoint (ZMod p)} {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') :
    IsDeterminedBy L (commonRefinement E₁ E₂) ∧ IsDeterminedBy L' (commonRefinement E₁ E₂) := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  constructor <;> intro ω ω' h <;> simp only [commonRefinement, Prod.mk.injEq] at h <;> simp [windowLogLinearForm, Fin.sum_univ_two, h.1, h.2]

theorem total_digit_weight_smul_set {U : Set ℝ} (c : ℝ≥0) : digitWeightMass p (c • restrictedIdentityWeight U) = c * digitWeightMass p (restrictedIdentityWeight U) := by
  unfold digitWeightMass
  rw [← integral_const_mul]
  simp

/-- A nonnegative multiple of a local partition filtration pairs nonnegatively with an assembled projective filtration. -/
theorem partition_pairing_projective_nonneg {Δ' : Type} {Z' : DigitSampleSpace → Δ'} (hZ' : Loc Z') (c : ℝ≥0) {b e : ℕ → ℝ → ℝ≥0}
    (hb : IsBoundedDecreasingDigitProfile n b) (he : IsBoundedDecreasingDigitProfile n e) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (w : OnePoint (ZMod p)) :
    0 ≤ conePairing (c • kernelPartitionFiltration W Z') (projectiveDigitPair S n b e E₁ E₂ w) := by
  have hl := (projective_pair_uniform_and_equivalent (p := p) hE w).1
  have hu : IsFixedOverFiniteDigits (kernelPartitionFiltration W Z') := (partitionFiltration_fixed_by_stabilizer hZ').fixed_over_finite_digits_of_local hZ'
  have h1 := pairing_sum_le_pairing_box (c • kernelPartitionFiltration W Z') (assemblePrimePowerDigitFiltration S n b (projectiveLinearDigit E₁ E₂ w)) (assemblePrimePowerDigitFiltration S n e (projectiveComplementDigit E₁ E₂ w))
  have h2 := assembled_pairing_nonneg S hb hl.joint_uniform_fst hu
  have h3 := assembled_pairing_nonneg S he hl.snd hu
  rw [cone_pairing_comm] at h2 h3
  rw [cone_pairing_smul_left, cone_pairing_smul_left] at h1
  exact (add_nonneg (mul_nonneg c.2 h2) (mul_nonneg c.2 h3)).trans h1

theorem reduce_full_prime_power_comp_eq (E : DigitSampleSpace → ZMod (p ^ n)) : reducedSubspaceHom p n ∘ E = E :=
  funext fun _ => zmod_truncate_same_exponent _

theorem prime_power_assembly_stabilizer_fixed {a : ℕ → ℝ → ℝ≥0} {E : DigitSampleSpace → ZMod (p ^ n)} (ha : IsBoundedDecreasingDigitProfile n a) (hE : IsLocallyUniform E) :
    IsFixedOverVariable E (assemblePrimePowerDigitFiltration S n a E) := by
  have h := (assemble_prime_power_eq_reduction S ha le_rfl hE).1
  rwa [reduce_full_prime_power_comp_eq] at h

theorem projective_assembly_fixed_by_pair {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (v : OnePoint (ZMod p)) : IsFixedOverVariable (commonRefinement E₁ E₂) (projectiveDigitPair S n a c E₁ E₂ v) := by
  have hR := projective_pair_uniform_and_equivalent (p := p) hE v
  exact (fixed_over_variable_is_closed_cone _).1.box _ ((prime_power_assembly_stabilizer_fixed S ha hR.1.joint_uniform_fst).mono (fun ω ω' h => congrArg Prod.fst (hR.2.1 ω ω' h))) _ ((prime_power_assembly_stabilizer_fixed S hc hR.1.snd).mono (fun ω ω' h => congrArg Prod.snd (hR.2.1 ω ω' h)))

private abbrev stepDigitPair (U : Set ℝ) (m : ℕ) (E F : DigitSampleSpace → ZMod (p ^ n)) :=
  projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U))
    (buildLocalModel m (restrictedIdentityWeight U)) E F

/-- A projective step lies in the flat locus for a replicated support disjoint from the support of its input pair. -/
theorem step_assembly_flat_of_disjoint_support {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ}
    (hm : m < n) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {I J : Finset RichIndex} (hI : DependsOn (commonRefinement E₁ E₂) (I : Set RichIndex))
    (hIJ : Disjoint I J) (w : OnePoint (ZMod p)) :
    ValuedFiltration.IsSplitAlongFiltration (DigitBlock.top W (DigitBlock.replicatedSupport J)) (DigitBlock.negateInput W (DigitBlock.replicatedSupport J))
      (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ w) := by
  apply DigitBlock.compatible_of_generated_away_block
  rw [FiniteDigitModels.standard_block_outside_iff]
  exact ((projective_assembly_fixed_by_pair S (is_bounded_decreasing_prefix_profile (n := n) hU hUI (j := m + 1) (by omega)) (is_bounded_decreasing_prefix_profile (n := n) hU hUI (j := m) (by omega)) hE w).fixed_off_of_depends_on hI).complCoordPartition hIJ.symm

/-- Adds a common scaled partition filtration to each step before taking the normalized complex Fourier kernel. -/
def shiftedNormalizedStepKernel (S : FiltrationMatrixInput D) (n : ℕ) (N : Finset (OnePoint (ZMod p))) (U : Set ℝ) (m : ℕ)
    (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) (c : ℝ≥0) {M : ℕ} (Z : DigitSampleSpace → Fin M → ZMod (p ^ n)) : FrobeniusFamilyFiltration p W.M :=
  (N.card : ℝ≥0)⁻¹ • primePointComplexFourierKernel N fun w =>
    projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ w ⊞₂ c • kernelPartitionFiltration W Z

private theorem normalized_projective_shift (hk : 3 ≤ N.card) (c : ℝ≥0)
    (z : OnePoint (PrimeFieldClosure p) → W.M.F) {b b' : W.M.F}
    (h : ValuedFiltration.IsOppositeFiltration b b')
    (hs : ∀ v, ValuedFiltration.IsSplitAlongFiltration b b' (z v)) :
    let F := fun f => (N.card : ℝ≥0)⁻¹ • complexPlaceFourierKernel p (N.map (primePointEmbedding p)) f
    F (fun v => z v ⊞₂ c • b) = F z ⊞₂ CompletedFamilyFiltration.constantLift _ (c • b) := by
  classical
  dsimp only
  rw [projective_support_box_common_direction p _ z h (fun v _ => hs v) (fun _ => c),
    smul_box_distrib, Finset.sum_const, Finset.card_map, ← CompletedFamilyFiltration.const_filtration_smul,
    smul_smul, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- An independent replicated partition shift factors out of the normalized complex step kernel as a constant lift. -/
theorem shifted_step_kernel_eq_box_lift {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ}
    (hm : m < n) (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (c : ℝ≥0) {I J : Finset RichIndex} {M : ℕ}
    {Z : DigitSampleSpace → Fin M → ZMod (p ^ n)} (hUniformInputOnReplicatedSupport : (DigitBlock.replicatedSupport J).Is Z) (hI : DependsOn (commonRefinement E₁ E₂) (I : Set RichIndex))
    (hIJ : Disjoint I J) :
    shiftedNormalizedStepKernel S n N U m E₁ E₂ c Z = normalizedStepFourierKernel S n N U m E₁ E₂ ⊞₂ CompletedFamilyFiltration.constantLift _ (c • kernelPartitionFiltration W Z) := by
  classical
  unfold shiftedNormalizedStepKernel normalizedStepFourierKernel primePointComplexFourierKernel
  rw [← hUniformInputOnReplicatedSupport.top (W := W)]
  exact normalized_projective_shift hk c
    (stepDigitPair S U m E₁ E₂ ∘ Function.invFun (primePointEmbedding p))
    (DigitBlock.opposite_pairs (W := W) (DigitBlock.replicatedSupport J))
    (fun _ => step_assembly_flat_of_disjoint_support S hU hUI hm hE hI hIJ _)



omit [W.IsDense] in
theorem scaled_partition_fixed_by_uniform_input (c : ℝ≥0) {Γ : Type} [Fintype Γ] {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : IsLocallyUniform Z) :
    IsFixedOverVariable Z (c • kernelPartitionFiltration W Z) :=
  (fixed_over_variable_is_closed_cone Z).1.smul c _ (partitionFiltration_equivariant.idempotent_fixes_image integerNodeProjectiveConv)

/-- The upper endpoint of a digit band relates the scaled test filtration to the corresponding normalized step in the slope pairing comparison. -/
theorem slope_pairing_le_of_band_scale {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {lo hi : ℝ}
    (hSetContainedInBand : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    {v : OnePoint (ZMod p)} {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') {t θ : ℝ≥0}
    (hSplitScaleMulUpperEq : (θ : ℝ) * hi = t) {Δ : Type} {T : DigitSampleSpace → Δ} (hT : Loc T) (hFirstCoordinateFactorsThroughTest : IsDeterminedBy L T) (hSecondBasisCoordFactorsThroughTest : IsDeterminedBy L' T)
    (η : FrobeniusFamilyFiltration p W.M) (hη : ∀ s', IsFixedOverVariable T (η.evaluationFiber s')) :
    CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v)
        (θ • projectiveDigitPair S n (upperSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v) η ≤
      CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (t • assemblePrimePowerDigitFiltration S n (buildLocalModel n (U.indicator 1)) L ⊞₂
        θ • assemblePrimePowerDigitFiltration S n (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) L') η := by
  classical
  set ε : ℝ≥0 := (N.card : ℝ≥0)⁻¹ with hApproximationErrorDef
  have hIndexPos : (3 : ℝ) ≤ N.card := by simp_all
  have idempotent_sub_one_mem_prime_pow : ε ≤ 1 := by bound
  have hε2 : ε ≤ 1 - ε := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sub idempotent_sub_one_mem_prime_pow, hApproximationErrorDef, NNReal.coe_inv, NNReal.coe_natCast]
    have : (N.card : ℝ)⁻¹ ≤ 1 / 3 := by
      rw [one_div]
      bound
    push_cast
    linarith
  have hDerivedFiniteness := upper_split_profile_bounded_decreasing hU hUI hm (ε := ε)
  have hAdmissibleLowerSplitProfile := lower_split_profile_bounded_decreasing hU hUI hm idempotent_sub_one_mem_prime_pow
  have hJointUniform := IsProjectiveAdaptedBasis.joint_uniform_of_independent_vectors hE hF
  have hL := hJointUniform.joint_uniform_fst
  have hL' := hJointUniform.snd
  have hReferenceIndependence : Indep L L' := IsLocallyUniform.indep_generated_of_disjoint_supports hJointUniform
  have hProfileOrStepWitness := indicator_full_depth_step (n := n) hU
  have hScaledUpperDigitProfile := bounded_decreasing_smul_profile hDerivedFiniteness θ
  have hScaledLowerSplitProfile := bounded_decreasing_smul_profile hAdmissibleLowerSplitProfile θ
  have hScaledProfileOrWitness := bounded_decreasing_smul_profile hProfileOrStepWitness t
  have key : ∀ μ ∈ U, θ * μ.toNNReal ≤ t := by
    intro μ hμ
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, ← hSplitScaleMulUpperEq]
    have hSetPointLeUpperEndpoint := (hSetContainedInBand hμ).2
    rcases le_total μ 0 with h | h
    · simp_all
    · rw [Real.coe_toNNReal _ h]
      exact mul_le_mul_of_nonneg_left hSetPointLeUpperEndpoint θ.2
  have hWeight (μ) : θ * restrictedIdentityWeight U μ ≤ t * U.indicator 1 μ := by
    by_cases hμ : μ ∈ U
    · simpa [restrictedIdentityWeight, hμ] using key μ hμ
    · simp [restrictedIdentityWeight, hμ]
  have hxR : IsEquivariantReplicationFamily fun E => assemblePrimePowerDigitFiltration S n (θ • upperSplitDigitProfile U m ε) E ⊞₂ assemblePrimePowerDigitFiltration S n (t • buildLocalModel n (U.indicator 1)) E := by
    refine IsEquivariantReplicationFamily.mk (Eqv.box (prime_power_digit_replication_family S hScaledUpperDigitProfile).eqv (prime_power_digit_replication_family S hScaledProfileOrWitness).eqv) fun E hE => ?_
    rw [← assemble_prime_power_add S hScaledUpperDigitProfile hScaledProfileOrWitness hE]
    exact (prime_power_digit_replication_family S (bounded_decreasing_digit_profile_add hScaledUpperDigitProfile hScaledProfileOrWitness)).replication_bound E hE
  rw [paired_assembly_eq_box_of_adapted_basis S hDerivedFiniteness hAdmissibleLowerSplitProfile (by
    intro i μ _
    refine ⟨lower_split_profile_le_upper hε2 i μ, ?_⟩
    simp only [upperSplitDigitProfile, lowerSplitDigitProfile]
    split_ifs <;> first | exact le_rfl | exact zero_le | omega |
      exact mul_le_of_le_one_left zero_le tsub_le_self) hE hF, smul_box_distrib, ← assemble_prime_power_smul S hDerivedFiniteness θ hL, ← assemble_prime_power_smul S hAdmissibleLowerSplitProfile θ hL',
    ← assemble_prime_power_smul S hProfileOrStepWitness t hL]
  exact slope_pairing_le_of_replication_order η _ hT hη hL hReferenceIndependence hFirstCoordinateFactorsThroughTest hSecondBasisCoordFactorsThroughTest (prime_power_digit_replication_family S hScaledUpperDigitProfile) (prime_power_digit_replication_family S hScaledProfileOrWitness) hxR (assemble_mono_of_digit_interval_le S hScaledUpperDigitProfile hScaledProfileOrWitness (by
    intro i μ _
    simp only [Pi.smul_apply, smul_eq_mul, upperSplitDigitProfile, buildLocalModel]
    split_ifs <;> (try simp only [Pi.zero_apply, mul_zero]) <;>
      first | omega | exact hWeight μ | exact zero_le |
      exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left zero_le tsub_le_self) zero_le).trans (hWeight μ)))
    (assemble_mono_of_digit_interval_le S hScaledProfileOrWitness hScaledProfileOrWitness fun _ _ _ => le_rfl) ((prime_power_digit_replication_family S hScaledLowerSplitProfile).replication_bound L' hL') ((prime_power_digit_replication_family S hScaledLowerSplitProfile).eqv.idempotent_fixes_image hL')

/-- The shifted step kernel satisfies a slope pairing bound for an adapted basis at a point outside its nodes. -/
theorem shifted_step_slope_bound_off_nodes (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ}
    (hm : m < n) (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {v : OnePoint (ZMod p)}
    {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') (c t : ℝ≥0) {I J : Finset RichIndex} {M : ℕ}
    {Z : DigitSampleSpace → Fin M → ZMod (p ^ n)} (hUniformInputOnReplicatedSupport : (DigitBlock.replicatedSupport J).Is Z)
    (hI : DependsOn (commonRefinement E₁ E₂) (I : Set RichIndex)) (hIJ : Disjoint I J) :
    CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (t • assemblePrimePowerDigitFiltration S n (buildLocalModel n (U.indicator 1)) L) (shiftedNormalizedStepKernel S n N U m E₁ E₂ c Z) ≤
      CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (t • assemblePrimePowerDigitFiltration S n (buildLocalModel n (U.indicator 1)) L) (normalizedStepFourierKernel S n N U m E₁ E₂) := by
  classical
  have hIndexPos : (N.card : ℝ≥0) ≠ 0 := by positivity
  set B := DigitBlock.replicatedSupport J with hFirstTermDef
  set x := t • assemblePrimePowerDigitFiltration S n (buildLocalModel n (U.indicator 1)) L with hScalarArgumentDef
  set ξ := normalizedStepFourierKernel S n N U m E₁ E₂ with normalizedKernelDef
  have hF' : shiftedNormalizedStepKernel S n N U m E₁ E₂ c Z = ξ ⊞₂ CompletedFamilyFiltration.constantLift _ (c • DigitBlock.top W B) := by
    rw [shifted_step_kernel_eq_box_lift S hU hUI hm hk hE c hUniformInputOnReplicatedSupport hI hIJ, hUniformInputOnReplicatedSupport.top (W := W)]
  have hUniformFamilyEstimate : ξ = shiftedNormalizedStepKernel S n N U m E₁ E₂ c Z ⊞₂ CompletedFamilyFiltration.constantLift _ (c • DigitBlock.negateInput W B) := by
    rw [normalizedKernelDef]
    unfold shiftedNormalizedStepKernel normalizedStepFourierKernel primePointComplexFourierKernel
    rw [← hUniformInputOnReplicatedSupport.top (W := W)]
    let z : OnePoint (PrimeFieldClosure p) → W.M.F :=
      stepDigitPair S U m E₁ E₂ ∘ Function.invFun (primePointEmbedding p)
    have hOpp := DigitBlock.opposite_pairs (W := W) B
    have hs (w : OnePoint (PrimeFieldClosure p)) := step_assembly_flat_of_disjoint_support S hU hUI hm hE hI hIJ (J := J)
      (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) w)
    have hz : (fun w => (z w ⊞₂ c • DigitBlock.top W B) ⊞₂ c • DigitBlock.negateInput W B) = z :=
      funext fun w => (hOpp.smul c).box_box_opposite_cancel (hOpp.is_split_along_scale_pair (hs w) c)
    have hr := normalized_projective_shift hk c (fun w => z w ⊞₂ c • DigitBlock.top W B) hOpp.symm
      (fun w => (hOpp.is_split_along_box (hs w) (hOpp.is_split_along_smul hOpp.is_split_along_opposite_left c)).symm)
    dsimp only at hr
    rw [hz] at hr
    exact hr
  have hfin := normalized_step_kernel_finite S hW hU hUI hm hk hE
  have hShiftedStepKernelFinite : (shiftedNormalizedStepKernel S n N U m E₁ E₂ c Z).HasFiniteFiltrationDegree := by
    rw [hF']
    exact hfin.box (IsQuadraticallyExposed.lifted_point_is_finite _)
  have hD := PolynomialFiltrations.CompletedFamilyFiltration.objective_add_le_box {primePointEmbedding (K := PrimeFieldClosure p) p v} (fun _ => x) hShiftedStepKernelFinite (IsQuadraticallyExposed.lifted_point_is_finite (c • DigitBlock.negateInput W B))
  rw [← hUniformFamilyEstimate] at hD
  have hD0 := PolynomialFiltrations.CompletedFamilyFiltration.objective_add_le_box (∅ : Finset (OnePoint (PrimeFieldClosure p))) (fun _ => x) hfin (IsQuadraticallyExposed.lifted_point_is_finite (c • DigitBlock.top W B))
  rw [← hF'] at hD0
  rw [CompletedFamilyFiltration.filtration_objective_const] at hD hD0
  unfold CompletedFamilyFiltration.divisorDegree at hD hD0
  simp at hD hD0
  have hL := (IsProjectiveAdaptedBasis.joint_uniform_of_independent_vectors hE hF).joint_uniform_fst
  have hx := indicator_full_depth_step (n := n) hU
  have hon : IsFixedOffCoordinates J (DigitBlock.negateInput W B) := FiniteDigitModels.standard_block_on_iff_supported.1 (DigitBlock.finitely_supported_top (W := W) B).2
  have hLI : DependsOn L (I : Set RichIndex) := fun ω ω' h => (adapted_basis_coords_factor hF).1 ω ω' (hI h)
  have hip : conePairing x (c • DigitBlock.negateInput W B) = 0 := by
    rw [hScalarArgumentDef, cone_pairing_smul_right, cone_pairing_smul_left, cone_pairing_comm,
      pairing_supported_away_eq_zero (DigitBlock.replication_bound (W := W) B).2 hon
        (((prime_power_assembly_stabilizer_fixed S hx hL).fixed_off_of_depends_on hLI).complCoordPartition hIJ.symm)]
    simp
  linarith



omit [W.IsDense] in
private theorem filtration_action_projective_conv (g : DigitRenamingGroup) N' (z : OnePoint (PrimeFieldClosure p) → W.M.F)
    s : g • projectiveConv p N' z s = projectiveConv p N' (fun v => g • z v) s := by
  exact (projective_conv_map_hom p N' z s (W.act.hom g) (fun A => W.subspace_action_preserves_rank g Unit A)).symm

omit [W.IsDense] in
private theorem filtration_action_preserves_box (g : DigitRenamingGroup) (x y : W.M.F) : g • (x ⊞₂ y) = g • x ⊞₂ g • y :=
  W.filtration_action_box g x y

omit [W.IsDense] in
private theorem filtration_action_commutes_with_scaling (g : DigitRenamingGroup) (c : ℝ≥0) (x : W.M.F) : g • (c • x) = c • (g • x) :=
  W.filtration_action_nnreal_smul g c x

/-- At a distinct projective point the designated coordinate and the former basis's first coordinate form an adapted basis. -/
private theorem adapted_basis_of_distinct_point (hn : 1 ≤ n) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : w ≠ v)
    {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') : IsProjectiveAdaptedBasis E₁ E₂ w (projectiveLinearDigit E₁ E₂ w) L := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := by simpa
  obtain ⟨g, -, rfl, -, u, hu⟩ := hF
  obtain ⟨ω₁, h₁⟩ := IsLocallyUniform.surjective hE ((1, 0) : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)))
  obtain ⟨ω₂, h₂⟩ := IsLocallyUniform.surjective hE ((0, 1) : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)))
  have a₁ : E₁ ω₁ = 1 := by simp_all
  have b₁ : E₂ ω₁ = 0 := by simp_all
  have a₂ : E₁ ω₂ = 0 := by simp_all
  have b₂ : E₂ ω₂ = 1 := by simp_all
  have e₁ := hu ω₁
  have e₂ := hu ω₂
  have hc' : ∀ x : ZMod p, zmodBaseDigit p 0 (x.cast : ZMod (p ^ (n + 1))) = x := fun x => by
    rw [← ZMod.natCast_val, zero_digit_eq_cast_hom, map_natCast, ZMod.natCast_zmod_val]
  have hDerivedBoundOrVanishing : zmodBaseDigit p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by simp [zmodBaseDigit]
  have hDenominatorCondition : zmodBaseDigit p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by simp [zmodBaseDigit]
  refine ⟨Matrix.of ![projectiveLinearDigit (p := p) (Ω := Fin 2) (fun i => if i = 0 then 1 else 0)
    (fun i => if i = 0 then 0 else 1) w, g 0], ?_, ?_, rfl, 1, fun ω => by simp⟩
  · rw [is_unit_iff_lowest_digit_ne_zero, Matrix.det_fin_two]
    simp 
    simp [windowLogLinearForm, Fin.sum_univ_two, Matrix.cons_val_one, a₁, b₁, a₂, b₂, mul_one, mul_zero, add_zero, zero_add] at e₁ e₂
    have hsub : ∀ x y : ZMod (p ^ (n + 1)), zmodBaseDigit p 0 (x - y) = zmodBaseDigit p 0 x - zmodBaseDigit p 0 y := by
      simp [zmodBaseDigit]
    rw [hsub, lowest_digit_mul, lowest_digit_mul, e₁, e₂]
    induction w using OnePoint.rec with
    | infty =>
      induction v using OnePoint.rec with
      | infty => simp_all
      | coe s =>
        simp [projectiveLinearDigit, a₁, b₁, hDerivedBoundOrVanishing, hDenominatorCondition]
    | coe s' =>
      induction v using OnePoint.rec with
      | infty =>
        simp [projectiveLinearDigit, b₁, b₂, hDerivedBoundOrVanishing, hDenominatorCondition]
      | coe s =>
        simp [projectiveLinearDigit, a₁, b₁, a₂, b₂, hDerivedBoundOrVanishing, hc']
        intro h
        have h' : (u : ZMod p) * (s - s') = 0 := by grind
        rcases mul_eq_zero.1 h' with h'' | h''
        · simp_all
        grind
  · funext ω
    induction w using OnePoint.rec with
    | infty => simp [windowLogLinearForm, projectiveLinearDigit]
    | coe s' => simp [windowLogLinearForm, projectiveLinearDigit]

/-- A shear fixing the first coordinate and the extra input and translating the second one fixes the box assembly after adjoining a sufficiently large partition term. -/
private theorem box_shift_fixed {b e : ℕ → ℝ → ℝ≥0} (hb : IsBoundedDecreasingDigitProfile n b) (he : IsBoundedDecreasingDigitProfile n e) {ϱ : ℝ≥0} (h0 : ∀ μ ∈ openDigitInterval p, e 0 μ ≤ ϱ)
    {L L' : DigitSampleSpace → ZMod (p ^ n)} (hJ : IsLocallyUniform (commonRefinement L L')) {M : ℕ} {Z : DigitSampleSpace → Fin M → ZMod (p ^ n)}
    (hT : IsLocallyUniform (commonRefinement (commonRefinement E₁ E₂) Z)) (hf : IsDeterminedBy (commonRefinement L L') (commonRefinement E₁ E₂))
    (σ : DigitRenamingGroup) (h1 : renameDigits σ L = L) (h2 : renameDigits σ Z = Z) (κ : (Fin M → ZMod (p ^ n)) → ZMod (p ^ n)) (h3 : renameDigits σ L' = fun ω => L' ω + κ (Z ω)) :
    σ • ((assemblePrimePowerDigitFiltration S n b L ⊞₂ assemblePrimePowerDigitFiltration S n e L') ⊞₂ ϱ • kernelPartitionFiltration W Z) =
      (assemblePrimePowerDigitFiltration S n b L ⊞₂ assemblePrimePowerDigitFiltration S n e L') ⊞₂ ϱ • kernelPartitionFiltration W Z := by
  have rb := prime_power_digit_replication_family S hb
  have re := prime_power_digit_replication_family S he
  have hL := hJ.joint_uniform_fst
  have hL' := hJ.snd
  have hZ := hT.snd
  have hInd := hT.indep_generated_of_disjoint_supports.symm.mono (DigitProbabilityLemmas.determined_by_refl Z) hf
  have hI := (hInd.box_assoc_on_compatible_points hJ.indep_generated_of_disjoint_supports).2
  have hL'Z := hInd.symm.mono (fun _ _ h => congrArg Prod.snd h) (DigitProbabilityLemmas.determined_by_refl Z)
  have hP : IsFixedOverVariable (commonRefinement Z L') (ϱ • kernelPartitionFiltration W Z) := (scaled_partition_fixed_by_uniform_input ϱ hZ).mono (DigitProbabilityLemmas.determined_by_pair_left Z _)
  have hS0 : IsFixedOverVariable (commonRefinement Z L') (assemblePrimePowerDigitFiltration S n e L') := (re.eqv.idempotent_fixes_image hL').mono (DigitProbabilityLemmas.determined_by_pair_right _ _)
  have hN : IsNonpositiveOnFixedPoints (assemblePrimePowerDigitFiltration S n b L) := rb.replication_bound L hL
  have hF : IsFixedOverVariable L (assemblePrimePowerDigitFiltration S n b L) := rb.eqv.idempotent_fixes_image hL
  rw [filtration_action_preserves_box, filtration_action_preserves_box, filtration_action_commutes_with_scaling,
    rb.eqv σ L hL, h1, re.eqv σ L' hL', h3, partitionFiltration_equivariant σ Z hZ, h2,
    ← (box_dist_assoc_of_indep hI hN hF ((re.eqv.idempotent_fixes_image (IsLocallyUniform.joint_uniform_add_fiberwise (locally_uniform_pair_iff.2 ⟨hL', hZ, hL'Z⟩) κ).joint_uniform_fst).mono fun ω ω' h => by
      simp_all) hP).2, assemble_box_partition_shift_eq S κ he h0 hL' hL'Z, (box_dist_assoc_of_indep hI hN hF hS0 hP).2]

/-- Disjoint support and a bounded digit band give a slope pairing estimate for the shifted normalized kernel using an adapted coordinate pair. -/
theorem shifted_kernel_slope_lower_bound {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {hi : ℝ}
    (hWeightLe : ∀ μ, restrictedIdentityWeight U μ ≤ hi.toNNReal) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    {v : OnePoint (ZMod p)} {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') (t θ : ℝ≥0)
    {I J : Finset RichIndex} {M : ℕ} (hM : 1 ≤ M) {Z : DigitSampleSpace → Fin M → ZMod (p ^ n)} (hAuxiliaryInputUniform : IsLocallyUniform Z)
    (hUniformInputOnReplicatedSupport : (DigitBlock.replicatedSupport J).Is Z) (hI : DependsOn (commonRefinement E₁ E₂) (I : Set RichIndex)) (hIJ : Disjoint I J) :
    let x := t • assemblePrimePowerDigitFiltration S n (buildLocalModel n (U.indicator 1)) L
    let y := θ • assemblePrimePowerDigitFiltration S n (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) L'
    let ξ := shiftedNormalizedStepKernel S n N U m E₁ E₂ hi.toNNReal Z
    let s := primePointEmbedding (K := PrimeFieldClosure p) p v
    CompletedFamilyFiltration.asymptoticJetPairing s (x ⊞₂ y) ξ -
      hi.toNNReal * conePairing (kernelPartitionFiltration W L') y -
      radialNorm y * dist ξ (CompletedFamilyFiltration.constantLift _ (hi.toNNReal • kernelPartitionFiltration W Z)) / √(M : ℝ) ≤
      CompletedFamilyFiltration.asymptoticJetPairing s x ξ := by
  classical
  have hn : 1 ≤ n := by omega
  have hJointUniform := IsProjectiveAdaptedBasis.joint_uniform_of_independent_vectors hE hF
  have hL := hJointUniform.joint_uniform_fst
  have hL' := hJointUniform.snd
  have hInputContextIndep :=
    indep_of_disjoint_coordinate_support hI (DigitProbabilityLemmas.depends_on_of_realizes_base_block hUniformInputOnReplicatedSupport) hIJ
  have hT := locally_uniform_pair_iff.2 ⟨hE, hAuxiliaryInputUniform, hInputContextIndep⟩
  have hF₀ := hF
  obtain ⟨g, hg, hLimitExtendedDegreeLe, hAdaptedSecondRowFormula, -⟩ := hF₀
  have hgh := Matrix.mul_nonsing_inv g hg
  have hRow (i : Fin 2) :
      g i 0 * g⁻¹ 0 1 + g i 1 * g⁻¹ 1 1 = (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) i 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hgh i) 1
  have hJointInputUnionSupport := DigitProbabilityLemmas.depends_on_pair_union hI
    (DigitProbabilityLemmas.depends_on_of_realizes_base_block hUniformInputOnReplicatedSupport)
  have hex : ∀ j : Fin M, ∃ σ : DigitRenamingGroup, renameDigits σ (commonRefinement (commonRefinement E₁ E₂) Z) =
      commonRefinement (fun ω => commonRefinement E₁ E₂ ω + (g⁻¹ 0 1 * Z ω j, g⁻¹ 1 1 * Z ω j)) Z := by
    intro j
    have hT' := IsLocallyUniform.joint_uniform_add_fiberwise hT fun z => (g⁻¹ 0 1 * z j, g⁻¹ 1 1 * z j)
    obtain ⟨σ, -, hσ⟩ := conj hJointInputUnionSupport (by
      intro x y hxy
      have h := hJointInputUnionSupport hxy
      simp_all) (DigitProbabilityLemmas.same_law_of_locally_uniform hT hT')
    exact ⟨σ, hσ⟩
  choose σ hσ using hex
  have hSigmaPreservesFirst : ∀ j, renameDigits (σ j) E₁ = fun ω => E₁ ω + g⁻¹ 0 1 * Z ω j := fun j =>
    funext fun ω => congrArg (fun f => (f ω).1.1) (hσ j)
  have hUpperScaleCondition : ∀ j, renameDigits (σ j) E₂ = fun ω => E₂ ω + g⁻¹ 1 1 * Z ω j := fun j =>
    funext fun ω => congrArg (fun f => (f ω).1.2) (hσ j)
  have hActionFixesShiftInput := fun j => funext fun ω => congrArg (fun f => (f ω).2) (hσ j)
  have hShiftRow (j : Fin M) (i : Fin 2) :
      renameDigits (σ j) (windowLogLinearForm (g i) ![E₁, E₂]) = fun ω =>
        windowLogLinearForm (g i) ![E₁, E₂] ω + (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) i 1 * Z ω j := by
    funext ω
    have e1 := congrFun (hSigmaPreservesFirst j) ω
    have e2 := congrFun (hUpperScaleCondition j) ω
    simp only [renameDigits, Function.comp_apply] at e1 e2
    simp only [renameDigits, Function.comp_apply, windowLogLinearForm, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, e1, e2]
    linear_combination Z ω j * hRow i
  have hShiftsFixTestInput (j : Fin M) : renameDigits (σ j) L = L := by
    rw [hLimitExtendedDegreeLe]
    simpa using hShiftRow j 0
  have hShiftsTranslateCoordinate (j : Fin M) : renameDigits (σ j) L' = fun ω => L' ω + Z ω j := by
    rw [hAdaptedSecondRowFormula]
    simpa using hShiftRow j 1
  have hActionShiftsOffPointCoordinate : ∀ j w, renameDigits (σ j) (projectiveLinearDigit E₁ E₂ w) = fun ω => projectiveLinearDigit E₁ E₂ w ω +
      projectiveLinearDigit (p := p) (Ω := Unit) (fun _ => g⁻¹ 0 1) (fun _ => g⁻¹ 1 1) w () * Z ω j := by
    intro j w
    funext ω
    have e1 := congrFun (hSigmaPreservesFirst j) ω
    have e2 := congrFun (hUpperScaleCondition j) ω
    simp at e1 e2
    induction w using OnePoint.rec with
    | infty => simpa
    | coe s =>
      simp only [renameDigits, Function.comp_apply, projectiveLinearDigit, e1, e2]
      ring
  have hb := is_bounded_decreasing_prefix_profile (n := n) hU hUI (j := m + 1) (by omega)
  have he := is_bounded_decreasing_prefix_profile (n := n) hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ openDigitInterval p, buildLocalModel m (restrictedIdentityWeight U) i μ ≤ buildLocalModel (m + 1) (restrictedIdentityWeight U) i μ ∧
      buildLocalModel (m + 1) (restrictedIdentityWeight U) (i + 1) μ ≤ buildLocalModel m (restrictedIdentityWeight U) i μ := by
    intro i μ _
    simp [buildLocalModel]
    bound
  have he0 (j μ) : buildLocalModel j (restrictedIdentityWeight U) 0 μ ≤ hi.toNNReal := by
    unfold buildLocalModel
    split_ifs <;> first | exact hWeightLe μ | exact zero_le
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hpe := lower_split_profile_bounded_decreasing hU hUI hm hε
  have hScaledShiftedProfile := bounded_decreasing_smul_profile hpe θ
  have hx := indicator_full_depth_step (n := n) hU
  have hxt := bounded_decreasing_smul_profile hx t
  have hSecondBasisCoordFactors := (adapted_basis_coords_factor hF).2
  have hApproximationOrFactorWitness := (adapted_basis_coords_factor hF).1
  have hSecondBasisCoordIndepShift : Indep L' Z := hInputContextIndep.mono hSecondBasisCoordFactors (DigitProbabilityLemmas.determined_by_refl Z)
  have hYW : IsLocallyUniform (commonRefinement L' Z) := locally_uniform_pair_iff.2 ⟨hL', hAuxiliaryInputUniform, hSecondBasisCoordIndepShift⟩
  have hShiftIndepAdaptedPair : Indep Z (commonRefinement L L') :=
    hInputContextIndep.symm.mono (DigitProbabilityLemmas.determined_by_refl Z) fun ω ω' h => by
      bound
  have hIndependentInputFamilies : Indep L (commonRefinement L' Z) :=
    ((hShiftIndepAdaptedPair.box_assoc_on_compatible_points hJointUniform.indep_generated_of_disjoint_supports).2).mono (DigitProbabilityLemmas.determined_by_refl L) fun ω ω' h => by
      simp only [commonRefinement, Prod.mk.injEq] at h ⊢
      exact ⟨h.2, h.1⟩
  have key := slope_pairing_shift_comparison (shiftedNormalizedStepKernel S n N U m E₁ E₂ hi.toNNReal Z) (primePointEmbedding (K := PrimeFieldClosure p) p v) hM hYW hIndependentInputFamilies
    ((prime_power_digit_replication_family S hxt).replication_bound L hL) ((prime_power_digit_replication_family S hxt).eqv.idempotent_fixes_image hL) (prime_power_digit_replication_family S hScaledShiftedProfile) hi.toNNReal σ hShiftsFixTestInput hShiftsTranslateCoordinate (by
    intro j s'
    unfold shiftedNormalizedStepKernel primePointComplexFourierKernel
    have node_prime_approx : ∀ w : OnePoint (ZMod p), σ j • (stepDigitPair S U m E₁ E₂ w ⊞₂
        hi.toNNReal • kernelPartitionFiltration W Z) = stepDigitPair S U m E₁ E₂ w ⊞₂
        hi.toNNReal • kernelPartitionFiltration W Z := by
      intro w
      unfold stepDigitPair
      by_cases hwv : w = v
      · rw [hwv, paired_assembly_eq_box_of_adapted_basis S hb he hint hE hF]
        exact box_shift_fixed S hb he (fun μ _ => he0 m μ) hJointUniform hT (fun ω ω' h => Prod.ext ((adapted_basis_coords_factor hF).1 ω ω' h) ((adapted_basis_coords_factor hF).2 ω ω' h))
          (σ j) (hShiftsFixTestInput j) (hActionFixesShiftInput j) (fun z => z j) (hShiftsTranslateCoordinate j)
      · have hF' := adapted_basis_of_distinct_point hn hE hwv hF
        rw [paired_assembly_eq_box_of_adapted_basis S hb he hint hE hF', cone_box_comm (assemblePrimePowerDigitFiltration S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) _)]
        exact box_shift_fixed S he hb (fun μ _ => he0 (m + 1) μ) (IsProjectiveAdaptedBasis.joint_uniform_of_independent_vectors hE hF').swap hT
          (fun ω ω' h => Prod.ext ((adapted_basis_coords_factor hF').2 ω ω' h) ((adapted_basis_coords_factor hF').1 ω ω' h)) (σ j) (hShiftsFixTestInput j) (hActionFixesShiftInput j)
          (fun z => projectiveLinearDigit (p := p) (Ω := Unit) (fun _ => g⁻¹ 0 1) (fun _ => g⁻¹ 1 1) w () * z j) (hActionShiftsOffPointCoordinate j w)
    rw [CompletedFamilyFiltration.evaluation_fiber_smul_of_ne_zero, eval_projective_support_eq_section, filtration_action_commutes_with_scaling, filtration_action_projective_conv, projective_conv_congr_nodes p _ _ _ _ fun x _ => node_prime_approx _])
  rw [assemble_prime_power_smul S hx t hL, assemble_prime_power_smul S hpe θ hL'] at key
  simp_all



/-- Bounds the off-node slope pairing from below by the digit weight moment times a coefficient accounting for node count and band width. -/
theorem off_node_slope_ge_band_step_bound (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {lo hi : ℝ}
    (hlo : 0 < lo) (hSetContainedInBand : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    {v : OnePoint (ZMod p)} (statusFlagWeight : v ∉ N) {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') {t : ℝ≥0}
    (ht : (t : ℝ) ≤ hi) :
    t * digitWeightMass p (restrictedIdentityWeight U) * (m + 1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (t • assemblePrimePowerDigitFiltration S n (buildLocalModel n (U.indicator 1)) L) (normalizedStepFourierKernel S n N U m E₁ E₂) := by
  classical
  let ι := primePointEmbedding (K := PrimeFieldClosure p) p
  rcases eq_or_ne t 0 with rfl | hPositiveOrNonneg
  · simp [CompletedFamilyFiltration.completed_filtration_pairing_zero]
  have hTestScalarRealPos : (0 : ℝ) < t := by exact_mod_cast pos_iff_ne_zero.mpr hPositiveOrNonneg
  have hhi : 0 < hi := hTestScalarRealPos.trans_le ht
  set ξ := normalizedStepFourierKernel S n N U m E₁ E₂ with normalizedKernelDef
  set ε : ℝ := (N.card : ℝ)⁻¹ with hApproximationErrorDef
  set ℓ := digitWeightMass p (restrictedIdentityWeight U) with hLogParameterSpec
  set κ := digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) with energyConstantDef
  have hScalarNeZero : (0 : ℝ) < N.card := by positivity
  have hε0 : 0 < ε := inv_pos.mpr hScalarNeZero
  have idempotent_sub_one_mem_prime_pow : (N.card : ℝ≥0)⁻¹ ≤ 1 := by bound
  have hgm : Measurable (restrictedIdentityWeight U) := measurable_real_toNNReal.indicator hU
  have hWeightLe (μ : ℝ) : restrictedIdentityWeight U μ ≤ hi.toNNReal := by
    by_cases hμ : μ ∈ U
    · simpa [restrictedIdentityWeight, hμ] using Real.toNNReal_le_toNNReal (hSetContainedInBand hμ).2
    · simp [restrictedIdentityWeight, hμ]
  have hWeightPointwiseUpper (μ : ℝ) : (restrictedIdentityWeight U μ : ℝ) ≤ hi :=
    (NNReal.coe_le_coe.mpr (hWeightLe μ)).trans_eq (Real.coe_toNNReal _ hhi.le)
  have hgb : ∃ B : ℝ≥0, ∀ μ, restrictedIdentityWeight U μ ≤ B := ⟨_, hWeightLe⟩
  have hWeightOrCoordinateFormula : IsDigitWeight p (restrictedIdentityWeight U) := by
    have h := (is_small_bias_restrict_of_bounded (p := p) hgm hgb).1
    rwa [restrict_digit_set_weight_eq hUI] at h
  have hLowerEndpointWeightLeWeightSq : ∀ μ, lo * (restrictedIdentityWeight U μ : ℝ) ≤ (restrictedIdentityWeight U μ : ℝ) * restrictedIdentityWeight U μ := fun μ => by
    by_cases hμ : μ ∈ U
    · have h1 : (restrictedIdentityWeight U μ : ℝ) = μ := by
        simp only [restrictedIdentityWeight, Set.indicator_of_mem hμ, Real.coe_toNNReal']
        grind
      rw [h1]
      exact mul_le_mul_of_nonneg_right (hSetContainedInBand hμ).1 (hlo.le.trans (hSetContainedInBand hμ).1)
    · simp [restrictedIdentityWeight, Set.indicator_of_notMem hμ]
  have hUpperMomentComparison : κ ≤ hi * ℓ := by
    rw [energyConstantDef, hLogParameterSpec]
    unfold digitWeightPairing digitWeightMass
    rw [← integral_const_mul]
    exact integral_mono (integrable_mul_of_flat_rep hWeightOrCoordinateFormula hWeightOrCoordinateFormula) ((integrable_digit_weight hWeightOrCoordinateFormula).const_mul hi) fun μ =>
      mul_le_mul_of_nonneg_right (hWeightPointwiseUpper μ) (NNReal.coe_nonneg _)
  have hLowerMomentComparison : lo * ℓ ≤ κ := by
    rw [energyConstantDef, hLogParameterSpec]
    unfold digitWeightPairing digitWeightMass
    rw [← integral_const_mul]
    exact integral_mono ((integrable_digit_weight hWeightOrCoordinateFormula).const_mul lo) (integrable_mul_of_flat_rep hWeightOrCoordinateFormula hWeightOrCoordinateFormula) hLowerEndpointWeightLeWeightSq
  have hBasePos : 0 ≤ ℓ := by
    rw [hLogParameterSpec]
    unfold digitWeightMass
    exact integral_nonneg fun μ => NNReal.coe_nonneg _
  set θ : ℝ≥0 := t / hi.toNNReal with splitScaleDef
  have hUpperEndpointCoeToNNReal : (hi.toNNReal : ℝ) = hi := Real.coe_toNNReal _ hhi.le
  have hRealSplitScaleFormula : (θ : ℝ) = t / hi := by rw [splitScaleDef, NNReal.coe_div, hUpperEndpointCoeToNNReal]
  have hSplitScaleMulUpperEq : (θ : ℝ) * hi = t := by rw [hRealSplitScaleFormula]
                                                      field_simp
  have hParameterAtMostOne : θ ≤ 1 := by
    nlinarith
  have hParameterPositive : (0 : ℝ) ≤ θ := θ.2
  have hAdmissibleLowerSplitProfile := lower_split_profile_bounded_decreasing hU hUI hm idempotent_sub_one_mem_prime_pow (n := n)
  obtain ⟨I, hI⟩ := hE.1
  have hL' := (IsProjectiveAdaptedBasis.joint_uniform_of_independent_vectors hE hF).snd
  have hFunctionEquality := adapted_basis_coords_factor hF
  have hTotalValuationComparison : ShuktaAnalysis.Cone.totalValuation p n (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) = (m + ε) * ℓ := by
    unfold ShuktaAnalysis.Cone.totalValuation
    rw [add_mul, ← Cone.sum_cutoff_profile_eq_mul_add hm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [lowerSplitDigitProfile]
    split_ifs
    · rw [restrict_digit_set_weight_eq hUI]
    · simp [restrict_scaled_set_weight_eq_self hUI, total_digit_weight_smul_set, hApproximationErrorDef, hLogParameterSpec]
    · simp [restrict_digit_interval_zero, digitWeightMass]
  set y' := θ • assemblePrimePowerDigitFiltration S n (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) L' with scaledLowerAssemblyDef
  set z := t • assemblePrimePowerDigitFiltration S n (buildLocalModel n (U.indicator 1)) L with hConstructedFiltrationDef
  have hAdelicStarBound : (hi.toNNReal : ℝ) * conePairing (kernelPartitionFiltration W L') y' = t * ((m + ε) * ℓ) := by
    rw [scaledLowerAssemblyDef, cone_pairing_smul_right, pairing_partition_eq_total_valuation S hAdmissibleLowerSplitProfile hL', hTotalValuationComparison, hUpperEndpointCoeToNNReal, ← hSplitScaleMulUpperEq]
    ring
  have hNormPreservation := normalized_step_kernel_norm_sq S hW hU hUI hm hk hE
  have hb := is_bounded_decreasing_prefix_profile (n := n) hU hUI (j := m + 1) (by omega)
  have he := is_bounded_decreasing_prefix_profile (n := n) hU hUI (j := m) (by omega)
  have key : ∀ M : ℕ, 1 ≤ M → θ * radialNorm ξ ^ 2 - t * ((m + ε) * ℓ) - radialNorm y' * radialNorm ξ / √(M : ℝ) ≤
      CompletedFamilyFiltration.asymptoticJetPairing (ι v) z ξ := by
    intro M hM
    obtain ⟨Z, J, hIJ, hAuxiliaryInputUniform, hUniformInputOnReplicatedSupport⟩ := exists_fresh_uniform_block (Fin M → ZMod (p ^ n)) I
    have hShiftInputSupport := DigitProbabilityLemmas.depends_on_of_realizes_base_block hUniformInputOnReplicatedSupport
    have hind : Indep (commonRefinement E₁ E₂) Z := indep_of_disjoint_coordinate_support hI hShiftInputSupport hIJ
    have hT : IsLocallyUniform (commonRefinement (commonRefinement E₁ E₂) Z) := locally_uniform_pair_iff.2 ⟨hE, hAuxiliaryInputUniform, hind⟩
    set shiftedStepKernel := shiftedNormalizedStepKernel S n N U m E₁ E₂ hi.toNNReal Z with shiftedKernelDef
    let q : FrobeniusFamilyFiltration p W.M :=
      CompletedFamilyFiltration.constantLift _ (hi.toNNReal • kernelPartitionFiltration W Z)
    have heq : shiftedNormalizedStepKernel S n N U m E₁ E₂ hi.toNNReal Z = ξ ⊞₂ q :=
      shifted_step_kernel_eq_box_lift S hU hUI hm hk hE hi.toNNReal hUniformInputOnReplicatedSupport hI hIJ
    let u := projectiveDigitPair S n (upperSplitDigitProfile U m (N.card : ℝ≥0)⁻¹)
      (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v
    have s0 : θ * radialNorm ξ ^ 2 ≤ CompletedFamilyFiltration.asymptoticJetPairing (ι v)
        (θ • u) shiftedStepKernel := by
      set Φ' : OnePoint (PrimeFieldClosure p) → W.M.F := fun w => stepDigitPair S U m E₁ E₂
        (Function.invFun ι w) with hLineLimitFormula
      have hRatePos : ξ = (N.card : ℝ≥0)⁻¹ • complexPlaceFourierKernel p (N.map ι) Φ' := rfl
      have hIndexPos : (N.card : ℝ≥0) ≠ 0 := by linarith
      have h2 : 2 ≤ (N.map ι).card := by
        rw [Finset.card_map]
        omega
      have hs : ι v ∉ N.map ι := by
        rw [Finset.mem_map' ]
        exact statusFlagWeight
      have hSplitScaleNeZero : θ ≠ 0 := by simp_all
      have hle : (N.card : ℝ) ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_div]
        exact le_div_self (by positivity) (by positivity) (by exact_mod_cast hParameterAtMostOne)
      have hLossParameterCardBound : ((N.map ι).card : ℝ) - 2 ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
        rw [Finset.card_map]
        linarith
      have h0 : (N.card : ℝ≥0) / θ ≠ 0 := div_ne_zero hIndexPos hSplitScaleNeZero
      have hct := div_support_inner_le_off_point_pairing p (N.map ι) Φ' h2 hs ((N.card : ℝ≥0) / θ) hLossParameterCardBound h0 shiftedStepKernel
      have hFiberCardOrComparison : projectiveConv p (N.map ι) Φ' (ι v) =
          (N.card : ℝ≥0) • u := real_kernel_step_eq_of_measurable_set S hW hU hUI hm hk hE v
      have e1 : ((N.card : ℝ≥0) / θ)⁻¹ • ((N.card : ℝ≥0) • u) = θ • u := by
        rw [smul_smul, inv_div, div_mul_cancel₀ _ hIndexPos]
      rw [hFiberCardOrComparison, e1] at hct
      refine le_trans ?_ hct
      have hpos : 0 ≤ conePairing ξ q := by
        rw [cone_pairing_comm]
        have hg := mean_step_pairing_le_kernel_pairing S hW hU hUI hm hk hE (hi.toNNReal • kernelPartitionFiltration W Z)
        refine le_trans ?_ hg
        exact mul_nonneg (inv_pos.mpr hScalarNeZero).le
          (Finset.sum_nonneg fun w _ => partition_pairing_projective_nonneg S hAuxiliaryInputUniform.1 _ hb he hE w)
      have hConvolutionClosed := pairing_sum_le_pairing_box ξ ξ q
      rw [cone_pairing_self, ← heq] at hConvolutionClosed
      have hUniformPointwiseBound : radialNorm ξ ^ 2 ≤ conePairing ξ shiftedStepKernel := by linarith
      have hip : conePairing (complexPlaceFourierKernel p (N.map ι) Φ') shiftedStepKernel = N.card * conePairing ξ shiftedStepKernel := by
        rw [hRatePos, cone_pairing_smul_left]
        push_cast
        field_simp
      rw [hip]
      have hSplitScaleRealPos : (0 : ℝ) < θ := by exact_mod_cast pos_iff_ne_zero.mpr hSplitScaleNeZero
      have hd : (((N.card : ℝ≥0) / θ : ℝ≥0) : ℝ) = (N.card : ℝ) / (θ : ℝ) := by
        rw [NNReal.coe_div]
        norm_cast
      rw [hd, show (N.card : ℝ) * conePairing ξ shiftedStepKernel / ((N.card : ℝ) / (θ : ℝ)) = θ * conePairing ξ shiftedStepKernel by
        field_simp]
      exact mul_le_mul_of_nonneg_left hUniformPointwiseBound hSplitScaleRealPos.le
    have s1 := slope_pairing_le_of_band_scale S hU hUI hSetContainedInBand hm hk hE hF hSplitScaleMulUpperEq hT.1
      (fun ω ω' h => hFunctionEquality.1 ω ω' (congrArg Prod.fst h)) (fun ω ω' h => hFunctionEquality.2 ω ω' (congrArg Prod.fst h)) shiftedStepKernel
      fun s' => by
        rw [shiftedKernelDef]
        classical
        have hDecompositionRelation : IsDeterminedBy (commonRefinement E₁ E₂) (commonRefinement (commonRefinement E₁ E₂) Z) := fun ω ω' h => congrArg Prod.fst h
        have hTransportedInputIndependent : IsDeterminedBy Z (commonRefinement (commonRefinement E₁ E₂) Z) := fun ω ω' h => congrArg Prod.snd h
        have hl : ∀ w, IsFixedOverVariable (commonRefinement (commonRefinement E₁ E₂) Z)
            (stepDigitPair S U m E₁ E₂ w ⊞₂ hi.toNNReal • kernelPartitionFiltration W Z) := by
          intro w
          exact (fixed_over_variable_is_closed_cone _).1.box _
            ((projective_assembly_fixed_by_pair S hb he hE w).mono hDecompositionRelation) _
            ((scaled_partition_fixed_by_uniform_input hi.toNNReal hAuxiliaryInputUniform).mono hTransportedInputIndependent)
        unfold shiftedNormalizedStepKernel primePointComplexFourierKernel
        rw [CompletedFamilyFiltration.evaluation_fiber_smul_of_ne_zero, eval_projective_support_eq_section]
        exact (fixed_over_variable_is_closed_cone _).1.smul _ _ (Shukta.DigitFiltrationSynthesis.FlatWindowPairing.projective_conv_fixed_by_stabilizer (fun v _ => hl _) s')
    have s2 := shifted_kernel_slope_lower_bound S hU hUI hWeightLe hm hk hE hF t θ hM hAuxiliaryInputUniform hUniformInputOnReplicatedSupport hI hIJ
    dsimp only at s2
    have hInstantiatedEstimate := shifted_step_slope_bound_off_nodes S hW hU hUI hm hk hE hF hi.toNNReal t hUniformInputOnReplicatedSupport hI hIJ
    have hsq : (0 : ℝ) < √(M : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hM)
    have hd : radialNorm y' * dist shiftedStepKernel q / √(M : ℝ) ≤ radialNorm y' * radialNorm ξ / √(M : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by
      rw [shiftedKernelDef, heq]
      simpa [radialNorm] using MetricCone.dist_box_le_sum_dist ξ q 0 q) (radial_norm_nonneg _)) hsq.le
    rw [← hAdelicStarBound]
    linarith
  have hA : θ * radialNorm ξ ^ 2 - t * ((m + ε) * ℓ) ≤ CompletedFamilyFiltration.asymptoticJetPairing (ι v) z ξ := by
    have hGrowthOrNonneg : 0 ≤ radialNorm y' * radialNorm ξ := mul_nonneg (radial_norm_nonneg _) (radial_norm_nonneg _)
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨M, hM⟩ := exists_nat_gt ((radialNorm y' * radialNorm ξ / δ) ^ 2)
    have h := key (M + 1) (by omega)
    have hsq : radialNorm y' * radialNorm ξ / δ < √(((M + 1 : ℕ)) : ℝ) := by
      rw [Real.lt_sqrt (div_nonneg hGrowthOrNonneg hδ.le)]
      push_cast
      linarith
    have hScaledPairingBound : radialNorm y' * radialNorm ξ / √(((M + 1 : ℕ)) : ℝ) ≤ δ := by
      rw [div_le_iff₀ (lt_of_le_of_lt (div_nonneg hGrowthOrNonneg hδ.le) hsq)]
      rw [div_lt_iff₀ hδ] at hsq
      linarith
    linarith
  refine le_trans ?_ hA
  have hn2 : radialNorm ξ ^ 2 = (2 * m + 1 - 2 * ε + 2 * ε ^ 2) * κ := hNormPreservation
  rw [hn2]
  have hScaledLowerMomentLe : (t : ℝ) * (lo / hi) * ℓ ≤ θ * κ := by
    have h := mul_le_mul_of_nonneg_left hLowerMomentComparison hParameterPositive
    have e : (θ : ℝ) * (lo * ℓ) = t * (lo / hi) * ℓ := by
      rw [hRealSplitScaleFormula]
      field_simp
    linarith
  have hScaledUpperMomentLe : (θ : ℝ) * κ ≤ t * ℓ := by
    have h := mul_le_mul_of_nonneg_left hUpperMomentComparison hParameterPositive
    have e : (θ : ℝ) * (hi * ℓ) = t * ℓ := by
      rw [← hSplitScaleMulUpperEq]
      ring
    linarith
  have hEnergyOrPenaltyNonneg : 0 ≤ κ := (mul_nonneg hlo.le hBasePos).trans hLowerMomentComparison
  have f1 : 0 ≤ (2 * (m : ℝ) + 1) * (θ * κ - t * (lo / hi) * ℓ) :=
    mul_nonneg (by positivity) (by linarith)
  have f2 : 0 ≤ ε * (t * ℓ - θ * κ) := mul_nonneg hε0.le (by linarith)
  have hPairingAdditivityOrBound : 0 ≤ ε ^ 2 * (θ * κ) := mul_nonneg (sq_nonneg _) (mul_nonneg hParameterPositive hEnergyOrPenaltyNonneg)
  nlinarith [f1, f2, hPairingAdditivityOrBound]

end ShuktaAnalysis.ShiftedStepKernelBounds
namespace ShuktaAnalysis.ShiftDigitProfiles
open Cone

variable {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}







private theorem scaled_positive_gap_eq {k t lam μ a b : ℝ} (ht : 0 < t) (hConstructionWitness : lam = k * t) (hScaleSign : 0 < lam) :
    max (k * (2 * min (t * a - t * b) μ - (t * a - t * b)) - 2 * μ) 0 =
      lam * max (2 * min (a - b) (μ / t) - (a - b) - 2 * (μ / lam)) 0 := by
  have h1 : min (t * a - t * b) μ = t * min (a - b) (μ / t) := by
    rw [mul_min_of_nonneg _ _ ht.le]
    field_simp
  rw [h1, mul_max_of_nonneg _ _ hScaleSign.le, mul_zero]
  grind



private theorem to_nnreal_sub_error_eq {x e y : ℝ} (he : 0 ≤ e) (hx : 1 / 2 ≤ x) (hy : max (x - ShiftedProfileRecurrence.halfPlusError e) 0 = y) :
    (x - 1 / 2).toNNReal - e.toNNReal = y.toNNReal := by
  apply NNReal.eq
  rw [NNReal.coe_sub_def, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ he, ← hy,
    Real.coe_toNNReal _ (le_max_right _ _)]
  unfold ShiftedProfileRecurrence.halfPlusError
  ring

/-- Subtracting the error from each midpoint profile gives its corresponding error-adjusted profile. -/
theorem midpoint_profiles_sub_error (h : HasShiftProfileConditions t lam e S k i₀ n om) (i : ℕ) (μ : ℝ) :
    upperInterlacedDigitProfile t lam e om n i μ - e.toNNReal = upperEnvelopeDigitProfile t lam e om n i μ ∧
      lowerInterlacedDigitProfile t lam e om n i μ - e.toNNReal = lowerEnvelopeDigitProfile t lam e om n i μ := by
  by_cases hμ : 0 < μ
  · have H := pointwise_shift_conditions_of_profile h hμ
    by_cases hi : i < n
    · have hp := ShiftedProfileRecurrence.interlaced_sub_error_eq_envelopes H i hi
      have h1 := ShiftedProfileRecurrence.interlaced_profiles_order H i hi
      simp only [upperInterlacedDigitProfile, lowerInterlacedDigitProfile, upperEnvelopeDigitProfile, lowerEnvelopeDigitProfile, integerStep, ite_eq_left hμ, ite_eq_left hi]
      exact ⟨to_nnreal_sub_error_eq h.entropy_drop_pos.le h1.1 hp.1, to_nnreal_sub_error_eq h.entropy_drop_pos.le h1.2.1 hp.2⟩
    · have hs := shift_envelopes_bounded_decreasing h
      rw [congrFun (hs.2.2.1.2.2.2 i (not_lt.1 hi)) μ, congrFun (hs.2.2.2.2.2.2 i (not_lt.1 hi)) μ]
      simp [upperInterlacedDigitProfile, lowerInterlacedDigitProfile, integerStep, hi]
  · simp [upperInterlacedDigitProfile, lowerInterlacedDigitProfile, upperEnvelopeDigitProfile, lowerEnvelopeDigitProfile, integerStep, hμ]

/-- Four pairs of profiles satisfy the same interlacing inequalities at every positive slope. -/
theorem digit_profile_pairs_interlace (h : HasShiftProfileConditions t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (lowerShiftDigitProfile t lam e om n i μ ≤ pS t lam e om n i μ ∧ pS t lam e om n (i + 1) μ ≤ lowerShiftDigitProfile t lam e om n i μ) ∧
    (lowerEnvelopeDigitProfile t lam e om n i μ ≤ upperEnvelopeDigitProfile t lam e om n i μ ∧ upperEnvelopeDigitProfile t lam e om n (i + 1) μ ≤ lowerEnvelopeDigitProfile t lam e om n i μ) ∧
    (lowerInterlacedDigitProfile t lam e om n i μ ≤ upperInterlacedDigitProfile t lam e om n i μ ∧ upperInterlacedDigitProfile t lam e om n (i + 1) μ ≤ lowerInterlacedDigitProfile t lam e om n i μ) ∧
    (ShuktaAnalysis.forwardAverageProfile e om i μ ≤ ShuktaAnalysis.backwardAverageProfile (adjacentProfileIncrement t lam) e om i μ ∧
      ShuktaAnalysis.backwardAverageProfile (adjacentProfileIncrement t lam) e om (i + 1) μ ≤ ShuktaAnalysis.forwardAverageProfile e om i μ) := by
  have H := pointwise_shift_conditions_of_profile h hμ
  have hu : lowerInterlacedDigitProfile t lam e om n i μ ≤ upperInterlacedDigitProfile t lam e om n i μ ∧
      upperInterlacedDigitProfile t lam e om n (i + 1) μ ≤ lowerInterlacedDigitProfile t lam e om n i μ := by
    have hs := interlaced_digit_profiles_bounded h
    by_cases hi : i < n
    · have h1 := ShiftedProfileRecurrence.interlaced_profiles_order H i hi
      have c0 := (coe_shift_digit_profiles_eq_pointwise h hμ i).2.2.1 hi
      refine ⟨?_, ?_⟩
      · linarith
      · by_cases hi1 : i + 1 < n
        · have c1 := (coe_shift_digit_profiles_eq_pointwise h hμ (i + 1)).2.2.1 hi1
          linarith
        · rw [congrFun (hs.1.2.2.2 (i + 1) (not_lt.1 hi1)) μ]
          simp
    · rw [congrFun (hs.1.2.2.2 i (not_lt.1 hi)) μ, congrFun (hs.2.1.2.2.2 i (not_lt.1 hi)) μ,
        congrFun (hs.1.2.2.2 (i + 1) (by omega)) μ]
      simp
  have hx := midpoint_profiles_sub_error h i μ
  refine ⟨?_, ?_, hu, ?_⟩
  · have c0 := coe_shift_digit_profiles_eq_pointwise h hμ i
    have c1 := coe_shift_digit_profiles_eq_pointwise h hμ (i + 1)
    have hq := ShiftedProfileRecurrence.shift_bounds_interlace H i
    bound
  · rw [← hx.1, ← hx.2, ← (midpoint_profiles_sub_error h (i + 1) μ).1]
    bound
  · have hb := ShiftedProfileRecurrence.forward_shift_average_interlaces H i
    have c0 := coe_shift_averages_eq_pointwise t lam e om i μ
    bound

/-- The finite-node gap aggregate equals the prescribed scaled profile on each digit interval. -/
theorem finite_node_gap_eq_scaled_profile {p : ℕ} [Fact p.Prime] (hw : HasExplicitDigitIntervalCriteria) (h : HasShiftProfileConditions t lam e S k i₀ n om)
    (N : Finset (OnePoint (ZMod p))) (hN : N.card = k) (m : ℕ) (hm : m < n) {μ : ℝ} (hμ : μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval p) :
    scaledDiagonalScore N (fun _ i μ => t.toNNReal * upperEnvelopeDigitProfile t lam e om n i μ - t.toNNReal * lowerEnvelopeDigitProfile t lam e om n i μ) m μ =
      ShiftProfilePairing.scaledEnvelopeGap t lam e om n m μ := by
  have hμ0 := lt_trans one_pos hμ.1
  have H := pointwise_shift_conditions_of_profile h hμ0
  have hc := coe_shift_digit_profiles_eq_pointwise h hμ0 m
  have hx := (hc.2.2.1 hm).1
  have hy := (hc.2.2.1 hm).2.1
  have hb := coe_shift_averages_eq_pointwise t lam e om m μ
  have hI := digit_profile_pairs_interlace h m hμ0
  have ht := h.interval_scale_pos
  have hConstructionWitness : 0 < lam := by
    rw [h.long_scale_eq_count_mul_short]
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
    positivity
  have hExtensionPairCondition : shortScaleRatio t μ = min 1 (μ / t) := by simp [shortScaleRatio, cappedScaleRatio, max_eq_left hμ0.le]
  have hph : longScaleRatio lam μ = μ / lam := by simp [longScaleRatio, positiveScaleRatio, max_eq_left hμ0.le]
  have profile_gap_bounds := ShiftedProfileRecurrence.clipped_gap_eq_of_capped_ratio H m hm (div_nonneg hμ0.le ht.le) hExtensionPairCondition.symm
  unfold ShiftedProfileRecurrence.d at profile_gap_bounds
  have hD : ((t.toNNReal * upperEnvelopeDigitProfile t lam e om n m μ - t.toNNReal * lowerEnvelopeDigitProfile t lam e om n m μ : ℝ≥0) : ℝ) =
      t * ShiftedProfileRecurrence.upperShiftEnvelope e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n m - t * ShiftedProfileRecurrence.lowerShiftEnvelope e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) n m := by
    rw [NNReal.coe_sub (by simp_all), NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ ht.le,
      hx, hy]
  have hR : ((pS t lam e om n m μ - lowerShiftDigitProfile t lam e om n m μ + ShuktaAnalysis.backwardAverageProfile (adjacentProfileIncrement t lam) e om m μ -
      ShuktaAnalysis.forwardAverageProfile e om m μ : ℝ≥0) : ℝ) = ShiftedProfileRecurrence.matrixDefectLogSum e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) m +
        ShiftedProfileRecurrence.backwardShiftAverage e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) m - ShiftedProfileRecurrence.forwardShiftAverage e (realProfileSlice om μ) m := by
    rw [NNReal.coe_sub (le_trans hI.2.2.2.1 le_add_self), NNReal.coe_add, NNReal.coe_sub hI.1.1, hc.1, hc.2.1,
      hb.1, hb.2]
    unfold ShiftedProfileRecurrence.p
    ring
  apply NNReal.eq
  simp only [scaledDiagonalScore, ShiftProfilePairing.scaledEnvelopeGap, ShiftProfilePairing.shiftProfileGap, ShiftProfilePairing.backwardShiftDigitAverage, ShiftProfilePairing.forwardShiftDigitAverage]
  rw [Finset.sum_const, hN, nsmul_eq_mul, Real.coe_toNNReal', NNReal.coe_mul, Real.coe_toNNReal _ hConstructionWitness.le, hR, hD,
    scaled_positive_gap_eq ht h.long_scale_eq_count_mul_short hConstructionWitness, ← hph, profile_gap_bounds]

end ShuktaAnalysis.ShiftDigitProfiles
namespace ShuktaAnalysis.PrimePowerMidpoints
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space ShuktaAnalysis

variable {p : ℕ} [Fact p.Prime]

theorem eq_of_reduction_eq_and_top_digit_eq {n : ℕ} {x y : ZMod (p ^ (n + 1))}
    (hr : ((x.val : ℕ) : ZMod (p ^ n)) = ((y.val : ℕ) : ZMod (p ^ n)))
    (ht : ((x.val / p ^ n : ℕ) : ZMod p) = ((y.val / p ^ n : ℕ) : ZMod p)) : x = y := by
  have hy : y.val < p ^ n * p := by grind
  rw [ZMod.natCast_eq_natCast_iff'] at hr
  rw [ZMod.natCast_eq_natCast_iff'] at ht
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by grind)), Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hy)] at ht
  apply ZMod.val_injective
  rw [← Nat.div_add_mod x.val (p ^ n), ← Nat.div_add_mod y.val (p ^ n), ht, hr]

end ShuktaAnalysis.PrimePowerMidpoints

namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis Cone

/-- Extracts the highest base-prime digit from a residue modulo the next prime power. -/
def primePowerTopDigit (p n : ℕ) (x : ZMod (p ^ (n + 1))) : ZMod p := ((x.val / p ^ n : ℕ) : ZMod p)

variable {p : ℕ} [Fact p.Prime]

theorem integer_shear_is_node_frame {n : ℕ} (firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)) (v : ℤ) :
    IsProjectiveAdaptedBasis firstDigitInput secondDigitInput ((v : ZMod p) : OnePoint (ZMod p)) (fun o => firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) secondDigitInput := by
  refine ⟨!![1, (v : ZMod (p ^ n)); 0, 1], by simp, ?_, ?_, 1, fun ω => ?_⟩
  · funext ω
    simp [windowLogLinearForm]
  · funext ω
    simp [windowLogLinearForm]
  · simp only [Units.val_one, one_mul, projectiveLinearDigit]
    simp only [zmodBaseDigit, pow_zero, Nat.div_one]
    rcases n with _ | n
    · norm_num
    · rw [← ZMod.cast_eq_val, ← ZMod.cast_eq_val]
      have hc : ∀ x : ZMod (p ^ (n + 1)), (ZMod.cast x : ZMod p) = ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero n)) (ZMod p) x := by simp
      rw [hc, hc, map_add, map_add, map_mul, map_mul, map_intCast, map_natCast, ZMod.natCast_zmod_val]

namespace PrimePowerShearEdge

/-- Identifies a residue modulo the next prime power with its reduction and highest digit. -/
def primePowerSuccDigitEquiv (p n : ℕ) [Fact p.Prime] : ZMod (p ^ (n + 1)) ≃ ZMod (p ^ n) × ZMod p :=
  Equiv.ofBijective (fun x => (((x.val : ℕ) : ZMod (p ^ n)), primePowerTopDigit p n x))
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y h => PrimePowerMidpoints.eq_of_reduction_eq_and_top_digit_eq (Prod.mk.inj h).1 (Prod.mk.inj h).2, by
        simp [ZMod.card, pow_succ]⟩)

end PrimePowerShearEdge
end ShuktaAnalysis

namespace ShuktaAnalysis.PrimePowerMidpoints
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space ShuktaAnalysis

variable {p : ℕ} [Fact p.Prime]

/-- Joint uniformity of the lifted variables descends to the unsheared reduction pair together with the highest digit and one label. -/
theorem uniform_reduced_pair_and_top_digit {n : ℕ} {ρ : Type} [Fintype ρ] (v : ZMod (p ^ n))
    {A B : DigitSampleSpace → ZMod (p ^ (n + 1))} {R R' : DigitSampleSpace → ρ} {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)}
    (hu : IsLocallyUniform fun o => (A o, B o, R o, R' o))
    (h₁ : ∀ o, (((A o).val : ℕ) : ZMod (p ^ n)) = firstDigitInput o + v * secondDigitInput o)
    (h₂ : ∀ o, (((B o).val : ℕ) : ZMod (p ^ n)) = secondDigitInput o) :
    IsLocallyUniform fun o => ((firstDigitInput o, secondDigitInput o), (((((A o)).val / p ^ n : ℕ) : ZMod p), R o)) := by
  let d := PrimePowerShearEdge.primePowerSuccDigitEquiv p n
  let e := (Equiv.prodComm ..).trans
    (((Equiv.refl _).prodShear fun b => Equiv.addRight (-(v * b))).trans (Equiv.prodComm ..))
  let split := (d.prodCongr (d.prodCongr (Equiv.refl (ρ × ρ)))).trans
    (((Equiv.refl _).prodCongr (Equiv.prodProdProdComm ..)).trans
      ((Equiv.prodAssoc ..).symm.trans ((Equiv.prodProdProdComm ..).prodCongr (Equiv.refl _))))
  have h := (hu.comp (equal_fiber_sizes_of_equiv
    (split.trans ((e.prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _))))).joint_uniform_fst
  change IsLocallyUniform (fun o =>
    ((((A o).val : ZMod (p ^ n)) + -(v * ((B o).val : ZMod (p ^ n))), ((B o).val : ZMod (p ^ n))),
      ((↑((A o).val / p ^ n) : ZMod p), R o))) at h
  simpa [h₁, h₂] using h


theorem near_support_of_partition_dist {W : PrimeFiberFilteredSystem p} [W.IsDense] {I₀ : Finset RichIndex} {Γ Δ : Type} {L : DigitSampleSpace → Γ}
    {Z : DigitSampleSpace → Δ} {δ : ℝ} (hL : IsDeterminedBy L (restrictDigitCoordinates I₀)) (h : dist (kernelPartitionFiltration W L) (kernelPartitionFiltration W Z) ≤ δ) : IsDigitSupportApproximation I₀ δ (kernelPartitionFiltration W Z) := by
  have hf := (partitionFiltration_fixed_by_stabilizer (W := W)
    (Loc.local_of_determined_by (DigitProbabilityLemmas.local_restrict_digit_coordinates I₀) hL)).mono hL
  have hc := fixed_over_variable_is_closed_cone (X := W.M.F) (restrictDigitCoordinates I₀)
  exact (dist_proj_le_dist_of_mem (hc.1.is_nonempty_closed_geodesic_convex hc.2) _ hf).trans
    (by simpa only [dist_comm] using h)


section Cone

variable {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D)

theorem bounded_unit_prefix_profile {n : ℕ} : IsBoundedDecreasingDigitProfile n (Cone.buildLocalModel n (1 : ℝ → ℝ≥0)) :=
  ShiftedStepKernelBounds.bounded_decreasing_full_depth_step measurable_const ⟨1, fun _ => le_rfl⟩

open ShiftProfilePairing in
theorem raised_profile_eq_add_unit_prefix {n : ℕ} {ω : ℕ → ℝ → ℝ≥0} (hω : IsBoundedDecreasingDigitProfile n ω) :
    augmentedDigitProfile ω n = ω + Cone.buildLocalModel n (1 : ℝ → ℝ≥0) := by
  funext i μ
  simp [augmentedDigitProfile, Cone.buildLocalModel]
  split_ifs with h
  · simp
  · simp [hω.2.2.2 i (by omega)]

theorem unit_prefix_partition (hW : HasExplicitDigitIntervalCriteria) {m : ℕ} {A : DigitSampleSpace → ZMod (p ^ m)} (hA : IsLocallyUniform A) :
    assemblePrimePowerDigitFiltration S m (Cone.buildLocalModel m 1) A = kernelPartitionFiltration W A := by
  rw [Cone.assemble_unit_prefix_eq_partition S hW le_rfl hA, ShiftedStepKernelBounds.reduce_full_prime_power_comp_eq]

/-- Boxes of two cone assemblies with a coordinate partition and an independent partition can be regrouped. -/
theorem box_partition_rearrange (hW : HasExplicitDigitIntervalCriteria) {m : ℕ} {Δ : Type} {A B : DigitSampleSpace → ZMod (p ^ m)} {X : DigitSampleSpace → Δ} {a c : ℕ → ℝ → ℝ≥0}
    (ha : IsBoundedDecreasingDigitProfile m a) (hc : IsBoundedDecreasingDigitProfile m c) (hU : IsLocallyUniform (commonRefinement A B)) (hI : Indep X (commonRefinement A B)) :
    ((assemblePrimePowerDigitFiltration S m a A ⊞₂ kernelPartitionFiltration W A) ⊞₂ assemblePrimePowerDigitFiltration S m c B) ⊞₂ kernelPartitionFiltration W X =
      (assemblePrimePowerDigitFiltration S m a A ⊞₂ assemblePrimePowerDigitFiltration S m c B) ⊞₂ (kernelPartitionFiltration W A ⊞₂ kernelPartitionFiltration W X) := by
  obtain ⟨ℒ, hℒ, hmem, hfix, -⟩ := S.exists_flat_cone_orthogonal_digit_parts (IsLocallyUniform.uniform_fin_two_tuple_of_pair hU)
  have hu : assemblePrimePowerDigitFiltration S m a A ∈ ℒ := hmem 0 _ (Cone.prime_power_assembly_mem_cone S ha)
  have hw : assemblePrimePowerDigitFiltration S m c B ∈ ℒ := hmem 1 _ (Cone.prime_power_assembly_mem_cone S hc)
  have hf := (unit_prefix_partition S hW hU.joint_uniform_fst) ▸ hmem 0 _ (Cone.prime_power_assembly_mem_cone S bounded_unit_prefix_profile)
  have hfx : ∀ x ∈ ℒ, IsFixedOverVariable (commonRefinement A B) x := fun x hx => (hfix x hx).2.mono fun o o' h => by
    simp_all
  set u := assemblePrimePowerDigitFiltration S m a A
  set w := assemblePrimePowerDigitFiltration S m c B
  calc ((u ⊞₂ kernelPartitionFiltration W A) ⊞₂ w) ⊞₂ kernelPartitionFiltration W X = (kernelPartitionFiltration W A ⊞₂ (u ⊞₂ w)) ⊞₂ kernelPartitionFiltration W X := by
        rw [cone_box_comm u (kernelPartitionFiltration W A), hℒ.box_assoc_on_compatible_points hf hu hw]
    _ = kernelPartitionFiltration W X ⊞₂ (kernelPartitionFiltration W A ⊞₂ (u ⊞₂ w)) := cone_box_comm _ _
    _ = (kernelPartitionFiltration W X ⊞₂ kernelPartitionFiltration W A) ⊞₂ (u ⊞₂ w) := ((box_dist_assoc_of_indep (W := W) hI (partitionFiltration_replication_bound hI.1) (partitionFiltration_fixed_by_stabilizer hI.1) (hfx _ hf) (hfx _ (hℒ.box _ hu _ hw))).2)
    _ = (u ⊞₂ w) ⊞₂ (kernelPartitionFiltration W A ⊞₂ kernelPartitionFiltration W X) := by rw [cone_box_comm (kernelPartitionFiltration W X) (kernelPartitionFiltration W A), cone_box_comm]

open ShiftProfilePairing in
/-- A lifted coordinate partition splits into a unit prefix contribution and a partition using the highest digit and auxiliary label. -/
theorem box_eq_add_unit_prefix_of_top_digit (hW : HasExplicitDigitIntervalCriteria) {n : ℕ} {ρ' : Type} [Fintype ρ'] {A : DigitSampleSpace → ZMod (p ^ (n + 1))} {extraLabel : DigitSampleSpace → ρ'}
    {F₁ F₂ : DigitSampleSpace → ZMod (p ^ n)} {v : ZMod (p ^ n)} {ω c : ℕ → ℝ → ℝ≥0} (hω : IsBoundedDecreasingDigitProfile n ω) (hc : IsBoundedDecreasingDigitProfile n c)
    (hReductionComparison : ∀ o, (((A o).val : ℕ) : ZMod (p ^ n)) = F₁ o + v * F₂ o)
    (hu : IsLocallyUniform fun o => ((F₁ o, F₂ o), (primePowerTopDigit p n (A o), extraLabel o))) :
    let L := fun o => F₁ o + v * F₂ o

    (assemblePrimePowerDigitFiltration S n ω L ⊞₂ assemblePrimePowerDigitFiltration S n c F₂) ⊞₂ kernelPartitionFiltration W (commonRefinement A extraLabel) =
      (assemblePrimePowerDigitFiltration S n (augmentedDigitProfile ω n) L ⊞₂ assemblePrimePowerDigitFiltration S n c F₂) ⊞₂ kernelPartitionFiltration W (fun o => (((((A o)).val / p ^ n : ℕ) : ZMod p), extraLabel o)) := by
  intro L
  let Z := fun o => (primePowerTopDigit p n (A o), extraLabel o)
  have hU : IsLocallyUniform (commonRefinement L F₂) := hu.joint_uniform_fst.joint_uniform_add_fiberwise (v * ·)
  have hI : Indep Z (commonRefinement L F₂) :=
    hu.indep_generated_of_disjoint_supports.symm.mono (fun _ _ h => h) fun o o' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp [commonRefinement, L, h1, h2]
  have hL := hU.joint_uniform_fst
  have hAuxiliaryPartitionLaw : Indep L Z :=
    hI.symm.mono (fun o o' h => congrArg Prod.fst h) (fun _ _ h => h)
  have hA : kernelPartitionFiltration W (commonRefinement A extraLabel) = kernelPartitionFiltration W L ⊞₂ kernelPartitionFiltration W Z := by
    have h1 : kernelPartitionFiltration W (commonRefinement A extraLabel) = kernelPartitionFiltration W (commonRefinement L Z) := by
      apply partitionFiltration_eq_of_mutual_factor
      · intro o o' h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨h3, h4⟩ := Prod.mk.inj h2
        have hRecoveredEquality : A o = A o' := eq_of_reduction_eq_and_top_digit_eq ((hReductionComparison o).trans (h1.trans (hReductionComparison o').symm)) h3
        simp_all
      grind [IsDeterminedBy]
    rw [h1, (partition_joint_eq_box_of_indep hAuxiliaryPartitionLaw).1]
  have hB : assemblePrimePowerDigitFiltration S n (augmentedDigitProfile ω n) L = assemblePrimePowerDigitFiltration S n ω L ⊞₂ kernelPartitionFiltration W L := by
    rw [raised_profile_eq_add_unit_prefix hω, Cone.assemble_prime_power_add S hω bounded_unit_prefix_profile hL, (unit_prefix_partition S hW hL)]
  rw [hA, hB]
  exact (box_partition_rearrange S hW hω hc hU hI).symm


/-- The lifted digit box with an independent auxiliary partition equals the reduced digit box augmented by the first lift's partition. -/
theorem box_lifts_eq_prefix_box_with_partition (hW : HasExplicitDigitIntervalCriteria) {n : ℕ} {ρ' : Type} {A B : DigitSampleSpace → ZMod (p ^ (n + 1))} {extraLabel : DigitSampleSpace → ρ'}
    {hDualLimitIdentity F₂ : DigitSampleSpace → ZMod (p ^ n)} {a a₀ c : ℕ → ℝ → ℝ≥0} (ha₀ : IsBoundedDecreasingDigitProfile n a₀) (hc : IsBoundedDecreasingDigitProfile n c)
    (hIndexedComparison : ∀ i, ∀ μ ∈ openDigitInterval p, a i μ = (a₀ + Cone.buildLocalModel (n + 1) (1 : ℝ → ℝ≥0)) i μ)
    (hFirstLiftReduces : ∀ o, (((A o).val : ℕ) : ZMod (p ^ n)) = hDualLimitIdentity o) (hSecondLiftReduces : ∀ o, (((B o).val : ℕ) : ZMod (p ^ n)) = F₂ o)
    (hU : IsLocallyUniform (commonRefinement A B)) (hI : Indep extraLabel (commonRefinement A B)) :
    (assemblePrimePowerDigitFiltration S (n + 1) a A ⊞₂ assemblePrimePowerDigitFiltration S (n + 1) c B) ⊞₂ kernelPartitionFiltration W extraLabel =
      (assemblePrimePowerDigitFiltration S n a₀ hDualLimitIdentity ⊞₂ assemblePrimePowerDigitFiltration S n c F₂) ⊞₂ kernelPartitionFiltration W (commonRefinement A extraLabel) := by
  have hA := hU.joint_uniform_fst
  have ha₀' := Cone.DigitAssemblyMidpoints.bounded_decreasing_profile_mono_depth ha₀ n.le_succ
  have hc' := Cone.DigitAssemblyMidpoints.bounded_decreasing_profile_mono_depth hc n.le_succ
  have hPa : assemblePrimePowerDigitFiltration S (n + 1) a A = assemblePrimePowerDigitFiltration S (n + 1) a₀ A ⊞₂ kernelPartitionFiltration W A := by
    rw [Cone.assemble_digit_filtration_congr_on S hIndexedComparison, Cone.assemble_prime_power_add S ha₀' bounded_unit_prefix_profile hA, (unit_prefix_partition S hW hA)]
  have hLeftScaleBound : assemblePrimePowerDigitFiltration S (n + 1) a₀ A = assemblePrimePowerDigitFiltration S n a₀ hDualLimitIdentity := by
    rw [(Cone.assemble_prime_power_eq_reduction S ha₀ (Nat.le_succ n) hA).2]
    congr 1
    bound
  have hProductNonneg : assemblePrimePowerDigitFiltration S (n + 1) c B = assemblePrimePowerDigitFiltration S n c F₂ := by
    rw [(Cone.assemble_prime_power_eq_reduction S hc (Nat.le_succ n) hU.swap.joint_uniform_fst).2]
    congr 1
    bound
  rw [hPa, ← hLeftScaleBound, ← hProductNonneg, ((partition_joint_eq_box_of_indep (hI.symm.mono (fun _ _ h => congrArg Prod.fst h) (fun _ _ h => h))).1)]
  exact box_partition_rearrange S hW ha₀' hc' hU hI


end Cone

open ShiftDigitProfiles ShiftedProfileRecurrence Cone DigitAssemblyMidpoints FiniteDigitModels ShiftedStepKernelBounds DigitProfileIntegration ProjectiveAssemblyLinearity DigitFiltrationStabilizerProjection

variable {n : ℕ}

theorem midpoint_lower_eq_add_half_prefix (hW : HasExplicitDigitIntervalCriteria) {t lam e GadgetRegister : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : ShiftDigitProfiles.HasShiftProfileConditions t lam e GadgetRegister k i₀ n om) (i : ℕ) (μ : ℝ) (hμ : μ ∈ openDigitInterval p) :
    Cone.midpointLowerProfile (ShiftDigitProfiles.upperRawDigitProfile t lam e om n) (ShiftDigitProfiles.lowerRawDigitProfile t lam e om n) i μ =
      (ShiftDigitProfiles.upperInterlacedDigitProfile t lam e om n + (1 / 2 : ℝ≥0) • Cone.buildLocalModel (n + 1) 1) i μ := by
  have hpos := projective_grid_center_pos hW hμ
  have hDepth := upper_interlaced_at_depth $ pointwise_shift_conditions_of_profile h hpos
  ext
  rcases lt_trichotomy i n with hi | rfl | hi
  all_goals cases i
  all_goals
    simp (disch := omega) [ite_eq_left, buildLocalModel, midpointLowerProfile,
      coe_shift_digit_profiles_eq_pointwise h hpos]
  all_goals simp (disch := omega) [ite_eq_right, lowerRawDigitProfile, upperRawDigitProfile,
    upperInterlacedDigitProfile, integerStep] at hDepth ⊢
  all_goals trivial

theorem midpoint_upper_eq_add_half_prefix (hW : HasExplicitDigitIntervalCriteria) {t lam e GadgetRegister : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : ShiftDigitProfiles.HasShiftProfileConditions t lam e GadgetRegister k i₀ n om) (i : ℕ) (μ : ℝ) (hμ : μ ∈ openDigitInterval p) :
    Cone.midpointUpperProfile (ShiftDigitProfiles.upperRawDigitProfile t lam e om n) (ShiftDigitProfiles.lowerRawDigitProfile t lam e om n) i μ =
      (ShiftDigitProfiles.lowerInterlacedDigitProfile t lam e om n + (1 / 2 : ℝ≥0) • Cone.buildLocalModel n 1) i μ := by
  ext
  by_cases hi : i < n
  all_goals simp [midpointUpperProfile, buildLocalModel, hi,
    coe_shift_digit_profiles_eq_pointwise h $ projective_grid_center_pos hW hμ]
  · rfl
  simp [upperRawDigitProfile, lowerRawDigitProfile, lowerInterlacedDigitProfile, integerStep, hi]

end ShuktaAnalysis.PrimePowerMidpoints
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PrimePowerMidpoints

variable {p : ℕ} [Fact p.Prime]

/-- Packages a pair of prime-power lifts and auxiliary labels with uniformity, reduction, and support approximation at the two shear endpoints. -/
structure PrimePowerShearEdge (W : PrimeFiberFilteredSystem p) (n : ℕ) (v : ℤ) (firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)) (I₀ : Finset RichIndex)
    (L L' : DigitSampleSpace → ℤ) (η : ℝ) where
  ρ : Type
  [fin : Fintype ρ]
  [dec : DecidableEq ρ]
  E₁ : DigitSampleSpace → ZMod (p ^ (n + 1))
  E₂ : DigitSampleSpace → ZMod (p ^ (n + 1))
  R : DigitSampleSpace → ρ
  R' : DigitSampleSpace → ρ
  unitIntervalMeasure : IsLocallyUniform fun o => (E₁ o, E₂ o, R o, R' o)
  triple_residue_compat : ∀ o, (((E₁ o).val : ℕ) : ZMod (p ^ n)) = firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o
  triple_support_relation : ∀ o, (((E₂ o).val : ℕ) : ZMod (p ^ n)) = secondDigitInput o
  first_label_factors_through_support : IsDeterminedBy L (restrictDigitCoordinates I₀)
  second_label_factors_through_support : IsDeterminedBy L' (restrictDigitCoordinates I₀)
  tendsto_of_approximation : dist (kernelPartitionFiltration W L) (kernelPartitionFiltration W (commonRefinement E₁ R)) ≤ η
  opposite_approx_dist_le : dist (kernelPartitionFiltration W L') (kernelPartitionFiltration W (commonRefinement (fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o) R')) ≤ η
  joint_partition_dist_le : dist (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) (kernelPartitionFiltration W fun o => (E₁ o, secondDigitInput o, R o, R' o)) ≤ η

attribute [instance] PrimePowerShearEdge.fin PrimePowerShearEdge.dec

namespace PrimePowerShearEdge

variable {W : PrimeFiberFilteredSystem p} {n : ℕ} {v : ℤ} {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)} {I₀ : Finset RichIndex} {L L' : DigitSampleSpace → ℤ} {η : ℝ}
  (M : PrimePowerShearEdge W n v firstDigitInput secondDigitInput I₀ L L' η)

/-- Pairs the highest digit of the first lifted coordinate with its auxiliary label. -/
def topDigitLabel : DigitSampleSpace → ZMod p × M.ρ := fun o => (primePowerTopDigit p n (M.E₁ o), M.R o)

/-- Pairs the highest digit of the sheared lift with its auxiliary label. -/
def shearedTopDigitLabel : DigitSampleSpace → ZMod p × M.ρ :=
  fun o => (primePowerTopDigit p n (M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o), M.R' o)

private theorem sheared_reduction (o : DigitSampleSpace) :
    (((M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o).val : ℕ) : ZMod (p ^ n)) =
      firstDigitInput o + ((v + p : ℤ) : ZMod (p ^ n)) * secondDigitInput o := by
  change reducedSubspaceHom p n (M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) = _
  rw [zmod_truncate_add n.le_succ, zmod_truncate_mul n.le_succ]
  change ((M.E₁ o).val : ZMod (p ^ n)) +
    reducedSubspaceHom p n (p : ZMod (p ^ (n + 1))) * ((M.E₂ o).val : ZMod (p ^ n)) = _
  rw [M.triple_residue_compat, M.triple_support_relation, zmod_truncate_eq_cast_hom n.le_succ, map_natCast]
  push_cast
  ring

/-- The reduced coordinate pair is jointly uniform with each endpoint's highest digit and auxiliary label. -/
theorem uniform_pair_with_endpoint_top_labels : IsLocallyUniform (fun o => ((firstDigitInput o, secondDigitInput o), M.topDigitLabel o)) ∧ IsLocallyUniform (fun o => ((firstDigitInput o, secondDigitInput o), M.shearedTopDigitLabel o)) := by
  refine ⟨uniform_reduced_pair_and_top_digit _ M.unitIntervalMeasure M.triple_residue_compat M.triple_support_relation, ?_⟩
  have hs := M.unitIntervalMeasure.joint_uniform_add_fiberwise
    (fun x : ZMod (p ^ (n + 1)) × M.ρ × M.ρ => p * x.1)
  have hu := hs.comp (equal_fiber_sizes_of_equiv
    ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (Equiv.prodComm ..))))
  exact uniform_reduced_pair_and_top_digit _ hu M.sheared_reduction M.triple_support_relation

variable [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D)

open ShiftDigitProfiles ShiftProfilePairing in
/-- Both endpoint boxes split into reduced boxes with a raised first profile and partitions carrying the highest digit. -/
theorem endpoint_boxes_split_top_digit (hW : HasExplicitDigitIntervalCriteria) {ω : ℕ → ℝ → ℝ≥0} (hω : IsBoundedDecreasingDigitProfile n ω) (hDualEntire : IsLocallyUniform (commonRefinement firstDigitInput secondDigitInput)) :
    (assemblePrimePowerDigitFiltration S n ω (fun o => firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration S n ω secondDigitInput) ⊞₂ kernelPartitionFiltration W (commonRefinement M.E₁ M.R) =
        (assemblePrimePowerDigitFiltration S n (augmentedDigitProfile ω n) (fun o => firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration S n ω secondDigitInput) ⊞₂
          kernelPartitionFiltration W M.topDigitLabel ∧
      (assemblePrimePowerDigitFiltration S n ω (fun o => firstDigitInput o + ((v + p : ℤ) : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration S n ω secondDigitInput) ⊞₂
          kernelPartitionFiltration W (commonRefinement (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.R') =
        (assemblePrimePowerDigitFiltration S n (augmentedDigitProfile ω n) (fun o => firstDigitInput o + ((v + p : ℤ) : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration S n ω secondDigitInput) ⊞₂
          kernelPartitionFiltration W M.shearedTopDigitLabel := by
  obtain ⟨hu, hs⟩ := M.uniform_pair_with_endpoint_top_labels
  exact ⟨box_eq_add_unit_prefix_of_top_digit S hW hω hω M.triple_residue_compat hu,
    box_eq_add_unit_prefix_of_top_digit S hW hω hω M.sheared_reduction hs⟩

def copyOnSubsetTensor (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : W.M.F :=
  (assemblePrimePowerDigitFiltration S (n + 1) (ShiftDigitProfiles.upperRawDigitProfile t lam e om n) M.E₁ ⊞₂ assemblePrimePowerDigitFiltration S (n + 1) (ShiftDigitProfiles.lowerRawDigitProfile t lam e om n) M.E₂) ⊞₂
    kernelPartitionFiltration W M.R

/-- Assembles the lifted filtration at the sheared endpoint and adds its auxiliary partition. -/
def shearedEndpointFiltration (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : W.M.F :=
  (assemblePrimePowerDigitFiltration S (n + 1) (ShiftDigitProfiles.upperRawDigitProfile t lam e om n) (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) ⊞₂
      assemblePrimePowerDigitFiltration S (n + 1) (ShiftDigitProfiles.lowerRawDigitProfile t lam e om n) M.E₂) ⊞₂ kernelPartitionFiltration W M.R'

theorem bounded_profile_truncate_sub_one {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile (n + 1) a) :
    IsBoundedDecreasingDigitProfile n (fun i μ => if i < n then a i μ - 1 else 0) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩ <;> dsimp only <;> split_ifs <;> first | omega | rfl | exact (ha.1 m).sub measurable_const | exact measurable_const | exact tsub_le_self.trans (hB m μ) | exact zero_le | exact tsub_le_tsub_right (ha.2.2.1 m μ) 1

open ShiftDigitProfiles in
/-- Both lifted endpoint filtrations are reduced boxes with the upper profile lowered by one plus the partition of the lift and its label. -/
theorem lifted_endpoints_split (hW : HasExplicitDigitIntervalCriteria) {t lam e GadgetRegister : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : HasShiftProfileConditions t lam e GadgetRegister k i₀ n om) :
    let a := fun i μ => if i < n then upperRawDigitProfile t lam e om n i μ - 1 else 0
    IsBoundedDecreasingDigitProfile n a ∧
      (∀ i < n, ∀ μ ∈ openDigitInterval p, 1 ≤ upperRawDigitProfile t lam e om n i μ) ∧
      M.copyOnSubsetTensor S t lam e om = (assemblePrimePowerDigitFiltration S n a
        (fun o => firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration S n (lowerRawDigitProfile t lam e om n) secondDigitInput) ⊞₂
          kernelPartitionFiltration W (commonRefinement M.E₁ M.R) ∧
      M.shearedEndpointFiltration S t lam e om = (assemblePrimePowerDigitFiltration S n a
        (fun o => firstDigitInput o + ((v + p : ℤ) : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration S n (lowerRawDigitProfile t lam e om n) secondDigitInput) ⊞₂
          kernelPartitionFiltration W (commonRefinement (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.R') := by
  have hi₀ : i₀ ≤ n := by have := ShiftedProfileRecurrence.cutoff_add_three_le_depth (pointwise_shift_conditions_of_profile h one_pos)
                          omega
  obtain ⟨-, -, hc, haS⟩ := interlaced_digit_profiles_bounded h
  have hFC : ∀ i < n, ∀ μ ∈ openDigitInterval p, 1 ≤ upperRawDigitProfile t lam e om n i μ := fun i hi μ hμ => by
    have hμ0 := DigitProfileIntegration.projective_grid_center_pos hW hμ
    rw [← NNReal.coe_le_coe, NNReal.coe_one, (coe_shift_digit_profiles_eq_pointwise h hμ0 i).2.2.2 hi.le]
    have h0 : (0 : ℝ) ≤ realProfileSlice om μ i := by simp [realProfileSlice]
    have hq := (ShiftedProfileRecurrence.shift_bounds_interlace (pointwise_shift_conditions_of_profile h hμ0) i).1
    unfold ShiftedProfileRecurrence.a'
    linarith
  have hIC : ∀ i, ∀ μ ∈ openDigitInterval p, upperRawDigitProfile t lam e om n i μ =
      ((fun i μ => if i < n then upperRawDigitProfile t lam e om n i μ - 1 else 0) + Cone.buildLocalModel (n + 1) (1 : ℝ → ℝ≥0)) i μ := by
    intro i μ hμ
    have hμ0 := DigitProfileIntegration.projective_grid_center_pos hW hμ
    have hy := pointwise_shift_conditions_of_profile h hμ0
    simp only [Pi.add_apply, Cone.buildLocalModel]
    obtain hi | hi | hi := lt_trichotomy i n
    · simp only [hi, show i < n + 1 by omega, ↓reduceIte]
      aesop
    · subst hi
      simp 
      apply NNReal.eq
      rw [(coe_shift_digit_profiles_eq_pointwise h hμ0 i).2.2.2 le_rfl, NNReal.coe_one]
      have hz : realProfileSlice om μ i = 0 := by simp [realProfileSlice, h.prefixAggregate.2.2.2 i hi₀]
      have hq : ShiftedProfileRecurrence.q e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) i i = 0 := by
        unfold ShiftedProfileRecurrence.q ShiftedProfileRecurrence.localScaleFactor
        rw [Finset.Ioo_self, Finset.sum_empty, (ShiftedProfileRecurrence.shift_budget_antitone_and_zero_tail hy).2 i (by omega)]
        split_ifs <;> simp [hy.scale_ratio_pos.le]
      unfold ShiftedProfileRecurrence.a'
      simp_all
    · simp [show ¬ i < n + 1 by omega, haS.2.2.2 i (by omega)]
  have hU0 :=
    M.unitIntervalMeasure.comp (equal_fiber_sizes_of_equiv (Equiv.prodAssoc _ _ _).symm)
  have hI0 := hU0.indep_generated_of_disjoint_supports
  have hR' := (hI0.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)).symm
  have ha₀ := bounded_profile_truncate_sub_one haS
  exact ⟨ha₀, hFC,
    box_lifts_eq_prefix_box_with_partition S hW ha₀ hc hIC M.triple_residue_compat M.triple_support_relation hU0.joint_uniform_fst
      (hI0.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)).symm,
    box_lifts_eq_prefix_box_with_partition S hW ha₀ hc hIC M.sheared_reduction M.triple_support_relation (hU0.joint_uniform_fst.joint_uniform_add_fiberwise (p * ·))
      (hR'.mono (fun _ _ h => h) fun o o' h => by grind)⟩

open ShiftDigitProfiles ShiftedProfileRecurrence Cone DigitAssemblyMidpoints FiniteDigitModels ShiftedStepKernelBounds DigitProfileIntegration ProjectiveAssemblyLinearity DigitFiltrationStabilizerProjection in
/-- The edge midpoint is the reduced node filtration plus half the filtration of the joint endpoint partition. -/
theorem mid_endpoint_filtrations_eq (hW : HasExplicitDigitIntervalCriteria) {t lam e GadgetRegister : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : HasShiftProfileConditions t lam e GadgetRegister k i₀ n om) (hDualEntire : IsLocallyUniform (commonRefinement firstDigitInput secondDigitInput)) :
    mid (M.copyOnSubsetTensor S t lam e om) (M.shearedEndpointFiltration S t lam e om) =
      Cone.projectiveDigitPair S n (upperInterlacedDigitProfile t lam e om n) (lowerInterlacedDigitProfile t lam e om n) firstDigitInput secondDigitInput ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
        (1 / 2 : ℝ≥0) • kernelPartitionFiltration W (fun o => (M.E₁ o, secondDigitInput o, M.R o, M.R' o)) := by
  have hu := M.unitIntervalMeasure
  have triple_residue_compat := M.triple_residue_compat
  have triple_support_relation := M.triple_support_relation
  unfold copyOnSubsetTensor shearedEndpointFiltration
  rcases interlaced_digit_profiles_bounded h with ⟨hx, hy, hc, ha⟩
  rcases locally_uniform_pair_iff.1
      (hu.comp $ equal_fiber_sizes_of_equiv (Equiv.prodAssoc ..).symm).swap with
    ⟨hLabels, hPair, hInd⟩
  rcases locally_uniform_pair_iff.1 hPair with ⟨hu1, hu2, hDigits⟩
  rcases locally_uniform_pair_iff.1 hLabels with ⟨⟨hr⟩, ⟨hs⟩, hRR⟩
  have hn := n.le_succ
  have hFull := bounded_decreasing_smul_profile (@bounded_unit_prefix_profile n.succ) (1 / 2)
  have hPrefix := bounded_decreasing_profile_mono_depth bounded_unit_prefix_profile hn
  have hHalf := bounded_decreasing_smul_profile hPrefix (1 / 2)
  have hMid := mid_shear_box_eq_clipped_profiles S ha hc hPair 1 1
  simp at hMid
  -- At infinity the swapped pair gives the original two coordinates in order.
  have hAdd := projective_digit_pair_add S (bounded_decreasing_profile_mono_depth hx hn) hFull
    (bounded_decreasing_profile_mono_depth hy hn) hHalf hPair.swap .infty
  unfold projectiveDigitPair indexedStep projectiveLinearDigit projectiveComplementDigit at hAdd
  -- Separate the labels before splitting off the two half prefixes.
  simp only [cone_box_comm _ (kernelPartitionFiltration W _)]
  rw [mid_eq_half_smul_box,
    (box_product_identities_of_indep hInd _ _ _ (.mono _ _) (.mono _ _) _
      ((product_filtration_fixed_by_pair _ _ (hPair.joint_uniform_add_fiberwise (p * ·))).mono _)).2.2,
    ← (partition_joint_eq_box_of_indep hRR).1, smul_box_distrib,
    ← mid_eq_half_smul_box, hMid,
    assemble_digit_filtration_congr_on S (midpoint_lower_eq_add_half_prefix hW h),
    assemble_digit_filtration_congr_on S (midpoint_upper_eq_add_half_prefix hW h), hAdd,
    projection_norm_comparison hInd (.smul _ _) ..,
    assemble_prime_power_smul S bounded_unit_prefix_profile _ hu1,
    assemble_prime_power_smul S hPrefix _ hu2,
    assemble_unit_prefix_eq_partition S hW le_rfl hu1,
    assemble_unit_prefix_eq_partition S hW hn hu2,
    reduce_full_prime_power_comp_eq,
    (assemble_prime_power_eq_reduction S hx hn hu1).2,
    (assemble_prime_power_eq_reduction S hy hn hu2).2,
    ← smul_box_distrib, ← (partition_joint_eq_box_of_indep (hDigits.mono _ _)).1,
    ← smul_box_distrib, ← (partition_joint_eq_box_of_indep (hInd.mono _ _)).1]
  apply congrArg₂
  · symm
    apply paired_assembly_eq_box_of_adapted_basis S hx hy
      (fun m μ hμ => (digit_profile_pairs_interlace h m (projective_grid_center_pos hW hμ)).2.2.1) hDualEntire
    have h₁ : reducedSubspaceHom p n ∘ M.E₁ = fun o => firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o :=
      funext triple_residue_compat
    have h₂ : reducedSubspaceHom p n ∘ M.E₂ = secondDigitInput := funext triple_support_relation
    rw [h₁, h₂]
    exact integer_shear_is_node_frame firstDigitInput secondDigitInput v
  apply congrArg
  apply partitionFiltration_eq_of_mutual_factor
  -- Discharge the independence and fixed-point conditions from the rewrites.
  any_goals rw [← (partition_joint_eq_box_of_indep hRR).1]
  any_goals apply partitionFiltration_fixed_by_stabilizer
  any_goals apply_rules [partitionFiltration_replication_bound, hLabels.1,
    scaled_partition_fixed_by_uniform_input, product_filtration_fixed_by_pair,
    IsEquivariantReplicationFamily.eqv, prime_power_digit_replication_family, bounded_decreasing_profile_mono_depth, hn]
  all_goals simp +contextual [IsDeterminedBy, reducedSubspaceHom, ← triple_support_relation]

open ShiftDigitProfiles in
/-- Both reduced endpoints and both lifted endpoints lie within the combined shear and edge tolerances of the support cone. -/
theorem edge_endpoints_near_support {stabilityMargin ϱ : ℝ} (hH : HasLocalShearApproximation S n I₀ ![firstDigitInput, secondDigitInput] stabilityMargin ϱ) (hW : HasExplicitDigitIntervalCriteria) {t lam e GadgetRegister : ℝ}
    {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : HasShiftProfileConditions t lam e GadgetRegister k i₀ n om) (hShiftNonneg : GadgetRegister + n ≤ ϱ) (hDualEntire : IsLocallyUniform (commonRefinement firstDigitInput secondDigitInput)) :
    IsDigitSupportApproximation I₀ (stabilityMargin + 2 * η)
        ((assemblePrimePowerDigitFiltration S n om (fun o => firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration S n om secondDigitInput) ⊞₂
          kernelPartitionFiltration W (commonRefinement M.E₁ M.R)) ∧
      IsDigitSupportApproximation I₀ (stabilityMargin + 2 * η)
        ((assemblePrimePowerDigitFiltration S n om (fun o => firstDigitInput o + ((v + p : ℤ) : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration S n om secondDigitInput) ⊞₂
          kernelPartitionFiltration W (commonRefinement (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.R')) ∧
      IsDigitSupportApproximation I₀ (stabilityMargin + 2 * η) (M.copyOnSubsetTensor S t lam e om) ∧ IsDigitSupportApproximation I₀ (stabilityMargin + 2 * η) (M.shearedEndpointFiltration S t lam e om) := by
  obtain ⟨ha₀, -, h1, h2⟩ := M.lifted_endpoints_split S hW h
  have hη := le_trans dist_nonneg M.tendsto_of_approximation
  have hi₀ : i₀ ≤ n := by have := ShiftedProfileRecurrence.cutoff_add_three_le_depth (pointwise_shift_conditions_of_profile h one_pos)
                          omega
  have hst := Cone.DigitAssemblyMidpoints.bounded_decreasing_profile_mono_depth h.prefixAggregate hi₀
  have hb : ∀ i μ, (om i μ : ℝ) ≤ ϱ := fun i μ => (h.profile_height_le_scale i μ).trans (by linarith)
  obtain ⟨-, -, hWitnessProperty, -⟩ := interlaced_digit_profiles_bounded h
  have hLiftNonneg := (om 0 0).coe_nonneg.trans (hb 0 0)
  have hLifted (i μ) :
      ((if i < n then upperRawDigitProfile t lam e om n i μ - 1 else 0 : ℝ≥0) : ℝ) ≤ ϱ ∧
        (lowerRawDigitProfile t lam e om n i μ : ℝ) ≤ ϱ := by
    by_cases hi : i < n
    · by_cases hμ : 0 < μ
      · have hq := ShiftedProfileRecurrence.shift_bounds_interlace (pointwise_shift_conditions_of_profile h hμ) i
        have hc := coe_shift_digit_profiles_eq_pointwise h hμ i
        simp only [if_pos hi, NNReal.coe_sub_def, hc.2.2.2 hi.le, NNReal.coe_one, (hc.2.2.1 hi).2.2.2.2]
        unfold ShiftedProfileRecurrence.a' ShiftedProfileRecurrence.c'
        simp only [realProfileSlice] at hq ⊢
        have hh := h.profile_height_le_scale i μ
        exact ⟨max_le (by linarith) hLiftNonneg, by linarith⟩
      · simp [ShiftDigitProfiles.upperRawDigitProfile, ShiftDigitProfiles.lowerRawDigitProfile,
          ShiftDigitProfiles.integerStep, hi, hμ, hLiftNonneg]
    · simp [hi, hWitnessProperty.2.2.2 i (not_lt.1 hi), hLiftNonneg]
  have hb₀ := fun i μ => (hLifted i μ).1
  have hbc := fun i μ => (hLifted i μ).2
  have hnear := near_support_of_partition_dist M.first_label_factors_through_support M.tendsto_of_approximation
  have hsnear := near_support_of_partition_dist M.second_label_factors_through_support M.opposite_approx_dist_le
  have ht : stabilityMargin + η ≤ stabilityMargin + 2 * η := by linarith [dist_nonneg.trans M.tendsto_of_approximation]
  refine ⟨((hH om om hst hst hb hb v).box hnear).mono ht,
    ((hH om om hst hst hb hb (v + p)).box hsnear).mono ht, ?_, ?_⟩
  · rw [h1]
    exact ((hH _ _ ha₀ hWitnessProperty hb₀ hbc v).box hnear).mono ht
  · rw [h2]
    exact ((hH _ _ ha₀ hWitnessProperty hb₀ hbc (v + p)).box hsnear).mono ht


end PrimePowerShearEdge



end ShuktaAnalysis
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone ShuktaAnalysis.ShiftDigitProfiles ShuktaAnalysis.ShiftProfilePairing PrimePowerMidpoints

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (exteriorLabel : FiltrationMatrixInput D)

namespace PrimePowerShearEdge

variable {n : ℕ} {v : ℤ} {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)} {I₀ : Finset RichIndex} {L L' : DigitSampleSpace → ℤ} {η : ℝ}

omit [W.IsDense] in
/-- The first reduction is uniform and independent of the second reduction, highest digit, and auxiliary labels. -/
private theorem edge_first_reduction_uniform_indep (shearEdge : PrimePowerShearEdge W n v firstDigitInput secondDigitInput I₀ L L' η) :
    IsLocallyUniform (fun o => (((shearEdge.E₁ o).val : ℕ) : ZMod (p ^ n))) ∧
      Indep (fun o => (((shearEdge.E₁ o).val : ℕ) : ZMod (p ^ n)))
        (fun o => (secondDigitInput o, primePowerTopDigit p n (shearEdge.E₁ o), shearEdge.R o, shearEdge.R' o)) := by
  obtain ⟨hRealTermsNonneg, -, hind⟩ := locally_uniform_pair_iff.1 shearEdge.unitIntervalMeasure
  obtain ⟨hSelectedMembership, -, hOtherIndexRelation⟩ := locally_uniform_pair_iff.1 (DigitProbabilityLemmas.locally_uniform_comp_equiv hRealTermsNonneg (primePowerSuccDigitEquiv p n))
  have h3 := (Indep.box_assoc_on_compatible_points (hind.symm.mono (DigitProbabilityLemmas.determined_by_refl _) fun ω ω' h => by simp_all) hOtherIndexRelation).2
  refine ⟨hSelectedMembership, h3.mono (DigitProbabilityLemmas.determined_by_refl _) fun ω ω' h => ?_⟩
  simp at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  simp only [h2, h3, h4]
  rw [← shearEdge.triple_support_relation ω, ← shearEdge.triple_support_relation ω', h1]

private theorem edge_sheared_pairing_eq_valuation (shearEdge : PrimePowerShearEdge W n v firstDigitInput secondDigitInput I₀ L L' η) {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a)
    c :
    conePairing (kernelPartitionFiltration W fun o => (shearEdge.E₁ o, secondDigitInput o, shearEdge.R o, shearEdge.R' o)) (assemblePrimePowerDigitFiltration exteriorLabel n a fun o => firstDigitInput o + c * secondDigitInput o) =
      totalValuation p n a := by
  obtain ⟨hSelectedMembership, hI⟩ := edge_first_reduction_uniform_indep shearEdge
  set Z := fun o => (secondDigitInput o, primePowerTopDigit p n (shearEdge.E₁ o), shearEdge.R o, shearEdge.R' o) with integerNodeProjectiveConv
  have hSubgradBound := Indep.shearTransform hSelectedMembership hI fun z => Equiv.addRight ((c - v) * z.1)
  have hL : (fun ω => (Equiv.addRight ((c - v) * (Z ω).1)) (((shearEdge.E₁ ω).val : ℕ) : ZMod (p ^ n))) =
      fun o => firstDigitInput o + c * secondDigitInput o := by
    funext ω
    simp [Equiv.coe_addRight, shearEdge.triple_residue_compat ω]
    ring
  rw [hL] at hSubgradBound
  have hF : kernelPartitionFiltration W (fun o => (shearEdge.E₁ o, secondDigitInput o, shearEdge.R o, shearEdge.R' o)) =
      kernelPartitionFiltration W (commonRefinement (fun o => firstDigitInput o + c * secondDigitInput o) Z) := by
    apply partitionFiltration_eq_of_mutual_factor
    · intro ω ω' h
      simp [integerNodeProjectiveConv, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      have e1 : firstDigitInput ω = firstDigitInput ω' := by simp_all
      simp [eq_of_reduction_eq_and_top_digit_eq (by
    rw [shearEdge.triple_residue_compat, shearEdge.triple_residue_compat, e1, h2]) h3, h2, h4, h5]
    · intro ω ω' h
      simp at h
      have e1 : firstDigitInput ω = firstDigitInput ω' := by
        have a1 := shearEdge.triple_residue_compat ω
        have a2 := shearEdge.triple_residue_compat ω'
        simp_all
      simp_all
  rw [hF]
  exact pairing_joint_partition_eq_valuation exteriorLabel ha hSubgradBound.1 hSubgradBound.2

private theorem edge_second_pairing_eq_valuation (shearEdge : PrimePowerShearEdge W n v firstDigitInput secondDigitInput I₀ L L' η) (hDualEntire : IsLocallyUniform (commonRefinement firstDigitInput secondDigitInput))
    {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) :
    conePairing (kernelPartitionFiltration W fun o => (shearEdge.E₁ o, secondDigitInput o, shearEdge.R o, shearEdge.R' o)) (assemblePrimePowerDigitFiltration exteriorLabel n a secondDigitInput) = totalValuation p n a := by
  obtain ⟨-, hY, hind⟩ := locally_uniform_pair_iff.1 shearEdge.unitIntervalMeasure
  obtain ⟨-, -, h2⟩ := locally_uniform_pair_iff.1 hY
  have hF : kernelPartitionFiltration W (fun o => (shearEdge.E₁ o, secondDigitInput o, shearEdge.R o, shearEdge.R' o)) =
      kernelPartitionFiltration W (commonRefinement secondDigitInput (commonRefinement shearEdge.E₁ fun o => (shearEdge.R o, shearEdge.R' o))) := by
    apply partitionFiltration_eq_of_mutual_factor
    · grind [IsDeterminedBy]
    grind [IsDeterminedBy]
  rw [hF]
  exact pairing_joint_partition_eq_valuation exteriorLabel ha (locally_uniform_pair_iff.1 hDualEntire).2.1 ((Indep.box_assoc_on_compatible_points hind h2).2.mono (fun ω ω' h => by rw [← shearEdge.triple_support_relation ω, ← shearEdge.triple_support_relation ω', h])
      (DigitProbabilityLemmas.determined_by_refl _))

theorem exists_smul_subset_copy_eq (shearEdge : PrimePowerShearEdge W n v firstDigitInput secondDigitInput I₀ L L' η) (hW : HasExplicitDigitIntervalCriteria) {t lam e GadgetRegister : ℝ} {k i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (h : HasShiftProfileConditions t lam e GadgetRegister k i₀ n om) (hDualEntire : IsLocallyUniform (commonRefinement firstDigitInput secondDigitInput)) :
    (assemblePrimePowerDigitFiltration exteriorLabel n (truncatedUpperRawProfile t lam e om n) (fun o => firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) ⊞₂
        assemblePrimePowerDigitFiltration exteriorLabel n (lowerRawDigitProfile t lam e om n) secondDigitInput) ⊞₂ kernelPartitionFiltration W shearEdge.topDigitLabel = shearEdge.copyOnSubsetTensor exteriorLabel t lam e om ∧
      (assemblePrimePowerDigitFiltration exteriorLabel n (truncatedUpperRawProfile t lam e om n) (fun o => firstDigitInput o + ((v + p : ℤ) : ZMod (p ^ n)) * secondDigitInput o) ⊞₂
        assemblePrimePowerDigitFiltration exteriorLabel n (lowerRawDigitProfile t lam e om n) secondDigitInput) ⊞₂ kernelPartitionFiltration W shearEdge.shearedTopDigitLabel = shearEdge.shearedEndpointFiltration exteriorLabel t lam e om := by
  obtain ⟨ha₀, hFC, h1, h2⟩ := shearEdge.lifted_endpoints_split exteriorLabel hW h
  obtain ⟨hu, hs⟩ := shearEdge.uniform_pair_with_endpoint_top_labels
  have hc := (interlaced_digit_profiles_bounded h).2.2.1
  have g1 := box_eq_add_unit_prefix_of_top_digit exteriorLabel hW ha₀ hc shearEdge.triple_residue_compat hu
  have g2 := box_eq_add_unit_prefix_of_top_digit exteriorLabel hW ha₀ hc shearEdge.sheared_reduction hs
  dsimp only at g1 g2
  have hcongr := assemble_digit_filtration_congr_on exteriorLabel (n := n) (a := truncatedUpperRawProfile t lam e om n)
    (b := augmentedDigitProfile (fun i μ => if i < n then upperRawDigitProfile t lam e om n i μ - 1 else 0) n) fun i μ hμ => by
      simp [augmentedDigitProfile, truncatedUpperRawProfile]
      aesop
  constructor
  · rw [hcongr]
    exact g1.symm.trans h1.symm
  · rw [hcongr]
    exact g2.symm.trans h2.symm



/-- The support partition pairs with every node profile box above the total valuation minus the stated edge error. -/
theorem edge_support_pairing_lower (shearEdge : PrimePowerShearEdge W n v firstDigitInput secondDigitInput I₀ L L' η) (hW : HasExplicitDigitIntervalCriteria) {t lam e GadgetRegister : ℝ} {k i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (h : HasShiftProfileConditions t lam e GadgetRegister k i₀ n om) (hDualEntire : IsLocallyUniform (commonRefinement firstDigitInput secondDigitInput)) {M : ℝ} (hM : 1 ≤ M)
    (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M) (hSM : GadgetRegister ≤ M) (hη : 0 ≤ η) (s' : OnePoint (ZMod p)) :
    totalValuation p n (pS t lam e om n) + totalValuation p n (lowerShiftDigitProfile t lam e om n) - 6 * η * M ^ 2 ≤
      conePairing (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) (projectiveDigitPair exteriorLabel n (pS t lam e om n) (lowerShiftDigitProfile t lam e om n) firstDigitInput secondDigitInput s') := by
  let a := pS t lam e om n
  let b := lowerShiftDigitProfile t lam e om n
  obtain ⟨hpS, hSelectorIntegral, -, -⟩ := shift_envelopes_bounded_decreasing h
  set X := fun o => (shearEdge.E₁ o, secondDigitInput o, shearEdge.R o, shearEdge.R' o) with hX
  set y := projectiveDigitPair exteriorLabel n a b firstDigitInput secondDigitInput s' with hy
  have hConvolutionClosed := pairing_sum_le_pairing_box (kernelPartitionFiltration W X) (assemblePrimePowerDigitFiltration exteriorLabel n a (projectiveLinearDigit firstDigitInput secondDigitInput s'))
    (assemblePrimePowerDigitFiltration exteriorLabel n b (projectiveComplementDigit firstDigitInput secondDigitInput s'))
  have hA : conePairing (kernelPartitionFiltration W X) (assemblePrimePowerDigitFiltration exteriorLabel n a (projectiveLinearDigit firstDigitInput secondDigitInput s')) = totalValuation p n a := by
    rcases s' with _ | s
    · exact edge_second_pairing_eq_valuation exteriorLabel shearEdge hDualEntire hpS
    · exact edge_sheared_pairing_eq_valuation exteriorLabel shearEdge hpS _
  have hB : conePairing (kernelPartitionFiltration W X) (assemblePrimePowerDigitFiltration exteriorLabel n b (projectiveComplementDigit firstDigitInput secondDigitInput s')) = totalValuation p n b := by
    rcases s' with _ | s
    · have e0 : firstDigitInput = fun o => firstDigitInput o + (0 : ZMod (p ^ n)) * secondDigitInput o := by
        simp
      show conePairing (kernelPartitionFiltration W X) (assemblePrimePowerDigitFiltration exteriorLabel n b firstDigitInput) = _
      have h0 := edge_sheared_pairing_eq_valuation exteriorLabel shearEdge hSelectorIntegral 0
      grind
    · exact edge_second_pairing_eq_valuation exteriorLabel shearEdge hDualEntire hSelectorIntegral
  have hTotalValuationLePairing : totalValuation p n a + totalValuation p n b ≤ conePairing (kernelPartitionFiltration W X) y := by
    aesop
  have hSourceControl : ∀ i μ, (a i μ : ℝ) ≤ 4 * M ∧ (b i μ : ℝ) ≤ 4 * M := fun i μ => by
    have hb := shift_digit_profiles_le_budget h i μ
    grind
  have hny : radialNorm y ≤ 6 * M ^ 2 :=
    box_assemblies_norm_le_six_mul_sq exteriorLabel hW hM hn hnp hpS hSelectorIntegral (fun i μ => (hSourceControl i μ).1) (fun i μ => (hSourceControl i μ).2)
      (projective_pair_uniform_and_equivalent (p := p) hDualEntire s').1
  have hd : dist (kernelPartitionFiltration W X) (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) ≤ η := by
    rw [dist_comm]
    exact shearEdge.joint_partition_dist_le
  have hab := abs_pairing_sub_le_norm_mul_dist y (kernelPartitionFiltration W X) (kernelPartitionFiltration W (restrictDigitCoordinates I₀))
  rw [cone_pairing_comm y, cone_pairing_comm y] at hab
  have := (abs_le.1 hab).2
  linarith [(mul_le_mul hny hd dist_nonneg (by positivity)), this]

/-- Both endpoint highest-digit partitions have norm bounded by the support partition norm plus the edge tolerance. -/
theorem top_digit_label_norms_le (shearEdge : PrimePowerShearEdge W n v firstDigitInput secondDigitInput I₀ L L' η) :
    radialNorm (kernelPartitionFiltration W shearEdge.topDigitLabel) ≤ radialNorm (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) + η ∧ radialNorm (kernelPartitionFiltration W shearEdge.shearedTopDigitLabel) ≤ radialNorm (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) + η := by
  set X : DigitSampleSpace → ZMod (p ^ (n + 1)) × ZMod (p ^ n) × shearEdge.ρ × shearEdge.ρ := fun o => (shearEdge.E₁ o, secondDigitInput o, shearEdge.R o, shearEdge.R' o)
    with hGrowthVariableDef
  have hX : Loc X := by
    refine Loc.local_of_determined_by shearEdge.unitIntervalMeasure.1 fun ω ω' h => ?_
    simp at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [hGrowthVariableDef, h1, h3, h4]
    rw [← shearEdge.triple_support_relation ω, ← shearEdge.triple_support_relation ω', h2]
  have hp2 (o o') (h : secondDigitInput o = secondDigitInput o') :
      (p : ZMod (p ^ (n + 1))) * shearEdge.E₂ o = p * shearEdge.E₂ o' := by
    rw [← shift_digit_truncation_eq_mul_base, ← shift_digit_truncation_eq_mul_base]
    exact congrArg (up p n) ((shearEdge.triple_support_relation o).trans (h.trans (shearEdge.triple_support_relation o').symm))
  have hd : dist (kernelPartitionFiltration W X) (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) ≤ η := by
    rw [dist_comm]
    exact shearEdge.joint_partition_dist_le
  have hdist : radialNorm (kernelPartitionFiltration W X) ≤ radialNorm (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) + η :=
    (IsGridStep.radial_norm_le_add_dist _ _).trans (by linarith)
  have key {Δ : Type} (Z : DigitSampleSpace → Δ) (hZ : IsDeterminedBy Z X) :
      radialNorm (kernelPartitionFiltration W Z) ≤ radialNorm (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) + η := by
    refine ((pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_).trans hdist
    change radialNorm (kernelPartitionFiltration W Z) ^ 2 ≤ radialNorm (kernelPartitionFiltration W X) ^ 2
    rw [norm_sq_partitionFiltration (Loc.local_of_determined_by hX hZ), norm_sq_partitionFiltration hX]
    exact entropy_le_of_fiber_imp hX hZ
  refine ⟨key _ fun ω ω' h => ?_, key _ fun ω ω' h => ?_⟩
  · grind [topDigitLabel]
  grind [shearedTopDigitLabel]

end PrimePowerShearEdge

/-- A box sum built from two identical bounded profiles is invariant under an integer shear of a jointly uniform pair. -/
theorem equal_profile_box_shear_invariant {n : ℕ} {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)} (hDualEntire : IsLocallyUniform (commonRefinement firstDigitInput secondDigitInput)) {om : ℕ → ℝ → ℝ≥0}
    (hom : IsBoundedDecreasingDigitProfile n om) (v : ℤ) :
    assemblePrimePowerDigitFiltration exteriorLabel n om (fun o => firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om secondDigitInput =
      assemblePrimePowerDigitFiltration exteriorLabel n om firstDigitInput ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n om secondDigitInput := by
  simpa using assemble_box_eq_of_unit_shear exteriorLabel hom hom 0 (fun m μ _ => by simp) 1 (v : ZMod (p ^ n)) hDualEntire

end ShuktaAnalysis
namespace ShuktaAnalysis.RestrictedDigitIntegrals
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis

variable {p : ℕ} [Fact p.Prime]


theorem restricted_digit_pairing_congr_mul {f g f' g' : ℝ → ℝ≥0} (h : ∀ μ ∈ openDigitInterval p, f μ * g μ = f' μ * g' μ) :
    digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p f) (ShuktaAnalysis.restrictToDigitInterval p g) = digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p f') (ShuktaAnalysis.restrictToDigitInterval p g') := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp [ShuktaAnalysis.restrictToDigitInterval]
  by_cases hμ : μ ∈ openDigitInterval p
  · simp [Set.indicator_of_mem hμ]
    exact_mod_cast h μ hμ
  simp_all


end ShuktaAnalysis.RestrictedDigitIntegrals
end
end
end
