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

theorem measurable_set_digit_weight {U : Set ℝ} (hU : MeasurableSet U) : Measurable (restrictedIdentityWeight U) :=
  measurable_real_toNNReal.indicator hU

omit [Fact p.Prime] in
theorem set_digit_weight_le_prime {U : Set ℝ} (hUI : U ⊆ openDigitInterval p) (μ : ℝ) : restrictedIdentityWeight U μ ≤ (p : ℝ≥0) := by
  by_cases hμ : μ ∈ U
  · have h := (hUI hμ).2
    simp only [restrictedIdentityWeight, Set.indicator_of_mem hμ]
    rw [Real.toNNReal_le_iff_le_coe]
    push_cast
    linarith
  · simp [restrictedIdentityWeight, hμ]

omit [Fact p.Prime] in
theorem restrict_set_digit_weight_of_subset {U : Set ℝ} (hUI : U ⊆ openDigitInterval p) : ShuktaAnalysis.restrictToDigitInterval p (restrictedIdentityWeight U) = restrictedIdentityWeight U := by
  funext μ
  by_cases h : μ ∈ openDigitInterval p
  · simp [ShuktaAnalysis.restrictToDigitInterval, h]
  · have hμ : μ ∉ U := fun hμ => h (hUI hμ)
    simp [ShuktaAnalysis.restrictToDigitInterval, h, restrictedIdentityWeight, hμ]

theorem nnreal_weight_smul_apply_le {c : ℝ≥0} (hc : c ≤ 1) (g : ℝ → ℝ≥0) (μ : ℝ) : (c • g) μ ≤ g μ := by
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_le_of_le_one_left zero_le hc

theorem bounded_decreasing_digit_profile_zero : IsBoundedDecreasingDigitProfile n 0 :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => by simp⟩, fun _ _ => by simp, fun _ _ => rfl⟩

theorem bounded_decreasing_smul_profile {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (t : ℝ≥0) : IsBoundedDecreasingDigitProfile n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  exact ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => mul_le_mul_of_nonneg_left (hB i μ) zero_le⟩, fun i μ => mul_le_mul_of_nonneg_left (hd i μ) zero_le,
    fun i hi => by simp [hz i hi]⟩

theorem bounded_decreasing_digit_profile_add {a b : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) : IsBoundedDecreasingDigitProfile n (a + b) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hb
  exact ⟨fun i => (hm i).add (hm' i), ⟨B + B', fun i μ => add_le_add (hB i μ) (hB' i μ)⟩, fun i μ => add_le_add (hd i μ) (hd' i μ), fun i hi => by simp [hz i hi, hz' i hi]⟩

theorem bounded_decreasing_profile_finset_sum {κ : Type} (t : Finset κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ i ∈ t, IsBoundedDecreasingDigitProfile n (a i)) :
    IsBoundedDecreasingDigitProfile n (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (bounded_decreasing_digit_profile_zero (n := n))
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact bounded_decreasing_digit_profile_add (ha i (Finset.mem_insert_self i t)) (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

omit [Fact p.Prime] in
theorem is_bounded_decreasing_prefix_profile {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {j : ℕ} (hj : j ≤ n) :
    IsBoundedDecreasingDigitProfile n (buildLocalModel j (restrictedIdentityWeight U)) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩ <;> unfold buildLocalModel <;> split_ifs <;>
    first | omega | rfl | exact measurable_set_digit_weight hU | exact measurable_const | exact set_digit_weight_le_prime hUI μ | simp

omit [Fact p.Prime] in
theorem upper_split_profile_bounded_decreasing {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ} (hm : m < n)
    {ε : ℝ≥0} : IsBoundedDecreasingDigitProfile n (upperSplitDigitProfile U m ε) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩ <;> unfold upperSplitDigitProfile <;> split_ifs <;>
    first | omega | rfl | exact measurable_set_digit_weight hU | exact (measurable_set_digit_weight hU).const_smul _ | exact measurable_const | exact set_digit_weight_le_prime hUI μ | exact (nnreal_weight_smul_apply_le tsub_le_self _ μ).trans (set_digit_weight_le_prime hUI μ) | exact nnreal_weight_smul_apply_le tsub_le_self _ μ | simp

omit [Fact p.Prime] in
theorem lower_split_profile_bounded_decreasing {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ} (hm : m < n)
    {ε : ℝ≥0} (hε : ε ≤ 1) : IsBoundedDecreasingDigitProfile n (lowerSplitDigitProfile U m ε) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩ <;> unfold lowerSplitDigitProfile <;> split_ifs <;>
    first | omega | rfl | exact measurable_set_digit_weight hU | exact (measurable_set_digit_weight hU).const_smul _ | exact measurable_const | exact set_digit_weight_le_prime hUI μ | exact (nnreal_weight_smul_apply_le hε _ μ).trans (set_digit_weight_le_prime hUI μ) | exact nnreal_weight_smul_apply_le hε _ μ | simp

theorem finset_box_fold_mem_cone {X σ : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {𝒦 : Set X} (h : IsFlatSubcone 𝒦)
    (s : Finset σ) (u : σ → X) (hu : ∀ i ∈ s, u i ∈ 𝒦) : finsetBoxFold s u ∈ 𝒦 := by
  unfold finsetBoxFold
  have key : ∀ l : List σ, (∀ i ∈ l, u i ∈ 𝒦) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ 𝒦 := by
    intro l
    induction l with
    | nil => exact fun _ => h.zero
    | cons a l ih =>
      intro hl
      exact h.box _ (hl a (by simp)) _ (ih fun i hi => hl i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem sum_pairing_le_finset_box_pairing {X σ : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] (z : X) (s : Finset σ)
    (u : σ → X) : ∑ i ∈ s, conePairing z (u i) ≤ conePairing z (finsetBoxFold s u) := by
  unfold finsetBoxFold
  have key : ∀ l : List σ, (l.map fun i => conePairing z (u i)).sum ≤ conePairing z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      linarith [pairing_sum_le_pairing_box z (u a) ((l.map u).foldr (· ⊞₂ ·) 0)]
  rw [← Finset.sum_map_toList]
  exact key _

/-- At a fixed projective point all bounded decreasing profile assemblies on the same uniform pair lie in a common flat subcone. -/
theorem exists_flat_subcone_projective_assembly (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (s : OnePoint (ZMod p)) :
    ∃ ℒ : Set W.M.F, IsFlatSubcone ℒ ∧
      ∀ a c : ℕ → ℝ → ℝ≥0, IsBoundedDecreasingDigitProfile n a → IsBoundedDecreasingDigitProfile n c → projectiveDigitPair S n a c E₁ E₂ s ∈ ℒ := by
  obtain ⟨ℒ, hCommonFlatSubcone, hG, -⟩ := FlatWindowPairing.exists_measure_of_antitone_slices S (projective_pair_uniform_and_equivalent (p := p) hE s).1
  have hpf : ∀ a : ℕ → ℝ → ℝ≥0, IsBoundedDecreasingDigitProfile n a → ∀ m, IsSupportedDigitWeight p (ShuktaAnalysis.restrictToDigitInterval p (a m - a (m + 1))) := by
    intro a ha m
    obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
    refine ⟨⟨((hm m).sub (hm (m + 1))).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩, fun μ hμ => ?_⟩
    · rintro _ ⟨μ, -, rfl⟩
      by_cases h : μ ∈ openDigitInterval p
      · simp only [ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_mem h]
        exact tsub_le_self.trans (hB m μ)
      · simp [ShuktaAnalysis.restrictToDigitInterval, h]
    · simp [ShuktaAnalysis.restrictToDigitInterval, hμ]
  refine ⟨ℒ, hCommonFlatSubcone, fun a c ha hc => ?_⟩
  simp only [projectiveDigitPair, indexedStep]
  exact hCommonFlatSubcone.box _ (finset_box_fold_mem_cone hCommonFlatSubcone _ _ fun m hm => (hG (hpf a ha m) (Finset.mem_range.1 hm)).1) _
    (finset_box_fold_mem_cone hCommonFlatSubcone _ _ fun m hm => (hG (hpf c hc m) (Finset.mem_range.1 hm)).2)

theorem projective_assembly_smul_profiles {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (t : ℝ≥0) (s : OnePoint (ZMod p)) : projectiveDigitPair S n (t • a) (t • c) E₁ E₂ s = t • projectiveDigitPair S n a c E₁ E₂ s := by
  have hl := (projective_pair_uniform_and_equivalent (p := p) hE s).1
  simp only [projectiveDigitPair, indexedStep]
  rw [assemble_prime_power_smul S ha t hl.joint_uniform_fst, assemble_prime_power_smul S hc t hl.snd, smul_box_distrib]

theorem projective_assembly_zero_profiles (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (s : OnePoint (ZMod p)) : projectiveDigitPair S n 0 0 E₁ E₂ s = 0 := by
  have hl := (projective_pair_uniform_and_equivalent (p := p) hE s).1
  simp only [projectiveDigitPair, indexedStep]
  rw [assemble_prime_power_zero_profile S hl.joint_uniform_fst, assemble_prime_power_zero_profile S hl.snd, box_zero_right]

/-- A weighted finite box sum of projective assemblies at a common point equals the assembly of the two weighted profile sums. -/
theorem box_sum_projective_assemblies_eq {κ : Type} (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (s : OnePoint (ZMod p)) (t : Finset κ)
    (w : κ → ℝ≥0) (a c : κ → ℕ → ℝ → ℝ≥0) (ha : ∀ i ∈ t, IsBoundedDecreasingDigitProfile n (a i)) (hc : ∀ i ∈ t, IsBoundedDecreasingDigitProfile n (c i)) :
    finsetBoxFold t (fun i => w i • projectiveDigitPair S n (a i) (c i) E₁ E₂ s) =
      projectiveDigitPair S n (∑ i ∈ t, w i • a i) (∑ i ∈ t, w i • c i) E₁ E₂ s := by
  classical
  obtain ⟨ℒ, hCommonFlatSubcone, hmem⟩ := exists_flat_subcone_projective_assembly S hE s
  induction t using Finset.induction_on with
  | empty => simp [projective_assembly_zero_profiles S hE s]
  | insert i t hi ih =>
    have ha' : ∀ j ∈ t, IsBoundedDecreasingDigitProfile n (a j) := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hc' : ∀ j ∈ t, IsBoundedDecreasingDigitProfile n (c j) := fun j hj => hc j (Finset.mem_insert_of_mem hj)
    have hai := ha i (Finset.mem_insert_self i t)
    have hci := hc i (Finset.mem_insert_self i t)
    rw [DigitFrameOperations.IsContainedInFiltrationFlat.insert_min_preserves_threshold_weights ⟨ℒ, hCommonFlatSubcone, fun j hj => hCommonFlatSubcone.smul _ _ (hmem _ _ (ha j hj) (hc j hj))⟩ hi,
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
  have key : ∀ l : List σ,
      CompletedFamilyFiltration.hom φ hφ ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => CompletedFamilyFiltration.hom φ hφ (u i)).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil => exact ValuedFiltration.map_valuation_preserving_zero _ _ _
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [embedding_filtration_box, ih]
  exact key _

omit [Fact p.Prime] in
theorem restrict_digit_interval_smul (c : ℝ≥0) (g : ℝ → ℝ≥0) : ShuktaAnalysis.restrictToDigitInterval p (c • g) = c • ShuktaAnalysis.restrictToDigitInterval p g := by
  funext μ
  by_cases h : μ ∈ openDigitInterval p <;> simp [ShuktaAnalysis.restrictToDigitInterval, h]

theorem digit_pairing_of_two_scaled_weights (c d : ℝ≥0) (g g' : ℝ → ℝ≥0) : digitWeightPairing p (c • g) (d • g') = c * d * digitWeightPairing p g g' := by
  simp only [digitWeightPairing, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

theorem profile_pairing_smul_weights_eq_sum (α β : ℕ → ℝ≥0) (g g' : ℝ → ℝ≥0) :
    limitTowerPairing p n (fun k => α k • g) (fun k => β k • g') =
      (∑ k ∈ Finset.range n, (α k : ℝ) * β k) * digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p g) (ShuktaAnalysis.restrictToDigitInterval p g') := by
  simp only [limitTowerPairing, restrict_digit_interval_smul, digit_pairing_of_two_scaled_weights, Finset.sum_mul]

theorem profile_pairing_scaled_weight_sum (a : ℕ → ℝ → ℝ≥0) (β : ℕ → ℝ≥0) (g : ℝ → ℝ≥0) :
    limitTowerPairing p n a (fun k => β k • g) = ∑ k ∈ Finset.range n, (β k : ℝ) * digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (a k)) (ShuktaAnalysis.restrictToDigitInterval p g) := by
  simp only [limitTowerPairing, restrict_digit_interval_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := digit_pairing_of_two_scaled_weights (p := p) 1 (β k) (ShuktaAnalysis.restrictToDigitInterval p (a k)) (ShuktaAnalysis.restrictToDigitInterval p g)
  simpa using h

theorem set_weight_pairing_zero_of_disjoint {U U' : Set ℝ} (h : Disjoint U U') : digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U') = 0 := by
  have h0 : ∀ μ, (restrictedIdentityWeight U μ : ℝ) * restrictedIdentityWeight U' μ = 0 := by
    intro μ
    by_cases hμ : μ ∈ U
    · have hμ' : μ ∉ U' := Set.disjoint_left.1 h hμ
      simp [restrictedIdentityWeight, hμ']
    · simp [restrictedIdentityWeight, hμ]
  simp [digitWeightPairing, h0]

omit [Fact p.Prime] in
theorem step_profile_eq_cutoff_smul (j : ℕ) (g : ℝ → ℝ≥0) :
    buildLocalModel j g = fun k => (if k < j then (1 : ℝ≥0) else 0) • g := by
  funext k
  unfold buildLocalModel
  split_ifs <;> simp


omit [Fact p.Prime] in
theorem lower_split_profile_eq_smul_set_weight (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) :
    lowerSplitDigitProfile U m ε = fun k => (if k < m then (1 : ℝ≥0) else if k = m then ε else 0) • restrictedIdentityWeight U := by
  funext k
  unfold lowerSplitDigitProfile
  split_ifs <;> simp

omit [Fact p.Prime] in
/-- A double sum with constant diagonal and off-diagonal values splits according to the counts of diagonal and off-diagonal ordered pairs. -/
theorem sum_sum_eq_diagonal_off_diagonal {α : Type} (t : Finset α) (f : α → α → ℝ) (A B : ℝ) (hA : ∀ v ∈ t, f v v = A)
    (hB : ∀ v ∈ t, ∀ w ∈ t, v ≠ w → f v w = B) :
    ∑ v ∈ t, ∑ w ∈ t, f v w = t.card * A + t.card * (t.card - 1) * B := by
  classical
  have h : ∀ v ∈ t, ∑ w ∈ t, f v w = A + (t.card - 1) * B := by
    intro v statusFlagWeight
    have h1 : 1 ≤ t.card := Finset.card_pos.2 ⟨v, statusFlagWeight⟩
    rw [← Finset.add_sum_erase t _ statusFlagWeight, hA v statusFlagWeight,
      Finset.sum_congr rfl fun w hw => hB v statusFlagWeight w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm,
      Finset.sum_const, Finset.card_erase_of_mem statusFlagWeight, nsmul_eq_mul]
    push_cast [h1]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  ring

end ShuktaAnalysis.ProjectiveAssemblyLinearity
namespace ShuktaAnalysis.DigitCutoffIdentities
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}




theorem sum_cutoff_profile_eq_mul_add {m n : ℕ} (hm : m < n) (F : ℕ → ℝ) (A B : ℝ)
    (hF : ∀ i, F i = if i < m then A else if i = m then B else 0) :
    ∑ i ∈ Finset.range n, F i = m * A + B := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.lt_or_ge m n with h | h
    · rw [ih h, hF n]
      simp [show ¬n < m by omega, show n ≠ m by omega]
    · obtain rfl : m = n := by omega
      have hs : ∑ i ∈ Finset.range m, F i = m * A := by
        rw [Finset.sum_congr rfl (g := fun _ => A) fun i hi => by simp [hF i, Finset.mem_range.1 hi]]
        simp
      rw [hs, hF m]
      simp


theorem is_digit_weight_restrict_profile {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (i : ℕ) : IsDigitWeight p (ShuktaAnalysis.restrictToDigitInterval p (a i)) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨(ha.1 i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  unfold ShuktaAnalysis.restrictToDigitInterval
  by_cases h : μ ∈ openDigitInterval p
  · rw [Set.indicator_of_mem h]; exact hB i μ
  · rw [Set.indicator_of_notMem h]; positivity


end ShuktaAnalysis.DigitCutoffIdentities
namespace ShuktaAnalysis.ShiftedStepKernelBounds
open ShuktaAnalysis.Cone Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone.ProfileStepRemoval ProjectiveAssemblyLinearity

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

omit [W.IsDense] in
theorem restrict_digit_set_weight_eq {U : Set ℝ} (hUI : U ⊆ openDigitInterval p) : ShuktaAnalysis.restrictToDigitInterval p (restrictedIdentityWeight U) = restrictedIdentityWeight U :=
  restrict_set_digit_weight_of_subset hUI

theorem bounded_decreasing_full_depth_step {γ : ℝ → ℝ≥0} (hm : Measurable γ) (hb : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) :
    IsBoundedDecreasingDigitProfile n (buildLocalModel n γ) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨fun i => ?_, ⟨B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩ <;> simp only [buildLocalModel] <;> split_ifs <;>
    first | omega | rfl | exact hm | exact measurable_const | exact hB μ | exact zero_le

theorem indicator_full_depth_step {U : Set ℝ} (hU : MeasurableSet U) : IsBoundedDecreasingDigitProfile n (buildLocalModel n (U.indicator 1)) :=
  bounded_decreasing_full_depth_step (measurable_const.indicator hU) ⟨1, fun μ => by by_cases hμ : μ ∈ U <;> simp [hμ]⟩

omit [W.IsDense] in
/-- Each of the two adapted basis coordinates factors through the original coordinate pair. -/
theorem adapted_basis_coords_factor {v : OnePoint (ZMod p)} {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') :
    IsDeterminedBy L (commonRefinement E₁ E₂) ∧ IsDeterminedBy L' (commonRefinement E₁ E₂) := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  constructor <;> intro ω ω' h <;> simp only [commonRefinement, Prod.mk.injEq] at h <;> simp [windowLogLinearForm, Fin.sum_univ_two, h.1, h.2]

omit [W.IsDense] in
theorem total_digit_weight_smul_set {U : Set ℝ} (c : ℝ≥0) : digitWeightMass p (c • restrictedIdentityWeight U) = c * digitWeightMass p (restrictedIdentityWeight U) := by
  unfold digitWeightMass
  rw [← integral_const_mul]
  congr 1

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

theorem constant_frobenius_lift_finite {M : RankedSubspaceSystem (PrimeFieldClosure p)} (u : M.F) : (CompletedFamilyFiltration.constantLift (IsAdmissibleReindexing.frobeniusAction (PrimeFieldClosure p) p) u).HasFiniteFiltrationDegree := by
  unfold CompletedFamilyFiltration.HasFiniteFiltrationDegree
  simp [CompletedFamilyFiltration.extended_degree_const_filtration]

theorem reduce_full_prime_power_comp_eq (E : DigitSampleSpace → ZMod (p ^ n)) : reducedSubspaceHom p n ∘ E = E := by
  funext ω
  simp [reducedSubspaceHom]

theorem prime_power_assembly_stabilizer_fixed {a : ℕ → ℝ → ℝ≥0} {E : DigitSampleSpace → ZMod (p ^ n)} (ha : IsBoundedDecreasingDigitProfile n a) (hE : IsLocallyUniform E) :
    IsFixedOverVariable E (assemblePrimePowerDigitFiltration S n a E) := by
  have h := (assemble_prime_power_eq_reduction S ha le_rfl hE).1
  rwa [reduce_full_prime_power_comp_eq] at h

theorem projective_assembly_fixed_by_pair {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (v : OnePoint (ZMod p)) : IsFixedOverVariable (commonRefinement E₁ E₂) (projectiveDigitPair S n a c E₁ E₂ v) := by
  have hR := projective_pair_uniform_and_equivalent (p := p) hE v
  have h1 : IsDeterminedBy (projectiveLinearDigit E₁ E₂ v) (commonRefinement E₁ E₂) := fun ω ω' h => congrArg Prod.fst (hR.2.1 ω ω' h)
  have h2 : IsDeterminedBy (projectiveComplementDigit (p := p) E₁ E₂ v) (commonRefinement E₁ E₂) := fun ω ω' h => congrArg Prod.snd (hR.2.1 ω ω' h)
  exact (fixed_over_variable_is_closed_cone _).1.box _ ((prime_power_assembly_stabilizer_fixed S ha hR.1.joint_uniform_fst).mono h1) _ ((prime_power_assembly_stabilizer_fixed S hc hR.1.snd).mono h2)

/-- A projective step lies in the flat locus for a replicated support disjoint from the support of its input pair. -/
theorem step_assembly_flat_of_disjoint_support (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ}
    (hm : m < n) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {I J : Finset RichIndex} (hI : DependsOn (commonRefinement E₁ E₂) (I : Set RichIndex))
    (hIJ : Disjoint I J) (w : OnePoint (ZMod p)) :
    ValuedFiltration.IsSplitAlongFiltration (DigitBlock.top W (DigitBlock.replicatedSupport J)) (DigitBlock.negateInput W (DigitBlock.replicatedSupport J))
      (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ w) := by
  have hb := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m) (by omega)
  apply DigitBlock.compatible_of_generated_away_block
  rw [FiniteDigitModels.standard_block_outside_iff]
  exact ((projective_assembly_fixed_by_pair S hb he hE w).fixed_off_of_depends_on hI).complCoordPartition hIJ.symm

/-- Adds a common scaled partition filtration to each step before taking the normalized complex Fourier kernel. -/
def shiftedNormalizedStepKernel (S : FiltrationMatrixInput D) (n : ℕ) (N : Finset (OnePoint (ZMod p))) (U : Set ℝ) (m : ℕ)
    (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) (c : ℝ≥0) {M : ℕ} (Z : DigitSampleSpace → Fin M → ZMod (p ^ n)) : FrobeniusFamilyFiltration p W.M :=
  (N.card : ℝ≥0)⁻¹ • primePointComplexFourierKernel N fun w =>
    projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ w ⊞₂ c • kernelPartitionFiltration W Z

/-- An independent replicated partition shift factors out of the normalized complex step kernel as a constant lift. -/
theorem shifted_step_kernel_eq_box_lift (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ}
    (hm : m < n) (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (c : ℝ≥0) {I J : Finset RichIndex} {M : ℕ}
    {Z : DigitSampleSpace → Fin M → ZMod (p ^ n)} (hPartitionShiftUniform : IsLocallyUniform Z) (hUniformInputOnReplicatedSupport : (DigitBlock.replicatedSupport J).Is Z) (hI : DependsOn (commonRefinement E₁ E₂) (I : Set RichIndex))
    (hIJ : Disjoint I J) :
    shiftedNormalizedStepKernel S n N U m E₁ E₂ c Z = normalizedStepFourierKernel S n N U m E₁ E₂ ⊞₂ CompletedFamilyFiltration.constantLift _ (c • kernelPartitionFiltration W Z) := by
  classical
  have hIndexPos : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  unfold shiftedNormalizedStepKernel normalizedStepFourierKernel primePointComplexFourierKernel
  rw [← hUniformInputOnReplicatedSupport.top (W := W)]
  rw [projective_support_box_common_direction p (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) _ (DigitBlock.opposite_pairs (DigitBlock.replicatedSupport J))
    (fun v _ => step_assembly_flat_of_disjoint_support S hW hU hUI hm hE hI hIJ _) (fun _ => c)]
  rw [smul_box_distrib, Finset.sum_const, Finset.card_map, ← CompletedFamilyFiltration.const_filtration_smul, smul_smul, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hIndexPos, one_mul]



omit [W.IsDense] in
theorem scaled_partition_fixed_by_uniform_input (c : ℝ≥0) {Γ : Type} [Fintype Γ] {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : IsLocallyUniform Z) :
    IsFixedOverVariable Z (c • kernelPartitionFiltration W Z) :=
  (fixed_over_variable_is_closed_cone Z).1.smul c _ (partitionFiltration_equivariant.idempotent_fixes_image integerNodeProjectiveConv)

/-- The upper endpoint of a digit band relates the scaled test filtration to the corresponding normalized step in the slope pairing comparison. -/
theorem slope_pairing_le_of_band_scale (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {lo hi : ℝ}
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
  have hIndexPos : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have idempotent_sub_one_mem_prime_pow : ε ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hε2 : ε ≤ 1 - ε := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sub idempotent_sub_one_mem_prime_pow, hApproximationErrorDef, NNReal.coe_inv, NNReal.coe_natCast]
    have : (N.card : ℝ)⁻¹ ≤ 1 / 3 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hIndexPos
    push_cast
    linarith
  have hDerivedFiniteness := upper_split_profile_decreasing_of_mem hW hU hUI hm ε
  have hAdmissibleLowerSplitProfile := lower_split_profile_decreasing_of_bound hW hU hUI hm idempotent_sub_one_mem_prime_pow
  have hint : ∀ i, ∀ μ ∈ openDigitInterval p, lowerSplitDigitProfile U m ε i μ ≤ upperSplitDigitProfile U m ε i μ ∧
      upperSplitDigitProfile U m ε (i + 1) μ ≤ lowerSplitDigitProfile U m ε i μ := by
    intro i μ _
    simp only [upperSplitDigitProfile, lowerSplitDigitProfile]
    constructor <;> split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first
      | exact le_rfl
      | exact zero_le
      | omega
      | exact mul_le_mul_of_nonneg_right hε2 zero_le
      | exact mul_le_of_le_one_left zero_le tsub_le_self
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
    · rw [Real.toNNReal_of_nonpos h]
      have : (0 : ℝ) ≤ θ * hi := by rw [hSplitScaleMulUpperEq]; exact t.2
      simpa using this
    · rw [Real.coe_toNNReal _ h]
      exact mul_le_mul_of_nonneg_left hSetPointLeUpperEndpoint θ.2
  have hle : ∀ i, ∀ μ ∈ openDigitInterval p, (θ • upperSplitDigitProfile U m ε) i μ ≤ (t • buildLocalModel n (U.indicator 1)) i μ := by
    intro i μ _
    simp only [Pi.smul_apply, smul_eq_mul, upperSplitDigitProfile, buildLocalModel]
    by_cases hμ : μ ∈ U
    · have hg : restrictedIdentityWeight U μ = μ.toNNReal := Set.indicator_of_mem hμ _
      have hk' := key μ hμ
      split_ifs with h1 h2 h3 h4
      · simp only [hg, Set.indicator_of_mem hμ, Pi.one_apply, mul_one]; exact hk'
      · omega
      · simp only [Pi.smul_apply, smul_eq_mul, hg, Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
        calc θ * ((1 - ε) * μ.toNNReal) ≤ θ * μ.toNNReal :=
              mul_le_mul_of_nonneg_left (mul_le_of_le_one_left zero_le tsub_le_self) zero_le
          _ ≤ t := hk'
      · omega
      · simp
      · simp
    · have hg : restrictedIdentityWeight U μ = 0 := Set.indicator_of_notMem hμ _
      split_ifs <;> simp [hg]
  have hxR : IsEquivariantReplicationFamily fun E => assemblePrimePowerDigitFiltration S n (θ • upperSplitDigitProfile U m ε) E ⊞₂ assemblePrimePowerDigitFiltration S n (t • buildLocalModel n (U.indicator 1)) E := by
    refine IsEquivariantReplicationFamily.mk (Eqv.box (prime_power_digit_replication_family S hScaledUpperDigitProfile).eqv (prime_power_digit_replication_family S hScaledProfileOrWitness).eqv) fun E hE => ?_
    rw [← assemble_prime_power_add S hScaledUpperDigitProfile hScaledProfileOrWitness hE]
    exact (prime_power_digit_replication_family S (bounded_decreasing_digit_profile_add hScaledUpperDigitProfile hScaledProfileOrWitness)).replication_bound E hE
  rw [paired_assembly_eq_box_of_adapted_basis S hDerivedFiniteness hAdmissibleLowerSplitProfile hint hE hF, smul_box_distrib, ← assemble_prime_power_smul S hDerivedFiniteness θ hL, ← assemble_prime_power_smul S hAdmissibleLowerSplitProfile θ hL',
    ← assemble_prime_power_smul S hProfileOrStepWitness t hL]
  exact slope_pairing_le_of_replication_order η _ hT hη hL hReferenceIndependence hFirstCoordinateFactorsThroughTest hSecondBasisCoordFactorsThroughTest (prime_power_digit_replication_family S hScaledUpperDigitProfile) (prime_power_digit_replication_family S hScaledProfileOrWitness) hxR (assemble_mono_of_digit_interval_le S hScaledUpperDigitProfile hScaledProfileOrWitness hle)
    (assemble_mono_of_digit_interval_le S hScaledProfileOrWitness hScaledProfileOrWitness fun _ _ _ => le_rfl) ((prime_power_digit_replication_family S hScaledLowerSplitProfile).replication_bound L' hL') ((prime_power_digit_replication_family S hScaledLowerSplitProfile).eqv.idempotent_fixes_image hL')

/-- The shifted step kernel satisfies a slope pairing bound for an adapted basis at a point outside its nodes. -/
theorem shifted_step_slope_bound_off_nodes (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ}
    (hm : m < n) (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {v : OnePoint (ZMod p)} (statusFlagWeight : v ∉ N)
    {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') (c t : ℝ≥0) {I J : Finset RichIndex} {M : ℕ}
    {Z : DigitSampleSpace → Fin M → ZMod (p ^ n)} (hAuxiliaryInputUniform : IsLocallyUniform Z) (hUniformInputOnReplicatedSupport : (DigitBlock.replicatedSupport J).Is Z)
    (hI : DependsOn (commonRefinement E₁ E₂) (I : Set RichIndex)) (hIJ : Disjoint I J) :
    CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (t • assemblePrimePowerDigitFiltration S n (buildLocalModel n (U.indicator 1)) L) (shiftedNormalizedStepKernel S n N U m E₁ E₂ c Z) ≤
      CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (t • assemblePrimePowerDigitFiltration S n (buildLocalModel n (U.indicator 1)) L) (normalizedStepFourierKernel S n N U m E₁ E₂) := by
  classical
  have hIndexPos : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  set B := DigitBlock.replicatedSupport J with hFirstTermDef
  set x := t • assemblePrimePowerDigitFiltration S n (buildLocalModel n (U.indicator 1)) L with hScalarArgumentDef
  set ξ := normalizedStepFourierKernel S n N U m E₁ E₂ with normalizedKernelDef
  have hF' : shiftedNormalizedStepKernel S n N U m E₁ E₂ c Z = ξ ⊞₂ CompletedFamilyFiltration.constantLift _ (c • DigitBlock.top W B) := by
    rw [shifted_step_kernel_eq_box_lift S hW hU hUI hm hk hE c hAuxiliaryInputUniform hUniformInputOnReplicatedSupport hI hIJ, hUniformInputOnReplicatedSupport.top (W := W)]
  have hUniformFamilyEstimate : ξ = shiftedNormalizedStepKernel S n N U m E₁ E₂ c Z ⊞₂ CompletedFamilyFiltration.constantLift _ (c • DigitBlock.negateInput W B) := by
    have hInducedComparison := DigitBlock.opposite_pairs (W := W) B
    have hAllSublatticeElementsSplit := fun w => step_assembly_flat_of_disjoint_support S hW hU hUI hm hE hI hIJ (J := J) w
    have node_prime_approx : ∀ w, projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ w =
        (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ w ⊞₂ c • DigitBlock.top W B) ⊞₂
          c • DigitBlock.negateInput W B := fun w =>
      ((hInducedComparison.smul c).box_box_opposite_cancel (hInducedComparison.is_split_along_scale_pair (hAllSublatticeElementsSplit w) c)).symm
    have hReferenceFamilyFlatOrBound : ∀ w, ValuedFiltration.IsSplitAlongFiltration (DigitBlock.negateInput W B) (DigitBlock.top W B)
        (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ w ⊞₂ c • DigitBlock.top W B) := fun w =>
      (hInducedComparison.is_split_along_box (hAllSublatticeElementsSplit w) (hInducedComparison.is_split_along_smul hInducedComparison.is_split_along_opposite_left c)).symm
    rw [normalizedKernelDef]
    unfold shiftedNormalizedStepKernel normalizedStepFourierKernel primePointComplexFourierKernel
    rw [← hUniformInputOnReplicatedSupport.top (W := W)]
    conv_lhs => rw [show (fun v => projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂
        (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) = fun v =>
        (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂
          c • DigitBlock.top W B) ⊞₂ (fun _ => c) v • DigitBlock.negateInput W B from funext fun v => node_prime_approx _]
    rw [projective_support_box_common_direction p (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) _ hInducedComparison.symm (fun v _ => hReferenceFamilyFlatOrBound _) (fun _ => c)]
    rw [smul_box_distrib, Finset.sum_const, Finset.card_map, ← CompletedFamilyFiltration.const_filtration_smul, smul_smul, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hIndexPos, one_mul]
  have hfin : ξ.HasFiniteFiltrationDegree := normalized_step_kernel_finite S hW hU hUI hm hk hE
  have hShiftedStepKernelFinite : (shiftedNormalizedStepKernel S n N U m E₁ E₂ c Z).HasFiniteFiltrationDegree := by
    rw [hF']
    exact hfin.box (constant_frobenius_lift_finite _)
  have hD := PolynomialFiltrations.CompletedFamilyFiltration.objective_add_le_box {primePointEmbedding (K := PrimeFieldClosure p) p v} (fun _ => x) hShiftedStepKernelFinite (constant_frobenius_lift_finite (c • DigitBlock.negateInput W B))
  rw [← hUniformFamilyEstimate] at hD
  have hD0 := PolynomialFiltrations.CompletedFamilyFiltration.objective_add_le_box (∅ : Finset (OnePoint (PrimeFieldClosure p))) (fun _ => x) hfin (constant_frobenius_lift_finite (c • DigitBlock.top W B))
  rw [← hF'] at hD0
  rw [CompletedFamilyFiltration.filtration_objective_const] at hD hD0
  unfold CompletedFamilyFiltration.divisorDegree at hD hD0
  simp at hD hD0
  have hLeftSupportConstraint : DependsOn L (I : Set RichIndex) := by
    obtain ⟨g, hg, rfl, rfl, -⟩ := hF
    intro ω ω' h
    have h2 := hI h
    simp only [commonRefinement, Prod.mk.injEq] at h2
    simp [windowLogLinearForm, Fin.sum_univ_two, h2.1, h2.2]
  have hL := (IsProjectiveAdaptedBasis.joint_uniform_of_independent_vectors hE hF).joint_uniform_fst
  have hx := indicator_full_depth_step (n := n) hU
  have hoff : IsGeneratedAwayFiltration W J (assemblePrimePowerDigitFiltration S n (buildLocalModel n (U.indicator 1)) L) :=
    ((prime_power_assembly_stabilizer_fixed S hx hL).fixed_off_of_depends_on hLeftSupportConstraint).complCoordPartition hIJ.symm
  have hon : IsFixedOffCoordinates J (DigitBlock.negateInput W B) := FiniteDigitModels.standard_block_on_iff_supported.1 (DigitBlock.finitely_supported_top (W := W) B).2
  have h0 : conePairing (DigitBlock.negateInput W B) (assemblePrimePowerDigitFiltration S n (buildLocalModel n (U.indicator 1)) L) = 0 :=
    pairing_supported_away_eq_zero (DigitBlock.replication_bound (W := W) B).2 hon hoff
  have hip : conePairing x (c • DigitBlock.negateInput W B) = 0 := by
    rw [hScalarArgumentDef, cone_pairing_smul_right, cone_pairing_smul_left, cone_pairing_comm, h0]
    simp
  linarith



omit [W.IsDense] in
private theorem filtration_action_eq_map_filtration (g : DigitRenamingGroup) (y : W.M.F) :
    g • y = RankedSubspaceSystem.mapFiltration (W.act.hom g) (fun A => W.subspace_action_preserves_rank g Unit A) y := by
  show W.actOnFiltration g y = _
  apply ValuedFiltration.ext
  funext a
  rw [RankedSubspaceSystem.map_filtration_step, FilteredSubspaceSystem.filtration_action_step]

omit [W.IsDense] in
private theorem filtration_action_projective_conv (g : DigitRenamingGroup) (N' : Finset (OnePoint (PrimeFieldClosure p))) (z : OnePoint (PrimeFieldClosure p) → W.M.F)
    (s : OnePoint (PrimeFieldClosure p)) : g • projectiveConv p N' z s = projectiveConv p N' (fun v => g • z v) s := by
  simp only [filtration_action_eq_map_filtration]
  rw [projective_conv_map_hom]

omit [W.IsDense] in
private theorem filtration_action_preserves_box (g : DigitRenamingGroup) (x y : W.M.F) : g • (x ⊞₂ y) = g • x ⊞₂ g • y :=
  W.filtration_action_box g x y

omit [W.IsDense] in
private theorem filtration_action_commutes_with_scaling (g : DigitRenamingGroup) (c : ℝ≥0) (x : W.M.F) : g • (c • x) = c • (g • x) :=
  W.filtration_action_nnreal_smul g c x

omit [W.IsDense] in
/-- At a distinct projective point the designated coordinate and the former basis's first coordinate form an adapted basis. -/
private theorem adapted_basis_of_distinct_point (hn : 1 ≤ n) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : w ≠ v)
    {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') : IsProjectiveAdaptedBasis E₁ E₂ w (projectiveLinearDigit E₁ E₂ w) L := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨g, -, rfl, -, u, hu⟩ := hF
  obtain ⟨ω₁, h₁⟩ := IsLocallyUniform.surjective hE ((1, 0) : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)))
  obtain ⟨ω₂, h₂⟩ := IsLocallyUniform.surjective hE ((0, 1) : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)))
  have a₁ : E₁ ω₁ = 1 := congrArg Prod.fst h₁
  have b₁ : E₂ ω₁ = 0 := congrArg Prod.snd h₁
  have a₂ : E₁ ω₂ = 0 := congrArg Prod.fst h₂
  have b₂ : E₂ ω₂ = 1 := congrArg Prod.snd h₂
  have e₁ := hu ω₁
  have e₂ := hu ω₂
  have hc' : ∀ x : ZMod p, zmodBaseDigit p 0 (x.cast : ZMod (p ^ (n + 1))) = x := fun x => by
    rw [← ZMod.natCast_val, zero_digit_eq_cast_hom, map_natCast, ZMod.natCast_zmod_val]
  have hDerivedBoundOrVanishing : zmodBaseDigit p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by rw [zero_digit_eq_cast_hom, map_one]
  have hDenominatorCondition : zmodBaseDigit p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by rw [zero_digit_eq_cast_hom, map_zero]
  refine ⟨Matrix.of ![projectiveLinearDigit (p := p) (Ω := Fin 2) (fun i => if i = 0 then 1 else 0)
    (fun i => if i = 0 then 0 else 1) w, g 0], ?_, ?_, rfl, 1, fun ω => by simp⟩
  · rw [is_unit_iff_lowest_digit_ne_zero, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [windowLogLinearForm, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, a₁, b₁, a₂, b₂,
      mul_one, mul_zero, add_zero, zero_add] at e₁ e₂
    have hsub : ∀ x y : ZMod (p ^ (n + 1)), zmodBaseDigit p 0 (x - y) = zmodBaseDigit p 0 x - zmodBaseDigit p 0 y := by
      intro x y
      simp only [zero_digit_eq_cast_hom, map_sub]
    rw [hsub, lowest_digit_mul, lowest_digit_mul, e₁, e₂]
    induction w using OnePoint.rec with
    | infty =>
      induction v using OnePoint.rec with
      | infty => exact absurd rfl hvw
      | coe s =>
        simp [projectiveLinearDigit, a₁, b₁, hDerivedBoundOrVanishing, hDenominatorCondition]
    | coe s' =>
      induction v using OnePoint.rec with
      | infty =>
        simp [projectiveLinearDigit, b₁, b₂, hDerivedBoundOrVanishing, hDenominatorCondition, hc']
      | coe s =>
        have hs : s' ≠ s := fun h => hvw (by rw [h])
        simp [projectiveLinearDigit, a₁, b₁, a₂, b₂, hDerivedBoundOrVanishing, hc']
        intro h
        have h' : (u : ZMod p) * (s - s') = 0 := by linear_combination h
        rcases mul_eq_zero.1 h' with h'' | h''
        · exact u.ne_zero h''
        · exact hs (sub_eq_zero.1 h'').symm
  · funext ω
    induction w using OnePoint.rec with
    | infty => simp [windowLogLinearForm, projectiveLinearDigit, Fin.sum_univ_two]
    | coe s' => simp [windowLogLinearForm, projectiveLinearDigit, Fin.sum_univ_two]

/-- A shear fixing the first coordinate and the extra input and translating the second one fixes the box assembly after adjoining a sufficiently large partition term. -/
private theorem box_shift_fixed {b e : ℕ → ℝ → ℝ≥0} (hb : IsBoundedDecreasingDigitProfile n b) (he : IsBoundedDecreasingDigitProfile n e) {ϱ : ℝ≥0} (h0 : ∀ μ ∈ openDigitInterval p, e 0 μ ≤ ϱ)
    {L L' : DigitSampleSpace → ZMod (p ^ n)} (hJ : IsLocallyUniform (commonRefinement L L')) {M : ℕ} {Z : DigitSampleSpace → Fin M → ZMod (p ^ n)}
    (hT : IsLocallyUniform (commonRefinement (commonRefinement E₁ E₂) Z)) (hf : IsDeterminedBy (commonRefinement L L') (commonRefinement E₁ E₂))
    (σ : DigitRenamingGroup) (h1 : renameDigits σ L = L) (h2 : renameDigits σ Z = Z) (κ : (Fin M → ZMod (p ^ n)) → ZMod (p ^ n)) (h3 : renameDigits σ L' = fun ω => L' ω + κ (Z ω)) :
    σ • ((assemblePrimePowerDigitFiltration S n b L ⊞₂ assemblePrimePowerDigitFiltration S n e L') ⊞₂ ϱ • kernelPartitionFiltration W Z) =
      (assemblePrimePowerDigitFiltration S n b L ⊞₂ assemblePrimePowerDigitFiltration S n e L') ⊞₂ ϱ • kernelPartitionFiltration W Z := by
  have hL := hJ.joint_uniform_fst
  have hL' := hJ.snd
  have hZ := hT.snd
  have hInd : Indep Z (commonRefinement L L') := hT.indep_generated_of_disjoint_supports.symm.mono (DigitProbabilityLemmas.determined_by_refl Z) hf
  have hI : Indep L (commonRefinement Z L') := (hInd.box_assoc_on_compatible_points hJ.indep_generated_of_disjoint_supports).2
  have hL'Z : Indep L' Z := hInd.symm.mono (fun _ _ h => congrArg Prod.snd h) (DigitProbabilityLemmas.determined_by_refl Z)
  have hP : IsFixedOverVariable (commonRefinement Z L') (ϱ • kernelPartitionFiltration W Z) := (scaled_partition_fixed_by_uniform_input ϱ hZ).mono (DigitProbabilityLemmas.determined_by_pair_left Z _)
  have hS0 : IsFixedOverVariable (commonRefinement Z L') (assemblePrimePowerDigitFiltration S n e L') := ((prime_power_digit_replication_family S he).eqv.idempotent_fixes_image hL').mono (DigitProbabilityLemmas.determined_by_pair_right _ _)
  have hS : IsFixedOverVariable (commonRefinement Z L') (assemblePrimePowerDigitFiltration S n e fun ω => L' ω + κ (Z ω)) :=
    ((prime_power_digit_replication_family S he).eqv.idempotent_fixes_image (IsLocallyUniform.joint_uniform_add_fiberwise (locally_uniform_pair_iff.2 ⟨hL', hZ, hL'Z⟩) κ).joint_uniform_fst).mono fun ω ω' h => by
      simp only [commonRefinement, Prod.mk.injEq] at h
      simp only [h.1, h.2]
  have hN : IsNonpositiveOnFixedPoints (assemblePrimePowerDigitFiltration S n b L) := (prime_power_digit_replication_family S hb).replication_bound L hL
  have hF : IsFixedOverVariable L (assemblePrimePowerDigitFiltration S n b L) := (prime_power_digit_replication_family S hb).eqv.idempotent_fixes_image hL
  rw [filtration_action_preserves_box, filtration_action_preserves_box, filtration_action_commutes_with_scaling,
    (prime_power_digit_replication_family S hb).eqv σ L hL, h1, (prime_power_digit_replication_family S he).eqv σ L' hL', h3, partitionFiltration_equivariant σ Z hZ, h2,
    ← (box_dist_assoc_of_indep hI hN hF hS hP).2, assemble_box_partition_shift_eq S κ he h0 hL' hL'Z, (box_dist_assoc_of_indep hI hN hF hS0 hP).2]

/-- Disjoint support and a bounded digit band give a slope pairing estimate for the shifted normalized kernel using an adapted coordinate pair. -/
theorem shifted_kernel_slope_lower_bound (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {lo hi : ℝ}
    (hlo : 0 < lo) (hSetContainedInBand : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    {v : OnePoint (ZMod p)} {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') (t θ : ℝ≥0)
    {I J : Finset RichIndex} {M : ℕ} (hM : 1 ≤ M) {Z : DigitSampleSpace → Fin M → ZMod (p ^ n)} (hAuxiliaryInputUniform : IsLocallyUniform Z)
    (hUniformInputOnReplicatedSupport : (DigitBlock.replicatedSupport J).Is Z) (hI : DependsOn (commonRefinement E₁ E₂) (I : Set RichIndex)) (hIJ : Disjoint I J) :
    CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (t • assemblePrimePowerDigitFiltration S n (buildLocalModel n (U.indicator 1)) L ⊞₂
        θ • assemblePrimePowerDigitFiltration S n (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) L') (shiftedNormalizedStepKernel S n N U m E₁ E₂ hi.toNNReal Z) -
      hi.toNNReal * conePairing (kernelPartitionFiltration W L') (θ • assemblePrimePowerDigitFiltration S n (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) L') -
      radialNorm (θ • assemblePrimePowerDigitFiltration S n (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) L') *
        dist (shiftedNormalizedStepKernel S n N U m E₁ E₂ hi.toNNReal Z) (CompletedFamilyFiltration.constantLift _ (hi.toNNReal • kernelPartitionFiltration W Z)) / √(M : ℝ) ≤
      CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (t • assemblePrimePowerDigitFiltration S n (buildLocalModel n (U.indicator 1)) L)
        (shiftedNormalizedStepKernel S n N U m E₁ E₂ hi.toNNReal Z) := by
  classical
  have hn : 1 ≤ n := by omega
  have hF₀ := hF
  have hJointUniform := IsProjectiveAdaptedBasis.joint_uniform_of_independent_vectors hE hF
  have hL := hJointUniform.joint_uniform_fst
  have hL' := hJointUniform.snd
  have hInputContextIndep : Indep (commonRefinement E₁ E₂) Z :=
    indep_of_disjoint_coordinate_support hI (DigitProbabilityLemmas.depends_on_of_realizes_base_block hUniformInputOnReplicatedSupport) hIJ
  have hT : IsLocallyUniform (commonRefinement (commonRefinement E₁ E₂) Z) := locally_uniform_pair_iff.2 ⟨hE, hAuxiliaryInputUniform, hInputContextIndep⟩
  obtain ⟨g, hg, hLimitExtendedDegreeLe, hAdaptedSecondRowFormula, -⟩ := hF₀
  have hgh : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hg
  have upperRightEntry : g 0 0 * g⁻¹ 0 1 + g 0 1 * g⁻¹ 1 1 = 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hgh 0) 1
  have lowerRightOrHouseConstant : g 1 0 * g⁻¹ 0 1 + g 1 1 * g⁻¹ 1 1 = 1 := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hgh 1) 1
  have hJointInputUnionSupport : DependsOn (commonRefinement (commonRefinement E₁ E₂) Z) ((I ∪ J : Finset RichIndex) : Set RichIndex) := by
    have h1 := hI.mono (show ((I : Set RichIndex)) ⊆ ((I ∪ J : Finset RichIndex) : Set RichIndex) by simp)
    have h2 := (DigitProbabilityLemmas.depends_on_of_realizes_base_block hUniformInputOnReplicatedSupport).mono
      (show ((J : Set RichIndex)) ⊆ ((I ∪ J : Finset RichIndex) : Set RichIndex) by simp)
    intro x y hxy
    exact Prod.ext (h1 hxy) (h2 hxy)
  have hex : ∀ j : Fin M, ∃ σ : DigitRenamingGroup, renameDigits σ (commonRefinement (commonRefinement E₁ E₂) Z) =
      commonRefinement (fun ω => commonRefinement E₁ E₂ ω + (g⁻¹ 0 1 * Z ω j, g⁻¹ 1 1 * Z ω j)) Z := by
    intro j
    have hT' := IsLocallyUniform.joint_uniform_add_fiberwise hT fun z => (g⁻¹ 0 1 * z j, g⁻¹ 1 1 * z j)
    have hShiftedInputSupport : DependsOn (commonRefinement (fun ω => commonRefinement E₁ E₂ ω + (g⁻¹ 0 1 * Z ω j, g⁻¹ 1 1 * Z ω j)) Z)
        ((I ∪ J : Finset RichIndex) : Set RichIndex) := by
      intro x y hxy
      have h := hJointInputUnionSupport hxy
      simp only [commonRefinement, Prod.mk.injEq] at h ⊢
      rw [h.1.1, h.1.2, h.2]
      simp
    obtain ⟨σ, -, hσ⟩ := conj hJointInputUnionSupport hShiftedInputSupport (DigitProbabilityLemmas.same_law_of_locally_uniform hT hT')
    exact ⟨σ, hσ⟩
  choose σ hσ using hex
  have hSigmaPreservesFirst : ∀ j, renameDigits (σ j) E₁ = fun ω => E₁ ω + g⁻¹ 0 1 * Z ω j := fun j =>
    funext fun ω => congrArg (fun f => (f ω).1.1) (hσ j)
  have hUpperScaleCondition : ∀ j, renameDigits (σ j) E₂ = fun ω => E₂ ω + g⁻¹ 1 1 * Z ω j := fun j =>
    funext fun ω => congrArg (fun f => (f ω).1.2) (hσ j)
  have hActionFixesShiftInput : ∀ j, renameDigits (σ j) Z = Z := fun j => funext fun ω => congrArg (fun f => (f ω).2) (hσ j)
  have hShiftsFixTestInput : ∀ j, renameDigits (σ j) L = L := by
    intro j
    funext ω
    have e1 := congrFun (hSigmaPreservesFirst j) ω
    have e2 := congrFun (hUpperScaleCondition j) ω
    simp only [renameDigits, Function.comp_apply] at e1 e2 ⊢
    rw [hLimitExtendedDegreeLe]
    simp only [windowLogLinearForm, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, e1, e2]
    linear_combination Z ω j * upperRightEntry
  have hShiftsTranslateCoordinate : ∀ j, renameDigits (σ j) L' = fun ω => L' ω + Z ω j := by
    intro j
    funext ω
    have e1 := congrFun (hSigmaPreservesFirst j) ω
    have e2 := congrFun (hUpperScaleCondition j) ω
    simp only [renameDigits, Function.comp_apply] at e1 e2 ⊢
    rw [hAdaptedSecondRowFormula]
    simp only [windowLogLinearForm, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, e1, e2]
    linear_combination Z ω j * lowerRightOrHouseConstant
  have hActionShiftsOffPointCoordinate : ∀ j w, renameDigits (σ j) (projectiveLinearDigit E₁ E₂ w) = fun ω => projectiveLinearDigit E₁ E₂ w ω +
      projectiveLinearDigit (p := p) (Ω := Unit) (fun _ => g⁻¹ 0 1) (fun _ => g⁻¹ 1 1) w () * Z ω j := by
    intro j w
    funext ω
    have e1 := congrFun (hSigmaPreservesFirst j) ω
    have e2 := congrFun (hUpperScaleCondition j) ω
    simp only [renameDigits, Function.comp_apply] at e1 e2
    induction w using OnePoint.rec with
    | infty => simpa [renameDigits, projectiveLinearDigit] using e2
    | coe s =>
      simp only [renameDigits, Function.comp_apply, projectiveLinearDigit, e1, e2]
      ring
  have hb := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ openDigitInterval p, buildLocalModel m (restrictedIdentityWeight U) i μ ≤ buildLocalModel (m + 1) (restrictedIdentityWeight U) i μ ∧
      buildLocalModel (m + 1) (restrictedIdentityWeight U) (i + 1) μ ≤ buildLocalModel m (restrictedIdentityWeight U) i μ := by
    intro i μ _
    simp only [buildLocalModel]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have hDegreeEstimateAtLevel : ∀ μ, restrictedIdentityWeight U μ ≤ hi.toNNReal := fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [restrictedIdentityWeight, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (hSetContainedInBand hμ).2
    · simp [restrictedIdentityWeight, Set.indicator_of_notMem hμ]
  have he0 : ∀ j, ∀ μ ∈ openDigitInterval p, buildLocalModel j (restrictedIdentityWeight U) 0 μ ≤ hi.toNNReal := fun j μ _ => by
    simp only [buildLocalModel]
    split_ifs
    exacts [hDegreeEstimateAtLevel μ, zero_le]
  have hShiftsFixKernelFibers : ∀ j s', σ j • (shiftedNormalizedStepKernel S n N U m E₁ E₂ hi.toNNReal Z).evaluationFiber s' =
      (shiftedNormalizedStepKernel S n N U m E₁ E₂ hi.toNNReal Z).evaluationFiber s' := by
    intro j s'
    unfold shiftedNormalizedStepKernel primePointComplexFourierKernel
    have node_prime_approx : ∀ w : OnePoint (ZMod p), σ j • (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ w ⊞₂
        hi.toNNReal • kernelPartitionFiltration W Z) = projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ w ⊞₂
        hi.toNNReal • kernelPartitionFiltration W Z := by
      intro w
      by_cases hwv : w = v
      · rw [hwv, paired_assembly_eq_box_of_adapted_basis S hb he hint hE hF]
        exact box_shift_fixed S hb he (he0 m) hJointUniform hT (fun ω ω' h => Prod.ext ((adapted_basis_coords_factor hF).1 ω ω' h) ((adapted_basis_coords_factor hF).2 ω ω' h))
          (σ j) (hShiftsFixTestInput j) (hActionFixesShiftInput j) (fun z => z j) (hShiftsTranslateCoordinate j)
      · have hF' := adapted_basis_of_distinct_point hn hE hwv hF
        rw [paired_assembly_eq_box_of_adapted_basis S hb he hint hE hF', cone_box_comm (assemblePrimePowerDigitFiltration S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) _)]
        exact box_shift_fixed S he hb (he0 (m + 1)) (IsProjectiveAdaptedBasis.joint_uniform_of_independent_vectors hE hF').swap hT
          (fun ω ω' h => Prod.ext ((adapted_basis_coords_factor hF').2 ω ω' h) ((adapted_basis_coords_factor hF').1 ω ω' h)) (σ j) (hShiftsFixTestInput j) (hActionFixesShiftInput j)
          (fun z => projectiveLinearDigit (p := p) (Ω := Unit) (fun _ => g⁻¹ 0 1) (fun _ => g⁻¹ 1 1) w () * z j) (hActionShiftsOffPointCoordinate j w)
    rw [CompletedFamilyFiltration.evaluation_fiber_smul_of_ne_zero, eval_projective_support_eq_section, filtration_action_commutes_with_scaling, filtration_action_projective_conv, projective_conv_congr_nodes p _ _ _ _ fun x _ => node_prime_approx _]
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hpe := lower_split_profile_decreasing_of_bound hW hU hUI hm hε
  have hScaledShiftedProfile := bounded_decreasing_smul_profile hpe θ
  have hx := indicator_full_depth_step (n := n) hU
  have hxt := bounded_decreasing_smul_profile hx t
  have hSecondBasisCoordFactors := (adapted_basis_coords_factor hF).2
  have hApproximationOrFactorWitness := (adapted_basis_coords_factor hF).1
  have hSecondBasisCoordIndepShift : Indep L' Z := hInputContextIndep.mono hSecondBasisCoordFactors (DigitProbabilityLemmas.determined_by_refl Z)
  have hYW : IsLocallyUniform (commonRefinement L' Z) := locally_uniform_pair_iff.2 ⟨hL', hAuxiliaryInputUniform, hSecondBasisCoordIndepShift⟩
  have hShiftIndepAdaptedPair : Indep Z (commonRefinement L L') :=
    hInputContextIndep.symm.mono (DigitProbabilityLemmas.determined_by_refl Z) fun ω ω' h => by
      simp only [commonRefinement, Prod.mk.injEq] at h ⊢
      exact ⟨hApproximationOrFactorWitness ω ω' (by simp [commonRefinement, h.1, h.2]), hSecondBasisCoordFactors ω ω' (by simp [commonRefinement, h.1, h.2])⟩
  have hIndependentInputFamilies : Indep L (commonRefinement L' Z) :=
    ((hShiftIndepAdaptedPair.box_assoc_on_compatible_points hJointUniform.indep_generated_of_disjoint_supports).2).mono (DigitProbabilityLemmas.determined_by_refl L) fun ω ω' h => by
      simp only [commonRefinement, Prod.mk.injEq] at h ⊢
      exact ⟨h.2, h.1⟩
  have key := slope_pairing_shift_comparison (shiftedNormalizedStepKernel S n N U m E₁ E₂ hi.toNNReal Z) (primePointEmbedding (K := PrimeFieldClosure p) p v) hM hYW hIndependentInputFamilies
    ((prime_power_digit_replication_family S hxt).replication_bound L hL) ((prime_power_digit_replication_family S hxt).eqv.idempotent_fixes_image hL) (prime_power_digit_replication_family S hScaledShiftedProfile) hi.toNNReal σ hShiftsFixTestInput hShiftsTranslateCoordinate hShiftsFixKernelFibers
  rw [assemble_prime_power_smul S hx t hL, assemble_prime_power_smul S hpe θ hL'] at key
  exact key



/-- Bounds the off-node slope pairing from below by the digit weight moment times a coefficient accounting for node count and band width. -/
theorem off_node_slope_ge_band_step_bound (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {lo hi : ℝ}
    (hlo : 0 < lo) (hSetContainedInBand : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    {v : OnePoint (ZMod p)} (statusFlagWeight : v ∉ N) {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') {t : ℝ≥0}
    (ht : (t : ℝ) ≤ hi) :
    t * digitWeightMass p (restrictedIdentityWeight U) * (m + 1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) (t • assemblePrimePowerDigitFiltration S n (buildLocalModel n (U.indicator 1)) L) (normalizedStepFourierKernel S n N U m E₁ E₂) := by
  classical
  rcases eq_or_ne t 0 with rfl | hPositiveOrNonneg
  · simp [CompletedFamilyFiltration.completed_filtration_pairing_zero]
  have hTestScalarRealPos : (0 : ℝ) < t := by exact_mod_cast pos_iff_ne_zero.mpr hPositiveOrNonneg
  have hhi : 0 < hi := hTestScalarRealPos.trans_le ht
  set ξ := normalizedStepFourierKernel S n N U m E₁ E₂ with normalizedKernelDef
  set ε : ℝ := (N.card : ℝ)⁻¹ with hApproximationErrorDef
  set ℓ := digitWeightMass p (restrictedIdentityWeight U) with hLogParameterSpec
  set κ := digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) with energyConstantDef
  have hScalarNeZero : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have hε0 : 0 < ε := inv_pos.mpr hScalarNeZero
  have idempotent_sub_one_mem_prime_pow : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hgm : Measurable (restrictedIdentityWeight U) := (measurable_real_toNNReal).indicator hU
  have hWeightPointwiseUpper : ∀ μ, (restrictedIdentityWeight U μ : ℝ) ≤ hi := fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [restrictedIdentityWeight, Set.indicator_of_mem hμ, Real.coe_toNNReal']
      exact max_le (hSetContainedInBand hμ).2 hhi.le
    · simp [restrictedIdentityWeight, Set.indicator_of_notMem hμ, hhi.le]
  have hgb : ∃ B : ℝ≥0, ∀ μ, restrictedIdentityWeight U μ ≤ B := ⟨hi.toNNReal, fun μ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hhi.le]; exact hWeightPointwiseUpper μ⟩
  have hWeightOrCoordinateFormula : IsDigitWeight p (restrictedIdentityWeight U) := by
    have h := (is_small_bias_restrict_of_bounded (p := p) hgm hgb).1
    rwa [restrict_digit_set_weight_eq hUI] at h
  have hLowerEndpointWeightLeWeightSq : ∀ μ, lo * (restrictedIdentityWeight U μ : ℝ) ≤ (restrictedIdentityWeight U μ : ℝ) * restrictedIdentityWeight U μ := fun μ => by
    by_cases hμ : μ ∈ U
    · have h1 : (restrictedIdentityWeight U μ : ℝ) = μ := by
        simp only [restrictedIdentityWeight, Set.indicator_of_mem hμ, Real.coe_toNNReal']
        exact max_eq_left (hlo.le.trans (hSetContainedInBand hμ).1)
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
  have hSplitScaleMulUpperEq : (θ : ℝ) * hi = t := by rw [hRealSplitScaleFormula]; field_simp
  have hParameterAtMostOne : θ ≤ 1 := by
    have h : (θ : ℝ) ≤ 1 := by rw [hRealSplitScaleFormula, div_le_one hhi]; exact ht
    exact_mod_cast h
  have hParameterPositive : (0 : ℝ) ≤ θ := θ.2
  have hAdmissibleLowerSplitProfile := lower_split_profile_decreasing_of_bound hW hU hUI hm idempotent_sub_one_mem_prime_pow (n := n)
  obtain ⟨I, hI⟩ := hE.1
  have hL' := (IsProjectiveAdaptedBasis.joint_uniform_of_independent_vectors hE hF).snd
  have hFunctionEquality := adapted_basis_coords_factor hF
  have hTotalValuationComparison : ShuktaAnalysis.Cone.totalValuation p n (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) = (m + ε) * ℓ := by
    unfold ShuktaAnalysis.Cone.totalValuation
    rw [ShuktaAnalysis.DigitCutoffIdentities.sum_cutoff_profile_eq_mul_add hm _ ℓ (ε * ℓ)]
    · ring
    · intro i
      simp only [lowerSplitDigitProfile]
      split_ifs with h1 h2
      · rw [restrict_digit_set_weight_eq hUI]
      · rw [restrict_scaled_set_weight_eq_self hUI, total_digit_weight_smul_set, hApproximationErrorDef, hLogParameterSpec]
        push_cast
        ring
      · rw [restrict_digit_interval_zero]
        unfold digitWeightMass
        simp
  set y' := θ • assemblePrimePowerDigitFiltration S n (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) L' with scaledLowerAssemblyDef
  set z := t • assemblePrimePowerDigitFiltration S n (buildLocalModel n (U.indicator 1)) L with hConstructedFiltrationDef
  have hAdelicStarBound : (hi.toNNReal : ℝ) * conePairing (kernelPartitionFiltration W L') y' = t * ((m + ε) * ℓ) := by
    rw [scaledLowerAssemblyDef, cone_pairing_smul_right, pairing_partition_eq_total_valuation S hAdmissibleLowerSplitProfile hL', hTotalValuationComparison, hUpperEndpointCoeToNNReal, ← hSplitScaleMulUpperEq]
    ring
  have hNormPreservation := normalized_step_kernel_norm_sq S hW hU hUI hm hk hE
  have key : ∀ M : ℕ, 1 ≤ M → θ * radialNorm ξ ^ 2 - t * ((m + ε) * ℓ) - radialNorm y' * radialNorm ξ / √(M : ℝ) ≤
      CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) z ξ := by
    intro M hM
    obtain ⟨Z, J, hIJ, hAuxiliaryInputUniform, hUniformInputOnReplicatedSupport⟩ := exists_fresh_uniform_block (Fin M → ZMod (p ^ n)) I
    have hShiftInputSupport := DigitProbabilityLemmas.depends_on_of_realizes_base_block hUniformInputOnReplicatedSupport
    have hind : Indep (commonRefinement E₁ E₂) Z := indep_of_disjoint_coordinate_support hI hShiftInputSupport hIJ
    have hT : IsLocallyUniform (commonRefinement (commonRefinement E₁ E₂) Z) := locally_uniform_pair_iff.2 ⟨hE, hAuxiliaryInputUniform, hind⟩
    set shiftedStepKernel := shiftedNormalizedStepKernel S n N U m E₁ E₂ hi.toNNReal Z with shiftedKernelDef
    have heq := shifted_step_kernel_eq_box_lift S hW hU hUI hm hk hE hi.toNNReal hAuxiliaryInputUniform hUniformInputOnReplicatedSupport hI hIJ (N := N)
    have s0 : θ * radialNorm ξ ^ 2 ≤ CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v)
        (θ • projectiveDigitPair S n (upperSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v) shiftedStepKernel := by
      set u := projectiveDigitPair S n (upperSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) (lowerSplitDigitProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v with splitTestAssemblyDef
      set Φ' : OnePoint (PrimeFieldClosure p) → W.M.F := fun w => projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂
        (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) w) with hLineLimitFormula
      have hRatePos : ξ = (N.card : ℝ≥0)⁻¹ • complexPlaceFourierKernel p (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) Φ' := rfl
      have hIndexPos : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
      have h2 : 2 ≤ (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)).card := by rw [Finset.card_map]; omega
      have hs : primePointEmbedding (K := PrimeFieldClosure p) p v ∉ N.map (primePointEmbedding (K := PrimeFieldClosure p) p) := by
        rw [Finset.mem_map' ]; exact statusFlagWeight
      have hSplitScaleNeZero : θ ≠ 0 := div_ne_zero hPositiveOrNonneg (Real.toNNReal_pos.2 hhi).ne'
      have hle : (N.card : ℝ) ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_div]
        exact le_div_self (by positivity) (by positivity) (by exact_mod_cast hParameterAtMostOne)
      have hLossParameterCardBound : ((N.map (primePointEmbedding (K := PrimeFieldClosure p) p)).card : ℝ) - 2 ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
        rw [Finset.card_map]; linarith
      have h0 : (N.card : ℝ≥0) / θ ≠ 0 := div_ne_zero hIndexPos hSplitScaleNeZero
      have hct := div_support_inner_le_off_point_pairing p (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) Φ' h2 hs ((N.card : ℝ≥0) / θ) hLossParameterCardBound h0 shiftedStepKernel
      have hFiberCardOrComparison : projectiveConv p (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) Φ' (primePointEmbedding (K := PrimeFieldClosure p) p v) =
          (N.card : ℝ≥0) • u := real_kernel_step_eq_of_measurable_set S hW hU hUI hm hk hE v
      have e1 : ((N.card : ℝ≥0) / θ)⁻¹ • ((N.card : ℝ≥0) • u) = θ • u := by
        rw [smul_smul, inv_div, div_mul_cancel₀ _ hIndexPos]
      rw [hFiberCardOrComparison, e1] at hct
      refine le_trans ?_ hct
      have hb' := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m + 1) (by omega)
      have hBasisEmbeddingOrPos := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m) (by omega)
      have hpos : 0 ≤ conePairing (normalizedStepFourierKernel S n N U m E₁ E₂) (CompletedFamilyFiltration.constantLift _ (hi.toNNReal • kernelPartitionFiltration W Z)) := by
        rw [cone_pairing_comm]
        have hg := mean_step_pairing_le_kernel_pairing S hW hU hUI hm hk hE (hi.toNNReal • kernelPartitionFiltration W Z)
        refine le_trans ?_ hg
        exact mul_nonneg (inv_pos.mpr hScalarNeZero).le
          (Finset.sum_nonneg fun w _ => partition_pairing_projective_nonneg S hAuxiliaryInputUniform.1 _ hb' hBasisEmbeddingOrPos hE w)
      have hConvolutionClosed := pairing_sum_le_pairing_box (normalizedStepFourierKernel S n N U m E₁ E₂) (normalizedStepFourierKernel S n N U m E₁ E₂)
        (CompletedFamilyFiltration.constantLift _ (hi.toNNReal • kernelPartitionFiltration W Z))
      rw [cone_pairing_self, ← heq] at hConvolutionClosed
      have hUniformPointwiseBound : radialNorm ξ ^ 2 ≤ conePairing ξ shiftedStepKernel := by linarith
      have hip : conePairing (complexPlaceFourierKernel p (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) Φ') shiftedStepKernel = N.card * conePairing ξ shiftedStepKernel := by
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
    have s1 := slope_pairing_le_of_band_scale S hW hU hUI hSetContainedInBand hm hk hE hF hSplitScaleMulUpperEq hT.1
      (fun ω ω' h => hFunctionEquality.1 ω ω' (congrArg Prod.fst h)) (fun ω ω' h => hFunctionEquality.2 ω ω' (congrArg Prod.fst h)) shiftedStepKernel
      fun s' => by
        rw [shiftedKernelDef]
        classical
        have hb := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m + 1) (by omega)
        have he := set_step_profile_of_digit_criteria (n := n) hW hU hUI (j := m) (by omega)
        have hDecompositionRelation : IsDeterminedBy (commonRefinement E₁ E₂) (commonRefinement (commonRefinement E₁ E₂) Z) := fun ω ω' h => congrArg Prod.fst h
        have hTransportedInputIndependent : IsDeterminedBy Z (commonRefinement (commonRefinement E₁ E₂) Z) := fun ω ω' h => congrArg Prod.snd h
        have hl : ∀ w, IsFixedOverVariable (commonRefinement (commonRefinement E₁ E₂) Z)
            (projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ w ⊞₂ hi.toNNReal • kernelPartitionFiltration W Z) := by
          intro w
          have hProjectiveCoordinateRelation := projective_pair_uniform_and_equivalent (p := p) hE w
          have h1 : IsDeterminedBy (projectiveLinearDigit E₁ E₂ w) (commonRefinement (commonRefinement E₁ E₂) Z) := fun ω ω' h =>
            congrArg Prod.fst (hProjectiveCoordinateRelation.2.1 ω ω' (hDecompositionRelation ω ω' h))
          have h2 : IsDeterminedBy (projectiveComplementDigit (p := p) E₁ E₂ w) (commonRefinement (commonRefinement E₁ E₂) Z) := fun ω ω' h =>
            congrArg Prod.snd (hProjectiveCoordinateRelation.2.1 ω ω' (hDecompositionRelation ω ω' h))
          have f1 := ((prime_power_digit_replication_family S hb).eqv.idempotent_fixes_image hProjectiveCoordinateRelation.1.joint_uniform_fst).mono h1
          have f2 := ((prime_power_digit_replication_family S he).eqv.idempotent_fixes_image hProjectiveCoordinateRelation.1.snd).mono h2
          have hPairingAdditivityOrBound : IsFixedOverVariable (commonRefinement (commonRefinement E₁ E₂) Z) (hi.toNNReal • kernelPartitionFiltration W Z) :=
            ((scaled_partition_fixed_by_uniform_input hi.toNNReal hAuxiliaryInputUniform)).mono hTransportedInputIndependent
          unfold projectiveDigitPair indexedStep
          exact (fixed_over_variable_is_closed_cone _).1.box _ ((fixed_over_variable_is_closed_cone _).1.box _ f1 _ f2) _ hPairingAdditivityOrBound
        unfold shiftedNormalizedStepKernel primePointComplexFourierKernel
        rw [CompletedFamilyFiltration.evaluation_fiber_smul_of_ne_zero, eval_projective_support_eq_section]
        exact (fixed_over_variable_is_closed_cone _).1.smul _ _ (Shukta.DigitFiltrationSynthesis.FlatWindowPairing.projective_conv_fixed_by_stabilizer (fun v _ => hl _) s')
    have s2 := shifted_kernel_slope_lower_bound S hW hU hUI hlo hSetContainedInBand hm hk hE hF t θ hM hAuxiliaryInputUniform hUniformInputOnReplicatedSupport hI hIJ
    have hInstantiatedEstimate := shifted_step_slope_bound_off_nodes S hW hU hUI hm hk hE statusFlagWeight hF hi.toNNReal t hAuxiliaryInputUniform hUniformInputOnReplicatedSupport hI hIJ
    have hdist : dist shiftedStepKernel (CompletedFamilyFiltration.constantLift _ (hi.toNNReal • kernelPartitionFiltration W Z)) ≤ radialNorm ξ := by
      rw [shiftedKernelDef, heq]
      have h := MetricCone.dist_box_le_sum_dist ξ (CompletedFamilyFiltration.constantLift _ (hi.toNNReal • kernelPartitionFiltration W Z)) 0 (CompletedFamilyFiltration.constantLift _ (hi.toNNReal • kernelPartitionFiltration W Z))
      rw [box_zero_left, dist_self, add_zero] at h
      exact h.trans (le_of_eq rfl)
    have hsq : (0 : ℝ) < √(M : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hM)
    have hd : radialNorm y' * dist shiftedStepKernel (CompletedFamilyFiltration.constantLift _ (hi.toNNReal • kernelPartitionFiltration W Z)) / √(M : ℝ) ≤ radialNorm y' * radialNorm ξ / √(M : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdist (radial_norm_nonneg _)) hsq.le
    rw [← hAdelicStarBound]
    linarith
  have hA : θ * radialNorm ξ ^ 2 - t * ((m + ε) * ℓ) ≤ CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p v) z ξ := by
    have hGrowthOrNonneg : 0 ≤ radialNorm y' * radialNorm ξ := mul_nonneg (radial_norm_nonneg _) (radial_norm_nonneg _)
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨M, hM⟩ := exists_nat_gt ((radialNorm y' * radialNorm ξ / δ) ^ 2)
    have h := key (M + 1) (by omega)
    have hsq : radialNorm y' * radialNorm ξ / δ < √(((M + 1 : ℕ)) : ℝ) := by
      rw [Real.lt_sqrt (div_nonneg hGrowthOrNonneg hδ.le)]
      push_cast
      linarith
    have hs0 : 0 < √(((M + 1 : ℕ)) : ℝ) := lt_of_le_of_lt (div_nonneg hGrowthOrNonneg hδ.le) hsq
    have hScaledPairingBound : radialNorm y' * radialNorm ξ / √(((M + 1 : ℕ)) : ℝ) ≤ δ := by
      rw [div_le_iff₀ hs0]
      rw [div_lt_iff₀ hδ] at hsq
      linarith
    linarith
  refine le_trans ?_ hA
  have hn2 : radialNorm ξ ^ 2 = (2 * m + 1 - 2 * ε + 2 * ε ^ 2) * κ := hNormPreservation
  rw [hn2]
  have hScaledLowerMomentLe : (t : ℝ) * (lo / hi) * ℓ ≤ θ * κ := by
    have h := mul_le_mul_of_nonneg_left hLowerMomentComparison hParameterPositive
    have e : (θ : ℝ) * (lo * ℓ) = t * (lo / hi) * ℓ := by
      rw [hRealSplitScaleFormula]; field_simp
    linarith
  have hScaledUpperMomentLe : (θ : ℝ) * κ ≤ t * ℓ := by
    have h := mul_le_mul_of_nonneg_left hUpperMomentComparison hParameterPositive
    have e : (θ : ℝ) * (hi * ℓ) = t * ℓ := by
      rw [← hSplitScaleMulUpperEq]; ring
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
    congr 1
    · ring
    · field_simp
  have node_count_mul_scale_le_prime : k * t ≠ 0 := by rw [← hConstructionWitness]; exact hScaleSign.ne'
  rw [h1, mul_max_of_nonneg _ _ hScaleSign.le, mul_zero]
  congr 1
  have hIndexPos : k ≠ 0 := left_ne_zero_of_mul node_count_mul_scale_le_prime
  have hPositiveOrNonneg : t ≠ 0 := ht.ne'
  rw [hConstructionWitness]
  field_simp



private theorem to_nnreal_sub_error_eq {x e y : ℝ} (he : 0 ≤ e) (hx : 1 / 2 ≤ x) (hy : max (x - ShiftedProfileRecurrence.halfPlusError e) 0 = y) :
    (x - 1 / 2).toNNReal - e.toNNReal = y.toNNReal := by
  apply NNReal.eq
  rw [NNReal.coe_sub_def, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ he, ← hy,
    Real.coe_toNNReal _ (le_max_right _ _)]
  unfold ShiftedProfileRecurrence.halfPlusError
  congr 1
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
      simp [upperInterlacedDigitProfile, lowerInterlacedDigitProfile, integerStep, hμ, hi]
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
      · rw [← NNReal.coe_le_coe, c0.2.2.1, c0.2.2.2.1]
        linarith [h1.2.2.1]
      · by_cases hi1 : i + 1 < n
        · have c1 := (coe_shift_digit_profiles_eq_pointwise h hμ (i + 1)).2.2.1 hi1
          rw [← NNReal.coe_le_coe, c1.2.2.1, c0.2.2.2.1]
          linarith [h1.2.2.2]
        · rw [congrFun (hs.1.2.2.2 (i + 1) (not_lt.1 hi1)) μ]
          exact zero_le
    · rw [congrFun (hs.1.2.2.2 i (not_lt.1 hi)) μ, congrFun (hs.2.1.2.2.2 i (not_lt.1 hi)) μ,
        congrFun (hs.1.2.2.2 (i + 1) (by omega)) μ]
      exact ⟨le_rfl, le_rfl⟩
  have hx := midpoint_profiles_sub_error h i μ
  have hx1 := midpoint_profiles_sub_error h (i + 1) μ
  refine ⟨?_, ?_, hu, ?_⟩
  · have c0 := coe_shift_digit_profiles_eq_pointwise h hμ i
    have c1 := coe_shift_digit_profiles_eq_pointwise h hμ (i + 1)
    have hq := ShiftedProfileRecurrence.shift_bounds_interlace H i
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, c0.1, c0.2.1]
      exact hq.2.1
    · rw [← NNReal.coe_le_coe, c1.1, c0.2.1]
      exact hq.2.2.2
  · rw [← hx.1, ← hx.2, ← hx1.1]
    exact ⟨tsub_le_tsub_right hu.1 _, tsub_le_tsub_right hu.2 _⟩
  · have hb := ShiftedProfileRecurrence.forward_shift_average_interlaces H i
    have c0 := coe_shift_averages_eq_pointwise t lam e om i μ
    have c1 := coe_shift_averages_eq_pointwise t lam e om (i + 1) μ
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, c0.1, c0.2]
      exact hb.1
    · rw [← NNReal.coe_le_coe, c1.1, c0.2]
      exact hb.2

/-- The finite-node gap aggregate equals the prescribed scaled profile on each digit interval. -/
theorem finite_node_gap_eq_scaled_profile {p : ℕ} [Fact p.Prime] (hw : HasExplicitDigitIntervalCriteria) (h : HasShiftProfileConditions t lam e S k i₀ n om)
    (N : Finset (OnePoint (ZMod p))) (hN : N.card = k) (m : ℕ) (hm : m < n) {μ : ℝ} (hμ : μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval p) :
    scaledDiagonalScore N (fun _ i μ => t.toNNReal * upperEnvelopeDigitProfile t lam e om n i μ - t.toNNReal * lowerEnvelopeDigitProfile t lam e om n i μ) m μ =
      ShiftProfilePairing.scaledEnvelopeGap t lam e om n m μ := by
  have hμ0 : 0 < μ := by
    rw [hw.1 p] at hμ
    exact lt_trans one_pos hμ.1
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
    rw [NNReal.coe_sub (by gcongr; exact hI.2.1.1), NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ ht.le,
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
    (ht : (((x).val / p ^ n : ℕ) : ZMod p) = (((y).val / p ^ n : ℕ) : ZMod p)) : x = y := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hx : x.val < p ^ n * p := by rw [← pow_succ]; exact ZMod.val_lt x
  have hy : y.val < p ^ n * p := by rw [← pow_succ]; exact ZMod.val_lt y
  rw [ZMod.natCast_eq_natCast_iff'] at hr
  rw [ZMod.natCast_eq_natCast_iff'] at ht
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hx), Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hy)] at ht
  apply ZMod.val_injective
  rw [← Nat.div_add_mod x.val (p ^ n), ← Nat.div_add_mod y.val (p ^ n), ht, hr]

theorem zmod_val_cast_eq_reduction {n : ℕ} (x : ZMod (p ^ (n + 1))) :
    ((x.val : ℕ) : ZMod (p ^ n)) = ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) x := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

/-- Adds a fixed multiple of the second coordinate to the first coordinate of a pair of residues. -/
def zmodShearEquiv (q : ℕ) (c : ZMod q) : ZMod q × ZMod q ≃ ZMod q × ZMod q where
  toFun z := (z.1 + c * z.2, z.2)
  invFun z := (z.1 - c * z.2, z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

theorem joint_uniform_add_left {q : ℕ} [NeZero q] {F₁ F₂ : DigitSampleSpace → ZMod q} (h : IsLocallyUniform (commonRefinement F₁ F₂)) (c : ZMod q) :
    IsLocallyUniform (commonRefinement (fun o => F₁ o + c * F₂ o) F₂) :=
  h.comp (equal_fiber_sizes_of_equiv (zmodShearEquiv q c))


theorem reduce_prime_shear {n : ℕ} (x y : ZMod (p ^ (n + 1))) :
    (((x + (p : ZMod (p ^ (n + 1))) * y).val : ℕ) : ZMod (p ^ n)) =
      ((x.val : ℕ) : ZMod (p ^ n)) + (p : ZMod (p ^ n)) * ((y.val : ℕ) : ZMod (p ^ n)) := by
  rw [zmod_val_cast_eq_reduction, zmod_val_cast_eq_reduction x, zmod_val_cast_eq_reduction y, map_add, map_mul, map_natCast]

/-- Joint uniformity of the lifted variables descends to the unsheared reduction pair together with the highest digit and one label. -/
theorem uniform_reduced_pair_and_top_digit {n : ℕ} {ρ : Type} [Fintype ρ] (v : ZMod (p ^ n))
    {A B : DigitSampleSpace → ZMod (p ^ (n + 1))} {R R' : DigitSampleSpace → ρ} {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)}
    (hu : IsLocallyUniform fun o => (A o, B o, R o, R' o))
    (h₁ : ∀ o, (((A o).val : ℕ) : ZMod (p ^ n)) = firstDigitInput o + v * secondDigitInput o)
    (h₂ : ∀ o, (((B o).val : ℕ) : ZMod (p ^ n)) = secondDigitInput o) :
    IsLocallyUniform fun o => ((firstDigitInput o, secondDigitInput o), (((((A o)).val / p ^ n : ℕ) : ZMod p), R o)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne'⟩
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne'⟩
  have : NeZero p := ⟨hp.ne'⟩
  let red : ZMod (p ^ (n + 1)) → ZMod (p ^ n) := fun x => ((x.val : ℕ) : ZMod (p ^ n))
  let g : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × ρ × ρ →
      ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ)) × (ZMod p × ρ) :=
    fun x => (((red x.1 - v * red x.2.1, red x.2.1), ((((x.1).val / p ^ n : ℕ) : ZMod p), x.2.2.1)),
      ((((x.2.1).val / p ^ n : ℕ) : ZMod p), x.2.2.2))
  have hinj : Function.Injective g := by
    rintro ⟨a, b, r, r'⟩ ⟨a', b', s, s'⟩ h
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨⟨⟨hA, hB⟩, hThresholdCase, hr⟩, hLimitUpperCondition, hr'⟩ := h
    have hA' : red a = red a' := by rw [hB] at hA; exact sub_left_injective hA
    have ha : a = a' := eq_of_reduction_eq_and_top_digit_eq hA' hThresholdCase
    have hb : b = b' := eq_of_reduction_eq_and_top_digit_eq hB hLimitUpperCondition
    rw [ha, hb, hr, hr']
  have hcard : Fintype.card (ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × ρ × ρ) =
      Fintype.card (((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ)) × (ZMod p × ρ)) := by
    simp only [Fintype.card_prod, ZMod.card, pow_succ]
    ring
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨hinj, hcard⟩)
  have hc : IsLocallyUniform fun o => (e (A o, B o, R o, R' o)).1 := (hu.comp (equal_fiber_sizes_of_equiv e)).joint_uniform_fst
  convert hc using 1
  funext o
  simp only [Function.comp_apply, e, Equiv.ofBijective_apply, g, red, h₁, h₂, add_sub_cancel_right]


theorem local_of_factors_through_coordinates {Γ : Type} {L : DigitSampleSpace → Γ} {I : Finset RichIndex} (h : IsDeterminedBy L (restrictDigitCoordinates I)) : Loc L :=
  ⟨I, fun x y hxy => h x y (funext fun n => hxy n (by exact_mod_cast n.2))⟩

theorem near_support_of_dist_le {W : PrimeFiberFilteredSystem p} [W.IsDense] {I₀ : Finset RichIndex} {η δ : ℝ} {u u' : W.M.F}
    (hu : IsDigitSupportApproximation I₀ η u) (h : dist u' u ≤ δ) : IsDigitSupportApproximation I₀ (η + δ) u' := by
  have hc := fixed_over_variable_is_closed_cone (X := W.M.F) (restrictDigitCoordinates I₀)
  have hC := hc.1.is_nonempty_closed_geodesic_convex hc.2
  unfold IsDigitSupportApproximation at *
  calc dist u' (projFixedOverVariable (restrictDigitCoordinates I₀) u') ≤ dist u' (projFixedOverVariable (restrictDigitCoordinates I₀) u) := dist_proj_le_dist_of_mem hC _ (proj_mem_closed_geodesic_convex hC u)
    _ ≤ dist u' u + dist u (projFixedOverVariable (restrictDigitCoordinates I₀) u) := dist_triangle _ _ _
    _ ≤ δ + η := add_le_add h hu
    _ = η + δ := add_comm _ _

theorem near_support_of_partition_dist {W : PrimeFiberFilteredSystem p} [W.IsDense] {I₀ : Finset RichIndex} {Γ Δ : Type} {L : DigitSampleSpace → Γ}
    {Z : DigitSampleSpace → Δ} {δ : ℝ} (hL : IsDeterminedBy L (restrictDigitCoordinates I₀)) (h : dist (kernelPartitionFiltration W L) (kernelPartitionFiltration W Z) ≤ δ) : IsDigitSupportApproximation I₀ δ (kernelPartitionFiltration W Z) := by
  have h0 : IsDigitSupportApproximation I₀ 0 (kernelPartitionFiltration W L) := is_support_approx_zero_of_fixed (IsFixedOverVariable.mono (partitionFiltration_fixed_by_stabilizer (local_of_factors_through_coordinates hL)) hL)
  simpa using near_support_of_dist_le h0 (by rw [dist_comm]; exact h)


section Cone

variable {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D)

theorem bounded_unit_prefix_profile {n : ℕ} : IsBoundedDecreasingDigitProfile n (Cone.buildLocalModel n (1 : ℝ → ℝ≥0)) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold Cone.buildLocalModel; split_ifs
    · exact measurable_one
    · exact measurable_zero
  · unfold Cone.buildLocalModel; split_ifs <;> simp
  · unfold Cone.buildLocalModel; split_ifs <;> first | omega | simp
  · unfold Cone.buildLocalModel; simp [show ¬ m < n by omega]

open ShiftProfilePairing in
theorem raised_profile_eq_add_unit_prefix {n : ℕ} {ω : ℕ → ℝ → ℝ≥0} (hω : IsBoundedDecreasingDigitProfile n ω) :
    augmentedDigitProfile ω n = ω + Cone.buildLocalModel n (1 : ℝ → ℝ≥0) := by
  funext i μ
  simp only [augmentedDigitProfile, Cone.buildLocalModel, Pi.add_apply]
  split_ifs with h
  · simp
  · simp [hω.2.2.2 i (by omega)]

theorem unit_prefix_partition (hW : HasExplicitDigitIntervalCriteria) {m : ℕ} {A : DigitSampleSpace → ZMod (p ^ m)} (hA : IsLocallyUniform A) :
    assemblePrimePowerDigitFiltration S m (Cone.buildLocalModel m 1) A = kernelPartitionFiltration W A := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [Cone.assemble_unit_prefix_eq_partition S hW le_rfl hA]
  congr 1
  funext o
  simp [Function.comp, reducedSubspaceHom]

/-- Boxes of two cone assemblies with a coordinate partition and an independent partition can be regrouped. -/
theorem box_partition_rearrange (hW : HasExplicitDigitIntervalCriteria) {m : ℕ} {Δ : Type} {A B : DigitSampleSpace → ZMod (p ^ m)} {X : DigitSampleSpace → Δ} {a c : ℕ → ℝ → ℝ≥0}
    (ha : IsBoundedDecreasingDigitProfile m a) (hc : IsBoundedDecreasingDigitProfile m c) (hU : IsLocallyUniform (commonRefinement A B)) (hI : Indep X (commonRefinement A B)) :
    ((assemblePrimePowerDigitFiltration S m a A ⊞₂ kernelPartitionFiltration W A) ⊞₂ assemblePrimePowerDigitFiltration S m c B) ⊞₂ kernelPartitionFiltration W X =
      (assemblePrimePowerDigitFiltration S m a A ⊞₂ assemblePrimePowerDigitFiltration S m c B) ⊞₂ (kernelPartitionFiltration W A ⊞₂ kernelPartitionFiltration W X) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hP := unit_prefix_partition S hW hU.joint_uniform_fst
  obtain ⟨ℒ, hℒ, hmem, hfix, -⟩ := S.exists_flat_cone_orthogonal_digit_parts (IsLocallyUniform.uniform_fin_two_tuple_of_pair hU)
  have hu : assemblePrimePowerDigitFiltration S m a A ∈ ℒ := hmem 0 _ (Cone.prime_power_assembly_mem_cone S ha)
  have hw : assemblePrimePowerDigitFiltration S m c B ∈ ℒ := hmem 1 _ (Cone.prime_power_assembly_mem_cone S hc)
  have hf : kernelPartitionFiltration W A ∈ ℒ := hP ▸ hmem 0 _ (Cone.prime_power_assembly_mem_cone S bounded_unit_prefix_profile)
  have hfx : ∀ x ∈ ℒ, IsFixedOverVariable (commonRefinement A B) x := fun x hx => (hfix x hx).2.mono fun o o' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    funext α
    fin_cases α
    · simpa using h1
    · simpa using h2
  have key := (box_dist_assoc_of_indep (W := W) hI (partitionFiltration_replication_bound hI.1) (partitionFiltration_fixed_by_stabilizer hI.1) (hfx _ hf) (hfx _ (hℒ.box _ hu _ hw))).2
  set u := assemblePrimePowerDigitFiltration S m a A
  set w := assemblePrimePowerDigitFiltration S m c B
  calc ((u ⊞₂ kernelPartitionFiltration W A) ⊞₂ w) ⊞₂ kernelPartitionFiltration W X = (kernelPartitionFiltration W A ⊞₂ (u ⊞₂ w)) ⊞₂ kernelPartitionFiltration W X := by
        rw [cone_box_comm u (kernelPartitionFiltration W A), hℒ.box_assoc_on_compatible_points hf hu hw]
    _ = kernelPartitionFiltration W X ⊞₂ (kernelPartitionFiltration W A ⊞₂ (u ⊞₂ w)) := cone_box_comm _ _
    _ = (kernelPartitionFiltration W X ⊞₂ kernelPartitionFiltration W A) ⊞₂ (u ⊞₂ w) := key
    _ = (u ⊞₂ w) ⊞₂ (kernelPartitionFiltration W A ⊞₂ kernelPartitionFiltration W X) := by rw [cone_box_comm (kernelPartitionFiltration W X) (kernelPartitionFiltration W A), cone_box_comm]

open ShiftProfilePairing in
/-- A lifted coordinate partition splits into a unit prefix contribution and a partition using the highest digit and auxiliary label. -/
theorem box_eq_add_unit_prefix_of_top_digit (hW : HasExplicitDigitIntervalCriteria) {n : ℕ} {ρ' : Type} {A : DigitSampleSpace → ZMod (p ^ (n + 1))} {extraLabel : DigitSampleSpace → ρ'}
    {hDualLimitIdentity F₂ : DigitSampleSpace → ZMod (p ^ n)} {ω c : ℕ → ℝ → ℝ≥0} (hω : IsBoundedDecreasingDigitProfile n ω) (hc : IsBoundedDecreasingDigitProfile n c)
    (hReductionComparison : ∀ o, (((A o).val : ℕ) : ZMod (p ^ n)) = hDualLimitIdentity o) (hU : IsLocallyUniform (commonRefinement hDualLimitIdentity F₂))
    (hI : Indep (fun o => (((((A o)).val / p ^ n : ℕ) : ZMod p), extraLabel o)) (commonRefinement hDualLimitIdentity F₂)) :
    (assemblePrimePowerDigitFiltration S n ω hDualLimitIdentity ⊞₂ assemblePrimePowerDigitFiltration S n c F₂) ⊞₂ kernelPartitionFiltration W (commonRefinement A extraLabel) =
      (assemblePrimePowerDigitFiltration S n (augmentedDigitProfile ω n) hDualLimitIdentity ⊞₂ assemblePrimePowerDigitFiltration S n c F₂) ⊞₂ kernelPartitionFiltration W (fun o => (((((A o)).val / p ^ n : ℕ) : ZMod p), extraLabel o)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set Z : DigitSampleSpace → ZMod p × ρ' := fun o => (((((A o)).val / p ^ n : ℕ) : ZMod p), extraLabel o) with integerNodeProjectiveConv
  have hL : IsLocallyUniform hDualLimitIdentity := hU.joint_uniform_fst
  have hFullFiltrationConvolution : assemblePrimePowerDigitFiltration S n (Cone.buildLocalModel n 1) hDualLimitIdentity = kernelPartitionFiltration W hDualLimitIdentity := unit_prefix_partition S hW hL
  have hAuxiliaryPartitionLaw : Indep hDualLimitIdentity Z :=
    hI.symm.mono (fun o o' h => congrArg Prod.fst h) (fun _ _ h => h)
  have hA : kernelPartitionFiltration W (commonRefinement A extraLabel) = kernelPartitionFiltration W hDualLimitIdentity ⊞₂ kernelPartitionFiltration W Z := by
    have h1 : kernelPartitionFiltration W (commonRefinement A extraLabel) = kernelPartitionFiltration W (commonRefinement hDualLimitIdentity Z) := by
      apply partitionFiltration_eq_of_mutual_factor
      · intro o o' h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨h3, h4⟩ := Prod.mk.inj h2
        have hRecoveredEquality : A o = A o' := eq_of_reduction_eq_and_top_digit_eq ((hReductionComparison o).trans (h1.trans (hReductionComparison o').symm)) h3
        show (A o, extraLabel o) = (A o', extraLabel o')
        rw [hRecoveredEquality, h4]
      · intro o o' h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        show (hDualLimitIdentity o, (((((A o)).val / p ^ n : ℕ) : ZMod p), extraLabel o)) = (hDualLimitIdentity o', (((((A o')).val / p ^ n : ℕ) : ZMod p), extraLabel o'))
        rw [← hReductionComparison o, ← hReductionComparison o', h1, h2]
    rw [h1, (partition_joint_eq_box_of_indep hAuxiliaryPartitionLaw).1]
  have hB : assemblePrimePowerDigitFiltration S n (augmentedDigitProfile ω n) hDualLimitIdentity = assemblePrimePowerDigitFiltration S n ω hDualLimitIdentity ⊞₂ kernelPartitionFiltration W hDualLimitIdentity := by
    rw [raised_profile_eq_add_unit_prefix hω, Cone.assemble_prime_power_add S hω bounded_unit_prefix_profile hL, hFullFiltrationConvolution]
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
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hA : IsLocallyUniform A := hU.joint_uniform_fst
  have hB : IsLocallyUniform B := hU.swap.joint_uniform_fst
  have ha₀' := Cone.DigitAssemblyMidpoints.bounded_decreasing_profile_mono_depth ha₀ n.le_succ
  have hc' := Cone.DigitAssemblyMidpoints.bounded_decreasing_profile_mono_depth hc n.le_succ
  have hFullFiltrationConvolution : assemblePrimePowerDigitFiltration S (n + 1) (Cone.buildLocalModel (n + 1) 1) A = kernelPartitionFiltration W A := unit_prefix_partition S hW hA
  have hPa : assemblePrimePowerDigitFiltration S (n + 1) a A = assemblePrimePowerDigitFiltration S (n + 1) a₀ A ⊞₂ kernelPartitionFiltration W A := by
    rw [Cone.assemble_digit_filtration_congr_on S hIndexedComparison, Cone.assemble_prime_power_add S ha₀' bounded_unit_prefix_profile hA, hFullFiltrationConvolution]
  have hLeftScaleBound : assemblePrimePowerDigitFiltration S (n + 1) a₀ A = assemblePrimePowerDigitFiltration S n a₀ hDualLimitIdentity := by
    rw [(Cone.assemble_prime_power_eq_reduction S ha₀ (Nat.le_succ n) hA).2]
    congr 1
    funext o
    simp [Function.comp, reducedSubspaceHom, hFirstLiftReduces]
  have hProductNonneg : assemblePrimePowerDigitFiltration S (n + 1) c B = assemblePrimePowerDigitFiltration S n c F₂ := by
    rw [(Cone.assemble_prime_power_eq_reduction S hc (Nat.le_succ n) hB).2]
    congr 1
    funext o
    simp [Function.comp, reducedSubspaceHom, hSecondLiftReduces]
  have hCutoffOrIndependence : Indep A extraLabel := hI.symm.mono (fun _ _ h => congrArg Prod.fst h) (fun _ _ h => h)
  have hF : kernelPartitionFiltration W (commonRefinement A extraLabel) = kernelPartitionFiltration W A ⊞₂ kernelPartitionFiltration W extraLabel := (partition_joint_eq_box_of_indep hCutoffOrIndependence).1
  rw [hPa, ← hLeftScaleBound, ← hProductNonneg, hF]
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

theorem bounded_profile_succ_length {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) : IsBoundedDecreasingDigitProfile (n + 1) a :=
  bounded_decreasing_profile_mono_depth ha n.le_succ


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

/-- Extracts the highest base-prime digit from a residue modulo the next prime power. -/
def primePowerTopDigit (p n : ℕ) (x : ZMod (p ^ (n + 1))) : ZMod p := ((x.val / p ^ n : ℕ) : ZMod p)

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

/-- The reduced coordinate pair is jointly uniform with each endpoint's highest digit and auxiliary label. -/
theorem uniform_pair_with_endpoint_top_labels : IsLocallyUniform (fun o => ((firstDigitInput o, secondDigitInput o), M.topDigitLabel o)) ∧ IsLocallyUniform (fun o => ((firstDigitInput o, secondDigitInput o), M.shearedTopDigitLabel o)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨uniform_reduced_pair_and_top_digit (v : ZMod (p ^ n)) M.unitIntervalMeasure M.triple_residue_compat M.triple_support_relation, ?_⟩
  let sh : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × M.ρ × M.ρ ≃ ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × M.ρ × M.ρ :=
    { toFun := fun x => (x.1 + (p : ZMod (p ^ (n + 1))) * x.2.1, x.2.1, x.2.2.2, x.2.2.1)
      invFun := fun x => (x.1 - (p : ZMod (p ^ (n + 1))) * x.2.1, x.2.1, x.2.2.2, x.2.2.1)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have hu := M.unitIntervalMeasure.comp (equal_fiber_sizes_of_equiv sh)
  refine uniform_reduced_pair_and_top_digit ((v : ZMod (p ^ n)) + (p : ZMod (p ^ n))) (A := fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o)
    (B := M.E₂) (R := M.R') (R' := M.R) hu (fun o => ?_) M.triple_support_relation
  rw [reduce_prime_shear, M.triple_residue_compat, M.triple_support_relation]
  ring

variable [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D)

open ShiftDigitProfiles ShiftProfilePairing in
theorem endpoint_boxes_split_top_digit₂ (hW : HasExplicitDigitIntervalCriteria) {ω c : ℕ → ℝ → ℝ≥0} (hω : IsBoundedDecreasingDigitProfile n ω) (hc : IsBoundedDecreasingDigitProfile n c) (hDualEntire : IsLocallyUniform (commonRefinement firstDigitInput secondDigitInput)) :
    (assemblePrimePowerDigitFiltration S n ω (fun o => firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration S n c secondDigitInput) ⊞₂ kernelPartitionFiltration W (commonRefinement M.E₁ M.R) =
        (assemblePrimePowerDigitFiltration S n (augmentedDigitProfile ω n) (fun o => firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration S n c secondDigitInput) ⊞₂
          kernelPartitionFiltration W M.topDigitLabel ∧
      (assemblePrimePowerDigitFiltration S n ω (fun o => firstDigitInput o + ((v + p : ℤ) : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration S n c secondDigitInput) ⊞₂
          kernelPartitionFiltration W (commonRefinement (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.R') =
        (assemblePrimePowerDigitFiltration S n (augmentedDigitProfile ω n) (fun o => firstDigitInput o + ((v + p : ℤ) : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration S n c secondDigitInput) ⊞₂
          kernelPartitionFiltration W M.shearedTopDigitLabel := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨h1, h2⟩ := M.uniform_pair_with_endpoint_top_labels
  refine ⟨box_eq_add_unit_prefix_of_top_digit S hW hω hc M.triple_residue_compat (joint_uniform_add_left hDualEntire _)
      (h1.indep_generated_of_disjoint_supports.symm.mono (fun _ _ h => h) fun o o' h => by
        simp only [commonRefinement, Prod.mk.injEq] at h ⊢
        exact ⟨by rw [h.1, h.2], h.2⟩),
    box_eq_add_unit_prefix_of_top_digit S hW hω hc (fun o => ?_) (joint_uniform_add_left hDualEntire _)
      (h2.indep_generated_of_disjoint_supports.symm.mono (fun _ _ h => h) fun o o' h => by
        simp only [commonRefinement, Prod.mk.injEq] at h ⊢
        exact ⟨by rw [h.1, h.2], h.2⟩)⟩
  rw [reduce_prime_shear, M.triple_residue_compat, M.triple_support_relation]
  push_cast
  ring

open ShiftDigitProfiles ShiftProfilePairing in
/-- Both endpoint boxes split into reduced boxes with a raised first profile and partitions carrying the highest digit. -/
theorem endpoint_boxes_split_top_digit (hW : HasExplicitDigitIntervalCriteria) {ω : ℕ → ℝ → ℝ≥0} (hω : IsBoundedDecreasingDigitProfile n ω) (hDualEntire : IsLocallyUniform (commonRefinement firstDigitInput secondDigitInput)) :
    (assemblePrimePowerDigitFiltration S n ω (fun o => firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration S n ω secondDigitInput) ⊞₂ kernelPartitionFiltration W (commonRefinement M.E₁ M.R) =
        (assemblePrimePowerDigitFiltration S n (augmentedDigitProfile ω n) (fun o => firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration S n ω secondDigitInput) ⊞₂
          kernelPartitionFiltration W M.topDigitLabel ∧
      (assemblePrimePowerDigitFiltration S n ω (fun o => firstDigitInput o + ((v + p : ℤ) : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration S n ω secondDigitInput) ⊞₂
          kernelPartitionFiltration W (commonRefinement (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.R') =
        (assemblePrimePowerDigitFiltration S n (augmentedDigitProfile ω n) (fun o => firstDigitInput o + ((v + p : ℤ) : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration S n ω secondDigitInput) ⊞₂
          kernelPartitionFiltration W M.shearedTopDigitLabel :=
  M.endpoint_boxes_split_top_digit₂ S hW hω hω hDualEntire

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
    IsBoundedDecreasingDigitProfile n (fun i μ => if i < n then upperRawDigitProfile t lam e om n i μ - 1 else 0) ∧
      (∀ i < n, ∀ μ ∈ openDigitInterval p, 1 ≤ upperRawDigitProfile t lam e om n i μ) ∧
      M.copyOnSubsetTensor S t lam e om = (assemblePrimePowerDigitFiltration S n (fun i μ => if i < n then upperRawDigitProfile t lam e om n i μ - 1 else 0)
        (fun o => firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration S n (lowerRawDigitProfile t lam e om n) secondDigitInput) ⊞₂
          kernelPartitionFiltration W (commonRefinement M.E₁ M.R) ∧
      M.shearedEndpointFiltration S t lam e om = (assemblePrimePowerDigitFiltration S n (fun i μ => if i < n then upperRawDigitProfile t lam e om n i μ - 1 else 0)
        (fun o => firstDigitInput o + ((v + p : ℤ) : ZMod (p ^ n)) * secondDigitInput o) ⊞₂ assemblePrimePowerDigitFiltration S n (lowerRawDigitProfile t lam e om n) secondDigitInput) ⊞₂
          kernelPartitionFiltration W (commonRefinement (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.R') := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hi₀ : i₀ ≤ n := by have := ShiftedProfileRecurrence.cutoff_add_three_le_depth (pointwise_shift_conditions_of_profile h one_pos); omega
  obtain ⟨-, -, hc, haS⟩ := interlaced_digit_profiles_bounded h
  have hFC : ∀ i < n, ∀ μ ∈ openDigitInterval p, 1 ≤ upperRawDigitProfile t lam e om n i μ := fun i hi μ hμ => by
    have hμ0 := DigitProfileIntegration.projective_grid_center_pos hW hμ
    rw [← NNReal.coe_le_coe, NNReal.coe_one, (coe_shift_digit_profiles_eq_pointwise h hμ0 i).2.2.2 hi.le]
    have h0 : (0 : ℝ) ≤ realProfileSlice om μ i := (om i μ).coe_nonneg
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
    · simp only [hi, show i < n + 1 by omega, ↓reduceIte, Pi.one_apply]
      rw [tsub_add_cancel_of_le (hFC i hi μ hμ)]
    · subst hi
      simp only [lt_irrefl, Nat.lt_succ_self, ↓reduceIte, zero_add, Pi.one_apply]
      apply NNReal.eq
      rw [(coe_shift_digit_profiles_eq_pointwise h hμ0 i).2.2.2 le_rfl, NNReal.coe_one]
      have hz : realProfileSlice om μ i = 0 := by simp [realProfileSlice, h.prefixAggregate.2.2.2 i hi₀]
      have hq : ShiftedProfileRecurrence.q e (shortScaleRatio t μ) (longScaleRatio lam μ) (realProfileSlice om μ) i i = 0 := by
        unfold ShiftedProfileRecurrence.q ShiftedProfileRecurrence.localScaleFactor
        rw [Finset.Ioo_self, Finset.sum_empty, (ShiftedProfileRecurrence.shift_budget_antitone_and_zero_tail hy).2 i (by omega)]
        split_ifs <;> simp [hy.scale_ratio_pos.le]
      unfold ShiftedProfileRecurrence.a'
      rw [hq, hz]
      norm_num
    · simp [show ¬ i < n by omega, show ¬ i < n + 1 by omega, haS.2.2.2 i (by omega)]
  have hU0 : IsLocallyUniform (commonRefinement (commonRefinement M.E₁ M.E₂) (commonRefinement M.R M.R')) :=
    M.unitIntervalMeasure.comp (equal_fiber_sizes_of_equiv (Equiv.prodAssoc _ _ _).symm)
  have hI0 : Indep (commonRefinement M.E₁ M.E₂) (commonRefinement M.R M.R') := hU0.indep_generated_of_disjoint_supports
  have hR' : Indep M.R' (commonRefinement M.E₁ M.E₂) := (hI0.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)).symm
  refine ⟨bounded_profile_truncate_sub_one haS, hFC,
    box_lifts_eq_prefix_box_with_partition S hW (bounded_profile_truncate_sub_one haS) hc hIC M.triple_residue_compat M.triple_support_relation hU0.joint_uniform_fst
      (hI0.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)).symm,
    box_lifts_eq_prefix_box_with_partition S hW (bounded_profile_truncate_sub_one haS) hc hIC (fun o => ?_) M.triple_support_relation (joint_uniform_add_left hU0.joint_uniform_fst _)
      (hR'.mono (fun _ _ h => h) fun o o' h => by
        simp only [commonRefinement, Prod.mk.injEq] at h ⊢
        exact ⟨by rw [h.1, h.2], h.2⟩)⟩
  rw [reduce_prime_shear, M.triple_residue_compat, M.triple_support_relation]
  push_cast
  ring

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
  have hAdd := projective_digit_pair_add S (bounded_profile_succ_length hx) hFull
    (bounded_profile_succ_length hy) hHalf hPair.swap .infty
  unfold projectiveDigitPair indexedStep projectiveLinearDigit projectiveComplementDigit at hAdd
  -- Separate the labels before splitting off the two half prefixes.
  simp only [cone_box_comm _ (kernelPartitionFiltration W _)]
  rw [mid_eq_half_smul_box,
    (box_product_identities_of_indep hInd _ _ _ (.mono _ _) (.mono _ _) _
      ((product_filtration_fixed_by_pair _ _ (joint_uniform_add_left hPair p)).mono _)).2.2,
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
    have := cutoff_add_three_le_depth $ pointwise_shift_conditions_of_profile h one_pos
    have hd := dvd_pow_self p (show n ≠ 0 by omega)
    refine' ⟨!![1, v; 0, 1], _, _, _, 1, _⟩
    all_goals
      simp [funext_iff, reducedSubspaceHom, triple_residue_compat, triple_support_relation,
        windowLogLinearForm, Fin.sum_univ_two, zmodBaseDigit, projectiveLinearDigit, hd,
        ZMod.cast_cast_zmod_of_le (Nat.le_of_dvd (NeZero.pos _) hd)]
  apply congrArg
  apply partitionFiltration_eq_of_mutual_factor
  -- Discharge the independence and fixed-point conditions from the rewrites.
  any_goals rw [← (partition_joint_eq_box_of_indep hRR).1]
  any_goals apply partitionFiltration_fixed_by_stabilizer
  any_goals apply_rules [partitionFiltration_replication_bound, hLabels.1,
    scaled_partition_fixed_by_uniform_input, product_filtration_fixed_by_pair,
    IsEquivariantReplicationFamily.eqv, prime_power_digit_replication_family, bounded_profile_succ_length]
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
  have hη : 0 ≤ η := le_trans dist_nonneg M.tendsto_of_approximation
  have hi₀ : i₀ ≤ n := by have := ShiftedProfileRecurrence.cutoff_add_three_le_depth (pointwise_shift_conditions_of_profile h one_pos); omega
  have hst := Cone.DigitAssemblyMidpoints.bounded_decreasing_profile_mono_depth h.prefixAggregate hi₀
  have hb : ∀ i μ, (om i μ : ℝ) ≤ ϱ := fun i μ => (h.profile_height_le_scale i μ).trans (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  obtain ⟨-, -, hWitnessProperty, -⟩ := interlaced_digit_profiles_bounded h
  have hLiftNonneg : 0 ≤ ϱ := (om 0 0).coe_nonneg.trans (hb 0 0)
  have hb₀ : ∀ i μ, ((if i < n then upperRawDigitProfile t lam e om n i μ - 1 else 0 : ℝ≥0) : ℝ) ≤ ϱ := by
    intro i μ
    split_ifs with hi
    · by_cases hμ : 0 < μ
      · have hy := pointwise_shift_conditions_of_profile h hμ
        have hca := coe_shift_digit_profiles_eq_pointwise h hμ i
        have hq := ShiftedProfileRecurrence.shift_bounds_interlace hy i
        rw [NNReal.coe_sub_def, hca.2.2.2 hi.le, NNReal.coe_one]
        refine max_le ?_ hLiftNonneg
        unfold ShiftedProfileRecurrence.a'
        have := h.profile_height_le_scale i μ
        have : realProfileSlice om μ i = (om i μ : ℝ) := rfl
        linarith
      · simp [ShiftDigitProfiles.upperRawDigitProfile, ShiftDigitProfiles.integerStep, hμ, hLiftNonneg]
    · simpa using hLiftNonneg
  have hbc : ∀ i μ, (lowerRawDigitProfile t lam e om n i μ : ℝ) ≤ ϱ := by
    intro i μ
    by_cases hi : i < n
    · by_cases hμ : 0 < μ
      · have hy := pointwise_shift_conditions_of_profile h hμ
        have hca := coe_shift_digit_profiles_eq_pointwise h hμ i
        have hq := ShiftedProfileRecurrence.shift_bounds_interlace hy i
        rw [(hca.2.2.1 hi).2.2.2.2]
        unfold ShiftedProfileRecurrence.c'
        have := h.profile_height_le_scale i μ
        have : realProfileSlice om μ i = (om i μ : ℝ) := rfl
        linarith
      · simp [ShiftDigitProfiles.lowerRawDigitProfile, ShiftDigitProfiles.integerStep, hμ, hLiftNonneg]
    · rw [hWitnessProperty.2.2.2 i (not_lt.1 hi)]
      simpa using hLiftNonneg
  refine ⟨(((hH om om hst hst hb hb v).box (near_support_of_partition_dist M.first_label_factors_through_support M.tendsto_of_approximation)).mono (by linarith)),
    (((hH om om hst hst hb hb (v + p)).box (near_support_of_partition_dist M.second_label_factors_through_support M.opposite_approx_dist_le)).mono (by linarith)), ?_, ?_⟩
  · rw [h1]
    exact ((hH _ _ ha₀ hWitnessProperty hb₀ hbc v).box (near_support_of_partition_dist M.first_label_factors_through_support M.tendsto_of_approximation)).mono (by linarith)
  · rw [h2]
    exact ((hH _ _ ha₀ hWitnessProperty hb₀ hbc (v + p)).box (near_support_of_partition_dist M.second_label_factors_through_support M.opposite_approx_dist_le)).mono (by linarith)

end PrimePowerShearEdge



end ShuktaAnalysis
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone ShuktaAnalysis.ShiftDigitProfiles ShuktaAnalysis.ShiftProfilePairing PrimePowerMidpoints

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (exteriorLabel : FiltrationMatrixInput D)

namespace PrimePowerShearEdge

variable {n : ℕ} {v : ℤ} {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)} {I₀ : Finset RichIndex} {L L' : DigitSampleSpace → ℤ} {η : ℝ}

/-- Identifies a residue modulo the next prime power with its reduction and highest digit. -/
def primePowerSuccDigitEquiv (p n : ℕ) [Fact p.Prime] : ZMod (p ^ (n + 1)) ≃ ZMod (p ^ n) × ZMod p :=
  Equiv.ofBijective (fun x => (((x.val : ℕ) : ZMod (p ^ n)), primePowerTopDigit p n x))
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y h => eq_of_reduction_eq_and_top_digit_eq (Prod.mk.inj h).1 (Prod.mk.inj h).2, by
        simp [ZMod.card, pow_succ]⟩)

omit [W.IsDense] in
/-- The first reduction is uniform and independent of the second reduction, highest digit, and auxiliary labels. -/
private theorem edge_first_reduction_uniform_indep (shearEdge : PrimePowerShearEdge W n v firstDigitInput secondDigitInput I₀ L L' η) :
    IsLocallyUniform (fun o => (((shearEdge.E₁ o).val : ℕ) : ZMod (p ^ n))) ∧
      Indep (fun o => (((shearEdge.E₁ o).val : ℕ) : ZMod (p ^ n)))
        (fun o => (secondDigitInput o, primePowerTopDigit p n (shearEdge.E₁ o), shearEdge.R o, shearEdge.R' o)) := by
  have hU : IsLocallyUniform (commonRefinement shearEdge.E₁ fun o => (shearEdge.E₂ o, shearEdge.R o, shearEdge.R' o)) := shearEdge.unitIntervalMeasure
  obtain ⟨hRealTermsNonneg, -, hind⟩ := locally_uniform_pair_iff.1 hU
  have hSlopeFamilyProperties : IsLocallyUniform (commonRefinement (fun o => (((shearEdge.E₁ o).val : ℕ) : ZMod (p ^ n))) fun o => primePowerTopDigit p n (shearEdge.E₁ o)) :=
    DigitProbabilityLemmas.locally_uniform_comp_equiv hRealTermsNonneg (primePowerSuccDigitEquiv p n)
  obtain ⟨hSelectedMembership, -, hOtherIndexRelation⟩ := locally_uniform_pair_iff.1 hSlopeFamilyProperties
  have hY : Indep (fun o => (shearEdge.E₂ o, shearEdge.R o, shearEdge.R' o))
      (commonRefinement (fun o => (((shearEdge.E₁ o).val : ℕ) : ZMod (p ^ n))) fun o => primePowerTopDigit p n (shearEdge.E₁ o)) :=
    hind.symm.mono (DigitProbabilityLemmas.determined_by_refl _) fun ω ω' h => by simp [commonRefinement, h]
  have h3 := (Indep.box_assoc_on_compatible_points hY hOtherIndexRelation).2
  refine ⟨hSelectedMembership, h3.mono (DigitProbabilityLemmas.determined_by_refl _) fun ω ω' h => ?_⟩
  simp only [commonRefinement, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  simp only [Prod.mk.injEq, h2, h3, h4, and_true]
  rw [← shearEdge.triple_support_relation ω, ← shearEdge.triple_support_relation ω', h1]

private theorem edge_sheared_pairing_eq_valuation (shearEdge : PrimePowerShearEdge W n v firstDigitInput secondDigitInput I₀ L L' η) {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a)
    (c : ZMod (p ^ n)) :
    conePairing (kernelPartitionFiltration W fun o => (shearEdge.E₁ o, secondDigitInput o, shearEdge.R o, shearEdge.R' o)) (assemblePrimePowerDigitFiltration exteriorLabel n a fun o => firstDigitInput o + c * secondDigitInput o) =
      totalValuation p n a := by
  obtain ⟨hSelectedMembership, hI⟩ := edge_first_reduction_uniform_indep shearEdge
  set Z := fun o => (secondDigitInput o, primePowerTopDigit p n (shearEdge.E₁ o), shearEdge.R o, shearEdge.R' o) with integerNodeProjectiveConv
  have hSubgradBound := Indep.shearTransform hSelectedMembership hI fun z => Equiv.addRight ((c - v) * z.1)
  have hL : (fun ω => (Equiv.addRight ((c - v) * (Z ω).1)) (((shearEdge.E₁ ω).val : ℕ) : ZMod (p ^ n))) =
      fun o => firstDigitInput o + c * secondDigitInput o := by
    funext ω
    simp only [Equiv.coe_addRight, integerNodeProjectiveConv, shearEdge.triple_residue_compat ω]
    ring
  rw [hL] at hSubgradBound
  have hF : kernelPartitionFiltration W (fun o => (shearEdge.E₁ o, secondDigitInput o, shearEdge.R o, shearEdge.R' o)) =
      kernelPartitionFiltration W (commonRefinement (fun o => firstDigitInput o + c * secondDigitInput o) Z) := by
    apply partitionFiltration_eq_of_mutual_factor
    · intro ω ω' h
      simp only [commonRefinement, integerNodeProjectiveConv, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      have e1 : firstDigitInput ω = firstDigitInput ω' := by rw [h2] at h1; exact add_right_cancel h1
      have e2 : (((shearEdge.E₁ ω).val : ℕ) : ZMod (p ^ n)) = (((shearEdge.E₁ ω').val : ℕ) : ZMod (p ^ n)) := by
        rw [shearEdge.triple_residue_compat, shearEdge.triple_residue_compat, e1, h2]
      simp only [eq_of_reduction_eq_and_top_digit_eq e2 h3, h2, h4, h5]
    · intro ω ω' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have e1 : firstDigitInput ω = firstDigitInput ω' := by
        have a1 := shearEdge.triple_residue_compat ω
        have a2 := shearEdge.triple_residue_compat ω'
        rw [h1, a2, h2] at a1
        exact (add_right_cancel a1).symm
      simp only [commonRefinement, integerNodeProjectiveConv, e1, h1, h2, h3, h4]
  rw [hF]
  exact pairing_joint_partition_eq_valuation exteriorLabel ha hSubgradBound.1 hSubgradBound.2

private theorem edge_second_pairing_eq_valuation (shearEdge : PrimePowerShearEdge W n v firstDigitInput secondDigitInput I₀ L L' η) (hDualEntire : IsLocallyUniform (commonRefinement firstDigitInput secondDigitInput))
    {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) :
    conePairing (kernelPartitionFiltration W fun o => (shearEdge.E₁ o, secondDigitInput o, shearEdge.R o, shearEdge.R' o)) (assemblePrimePowerDigitFiltration exteriorLabel n a secondDigitInput) = totalValuation p n a := by
  have hU : IsLocallyUniform (commonRefinement shearEdge.E₁ (commonRefinement shearEdge.E₂ fun o => (shearEdge.R o, shearEdge.R' o))) := shearEdge.unitIntervalMeasure
  obtain ⟨-, hY, hind⟩ := locally_uniform_pair_iff.1 hU
  obtain ⟨-, -, h2⟩ := locally_uniform_pair_iff.1 hY
  have hI : Indep secondDigitInput (commonRefinement shearEdge.E₁ fun o => (shearEdge.R o, shearEdge.R' o)) :=
    (Indep.box_assoc_on_compatible_points hind h2).2.mono (fun ω ω' h => by rw [← shearEdge.triple_support_relation ω, ← shearEdge.triple_support_relation ω', h])
      (DigitProbabilityLemmas.determined_by_refl _)
  have hF : kernelPartitionFiltration W (fun o => (shearEdge.E₁ o, secondDigitInput o, shearEdge.R o, shearEdge.R' o)) =
      kernelPartitionFiltration W (commonRefinement secondDigitInput (commonRefinement shearEdge.E₁ fun o => (shearEdge.R o, shearEdge.R' o))) := by
    apply partitionFiltration_eq_of_mutual_factor
    · intro ω ω' h
      simp only [commonRefinement, Prod.mk.injEq] at h
      simp only [h]
    · intro ω ω' h
      simp only [Prod.mk.injEq] at h
      simp only [commonRefinement, h]
  rw [hF]
  exact pairing_joint_partition_eq_valuation exteriorLabel ha (locally_uniform_pair_iff.1 hDualEntire).2.1 hI

theorem exists_smul_subset_copy_eq (shearEdge : PrimePowerShearEdge W n v firstDigitInput secondDigitInput I₀ L L' η) (hW : HasExplicitDigitIntervalCriteria) {t lam e GadgetRegister : ℝ} {k i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (h : HasShiftProfileConditions t lam e GadgetRegister k i₀ n om) (hDualEntire : IsLocallyUniform (commonRefinement firstDigitInput secondDigitInput)) :
    (assemblePrimePowerDigitFiltration exteriorLabel n (truncatedUpperRawProfile t lam e om n) (fun o => firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) ⊞₂
        assemblePrimePowerDigitFiltration exteriorLabel n (lowerRawDigitProfile t lam e om n) secondDigitInput) ⊞₂ kernelPartitionFiltration W shearEdge.topDigitLabel = shearEdge.copyOnSubsetTensor exteriorLabel t lam e om ∧
      (assemblePrimePowerDigitFiltration exteriorLabel n (truncatedUpperRawProfile t lam e om n) (fun o => firstDigitInput o + ((v + p : ℤ) : ZMod (p ^ n)) * secondDigitInput o) ⊞₂
        assemblePrimePowerDigitFiltration exteriorLabel n (lowerRawDigitProfile t lam e om n) secondDigitInput) ⊞₂ kernelPartitionFiltration W shearEdge.shearedTopDigitLabel = shearEdge.shearedEndpointFiltration exteriorLabel t lam e om := by
  obtain ⟨ha₀, hFC, h1, h2⟩ := shearEdge.lifted_endpoints_split exteriorLabel hW h
  obtain ⟨g1, g2⟩ := shearEdge.endpoint_boxes_split_top_digit₂ exteriorLabel hW ha₀ (interlaced_digit_profiles_bounded h).2.2.1 hDualEntire
  have hcongr := assemble_digit_filtration_congr_on exteriorLabel (n := n) (a := truncatedUpperRawProfile t lam e om n)
    (b := augmentedDigitProfile (fun i μ => if i < n then upperRawDigitProfile t lam e om n i μ - 1 else 0) n) fun i μ hμ => by
      simp only [augmentedDigitProfile, truncatedUpperRawProfile]
      split_ifs with hi
      exacts [(tsub_add_cancel_of_le (hFC i hi μ hμ)).symm, rfl]
  rw [h1, h2, g1, g2, hcongr]
  exact ⟨rfl, rfl⟩


/-- The support partition pairs with every node profile box above the total valuation minus the stated edge error. -/
theorem edge_support_pairing_lower (shearEdge : PrimePowerShearEdge W n v firstDigitInput secondDigitInput I₀ L L' η) (hW : HasExplicitDigitIntervalCriteria) {t lam e GadgetRegister : ℝ} {k i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (h : HasShiftProfileConditions t lam e GadgetRegister k i₀ n om) (hDualEntire : IsLocallyUniform (commonRefinement firstDigitInput secondDigitInput)) {M : ℝ} (hM : 1 ≤ M)
    (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M) (hSM : GadgetRegister ≤ M) (hη : 0 ≤ η) (s' : OnePoint (ZMod p)) :
    totalValuation p n (pS t lam e om n) + totalValuation p n (lowerShiftDigitProfile t lam e om n) - 6 * η * M ^ 2 ≤
      conePairing (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) (projectiveDigitPair exteriorLabel n (pS t lam e om n) (lowerShiftDigitProfile t lam e om n) firstDigitInput secondDigitInput s') := by
  obtain ⟨hpS, hSelectorIntegral, -, -⟩ := shift_envelopes_bounded_decreasing h
  set X := fun o => (shearEdge.E₁ o, secondDigitInput o, shearEdge.R o, shearEdge.R' o) with hX
  set y := projectiveDigitPair exteriorLabel n (pS t lam e om n) (lowerShiftDigitProfile t lam e om n) firstDigitInput secondDigitInput s' with hy
  have hConvolutionClosed := pairing_sum_le_pairing_box (kernelPartitionFiltration W X) (assemblePrimePowerDigitFiltration exteriorLabel n (pS t lam e om n) (projectiveLinearDigit firstDigitInput secondDigitInput s'))
    (assemblePrimePowerDigitFiltration exteriorLabel n (lowerShiftDigitProfile t lam e om n) (projectiveComplementDigit firstDigitInput secondDigitInput s'))
  have hA : conePairing (kernelPartitionFiltration W X) (assemblePrimePowerDigitFiltration exteriorLabel n (pS t lam e om n) (projectiveLinearDigit firstDigitInput secondDigitInput s')) = totalValuation p n (pS t lam e om n) := by
    rcases s' with _ | s
    · exact edge_second_pairing_eq_valuation exteriorLabel shearEdge hDualEntire hpS
    · exact edge_sheared_pairing_eq_valuation exteriorLabel shearEdge hpS _
  have hB : conePairing (kernelPartitionFiltration W X) (assemblePrimePowerDigitFiltration exteriorLabel n (lowerShiftDigitProfile t lam e om n) (projectiveComplementDigit firstDigitInput secondDigitInput s')) = totalValuation p n (lowerShiftDigitProfile t lam e om n) := by
    rcases s' with _ | s
    · have e0 : firstDigitInput = fun o => firstDigitInput o + (0 : ZMod (p ^ n)) * secondDigitInput o := by
        funext o
        simp
      show conePairing (kernelPartitionFiltration W X) (assemblePrimePowerDigitFiltration exteriorLabel n (lowerShiftDigitProfile t lam e om n) firstDigitInput) = _
      have h0 := edge_sheared_pairing_eq_valuation exteriorLabel shearEdge hSelectorIntegral 0
      rw [← e0] at h0
      exact h0
    · exact edge_second_pairing_eq_valuation exteriorLabel shearEdge hDualEntire hSelectorIntegral
  have hTotalValuationLePairing : totalValuation p n (pS t lam e om n) + totalValuation p n (lowerShiftDigitProfile t lam e om n) ≤ conePairing (kernelPartitionFiltration W X) y := by
    rw [← hA, ← hB]
    exact hConvolutionClosed
  have hSourceControl : ∀ i μ, (pS t lam e om n i μ : ℝ) ≤ 4 * M ∧ (lowerShiftDigitProfile t lam e om n i μ : ℝ) ≤ 4 * M := fun i μ => by
    have hb := shift_digit_profiles_le_budget h i μ
    constructor <;> linarith [hb.1, hb.2.1]
  have hny : radialNorm y ≤ 6 * M ^ 2 :=
    box_assemblies_norm_le_six_mul_sq exteriorLabel hW hM hn hnp hpS hSelectorIntegral (fun i μ => (hSourceControl i μ).1) (fun i μ => (hSourceControl i μ).2)
      (projective_pair_uniform_and_equivalent (p := p) hDualEntire s').1
  have hd : dist (kernelPartitionFiltration W X) (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) ≤ η := by
    rw [dist_comm]
    exact shearEdge.joint_partition_dist_le
  have hab := abs_pairing_sub_le_norm_mul_dist y (kernelPartitionFiltration W X) (kernelPartitionFiltration W (restrictDigitCoordinates I₀))
  rw [cone_pairing_comm y, cone_pairing_comm y] at hab
  have hProductEstimate : radialNorm y * dist (kernelPartitionFiltration W X) (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) ≤ 6 * M ^ 2 * η :=
    mul_le_mul hny hd dist_nonneg (by positivity)
  have := (abs_le.1 hab).2
  linarith [hProductEstimate, this, hTotalValuationLePairing]

/-- Both endpoint highest-digit partitions have norm bounded by the support partition norm plus the edge tolerance. -/
theorem top_digit_label_norms_le (shearEdge : PrimePowerShearEdge W n v firstDigitInput secondDigitInput I₀ L L' η) :
    radialNorm (kernelPartitionFiltration W shearEdge.topDigitLabel) ≤ radialNorm (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) + η ∧ radialNorm (kernelPartitionFiltration W shearEdge.shearedTopDigitLabel) ≤ radialNorm (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) + η := by
  set X : DigitSampleSpace → ZMod (p ^ (n + 1)) × ZMod (p ^ n) × shearEdge.ρ × shearEdge.ρ := fun o => (shearEdge.E₁ o, secondDigitInput o, shearEdge.R o, shearEdge.R' o)
    with hGrowthVariableDef
  have hX : Loc X := by
    refine Loc.local_of_determined_by shearEdge.unitIntervalMeasure.1 fun ω ω' h => ?_
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [hGrowthVariableDef, Prod.mk.injEq, h1, h3, h4, and_true, true_and]
    rw [← shearEdge.triple_support_relation ω, ← shearEdge.triple_support_relation ω', h2]
  have hp2 : ∀ ω ω', secondDigitInput ω = secondDigitInput ω' →
      (p : ZMod (p ^ (n + 1))) * shearEdge.E₂ ω = (p : ZMod (p ^ (n + 1))) * shearEdge.E₂ ω' := by
    intro ω ω' h
    rw [← shearEdge.triple_support_relation ω, ← shearEdge.triple_support_relation ω', ZMod.natCast_eq_natCast_iff] at h
    rw [← ZMod.natCast_zmod_val (shearEdge.E₂ ω), ← ZMod.natCast_zmod_val (shearEdge.E₂ ω')]
    have h' := Nat.ModEq.mul_left' p h
    rw [← pow_succ'] at h'
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).2 h'
  have key : ∀ {Δ : Type} (Z : DigitSampleSpace → Δ), IsDeterminedBy Z X → radialNorm (kernelPartitionFiltration W Z) ≤ radialNorm (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) + η := by
    intro Δ Z integerNodeProjectiveConv
    have hSideVariableLocal : Loc Z := Loc.local_of_determined_by hX integerNodeProjectiveConv
    have h1 : radialNorm (kernelPartitionFiltration W Z) ≤ radialNorm (kernelPartitionFiltration W X) := by
      have hsq : radialNorm (kernelPartitionFiltration W Z) ^ 2 ≤ radialNorm (kernelPartitionFiltration W X) ^ 2 := by
        rw [norm_sq_partitionFiltration hSideVariableLocal, norm_sq_partitionFiltration hX]
        exact entropy_le_of_fiber_imp hX integerNodeProjectiveConv
      exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 hsq
    have h2 : radialNorm (kernelPartitionFiltration W X) ≤ radialNorm (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) + η := by
      have hn : dist (kernelPartitionFiltration W X) (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) ≤ η := by
        rw [dist_comm]
        exact shearEdge.joint_partition_dist_le
      unfold radialNorm
      linarith [dist_triangle (kernelPartitionFiltration W X) (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) 0]
    linarith
  refine ⟨key _ fun ω ω' h => ?_, key _ fun ω ω' h => ?_⟩
  · simp only [hGrowthVariableDef, Prod.mk.injEq] at h
    simp only [PrimePowerShearEdge.topDigitLabel, h.1, h.2.2.1]
  · simp only [hGrowthVariableDef, Prod.mk.injEq] at h
    simp only [PrimePowerShearEdge.shearedTopDigitLabel, h.1, h.2.2.2, hp2 ω ω' h.2.1]

end PrimePowerShearEdge

theorem integer_shear_is_node_frame {n : ℕ} (firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)) (v : ℤ) :
    IsProjectiveAdaptedBasis firstDigitInput secondDigitInput ((v : ZMod p) : OnePoint (ZMod p)) (fun o => firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) secondDigitInput := by
  refine ⟨!![1, (v : ZMod (p ^ n)); 0, 1], by simp [Matrix.det_fin_two_of], ?_, ?_, 1, fun ω => ?_⟩
  · funext ω
    simp [windowLogLinearForm, Fin.sum_univ_two]
  · funext ω
    simp [windowLogLinearForm, Fin.sum_univ_two]
  · simp only [Units.val_one, one_mul, projectiveLinearDigit]
    simp only [zmodBaseDigit, pow_zero, Nat.div_one]
    rcases n with _ | n
    · have h0 : ∀ x : ZMod (p ^ 0), x.val = 0 := fun x => by
        have := ZMod.val_lt x
        simp only [pow_zero] at this
        omega
      rw [h0, h0]
    · have hd : p ∣ p ^ (n + 1) := dvd_pow_self p (Nat.succ_ne_zero n)
      rw [← ZMod.cast_eq_val, ← ZMod.cast_eq_val]
      have hc : ∀ x : ZMod (p ^ (n + 1)), (ZMod.cast x : ZMod p) = ZMod.castHom hd (ZMod p) x := fun x => rfl
      rw [hc, hc, map_add, map_add, map_mul, map_mul, map_intCast, map_natCast, ZMod.natCast_zmod_val]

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
  unfold digitWeightPairing
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [ShuktaAnalysis.restrictToDigitInterval]
  by_cases hμ : μ ∈ openDigitInterval p
  · simp only [Set.indicator_of_mem hμ]; exact_mod_cast h μ hμ
  · simp [Set.indicator_of_notMem hμ]


end ShuktaAnalysis.RestrictedDigitIntegrals
end
end
end
