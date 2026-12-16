module

public import Amplification.Windows.InterpolationScales
public import DigitFiltration.Profiles.FiberFieldExpansion
public import DigitFiltration.Probability.SampleSpaces
public import DigitFiltration.Profiles.CombinationCores
public import DigitFiltration.Replication.IndependentCones
public import Shukta.AnalyticPrerequisites
public import DigitFiltration.Equivariance.PrimePowerActions
public import Amplification.Windows.QuarticTiles
public import DigitFiltration.Probability.FreshBlockSampling
public import Filtration.Partition.EntropyInputs
public import ShuktaDegree.AdelicConstruction
import Filtration.Partition.GaussianPairLaws
import Filtration.Valued.OppositePairings
import ShuktaDegree.Nodes.GridMidpointEstimates
public import Valuation.Local.Saturation
public import RankedSubspace.ConstraintRealization
public import DigitFiltration.Windows.AnalyticSetup
public import DigitFiltration.Lifts.PlaneWindowEstimates
public import DigitFiltration.Shears.CarrylessComparison
public import DigitFiltration.Probability.PartitionComplements
public import DigitFiltration.Projective.IndexedConvolution

/-! Uses Fano bounds, centered lift geometry, and independent splice configurations to control partition and convolution approximation errors. -/

section
@[expose] public section

open scoped NNReal BigOperators
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone

variable {K : Type} [Field K] (W : FilteredSubspaceSystem K)

open Real Set in
/-- Bounds the distance between two local partition filtrations by twice the Fano bound on disagreement probability. -/
theorem dist_partitionFiltration2_le_two_fano {Γ} [Fintype Γ] {Z Z' : DigitSampleSpace → Γ} (h : Loc Z) (h' : Loc Z') {τ T}
    (hτ : uniformEventProb (fun ω ↦ Z ω ≠ Z' ω) ≤ τ) (hτ2 : τ ≤ 1 / 2) (hT : log (Fintype.card Γ) ≤ T) :
    dist (kernelPartitionFiltration W Z) (kernelPartitionFiltration W Z') ≤ 2 * fanoBound τ T := by
  set conditionalPermutation := uniformEventProb (fun ω ↦ Z ω ≠ Z' ω) with hpe
  have hDisagreeProbNonneg : 0 ≤ conditionalPermutation := by simp only [hpe, uniformEventProb]; exact MeasureTheory.measureReal_nonneg
  have hWeightNonneg := hDisagreeProbNonneg.trans hτ
  have hcard : ∀ Y : DigitSampleSpace → Γ, (range Y).ncard ≤ Fintype.card Γ := fun Y ↦
    (ncard_le_ncard (subset_univ _)).trans (by rw [ncard_univ, Nat.card_eq_fintype_card])
  have h1 := joint_sub_entropy_le_error_bound h h' (hcard Z)
  have h2 := joint_sub_entropy_le_error_bound h' h (hcard Z')
  have hsym : uniformEventProb (fun ω ↦ Z' ω ≠ Z ω) = conditionalPermutation := by simp only [hpe, ne_comm]
  have hSlopeFamilyProperties : H (commonRefinement Z' Z) = H (commonRefinement Z Z') := by
    apply le_antisymm
    · exact entropy_le_of_fiber_imp (h.commonRefinement h') fun ω ω' e ↦ by
        simp only [Prod.ext_iff] at e ⊢; exact ⟨e.2, e.1⟩
    · exact entropy_le_of_fiber_imp (h'.commonRefinement h) fun ω ω' e ↦ by
        simp only [Prod.ext_iff] at e ⊢; exact ⟨e.2, e.1⟩
  have hBinEntropyBound :=
    binEntropy_strictMonoOn.monotoneOn ⟨hDisagreeProbNonneg, by linarith⟩ ⟨hWeightNonneg, by linarith⟩ hτ
  have log_node_abs_le_sq :=
    mul_le_mul hτ hT (log_natCast_nonneg _) hWeightNonneg
  have hA : H (commonRefinement Z Z') - H Z' ≤ binEntropy τ + τ * T := by linarith
  have hB : H (commonRefinement Z Z') - H Z ≤ binEntropy τ + τ * T := by
    rw [← hSlopeFamilyProperties]; rw [hsym] at h2; linarith
  calc dist (kernelPartitionFiltration W Z) (kernelPartitionFiltration W Z') ≤ √(H (commonRefinement Z Z') - H Z') + √(H (commonRefinement Z Z') - H Z) := dist_partition_le_joint_entropy h h'
    _ ≤ fanoBound τ T + fanoBound τ T := add_le_add (sqrt_le_sqrt hA) (sqrt_le_sqrt hB)
    _ = 2 * fanoBound τ T := by ring

section Box

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {σ : Type}

theorem smul_box_fold_finset (c : ℝ≥0) s (u : σ → X) : c • finsetBoxFold s u = finsetBoxFold s fun i ↦ c • u i := by
  unfold finsetBoxFold
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, MetricCone.smul_box_distrib, ih]

open List in
theorem finset_box_eq_single_of_zero [DecidableEq σ] s (u : σ → X) {j} (hj : j ∈ s)
    (h0 : ∀ i ∈ s, i ≠ j → u i = 0) : finsetBoxFold s u = u j := by
  unfold finsetBoxFold
  have key : ∀ l : List σ, l.Nodup → (∀ i ∈ l, i ≠ j → u i = 0) →
      foldr (· ⊞₂ ·) 0 (l.map u) = if j ∈ l then u j else 0 := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a l ih =>
      intro hnd hz
      rw [nodup_cons] at hnd
      have ih' := ih hnd.2 fun i hi hij ↦ hz i (mem_cons_of_mem a hi) hij
      simp only [map_cons, foldr_cons, ih']
      by_cases ha : a = j
      · subst ha
        simp [hnd.1]
      · rw [hz a (by simp) ha, MetricCone.box_zero_left]
        simp [mem_cons, Ne.symm ha]
  rw [key s.toList s.nodup_toList fun i hi hij ↦ h0 i (Finset.mem_toList.1 hi) hij]
  simp [hj]

open List in
theorem foldr_box_mem_of_isFlatSubcone {𝒦 : Set X} (h : IsFlatSubcone 𝒦) (l : List σ) {u : σ → X} (hu : ∀ i, u i ∈ 𝒦) :
    foldr (· ⊞₂ ·) 0 (l.map u) ∈ 𝒦 := by
  induction l with
  | nil => exact h.zero
  | cons a l ih =>
    simp only [map_cons, foldr_cons]
    exact h.box _ (hu a) _ ih

theorem finset_box_fold_mem_cone {𝒦} (h : IsFlatSubcone 𝒦) (s : Finset σ) {u : σ → X} (hu : ∀ i, u i ∈ 𝒦) :
    finsetBoxFold s u ∈ 𝒦 :=
  foldr_box_mem_of_isFlatSubcone h _ hu

theorem flatSubcone_box_four_comm {𝒦} (h : IsFlatSubcone 𝒦) {a A b B : X} (ha : a ∈ 𝒦) (hA : A ∈ 𝒦) (hb : b ∈ 𝒦)
    (hB : B ∈ 𝒦) : a ⊞₂ A ⊞₂ (b ⊞₂ B) = a ⊞₂ b ⊞₂ (A ⊞₂ B) := by
  rw [h.box_assoc_on_compatible_points ha hA (h.box _ hb _ hB), ← h.box_assoc_on_compatible_points hA hb hB, cone_box_comm A b, h.box_assoc_on_compatible_points hb hA hB,
    ← h.box_assoc_on_compatible_points ha hb (h.box _ hA _ hB)]

theorem box_indep_convolution_eq_coordinatewise {𝒦 : Set X} (h : IsFlatSubcone 𝒦) (s : Finset σ) {u v : σ → X} (hu : ∀ i, u i ∈ 𝒦)
    (statusFlagWeight : ∀ i, v i ∈ 𝒦) : finsetBoxFold s u ⊞₂ finsetBoxFold s v = finsetBoxFold s fun i ↦ u i ⊞₂ v i := by
  unfold finsetBoxFold
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [← ih, flatSubcone_box_four_comm h (hu a) (foldr_box_mem_of_isFlatSubcone h l hu) (statusFlagWeight a) (foldr_box_mem_of_isFlatSubcone h l statusFlagWeight)]

open List in
theorem pairing_finset_box_eq_sum {𝒦 : Set X} (h : IsFlatSubcone 𝒦) {z} (hz : z ∈ 𝒦) (s : Finset σ) {u : σ → X}
    (hu : ∀ i, u i ∈ 𝒦) : conePairing z (finsetBoxFold s u) = ∑ i ∈ s, conePairing z (u i) := by
  rw [← Finset.sum_map_toList]
  unfold finsetBoxFold
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [map_cons, foldr_cons, sum_cons]
    rw [h.add _ (hu a) _ (foldr_box_mem_of_isFlatSubcone h l hu) _ hz, ih]

end Box

variable {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, DigitSampleSpace → Γ j}

open Finset in
omit [Fintype ι] in
theorem partitionFiltration2_subtype_eq_foldr {I : ι → Finset RichIndex} (hRenamedCoordinateSupport : ∀ j, DependsOn (Z j) (I j : Set RichIndex))
    (hd : Pairwise fun j k ↦ Disjoint (I j) (I k)) (l : List ι) (hl : l.Nodup) :
    kernelPartitionFiltration W (fun ω (j : {j // j ∈ l}) ↦ Z j.1 ω) = List.foldr (· ⊞₂ ·) 0 (l.map fun j ↦ kernelPartitionFiltration W (Z j)) := by
  classical
  induction l with
  | nil =>
    rw [List.map_nil, List.foldr_nil, ← partitionFiltration_const (W := W) ()]
    exact partitionFiltration_eq_of_mutual_factor (fun _ _ _ ↦ funext fun j ↦ absurd j.2 (by simp)) fun _ _ _ ↦ rfl
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have hdl : DependsOn (fun ω (j : {j // j ∈ l}) ↦ Z j.1 ω) (l.toFinset.biUnion I : Set RichIndex) := by
      intro x y hxy
      funext j
      exact hRenamedCoordinateSupport j.1 fun i hi ↦ hxy i (mem_coe.2 (mem_biUnion.2
        ⟨j.1, List.mem_toFinset.2 j.2, mem_coe.1 hi⟩))
    have hdis : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [disjoint_biUnion_right]
      intro j hj
      exact hd fun h ↦ hl.1 (h ▸ List.mem_toFinset.1 hj)
    rw [List.map_cons, List.foldr_cons, ← ih hl.2, ← (partition_joint_eq_box_of_indep (W := W) (indep_of_disjoint_coordinate_support (hRenamedCoordinateSupport a) hdl hdis)).1]
    apply partitionFiltration_eq_of_mutual_factor
    · intro ω ω' e
      simp only [commonRefinement, Prod.ext_iff] at e
      funext ⟨j, hj⟩
      rcases List.mem_cons.1 hj with rfl | hj'
      · exact e.1
      · exact congrFun e.2 ⟨j, hj'⟩
    · intro ω ω' e
      exact Prod.ext (congrFun e ⟨a, by simp⟩) (funext fun j ↦ congrFun e ⟨j.1, List.mem_cons_of_mem a j.2⟩)

open Finset in
theorem partitionFiltration2_pi_eq_finset_box {I : ι → Finset RichIndex} (hRenamedCoordinateSupport : ∀ j, DependsOn (Z j) (I j : Set RichIndex))
    (hd : Pairwise fun j k ↦ Disjoint (I j) (I k)) :
    kernelPartitionFiltration W (fun ω j ↦ Z j ω) = finsetBoxFold univ fun j ↦ kernelPartitionFiltration W (Z j) := by
  unfold finsetBoxFold
  rw [← partitionFiltration2_subtype_eq_foldr W hRenamedCoordinateSupport hd _ (nodup_toList _)]
  apply partitionFiltration_eq_of_mutual_factor
  · intro ω ω' e
    funext j
    exact congrFun e ⟨j, mem_toList.2 (mem_univ j)⟩
  · intro ω ω' e
    funext j
    exact congrFun e j.1

open Finset in
theorem loc_pi_of_forall_loc (hL : ∀ j, Loc (Z j)) : Loc fun ω j ↦ Z j ω := by
  classical
  choose I hI using hL
  refine ⟨univ.biUnion I, fun x y hxy ↦ funext fun j ↦ hI j fun i hi ↦ hxy i ?_⟩
  exact mem_coe.2 (mem_biUnion.2 ⟨j, mem_univ j, mem_coe.1 hi⟩)

theorem conePairing_partitionFiltration_eq_zero (integerNodeProjectiveConv : IsIndependentDigitFamily Z) (hL : ∀ j, Loc (Z j)) {j k} (hjk : j ≠ k) :
    conePairing (kernelPartitionFiltration W (Z j)) (kernelPartitionFiltration W (Z k)) = 0 := by
  obtain ⟨g, I, hd, hRenamedCoordinateSupport⟩ := integerNodeProjectiveConv.exists_disjoint_support_realization
  rw [← pairing_smul_eq g, smul_partitionFiltration g (hL j), smul_partitionFiltration g (hL k)]
  exact (partition_joint_eq_box_of_indep (indep_of_disjoint_coordinate_support (hRenamedCoordinateSupport j) (hRenamedCoordinateSupport k) (hd hjk))).2

open List in
private theorem levelSliceRel_finsetBoxFold (c : Core W) {σ} (s : Finset σ) (u : σ → c.W'.M.F) :
    c.levelSliceRel (finsetBoxFold s u) = finsetBoxFold s fun i ↦ c.levelSliceRel (u i) := by
  unfold finsetBoxFold
  generalize s.toList = l
  induction l with
  | nil =>
    simp only [map_nil, foldr_nil]
    exact c.core_map_zero
  | cons a l ih => simp only [map_cons, foldr_cons, c.core_map_box, ih]

theorem levelSliceRel_spliceConfig (c : Core W) (hL : ∀ j, Loc (Z j)) t : c.levelSliceRel (spliceConfig c.W' Z t) = spliceConfig W Z t := by
  unfold spliceConfig
  rw [levelSliceRel_finsetBoxFold]
  congr 1
  funext j
  rw [c.core_map_smul, c.core_map_partitionFiltration (hL j)]

/-- Constructs a flat subcone in the core filtration space containing all partition filtrations of an independent family. -/
theorem exists_flatSubcone_of_indep_partition (c : Core W) (integerNodeProjectiveConv : IsIndependentDigitFamily Z) (hL : ∀ j, Loc (Z j)) :
    ∃ 𝒦 : Set c.W'.M.F, IsFlatSubcone 𝒦 ∧ ∀ j, kernelPartitionFiltration c.W' (Z j) ∈ 𝒦 := by
  obtain ⟨𝒦, hCone, hmem, -⟩ := exists_flat_cone_of_indep_family (W := c.W') integerNodeProjectiveConv (x := fun j ↦ kernelPartitionFiltration c.W' (Z j))
    fun j ↦ ⟨partitionFiltration_replication_bound (hL j), partitionFiltration_fixed_by_stabilizer (hL j)⟩
  exact ⟨𝒦, hCone, hmem⟩

theorem conePairing_spliceConfig_eq_sum {𝒦 : Set W.M.F} (hCone : IsFlatSubcone 𝒦) (hmem : ∀ j, kernelPartitionFiltration W (Z j) ∈ 𝒦) {z} (hz : z ∈ 𝒦)
    (s : ι → ℝ≥0) : conePairing z (spliceConfig W Z s) = ∑ j, (s j : ℝ) * conePairing z (kernelPartitionFiltration W (Z j)) := by
  unfold spliceConfig
  rw [pairing_finset_box_eq_sum hCone hz _ fun i ↦ hCone.smul _ _ (hmem i)]
  simp only [MetricCone.cone_pairing_smul_right]

theorem spliceConfig_smul (c : ℝ≥0) t : spliceConfig W Z (c • t) = c • spliceConfig W Z t := by
  simp only [spliceConfig, smul_box_fold_finset, Pi.smul_apply, smul_eq_mul, mul_smul]

theorem spliceConfig_single_eq_smul [DecidableEq ι] j c : spliceConfig W Z (Pi.single j c) = c • kernelPartitionFiltration W (Z j) := by
  unfold spliceConfig
  rw [finset_box_eq_single_of_zero _ _ (Finset.mem_univ j) fun i _ hij ↦ by simp [hij]]
  simp

theorem discrete_window_support_bound (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (integerNodeProjectiveConv : IsIndependentDigitFamily Z) (hL : ∀ j, Loc (Z j)) (t t' : ι → ℝ≥0) :
    spliceConfig W Z (t + t') = spliceConfig W Z t ⊞₂ spliceConfig W Z t' := by
  obtain ⟨c⟩ := nonempty_core_of_nontrivial_field hK W
  obtain ⟨𝒦, hCone, hmem⟩ := exists_flatSubcone_of_indep_partition W c integerNodeProjectiveConv hL
  rw [← levelSliceRel_spliceConfig W c hL, ← levelSliceRel_spliceConfig W c hL, ← levelSliceRel_spliceConfig W c hL, ← c.core_map_box]
  congr 1
  unfold spliceConfig
  rw [box_indep_convolution_eq_coordinatewise hCone _ (fun i ↦ hCone.smul _ _ (hmem i)) fun i ↦ hCone.smul _ _ (hmem i)]
  congr 1
  funext j
  rw [Pi.add_apply, MetricCone.smul_box_smul_same]

open Finset in
theorem fourier_convolution_restriction (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (integerNodeProjectiveConv : IsIndependentDigitFamily Z) (hL : ∀ j, Loc (Z j)) (t t' : ι → ℝ≥0) :
    conePairing (spliceConfig W Z t) (spliceConfig W Z t') = ∑ j, (t j : ℝ) * t' j * H (Z j) := by
  obtain ⟨c⟩ := nonempty_core_of_nontrivial_field hK W
  obtain ⟨𝒦, hCone, hmem⟩ := exists_flatSubcone_of_indep_partition W c integerNodeProjectiveConv hL
  rw [← levelSliceRel_spliceConfig W c hL, ← levelSliceRel_spliceConfig W c hL, (c.core_map_preserves_pairing_norm _ _).1]
  have hm : spliceConfig c.W' Z t ∈ 𝒦 := finset_box_fold_mem_cone hCone _ fun i ↦ hCone.smul _ _ (hmem i)
  rw [conePairing_spliceConfig_eq_sum c.W' hCone hmem hm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [MetricCone.cone_pairing_comm, conePairing_spliceConfig_eq_sum c.W' hCone hmem (hmem k), sum_eq_single k]
  · rw [MetricCone.cone_pairing_self, norm_sq_partitionFiltration (hL k)]
    ring
  · intro j _ hjk
    rw [conePairing_partitionFiltration_eq_zero c.W' integerNodeProjectiveConv hL (Ne.symm hjk), mul_zero]
  · intro h
    exact absurd (mem_univ k) h

theorem spliceConfig_one_eq_partitionFiltration (integerNodeProjectiveConv : IsIndependentDigitFamily Z) (hL : ∀ j, Loc (Z j)) : spliceConfig W Z 1 = kernelPartitionFiltration W (fun ω j ↦ Z j ω) := by
  obtain ⟨g, I, hd, hRenamedCoordinateSupport⟩ := integerNodeProjectiveConv.exists_disjoint_support_realization
  apply MulAction.injective g
  simp only [spliceConfig, smul_finset_box_fold, Pi.one_apply, one_smul]
  rw [smul_partitionFiltration g (loc_pi_of_forall_loc hL)]
  have h1 : (fun j ↦ g • kernelPartitionFiltration W (Z j)) = fun j ↦ kernelPartitionFiltration W (renameDigits g (Z j)) := funext fun j ↦ smul_partitionFiltration g (hL j)
  rw [h1]
  exact (partitionFiltration2_pi_eq_finset_box W (Z := fun j ↦ renameDigits g (Z j)) hRenamedCoordinateSupport hd).symm

end ShuktaAnalysis
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone Shukta.DigitFiltrations.DigitProbabilityLemmas











theorem IsIndependentDigitFamily.of_coordwise_factors {σ} [Fintype σ] {Γ Δ : σ → Type} {Z : ∀ α, DigitSampleSpace → Γ α} {Y : ∀ α, DigitSampleSpace → Δ α}
    (h : IsIndependentDigitFamily Z) (hY : ∀ α, IsDeterminedBy (Y α) (Z α)) : IsIndependentDigitFamily Y := by
  obtain ⟨g, I, hd, hI⟩ := h.exists_disjoint_support_realization
  have hloc := fun α ↦ (h.1 α).local_of_determined_by (hY α)
  have h1 : IsIndependentDigitFamily fun α ↦ renameDigits g (Y α) := by
    refine independent_family_of_disjoint_support (I := I) (fun α ↦ ?_) hd
    exact depends_on_of_determined_by (hI α) (fun ω ω' hω ↦ hY α _ _ hω)
  refine ⟨hloc, fun c ↦ ?_⟩
  have key := h1.2 c
  have hEventuallyLocal : Loc fun ω ↦ ∀ α, Y α ω = c α := (Loc.indexedSubspaceProduct hloc).comp (fun y : ∀ α, Δ α ↦ ∀ α, y α = c α)
  rw [show (fun ω ↦ ∀ α, renameDigits g (Y α) ω = c α) = renameDigits g (fun ω ↦ ∀ α, Y α ω = c α) from rfl,
    digit_event_prob_rename g hEventuallyLocal] at key
  rw [key]
  refine Finset.prod_congr rfl fun α _ ↦ ?_
  rw [show (fun ω ↦ renameDigits g (Y α) ω = c α) = renameDigits g (fun ω ↦ Y α ω = c α) from rfl]
  exact digit_event_prob_rename g ((hloc α).comp (fun y ↦ y = c α))

theorem entropy_le_log_fintype_card {Γ} [Fintype Γ] {Z : DigitSampleSpace → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  rw [entropy_eq_finite_coordinate_entropy hI]
  exact SharedLabelAssignment.entropy_le_log_fintype_card _


end ShuktaAnalysis
end
end
@[expose] public section

namespace ShuktaAnalysis
open Shukta

namespace DigitApproximationScales
variable (sc : DigitApproximationScales)

theorem primeSupport_nonempty : sc.ω.S.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h1 := sc.ω.prime_weights_sum_one
  rw [h, Finset.sum_empty] at h1
  exact zero_ne_one h1

theorem seven_le_upperY : (7 : ℝ) ≤ sc.Y := by
  obtain ⟨P, hP⟩ := sc.primeSupport_nonempty
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.seven_le_supported_prime P hP
  exact h7.trans (sc.has_bounded_filtration_support P hP).2


open Real in
theorem one_le_log_upperY : 1 ≤ log sc.Y := by
  rw [le_log_iff_exp_le (by linarith [sc.seven_le_upperY])]
  have := exp_one_lt_d9
  linarith [sc.seven_le_upperY]

theorem log_upperY_le_scaleT : Real.log sc.Y ≤ sc.T := by
  have hn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_digit_depth
  have hl := sc.one_le_log_upperY
  nlinarith [sc.depth_mul_log_endpoint_le]

theorem cast_levels_le_scaleT : (sc.n : ℝ) ≤ sc.T := by
  have hn : (0 : ℝ) ≤ sc.n := by positivity
  have hl := sc.one_le_log_upperY
  nlinarith [sc.depth_mul_log_endpoint_le]

open Real Finset Nat in
theorem lambda_le_upperY_sq : sc.ω.Λ ≤ sc.Y ^ 2 := by
  have hSevenLeUpperY := sc.seven_le_upperY
  have hΛ := sc.ω.prime_weight_normalizer_pos
  have h1 : (1 : ℝ) ≤ (∑ P ∈ sc.ω.S, log ((P : ℕ) : ℝ)) / sc.ω.Λ := by
    rw [← sc.ω.prime_weights_sum_one, sum_div]
    exact sum_le_sum fun P hP ↦ sc.ω.prime_weight_le_log_ratio P hP
  have h2 : sc.ω.Λ ≤ ∑ P ∈ sc.ω.S, log ((P : ℕ) : ℝ) := by
    rw [le_div_iff₀ hΛ, one_mul] at h1
    exact h1
  have h3 : ∑ P ∈ sc.ω.S, log ((P : ℕ) : ℝ) ≤ sc.ω.S.card * log sc.Y := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun P hP ↦ log_le_log ?_ (sc.has_bounded_filtration_support P hP).2
    exact_mod_cast (P.2.pos)
  have h4 : (sc.ω.S.card : ℝ) ≤ sc.Y + 1 := by
    have hc : sc.ω.S.card ≤ (range (⌊sc.Y⌋₊ + 1)).card := by
      refine card_le_card_of_injOn (fun P : Primes ↦ (P : ℕ)) ?_ ?_
      · intro P hP
        have hle := (sc.has_bounded_filtration_support P hP).2
        simp only [coe_range, Set.mem_Iio]
        exact lt_succ_of_le (le_floor hle)
      · intro P _ Q _ h
        exact Subtype.val_injective h
    rw [card_range] at hc
    have : ((⌊sc.Y⌋₊ + 1 : ℕ) : ℝ) ≤ sc.Y + 1 := by
      push_cast
      linarith [floor_le (show (0 : ℝ) ≤ sc.Y by linarith)]
    exact (by exact_mod_cast hc : (sc.ω.S.card : ℝ) ≤ ((⌊sc.Y⌋₊ + 1 : ℕ) : ℝ)).trans this
  have h5 : log sc.Y ≤ sc.Y - 1 := log_le_sub_one_of_pos (by linarith)
  have hTerminalRelation : 0 ≤ log sc.Y := by linarith [sc.one_le_log_upperY]
  have h7 :=
    mul_le_mul h4 h5 hTerminalRelation (by linarith)
  nlinarith

open Real in
theorem twenty_mul_log_G_div_e_le : 20 * log (sc.G / sc.e) ≤ 2 * sc.T := by
  have hG : 0 < sc.G := by linarith [sc.hundred_le_scale, sc.scale_le_size_bound]
  have hRepresentationEq := div_pos hG sc.entropy_drop_pos
  have hY : 0 < sc.Y := by linarith [sc.seven_le_upperY]
  have h1 := sc.weight_normalizer_ge_error_ratio.trans sc.lambda_le_upperY_sq
  have h2 := log_le_log (pow_pos hRepresentationEq 20) h1
  rw [log_pow, log_pow] at h2
  push_cast at h2
  linarith [sc.log_upperY_le_scaleT]

theorem log_G_div_e_le_scaleT : Real.log (sc.G / sc.e) ≤ sc.T := by
  have := sc.twenty_mul_log_G_div_e_le
  have hT : 0 ≤ sc.T := by linarith [sc.hundred_le_scale]
  linarith

end DigitApproximationScales


end ShuktaAnalysis
noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta MetricCone CompleteCAT0Space

variable {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏)

def integratedDegreeDefect u x := v.b u (v.centeredFiltrationLift x) - conePairing u x

theorem center_eq_self_of_slope_moment_zero {x : ValuedFiltration 𝔏} (hx : x.slopeMoment = 0) : x.centerBySlopeMoment = x := by
  unfold ValuedFiltration.centerBySlopeMoment
  rw [hx, neg_zero, ValuedFiltration.translate_levels_zero]

theorem reduction_rank_gain_nonneg {u x : ValuedFiltration 𝔏} (hu : u.slopeMoment = 0) (hx : x.slopeMoment = 0) : 0 ≤ integratedDegreeDefect v u x := by
  have h := (v.centered_lift_pairing_and_dist_bounds u x).1
  rw [center_eq_self_of_slope_moment_zero hu, center_eq_self_of_slope_moment_zero hx] at h
  unfold integratedDegreeDefect
  linarith

/-- The distance between centered filtrations bounds the change in the lifted pairing. -/
theorem centered_lift_pairing_error_le {y y' : ValuedFiltration 𝔏} (hy : y.slopeMoment = 0) (hy' : y'.slopeMoment = 0) {n}
    (hn : v.integerMatrixDegreeDefect n = 0) : |v.b y n - v.b y' n| ≤ dist y y' * dist n ShiftedLatticeFiltration.o := by
  have h := (v.centered_lift_metric_and_slope y y').2.2.2.2 n ShiftedLatticeFiltration.o hn v.defect_base_pow_eq_zero
  rw [v.filtration_busemann_slope_at_origin, v.filtration_busemann_slope_at_origin, sub_zero, sub_zero, center_eq_self_of_slope_moment_zero hy, center_eq_self_of_slope_moment_zero hy'] at h
  exact h

theorem abs_lift_pairing_error_le {y : ValuedFiltration 𝔏} (hy : y.slopeMoment = 0) {n n'} (hn : v.integerMatrixDegreeDefect n = 0)
    (hn' : v.integerMatrixDegreeDefect n' = 0) : |v.b y n - v.b y n'| ≤ radialNorm y * dist n n' := by
  have h0 : ∀ m, v.b ((0 : ℝ≥0) • y) m = 0 := fun m ↦ by
    have := v.busemann_scale_translate (0 : ℝ≥0) 0 y m
    rw [ValuedFiltration.translate_levels_zero] at this
    rw [this, NNReal.coe_zero, zero_mul]
  have hz : ((0 : ℝ≥0) • y).slopeMoment = 0 := by rw [zero_smul_cone_point, ValuedFiltration.slope_moment_zero]
  have h := (v.centered_lift_metric_and_slope y ((0 : ℝ≥0) • y)).2.2.2.2 n n' hn hn'
  rw [h0, h0, sub_zero, sub_zero, center_eq_self_of_slope_moment_zero hy, center_eq_self_of_slope_moment_zero hz, zero_smul_cone_point] at h
  simpa [radialNorm] using h

theorem centered_lift_dist_le_cone_dist {y y' x x' : ValuedFiltration 𝔏} (hy : y.slopeMoment = 0) (hy' : y'.slopeMoment = 0) (hx : x.slopeMoment = 0)
    (hx' : x'.slopeMoment = 0) :
    |v.b y (v.centeredFiltrationLift x) - v.b y' (v.centeredFiltrationLift x')| ≤ radialNorm y * dist x x' + dist y y' * radialNorm x' := by
  have hl := v.centered_lift_metric_and_slope x x'
  have h1 := abs_lift_pairing_error_le v hy (hl.2.1) ((v.centered_lift_metric_and_slope x' x).2.1) (n := v.centeredFiltrationLift x) (n' := v.centeredFiltrationLift x')
  have h2 := centered_lift_pairing_error_le v hy hy' ((v.centered_lift_metric_and_slope x' x).2.1) (n := v.centeredFiltrationLift x')
  rw [v.dist_centered_lift_origin, center_eq_self_of_slope_moment_zero hx'] at h2
  have hd : dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift x') ≤ dist x x' := by
    have := hl.1
    rwa [center_eq_self_of_slope_moment_zero hx, center_eq_self_of_slope_moment_zero hx'] at this
  have hy0 := radial_norm_nonneg y
  calc |v.b y (v.centeredFiltrationLift x) - v.b y' (v.centeredFiltrationLift x')|
      ≤ |v.b y (v.centeredFiltrationLift x) - v.b y (v.centeredFiltrationLift x')| + |v.b y (v.centeredFiltrationLift x') - v.b y' (v.centeredFiltrationLift x')| := abs_sub_le _ _ _
    _ ≤ radialNorm y * dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift x') + dist y y' * radialNorm x' := add_le_add h1 h2
    _ ≤ radialNorm y * dist x x' + dist y y' * radialNorm x' := by gcongr

theorem radial_norm_center_le {x : ValuedFiltration 𝔏} (hx : x.slopeMoment = 0) : v.b x (v.centeredFiltrationLift x) = radialNorm x ^ 2 := by
  have h1 := (v.centered_lift_pairing_and_dist_bounds x x).1
  have h2 := v.abs_busemann_le_norm_mul_dist x (v.centeredFiltrationLift x)
  rw [v.dist_centered_lift_origin, center_eq_self_of_slope_moment_zero hx] at h2
  rw [center_eq_self_of_slope_moment_zero hx, cone_pairing_self] at h1
  have h3 := (abs_le.mp h2).2
  nlinarith

theorem interSupportStabilizer {x x' : ValuedFiltration 𝔏} (hx : x.slopeMoment = 0) (hx' : x'.slopeMoment = 0) :
    dist x x' ^ 2 - 2 * (integratedDegreeDefect v x' x + integratedDegreeDefect v x x') ≤ dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift x') ^ 2 := by
  have hl := (v.centered_lift_metric_and_slope x x').2.2.2.2 (v.centeredFiltrationLift x) (v.centeredFiltrationLift x') (v.centered_lift_metric_and_slope x x).2.1
    (v.centered_lift_metric_and_slope x' x').2.1
  rw [center_eq_self_of_slope_moment_zero hx, center_eq_self_of_slope_moment_zero hx', radial_norm_center_le v hx, radial_norm_center_le v hx'] at hl
  have hD := dist_sq_eq_norm_sq_sub_pairing x x'
  have hc := cone_pairing_comm x x'
  have e1 := reduction_rank_gain_nonneg v hx' hx
  have e2 := reduction_rank_gain_nonneg v hx hx'
  unfold integratedDegreeDefect at e1 e2 ⊢
  have h := (abs_le.mp hl).2
  have hCardNatPos := dist_nonneg (x := v.centeredFiltrationLift x) (y := v.centeredFiltrationLift x')
  have hDenominatorCondition := dist_nonneg (x := x) (y := x')
  nlinarith [sq_nonneg (dist x x' - dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift x'))]

open ValuedFiltration Real in
/-- The integrated degree defect controls the pairing comparison along the centered lift. -/
theorem cone_pairing_le_of_degree_defect {y x u : ValuedFiltration 𝔏} (hy : y.slopeMoment = 0) (hx : x.slopeMoment = 0) (hu : u.slopeMoment = 0) {s}
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (1 - s) * v.b y (v.centeredFiltrationLift x) + conePairing y u - radialNorm y * √(radialNorm x ^ 2 * s + 2 * integratedDegreeDefect v u x) - radialNorm y * (s * radialNorm x) ≤
      v.b y (v.centeredFiltrationLift (x ⊞₂ u)) := by
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.le, hs1⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ≥0, σ = s.toNNReal := ⟨_, rfl⟩
  have hInterpolationParamRelation : (σ : ℝ) = s := by rw [hσ]; exact coe_toNNReal s hs0.le
  have hScalePositive : σ ≠ 0 := by
    intro h
    rw [h, NNReal.coe_zero] at hInterpolationParamRelation
    linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, t = σ⁻¹ := ⟨_, rfl⟩
  have scalarExtensionGaloisAction : (t : ℝ) * s = 1 := by
    rw [ht, NNReal.coe_inv, hInterpolationParamRelation]
    exact inv_mul_cancel₀ hs0.ne'
  have hPositiveOrNonneg := t.2
  have hWitnessUpperInequality : (t • u).slopeMoment = 0 := by rw [slope_moment_smul, hu, mul_zero]
  have hvx := (v.centered_lift_metric_and_slope x x).2.1
  have hvt := (v.centered_lift_metric_and_slope (t • u) (t • u)).2.1
  have hbt : v.b u (v.centeredFiltrationLift (t • u)) = t * radialNorm u ^ 2 := by
    have h1 := radial_norm_center_le v hWitnessUpperInequality
    have h2 := v.busemann_scale_translate t 0 u (v.centeredFiltrationLift (t • u))
    rw [translate_levels_zero] at h2
    rw [h2, radial_norm_smul] at h1
    have h3 : (t : ℝ) * (v.b u (v.centeredFiltrationLift (t • u)) - t * radialNorm u ^ 2) = 0 := by rw [mul_sub, h1]; ring
    rcases mul_eq_zero.mp h3 with h | h
    · rw [h, zero_mul] at scalarExtensionGaloisAction; exact absurd scalarExtensionGaloisAction zero_ne_one
    · linarith
  have he0 := reduction_rank_gain_nonneg v hu hx
  have hDerivedEstimate : dist x (t • u) ^ 2 = radialNorm x ^ 2 + (t : ℝ) ^ 2 * radialNorm u ^ 2 - 2 * t * conePairing x u := by
    rw [dist_sq_eq_norm_sq_sub_pairing, radial_norm_smul, cone_pairing_smul_right]; ring
  have hConePairingEstimate : (t : ℝ) * radialNorm u ^ 2 - (conePairing u x + integratedDegreeDefect v u x) ≤
      radialNorm u * dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift (t • u)) := by
    have h1 : v.b u (v.centeredFiltrationLift x) = conePairing u x + integratedDegreeDefect v u x := by rw [integratedDegreeDefect]; ring
    have h2 := (abs_le.mp (abs_lift_pairing_error_le v hu hvx hvt)).1
    rw [← h1, ← hbt]
    linarith
  have profile_gap_bounds : dist x (t • u) ^ 2 - dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift (t • u)) ^ 2 ≤ radialNorm x ^ 2 + 2 * t * integratedDegreeDefect v u x := by
    have hsq : 0 ≤ (dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift (t • u)) - t * radialNorm u) ^ 2 := sq_nonneg _
    have hm := mul_le_mul_of_nonneg_left hConePairingEstimate hPositiveOrNonneg
    rw [hDerivedEstimate, cone_pairing_comm x u]
    nlinarith [hsq, hm]
  have hSlopePairingConcavity := v.filtration_busemann_slope_geodesic_concave y (v.centeredFiltrationLift x) (v.centeredFiltrationLift (t • u)) s hs
  have hTailIndexCondition : (t : ℝ) * conePairing y u ≤ v.b y (v.centeredFiltrationLift (t • u)) := by
    have h := (v.centered_lift_pairing_and_dist_bounds y (t • u)).1
    rw [center_eq_self_of_slope_moment_zero hy, center_eq_self_of_slope_moment_zero hWitnessUpperInequality, cone_pairing_smul_right] at h
    exact h
  obtain ⟨w, hw⟩ : ∃ w, w = geodesicInterpolate x (t • u) s := ⟨_, rfl⟩
  have hInterpolatedFiltrationEq : w = (1 - s).toNNReal • x ⊞₂ u := by
    rw [hw, geodesic_interpolate_eq_box x (t • u) hs, smul_smul]
    congr 1
    rw [show s.toNNReal * t = 1 by rw [ht, ← hσ]; exact mul_inv_cancel₀ hScalePositive, one_smul]
  have hCombinedMembership : w.slopeMoment = 0 := by rw [hInterpolatedFiltrationEq, slope_moment_box_add, slope_moment_smul, hx, hu]; ring
  have hBoxSumMomentZero : (x ⊞₂ u).slopeMoment = 0 := by rw [slope_moment_box_add, hx, hu]; ring
  have hwx : dist x w ^ 2 ≤ s ^ 2 * dist x (t • u) ^ 2 := by
    have h := dist_sq_geodesic_interpolate_le x (t • u) x hs
    rw [dist_self, ← hw] at h
    nlinarith [h]
  have hwt : dist (t • u) w ^ 2 ≤ (1 - s) ^ 2 * dist x (t • u) ^ 2 := by
    have h := dist_sq_geodesic_interpolate_le x (t • u) (t • u) hs
    rw [dist_self, dist_comm (t • u) x, ← hw] at h
    nlinarith [h]
  have hLiftDistLeftSqLe : dist (v.centeredFiltrationLift w) (v.centeredFiltrationLift x) ^ 2 ≤ s ^ 2 * dist x (t • u) ^ 2 := by
    have h := (v.centered_lift_metric_and_slope w x).1
    rw [center_eq_self_of_slope_moment_zero hCombinedMembership, center_eq_self_of_slope_moment_zero hx, dist_comm w x] at h
    have := pow_le_pow_left₀ dist_nonneg h 2
    linarith
  have hLiftDistRightSqLe : dist (v.centeredFiltrationLift w) (v.centeredFiltrationLift (t • u)) ^ 2 ≤ (1 - s) ^ 2 * dist x (t • u) ^ 2 := by
    have h := (v.centered_lift_metric_and_slope w (t • u)).1
    rw [center_eq_self_of_slope_moment_zero hCombinedMembership, center_eq_self_of_slope_moment_zero hWitnessUpperInequality, dist_comm w (t • u)] at h
    have := pow_le_pow_left₀ dist_nonneg h 2
    linarith
  have hwp : dist (v.centeredFiltrationLift w) (geodesicInterpolate (v.centeredFiltrationLift x) (v.centeredFiltrationLift (t • u)) s) ^ 2 ≤ radialNorm x ^ 2 * s + 2 * integratedDegreeDefect v u x := by
    have h := dist_sq_geodesic_interpolate_le (v.centeredFiltrationLift x) (v.centeredFiltrationLift (t • u)) (v.centeredFiltrationLift w) hs
    have h1s : 0 ≤ 1 - s := by linarith
    have hIntersectionComparison := mul_le_mul_of_nonneg_left hLiftDistLeftSqLe h1s
    have hComplementaryIdentity := mul_le_mul_of_nonneg_left hLiftDistRightSqLe hs0.le
    have h1 := mul_nonneg hs0.le h1s
    have hDerivedCompatibility := mul_le_mul_of_nonneg_left profile_gap_bounds h1
    have h3 : 0 ≤ radialNorm x ^ 2 + 2 * t * integratedDegreeDefect v u x := by positivity
    have hFourthComparison : 0 ≤ s * s * (radialNorm x ^ 2 + 2 * t * integratedDegreeDefect v u x) := by positivity
    have branchPlace : s * (radialNorm x ^ 2 + 2 * t * integratedDegreeDefect v u x) = radialNorm x ^ 2 * s + 2 * integratedDegreeDefect v u x := by
      have : s * (2 * t * integratedDegreeDefect v u x) = 2 * integratedDegreeDefect v u x * (t * s) := by ring
      rw [mul_add, this, scalarExtensionGaloisAction]; ring
    calc dist (v.centeredFiltrationLift w) (geodesicInterpolate (v.centeredFiltrationLift x) (v.centeredFiltrationLift (t • u)) s) ^ 2
        ≤ (1 - s) * dist (v.centeredFiltrationLift w) (v.centeredFiltrationLift x) ^ 2 + s * dist (v.centeredFiltrationLift w) (v.centeredFiltrationLift (t • u)) ^ 2 -
            s * (1 - s) * dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift (t • u)) ^ 2 := h
      _ ≤ (1 - s) * (s ^ 2 * dist x (t • u) ^ 2) + s * ((1 - s) ^ 2 * dist x (t • u) ^ 2) -
            s * (1 - s) * dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift (t • u)) ^ 2 := by linarith
      _ = s * (1 - s) * (dist x (t • u) ^ 2 - dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift (t • u)) ^ 2) := by ring
      _ ≤ s * (1 - s) * (radialNorm x ^ 2 + 2 * t * integratedDegreeDefect v u x) := hDerivedCompatibility
      _ = s * (radialNorm x ^ 2 + 2 * t * integratedDegreeDefect v u x) - s * s * (radialNorm x ^ 2 + 2 * t * integratedDegreeDefect v u x) := by ring
      _ ≤ s * (radialNorm x ^ 2 + 2 * t * integratedDegreeDefect v u x) := by linarith
      _ = radialNorm x ^ 2 * s + 2 * integratedDegreeDefect v u x := branchPlace
  have hvp :=
    (v.is_convex_nonempty_degree_fiber.convex (v.centeredFiltrationLift x) ⟨v.centered_lift_mem_target x, hvx⟩ (v.centeredFiltrationLift (t • u)) ⟨v.centered_lift_mem_target (t • u), hvt⟩ s hs).2
  have hvw := (v.centered_lift_metric_and_slope w w).2.1
  have hLiftGeodesicDeviationLe : dist (v.centeredFiltrationLift w) (geodesicInterpolate (v.centeredFiltrationLift x) (v.centeredFiltrationLift (t • u)) s) ≤ √(radialNorm x ^ 2 * s + 2 * integratedDegreeDefect v u x) := by
    rw [← sqrt_sq (dist_nonneg : 0 ≤ dist (v.centeredFiltrationLift w) (geodesicInterpolate (v.centeredFiltrationLift x) (v.centeredFiltrationLift (t • u)) s))]
    exact sqrt_le_sqrt hwp
  have hny := radial_norm_nonneg y
  have hbw : v.b y (geodesicInterpolate (v.centeredFiltrationLift x) (v.centeredFiltrationLift (t • u)) s) - radialNorm y * √(radialNorm x ^ 2 * s + 2 * integratedDegreeDefect v u x) ≤
      v.b y (v.centeredFiltrationLift w) := by
    have h := (abs_le.mp (abs_lift_pairing_error_le v hy hvw hvp)).1
    have := mul_le_mul_of_nonneg_left hLiftGeodesicDeviationLe hny
    linarith
  have hwu : dist w (x ⊞₂ u) ≤ s * radialNorm x := by
    rw [hInterpolatedFiltrationEq]
    refine (dist_box_le_sum_dist _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    have h := dist_smul_same_eq_abs_sub_mul (1 - s).toNNReal 1 x
    rw [one_smul] at h
    rw [h, coe_toNNReal _ (by linarith), NNReal.coe_one,
      show (1 : ℝ) - s - 1 = -s by ring, abs_neg, abs_of_pos hs0]
    exact le_rfl
  have hlast : v.b y (v.centeredFiltrationLift w) - radialNorm y * (s * radialNorm x) ≤ v.b y (v.centeredFiltrationLift (x ⊞₂ u)) := by
    have hAuxiliaryUpperBound := (v.centered_lift_metric_and_slope (x ⊞₂ u) (x ⊞₂ u)).2.1
    have h := (abs_le.mp (abs_lift_pairing_error_le v hy hvw hAuxiliaryUpperBound)).2
    have hSubgradBound := (v.centered_lift_metric_and_slope w (x ⊞₂ u)).1
    rw [center_eq_self_of_slope_moment_zero hCombinedMembership, center_eq_self_of_slope_moment_zero hBoxSumMomentZero] at hSubgradBound
    have := mul_le_mul_of_nonneg_left (hSubgradBound.trans hwu) hny
    linarith
  have hDigitModelDistBound : conePairing y u ≤ s * v.b y (v.centeredFiltrationLift (t • u)) := by
    have h1 : conePairing y u = s * (t * conePairing y u) := by rw [← mul_assoc, mul_comm s, scalarExtensionGaloisAction, one_mul]
    rw [h1]
    exact mul_le_mul_of_nonneg_left hTailIndexCondition hs0.le
  linarith

/-- The radial norm and integrated degree defect bound the deviation from the interpolating geodesic. -/
theorem dist_lift_geodesic_le_of_defect {y x u} (hy : y.slopeMoment = 0) (hx : x.slopeMoment = 0) (hu : u.slopeMoment = 0) :
    v.b y (v.centeredFiltrationLift x) + conePairing y u - radialNorm y * √(2 * integratedDegreeDefect v u x) ≤ v.b y (v.centeredFiltrationLift (x ⊞₂ u)) := by
  have hcont : Continuous fun s : ℝ ↦ (1 - s) * v.b y (v.centeredFiltrationLift x) + conePairing y u -
      radialNorm y * √(radialNorm x ^ 2 * s + 2 * integratedDegreeDefect v u x) - radialNorm y * (s * radialNorm x) := by fun_prop
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hEventuallyLocal : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), (1 - s) * v.b y (v.centeredFiltrationLift x) + conePairing y u -
      radialNorm y * √(radialNorm x ^ 2 * s + 2 * integratedDegreeDefect v u x) - radialNorm y * (s * radialNorm x) ≤ v.b y (v.centeredFiltrationLift (x ⊞₂ u)) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    exact cone_pairing_le_of_degree_defect v hy hx hu hs.1 hs.2.le
  have h := le_of_tendsto hlim hEventuallyLocal
  have h0 : (1 - 0) * v.b y (v.centeredFiltrationLift x) + conePairing y u - radialNorm y * √(radialNorm x ^ 2 * 0 + 2 * integratedDegreeDefect v u x) -
      radialNorm y * (0 * radialNorm x) = v.b y (v.centeredFiltrationLift x) + conePairing y u - radialNorm y * √(2 * integratedDegreeDefect v u x) := by
    rw [mul_zero, zero_add, zero_mul, mul_zero, sub_zero, sub_zero, one_mul]
  rw [h0] at h
  exact h

theorem centered_lift_ray_pairing_bound (y u : ValuedFiltration 𝔏) (t : ℝ≥0) :
    dist (t • (y ⊞₂ u)) ((2 * t) • y) ^ 2 ≤ (t : ℝ) ^ 2 * dist y u ^ 2 := by
  have h1 := dist_sq_eq_norm_sq_sub_pairing (t • (y ⊞₂ u)) ((2 * t) • y)
  rw [radial_norm_smul, radial_norm_smul, cone_pairing_smul_smul, mul_pow, mul_pow, radial_norm_sq_box] at h1
  have h2 := pairing_sum_le_pairing_box y y u
  rw [cone_pairing_self] at h2
  have h3 : conePairing (y ⊞₂ u) y = conePairing y (y ⊞₂ u) := cone_pairing_comm _ _
  have h4 := dist_sq_eq_norm_sq_sub_pairing y u
  have ht := t.2
  push_cast at h1
  rw [h1, h4, h3]
  nlinarith [mul_nonneg (mul_nonneg ht ht) (sub_nonneg.mpr h2)]

theorem lift_dist_bound_of_pairing_control (y u : ValuedFiltration 𝔏) (t : ℝ≥0) :
    dist (t • (y ⊞₂ u)) ((2 * t) • u) ^ 2 ≤ (t : ℝ) ^ 2 * dist y u ^ 2 := by
  have h := centered_lift_ray_pairing_bound u y t
  rwa [cone_box_comm u y, dist_comm u y] at h

/-- The two endpoint bounds force the squared distance from the midpoint to vanish. -/
theorem dist_midpoint_sq_le_zero_of_bounds {X P Q T D : ℝ} (h : X ≤ (1 - 1 / 2) * P + 1 / 2 * Q - 1 / 2 * (1 - 1 / 2) * (2 * T * D) ^ 2)
    (hP : P ≤ T ^ 2 * D ^ 2) (hQ : Q ≤ T ^ 2 * D ^ 2) : X ≤ 0 := by
  nlinarith

theorem cone_pairing_le_of_midpoint_bound {M A₁ A₂ N T a b c D w b₁ b₂ : ℝ}
    (hnp : M ≤ (1 - 1 / 2) * A₁ + 1 / 2 * A₂ - 1 / 2 * (1 - 1 / 2) * (2 * T * D) ^ 2)
    (h₁ : A₁ ≤ N + (2 * T * a) ^ 2 - 2 * (2 * T * b₁)) (h₂ : A₂ ≤ N + (2 * T * b) ^ 2 - 2 * (2 * T * b₂))
    (hD : D ^ 2 = a ^ 2 + b ^ 2 - 2 * c) (hW : w ^ 2 = a ^ 2 + b ^ 2 + 2 * c) :
    M ≤ N + T ^ 2 * w ^ 2 - 2 * T * (b₁ + b₂) := by
  nlinarith

theorem radial_norm_le_of_lift_dist {r d N t B S : ℝ} (hr : 0 < r) (h1 : (t * r ^ 2 - B) ^ 2 ≤ (r * d) ^ 2)
    (tagInvariantSpliceProduct : d ^ 2 ≤ N ^ 2 + t ^ 2 * r ^ 2 - 2 * t * S) : 2 * t * (S - B) ≤ N ^ 2 := by
  have hSpliceProductScaledBound := mul_le_mul_of_nonneg_left tagInvariantSpliceProduct (sq_nonneg r)
  have h2 : r ^ 2 * (2 * t * (S - B)) ≤ r ^ 2 * N ^ 2 := by nlinarith [sq_nonneg B]
  exact le_of_mul_le_mul_left h2 (by positivity)

open ValuedFiltration in
theorem scaled_lift_dist_le_of_radial_bound {y u : ValuedFiltration 𝔏} (hy : y.slopeMoment = 0) (hu : u.slopeMoment = 0)
    (hiso : ∀ t : ℝ≥0, dist (v.centeredFiltrationLift (t • y)) (v.centeredFiltrationLift (t • u)) = t * dist y u) {n : v.T.toShiftedLatticeSystem.X}
    (hn : v.integerMatrixDegreeDefect n = 0) (t : ℝ≥0) (ht : 0 < t)
    (hA : radialNorm (y ⊞₂ u) * dist n ShiftedLatticeFiltration.o ≤ t * radialNorm (y ⊞₂ u) ^ 2) :
    2 * t * (v.b y n + v.b u n - v.b (y ⊞₂ u) n) ≤ dist n ShiftedLatticeFiltration.o ^ 2 := by
  set w := y ⊞₂ u with hTransportedTermDef
  have hw : w.slopeMoment = 0 := by rw [hTransportedTermDef, slope_moment_box_add, hy, hu, add_zero]
  have hm : (t • w).slopeMoment = 0 := by rw [slope_moment_smul, hw, mul_zero]
  have ha : ((2 * t) • y).slopeMoment = 0 := by rw [slope_moment_smul, hy, mul_zero]
  have ha' : ((2 * t) • u).slopeMoment = 0 := by rw [slope_moment_smul, hu, mul_zero]
  have hStructureIdentity := ht
  set first_value_bound_pos := dist y u
  set a := v.centeredFiltrationLift ((2 * t) • y)
  set a' := v.centeredFiltrationLift ((2 * t) • u)
  set m := v.centeredFiltrationLift (t • w)
  have hLeftScaleBound : dist m a ^ 2 ≤ (t : ℝ) ^ 2 * first_value_bound_pos ^ 2 := by
    have h := (v.centered_lift_metric_and_slope (t • w) ((2 * t) • y)).1
    rw [center_eq_self_of_slope_moment_zero hm, center_eq_self_of_slope_moment_zero ha] at h
    exact (pow_le_pow_left₀ dist_nonneg h 2).trans (centered_lift_ray_pairing_bound y u t)
  have hMidpointDistRightSqLe : dist m a' ^ 2 ≤ (t : ℝ) ^ 2 * first_value_bound_pos ^ 2 := by
    have h := (v.centered_lift_metric_and_slope (t • w) ((2 * t) • u)).1
    rw [center_eq_self_of_slope_moment_zero hm, center_eq_self_of_slope_moment_zero ha'] at h
    exact (pow_le_pow_left₀ dist_nonneg h 2).trans (lift_dist_bound_of_pairing_control y u t)
  have hLevelLe : dist a a' = 2 * t * first_value_bound_pos := by
    have h := hiso (2 * t)
    push_cast at h
    exact h
  have hMidpointCalculation : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  set p := geodesicInterpolate a a' (1 / 2)
  have hmp : dist m p = 0 := by
    have h := dist_sq_geodesic_interpolate_le a a' m hMidpointCalculation
    rw [hLevelLe] at h
    have h0 := dist_midpoint_sq_le_zero_of_bounds h hLeftScaleBound hMidpointDistRightSqLe
    have hsq := le_antisymm h0 (sq_nonneg _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
  have hMidpointEqComparisonPoint := dist_eq_zero.mp hmp
  have hnp := dist_sq_geodesic_interpolate_le a a' n hMidpointCalculation
  rw [show geodesicInterpolate a a' (1 / 2) = m from hMidpointEqComparisonPoint.symm, hLevelLe] at hnp
  have hba := (v.centered_lift_pairing_and_dist_bounds ((2 * t) • y) ((2 * t) • y)).2 n hn
  have hScaledDirectionLiftDistBound := (v.centered_lift_pairing_and_dist_bounds ((2 * t) • u) ((2 * t) • u)).2 n hn
  have hby : v.b ((2 * t) • y) n = (2 * t : ℝ≥0) * v.b y n := by
    have := v.busemann_scale_translate (2 * t) 0 y n
    rwa [translate_levels_zero] at this
  have hbu : v.b ((2 * t) • u) n = (2 * t : ℝ≥0) * v.b u n := by
    have := v.busemann_scale_translate (2 * t) 0 u n
    rwa [translate_levels_zero] at this
  rw [center_eq_self_of_slope_moment_zero ha, radial_norm_smul, hby] at hba
  rw [center_eq_self_of_slope_moment_zero ha', radial_norm_smul, hbu] at hScaledDirectionLiftDistBound
  push_cast at hba hScaledDirectionLiftDistBound
  have hD0 := dist_sq_eq_norm_sq_sub_pairing y u
  have hW := radial_norm_sq_box y u
  rw [← hTransportedTermDef] at hW
  have tagInvariantSpliceProduct := cone_pairing_le_of_midpoint_bound hnp hba hScaledDirectionLiftDistBound hD0 hW
  have hvm := (v.centered_lift_metric_and_slope (t • w) (t • w)).2.1
  have hAbsLiftPairingErrorBound := abs_lift_pairing_error_le v hw hn hvm
  have hLiftSelfPairingComparison := (v.centered_lift_pairing_and_dist_bounds w (t • w)).1
  rw [center_eq_self_of_slope_moment_zero hw, center_eq_self_of_slope_moment_zero hm, cone_pairing_smul_right, cone_pairing_self] at hLiftSelfPairingComparison
  have BinaryResidueField : (t : ℝ) * radialNorm w ^ 2 - v.b w n ≤ radialNorm w * dist n m := by
    have := (abs_le.mp hAbsLiftPairingErrorBound).1
    linarith
  have hWeightedComparison := v.abs_busemann_le_norm_mul_dist w n
  rw [center_eq_self_of_slope_moment_zero hw] at hWeightedComparison
  have hr0 := radial_norm_nonneg w
  have hDenominatorCondition : 0 ≤ dist n m := dist_nonneg
  rcases hr0.lt_or_eq with hr | hr
  · have hSupportingCondition : 0 ≤ (t : ℝ) * radialNorm w ^ 2 - v.b w n := by
      have := (abs_le.mp hWeightedComparison).2
      linarith
    have h1 := pow_le_pow_left₀ hSupportingCondition BinaryResidueField 2
    exact radial_norm_le_of_lift_dist hr h1 tagInvariantSpliceProduct
  · have hB : v.b w n = 0 := by
      rw [← hr, zero_mul] at hWeightedComparison
      exact abs_nonpos_iff.mp hWeightedComparison
    rw [← hr] at tagInvariantSpliceProduct
    rw [hB]
    nlinarith [sq_nonneg (dist n m)]

theorem centered_lift_pairing_of_ray_bounds {y u : ValuedFiltration 𝔏} (hy : y.slopeMoment = 0) (hu : u.slopeMoment = 0)
    (hiso : ∀ t : ℝ≥0, dist (v.centeredFiltrationLift (t • y)) (v.centeredFiltrationLift (t • u)) = t * dist y u) {n : v.T.toShiftedLatticeSystem.X}
    (hn : v.integerMatrixDegreeDefect n = 0) : v.b y n + v.b u n ≤ v.b (y ⊞₂ u) n := by
  by_contra hlt
  push_neg at hlt
  set δ := v.b y n + v.b u n - v.b (y ⊞₂ u) n with hδ
  have total_error_nonneg : 0 < δ := by rw [hδ]; linarith
  set N := dist n ShiftedLatticeFiltration.o
  set r := radialNorm (y ⊞₂ u)
  have hScalarNeZero : 0 ≤ N := dist_nonneg
  have hr0 : 0 ≤ r := radial_norm_nonneg _
  set T : ℝ := N / r + N ^ 2 / δ + 1
  have hSummationOrLowerBound : 1 ≤ T := by
    have := div_nonneg hScalarNeZero hr0
    have := div_nonneg (sq_nonneg N) total_error_nonneg.le
    linarith
  have hTargetNonzero : (0 : ℝ) ≤ T := by linarith
  have hA : r * N ≤ T * r ^ 2 := by
    rcases hr0.lt_or_eq with hr | hr
    · have h1 : N / r * r ^ 2 = r * N := by field_simp
      have h2 : 0 ≤ (N ^ 2 / δ + 1) * r ^ 2 := by
        have := div_nonneg (sq_nonneg N) total_error_nonneg.le
        positivity
      nlinarith
    · rw [← hr]; simp
  have hPrimaryStepRepresentation := scaled_lift_dist_le_of_radial_bound v hy hu hiso hn ⟨T, hTargetNonzero⟩ (by show (0 : ℝ) < T; linarith) hA
  change 2 * T * δ ≤ N ^ 2 at hPrimaryStepRepresentation
  have hNormSqDivMulCancel : N ^ 2 / δ * δ = N ^ 2 := by field_simp
  have : 2 * T * δ ≥ 2 * (N ^ 2 / δ + 1) * δ := by
    have := mul_nonneg (div_nonneg hScalarNeZero hr0) total_error_nonneg.le
    nlinarith
  nlinarith [sq_nonneg N]

open ShiftedLatticeFiltration in
/-- The centered lift agrees with geodesic interpolation on the scaled segment under the stated bounds. -/
theorem centered_lift_eq_on_scaled_segment {x u u' : ValuedFiltration 𝔏} (hx : x.slopeMoment = 0) (hu : u.slopeMoment = 0) (hu' : u'.slopeMoment = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : dist (v.centeredFiltrationLift u) (v.centeredFiltrationLift u') = dist u u') (hip : conePairing x u + conePairing x u' = 0) :
    integratedDegreeDefect v u x = 0 ∧ dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift u) = dist x u := by
  have e1 := pairing_sum_le_pairing_box u u u'
  have e2 := pairing_sum_le_pairing_box u' u u'
  have hFirstDerivedBound := radial_norm_sq_box u u'
  rw [hsum, cone_pairing_zero_right] at e1 e2
  rw [hsum, radial_norm_zero] at hFirstDerivedBound
  rw [cone_pairing_self] at e1
  rw [cone_pairing_self, cone_pairing_comm u' u] at e2
  have r1 : radialNorm u ^ 2 = - conePairing u u' := by nlinarith
  have r2 : radialNorm u' ^ 2 = - conePairing u u' := by nlinarith
  have hD := dist_sq_eq_norm_sq_sub_pairing u u'
  have hMidpointCalculation : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  set p := geodesicInterpolate (v.centeredFiltrationLift u) (v.centeredFiltrationLift u') (1 / 2)
  have hInducedComparison : dist o p = 0 := by
    have h := dist_sq_geodesic_interpolate_le (v.centeredFiltrationLift u) (v.centeredFiltrationLift u') o hMidpointCalculation
    rw [dist_comm o (v.centeredFiltrationLift u), dist_comm o (v.centeredFiltrationLift u'), v.dist_centered_lift_origin, v.dist_centered_lift_origin,
      center_eq_self_of_slope_moment_zero hu, center_eq_self_of_slope_moment_zero hu', hiso] at h
    have h0 : dist o p ^ 2 ≤ 0 := by nlinarith
    have hsq := le_antisymm h0 (sq_nonneg _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
  have hpo := (dist_eq_zero.mp hInducedComparison).symm
  have hGeodesicComparison := dist_sq_geodesic_interpolate_le (v.centeredFiltrationLift u) (v.centeredFiltrationLift u') (v.centeredFiltrationLift x) hMidpointCalculation
  rw [show geodesicInterpolate (v.centeredFiltrationLift u) (v.centeredFiltrationLift u') (1 / 2) = o from hpo, v.dist_centered_lift_origin, center_eq_self_of_slope_moment_zero hx, hiso] at hGeodesicComparison
  have hs' : dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift u') ^ 2 ≤ dist x u' ^ 2 := by
    have h := (v.centered_lift_metric_and_slope x u').1
    rw [center_eq_self_of_slope_moment_zero hx, center_eq_self_of_slope_moment_zero hu'] at h
    exact pow_le_pow_left₀ dist_nonneg h 2
  have hs : dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift u) ≤ dist x u := by
    have h := (v.centered_lift_metric_and_slope x u).1
    rwa [center_eq_self_of_slope_moment_zero hx, center_eq_self_of_slope_moment_zero hu] at h
  have hxu := dist_sq_eq_norm_sq_sub_pairing x u
  have hConeDistSqPairingFormula := dist_sq_eq_norm_sq_sub_pairing x u'
  have hUniformPointwiseBound : dist x u ^ 2 ≤ dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift u) ^ 2 := by nlinarith
  have heq : dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift u) = dist x u := by
    have h0 : 0 ≤ dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift u) := dist_nonneg
    have h1 : 0 ≤ dist x u := dist_nonneg
    nlinarith [sq_nonneg (dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift u) - dist x u)]
  refine ⟨?_, heq⟩
  have hb := (v.centered_lift_pairing_and_dist_bounds u u).2 (v.centeredFiltrationLift x) (v.centered_lift_metric_and_slope x x).2.1
  rw [v.dist_centered_lift_origin, center_eq_self_of_slope_moment_zero hx, center_eq_self_of_slope_moment_zero hu, heq] at hb
  have hnn := reduction_rank_gain_nonneg v hu hx
  have hc := cone_pairing_comm x u
  unfold integratedDegreeDefect at hnn ⊢
  apply le_antisymm _ hnn
  nlinarith

theorem lift_midpoint_eq_of_dist_bounds {x u u' : ValuedFiltration 𝔏} (hx : x.slopeMoment = 0) (hu : u.slopeMoment = 0) (hu' : u'.slopeMoment = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : ∀ t : ℝ≥0, dist (v.centeredFiltrationLift (t • u)) (v.centeredFiltrationLift (t • u')) = t * dist u u')
    (hip : conePairing x u + conePairing x u' = 0) :
    integratedDegreeDefect v u x = 0 ∧ dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift u) = dist x u := by
  have h1 := hiso 1
  simp only [one_smul, NNReal.coe_one, one_mul] at h1
  exact centered_lift_eq_on_scaled_segment v hx hu hu' hsum h1 hip

open ValuedFiltration in
/-- Zero slope moments allow a comparison of the lifts of convolved filtrations. -/
theorem centered_box_lift_comparison {x u u' : ValuedFiltration 𝔏} (hx : x.slopeMoment = 0) (hu : u.slopeMoment = 0) (hu' : u'.slopeMoment = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : ∀ t : ℝ≥0, dist (v.centeredFiltrationLift (t • u)) (v.centeredFiltrationLift (t • u')) = t * dist u u')
    (hip : conePairing x u + conePairing x u' = 0) {n} (hn : v.integerMatrixDegreeDefect n = 0) :
    v.b x n + v.b u n ≤ v.b (x ⊞₂ u) n := by
  refine centered_lift_pairing_of_ray_bounds v hx hu (fun t ↦ ?_) hn
  have htx : (t • x).slopeMoment = 0 := by rw [slope_moment_smul, hx, mul_zero]
  have htu : (t • u).slopeMoment = 0 := by rw [slope_moment_smul, hu, mul_zero]
  have hScaledDirectionMomentZero : (t • u').slopeMoment = 0 := by rw [slope_moment_smul, hu', mul_zero]
  have hs : t • u ⊞₂ t • u' = 0 := by rw [← smul_box_distrib, hsum, smul_cone_origin]
  have hi : dist (v.centeredFiltrationLift (t • u)) (v.centeredFiltrationLift (t • u')) = dist (t • u) (t • u') := by
    rw [hiso t, dist_scale_cone_points]
  have hp : conePairing (t • x) (t • u) + conePairing (t • x) (t • u') = 0 := by
    rw [cone_pairing_smul_smul, cone_pairing_smul_smul, ← mul_add, hip, mul_zero]
  rw [(centered_lift_eq_on_scaled_segment v htx htu hScaledDirectionMomentZero hs hi hp).2, dist_scale_cone_points]

/-- The centered lift gives a pairing bound for filtrations with zero slope moment. -/
theorem centered_lift_pairing_bound {x u u' y : ValuedFiltration 𝔏} (hx : x.slopeMoment = 0) (hu : u.slopeMoment = 0) (hu' : u'.slopeMoment = 0) (hy : y.slopeMoment = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : ∀ t : ℝ≥0, dist (v.centeredFiltrationLift (t • u)) (v.centeredFiltrationLift (t • u')) = t * dist u u')
    (hip : conePairing x u + conePairing x u' = 0) :
    v.b y (v.centeredFiltrationLift x) + conePairing y u ≤ v.b y (v.centeredFiltrationLift (x ⊞₂ u)) := by
  have h0 := (lift_midpoint_eq_of_dist_bounds v hx hu hu' hsum hiso hip).1
  have h := dist_lift_geodesic_le_of_defect v hy hx hu
  rw [h0, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h
  exact h

open Shukta MetricCone Shukta.DigitFiltrations

open Finset in
theorem norm_move_eq_of_disjoint_support {p : IndexedPartitionFiltration RichIndex} {I} (hp : p.IsSupportedFiltration I) J B (hIB : I ⊆ B) :
    ∃ (g : DigitRenamingGroup) (J' : Finset RichIndex), Disjoint J' (B ∪ J) ∧ Renaming g.1 (J ∪ J') ∧
      (p.move g.1).IsSupportedFiltration ((I \ J) ∪ J') := by
  obtain ⟨σ, hσ1, -, hd, hfix⟩ := RenamingPerm.exists_disjoint_label_involution J B
  have hs := fun n ↦ by
    show (σ n).1 + 2 = n.1 + 2
    rw [hσ1]
  have hRenamingOnPairSupport := RenamingPerm.renaming_coordPermAction hs hfix
  refine ⟨⟨RenamingPerm.coordPermAction σ hs, ⟨_, hRenamingOnPairSupport⟩⟩, J.image σ, hd, hRenamingOnPairSupport, ?_⟩
  have hConjugatedMem := hp.move (RenamingPerm.coordPartition_move_coordPerm hs I) (RenamingPerm.complCoord_move_coordPerm hs I)
  refine hConjugatedMem.isSupported_subset_mono ?_
  intro m hm
  rw [mem_image] at hm
  obtain ⟨n, hnI, rfl⟩ := hm
  by_cases hIndexInMovedBlock : n ∈ J
  · exact mem_union_right _ (mem_image_of_mem σ hIndexInMovedBlock)
  · have hn' : n ∉ J.image σ := fun h ↦
      disjoint_left.mp hd h (mem_union_left _ (hIB hnI))
    rw [hfix n (by simp [hIndexInMovedBlock, hn'])]
    exact mem_union_left _ (mem_sdiff.mpr ⟨hnI, hIndexInMovedBlock⟩)

variable {A : ArithmeticShukta}



end ShuktaAnalysis
open Filter Topology
namespace ShuktaAnalysis
open Shukta MetricCone CompleteCAT0Space

variable {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏)

theorem radial_norm_bound_of_scale {x u : ValuedFiltration 𝔏} (hx : x.slopeMoment = 0) (hu : u.slopeMoment = 0) (hu0 : u ≠ 0)
    (h : integratedDegreeDefect v u x = 0) {T : ℝ≥0} (hTargetNonzero : 0 < T) (hT : radialNorm x ≤ T * radialNorm u) :
    dist x (T • u) ^ 2 - dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift (T • u)) ^ 2 ≤ radialNorm x ^ 2 := by
  have hTimePowLeVolume : (T • u).slopeMoment = 0 := by rw [ValuedFiltration.slope_moment_smul, hu, mul_zero]
  have hn := lt_of_le_of_ne (radial_norm_nonneg u) (fun h0 ↦ hu0 (radial_norm_eq_zero_iff.mp h0.symm))
  have hTimeScalePos : (0 : ℝ) < T := hTargetNonzero
  have hKeyWidthBound : v.b u (v.centeredFiltrationLift (T • u)) = T * radialNorm u ^ 2 := by
    have h1 := v.busemann_scale_translate T 0 u (v.centeredFiltrationLift (T • u))
    rw [ValuedFiltration.translate_levels_zero, radial_norm_center_le v hTimePowLeVolume, radial_norm_smul] at h1
    have h2 : (T : ℝ) * v.b u (v.centeredFiltrationLift (T • u)) = (T : ℝ) * (T * radialNorm u ^ 2) := by rw [← h1]; ring
    exact mul_left_cancel₀ hTimeScalePos.ne' h2
  have hbx : v.b u (v.centeredFiltrationLift x) = conePairing u x := by unfold integratedDegreeDefect at h; linarith
  have hl := abs_lift_pairing_error_le v hu (v.centered_lift_metric_and_slope x x).2.1 (v.centered_lift_metric_and_slope (T • u) (T • u)).2.1
  rw [hbx, hKeyWidthBound] at hl
  have hA := (abs_le.mp hl).1
  have hcs := le_trans (le_abs_self _) (abs_cone_pairing_le_mul_norm u x)
  have hB : 0 ≤ (T : ℝ) * radialNorm u ^ 2 - conePairing u x := by nlinarith [radial_norm_nonneg x]
  have hD : dist x (T • u) ^ 2 = radialNorm x ^ 2 + (T : ℝ) ^ 2 * radialNorm u ^ 2 - 2 * T * conePairing u x := by
    rw [dist_sq_eq_norm_sq_sub_pairing, radial_norm_smul, cone_pairing_smul_right, cone_pairing_comm x u]; ring
  have hAB : (T : ℝ) * radialNorm u ^ 2 - conePairing u x ≤ radialNorm u * dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift (T • u)) := by linarith
  have hsq := mul_self_le_mul_self hB hAB
  have key : radialNorm u ^ 2 * ((T : ℝ) ^ 2 * radialNorm u ^ 2 - 2 * T * conePairing u x) ≤
      radialNorm u ^ 2 * dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift (T • u)) ^ 2 := by
    nlinarith [sq_nonneg (conePairing u x)]
  have hRelativeRankComparison := le_of_mul_le_mul_left key (by positivity)
  rw [hD]
  linarith

open ValuedFiltration in
/-- A scaled comparison point satisfies the radial norm bound used in the distance estimate. -/
theorem exists_scaled_comparison_point {x u : ValuedFiltration 𝔏} (hx : x.slopeMoment = 0) (hu : u.slopeMoment = 0) (hu0 : u ≠ 0)
    (h : integratedDegreeDefect v u x = 0) {T : ℝ} (hSummationOrLowerBound : 1 ≤ T) (hT : radialNorm x ≤ T * radialNorm u) :
    dist (v.centeredFiltrationLift (geodesicInterpolate x (T.toNNReal • u) T⁻¹)) (geodesicInterpolate (v.centeredFiltrationLift x) (v.centeredFiltrationLift (T.toNNReal • u)) T⁻¹) ^ 2 ≤
      T⁻¹ * radialNorm x ^ 2 := by
  have hTargetNonzero : (0 : ℝ) < T := by linarith
  have hEntryOrPresentationBound := Real.coe_toNNReal T hTargetNonzero.le
  have hs : T⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hTargetNonzero.le, inv_le_one_of_one_le₀ hSummationOrLowerBound⟩
  have hTimePowLeVolume : (T.toNNReal • u).slopeMoment = 0 := by rw [slope_moment_smul, hu, mul_zero]
  have hg : (geodesicInterpolate x (T.toNNReal • u) T⁻¹).slopeMoment = 0 := by
    rw [geodesic_interpolate_eq_box _ _ hs, slope_moment_box_add, slope_moment_smul, slope_moment_smul, hx, hTimePowLeVolume]; ring
  have hGeodesicComparison := dist_sq_geodesic_interpolate_le (v.centeredFiltrationLift x) (v.centeredFiltrationLift (T.toNNReal • u)) (v.centeredFiltrationLift (geodesicInterpolate x (T.toNNReal • u) T⁻¹)) hs
  have h1 : dist (v.centeredFiltrationLift (geodesicInterpolate x (T.toNNReal • u) T⁻¹)) (v.centeredFiltrationLift x) ≤ T⁻¹ * dist x (T.toNNReal • u) := by
    have := (v.centered_lift_metric_and_slope (geodesicInterpolate x (T.toNNReal • u) T⁻¹) x).1
    rw [center_eq_self_of_slope_moment_zero hg, center_eq_self_of_slope_moment_zero hx, dist_comm (geodesicInterpolate x (T.toNNReal • u) T⁻¹) x,
      dist_left_geodesic_interpolate _ _ hs] at this
    exact this
  have h2 : dist (v.centeredFiltrationLift (geodesicInterpolate x (T.toNNReal • u) T⁻¹)) (v.centeredFiltrationLift (T.toNNReal • u)) ≤
      (1 - T⁻¹) * dist x (T.toNNReal • u) := by
    have := (v.centered_lift_metric_and_slope (geodesicInterpolate x (T.toNNReal • u) T⁻¹) (T.toNNReal • u)).1
    rw [center_eq_self_of_slope_moment_zero hg, center_eq_self_of_slope_moment_zero hTimePowLeVolume, dist_geodesic_interpolate_right _ _ hs] at this
    exact this
  have profile_gap_bounds := radial_norm_bound_of_scale v hx hu hu0 h (T := T.toNNReal) (Real.toNNReal_pos.mpr hTargetNonzero)
    (by rw [hEntryOrPresentationBound]; exact hT)
  have hSecondConstraint := mul_self_le_mul_self dist_nonneg h1
  have hSecondaryRatePos := mul_self_le_mul_self dist_nonneg h2
  have hs1 := sub_nonneg.mpr hs.2
  have hss := mul_nonneg hs.1 hs1
  have hInverseTransformScore := mul_le_mul_of_nonneg_left profile_gap_bounds hss
  have hA := mul_le_mul_of_nonneg_left hSecondConstraint hs1
  have hC := mul_le_mul_of_nonneg_left hSecondaryRatePos hs.1
  have hx2 : 0 ≤ T⁻¹ * T⁻¹ * radialNorm x ^ 2 := by positivity
  nlinarith

open ValuedFiltration in
/-- Pairing estimates bound the distance in the centered convolution comparison. -/
theorem centered_box_dist_le_of_pairing_bounds {p p' u : ValuedFiltration 𝔏} (hp : p.slopeMoment = 0) (hp' : p'.slopeMoment = 0) (hu : u.slopeMoment = 0)
    (h : integratedDegreeDefect v u p = 0) (h' : integratedDegreeDefect v u p' = 0) :
    dist (v.centeredFiltrationLift (p ⊞₂ u)) (v.centeredFiltrationLift (p' ⊞₂ u)) ≤ dist (v.centeredFiltrationLift p) (v.centeredFiltrationLift p') := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [box_zero_right, box_zero_right]
  have hn := lt_of_le_of_ne (radial_norm_nonneg u) (fun h0 ↦ hu0 (radial_norm_eq_zero_iff.mp h0.symm))
  have hbound : ∀ {x : ValuedFiltration 𝔏}, x.slopeMoment = 0 → integratedDegreeDefect v u x = 0 → ∀ T : ℝ, 1 ≤ T → radialNorm x ≤ T * radialNorm u →
      dist (v.centeredFiltrationLift (x ⊞₂ u)) (geodesicInterpolate (v.centeredFiltrationLift x) (v.centeredFiltrationLift (T.toNNReal • u)) T⁻¹) ≤ (T⁻¹ + √(T⁻¹)) * radialNorm x := by
    intro x hx hd T hSummationOrLowerBound hT
    have hTargetNonzero : (0 : ℝ) < T := by linarith
    have hs : T⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hTargetNonzero.le, inv_le_one_of_one_le₀ hSummationOrLowerBound⟩
    have hProductEstimate : T⁻¹.toNNReal * T.toNNReal = 1 := by
      apply NNReal.eq
      rw [NNReal.coe_mul, Real.coe_toNNReal _ hs.1, Real.coe_toNNReal _ hTargetNonzero.le, NNReal.coe_one]
      exact inv_mul_cancel₀ hTargetNonzero.ne'
    have hGeomOrGeodesic : geodesicInterpolate x (T.toNNReal • u) T⁻¹ = (1 - T⁻¹).toNNReal • x ⊞₂ u := by
      rw [geodesic_interpolate_eq_box _ _ hs, smul_smul, hProductEstimate, one_smul]
    have hLocalPairingEstimate := exists_scaled_comparison_point v hx hu hu0 hd hSummationOrLowerBound hT
    rw [hGeomOrGeodesic] at hLocalPairingEstimate
    have hc : ((1 - T⁻¹).toNNReal • x ⊞₂ u).slopeMoment = 0 := by
      rw [slope_moment_box_add, slope_moment_smul, hx, hu]; ring
    have hConvolutionClosed : (x ⊞₂ u).slopeMoment = 0 := by rw [slope_moment_box_add, hx, hu]; ring
    have h1 : dist (v.centeredFiltrationLift (x ⊞₂ u)) (v.centeredFiltrationLift ((1 - T⁻¹).toNNReal • x ⊞₂ u)) ≤ T⁻¹ * radialNorm x := by
      have := (v.centered_lift_metric_and_slope (x ⊞₂ u) ((1 - T⁻¹).toNNReal • x ⊞₂ u)).1
      rw [center_eq_self_of_slope_moment_zero hConvolutionClosed, center_eq_self_of_slope_moment_zero hc] at this
      refine this.trans ((dist_box_le_sum_dist _ _ _ _).trans ?_)
      rw [dist_self, add_zero]
      have hr := dist_smul_same_eq_abs_sub_mul (1 : ℝ≥0) (1 - T⁻¹).toNNReal x
      rw [one_smul, NNReal.coe_one, Real.coe_toNNReal _ (sub_nonneg.mpr hs.2),
        show (1 : ℝ) - (1 - T⁻¹) = T⁻¹ by ring, abs_of_nonneg hs.1] at hr
      rw [hr]
      exact le_rfl
    have h2 : dist (v.centeredFiltrationLift ((1 - T⁻¹).toNNReal • x ⊞₂ u)) (geodesicInterpolate (v.centeredFiltrationLift x) (v.centeredFiltrationLift (T.toNNReal • u)) T⁻¹) ≤
        √(T⁻¹) * radialNorm x := by
      have := Real.sqrt_le_sqrt hLocalPairingEstimate
      rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_mul hs.1, Real.sqrt_sq (radial_norm_nonneg x)] at this
    calc dist (v.centeredFiltrationLift (x ⊞₂ u)) (geodesicInterpolate (v.centeredFiltrationLift x) (v.centeredFiltrationLift (T.toNNReal • u)) T⁻¹)
        ≤ dist (v.centeredFiltrationLift (x ⊞₂ u)) (v.centeredFiltrationLift ((1 - T⁻¹).toNNReal • x ⊞₂ u)) +
          dist (v.centeredFiltrationLift ((1 - T⁻¹).toNNReal • x ⊞₂ u)) (geodesicInterpolate (v.centeredFiltrationLift x) (v.centeredFiltrationLift (T.toNNReal • u)) T⁻¹) :=
          dist_triangle _ _ _
      _ ≤ T⁻¹ * radialNorm x + √(T⁻¹) * radialNorm x := add_le_add h1 h2
      _ = (T⁻¹ + √(T⁻¹)) * radialNorm x := by ring
  have hNormEstimate : ∀ T : ℝ, max 1 (max (radialNorm p / radialNorm u) (radialNorm p' / radialNorm u)) ≤ T →
      dist (v.centeredFiltrationLift (p ⊞₂ u)) (v.centeredFiltrationLift (p' ⊞₂ u)) ≤
        dist (v.centeredFiltrationLift p) (v.centeredFiltrationLift p') + (T⁻¹ + √(T⁻¹)) * (radialNorm p + radialNorm p') := by
    intro T hT
    have hSummationOrLowerBound := le_trans (le_max_left _ _) hT
    have hTargetNonzero : (0 : ℝ) < T := by linarith
    have hs : T⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hTargetNonzero.le, inv_le_one_of_one_le₀ hSummationOrLowerBound⟩
    have hScaleCompareLongRatio : radialNorm p ≤ T * radialNorm u := by
      have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
      rwa [div_le_iff₀ hn] at this
    have hComparisonPointNormLeScaled : radialNorm p' ≤ T * radialNorm u := by
      have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
      rwa [div_le_iff₀ hn] at this
    have val_table_size_le_pow := hbound hp h T hSummationOrLowerBound hScaleCompareLongRatio
    have two_mul_denom_lt_pow := hbound hp' h' T hSummationOrLowerBound hComparisonPointNormLeScaled
    have first_block_card_le_two_pow_time := dist_geodesic_interpolate_le (v.centeredFiltrationLift p) (v.centeredFiltrationLift (T.toNNReal • u)) (v.centeredFiltrationLift p') (v.centeredFiltrationLift (T.toNNReal • u)) hs
    rw [dist_self, mul_zero, add_zero] at first_block_card_le_two_pow_time
    have hDenominatorCondition := dist_nonneg (x := v.centeredFiltrationLift p) (y := v.centeredFiltrationLift p')
    have hRepresentativeReconstruction := mul_nonneg hs.1 hDenominatorCondition
    calc dist (v.centeredFiltrationLift (p ⊞₂ u)) (v.centeredFiltrationLift (p' ⊞₂ u))
        ≤ dist (v.centeredFiltrationLift (p ⊞₂ u)) (geodesicInterpolate (v.centeredFiltrationLift p) (v.centeredFiltrationLift (T.toNNReal • u)) T⁻¹) +
          dist (geodesicInterpolate (v.centeredFiltrationLift p) (v.centeredFiltrationLift (T.toNNReal • u)) T⁻¹) (geodesicInterpolate (v.centeredFiltrationLift p') (v.centeredFiltrationLift (T.toNNReal • u)) T⁻¹) +
          dist (geodesicInterpolate (v.centeredFiltrationLift p') (v.centeredFiltrationLift (T.toNNReal • u)) T⁻¹) (v.centeredFiltrationLift (p' ⊞₂ u)) := dist_triangle4 _ _ _ _
      _ ≤ (T⁻¹ + √(T⁻¹)) * radialNorm p + (1 - T⁻¹) * dist (v.centeredFiltrationLift p) (v.centeredFiltrationLift p') +
          (T⁻¹ + √(T⁻¹)) * radialNorm p' := by
          rw [dist_comm (geodesicInterpolate (v.centeredFiltrationLift p') (v.centeredFiltrationLift (T.toNNReal • u)) T⁻¹) (v.centeredFiltrationLift (p' ⊞₂ u))]
          exact add_le_add (add_le_add val_table_size_le_pow first_block_card_le_two_pow_time) two_mul_denom_lt_pow
      _ ≤ dist (v.centeredFiltrationLift p) (v.centeredFiltrationLift p') + (T⁻¹ + √(T⁻¹)) * (radialNorm p + radialNorm p') := by nlinarith
  have hlim : Tendsto (fun T : ℝ ↦ dist (v.centeredFiltrationLift p) (v.centeredFiltrationLift p') + (T⁻¹ + √(T⁻¹)) * (radialNorm p + radialNorm p')) atTop
      (𝓝 (dist (v.centeredFiltrationLift p) (v.centeredFiltrationLift p'))) := by
    have h1 : Tendsto (fun T : ℝ ↦ T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h2 : Tendsto (fun T : ℝ ↦ √(T⁻¹)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp h1
      simpa [Function.comp_def, Real.sqrt_zero] using this
    have := ((h1.add h2).mul_const (radialNorm p + radialNorm p')).const_add (dist (v.centeredFiltrationLift p) (v.centeredFiltrationLift p'))
    simpa using this
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨_, hNormEstimate⟩)

end ShuktaAnalysis
end
open scoped NNReal BigOperators
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone

section Arith
variable {A} (d : ShuktaDegree A)












end Arith

theorem IsBoundedGridFiltration.mono' {L} [NormalizedCompleteValuedLattice L] {y : ValuedFiltration L} {δ R R' : ℝ} (h : IsBoundedGridFiltration y δ R) (hR : R ≤ R') :
    IsBoundedGridFiltration y δ R' := by
  have h' := HasBoundedSlopeRange.mono ⟨h.2.1, h.2.2⟩ hR
  exact ⟨h.1, h'.1, h'.2⟩

variable (w : ShuktaAnalyticData)



end ShuktaAnalysis
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone

variable {K : Type} [Field K] (W : FilteredSubspaceSystem K) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, DigitSampleSpace → Γ j}

open List in
/-- Collapses a nodup list box-convolution to a pair when the summand vanishes outside two indices. -/
theorem foldr_box_eq_pair_of_support_two {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {σ : Type} [DecidableEq σ]
    (u : σ → X) {i j} (hij : i ≠ j) (hu : ∀ k, k ≠ i → k ≠ j → u k = 0) :
    ∀ l : List σ, l.Nodup →
      (l.map u).foldr (· ⊞₂ ·) 0 = (if i ∈ l then u i else 0) ⊞₂ (if j ∈ l then u j else 0)
  | [], _ => by simp
  | a :: t, hl => by
    have ha := (nodup_cons.1 hl).1
    have ih := foldr_box_eq_pair_of_support_two u hij hu t (nodup_cons.1 hl).2
    simp only [map_cons, foldr_cons, mem_cons]
    rw [ih]
    by_cases hai : a = i
    · subst hai
      have hIndexCase := Ne.symm hij
      simp [ha, hIndexCase]
    · by_cases haj : a = j
      · subst haj
        have hia := Ne.symm hai
        simp only [ha, hia, false_or, if_false, true_or, if_true, box_zero_right]
        exact cone_box_comm _ _
      · have hia := Ne.symm hai
        have hIndexCase := Ne.symm haj
        simp [hu a hai haj, hia, hIndexCase]

open List in
/-- Shows that finite box convolution of splice configurations sums their weight vectors. -/
theorem finsetBox_spliceConfig_eq_sum (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (integerNodeProjectiveConv : IsIndependentDigitFamily Z) (hL : ∀ j, Loc (Z j)) {κ} s (τ : κ → ι → ℝ≥0) :
    finsetBoxFold s (fun i ↦ spliceConfig W Z (τ i)) = spliceConfig W Z (∑ i ∈ s, τ i) := by
  have h0 : spliceConfig W Z 0 = 0 := by simpa using spliceConfig_smul W (Z := Z) (0 : ℝ≥0) (0 : ι → ℝ≥0)
  have key : ∀ l : List κ, (l.map fun i ↦ spliceConfig W Z (τ i)).foldr (· ⊞₂ ·) 0 = spliceConfig W Z (l.map τ).sum := by
    intro l
    induction l with
    | nil => simp [h0]
    | cons a t ih => simp only [map_cons, foldr_cons, sum_cons, ih, discrete_window_support_bound W hK integerNodeProjectiveConv hL]
  unfold finsetBoxFold
  rw [key]
  congr 1
  exact Finset.sum_map_toList s τ

/-- Expresses the joint partition filtration of two distinct independent variables as a two-point splice configuration. -/
theorem partFiltration2_pair_eq_spliceConfig [DecidableEq ι] (integerNodeProjectiveConv : IsIndependentDigitFamily Z) (hL : ∀ j, Loc (Z j)) {i j} (hij : i ≠ j) :
    kernelPartitionFiltration W (commonRefinement (Z i) (Z j)) = spliceConfig W Z (Pi.single i 1 + Pi.single j 1) := by
  have hR : spliceConfig W Z (Pi.single i 1 + Pi.single j 1) = kernelPartitionFiltration W (Z i) ⊞₂ kernelPartitionFiltration W (Z j) := by
    unfold spliceConfig finsetBoxFold
    rw [foldr_box_eq_pair_of_support_two _ hij ?_ _ (Finset.nodup_toList _)]
    · simp [hij, Ne.symm hij]
    · intro k hki hkj
      simp [hki, hkj]
  rw [hR]
  obtain ⟨g, I, hd, hRenamedCoordinateSupport⟩ := integerNodeProjectiveConv.exists_disjoint_support_realization
  have key := (partition_joint_eq_box_of_indep (W := W) (indep_of_disjoint_coordinate_support (hRenamedCoordinateSupport i) (hRenamedCoordinateSupport j) (hd hij))).1
  have statusFlagWeight : renameDigits g (commonRefinement (Z i) (Z j)) = commonRefinement (renameDigits g (Z i)) (renameDigits g (Z j)) := rfl
  rw [← statusFlagWeight, ← smul_partitionFiltration g ((hL i).commonRefinement (hL j)), ← smul_partitionFiltration g (hL i), ← smul_partitionFiltration g (hL j), ← smul_box_eq] at key
  exact MulAction.injective g key

/-- Expresses the partition filtration of an injective subfamily of independent variables as a unit-weighted splice configuration. -/
theorem partFiltration2_comp_eq_spliceConfig [DecidableEq ι] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (integerNodeProjectiveConv : IsIndependentDigitFamily Z) (hL : ∀ j, Loc (Z j)) {κ} [Fintype κ]
    (e : κ → ι) (he : Function.Injective e) :
    kernelPartitionFiltration W (fun ω k ↦ Z (e k) ω) = spliceConfig W Z (∑ k, Pi.single (e k) 1) := by
  obtain ⟨g, I, hd, hRenamedCoordinateSupport⟩ := integerNodeProjectiveConv.exists_disjoint_support_realization
  have hReferenceIndependence := fun j ↦ (hL j).renameDigits g
  have hY := DigitProbabilityLemmas.independent_family_of_disjoint_support hRenamedCoordinateSupport hd
  have hTargetCompatibility :=
    DigitProbabilityLemmas.independent_family_of_disjoint_support (fun k ↦ hRenamedCoordinateSupport (e k)) fun a b hab ↦ hd (he.ne hab)
  have hDyadicSplitInd : kernelPartitionFiltration W (fun ω k ↦ renameDigits g (Z (e k)) ω) =
      spliceConfig W (fun j ↦ renameDigits g (Z j)) (∑ k, Pi.single (e k) 1) := by
    rw [← finsetBox_spliceConfig_eq_sum W hK hY hReferenceIndependence Finset.univ,
      (spliceConfig_one_eq_partitionFiltration W hTargetCompatibility fun k ↦ hReferenceIndependence (e k)).symm]
    simp only [spliceConfig_single_eq_smul]
    unfold spliceConfig
    simp
  have hFullFiltrationConvolution : kernelPartitionFiltration W (fun ω k ↦ renameDigits g (Z (e k)) ω) = g • kernelPartitionFiltration W (fun ω k ↦ Z (e k) ω) :=
    (smul_partitionFiltration g (Loc.indexedSubspaceProduct fun k ↦ hL (e k))).symm
  have hSpliceConfigEq : ∀ t : ι → ℝ≥0, spliceConfig W (fun j ↦ renameDigits g (Z j)) t = g • spliceConfig W Z t := by
    intro t
    unfold spliceConfig
    rw [smul_finset_box_fold]
    congr 1
    funext j
    rw [smul_comm, smul_partitionFiltration g (hL j)]
  refine MulAction.injective g ?_
  show g • _ = g • _
  rw [← hFullFiltrationConvolution, ← hSpliceConfigEq]
  exact hDyadicSplitInd


end ShuktaAnalysis
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone


/-- Shows that the partition filtration of any local random variable has zero mean. -/
theorem partitionFiltration2_mean_eq_zero {K} [Field K] (W : FilteredSubspaceSystem K) {Γ : Type} {Z : DigitSampleSpace → Γ} (h : Loc Z) :
    (kernelPartitionFiltration W Z).slopeMoment = 0 :=
  (W.realization_mean_zero_and_norm (kernel_partition_admissible_of_local h)).1




end ShuktaAnalysis
noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta MetricCone Shukta.DigitFiltrations

section Vars
variable {Γ Δ Θ : Type}

theorem residue_comparison_bound {Λ : Type} {Z₁ : DigitSampleSpace → Γ} {Z₂ : DigitSampleSpace → Δ} {Z₃ : DigitSampleSpace → Λ} (h : IsDeterminedBy Z₁ Z₂) (h' : IsDeterminedBy Z₂ Z₃) :
    IsDeterminedBy Z₁ Z₃ := fun ω ω' e ↦ h ω ω' (h' ω ω' e)

/-- Derives independence of Z from (B, D) from independence of Z from B and of (Z, B) from D. -/
theorem indep_pair_right_of_indep_pair_left {Z : DigitSampleSpace → Γ} {B : DigitSampleSpace → Δ} {D : DigitSampleSpace → Θ} (h : Indep Z B) (h' : Indep (commonRefinement Z B) D) :
    Indep Z (commonRefinement B D) :=
  (Indep.box_assoc_on_compatible_points (Z₁ := D) (Z₂ := Z) (Z₃ := B) h'.symm h).2.mono (DigitProbabilityLemmas.determined_by_refl Z)
    fun ω ω' e ↦ by
      simp only [commonRefinement, Prod.mk.injEq] at e ⊢
      exact ⟨e.2, e.1⟩

theorem indep_coordinate_digits_of_ne {σ} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)] [Fintype Θ]
    {T : ∀ α, DigitSampleSpace → Γ α} {G : DigitSampleSpace → Θ} (h : IsLocallyUniform (commonRefinement (fun ω α ↦ T α ω) G)) α :
    Indep (T α) (commonRefinement (fun ω (β : {β // β ≠ α}) ↦ T β ω) G) := by
  obtain ⟨hT, -, hTopPowFourLeG⟩ := locally_uniform_pair_iff.1 h
  have hs := DigitProbabilityLemmas.locally_uniform_comp_equiv hT (Equiv.piSplitAt α Γ)
  have hs' := hs
  refine indep_pair_right_of_indep_pair_left (locally_uniform_pair_iff.1 hs').2.2 (hTopPowFourLeG.mono ?_ (DigitProbabilityLemmas.determined_by_refl G))
  intro ω ω' e
  simp only [commonRefinement, Prod.mk.injEq]
  exact ⟨congrFun e α, funext fun β ↦ congrFun e β⟩

end Vars

theorem joint_coords_factors_through_union {Γ Δ Θ : Type} {Z₁ : DigitSampleSpace → Γ} {Z₂ : DigitSampleSpace → Δ} {Z : DigitSampleSpace → Θ} (h₁ : IsDeterminedBy Z₁ Z) (h₂ : IsDeterminedBy Z₂ Z) :
    IsDeterminedBy (commonRefinement Z₁ Z₂) Z := fun ω ω' e ↦ by
  simp only [commonRefinement, Prod.mk.injEq]
  exact ⟨h₁ ω ω' e, h₂ ω ω' e⟩

section Cone
variable {A : ArithmeticShukta}



variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, DigitSampleSpace → Γ α} {Θ : Type} {G : DigitSampleSpace → Θ}


end Cone

/-- Telescopes coordinatewise update lower bounds over a finite index set to bound ψ x₁ - ψ x₀. -/
theorem sum_increment_le_of_coord_update {σ : Type} [Fintype σ] [DecidableEq σ] {X : Type} (ψ : (σ → X) → ℝ) (x₀ x₁ : σ → X)
    (δ : σ → ℝ)
    (h : ∀ (S : Finset σ) (α : σ), α ∉ S → ψ (fun β ↦ if β ∈ S then x₁ β else x₀ β) + δ α ≤
      ψ (Function.update (fun β ↦ if β ∈ S then x₁ β else x₀ β) α (x₁ α))) :
    ψ x₀ + ∑ α, δ α ≤ ψ x₁ := by
  have key : ∀ S : Finset σ, ψ x₀ + ∑ α ∈ S, δ α ≤ ψ (fun β ↦ if β ∈ S then x₁ β else x₀ β) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert α S ha ih =>
      rw [Finset.sum_insert ha]
      have step := h S α ha
      have e : Function.update (fun β ↦ if β ∈ S then x₁ β else x₀ β) α (x₁ α) =
          fun β ↦ if β ∈ insert α S then x₁ β else x₀ β := by
        funext β
        by_cases hb : β = α
        · subst hb; simp
        · simp [hb]
      rw [e] at step
      linarith
  simpa using key Finset.univ

section PlacePairingUpdates
variable {A : ArithmeticShukta} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, DigitSampleSpace → Γ α} {Θ : Type}
  {G : DigitSampleSpace → Θ}








end PlacePairingUpdates

end ShuktaAnalysis
namespace ShuktaAnalysis
namespace ScalarQuotientBox
open Shukta Shukta.DigitFiltrations MeasureTheory

variable (P Ω : ℕ) {q D : ℕ}












theorem uniformEventProb_mono {A B : DigitSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : uniformEventProb A ≤ uniformEventProb B := by
  unfold uniformEventProb
  exact measureReal_mono (fun ω hω ↦ h ω hω)

theorem event_prob_or_le_add A B : uniformEventProb (fun ω ↦ A ω ∨ B ω) ≤ uniformEventProb A + uniformEventProb B := by
  unfold uniformEventProb
  rw [Set.setOf_or]
  exact measureReal_union_le _ _


end ScalarQuotientBox
open scoped NNReal
open Shukta MetricCone Shukta.DigitFiltrations

open Function Finset DigitBlock in
/-- Splits off the squared entropy contribution of an independent uniform component at an inserted projective node. -/
theorem radialNorm_sq_projConv_insert_indep {K : Type} [Field K] [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    [DecidableEq (OnePoint K)] {W : FilteredSubspaceSystem K} [W.IsDense] (N : Finset (OnePoint K)) (z : OnePoint K → DigitFiltration W.M) {w : OnePoint K}
    (hw : w ∉ N) {Γ₁ Γ Θ} [Fintype Γ] {T : DigitSampleSpace → Γ₁} {R : DigitSampleSpace → Γ} {Z₀ : DigitSampleSpace → Θ} (hT : Loc T) (hR : IsLocallyUniform R)
    (hi : Indep Z₀ R) (hfix : ∀ v ∈ N, IsFixedOverVariable Z₀ (z v)) (hTransportedInputIndependent : IsDeterminedBy T Z₀) (t : ℝ≥0) (s : OnePoint K) :
    radialNorm (projectiveConv p (insert w N) (update z w (t • kernelPartitionFiltration W T ⊞₂ t • kernelPartitionFiltration W R)) s) ^ 2 =
      radialNorm (projectiveConv p (insert w N) (update z w (t • kernelPartitionFiltration W T)) s) ^ 2 + (t : ℝ) ^ 2 * H R := by
  obtain ⟨B, hLiftCompatibility, hLiftComplementCompatibility⟩ := IsLocallyUniform.exists_lift_of_slice_tuple_mem_up hR hi.symm
  have hPreservedCondition : ValuedFiltration.IsOppositeFiltration (B.top W) (B.negateInput W) := by
    show B.top W ⊞₂ B.negateInput W = 0
    rw [cone_box_comm]
    exact FiniteDigitModels.block_complement_box_top_zero B
  have hnN : IsNonpositiveOnFixedPoints (B.top W) ∧ B.IsFinitelySupportedSubspace (B.top W) := ⟨(replication_bound (W := W) B).1, (finitely_supported_top (W := W) B).1⟩
  have hOppositeNonnegative : IsNonpositiveOnFixedPoints (B.negateInput W) ∧ B.IsFinitelySupportedSubspace (B.negateInput W) := ⟨(replication_bound (W := W) B).2, (finitely_supported_top (W := W) B).2⟩
  have hnR : B.top W = kernelPartitionFiltration W R := hLiftCompatibility.top
  have hoff : ∀ y : W.M.F, IsFixedOverVariable Z₀ y →
      ValuedFiltration.IsSplitAlongFiltration (B.top W) (B.negateInput W) y ∧ conePairing (B.top W) y = 0 ∧ conePairing (B.negateInput W) y = 0 :=
    fun y hy ↦ away_compatible_with_opposite hPreservedCondition hnN hOppositeNonnegative (IsFixedOverVariable.complCoordPartition hy hLiftComplementCompatibility)
  have hScaledPartFixedZ0 := (fixed_over_variable_is_closed_cone Z₀).1.smul t _ ((partitionFiltration_fixed_by_stabilizer (W := W) hT).mono hTransportedInputIndependent)
  have hUpdatedFamilyFixedZ0 : ∀ v ∈ insert w N, IsFixedOverVariable Z₀ (update z w (t • kernelPartitionFiltration W T) v) := by
    intro v statusFlagWeight
    rcases eq_or_ne v w with rfl | h
    · simpa using hScaledPartFixedZ0
    · rw [update_of_ne h]
      exact hfix v ((mem_insert.1 statusFlagWeight).resolve_left h)
  have hk :=
    fun v statusFlagWeight ↦ (hoff _ (hUpdatedFamilyFixedZ0 v statusFlagWeight)).1
  have hAllSublatticeElementsSplit := projective_conv_box_smul_common (p := p) (N := insert w N) (z := update z w (t • kernelPartitionFiltration W T)) (s := s) hPreservedCondition hk
    (fun v ↦ if v = w then t else 0)
  have hsum : ∑ v ∈ insert w N, (if v = w then t else 0) = t := by
    rw [sum_insert hw,
      sum_eq_zero (fun v statusFlagWeight ↦ ite_eq_right_iff.2 (fun h : v = w ↦ absurd (h ▸ statusFlagWeight) hw))]
    simp
  have hIndexedComparison : projectiveConv p (insert w N) (update z w (t • kernelPartitionFiltration W T ⊞₂ t • kernelPartitionFiltration W R)) s =
      projectiveConv p (insert w N) (fun v ↦ update z w (t • kernelPartitionFiltration W T) v ⊞₂ (if v = w then t else 0) • B.top W) s := by
    apply projective_conv_congr_nodes
    intro v _
    rcases eq_or_ne v w with rfl | h
    · simp [hnR]
    · simp [h]
  have hip : conePairing (projectiveConv p (insert w N) (update z w (t • kernelPartitionFiltration W T)) s) (B.top W) = 0 := by
    have hK := compatible_projective_conv (p := p) (N := insert w N) (z := update z w (t • kernelPartitionFiltration W T)) (s := s) hPreservedCondition hk
    have h1 := (hPreservedCondition.is_split_along_iff_pairing_sum_zero _).1 hK
    have hpos := sum_pairing_le_projective_conv (p := p) (N := insert w N) (z := update z w (t • kernelPartitionFiltration W T)) (s := s) (B.top W)
    have hDerivedCaseBound := sum_pairing_le_projective_conv (p := p) (N := insert w N) (z := update z w (t • kernelPartitionFiltration W T)) (s := s) (B.negateInput W)
    have e1 : ∑ v ∈ insert w N, conePairing (update z w (t • kernelPartitionFiltration W T) v) (B.top W) = 0 :=
      sum_eq_zero fun v statusFlagWeight ↦ by rw [cone_pairing_comm]; exact (hoff _ (hUpdatedFamilyFixedZ0 v statusFlagWeight)).2.1
    have e2 : ∑ v ∈ insert w N, conePairing (update z w (t • kernelPartitionFiltration W T) v) (B.negateInput W) = 0 :=
      sum_eq_zero fun v statusFlagWeight ↦ by rw [cone_pairing_comm]; exact (hoff _ (hUpdatedFamilyFixedZ0 v statusFlagWeight)).2.2
    linarith
  rw [hIndexedComparison, hAllSublatticeElementsSplit, hsum, radial_norm_sq_box, radial_norm_smul, cone_pairing_smul_right, hip, mul_pow, hnR, norm_sq_partitionFiltration hR.1]
  ring

open Shukta Shukta.DigitFiltrations

open Classical Finset Equiv Fintype in
/-- Constructs a bijection between equinumerous finite types achieving maximal fiber overlap on every label. -/
theorem exists_equiv_maximal_fiber_overlap {α β L : Type} [Fintype α] [Fintype β] (hc : card α = card β)
    (a : α → L) (b : β → L) : ∃ g : α ≃ β, ∀ l : L,
      min (univ.filter fun x ↦ a x = l).card (univ.filter fun y ↦ b y = l).card ≤
        (univ.filter fun x ↦ a x = l ∧ b (g x) = l).card := by
  obtain ⟨g, -, hg⟩ := (univ : Finset (α ≃ β)).exists_max_image
    (fun g ↦ (univ.filter fun x ↦ b (g x) = a x).card) ⟨equivOfCardEq hc, mem_univ _⟩
  refine ⟨g, fun l ↦ ?_⟩
  by_contra hlt
  push_neg at hlt
  have h1 := lt_of_lt_of_le hlt (min_le_left _ _)
  have h2 := lt_of_lt_of_le hlt (min_le_right _ _)
  obtain ⟨x, hxl, hxb⟩ : ∃ x, a x = l ∧ b (g x) ≠ l := by
    by_contra h
    push_neg at h
    refine absurd (card_le_card fun z hz ↦ ?_) (not_le.mpr h1)
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact ⟨hz, h z hz⟩
  obtain ⟨y, hReducedIntegerGrid, hya⟩ : ∃ y, b y = l ∧ a (g.symm y) ≠ l := by
    by_contra h
    push_neg at h
    refine absurd (card_le_card_of_injOn g.symm (fun z hz ↦ ?_) (fun z _ z' _ hZeroInnerProd ↦ g.symm.injective hZeroInnerProd))
      (not_le.mpr h2)
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hz ⊢
    exact ⟨h z hz, by simpa using hz⟩
  have hxx : x ≠ g.symm y := fun h ↦ hya (h ▸ hxl)
  have key : (univ.filter fun z ↦ b (g z) = a z) ⊂
      (univ.filter fun z ↦ b (((swap x (g.symm y)).trans g) z) = a z) := by
    rw [ssubset_iff_of_subset]
    · refine ⟨x, ?_, ?_⟩
      · rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        rw [trans_apply, swap_apply_left, apply_symm_apply, hReducedIntegerGrid, hxl]
      · simp only [mem_filter, mem_univ, true_and, hxl]
        exact hxb
    · intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      have hzx : z ≠ x := by
        rintro rfl
        exact hxb (hz.trans hxl)
      have hzy : z ≠ g.symm y := by
        rintro rfl
        rw [apply_symm_apply, hReducedIntegerGrid] at hz
        exact hya hz.symm
      rw [trans_apply, swap_apply_of_ne_of_ne hzx hzy]
      exact hz
  exact absurd (card_lt_card key) (not_lt.mpr (hg _ (mem_univ _)))

open Classical Finset in
theorem sum_min_fiber_card_le_agreement_card {α β L : Type} [Fintype α] [Fintype β] [Fintype L] (a : α → L) (b : β → L)
    (g : α ≃ β) (hg : ∀ l : L, min (univ.filter fun x ↦ a x = l).card
      (univ.filter fun y ↦ b y = l).card ≤ (univ.filter fun x ↦ a x = l ∧ b (g x) = l).card) :
    ∑ l, min (univ.filter fun x ↦ a x = l).card (univ.filter fun y ↦ b y = l).card ≤
      (univ.filter fun x ↦ b (g x) = a x).card := by
  rw [card_eq_sum_card_fiberwise (f := a) (t := univ) (fun _ _ ↦ mem_univ _)]
  refine sum_le_sum fun l _ ↦ (hg l).trans (le_of_eq ?_)
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2.trans h1.symm, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h1.trans h2⟩

private theorem digit_family_reduction_compat {A B : DigitSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : uniformEventProb A ≤ uniformEventProb B :=
  MeasureTheory.measureReal_mono fun ω hω ↦ h ω hω

theorem uniformEventProb_not {A} (hA : Loc A) : uniformEventProb (fun ω ↦ ¬ A ω) = 1 - uniformEventProb A := by
  unfold uniformEventProb
  have hs := DigitProbabilityLemmas.measurable_set_of_local_event hA
  rw [show {ω | ¬ A ω} = {ω | A ω}ᶜ from rfl, MeasureTheory.measureReal_compl hs, MeasureTheory.probReal_univ]

open DigitProbabilityLemmas Nat in
/-- Constructs a uniform coupling measurable with respect to an independent pair (T, R) preserving a mismatch probability bound. -/
theorem exists_coupled_uniform_approx {Γ₁ Γ} [Fintype Γ₁] [Fintype Γ] [AddCommGroup Γ] {T : DigitSampleSpace → Γ₁} {R : DigitSampleSpace → Γ}
    (hT : IsLocallyUniform T) (hR : IsLocallyUniform R) (hi : Indep T R) (κ : Γ₁ → Γ) {E' : DigitSampleSpace → Γ} (hE : IsLocallyUniform E') {τ}
    (hτ : uniformEventProb (fun ω ↦ E' ω ≠ κ (T ω)) ≤ τ) :
    ∃ (E'' : DigitSampleSpace → Γ) (Z : DigitSampleSpace → Γ₁), IsLocallyUniform (commonRefinement E'' Z) ∧ IsDeterminedBy (commonRefinement E'' Z) (commonRefinement T R) ∧
      IsDeterminedBy (commonRefinement T R) (commonRefinement E'' Z) ∧ uniformEventProb (fun ω ↦ E'' ω ≠ κ (T ω)) ≤ τ := by
  classical
  haveI : Nonempty DigitSampleSpace := MeasureTheory.nonempty_of_isProbabilityMeasure digitProductMeasure
  obtain ⟨samplePoint⟩ := (inferInstance : Nonempty DigitSampleSpace)
  haveI : Nonempty Γ₁ := ⟨T samplePoint⟩
  haveI : Nonempty Γ := ⟨R samplePoint⟩
  have hc : Fintype.card (Γ₁ × Γ) = Fintype.card (Γ × Γ₁) := by
    rw [Fintype.card_prod, Fintype.card_prod, mul_comm]
  obtain ⟨g, hg⟩ := exists_equiv_maximal_fiber_overlap hc (fun p : Γ₁ × Γ ↦ κ p.1) (fun q : Γ × Γ₁ ↦ q.1)
  have hsum := sum_min_fiber_card_le_agreement_card _ _ g hg
  have hTR := locally_uniform_pair_iff.mpr ⟨hT, hR, hi⟩
  refine ⟨fun ω ↦ (g (T ω, R ω)).1, fun ω ↦ (g (T ω, R ω)).2, locally_uniform_comp_equiv hTR g, ?_, ?_, ?_⟩
  · intro ω ω' h
    simp only [commonRefinement, Prod.mk.injEq] at h ⊢
    rw [h.1, h.2]
    exact ⟨rfl, rfl⟩
  · intro ω ω' h
    exact g.injective (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have hA : Loc (fun ω ↦ E' ω = κ (T ω)) := (hE.1.commonRefinement hT.1).comp (fun p : Γ × Γ₁ ↦ p.1 = κ p.2)
  have hle : uniformEventProb (fun ω ↦ E' ω = κ (T ω)) ≤ ∑ e : Γ, min (1 / (Fintype.card Γ : ℝ))
      ((Finset.univ.filter fun t ↦ κ t = e).card / (Fintype.card Γ₁ : ℝ)) := by
    rw [← sum_joint_atom_prob_eq_event hE.1 hA (s := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_le_sum fun e _ ↦ le_min ?_ ?_
    · rw [← hE.2 e]
      exact digit_family_reduction_compat fun ω h ↦ h.1
    · calc uniformEventProb (fun ω ↦ E' ω = e ∧ E' ω = κ (T ω)) ≤ uniformEventProb (fun ω ↦ κ (T ω) = e) :=
            digit_family_reduction_compat fun ω h ↦ h.2.symm.trans h.1
        _ = _ := by rw [event_prob_of_locally_uniform hT (fun t ↦ κ t = e)]; simp only [SharedLabelAssignment.uniformEventProb]
  have hKappaFiberCard : ∀ e, (Finset.univ.filter fun p : Γ₁ × Γ ↦ κ p.1 = e).card =
      (Finset.univ.filter fun t ↦ κ t = e).card * Fintype.card Γ := by
    intro e
    rw [show (Finset.univ.filter fun p : Γ₁ × Γ ↦ κ p.1 = e) =
        (Finset.univ.filter fun t ↦ κ t = e) ×ˢ (Finset.univ : Finset Γ) by ext p; simp,
      Finset.card_product, Finset.card_univ]
  have hFstFiberCard : ∀ e, (Finset.univ.filter fun q : Γ × Γ₁ ↦ q.1 = e).card = Fintype.card Γ₁ := by
    intro e
    rw [← Finset.card_univ (α := Γ₁)]
    refine Finset.card_bij (fun q _ ↦ q.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro q hq q' hq' h
      rw [Finset.mem_filter] at hq hq'
      exact Prod.ext (hq.2.trans hq'.2.symm) h
    · intro z _
      exact ⟨(e, z), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  simp_rw [hKappaFiberCard, hFstFiberCard] at hsum
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun x : Γ₁ × Γ ↦ (g x).1 = κ x.1)
  rw [Finset.card_univ, Fintype.card_prod] at hsplit
  have hN₁ : (0 : ℝ) < Fintype.card Γ₁ := cast_pos.mpr Fintype.card_pos
  have hN₂ : (0 : ℝ) < Fintype.card Γ := cast_pos.mpr Fintype.card_pos
  have hSumMinBound : (∑ e : Γ, min ((Finset.univ.filter fun t ↦ κ t = e).card * (Fintype.card Γ : ℝ))
      (Fintype.card Γ₁ : ℝ)) ≤ (Finset.univ.filter fun x : Γ₁ × Γ ↦ (g x).1 = κ x.1).card := by
    exact_mod_cast hsum
  have hMinimizerCondition : ∀ e : Γ, min (1 / (Fintype.card Γ : ℝ)) ((Finset.univ.filter fun t ↦ κ t = e).card /
      (Fintype.card Γ₁ : ℝ)) = min ((Finset.univ.filter fun t ↦ κ t = e).card * (Fintype.card Γ : ℝ))
      (Fintype.card Γ₁ : ℝ) / ((Fintype.card Γ₁ : ℝ) * Fintype.card Γ) := by
    intro e
    rw [min_comm _ (Fintype.card Γ₁ : ℝ), ← min_div_div_right (by positivity)]
    congr 1 <;> field_simp
  simp_rw [hMinimizerCondition, ← Finset.sum_div] at hle
  have hP := event_prob_of_locally_uniform hTR (fun p : Γ₁ × Γ ↦ (g p).1 ≠ κ p.1)
  refine (le_of_eq hP).trans ?_
  simp only [SharedLabelAssignment.uniformEventProb, Fintype.card_prod, cast_mul]
  have hcard : ((Finset.univ.filter fun p : Γ₁ × Γ ↦ (g p).1 ≠ κ p.1).card : ℝ) =
      (Fintype.card Γ₁ : ℝ) * Fintype.card Γ - (Finset.univ.filter fun x : Γ₁ × Γ ↦ (g x).1 = κ x.1).card := by
    have := congrArg (fun n : ℕ ↦ (n : ℝ)) hsplit
    push_cast at this
    simp only [ne_eq]
    linarith
  have hfin : ((Finset.univ.filter fun p : Γ₁ × Γ ↦ (g p).1 ≠ κ p.1).card : ℝ) /
      ((Fintype.card Γ₁ : ℝ) * Fintype.card Γ) ≤ τ := by
    rw [hcard, sub_div, div_self (by positivity)]
    have hnot := uniformEventProb_not hA
    have h3 :=
      hle.trans (div_le_div_of_nonneg_right hSumMinBound (by positivity))
    have h4 := hnot
    linarith
  convert hfin

end ShuktaAnalysis
end
end
end
