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
  have hc : ∀ Y : DigitSampleSpace → Γ, (range Y).ncard ≤ Fintype.card Γ := fun Y ↦
    (ncard_le_card _).trans_eq Nat.card_eq_fintype_card
  have e : ∀ {A B : DigitSampleSpace → Γ}, Loc A → Loc B → uniformEventProb (fun ω ↦ A ω ≠ B ω) ≤ τ →
      H (commonRefinement A B) - H B ≤ binEntropy τ + τ * T := fun {A B} hA hB hAB ↦ by
    have h0 : 0 ≤ uniformEventProb (fun ω ↦ A ω ≠ B ω) := DigitProbabilityLemmas.uniform_event_prob_nonneg _
    linarith [joint_sub_entropy_le_error_bound hA hB (hc A), binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans hAB, by linarith⟩ hAB,
      mul_le_mul hAB hT (log_natCast_nonneg _) (h0.trans hAB)]
  have hs : H (commonRefinement Z' Z) = H (commonRefinement Z Z') :=
    le_antisymm (entropy_le_of_fiber_imp (h.commonRefinement h') fun _ _ e ↦ congrArg Prod.swap e)
      (entropy_le_of_fiber_imp (h'.commonRefinement h) fun _ _ e ↦ congrArg Prod.swap e)
  refine (dist_partition_le_joint_entropy h h').trans ?_
  rw [two_mul]
  exact add_le_add (sqrt_le_sqrt (e h h' hτ)) (sqrt_le_sqrt (hs ▸ e h' h ((DigitProbabilityLemmas.fin_prob_congr fun _ ↦ ne_comm).trans_le hτ)))

section Box

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {σ : Type}

theorem smul_box_fold_finset (c : ℝ≥0) s (u : σ → X) : c • finsetBoxFold s u = finsetBoxFold s fun i ↦ c • u i :=
  DigitFiltrations.smul_box_fold_finset c s u

open List in
theorem finset_box_eq_single_of_zero [DecidableEq σ] s (u : σ → X) {j} (hj : j ∈ s)
    (h0 : ∀ i ∈ s, i ≠ j → u i = 0) : finsetBoxFold s u = u j := by
  unfold finsetBoxFold
  have key : ∀ l : List σ, l.Nodup → (∀ i ∈ l, i ≠ j → u i = 0) →
      foldr (· ⊞₂ ·) 0 (l.map u) = if j ∈ l then u j else 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hnd hz
      rw [nodup_cons] at hnd
      simp only [map_cons, foldr_cons, ih hnd.2 fun i hi ↦ hz i (mem_cons_of_mem a hi)]
      rcases eq_or_ne a j with rfl | ha
      · simp [hnd.1]
      · simp [hz a (by simp) ha, MetricCone.box_zero_left, Ne.symm ha]
  simpa [hj] using key _ s.nodup_toList fun i hi ↦ h0 i (Finset.mem_toList.1 hi)

theorem finset_box_fold_mem_cone {𝒦} (h : IsFlatSubcone 𝒦) (s : Finset σ) {u : σ → X} (hu : ∀ i, u i ∈ 𝒦) :
    finsetBoxFold s u ∈ 𝒦 :=
  h.finset_box_fold_mem_cone fun i _ ↦ hu i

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
    have hdl : DependsOn (fun ω (j : {j // j ∈ l}) ↦ Z j.1 ω) (l.toFinset.biUnion I : Set RichIndex) := fun x y hxy ↦
      funext fun j ↦ hRenamedCoordinateSupport j.1 fun i hi ↦ hxy i (mem_biUnion.2 ⟨j.1, List.mem_toFinset.2 j.2, hi⟩)
    rw [List.map_cons, List.foldr_cons, ← ih hl.2, ← (partition_joint_eq_box_of_indep (W := W) (indep_of_disjoint_coordinate_support (hRenamedCoordinateSupport a) hdl
      ((disjoint_biUnion_right ..).2 fun j hj ↦ hd fun h ↦ hl.1 (h ▸ List.mem_toFinset.1 hj)))).1]
    apply partitionFiltration_eq_of_mutual_factor
    · intro ω ω' e
      simp only [commonRefinement, Prod.ext_iff] at e
      funext ⟨j, hj⟩
      rcases List.mem_cons.1 hj with rfl | hj'
      · exact e.1
      · exact congrFun e.2 ⟨j, hj'⟩
    · exact fun ω ω' e ↦ Prod.ext (congrFun e ⟨a, by simp⟩) (funext fun j ↦ congrFun e ⟨j.1, List.mem_cons_of_mem a j.2⟩)

open Finset in
theorem partitionFiltration2_pi_eq_finset_box {I : ι → Finset RichIndex} (hRenamedCoordinateSupport : ∀ j, DependsOn (Z j) (I j : Set RichIndex))
    (hd : Pairwise fun j k ↦ Disjoint (I j) (I k)) :
    kernelPartitionFiltration W (fun ω j ↦ Z j ω) = finsetBoxFold univ fun j ↦ kernelPartitionFiltration W (Z j) := by
  unfold finsetBoxFold
  rw [← partitionFiltration2_subtype_eq_foldr W hRenamedCoordinateSupport hd _ (nodup_toList _)]
  exact partitionFiltration_eq_of_mutual_factor (fun _ _ e ↦ funext fun j ↦ congrFun e ⟨j, mem_toList.2 (mem_univ j)⟩) fun _ _ e ↦ funext fun j ↦ congrFun e j.1

open Finset in
theorem loc_pi_of_forall_loc (hL : ∀ j, Loc (Z j)) : Loc fun ω j ↦ Z j ω := by
  classical
  choose I hI using hL
  exact ⟨univ.biUnion I, fun x y hxy ↦ funext fun j ↦ hI j fun i hi ↦ hxy i (mem_biUnion.2 ⟨j, mem_univ j, hi⟩)⟩

open List in
private theorem levelSliceRel_finsetBoxFold (c : Core W) {σ} (s : Finset σ) (u : σ → c.W'.M.F) :
    c.levelSliceRel (finsetBoxFold s u) = finsetBoxFold s fun i ↦ c.levelSliceRel (u i) := by
  unfold finsetBoxFold
  generalize s.toList = l
  induction l with
  | nil => exact c.core_map_zero
  | cons a l ih => simp only [map_cons, foldr_cons, c.core_map_box, ih]

theorem levelSliceRel_spliceConfig (c : Core W) (hL : ∀ j, Loc (Z j)) t : c.levelSliceRel (spliceConfig c.W' Z t) = spliceConfig W Z t := by
  simp only [spliceConfig, levelSliceRel_finsetBoxFold, c.core_map_smul, c.core_map_partitionFiltration (hL _)]

/-- Constructs a flat subcone in the core filtration space containing all partition filtrations of an independent family. -/
theorem exists_flatSubcone_of_indep_partition (c : Core W) (integerNodeProjectiveConv : IsIndependentDigitFamily Z) (hL : ∀ j, Loc (Z j)) :
    ∃ 𝒦 : Set c.W'.M.F, IsFlatSubcone 𝒦 ∧ ∀ j, kernelPartitionFiltration c.W' (Z j) ∈ 𝒦 :=
  (exists_flat_cone_of_indep_family (W := c.W') integerNodeProjectiveConv (x := fun j ↦ kernelPartitionFiltration c.W' (Z j))
    fun j ↦ ⟨partitionFiltration_replication_bound (hL j), partitionFiltration_fixed_by_stabilizer (hL j)⟩).imp fun _ h ↦ ⟨h.1, h.2.1⟩

theorem conePairing_spliceConfig_eq_sum {𝒦 : Set W.M.F} (hCone : IsFlatSubcone 𝒦) (hmem : ∀ j, kernelPartitionFiltration W (Z j) ∈ 𝒦) {z} (hz : z ∈ 𝒦)
    (s : ι → ℝ≥0) : conePairing z (spliceConfig W Z s) = ∑ j, (s j : ℝ) * conePairing z (kernelPartitionFiltration W (Z j)) := by
  simp only [spliceConfig, hCone.pairing_finset_box_fold hz fun i _ ↦ hCone.smul _ _ (hmem i), MetricCone.cone_pairing_smul_right]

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
  simp only [← levelSliceRel_spliceConfig W c hL, ← c.core_map_box]
  unfold spliceConfig
  rw [← hCone.finset_box_fold_pointwise_box (fun i _ ↦ hCone.smul _ _ (hmem i)) fun i _ ↦ hCone.smul _ _ (hmem i)]
  simp only [Pi.add_apply, MetricCone.smul_box_smul_same]

open Finset in
theorem fourier_convolution_restriction (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (integerNodeProjectiveConv : IsIndependentDigitFamily Z) (hL : ∀ j, Loc (Z j)) (t t' : ι → ℝ≥0) :
    conePairing (spliceConfig W Z t) (spliceConfig W Z t') = ∑ j, (t j : ℝ) * t' j * H (Z j) := by
  obtain ⟨c⟩ := nonempty_core_of_nontrivial_field hK W
  obtain ⟨𝒦, hCone, hmem⟩ := exists_flatSubcone_of_indep_partition W c integerNodeProjectiveConv hL
  simp only [← levelSliceRel_spliceConfig W c hL, (c.core_map_preserves_pairing_norm _ _).1]
  have hm : spliceConfig c.W' Z t ∈ 𝒦 := finset_box_fold_mem_cone hCone _ fun i ↦ hCone.smul _ _ (hmem i)
  rw [conePairing_spliceConfig_eq_sum c.W' hCone hmem hm]
  refine sum_congr rfl fun k _ ↦ ?_
  obtain ⟨g, I, hd, hI⟩ := integerNodeProjectiveConv.exists_disjoint_support_realization
  rw [MetricCone.cone_pairing_comm, conePairing_spliceConfig_eq_sum c.W' hCone hmem (hmem k), sum_eq_single k, MetricCone.cone_pairing_self,
    norm_sq_partitionFiltration (hL k)]
  · ring
  · intro j _ hjk
    rw [← pairing_smul_eq g, smul_partitionFiltration g (hL j), smul_partitionFiltration g (hL k),
      (partition_joint_eq_box_of_indep (indep_of_disjoint_coordinate_support (hI k) (hI j) (hd hjk.symm))).2, mul_zero]
  · simp

theorem spliceConfig_one_eq_partitionFiltration (integerNodeProjectiveConv : IsIndependentDigitFamily Z) (hL : ∀ j, Loc (Z j)) : spliceConfig W Z 1 = kernelPartitionFiltration W (fun ω j ↦ Z j ω) := by
  obtain ⟨g, I, hd, hRenamedCoordinateSupport⟩ := integerNodeProjectiveConv.exists_disjoint_support_realization
  apply MulAction.injective g
  simp only [spliceConfig, smul_finset_box_fold, Pi.one_apply, one_smul, smul_partitionFiltration g (loc_pi_of_forall_loc hL), smul_partitionFiltration g (hL _)]
  exact (partitionFiltration2_pi_eq_finset_box W (Z := fun j ↦ renameDigits g (Z j)) hRenamedCoordinateSupport hd).symm

end ShuktaAnalysis
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone Shukta.DigitFiltrations.DigitProbabilityLemmas











theorem IsIndependentDigitFamily.of_coordwise_factors {σ} [Fintype σ] {Γ Δ : σ → Type} {Z : ∀ α, DigitSampleSpace → Γ α} {Y : ∀ α, DigitSampleSpace → Δ α}
    (h : IsIndependentDigitFamily Z) (hY : ∀ α, IsDeterminedBy (Y α) (Z α)) : IsIndependentDigitFamily Y := by
  obtain ⟨g, I, hd, hI⟩ := h.exists_disjoint_support_realization
  have hloc := fun α ↦ (h.1 α).local_of_determined_by (hY α)
  refine ⟨hloc, fun c ↦ ?_⟩
  have key := (show IsIndependentDigitFamily fun α ↦ renameDigits g (Y α) from
    independent_family_of_disjoint_support (I := I) (fun α ↦ depends_on_of_determined_by (hI α) fun ω ω' hω ↦ hY α _ _ hω) hd).2 c
  rw [show (fun ω ↦ ∀ α, renameDigits g (Y α) ω = c α) = renameDigits g (fun ω ↦ ∀ α, Y α ω = c α) from rfl,
    digit_event_prob_rename g (show Loc fun ω ↦ ∀ α, Y α ω = c α from (Loc.indexedSubspaceProduct hloc).comp fun y : ∀ α, Δ α ↦ ∀ α, y α = c α)] at key
  exact key.trans (Finset.prod_congr rfl fun α _ ↦ digit_event_prob_rename g ((hloc α).comp (fun y ↦ y = c α) : Loc fun ω ↦ Y α ω = c α))

theorem entropy_le_log_fintype_card {Γ} [Fintype Γ] {Z : DigitSampleSpace → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) :=
  let ⟨_, hI⟩ := h; (entropy_eq_finite_coordinate_entropy hI).trans_le (SharedLabelAssignment.entropy_le_log_fintype_card _)


end ShuktaAnalysis
end
end
@[expose] public section

namespace ShuktaAnalysis
open Shukta

namespace DigitApproximationScales
variable (sc : DigitApproximationScales)

theorem primeSupport_nonempty : sc.ω.S.Nonempty :=
  Finset.nonempty_iff_ne_empty.2 fun h ↦ by simpa [h] using sc.ω.prime_weights_sum_one

theorem seven_le_upperY : (7 : ℝ) ≤ sc.Y := by
  obtain ⟨P, hP⟩ := sc.primeSupport_nonempty
  exact (Nat.ofNat_le_cast.2 (sc.ω.seven_le_supported_prime P hP)).trans (sc.has_bounded_filtration_support P hP).2


open Real in
theorem one_le_log_upperY : 1 ≤ log sc.Y := by
  rw [le_log_iff_exp_le (by linarith [sc.seven_le_upperY])]
  linarith [sc.seven_le_upperY, exp_one_lt_d9]

theorem log_upperY_le_scaleT : Real.log sc.Y ≤ sc.T := by
  have hn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_digit_depth
  nlinarith [sc.depth_mul_log_endpoint_le, sc.one_le_log_upperY]

theorem cast_levels_le_scaleT : (sc.n : ℝ) ≤ sc.T := by
  nlinarith [sc.depth_mul_log_endpoint_le, sc.one_le_log_upperY, (sc.n.cast_nonneg : (0 : ℝ) ≤ sc.n)]

open Real Finset Nat in
theorem lambda_le_upperY_sq : sc.ω.Λ ≤ sc.Y ^ 2 := by
  have hY := sc.seven_le_upperY
  have h1 : (1 : ℝ) ≤ (∑ P ∈ sc.ω.S, log ((P : ℕ) : ℝ)) / sc.ω.Λ := by
    rw [← sc.ω.prime_weights_sum_one, sum_div]
    exact sum_le_sum fun P hP ↦ sc.ω.prime_weight_le_log_ratio P hP
  rw [le_div_iff₀ sc.ω.prime_weight_normalizer_pos] at h1
  have h3 : ∑ P ∈ sc.ω.S, log ((P : ℕ) : ℝ) ≤ sc.ω.S.card * log sc.Y := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun P hP ↦ log_le_log (by exact_mod_cast P.2.pos) (sc.has_bounded_filtration_support P hP).2
  have hc : sc.ω.S.card ≤ (range (⌊sc.Y⌋₊ + 1)).card :=
    card_le_card_of_injOn (fun P : Primes ↦ (P : ℕ)) (fun P hP ↦ by
      simpa using lt_succ_of_le (le_floor (sc.has_bounded_filtration_support P hP).2)) fun P _ Q _ h ↦ Subtype.val_injective h
  rw [card_range] at hc
  have h4 : (sc.ω.S.card : ℝ) ≤ sc.Y + 1 := by
    have := floor_le (show (0 : ℝ) ≤ sc.Y by linarith)
    have : (sc.ω.S.card : ℝ) ≤ ⌊sc.Y⌋₊ + 1 := by exact_mod_cast hc
    linarith
  nlinarith [mul_le_mul h4 (log_le_sub_one_of_pos (by linarith : 0 < sc.Y)) (by linarith [sc.one_le_log_upperY]) (by linarith)]

open Real in
theorem twenty_mul_log_G_div_e_le : 20 * log (sc.G / sc.e) ≤ 2 * sc.T := by
  have h2 := log_le_log (pow_pos (div_pos (by linarith [sc.hundred_le_scale, sc.scale_le_size_bound]) sc.entropy_drop_pos) 20)
    (sc.weight_normalizer_ge_error_ratio.trans sc.lambda_le_upperY_sq)
  rw [log_pow, log_pow] at h2
  push_cast at h2
  linarith [sc.log_upperY_le_scaleT]

theorem log_G_div_e_le_scaleT : Real.log (sc.G / sc.e) ≤ sc.T := by
  linarith [sc.twenty_mul_log_G_div_e_le, sc.hundred_le_scale]

end DigitApproximationScales


end ShuktaAnalysis
noncomputable section
open scoped NNReal
namespace ShuktaAnalysis
open Shukta MetricCone CompleteCAT0Space

variable {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLift 𝔏)

def integratedDegreeDefect u x := v.b u (v.centeredFiltrationLift x) - conePairing u x

theorem center_eq_self_of_slope_moment_zero {x : ValuedFiltration 𝔏} (hx : x.slopeMoment = 0) : x.centerBySlopeMoment = x := by
  simp [ValuedFiltration.centerBySlopeMoment, hx]

private theorem dz (x : ValuedFiltration 𝔏) : v.integerMatrixDegreeDefect (v.centeredFiltrationLift x) = 0 :=
  (v.centered_lift_metric_and_slope x x).2.1

private theorem sm {u : ValuedFiltration 𝔏} (hu : u.slopeMoment = 0) (t : ℝ≥0) : (t • u).slopeMoment = 0 := by
  rw [ValuedFiltration.slope_moment_smul, hu, mul_zero]

private theorem pb {y z : ValuedFiltration 𝔏} (hy : y.slopeMoment = 0) (hz : z.slopeMoment = 0) :
    conePairing y z ≤ v.b y (v.centeredFiltrationLift z) := by
  simpa only [center_eq_self_of_slope_moment_zero, hy, hz] using (v.centered_lift_pairing_and_dist_bounds y z).1

private theorem bs (t : ℝ≥0) (y : ValuedFiltration 𝔏) (n) : v.b (t • y) n = t * v.b y n := by
  simpa only [ValuedFiltration.translate_levels_zero] using v.busemann_scale_translate t 0 y n

theorem reduction_rank_gain_nonneg {u x : ValuedFiltration 𝔏} (hu : u.slopeMoment = 0) (hx : x.slopeMoment = 0) : 0 ≤ integratedDegreeDefect v u x :=
  sub_nonneg.2 (pb v hu hx)

/-- The distance between centered filtrations bounds the change in the lifted pairing. -/
theorem centered_lift_pairing_error_le {y y' : ValuedFiltration 𝔏} (hy : y.slopeMoment = 0) (hy' : y'.slopeMoment = 0) {n}
    (hn : v.integerMatrixDegreeDefect n = 0) : |v.b y n - v.b y' n| ≤ dist y y' * dist n ShiftedLatticeFiltration.o := by
  simpa only [v.filtration_busemann_slope_at_origin, sub_zero, center_eq_self_of_slope_moment_zero, hy, hy'] using
    (v.centered_lift_metric_and_slope y y').2.2.2.2 n _ hn v.defect_base_pow_eq_zero

theorem abs_lift_pairing_error_le {y : ValuedFiltration 𝔏} (hy : y.slopeMoment = 0) {n n'} (hn : v.integerMatrixDegreeDefect n = 0)
    (hn' : v.integerMatrixDegreeDefect n' = 0) : |v.b y n - v.b y n'| ≤ radialNorm y * dist n n' := by
  simpa [v.lift_filtration_bound_of_rank_control, center_eq_self_of_slope_moment_zero hy,
    center_eq_self_of_slope_moment_zero ValuedFiltration.slope_moment_zero, radialNorm] using (v.centered_lift_metric_and_slope y 0).2.2.2.2 n n' hn hn'

theorem centered_lift_dist_le_cone_dist {y y' x x' : ValuedFiltration 𝔏} (hy : y.slopeMoment = 0) (hy' : y'.slopeMoment = 0) (hx : x.slopeMoment = 0)
    (hx' : x'.slopeMoment = 0) :
    |v.b y (v.centeredFiltrationLift x) - v.b y' (v.centeredFiltrationLift x')| ≤ radialNorm y * dist x x' + dist y y' * radialNorm x' := by
  have h := centered_lift_pairing_error_le v hy hy' (dz v x')
  rw [v.dist_centered_lift_origin, center_eq_self_of_slope_moment_zero hx'] at h
  linarith [abs_sub_le (v.b y (v.centeredFiltrationLift x)) (v.b y (v.centeredFiltrationLift x')) (v.b y' (v.centeredFiltrationLift x')),
    abs_lift_pairing_error_le v hy (dz v x) (dz v x'), mul_le_mul_of_nonneg_left (v.dist_place_map_le x x') (radial_norm_nonneg y)]

theorem interSupportStabilizer {x x' : ValuedFiltration 𝔏} (hx : x.slopeMoment = 0) (hx' : x'.slopeMoment = 0) :
    dist x x' ^ 2 - 2 * (integratedDegreeDefect v x' x + integratedDegreeDefect v x x') ≤ dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift x') ^ 2 := by
  have hl := (v.centered_lift_metric_and_slope x x').2.2.2.2 _ _ (dz v x) (dz v x')
  simp only [center_eq_self_of_slope_moment_zero, hx, hx'] at hl
  unfold integratedDegreeDefect
  nlinarith [(abs_le.1 hl).2, dist_sq_eq_norm_sq_sub_pairing x x', cone_pairing_comm x x', pb v hx hx, pb v hx' hx', cone_pairing_self x, cone_pairing_self x',
    sq_nonneg (dist x x' - dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift x'))]

private theorem gap {x u : ValuedFiltration 𝔏} (hx : x.slopeMoment = 0) (hu : u.slopeMoment = 0) {s : ℝ} (hs' : s ∈ Set.Ioo 0 1) :
    dist (v.centeredFiltrationLift (x ⊞₂ u)) (geodesicInterpolate (v.centeredFiltrationLift x) (v.centeredFiltrationLift (s.toNNReal⁻¹ • u)) s) ≤
      s * radialNorm x + √(radialNorm x ^ 2 * s + 2 * integratedDegreeDefect v u x) := by
  have hs := Set.Ioo_subset_Icc_self hs'
  obtain ⟨hs0, hs1⟩ := hs'
  have ht : ((s.toNNReal⁻¹ : ℝ≥0) : ℝ) * s = 1 := by rw [NNReal.coe_inv, Real.coe_toNNReal _ hs0.le, inv_mul_cancel₀ hs0.ne']
  have ht' : s.toNNReal * s.toNNReal⁻¹ = 1 := mul_inv_cancel₀ (Real.toNNReal_pos.2 hs0).ne'
  set t := s.toNNReal⁻¹
  have hD := reduction_rank_gain_nonneg v hu hx
  have hc := pb v hu (sm hu t)
  rw [cone_pairing_smul_right, cone_pairing_self] at hc
  have hd := dist_sq_eq_norm_sq_sub_pairing x (t • u)
  rw [radial_norm_smul, cone_pairing_smul_right, cone_pairing_comm] at hd
  have hgap : dist x (t • u) ^ 2 - dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift (t • u)) ^ 2 ≤
      radialNorm x ^ 2 + 2 * t * integratedDegreeDefect v u x := by
    have hE := (abs_le.1 (abs_lift_pairing_error_le v hu (dz v x) (dz v (t • u)))).1
    unfold integratedDegreeDefect
    nlinarith [sq_nonneg (dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift (t • u)) - t * radialNorm u),
      mul_le_mul_of_nonneg_left hE t.coe_nonneg, mul_le_mul_of_nonneg_left hc t.coe_nonneg]
  have h1 := v.dist_place_map_le (geodesicInterpolate x (t • u) s) x
  rw [dist_comm _ x, dist_left_geodesic_interpolate _ _ hs] at h1
  have h2 := v.dist_place_map_le (geodesicInterpolate x (t • u) s) (t • u)
  rw [dist_geodesic_interpolate_right _ _ hs] at h2
  have h3 := dist_sq_geodesic_interpolate_le (v.centeredFiltrationLift x) (v.centeredFiltrationLift (t • u)) (v.centeredFiltrationLift (geodesicInterpolate x (t • u) s)) hs
  rw [geodesic_interpolate_eq_box x (t • u) hs, smul_smul, ht', one_smul] at h1 h2 h3
  refine (dist_triangle _ (v.centeredFiltrationLift ((1 - s).toNNReal • x ⊞₂ u)) _).trans (add_le_add ?_ (Real.le_sqrt_of_sq_le ?_))
  · refine (v.dist_place_map_le _ _).trans ((dist_box_le_sum_dist _ _ _ _).trans ?_)
    have := dist_smul_same_eq_abs_sub_mul 1 (1 - s).toNNReal x
    rw [one_smul, NNReal.coe_one, Real.coe_toNNReal _ (by linarith), sub_sub_cancel, abs_of_pos hs0] at this
    rw [dist_self, add_zero, this]
    exact le_rfl
  have h4 : (t : ℝ) * s * integratedDegreeDefect v u x = integratedDegreeDefect v u x := by rw [ht, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h1 2) (sub_nonneg.2 hs1.le),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h2 2) hs0.le, mul_le_mul_of_nonneg_left hgap (mul_nonneg hs0.le (sub_nonneg.2 hs1.le)),
    mul_nonneg (mul_nonneg hs0.le hs0.le) (add_nonneg (sq_nonneg (radialNorm x)) (mul_nonneg (mul_nonneg zero_le_two t.coe_nonneg) hD))]

/-- The radial norm and integrated degree defect bound the deviation from the interpolating geodesic. -/
theorem dist_lift_geodesic_le_of_defect {y x u} (hy : y.slopeMoment = 0) (hx : x.slopeMoment = 0) (hu : u.slopeMoment = 0) :
    v.b y (v.centeredFiltrationLift x) + conePairing y u - radialNorm y * √(2 * integratedDegreeDefect v u x) ≤ v.b y (v.centeredFiltrationLift (x ⊞₂ u)) := by
  refine (le_of_tendsto (((by fun_prop : Continuous fun s : ℝ ↦ (1 - s) * v.b y (v.centeredFiltrationLift x) + conePairing y u -
      radialNorm y * (s * radialNorm x + √(radialNorm x ^ 2 * s + 2 * integratedDegreeDefect v u x))).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_).trans_eq' (by simp)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
  have hs' := Set.Ioo_subset_Icc_self hs
  have hc := pb v hy (sm hu s.toNNReal⁻¹)
  rw [cone_pairing_smul_right] at hc
  have hvp := (v.is_convex_nonempty_degree_fiber.convex _ ⟨v.centered_lift_mem_target x, dz v x⟩
    _ ⟨v.centered_lift_mem_target (s.toNNReal⁻¹ • u), dz v _⟩ s hs').2
  have h4 : ((s.toNNReal⁻¹ : ℝ≥0) : ℝ) * s * conePairing y u = conePairing y u := by
    rw [NNReal.coe_inv, Real.coe_toNNReal _ hs.1.le, inv_mul_cancel₀ hs.1.ne', one_mul]
  linarith [mul_le_mul_of_nonneg_left (gap v hx hu hs) (radial_norm_nonneg y), mul_le_mul_of_nonneg_left hc hs.1.le,
    (abs_le.1 (abs_lift_pairing_error_le v hy (dz v (x ⊞₂ u)) hvp)).1,
    v.filtration_busemann_slope_geodesic_concave y (v.centeredFiltrationLift x) (v.centeredFiltrationLift (s.toNNReal⁻¹ • u)) s hs']

theorem centered_lift_ray_pairing_bound (y u : ValuedFiltration 𝔏) (t : ℝ≥0) :
    dist (t • (y ⊞₂ u)) ((2 * t) • y) ^ 2 ≤ (t : ℝ) ^ 2 * dist y u ^ 2 := by
  rw [dist_sq_eq_norm_sq_sub_pairing, radial_norm_smul, radial_norm_smul, cone_pairing_smul_smul, mul_pow, mul_pow, radial_norm_sq_box,
    dist_sq_eq_norm_sq_sub_pairing y u, cone_pairing_comm (y ⊞₂ u) y]
  push_cast
  nlinarith [mul_nonneg (mul_nonneg t.coe_nonneg t.coe_nonneg) (sub_nonneg.mpr (pairing_sum_le_pairing_box y y u)), cone_pairing_self y]

theorem centered_lift_pairing_of_ray_bounds {y u : ValuedFiltration 𝔏} (hy : y.slopeMoment = 0) (hu : u.slopeMoment = 0)
    (hiso : ∀ t : ℝ≥0, dist (v.centeredFiltrationLift (t • y)) (v.centeredFiltrationLift (t • u)) = t * dist y u) {n : v.T.toShiftedLatticeSystem.X}
    (hn : v.integerMatrixDegreeDefect n = 0) : v.b y n + v.b u n ≤ v.b (y ⊞₂ u) n := by
  have key : ∀ T : ℝ≥0, 2 * T * (v.b y n + v.b u n - v.b (y ⊞₂ u) n) ≤ dist n ShiftedLatticeFiltration.o ^ 2 := fun T ↦ by
    have hw : (y ⊞₂ u).slopeMoment = 0 := by rw [ValuedFiltration.slope_moment_box_add, hy, hu, add_zero]
    have H := fun z ↦ dist_sq_geodesic_interpolate_le (v.centeredFiltrationLift ((2 * T) • y)) (v.centeredFiltrationLift ((2 * T) • u)) z
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
    have h3 := hiso (2 * T)
    push_cast at h3
    have h4 := H (v.centeredFiltrationLift (T • (y ⊞₂ u)))
    rw [h3] at h4
    have Q := centered_lift_ray_pairing_bound u y T
    rw [cone_box_comm u y, dist_comm u y] at Q
    have hmp := dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((h4.trans (by
      linarith [(pow_le_pow_left₀ dist_nonneg (v.dist_place_map_le (T • (y ⊞₂ u)) ((2 * T) • y)) 2).trans (centered_lift_ray_pairing_bound y u T),
        (pow_le_pow_left₀ dist_nonneg (v.dist_place_map_le (T • (y ⊞₂ u)) ((2 * T) • u)) 2).trans Q])).antisymm (sq_nonneg _)))
    have h5 := H n
    rw [← hmp, h3, mul_pow, dist_sq_eq_norm_sq_sub_pairing y u] at h5
    have h6 := (v.centered_lift_pairing_and_dist_bounds ((2 * T) • y) y).2 n hn
    have h7 := (v.centered_lift_pairing_and_dist_bounds ((2 * T) • u) u).2 n hn
    simp only [center_eq_self_of_slope_moment_zero, sm hy, sm hu, radial_norm_smul, bs v] at h6 h7
    push_cast at h6 h7
    have h8 := pb v hw (sm hw T)
    rw [cone_pairing_smul_right, cone_pairing_self] at h8
    have h9 := (abs_le.1 (abs_lift_pairing_error_le v hw (dz v (T • (y ⊞₂ u))) hn)).2
    rw [dist_comm] at h9
    have hT : (0 : ℝ) ≤ 2 * T := by positivity
    nlinarith [congrArg (HMul.hMul ((T : ℝ) ^ 2)) (radial_norm_sq_box y u), mul_le_mul_of_nonneg_left h8 hT, mul_le_mul_of_nonneg_left h9 hT,
      sq_nonneg (T * radialNorm (y ⊞₂ u) - dist n (v.centeredFiltrationLift (T • (y ⊞₂ u))))]
  by_contra h
  set δ := v.b y n + v.b u n - v.b (y ⊞₂ u) n with hd
  have hδ : 0 < δ := by linarith
  have := key ((dist n ShiftedLatticeFiltration.o ^ 2 + 1) / δ).toNNReal
  rw [Real.coe_toNNReal _ (div_pos (by positivity) hδ).le, mul_assoc, div_mul_cancel₀ _ hδ.ne'] at this
  linarith [sq_nonneg (dist n ShiftedLatticeFiltration.o)]

open ShiftedLatticeFiltration in
/-- The centered lift agrees with geodesic interpolation on the scaled segment under the stated bounds. -/
theorem centered_lift_eq_on_scaled_segment {x u u' : ValuedFiltration 𝔏} (hx : x.slopeMoment = 0) (hu : u.slopeMoment = 0) (hu' : u'.slopeMoment = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : dist (v.centeredFiltrationLift u) (v.centeredFiltrationLift u') = dist u u') (hip : conePairing x u + conePairing x u' = 0) :
    integratedDegreeDefect v u x = 0 ∧ dist (v.centeredFiltrationLift x) (v.centeredFiltrationLift u) = dist x u := by
  have e1 := pairing_sum_le_pairing_box u u u'
  have e2 := pairing_sum_le_pairing_box u' u u'
  have e3 := radial_norm_sq_box u u'
  simp only [hsum, cone_pairing_zero_right, cone_pairing_self, radial_norm_zero, cone_pairing_comm u' u] at e1 e2 e3
  have hD := dist_sq_eq_norm_sq_sub_pairing u u'
  have hxu := dist_sq_eq_norm_sq_sub_pairing x u
  have H := fun z ↦ dist_sq_geodesic_interpolate_le (v.centeredFiltrationLift u) (v.centeredFiltrationLift u') z (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
  have h := H o
  have hg := H (v.centeredFiltrationLift x)
  rw [dist_comm o (v.centeredFiltrationLift u), dist_comm o (v.centeredFiltrationLift u'), v.dist_centered_lift_origin, v.dist_centered_lift_origin,
    center_eq_self_of_slope_moment_zero hu, center_eq_self_of_slope_moment_zero hu', hiso] at h
  have hpo := dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((h.trans (by nlinarith)).antisymm (sq_nonneg _)))
  rw [← hpo, v.dist_centered_lift_origin, center_eq_self_of_slope_moment_zero hx, hiso] at hg
  have heq := (v.dist_place_map_le x u).antisymm (le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg (by
    nlinarith [pow_le_pow_left₀ dist_nonneg (v.dist_place_map_le x u') 2, dist_sq_eq_norm_sq_sub_pairing x u']))
  refine ⟨le_antisymm ?_ (reduction_rank_gain_nonneg v hu hx), heq⟩
  have hb := (v.centered_lift_pairing_and_dist_bounds u u).2 _ (dz v x)
  rw [v.dist_centered_lift_origin, center_eq_self_of_slope_moment_zero hx, center_eq_self_of_slope_moment_zero hu, heq] at hb
  unfold integratedDegreeDefect
  linarith [cone_pairing_comm x u]

open ValuedFiltration in
/-- Zero slope moments allow a comparison of the lifts of convolved filtrations. -/
theorem centered_box_lift_comparison {x u u' : ValuedFiltration 𝔏} (hx : x.slopeMoment = 0) (hu : u.slopeMoment = 0) (hu' : u'.slopeMoment = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : ∀ t : ℝ≥0, dist (v.centeredFiltrationLift (t • u)) (v.centeredFiltrationLift (t • u')) = t * dist u u')
    (hip : conePairing x u + conePairing x u' = 0) {n} (hn : v.integerMatrixDegreeDefect n = 0) :
    v.b x n + v.b u n ≤ v.b (x ⊞₂ u) n := by
  refine centered_lift_pairing_of_ray_bounds v hx hu (fun t ↦ ?_) hn
  rw [(centered_lift_eq_on_scaled_segment v (sm hx t) (sm hu t) (sm hu' t) (by rw [← smul_box_distrib, hsum, smul_cone_origin])
    (by rw [hiso t, dist_scale_cone_points]) (by rw [cone_pairing_smul_smul, cone_pairing_smul_smul, ← mul_add, hip, mul_zero])).2, dist_scale_cone_points]

/-- The centered lift gives a pairing bound for filtrations with zero slope moment. -/
theorem centered_lift_pairing_bound {x u u' y : ValuedFiltration 𝔏} (hx : x.slopeMoment = 0) (hu : u.slopeMoment = 0) (hu' : u'.slopeMoment = 0) (hy : y.slopeMoment = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : ∀ t : ℝ≥0, dist (v.centeredFiltrationLift (t • u)) (v.centeredFiltrationLift (t • u')) = t * dist u u')
    (hip : conePairing x u + conePairing x u' = 0) :
    v.b y (v.centeredFiltrationLift x) + conePairing y u ≤ v.b y (v.centeredFiltrationLift (x ⊞₂ u)) := by
  simpa [(centered_lift_eq_on_scaled_segment v hx hu hu' hsum (by simpa using hiso 1) hip).1] using dist_lift_geodesic_le_of_defect v hy hx hu

open ValuedFiltration in
/-- Pairing estimates bound the distance in the centered convolution comparison. -/
theorem centered_box_dist_le_of_pairing_bounds {p p' u : ValuedFiltration 𝔏} (hp : p.slopeMoment = 0) (hp' : p'.slopeMoment = 0) (hu : u.slopeMoment = 0)
    (h : integratedDegreeDefect v u p = 0) (h' : integratedDegreeDefect v u p' = 0) :
    dist (v.centeredFiltrationLift (p ⊞₂ u)) (v.centeredFiltrationLift (p' ⊞₂ u)) ≤ dist (v.centeredFiltrationLift p) (v.centeredFiltrationLift p') := by
  refine (ge_of_tendsto (((by fun_prop : Continuous fun s : ℝ ↦ s * radialNorm p + √(radialNorm p ^ 2 * s + 2 * integratedDegreeDefect v u p) +
      (1 - s) * dist (v.centeredFiltrationLift p) (v.centeredFiltrationLift p') + (s * radialNorm p' + √(radialNorm p' ^ 2 * s + 2 * integratedDegreeDefect v u p'))).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_).trans_eq (by simp [h, h'])
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
  exact (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add (gap v hp hu hs) ((dist_geodesic_interpolate_le _ _ _ _ (Set.Ioo_subset_Icc_self hs)).trans_eq
    (by rw [dist_self, mul_zero, add_zero]))) ((dist_comm _ _).trans_le (gap v hp' hu hs)))

open Shukta.DigitFiltrations

open Finset in
theorem norm_move_eq_of_disjoint_support {p : IndexedPartitionFiltration RichIndex} {I} (hp : p.IsSupportedFiltration I) J B (hIB : I ⊆ B) :
    ∃ (g : DigitRenamingGroup) (J' : Finset RichIndex), Disjoint J' (B ∪ J) ∧ Renaming g.1 (J ∪ J') ∧
      (p.move g.1).IsSupportedFiltration ((I \ J) ∪ J') := by
  obtain ⟨σ, hσ1, -, hd, hfix⟩ := RenamingPerm.exists_disjoint_label_involution J B
  have hs := fun n ↦ by
    show (σ n).1 + 2 = n.1 + 2
    rw [hσ1]
  have hR := RenamingPerm.renaming_coordPermAction hs hfix
  refine ⟨⟨RenamingPerm.coordPermAction σ hs, ⟨_, hR⟩⟩, J.image σ, hd, hR,
    (hp.move (RenamingPerm.coordPartition_move_coordPerm hs I) (RenamingPerm.complCoord_move_coordPerm hs I)).isSupported_subset_mono ?_⟩
  intro m hm
  obtain ⟨n, hnI, rfl⟩ := mem_image.1 hm
  by_cases hJ : n ∈ J
  · exact mem_union_right _ (mem_image_of_mem σ hJ)
  · have hn' : n ∉ J.image σ := fun h ↦ disjoint_left.mp hd h (mem_union_left _ (hIB hnI))
    rw [hfix n (by simp [hJ, hn'])]
    exact mem_union_left _ (mem_sdiff.mpr ⟨hnI, hJ⟩)

end ShuktaAnalysis
end
open scoped NNReal BigOperators
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.MetricCone














theorem IsBoundedGridFiltration.mono' {L} [NormalizedCompleteValuedLattice L] {y : ValuedFiltration L} {δ R R' : ℝ} (h : IsBoundedGridFiltration y δ R) (hR : R ≤ R') :
    IsBoundedGridFiltration y δ R' :=
  ⟨h.1, HasBoundedSlopeRange.mono h.2 hR⟩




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
    simp only [map_cons, foldr_cons, mem_cons, foldr_box_eq_pair_of_support_two u hij hu t (nodup_cons.1 hl).2]
    by_cases hai : a = i
    · subst hai
      simp [ha, Ne.symm hij]
    · by_cases haj : a = j
      · subst haj
        simp only [ha, Ne.symm hai, false_or, if_false, true_or, if_true, box_zero_right]
        exact cone_box_comm _ _
      · simp [hu a hai haj, Ne.symm hai, Ne.symm haj]

open List in
/-- Shows that finite box convolution of splice configurations sums their weight vectors. -/
theorem finsetBox_spliceConfig_eq_sum (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (integerNodeProjectiveConv : IsIndependentDigitFamily Z) (hL : ∀ j, Loc (Z j)) {κ} s (τ : κ → ι → ℝ≥0) :
    finsetBoxFold s (fun i ↦ spliceConfig W Z (τ i)) = spliceConfig W Z (∑ i ∈ s, τ i) := by
  have h0 : spliceConfig W Z 0 = 0 := by simpa using spliceConfig_smul W (Z := Z) (0 : ℝ≥0) (0 : ι → ℝ≥0)
  have key : ∀ l : List κ, (l.map fun i ↦ spliceConfig W Z (τ i)).foldr (· ⊞₂ ·) 0 = spliceConfig W Z (l.map τ).sum := by
    intro l
    induction l <;> simp [*, discrete_window_support_bound W hK integerNodeProjectiveConv hL]
  rw [finsetBoxFold, key, Finset.sum_map_toList]

/-- Expresses the joint partition filtration of two distinct independent variables as a two-point splice configuration. -/
theorem partFiltration2_pair_eq_spliceConfig [DecidableEq ι] (integerNodeProjectiveConv : IsIndependentDigitFamily Z) (hL : ∀ j, Loc (Z j)) {i j} (hij : i ≠ j) :
    kernelPartitionFiltration W (commonRefinement (Z i) (Z j)) = spliceConfig W Z (Pi.single i 1 + Pi.single j 1) := by
  have hR : spliceConfig W Z (Pi.single i 1 + Pi.single j 1) = kernelPartitionFiltration W (Z i) ⊞₂ kernelPartitionFiltration W (Z j) := by
    unfold spliceConfig finsetBoxFold
    rw [foldr_box_eq_pair_of_support_two _ hij (fun k hki hkj ↦ by simp [hki, hkj]) _ (Finset.nodup_toList _)]
    simp [hij, Ne.symm hij]
  rw [hR]
  obtain ⟨g, I, hd, hI⟩ := integerNodeProjectiveConv.exists_disjoint_support_realization
  have key := (partition_joint_eq_box_of_indep (W := W) (indep_of_disjoint_coordinate_support (hI i) (hI j) (hd hij))).1
  rw [show commonRefinement (renameDigits g (Z i)) (renameDigits g (Z j)) = renameDigits g (commonRefinement (Z i) (Z j)) from rfl,
    ← smul_partitionFiltration g ((hL i).commonRefinement (hL j)), ← smul_partitionFiltration g (hL i), ← smul_partitionFiltration g (hL j), ← smul_box_eq] at key
  exact MulAction.injective g key

/-- Expresses the partition filtration of an injective subfamily of independent variables as a unit-weighted splice configuration. -/
theorem partFiltration2_comp_eq_spliceConfig [DecidableEq ι] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (integerNodeProjectiveConv : IsIndependentDigitFamily Z) (hL : ∀ j, Loc (Z j)) {κ} [Fintype κ]
    (e : κ → ι) (he : Function.Injective e) :
    kernelPartitionFiltration W (fun ω k ↦ Z (e k) ω) = spliceConfig W Z (∑ k, Pi.single (e k) 1) := by
  obtain ⟨g, I, hd, hI⟩ := integerNodeProjectiveConv.exists_disjoint_support_realization
  have hR := fun j ↦ (hL j).renameDigits g
  have hS : ∀ t : ι → ℝ≥0, g • spliceConfig W Z t = spliceConfig W (fun j ↦ renameDigits g (Z j)) t := fun t ↦ by
    simp only [spliceConfig, smul_finset_box_fold, smul_comm g, smul_partitionFiltration g (hL _)]
  refine MulAction.injective g ?_
  show g • _ = g • _
  rw [hS, smul_partitionFiltration g (Loc.indexedSubspaceProduct fun k ↦ hL (e k))]
  show kernelPartitionFiltration W (fun ω k ↦ renameDigits g (Z (e k)) ω) = _
  rw [(spliceConfig_one_eq_partitionFiltration W (DigitProbabilityLemmas.independent_family_of_disjoint_support (fun k ↦ hI (e k)) fun a b hab ↦ hd (he.ne hab))
    fun k ↦ hR (e k)).symm, ← finsetBox_spliceConfig_eq_sum W hK (DigitProbabilityLemmas.independent_family_of_disjoint_support hI hd) hR Finset.univ]
  simp only [spliceConfig_single_eq_smul]
  unfold spliceConfig
  simp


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
    fun _ _ e ↦ congrArg Prod.swap e

theorem indep_coordinate_digits_of_ne {σ} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)] [Fintype Θ]
    {T : ∀ α, DigitSampleSpace → Γ α} {G : DigitSampleSpace → Θ} (h : IsLocallyUniform (commonRefinement (fun ω α ↦ T α ω) G)) α :
    Indep (T α) (commonRefinement (fun ω (β : {β // β ≠ α}) ↦ T β ω) G) := by
  obtain ⟨hT, -, hTopPowFourLeG⟩ := locally_uniform_pair_iff.1 h
  refine indep_pair_right_of_indep_pair_left (locally_uniform_pair_iff.1 (DigitProbabilityLemmas.locally_uniform_comp_equiv hT (Equiv.piSplitAt α Γ))).2.2
    (hTopPowFourLeG.mono (fun ω ω' e ↦ Prod.ext (congrFun e α) (funext fun β ↦ congrFun e β)) (DigitProbabilityLemmas.determined_by_refl G))

end Vars

theorem joint_coords_factors_through_union {Γ Δ Θ : Type} {Z₁ : DigitSampleSpace → Γ} {Z₂ : DigitSampleSpace → Δ} {Z : DigitSampleSpace → Θ} (h₁ : IsDeterminedBy Z₁ Z) (h₂ : IsDeterminedBy Z₂ Z) :
    IsDeterminedBy (commonRefinement Z₁ Z₂) Z := fun ω ω' e ↦ Prod.ext (h₁ ω ω' e) (h₂ ω ω' e)


/-- Telescopes coordinatewise update lower bounds over a finite index set to bound ψ x₁ - ψ x₀. -/
theorem sum_increment_le_of_coord_update {σ : Type} [Fintype σ] [DecidableEq σ] {X : Type} (ψ : (σ → X) → ℝ) (x₀ x₁ : σ → X)
    (δ : σ → ℝ)
    (h : ∀ (S : Finset σ) (α : σ), α ∉ S → ψ (fun β ↦ if β ∈ S then x₁ β else x₀ β) + δ α ≤
      ψ (Function.update (fun β ↦ if β ∈ S then x₁ β else x₀ β) α (x₁ α))) :
    ψ x₀ + ∑ α, δ α ≤ ψ x₁ := by
  have key : ∀ S : Finset σ, ψ x₀ + ∑ α ∈ S, δ α ≤ ψ (fun β ↦ if β ∈ S then x₁ β else x₀ β) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert α S ha ih =>
      rw [Finset.sum_insert ha]
      have step := h S α ha
      rw [show Function.update (fun β ↦ if β ∈ S then x₁ β else x₀ β) α (x₁ α) = fun β ↦ if β ∈ insert α S then x₁ β else x₀ β from
        funext fun β ↦ by by_cases hb : β = α <;> simp [hb]] at step
      linarith
  simpa using key Finset.univ










end ShuktaAnalysis
namespace ShuktaAnalysis
namespace ScalarQuotientBox
open Shukta Shukta.DigitFiltrations MeasureTheory













theorem uniformEventProb_mono {A B : DigitSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : uniformEventProb A ≤ uniformEventProb B :=
  measureReal_mono h

theorem event_prob_or_le_add A B : uniformEventProb (fun ω ↦ A ω ∨ B ω) ≤ uniformEventProb A + uniformEventProb B :=
  measureReal_union_le _ _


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
  have hPreservedCondition : ValuedFiltration.IsOppositeFiltration (B.top W) (B.negateInput W) :=
    (cone_box_comm _ _).trans (FiniteDigitModels.block_complement_box_top_zero B)
  have hoff : ∀ y : W.M.F, IsFixedOverVariable Z₀ y →
      ValuedFiltration.IsSplitAlongFiltration (B.top W) (B.negateInput W) y ∧ conePairing (B.top W) y = 0 ∧ conePairing (B.negateInput W) y = 0 :=
    fun y hy ↦ away_compatible_with_opposite hPreservedCondition ⟨(replication_bound (W := W) B).1, (finitely_supported_top (W := W) B).1⟩
      ⟨(replication_bound (W := W) B).2, (finitely_supported_top (W := W) B).2⟩ (IsFixedOverVariable.complCoordPartition hy hLiftComplementCompatibility)
  have hU : ∀ v ∈ insert w N, IsFixedOverVariable Z₀ (update z w (t • kernelPartitionFiltration W T) v) := by
    intro v hv
    rcases eq_or_ne v w with rfl | h
    · simpa using (fixed_over_variable_is_closed_cone Z₀).1.smul t _ ((partitionFiltration_fixed_by_stabilizer (W := W) hT).mono hTransportedInputIndependent)
    · simpa [update_of_ne h] using hfix v ((mem_insert.1 hv).resolve_left h)
  have hk := fun v hv ↦ (hoff _ (hU v hv)).1
  have hIndexedComparison : projectiveConv p (insert w N) (update z w (t • kernelPartitionFiltration W T ⊞₂ t • kernelPartitionFiltration W R)) s =
      projectiveConv p (insert w N) (fun v ↦ update z w (t • kernelPartitionFiltration W T) v ⊞₂ (if v = w then t else 0) • B.top W) s := by
    apply projective_conv_congr_nodes
    intro v _
    by_cases h : v = w <;> simp [h, hLiftCompatibility.top]
  have hip : conePairing (projectiveConv p (insert w N) (update z w (t • kernelPartitionFiltration W T)) s) (B.top W) = 0 := by
    linarith [(hPreservedCondition.is_split_along_iff_pairing_sum_zero _).1 (compatible_projective_conv p _ _ s hPreservedCondition hk),
      sum_pairing_le_projective_conv p (insert w N) (update z w (t • kernelPartitionFiltration W T)) s (B.top W),
      sum_pairing_le_projective_conv p (insert w N) (update z w (t • kernelPartitionFiltration W T)) s (B.negateInput W),
      sum_eq_zero fun v hv ↦ (cone_pairing_comm _ _).trans (hoff _ (hU v hv)).2.1, sum_eq_zero fun v hv ↦ (cone_pairing_comm _ _).trans (hoff _ (hU v hv)).2.2]
  rw [hIndexedComparison, projective_conv_box_smul_common p _ _ _ hPreservedCondition hk, sum_ite_eq' , if_pos (mem_insert_self w N), radial_norm_sq_box, radial_norm_smul,
    cone_pairing_smul_right, hip, mul_pow, hLiftCompatibility.top, norm_sq_partitionFiltration hR.1]
  ring

open Shukta Shukta.DigitFiltrations

open Classical Finset Equiv Fintype in
/-- Constructs a bijection between equinumerous finite types achieving maximal fiber overlap on every label. -/
theorem exists_equiv_maximal_fiber_overlap {α β L : Type} [Fintype α] [Fintype β] [Fintype L] (hc : card α = card β)
    (a : α → L) (b : β → L) : ∃ g : α ≃ β,
      ∑ l, min (univ.filter fun x ↦ a x = l).card (univ.filter fun y ↦ b y = l).card ≤ (univ.filter fun x ↦ b (g x) = a x).card := by
  obtain ⟨g, -, hg⟩ := (univ : Finset (α ≃ β)).exists_max_image
    (fun g ↦ (univ.filter fun x ↦ b (g x) = a x).card) ⟨equivOfCardEq hc, mem_univ _⟩
  refine ⟨g, ?_⟩
  rw [card_eq_sum_card_fiberwise (f := a) (t := univ) fun _ _ ↦ mem_univ _]
  refine sum_le_sum fun l _ ↦ ?_
  by_contra hlt
  push_neg at hlt
  obtain ⟨x, hxl, hxb⟩ : ∃ x, a x = l ∧ b (g x) ≠ l := by
    by_contra h
    push_neg at h
    exact absurd (card_le_card fun z hz ↦ by simp at hz; simp [hz, h z hz]) (not_le.2 (hlt.trans_le (min_le_left _ _)))
  obtain ⟨y, hyl, hya⟩ : ∃ y, b y = l ∧ a (g.symm y) ≠ l := by
    by_contra h
    push_neg at h
    exact absurd (card_le_card_of_injOn g.symm (fun z hz ↦ by simp at hz; simp [hz, h z hz]) fun _ _ _ _ e ↦ g.symm.injective e) (not_le.2 (hlt.trans_le (min_le_right _ _)))
  refine absurd (card_lt_card ((ssubset_iff_of_subset fun z hz ↦ ?_).2 ⟨x, ?_, ?_⟩)) (not_lt.2 (hg ((swap x (g.symm y)).trans g) (mem_univ _)))
  · simp only [mem_filter, mem_univ, true_and] at hz ⊢
    rw [trans_apply, swap_apply_of_ne_of_ne (by rintro rfl; exact hxb (hz.trans hxl)) (by rintro rfl; rw [apply_symm_apply, hyl] at hz; exact hya hz.symm)]
    exact hz
  · rw [mem_filter, trans_apply, swap_apply_left, apply_symm_apply, hyl, hxl]; exact ⟨mem_univ _, rfl⟩
  · simp [hxl, hxb]

theorem uniformEventProb_not {A} (hA : Loc A) : uniformEventProb (fun ω ↦ ¬ A ω) = 1 - uniformEventProb A := by
  unfold uniformEventProb
  have hs := DigitProbabilityLemmas.measurable_set_of_local_event hA
  rw [show {ω | ¬ A ω} = {ω | A ω}ᶜ from rfl, MeasureTheory.measureReal_compl hs, MeasureTheory.probReal_univ]

open DigitProbabilityLemmas Nat Finset Fintype in
/-- Constructs a uniform coupling measurable with respect to an independent pair (T, R) preserving a mismatch probability bound. -/
theorem exists_coupled_uniform_approx {Γ₁ Γ} [Fintype Γ₁] [Fintype Γ] [AddCommGroup Γ] {T : DigitSampleSpace → Γ₁} {R : DigitSampleSpace → Γ}
    (hT : IsLocallyUniform T) (hR : IsLocallyUniform R) (hi : Indep T R) (κ : Γ₁ → Γ) {E' : DigitSampleSpace → Γ} (hE : IsLocallyUniform E') {τ}
    (hτ : uniformEventProb (fun ω ↦ E' ω ≠ κ (T ω)) ≤ τ) :
    ∃ (E'' : DigitSampleSpace → Γ) (Z : DigitSampleSpace → Γ₁), IsLocallyUniform (commonRefinement E'' Z) ∧ IsDeterminedBy (commonRefinement E'' Z) (commonRefinement T R) ∧
      IsDeterminedBy (commonRefinement T R) (commonRefinement E'' Z) ∧ uniformEventProb (fun ω ↦ E'' ω ≠ κ (T ω)) ≤ τ := by
  classical
  obtain ⟨ω₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure digitProductMeasure
  have : Nonempty Γ₁ := ⟨T ω₀⟩
  have : Nonempty Γ := ⟨R ω₀⟩
  obtain ⟨g, hsum⟩ := exists_equiv_maximal_fiber_overlap (by rw [Fintype.card_prod, Fintype.card_prod, mul_comm]) (fun p : Γ₁ × Γ ↦ κ p.1) (fun q : Γ × Γ₁ ↦ q.1)
  have hTR := locally_uniform_pair_iff.mpr ⟨hT, hR, hi⟩
  refine ⟨fun ω ↦ (g (T ω, R ω)).1, fun ω ↦ (g (T ω, R ω)).2, locally_uniform_comp_equiv hTR g, fun _ _ h ↦ congrArg (fun p ↦ ((g p).1, (g p).2)) h,
    fun _ _ h ↦ g.injective (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)), ?_⟩
  have hA : Loc (fun ω ↦ E' ω = κ (T ω)) := (hE.1.commonRefinement hT.1).comp (fun p : Γ × Γ₁ ↦ p.1 = κ p.2)
  have hN₁ : (0 : ℝ) < card Γ₁ := by positivity
  have hN₂ : (0 : ℝ) < card Γ := by positivity
  have h1 : ∀ e, (univ.filter fun p : Γ₁ × Γ ↦ κ p.1 = e).card = (univ.filter fun t ↦ κ t = e).card * card Γ := fun e ↦ by
    rw [← univ_product_univ, filter_product_left fun a ↦ κ a = e, card_product, Finset.card_univ]
  have h2 : ∀ e, (univ.filter fun q : Γ × Γ₁ ↦ q.1 = e).card = card Γ₁ := fun e ↦ by
    rw [Finset.card_filter, Fintype.sum_prod_type]; simp [apply_ite]
  simp_rw [h1, h2] at hsum
  have hle : uniformEventProb (fun ω ↦ E' ω = κ (T ω)) * (card Γ₁ * card Γ) ≤
      (univ.filter fun x : Γ₁ × Γ ↦ (g x).1 = κ x.1).card := by
    refine le_trans ?_ (Nat.cast_le.2 hsum)
    rw [← sum_joint_atom_prob_eq_event hE.1 hA (s := univ) fun _ _ ↦ mem_univ _, sum_mul]
    simp only [Nat.cast_sum, Nat.cast_min, Nat.cast_mul]
    refine sum_le_sum fun e _ ↦ le_min ?_ ?_
    · have := (ScalarQuotientBox.uniformEventProb_mono fun ω (h : E' ω = e ∧ E' ω = κ (T ω)) ↦ h.2.symm.trans h.1).trans_eq
        (event_prob_of_locally_uniform hT fun t ↦ κ t = e)
      simp only [SharedLabelAssignment.uniformEventProb] at this
      rw [le_div_iff₀ hN₁] at this
      linarith [mul_le_mul_of_nonneg_right this hN₂.le]
    · have := (ScalarQuotientBox.uniformEventProb_mono fun ω (h : E' ω = e ∧ E' ω = κ (T ω)) ↦ h.1).trans_eq (hE.2 e)
      rw [le_div_iff₀ hN₂] at this
      linarith [mul_le_mul_of_nonneg_left this hN₁.le]
  have hsplit := card_filter_add_card_filter_not (s := univ) fun x : Γ₁ × Γ ↦ (g x).1 = κ x.1
  rw [Finset.card_univ, Fintype.card_prod] at hsplit
  have := congrArg (fun n : ℕ ↦ (n : ℝ)) hsplit
  push_cast at this
  rw [uniformEventProb_not hA] at hτ
  refine (event_prob_of_locally_uniform hTR fun p : Γ₁ × Γ ↦ (g p).1 ≠ κ p.1).trans_le ?_
  simp only [SharedLabelAssignment.uniformEventProb, Fintype.card_prod, cast_mul]
  convert (div_le_iff₀ (by positivity)).2 (show ((univ.filter fun x : Γ₁ × Γ ↦ ¬ (g x).1 = κ x.1).card : ℝ) ≤ τ * (card Γ₁ * card Γ) by
    linarith [mul_le_mul_of_nonneg_right hτ (by positivity : (0 : ℝ) ≤ card Γ₁ * card Γ)])

end ShuktaAnalysis
end
end
end
