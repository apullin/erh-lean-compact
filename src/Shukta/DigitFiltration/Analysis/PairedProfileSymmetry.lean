module

public import Shukta.DigitFiltration.Profiles.LogarithmicPairings
import Shukta.DigitFiltration.Probability.LeaveOneOutProjection
public import Shukta.DigitFiltration.Analysis.ProfileInterlacing
public import Shukta.DigitFiltration.Analysis.InterpolationScales
public import Shukta.DigitFiltration.Analysis.QuarticSmoothing

/-! Combines profile-swap averaging and shear invariance with projection, cancellation, and quantitative error bounds for a theta step. -/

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
