module

public import DigitFiltration.Profiles.LogarithmicPairings
public import DigitFiltration.Assembly.FlatDigitBoxes
public import Amplification.Theta.ProfileInterlacing
public import DigitFiltration.Projective.SlicesAndFlats
public import Amplification.Windows.InterpolationScales
public import Shukta.AnalyticPrerequisites
public import DigitFiltration.Windows.AnalyticSetup
public import ShuktaDegree.Elimination.LocalMatrixDefects
public import DigitFiltration.Assembly.ProfileOrder
public import DigitFiltration.Probability.SampleSpaces
public import DigitFiltration.Equivariance.PrimePowerActions
import DigitFiltration.Probability.LeaveOneOutProjection
import DigitFiltration.Replication.IndependentCones
import Filtration.Geometry.CatZeroSpaces
public import PolynomialFiltration.GeneratedPairings
public import DigitFiltration.Probability.StabilizerGeometry
public import ShuktaDegree.Nodes.FiniteJetProfilesPart4
public import PolynomialFiltration.TwistedFramePullbacks
public import ShuktaDegree.LatticeDegrees
public import RankedSubspace.ConstraintRealization
public import ShuktaDegree.Elimination.PivotDerivations
public import ShuktaDegree.Nodes.GridMidpointEstimates
public import DigitFiltration.Profiles.CombinationCores
public import Filtration.Partition.GaussianPairLaws
public import Filtration.Valued.ConvolutionMetric
public import DigitFiltration.Projective.IndexedConvolution
import DigitFiltration.Assembly.TruncationAndStability
import DigitFiltration.Probability.PartitionComplements
import DigitFiltration.Profiles.FiberFieldExpansion
import DigitFiltration.Profiles.GaussianMomentBoundsPart2
import DigitFiltration.Lifts.AdaptedResidueBases
import Filtration.Valued.OppositePairings

/-! Combines profile-swap averaging and shear invariance with projection, cancellation, and quantitative error bounds for a theta step. -/

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone
namespace PairedProfileSymmetry

/-- Takes the pointwise arithmetic mean of two digit profiles. -/
def averageDigitProfile (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun i μ => (a i μ + c i μ) / 2

theorem bounded_decreasing_profile_const_smul {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (t : ℝ≥0) : IsBoundedDecreasingDigitProfile n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hB m μ
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hd m μ
  · simp [hz m hm']

theorem bounded_profile_average {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) :
    IsBoundedDecreasingDigitProfile n (averageDigitProfile a c) := by
  obtain ⟨ham, ⟨A, hA⟩, hVectorSupportBound, hProfileSupportedBelowLength⟩ := ha
  obtain ⟨hSecondBasisCoordinateEq, ⟨C, hC⟩, hcd, hcz⟩ := hc
  refine ⟨fun m => ((ham m).add (hSecondBasisCoordinateEq m)).div_const 2, ⟨(A + C) / 2, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold averageDigitProfile
    gcongr
    · exact hA m μ
    · exact hC m μ
  · unfold averageDigitProfile
    gcongr
    · exact hVectorSupportBound m μ
    · exact hcd m μ
  · funext μ
    simp [averageDigitProfile, hProfileSupportedBelowLength m hm, hcz m hm]

section ShuktaAnalyticData
variable (w : ShuktaAnalyticData) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ}
include hP

private theorem multidigit_assembly_eq_core_image {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) :
    w.assembleDigitBox P n a E = (w.core P).levelSliceRel (Cone.assembleDigitBox (w.sys P hP) n a fun o α => E α o) := by
  unfold ShuktaAnalyticData.assembleDigitBox Cone.assembleDigitBox ShuktaAnalyticData.specialFiberDigitFiltration
  simp only [dif_pos hP]
  rw [level_slice_finset_box_sum]

/-- When the second profile is dominated by the first, shearing the second coordinate preserves the paired assembly. -/
theorem pair_assembly_ordered_shear_eq {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c)
    (hca : ∀ m μ, c m μ ≤ a m μ) {E₀ E₁ : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o α => ![E₀, E₁] α o)
    (β : (ZMod ((P : ℕ) ^ n))ˣ) (χ : ZMod ((P : ℕ) ^ n)) :
    w.assembleDigitBox P n ![a, c] ![E₀, fun o => (β : ZMod ((P : ℕ) ^ n)) * E₁ o + χ * E₀ o] = w.assembleDigitBox P n ![a, c] ![E₀, E₁] := by
  rw [multidigit_assembly_eq_core_image w hP, multidigit_assembly_eq_core_image w hP]
  congr 1
  have hA : ∀ α, IsBoundedDecreasingDigitProfile n (![a, c] α) := by
    intro α
    fin_cases α
    · exact ha
    · exact hc
  have key := Cone.digit_box_eq_of_dominated_shear (w.sys P hP) hA (α := 1) (γ := 0) (by decide) 0
    (fun m μ _ => by simpa using hca m μ) β χ hE
  convert key using 2
  funext o α
  fin_cases α <;> simp [Function.update]

theorem pair_assembly_swap_coordinates (a c : ℕ → ℝ → ℝ≥0) (F₀ F₁ : DigitSampleSpace → ZMod ((P : ℕ) ^ n)) :
    w.assembleDigitBox P n ![a, c] ![F₀, F₁] = w.assembleDigitBox P n ![c, a] ![F₁, F₀] := by
  unfold ShuktaAnalyticData.assembleDigitBox
  rw [fin_two_filtration_convolution, fin_two_filtration_convolution]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  exact cone_box_comm _ _

/-- The half-weighted box sum of a pair assembly and its profile swap is the assembly with both profiles averaged. -/
theorem half_box_swapped_pair_eq_average {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) {F : Fin 2 → DigitSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hF : IsLocallyUniform fun o α => F α o) :
    (1 / 2 : ℝ≥0) • w.assembleDigitBox P n ![a, c] F ⊞₂ (1 / 2 : ℝ≥0) • w.assembleDigitBox P n ![c, a] F =
      w.assembleDigitBox P n ![averageDigitProfile a c, averageDigitProfile a c] F := by
  have hA : ∀ α, IsBoundedDecreasingDigitProfile n (![a, c] α) := by
    intro α; fin_cases α
    · exact ha
    · exact hc
  have hB : ∀ α, IsBoundedDecreasingDigitProfile n (![c, a] α) := by
    intro α; fin_cases α
    · exact hc
    · exact ha
  rw [multidigit_assembly_eq_core_image w hP, multidigit_assembly_eq_core_image w hP, multidigit_assembly_eq_core_image w hP, ← Core.core_map_smul, ← Core.core_map_smul, ← Core.core_map_box,
    ← Cone.assemble_digit_box_smul (w.sys P hP) hA _ hF, ← Cone.assemble_digit_box_smul (w.sys P hP) hB _ hF]
  have e1 := Cone.assemble_digit_box_add (w.sys P hP) (A := (1 / 2 : ℝ≥0) • ![a, c]) (B := (1 / 2 : ℝ≥0) • ![c, a])
    (fun α => bounded_decreasing_profile_const_smul (hA α) _) (fun α => bounded_decreasing_profile_const_smul (hB α) _) hF
  rw [← e1]
  congr 2
  funext α i μ
  fin_cases α <;> simp [averageDigitProfile] <;> ring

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


theorem fin_two_family_eq_pair {X : Type} (F : Fin 2 → X) : F = ![F 0, F 1] := by
  funext α
  fin_cases α <;> rfl

/-- Adds a unit multiple of the second coordinate to the first and negates the second coordinate. -/
def add_scaled_second_neg_equiv {m : ℕ} (β : (ZMod m)ˣ) : (Fin 2 → ZMod m) ≃ (Fin 2 → ZMod m) where
  toFun x := ![(β : ZMod m) * x 1 + 1 * x 0, -x 1]
  invFun y := ![y 0 + (β : ZMod m) * y 1, -y 1]
  left_inv x := by
    funext α
    fin_cases α <;> simp <;> ring
  right_inv y := by
    funext α
    fin_cases α <;> simp <;> ring

/-- Keeps the first coordinate and replaces the second by the first plus a unit multiple of the second. -/
def firstAddScaledSecondEquiv {m : ℕ} (β : (ZMod m)ˣ) : (Fin 2 → ZMod m) ≃ (Fin 2 → ZMod m) where
  toFun x := ![x 0, (β : ZMod m) * x 1 + 1 * x 0]
  invFun y := ![y 0, ((β⁻¹ : (ZMod m)ˣ) : ZMod m) * (y 1 - y 0)]
  left_inv x := by
    funext α
    fin_cases α <;> simp [← mul_assoc]
  right_inv y := by
    funext α
    fin_cases α <;> simp [← mul_assoc]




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
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hy 2
  have hz2 : dist x z ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hz 2
  have hPositiveOrNonneg : 0 ≤ t := ht.1
  have hAlmostEverywhereCondition : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hm : 0 ≤ t * (1 - t) * dist y z ^ 2 := mul_nonneg (mul_nonneg hPositiveOrNonneg hAlmostEverywhereCondition) (sq_nonneg _)
  have hsq : dist x (CompleteCAT0Space.geodesicInterpolate y z t) ^ 2 ≤ r ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hy2 hAlmostEverywhereCondition, mul_le_mul_of_nonneg_left hz2 hPositiveOrNonneg]
  rw [dist_comm]
  exact (pow_le_pow_iff_left₀ dist_nonneg hr two_ne_zero).1 hsq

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
      ((hu.1 α).1.commonRefinement (hu'.1 α).1).comp fun x : ZMod (p ^ n) × ZMod (p ^ n) => x.1 - x.2
    have hH := entropy_le_of_prob_ne_constant hloc 0
    have hpr : (uniformEventProb fun o => F o α - F' o α ≠ 0) = uniformEventProb fun o => F o α ≠ F' o α :=
      DigitProbabilityLemmas.fin_prob_congr fun o => sub_ne_zero
    rw [hpr, ZMod.card, Nat.cast_pow, Real.log_pow] at hH
    have h0 := DigitProbabilityLemmas.uniform_event_prob_nonneg (fun o => F o α ≠ F' o α)
    have h1 := DigitProbabilityLemmas.finite_entropy_formula (fun o => F o α ≠ F' o α)
    have hb := bin_entropy_le_three_mul_rpow h0 h1
    have hr : (uniformEventProb fun o => F o α ≠ F' o α) ^ ((3 : ℝ) / 4) ≤ τ'' ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow h0 (hτ α) (by norm_num)
    have hl : 0 ≤ (n : ℝ) * Real.log p :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg _)
    rw [entropyMismatchRadius]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_le_mul_of_nonneg_right (hτ α) hl]
  calc dist (Cone.assembleDigitBox exteriorLabel n A F) (Cone.assembleDigitBox exteriorLabel n A F')
      ≤ ∑ α ∈ Finset.univ, dist (assemblePrimePowerDigitFiltration exteriorLabel n (A α) fun o => F o α) (assemblePrimePowerDigitFiltration exteriorLabel n (A α) fun o => F' o α) :=
        dist_finset_box_fold_le_sum _ _ _
    _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), 4 * ϱ * entropyMismatchRadius τ'' (n * Real.log p) :=
        Finset.sum_le_sum fun α _ => hPointwiseTermControl α
    _ = 4 * ϱ * Fintype.card σ * entropyMismatchRadius τ'' (n * Real.log p) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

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
    have hloc : Loc (fun o => F o α ≠ f α (Z o)) :=
      DigitProbability.loc_map_pair (hu.1 α).1 integerNodeProjectiveConv (fun x y => x ≠ f α y)
    have hC : uniformEventProb (fun o => renameDigits g F o α ≠ f α (Z o)) = uniformEventProb (fun o => F o α ≠ f α (Z o)) := by
      rw [← digit_event_prob_rename g hloc]
      congr 1
      funext o
      simp only [renameDigits, Function.comp_apply, hZ']
    calc uniformEventProb (fun o => F o α ≠ renameDigits g F o α)
        ≤ uniformEventProb (fun o => F o α ≠ f α (Z o)) + uniformEventProb (fun o => renameDigits g F o α ≠ f α (Z o)) :=
          DigitProbability.eventProb_le_add_of_covered fun o h1 h2 h3 => h3 ((not_not.1 h1).trans (not_not.1 h2).symm)
      _ ≤ 2 * τ' := by rw [hC]; linarith [hf α]
  obtain ⟨I, hI⟩ := integerNodeProjectiveConv
  obtain ⟨J, shift_scale_tendsto_atTop⟩ := hF.1
  have hJointDependenceSupport : DependsOn F ((I ∪ J : Finset RichIndex) : Set RichIndex) :=
    shift_scale_tendsto_atTop.mono (Finset.coe_subset.2 Finset.subset_union_right)
  have hUpperDigitRepresentation : DependsOn Z ((I ∪ J : Finset RichIndex) : Set RichIndex) :=
    hI.mono (Finset.coe_subset.2 Finset.subset_union_left)
  have hCopySupportControl : IsFixedOffCoordinates (I ∪ J) (Cone.assembleDigitBox exteriorLabel n A F) := (Cone.digit_box_stabilizer_fixed exteriorLabel hA hF).fixed_off_of_depends_on hJointDependenceSupport
  have hmem := StabilizerProjection.proj_stabilizer_mem_of_orbit_mem (I₀ := ∅) (Finset.disjoint_empty_right _) hUpperDigitRepresentation hCopySupportControl
    (closed_ball_is_geodesically_convex (Cone.assembleDigitBox exteriorLabel n A F) hEtaPos) (fun g _ hg _ _ => by
      rw [Metric.mem_closedBall, (Cone.digit_box_replication_family exteriorLabel hA).eqv g F hF, dist_comm]
      exact multidigit_dist_le_mismatch_modulus exteriorLabel hA hShiftNonneg hF (hF.renameDigits g) (hConjugatedMem g hg))
  rw [Metric.mem_closedBall] at hmem
  rw [dist_comm]
  exact hmem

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

theorem ShuktaAnalyticData.multidigit_assembly_as_core_level_slice (w : ShuktaAnalyticData) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) :
    w.assembleDigitBox P n a E = (w.core P).levelSliceRel (Cone.assembleDigitBox (w.sys P h7) n a fun o α => E α o) := by
  unfold ShuktaAnalyticData.assembleDigitBox Cone.assembleDigitBox
  rw [level_slice_finset_box_sum]
  simp only [ShuktaAnalyticData.specialFiberDigitFiltration, dif_pos h7]

/-- Joint uniformity of a family on a sum type gives uniformity of both subfamilies and independence between them. -/
theorem uniform_sum_family_split {m : ℕ} [NeZero m] {E : σ → DigitSampleSpace → ZMod m} {E' : σ' → DigitSampleSpace → ZMod m}
    (h : IsLocallyUniform fun o α => Sum.elim E E' α o) :
    IsLocallyUniform (fun o α => E α o) ∧ IsLocallyUniform (fun o α => E' α o) ∧ Indep (fun o α => E α o) (fun o α => E' α o) :=
  locally_uniform_pair_iff.1 (DigitProbabilityLemmas.locally_uniform_comp_equiv h (Equiv.sumArrowEquivProdArrow σ σ' (ZMod m)))

section Core
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (exteriorLabel : Shukta.DigitFiltrationSynthesis.FiltrationMatrixInput D) {n : ℕ}

/-- A partition projection discards the assembly of the extra coordinates when they are independent of the partition and retained coordinates. -/
theorem project_sum_assembly_drop_indep {A : σ → ℕ → ℝ → ℝ≥0} {A' : σ' → ℕ → ℝ → ℝ≥0} (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α))
    (hA' : ∀ α, IsBoundedDecreasingDigitProfile n (A' α)) {E : σ → DigitSampleSpace → ZMod (p ^ n)} {E' : σ' → DigitSampleSpace → ZMod (p ^ n)}
    (hU : IsLocallyUniform fun o α => Sum.elim E E' α o) {Γ : Type} {V : DigitSampleSpace → Γ}
    (hi : Indep (fun o α => E' α o) (commonRefinement V fun o α => E α o)) :
    projFixedOverVariable V (Cone.assembleDigitBox exteriorLabel n (Sum.elim A A') fun o α => Sum.elim E E' α o) =
      projFixedOverVariable V (Cone.assembleDigitBox exteriorLabel n A fun o α => E α o) := by
  obtain ⟨hE, hPointwiseCompatibility, -⟩ := uniform_sum_family_split hU
  have hCombinedProfileOrPowerBound : ∀ α, IsBoundedDecreasingDigitProfile n (Sum.elim A A' α) := by
    rintro (α | α)
    · exact hA α
    · exact hA' α
  rw [Cone.assemble_digit_box_sum_index exteriorLabel hCombinedProfileOrPowerBound hU, MetricCone.cone_box_comm]
  exact proj_box_eq_proj_right_of_indep hi (fun ω ω' h => congrArg Prod.fst h) ((Cone.digit_box_replication_family exteriorLabel hA').replication_bound _ hPointwiseCompatibility)
    (Cone.digit_box_stabilizer_fixed exteriorLabel hA' hPointwiseCompatibility) ((Cone.digit_box_stabilizer_fixed exteriorLabel hA hE).mono fun ω ω' h => congrArg Prod.snd h)


end Core

theorem projection_sampling_error_le_inv_sq {S : ℝ} (hS : 100 ≤ S) {N : ℕ} (hN : S ^ 20 ≤ N) {k : ℝ} (hk : k ≤ S⁻¹ ^ 4) :
    S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / Real.sqrt (N * (S⁻¹ ^ 9 / 2)) + k ≤ S⁻¹ ^ 2 := by
  have hS0 : 0 < S := by linarith
  have hNormOrOrbitWitness : 4 * S ^ 5 ≤ Real.sqrt (N * (S⁻¹ ^ 9 / 2)) := by
    rw [show 4 * S ^ 5 = Real.sqrt ((4 * S ^ 5) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : S ^ 20 * (S⁻¹ ^ 9 / 2) ≤ (N : ℝ) * (S⁻¹ ^ 9 / 2) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    have h2 : S ^ 20 * (S⁻¹ ^ 9 / 2) = S ^ 10 * S / 2 := by
      field_simp
    have h3 : (4 * S ^ 5) ^ 2 ≤ S ^ 10 * S / 2 := by
      have hAuxiliaryNumericBound : 0 < S ^ 10 := by positivity
      nlinarith
    linarith
  have hsq : 0 < Real.sqrt (N * (S⁻¹ ^ 9 / 2)) := lt_of_lt_of_le (by positivity) hNormOrOrbitWitness
  have h3 : 2 * S ^ 3 / Real.sqrt (N * (S⁻¹ ^ 9 / 2)) ≤ S⁻¹ ^ 2 / 2 := by
    rw [div_le_iff₀ hsq]
    calc 2 * S ^ 3 = S⁻¹ ^ 2 / 2 * (4 * S ^ 5) := by field_simp; ring
      _ ≤ S⁻¹ ^ 2 / 2 * Real.sqrt (N * (S⁻¹ ^ 9 / 2)) := by gcongr
  have hPositiveOrNonneg : 0 < S⁻¹ := inv_pos.2 hS0
  have hAlmostEverywhereCondition : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
  have h4 : S⁻¹ ^ 9 / 2 + S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 / 2 := by
    have h7 : S⁻¹ ^ 7 ≤ 1 / 100 := le_trans (pow_le_of_le_one hPositiveOrNonneg.le (by linarith) (by norm_num)) hAlmostEverywhereCondition
    have h2 : S⁻¹ ^ 2 ≤ 1 / 100 := le_trans (pow_le_of_le_one hPositiveOrNonneg.le (by linarith) (by norm_num)) hAlmostEverywhereCondition
    have hProductExpansion : S⁻¹ ^ 9 = S⁻¹ ^ 2 * S⁻¹ ^ 7 := by ring
    have hSecondDerivedBound : S⁻¹ ^ 4 = S⁻¹ ^ 2 * S⁻¹ ^ 2 := by ring
    have hp : 0 ≤ S⁻¹ ^ 2 := by positivity
    have a1 : S⁻¹ ^ 2 * S⁻¹ ^ 7 ≤ S⁻¹ ^ 2 * (1 / 100) := mul_le_mul_of_nonneg_left h7 hp
    have a2 : S⁻¹ ^ 2 * S⁻¹ ^ 2 ≤ S⁻¹ ^ 2 * (1 / 100) := mul_le_mul_of_nonneg_left h2 hp
    rw [hProductExpansion, hSecondDerivedBound]
    linarith
  linarith


/-- Regular scale parameters imply the listed growth, inverse-power, sample-size, and prime-weight bounds. -/
theorem regular_scale_numeric_bounds {ω : PrimeWeightDistribution} {S G : ℝ} (h : ShiftScaleData ω S G) :
    0 < S ∧ 1 ≤ G ∧ 100 ≤ G ^ 2 ∧ 1 / G ^ 2 ≤ S⁻¹ ^ 9 / 2 ∧ S ^ 3 ≤ G ^ 2 ∧ 4 * G ≤ G ^ 2 ∧
      2 * S ^ 20 ≤ G ^ 2 ∧ (G ^ 2) ^ 140 ≤ ω.Λ := by
  obtain ⟨hS, hFirstWitnessProperty, -, hΛ⟩ := h
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hScalePowersLeGrowth : ∀ k ≤ 50, S ^ k ≤ G := fun k hk => le_trans (pow_le_pow_right₀ hS1 hk) hFirstWitnessProperty
  have hBaseScaleLeGrowth : S ≤ G := by simpa using hScalePowersLeGrowth 1 (by norm_num)
  have hIntegrandFormula : 1 ≤ G := by linarith
  have hMeasurableRepresentativeEq : G ≤ G ^ 2 := by nlinarith
  have hDoubleScaleEstimate : 2 * S ^ 20 ≤ S ^ 21 := by
    rw [pow_succ]; nlinarith [pow_pos hS0 20]
  have hTwiceNinthPowerLeTenth : 2 * S ^ 9 ≤ S ^ 10 := by
    rw [pow_succ]; nlinarith [pow_pos hS0 9]
  refine ⟨hS0, hIntegrandFormula, by nlinarith, ?_, le_trans (hScalePowersLeGrowth 3 (by norm_num)) hMeasurableRepresentativeEq, by nlinarith,
    le_trans hDoubleScaleEstimate (le_trans (hScalePowersLeGrowth 21 (by norm_num)) hMeasurableRepresentativeEq), ?_⟩
  · have hArithmeticRewrite : 2 * S ^ 9 ≤ G ^ 2 := le_trans hTwiceNinthPowerLeTenth (le_trans (hScalePowersLeGrowth 10 (by norm_num)) hMeasurableRepresentativeEq)
    have hp : 0 < 2 * S ^ 9 := by positivity
    calc 1 / G ^ 2 ≤ 1 / (2 * S ^ 9) := one_div_le_one_div_of_le hp hArithmeticRewrite
      _ = S⁻¹ ^ 9 / 2 := by field_simp
  · calc (G ^ 2) ^ 140 = G ^ 280 := by ring
      _ ≤ G ^ 1000 := pow_le_pow_right₀ hIntegrandFormula (by norm_num)
      _ ≤ ω.Λ := hΛ

theorem uniform_sampling_error_le_inv_scale {S : ℝ} (hS : 100 ≤ S) {N : ℕ} (hN : S ^ 20 ≤ N) :
    S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / Real.sqrt N ≤ 1 / S := by
  have hS0 : 0 < S := by linarith
  have hNormOrOrbitWitness : S ^ 10 ≤ Real.sqrt N := by
    rw [show S ^ 10 = Real.sqrt ((S ^ 10) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hN)
  have hsq : 0 < Real.sqrt N := lt_of_lt_of_le (by positivity) hNormOrOrbitWitness
  have h1 : 2 * S ^ 3 / Real.sqrt N ≤ 1 / (2 * S) := by
    rw [div_le_div_iff₀ hsq (by positivity)]
    have hTerminalRelation : 4 ≤ S ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS 6)
    calc 2 * S ^ 3 * (2 * S) = 4 * S ^ 4 := by ring
      _ ≤ S ^ 6 * S ^ 4 := by gcongr
      _ = 1 * S ^ 10 := by ring
      _ ≤ 1 * Real.sqrt N := by gcongr
  have h2 : S⁻¹ ^ 9 / 2 ≤ 1 / (2 * S) := by
    have hPositiveOrNonneg : 0 < S⁻¹ := inv_pos.2 hS0
    have : S⁻¹ ^ 9 ≤ S⁻¹ := pow_le_of_le_one hPositiveOrNonneg.le (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
    have e : 1 / (2 * S) = S⁻¹ / 2 := by field_simp
    rw [e]; linarith
  have e : 1 / S = 1 / (2 * S) + 1 / (2 * S) := by field_simp; ring
  linarith

/-- A uniform penalty on exceptional primes increases the weighted sum by at most that penalty times the exceptional weight bound. -/
theorem weighted_sum_add_exception_penalty_le (ω : PrimeWeightDistribution) {f : Nat.Primes → ℝ} {Q : Nat.Primes → Prop} [DecidablePred Q]
    {C ε c : ℝ} (hC : 0 ≤ C) (hQ : ω.HasSmallExceptionalPrimeWeight ε Q) :
    ∑ P ∈ ω.S, ω.w P * (f P + c + (if Q P then 0 else C)) ≤ ∑ P ∈ ω.S, ω.w P * f P + c + C * ε := by
  have hQ' : ∑ P ∈ ω.S, (if ¬ Q P then ω.w P else 0) ≤ ε := by
    unfold PrimeWeightDistribution.HasSmallExceptionalPrimeWeight at hQ
    rw [Finset.sum_filter] at hQ
    convert hQ
  have hsum : ∑ P ∈ ω.S, ω.w P * (f P + c + (if Q P then 0 else C)) =
      ∑ P ∈ ω.S, ω.w P * f P + c * ∑ P ∈ ω.S, ω.w P + ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun P _ => by ring
  have hExceptionalPrimeEstimate : ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C) ≤ C * ε := by
    calc ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C)
        ≤ ∑ P ∈ ω.S, C * (if ¬ Q P then ω.w P else 0) := by
          refine Finset.sum_le_sum fun P _ => ?_
          by_cases hq : Q P
          · simp [hq]
          · simp [hq, mul_comm]
      _ = C * ∑ P ∈ ω.S, (if ¬ Q P then ω.w P else 0) := by rw [Finset.mul_sum]
      _ ≤ C * ε := mul_le_mul_of_nonneg_left hQ' hC
  rw [hsum, ω.prime_weights_sum_one, mul_one]
  linarith

theorem uniform_dependent_pair_fst {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Δ α)] {E : (α : σ) → DigitSampleSpace → Γ α}
    {Q : (α : σ) → DigitSampleSpace → Δ α} (h : IsLocallyUniform fun o α => (E α o, Q α o)) : IsLocallyUniform fun o α => E α o :=
  DigitProbabilityLemmas.locally_uniform_fst_of_pair (E := fun o α => E α o) (E' := fun o α => Q α o)
    (DigitProbabilityLemmas.locally_uniform_comp_equiv h (Equiv.arrowProdEquivProdArrow σ Γ Δ))

theorem uniform_sum_family_of_indep {m : ℕ} [NeZero m] {E : σ → DigitSampleSpace → ZMod m} {E' : σ' → DigitSampleSpace → ZMod m}
    (h : IsLocallyUniform fun o α => E α o) (h' : IsLocallyUniform fun o α => E' α o)
    (hi : Indep (fun o α => E α o) (fun o α => E' α o)) : IsLocallyUniform fun o α => Sum.elim E E' α o := by
  have := DigitProbabilityLemmas.locally_uniform_comp_equiv (locally_uniform_pair_iff.2 ⟨h, h', hi⟩) (Equiv.sumArrowEquivProdArrow σ σ' (ZMod m)).symm
  convert this using 1
  funext o β
  cases β <;> rfl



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

/-- Identifies the two indices of Fin two with the two summands of a sum of unit types. -/
def finTwoUnitSumEquiv : Fin 2 ≃ Unit ⊕ Unit where
  toFun i := if i = 0 then Sum.inl () else Sum.inr ()
  invFun := Sum.elim (fun _ => 0) fun _ => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ <;> rfl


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







theorem log_shift_radius_le_two_hundred_sq {S G σ : ℝ} (hS : 100 ≤ S) (hG : 1 ≤ G) (hRegularGrowthScaleBound : Real.log G ≤ S) (hσ : 1 ≤ σ) (hSigmaFixesCompl : σ ≤ S) :
    40 * σ * (1 + Real.log (σ * G ^ 2)) + 4 ≤ 200 * S ^ 2 := by
  have hScalePositive : 0 < σ := by linarith
  have hRequiredSideCondition : 0 < G := by linarith
  have hl : Real.log (σ * G ^ 2) = Real.log σ + 2 * Real.log G := by
    rw [Real.log_mul hScalePositive.ne' (by positivity), Real.log_pow]
    push_cast
    ring
  have hls : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos hScalePositive
  have hLogGNonneg : 0 ≤ Real.log G := Real.log_nonneg hG
  have hLogSigmaNonneg : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have h1 : 1 + Real.log (σ * G ^ 2) ≤ 1 + 3 * S := by rw [hl]; linarith
  have h2 : 0 ≤ 1 + Real.log (σ * G ^ 2) := by rw [hl]; linarith
  have h3 : 40 * σ * (1 + Real.log (σ * G ^ 2)) ≤ 40 * S * (1 + 3 * S) :=
    mul_le_mul (by linarith) h1 h2 (by linarith)
  nlinarith




private lemma scale_power_absorption_bounds {S : ℝ} (hS : 100 ≤ S) :
    100 * S ≤ S ^ 2 ∧ 100 * S ^ 2 ≤ S ^ 3 ∧ 100 * S ^ 3 ≤ S ^ 4 ∧ 4 * 10 ^ 4 * S ^ 5 ≤ S ^ 10 := by
  have hS0 : 0 ≤ S := by linarith
  have e2 : S ^ 2 = S * S := by ring
  have hFirstDerivedBound : S ^ 3 = S * S ^ 2 := by ring
  have hSecondDerivedBound : S ^ 4 = S * S ^ 3 := by ring
  have hCoordinateIdentity : S ^ 10 = S ^ 5 * S ^ 5 := by ring
  have hScalePowerComparison : (100 : ℝ) ^ 5 ≤ S ^ 5 := pow_le_pow_left₀ (by norm_num) hS 5
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e2]; exact mul_le_mul_of_nonneg_right hS hS0
  · rw [hFirstDerivedBound]; exact mul_le_mul_of_nonneg_right hS (by positivity)
  · rw [hSecondDerivedBound]; exact mul_le_mul_of_nonneg_right hS (by positivity)
  · rw [hCoordinateIdentity]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The cubed growth parameter controls the tolerances, height, total range and degree required for the shifted node construction. -/
theorem shift_parameters_le_cube {S G σ t₀ lam k ρ₀ B : ℝ} {Hn : ℕ} (hS : 100 ≤ S) (hFirstWitnessProperty : S ^ 50 ≤ G)
    (hRegularGrowthScaleBound : Real.log G ≤ S) (hσ : 1 ≤ σ) (hSigmaFixesCompl : σ ≤ S) (hScaledSizeComparison : Real.log Hn ≤ S) (hk : 0 ≤ k) (hNodeCountLeG : k ≤ G)
    (ht₀ : 1 ≤ t₀) (node_count_mul_scale_le_prime : k * t₀ = lam) (hLambdaLeG : lam ≤ G) (hFourLeShiftRadius : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) (hB₀ : 0 ≤ B)
    (hB : B ≤ G) :
    100 ≤ G ^ 3 ∧ 1 / G ^ 3 ≤ S⁻¹ ^ 10 ∧ S⁻¹ ^ 10 ≤ 1 ∧ Real.log Hn ≤ G ^ 3 ∧
      k * (t₀ * (S ^ 3 + ρ₀) + 3) ≤ G ^ 3 ∧
      lam * (B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G) ≤ G ^ 3 := by
  obtain ⟨p2, hFirstComponentRelation, hSecondComponentBound, hThousandLeScalePower⟩ := scale_power_absorption_bounds hS
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hScalePowTenBound : S ^ 10 ≤ G := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) hFirstWitnessProperty
  have hFourthLeTenth : S ^ 4 ≤ S ^ 10 := pow_le_pow_right₀ hS1 (by norm_num)
  have hIntegrandFormula : (1 : ℝ) ≤ G := by linarith
  have hRequiredSideCondition : (0 : ℝ) < G := by linarith
  have hGLeCube : G ≤ G ^ 3 := le_self_pow₀ hIntegrandFormula (by norm_num)
  have hGroupVolumeUpper : 100 * G ≤ G ^ 2 := by
    have e : G ^ 2 = G * G := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) hRequiredSideCondition.le
  have hCubeEqMulSq : G ^ 3 = G * G ^ 2 := by ring
  have hGrowthLogNonneg : 0 ≤ Real.log G := Real.log_nonneg hIntegrandFormula
  have hX : S ^ 3 + ρ₀ + 3 ≤ S ^ 4 := by linarith
  refine ⟨by linarith, ?_, ?_, by linarith, ?_, ?_⟩
  · rw [inv_pow, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  · exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1)
  · have h1 : k * (t₀ * (S ^ 3 + ρ₀) + 3) = lam * (S ^ 3 + ρ₀) + 3 * k := by rw [← node_count_mul_scale_le_prime]; ring
    rw [h1, hCubeEqMulSq]
    have h2 : lam * (S ^ 3 + ρ₀) ≤ G * (S ^ 3 + ρ₀) :=
      mul_le_mul_of_nonneg_right hLambdaLeG (by positivity)
    have h3 : G * (S ^ 3 + ρ₀ + 3) ≤ G * G ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith) hRequiredSideCondition.le
    have h4 : G * (S ^ 3 + ρ₀ + 3) = G * (S ^ 3 + ρ₀) + 3 * G := by ring
    linarith
  · have h1 : 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ 4 * 10 ^ 4 * S ^ 4 * S :=
      mul_le_mul (by linarith) hRegularGrowthScaleBound hGrowthLogNonneg (by positivity)
    have hOutputRelation : 4 * 10 ^ 4 * S ^ 4 * S = 4 * 10 ^ 4 * S ^ 5 := by ring
    have hB' : B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ G ^ 2 := by
      linarith
    have hEnlargedCostNonneg : 0 ≤ B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G := by positivity
    rw [hCubeEqMulSq]
    exact mul_le_mul hLambdaLeG hB' hEnlargedCostNonneg hRequiredSideCondition.le



/-- The scale separation hypotheses control the averaging loss, exceptional prime weight, approximation error and resulting range. -/
theorem theta_step_error_bounds {S G o t₀ lam k ρ₀ : ℝ} (hS : 100 ≤ S) (hFirstWitnessProperty : S ^ 50 ≤ G) (ho : o ≤ S⁻¹ ^ 8)
    (ht₀ : S ^ 4 ≤ t₀) (hInitialStepLeLambda : t₀ ≤ lam) (hk : 0 ≤ k) (hNodeCountLeG : k ≤ G) (hErrorRadiusGeFour : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) :
    (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * o ≤ 1 / S ∧ 2 * k * G⁻¹ ^ 2 + S⁻¹ ^ 10 ≤ S⁻¹ ^ 9 ∧
      4 * G⁻¹ ^ 2 + 2 / t₀ + lam⁻¹ * S⁻¹ ^ 10 ≤ S⁻¹ ^ 2 ∧ S ^ 3 + ρ₀ + 5 ≤ S ^ 7 := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  set x : ℝ := S⁻¹ with hScalarArgumentDef
  have hx0 : 0 < x := inv_pos.mpr hS0
  have hx : x ≤ 1 / 100 := by
    rw [hScalarArgumentDef, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hS
  have hScaleMulInvEqOne : S * x = 1 := by rw [hScalarArgumentDef]; field_simp
  have hScalePowFiftyBound : 0 < S ^ 50 := by positivity
  have hRequiredSideCondition : 0 < G := lt_of_lt_of_le hScalePowFiftyBound hFirstWitnessProperty
  have hIntegrability : G⁻¹ ≤ x ^ 50 := by
    rw [hScalarArgumentDef, inv_pow]
    exact inv_anti₀ hScalePowFiftyBound hFirstWitnessProperty
  have hInvGNonneg : 0 ≤ G⁻¹ := inv_nonneg.mpr hRequiredSideCondition.le
  have hFourthPowerScaleComparison : 0 < S ^ 4 := by positivity
  have hPositiveOrNonneg : 0 < t₀ := lt_of_lt_of_le hFourthPowerScaleComparison ht₀
  have hti : t₀⁻¹ ≤ x ^ 4 := by
    rw [hScalarArgumentDef, inv_pow]
    exact inv_anti₀ hFourthPowerScaleComparison ht₀
  have hli : lam⁻¹ ≤ x ^ 4 := (inv_anti₀ hPositiveOrNonneg hInitialStepLeLambda).trans hti
  have hIntersectionBasisIndependent : 0 ≤ lam⁻¹ := inv_nonneg.mpr (hPositiveOrNonneg.trans_le hInitialStepLeLambda).le
  have hPowerBudgetComparison : S ^ 3 + 201 * S ^ 2 + 6 ≤ S ^ 7 := by
    have h3 : S ^ 3 * 100 ≤ S ^ 3 * S := by
      apply mul_le_mul_of_nonneg_left hS (by positivity)
    have h2 : S ^ 2 * 100 ≤ S ^ 2 * S := by
      apply mul_le_mul_of_nonneg_left hS (by positivity)
    have h4 : S ^ 4 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have hTerminalRelation : (6 : ℝ) ≤ S ^ 2 := by nlinarith
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hK0 : 0 ≤ 1 + (S ^ 3 + ρ₀ + 5 + S ^ 2) := by positivity
    have h1 : (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * o ≤ (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * x ^ 8 :=
      mul_le_mul_of_nonneg_left ho hK0
    have h2 : (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) ≤ S ^ 7 := by linarith
    have h3 : (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * x ^ 8 ≤ S ^ 7 * x ^ 8 :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : S ^ 7 * x ^ 8 = x := by
      have : S ^ 7 * x ^ 8 = (S * x) ^ 7 * x := by ring
      rw [this, hScaleMulInvEqOne]; ring
    rw [one_div]
    linarith
  · have h1 : 2 * k * G⁻¹ ^ 2 ≤ 2 * G⁻¹ := by
      have hKMulInvGLeOne : k * G⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hRequiredSideCondition]; exact hNodeCountLeG
      have h5 : (k * G⁻¹) * G⁻¹ ≤ 1 * G⁻¹ := mul_le_mul_of_nonneg_right hKMulInvGLeOne hInvGNonneg
      calc 2 * k * G⁻¹ ^ 2 = 2 * ((k * G⁻¹) * G⁻¹) := by ring
        _ ≤ 2 * (1 * G⁻¹) := by linarith
        _ = 2 * G⁻¹ := by ring
    have h2 : 2 * G⁻¹ ≤ 2 * x ^ 50 := by linarith
    have h3 : 2 * x ^ 50 + x ^ 10 ≤ x ^ 9 := by
      have hInverseNinthPowerBound : 0 < x ^ 9 := by positivity
      have hExponentFortyComparison : x ^ 40 ≤ 1 := pow_le_one₀ hx0.le (by linarith)
      have hPowFortyOneBound : x ^ 41 ≤ x := by
        calc x ^ 41 = x * x ^ 40 := by ring
          _ ≤ x * 1 := mul_le_mul_of_nonneg_left hExponentFortyComparison hx0.le
          _ = x := by ring
      have hs : 2 * x ^ 41 + x ≤ 1 := by linarith
      calc 2 * x ^ 50 + x ^ 10 = x ^ 9 * (2 * x ^ 41 + x) := by ring
        _ ≤ x ^ 9 * 1 := mul_le_mul_of_nonneg_left hs hInverseNinthPowerBound.le
        _ = x ^ 9 := by ring
    linarith
  · have h1 : 4 * G⁻¹ ^ 2 ≤ 4 * x ^ 100 := by
      have : G⁻¹ ^ 2 ≤ (x ^ 50) ^ 2 := pow_le_pow_left₀ hInvGNonneg hIntegrability 2
      rw [← pow_mul] at this
      linarith
    have h2 : 2 / t₀ ≤ 2 * x ^ 4 := by
      rw [div_eq_mul_inv]; linarith
    have h3 : lam⁻¹ * x ^ 10 ≤ x ^ 14 := by
      have : lam⁻¹ * x ^ 10 ≤ x ^ 4 * x ^ 10 := mul_le_mul_of_nonneg_right hli (by positivity)
      calc lam⁻¹ * x ^ 10 ≤ x ^ 4 * x ^ 10 := this
        _ = x ^ 14 := by ring
    have h4 : 4 * x ^ 100 + 2 * x ^ 4 + x ^ 14 ≤ x ^ 2 := by
      have hx2 : 0 < x ^ 2 := by positivity
      have a1 : x ^ 98 ≤ x := by
        calc x ^ 98 = x * x ^ 97 := by ring
          _ ≤ x * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx0.le (by linarith)) hx0.le
          _ = x := by ring
      have a2 : x ^ 12 ≤ x := by
        calc x ^ 12 = x * x ^ 11 := by ring
          _ ≤ x * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx0.le (by linarith)) hx0.le
          _ = x := by ring
      have e : 4 * x ^ 100 + 2 * x ^ 4 + x ^ 14 = x ^ 2 * (4 * x ^ 98 + 2 * x ^ 2 + x ^ 12) := by ring
      rw [e]
      have : 4 * x ^ 98 + 2 * x ^ 2 + x ^ 12 ≤ 1 := by nlinarith
      nlinarith
    linarith
  · nlinarith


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


private theorem uniform_event_prob_mono {A B : DigitSampleSpace → Prop} (h : ∀ o, A o → B o) : uniformEventProb A ≤ uniformEventProb B :=
  measureReal_mono fun o ho => h o ho

private theorem event_prob_or_le_add (A B : DigitSampleSpace → Prop) : uniformEventProb (fun o => A o ∨ B o) ≤ uniformEventProb A + uniformEventProb B :=
  measureReal_union_le {ω | A ω} {ω | B ω}















theorem uniform_prob_ne_triangle {Γ : Type} (A B C : DigitSampleSpace → Γ) :
    uniformEventProb (fun o => A o ≠ C o) ≤ uniformEventProb (fun o => A o ≠ B o) + uniformEventProb (fun o => C o ≠ B o) := by
  refine le_trans (uniform_event_prob_mono (B := fun o => A o ≠ B o ∨ C o ≠ B o) fun o ho => ?_) (event_prob_or_le_add _ _)
  by_contra hc
  push Not at hc
  exact ho (hc.1.trans hc.2.symm)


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
  have htop : IsFixedOffCoordinates J (kernelPartitionFiltration W (restrictDigitCoordinates J)) := IsFixedOverVariable.fixed_off_of_depends_on (partitionFiltration_fixed_by_stabilizer (DigitProbabilityLemmas.local_restrict_digit_coordinates J)) (DigitProbabilityLemmas.depends_on_restrict_digit_coordinates J)
  have hneg : IsNonpositiveOnFixedPoints (digitSupportComplement W J) := admissible_realization_replication_bound (digit_complement_input_admissible J)
  refine ((partition_and_support_complement_opposite J).is_split_along_iff_pairing_sum_zero z).2 ?_
  rw [cone_pairing_comm z, cone_pairing_comm z, pairing_eq_zero_of_disjoint_support hd (partitionFiltration_replication_bound (DigitProbabilityLemmas.local_restrict_digit_coordinates J)) htop hz, pairing_eq_zero_of_disjoint_support hd hneg (DigitIntervalProjection.digit_complement_supported J) hz]
  simp

/-- For filtrations supported on disjoint digit sets, convolution with the corresponding partitions and support complements cancels the added terms. -/
theorem box_cancel_disjoint_digit_complements {I I' : Finset RichIndex} (hd : Disjoint I I') {x y : W.M.F} (hx : IsFixedOffCoordinates I x)
    (hy : IsFixedOffCoordinates I' y) (θ T : ℝ≥0) :
    (((x ⊞₂ T • kernelPartitionFiltration W (restrictDigitCoordinates I)) ⊞₂ (y ⊞₂ θ • kernelPartitionFiltration W (restrictDigitCoordinates I'))) ⊞₂ T • digitSupportComplement W I) ⊞₂ θ • digitSupportComplement W I' = x ⊞₂ y := by
  have hSecondPartitionSupport : IsFixedOffCoordinates I' (kernelPartitionFiltration W (restrictDigitCoordinates I')) := IsFixedOverVariable.fixed_off_of_depends_on (partitionFiltration_fixed_by_stabilizer (DigitProbabilityLemmas.local_restrict_digit_coordinates I')) (DigitProbabilityLemmas.depends_on_restrict_digit_coordinates I')
  have hu : IsFixedOffCoordinates I' (y ⊞₂ θ • kernelPartitionFiltration W (restrictDigitCoordinates I')) :=
    (fixed_off_is_closed_cone I').1.box _ hy _ ((fixed_off_is_closed_cone I').1.smul θ _ hSecondPartitionSupport)
  have ho := (partition_and_support_complement_opposite (W := W) I).smul T
  have ho' := (partition_and_support_complement_opposite (W := W) I').smul θ
  have hPairingSymmetryRewrite : ValuedFiltration.IsSplitAlongFiltration (T • kernelPartitionFiltration W (restrictDigitCoordinates I)) (T • digitSupportComplement W I) x := (partition_and_support_complement_opposite I).is_split_along_scale_pair (IsFixedOffCoordinates.pairwise_split hx) T
  have hFirstModelCompatible : ValuedFiltration.IsSplitAlongFiltration (T • kernelPartitionFiltration W (restrictDigitCoordinates I)) (T • digitSupportComplement W I) (y ⊞₂ θ • kernelPartitionFiltration W (restrictDigitCoordinates I')) :=
    (partition_and_support_complement_opposite I).is_split_along_scale_pair (compatible_complement_of_disjoint hd hu) T
  have hSplitAlongScaledComplementPartition : ValuedFiltration.IsSplitAlongFiltration (θ • kernelPartitionFiltration W (restrictDigitCoordinates I')) (θ • digitSupportComplement W I') x :=
    (partition_and_support_complement_opposite I').is_split_along_scale_pair (compatible_complement_of_disjoint hd.symm hx) θ
  have ky' : ValuedFiltration.IsSplitAlongFiltration (θ • kernelPartitionFiltration W (restrictDigitCoordinates I')) (θ • digitSupportComplement W I') y := (partition_and_support_complement_opposite I').is_split_along_scale_pair (IsFixedOffCoordinates.pairwise_split hy) θ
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
  have hFirstCodeUniform : IsLocallyUniform (commonRefinement F Q) := hU.joint_uniform_fst
  have hSecondCodeUniform : IsLocallyUniform (commonRefinement F' Q') := hU.snd
  have hF : IsLocallyUniform F := hFirstCodeUniform.joint_uniform_fst
  have hF' : IsLocallyUniform F' := hSecondCodeUniform.joint_uniform_fst
  have hQ : IsLocallyUniform Q := hFirstCodeUniform.snd
  have hQ' : IsLocallyUniform Q' := hSecondCodeUniform.snd
  have hP : IsLocallyUniform (commonRefinement (commonRefinement F F') (commonRefinement Q Q')) := by
    have := DigitProbabilityLemmas.locally_uniform_comp_equiv hU (Equiv.prodProdProdComm _ _ _ _)
    exact this
  have hJointDigitsUniform : IsLocallyUniform (commonRefinement F F') := hP.joint_uniform_fst
  have hFirstTagIndepOthers : Indep Q (commonRefinement (commonRefinement F F') Q') := by
    have := DigitProbabilityLemmas.locally_uniform_comp_equiv hU
      { toFun := fun x => (x.1.2, ((x.1.1, x.2.1), x.2.2))
        invFun := fun y => ((y.2.1.1, y.1), (y.2.1.2, y.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact IsLocallyUniform.indep_generated_of_disjoint_supports this
  have hSecondTagIndepPair : Indep Q' (commonRefinement F F') := by
    have := DigitProbabilityLemmas.locally_uniform_comp_equiv hU
      { toFun := fun x => (x.2.2, ((x.1.1, x.2.1), x.1.2))
        invFun := fun y => ((y.2.1.1, y.2.2), (y.2.1.2, y.1))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h3 : Indep Q' (commonRefinement (commonRefinement F F') Q) := IsLocallyUniform.indep_generated_of_disjoint_supports this
    exact h3.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  have hFirstFactorsThroughPair : IsDeterminedBy F (commonRefinement F F') := fun _ _ h => congrArg Prod.fst h
  have hSecondFactorsThroughPair : IsDeterminedBy F' (commonRefinement F F') := fun _ _ h => congrArg Prod.snd h
  have hPairFactorsThroughTriple : IsDeterminedBy (commonRefinement F F') (commonRefinement (commonRefinement F F') Q') := fun _ _ h => congrArg Prod.fst h
  have hTagFactorsThroughTriple : IsDeterminedBy Q' (commonRefinement (commonRefinement F F') Q') := fun _ _ h => congrArg Prod.snd h
  have hsum : IsDeterminedBy (fun o => F o + F' o) (commonRefinement F F') := fun ω ω' h => by
    simp only [commonRefinement, Prod.mk.injEq] at h
    simp only [h.1, h.2]
  rw [(partition_joint_eq_box_of_indep (IsLocallyUniform.indep_generated_of_disjoint_supports hFirstCodeUniform)).1, (partition_joint_eq_box_of_indep (IsLocallyUniform.indep_generated_of_disjoint_supports hSecondCodeUniform)).1, smul_box_distrib, smul_box_distrib]
  have hCappedProfiles : ∀ α, IsBoundedDecreasingDigitProfile n (fun i μ => min (A α i μ) θ) := fun α => bounded_decreasing_profile_min_const (hA α) θ
  have hTsubProfiles : ∀ α, IsBoundedDecreasingDigitProfile n (fun i μ => A α i μ - θ) := fun α => bounded_decreasing_profile_tsub (hA α) θ
  have hDigitSplitIdentity := Cone.family_filtration_add_eq_cap_box_excess exteriorLabel hA hT hJointDigitsUniform (θ := θ)
  set m := Cone.assembleDigitBox exteriorLabel n A (fun o => F o + F' o) with hm
  set c := Cone.assembleDigitBox exteriorLabel n (fun α i μ => min (A α i μ) θ) F with hc
  set l := Cone.assembleDigitBox exteriorLabel n (fun α i μ => A α i μ - θ) F' with hl
  have hTruncationDetermined : IsFixedOverVariable (commonRefinement F F') m := (Cone.digit_box_stabilizer_fixed exteriorLabel hA (EntropyProjection.joint_uniform_add_keep_second hJointDigitsUniform)).mono hsum
  have hTestCont : IsFixedOverVariable (commonRefinement F F') c := (Cone.digit_box_stabilizer_fixed exteriorLabel hCappedProfiles hF).mono hFirstFactorsThroughPair
  have fl : IsFixedOverVariable (commonRefinement F F') l := (Cone.digit_box_stabilizer_fixed exteriorLabel hTsubProfiles hF').mono hSecondFactorsThroughPair
  have hScaledFirstPartitionFixed : IsFixedOverVariable (commonRefinement F F') (T • kernelPartitionFiltration W F) := (DigitFiltrationStabilizerProjection.stabilizer_fixed_smul (partitionFiltration_fixed_by_stabilizer hF.1) T).mono hFirstFactorsThroughPair
  have hScaledSecondPartitionFixed : IsFixedOverVariable (commonRefinement F F') (θ • kernelPartitionFiltration W F') := (DigitFiltrationStabilizerProjection.stabilizer_fixed_smul (partitionFiltration_fixed_by_stabilizer hF'.1) θ).mono hSecondFactorsThroughPair
  have hAtomlessLaw : IsNonpositiveOnFixedPoints (T • kernelPartitionFiltration W Q) := (partitionFiltration_replication_bound hQ.1).smul T
  have nb : IsNonpositiveOnFixedPoints (θ • kernelPartitionFiltration W Q') := (partitionFiltration_replication_bound hQ'.1).smul θ
  have fa : IsFixedOverVariable Q (T • kernelPartitionFiltration W Q) := DigitFiltrationStabilizerProjection.stabilizer_fixed_smul (partitionFiltration_fixed_by_stabilizer hQ.1) T
  have fb : IsFixedOverVariable Q' (θ • kernelPartitionFiltration W Q') := DigitFiltrationStabilizerProjection.stabilizer_fixed_smul (partitionFiltration_fixed_by_stabilizer hQ'.1) θ
  have up : ∀ {x : W.M.F}, IsFixedOverVariable (commonRefinement F F') x → IsFixedOverVariable (commonRefinement (commonRefinement F F') Q') x := fun h => h.mono hPairFactorsThroughTriple
  have hSecondTagFixed : IsFixedOverVariable (commonRefinement (commonRefinement F F') Q') (θ • kernelPartitionFiltration W Q') := fb.mono hTagFactorsThroughTriple
  have L1 : m ⊞₂ (θ • kernelPartitionFiltration W F' ⊞₂ θ • kernelPartitionFiltration W Q') = θ • kernelPartitionFiltration W Q' ⊞₂ (m ⊞₂ θ • kernelPartitionFiltration W F') := by
    rw [cone_box_comm (θ • kernelPartitionFiltration W F') (θ • kernelPartitionFiltration W Q')]
    exact (DigitFiltrationStabilizerProjection.projection_norm_comparison hSecondTagIndepPair nb fb hTruncationDetermined hScaledSecondPartitionFixed).symm
  have L2 : (θ • kernelPartitionFiltration W Q' ⊞₂ (m ⊞₂ θ • kernelPartitionFiltration W F')) ⊞₂ (T • kernelPartitionFiltration W F ⊞₂ T • kernelPartitionFiltration W Q) =
      T • kernelPartitionFiltration W Q ⊞₂ ((θ • kernelPartitionFiltration W Q' ⊞₂ (m ⊞₂ θ • kernelPartitionFiltration W F')) ⊞₂ T • kernelPartitionFiltration W F) := by
    rw [cone_box_comm (T • kernelPartitionFiltration W F) (T • kernelPartitionFiltration W Q)]
    exact (DigitFiltrationStabilizerProjection.projection_norm_comparison hFirstTagIndepOthers hAtomlessLaw fa
      (DigitFiltrationStabilizerProjection.stabilizer_fixed_box hSecondTagFixed (up (DigitFiltrationStabilizerProjection.stabilizer_fixed_box hTruncationDetermined hScaledSecondPartitionFixed))) (up hScaledFirstPartitionFixed)).symm
  have hBlockLengthSuccLe : (θ • kernelPartitionFiltration W Q' ⊞₂ (m ⊞₂ θ • kernelPartitionFiltration W F')) ⊞₂ T • kernelPartitionFiltration W F =
      θ • kernelPartitionFiltration W Q' ⊞₂ ((m ⊞₂ θ • kernelPartitionFiltration W F') ⊞₂ T • kernelPartitionFiltration W F) :=
    ((box_dist_assoc_of_indep hSecondTagIndepPair nb fb (DigitFiltrationStabilizerProjection.stabilizer_fixed_box hTruncationDetermined hScaledSecondPartitionFixed) hScaledFirstPartitionFixed).2).symm
  have hRadiusBoundOrEq : c ⊞₂ (T • kernelPartitionFiltration W F ⊞₂ T • kernelPartitionFiltration W Q) = T • kernelPartitionFiltration W Q ⊞₂ (c ⊞₂ T • kernelPartitionFiltration W F) := by
    rw [cone_box_comm (T • kernelPartitionFiltration W F) (T • kernelPartitionFiltration W Q)]
    exact (DigitFiltrationStabilizerProjection.projection_norm_comparison hFirstTagIndepOthers hAtomlessLaw fa (up hTestCont) (up hScaledFirstPartitionFixed)).symm
  have hComposedRewrite : l ⊞₂ (θ • kernelPartitionFiltration W F' ⊞₂ θ • kernelPartitionFiltration W Q') = θ • kernelPartitionFiltration W Q' ⊞₂ (l ⊞₂ θ • kernelPartitionFiltration W F') := by
    rw [cone_box_comm (θ • kernelPartitionFiltration W F') (θ • kernelPartitionFiltration W Q')]
    exact (DigitFiltrationStabilizerProjection.projection_norm_comparison hSecondTagIndepPair nb fb fl hScaledSecondPartitionFixed).symm
  have hFirstTagBoxReassoc : (T • kernelPartitionFiltration W Q ⊞₂ (c ⊞₂ T • kernelPartitionFiltration W F)) ⊞₂ (θ • kernelPartitionFiltration W Q' ⊞₂ (l ⊞₂ θ • kernelPartitionFiltration W F')) =
      T • kernelPartitionFiltration W Q ⊞₂ ((c ⊞₂ T • kernelPartitionFiltration W F) ⊞₂ (θ • kernelPartitionFiltration W Q' ⊞₂ (l ⊞₂ θ • kernelPartitionFiltration W F'))) :=
    ((box_dist_assoc_of_indep hFirstTagIndepOthers hAtomlessLaw fa (up (DigitFiltrationStabilizerProjection.stabilizer_fixed_box hTestCont hScaledFirstPartitionFixed))
      (DigitFiltrationStabilizerProjection.stabilizer_fixed_box hSecondTagFixed (up (DigitFiltrationStabilizerProjection.stabilizer_fixed_box fl hScaledSecondPartitionFixed)))).2).symm
  have hSecondTagBoxReassoc : (c ⊞₂ T • kernelPartitionFiltration W F) ⊞₂ (θ • kernelPartitionFiltration W Q' ⊞₂ (l ⊞₂ θ • kernelPartitionFiltration W F')) =
      θ • kernelPartitionFiltration W Q' ⊞₂ ((c ⊞₂ T • kernelPartitionFiltration W F) ⊞₂ (l ⊞₂ θ • kernelPartitionFiltration W F')) :=
    (DigitFiltrationStabilizerProjection.projection_norm_comparison hSecondTagIndepPair nb fb (DigitFiltrationStabilizerProjection.stabilizer_fixed_box hTestCont hScaledFirstPartitionFixed) (DigitFiltrationStabilizerProjection.stabilizer_fixed_box fl hScaledSecondPartitionFixed)).symm
  rw [L1, L2, hBlockLengthSuccLe, hRadiusBoundOrEq, hComposedRewrite, hFirstTagBoxReassoc, hSecondTagBoxReassoc, hDigitSplitIdentity]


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
  have hReferenceIdentity : kernelPartitionFiltration W Z = kernelPartitionFiltration W (restrictDigitCoordinates I) := partitionFiltration_eq_of_mutual_factor integerNodeProjectiveConv hZ'
  have hPartitionCompatibility : kernelPartitionFiltration W X' = kernelPartitionFiltration W (restrictDigitCoordinates I') := partitionFiltration_eq_of_mutual_factor hX hX'
  have hpc : IsFixedOffCoordinates I (projFixedOverVariable Z c) :=
    IsFixedOverVariable.fixed_off_of_depends_on (EntropyProjection.stabilizer_fixed_project Z c) (DigitProjectionLemmas.depends_on_of_fiber_determination integerNodeProjectiveConv (DigitProbabilityLemmas.depends_on_restrict_digit_coordinates I))
  have hPrimeScaledLevelCondition : IsFixedOffCoordinates I' (projFixedOverVariable X' l) :=
    IsFixedOverVariable.fixed_off_of_depends_on (EntropyProjection.stabilizer_fixed_project X' l) (DigitProjectionLemmas.depends_on_of_fiber_determination hX (DigitProbabilityLemmas.depends_on_restrict_digit_coordinates I'))
  have hDistAfterCommonBox := box_cancel_disjoint_digit_complements hd hpc hPrimeScaledLevelCondition θ T
  rw [← hReferenceIdentity, ← hPartitionCompatibility] at hDistAfterCommonBox
  have hθ : (0 : ℝ) ≤ θ := θ.2
  have hTargetNonzero : (0 : ℝ) ≤ T := T.2
  have d1 : dist ((((m ⊞₂ θ • kernelPartitionFiltration W X') ⊞₂ T • kernelPartitionFiltration W Z) ⊞₂ T • digitSupportComplement W I) ⊞₂ θ • digitSupportComplement W I')
      ((((m ⊞₂ θ • kernelPartitionFiltration W (commonRefinement F' Q')) ⊞₂ T • kernelPartitionFiltration W (commonRefinement F Q)) ⊞₂ T • digitSupportComplement W I) ⊞₂ θ • digitSupportComplement W I') ≤
      θ * η₁ + T * η₁ := by
    refine (dist_box_same_right_le _ _ _).trans ((dist_box_same_right_le _ _ _).trans ((dist_box_le_sum_dist _ _ _ _).trans ?_))
    refine add_le_add ((dist_box_le_sum_dist _ _ _ _).trans ?_) ?_
    · rw [dist_self, zero_add, MetricCone.dist_scale_cone_points]
      exact mul_le_mul_of_nonneg_left h₁' hθ
    · rw [MetricCone.dist_scale_cone_points]
      exact mul_le_mul_of_nonneg_left h₁ hTargetNonzero
  have d2 : dist ((((c ⊞₂ T • kernelPartitionFiltration W (commonRefinement F Q)) ⊞₂ (l ⊞₂ θ • kernelPartitionFiltration W (commonRefinement F' Q'))) ⊞₂ T • digitSupportComplement W I) ⊞₂ θ • digitSupportComplement W I')
      ((((c ⊞₂ T • kernelPartitionFiltration W Z) ⊞₂ (l ⊞₂ θ • kernelPartitionFiltration W X')) ⊞₂ T • digitSupportComplement W I) ⊞₂ θ • digitSupportComplement W I') ≤
      T * η₁ + θ * η₁ := by
    refine (dist_box_same_right_le _ _ _).trans ((dist_box_same_right_le _ _ _).trans ((dist_box_le_sum_dist _ _ _ _).trans ?_))
    refine add_le_add ((dist_box_le_sum_dist _ _ _ _).trans ?_) ((dist_box_le_sum_dist _ _ _ _).trans ?_)
    · rw [dist_self, zero_add, MetricCone.dist_scale_cone_points, dist_comm]
      exact mul_le_mul_of_nonneg_left h₁ hTargetNonzero
    · rw [dist_self, zero_add, MetricCone.dist_scale_cone_points, dist_comm]
      exact mul_le_mul_of_nonneg_left h₁' hθ
  have d3 : dist ((((c ⊞₂ T • kernelPartitionFiltration W Z) ⊞₂ (l ⊞₂ θ • kernelPartitionFiltration W X')) ⊞₂ T • digitSupportComplement W I) ⊞₂ θ • digitSupportComplement W I')
      ((((projFixedOverVariable Z c ⊞₂ T • kernelPartitionFiltration W Z) ⊞₂ (projFixedOverVariable X' l ⊞₂ θ • kernelPartitionFiltration W X')) ⊞₂ T • digitSupportComplement W I) ⊞₂ θ • digitSupportComplement W I') ≤
      η₂ + η₂ := by
    refine (dist_box_same_right_le _ _ _).trans ((dist_box_same_right_le _ _ _).trans ((dist_box_le_sum_dist _ _ _ _).trans ?_))
    exact add_le_add ((dist_box_same_right_le _ _ _).trans h₂) ((dist_box_same_right_le _ _ _).trans h₂')
  have twice_branch_width_le_support_capacity : dist (projFixedOverVariable Z c ⊞₂ projFixedOverVariable X' l) (c ⊞₂ l) ≤ η₂ + η₂ := by
    refine (dist_box_le_sum_dist _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [dist_comm]; exact h₂
    · rw [dist_comm]; exact h₂'
  rw [hDigitSplitIdentity] at d1
  rw [hDistAfterCommonBox] at d3
  have key := (dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add d1 d2) ((dist_triangle _ _ _).trans (add_le_add d3 twice_branch_width_le_support_capacity)))
  refine key.trans (le_of_eq ?_)
  push_cast
  ring

end ShuktaAnalysis
end
end
end
