module

public import DigitFiltration.Assembly.FlatDigitBoxes
public import DigitFiltration.Lifts.FiniteComparisonFrames
public import DigitFiltration.Profiles.GaussianMomentBoundsPart2
public import DigitFiltration.Shears.CarrylessComparison
public import DigitFiltration.Windows.AnalyticSetup
public import DigitFiltration.Probability.SampleSpaces
public import DigitFiltration.Lifts.PlaneWindowEstimates
public import DigitFiltration.Assembly.ProfileOrder
public import DigitFiltration.Profiles.WeightedLines
public import DigitFiltration.Projective.SectionSplitting
public import DigitFiltration.Projective.RationalSupportLimits
import DigitFiltration.Windows.SmallBiasCones
public import DigitFiltration.Profiles.FiberFieldExpansion
public import DigitFiltration.Lifts.ProjectivePairEstimates
public import DigitFiltration.Fourier.PrimeFieldFibers
public import Amplification.Theta.ProfileInterlacing
public import Filtration.Geometry.CatZeroSpaces
public import DigitFiltration.Projective.SlicesAndFlats
public import DigitFiltration.Profiles.SingleDigitSystems
public import DigitFiltration.Profiles.LogarithmicMeasure
public import DigitFiltration.Lifts.AdaptedResidueBases
public import DigitFiltration.Probability.PartitionComplements
public import DigitFiltration.Replication.IndependentCones
public import DigitFiltration.Equivariance.PrimePowerActions
public import DigitFiltration.Windows.GeometricApproximation

/-! Identifies truncation and shifted projection with profile subtraction and capping and defines Fourier profiles for adapted projective bases. -/

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : DigitSampleSpace → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : DigitSampleSpace → σ → ZMod (p ^ n)}

namespace DigitProfileTruncation
open Filter NNReal Finset FiniteDigitModels IntervalProfileBounds DigitProbabilityLemmas FlatWindowPairing
  DigitIntervalProjection OrthogonalFiltrationGeometry Set DigitBlock Or Cone

omit [Fact p.Prime] in
theorem bounded_decreasing_profile_sub_const (ha : IsBoundedDecreasingDigitProfile n a) (θ : ℝ≥0) : IsBoundedDecreasingDigitProfile n fun i μ ↦ a i μ - θ :=
  bounded_profile_comp_monotone ha (fun _ _ h ↦ tsub_le_tsub_right h θ) (zero_tsub _) $ by fun_prop

omit [Fact p.Prime] in
theorem restrict_digit_interval_sub_const (γ : ℝ → ℝ≥0) (θ : ℝ≥0) :
    ShuktaAnalysis.restrictToDigitInterval p (fun μ ↦ γ μ - θ) = fun μ ↦ ShuktaAnalysis.restrictToDigitInterval p γ μ - θ := by
  funext
  simp [restrictToDigitInterval, indicator, ite_sub]

theorem is_digit_weight_restrict_profile (ha : IsBoundedDecreasingDigitProfile n a) (i : ℕ) : IsDigitWeight p (ShuktaAnalysis.restrictToDigitInterval p (a i)) :=
  (is_small_bias_of_profile_slice ha i).1

theorem rel_tendsto_zero_of_exp_arg_atBot {j : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile (j + 1) a) (hc : IsBoundedDecreasingDigitProfile (j + 1) c) :
    IsReductionCompatible (evenPairTruncationSum W j)
      (assemblePrimePowerDigitFiltration S (j + 1) a (evenResidueInput p j 0) ⊞₂ assemblePrimePowerDigitFiltration S (j + 1) c (evenResidueInput p j 1))
      (weightedDigitFiltration D (j + 1) (fun i ↦ ShuktaAnalysis.restrictToDigitInterval p (a i)) (evenResidueInput p j 0) ⊞₂
        weightedDigitFiltration D (j + 1) (fun i ↦ ShuktaAnalysis.restrictToDigitInterval p (c i)) (evenResidueInput p j 1)) := by
  rcases @even_residue_pair_digit_relation p _ j _ _ zero_ne_one with ⟨h⟩
  -- The projective pair at infinity reverses the two coordinates.
  have model := projective_pair_equiv_carryless .infty h.swap (by linarith [S.seven_le_prime])
    (is_digit_weight_restrict_profile ha) (is_digit_weight_restrict_profile hc)
    ((prime_power_digit_replication_family S ha).eqv.idempotent_fixes_image h.joint_uniform_fst)
    ((prime_power_digit_replication_family S hc).eqv.idempotent_fixes_image h.snd)
    (assembled_filtration_dominated_by_model S ha h.joint_uniform_fst) $
    assembled_filtration_dominated_by_model S hc h.snd
  rw [frameTruncationSum, finset_box_fold_split_two, cone_box_comm] at model
  convert! model using 2
  apply DigitFiltrations.finset_box_fold_congr_on
  simp_all! [digit_carryless_projective_line]



include S in
/-- Pairing a profile with its truncated difference and subtracting the threshold times its valuation gives the self-pairing of the difference. -/
theorem pairing_sub_const_profile_identity (ha : IsBoundedDecreasingDigitProfile n a) (θ : ℝ≥0) :
    limitTowerPairing p n a (fun i μ ↦ a i μ - θ) - θ * totalValuation p n (fun i μ ↦ a i μ - θ) =
      limitTowerPairing p n (fun i μ ↦ a i μ - θ) (fun i μ ↦ a i μ - θ) := by
  erw [mul_sum, ← sum_sub_distrib]
  congr
  funext
  erw [← integral_const_mul, ← integral_sub _ $ (integrable_digit_weight _).const_mul _]
  congr
  funext
  rw [restrict_digit_interval_sub_const, coe_sub_def]
  grind
  all_goals solve_by_elim [integrable_mul_of_flat_rep, is_digit_weight_restrict_profile,
    is_digit_weight_restrict_profile $ bounded_decreasing_profile_sub_const ha θ]

/-- Truncating the box of two canonical digit assemblies subtracts the threshold from the profiles before assembly. -/
theorem truncate_assembly_box_canonical_pair {j : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile (j + 1) a) (hc : IsBoundedDecreasingDigitProfile (j + 1) c) (θ : ℝ≥0) :
    DigitFiltrations.restrictToDigitInterval W θ (assemblePrimePowerDigitFiltration S (j + 1) a (evenResidueInput p j 0) ⊞₂ assemblePrimePowerDigitFiltration S (j + 1) c (evenResidueInput p j 1)) =
      assemblePrimePowerDigitFiltration S (j + 1) (fun i μ ↦ a i μ - θ) (evenResidueInput p j 0) ⊞₂
        assemblePrimePowerDigitFiltration S (j + 1) (fun i μ ↦ c i μ - θ) (evenResidueInput p j 1) := by
  rcases @even_residue_pair_digit_relation p _ j _ _ zero_ne_one with ⟨h, B⟩
  have ha' := bounded_decreasing_profile_sub_const ha θ
  have hc' := bounded_decreasing_profile_sub_const hc θ
  have hu := product_filtration_fixed_by_pair (prime_power_digit_replication_family S ha).eqv
    (prime_power_digit_replication_family S hc).eqv h
  apply eq_of_norm_sq_le_and_pairing_ge
  · rcases isSplitSurjective_fromRows_left D (by linarith [S.seven_le_prime])
      (is_digit_weight_restrict_profile ha) (is_digit_weight_restrict_profile hc) θ hu
      (rel_tendsto_zero_of_exp_arg_atBot S ha hc) rfl with ⟨C, hC⟩
    simp [(rel_tendsto_zero_of_exp_arg_atBot S ha' hc').slopeMeasure.2.1, restrict_digit_interval_sub_const]
    apply sub_nonpos.mp
    apply ge_of_tendsto' $ (tendsto_const_div_atTop_nhds_zero_nat C).comp $ tendsto_add_atTop_nat 1
    intro N
    cases hC 0 N
    set u := @MetricCone.box ..
    set t := DigitFiltrations.restrictToDigitInterval W ..
    -- Each replicated complement projects to t, so the same lower bound holds for the barycenter.
    have lower k : radialNorm t ^ 2 ≤ conePairing (boxReplicatedPairComplement j θ u k) t := by
      simp [t, threshold_indicator_eq_Ioc_difference (inward_shear_block_is_base_residue_pair k) hu θ,
        inward_shear_complement_eq_residue_sum]
      exact ((fixed_over_variable_is_closed_cone _).elim proj_closed_cone_properties _).2.1.ge
    have := pairing_lower_bound_barycenter lower N
    simp_all [conePairing]
    nlinarith!
  · have hv := product_filtration_fixed_by_pair (prime_power_digit_replication_family S ha').eqv
      (prime_power_digit_replication_family S hc').eqv h
    rw [threshold_indicator_eq_Ioc_difference B hu θ]
    apply le_trans _ $ ((fixed_over_variable_is_closed_cone _).elim proj_closed_cone_properties _).2.2.1 _ hv
    -- Orthogonality lets us apply the profile identity separately in the two coordinates.
    have orth := (S.exists_flat_cone_orthogonal_digit_parts $ uniform_two_component_function h).choose_spec.2.2.2 0 1
    simp at orth
    erw [pairing_box_opposite_eq_sub (opposite_pairs _) _ _,
      B.top, (partition_joint_eq_box_of_indep h.indep_generated_of_disjoint_supports).1, ← cone_pairing_self]
    simp (disch := with_unfolding_all solve_by_elim
        [prime_power_assembly_mem_cone, gen, inr, h.joint_uniform_fst, h.snd])
      [pairing_box_eq_of_orthogonal_cones
        (small_bias_cone_pairing_property S) (small_bias_cone_pairing_property S) fun x hx y ↦ orth x y hx,
        pairing_partition_eq_total_valuation, pairing_assemble_prime_power, mul_add,
        add_sub_add_comm, pairing_sub_const_profile_identity S]
    all_goals solve_by_elim [partition_compatible_of_disjoint, block_support_of_input_fixed]


omit [Fact p.Prime] in
theorem bounded_decreasing_digit_profile_zero (n : ℕ) : IsBoundedDecreasingDigitProfile n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ ↦ measurable_const, ⟨0, fun _ _ ↦ le_rfl⟩, fun _ _ ↦ le_rfl, fun _ _ ↦ rfl⟩

omit [Fact p.Prime] in
theorem zero_profile_sub_const (θ : ℝ≥0) : (fun i μ ↦ (0 : ℕ → ℝ → ℝ≥0) i μ - θ) = 0 := by
  funext i μ
  simp

theorem assemble_prime_power_depth_zero (a : ℕ → ℝ → ℝ≥0) (E : DigitSampleSpace → ZMod (p ^ 0)) : assemblePrimePowerDigitFiltration S 0 a E = 0 := by
  simp [assemblePrimePowerDigitFiltration, finsetBoxFold]

end DigitProfileTruncation

theorem cut_rank_paired_splice_le (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (θ : ℝ≥0) {E E' : DigitSampleSpace → ZMod (p ^ n)}
    (hE : IsLocallyUniform (commonRefinement E E')) :
    DigitFiltrations.restrictToDigitInterval W θ (assemblePrimePowerDigitFiltration S n a E ⊞₂ assemblePrimePowerDigitFiltration S n c E') =
      assemblePrimePowerDigitFiltration S n (fun i μ => a i μ - θ) E ⊞₂ assemblePrimePowerDigitFiltration S n (fun i μ => c i μ - θ) E' := by
  open FiniteDigitModels DigitProfileTruncation in
  cases n with
  | zero =>
    have h := truncate_assembly_box_canonical_pair S (bounded_decreasing_digit_profile_zero 1) (bounded_decreasing_digit_profile_zero 1) θ (j := 0)
    simp only [assemble_prime_power_depth_zero, box_zero_right]
    simpa only [zero_profile_sub_const, assemble_prime_power_zero_profile S (even_residue_coordinate_digit_relation _).unitIntervalMeasure, box_zero_right] using h
  | succ j =>
    have hB := @even_residue_pair_digit_relation p _ j _ _ zero_ne_one
    have u0 := hB.unitIntervalMeasure.joint_uniform_fst
    have u1 := hB.unitIntervalMeasure.snd
    have hu := EntropyProjection.stabilizer_fixed_box (((prime_power_digit_replication_family S ha).eqv.idempotent_fixes_image u0).mono (DigitCombination.determined_by_pair_left _ _)) (((prime_power_digit_replication_family S hc).eqv.idempotent_fixes_image u1).mono (DigitCombination.determined_by_pair_right _ _))
    obtain ⟨g, rfl, rfl⟩ := hB.unitIntervalMeasure.exists_rename_pair_of_same_law hE
    rw [← (prime_power_digit_replication_family S ha).eqv g _ u0, ← (prime_power_digit_replication_family S hc).eqv g _ u1, ← smul_box_eq, ← smul_restrictToDigitInterval g (hu.fixed_over_finite_digits_of_local hB.unitIntervalMeasure.1) θ,
      truncate_assembly_box_canonical_pair S ha hc θ, smul_box_eq, (prime_power_digit_replication_family S (bounded_decreasing_profile_sub_const ha θ)).eqv g _ u0,
      (prime_power_digit_replication_family S (bounded_decreasing_profile_sub_const hc θ)).eqv g _ u1]

namespace ShiftedProjectionEstimates

/-- A uniform digit variable extends to a sequence of independent uniform variables whose first term is the original variable. -/
theorem exists_indep_uniform_sequence_start {Γ : Type} [Fintype Γ] [Nonempty Γ] {E : DigitSampleSpace → Γ} (hE : IsLocallyUniform E) :
    ∃ U, U 0 = E ∧ ShiftedDigitProjections.IsJointlyUniformDigitSequence U := by
  classical
  obtain ⟨I₀, hI₀⟩ := hE.1
  choose F J hdisj hunif hs using HasIteratedValuationContraction.exists_uniform_of_fresh_support Γ
  let acc : ℕ → Finset RichIndex := fun k ↦ Nat.rec I₀ (fun _ A ↦ A ∪ J A) k
  let U : ℕ → DigitSampleSpace → Γ := fun k ↦ Nat.casesOn k E fun k ↦ F (acc k)
  let Js : ℕ → Finset RichIndex := fun k ↦ Nat.casesOn k I₀ fun k ↦ J (acc k)
  have hsub k : Js k ⊆ acc k := by cases k; exacts [subset_rfl, Finset.subset_union_right]
  have hd k : DependsOn (U k) {x | x ∈ Js k} := by cases k; exacts [hI₀, hs _]
  have hu k : IsLocallyUniform (U k) := by cases k; exacts [hE, hunif _]
  have hmono : Monotone acc := monotone_nat_of_le_succ fun k ↦ Finset.subset_union_left
  have hlt i j (hij : i < j) : Disjoint (Js i) (Js j) := by
    cases j
    · omega
    exact Disjoint.mono_left ((hsub i).trans (hmono (Nat.le_of_lt_succ hij))) (hdisj _)
  refine ⟨U, rfl, fun σ _ _ i ↦ locally_uniform_pi_iff.2 ⟨fun α ↦ hu (i α),
    DigitProbabilityLemmas.independent_family_of_disjoint_support (I := fun α ↦ Js (i α)) (fun α ↦ hd (i α)) fun α β hαβ ↦ ?_⟩⟩
  rcases lt_or_gt_of_ne (i.injective.ne hαβ) with h | h
  exacts [hlt _ _ h, (hlt _ _ h).symm]


theorem bounded_decreasing_profile_min_const (ha : IsBoundedDecreasingDigitProfile n a) (t : ℝ≥0) : IsBoundedDecreasingDigitProfile n fun i μ ↦ min (a i μ) t :=
  IntervalProfileBounds.bounded_profile_comp_monotone ha (fun _ _ h ↦ min_le_min_right t h) (by simp) (by fun_prop)

/-- The shifted projection has radial norm at most that of the digit assembly whose profile is capped at the threshold. -/
theorem radial_norm_shifted_project_le_capped (ha : IsBoundedDecreasingDigitProfile n a) (t : ℝ≥0) (hE : IsLocallyUniform E) :
    radialNorm (shiftedProjection W t (assemblePrimePowerDigitFiltration S n a) E) ≤ radialNorm (assemblePrimePowerDigitFiltration S n (fun i μ ↦ min (a i μ) t) E) := by
  cases n with
  | zero =>
    have hsub : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    unfold shiftedProjection
    split_ifs with h
    on_goal 1 => rw [DigitProfileTruncation.assemble_prime_power_depth_zero, show (fun ω ↦ E ω + h.choose ω) = fun _ ↦ (0 : ZMod (p ^ 0)) from funext fun _ ↦ Subsingleton.elim _ _, partitionFiltration_const, MetricCone.smul_cone_origin, MetricCone.box_zero_left, HasIteratedValuationContraction.project_eq_self_of_stabilizer_fixed (fun g _ ↦ digit_smul_zero g)]
    all_goals rw [MetricCone.radial_norm_zero]; exact MetricCone.radial_norm_nonneg _
  | succ m =>
    obtain ⟨B, hB⟩ := ha.2.1
    obtain ⟨U, rfl, hU⟩ := exists_indep_uniform_sequence_start hE
    have h := ShiftedDigitProjections.isSplitSurjective_fromRows_left D t (DigitProfileTruncation.is_digit_weight_restrict_profile ha) (by have := S.seven_le_prime; omega)
      (ϱ := B + 1) (by positivity) (fun i μ ↦ (Set.indicator_le_self _ _ μ).trans ((hB i μ).trans le_self_add))
      (prime_power_digit_replication_family S ha).eqv (fun L hL ↦ assembled_filtration_dominated_by_model S ha hL) hU
    have hcap : ((fun _ _ ↦ t) ⊓ fun i ↦ ShuktaAnalysis.restrictToDigitInterval p (a i)) = fun i ↦ ShuktaAnalysis.restrictToDigitInterval p fun μ ↦ min (a i μ) t := by
      funext i μ
      by_cases hμ : μ ∈ openDigitInterval p <;> simp [ShuktaAnalysis.restrictToDigitInterval, hμ, min_comm]
    rw [hcap] at h
    rw [← sq_le_sq₀ (radial_norm_nonneg _) (radial_norm_nonneg _), (assembled_filtration_dominated_by_model S (bounded_decreasing_profile_min_const ha t) hE).slopeMeasure.2.1]
    nlinarith

end ShiftedProjectionEstimates

/-- Shifted projection of an assembled digit filtration is assembly of its profile capped at the projection threshold. -/
theorem shifted_projection_eq_assemble_min (ha : IsBoundedDecreasingDigitProfile n a) (t : ℝ≥0) (hE : IsLocallyUniform E) :
    shiftedProjection W t (assemblePrimePowerDigitFiltration S n a) E = assemblePrimePowerDigitFiltration S n (fun i μ ↦ min (a i μ) t) E :=
  open DigitProbabilityLemmas HasIteratedValuationContraction ShiftedProjectionEstimates in by
  have hC := radial_norm_shifted_project_le_capped S ha t hE
  have hb := bounded_decreasing_profile_min_const ha t
  obtain ⟨E', hE', hind⟩ := exists_uniform_indep_of_local (ZMod (p ^ n)) hE.1
  have hJ := locally_uniform_pair_iff.2 ⟨hE, hE', hind.symm⟩
  set q := assemblePrimePowerDigitFiltration S n fun i μ ↦ min (a i μ) t
  set S' : DigitSampleSpace → ZMod (p ^ n) := fun ω ↦ E ω + E' ω
  set x := t • kernelPartitionFiltration W S'
  set y := assemblePrimePowerDigitFiltration S n a E'
  have hm : _ = projFixedOverVariable E (y ⊞₂ x) := shiftedProjection_eq_of_joint_uniform (W := W) (prime_power_digit_replication_family S ha).eqv t hJ
  rw [hm] at hC ⊢
  have hR : IsEquivariantReplicationFamily q := prime_power_digit_replication_family S hb
  have hP : IsDeterminedBy S' (commonRefinement E E') := determined_by_of_comp (commonRefinement E E') fun z ↦ z.1 + z.2
  have h1 := ((prime_power_digit_replication_family S ha).eqv.idempotent_fixes_image hE').mono (determined_by_pair_right E E')
  have h2 := stabilizer_fixed_smul ((partitionFiltration_fixed_by_stabilizer (W := W) (hJ.1.imp fun I hI u v huv ↦ congrArg (fun z ↦ z.1 + z.2) (hI huv))).mono hP) t
  have L1 : HasApproxShiftInvariance 0 q (commonRefinement E E') (fun z ↦ z.1 + z.2) x := fun B hB hi ↦
    (dist_eq_zero.2 (assemble_box_partition_shift_eq S (fun z ↦ z) hb (fun _ _ ↦ min_le_right _ _) hB (hi.mono (determined_by_refl B) hP))).le
  have L2 : HasApproxShiftInvariance 0 q (commonRefinement E E') (fun z ↦ -z.2) y := fun B hB hi ↦ by
    have h := assemble_mono_of_digit_interval_le S hb ha (fun i μ _ ↦ min_le_left _ _) B (fun ω ↦ -E' ω)
      ((locally_uniform_pair_iff.2 ⟨hB, hE', hi.mono (determined_by_refl B) (determined_by_pair_right E E')⟩).uniform_of_same_fibers (by simp [commonRefinement]))
    rw [assemble_prime_power_neg S ha hE'] at h
    exact (dist_eq_zero.2 h).le
  have e1 := L1.box hR h2 h1
  rw [cone_box_comm x] at e1
  have e2 := L2.box hR h1 h2
  have hs : HasApproxShiftInvariance 0 q (commonRefinement E E') Prod.fst (y ⊞₂ x) := fun B hB hi ↦ by
    obtain ⟨hB₁, hi₁⟩ := Indep.shearTransform hB hi fun z ↦ Equiv.addRight (-z.2)
    set B₁ : DigitSampleSpace → ZMod (p ^ n) := fun ω ↦ B ω + -E' ω with hB₁'
    have e3 : q (fun ω ↦ B₁ ω + (E ω + E' ω)) ⊞₂ (y ⊞₂ x) = q B₁ ⊞₂ (y ⊞₂ x) := dist_le_zero.1 (e1 B₁ hB₁ hi₁)
    have hk : (fun ω ↦ B ω + E ω) = fun ω ↦ B₁ ω + (E ω + E' ω) := by
      funext ω
      simp only [hB₁']
      abel
    show dist (q (fun ω ↦ B ω + E ω) ⊞₂ _) _ ≤ 0
    rw [hk, e3, dist_le_zero.1 (e2 B hB hi), dist_self]
  have hA : radialNorm (q E) ^ 2 - 0 * radialNorm (q E) ≤ conePairing (q E) (y ⊞₂ x) := norm_sq_sub_error_le_pairing (f := Prod.fst) hR (assemble_le_smul_partition S hb fun _ _ ↦ min_le_right _ _) hJ.1 hE (stabilizer_fixed_box h1 h2) hs
  have hB : conePairing (y ⊞₂ x) (q E) ≤ conePairing (projFixedOverVariable E (y ⊞₂ x)) (q E) := ((fixed_over_variable_is_closed_cone E).elim proj_closed_cone_properties _).2.2.1 (q E) (hR.eqv.idempotent_fixes_image hE)
  have hd := dist_sq_eq_norm_sq_sub_pairing (projFixedOverVariable E (y ⊞₂ x)) (q E)
  rw [cone_pairing_comm (q E)] at hA
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := projFixedOverVariable E (y ⊞₂ x)) (y := q E), radial_norm_nonneg (projFixedOverVariable E (y ⊞₂ x)), radial_norm_nonneg (q E)])


/-- Sends a pair of functions to their sum on the left summand and the second function on the right. -/
private def sumSndArrowEquiv : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) where
  toFun q := Sum.elim (q.1 + q.2) q.2
  invFun f := (fun α ↦ f (Sum.inl α) - f (Sum.inr α), fun α ↦ f (Sum.inr α))
  left_inv q := by ext <;> simp
  right_inv f := by ext (_ | _) <;> simp

/-- Identifies a pair of functions on the same domain with a single pair-valued function. -/
private def prodArrowToArrowProdEquiv : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n) × ZMod (p ^ n)) where
  toFun q α := (q.1 α, q.2 α)
  invFun f := (fun α ↦ (f α).1, fun α ↦ (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem exponential_rank_family_of_support (ha : IsBoundedDecreasingDigitProfile n a) {θ T : ℝ≥0} (hT : ∀ μ ∈ openDigitInterval p, a 0 μ ≤ T) {E' : DigitSampleSpace → ZMod (p ^ n)}
    (hE : IsLocallyUniform (commonRefinement E E')) :
    (assemblePrimePowerDigitFiltration S n a (fun ω ↦ E ω + E' ω) ⊞₂ θ • kernelPartitionFiltration W E') ⊞₂ T • kernelPartitionFiltration W E =
      (assemblePrimePowerDigitFiltration S n (fun i μ ↦ min (a i μ) θ) E ⊞₂ T • kernelPartitionFiltration W E) ⊞₂
        (assemblePrimePowerDigitFiltration S n (fun i μ ↦ a i μ - θ) E' ⊞₂ θ • kernelPartitionFiltration W E') :=
  open ShiftedProjectionEstimates DigitProfileTruncation Cone.Order FiniteDigitModels Cone in by
  rcases locally_uniform_pair_iff.1 hE with ⟨uniform, -, indep⟩
  have sumPair := joint_uniform_add_keep_second hE
  have cap := bounded_decreasing_profile_min_const ha θ
  have excess := bounded_decreasing_profile_sub_const ha θ

  -- Split off the excess in the flat cone for the sum and the second input.
  rcases weighted_basis_pair_mem_of_unit_pairs S sumPair with ⟨_, sumFlat, sumMem, sndMem⟩
  have addProfile := assemble_prime_power_add S excess cap sumPair.joint_uniform_fst
  have split := sumFlat.box_assoc_on_compatible_points
    (sumMem _ (prime_power_assembly_mem_cone S excess))
    (sumMem _ (prime_power_assembly_mem_cone S cap))
    (by
      apply sndMem
      apply smul θ
      constructor
      right
      right
      rfl)

  have moveExcess := assemble_le_smul_partition S excess (fun μ hm ↦ le_trans tsub_le_self (hT μ hm)) _ _ hE.swap
  rcases weighted_basis_pair_mem_of_unit_pairs S hE with ⟨_, flat, leftMem, rightMem⟩
  have shuffle := flat.box_translate_swap_middle
    (leftMem _ (prime_power_assembly_mem_cone S cap))
    (by
      apply rightMem
      apply smul θ
      constructor
      right
      right
      rfl)
    (by
      apply leftMem
      apply smul T
      constructor
      right
      right
      rfl)
    (rightMem _ (prime_power_assembly_mem_cone S excess))
  simp [Pi.add_def, tsub_add_min, cone_box_comm (_ • _), add_comm] at addProfile shuffle moveExcess
  rw [← addProfile, assemble_le_smul_partition S cap (by simp) _ _ hE,
      cone_box_comm _ (box ..)] at split
  rw [split, ← shuffle, ← moveExcess, ← zero_add T, ← box_ray_shifts_of_pairing_additive]
  · simp

  -- Project onto the variable −E to bound the pairing with the first partition.
  have negPair := (hE.swap.shearTransform .addLeft).swap.shearTransform fun _ ↦ .neg _
  have projection := shiftedProjection_eq_of_joint_uniform (prime_power_digit_replication_family S ha).eqv θ negPair
  simp [↓shifted_projection_eq_assemble_min S ha θ negPair.joint_uniform_fst,
    assemble_prime_power_neg S cap uniform] at projection
  have fixed := partitionFiltration_fixed_by_stabilizer (W := W) uniform.1
  apply ge_antisymm
  apply pairing_sum_le_pairing_box
  apply le_add_of_le_of_nonneg
  apply ge_trans
  apply pairing_sum_le_pairing_box
  · simp [↓← split, ↓cone_pairing_smul_right, cone_pairing_comm (kernelPartitionFiltration W E),
      ↓(pairing_joint_full_of_indep indep fixed).2, projection]
    exact ((fixed_over_variable_is_closed_cone _).elim proj_closed_cone_properties _).2.2.1 _
      (fixed.mono fun _ _ ↦ neg_inj.1)
  · rw [cone_pairing_comm]
    exact assembled_pairing_nonneg S excess sumPair.joint_uniform_fst (fixed.fixed_over_finite_digits_of_local uniform.1)

/-- With scaled partition terms adjoined, assembly on the sum of two jointly uniform families splits into capped and excess assemblies. -/
theorem family_filtration_add_eq_cap_box_excess (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) {θ T : ℝ≥0} (hT : ∀ α, ∀ μ ∈ openDigitInterval p, A α 0 μ ≤ T)
    {F F' : DigitSampleSpace → σ → ZMod (p ^ n)} (hF : IsLocallyUniform (commonRefinement F F')) :
    (assembleDigitBox S n A (fun ω => F ω + F' ω) ⊞₂ θ • kernelPartitionFiltration W F') ⊞₂ T • kernelPartitionFiltration W F =
      (assembleDigitBox S n (fun α i μ => min (A α i μ) θ) F ⊞₂ T • kernelPartitionFiltration W F) ⊞₂
        (assembleDigitBox S n (fun α i μ => A α i μ - θ) F' ⊞₂ θ • kernelPartitionFiltration W F') :=
  open Sum DigitProbabilityLemmas ShiftedProjectionEstimates DigitProfileTruncation FiniteDigitModels Cone in by
  rcases locally_uniform_pi_iff.1
    (locally_uniform_comp_equiv hF prodArrowToArrowProdEquiv) with ⟨pair, indep⟩
  rcases S.exists_flat_cone_orthogonal_digit_parts
    (locally_uniform_comp_equiv hF sumSndArrowEquiv) with ⟨_, sumFlat, sumMem, sumProps, -⟩
  rcases S.exists_flat_cone_orthogonal_digit_parts
    (locally_uniform_comp_equiv hF (Equiv.sumArrowEquivProdArrow ..).symm) with ⟨_, flat, mem, props, -⟩

  -- Record the coordinate memberships used to distribute each finite box fold.
  have sumAssembly {α} := sumMem (inl α) _ (prime_power_assembly_mem_cone S (hA α))
  have sndPartition {α} := sumMem (inr α) _ (by
    apply smul θ
    constructor
    right
    right
    rfl)
  have partitionMem t α := mem α _ (by
    apply smul t
    constructor
    right
    right
    rfl)
  have cap α := mem (inl α) _
    (prime_power_assembly_mem_cone S (bounded_decreasing_profile_min_const (hA α) θ))
  have excess α := mem (inr α) _
    (prime_power_assembly_mem_cone S (bounded_decreasing_profile_sub_const (hA α) θ))
  have fstPartition {α} := partitionMem T (inl α)
  have capBox {α} := flat.box _ (cap α) _ (@fstPartition α)
  have excessBox {α} := flat.box _ (excess α) _ (partitionMem θ (inr α))

  have coord α := exponential_rank_family_of_support S (θ := θ) (hA α) (hT α) (pair α)
  have fold := box_smul_convolution_of_indep indep
    (fun α ↦ ⟨(sumProps _ (sumFlat.box _ sumAssembly _ sndPartition)).1,
      (product_filtration_fixed_by_pair (prime_power_digit_replication_family S (hA α)).eqv
        (partitionFiltration_equivariant.smul θ) (joint_uniform_add_keep_second (pair α))).mono
        (by grind [IsDeterminedBy, prodArrowToArrowProdEquiv])⟩)
    (fun α ↦ ⟨(props _ fstPartition).1,
      ((partitionFiltration_equivariant.smul T).idempotent_fixes_image (pair α).joint_uniform_fst).mono
        (DigitProbabilityLemmas.determined_by_pair_left _ _)⟩)
    (fun α ↦ (coord α).symm ▸ (props _ (flat.box _ capBox _ excessBox)).1) 1

  simp at fold
  rw [full_filtration_eq_coord_convolution hF.snd .univ,
    full_filtration_eq_coord_convolution hF.joint_uniform_fst .univ] <;>
    simp [funext_iff, smul_box_fold_finset]
  erw [funext coord, sumFlat.finset_box_fold_pointwise_box] at fold
  repeat rw [flat.finset_box_fold_pointwise_box] at fold
  · exact fold
  all_goals intro α _
  exacts [excess α, partitionMem θ (inr α), cap α, fstPartition, capBox, excessBox, sumAssembly, sndPartition]


/-- A jointly uniform pair of prime-power residues attains every prescribed pair of values. -/
theorem exists_sample_of_joint_uniform_pair {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} (h : IsLocallyUniform (commonRefinement E₁ E₂)) (x y : ZMod (p ^ n)) :
    ∃ ω, E₁ ω = x ∧ E₂ ω = y := by
  obtain ⟨ω, hω⟩ := h.surjective (x, y)
  exact ⟨ω, congrArg Prod.fst hω, congrArg Prod.snd hω⟩

/-- An invertible matrix on the input pair has invertible coefficients in the two coordinates associated with any projective point. -/
theorem exists_unit_det_in_projective_coords (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det)
    (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    ∃ α β γ δ : ZMod (p ^ n),
      (∀ ω, windowLogLinearForm (g 0) ![E₁, E₂] ω = α * projectiveLinearDigit E₁ E₂ v ω + β * projectiveComplementDigit E₁ E₂ v ω) ∧
      (∀ ω, windowLogLinearForm (g 1) ![E₁, E₂] ω = γ * projectiveLinearDigit E₁ E₂ v ω + δ * projectiveComplementDigit E₁ E₂ v ω) ∧
      IsUnit (α * δ - β * γ) := by
  rw [Matrix.det_fin_two] at hg
  induction v using OnePoint.rec with
  | infty => refine ⟨g 0 1, g 0 0, g 1 1, g 1 0, fun ω => ?_, fun ω => ?_, (by convert hg.neg using 1; ring)⟩ <;>
      simp [windowLogLinearForm, projectiveLinearDigit, projectiveComplementDigit, Fin.sum_univ_two] <;> ring
  | coe s => refine ⟨g 0 0, g 0 1 - g 0 0 * s.val, g 1 0, g 1 1 - g 1 0 * s.val, fun ω => ?_, fun ω => ?_, (by convert hg using 1; ring)⟩ <;>
      simp [windowLogLinearForm, projectiveLinearDigit, projectiveComplementDigit, Fin.sum_univ_two] <;> ring

theorem lowest_digit_eq_reduction (x : ZMod (p ^ n)) : zmodBaseDigit p 0 x = (x.val : ZMod p) := by
  simp [zmodBaseDigit]

theorem isUnit_of_first_digit_ne_zero (x : ZMod (p ^ n)) (hx : zmodBaseDigit p 0 x ≠ 0) : IsUnit x := by
  rw [lowest_digit_eq_reduction, Ne, ZMod.natCast_eq_zero_iff] at hx
  have := (ZMod.isUnit_iff_coprime x.val (p ^ n)).2 (((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 hx).symm.pow_right n)
  rwa [ZMod.natCast_zmod_val] at this

theorem exists_prime_mul_of_zero_first_digit (x : ZMod (p ^ n)) (hx : zmodBaseDigit p 0 x = 0) : ∃ k : ZMod (p ^ n), x = (p : ZMod (p ^ n)) * k := by
  rw [lowest_digit_eq_reduction] at hx
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff x.val p).1 hx
  exact ⟨k, by rw [← ZMod.natCast_zmod_val x, hk]; push_cast; rfl⟩


/-- An invertible change of coordinates is adapted to a projective point when its first reduction is a unit multiple of the designated coordinate. -/
def IsProjectiveAdaptedBasis (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) (v : OnePoint (ZMod p)) (L L' : DigitSampleSpace → ZMod (p ^ n)) : Prop :=
  ∃ g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n)), IsUnit g.det ∧ L = windowLogLinearForm (g 0) ![E₁, E₂] ∧
    L' = windowLogLinearForm (g 1) ![E₁, E₂] ∧ ∃ u : (ZMod p)ˣ, ∀ ω, zmodBaseDigit p 0 (L ω) = u * zmodBaseDigit p 0 (projectiveLinearDigit E₁ E₂ v ω)

omit [W.IsDense] in
theorem assemble_digit_filtration_congr_on (h : ∀ i, ∀ μ ∈ openDigitInterval p, a i μ = b i μ) : assemblePrimePowerDigitFiltration S n a = assemblePrimePowerDigitFiltration S n b := by
  have hc m : ShuktaAnalysis.restrictToDigitInterval p (a m - a (m + 1)) = ShuktaAnalysis.restrictToDigitInterval p (b m - b (m + 1)) := by
    funext μ
    by_cases hμ : μ ∈ openDigitInterval p <;> simp [ShuktaAnalysis.restrictToDigitInterval, hμ, h]
  funext
  simp only [assemblePrimePowerDigitFiltration, hc]

/-- Interleaved profiles assemble as the box sum of their separate filtrations in any basis adapted to the projective point. -/
theorem paired_assembly_eq_box_of_adapted_basis (hb : IsBoundedDecreasingDigitProfile n b) (he : IsBoundedDecreasingDigitProfile n e)
    (hint : ∀ m, ∀ μ ∈ openDigitInterval p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : DigitSampleSpace → ZMod (p ^ n)} (hF : IsProjectiveAdaptedBasis E₁ E₂ v L L') :
    projectiveDigitPair S n b e E₁ E₂ v = assemblePrimePowerDigitFiltration S n b L ⊞₂ assemblePrimePowerDigitFiltration S n e L' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [projectiveDigitPair, indexedStep, assemblePrimePowerDigitFiltration, finsetBoxFold]
  obtain ⟨g, hg, rfl, rfl, u, hu⟩ := hF
  obtain ⟨α, β, γ, δ, hL, hL', hd⟩ := exists_unit_det_in_projective_coords g hg E₁ E₂ v
  set X := projectiveLinearDigit E₁ E₂ v
  set Y := projectiveComplementDigit E₁ E₂ v
  have hXY : IsLocallyUniform (commonRefinement X Y) := (projective_pair_uniform_and_equivalent hE v).1
  have : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt⟩
  obtain ⟨ω₁, h₁, h₁'⟩ := exists_sample_of_joint_uniform_pair hXY 1 0
  obtain ⟨ω₀, h₀, h₀'⟩ := exists_sample_of_joint_uniform_pair hXY 0 1
  have hα : IsUnit α := isUnit_of_first_digit_ne_zero _ (by
    have h := hu ω₁
    simp_all [lowest_digit_eq_reduction, ZMod.val_one])
  obtain ⟨k, rfl⟩ := exists_prime_mul_of_zero_first_digit β (by
    have h := hu ω₀
    simp_all [lowest_digit_eq_reduction])
  set w : ZMod (p ^ n) := ↑hα.unit⁻¹
  have hw : w * α = 1 := hα.val_inv_mul
  have s1 := assemble_box_eq_of_unit_shear S hb he 1 (fun m μ hμ ↦ by simpa using (hint m μ hμ).2) hα.unit k hXY
  have hT : IsLocallyUniform (commonRefinement Y (windowLogLinearForm (g 0) ![E₁, E₂])) := hXY.uniform_of_same_fibers fun ω ω' ↦ by
    simp only [commonRefinement, Prod.mk.injEq, hL]
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨hy, by rw [hx, hy]⟩
    · rintro ⟨hy, hx⟩
      exact ⟨hα.mul_left_cancel (by rw [hy] at hx; linear_combination hx), hy⟩
  have hU : IsUnit (w * (α * δ - p * k * γ)) := (Units.isUnit _).mul hd
  have s2 := assemble_box_eq_of_unit_shear S he hb 0 (fun m μ hμ ↦ by simpa using (hint m μ hμ).1) hU.unit (γ * w) hT
  show assemblePrimePowerDigitFiltration S n b X ⊞₂ assemblePrimePowerDigitFiltration S n e Y = _
  rw [← s1, cone_box_comm]
  convert s2.symm.trans (cone_box_comm _ _) using 3 <;> funext ω <;> simp only [IsUnit.unit_spec, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, hL, hL']
  linear_combination -(δ * Y ω + γ * X ω) * hw

open PolynomialFiltrations

/-- Constructs the complex Fourier kernel after embedding the finite prime-field projective index set into the projective line over its algebraic closure. -/
def primePointComplexFourierKernel {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) : FrobeniusFamilyFiltration p M :=
  complexPlaceFourierKernel p (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) fun v => z (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)

/-- Takes the nonnegative part of the sum of reflected profile differences less twice the digit parameter. -/
def scaledDiagonalScore (N : Finset (OnePoint (ZMod p))) (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) : ℝ≥0 :=
  Real.toNNReal ((∑ v ∈ N, (2 * min (d v m μ : ℝ) μ - d v m μ)) - 2 * μ)

/-- Evaluates the limit score on profile differences normalized by the digit parameter, then rescales by that parameter. -/
def scaledLimitDigitScore (N : Finset (OnePoint (ZMod p))) (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) : ℝ≥0 :=
  μ.toNNReal * limitScore N fun v => d v m μ / μ.toNNReal

/-- Takes half the sum of the input profile masses and the scaled diagonal score, restricted to the digit interval. -/
def upperFourierDigitProfile (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun m => ShuktaAnalysis.restrictToDigitInterval p fun μ => ((∑ v ∈ N, (a v m μ + c v m μ)) + scaledDiagonalScore N (a - c) m μ) / 2

/-- Subtracts the scaled diagonal score from the input profile masses and takes half the resulting nonnegative weight on the digit interval. -/
def lowerFourierDigitProfile (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun m => ShuktaAnalysis.restrictToDigitInterval p fun μ => ((∑ v ∈ N, (a v m μ + c v m μ)) - scaledDiagonalScore N (a - c) m μ) / 2

/-- Integrates half the difference of the squared scaled limit and diagonal scores over the digit interval and sums over the digit levels. -/
def fourierProfileEnergyGap (p n : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) :
    ℝ :=
  (1 / 2) * ∑ m ∈ Finset.range n,
    ∫ μ in openDigitInterval p, ((scaledLimitDigitScore N (a - c) m μ : ℝ) ^ 2 - (scaledDiagonalScore N (a - c) m μ : ℝ) ^ 2) ∂logDigitMeasure p

/-- Uses the set weight below the cutoff and its fraction one minus ε at the cutoff, with zero above. -/
def upperSplitDigitProfile (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i => if i < m then restrictedIdentityWeight U else if i = m then (1 - ε) • restrictedIdentityWeight U else 0

/-- Uses the set weight below the cutoff and its fraction ε at the cutoff, with zero above. -/
def lowerSplitDigitProfile (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i => if i < m then restrictedIdentityWeight U else if i = m then ε • restrictedIdentityWeight U else 0

variable {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W}

/-- Forms the complex Fourier kernel of successive digit cutoff filtrations and scales it by the reciprocal of the number of projective points. -/
def normalizedStepFourierKernel (S : FiltrationMatrixInput D) (n : ℕ) (N : Finset (OnePoint (ZMod p))) (U : Set ℝ) (m : ℕ)
    (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) : FrobeniusFamilyFiltration p W.M :=
  (N.card : ℝ≥0)⁻¹ • primePointComplexFourierKernel N fun v => projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v

variable {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p)))

/-- Evaluation of the prime-point complex Fourier kernel at an embedded prime point gives the corresponding real Fourier kernel. -/
theorem prime_point_complex_kernel_eval (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) :
    (primePointComplexFourierKernel N z).evaluationFiber (primePointEmbedding (K := PrimeFieldClosure p) p s) = realPlaceFourierKernel p N z s :=
  eval_projective_support_eq_section ..

/-- The complex kernel indexed by embedded prime points satisfies the Fourier kernel properties for the transported input family. -/
theorem prime_point_complex_kernel_properties (z : OnePoint (ZMod p) → M.F) :
    CompletedFamilyFiltration.IsDegreeRealizingFiltration (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => z (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) (primePointComplexFourierKernel N z) :=
  projective_limit_is_objective_support p _ _

/-- The sum of input pairings is bounded by the pairing of their complex Fourier kernel with the constant lift of the test point. -/
theorem sum_pairing_le_complex_kernel_lift (z : OnePoint (ZMod p) → M.F) (u : M.F) :
    ∑ w ∈ N, conePairing (z w) u ≤ conePairing (CompletedFamilyFiltration.constantLift _ u) (primePointComplexFourierKernel N z) := by
  simpa only [CompletedFamilyFiltration.filtration_objective_const, Finset.sum_map, ProjectiveDigit.invFun_prime_field_point_apply] using
    (prime_point_complex_kernel_properties N z).le (CompletedFamilyFiltration.constantLift _ u) (by simp [CompletedFamilyFiltration.HasFiniteFiltrationDegree, CompletedFamilyFiltration.extended_degree_const_filtration])

/-- The squared norm of the complex kernel plus the total cross-pairing bounds the aggregate slope pairing with its perturbed input family from below. -/
theorem complex_kernel_norm_sq_add_pairing_le (z r : OnePoint (ZMod p) → M.F) :
    radialNorm (primePointComplexFourierKernel N z) ^ 2 + ∑ v ∈ N, ∑ w ∈ N, conePairing (z w) (r v) ≤
      CompletedFamilyFiltration.divisorDegree (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => z (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v) ⊞₂
        r (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) (primePointComplexFourierKernel N z) := by
  have e := (prime_point_complex_kernel_properties N z).eq
  unfold CompletedFamilyFiltration.divisorDegree at e ⊢
  simp only [Finset.sum_map, ProjectiveDigit.invFun_prime_field_point_apply] at e ⊢
  have hs := Finset.sum_le_sum fun v (_ : v ∈ N) ↦ (add_le_add_right (sum_pairing_le_complex_kernel_lift N z (r v)) _).trans
    (CompletedFamilyFiltration.slope_pairing_add_le_box _ (primePointEmbedding (K := PrimeFieldClosure p) p v) (z v) _)
  rw [Finset.sum_add_distrib] at hs
  linarith

/-- The pairing of a real Fourier kernel with the kernel of perturbed inputs dominates its squared norm plus all input cross-pairings. -/
theorem real_kernel_box_pairing_lower_bound (z r : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) :
    radialNorm (realPlaceFourierKernel p N z s) ^ 2 + ∑ v ∈ N, ∑ w ∈ N, conePairing (z w) (r v) ≤ conePairing (realPlaceFourierKernel p N z s) (realPlaceFourierKernel p N (fun v => z v ⊞₂ r v) s) := by
  have h3 := CompletedFamilyFiltration.inner_le_eval_inner (primePointComplexFourierKernel N z) (primePointComplexFourierKernel N fun v ↦ z v ⊞₂ r v) (primePointEmbedding (K := PrimeFieldClosure p) p s)
  rw [← prime_point_complex_kernel_eval, ← prime_point_complex_kernel_eval, CompletedFamilyFiltration.norm_completed_filtration_eval]
  linarith [complex_kernel_norm_sq_add_pairing_le N z r, (prime_point_complex_kernel_properties N fun v ↦ z v ⊞₂ r v).le _ (prime_point_complex_kernel_properties N z).fin]

/-- The pairing of two complex Fourier kernels dominates the sum of all cross-pairings between their input points. -/
theorem sum_cross_pairing_le_complex_kernels (z z' : OnePoint (ZMod p) → M.F) :
    ∑ v ∈ N, ∑ w ∈ N, conePairing (z v) (z' w) ≤ conePairing (primePointComplexFourierKernel N z) (primePointComplexFourierKernel N z') := by
  have : Infinite (OnePoint (PrimeFieldClosure p)) := .of_injective _ OnePoint.coe_injective
  refine ge_of_tendsto (CompletedFamilyFiltration.tendsto_eval_inner_cofinite _ _) (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [primePointComplexFourierKernel, eval_projective_support_eq_section]
  refine le_trans ?_ (sum_pairing_le_projective_conv p _ _ s _)
  simp only [Finset.sum_map, ProjectiveDigit.invFun_prime_field_point_apply]
  gcongr with v
  simpa [Finset.sum_map, ProjectiveDigit.invFun_prime_field_point_apply, cone_pairing_comm (z v)] using
    sum_pairing_le_projective_conv p (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) (fun v ↦ z' (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)) s (z v)

/-- Evaluation commutes with a finite box sum when the evaluated points share a flat subcone and satisfy the cross-pairing bounds. -/
theorem eval_finset_box_eq_box_eval {ι : Type} (t : Finset ι) (ξ : ι → FrobeniusFamilyFiltration p M) (s : OnePoint (PrimeFieldClosure p))
    (hFlatComparison : ∃ 𝒦 : Set M.F, IsFlatSubcone 𝒦 ∧ ∀ i ∈ t, (ξ i).evaluationFiber s ∈ 𝒦)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → conePairing ((ξ i).evaluationFiber s) ((ξ j).evaluationFiber s) ≤ conePairing (ξ i) (ξ j)) :
    (finsetBoxFold t ξ).evaluationFiber s = finsetBoxFold t fun i => (ξ i).evaluationFiber s := by
  obtain ⟨𝒦, hC, hK⟩ := hFlatComparison
  suffices ∀ l : List ι, l.Nodup → (∀ i ∈ l, i ∈ t) → ((l.map ξ).foldr (· ⊞₂ ·) 0).evaluationFiber s = (l.map fun i ↦ (ξ i).evaluationFiber s).foldr (· ⊞₂ ·) 0 ∧
      (l.map fun i ↦ (ξ i).evaluationFiber s).foldr (· ⊞₂ ·) 0 ∈ 𝒦 ∧ ∀ j ∈ t, j ∉ l →
        conePairing ((ξ j).evaluationFiber s) ((l.map fun i ↦ (ξ i).evaluationFiber s).foldr (· ⊞₂ ·) 0) ≤ conePairing (ξ j) ((l.map ξ).foldr (· ⊞₂ ·) 0) from
    (this _ t.nodup_toList fun _ ↦ Finset.mem_toList.1).1
  intro l
  induction l with
  | nil => simpa [hC.zero] using CompletedFamilyFiltration.evaluation_fiber_smul_of_ne_zero (0 : FrobeniusFamilyFiltration p M) s 0
  | cons a l ih =>
    intro hnd hl
    rw [List.nodup_cons] at hnd
    have ha := hl a (by simp)
    obtain ⟨e, m, q⟩ := ih hnd.2 fun i hi ↦ hl i (by simp [hi])
    simp only [List.map_cons, List.foldr_cons, List.mem_cons, not_or]
    rw [CompletedFamilyFiltration.eval_box_of_inner_le _ _ _ ?_, e]
    · exact ⟨rfl, hC.box _ (hK a ha) _ m, fun j hj hja ↦ (hC.add _ (hK a ha) _ m _ (hK j hj)).trans_le
        ((add_le_add (h j hj a ha hja.1) (q j hj hja.2)).trans (pairing_sum_le_pairing_box _ _ _))⟩
    rw [e]
    exact q a ha hnd.1

/-- A finite box sum preserves finiteness and dominates the sum of the aggregate slope pairings of its summands. -/
theorem finset_box_finite_and_slope_sum_le {ι : Type} (t : Finset ι) (ξ : ι → FrobeniusFamilyFiltration p M) (hfin : ∀ i ∈ t, (ξ i).HasFiniteFiltrationDegree)
    (N' : Finset (OnePoint (PrimeFieldClosure p))) (z : OnePoint (PrimeFieldClosure p) → M.F) :
    (finsetBoxFold t ξ).HasFiniteFiltrationDegree ∧ ∑ i ∈ t, CompletedFamilyFiltration.divisorDegree N' z (ξ i) ≤ CompletedFamilyFiltration.divisorDegree N' z (finsetBoxFold t ξ) :=
  relation_finset_box_fold (r := fun (x : FrobeniusFamilyFiltration p M) a ↦ x.HasFiniteFiltrationDegree ∧ a ≤ CompletedFamilyFiltration.divisorDegree N' z x)
    ⟨by simpa using (prime_point_complex_kernel_properties ∅ fun _ ↦ (0 : M.F)).fin.smul 0,
      by simpa using (CompletedFamilyFiltration.filtration_objective_smul N' z 0 (0 : FrobeniusFamilyFiltration p M)).ge⟩
    (fun _ _ _ _ h h' ↦ ⟨h.1.box h'.1, (add_le_add h.2 h'.2).trans (CompletedFamilyFiltration.objective_add_le_box N' z h.1 h'.1)⟩) fun i hi ↦ ⟨hfin i hi, le_rfl⟩

/-- A common translation with the prescribed pairing bound passes through the real Fourier kernel scaled by the number of nodes. -/
theorem real_kernel_box_translate_of_pairing {z : OnePoint (ZMod p) → M.F} {V : M.F} (s : OnePoint (ZMod p))
    (hV : conePairing V (realPlaceFourierKernel p N z s) ≤ ∑ v ∈ N, conePairing V (z v)) :
    realPlaceFourierKernel p N (fun v => z v ⊞₂ V) s = realPlaceFourierKernel p N z s ⊞₂ (N.card : ℝ≥0) • V := by
  obtain ⟨N', d, V', hd, hbot⟩ := exists_extension_preserving_plane_conv (p := p) V
  have h1 v : d.actOnFiltration2 (z v ⊞₂ V) = d.actOnFiltration2 (z v) ⊞₂ (1 : ℝ≥0) • d.actOnFiltration2 V := by
    simpa using hd.model_map_convolution_direction (z v) 1
  have h2 : realPlaceFourierKernel p N (fun v ↦ d.actOnFiltration2 (z v ⊞₂ V)) s = realPlaceFourierKernel p N (fun v ↦ d.actOnFiltration2 (z v)) s ⊞₂ (N.card : ℝ≥0) • d.actOnFiltration2 V := by
    simp only [h1]
    have h := projective_conv_box_smul_common p (N.map (primePointEmbedding (K := PrimeFieldClosure p) p)) (fun v ↦ d.actOnFiltration2 (z (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) v)))
      (primePointEmbedding (K := PrimeFieldClosure p) p s) hd.opposite_pairs (fun v _ ↦ hd.pairwise_split _) (fun _ ↦ 1)
    simp only [Finset.sum_const, Finset.card_map, nsmul_eq_mul, mul_one] at h
    exact h
  have hU : radialNorm (realPlaceFourierKernel p N (fun v ↦ z v ⊞₂ V) s) ≤ radialNorm (realPlaceFourierKernel p N z s ⊞₂ (N.card : ℝ≥0) • V) := by
    rw [← d.morphism_filtration_norm (_ ⊞₂ _), hd.model_map_convolution_direction, hbot N z s hV, ← h2]
    exact norm_conv_le_norm_conv_map p _ _ _ d _
  have t1 := real_kernel_box_pairing_lower_bound N z (fun _ ↦ V) s
  have t2 := ProjectiveLiftEstimates.sum_pairings_le_plane_pairing N s V (z := fun v ↦ z v ⊞₂ V)
  have t3 := Finset.sum_le_sum fun v (_ : v ∈ N) ↦ (show conePairing V (z v) + radialNorm V ^ 2 ≤ conePairing (z v ⊞₂ V) V by
    rw [cone_pairing_comm (z v ⊞₂ V), ← cone_pairing_self V]
    exact pairing_sum_le_pairing_box V (z v) V)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at t1 t3
  rw [Finset.sum_congr rfl fun w _ ↦ cone_pairing_comm (z w) V] at t1
  refine eq_box_of_norm_and_pairing_bounds hU ?_
  rw [radial_norm_sq_box, radial_norm_smul, cone_pairing_smul_right, cone_pairing_smul_right, cone_pairing_comm (realPlaceFourierKernel p N (fun v ↦ z v ⊞₂ V) s) (realPlaceFourierKernel p N z s),
    cone_pairing_comm (realPlaceFourierKernel p N z s) V]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ 2 * N.card),
    mul_le_mul_of_nonneg_left (t3.trans t2) (by positivity : (0 : ℝ) ≤ N.card)]

variable {W : PrimeFiberFilteredSystem p} [W.IsDense]

/-- With independently supported inputs, a common translation passes through the real kernel scaled by the number of points. -/
theorem real_kernel_box_indep_translate {Γ Δ : Type} {Z₁ : DigitSampleSpace → Γ} {Z₂ : DigitSampleSpace → Δ} (hi : Indep Z₁ Z₂) {x : W.M.F} (hx : IsNonpositiveOnFixedPoints x)
    (hx₁ : IsFixedOverVariable Z₁ x) {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedOverVariable Z₂ (y v)) (s : OnePoint (ZMod p)) :
    realPlaceFourierKernel p N (fun v => x ⊞₂ y v) s = (N.card : ℝ≥0) • x ⊞₂ realPlaceFourierKernel p N y s := by
  have hfix : IsFixedOverVariable Z₂ (realPlaceFourierKernel p N y s) :=
    FlatWindowPairing.projective_conv_fixed_by_stabilizer (by simpa [ProjectiveDigit.invFun_prime_field_point_apply] using hy) _
  rw [cone_box_comm, ← real_kernel_box_translate_of_pairing N s (z := y) (V := x)
    (by rw [pairing_eq_zero_of_indep hi hx hx₁ hfix, Finset.sum_eq_zero fun v hv ↦ pairing_eq_zero_of_indep hi hx hx₁ (hy v hv)])]
  simp only [cone_box_comm x]

open Filter Topology

namespace RealKernelDigitNorm
open Shukta.DigitFiltrations.ProjectiveDigit

variable {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)}

theorem flat_locus_box_of_opposite {n n' x y : M.F} (hn : ValuedFiltration.IsOppositeFiltration n n') (hx : MetricCone.FlatLocus n n' x) (hy : MetricCone.FlatLocus n n' y) :
    MetricCone.FlatLocus n n' (x ⊞₂ y) :=
  FlatLocus.box hn hx hy

theorem flat_locus_nnreal_smul {n n' x : M.F} (hx : MetricCone.FlatLocus n n' x) (a : ℝ≥0) : MetricCone.FlatLocus n n' (a • x) :=
  hx.smul a

theorem exists_ne_point (s : OnePoint (ZMod p)) : ∃ t : OnePoint (ZMod p), t ≠ s := by
  cases s
  exacts [⟨(0 : ZMod p), OnePoint.coe_ne_infty 0⟩, ⟨_, OnePoint.infty_ne_coe _⟩]

section ProjectivePlaneFiltrationData
variable (B : DigitFiltrationModel p M) {γ : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) {y : M.F}
include hγ

theorem HasApproximatePairingLowerBound.pairing_line_hyp_eq_zero (hy : HasApproximatePairingLowerBound B γ y) {s t : OnePoint (ZMod p)} (h : t ≠ s) :
    conePairing y (windowLogLinearForm B γ s) = 0 ∧ conePairing y (hyp B γ t) = 0 := by
  have := hy.compatible_line_hyp_of_ne hγ h
  unfold MetricCone.FlatLocus at this
  constructor <;> linarith [(hy s).1, (hy t).2]

theorem HasApproximatePairingLowerBound.line_pairing_direction_and_compat (hy : HasApproximatePairingLowerBound B γ y) : conePairing y (V B γ) = 0 ∧ conePairing y (V' B γ) = 0 := by
  obtain ⟨hV, hV'⟩ := plane_pair_eq_box_of_ne B hγ (OnePoint.coe_ne_infty (0 : ZMod p))
  have hp := hy.compatible_plane_pair hγ
  have : 0 ≤ conePairing y (V B γ) := hV ▸ pairing_box_nonneg (hy _).1 (hy _).1
  have : 0 ≤ conePairing y (V' B γ) := hV' ▸ pairing_box_nonneg (hy _).2 (hy _).2
  unfold MetricCone.FlatLocus at hp
  constructor <;> linarith

variable {N : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F} (hz : ∀ v ∈ N, HasApproximatePairingLowerBound B γ (z v))
include hz

/-- When the inputs are orthogonal to the projective digit data, their real Fourier kernel pairs to zero with the lines, hyperplanes, and plane directions. -/
theorem real_kernel_pairings_eq_zero (s u : OnePoint (ZMod p)) : conePairing (realPlaceFourierKernel p N z s) (windowLogLinearForm B γ u) = 0 ∧ conePairing (realPlaceFourierKernel p N z s) (hyp B γ u) = 0 ∧
    conePairing (realPlaceFourierKernel p N z s) (V B γ) = 0 ∧ conePairing (realPlaceFourierKernel p N z s) (V' B γ) = 0 := by
  obtain ⟨t, ht⟩ := exists_ne_point u
  have h3 v hv := HasApproximatePairingLowerBound.line_pairing_direction_and_compat B hγ (hz v hv)
  have hV := plane_filtrations_are_opposite B hγ
  open ProjectiveLiftEstimates in
  exact ⟨plane_pairing_zero_of_opposite_orthogonal (B.opposite_pairs hγ (projective_covector_is_finite t) (projective_hyp_apply_ne_zero ht))
      (fun v hv ↦ HasApproximatePairingLowerBound.pairing_line_hyp_eq_zero B hγ (hz v hv) ht) s,
    plane_pairing_zero_of_opposite_orthogonal ((cone_box_comm _ _).trans (B.opposite_pairs hγ (projective_covector_is_finite u) (projective_hyp_apply_ne_zero ht.symm)))
      (fun v hv ↦ (HasApproximatePairingLowerBound.pairing_line_hyp_eq_zero B hγ (hz v hv) ht.symm).symm) s,
    plane_pairing_zero_of_opposite_orthogonal hV h3 s, plane_pairing_zero_of_opposite_orthogonal ((cone_box_comm _ _).trans hV) (fun v hv ↦ (h3 v hv).symm) s⟩

end ProjectivePlaneFiltrationData


section PointFiltrationPairings
variable (B : DigitFiltrationModel p M) {γ : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ)
include hγ

theorem cross_pairing_eq_zero_of_orthogonal {z : M.F} {u t : OnePoint (ZMod p)} (ht : t ≠ u) (hl : conePairing z (windowLogLinearForm B γ u) = 0)
    (hh : conePairing z (hyp B γ u) = 0) (hl' : conePairing z (windowLogLinearForm B γ t) = 0) (hh' : conePairing z (hyp B γ t) = 0) : conePairing z (projectivePointFiltration B γ u) = 0 := by
  have e w (h : conePairing z (windowLogLinearForm B γ w) = 0) (h' : conePairing z (hyp B γ w) = 0) : 0 ≤ conePairing z (projectivePointFiltration B γ w) := by
    rw [projectivePointFiltration, cone_pairing_smul_right]; exact mul_nonneg (by positivity) (pairing_box_nonneg h.ge h'.ge)
  have := compatible_of_opposite_nonneg (midpoints_opposite_of_ne B hγ ht.symm) (e u hl hh) (e t hl' hh')
  unfold MetricCone.FlatLocus at this
  linarith [e u hl hh, e t hl' hh']

theorem midpoint_inner_half_direction_eq_zero (u : OnePoint (ZMod p)) : conePairing (projectivePointFiltration B γ u) (V B γ) = 0 ∧ conePairing (projectivePointFiltration B γ u) (V' B γ) = 0 := by
  have h := (compatible_plane_pair B hγ hγ u).1
  have e : conePairing (projectivePointFiltration B γ u) (V B γ) = 0 := by
    rw [midpoint_eq_mapDigitModel B hγ, span_eq_projective_frame_conv B hγ, RankedSubspaceSystem.map_filtration_pairing]
    simpa [cone_pairing_smul_right] using (B.B.filtrationEntropyProfile ⟨γ, hγ⟩).midpoint_inner_half_direction_eq_zero u
  unfold MetricCone.FlatLocus at h
  exact ⟨e, by linarith⟩

end PointFiltrationPairings

variable (B : DigitFiltrationModel p M)

/-- The real kernel of indicator-weighted projective data splits into a limit-score point term, the kernel of the orthogonal inputs, and a common direction. -/
theorem real_kernel_indicator_digit_box {γ : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal)
    (N : Finset (OnePoint (ZMod p))) (ω β : OnePoint (ZMod p) → ℝ≥0) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, HasApproximatePairingLowerBound B γ (y v)) (s : OnePoint (ZMod p)) :
    realPlaceFourierKernel p N (fun v ↦ (ω v • windowLogLinearForm B γ v ⊞₂ β v • V B γ) ⊞₂ y v) s =
      (limitScore N ω • projectivePointFiltration B γ (limitPointMap N ω s) ⊞₂ realPlaceFourierKernel p N y s) ⊞₂
        (∑ v ∈ N, (ω v * (1 / 2) + β v)) • V B γ := by
  have hV := plane_filtrations_are_opposite B hγ
  have hA : ∀ v ∈ N, (ω v • windowLogLinearForm B γ v ⊞₂ β v • V B γ) ⊞₂ y v =
      (ω v • projectivePointFiltration B γ v ⊞₂ y v) ⊞₂ (ω v * (1 / 2) + β v) • V B γ := fun v hv ↦ by
    rw [← (point_box_half_plane_eq_components B hγ v).1, smul_box_distrib, smul_smul, ConeCalculus.box_smul_same_assoc]
    exact box_smul_opposite_right_comm hV ((compatible_plane_pair B hγ hγ v).1.smul _) ((hy v hv).compatible_plane_pair hγ) _
  rw [fiber_congr_on_finset N s hA]
  unfold realPlaceFourierKernel
  rw [DigitFiltrationSynthesis.ProjectiveFiberConvolution.conv_even_smul_box_eq_of_integral hV, Finset.sum_map]
  · congr 1
    · simpa using conv_smul_line_box_eq p (total_valuation_eq_one B) (is_projective_family (B := B) hγ hI) N
        (fun u ↦ y (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) u)) (fun v hv ↦ by simpa using (hy v hv).midpoint_family_compatible hγ) ω
        (fun u ↦ ω (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) u)) (fun v _ ↦ by simp) s
    simp
  intro u hu
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hu
  simpa using FlatLocus.box hV ((compatible_plane_pair B hγ hγ v).1.smul _) ((hy v hv).compatible_plane_pair hγ)

theorem box_pair_exchange_identity {a b d c : ℝ → ℝ≥0} (ha : IsDigitWeight p a) (hb : IsDigitWeight p b) (hd : IsDigitWeight p d)
    (hc : IsDigitWeight p c) (ω β : ℝ≥0) {y : M.F} (hy : ∀ γ, IsDigitWeight p γ → HasApproximatePairingLowerBound B γ y) (v : OnePoint (ZMod p)) :
    (windowLogLinearForm B (ω • a + d) v ⊞₂ V B (β • b + c)) ⊞₂ y =
      (ω • windowLogLinearForm B a v ⊞₂ β • V B b) ⊞₂ ((windowLogLinearForm B d v ⊞₂ V B c) ⊞₂ y) := by
  have F := field_pairs_are_opposite B fun _ ↦ v
  have hC := F.is_flat_cone_of_opposite_family
  have x1 := hC.smul ω _ (F.stepBoxUnion_mem_sublattice (Or.inr ⟨a, v, ha, fun _ _ ↦ rfl, rfl⟩))
  have x2 := F.stepBoxUnion_mem_sublattice (Or.inr ⟨d, v, hd, fun _ _ ↦ rfl, rfl⟩)
  have x3 := hC.smul β _ (F.stepBoxUnion_mem_sublattice (Or.inl ⟨b, hb, rfl⟩))
  have x4 := F.stepBoxUnion_mem_sublattice (Or.inl ⟨c, hc, rfl⟩)
  simp only [ProjectiveDigit.windowLogLinearForm, B.F_add_weight_eq_box (ha.smul ω) hd (projective_vector_ne_zero v), B.vector_smul_invariant ha ω (projective_vector_ne_zero v),
    plane_add_weight_eq_box B (hb.smul β) hc, span_configuration_smul B hb β]
  rw [hC.box_translate_swap_middle x1 x2 x3 x4]
  exact oppositeFamilyFlat.box_assoc_on_compatible_points (hC.box _ x1 _ x3) (oppositeFamilyFlat.pairCompatibility (hC.box _ x2 _ x4)) fun _ ↦ by
    rintro (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
    exacts [(hy a ha).compatible_plane_pair ha, (hy b hb).compatible_line_hyp_of_ne hb (otherProjectivePoint_ne t)]

/-- Translating an orthogonal point by line and plane terms with disjoint weights preserves orthogonality to the specified digit weight. -/
theorem digit_orthog_box_of_disjoint_weights {γ d c : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) (hd : IsDigitWeight p d) (hc : IsDigitWeight p c)
    (hLineWeightMulZero : ∀ μ, γ μ * d μ = 0) (hPlaneWeightMulZero : ∀ μ, γ μ * c μ = 0) {y : M.F} (hy : ∀ γ, IsDigitWeight p γ → HasApproximatePairingLowerBound B γ y)
    (v : OnePoint (ZMod p)) : HasApproximatePairingLowerBound B γ ((windowLogLinearForm B d v ⊞₂ V B c) ⊞₂ y) := by
  have hc0 μ : c μ * γ μ = 0 := (mul_comm ..).trans (hPlaneWeightMulZero μ)
  refine ((projective_nonneg_of_disjoint_weights hd hγ (fun μ ↦ (mul_comm ..).trans (hLineWeightMulZero μ)) v).box ?_).box (hy γ hγ)
  rw [(plane_pair_eq_box_of_ne B hc (OnePoint.coe_ne_infty (0 : ZMod p))).1]
  exact (projective_nonneg_of_disjoint_weights hc hγ hc0 _).box (projective_nonneg_of_disjoint_weights hc hγ hc0 _)

theorem limit_score_zero_weights (N : Finset (OnePoint (ZMod p))) : limitScore N (fun _ ↦ (0 : ℝ≥0)) = 0 :=
  le_antisymm ((limit_score_le_sum_weights N _).trans (by simp)) (by positivity)


/-- Combines the squared sum of the line and plane coefficients with half the squared scaled limit score. -/
def digitKernelEnergy (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0) (μ : ℝ) : ℝ :=
  2 * (∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ)) ^ 2 +
    ((μ.toNNReal * limitScore N (fun v ↦ d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 / 2

theorem continuous_limit_score (N : Finset (OnePoint (ZMod p))) :
    Continuous fun ω : OnePoint (ZMod p) → ℝ≥0 ↦ limitScore N ω :=
  (LipschitzWith.of_dist_le_mul (K := N.card) fun ω ω' ↦ (abs_limit_score_sub_le N ω ω').trans
    ((Finset.sum_le_sum fun v _ ↦ dist_le_pi_dist ω ω' v).trans (by simp))).continuous

theorem measurable_digit_kernel_energy (N : Finset (OnePoint (ZMod p))) {d c : OnePoint (ZMod p) → ℝ → ℝ≥0}
    (hd : ∀ v, Measurable (d v)) (hc : ∀ v, Measurable (c v)) : Measurable (digitKernelEnergy N d c) := by
  have := continuous_limit_score N
  unfold digitKernelEnergy
  fun_prop

/-- Uniform bounds on the line and plane profiles give a uniform almost-everywhere bound on the digit kernel energy of nearby profiles. -/
theorem digit_kernel_energy_le_of_bounds {N : Finset (OnePoint (ZMod p))} {d c : OnePoint (ZMod p) → ℝ → ℝ≥0}
    (hd : ∀ v, IsDigitWeight p (d v)) (hc : ∀ v, IsDigitWeight p (c v)) : ∃ K, ∀ d' c' : OnePoint (ZMod p) → ℝ → ℝ≥0,
      (∀ v, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(d' v μ : ℝ) - d v μ| ≤ 1 ∧ |(c' v μ : ℝ) - c v μ| ≤ 1) →
        ∀ᵐ μ ∂B.m, ‖digitKernelEnergy N d' c' μ‖ ≤ K := by
  choose D hD using fun v ↦ (hd v).2
  choose C hC using fun v ↦ (hc v).2
  refine ⟨2 * (N.card * ((∑ v ∈ N, (D v : ℝ) + 1) / 2 + (∑ v ∈ N, (C v : ℝ) + 1))) ^ 2 + (N.card * (∑ v ∈ N, (D v : ℝ) + 1)) ^ 2 / 2,
    fun d' c' h ↦ ?_⟩
  filter_upwards [ae_mem_fundamental_interval B.measure_compl_digit_interval] with μ hμ
  have hD' : ∀ v ∈ N, (d' v μ : ℝ) ≤ ∑ v ∈ N, (D v : ℝ) + 1 := fun v hv ↦ by
    linarith [le_abs_self ((d' v μ : ℝ) - d v μ), (h v μ hμ).1, NNReal.coe_le_coe.2 (hD v ⟨μ, hμ, rfl⟩),
      Finset.single_le_sum (f := fun v ↦ (D v : ℝ)) (fun _ _ ↦ NNReal.coe_nonneg _) hv]
  have hC' : ∀ v ∈ N, (c' v μ : ℝ) ≤ ∑ v ∈ N, (C v : ℝ) + 1 := fun v hv ↦ by
    linarith [le_abs_self ((c' v μ : ℝ) - c v μ), (h v μ hμ).2, NNReal.coe_le_coe.2 (hC v ⟨μ, hμ, rfl⟩),
      Finset.single_le_sum (f := fun v ↦ (C v : ℝ)) (fun _ _ ↦ NNReal.coe_nonneg _) hv]
  unfold digitKernelEnergy
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  · simpa [mul_add] using Finset.sum_le_sum fun v hv ↦ add_le_add (div_le_div_of_nonneg_right (hD' v hv) zero_le_two) (hC' v hv)
  · have h3 : μ.toNNReal * limitScore N (fun v ↦ d' v μ / μ.toNNReal) ≤ ∑ v ∈ N, d' v μ :=
      (mul_le_mul_of_nonneg_left (limit_score_le_sum_weights N _) (by positivity)).trans_eq (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ mul_div_cancel₀ _ (by simp; linarith [hμ.1]))
    exact (NNReal.coe_le_coe.2 h3).trans (by push_cast; simpa [mul_add] using Finset.sum_le_sum hD')

/-- The squared norm of the real kernel for an indicator weight splits into its explicit integrated energy and the squared norm of the orthogonal remainder. -/
theorem real_kernel_norm_sq_indicator {γ : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal)
    (N : Finset (OnePoint (ZMod p))) (ω β : OnePoint (ZMod p) → ℝ≥0) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, HasApproximatePairingLowerBound B γ (y v)) (s : OnePoint (ZMod p)) :
    radialNorm (realPlaceFourierKernel p N (fun v ↦ (ω v • windowLogLinearForm B γ v ⊞₂ β v • V B γ) ⊞₂ y v) s) ^ 2 =
      (2 * ((∑ v ∈ N, (ω v : ℝ)) / 2 + ∑ v ∈ N, (β v : ℝ)) ^ 2 + (limitScore N ω : ℝ) ^ 2 / 2) *
          ∫ μ, (γ μ * γ μ : ℝ) ∂B.m + radialNorm (realPlaceFourierKernel p N y s) ^ 2 := by
  rw [real_kernel_indicator_digit_box B hγ hI N ω β hy s]
  set Y := realPlaceFourierKernel p N y s
  set u := limitPointMap N ω s
  set δ := limitScore N ω
  obtain ⟨hKernelLinePairingValue, hKernelHypPairingZero, hKernelPlanePairingZero, hKernelOppositePlanePairingZero⟩ := real_kernel_pairings_eq_zero B hγ hy s u
  obtain ⟨t, ht⟩ := exists_ne_point u
  obtain ⟨hKernelOtherLinePairingZero, hKernelOtherHypPairingZero, -, -⟩ := real_kernel_pairings_eq_zero B hγ hy s t
  have hTruncationMembership : conePairing Y (projectivePointFiltration B γ u) = 0 := cross_pairing_eq_zero_of_orthogonal B hγ ht hKernelLinePairingValue hKernelHypPairingZero hKernelOtherLinePairingZero hKernelOtherHypPairingZero
  obtain ⟨hFirstComponentProperty, hPointOppositePlanePairingZero⟩ := midpoint_inner_half_direction_eq_zero B hγ u
  have hPointRemainderMemFlatLocus : MetricCone.FlatLocus (V B γ) (V' B γ) (δ • projectivePointFiltration B γ u ⊞₂ Y) :=
    flat_locus_box_of_opposite (plane_filtrations_are_opposite B hγ) (flat_locus_nnreal_smul (compatible_plane_pair B hγ hγ u).1 _) (fiber_compatible_of_entries N s (plane_filtrations_are_opposite B hγ) fun v statusFlagWeight ↦ HasApproximatePairingLowerBound.compatible_plane_pair hγ (hy v statusFlagWeight))
  have hWV : conePairing (δ • projectivePointFiltration B γ u ⊞₂ Y) (V B γ) = 0 := by
    have h1 := pairing_sum_le_pairing_box (V B γ) (δ • projectivePointFiltration B γ u) Y
    have h2 := pairing_sum_le_pairing_box (V' B γ) (δ • projectivePointFiltration B γ u) Y
    simp only [cone_pairing_comm (V B γ), cone_pairing_comm (V' B γ), cone_pairing_smul_left, hFirstComponentProperty, hKernelPlanePairingZero, hPointOppositePlanePairingZero, hKernelOppositePlanePairingZero, mul_zero, zero_add] at h1 h2
    unfold MetricCone.FlatLocus at hPointRemainderMemFlatLocus
    linarith
  have hSideCondition := OnePoint.coe_ne_infty (0 : ZMod p)
  have hReferenceConvolutionIdentity : radialNorm (V B γ) ^ 2 = 2 * ∫ μ, (γ μ * γ μ : ℝ) ∂B.m := by
    rw [(plane_pair_eq_box_of_ne B hγ hSideCondition).1, radial_norm_sq_box, ← cone_pairing_self, ← cone_pairing_self]
    simp only [pairing_line_line_eq_integral_ite B hγ hγ, if_neg hSideCondition, if_true, eq_self_iff_true]
    ring
  have hJointUniform : radialNorm (projectivePointFiltration B γ u) ^ 2 = (1 / 2) * ∫ μ, (γ μ * γ μ : ℝ) ∂B.m := by
    have h := congrArg (fun x ↦ radialNorm x ^ 2) (point_box_half_plane_eq_components B hγ u).1
    rw [radial_norm_sq_box, radial_norm_smul, cone_pairing_smul_right, hFirstComponentProperty, ← cone_pairing_self (windowLogLinearForm B γ u), pairing_line_line_eq_integral_ite B hγ hγ,
      if_pos rfl, mul_pow, hReferenceConvolutionIdentity] at h
    push_cast at h
    linarith
  rw [radial_norm_sq_box, radial_norm_sq_box, radial_norm_smul, radial_norm_smul, cone_pairing_smul_right, hWV, cone_pairing_smul_left, cone_pairing_comm (projectivePointFiltration B γ u) Y, hTruncationMembership,
    mul_pow, mul_pow, hReferenceConvolutionIdentity, hJointUniform]
  push_cast [Finset.sum_add_distrib]
  rw [← Finset.sum_mul]
  ring


theorem digit_weight_mul_sum_eq_zero {ι : Type} (γ : ι → ℝ → ℝ≥0) (hdisj : ∀ i j, i ≠ j → ∀ μ, γ i μ * γ j μ = 0)
    (a : ι → ℝ≥0) {S : Finset ι} {i : ι} (hi : i ∉ S) (μ : ℝ) : γ i μ * (∑ j ∈ S, a j • γ j) μ = 0 := by
  rw [Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_eq_zero fun j hj ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, hdisj i j (fun h ↦ hi (h ▸ hj)) μ, mul_zero]

/-- The squared norm for pairwise disjoint indicator weights is the integral of the digit kernel energy plus the squared norm of the remainder kernel. -/
theorem real_kernel_norm_sq_indicator_sum {ι : Type} [DecidableEq ι] (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p))
    {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, ∀ γ, IsDigitWeight p γ → HasApproximatePairingLowerBound B γ (y v))
    (γ : ι → ℝ → ℝ≥0) (I : ι → Set ℝ) (hI : ∀ i, γ i = (I i).indicator Real.toNNReal)
    (hγ : ∀ i, IsDigitWeight p (γ i)) (hdisj : ∀ i j, i ≠ j → ∀ μ, γ i μ * γ j μ = 0)
    (a b : OnePoint (ZMod p) → ι → ℝ≥0) (S : Finset ι) :
    radialNorm (realPlaceFourierKernel p N (fun v ↦ (windowLogLinearForm B (∑ i ∈ S, a v i • γ i) v ⊞₂ V B (∑ i ∈ S, b v i • γ i)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, digitKernelEnergy N (fun v ↦ ∑ i ∈ S, a v i • γ i) (fun v ↦ ∑ i ∈ S, b v i • γ i) μ ∂B.m +
        radialNorm (realPlaceFourierKernel p N y s) ^ 2 := by
  induction S using Finset.induction_on with
  | empty =>
    have h0 : IsDigitWeight p (0 : ℝ → ℝ≥0) := IsDigitWeight.const 0
    have hz t : B.F 0 (projectiveDigitVector t) = 0 := F_eq_zero_of_eq_zero_on_interval B h0 (projective_vector_ne_zero t) fun _ _ ↦ rfl
    have hV : V B 0 = 0 := by
      rw [(plane_pair_eq_box_of_ne B h0 (OnePoint.coe_ne_infty (0 : ZMod p))).1]
      show B.F 0 (projectiveDigitVector _) ⊞₂ B.F 0 (projectiveDigitVector _) = 0
      rw [hz, hz, box_zero_right]
    simp only [Finset.sum_empty]
    have e : ∀ v ∈ N, (windowLogLinearForm B (0 : ℝ → ℝ≥0) v ⊞₂ V B 0) ⊞₂ y v = y v := fun v _ ↦ by
      show (B.F 0 (projectiveDigitVector v) ⊞₂ V B 0) ⊞₂ y v = y v
      rw [hz, hV, box_zero_right, cone_box_comm, box_zero_right]
    rw [fiber_congr_on_finset N s e]
    simp [digitKernelEnergy, limit_score_zero_weights]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    have hFactorAdmissibility v := WeightedDigitAssembly.is_digit_weight_finset_sum fun j (_ : j ∈ S) ↦ (hγ j).smul (a v j)
    have hPointwiseUpperBound v := WeightedDigitAssembly.is_digit_weight_finset_sum fun j (_ : j ∈ S) ↦ (hγ j).smul (b v j)
    have e1 := fiber_congr_on_finset N s fun v hv ↦ box_pair_exchange_identity B (hγ i) (hγ i) (hFactorAdmissibility v) (hPointwiseUpperBound v) (a v i) (b v i) (hy v hv) v
    have h2 := real_kernel_norm_sq_indicator B (hγ i) (hI i) N (fun v ↦ a v i) (fun v ↦ b v i) (fun v hv ↦ digit_orthog_box_of_disjoint_weights B (hγ i) (hFactorAdmissibility v) (hPointwiseUpperBound v)
      (digit_weight_mul_sum_eq_zero γ hdisj (a v) hi) (digit_weight_mul_sum_eq_zero γ hdisj (b v) hi) (hy v hv) v) s
    beta_reduce at h2
    obtain ⟨K, hK⟩ := digit_kernel_energy_le_of_bounds B hFactorAdmissibility hPointwiseUpperBound (N := N)
    rw [e1, h2, ih, ← add_assoc, ← integral_const_mul, ← integral_add ((integrable_slope_product (hγ i) (hγ i) B.measure_compl_digit_interval).const_mul _)
        (.of_bound (measurable_digit_kernel_energy N (fun v ↦ (hFactorAdmissibility v).1) fun v ↦ (hPointwiseUpperBound v).1).aestronglyMeasurable K (hK _ _ fun _ _ _ ↦ by simp))]
    congr 1
    refine integral_congr_ae (.of_forall fun μ ↦ ?_)
    symm
    by_cases h : γ i μ = 0
    · simp [digitKernelEnergy, h]
    have hd0 v : (∑ j ∈ S, a v j • γ j) μ = 0 := (mul_eq_zero.1 (digit_weight_mul_sum_eq_zero γ hdisj (a v) hi μ)).resolve_left h
    have hc0 v : (∑ j ∈ S, b v j • γ j) μ = 0 := (mul_eq_zero.1 (digit_weight_mul_sum_eq_zero γ hdisj (b v) hi μ)).resolve_left h
    have hW : γ i μ = μ.toNNReal := by
      rw [hI i] at h ⊢
      exact Set.indicator_of_mem (Set.mem_of_indicator_ne_zero h) _
    unfold digitKernelEnergy
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd0, hc0, add_zero, hW, mul_div_cancel_right₀ _ (hW ▸ h), zero_div, limit_score_zero_weights]
    push_cast
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul]
    simp
    ring


theorem scalar_extension_compatibility (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, ∀ γ, IsDigitWeight p γ → HasApproximatePairingLowerBound B γ (y v)) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, IsDigitWeight p (d v)) (hc : ∀ v, IsDigitWeight p (c v)) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ d' c' : OnePoint (ZMod p) → ℝ → ℝ≥0, (∀ v, IsDigitWeight p (d' v)) ∧ (∀ v, IsDigitWeight p (c' v)) ∧
      (∀ v, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(d' v μ : ℝ) - d v μ| ≤ δ * p ∧ |(c' v μ : ℝ) - c v μ| ≤ δ * p) ∧
      radialNorm (realPlaceFourierKernel p N (fun v ↦ (windowLogLinearForm B (d' v) v ⊞₂ V B (c' v)) ⊞₂ y v) s) ^ 2 =
        ∫ μ, digitKernelEnergy N d' c' μ ∂B.m + radialNorm (realPlaceFourierKernel p N y s) ^ 2 := by
  classical
  choose lineWeightQuantization nd hLineQuantizationSpecification hd' using fun v ↦ exists_quantized_digit_weight (hd v) hδ
  choose planeWeightQuantization planeQuantizationCutoff hPlaneQuantizationMeasurable hc' using fun v ↦ exists_quantized_digit_weight (hc v) hδ
  let π := fun μ ↦ (fun v ↦ lineWeightQuantization v μ, fun v ↦ planeWeightQuantization v μ)
  have hπ : Measurable π := (Measurable.of_eval fun v ↦ hLineQuantizationSpecification v).prodMk (Measurable.of_eval fun v ↦ hPlaneQuantizationMeasurable v)
  let γ := fun i ↦ (π ⁻¹' {i}).indicator Real.toNNReal
  have hγ : ∀ i, IsDigitWeight p (γ i) := fun i ↦ IsDigitWeight.identityHom.nonneg_memLp_indicator (hπ (measurableSet_singleton i))
  have hdisj : ∀ i j, i ≠ j → ∀ μ, γ i μ * γ j μ = 0 := fun i j hij μ ↦ by
    by_cases hμ : π μ = i <;> simp [γ, Set.indicator, hμ, hij]
  let S := (Fintype.piFinset fun v ↦ Finset.range (nd v)) ×ˢ (Fintype.piFinset fun v ↦ Finset.range (planeQuantizationCutoff v))
  let a : OnePoint (ZMod p) → (OnePoint (ZMod p) → ℕ) × (OnePoint (ZMod p) → ℕ) → ℝ≥0 := fun v i ↦ (i.1 v : ℝ≥0) * δ
  let b : OnePoint (ZMod p) → (OnePoint (ZMod p) → ℕ) × (OnePoint (ZMod p) → ℕ) → ℝ≥0 := fun v i ↦ (i.2 v : ℝ≥0) * δ
  have rayClassCharacterData (w : OnePoint (ZMod p) → _ → ℝ≥0) v μ (hS : π μ ∈ S) :
      (∑ i ∈ S, w v i • γ i) μ = w v (π μ) * μ.toNNReal := by
    rw [Finset.sum_apply, Finset.sum_eq_single (π μ) (fun i _ hi ↦ by simp [γ, Set.indicator, Ne.symm hi]) (absurd hS)]
    simp [γ, Set.indicator]
  refine ⟨fun v ↦ ∑ i ∈ S, a v i • γ i, fun v ↦ ∑ i ∈ S, b v i • γ i, fun v ↦ WeightedDigitAssembly.is_digit_weight_finset_sum fun i _ ↦ (hγ i).smul (a v i),
    fun v ↦ WeightedDigitAssembly.is_digit_weight_finset_sum fun i _ ↦ (hγ i).smul (b v i), ?_, real_kernel_norm_sq_indicator_sum B N s hy γ (fun i ↦ π ⁻¹' {i}) (fun i ↦ rfl) hγ hdisj a b S⟩
  intro v μ hμ
  have hS : π μ ∈ S := by simp [S, π, fun v ↦ (hd' v μ hμ).1, fun v ↦ (hc' v μ hμ).1]
  have hμ0 : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ (zero_le_one.trans hμ.1)
  beta_reduce
  rw [rayClassCharacterData a v μ hS, rayClassCharacterData b v μ hS]
  simp only [a, b, π, NNReal.coe_mul, NNReal.coe_natCast, hμ0]
  exact ⟨(abs_sub_comm _ _).trans_le (hd' v μ hμ).2, (abs_sub_comm _ _).trans_le (hc' v μ hμ).2⟩


/-- For general digit weights, the real kernel's squared norm equals the integral of its digit energy plus the squared norm of its orthogonal remainder. -/
theorem real_kernel_norm_sq_eq_digit_energy (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, IsDigitWeight p (d v)) (hc : ∀ v, IsDigitWeight p (c v)) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, ∀ γ, IsDigitWeight p γ → HasApproximatePairingLowerBound B γ (y v)) (s : OnePoint (ZMod p)) :
    radialNorm (realPlaceFourierKernel p N (fun v ↦ (windowLogLinearForm B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, digitKernelEnergy N d c μ ∂B.m + radialNorm (realPlaceFourierKernel p N y s) ^ 2 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  choose d' c' hdk hck happ hk using fun k : ℕ ↦ scalar_extension_compatibility B N s hy d c hd hc (δ := ((k + 1) * p)⁻¹) (by simpa using (Fact.out : p.Prime).pos)
  have he (k : ℕ) : ((((k : ℝ≥0) + 1) * p)⁻¹ : ℝ≥0) * (p : ℝ) = 1 / ((k : ℝ) + 1) := by push_cast; field_simp
  simp only [he] at happ
  have he1 (k : ℕ) : 1 / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; simp
  set m := √(B.m.real Set.univ)
  obtain ⟨K, hK⟩ := digit_kernel_energy_le_of_bounds B hd hc (N := N)
  refine tendsto_nhds_unique ?_ (((tendsto_integral_of_dominated_convergence (fun _ ↦ K)
      (fun k ↦ (measurable_digit_kernel_energy N (fun v ↦ (hdk k v).1) fun v ↦ (hck k v).1).aestronglyMeasurable)
      (integrable_const _) (fun k ↦ hK _ _ fun v μ hμ ↦ ⟨(happ k v μ hμ).1.trans (he1 k), (happ k v μ hμ).2.trans (he1 k)⟩) ?_).add_const _).congr fun k ↦ (hk k).symm)
  · refine (PlaneNormEstimates.continuous_filtration_norm_sq.tendsto _).comp (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun k ↦ dist_nonneg)
      (fun k ↦ (dist_fiber_le_sum_dist N s).trans (Finset.sum_le_sum fun v _ ↦ ?_)) (g := fun k : ℕ ↦ ∑ _v ∈ N, 3 * (1 / ((k : ℝ) + 1) * m)) ?_))
    · refine (dist_box_le_sum_dist _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact (dist_box_le_sum_dist _ _ _ _).trans ((add_le_add (realization_dist_le_inf_stat B (hdk k v) (hd v) (projective_vector_ne_zero v) (by positivity) fun μ hμ ↦ (happ k v μ hμ).1)
        (dist_spans_le_twice_dist_first B (hck k v) (hc v) (by positivity) fun μ hμ ↦ (happ k v μ hμ).2)).trans (by linarith))
    · simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat.mul_const m).const_mul 3).const_mul (N.card : ℝ)
  filter_upwards [ae_mem_fundamental_interval B.measure_compl_digit_interval] with μ hμ
  have := continuous_limit_score N
  have T (f : ℕ → OnePoint (ZMod p) → ℝ → ℝ≥0) (g : OnePoint (ZMod p) → ℝ → ℝ≥0) (h : ∀ k v, |(f k v μ : ℝ) - g v μ| ≤ 1 / (k + 1)) :
      Tendsto (fun k v ↦ f k v μ) atTop (𝓝 fun v ↦ g v μ) := tendsto_pi_nhds.2 fun v ↦ by
    rw [← NNReal.tendsto_coe]
    exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ h k v) tendsto_one_div_add_atTop_nhds_zero_nat)
  have := ((show Continuous fun q : (OnePoint (ZMod p) → ℝ≥0) × (OnePoint (ZMod p) → ℝ≥0) ↦ digitKernelEnergy N (fun v _ ↦ q.1 v) (fun v _ ↦ q.2 v) μ by
    unfold digitKernelEnergy; fun_prop).tendsto _).comp ((T d' d fun k v ↦ (happ k v μ hμ).1).prodMk_nhds (T c' c fun k v ↦ (happ k v μ hμ).2))
  exact this

end RealKernelDigitNorm

open SpecialFiberModel

variable {W : PrimeFiberFilteredSystem p} [W.IsDense] (D : SingleDigitFiltrationSystem W)

/-- The real kernel squared norm for a uniform pair of special-fiber digits is the explicit digit energy integral plus the energy of the independent remainder. -/
theorem special_fiber_kernel_norm_sq {e e' : DigitSampleSpace → ZMod p} (he : IsLocallyUniform (commonRefinement e e')) {Δ : Type} {Z : DigitSampleSpace → Δ}
    (integerNodeProjectiveConv : Indep (commonRefinement e e') Z) (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, IsDigitWeight p (d v)) (hc : ∀ v, IsDigitWeight p (c v)) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, IsFixedOverVariable Z (y v)) (s : OnePoint (ZMod p)) :
    radialNorm (realPlaceFourierKernel p N (fun v ↦ (D.specialFiberSingleDigitFiltration (d v) (projectiveLinearDigit e e' v) ⊞₂ (D.specialFiberSingleDigitFiltration (c v) e ⊞₂ D.specialFiberSingleDigitFiltration (c v) e')) ⊞₂ y v) s) ^ 2 =
      ∫ μ, RealKernelDigitNorm.digitKernelEnergy N d c μ ∂D.m + radialNorm (realPlaceFourierKernel p N y s) ^ 2 := by
  classical
  have hU := he.uniform_fin_two_tuple_of_pair
  obtain ⟨B, hB, hL⟩ := hU.exists_lift_of_slice_tuple_mem_up (integerNodeProjectiveConv.mono (fun _ _ h ↦ (finTwoArrowEquiv _).injective h) fun _ _ h ↦ h)
  obtain ⟨B', hm, hF, -, hH⟩ := D.exists_digitModel_of_uniform_frame hU hB
  have hW γ (hγ : IsDigitWeight p γ) v : B'.F γ (projectiveDigitVector v) = D.specialFiberSingleDigitFiltration γ (projectiveLinearDigit e e' v) := by
    rw [hF γ _ hγ (projective_vector_ne_zero v) fun l hl ↦ ?_]
    · congr 1
      funext ω
      cases v <;> simp [projectiveDigitVector, projectiveLinearDigit, Fin.sum_univ_two, DigitFiltrations.e, ZMod.natCast_zmod_val]
    by_contra h
    simp at h
    have h0 : 0 ≠ l := by omega
    have h1 : 1 ≠ l := by omega
    cases v <;> simp [projectiveDigitVector, DigitFiltrations.e, Finsupp.single_apply, h0, h1, h0.symm, h1.symm] at hl
  have hV γ (hγ : IsDigitWeight p γ) : ProjectiveDigit.V B' γ = D.specialFiberSingleDigitFiltration γ e ⊞₂ D.specialFiberSingleDigitFiltration γ e' := by
    simpa [ProjectiveDigit.V, projectiveDigitVector, projectiveLinearDigit] using congrArg₂ (· ⊞₂ ·) (hW γ hγ (0 : ZMod p)) (hW γ hγ .infty)
  have hpos v (hv : v ∈ N) γ (hγ : IsDigitWeight p γ) : ProjectiveDigit.HasApproximatePairingLowerBound B' γ (y v) := fun s ↦ by
    refine ⟨?_, ?_⟩ <;> rw [cone_pairing_comm]
    · obtain ⟨𝒦, -, hmem, hK, -⟩ := D.flat (E := fun (_ : Unit) ↦ projectiveLinearDigit e e' s) (DigitProbabilityLemmas.locally_uniform_comp_equiv (projective_pair_uniform_and_equivalent he s).1.joint_uniform_fst (Equiv.funUnique Unit _).symm)
      have hx := hK _ (hmem γ () hγ)
      rw [ProjectiveDigit.windowLogLinearForm, hW γ hγ s, pairing_eq_zero_of_indep integerNodeProjectiveConv hx.1 ((hx.2.mono (DigitProbabilityLemmas.determined_by_of_comp (commonRefinement _ _) fun q (_ : Unit) ↦ q.1)).mono (projective_pair_uniform_and_equivalent he s).2.1) (hy v hv)]
    · obtain ⟨h1, h2⟩ := hH γ _ hγ (fun l hl ↦ by cases s <;> simp [projectiveDigitCovector, coordinateCovector, Finsupp.single_apply, show 0 ≠ l by omega, show 1 ≠ l by omega]) (projective_covector_is_finite s).1
      rw [pairing_block_away_eq_zero h1 h2 ((hy v hv).complCoordPartition hL)]
  simp only [← hV _ (hc _), ← hW _ (hd _)]
  rw [RealKernelDigitNorm.real_kernel_norm_sq_eq_digit_energy B' N d c hd hc hpos s, hm]

namespace ProjectiveDigitReduction

theorem digit_row_eq_projective_coord {n : ℕ} (hn : 1 ≤ n) (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) (i : ℕ) (v : OnePoint (ZMod p)) (α : Fin 2) :
    linearCombinationAtDigit i (projectiveFrameMatrix _ v α) ![E₁, E₂] =
      ![projectiveLinearDigit (zmodBaseDigit p i ∘ E₁) (zmodBaseDigit p i ∘ E₂) v, projectiveComplementDigit (zmodBaseDigit p i ∘ E₁) (zmodBaseDigit p i ∘ E₂) v] α := by
  have : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
  have h1 : zmodBaseDigit p 0 (1 : ZMod (p ^ n)) = 1 := by simp [zmodBaseDigit, ZMod.val_one]
  have h0 : zmodBaseDigit p 0 (0 : ZMod (p ^ n)) = 0 := by simp [zmodBaseDigit]
  have hs (s : ZMod p) : zmodBaseDigit p 0 (s.cast : ZMod (p ^ n)) = s := by
    rw [← ZMod.natCast_val, zmodBaseDigit, ZMod.val_natCast, Nat.mod_eq_of_lt ((ZMod.val_lt s).trans_le (Nat.le_self_pow (by omega) p)),
      pow_zero, Nat.div_one, ZMod.natCast_zmod_val]
  fin_cases α <;> cases v <;> funext ω <;>
    simp [linearCombinationAtDigit, windowLogLinearForm, projectiveFrameMatrix, projectiveLinearDigit, projectiveComplementDigit, Fin.sum_univ_two, h0, h1, hs]

open MeasureTheory Shukta.DigitFiltrationSynthesis CompleteCAT0Space

variable {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W}

/-- Assembles the first and second profile filtrations from projective coordinates of the individual prime-power digits. -/
def assembleProjectiveSpecialFiber (D : SingleDigitFiltrationSystem W) (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    W.M.F :=
  finsetBoxFold (Finset.range n) (fun i ↦ D.specialFiberSingleDigitFiltration (ShuktaAnalysis.restrictToDigitInterval p (a i)) (projectiveLinearDigit (zmodBaseDigit p i ∘ E₁) (zmodBaseDigit p i ∘ E₂) v)) ⊞₂
    finsetBoxFold (Finset.range n) fun i ↦ D.specialFiberSingleDigitFiltration (ShuktaAnalysis.restrictToDigitInterval p (c i)) (projectiveComplementDigit (zmodBaseDigit p i ∘ E₁) (zmodBaseDigit p i ∘ E₂) v)

variable [W.IsDense] (S : FiltrationMatrixInput D)

/-- The prime-power projective assembly and the digitwise special-fiber assembly satisfy the filtration relation at their common truncation. -/
theorem projective_assembly_rel_special_fiber {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile (n + 1) a) (hc : IsBoundedDecreasingDigitProfile (n + 1) c)
    {E₁ E₂ : DigitSampleSpace → ZMod (p ^ (n + 1))} (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (v : OnePoint (ZMod p)) :
    DigitFiltrations.IsReductionCompatible (frameTruncationSum W (n + 1) ![E₁, E₂]) (projectiveDigitPair S (n + 1) a c E₁ E₂ v) (assembleProjectiveSpecialFiber D (n + 1) a c E₁ E₂ v) := by
  have hl := (projective_pair_uniform_and_equivalent hE v).1
  have key := substitutionPullback hE.uniform_fin_two_tuple_of_pair (projectiveFrameMatrix _ v)
    (projective_frame_matrix_is_unit _ v)
    ![fun i ↦ ShuktaAnalysis.restrictToDigitInterval p (a i), fun i ↦ ShuktaAnalysis.restrictToDigitInterval p (c i)]
    (fun α i ↦ by fin_cases α <;> apply DigitProfileTruncation.is_digit_weight_restrict_profile <;> assumption)
    ![assemblePrimePowerDigitFiltration S (n + 1) a (projectiveLinearDigit E₁ E₂ v), assemblePrimePowerDigitFiltration S (n + 1) c (projectiveComplementDigit E₁ E₂ v)]
    (fun α ↦ by
      fin_cases α
      · simpa [projective_frame_matrix_rows, reducedSubspaceHom, Function.comp_def] using (assemble_prime_power_eq_reduction S ha le_rfl hl.joint_uniform_fst).1
      · simpa [projective_frame_matrix_rows, reducedSubspaceHom, Function.comp_def] using (assemble_prime_power_eq_reduction S hc le_rfl hl.snd).1)
    (fun α ↦ by
      fin_cases α
      · simpa [projective_frame_matrix_rows] using assembled_filtration_dominated_by_model S ha hl.joint_uniform_fst
      · simpa [projective_frame_matrix_rows] using assembled_filtration_dominated_by_model S hc hl.snd)
    (le_trans (by norm_num) S.seven_le_prime)
  simp only [FiniteDigitModels.finset_box_fold_split_two] at key
  simpa [projectiveDigitPair, indexedStep, assembleProjectiveSpecialFiber, digit_row_eq_projective_coord (Nat.succ_pos n)] using key

end ProjectiveDigitReduction
open MeasureTheory Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone ProjectiveDigitReduction

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

/-- The squared norm of an assembled real kernel with independent remainder is bounded by the total digit energy plus the squared norm of the remainder kernel. -/
theorem real_kernel_norm_sq_le_profile_energy {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v)) (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v))
    (hca : ∀ v i, ∀ μ ∈ openDigitInterval p, c v i μ ≤ a v i μ) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {Δ : Type} {Z : DigitSampleSpace → Δ}
    (integerNodeProjectiveConv : Indep (commonRefinement E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedOverVariable Z (y v)) (s : OnePoint (ZMod p)) :
    radialNorm (realPlaceFourierKernel p N (fun v => projectiveDigitPair S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s) ^ 2 ≤
      ∑ m ∈ Finset.range n, ∫ μ in openDigitInterval p, ((1 / 2) * (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) ^ 2 +
        (1 / 2) * (scaledLimitDigitScore N (a - c) m μ : ℝ) ^ 2) ∂logDigitMeasure p + radialNorm (realPlaceFourierKernel p N y s) ^ 2 :=
  open Finset FiniteDigitModels in by
  rcases n with _ | j
  · simp [projectiveDigitPair, indexedStep, assemblePrimePowerDigitFiltration, finsetBoxFold, box_zero_left]
  · let n := j + 1
    let E := ![E₁, E₂]
    have hU := hE.uniform_fin_two_tuple_of_pair
    have hI : Indep (fun ω i ↦ E i ω) Z := integerNodeProjectiveConv.mono
      (fun _ _ h ↦ (finTwoArrowEquiv _).injective h) fun _ _ h ↦ h
    obtain ⟨B, hB, hZ⟩ := hU.exists_lift_of_slice_tuple_mem_up hI
    obtain ⟨o, ho, -, -, hoff, hshift⟩ := exists_frame_truncation_opposite (W := W) hU hB
    let split := (frameTruncationSum W n E).IsSplitAlongFiltration o
    have wa v := DigitProfileTruncation.is_digit_weight_restrict_profile (p := p) (ha v)
    have wc v := DigitProfileTruncation.is_digit_weight_restrict_profile (p := p) (hc v)
    let e i := zmodBaseDigit p i ∘ E₁
    let f i := zmodBaseDigit p i ∘ E₂
    let ℓ v i := projectiveLinearDigit (p := p) (e i) (f i) v
    let x' v i := D.specialFiberSingleDigitFiltration (restrictToDigitInterval p (c v i)) (projectiveComplementDigit (p := p) (e i) (f i) v)
    let u v i := D.specialFiberSingleDigitFiltration (restrictToDigitInterval p (a v i)) (ℓ v i) ⊞₂ x' v i
    let z k v := finsetBoxFold (range k) (u v)
    let R := Fin n → ZMod p
    let d := Equiv.ofBijective _ (bijective_prime_power_digit_expansion (p := p) n)
    let T : OnePoint (ZMod p) → R × R ≃ R × R
      | .infty => Equiv.prodComm _ _
      | (t : ZMod p) => Equiv.prodCongrLeft fun b => Equiv.piCongrRight fun i => Equiv.addRight ((t.val : ZMod p) * b i)
    let F v := (d.prodCongr d).trans ((T v).trans ((finTwoArrowEquiv R).symm.trans (Equiv.curry _ _ _).symm))
    choose K hK hm hF _ using fun v ↦ D.flat (DigitProbabilityLemmas.locally_uniform_comp_equiv hE (F v))
    have horth v x hx (y : W.M.F) (hy : IsFixedOverVariable Z y) := pairing_eq_zero_of_indep integerNodeProjectiveConv (hF v x hx).1
      ((hF v x hx).2.mono (DigitProbabilityLemmas.determined_by_of_comp _ (F v))) hy
    have hm1 v i (hi : i < n) γ (hg : IsDigitWeight p γ) : D.specialFiberSingleDigitFiltration γ (ℓ v i) ∈ K v := by
      cases v <;> exact hm _ _ (0, ⟨i, hi⟩) hg
    have hm2 v i (hi : i < n) : x' v i ∈ K v := by
      cases v <;> exact hm _ _ (1, ⟨i, hi⟩) (wc _ i)
    have hu v i hi : u v i ∈ K v := (hK v).box _ (hm1 v i hi _ (wa v i)) _ (hm2 v i hi)
    have hz k v (hk : k ≤ n) : z k v ∈ K v :=
      (hK v).finset_box_fold_mem_cone fun i hi ↦ hu v i ((mem_range.1 hi).trans_le hk)
    have huFix v i (hi : i < n) : IsFixedOverVariable (commonRefinement (e i) (f i)) (u v i) :=
      let hl := projective_pair_uniform_and_equivalent (uniform_digit_of_lt_length hE hi) v
      (product_filtration_fixed_by_pair (D.eqv _ (wa v i)) (D.eqv _ (wc v i)) hl.1).mono hl.2.1
    have hstep v : assembleProjectiveSpecialFiber D n (a v) (c v) E₁ E₂ v = z n v :=
      ((hK v).finset_box_fold_pointwise_box (fun i hi ↦ hm1 v i (mem_range.1 hi) _ (wa v i))
        (fun i hi ↦ hm2 v i (mem_range.1 hi))).symm
    have hT := opposite_compatible_set_is_cone ho
    have hs v := Eq.mpr (congrArg split (hstep v))
      (hT.finsetBoxFold fun i hi ↦
        let hi := mem_range.1 hi
        hshift i hi _ ((huFix v i hi).mono fun _ _ h ↦ Prod.ext (congrFun h 0) (congrFun h 1)))
    have ht v hv := hoff _ ((hy v hv).complCoordPartition hZ)
    have hr v hv := (pairing_le_of_ray_equiv ho (hs v) (ht v hv)
      (projective_assembly_rel_special_fiber S (ha v) (hc v) hE v)
      ((ray_dist_eq_dist_of_compatible ho (ht v hv) (ht v hv)).trans (dist_self _))).2 (by
        have hl := projective_pair_uniform_and_equivalent hE v
        have ra := prime_power_digit_replication_family S (ha v)
        have rc := prime_power_digit_replication_family S (hc v)
        rw [horth v _ ((hstep v).symm ▸ hz n v le_rfl) _ (hy v hv),
          projectiveDigitPair, indexedStep, pairing_eq_zero_of_indep integerNodeProjectiveConv
            (product_filtration_nonnegative ra rc hl.1)
            ((product_filtration_fixed_by_pair ra.eqv rc.eqv hl.1).mono hl.2.1) (hy v hv)])
    have h := pow_le_pow_left₀ (radial_norm_nonneg _)
      (plane_norm_le_and_equiv_of_eq ho N (fun v hv ↦ ho.is_split_along_box (hs v) (ht v hv)) hr s).1 2
    simp only [hstep] at h
    refine (fun (Q : ℕ → ℝ) (hn : ∀ k ≤ n,
      radialNorm (realPlaceFourierKernel p N (fun v ↦ z k v ⊞₂ y v) s) ^ 2 =
        (∑ i ∈ range k, Q i) + radialNorm (realPlaceFourierKernel p N y s) ^ 2) => h.trans_eq (hn _ le_rfl)) _ ?_
    intro k hk
    induction k with
    | zero => simp [z, finsetBoxFold, box_zero_left]
    | succ k ih =>
      have hk' : k < n := hk
      let L ω (i : Fin 2 × Fin k) := zmodBaseDigit p i.2 (E i.1 ω)
      let r v := z k v ⊞₂ y v
      have he := uniform_digit_of_lt_length hE hk'
      have hi : Indep (commonRefinement (e k) (f k)) L :=
        indep_of_disjoint_uniform_coordinates hE.uniform_joint_digit_frame (fun i ↦ (i.2 : ℕ) = k)
          (fun _ _ h ↦ Prod.ext (h (0, ⟨k, hk'⟩) rfl) (h (1, ⟨k, hk'⟩) rfl))
          (fun _ _ h ↦ funext fun i ↦ h (i.1, ⟨i.2, i.2.2.trans hk'⟩) i.2.2.ne)
      have hZ := hI.mono
        (DigitProbabilityLemmas.determined_by_of_comp _ fun x ↦
          ((zmodBaseDigit p k (x 0), zmodBaseDigit p k (x 1)), fun i : Fin 2 × Fin k ↦ zmodBaseDigit p i.2 (x i.1)))
        fun _ _ h ↦ h
      have hr v (hv : v ∈ N) : IsFixedOverVariable (commonRefinement Z L) (r v) :=
        EntropyProjection.stabilizer_fixed_box ((fixed_over_variable_is_closed_cone _).1.finsetBoxFold fun i hi ↦
          let hi' := mem_range.1 hi
          (huFix v i (hi'.trans hk')).mono fun _ _ h ↦
            Prod.ext (congrFun (congrArg Prod.snd h) (0, ⟨i, hi'⟩)) (congrFun (congrArg Prod.snd h) (1, ⟨i, hi'⟩)))
          ((hy v hv).mono fun _ _ h ↦ congrArg Prod.fst h)
      have hd v := (wa v k).subtractProfiles (wc v k).1
      have hsplit v hv := calc
        z (k+1) v ⊞₂ y v = u v k ⊞₂ r v := by
          have hbox := OrthogonalFiltrationGeometry.box_interchange_of_orthogonal_cones
            (hK v).is_box_cone_of_additive_cone (fixed_over_variable_is_closed_cone Z).1 (horth v)
            (hu v k hk') (hz k v hk'.le) (fun g _ ↦ digit_smul_zero g) (hy v hv)
          simp only [box_zero_left, box_zero_right] at hbox
          rw [show z (k+1) v = _ from DigitCombination.finset_box_range_succ_last (hK v) (fun i hi ↦ hu v i (hi.trans_le hk)),
            cone_box_comm (z k v), ← hbox]
        _ = _ :=
          let hle : restrictToDigitInterval p (c v k) ≤ restrictToDigitInterval p (a v k) := fun μ ↦ Set.indicator_le_indicator' (hca v k μ)
          let hadd := D.add (hd v) (wc v k) (projective_pair_uniform_and_equivalent he v).1.joint_uniform_fst
          congrArg (· ⊞₂ r v) ((congrArg (· ⊞₂ x' v k) (by simpa only [tsub_add_cancel_of_le hle] using hadd)).trans
            (((hK v).box_assoc_on_compatible_points (hm1 v k hk' _ (hd v)) (hm1 v k hk' _ (wc v k))
              (hm2 v k hk')).trans
                (congrArg (_ ⊞₂ ·) (single_digit_box_projective_basis D he (wc v k) v))))
      rw [fiber_congr_on_finset hsplit s, special_fiber_kernel_norm_sq D he (hZ.symm.box_assoc_on_compatible_points hi).2 N _ _
        hd (fun v ↦ wc v k) hr s, ih hk'.le, sum_range_succ,
        add_left_comm, ← add_assoc]
      congr 2
      rw [D.digit_measure_eq_logDigitMeasure (le_trans (by decide) S.seven_le_prime),
        ← integral_indicator (s := openDigitInterval p) measurableSet_Ioo]
      congr 1
      funext μ
      by_cases hμ : μ ∈ openDigitInterval p
      · simp only [RealKernelDigitNorm.digitKernelEnergy, restrictToDigitInterval, Pi.sub_apply, Set.indicator_of_mem hμ, scaledLimitDigitScore]
        have h v := NNReal.coe_sub (hca v k μ hμ)
        simp_rw [h, sub_div, sum_add_distrib, sum_sub_distrib, ← sum_div]
        ring
      · simp [RealKernelDigitNorm.digitKernelEnergy, restrictToDigitInterval, hμ, RealKernelDigitNorm.limit_score_zero_weights]

open CompleteCAT0Space PolynomialFiltrations

theorem one_lt_and_lt_prime_of_digit_mem (hW : HasExplicitDigitIntervalCriteria) {μ : ℝ} (h : μ ∈ openDigitInterval p) : 1 < μ ∧ μ < p :=
  h

theorem set_digit_weight_le_prime_of_criteria (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hUI : U ⊆ openDigitInterval p) (μ : ℝ) : restrictedIdentityWeight U μ ≤ (p : ℝ≥0) :=
  Set.indicator_apply_le' (fun hμ ↦ Real.toNNReal_le_iff_le_coe.2 (by exact_mod_cast (hUI hμ).2.le)) fun _ ↦ zero_le

theorem measurable_set_digit_weight {U : Set ℝ} (hU : MeasurableSet U) : Measurable (restrictedIdentityWeight U) :=
  measurable_real_toNNReal.indicator hU

theorem restrict_supported_digit_weight {γ : ℝ → ℝ≥0} (h : ∀ μ ∉ openDigitInterval p, γ μ = 0) : ShuktaAnalysis.restrictToDigitInterval p γ = γ :=
  Set.indicator_eq_self.2 fun μ hμ ↦ Classical.byContradiction fun h' ↦ hμ (h μ h')

theorem digit_weight_profile_comparison {U : Set ℝ} {μ : ℝ} (h : μ ∉ U) : restrictedIdentityWeight U μ = 0 :=
  Set.indicator_of_notMem h _

theorem digit_weight_pairing_zero_zero : digitWeightPairing p 0 0 = 0 := by
  simp [digitWeightPairing]

theorem sum_cutoff_profile_eq_mul_add {n m : ℕ} (hm : m < n) (A B : ℝ) :
    ∑ i ∈ Finset.range n, (if i < m then A else if i = m then B else 0) = m * A + B := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [Finset.sum_range_succ]
    rcases (Nat.le_of_lt_succ hm).lt_or_eq with h | rfl
    · rw [ih h, if_neg (by omega), if_neg (by omega), add_zero]
    · simp [Finset.sum_ite_of_true]

variable {U : Set ℝ} {m : ℕ} {ε : ℝ≥0}

theorem lower_split_profile_le_upper (hε : ε ≤ 1 - ε) (i : ℕ) (μ : ℝ) : lowerSplitDigitProfile U m ε i μ ≤ upperSplitDigitProfile U m ε i μ := by
  unfold lowerSplitDigitProfile upperSplitDigitProfile
  split_ifs <;> first | exact le_rfl | exact mul_le_mul_left hε _

variable {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ} {N : Finset (OnePoint (ZMod p))}
  {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

/-- The squared norm of a scaled split-profile assembly is its set-weight self-pairing times a coefficient determined by the cutoff and split fraction. -/
theorem split_profile_assembly_norm_sq (hW : HasExplicitDigitIntervalCriteria) (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) (hm : m < n)
    (hε : ε ≤ 1 - ε) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (k : ℝ≥0) (s : OnePoint (ZMod p)) :
    radialNorm (k • projectiveDigitPair S n (upperSplitDigitProfile U m ε) (lowerSplitDigitProfile U m ε) E₁ E₂ s) ^ 2 =
      (k : ℝ) ^ 2 * ((2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U)) := by
  have h1 : 1 - ε ≤ 1 := tsub_le_self
  have h2 : ε ≤ 1 := hε.trans h1
  have ⟨hu, hl⟩ : IsBoundedDecreasingDigitProfile n (upperSplitDigitProfile U m ε) ∧ IsBoundedDecreasingDigitProfile n (lowerSplitDigitProfile U m ε) := by
    constructor <;> refine ⟨fun i ↦ ?_, ⟨p, fun i μ ↦ ?_⟩, fun i μ ↦ ?_, fun i hi ↦ ?_⟩ <;>
      simp only [upperSplitDigitProfile, lowerSplitDigitProfile] <;> split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first | omega | exact measurable_set_digit_weight hU | exact (measurable_set_digit_weight hU).const_smul _ |
        exact set_digit_weight_le_prime_of_criteria hW hUI μ | exact (mul_le_of_le_one_left zero_le ‹_›).trans (set_digit_weight_le_prime_of_criteria hW hUI μ) |
        exact mul_le_of_le_one_left zero_le ‹_› | fun_prop | simp
  have H (t : ℝ≥0) i : digitWeightPairing p (restrictToDigitInterval p (if i < m then restrictedIdentityWeight U else if i = m then t • restrictedIdentityWeight U else 0))
      (restrictToDigitInterval p (if i < m then restrictedIdentityWeight U else if i = m then t • restrictedIdentityWeight U else 0)) =
      (if i < m then 1 else if i = m then (t : ℝ) ^ 2 else 0) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := by
    rw [restrict_supported_digit_weight fun μ hμ ↦ ?_]
    · split_ifs
      · ring
      · simp only [digitWeightPairing, ← integral_const_mul, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
        congr 1 with μ; ring
      · simp [digit_weight_pairing_zero_zero]
    · split_ifs <;> simp [digit_weight_profile_comparison fun h ↦ hμ (hUI h)]
  rw [radial_norm_smul, mul_pow, ← cone_pairing_self, pairing_projective_digit_pair_same S hu hu hl hl (fun i μ _ ↦ lower_split_profile_le_upper hε i μ)
    (fun i μ _ ↦ lower_split_profile_le_upper hε i μ) hE s]
  simp_rw [limitTowerPairing, upperSplitDigitProfile, lowerSplitDigitProfile, H]
  rw [← Finset.sum_mul, ← Finset.sum_mul, sum_cutoff_profile_eq_mul_add hm, sum_cutoff_profile_eq_mul_add hm]
  ring

/-- The squared norm of the real kernel for successive cutoff profiles has an explicit bound in the cutoff, node count, and set-weight self-pairing. -/
theorem step_real_kernel_norm_sq_upper (hW : HasExplicitDigitIntervalCriteria) (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (s : OnePoint (ZMod p)) :
    radialNorm (realPlaceFourierKernel p N (fun v => projectiveDigitPair S n (buildLocalModel (m + 1) (restrictedIdentityWeight U)) (buildLocalModel m (restrictedIdentityWeight U)) E₁ E₂ v) s) ^ 2 ≤
      (m * (2 * (N.card : ℝ) ^ 2) + ((N.card : ℝ) ^ 2 + ((N.card : ℝ) - 2) ^ 2) / 2) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := by
  have hb j (hj : j ≤ n) : IsBoundedDecreasingDigitProfile n (buildLocalModel j (restrictedIdentityWeight U)) := by
    refine ⟨fun m ↦ ?_, ⟨p, fun m μ ↦ ?_⟩, fun m μ ↦ ?_, fun m hm ↦ ?_⟩ <;> unfold buildLocalModel <;> split_ifs <;>
      first | omega | exact measurable_set_digit_weight hU | exact set_digit_weight_le_prime_of_criteria hW hUI μ | fun_prop | simp
  have key := real_kernel_norm_sq_le_profile_energy S (N := N) (fun _ ↦ hb _ hm) (fun _ ↦ hb _ hm.le)
    (fun _ i μ _ ↦ by unfold buildLocalModel; split_ifs <;> first | omega | simp)
    hE (DigitProbability.indep_const_of_local hE.1) (y := fun _ ↦ 0) (fun _ _ g _ ↦ digit_smul_zero g) s
  simp only [box_zero_right, ProjectiveDigit.fiber_zero_family, radial_norm_zero, zero_pow two_ne_zero, add_zero] at key
  refine key.trans_eq ?_
  rw [← sum_cutoff_profile_eq_mul_add hm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [digitWeightPairing, ← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := openDigitInterval p) (μ := logDigitMeasure p)
    fun μ hμ ↦ by rw [digit_weight_profile_comparison fun h ↦ hμ (hUI h)]; simp]
  refine setIntegral_congr_fun measurableSet_Ioo fun μ hμ ↦ ?_
  simp only [Finset.sum_const, nsmul_eq_mul, scaledLimitDigitScore, buildLocalModel, Pi.sub_apply]
  by_cases hU : μ ∈ U
  · have hg : restrictedIdentityWeight U μ = μ.toNNReal := Set.indicator_of_mem hU _
    rcases lt_trichotomy i m with h | rfl | h
    · simp [h, Nat.lt_succ_of_lt h, RealKernelDigitNorm.limit_score_zero_weights]
      ring
    · have hds := (uniform_limit_lower_and_map (N := N) (ω := 1) (by push_cast; linarith [show (3 : ℝ) ≤ N.card by exact_mod_cast hk]) le_rfl).1
      simp only [uniformLimitScore] at hds
      simp [hg, div_self (Real.toNNReal_pos.mpr (one_pos.trans hμ.1)).ne', hds, Real.coe_toNNReal _ (one_pos.trans hμ.1).le]
      ring
    · simp [Nat.not_lt.2 h, Nat.not_lt.2 (Nat.le_of_lt h), ne_of_gt h, RealKernelDigitNorm.limit_score_zero_weights]
  · split_ifs <;> simp [digit_weight_profile_comparison hU, RealKernelDigitNorm.limit_score_zero_weights]

variable {n : ℕ} {N : Finset (OnePoint (ZMod p))} {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}

namespace ScaledDiagonalScores
open Finset

theorem digit_parameter_pos_of_mem {μ : ℝ} (h : μ ∈ openDigitInterval p) : 0 < μ :=
  one_pos.trans h.1

theorem abs_reflected_weight_sub_le (x y μ : ℝ) : |(2 * min x μ - x) - (2 * min y μ - y)| ≤ |x - y| := by
  rw [abs_le]
  cases le_total x μ <;> cases le_total y μ <;> simp only [min_eq_left, min_eq_right, *] <;> constructor <;>
    linarith [le_abs_self (x - y), neg_abs_le (x - y)]

/-- The change in scaled diagonal score between two profiles and digit indices is bounded by the sum of absolute coordinate changes. -/
theorem abs_diagonal_score_sub_le_sum_abs (d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m m' : ℕ) (μ : ℝ) :
    |(scaledDiagonalScore N d m μ : ℝ) - scaledDiagonalScore N d' m' μ| ≤ ∑ v ∈ N, |(d v m μ : ℝ) - d' v m' μ| := by
  simp only [scaledDiagonalScore, Real.coe_toNNReal']
  exact (abs_max_sub_max_le_abs _ _ _).trans (by
    rw [sub_sub_sub_cancel_right, ← sum_sub_distrib]; exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ ↦ abs_reflected_weight_sub_le _ _ _))

/-- The drop in total profile mass between adjacent digits bounds the absolute change in their scaled diagonal scores. -/
theorem profile_mass_drop_ge_score_change (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v)) (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v)) (m : ℕ) (μ : ℝ) :
    (∑ v ∈ N, ((a v (m + 1) μ : ℝ) + c v (m + 1) μ)) +
        |(scaledDiagonalScore N (a - c) (m + 1) μ : ℝ) - scaledDiagonalScore N (a - c) m μ| ≤ ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) := by
  have hs := sum_le_sum fun v (_ : v ∈ N) ↦ show |((a - c) v (m + 1) μ : ℝ) - (a - c) v m μ| ≤
      (a v m μ : ℝ) + c v m μ - (a v (m + 1) μ + c v (m + 1) μ) by
    have := NNReal.coe_le_coe.2 ((ha v).2.2.1 m μ)
    have := NNReal.coe_le_coe.2 ((hc v).2.2.1 m μ)
    simp only [Pi.sub_apply, NNReal.coe_sub_def]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [sum_sub_distrib] at hs
  linarith [abs_diagonal_score_sub_le_sum_abs (N := N) (a - c) (a - c) (m + 1) m μ]

theorem diagonal_score_and_profiles_zero_of_ge (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v)) (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v)) {m : ℕ} (hm : n ≤ m)
    {μ : ℝ} (hμ : μ ∈ openDigitInterval p) : scaledDiagonalScore N (a - c) m μ = 0 ∧ ∀ v, a v m μ = 0 ∧ c v m μ = 0 := by
  have hz v : a v m μ = 0 ∧ c v m μ = 0 := ⟨congrFun ((ha v).2.2.2 m hm) μ, congrFun ((hc v).2.2.2 m hm) μ⟩
  have h0 := (digit_parameter_pos_of_mem hμ).le
  exact ⟨by simp [scaledDiagonalScore, hz, min_eq_left h0, h0], hz⟩

/-- Under the uniform gap condition, the scaled diagonal and limit scores agree and admit the same explicit formula. -/
theorem uniform_scaled_scores_eq_of_gap {a₀ c₀ : ℕ → ℝ → ℝ≥0} (hk : 3 ≤ N.card) (m : ℕ) {μ : ℝ} (h0 : 0 < μ)
    (hcle : c₀ m μ ≤ a₀ m μ)
    (hd : a₀ m μ = c₀ m μ ∨ (2 * μ / N.card ≤ (a₀ m μ : ℝ) - c₀ m μ ∧ (a₀ m μ : ℝ) - c₀ m μ ≤ μ)) :
    (scaledDiagonalScore N ((fun _ ↦ a₀) - fun _ ↦ c₀) m μ : ℝ) =
        (if a₀ m μ = c₀ m μ then 0 else N.card * ((a₀ m μ : ℝ) - c₀ m μ) - 2 * μ) ∧
      (scaledLimitDigitScore N ((fun _ ↦ a₀) - fun _ ↦ c₀) m μ : ℝ) =
        (if a₀ m μ = c₀ m μ then 0 else N.card * ((a₀ m μ : ℝ) - c₀ m μ) - 2 * μ) := by
  have hc := NNReal.coe_sub hcle
  have hω : (((a₀ m μ - c₀ m μ) / μ.toNNReal : ℝ≥0) : ℝ) = (a₀ m μ - c₀ m μ) / μ := by
    rw [NNReal.coe_div, Real.coe_toNNReal _ h0.le, hc]
  simp only [scaledDiagonalScore, scaledLimitDigitScore, Real.coe_toNNReal', max_eq_left h0.le, Pi.sub_apply, hc, sum_const,
    nsmul_eq_mul, NNReal.coe_mul]
  split_ifs with he
  · simp [he, min_eq_left h0.le, RealKernelDigitNorm.limit_score_zero_weights, h0.le]
  obtain ⟨h1, h2⟩ := hd.resolve_left he
  rw [div_le_iff₀ (by norm_cast; omega)] at h1
  refine ⟨by rw [min_eq_left h2, max_eq_left (by linarith)]; ring, ?_⟩
  rw [show limitScore N _ = uniformLimitScore N ((a₀ m μ - c₀ m μ) / μ.toNNReal) from rfl,
    UniformWeightBounds.uniform_limit_score_lower_branch N _ (by rw [hω, ← mul_div_assoc, le_div_iff₀ h0]; linarith)
      (by rw [← NNReal.coe_le_coe, hω, NNReal.coe_one, div_le_one h0]; exact h2), hω]
  field_simp

/-- The scaled diagonal score at a positive digit parameter is that parameter times the positive part of the normalized diagonal limit score. -/
theorem scaled_diagonal_eq_pos_part_score (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (scaledDiagonalScore N d m μ : ℝ) = μ * max (ShuktaAnalysis.ProjectiveNodeScores.diagonalLimitScore N fun v ↦ d v m μ / μ.toNNReal) 0 := by
  have key (x : ℝ) : μ * (2 * min (x / μ) 1 - x / μ) = 2 * min x μ - x := by
    rw [mul_sub, mul_left_comm, mul_min_of_nonneg _ _ hμ.le, mul_div_cancel₀ _ hμ.ne', mul_one]
  rw [scaledDiagonalScore, Real.coe_toNNReal', mul_max_of_nonneg _ _ hμ.le, mul_zero, ShuktaAnalysis.ProjectiveNodeScores.diagonalLimitScore, mul_sub,
    mul_sum]
  simp only [NNReal.coe_div, Real.coe_toNNReal _ hμ.le, key]
  ring_nf

theorem scaled_diagonal_score_le_weight_sum (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    (scaledDiagonalScore N d m μ : ℝ) ≤ ∑ v ∈ N, (d v m μ : ℝ) := by
  rw [scaledDiagonalScore, Real.coe_toNNReal']
  exact max_le (by linarith [sum_le_sum fun v (_ : v ∈ N) ↦ (by linarith [min_le_left (d v m μ : ℝ) μ] : 2 * min (d v m μ : ℝ) μ - d v m μ ≤ d v m μ)]) (by positivity)

theorem diagonal_gap_score_le_profile_mass (m : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    scaledDiagonalScore N (a - c) m μ ≤ ∑ v ∈ N, (a v m μ + c v m μ) := by
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  exact (scaled_diagonal_score_le_weight_sum _ m hμ).trans (sum_le_sum fun v _ ↦ NNReal.coe_le_coe.2 (tsub_le_self.trans le_self_add))

end ScaledDiagonalScores
namespace FourierProfileStability
open ScaledDiagonalScores Finset

theorem abs_nnreal_tsub_sub_le (x y x' y' : ℝ≥0) :
    |((x' - y' : ℝ≥0) : ℝ) - ((x - y : ℝ≥0) : ℝ)| ≤ |(x' : ℝ) - x| + |(y' : ℝ) - y| := by
  rw [NNReal.coe_sub_def, NNReal.coe_sub_def]
  exact (abs_max_sub_max_le_abs _ _ _).trans (by rw [sub_sub_sub_comm]; exact abs_sub _ _)

theorem abs_sq_sub_sq_le_of_bounds {x x' : ℝ≥0} {e s : ℝ} (he : |(x' : ℝ) - x| ≤ e) (hs : (x' : ℝ) + x ≤ s) :
    |(x' : ℝ) ^ 2 - (x : ℝ) ^ 2| ≤ e * s := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity), mul_comm e]
  exact mul_le_mul hs he (abs_nonneg _) ((by positivity : (0 : ℝ) ≤ x' + x).trans hs)


theorem scaled_limit_score_le_weight_sum (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    (scaledLimitDigitScore N d m μ : ℝ) ≤ ∑ v ∈ N, (d v m μ : ℝ) := by
  unfold scaledLimitDigitScore
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [Real.toNNReal_of_nonpos hμ] <;> positivity
  · have hμ' : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ.le
    have h := NNReal.coe_le_coe.mpr (limit_score_le_sum_weights N fun v ↦ d v m μ / μ.toNNReal)
    simp only [NNReal.coe_sum, NNReal.coe_div, hμ'] at h
    rw [NNReal.coe_mul, hμ']
    exact (mul_le_mul_of_nonneg_left h hμ.le).trans_eq (by rw [mul_sum]; exact sum_congr rfl fun v _ ↦ by field_simp)

/-- The change in scaled limit score is bounded by the sum of absolute coordinate changes. -/
theorem abs_scaled_limit_sub_le_sum_abs (d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    |(scaledLimitDigitScore N d' m μ : ℝ) - scaledLimitDigitScore N d m μ| ≤ ∑ v ∈ N, |(d' v m μ : ℝ) - d v m μ| := by
  unfold scaledLimitDigitScore
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [Real.toNNReal_of_nonpos hμ] <;> positivity
  · have hμ' : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ.le
    rw [NNReal.coe_mul, NNReal.coe_mul, ← mul_sub, abs_mul, hμ', abs_of_pos hμ]
    exact (mul_le_mul_of_nonneg_left (abs_limit_score_sub_le N _ _) hμ.le).trans_eq (by
      rw [mul_sum]; exact sum_congr rfl fun v _ ↦ by rw [NNReal.coe_div, NNReal.coe_div, hμ', ← sub_div, abs_div, abs_of_pos hμ]; field_simp)

theorem coe_upper_fourier_profile_of_mem (m : ℕ) {μ : ℝ} (hμ : μ ∈ openDigitInterval p) :
    (upperFourierDigitProfile N a c m μ : ℝ) = ((∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) + scaledDiagonalScore N (a - c) m μ) / 2 := by
  simp [upperFourierDigitProfile, ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_mem hμ]

theorem coe_lower_fourier_profile_of_mem (m : ℕ) {μ : ℝ} (hμ : μ ∈ openDigitInterval p) :
    (lowerFourierDigitProfile N a c m μ : ℝ) = max ((∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) - scaledDiagonalScore N (a - c) m μ) 0 / 2 := by
  simp [lowerFourierDigitProfile, ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_mem hμ, NNReal.coe_sub_def]

theorem integrable_weighted_tail_of_eventually_le {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ μ ∈ openDigitInterval p, |f μ| ≤ C) :
    IntegrableOn f (openDigitInterval p) (logDigitMeasure p) :=
  IntegrableOn.of_bound (measure_lt_top _ _) hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_Ioo hC)

theorem sum_basis_col_shifts_le_functional (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m μ, ∑ v ∈ N, (a v m μ : ℝ) ≤ B := by
  choose B hB using fun v ↦ (ha v).2.1
  exact ⟨∑ v ∈ N, (B v : ℝ), by positivity, fun m μ ↦ sum_le_sum fun v _ ↦ NNReal.coe_le_coe.mpr (hB v m μ)⟩

theorem sum_profile_tsub_le_sum_upper (m : ℕ) (μ : ℝ) : ∑ v ∈ N, ((a - c) v m μ : ℝ) ≤ ∑ v ∈ N, (a v m μ : ℝ) :=
  sum_le_sum fun v _ ↦ NNReal.coe_le_coe.mpr tsub_le_self

/-- The difference of squared scaled limit and diagonal scores is integrable on the digit interval for bounded decreasing profiles. -/
theorem integrable_on_fourier_score_sq_gap (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v)) (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v)) (m : ℕ) :
    IntegrableOn (fun μ ↦ (scaledLimitDigitScore N (a - c) m μ : ℝ) ^ 2 - (scaledDiagonalScore N (a - c) m μ : ℝ) ^ 2) (openDigitInterval p) (logDigitMeasure p) := by
  obtain ⟨B, -, hB⟩ := sum_basis_col_shifts_le_functional (N := N) ha
  have hd v : Measurable ((a - c) v m) := ((ha v).1 m).sub ((hc v).1 m)
  have := (RealKernelDigitNorm.continuous_limit_score N).measurable
  refine integrable_weighted_tail_of_eventually_le (by unfold scaledLimitDigitScore scaledDiagonalScore; fun_prop) (B ^ 2) fun μ hμ ↦ ?_
  have hs := (scaled_limit_score_le_weight_sum (N := N) (a - c) m μ).trans ((sum_profile_tsub_le_sum_upper m μ).trans (hB m μ))
  have hi := (scaled_diagonal_score_le_weight_sum (N := N) (a - c) m (digit_parameter_pos_of_mem hμ).le).trans ((sum_profile_tsub_le_sum_upper m μ).trans (hB m μ))
  rw [abs_le]
  constructor <;> nlinarith [NNReal.coe_nonneg (scaledLimitDigitScore N (a - c) m μ), NNReal.coe_nonneg (scaledDiagonalScore N (a - c) m μ)]

/-- A pointwise squared difference bound gives a squared profile distance bound by multiplication with the digit count and total logarithmic measure. -/
theorem profile_dist_sq_le_of_pointwise_bound {X X' : ℕ → ℝ → ℝ≥0} {k δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h : ∀ m, ∀ μ ∈ openDigitInterval p, |(X' m μ : ℝ) - X m μ| ≤ k * (2 * δ)) :
    submoduleDimensionGap p n X' X ≤ n * (4 * k ^ 2 * δ * (logDigitMeasure p).real Set.univ) := by
  unfold submoduleDimensionGap
  refine (sum_le_sum fun m _ ↦ ?_).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul])
  unfold digitWeightDistSq
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (.of_forall fun μ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hμ : μ ∈ openDigitInterval p
  · have h2 : |(X' m μ : ℝ) - X m μ| ^ 2 ≤ (k * (2 * δ)) ^ 2 := by gcongr; exact h m μ hμ
    simp [ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_mem hμ]
    nlinarith [sq_abs ((X' m μ : ℝ) - X m μ), mul_nonneg (mul_nonneg (sq_nonneg k) hδ.le) (sub_nonneg.mpr hδ1)]
  · simp [ShuktaAnalysis.restrictToDigitInterval, Set.indicator_of_notMem hμ] <;> positivity

theorem restricted_self_pairing_eq_integral_sq (f : ℝ → ℝ≥0) : digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p f) (ShuktaAnalysis.restrictToDigitInterval p f) = ∫ μ in openDigitInterval p, (f μ : ℝ) ^ 2 ∂logDigitMeasure p := by
  unfold digitWeightPairing ShuktaAnalysis.restrictToDigitInterval
  rw [← integral_indicator (s := openDigitInterval p) measurableSet_Ioo]
  congr 1 with μ
  by_cases h : μ ∈ openDigitInterval p <;> simp [h, pow_two]

end FourierProfileStability
open ScaledDiagonalScores FourierProfileStability NNReal Set IntervalProfileBounds Finset

/-- Gives zero where the profiles agree and the digit parameter divided by the node count where they differ. -/
def uniformDigitTransfer (k : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun m μ => if a m μ = c m μ then 0 else μ.toNNReal / k

private theorem fourier_profiles_bounded (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v))
    (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v)) :
    IsBoundedDecreasingDigitProfile n (upperFourierDigitProfile N a c) ∧
    IsBoundedDecreasingDigitProfile n (lowerFourierDigitProfile N a c) := by
  choose hMeas hBounds _ using fun v ↦ bounded_decreasing_digit_profile_add (ha v) $ hc v
  choose B hb using hBounds
  have hm (m : ℕ) : Measurable fun μ ↦ scaledDiagonalScore N (a - c) m μ := by
    have hd v : Measurable ((a - c) v m) := ((ha v).1 m).sub ((hc v).1 m)
    unfold scaledDiagonalScore; fun_prop
  unfold upperFourierDigitProfile lowerFourierDigitProfile restrictToDigitInterval
  constructor <;>
    refine' ⟨fun _ ↦ .indicator (by fun_prop) measurableSet_Ioo,
      ⟨N.sum B, fun m ↦ indicator_le fun x h ↦ le_trans _ $ sum_le_sum fun v _ ↦ hb v m x⟩,
      by
        intro m x
        apply indicator_le_indicator
        simp [← coe_le_coe, coe_sub_def]
        grind [!profile_mass_drop_ge_score_change ha hc m x],
      by simp +contextual [funext_iff, indicator_apply_eq_zero,
        diagonal_score_and_profiles_zero_of_ge (N := N) ha hc]⟩
  · grw [diagonal_gap_score_le_profile_mass, add_self_div_two]
    grind [openDigitInterval]
  · grw [tsub_le_self]
    simp

/-- Interleaved bounded decreasing input profiles give a bounded decreasing upper Fourier profile. -/
theorem upper_fourier_profile_bounded_decreasing (hW : HasExplicitDigitIntervalCriteria) (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v)) (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v))
    (hac : ∀ v i, ∀ μ ∈ openDigitInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) : IsBoundedDecreasingDigitProfile n (upperFourierDigitProfile N a c) :=
  (fourier_profiles_bounded ha hc).1

/-- Interleaved bounded decreasing input profiles give a bounded decreasing lower Fourier profile. -/
theorem lower_fourier_profile_bounded_decreasing (hW : HasExplicitDigitIntervalCriteria) (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v)) (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v))
    (hac : ∀ v i, ∀ μ ∈ openDigitInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) : IsBoundedDecreasingDigitProfile n (lowerFourierDigitProfile N a c) :=
  (fourier_profiles_bounded ha hc).2

/-- Interleaving of the input profile pairs implies interleaving of the resulting upper and lower Fourier profiles on the digit interval. -/
theorem fourier_profiles_interleave (hW : HasExplicitDigitIntervalCriteria) (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v)) (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v))
    (hac : ∀ v i, ∀ μ ∈ openDigitInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∀ m, ∀ μ ∈ openDigitInterval p, lowerFourierDigitProfile N a c m μ ≤ upperFourierDigitProfile N a c m μ ∧ upperFourierDigitProfile N a c (m + 1) μ ≤ lowerFourierDigitProfile N a c m μ := by
  intros
  unfold upperFourierDigitProfile lowerFourierDigitProfile restrictToDigitInterval
  constructor <;> gcongr 2
  · exact le_trans tsub_le_self le_self_add
  apply le_tsub_of_add_le_right
  simp [← coe_le_coe]
  grw [scaled_diagonal_score_le_weight_sum, scaled_diagonal_score_le_weight_sum]
  simp [← sum_add_distrib]
  gcongr 1
  simp [coe_sub_def]
  all_goals grind [=_ coe_le_coe, openDigitInterval]

/-- The sum of the two Fourier profiles equals the total mass of the input profiles at every digit parameter in the interval. -/
theorem fourier_profiles_add_eq_input_mass (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v)) (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v))
    (hac : ∀ v i, ∀ μ ∈ openDigitInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∀ m, ∀ μ ∈ openDigitInterval p, upperFourierDigitProfile N a c m μ + lowerFourierDigitProfile N a c m μ = ∑ v ∈ N, (a v m μ + c v m μ) := by
  intros
  simp [upperFourierDigitProfile, lowerFourierDigitProfile, restrictToDigitInterval, *,
    ← add_div, add_add_tsub_cancel, diagonal_gap_score_le_profile_mass _ $ le_of_lt $ digit_parameter_pos_of_mem ‹_›]

theorem fourier_profiles_sub_eq_diagonal_score (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v)) (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v))
    (hac : ∀ v i, ∀ μ ∈ openDigitInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∀ m, ∀ μ ∈ openDigitInterval p, upperFourierDigitProfile N a c m μ - lowerFourierDigitProfile N a c m μ = scaledDiagonalScore N (a - c) m μ := by
  intros
  simp [upperFourierDigitProfile, lowerFourierDigitProfile, restrictToDigitInterval, *,
    ← tsub_div, add_tsub_tsub_cancel, diagonal_gap_score_le_profile_mass _ $ le_of_lt $ digit_parameter_pos_of_mem ‹_›]

theorem scaled_diagonal_score_le_scaled_limit (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : μ ∈ openDigitInterval p) :
    scaledDiagonalScore N d m μ ≤ scaledLimitDigitScore N d m μ := by
  simp [← coe_le_coe, scaled_diagonal_eq_pos_part_score, scaledLimitDigitScore, digit_parameter_pos_of_mem hμ]
  gcongr
  · simp
  apply ProjectiveNodeScores.positive_diagonal_score_le_limit_score

theorem abs_scaled_diagonal_sub_le_sum_abs (d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    |(scaledDiagonalScore N d m μ : ℝ) - scaledDiagonalScore N d' m μ| ≤ ∑ v ∈ N, |(d v m μ : ℝ) - d' v m μ| :=
  abs_diagonal_score_sub_le_sum_abs ..

theorem exists_fourier_profile_stability_bound (hW : HasExplicitDigitIntervalCriteria) (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v)) (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v))
    (hac : ∀ v i, ∀ μ ∈ openDigitInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0, (∀ v, IsBoundedDecreasingDigitProfile n (a' v)) →
      (∀ v, IsBoundedDecreasingDigitProfile n (c' v)) → (∀ v i, ∀ μ ∈ openDigitInterval p, c' v i μ ≤ a' v i μ ∧ a' v (i + 1) μ ≤ c' v i μ) →
      (∀ v m, ∀ μ ∈ openDigitInterval p, |(a v m μ : ℝ) - a' v m μ| ≤ δ ∧ |(c v m μ : ℝ) - c' v m μ| ≤ δ) →
      |fourierProfileEnergyGap p n N a' c' - fourierProfileEnergyGap p n N a c| ≤ K * δ ∧
        submoduleDimensionGap p n (upperFourierDigitProfile N a' c') (upperFourierDigitProfile N a c) ≤ K * δ ∧ submoduleDimensionGap p n (lowerFourierDigitProfile N a' c') (lowerFourierDigitProfile N a c) ≤ K * δ :=
  by
  obtain ⟨B, hB0, hBs⟩ := sum_basis_col_shifts_le_functional (N := N) ha
  refine ⟨2 * n * #N * (2 * B + #N) * ((logDigitMeasure p).restrict (openDigitInterval p)).real univ +
    4 * n * (#N : ℝ) ^ 2 * (logDigitMeasure p).real univ, fun δ hδ hδ1 a' c' ha' hc' _ h ↦ ?_⟩
  have hK1 : 0 ≤ 2 * n * #N * (2 * B + #N) * ((logDigitMeasure p).restrict (openDigitInterval p)).real univ * δ := by positivity
  have hK2 : 0 ≤ 4 * n * (#N : ℝ) ^ 2 * (logDigitMeasure p).real univ * δ := by positivity
  have hD m μ (hμ : μ ∈ openDigitInterval p) : ∑ v ∈ N, |((a' - c') v m μ : ℝ) - (a - c) v m μ| ≤ #N * (2 * δ) :=
    (sum_le_card_nsmul _ _ _ fun v _ ↦ by
      obtain ⟨h1, h2⟩ := h v m μ hμ
      refine (abs_nnreal_tsub_sub_le _ _ _ _).trans ?_
      rw [abs_sub_comm] at h1 h2
      linarith).trans_eq (nsmul_eq_mul _ _)
  have hSd m μ (hμ : μ ∈ openDigitInterval p) : |∑ v ∈ N, ((a' v m μ : ℝ) + c' v m μ) - ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)| ≤ #N * (2 * δ) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun v _ ↦ ?_).trans_eq (nsmul_eq_mul _ _))
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := And.imp abs_le.1 abs_le.1 (h v m μ hμ)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hG m μ (hμ : μ ∈ openDigitInterval p) : ∑ v ∈ N, ((a' - c') v m μ : ℝ) ≤ B + #N :=
    (sum_profile_tsub_le_sum_upper m μ).trans ((sum_le_sum fun v _ ↦ show (a' v m μ : ℝ) ≤ a v m μ + 1 by
      linarith [(abs_le.1 (h v m μ hμ).1).1]).trans (by rw [sum_add_distrib]; simpa using hBs m μ))
  have hX m μ (hμ : μ ∈ openDigitInterval p) : |(upperFourierDigitProfile N a' c' m μ : ℝ) - upperFourierDigitProfile N a c m μ| ≤ #N * (2 * δ) ∧
      |(lowerFourierDigitProfile N a' c' m μ : ℝ) - lowerFourierDigitProfile N a c m μ| ≤ #N * (2 * δ) := by
    obtain ⟨h1, h2⟩ := abs_le.1 (hSd m μ hμ)
    obtain ⟨h3, h4⟩ := abs_le.1 ((abs_scaled_diagonal_sub_le_sum_abs _ _ m μ).trans (hD m μ hμ))
    simp only [coe_upper_fourier_profile_of_mem m hμ, coe_lower_fourier_profile_of_mem m hμ]
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    rw [← _root_.sub_div, abs_div, abs_two, div_le_iff₀ two_pos]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_le.2 ⟨by linarith, by linarith⟩)
  refine ⟨?_, (profile_dist_sq_le_of_pointwise_bound hδ hδ1 fun m μ hμ ↦ (hX m μ hμ).1).trans (by linarith),
    (profile_dist_sq_le_of_pointwise_bound hδ hδ1 fun m μ hμ ↦ (hX m μ hμ).2).trans (by linarith)⟩
  rw [fourierProfileEnergyGap, fourierProfileEnergyGap, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos one_half_pos]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ (2 * (#N * (2 * δ) * (2 * B + #N)) *
    ((logDigitMeasure p).restrict (openDigitInterval p)).real univ) fun m _ ↦ by
      rw [← integral_sub (integrable_on_fourier_score_sq_gap ha' hc' m) (integrable_on_fourier_score_sq_gap ha hc m), ← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le_const (ae_restrict_of_forall_mem measurableSet_Ioo fun μ hμ ↦ by
        have h0 := (digit_parameter_pos_of_mem hμ).le
        have hw := (sum_profile_tsub_le_sum_upper (a := a) (c := c) (N := N) m μ).trans (hBs m μ)
        rw [Real.norm_eq_abs, sub_sub_sub_comm]
        refine (abs_sub _ _).trans ?_
        linarith [abs_sq_sub_sq_le_of_bounds ((abs_scaled_limit_sub_le_sum_abs _ _ m μ).trans (hD m μ hμ))
          (add_le_add ((scaled_limit_score_le_weight_sum _ m μ).trans (hG m μ hμ)) ((scaled_limit_score_le_weight_sum _ m μ).trans hw)),
          abs_sq_sub_sq_le_of_bounds ((abs_scaled_diagonal_sub_le_sum_abs _ _ m μ).trans (hD m μ hμ))
          (add_le_add ((scaled_diagonal_score_le_weight_sum _ m h0).trans (hG m μ hμ)) ((scaled_diagonal_score_le_weight_sum _ m h0).trans hw))])))
    one_half_pos.le).trans ?_
  rw [card_range, nsmul_eq_mul]
  linarith

theorem fourier_profile_energy_split (hW : HasExplicitDigitIntervalCriteria) (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v)) (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v))
    (hac : ∀ v i, ∀ μ ∈ openDigitInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    limitTowerPairing p n (upperFourierDigitProfile N a c) (upperFourierDigitProfile N a c) + limitTowerPairing p n (lowerFourierDigitProfile N a c) (lowerFourierDigitProfile N a c) + fourierProfileEnergyGap p n N a c =
      ∑ m ∈ Finset.range n, ∫ μ in openDigitInterval p, ((1 / 2) * (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) ^ 2 +
        (1 / 2) * (scaledLimitDigitScore N (a - c) m μ : ℝ) ^ 2) ∂logDigitMeasure p :=
  by
  obtain ⟨hU, hL⟩ := fourier_profiles_bounded (N := N) ha hc
  have hI {X : ℕ → ℝ → ℝ≥0} (hX : IsBoundedDecreasingDigitProfile n X) m :
      IntegrableOn (fun μ ↦ (X m μ : ℝ) ^ 2) (openDigitInterval p) (logDigitMeasure p) := by
    obtain ⟨B, hB⟩ := hX.2.1
    exact integrable_weighted_tail_of_eventually_le ((hX.1 m).coe_nnreal_real.pow_const 2) (B ^ 2) fun μ _ ↦ by
      rw [abs_of_nonneg (by positivity)]
      gcongr
      exact_mod_cast hB m μ
  simp only [limitTowerPairing, fourierProfileEnergyGap, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [restricted_self_pairing_eq_integral_sq, restricted_self_pairing_eq_integral_sq, ← integral_const_mul, ← integral_add (hI hU m) (hI hL m),
    ← integral_add ?_ ((integrable_on_fourier_score_sq_gap ha hc m).const_mul _)]
  · refine setIntegral_congr_fun measurableSet_Ioo fun μ hμ ↦ ?_
    have := NNReal.coe_le_coe.2 (diagonal_gap_score_le_profile_mass (N := N) (a := a) (c := c) m (digit_parameter_pos_of_mem hμ).le)
    push_cast at this
    rw [coe_upper_fourier_profile_of_mem m hμ, coe_lower_fourier_profile_of_mem m hμ, max_eq_left (by linarith)]
    ring
  exact (hI hU m).add (hI hL m)

/-- The uniform gap condition makes the Fourier energy gap vanish and identifies both output profiles by an explicit transfer of digit weight. -/
theorem uniform_fourier_profiles_eq_transfers (hW : HasExplicitDigitIntervalCriteria) {a₀ c₀ : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a₀) (hc : IsBoundedDecreasingDigitProfile n c₀)
    (hac : ∀ i, ∀ μ ∈ openDigitInterval p, c₀ i μ ≤ a₀ i μ ∧ a₀ (i + 1) μ ≤ c₀ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ openDigitInterval p, a₀ m μ = c₀ m μ ∨ (2 * μ / N.card ≤ (a₀ m μ : ℝ) - c₀ m μ ∧ (a₀ m μ : ℝ) - c₀ m μ ≤ μ)) :
    fourierProfileEnergyGap p n N (fun _ => a₀) (fun _ => c₀) = 0 ∧
      ∀ m, ∀ μ ∈ openDigitInterval p, upperFourierDigitProfile N (fun _ => a₀) (fun _ => c₀) m μ = N.card * (a₀ m μ - uniformDigitTransfer N.card a₀ c₀ m μ) ∧
        lowerFourierDigitProfile N (fun _ => a₀) (fun _ => c₀) m μ = N.card * (c₀ m μ + uniformDigitTransfer N.card a₀ c₀ m μ) := by
  have scores m x h := uniform_scaled_scores_eq_of_gap hk m (digit_parameter_pos_of_mem h)
    (hac m x h).1 $ hd m x h
  refine' ⟨mul_eq_zero_of_right _ $ sum_eq_zero fun _ _ ↦
    setIntegral_eq_zero_of_forall_eq_zero $ by simp +contextual [scores], _⟩
  intros
  simp [upperFourierDigitProfile, lowerFourierDigitProfile, restrictToDigitInterval, *, mul_tsub]
  -- Move the subtractions across the equalities before coercing to ℝ.
  refine' ⟨.symm $ tsub_eq_of_eq_add _, div_eq_of_eq_mul two_ne_zero $ tsub_eq_of_eq_add _⟩
  all_goals
    ext
    simp [*, uniformDigitTransfer, apply_ite]
    grind [openDigitInterval, Nat.cast_eq_zero]

/-- Transferring the uniform digit weight from the upper profile to the lower preserves bounded decrease and interleaving under the gap condition. -/
theorem shifted_uniform_profiles_interleave (hW : HasExplicitDigitIntervalCriteria) {a₀ c₀ : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a₀) (hc : IsBoundedDecreasingDigitProfile n c₀)
    (hac : ∀ i, ∀ μ ∈ openDigitInterval p, c₀ i μ ≤ a₀ i μ ∧ a₀ (i + 1) μ ≤ c₀ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ openDigitInterval p, a₀ m μ = c₀ m μ ∨ (2 * μ / N.card ≤ (a₀ m μ : ℝ) - c₀ m μ ∧ (a₀ m μ : ℝ) - c₀ m μ ≤ μ)) :
    IsBoundedDecreasingDigitProfile n (fun m => ShuktaAnalysis.restrictToDigitInterval p (a₀ m - uniformDigitTransfer N.card a₀ c₀ m)) ∧
      IsBoundedDecreasingDigitProfile n (fun m => ShuktaAnalysis.restrictToDigitInterval p (c₀ m + uniformDigitTransfer N.card a₀ c₀ m)) ∧
      ∀ m, ∀ μ ∈ openDigitInterval p, ShuktaAnalysis.restrictToDigitInterval p (c₀ m + uniformDigitTransfer N.card a₀ c₀ m) μ ≤ ShuktaAnalysis.restrictToDigitInterval p (a₀ m - uniformDigitTransfer N.card a₀ c₀ m) μ ∧
        ShuktaAnalysis.restrictToDigitInterval p (a₀ (m + 1) - uniformDigitTransfer N.card a₀ c₀ (m + 1)) μ ≤ ShuktaAnalysis.restrictToDigitInterval p (c₀ m + uniformDigitTransfer N.card a₀ c₀ m) μ := by
  have := uniform_fourier_profiles_eq_transfers hW ha hc hac hk hd
  have cardPos : (0 : NNReal) < #N := by positivity
  have divide {f} h := @bounded_profile_comp_monotone n f h _
    (monotone_div_right_of_nonneg cardPos.le) (zero_div _) $ by fun_prop
  have ⟨upper, lower⟩ := fourier_profiles_bounded (N := N) (fun _ ↦ ha) fun _ ↦ hc
  refine' ⟨_, _, by
    simpa +contextual [this, restrictToDigitInterval, mul_le_mul_iff_of_pos_left cardPos] using
      fourier_profiles_interleave (N := N) hW (fun _ ↦ ha) (fun _ ↦ hc) fun _ ↦ hac⟩
  convert divide upper
  swap
  convert divide lower
  all_goals
    unfold restrictToDigitInterval indicator
    split <;> simp_all [ne_of_gt cardPos, upperFourierDigitProfile, lowerFourierDigitProfile, restrictToDigitInterval]

namespace FiniteGradedFamilyFiltration

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} {a c a' c' : ℕ → ℝ → ℝ≥0}

/-- Evaluates the two coordinates of the input pair in the basis attached to a projective point. -/
def projectiveCoordinatePair (E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : DigitSampleSpace → Fin 2 → ZMod (p ^ n) :=
  fun ω α ↦ ![projectiveLinearDigit E₁ E₂ s, projectiveComplementDigit E₁ E₂ s] α ω

theorem projective_coordinate_pair_uniform (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (s : OnePoint (ZMod p)) : IsLocallyUniform (projectiveCoordinatePair E₁ E₂ s) :=
  uniform_pair_of_uniform_frame.2 (projective_pair_uniform_and_equivalent hE s).1

theorem projective_assembly_eq_family_assembly (a c : ℕ → ℝ → ℝ≥0) (s : OnePoint (ZMod p)) :
    projectiveDigitPair S n a c E₁ E₂ s = assembleDigitBox S n ![a, c] (projectiveCoordinatePair E₁ E₂ s) := by
  rw [assembleDigitBox, FiniteDigitModels.finset_box_fold_split_two]
  rfl

theorem bounded_decreasing_profile_pair_eval (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) : ∀ α, IsBoundedDecreasingDigitProfile n (![a, c] α) :=
  Fin.forall_fin_two.2 ⟨ha, hc⟩

/-- Projective profile assembly has the replication bound and is fixed by the stabilizer of its joint uniform input pair. -/
theorem projective_assembly_replication_fixed (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (s : OnePoint (ZMod p)) :
    IsNonpositiveOnFixedPoints (projectiveDigitPair S n a c E₁ E₂ s) ∧ IsFixedOverVariable (commonRefinement E₁ E₂) (projectiveDigitPair S n a c E₁ E₂ s) := by
  rw [projective_assembly_eq_family_assembly]
  exact ⟨(digit_box_replication_family S (bounded_decreasing_profile_pair_eval ha hc)).replication_bound _ (projective_coordinate_pair_uniform hE s),
    (digit_box_stabilizer_fixed S (bounded_decreasing_profile_pair_eval ha hc) (projective_coordinate_pair_uniform hE s)).mono fun ω ω' h ↦ by
      have := (projective_pair_uniform_and_equivalent (p := p) hE s).2.1 ω ω' h
      simp_all [commonRefinement, projectiveCoordinatePair, funext_iff, Fin.forall_fin_two]⟩

omit [W.IsDense] in
theorem filtration_self_pairing_eq_norm_sq (x : W.M.F) : conePairing x x = radialNorm x ^ 2 := by
  simp [conePairing]

/-- At a fixed point and uniform input pair, the squared distance between two projective assemblies is the sum of the squared distances between their profiles. -/
theorem projective_assembly_dist_sq (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (ha' : IsBoundedDecreasingDigitProfile n a') (hc' : IsBoundedDecreasingDigitProfile n c')
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (s : OnePoint (ZMod p)) :
    dist (projectiveDigitPair S n a c E₁ E₂ s) (projectiveDigitPair S n a' c' E₁ E₂ s) ^ 2 = submoduleDimensionGap p n a a' + submoduleDimensionGap p n c c' := by
  rw [projective_assembly_eq_family_assembly, projective_assembly_eq_family_assembly,
    dist_sq_digit_box_eq_sum S (bounded_decreasing_profile_pair_eval ha hc) (bounded_decreasing_profile_pair_eval ha' hc') (projective_coordinate_pair_uniform hE s), Fin.sum_univ_two]
  rfl

/-- The squared norm of a projective assembly is the sum of the self-valuations of its two profiles. -/
theorem projective_assembly_norm_sq (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (s : OnePoint (ZMod p)) :
    radialNorm (projectiveDigitPair S n a c E₁ E₂ s) ^ 2 = limitTowerPairing p n a a + limitTowerPairing p n c c := by
  rw [← filtration_self_pairing_eq_norm_sq, projective_assembly_eq_family_assembly, pairing_digit_box_eq_sum S (bounded_decreasing_profile_pair_eval ha hc) (bounded_decreasing_profile_pair_eval ha hc) (projective_coordinate_pair_uniform hE s),
    Fin.sum_univ_two]
  rfl

theorem projective_assembly_smul_profiles (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (t : ℝ≥0) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (s : OnePoint (ZMod p)) : projectiveDigitPair S n (t • a) (t • c) E₁ E₂ s = t • projectiveDigitPair S n a c E₁ E₂ s := by
  rw [projective_assembly_eq_family_assembly, projective_assembly_eq_family_assembly, ← assemble_digit_box_smul S (bounded_decreasing_profile_pair_eval ha hc) t (projective_coordinate_pair_uniform hE s)]
  congr 1 with α
  fin_cases α <;> rfl


omit [W.IsDense] in
theorem bounded_decreasing_digit_profile_add {b : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) : IsBoundedDecreasingDigitProfile n (a + b) :=
  ⟨fun m ↦ (ha.1 m).add (hb.1 m), ⟨_, fun m μ ↦ add_le_add (ha.2.1.choose_spec m μ) (hb.2.1.choose_spec m μ)⟩,
    fun m μ ↦ add_le_add (ha.2.2.1 m μ) (hb.2.2.1 m μ), fun m hm ↦ by simp [ha.2.2.2 m hm, hb.2.2.2 m hm]⟩
end ShuktaAnalysis.Cone.FiniteGradedFamilyFiltration
end
end
end
