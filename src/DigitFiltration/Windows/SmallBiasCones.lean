module

public import DigitFiltration.Windows.WeightTowerLimits
public import DigitFiltration.Windows.AnalyticSetup
import DigitFiltration.Profiles.GaussianMomentBoundsPart2
import DigitFiltration.Lifts.FiniteComparisonFrames
import DigitFiltration.Lifts.AdaptedResidueBases
public import DigitFiltration.Projective.RationalSupportLimits
public import DigitFiltration.Projective.PlanePencils
public import RankedSubspace.FilteredSymmetries
import DigitFiltration.Projective.PlaneNormLimits
public import DigitFiltration.Projective.SlicesAndFlats
public import DigitFiltration.Profiles.CombinationCores
public import ShuktaDegree.LatticeDegrees
public import PolynomialFiltration.GeneratedPairings
public import ShuktaDegree.Elimination.LocalMatrixDefects
public import ShuktaDegree.AdelicConstruction
public import ShuktaDegree.Nodes.RationalMatrixBounds
public import DigitFiltration.Replication.IndependentCones
import DigitFiltration.Lifts.PrimePowerWindows
public import DigitFiltration.Lifts.FiniteAssembly

/-! Constructs orthogonal small-bias cones for uniform residues and bounds flat-window approximation errors by weight self-pairings. -/

section
@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrationSynthesis
open MetricCone DigitFiltrations
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W}

def cellGradeComplement (D : SingleDigitFiltrationSystem W) (n : ℕ) : PrimePowerFiltration W n := weightedDigitFiltration D n fun _ ↦ 1 - openDigitIntervalIndicator p

open DigitFiltrations.DigitCombination Finset in
private theorem pairing_partition_eq_reduced_of_fixed [W.IsDense] {n j : ℕ} (hj : j ≤ n) {E : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform E)
    {x} (hx : IsFixedOverVariable (reducedSubspaceHom p j ∘ E) x) : conePairing (kernelPartitionFiltration W E) x = conePairing (kernelPartitionFiltration W (reducedSubspaceHom p j ∘ E)) x := by
  have hs := range_mono hj
  have hu := joint_uniform_digits_and_complement hE hs
  have hi :=
    indep_disjoint_digit_sets hE sdiff_subset hs sdiff_disjoint
  have e : kernelPartitionFiltration W E =
      kernelPartitionFiltration W (restrictZModDigitCoordinates p (range n \ range j) E) ⊞₂ kernelPartitionFiltration W (restrictZModDigitCoordinates p (range j) E) := by
    rw [cone_box_comm, ← (partition_joint_eq_box_of_indep hi.symm).1, partition_eq_full_digit_tuple (j := n)]
    refine partitionFiltration_eq_of_mutual_factor ((digit_restriction_factors_iff).2 fun ω ω' e i hi' ↦ ?_) (factors_through_digits_of_agreement fun ω ω' e ↦
      Prod.ext (funext fun i ↦ e i (hs i.2)) (funext fun i ↦ e i (sdiff_subset i.2)))
    by_cases h : i < j
    · exact congrFun (congrArg Prod.fst e) ⟨i, mem_range.2 h⟩
    · exact congrFun (congrArg Prod.snd e) ⟨i, mem_sdiff.2 ⟨hi', by simpa using h⟩⟩
  have hx' :=
    hx.mono (factors_through_digits_of_agreement fun ω ω' e ↦ (truncate_eq_iff_low_digits_eq hj).2 fun l hl ↦ e l (mem_range.2 hl))
  rw [e, partition_truncate_eq_low_digits hj]
  exact pairing_box_right_of_indep hi (partitionFiltration_replication_bound hu.snd.1) (partitionFiltration_fixed_by_stabilizer hu.snd.1) (partitionFiltration_fixed_by_stabilizer hu.joint_uniform_fst.1) hx'

namespace FiltrationMatrixInput
variable (S : FiltrationMatrixInput D)

def small_bias_family n E :=
  {x | (∃ γ j, IsSupportedDigitWeight p γ ∧ j ≤ n ∧ x = S.G γ n j E) ∨ x = cellGradeComplement D n E ∨ x = kernelPartitionFiltration W E}


variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n j j' : ℕ} {E : DigitSampleSpace → ZMod (p ^ n)} {lam : ℝ≥0}


theorem lift_partial_digit_filtration (h : j ≤ j') (h' : j' ≤ n) : (S.G γ j' j).up n = S.G γ n j :=
  PrimePowerLiftAssembly.lift_lift_eq_lift h h' _

theorem lifted_level_zero (hγ : IsSupportedDigitWeight p γ) (hE : IsLocallyUniform E) : S.G γ n 0 E = 0 :=
  S.zero γ _ hγ (PrimePowerLiftAssembly.lower_truncation_uniform (Nat.zero_le n) hE)

theorem lifted_filtration_regular (hγ : IsSupportedDigitWeight p γ) (hj : j ≤ n) : IsEquivariantReplicationFamily (S.G γ n j) :=
  PrimePowerLiftAssembly.lift_prime_power_equivariant hj (S.is_equivariant_replication_family γ j hγ)

theorem partial_digit_stabilizer_fixed (hγ : IsSupportedDigitWeight p γ) (hj : j ≤ n) (hE : IsLocallyUniform E) : IsFixedOverVariable (reducedSubspaceHom p j ∘ E) (S.G γ n j E) :=
  (S.is_equivariant_replication_family γ j hγ).eqv.idempotent_fixes_image (PrimePowerLiftAssembly.lower_truncation_uniform hj hE)

theorem lifted_level_unit_invariant (hγ : IsSupportedDigitWeight p γ) (hj : j ≤ n) (β : (ZMod (p ^ n))ˣ) (hE : IsLocallyUniform E) :
    S.G γ n j (fun ω ↦ β * E ω) = S.G γ n j E :=
  PrimePowerLiftAssembly.lift_prime_power_unit_invariant hj (fun β E hE ↦ S.unit γ j β E hγ hE) β hE

theorem lifted_level_ray_equiv_weighted (hγ : IsSupportedDigitWeight p γ) (hj : j ≤ n) (hE : IsLocallyUniform E) :
    IsReductionCompatible (truncationSumFiltration W n E) (S.G γ n j E) (weightedDigitFiltration D n (fun i ↦ if i < j then γ else 0) E) := by
  have hr := PrimePowerLiftAssembly.lower_truncation_uniform hj hE
  have h := level_approx_pull_forward hj hE (S.partial_digit_stabilizer_fixed hγ hj hE) ((weighted_digit_filtration_regular (D := D) fun _ ↦ hγ.1).eqv.idempotent_fixes_image hr)
    (S.tendsto_of_approximation γ j _ hγ hr)
  convert h using 1
  exact (weighted_digits_up_eq_zero_extend hj (fun _ ↦ hγ.1) hE).symm

theorem lifted_level_pairing_and_norm (hγ : IsSupportedDigitWeight p γ) (hj : j ≤ n) (hE : IsLocallyUniform E) :
    conePairing (kernelPartitionFiltration W E) (S.G γ n j E) = j * digitWeightMass p γ := by
  rw [pairing_partition_eq_reduced_of_fixed hj hE (S.partial_digit_stabilizer_fixed hγ hj hE)]
  exact S.mass γ j _ hγ (PrimePowerLiftAssembly.lower_truncation_uniform hj hE)

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i ↦ if i < j then γ else 0

omit [W.IsDense] in
private theorem assembled_digit_filtration_comparison (hγ : IsSupportedDigitWeight p γ) (j i : ℕ) : IsDigitWeight p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, WeightedDigitAssembly.isDigitWeight_zero]

omit [W.IsDense] in
private theorem is_digit_weight_compl_indicator : IsDigitWeight p (1 - openDigitIntervalIndicator p) := WeightedDigitAssembly.isDigitWeight_one.subtractProfiles is_supported_digit_weight_open_indicator.1.1

omit [W.IsDense] in
private theorem small_bias_mul_digit_compl_eq_zero (hγ : IsSupportedDigitWeight p γ) μ : (γ μ * (1 - openDigitIntervalIndicator p : ℝ → ℝ≥0) μ : ℝ) = 0 := by
  by_cases h : μ ∈ openDigitInterval p
  · simp [openDigitIntervalIndicator, h]
  · simp [hγ.2 μ h]

omit [W.IsDense] [Fact p.Prime] in
private theorem digit_indicator_add_compl : openDigitIntervalIndicator p + (1 - openDigitIntervalIndicator p) = 1 := by
  ext μ
  by_cases h : μ ∈ openDigitInterval p <;> simp [openDigitIntervalIndicator, h]

omit [W.IsDense] in
private theorem weight_le_smul_digit_indicator (hγ : IsSupportedDigitWeight p γ) (le : ∀ μ, γ μ ≤ lam) : γ ≤ lam • openDigitIntervalIndicator p := fun μ ↦ by
  by_cases h : μ ∈ openDigitInterval p
  · simpa [openDigitIntervalIndicator, h] using le μ
  · simp [hγ.2 μ h]


theorem complement_digit_replication_family (n : ℕ) : IsEquivariantReplicationFamily (cellGradeComplement D n) := weighted_digit_filtration_regular fun _ ↦ is_digit_weight_compl_indicator

open Finset in
include S in
private theorem inner_prod_map_shift_eq_sub (hγ : IsSupportedDigitWeight p γ) (hj : j ≤ n) (hE : IsLocallyUniform E) {δ : ℕ → ℝ → ℝ≥0}
    (hδ : ∀ i, IsDigitWeight p (δ i)) :
    conePairing (weightedDigitFiltration D n (low γ j) E) (weightedDigitFiltration D n δ E) = ∑ i ∈ range j, digitWeightPairing p γ (δ i) := by
  rw [(weighted_digits_add_smul_pairing (assembled_digit_filtration_comparison hγ j) hδ 1 hE).2.2, D.digit_measure_eq_logDigitMeasure (by have := S.seven_le_prime; omega)]
  have e : ∀ i, ∫ μ, (low γ j i μ * δ i μ : ℝ) ∂logDigitMeasure p = if i < j then digitWeightPairing p γ (δ i) else 0 :=
    fun i ↦ by by_cases h : i < j <;> simp [low, h, digitWeightPairing]
  simp only [e]
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  omega

open Finset in
include S in
private theorem inner_prod_shift_shift_eq (hγ : IsSupportedDigitWeight p γ) (hγ' : IsSupportedDigitWeight p γ') (hj : j ≤ n) (hE : IsLocallyUniform E) :
    conePairing (weightedDigitFiltration D n (low γ j) E) (weightedDigitFiltration D n (low γ' j') E) = (min j j' : ℕ) * digitWeightPairing p γ γ' := by
  rw [S.inner_prod_map_shift_eq_sub hγ hj hE (assembled_digit_filtration_comparison hγ' j')]
  have e : ∀ i, digitWeightPairing p γ (low γ' j' i) = if i < j' then digitWeightPairing p γ γ' else 0 := fun i ↦ by
    by_cases h : i < j' <;> simp [low, h, digitWeightPairing]
  have r : (range j).filter (· < j') = range (min j j') := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  simp only [e, ← sum_filter, r, sum_const, card_range, nsmul_eq_mul]

include S in
private theorem weighted_filtration_sum_comparison (hγ : IsSupportedDigitWeight p γ) (hj : j ≤ n) (hE : IsLocallyUniform E) :
    conePairing (weightedDigitFiltration D n (low γ j) E) (cellGradeComplement D n E) = 0 := by
  rw [cellGradeComplement, S.inner_prod_map_shift_eq_sub hγ hj hE fun _ ↦ is_digit_weight_compl_indicator]
  simp only [digitWeightPairing, small_bias_mul_digit_compl_eq_zero hγ, MeasureTheory.integral_zero, Finset.sum_const_zero]

include S in
private theorem weighted_filtration_pairing_formula (hγ : IsSupportedDigitWeight p γ) (hj : j ≤ n) (hE : IsLocallyUniform E) :
    conePairing (weightedDigitFiltration D n (low γ j) E) (kernelPartitionFiltration W E) = j * digitWeightMass p γ := by
  rw [← weighted_digits_one_eq_full hE, S.inner_prod_map_shift_eq_sub hγ hj hE fun _ ↦ WeightedDigitAssembly.isDigitWeight_one]
  simp [digitWeightPairing, digitWeightMass]

private inductive DigitFiltrationRelations (S : FiltrationMatrixInput D) (n : ℕ) (E : DigitSampleSpace → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | jetFiber {γ : ℝ → ℝ≥0} {j : ℕ} (hγ : IsSupportedDigitWeight p γ) (hj : j ≤ n) :
      DigitFiltrationRelations S n E (S.G γ n j E) (weightedDigitFiltration D n (low γ j) E)
  | cellGradeComplement : DigitFiltrationRelations S n E (cellGradeComplement D n E) (cellGradeComplement D n E)
  | top : DigitFiltrationRelations S n E (kernelPartitionFiltration W E) (kernelPartitionFiltration W E)

omit [W.IsDense] in
private theorem mem_small_bias_cone_iff_exists_span {x : W.M.F} : Cone (S.small_bias_family n E) x ↔ ∃ y, Span (DigitFiltrationRelations S n E) x y := by
  constructor
  · intro h
    induction h with
    | gen hx =>
      rcases hx with ⟨γ, j, hγ, hj, rfl⟩ | rfl | rfl
      exacts [⟨_, .gen (.jetFiber hγ hj)⟩, ⟨_, .gen .cellGradeComplement⟩, ⟨_, .gen .top⟩]
    | zero => exact ⟨0, .zero⟩
    | box _ _ ih ih' => exact ih.elim fun _ hy ↦ ih'.elim fun _ hy' ↦ ⟨_, .box hy hy'⟩
    | smul c _ ih => exact ih.elim fun _ hy ↦ ⟨_, .smul c hy⟩
  · rintro ⟨y, h⟩
    induction h with
    | gen hg =>
      cases hg with
      | jetFiber hγ hj => exact .gen (Or.inl ⟨_, _, hγ, hj, rfl⟩)
      | cellGradeComplement => exact .gen (Or.inr (Or.inl rfl))
      | top => exact .gen (Or.inr (Or.inr rfl))
    | zero => exact .zero
    | smul c _ ih => exact .smul c ih
    | box _ _ ih ih' => exact .box ih ih'

omit [W.IsDense] in
private theorem partial_digit_mono_depth (hγ : IsSupportedDigitWeight p γ) (hj : j ≤ j') (hj' : j' ≤ n) :
    Le (S.G γ n j) (S.G γ n j') :=
  WeightedDigitAssembly.shear_compatible_one_iff_le.1 (by simpa using S.sh γ n j j' 0 hγ (hj.trans hj') hj' (by simpa using hj))

private theorem DigitFiltrationRelations.idempotent_fixes_image {S : FiltrationMatrixInput D} (hE : IsLocallyUniform E) {x y : W.M.F} (h : DigitFiltrationRelations S n E x y) : IsFixedOverVariable E x := by
  cases h with
  | jetFiber hγ hj => exact (S.partial_digit_stabilizer_fixed hγ hj hE).mono (DigitCombination.determined_by_of_comp _ _)
  | cellGradeComplement => exact (complement_digit_replication_family n).eqv.idempotent_fixes_image hE
  | top => exact partitionFiltration_fixed_by_stabilizer hE.1

private theorem disjoint_window_filtration_comparison (hγ : IsSupportedDigitWeight p γ) (hj : j ≤ n) (hE : IsLocallyUniform E) {x y : W.M.F}
    (hx : DigitFiltrationRelations S n E x y) : conePairing (weightedDigitFiltration D n (low γ j) E) y ≤ conePairing (S.G γ n j E) x := by
  cases hx with
  | jetFiber hγ' hj' =>
    rw [S.inner_prod_shift_shift_eq hγ hγ' hj hE, S.gram γ _ n j _ E hγ hγ' hj hj' hE]
  | cellGradeComplement =>
    rw [S.weighted_filtration_sum_comparison hγ hj hE]
    exact pairing_invariant_nonneg_of_self_le (S.lifted_filtration_regular hγ hj) (S.partial_digit_mono_depth hγ le_rfl hj) hE
      (((complement_digit_replication_family n).eqv.idempotent_fixes_image hE).fixed_over_finite_digits_of_local hE.1)
  | top => rw [S.weighted_filtration_pairing_formula hγ hj hE, cone_pairing_comm, S.lifted_level_pairing_and_norm hγ hj hE]

private theorem window_filtration_sum_pairing (hE : IsLocallyUniform E) {x y x' y' : W.M.F} (hx : DigitFiltrationRelations S n E x y)
    (hx' : DigitFiltrationRelations S n E x' y') : conePairing y y' ≤ conePairing x x' := by
  cases hx with
  | jetFiber hγ hj => exact S.disjoint_window_filtration_comparison hγ hj hE hx'
  | _ =>
    cases hx' with
    | jetFiber hγ hj =>
      rw [cone_pairing_comm, cone_pairing_comm _ (S.G _ _ _ _)]
      exact S.disjoint_window_filtration_comparison hγ hj hE (by constructor)
    | _ => exact le_rfl

open WeightedDigitAssembly in
private theorem exists_compatible_span_frame (hE : IsLocallyUniform E) :
    ∃ oppositeFiltration, HasCompatibleSpanGenerators (truncationSumFiltration W n E) oppositeFiltration (weightedDigitFiltrationSet D E) (DigitFiltrationRelations S n E) := by
  obtain ⟨B, hB⟩ := hE.exists_block_of_uniform
  obtain ⟨opposite_pairs, -, -, pairwise_split, -⟩ := truncation_complement_properties (D := D) hE hB
  refine ⟨_, opposite_pairs, weighted_digit_filtration_set_flat hE, ?_, ?_, ?_, fun x y x' y' ↦ S.window_filtration_sum_pairing hE⟩
  · rintro y ⟨δ, hδ, rfl⟩
    exact pairwise_split δ hδ
  · intro x y h
    cases h with
    | jetFiber hγ hj => exact ⟨_, assembled_digit_filtration_comparison hγ _, rfl⟩
    | cellGradeComplement => exact ⟨_, fun _ ↦ is_digit_weight_compl_indicator, rfl⟩
    | top => exact ⟨_, fun _ ↦ isDigitWeight_one, (weighted_digits_one_eq_full hE).symm⟩
  · intro x y h
    cases h with
    | jetFiber hγ hj => exact S.lifted_level_ray_equiv_weighted hγ hj hE
    | _ => exact ray_equiv_of_common_shift_eq (t := 0) rfl

/-- For uniform residues, the cone generated by the small-bias family is flat and its members are replicable and stabilizer-fixed. -/
theorem small_bias_cone_is_flat (hE : IsLocallyUniform E) : IsFlatSubcone {x | Cone (S.small_bias_family n E) x} ∧
    ∀ x, Cone (S.small_bias_family n E) x → IsNonpositiveOnFixedPoints x ∧ IsFixedOverVariable E x := by
  obtain ⟨oppositeFiltration, G⟩ := S.exists_compatible_span_frame hE
  refine ⟨?_, fun x hx ↦ ?_⟩
  · convert G.span_left_projection_flat using 1
    exact Set.ext fun _ ↦ S.mem_small_bias_cone_iff_exists_span
  obtain ⟨y, h⟩ := S.mem_small_bias_cone_iff_exists_span.1 hx
  obtain ⟨δ, hδ, rfl⟩ := G.matrixSupSubspace_mem_lattice h
  refine ⟨by simpa using (IsReductionCompatible.zmodBaseDigit hE (by have := S.seven_le_prime; omega) hδ (G.ray_equiv_of_span h)).1 0, ?_⟩
  exact h.mem_left_box_cone_of_span (fixed_over_variable_is_closed_cone E).1 fun _ _ ↦ DigitFiltrationRelations.idempotent_fixes_image hE

theorem partial_digit_weight_add (hγ : IsSupportedDigitWeight p γ) (hγ' : IsSupportedDigitWeight p γ') (hj : j ≤ n) (hE : IsLocallyUniform E) :
    S.G (γ + γ') n j E = S.G γ n j E ⊞₂ S.G γ' n j E := by
  obtain ⟨oppositeFiltration, G⟩ := S.exists_compatible_span_frame hE
  refine G.span_left_eq_of_common_right (.gen (.jetFiber (hγ.add hγ') hj)) ?_
  have e : low (γ + γ') j = low γ j + low γ' j := by
    ext i μ
    by_cases h : i < j <;> simp [low, h]
  rw [e, (weighted_digits_add_smul_pairing (assembled_digit_filtration_comparison hγ j) (assembled_digit_filtration_comparison hγ' j) 1 hE).1]
  exact .box (.gen (.jetFiber hγ hj)) (.gen (.jetFiber hγ' hj))

theorem partial_digit_weight_smul (hγ : IsSupportedDigitWeight p γ) (c : ℝ≥0) (hj : j ≤ n) (hE : IsLocallyUniform E) :
    S.G (c • γ) n j E = c • S.G γ n j E := by
  obtain ⟨oppositeFiltration, G⟩ := S.exists_compatible_span_frame hE
  refine G.span_left_eq_of_common_right (.gen (.jetFiber (hγ.smul c) hj)) ?_
  have e : low (c • γ) j = c • low γ j := by
    ext i μ
    by_cases h : i < j <;> simp [low, h]
  rw [e, (weighted_digits_add_smul_pairing (assembled_digit_filtration_comparison hγ j) (assembled_digit_filtration_comparison hγ j) c hE).2.1]
  exact .smul c (.gen (.jetFiber hγ hj))

omit [W.IsDense] in
private theorem partial_digit_mem_small_bias_cone (hγ : IsSupportedDigitWeight p γ) (hj : j ≤ n) : Cone (S.small_bias_family n E) (S.G γ n j E) :=
  .gen (Or.inl ⟨γ, j, hγ, hj, rfl⟩)

theorem partial_digit_finset_sum_eq_box {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ s, IsSupportedDigitWeight p (f i))
    (hj : j ≤ n) (hE : IsLocallyUniform E) : S.G (∑ i ∈ s, f i) n j E = finsetBoxFold s fun i ↦ S.G (f i) n j E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [finsetBoxFold] using S.partial_digit_weight_smul IsSupportedDigitWeight.inducedConstruction 0 hj hE
  | insert a s ha ih =>
    have h := fun i (hi : i ∈ s) ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, S.partial_digit_weight_add (hf a (Finset.mem_insert_self a s)) (IsSupportedDigitWeight.joinVal h) hj hE, ih h,
      finset_box_fold_insert_of_mem_cone (S.small_bias_cone_is_flat hE).1 ha fun i hi ↦ S.partial_digit_mem_small_bias_cone (hf i hi) hj]

theorem full_digit_box_complement_eq_partition (hE : IsLocallyUniform E) : S.G (openDigitIntervalIndicator p) n n E ⊞₂ cellGradeComplement D n E = kernelPartitionFiltration W E := by
  obtain ⟨oppositeFiltration, G⟩ := S.exists_compatible_span_frame hE
  refine G.span_left_eq_of_common_right (.box (.gen (.jetFiber is_supported_digit_weight_open_indicator le_rfl)) (.gen .cellGradeComplement)) ?_
  rw [cellGradeComplement, ← (weighted_digits_add_smul_pairing (assembled_digit_filtration_comparison is_supported_digit_weight_open_indicator n) (fun _ ↦ is_digit_weight_compl_indicator) 1 hE).1,
    WeightedDigitAssembly.weighted_digits_eq_of_eq_on_interval (γ' := fun _ ↦ 1) (fun i hi ↦ by simp [low, hi, digit_indicator_add_compl]) E,
    weighted_digits_one_eq_full hE]
  exact .gen .top

theorem lifted_levels_monotone (hγ : IsSupportedDigitWeight p γ) (hγ' : IsSupportedDigitWeight p γ') (le : γ ≤ γ') (hj : j ≤ j') (hj' : j' ≤ n) :
    Le (S.G γ n j) (S.G γ' n j') := by
  have hd := hγ'.subtractProfiles hγ.1.1
  refine DigitCombination.digit_le_congr_on_uniform (DigitCombination.digit_le_box_right_of_equivariant (S.lifted_filtration_regular hγ (hj.trans hj'))
    (S.lifted_filtration_regular hγ hj').eqv (S.lifted_filtration_regular hd hj').eqv (S.partial_digit_mono_depth hγ hj hj')) (fun _ _ ↦ rfl)
    fun E hE ↦ ?_
  rw [← S.partial_digit_weight_add hγ hd hj' hE, add_tsub_cancel_of_le le]

private theorem scaled_full_digit_box_eq_partition (lam : ℝ≥0) (hE : IsLocallyUniform E) :
    S.G (lam • openDigitIntervalIndicator p) n n E ⊞₂ lam • cellGradeComplement D n E = lam • kernelPartitionFiltration W E := by
  rw [S.partial_digit_weight_smul is_supported_digit_weight_open_indicator lam le_rfl hE, ← smul_box_distrib, S.full_digit_box_complement_eq_partition hE]

theorem lifted_level_le_partition (hγ : IsSupportedDigitWeight p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) :
    Le (S.G γ n j) fun E ↦ lam • kernelPartitionFiltration W E :=
  DigitCombination.digit_le_congr_on_uniform (DigitCombination.digit_le_box_right_of_equivariant (S.lifted_filtration_regular hγ hj)
    (S.lifted_filtration_regular (is_supported_digit_weight_open_indicator.smul lam) le_rfl).eqv ((complement_digit_replication_family n).eqv.smul lam)
    (S.lifted_levels_monotone hγ (is_supported_digit_weight_open_indicator.smul lam) (weight_le_smul_digit_indicator hγ le) hj le_rfl)) (fun _ _ ↦ rfl)
    fun _ hE ↦ S.scaled_full_digit_box_eq_partition lam hE





/-- Jointly uniform residue coordinates give orthogonal small-bias subcones inside a common fixed and replicable flat subcone. -/
theorem exists_flat_cone_orthogonal_digit_parts {σ} [Fintype σ] [DecidableEq σ] {E : σ → DigitSampleSpace → ZMod (p ^ n)}
    (hE : IsLocallyUniform fun ω α ↦ E α ω) :
    ∃ ℒ : Set W.M.F, IsFlatSubcone ℒ ∧ (∀ α x, Cone (S.small_bias_family n (E α)) x → x ∈ ℒ) ∧
      (∀ x ∈ ℒ, IsNonpositiveOnFixedPoints x ∧ IsFixedOverVariable (fun ω α ↦ E α ω) x) ∧
      ∀ α α' x x', α ≠ α' → Cone (S.small_bias_family n (E α)) x → Cone (S.small_bias_family n (E α')) x' →
        conePairing x x' = 0 := by
  obtain ⟨hu, hi⟩ := locally_uniform_pi_iff.1 hE
  obtain ⟨ℒ, hCommonFlatSubcone, sub, hN, -⟩ :=
    exists_joint_flat_subcone hi (fun α ↦ (S.small_bias_cone_is_flat (hu α)).1) fun α x hx ↦ (S.small_bias_cone_is_flat (hu α)).2 x hx
  refine ⟨ℒ, hCommonFlatSubcone, fun α x hx ↦ sub α hx, hN, fun α α' x x' e hx hx' ↦ ?_⟩
  have h2 := hE.comp (equal_fiber_sizes_of_surjective_add_hom
    ((Pi.evalAddMonoidHom (fun _ ↦ ZMod (p ^ n)) α).prod (Pi.evalAddMonoidHom _ α'))
    fun y ↦ ⟨Pi.single α y.1 + Pi.single α' y.2, by simp [e, e.symm]⟩)
  have h1 := (S.small_bias_cone_is_flat (hu α)).2 x hx
  have h := DigitCombination.pairing_box_right_of_indep h2.indep_generated_of_disjoint_supports h1.1 h1.2 (fixed_over_variable_is_closed_cone _).1.zero
    ((S.small_bias_cone_is_flat (hu α')).2 x' hx').2
  rwa [box_zero_right, cone_pairing_zero_left] at h

end FiltrationMatrixInput
end Shukta.DigitFiltrationSynthesis
end
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Shukta.PrimeLocalFiltrationGeometry

section PerfectFieldReduction
open Shukta.DigitFiltrations MetricCone
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p]


end PerfectFieldReduction

end Shukta.PrimeLocalFiltrationGeometry
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Shukta.PrimeLocalFiltrationGeometry.PartitionEntropy
open DigitFiltrations

section IsLocallyUniform
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]





theorem entropy_le_log_card_of_local [AddCommGroup Γ] {Z : DigitSampleSpace → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  rw [DigitProbabilityLemmas.entropy_eq_finite_coordinate_entropy hI]
  exact SharedLabelAssignment.entropy_le_log_fintype_card _

end IsLocallyUniform










end Shukta.PrimeLocalFiltrationGeometry.PartitionEntropy
end
noncomputable section
namespace Shukta.DigitFiltrationSynthesis.GridBoundaryExtensions
open MetricCone DigitFiltrations
variable {p} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {n} {x y z : PrimePowerFiltration W n}


section Triple
variable (hx : IsEquivariantReplicationFamily x) (hy : IsEquivariantReplicationFamily y) (hz : Eqv z) {A D Z : DigitSampleSpace → ZMod (p ^ n)}
  (h : StabilizerProjection.GridBoundaryIndex A D Z) (integerNodeProjectiveConv : IsLocallyUniform Z)
include hx hy hz h integerNodeProjectiveConv






end Triple


end Shukta.DigitFiltrationSynthesis.GridBoundaryExtensions
open scoped NNReal BigOperators
namespace Shukta.DigitFiltrationSynthesis
open MetricCone DigitFiltrations
variable {p} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W} [W.IsDense] (S : FiltrationMatrixInput D) {γ : ℝ → ℝ≥0}
  {n i j j' : ℕ}
namespace FiltrationMatrixInput




end FiltrationMatrixInput
end Shukta.DigitFiltrationSynthesis
end
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrationSynthesis.FlatWindowPairing
open MetricCone DigitFiltrations PolynomialFiltrations

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X]

omit [CompleteCAT0Space X] in
/-- A norm-square comparison and the reverse pairing bound force two cone points to coincide. -/
theorem eq_of_norm_sq_le_and_pairing_ge {u w : X} (h : radialNorm u ^ 2 ≤ radialNorm w ^ 2) (h' : radialNorm w ^ 2 ≤ conePairing u w) :
    u = w := dist_le_zero.1 (by nlinarith [dist_nonneg (x := u) (y := w), dist_sq_eq_norm_sq_sub_pairing u w])




/-- A point within distance δ of a point satisfying the norm-square pairing bound inherits that bound with an explicit quadratic error. -/
theorem pairing_ge_of_dist_le_and_self_le {t u y : X} {δ} (h : radialNorm t ^ 2 ≤ conePairing t u) (tendsto_of_approximation : dist t y ≤ δ) :
    radialNorm y ^ 2 - 3 * radialNorm u * δ - δ ^ 2 ≤ conePairing u y := by
  have hδ := dist_nonneg.trans tendsto_of_approximation
  have hResidualLimitControl : radialNorm t ≤ radialNorm u := by
    nlinarith [abs_le.1 (abs_cone_pairing_le_mul_norm t u), radial_norm_nonneg t, radial_norm_nonneg u]
  have hy : radialNorm y ≤ radialNorm t + δ := by unfold radialNorm; linarith [dist_triangle y t 0, dist_comm y t]
  rw [cone_pairing_comm] at h
  nlinarith [cone_pairing_sub_le_norm_mul_dist u t y, mul_le_mul_of_nonneg_left tendsto_of_approximation (radial_norm_nonneg u), radial_norm_nonneg y]

omit [CompleteCAT0Space X] in
/-- Approximants with vanishing distance and multiplicative pairing loss give the exact norm-square inequality at their limit. -/
theorem norm_sq_le_pairing_of_approximation {u w : X} (C : ℝ)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ w', dist w' w ≤ C * t ∧ (1 - C * t) * radialNorm w' ^ 2 ≤ conePairing u w') :
    radialNorm w ^ 2 ≤ conePairing u w := by
  choose! w' tendsto_of_approximation bound using h
  have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ 1 := eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds one_pos))
  have lin : Tendsto (fun t : ℝ ↦ C * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).const_mul C
  have conv := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) (small.mono fun t ht ↦ tendsto_of_approximation t ht.1 ht.2) lin
  have ci : Continuous fun x : X ↦ conePairing u x :=
    continuous_cone_pairing.comp (continuous_const.prodMk continuous_id)
  have cn : Continuous fun x : X ↦ radialNorm x := continuous_id.dist continuous_const
  refine le_of_tendsto_of_tendsto ?_ ((ci.tendsto w).comp conv)
    (small.mono fun t ht ↦ bound t ht.1 ht.2)
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub lin).mul
    ((cn.tendsto w).comp conv |>.pow 2)

end Cone

section FiniteGradedFamilyFiltration
variable {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p] [DecidableEq (OnePoint K)] {a b c} (hab : a ≠ b) (hac : a ≠ c)
  (hbc : b ≠ c)
include hab hac hbc




end FiniteGradedFamilyFiltration

section NodeProfiles
variable {p} [Fact p.Prime] {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (a b c : M.F)





variable {a b c}


variable {V V' : M.F} (hV : ValuedFiltration.IsOppositeFiltration V V') (hStepMemTarget : ValuedFiltration.IsSplitAlongFiltration V V' a) (hScaledFiltrationFixed : ValuedFiltration.IsSplitAlongFiltration V V' b)
  (hCellwiseCompatibility : ValuedFiltration.IsSplitAlongFiltration V V' c)
include hV hStepMemTarget hScaledFiltrationFixed hCellwiseCompatibility



end NodeProfiles

/-- Projective convolution preserves invariance under the stabilizer of a common input variable. -/
theorem projective_conv_fixed_by_stabilizer {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {Γ} {Z : DigitSampleSpace → Γ}
    {N} {z : OnePoint (PrimeFieldClosure p) → W.M.F} (hz : ∀ v ∈ N, IsFixedOverVariable Z (z v))
    (s) : IsFixedOverVariable Z (projectiveConv p N z s) := fun g hg ↦
  (projective_conv_map_hom p N z s (W.act.hom g) (W.subspace_action_preserves_rank g Unit)).symm.trans
    (projective_conv_congr_nodes p N _ _ s fun v statusFlagWeight ↦ hz v statusFlagWeight g hg)

end Shukta.DigitFiltrationSynthesis.FlatWindowPairing
end
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrationSynthesis.FlatWindowPairing
open MetricCone DigitFiltrations
variable {p : ℕ} [Fact p.Prime]

section WeightOperations
variable {γ γ' : ℝ → ℝ≥0} {η l : ℝ}

theorem digit_weight_pairing_comm γ γ' : digitWeightPairing p γ γ' = digitWeightPairing p γ' γ := by
  simp only [digitWeightPairing, mul_comm]

theorem digit_weight_pairing_right_zero γ : digitWeightPairing p γ 0 = 0 := by
  simp [digitWeightPairing]

theorem digit_weight_pairing_finset_sum_right {ι : Type} {s} {f : ι → ℝ → ℝ≥0} (hγ : IsSupportedDigitWeight p γ)
    (hf : ∀ i ∈ s, IsSupportedDigitWeight p (f i)) : digitWeightPairing p γ (∑ i ∈ s, f i) = ∑ i ∈ s, digitWeightPairing p γ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [digit_weight_pairing_right_zero]
  | insert a s ha ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert ha, Finset.sum_insert ha, digit_weight_pairing_add_right hf.1.1 (IsSupportedDigitWeight.joinVal hf.2).1 hγ.1, ih hf.2]

abbrev encodedInput η l := (lo η l).toNNReal • windowIndicator η l

omit [Fact p.Prime] in
theorem half_level_le_window_lower_endpoint (h : FlatLocus p η l) : l / 2 ≤ lo η l := by
  unfold lo
  nlinarith [h.scale_at_least_one, h.width_lt_one_quarter]

/-- A flat window's weight has self-pairing equal to its squared lower endpoint times its logarithmic width. -/
theorem window_weight_self_pairing (h : FlatLocus p η l) :
    digitWeightPairing p (encodedInput η l) (encodedInput η l) = lo η l ^ 2 * windowLogWidth η := by
  have hWindowLowerEndpointPos : 0 ≤ lo η l := le_trans (by linarith [h.scale_at_least_one]) (half_level_le_window_lower_endpoint h)
  have e : ∀ μ, (encodedInput η l μ : ℝ) * encodedInput η l μ = lo η l ^ 2 * (windowIndicator η l μ : ℝ) := fun μ ↦ by
    by_cases hμ : μ ∈ truncateAtLevel η l <;> simp [windowIndicator, hμ, Real.coe_toNNReal _ hWindowLowerEndpointPos, sq]
  simp only [digitWeightPairing, e, integral_const_mul, h.integrals_window_indicator_moments.1]

theorem window_pairing_zero_of_endpoint_le {l'} (h : windowUpperEndpoint η l ≤ lo η l') : digitWeightPairing p (encodedInput η l) (encodedInput η l') = 0 := by
  have e : ∀ μ, (encodedInput η l μ : ℝ) * encodedInput η l' μ = 0 := fun μ ↦ by
    by_cases hμ : μ ∈ truncateAtLevel η l
    · have : μ ∉ truncateAtLevel η l' := fun h' ↦ lt_irrefl μ ((hμ.2.trans_le h).trans h'.1)
      simp [windowIndicator, this]
    · simp [windowIndicator, hμ]
  unfold digitWeightPairing
  rw [integral_congr_ae (.of_forall e), integral_zero]

/-- The self-pairing of a sum of disjoint digit window weights equals the sum of their self-pairings. -/
theorem disjoint_window_sum_self_pairing {Λ} (h : WeightedDigitAssembly.HasDisjointFlatWindows p η Λ) (hI : ∀ l ∈ Λ, truncateAtLevel η l ⊆ openDigitInterval p) :
    digitWeightPairing p (∑ l ∈ Λ, encodedInput η l) (∑ l ∈ Λ, encodedInput η l) =
      ∑ l ∈ Λ, digitWeightPairing p (encodedInput η l) (encodedInput η l) := by
  have pf : ∀ l ∈ Λ, IsSupportedDigitWeight p (encodedInput η l) := fun l hl ↦ (is_supported_digit_weight_window (hI l hl)).smul _
  rw [digit_weight_pairing_finset_sum_right (IsSupportedDigitWeight.joinVal pf) pf]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [digit_weight_pairing_comm, digit_weight_pairing_finset_sum_right (pf l hl) pf]
  refine Finset.sum_eq_single l (fun l' hl' ne ↦ ?_) (absurd hl)
  rcases lt_or_gt_of_ne ne with lt | lt
  · rw [digit_weight_pairing_comm]
    exact window_pairing_zero_of_endpoint_le (h.disjoint_base_supports l' hl' l hl lt)
  · exact window_pairing_zero_of_endpoint_le (h.disjoint_base_supports l hl l' hl' lt)

theorem window_weight_le_set_weight {U} (h : truncateAtLevel η l ⊆ U) : encodedInput η l ≤ restrictedIdentityWeight U := by
  intro μ
  by_cases hμ : μ ∈ truncateAtLevel η l
  · simp [windowIndicator, restrictedIdentityWeight, hμ, h hμ]
    exact Real.toNNReal_le_toNNReal hμ.1.le
  · simp [windowIndicator, hμ]

/-- The square root error and the squared window error both admit explicit bounds in terms of the window weight's self-pairing. -/
theorem flat_window_errors_le_self_pairing (h : FlatLocus p η l) {t} (ht : 0 < t) (hAlmostEverywhereCondition : t ≤ 1) (hη : η ≤ t ^ 2) :
    √(2 * (η * l) ^ 2 * windowLogWidth η) ≤ 4 * t * digitWeightPairing p (encodedInput η l) (encodedInput η l) ∧
      2 * (η * l) ^ 2 * windowLogWidth η ≤ 8 * t * digitWeightPairing p (encodedInput η l) (encodedInput η l) := by
  rw [window_weight_self_pairing h]
  have width_pos := h.width_pos
  have width_lt_one_quarter := h.width_lt_one_quarter
  have scaled_q_le_row_capacity := h.scale_at_least_one
  have hw : 2 * η / 3 ≤ windowLogWidth η := by
    have := Real.one_sub_inv_le_log_of_pos
      (div_pos (by linarith) (by linarith) : 0 < (1 + η / 2) / (1 - η / 4))
    have key : (1 - η / 4) / (1 + η / 2) ≤ 1 - 2 * η / 3 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    rw [inv_div] at this
    unfold windowLogWidth
    linarith
  have hL : 15 / 16 * l ≤ lo η l := by unfold lo; nlinarith
  set L := lo η l
  have hl : l ^ 2 ≤ 2 * L ^ 2 := by nlinarith
  have hWindowWidthSqLe := mul_le_mul_of_nonneg_right hη width_pos.le
  have weightOffset : 0 ≤ windowLogWidth η := by linarith
  refine ⟨Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩, ?_⟩
  · calc _ = η * η * l ^ 2 * (2 * windowLogWidth η) := by ring
      _ ≤ t ^ 2 * (3 / 2 * windowLogWidth η) * (2 * L ^ 2) * (2 * windowLogWidth η) := by gcongr; nlinarith
      _ ≤ _ := by
        nlinarith [mul_nonneg (by positivity :      0 ≤ t ^ 2 * L ^ 2 * windowLogWidth η ^ 2)
          (by nlinarith : 0 ≤ 16 * L ^ 2 - 6)]
  · have := mul_le_mul hl (by nlinarith : η * η ≤ t / 4) (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right this weightOffset]
end WeightOperations

variable {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W} [W.IsDense] (S : FiltrationMatrixInput D) {γ γ' : ℝ → ℝ≥0} {n : ℕ}


theorem exists_measure_of_antitone_slices {A B : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement A B)) :
    ∃ ℒ : Set W.M.F, IsFlatSubcone ℒ ∧
    (∀ {γ j}, IsSupportedDigitWeight p γ → j ≤ n → S.G γ n j A ∈ ℒ ∧ S.G γ n j B ∈ ℒ) ∧
    ∀ {γ γ' j j'}, IsSupportedDigitWeight p γ → IsSupportedDigitWeight p γ' → j ≤ n → j' ≤ n →
      conePairing (S.G γ n j A) (S.G γ' n j' B) = 0 := by
  have two : IsLocallyUniform fun ω α ↦ ![A, B] α ω := by
    convert hE.comp (equal_fiber_sizes_of_equiv (finTwoArrowEquiv _).symm) using 1
    funext ω α
    fin_cases α <;> rfl
  obtain ⟨ℒ, flat, mem, -, mul_eq_zero_of_ne⟩ := S.exists_flat_cone_orthogonal_digit_parts two
  exact ⟨ℒ, flat, fun hγ hj ↦ ⟨mem 0 _ (.gen (.inl ⟨_, _, hγ, hj, rfl⟩)),
    mem 1 _ (.gen (.inl ⟨_, _, hγ, hj, rfl⟩))⟩, fun hγ hγ' hj hj' ↦
    mul_eq_zero_of_ne 0 1 _ _ (by decide) (.gen (.inl ⟨_, _, hγ, hj, rfl⟩)) (.gen (.inl ⟨_, _, hγ', hj', rfl⟩))⟩



variable {m} {X Y : DigitSampleSpace → ZMod (p ^ (m + 1))}


variable (hE : IsLocallyUniform (commonRefinement X Y))
include hE















end Shukta.DigitFiltrationSynthesis.FlatWindowPairing
end
end
end
