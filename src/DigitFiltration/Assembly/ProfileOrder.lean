module

public import Shukta.AnalyticPrerequisites
public import DigitFiltration.Shears.CarrylessComparison
public import DigitFiltration.Windows.SmallBiasCones
public import DigitFiltration.Probability.StabilizerGeometry
public import DigitFiltration.Lifts.FiniteComparisonFrames
public import DigitFiltration.Windows.GeometricApproximation
public import DigitFiltration.Lifts.SuccessorRealization
public import DigitFiltration.Profiles.GaussianMomentBoundsPart2
public import DigitFiltration.Probability.SampleSpaces
public import Mathlib
public import DigitFiltration.Lifts.PlaneWindowEstimates

/-! Computes pairings and distances for prime-power assemblies and uses overlaps of profile layers to prove order and shear identities. -/

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone

def buildLocalModel (j : ℕ) (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun i ↦ if i < j then γ else 0

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {D : SingleDigitFiltrationSystem W}

def assembleDigitBox {σ} [Fintype σ] (S : FiltrationMatrixInput D) n (a : σ → ℕ → ℝ → ℝ≥0)
    (E : DigitSampleSpace → σ → ZMod (p ^ n)) :=
  finsetBoxFold Finset.univ fun α ↦ assemblePrimePowerDigitFiltration S n (a α) fun ω ↦ E ω α

def limitTowerPairing (p n : ℕ) [Fact p.Prime] (a b : ℕ → ℝ → ℝ≥0) :=
  ∑ i ∈ Finset.range n, digitWeightPairing p (restrictToDigitInterval p (a i)) (restrictToDigitInterval p (b i))

def totalValuation (p n : ℕ) [Fact p.Prime] (a : ℕ → ℝ → ℝ≥0) :=
  ∑ i ∈ Finset.range n, digitWeightMass p (restrictToDigitInterval p (a i))

def submoduleDimensionGap (p n : ℕ) [Fact p.Prime] (a b : ℕ → ℝ → ℝ≥0) :=
  ∑ i ∈ Finset.range n, digitWeightDistSq p (restrictToDigitInterval p (a i)) (restrictToDigitInterval p (b i))

/-- Assembles two digit profiles at a projective index using the associated pair of residue variables. -/
def projectiveDigitPair (S : FiltrationMatrixInput D) n (a c : ℕ → ℝ → ℝ≥0) E₁ E₂ v :=
  indexedStep (assemblePrimePowerDigitFiltration S n a) (assemblePrimePowerDigitFiltration S n c) E₁ E₂ v

end ShuktaAnalysis.Cone
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D)
  {n} {a b c e : ℕ → ℝ → ℝ≥0} {E : DigitSampleSpace → ZMod (p ^ n)}

theorem measurable_set_digit_interval : MeasurableSet (openDigitInterval p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (is_supported_digit_weight_open_indicator (p := p)).1.1

theorem is_small_bias_restrict_of_bounded {f : ℝ → ℝ≥0} (hf : Measurable f) (hb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) : IsSupportedDigitWeight p (restrictToDigitInterval p f) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨⟨hf.indicator measurable_set_digit_interval, ⟨B, ?_⟩⟩, fun μ hμ ↦ Set.indicator_of_notMem hμ f⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self (openDigitInterval p) f μ).trans (hB μ)

abbrev digitTupleWeightedFiltration (a : ℕ → ℝ → ℝ≥0) p m := restrictToDigitInterval p (a m - a (m + 1))

theorem is_small_bias_of_profile_difference (ha : IsBoundedDecreasingDigitProfile n a) m : IsSupportedDigitWeight p (digitTupleWeightedFiltration a p m) :=
  is_small_bias_restrict_of_bounded ((ha.1 m).sub (ha.1 (m + 1)))
    (ha.2.1.imp fun _ hB μ ↦ tsub_le_self.trans (hB m μ))

theorem is_small_bias_of_profile_slice (ha : IsBoundedDecreasingDigitProfile n a) m : IsSupportedDigitWeight p (restrictToDigitInterval p (a m)) :=
  is_small_bias_restrict_of_bounded (ha.1 m) (ha.2.1.imp fun _ hB ↦ hB m)

theorem small_bias_cone_pairing_property : IsBoxCone {x | Cone (S.small_bias_family n E) x} :=
  ⟨Cone.zero, fun c _ hx ↦ Cone.smul c hx, fun _ hx _ hy ↦ Cone.box hx hy⟩

private theorem partial_digit_mem_cone {γ} {j} (hγ : IsSupportedDigitWeight p γ) (hj : j ≤ n) :
    Cone (S.small_bias_family n E) (S.G γ n j E) :=
  .gen (.inl ⟨_, _, hγ, hj, rfl⟩)

theorem partial_profile_diff_mem_cone {j} (ha : IsBoundedDecreasingDigitProfile j a) {m} (hm : m < n) : Cone (S.small_bias_family n E) (S.G (digitTupleWeightedFiltration a p m) n (m + 1) E) :=
  partial_digit_mem_cone S (is_small_bias_of_profile_difference ha m) hm

theorem prime_power_assembly_mem_cone (ha : IsBoundedDecreasingDigitProfile n a) : Cone (S.small_bias_family n E) (assemblePrimePowerDigitFiltration S n a E) :=
  (small_bias_cone_pairing_property S).finsetBoxFold fun _ hm ↦
    partial_profile_diff_mem_cone S ha (Finset.mem_range.1 hm)

theorem profile_difference_add (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) m :
    restrictToDigitInterval p ((a + b) m - (a + b) (m + 1)) =
      digitTupleWeightedFiltration a p m + digitTupleWeightedFiltration b p m := by
  funext μ
  by_cases h : μ ∈ openDigitInterval p <;>
    simp [digitTupleWeightedFiltration, restrictToDigitInterval, h, ← tsub_add_tsub_comm (ha.2.2.1 m μ) (hb.2.2.1 m μ)]

theorem profile_difference_smul (t : ℝ≥0) m :
    restrictToDigitInterval p ((t • a) m - (t • a) (m + 1)) = t • digitTupleWeightedFiltration a p m := by
  funext μ
  by_cases h : μ ∈ openDigitInterval p <;>
    simp [digitTupleWeightedFiltration, restrictToDigitInterval, h, smul_eq_mul, mul_tsub]

theorem partial_digit_zero_weight j (hj : j ≤ n) (hE : IsLocallyUniform E) : S.G 0 n j E = 0 := by
  simpa using S.partial_digit_weight_smul IsSupportedDigitWeight.inducedConstruction 0 hj hE

section
open Finset

private theorem sum_tail_differences (X : ℕ → ℝ) {n i : ℕ} (hi : i < n) :
    ∑ m ∈ range n, (if i ≤ m then X m - X (m + 1) else 0) = X i - X n := by
  rw [← sum_filter]
  rw [show (range n).filter (i ≤ ·) = Ico i n by ext m; simp [and_comm]]
  simpa only [neg_sub_neg] using sum_Ico_sub (fun j ↦ -X j) hi.le

/-- Products of the terminal differences expand into pairs of consecutive differences, counted once per common index. -/
theorem sum_min_mul_diffs_eq_sum_tail_products (X Y : ℕ → ℝ) n :
    ∑ m ∈ range n, ∑ m' ∈ range n,
        (((min m m' : ℕ) : ℝ) + 1) * ((X m - X (m + 1)) * (Y m' - Y (m' + 1))) =
      ∑ i ∈ range n, (X i - X n) * (Y i - Y n) := by
  conv_rhs =>
    rw [sum_congr rfl fun i hi ↦ by
      rw [← sum_tail_differences X (mem_range.1 hi), ← sum_tail_differences Y (mem_range.1 hi), sum_mul,
        sum_congr rfl fun _ _ ↦ by rw [mul_sum]]]
    rw [sum_comm, sum_congr rfl fun i _ ↦ sum_comm]
  refine sum_congr rfl fun j hj ↦ sum_congr rfl fun k hk ↦ ?_
  have hfilter : (range n).filter (· ≤ min j k) = range (min j k + 1) := by
    ext i
    simp only [mem_filter, mem_range, Nat.lt_succ_iff] at *
    omega
  rw [sum_congr rfl fun i _ ↦ show _ = if i ≤ min j k then
    (X j - X (j + 1)) * (Y k - Y (k + 1)) else 0 by
      by_cases h : i ≤ j <;> by_cases h' : i ≤ k <;> simp [h, h'],
    ← sum_filter, hfilter, sum_const, card_range, nsmul_eq_mul, Nat.cast_succ]

end

theorem integrable_digit_weight {γ} (h : IsDigitWeight p γ) : Integrable (fun μ ↦ (γ μ : ℝ)) (logDigitMeasure p) :=
  IsDigitWeight.integrable_of_moment_or_weight (m := logDigitMeasure p) ProjectorDecomposition.log_measure_compl_interval h

theorem integrable_mul_of_flat_rep {γ γ'} (h : IsDigitWeight p γ) (h' : IsDigitWeight p γ') :
    Integrable (fun μ ↦ (γ μ : ℝ) * γ' μ) (logDigitMeasure p) := by
  simpa using integrable_digit_weight (h.mul h')

theorem coe_profile_diff_eq_sub_restrict (ha : IsBoundedDecreasingDigitProfile n a) m μ :
    (digitTupleWeightedFiltration a p m μ : ℝ) = (restrictToDigitInterval p (a m) μ : ℝ) - restrictToDigitInterval p (a (m + 1)) μ := by
  by_cases h : μ ∈ openDigitInterval p <;>
    simp [digitTupleWeightedFiltration, restrictToDigitInterval, h, NNReal.coe_sub (ha.2.2.1 m μ)]

theorem restrict_profile_at_depth_eq_zero (ha : IsBoundedDecreasingDigitProfile n a) μ : restrictToDigitInterval p (a n) μ = 0 := by
  simp [ha.2.2.2 n le_rfl, restrictToDigitInterval]

theorem is_bounded_decreasing_prefix_profile {γ : ℝ → ℝ≥0} {j : ℕ} (hDigitWeightMeasurable : Measurable γ) (hWeightUniformlyBounded : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B)
    (hj : j ≤ n) : IsBoundedDecreasingDigitProfile n (buildLocalModel j γ) := by
  obtain ⟨B, hB⟩ := hWeightUniformlyBounded
  refine ⟨fun m ↦ ?_, ⟨B, fun m μ ↦ ?_⟩, fun m μ ↦ ?_, fun m hm ↦ ?_⟩ <;>
    unfold buildLocalModel
  · split_ifs <;> first | assumption | exact measurable_const
  · split_ifs <;> first | apply hB | exact zero_le
  · split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · rw [if_neg (by omega)]

theorem prefix_profile_difference_eq_single (γ : ℝ → ℝ≥0) (k m : ℕ) :
    restrictToDigitInterval p (buildLocalModel (k + 1) γ m - buildLocalModel (k + 1) γ (m + 1)) =
      if m = k then restrictToDigitInterval p γ else 0 := by
  simp only [buildLocalModel]
  split_ifs <;> first | omega | simp_all [restrictToDigitInterval]

theorem prime_power_digit_replication_family (ha : IsBoundedDecreasingDigitProfile n a) : IsEquivariantReplicationFamily (assemblePrimePowerDigitFiltration S n a) := by
  refine ⟨fun g E hE ↦ ?_, fun E hE ↦ ((S.small_bias_cone_is_flat hE).2 _ (prime_power_assembly_mem_cone S ha)).1⟩
  simp only [assemblePrimePowerDigitFiltration, smul_finset_box_fold]
  exact finset_box_fold_congr_on fun m hm ↦ (S.lifted_filtration_regular (is_small_bias_of_profile_difference ha m) (Finset.mem_range.1 hm)).eqv g E hE

open Finset in
theorem assemble_prime_power_add (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) (hE : IsLocallyUniform E) :
    assemblePrimePowerDigitFiltration S n (a + b) E = assemblePrimePowerDigitFiltration S n a E ⊞₂ assemblePrimePowerDigitFiltration S n b E := by
  have hK := (S.small_bias_cone_is_flat hE).1
  simp only [assemblePrimePowerDigitFiltration]
  rw [← hK.finset_box_fold_pointwise_box (fun m hm ↦ partial_profile_diff_mem_cone S ha (mem_range.1 hm))
    (fun m hm ↦ partial_profile_diff_mem_cone S hb (mem_range.1 hm))]
  refine finset_box_fold_congr_on fun m hm ↦ ?_
  rw [profile_difference_add ha hb m]
  exact S.partial_digit_weight_add (is_small_bias_of_profile_difference ha m) (is_small_bias_of_profile_difference hb m) (mem_range.1 hm) hE

theorem assemble_prime_power_smul (ha : IsBoundedDecreasingDigitProfile n a) (t : ℝ≥0) (hE : IsLocallyUniform E) : assemblePrimePowerDigitFiltration S n (t • a) E = t • assemblePrimePowerDigitFiltration S n a E := by
  simp only [assemblePrimePowerDigitFiltration, smul_box_fold_finset]
  refine finset_box_fold_congr_on fun m hm ↦ ?_
  rw [profile_difference_smul t m]
  exact S.partial_digit_weight_smul (is_small_bias_of_profile_difference ha m) t (Finset.mem_range.1 hm) hE

theorem assemble_prime_power_zero_profile (hE : IsLocallyUniform E) : assemblePrimePowerDigitFiltration S n 0 E = 0 := by
  refine finset_box_fold_eq_zero fun m hm ↦ ?_
  simpa [restrictToDigitInterval] using partial_digit_zero_weight S (m + 1) (Finset.mem_range.1 hm) hE

open Finset in
/-- The pairing of two assemblies with a common uniform residue variable equals the sum of the corresponding digit pairings. -/
theorem pairing_assemble_prime_power (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) (hE : IsLocallyUniform E) :
    conePairing (assemblePrimePowerDigitFiltration S n a E) (assemblePrimePowerDigitFiltration S n b E) = limitTowerPairing p n a b := by
  have hK := (S.small_bias_cone_is_flat hE).1
  have haK := fun m (hm : m ∈ range n) ↦ partial_profile_diff_mem_cone S (n := n) (E := E) ha (mem_range.1 hm)
  have hbK := fun m (hm : m ∈ range n) ↦ partial_profile_diff_mem_cone S (n := n) (E := E) hb (mem_range.1 hm)
  conv in assemblePrimePowerDigitFiltration S n b E => unfold assemblePrimePowerDigitFiltration
  rw [hK.pairing_finset_box_fold (prime_power_assembly_mem_cone S ha) hbK]
  rw [sum_congr rfl fun j hj ↦ by
    rw [cone_pairing_comm, assemblePrimePowerDigitFiltration, hK.pairing_finset_box_fold (hbK j hj) haK,
      sum_congr rfl fun i hi ↦ S.gram _ _ n _ _ E (is_small_bias_of_profile_difference hb j)
        (is_small_bias_of_profile_difference ha i) (mem_range.1 hj) (mem_range.1 hi) hE]]
  simp only [digitWeightPairing, limitTowerPairing]
  rw [← integral_finsetSum _ (fun i _ ↦ integrable_mul_of_flat_rep (is_small_bias_of_profile_slice ha i).1 (is_small_bias_of_profile_slice hb i).1)]
  simp_rw [← integral_const_mul]
  have hg (j i : ℕ) := (integrable_mul_of_flat_rep (is_small_bias_of_profile_difference (p := p) hb j).1
    (is_small_bias_of_profile_difference (p := p) ha i).1).const_mul (min (j + 1) (i + 1) : ℕ)
  rw [sum_congr rfl fun j _ ↦ (integral_finsetSum _ fun i _ ↦ hg j i).symm,
    ← integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦ hg j i]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ ↦ ?_)
  simpa only [coe_profile_diff_eq_sub_restrict ha, coe_profile_diff_eq_sub_restrict hb,
    restrict_profile_at_depth_eq_zero ha, restrict_profile_at_depth_eq_zero hb, NNReal.coe_zero, sub_zero,
    Nat.succ_min_succ, Nat.cast_succ, mul_comm (restrictToDigitInterval p (b _) μ : ℝ)] using
    sum_min_mul_diffs_eq_sum_tail_products (fun i ↦ (restrictToDigitInterval p (b i) μ : ℝ))
      (fun i ↦ (restrictToDigitInterval p (a i) μ : ℝ)) n

open Finset in
/-- Digit assembly with a shared uniform residue variable has squared distance given by the sum of the digit profile distances. -/
theorem dist_sq_assemble_prime_power (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) (hE : IsLocallyUniform E) :
    dist (assemblePrimePowerDigitFiltration S n a E) (assemblePrimePowerDigitFiltration S n b E) ^ 2 = submoduleDimensionGap p n a b := by
  rw [dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, ← cone_pairing_self, pairing_assemble_prime_power S ha ha hE, pairing_assemble_prime_power S hb hb hE, pairing_assemble_prime_power S ha hb hE]
  simp only [limitTowerPairing, submoduleDimensionGap]
  rw [sum_congr rfl fun i _ ↦ digit_weight_dist_sq_eq_pairings (is_small_bias_of_profile_slice ha i).1 (is_small_bias_of_profile_slice hb i).1]
  simp only [sum_add_distrib, sum_sub_distrib, mul_sum]

theorem assemble_prime_power_unit_mul (ha : IsBoundedDecreasingDigitProfile n a) (β : (ZMod (p ^ n))ˣ) (hE : IsLocallyUniform E) :
    assemblePrimePowerDigitFiltration S n a (fun ω ↦ β * E ω) = assemblePrimePowerDigitFiltration S n a E := by
  simp only [assemblePrimePowerDigitFiltration]
  exact finset_box_fold_congr_on fun m hm ↦ S.lifted_level_unit_invariant (j := m + 1) (is_small_bias_of_profile_difference ha m) (Finset.mem_range.1 hm) β hE

theorem assemble_prime_power_neg (ha : IsBoundedDecreasingDigitProfile n a) (hE : IsLocallyUniform E) : assemblePrimePowerDigitFiltration S n a (fun ω ↦ -E ω) = assemblePrimePowerDigitFiltration S n a E := by
  simpa using assemble_prime_power_unit_mul S ha (-1) hE

/-- If the profile ends at a smaller depth, the assembly is fixed over and equal to the assembly of the reduced residue. -/
theorem assemble_prime_power_eq_reduction {j : ℕ} (ha : IsBoundedDecreasingDigitProfile j a) (hj : j ≤ n) (hE : IsLocallyUniform E) :
    IsFixedOverVariable (reducedSubspaceHom p j ∘ E) (assemblePrimePowerDigitFiltration S n a E) ∧ assemblePrimePowerDigitFiltration S n a E = assemblePrimePowerDigitFiltration S j a (reducedSubspaceHom p j ∘ E) := by
  have hPointwiseCompatibility := PrimePowerLiftAssembly.lower_truncation_uniform hj hE
  have e : assemblePrimePowerDigitFiltration S n a E = assemblePrimePowerDigitFiltration S j a (reducedSubspaceHom p j ∘ E) := by
    rw [assemblePrimePowerDigitFiltration, DigitCombination.finset_box_range_eq_of_tail_zero (S.small_bias_cone_is_flat hE).1 hj
      (fun m hm ↦ partial_profile_diff_mem_cone S ha (hm.trans_le hj))]
    · refine finset_box_fold_congr_on fun m hm ↦ ?_
      rw [← S.lift_partial_digit_filtration (Finset.mem_range.1 hm) hj]
    · intro m hm hmn
      simpa [digitTupleWeightedFiltration, restrictToDigitInterval, ha.2.2.2 m hm,
        ha.2.2.2 (m + 1) (by omega)] using partial_digit_zero_weight S (m + 1) hmn hE
  refine ⟨?_, e⟩
  rw [e]
  exact ((S.small_bias_cone_is_flat hPointwiseCompatibility).2 _ (prime_power_assembly_mem_cone S ha)).2

open Finset in
theorem assemble_prefix_eq_partial_digit {γ : ℝ → ℝ≥0} {j : ℕ} (hDigitWeightMeasurable : Measurable γ) (hWeightUniformlyBounded : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) (hj : j ≤ n)
    (hE : IsLocallyUniform E) :
    assemblePrimePowerDigitFiltration S n (buildLocalModel j γ) E = S.G (restrictToDigitInterval p γ) n j E := by
  have hst := is_bounded_decreasing_prefix_profile (n := n) hDigitWeightMeasurable hWeightUniformlyBounded hj
  rcases j with _ | k
  · rw [S.lifted_level_zero (is_small_bias_restrict_of_bounded hDigitWeightMeasurable hWeightUniformlyBounded) hE,
      show buildLocalModel 0 γ = 0 by funext m; simp [buildLocalModel],
      assemble_prime_power_zero_profile S hE]
  · rw [assemblePrimePowerDigitFiltration, (S.small_bias_cone_is_flat hE).1.finset_box_fold_eq_of_unique_nonzero (mem_range.2 hj) (partial_profile_diff_mem_cone S hst hj)]
    · rw [prefix_profile_difference_eq_single, if_pos rfl]
    · intro m hm hk
      rw [prefix_profile_difference_eq_single, if_neg hk]
      exact partial_digit_zero_weight S _ (mem_range.1 hm) hE

open Finset in
theorem assemble_eq_single_digit_of_tail_zero (ha : IsBoundedDecreasingDigitProfile n a) (h1 : a 1 = 0) (hn : 1 ≤ n) (hE : IsLocallyUniform E) :
    assemblePrimePowerDigitFiltration S n a E = D.specialFiberSingleDigitFiltration (restrictToDigitInterval p (a 0)) (zmodBaseDigit p 0 ∘ E) := by
  have hU := PrimePowerLiftAssembly.lower_truncation_uniform hn hE
  have ha' : a = buildLocalModel 1 (a 0) := by
    funext m μ
    by_cases hm : m = 0
    · simp [hm, buildLocalModel]
    · have h := antitone_nat_of_succ_le (f := fun i ↦ a i μ) (fun i ↦ ha.2.2.1 i μ) (show 1 ≤ m by omega)
      simp only [h1, Pi.zero_apply] at h
      simpa [buildLocalModel, show ¬ m < 1 by omega] using le_antisymm h zero_le
  conv_lhs => rw [ha']
  rw [assemble_prefix_eq_partial_digit S (ha.1 0) (ha.2.1.imp fun _ hB ↦ hB 0) hn hE]
  have h := S.tendsto_of_approximation _ 1 (reducedSubspaceHom p 1 ∘ E)
    (is_small_bias_of_profile_slice ha 0) hU
  have hX : truncationSumFiltration W 1 (reducedSubspaceHom p 1 ∘ E) = 0 := by
    simp only [truncationSumFiltration, range_one, finset_box_fold_singleton]
    haveI : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    rw [show reducedSubspaceHom p 0 ∘ (reducedSubspaceHom p 1 ∘ E) = fun _ ↦ (0 : ZMod (p ^ 0)) from funext fun _ ↦ Subsingleton.elim _ _]
    exact partitionFiltration_const _
  rw [hX, ray_equiv_zero_iff_eq] at h
  change S.Z (restrictToDigitInterval p (a 0)) 1 (reducedSubspaceHom p 1 ∘ E) = _
  rw [h]
  simp only [weightedDigitFiltration, range_one, finset_box_fold_singleton]
  congr 1
  funext ω
  simp only [Function.comp, zmodBaseDigit, reducedSubspaceHom, pow_zero, Nat.div_one, ZMod.val_natCast]
  rw [pow_one, ZMod.natCast_mod]

open Set in
private theorem full_level_unit_eq_partition (hE : IsLocallyUniform E) :
    S.G (openDigitIntervalIndicator p) n n E = kernelPartitionFiltration W E := by
  have hI : ∀ᵐ μ ∂logDigitMeasure p, μ ∈ Ico (1 : ℝ) p := by
    simpa using measure_eq_zero_iff_ae_notMem.1 ProjectorDecomposition.log_measure_compl_interval
  have h0 : cellGradeComplement D n E = 0 := by
    rw [DigitFiltrationSynthesis.cellGradeComplement, ← FiniteDigitModels.weighted_digit_filtration_zero D hE]
    refine DigitFiltrations.finset_box_fold_congr_on fun i hi ↦
      D.congr (WeightedDigitAssembly.isDigitWeight_one.subtractProfiles is_supported_digit_weight_open_indicator.1.1)
        WeightedDigitAssembly.isDigitWeight_zero (hE.comp (equal_fiber_sizes_base_digit (Finset.mem_range.1 hi))) ?_
    rw [D.digit_measure_eq_logDigitMeasure (by have := S.seven_le_prime; omega)]
    filter_upwards [hI, ProjectorDecomposition.ae_not_mem_countable_log_measure (countable_singleton (1 : ℝ))] with μ hμ hμ'
    have hμ'' : μ ∈ openDigitInterval p :=
      ⟨lt_of_le_of_ne hμ.1 (by simpa [eq_comm] using hμ'), hμ.2⟩
    simp [openDigitIntervalIndicator, hμ'']
  simpa only [h0, box_zero_right] using S.full_digit_box_complement_eq_partition hE

private theorem assemble_const_prefix_eq_smul_partition (r : ℝ≥0) {j : ℕ} (hj : j ≤ n)
    (hE : IsLocallyUniform E) :
    assemblePrimePowerDigitFiltration S n (buildLocalModel j fun _ ↦ r) E =
      r • kernelPartitionFiltration W (reducedSubspaceHom p j ∘ E) := by
  rw [assemble_prefix_eq_partial_digit S measurable_const ⟨r, fun _ ↦ le_rfl⟩ hj hE]
  rw [show restrictToDigitInterval p (fun _ ↦ r) = r • openDigitIntervalIndicator p by
    funext μ
    by_cases h : μ ∈ openDigitInterval p <;> simp [restrictToDigitInterval, openDigitIntervalIndicator, h],
    S.partial_digit_weight_smul is_supported_digit_weight_open_indicator r hj hE,
    ← S.lift_partial_digit_filtration le_rfl hj]
  exact congrArg (r • ·) (full_level_unit_eq_partition S (PrimePowerLiftAssembly.lower_truncation_uniform hj hE))

open Set in
theorem assemble_unit_prefix_eq_partition (hW : HasExplicitDigitIntervalCriteria) {j : ℕ} (hj : j ≤ n) (hE : IsLocallyUniform E) :
    assemblePrimePowerDigitFiltration S n (buildLocalModel j 1) E = kernelPartitionFiltration W (reducedSubspaceHom p j ∘ E) := by
  simpa only [Pi.one_def, one_smul] using assemble_const_prefix_eq_smul_partition S 1 hj hE

open Finset in
theorem pairing_partition_eq_total_valuation (ha : IsBoundedDecreasingDigitProfile n a) (hE : IsLocallyUniform E) : conePairing (kernelPartitionFiltration W E) (assemblePrimePowerDigitFiltration S n a E) = totalValuation p n a := by
  have hs := is_bounded_decreasing_prefix_profile (γ := 1) measurable_const ⟨1, fun _ ↦ le_rfl⟩ (le_rfl (a := n))
  have e : assemblePrimePowerDigitFiltration S n (buildLocalModel n 1) E = kernelPartitionFiltration W E := by
    simpa only [Pi.one_def, one_smul, Function.comp_def, zmod_truncate_same_exponent] using
      assemble_const_prefix_eq_smul_partition S 1 le_rfl hE
  rw [← e, pairing_assemble_prime_power S hs ha hE, limitTowerPairing, totalValuation]
  refine sum_congr rfl fun i hi ↦ ?_
  simp only [buildLocalModel, if_pos (mem_range.1 hi), digitWeightPairing, digitWeightMass]
  refine integral_congr_ae (.of_forall fun μ ↦ ?_)
  by_cases h : μ ∈ openDigitInterval p <;> simp [restrictToDigitInterval, h]

/-- Pairing the assembled filtration with the partition of the residue and an independent variable gives the total profile valuation. -/
theorem pairing_joint_partition_eq_valuation {Δ : Type} {Z : DigitSampleSpace → Δ} (ha : IsBoundedDecreasingDigitProfile n a) (hE : IsLocallyUniform E) (integerNodeProjectiveConv : Indep E Z) :
    conePairing (kernelPartitionFiltration W (commonRefinement E Z)) (assemblePrimePowerDigitFiltration S n a E) = totalValuation p n a := by
  have hx := ((S.small_bias_cone_is_flat hE).2 _ (prime_power_assembly_mem_cone S ha)).2
  have hZ := integerNodeProjectiveConv.2.1
  rw [(partition_joint_eq_box_of_indep integerNodeProjectiveConv).1, cone_box_comm,
    DigitCombination.pairing_box_right_of_indep integerNodeProjectiveConv.symm
      (partitionFiltration_replication_bound hZ) (partitionFiltration_fixed_by_stabilizer hZ)
      (partitionFiltration_fixed_by_stabilizer hE.1) hx,
    pairing_partition_eq_total_valuation S ha hE]

theorem assembled_pairing_nonneg (ha : IsBoundedDecreasingDigitProfile n a) (hE : IsLocallyUniform E) {u : W.M.F} (hu : IsFixedOverFiniteDigits u) : 0 ≤ conePairing (assemblePrimePowerDigitFiltration S n a E) u := by
  rw [cone_pairing_comm]
  refine le_trans ?_ (pairing_finset_box_fold u _ _)
  refine Finset.sum_nonneg fun m hm ↦ ?_
  rw [cone_pairing_comm]
  have hj := Finset.mem_range.1 hm
  have hd := is_small_bias_of_profile_difference (p := p) ha m
  exact pairing_invariant_nonneg_of_self_le (S.lifted_filtration_regular hd hj)
    (S.lifted_levels_monotone hd hd le_rfl le_rfl hj) hE hu

end ShuktaAnalysis.Cone
end
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone.Order.IntervalOverlap

/-- Computes the overlap length of two nonnegative intervals by subtracting the larger lower endpoint from the smaller upper endpoint. -/
def intervalOverlapLength (x y s t : ℝ≥0) := min y t - max x s

open NNReal in
theorem coe_overlap_eq_sub_min_sub {x y s t} (hst : s ≤ t) :
    (intervalOverlapLength x y s t : ℝ) = ((min y t - x : ℝ≥0) : ℝ) - ((min y s - x : ℝ≥0) : ℝ) := by
  simp only [intervalOverlapLength, coe_sub_def, coe_min, coe_max]
  have hst' := coe_le_coe.2 hst
  have hx := x.2
  have hs := s.2
  simp only [max_def, min_def]
  split_ifs <;> linarith

open Finset in
/-- The overlaps with consecutive intervals of a descending sequence partition the length of the given interval. -/
theorem sum_overlap_length_right {u v : ℕ → ℝ≥0} (hu : Antitone u) (statusFlagWeight : Antitone v) (h0 : u 0 = v 0) {N}
    (hN : v N = 0) j :
    ∑ j' ∈ range N, intervalOverlapLength (u (j + 1)) (u j) (v (j' + 1)) (v j') = u j - u (j + 1) := by
  apply NNReal.coe_injective
  rw [NNReal.coe_sum, sum_congr rfl fun j' _ ↦ coe_overlap_eq_sub_min_sub (statusFlagWeight (Nat.le_succ j')),
    sum_range_sub' (fun k ↦ ((min (u j) (v k) - u (j + 1) : ℝ≥0) : ℝ)) N, hN, ← h0,
    min_eq_left (hu (Nat.zero_le j))]
  simp

end ShuktaAnalysis.Cone.Order.IntervalOverlap
end
end
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone.Order
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space DigitFiltrations.FiniteDigitModels

section Flat
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {𝒦 : Set X}

theorem finset_box_mem_flat_subcone (h : IsFlatSubcone 𝒦) {σ} {s} {u : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    finsetBoxFold s u ∈ 𝒦 :=
  h.finset_box_fold_mem_cone hu

open Finset in
theorem finset_box_range_succ_head (h : IsFlatSubcone 𝒦) {g : ℕ → X} n (hg : ∀ i, i ≤ n → g i ∈ 𝒦) :
    finsetBoxFold (range (n + 1)) g = g 0 ⊞₂ finsetBoxFold (range n) fun m ↦ g (m + 1) :=
  DigitCombination.finset_box_range_succ_head h fun i hi ↦ hg i (Nat.lt_succ_iff.1 hi)

/-- Nested finite box convolutions can be interchanged when all entries lie in a common flat subcone. -/
theorem finset_box_comm_of_mem_flat (h : IsFlatSubcone 𝒦) {ι κ} [DecidableEq ι] s t
    {f : ι → κ → X} (hf : ∀ i ∈ s, ∀ j ∈ t, f i j ∈ 𝒦) :
    (finsetBoxFold s fun i ↦ finsetBoxFold t (f i)) = finsetBoxFold t fun j ↦ finsetBoxFold s fun i ↦ f i j := by
  induction s using Finset.induction_on with
  | empty =>
    rw [DigitFiltrations.finset_box_fold_empty]
    exact (finset_box_fold_eq_zero fun j _ ↦ DigitFiltrations.finset_box_fold_empty _).symm
  | insert a s ha ih =>
    have hf' := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha' := hf a (Finset.mem_insert_self a s)
    rw [finset_box_fold_insert_of_mem_cone h ha fun i hi ↦ finset_box_mem_flat_subcone h fun j hj ↦ hf i hi j hj, ih hf',
      FiniteDigitModels.finset_box_fold_pointwise_box h ha' fun j hj ↦ finset_box_mem_flat_subcone h fun i hi ↦ hf' i hi j hj]
    exact DigitFiltrations.finset_box_fold_congr_on fun j hj ↦ (finset_box_fold_insert_of_mem_cone h ha fun i hi ↦ hf i hi j hj).symm

end Flat

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}

theorem weighted_basis_pair_mem_of_unit_pairs {A B : DigitSampleSpace → ZMod (p ^ n)} (h : IsLocallyUniform (commonRefinement A B)) :
    ∃ ℒ : Set W.M.F, IsFlatSubcone ℒ ∧ (∀ x, Cone (S.small_bias_family n A) x → x ∈ ℒ) ∧ ∀ x, Cone (S.small_bias_family n B) x → x ∈ ℒ := by
  obtain ⟨ℒ, hCommonFlatSubcone, hmem, -⟩ := S.exists_flat_cone_orthogonal_digit_parts (IsLocallyUniform.uniform_fin_two_tuple_of_pair h)
  exact ⟨ℒ, hCommonFlatSubcone, fun x hx ↦ hmem 0 x hx, fun x hx ↦ hmem 1 x hx⟩

open WeightedDigitAssembly in
/-- A pointwise shear relation extends to finite box convolutions in the small-bias cones. -/
theorem graded_shift_finset_box {κ : ZMod (p ^ n)} {ι} s {x y : ι → PrimePowerFiltration W n}
    (hx : ∀ i ∈ s, ∀ E, IsLocallyUniform E → Cone (S.small_bias_family n E) (x i E))
    (hy : ∀ i ∈ s, ∀ E, IsLocallyUniform E → Cone (S.small_bias_family n E) (y i E))
    (h : ∀ i ∈ s, IsPrimePowerShearCompatible κ (x i) (y i)) :
    IsPrimePowerShearCompatible κ (fun E ↦ finsetBoxFold s fun i ↦ x i E) fun E ↦ finsetBoxFold s fun i ↦ y i E := by
  intro E F hE
  have hU := joint_uniform_add_smul_fst_keep_snd hE κ
  obtain ⟨_, K, hxU, hyU⟩ := weighted_basis_pair_mem_of_unit_pairs S hU
  obtain ⟨_, L, hxE, hyE⟩ := weighted_basis_pair_mem_of_unit_pairs S hE
  rw [← K.finset_box_fold_pointwise_box (fun i hi ↦ hxU _ (hx i hi _ hU.joint_uniform_fst))
      (fun i hi ↦ hyU _ (hy i hi F hE.snd)),
    ← L.finset_box_fold_pointwise_box (fun i hi ↦ hxE _ (hx i hi E hE.joint_uniform_fst))
      (fun i hi ↦ hyE _ (hy i hi F hE.snd))]
  exact DigitFiltrations.finset_box_fold_congr_on fun i hi ↦ h i hi E F hE

/-- Pads a restricted digit profile with the maximum of the two initial values and shifts its remaining indices by one. -/
def paddedDigitProfile (p : ℕ) (a c : ℕ → ℝ → ℝ≥0) j μ :=
  if j = 0 then max (restrictToDigitInterval p (a 0) μ) (restrictToDigitInterval p (c 0) μ) else restrictToDigitInterval p (a (j - 1)) μ

/-- Computes the interval overlap between layers of two padded digit profiles. -/
def digitProfileOverlap (p : ℕ) (a c : ℕ → ℝ → ℝ≥0) j j' μ :=
  IntervalOverlap.intervalOverlapLength (paddedDigitProfile p a c (j + 1) μ) (paddedDigitProfile p a c j μ) (paddedDigitProfile p c a (j' + 1) μ) (paddedDigitProfile p c a j' μ)

variable {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

open Classical in
theorem restrict_digit_interval_apply f μ : restrictToDigitInterval p f μ = if μ ∈ openDigitInterval p then f μ else 0 := by
  simp [restrictToDigitInterval, Set.indicator_apply]

theorem digit_profile_slice_antitone (ha : IsBoundedDecreasingDigitProfile n a) μ : Antitone fun m ↦ a m μ :=
  antitone_nat_of_succ_le fun m ↦ ha.2.2.1 m μ

theorem antitone_padded_digit_profile (ha : IsBoundedDecreasingDigitProfile n a) μ : Antitone fun j ↦ paddedDigitProfile p a c j μ := by
  refine antitone_nat_of_succ_le fun j ↦ ?_
  rcases j with _ | j
  · simp [paddedDigitProfile]
  · simpa [paddedDigitProfile, restrictToDigitInterval] using Set.indicator_le_indicator (s := openDigitInterval p) (ha.2.2.1 j μ)

theorem padded_profile_at_depth_succ (ha : IsBoundedDecreasingDigitProfile n a) μ : paddedDigitProfile p a c (n + 1) μ = 0 := by
  simp [paddedDigitProfile, ha.2.2.2 n le_rfl, restrict_digit_interval_apply]

theorem padded_digit_profile_zero_comm (μ : ℝ) : paddedDigitProfile p a c 0 μ = paddedDigitProfile p c a 0 μ := by
  simp [paddedDigitProfile, max_comm]

/-- Each row of profile interval overlaps sums to the corresponding restricted consecutive difference of the first profile. -/
theorem sum_profile_overlap_row (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) m :
    restrictToDigitInterval p (a m - a (m + 1)) = ∑ j' ∈ Finset.range (n + 1), digitProfileOverlap p a c (m + 1) j' := by
  funext μ
  rw [Finset.sum_apply]
  simp only [digitProfileOverlap]
  rw [IntervalOverlap.sum_overlap_length_right (antitone_padded_digit_profile ha μ) (antitone_padded_digit_profile hc μ) (padded_digit_profile_zero_comm μ) (padded_profile_at_depth_succ hc μ)]
  by_cases h : μ ∈ openDigitInterval p <;> simp [paddedDigitProfile, restrict_digit_interval_apply, h]

/-- Each column of profile interval overlaps sums to the corresponding restricted consecutive difference of the second profile. -/
theorem sum_profile_overlap_col (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) m' :
    restrictToDigitInterval p (c m' - c (m' + 1)) = ∑ j ∈ Finset.range (n + 1), digitProfileOverlap p a c j (m' + 1) := by
  rw [sum_profile_overlap_row hc ha m']
  exact Finset.sum_congr rfl fun j _ ↦ funext fun μ ↦ by
    simp only [digitProfileOverlap, IntervalOverlap.intervalOverlapLength, min_comm, max_comm]

theorem profile_overlap_eq_zero_of_index_gap (ha : IsBoundedDecreasingDigitProfile n a) {i} (h : ∀ m, ∀ μ ∈ openDigitInterval p, a (m + i) μ ≤ c m μ) {j j'}
    (hSelectedIndex : j' + i < j) : digitProfileOverlap p a c j j' = 0 := by
  funext μ
  unfold digitProfileOverlap IntervalOverlap.intervalOverlapLength
  refine tsub_eq_zero_of_le ((min_le_left _ _).trans (le_trans ?_ (le_max_right _ _)))
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [paddedDigitProfile, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  exact Set.indicator_le_indicator' fun hμ ↦
    (digit_profile_slice_antitone ha μ (by omega : j' + i ≤ k)).trans (h j' μ hμ)

theorem cut_le_defining_term f μ : restrictToDigitInterval p f μ ≤ f μ :=
  Set.indicator_le_self _ _ _

theorem measurable_padded_digit_profile (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) j :
    Measurable (paddedDigitProfile p a c j) := by
  have hm {d} (hd : IsBoundedDecreasingDigitProfile n d) k :=
    (is_small_bias_of_profile_slice (p := p) hd k).1.1
  unfold paddedDigitProfile
  split_ifs with h
  · exact (hm ha 0).max (hm hc 0)
  · exact hm ha (j - 1)

theorem is_small_bias_profile_overlap (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) j j' : IsSupportedDigitWeight p (digitProfileOverlap p a c j j') := by
  obtain ⟨A, hA⟩ := ha.2.1
  obtain ⟨C, hC⟩ := hc.2.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact ((measurable_padded_digit_profile ha hc j).min (measurable_padded_digit_profile hc ha j')).sub
      ((measurable_padded_digit_profile ha hc (j + 1)).max (measurable_padded_digit_profile hc ha (j' + 1)))
  · refine ⟨max A C, ?_⟩
    rintro _ ⟨μ, -, rfl⟩
    calc digitProfileOverlap p a c j j' μ ≤ paddedDigitProfile p a c j μ := tsub_le_self.trans (min_le_left _ _)
      _ ≤ paddedDigitProfile p a c 0 μ := antitone_padded_digit_profile ha μ (Nat.zero_le j)
      _ ≤ max A C := by
        simp only [paddedDigitProfile, if_true]
        exact max_le_max ((cut_le_defining_term _ μ).trans (hA 0 μ)) ((cut_le_defining_term _ μ).trans (hC 0 μ))
  · intro μ hμ
    simp [digitProfileOverlap, paddedDigitProfile, restrict_digit_interval_apply, hμ, IntervalOverlap.intervalOverlapLength]

open Finset in
private theorem assemble_overlap_rows {a : ℕ → ℝ → ℝ≥0}
    {E : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform E)
    {γ : ℕ → ℕ → ℝ → ℝ≥0} (hγ : ∀ j k, IsSupportedDigitWeight p (γ j k))
    (hrow : ∀ m, restrictToDigitInterval p (a m - a (m + 1)) = ∑ k ∈ range (n + 1), γ (m + 1) k) :
    (finsetBoxFold (range (n + 1)) fun j ↦ finsetBoxFold (range (n + 1)) fun k ↦ S.G (γ j k) n j E) =
      assemblePrimePowerDigitFiltration S n a E := by
  rw [finset_box_range_succ_head (S.small_bias_cone_is_flat hE).1 _ fun j hj ↦
    (S.small_bias_cone_is_flat hE).1.finset_box_fold_mem_cone fun k _ ↦ partial_digit_mem_cone S (hγ j k) hj]
  rw [finset_box_fold_eq_zero (u := fun k ↦ S.G (γ 0 k) n 0 E) fun k _ ↦ S.lifted_level_zero (hγ _ _) hE,
    box_zero_left, assemblePrimePowerDigitFiltration]
  exact DigitFiltrations.finset_box_fold_congr_on fun m hm ↦ by
    rw [hrow, S.partial_digit_finset_sum_eq_box (fun k _ ↦ hγ _ k) (mem_range.1 hm) hE]

open Finset WeightedDigitAssembly in
/-- Shifted pointwise domination of bounded digit profiles gives a graded shift relation with multiplier divisible by the prescribed prime power. -/
theorem graded_shift_of_profile_dominance (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (i : Fin 2) (h : ∀ m, ∀ μ ∈ openDigitInterval p, a (m + i) μ ≤ c m μ)
    (χ : ZMod (p ^ n)) : IsPrimePowerShearCompatible ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (assemblePrimePowerDigitFiltration S n a) (assemblePrimePowerDigitFiltration S n c) := by
  let γ := digitProfileOverlap p a c
  have hγ := is_small_bias_profile_overlap (p := p) ha hc
  have level {j} (hj : j ∈ range (n + 1)) : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have gen {j k l} (hl : l ≤ n) (E : DigitSampleSpace → ZMod (p ^ n)) :
      Cone (S.small_bias_family n E) (S.G (γ j k) n l E) := partial_digit_mem_cone S (hγ j k) hl
  refine IsPrimePowerShearCompatible.congr (graded_shift_finset_box S (range (n + 1))
    (x := fun j E ↦ finsetBoxFold (range (n + 1)) fun k ↦ S.G (γ j k) n j E)
    (y := fun j E ↦ finsetBoxFold (range (n + 1)) fun k ↦ S.G (γ j k) n k E)
    (fun j hj E hE ↦ (S.small_bias_cone_is_flat hE).1.finset_box_fold_mem_cone fun k _ ↦ gen (level hj) E)
    (fun j _ E hE ↦ (S.small_bias_cone_is_flat hE).1.finset_box_fold_mem_cone fun k hk ↦ gen (level hk) E)
    fun j hj ↦ graded_shift_finset_box S (range (n + 1))
      (fun k _ E _ ↦ gen (j := j) (k := k) (level hj) E)
      (fun k hk E _ ↦ gen (j := j) (k := k) (level hk) E) fun k hk ↦ ?_) ?_ ?_
  · by_cases hle : j ≤ k + i
    · exact (S.sh (γ j k) n j k i (hγ j k) (level hj) (level hk) hle).mul χ
    · have hz : γ j k = 0 := profile_overlap_eq_zero_of_index_gap ha h (Nat.lt_of_not_ge hle)
      rw [hz]
      intro E F hE
      rw [partial_digit_zero_weight S j (level hj) (joint_uniform_add_smul_fst_keep_snd hE _).joint_uniform_fst,
        partial_digit_zero_weight S j (level hj) hE.joint_uniform_fst,
        partial_digit_zero_weight S k (level hk) hE.snd]
  · exact fun E hE ↦ (assemble_overlap_rows S hE hγ (sum_profile_overlap_row ha hc)).symm
  · intro E hE
    rw [finset_box_comm_of_mem_flat (S.small_bias_cone_is_flat hE).1 _ _
      fun j _ k hk ↦ gen (level hk) E]
    exact (assemble_overlap_rows S hE (fun k j ↦ hγ j k) (sum_profile_overlap_col ha hc)).symm

theorem is_small_bias_restrict_of_bounded {f : ℝ → ℝ≥0} (hf : Measurable f) (hb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) : IsSupportedDigitWeight p (restrictToDigitInterval p f) :=
  Cone.is_small_bias_restrict_of_bounded hf hb

open ZMod in
theorem is_unit_sub_of_distinct_residues {v w : ZMod p} (h : v ≠ w) : IsUnit ((w.val : ZMod (p ^ n)) - (v.val : ZMod (p ^ n))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact isUnit_of_subsingleton _
  · let x : ZMod (p ^ n) := (w.val : ZMod (p ^ n)) - (v.val : ZMod (p ^ n))
    change IsUnit x
    have hx : (x.val : ZMod p) = w - v := by
      rw [← cast_eq_val, ← castHom_apply (h := dvd_pow_self p hn.ne')]
      dsimp only [x]
      rw [map_sub, map_natCast, map_natCast, natCast_zmod_val, natCast_zmod_val]
    rw [← natCast_zmod_val x, isUnit_natCast_iff_not_dvd_pow Fact.out hn]
    intro hd
    exact (sub_ne_zero.2 h.symm) (hx.symm.trans ((natCast_eq_zero_iff _ _).2 hd))

/-- Distinct projective indices give a coordinate change expressing one residue as a unit multiple of the complementary coordinate plus a multiple of the original. -/
theorem exists_unit_projective_coordinate_change {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} {v w : OnePoint (ZMod p)} (hvw : v ≠ w) :
    ∃ (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)),
      projectiveLinearDigit E₁ E₂ w = fun ω ↦ β * projectiveComplementDigit E₁ E₂ v ω + χ * projectiveLinearDigit E₁ E₂ v ω := by
  rcases v with _ | v <;> rcases w with _ | w
  · exact absurd rfl hvw
  · exact ⟨1, (w.val : ZMod (p ^ n)), by funext ω; simp [projectiveLinearDigit, projectiveComplementDigit]⟩
  · exact ⟨1, 0, by funext ω; simp [projectiveLinearDigit, projectiveComplementDigit]⟩
  · have hSideCondition : v ≠ w := fun h ↦ hvw (h ▸ rfl)
    refine ⟨(is_unit_sub_of_distinct_residues (n := n) hSideCondition).unit, 1, ?_⟩
    funext ω
    simp only [projectiveLinearDigit, projectiveComplementDigit, IsUnit.unit_spec]
    ring

end ShuktaAnalysis.Cone.Order
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D)
  {n} {a b c e : ℕ → ℝ → ℝ≥0} {E : DigitSampleSpace → ZMod (p ^ n)}

/-- Pointwise profile domination on the digit interval gives order domination of the assembled filtrations. -/
theorem assemble_mono_of_digit_interval_le (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) (h : ∀ i, ∀ μ ∈ openDigitInterval p, a i μ ≤ b i μ) :
    Le (assemblePrimePowerDigitFiltration S n a) (assemblePrimePowerDigitFiltration S n b) := by
  have hs := Order.graded_shift_of_profile_dominance S ha hb 0 (fun m μ hμ ↦ by simpa using h m μ hμ) 1
  simp only [Fin.val_zero, pow_zero, mul_one] at hs
  exact WeightedDigitAssembly.shear_compatible_one_iff_le.1 hs

/-- A bound on the first digit weight gives an order bound by the corresponding multiple of the partition filtration. -/
theorem assemble_le_smul_partition (ha : IsBoundedDecreasingDigitProfile n a) {ϱ : ℝ≥0} (h : ∀ μ ∈ openDigitInterval p, a 0 μ ≤ ϱ) :
    Le (assemblePrimePowerDigitFiltration S n a) fun E ↦ ϱ • kernelPartitionFiltration W E := by
  have hc := is_bounded_decreasing_prefix_profile (γ := fun _ ↦ ϱ) measurable_const ⟨ϱ, fun _ ↦ le_rfl⟩ (le_rfl (a := n))
  have hm := assemble_mono_of_digit_interval_le S ha hc fun i μ hμ ↦ by
    unfold buildLocalModel
    split_ifs with hi
    · exact (Order.digit_profile_slice_antitone ha μ (Nat.zero_le i)).trans (h μ hμ)
    · simp [ha.2.2.2 i (not_lt.1 hi)]
  refine DigitCombination.digit_le_congr_on_uniform hm (fun _ _ ↦ rfl) fun E hE ↦ ?_
  simpa only [Function.comp_def, zmod_truncate_same_exponent] using assemble_const_prefix_eq_smul_partition S ϱ le_rfl hE

/-- The box of two digit assemblies is invariant under a unit shear when the profiles satisfy the specified shifted domination. -/
theorem assemble_box_eq_of_unit_shear (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (i : Fin 2) (h : ∀ m, ∀ μ ∈ openDigitInterval p, a (m + i) μ ≤ c m μ)
    (β : (ZMod (p ^ n))ˣ) χ {E E' : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E E')) :
    assemblePrimePowerDigitFiltration S n a (fun ω ↦ β * E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω) ⊞₂ assemblePrimePowerDigitFiltration S n c E' =
      assemblePrimePowerDigitFiltration S n a E ⊞₂ assemblePrimePowerDigitFiltration S n c E' := by
  have hβ : (fun ω ↦ β * E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω) =
      fun ω ↦ (β : ZMod (p ^ n)) * (E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * ((↑β⁻¹ : ZMod (p ^ n)) * χ) * E' ω) := by
    funext ω
    have hu := Units.mul_inv β
    linear_combination (-(p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω) * hu
  rw [hβ, assemble_prime_power_unit_mul S ha β (WeightedDigitAssembly.joint_uniform_add_smul_fst_keep_snd hE _).joint_uniform_fst]
  exact Order.graded_shift_of_profile_dominance S ha hc i h _ E E' hE

/-- An independent shift preserves the box with the scaled side partition when the partition scale dominates the first digit weight. -/
theorem assemble_box_partition_shift_eq {Δ} {Z : DigitSampleSpace → Δ} (κ : Δ → ZMod (p ^ n)) (ha : IsBoundedDecreasingDigitProfile n a) {ϱ}
    (h : ∀ μ ∈ openDigitInterval p, a 0 μ ≤ ϱ) (hE : IsLocallyUniform E) (hi : Indep E Z) :
    assemblePrimePowerDigitFiltration S n a (fun ω ↦ E ω + κ (Z ω)) ⊞₂ ϱ • kernelPartitionFiltration W Z = assemblePrimePowerDigitFiltration S n a E ⊞₂ ϱ • kernelPartitionFiltration W Z :=
  box_shift_eq_of_le_scaled_partition (prime_power_digit_replication_family S ha).eqv (assemble_le_smul_partition S ha h) hE hi κ

/-- The distance between two assemblies of one bounded profile is controlled by the square root of the entropy of the residue difference. -/
theorem dist_assemble_le_sqrt_diff_entropy (ha : IsBoundedDecreasingDigitProfile n a) {ϱ : ℝ≥0} (h : ∀ μ ∈ openDigitInterval p, a 0 μ ≤ ϱ) {E₁ E₂}
    (h₁ : IsLocallyUniform E₁) (h₂ : IsLocallyUniform E₂) :
    dist (assemblePrimePowerDigitFiltration S n a E₁) (assemblePrimePowerDigitFiltration S n a E₂) ≤ 4 * ϱ * √(H fun ω ↦ E₁ ω - E₂ ω) := by
  simpa using dist_bound_of_difference_entropy (prime_power_digit_replication_family S ha).eqv
    (app_le_app_iff_of_order_reflecting.1 (assemble_le_smul_partition S ha h)) h₁ h₂

private theorem pairing_assembly_boxes (ha : IsBoundedDecreasingDigitProfile n a)
    (hb : IsBoundedDecreasingDigitProfile n b) (hc : IsBoundedDecreasingDigitProfile n c)
    (he : IsBoundedDecreasingDigitProfile n e) {F : DigitSampleSpace → ZMod (p ^ n)}
    (h : IsLocallyUniform (commonRefinement E F)) :
    conePairing (assemblePrimePowerDigitFiltration S n a E ⊞₂ assemblePrimePowerDigitFiltration S n c F)
      (assemblePrimePowerDigitFiltration S n b E ⊞₂ assemblePrimePowerDigitFiltration S n e F) =
      limitTowerPairing p n a b + limitTowerPairing p n c e := by
  have fix := fun {d} {X} (hd : IsBoundedDecreasingDigitProfile n d) (hX : IsLocallyUniform X) ↦
    (S.small_bias_cone_is_flat hX).2 _ (prime_power_assembly_mem_cone S hd)
  have hE := h.joint_uniform_fst
  have hab := ((S.small_bias_cone_is_flat hE).2 _
    (Cone.box (prime_power_assembly_mem_cone S ha) (prime_power_assembly_mem_cone S hb))).1
  rw [(box_product_identities_of_indep h.indep_generated_of_disjoint_supports
      (fix ha hE).1 (fix hb hE).1 hab (fix ha hE).2 (fix hb hE).2
      (fix hc h.snd).2 (fix he h.snd).2).2.1,
    pairing_assemble_prime_power S ha hb hE, pairing_assemble_prime_power S hc he h.snd]

/-- At the same projective index the pairing is the sum of the two matching digit-profile pairings. -/
theorem pairing_projective_digit_pair_same (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) (hc : IsBoundedDecreasingDigitProfile n c) (he : IsBoundedDecreasingDigitProfile n e)
    (hca : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ) (hSecondProfileDominated : ∀ i, ∀ μ ∈ openDigitInterval p, e i μ ≤ b i μ)
    {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E₁ E₂)) v :
    conePairing (projectiveDigitPair S n a c E₁ E₂ v) (projectiveDigitPair S n b e E₁ E₂ v) = limitTowerPairing p n a b + limitTowerPairing p n c e := by
  obtain ⟨hL, -, -⟩ := projective_pair_uniform_and_equivalent (p := p) hE v
  exact pairing_assembly_boxes S ha hb hc he hL

/-- A dominated pair can be represented by a box along any distinct pair of projective coordinates, whose residues are jointly uniform. -/
private theorem projective_digit_pair_eq_distinct_box (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hca : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ)
    {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : v ≠ w) :
    projectiveDigitPair S n a c E₁ E₂ v = assemblePrimePowerDigitFiltration S n a (projectiveLinearDigit E₁ E₂ v) ⊞₂ assemblePrimePowerDigitFiltration S n c (projectiveLinearDigit E₁ E₂ w) ∧
      IsLocallyUniform (commonRefinement (projectiveLinearDigit E₁ E₂ v) (projectiveLinearDigit E₁ E₂ w)) := by
  obtain ⟨hL, -, -⟩ := projective_pair_uniform_and_equivalent (p := p) hE v
  obtain ⟨β, χ, hw⟩ := Order.exists_unit_projective_coordinate_change (E₁ := E₁) (E₂ := E₂) hvw
  have hs := assemble_box_eq_of_unit_shear S hc ha 0 (fun m μ hμ ↦ by simpa using hca m μ hμ) β χ hL.swap
  simp only [Fin.val_zero, pow_zero, one_mul] at hs
  refine ⟨?_, ?_⟩
  · unfold projectiveDigitPair indexedStep
    rw [cone_box_comm, ← hs, ← hw, cone_box_comm]
  · rw [hw]
    exact (WeightedDigitAssembly.joint_uniform_add_left hL.swap β χ).swap

/-- At distinct projective indices the pairing is the sum of the two crossed digit-profile pairings. -/
theorem pairing_projective_digit_pair_cross (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) (hc : IsBoundedDecreasingDigitProfile n c) (he : IsBoundedDecreasingDigitProfile n e)
    (hca : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ) (hSecondProfileDominated : ∀ i, ∀ μ ∈ openDigitInterval p, e i μ ≤ b i μ)
    {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E₁ E₂)) {v w} (hvw : v ≠ w) :
    conePairing (projectiveDigitPair S n a c E₁ E₂ v) (projectiveDigitPair S n b e E₁ E₂ w) = limitTowerPairing p n a e + limitTowerPairing p n c b := by
  obtain ⟨h₁, hU⟩ := projective_digit_pair_eq_distinct_box S ha hc hca hE hvw
  obtain ⟨h₂, -⟩ := projective_digit_pair_eq_distinct_box S hb he hSecondProfileDominated hE hvw.symm
  rw [h₁, h₂, cone_box_comm (assemblePrimePowerDigitFiltration S n b _)]
  exact pairing_assembly_boxes S ha he hc hb hU

theorem projective_digit_pair_add (ha : IsBoundedDecreasingDigitProfile n a) (hb : IsBoundedDecreasingDigitProfile n b) (hc : IsBoundedDecreasingDigitProfile n c) (he : IsBoundedDecreasingDigitProfile n e)
    {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E₁ E₂)) v :
    projectiveDigitPair S n (a + b) (c + e) E₁ E₂ v = projectiveDigitPair S n a c E₁ E₂ v ⊞₂ projectiveDigitPair S n b e E₁ E₂ v := by
  obtain ⟨hL, -, -⟩ := projective_pair_uniform_and_equivalent (p := p) hE v
  obtain ⟨ℒ, hCommonFlatSubcone, h₁, h₂⟩ := Order.weighted_basis_pair_mem_of_unit_pairs S hL
  unfold projectiveDigitPair indexedStep
  rw [assemble_prime_power_add S ha hb hL.joint_uniform_fst, assemble_prime_power_add S hc he hL.snd]
  exact FiniteDigitModels.IsFlatSubcone.flat_box_interchange hCommonFlatSubcone (h₁ _ (prime_power_assembly_mem_cone S ha)) (h₁ _ (prime_power_assembly_mem_cone S hb)) (h₂ _ (prime_power_assembly_mem_cone S hc))
    (h₂ _ (prime_power_assembly_mem_cone S he))

theorem projective_digit_pair_diag_eq_zero_index (ha : IsBoundedDecreasingDigitProfile n a) {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E₁ E₂)) v :
    projectiveDigitPair S n a a E₁ E₂ v = projectiveDigitPair S n a a E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) := by
  unfold projectiveDigitPair indexedStep
  rcases v with _ | v
  · simpa [projectiveLinearDigit, projectiveComplementDigit] using
      (cone_box_comm (assemblePrimePowerDigitFiltration S n a E₂) (assemblePrimePowerDigitFiltration S n a E₁))
  · simpa [projectiveLinearDigit, projectiveComplementDigit] using
      assemble_box_eq_of_unit_shear S ha ha 0 (fun m μ _ ↦ by simp) 1 (v.val : ZMod (p ^ n)) hE

end ShuktaAnalysis.Cone
end
end
end
