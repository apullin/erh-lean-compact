module

public import DigitFiltration.Profiles.GaussianMomentBounds
public import DigitFiltration.Profiles.GaussianMomentBoundsPart2

/-! Constructs truncation sums, window filtrations, and their complements for prime-power inputs, with pairing and successor identities. -/

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p}

/-- A prime power filtration assigns a filtration to each residue valued input at the specified depth. -/
abbrev PrimePowerFiltration (W : PrimeFiberFilteredSystem p) j := (DigitSampleSpace → ZMod (p ^ j)) → W.M.F
/-- Convolves the full filtrations of all proper initial truncations of a prime power input. -/
def truncationSumFiltration (W : PrimeFiberFilteredSystem p) j : PrimePowerFiltration W j := fun E ↦ finsetBoxFold (Finset.range j) fun i ↦ kernelPartitionFiltration W (reducedSubspaceHom p i ∘
    E)
/-- Convolves the shifted quotient filtrations after adjoining the coordinate block complement to each one. -/
def shifted_truncation_complement (W : PrimeFiberFilteredSystem p) j (B : DigitBlock) : PrimePowerFiltration W j := fun E ↦
  finsetBoxFold (Finset.range j) fun i ↦ kernelPartitionFiltration W (fun ω ↦ (E ω).val / p ^ i) ⊞₂ B.negateInput W
/-- Convolves the single digit special fiber filtrations with a separately specified weight for each digit. -/
def weightedDigitFiltration (D : SingleDigitFiltrationSystem W) j (γ : ℕ → ℝ → ℝ≥0) : PrimePowerFiltration W j := fun E ↦
  finsetBoxFold (Finset.range j) fun i ↦ D.specialFiberSingleDigitFiltration (γ i) (zmodBaseDigit p i ∘ E)
abbrev PrimePowerFiltration.up {j} n (x : PrimePowerFiltration W j) : PrimePowerFiltration W n := fun E ↦ x (reducedSubspaceHom p j ∘ E)
/-- Convolves the full lowest digit filtration with a filtration evaluated on the remaining digits. -/
def prependDigitFiltration {j : ℕ} (G : PrimePowerFiltration W j) : PrimePowerFiltration W (j + 1) := fun L ↦ kernelPartitionFiltration W (zmodBaseDigit p 0 ∘ L) ⊞₂ G (dropLowestDigit p j ∘ L)
variable (D : SingleDigitFiltrationSystem W) (η l : ℝ)
/-- Applies the window indicator to each digit and convolves the resulting filtrations. -/
def windowDigitFiltration (j : ℕ) : PrimePowerFiltration W j := weightedDigitFiltration D j fun _ ↦ windowIndicator η l
/-- Applies the complementary window weight to each digit and convolves the results. -/
def complementWindowFiltration (j : ℕ) : PrimePowerFiltration W j := weightedDigitFiltration D j fun _ ↦ 1 - windowIndicator η l
/-- Evaluates the complementary window filtration on the input with the lowest digit removed. -/
def tailComplementFiltration (j : ℕ) : PrimePowerFiltration W (j + 1) := fun L ↦ complementWindowFiltration D η l j (dropLowestDigit p j ∘ L)
/-- Combines the base window weights with contributions at the first and last digits. -/
def successorDigitWeight (j : ℕ) (ϱ : ℝ≥0) γ i :=
  (if i < j then ϱ • windowIndicator η l else 0) + (if i = 0 then γ * (1 - windowIndicator η l) else 0) + if i = j then γ
      * windowIndicator η l else 0
def degreeDefect (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) : PrimePowerFiltration W (j + 1) := weightedDigitFiltration D (j + 1) (successorDigitWeight η l j ϱ γ)

structure IsDiscriminantCoprimePrime (j : ℕ) (G : PrimePowerFiltration W j) : Prop where
  is_equivariant_replication_family : IsEquivariantReplicationFamily G
  unit : ∀ (β : (ZMod (p ^ j))ˣ) E, IsLocallyUniform E → G (fun ω ↦ β * E ω) = G E
  flat : Le G G
  tendsto_of_approximation : ∀ E, IsLocallyUniform E → IsReductionCompatible (truncationSumFiltration W j E) (G E) (windowDigitFiltration D η l j E)
  mass : ∀ E, IsLocallyUniform E → conePairing (kernelPartitionFiltration W E) (G E) = j * windowLogWidth η
  up_le_prepend_digit : Le (G.up (j + 1)) (prependDigitFiltration G)

variable {D η l} [W.IsDense]
set_option linter.unusedSectionVars false
open DigitCombination

open ValuedFiltration in
/-- The truncation sum and shifted complement form an opposite pair compatible with admissible digit filtrations and filtrations outside the coordinate block. -/
theorem truncation_complement_properties {j : ℕ} {B} {E : DigitSampleSpace → ZMod (p ^ j)} (hE : IsLocallyUniform E) (hB : B.Is E) :
    IsOppositeFiltration (truncationSumFiltration W j E) (shifted_truncation_complement W j B E) ∧ (IsNonpositiveOnFixedPoints (truncationSumFiltration W j E) ∧ IsFixedOverVariable E (truncationSumFiltration W j E)) ∧
      (IsNonpositiveOnFixedPoints (shifted_truncation_complement W j B E) ∧ B.IsFinitelySupportedSubspace (shifted_truncation_complement W j B E)) ∧
      (∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, IsDigitWeight p (γ i)) → IsSplitAlongFiltration (truncationSumFiltration W j E) (shifted_truncation_complement W j B E) (weightedDigitFiltration D j
          γ E)) ∧
      ∀ y, B.IsOffDivisor W y → IsSplitAlongFiltration (truncationSumFiltration W j E) (shifted_truncation_complement W j B E) y := open Finset in by
  choose pair pos neg digit top off using fun i (hi : i ∈ _) ↦
    let a := mem_range_le hi
    digit_set_opposite_pair hE hB (range_mono a) (partition_truncate_eq_low_digits a)
      (congrArg (· ⊞₂ B.negateInput W) $ partition_div_pow_eq_high_digits a)
  have pc i hi := is_cone_compatible_with_opposites $ pair i hi
  have pm i hi {s} := partition_digit_set_mem_cone (s := s) hE (pc i hi)
    fun k hk ↦ digit i hi k hk _ $ partitionFiltration_fixed_by_stabilizer $ hE.1.comp _
  obtain ⟨o, hn, hc, bp⟩ := finset_box_opposites _ pair
    (fun i hi l hl ↦ ⟨by rw [partition_truncate_eq_low_digits $ mem_range_le hl]
                         exact pm i hi $ range_mono $ mem_range_le hl,
      (pc i hi).box _ (by rw [partition_div_pow_eq_high_digits $ mem_range_le hl]
                          exact pm i hi sdiff_subset) _ (top i hi)⟩) pos neg
  have q := IsOppositeFiltration.is_split_along_iff_pairing_sum_zero o
  refine ⟨o, ⟨hn, (fixed_over_variable_is_closed_cone E).1.finsetBoxFold fun _ _ ↦
    (partitionFiltration_fixed_by_stabilizer $ hE.1.comp _).mono $ determined_by_of_comp _ _⟩,
    ⟨hc, (block_fixed_set_is_closed_cone B).1.finsetBoxFold fun i _ ↦
      (block_fixed_set_is_closed_cone B).1.box _
        (((partitionFiltration_fixed_by_stabilizer $ hE.1.comp fun x ↦ x.val / p ^ i).mono $
          determined_by_of_comp _ _).on hB.ge) _ B.finitely_supported_top.2⟩,
    fun γ a ↦ (q _).2 $ bp _ fun i hi ↦ (pc i hi).finsetBoxFold fun k hk ↦
      let t := mem_range.1 hk
      digit i hi k t _ $ (D.eqv _ $ a k).idempotent_fixes_image $ uniform_digit_of_lt_length hE t,
    fun y hy ↦ (q _).2 $ bp _ fun i hi ↦ off i hi y hy⟩

theorem truncation_sum_equivariant (j : ℕ) : Eqv (truncationSumFiltration W j) := by
  intro g E hE
  simp [truncationSumFiltration, smul_finset_box_fold]
  exact finset_box_fold_congr_on fun i _ ↦ smul_partitionFiltration g $ hE.1.comp _

private theorem uniform_first_tail_indep {j} {L} (hL : IsLocallyUniform L) :
    IsLocallyUniform (zmodBaseDigit p 0 ∘ L) ∧ IsLocallyUniform (dropLowestDigit p j ∘ L) ∧ Indep (zmodBaseDigit p 0 ∘ L) (dropLowestDigit p j ∘ L) :=
  locally_uniform_pair_iff.1 $ uniform_comp_bijective hL $ bijective_low_digit_and_drop j

omit [W.IsDense] in
private theorem full_filtration_eq_first_box_tail {j} {L} (hL : IsLocallyUniform L) :
    kernelPartitionFiltration W L = kernelPartitionFiltration W (zmodBaseDigit p 0 ∘ L) ⊞₂ kernelPartitionFiltration W (dropLowestDigit p j ∘ L) := by
  rw [← (partition_joint_eq_box_of_indep (uniform_first_tail_indep hL).2.2).1]
  exact partitionFiltration_eq_of_mutual_factor (fun _ _ e ↦ (bijective_low_digit_and_drop j).1 e)
    fun _ _ e ↦ by simp [e]

open Nat Function in
/-- At successor depth the truncation sum can be decomposed by removing either the lowest digit or the last truncation. -/
theorem truncation_sum_succ {j : ℕ} {L} (hL : IsLocallyUniform L) :
    truncationSumFiltration W (j + 1) L = (j : ℝ≥0) • kernelPartitionFiltration W (zmodBaseDigit p 0 ∘ L) ⊞₂ truncationSumFiltration W j (dropLowestDigit p j ∘ L) ∧
    truncationSumFiltration W (j + 1) L = truncationSumFiltration W j (reducedSubspaceHom p j ∘ L) ⊞₂ kernelPartitionFiltration W (reducedSubspaceHom p j ∘ L) := open Finset in by
  obtain ⟨_, hc, hd⟩ := exists_flat_cone_all_digit_partitions (W := W) hL
  have cb := is_box_cone_of_additive_cone hc
  have hr i (hi : i < j + 1) := (@partition_truncate_eq_low_digits _ _ _ L _ _ W _ hi.le).symm ▸
    partition_digit_set_mem_cone hL cb hd (range_mono hi.le)
  unfold truncationSumFiltration
  constructor
  · rw [finset_box_range_succ_head hc hr, partition_truncate_eq_low_digits (by omega), range_zero,
      partition_empty_digit_set_eq_zero, box_zero_left, ← cast_inj.mpr (card_range j),
      ← finset_box_const_eq_card_smul, ← finset_box_fold_pointwise_box hc (fun _ _ ↦ hd 0 j.succ_pos)]
    · exact finset_box_fold_congr_on fun i hi ↦ by
        have r := succ_le_succ $ mem_range_le hi
        simpa [comp_def, zmod_digit_truncate i.succ_pos r, ← truncate_commutes_with_drop_digit (mem_range_le hi)]
          using full_filtration_eq_first_box_tail $ hL.comp $ equal_fiber_sizes_truncate r
    intro i hi
    rw [partition_truncate_eq_low_digits $ mem_range_le hi]
    exact partition_digit_set_mem_cone (uniform_first_tail_indep hL).2.1 cb (fun i hi ↦ by
      simpa [comp_def, digit_drop_lowest_digit] using hd _ (succ_lt_succ hi)) $
      range_mono $ mem_range_le hi
  · rw [finset_box_range_succ_last hc hr]
    congr 1
    exact finset_box_fold_congr_on fun i hi ↦ by
      simp [comp_def, zmod_truncate_truncate (mem_range_le hi) j.le_succ]

theorem weighted_digit_filtration_regular {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, IsDigitWeight p (γ i)) : IsEquivariantReplicationFamily (weightedDigitFiltration D j γ) := open Finset in
  ⟨by
    intro g E hE
    simp [weightedDigitFiltration, smul_finset_box_fold]
    exact finset_box_fold_congr_on fun i hi ↦ D.eqv _ (h i) g _ $ uniform_digit_of_lt_length hE $ mem_range.1 hi,
   fun E hE ↦
    let ⟨_, hc, b, n, _⟩ := D.flat $ uniform_full_digit_tuple hE
    (n _ $ (is_box_cone_of_additive_cone hc).finsetBoxFold fun i hi ↦ b _ ⟨i, mem_range.1 hi⟩ $ h i).1⟩

/-- Admissible digit weights give additive and homogeneous filtrations whose pairing is the sum of digitwise product integrals. -/
theorem weighted_digits_add_smul_pairing {j : ℕ} {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i, IsDigitWeight p (γ i)) (h' : ∀ i, IsDigitWeight p (γ'
    i)) (c : ℝ≥0)
    {E : DigitSampleSpace → ZMod (p ^ j)} (hE : IsLocallyUniform E) : weightedDigitFiltration D j (γ + γ') E = weightedDigitFiltration D j γ E ⊞₂ weightedDigitFiltration D j γ'
        E ∧
      weightedDigitFiltration D j (c • γ) E = c • weightedDigitFiltration D j γ E ∧
      conePairing (weightedDigitFiltration D j γ E) (weightedDigitFiltration D j γ' E) = ∑ i ∈ Finset.range j, ∫ μ, (γ i μ * γ' i μ : ℝ)
               ∂D.m := open Finset in by
  obtain ⟨_, hc, b, n, -⟩ := D.flat $ uniform_full_digit_tuple hE
  have m {g : ℕ → _} (a : ∀ i, IsDigitWeight p (g i)) i hi := b _ ⟨i, mem_range.1 hi⟩ $ a i
  have u {i} (hi : i ∈ _) := uniform_digit_of_lt_length hE $ mem_range.1 hi
  refine ⟨(finset_box_fold_congr_on fun i hi ↦ D.add (h i) (h' i) $ u hi).trans $
    finset_box_fold_pointwise_box hc (m h) $ m h',
    (finset_box_fold_congr_on fun i hi ↦ D.smul (h i) (u hi) c).trans (smul_box_fold_finset ..).symm, ?_⟩
  erw [pairing_finset_box_eq_sum hc ((is_box_cone_of_additive_cone hc).finsetBoxFold $ m h) $ m h']
  exact sum_congr rfl fun k hk ↦ by
    rw [cone_pairing_comm, pairing_finset_box_eq_sum hc (m h' k hk) $ m h,
      sum_eq_single_of_mem k hk fun i hi hik ↦ pairing_eq_zero_of_indep
        (indep_digits_of_ne hE (mem_range.1 hk) (mem_range.1 hi) hik.symm)
        (n _ $ m h' k hk).1
        ((D.eqv _ $ h' k).idempotent_fixes_image $ u hk) $ (D.eqv _ $ h i).idempotent_fixes_image $ u hi,
      cone_pairing_comm, D.cone_pairing_eq_joint_moment (h k) (h' k) $ u hk]

theorem weighted_digits_one_eq_full {j : ℕ} {E : DigitSampleSpace → ZMod (p ^ j)} (hE : IsLocallyUniform E) : weightedDigitFiltration D j (fun _ ↦ 1) E = kernelPartitionFiltration W
    E := by
  obtain ⟨_, hc, hd⟩ := exists_flat_cone_all_digit_partitions (W := W) hE
  rw [partition_eq_full_digit_tuple, partition_digits_eq_finset_box hE hc hd subset_rfl]
  exact finset_box_fold_congr_on fun i hi ↦ D.one _ $ uniform_digit_of_lt_length hE $ Finset.mem_range.1 hi

theorem weighted_digits_up_eq_zero_extend {j n} (h : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsDigitWeight p (γ i)) {E}
    (hE : IsLocallyUniform E) : (weightedDigitFiltration D j γ).up n E = weightedDigitFiltration D n (fun i ↦ if i < j then γ i else 0) E := by
  obtain ⟨_, hc, b, -⟩ := D.flat $ uniform_full_digit_tuple hE
  unfold weightedDigitFiltration
  rw [finset_box_range_eq_of_tail_zero hc h (fun i hi ↦ b _ ⟨i, hi.trans_le h⟩ (by simp [hi, hγ i]))
    fun i hi t ↦ by simp [not_lt.2 hi, D.inducedConstruction $ uniform_digit_of_lt_length hE t]]
  exact finset_box_fold_congr_on fun i hi ↦ by
    simp at hi
    simp [hi, Function.comp_def, zmod_digit_truncate hi h]

theorem level_approx_pull_forward {j n : ℕ} (h : j ≤ n) {E : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform E) {x x' : W.M.F}
    (hx : IsFixedOverVariable (reducedSubspaceHom p j ∘ E) x) (hx' : IsFixedOverVariable (reducedSubspaceHom p j ∘ E) x') (hn : IsReductionCompatible (truncationSumFiltration W j (reducedSubspaceHom p j ∘ E)) x x')
        :
    IsReductionCompatible (truncationSumFiltration W n E) x x' := by
  induction h with
  | refl => simpa [Function.comp_def, zmod_truncate_same_exponent] using hn
  | @step m h ih =>
    have u := hE.comp $ equal_fiber_sizes_truncate m.le_succ
    specialize ih u
    obtain ⟨B, b⟩ := exists_block_of_uniform u
    have t := determined_by_of_comp (reducedSubspaceHom p j) (reducedSubspaceHom p m ∘ E)
    simp [Function.comp_def, zmod_truncate_truncate h m.le_succ] at t ih
    have f {z : W.M.F} (a : IsFixedOverVariable _ z) := DigitBlock.compatible_of_block_supported $ a.on b.ge
    have d := f $ (truncation_sum_equivariant _).idempotent_fixes_image u
    rw [(truncation_sum_succ hE).2, ← b.top]
    exact ray_equiv_box_direction (ih hx hx' hn) B.opposite_pairs B.opposite_pairs
      (f $ hx.mono t) d (f $ hx'.mono t) d

theorem IsReductionCompatible.zmodBaseDigit {j : ℕ} {E : DigitSampleSpace → ZMod (p ^ j)} (hE : IsLocallyUniform E) (hp : 3 ≤ p) {γ : ℕ → ℝ → ℝ≥0}
    (hγ : ∀ i, IsDigitWeight p (γ i)) {x : W.M.F} (h : IsReductionCompatible (truncationSumFiltration W j E) x (weightedDigitFiltration D j γ E)) :
    (∀ t : ℝ≥0, IsNonpositiveOnFixedPoints (x ⊞₂ t • truncationSumFiltration W j E)) ∧ HasGaussianEvenMomentBounds x := by
  obtain ⟨_, b⟩ := exists_block_of_uniform hE
  obtain ⟨o, ⟨a, x⟩, ⟨c, y⟩, k, -⟩ := truncation_complement_properties (D := D) hE b
  refine ⟨h.replication_bound o (k γ hγ) ((weighted_digit_filtration_regular hγ).replication_bound E hE)
    fun _ z ↦ And.imp_right And.left $ compatible_with_invariant_of_opposite o
      ⟨a, x.finite_support_of_local_fixedness hE.1⟩ ⟨c, y.finite_support_of_local_fixedness⟩ z, ?_⟩
  obtain ⟨_, t, d, -⟩ := D.flat $ uniform_full_digit_tuple hE
  unfold HasGaussianEvenMomentBounds
  rw [h.slopeMeasure.1, h.slopeMeasure.2.1, weightedDigitFiltration, finset_box_range_eq_fin_univ t fun i hi ↦ d _ ⟨i, hi⟩ $ hγ i]
  exact D.finite_digit_box_gaussian_moments hp (uniform_full_digit_tuple hE) _ (hγ ·)

private theorem complement_window_weight_admissible η l : IsDigitWeight p (1 - windowIndicator η l) :=
  (IsDigitWeight.const 1).subtractProfiles (@isDigitWeight_windowIndicator p _ η l).1

theorem successor_digit_weight_admissible {j} {ϱ} {γ} (hγ : IsDigitWeight p γ) i : IsDigitWeight p (successorDigitWeight η l j ϱ
    γ i) := open IsDigitWeight in by
  unfold successorDigitWeight
  split_ifs <;> apply_rules [add, const, smul, mul, isDigitWeight_windowIndicator, complement_window_weight_admissible]

/-- The successor pairing is the product of the base coefficients times the base mass plus the integral of the product of the new weights. -/
theorem successor_digit_pairing (h : FlatLocus p η l) {j} {ϱ shiftLevelAlt} {γ γ'} (hγ : IsDigitWeight p γ) (hγ' : IsDigitWeight p γ')
    {L} (hL : IsLocallyUniform L) : conePairing (degreeDefect D η l j ϱ γ L) (degreeDefect D η l j shiftLevelAlt γ' L) =
      ϱ * shiftLevelAlt * (j * windowLogWidth η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂logDigitMeasure p := open Finset in by
  have := D.isFiniteMeasure_digit_system
  have F {g} (a : IsDigitWeight p g) := a.profile_value_bound D.measure_compl_digit_interval
  erw [(weighted_digits_add_smul_pairing (successor_digit_weight_admissible hγ) (successor_digit_weight_admissible hγ') 0 hL).2.2,
    ← integral_finsetSum _ fun i _ ↦
      (F $ successor_digit_weight_admissible hγ i).integrable_mul $ F $ successor_digit_weight_admissible hγ' i,
    ← h.integrals_window_indicator_moments.1, ← D.digit_measure_eq_logDigitMeasure (by linarith [h.seven_le_prime]),
    ← integral_const_mul, ← integral_const_mul, ← integral_add
      ((((F $ isDigitWeight_windowIndicator η l).integrable (by simp)).const_mul _).const_mul _) ((F hγ).integrable_mul $ F hγ')]
  congr 1
  funext μ
  by_cases e : μ ∈ truncateAtLevel η l <;> simp [successorDigitWeight, ite_apply, windowIndicator, e]
  · simp [sum_range_succ]
    trans ∑ _ ∈ range j, (ϱ : ℝ) * shiftLevelAlt
    · exact sum_congr rfl fun i hi ↦ by simp at hi; simp [hi, hi.ne]
    simp [mul_comm]
  simp [sum_range_succ']

section WindowComplements
end WindowComplements

section F
variable {j : ℕ} {A A' : PrimePowerFiltration W j}

private theorem prepend_digit_regular (hA : IsEquivariantReplicationFamily A) : IsEquivariantReplicationFamily (prependDigitFiltration A) := by
  refine ⟨fun g L hL ↦ ?_, fun L hL ↦ ?_⟩ <;> obtain ⟨h0, h1, hi⟩ := uniform_first_tail_indep hL
  · simp [prependDigitFiltration, smul_box_eq, smul_partitionFiltration g h0.1, hA.eqv g _ h1]
    rfl
  exact (invariant_part_box_of_indep hi (partitionFiltration_replication_bound h0.1)
    (partitionFiltration_fixed_by_stabilizer h0.1) (hA.eqv.idempotent_fixes_image h1)).2 $ hA.replication_bound _ h1

private theorem prepend_digit_mono (hA : Eqv A) (hF : Le A (kernelPartitionFiltration W)) (hA' : Eqv A') (h : Le A A') : Le (prependDigitFiltration A)
    (prependDigitFiltration A') := by
  intro L R hu
  obtain ⟨κ, hk⟩ := @exists_add_carry_of_low_digits p _ j
  let e := Equiv.ofBijective _ $ @bijective_low_digit_and_drop p _ j
  have split {X} (u : IsLocallyUniform (commonRefinement X R)) :=
    let v := uniform_comp_bijective u ((e.prodCongr e).trans $ Equiv.prodProdProdComm ..).bijective
    let ⟨d, t, i⟩ := locally_uniform_pair_iff.1 v
    let ⟨l, r, a⟩ := locally_uniform_pair_iff.1 d
    let z := locally_uniform_pair_iff.1 t
    And.intro (box_product_identities_of_indep i (partitionFiltration_replication_bound l.1)
      (partitionFiltration_replication_bound r.1)
      ((partition_joint_eq_box_of_indep (W := W) a).1 ▸ partitionFiltration_replication_bound d.1)
      ((partitionFiltration_fixed_by_stabilizer l.1).mono $ determined_by_pair_left _ _)
      ((partitionFiltration_fixed_by_stabilizer r.1).mono $ determined_by_pair_right _ _)
      ((hA.idempotent_fixes_image z.1).mono $ determined_by_pair_left _ _)
      ((hA'.idempotent_fixes_image z.2.1).mono $ determined_by_pair_right _ _)).2.2
      $ And.intro d $ And.intro z i
  simp [e, commonRefinement] at split
  obtain ⟨s, d, ⟨x, y, b⟩, i⟩ := split hu
  have u := (i.box_assoc_on_compatible_points b).2
  obtain ⟨a, t⟩ := StabilizerProjection.shift x u $ ↿κ ∘ Prod.fst
  have q := StabilizerProjection.indep_right_snd_of_joint i
  have assoc {X} (v : IsLocallyUniform X) (w : Indep _ (commonRefinement X _)) :=
    (box_dist_assoc_of_indep w (partitionFiltration_replication_bound q.1) (partitionFiltration_fixed_by_stabilizer q.1)
      ((hA.idempotent_fixes_image v).mono $ determined_by_pair_left _ _)
      ((hA'.idempotent_fixes_image y).mono $ determined_by_pair_right _ _)).2
  refine (split $ joint_uniform_add_keep_second hu).1.trans $ Eq.trans ?_ s.symm
  simp [lowest_digit_add, hk, add_right_comm _ _ (κ _ _)]
  erw [partitionFiltration_le_self _ _ d, ← (partition_joint_eq_box_of_indep (locally_uniform_pair_iff.1 d).2.2).1,
    h _ _ (locally_uniform_pair_iff.2 ⟨a, y, StabilizerProjection.indep_right_snd_of_joint t⟩),
    assoc a (t.box_assoc_on_compatible_points q).2, assoc x i]
  congr 1
  exact box_partition_shift_eq_of_digit_le hA hF x (StabilizerProjection.indep_right_fst_of_joint u) ↿κ

end F

set_option linter.unusedVariables false in
theorem zero_digit_filtration_admissible (h : FlatLocus p η l) : IsDiscriminantCoprimePrime D η l 0 fun _ ↦ 0 := by
  constructor <;> try simp [Le, windowDigitFiltration, weightedDigitFiltration, IsReductionCompatible.reductionChain_refl]
  exact ⟨fun g _ _ ↦ digit_smul_zero g, fun _ _ ↦ replication_bound_zero⟩

namespace IsDiscriminantCoprimePrime
variable (h : FlatLocus p η l) {j : ℕ} {G : PrimePowerFiltration W j} (hG : IsDiscriminantCoprimePrime D η l j G)
include h hG

theorem radial_norm_sq_eq_weighted_rank_sum {E} (hE : IsLocallyUniform E) : radialNorm (G E) ^ 2 = j * windowLogWidth η := by
  have w (_ : ℕ) := @isDigitWeight_windowIndicator p _ η l
  rw [(hG.tendsto_of_approximation E hE).slopeMeasure.2.1, ← cone_pairing_self, windowDigitFiltration,
    (weighted_digits_add_smul_pairing w w 0 hE).2.2, D.digit_measure_eq_logDigitMeasure (by linarith [h.seven_le_prime]),
    ← h.integrals_window_indicator_moments.1]
  simp [windowIndicator, Set.indicator, apply_ite₂, apply_ite]

/-- The filtration and its complement convolve to the full filtration and have zero pairing. -/
theorem box_complement_eq_full_and_orthogonal {E} (hE : IsLocallyUniform E) : G E ⊞₂ complementWindowFiltration D η l j E = kernelPartitionFiltration W E ∧ conePairing (G E) (complementWindowFiltration D η l j E) = 0 := by
  obtain ⟨_, b⟩ := exists_block_of_uniform hE
  obtain ⟨o, -, -, k, -⟩ := truncation_complement_properties (D := D) hE b
  have w (_ : ℕ) := @isDigitWeight_windowIndicator p _ η l
  have c (_ : ℕ) := @complement_window_weight_admissible p _ η l
  obtain ⟨a, -, e⟩ := weighted_digits_add_smul_pairing (D := D) w c 0 hE
  have f := a.symm.trans $ Eq.trans (by
    congr 1
    ext
    simp [windowIndicator, Set.indicator]
    split <;> simp) $ weighted_digits_one_eq_full hE
  simp [windowIndicator, Set.indicator, apply_ite₂, apply_ite] at e
  have r := hG.tendsto_of_approximation E hE
  have v := le_antisymm ((pairing_le_of_ray_equiv o (k _ w) (k _ c) r (.reductionChain_refl ..)).1.trans_eq e) $
    pairing_invariant_nonneg_of_self_le hG.is_equivariant_replication_family hG.flat hE $
      ((weighted_digit_filtration_regular c).eqv.idempotent_fixes_image hE).fixed_over_finite_digits_of_local hE.1
  refine ⟨(ConeCalculus.eq_box_of_norm_sq_and_pairing_bounds ?_ ?_).symm, v⟩
  · erw [← f, radial_norm_sq_box, radial_norm_sq_box, r.slopeMeasure.2.1, v, e]
    rfl
  erw [radial_norm_sq_box, v, hG.radial_norm_sq_eq_weighted_rank_sum h hE, hG.mass E hE,
    ← f, cone_pairing_comm, cone_box_comm, ConeCalculus.pairing_left_box, cone_pairing_comm, e]
  simp

theorem le_scaled_partition_of_weight_le : Le G (kernelPartitionFiltration W) :=
  digit_le_congr_on_uniform
    (digit_le_box_right_of_equivariant hG.is_equivariant_replication_family hG.is_equivariant_replication_family.eqv
      (weighted_digit_filtration_regular fun _ ↦ complement_window_weight_admissible η l).eqv hG.flat)
    (fun _ _ ↦ rfl) fun _ hE ↦ (hG.box_complement_eq_full_and_orthogonal h hE).1

/-- The lifted filtration is regular, flat, bounded by the full filtration, invariant under units, and has the prescribed mass and weighted model. -/
theorem up_filtration_properties {n : ℕ} (hn : j ≤ n) : IsEquivariantReplicationFamily (G.up n) ∧ Le (G.up n) (G.up n) ∧ Le (G.up n) (kernelPartitionFiltration W) ∧
    (∀ (β : (ZMod (p ^ n))ˣ) E, IsLocallyUniform E → G.up n (fun ω ↦ β * E ω) = G.up n E) ∧
    (∀ E, IsLocallyUniform E → conePairing (kernelPartitionFiltration W E) (G.up n E) = j * windowLogWidth η) ∧
    ∀ E, IsLocallyUniform E → IsReductionCompatible (truncationSumFiltration W n E) (G.up n E) (weightedDigitFiltration D n (fun i ↦ if i < j then windowIndicator η l else 0)
        E) := open Finset in by
  have b := @equal_fiber_sizes_truncate p _ _ _ hn
  have a := hG.is_equivariant_replication_family
  refine ⟨equivariant_replication_comp_uniform a b, digit_le_comp_uniform_additive hG.flat b $ zmod_truncate_add hn,
    ?_, ?_, ?_, ?_⟩ <;> intro v w
  · intro u
    obtain ⟨x, -, i⟩ := locally_uniform_pair_iff.1 u
    simpa [PrimePowerFiltration.up, Function.comp_def, zmod_truncate_add hn, cone_box_comm] using
      box_partition_shift_eq_of_digit_le a.eqv (hG.le_scaled_partition_of_weight_le h) (x.comp b)
        (i.mono (determined_by_of_comp _ _) fun _ _ ↦ id) (reducedSubspaceHom p j)
  · intro u
    simpa [PrimePowerFiltration.up, Function.comp_def, zmod_truncate_mul hn] using
      hG.unit (is_unit_truncate_prime_power hn v.isUnit).unit _ (u.comp b)
  · obtain ⟨B, c⟩ := exists_block_of_uniform w
    obtain ⟨_, _, s, e, f⟩ := exists_block_split_for_digit_set w c $ range_mono hn
    have i := indep_disjoint_digit_sets w sdiff_subset (range_mono hn) sdiff_disjoint
    rw [← c.top, s.endpointBounds.1, e.top, f.top, cone_box_comm,
      pairing_box_right_of_indep i (partitionFiltration_replication_bound i.1) (partitionFiltration_fixed_by_stabilizer i.1)
        (partitionFiltration_fixed_by_stabilizer i.2.1) ((a.eqv.idempotent_fixes_image $ w.comp b).mono $
          factors_through_digits_of_agreement fun _ _ t ↦ (truncate_eq_iff_low_digits_eq hn).2 fun l hl ↦ t l $ mem_range.2 hl),
      ← partition_truncate_eq_low_digits hn]
    exact hG.mass _ $ w.comp b
  · have r := w.comp b
    rw [← weighted_digits_up_eq_zero_extend hn (fun _ ↦ isDigitWeight_windowIndicator η l) w]
    exact level_approx_pull_forward hn w (a.eqv.idempotent_fixes_image r)
      ((weighted_digit_filtration_regular fun _ ↦ isDigitWeight_windowIndicator η l).eqv.idempotent_fixes_image r) $
      hG.tendsto_of_approximation _ r

theorem successor_filtration_regular : IsEquivariantReplicationFamily (prependDigitFiltration G) :=
  prepend_digit_regular hG.is_equivariant_replication_family

theorem prepend_box_tail_complement_eq_full {L} (hL : IsLocallyUniform L) : prependDigitFiltration G L ⊞₂ tailComplementFiltration D η l j L = kernelPartitionFiltration W L := by
  obtain ⟨h0, h1, hi⟩ := uniform_first_tail_indep hL
  erw [← (box_dist_assoc_of_indep hi (partitionFiltration_replication_bound h0.1)
      (partitionFiltration_fixed_by_stabilizer h0.1) (hG.is_equivariant_replication_family.eqv.idempotent_fixes_image h1)
      ((weighted_digit_filtration_regular fun _ ↦ complement_window_weight_admissible η l).eqv.idempotent_fixes_image h1)).2,
    (hG.box_complement_eq_full_and_orthogonal h h1).1, full_filtration_eq_first_box_tail hL]

/-- The pairing of the prepended filtration with the full filtration and its squared norm both equal the base mass plus log p. -/
theorem prepend_digit_pairing_and_norm_sq {L} (hL : IsLocallyUniform L) : conePairing (kernelPartitionFiltration W L) (prependDigitFiltration G L) = Real.log p + j * windowLogWidth η ∧
    radialNorm (prependDigitFiltration G L) ^ 2 = Real.log p + j * windowLogWidth η := by
  obtain ⟨x, y, i⟩ := uniform_first_tail_indep hL
  have g := hG.is_equivariant_replication_family.eqv.idempotent_fixes_image y
  have f {z} (a : IsFixedOverVariable _ z) := (pairing_box_scaled_indep_split i (partitionFiltration_replication_bound x.1)
    (partitionFiltration_fixed_by_stabilizer x.1) a g 1 1).1
  simpa [prependDigitFiltration, full_filtration_eq_first_box_tail hL, cone_pairing_self, norm_sq_partitionFiltration x.1,
    x.H, hG.mass _ y, hG.radial_norm_sq_eq_weighted_rank_sum h y] using
      And.intro (f $ partitionFiltration_fixed_by_stabilizer y.1) (f g)

theorem prepend_digit_unit_invariant (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : IsLocallyUniform L) : prependDigitFiltration G (fun ω ↦ β * L ω) = prependDigitFiltration G
    L := by
  obtain ⟨_, y, i⟩ := uniform_first_tail_indep hL
  obtain ⟨κ, hk⟩ := exists_mul_carry_of_low_digit j β.1
  let u := (is_unit_truncate_prime_power j.le_succ β.isUnit).unit
  simp [prependDigitFiltration, Function.comp_def, lowest_digit_mul, hk]
  erw [SpecialFiberModel.partition_mul_nonzero_eq ((is_unit_iff_lowest_digit_ne_zero _).1 β.isUnit),
    box_partition_shift_eq_of_digit_le hG.is_equivariant_replication_family.eqv (hG.le_scaled_partition_of_weight_le h)
      (uniform_comp_bijective y (Units.mulLeft u).bijective)
      (i.symm.mono (determined_by_of_comp _ _) fun _ _ ↦ id) κ, hG.unit u _ y]
  rfl

theorem prepend_digit_flat : Le (prependDigitFiltration G) (prependDigitFiltration G) :=
  prepend_digit_mono hG.is_equivariant_replication_family.eqv (hG.le_scaled_partition_of_weight_le h)
    hG.is_equivariant_replication_family.eqv hG.flat

theorem prepend_digit_le_full : Le (prependDigitFiltration G) (kernelPartitionFiltration W) :=
  digit_le_congr_on_uniform
    (digit_le_box_right_of_equivariant (hG.successor_filtration_regular h) (hG.successor_filtration_regular h).eqv
      ((weighted_digit_filtration_regular fun _ ↦ complement_window_weight_admissible η l).eqv.comp
        (equal_fiber_sizes_drop_lowest_digit j))
      (hG.prepend_digit_flat h))
    (fun _ _ ↦ rfl) fun _ ↦ hG.prepend_box_tail_complement_eq_full h

theorem prepend_digit_box_prime_shear {L L' : DigitSampleSpace → ZMod (p ^ (j + 1))} (hL : IsLocallyUniform (commonRefinement L L')) :
    prependDigitFiltration G (fun ω ↦ L ω + p * L' ω) ⊞₂ G.up (j + 1) L' =
      prependDigitFiltration G L ⊞₂ G.up (j + 1) L' := by
  have v := uniform_comp_bijective (joint_uniform_comp_uniform_maps hL (equal_fiber_sizes_of_equiv $ .ofBijective _ $
    bijective_low_digit_and_drop j) (equal_fiber_sizes_truncate j.le_succ)) (Equiv.prodAssoc ..).bijective
  simp [Function.comp_def] at v
  obtain ⟨_, u, i⟩ := locally_uniform_pair_iff.1 v
  obtain ⟨a, b, -⟩ := locally_uniform_pair_iff.1 u
  have f := hG.is_equivariant_replication_family.eqv
  have r {x} (t : IsFixedOverVariable _ x) := (box_dist_assoc_of_indep i (partitionFiltration_replication_bound i.1)
    (partitionFiltration_fixed_by_stabilizer i.1) t ((f.idempotent_fixes_image b).mono $ determined_by_pair_right _ _)).2
  simp [prependDigitFiltration, PrimePowerFiltration.up, Function.comp_def,
    ← shift_digit_truncation_eq_mul_base, drop_digit_and_low_digit_add_shift]
  rw [← r ((f.idempotent_fixes_image (locally_uniform_pair_iff.1 $ joint_uniform_add_keep_second u).1).mono
    fun _ _ e ↦ congrArg (fun q ↦ q.1 + q.2) e), hG.flat _ _ u,
    r ((f.idempotent_fixes_image a).mono $ determined_by_pair_left _ _)]

/-- The prepended filtration pairs with the lift by the base mass, the tail complement pairs to zero, and nonnegative combinations remain nonnegative. -/
theorem prepend_pairings_and_box_nonnegative {L} (hL : IsLocallyUniform L) : conePairing (prependDigitFiltration G L) (G.up (j + 1) L) = j * windowLogWidth η ∧
    conePairing (tailComplementFiltration D η l j L) (G.up (j + 1) L) = 0 ∧
    ∀ a b : ℝ≥0, IsNonpositiveOnFixedPoints (a • prependDigitFiltration G L ⊞₂ b • G.up (j + 1) L) := by
  obtain ⟨u, t, l', -, m, -⟩ := hG.up_filtration_properties h j.le_succ
  have f := hG.successor_filtration_regular h
  have c : IsEquivariantReplicationFamily (tailComplementFiltration D η l j) :=
    equivariant_replication_comp_uniform (weighted_digit_filtration_regular fun _ ↦ complement_window_weight_admissible η l) $
      equal_fiber_sizes_drop_lowest_digit j
  have x := f.eqv.idempotent_fixes_image hL
  have y := c.eqv.idempotent_fixes_image hL
  have p := norm_sq_sub_error_le_pairing (f := id) u (ϱ := 1) (by simpa using l') hL.1 hL x $
    exact_shift_of_digit_le_uniform hG.up_le_prepend_digit hL
  have z := pairing_invariant_nonneg_of_self_le u t hL $ y.fixed_over_finite_digits_of_local hL.1
  have e := hG.prepend_box_tail_complement_eq_full h hL
  have r := (pairing_sum_le_pairing_box ..).trans_eq $
    (congrArg _ e).trans $ (cone_pairing_comm ..).trans $ m L hL
  rw [Function.id_comp, hG.radial_norm_sq_eq_weighted_rank_sum h (hL.comp $ equal_fiber_sizes_truncate j.le_succ)] at p
  obtain ⟨B, b⟩ := exists_block_of_uniform hL
  have a := x.on b.ge
  obtain ⟨o, w, v, k⟩ := complementPair ⟨f.replication_bound L hL, a⟩ ⟨c.replication_bound L hL, y.on b.ge⟩ $ e.trans b.top.symm
  refine ⟨?_, ?_, fun s q ↦ ?_⟩
  all_goals try rw [cone_pairing_comm]; linarith
  rw [cone_box_comm]
  refine (replication_bound_box_either_opposite o ⟨f.replication_bound L hL, a.finite_support_of_local_fixedness⟩
    ⟨w, v.finite_support_of_local_fixedness⟩ ((u.replication_bound L hL).smul q)
    ((k _ $ (block_fixed_set_is_closed_cone B).1.smul q _ $ (u.eqv.idempotent_fixes_image hL).on b.ge).2 ?_) s).1
  simp [b.top, cone_pairing_smul_left, ← mul_add]
  gcongr
  rw [cone_pairing_comm, m L hL]
  linarith

theorem tail_complement_filtration_regular : IsEquivariantReplicationFamily (tailComplementFiltration D η l j) :=
  equivariant_replication_comp_uniform (weighted_digit_filtration_regular fun _ ↦ complement_window_weight_admissible η l)
    (equal_fiber_sizes_drop_lowest_digit j)

/-- The prepended and lifted filtrations agree asymptotically with their respective weighted digit models. -/
theorem prepend_and_up_equiv_weighted {L} (hL : IsLocallyUniform L) : IsReductionCompatible (truncationSumFiltration W (j + 1) L) (prependDigitFiltration G L) (degreeDefect D η l j 1 1 L) ∧
    IsReductionCompatible (truncationSumFiltration W (j + 1) L) (G.up (j + 1) L) (degreeDefect D η l j 1 0 L) := by
  obtain ⟨x, y, i⟩ := uniform_first_tail_indep hL
  unfold degreeDefect
  constructor
  · convert segment_relation_box_indep_factor i (partitionFiltration_replication_bound x.1)
      (partitionFiltration_fixed_by_stabilizer x.1) ((truncation_sum_equivariant _).idempotent_fixes_image y)
      (hG.is_equivariant_replication_family.eqv.idempotent_fixes_image y)
      ((weighted_digit_filtration_regular fun _ ↦ isDigitWeight_windowIndicator η l).eqv.idempotent_fixes_image y)
      j (hG.tendsto_of_approximation _ y) using 1
    exact (truncation_sum_succ hL).1
    rfl
    obtain ⟨_, t, b, -⟩ := D.flat $ uniform_full_digit_tuple hL
    refine (finset_box_range_succ_head t fun i hi ↦ b _ ⟨i, hi⟩ $ successor_digit_weight_admissible (.const 1) i).trans ?_
    rw [show successorDigitWeight η l j 1 1 0 = 1 by
      ext
      cases j <;> simp [successorDigitWeight, windowIndicator, Set.indicator, apply_ite₂, apply_ite], D.one _ x]
    congr 1
    exact finset_box_fold_congr_on fun i hi ↦ by
      simp [successorDigitWeight, Function.comp_def, digit_drop_lowest_digit]
      split_ifs <;> simp_all
      omega
  · convert (hG.up_filtration_properties h j.le_succ).2.2.2.2.2 L hL using 4
    simp [successorDigitWeight]

set_option linter.unusedVariables false in
theorem next_up_le_prepend_of_between {G' : PrimePowerFiltration W (j + 1)} (hG' : IsEquivariantReplicationFamily G') (hF : Le G' (kernelPartitionFiltration W)) (h₁ : Le (G.up (j + 1)) G')
    (h₂ : Le G' (prependDigitFiltration G)) : Le (G'.up (j + 2)) (prependDigitFiltration G') := by
  obtain ⟨u, -, f, -⟩ := hG.up_filtration_properties h j.le_succ
  have e := @equal_fiber_sizes_truncate p _ _ _ j.succ.le_succ
  refine Le.trans (hG'.eqv.comp e) (equivariant_replication_comp_uniform (hG.successor_filtration_regular h) e)
    (prepend_digit_regular hG').eqv (digit_le_comp_uniform_additive h₂ e $ zmod_truncate_add $ by omega) ?_
  simpa [Le, PrimePowerFiltration.up, prependDigitFiltration, Function.comp_def, zmod_digit_truncate j.succ_pos j.succ.le_succ,
    truncate_commutes_with_drop_digit j.le_succ] using prepend_digit_mono u.eqv f hG'.eqv h₁

end IsDiscriminantCoprimePrime

end Shukta.DigitFiltrations
