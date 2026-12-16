module

public import DigitFiltration.Assembly.ProfileOrder
import DigitFiltration.Projective.SlicesAndFlats
public import DigitFiltration.Shears.CarrylessComparison
import DigitFiltration.Lifts.AdaptedResidueBases
import DigitFiltration.Lifts.PlaneWindowEstimates
import DigitFiltration.Replication.RescaledBlocks
public import DigitFiltration.Windows.AnalyticSetup
import DigitFiltration.Windows.GeometricApproximation
public import DigitFiltration.Profiles.GaussianMomentBoundsPart2
public import DigitFiltration.Lifts.PrimePowerWindows
public import DigitFiltration.Profiles.LogarithmicMeasure
public import DigitFiltration.Equivariance.RayEquivalence
public import DigitFiltration.Replication.IndependentCones
public import DigitFiltration.Probability.FreshBlockSampling
public import DigitFiltration.Equivariance.PrimePowerActions
public import Filtration.Geometry.CatZeroSpaces
public import DigitFiltration.Profiles.GaussianMomentBounds

/-! Constructs common flat cones for uniform digit families and proves product formulas, entropy distance bounds, and norm bounds for assembled boxes. -/

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : DigitSampleSpace → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A B : σ → ℕ → ℝ → ℝ≥0} {F : DigitSampleSpace → σ → ZMod (p ^ n)}

/-- A jointly uniform digit family admits a common flat cone whose coordinate subcones are orthogonal and whose elements are fixed and replicable. -/
private theorem exists_flat_cone_for_digit_family (hF : IsLocallyUniform F) : ∃ ℒ : Set W.M.F, IsFlatSubcone ℒ ∧
    (∀ α x, Cone (S.small_bias_family n (fun ω ↦ F ω α)) x → x ∈ ℒ) ∧ (∀ x ∈ ℒ, IsNonpositiveOnFixedPoints x ∧ IsFixedOverVariable F x) ∧
    ∀ α α' x x', α ≠ α' → Cone (S.small_bias_family n (fun ω ↦ F ω α)) x → Cone (S.small_bias_family n (fun ω ↦ F ω α')) x' →
      conePairing x x' = 0 :=
  S.exists_flat_cone_orthogonal_digit_parts (E := fun α ω ↦ F ω α) hF

omit [W.IsDense] in
private theorem uniform_of_distinct_digit_coordinates (hF : IsLocallyUniform F) α : IsLocallyUniform fun ω ↦ F ω α :=
  ((locally_uniform_pi_iff (E := fun α ω ↦ F ω α)).1 hF).1 α

omit [W.IsDense] in
private theorem dist_sq_eq_digit_cone_pairing (x y : W.M.F) : dist x y ^ 2 = conePairing x x + conePairing y y - 2 * conePairing x y := by
  simp only [conePairing, dist_self]
  ring

/-- Packages the sum and the second component of a pair into a sum-indexed family by an invertible change of coordinates. -/
private def sumAndRightEquiv : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) where
  toFun q := Sum.elim (q.1 + q.2) q.2
  invFun f := (fun α ↦ f (Sum.inl α) - f (Sum.inr α), fun α ↦ f (Sum.inr α))
  left_inv q := by ext <;> simp
  right_inv f := by ext (_ | _) <;> simp

/-- Identifies a pair of residue families with a residue family indexed by the disjoint sum. -/
private def concatResidueFamiliesEquiv :=
  (Equiv.sumArrowEquivProdArrow σ σ (ZMod (p ^ n))).symm

private theorem joint_uniform_matching_coordinate_pair {E E' : DigitSampleSpace → σ → ZMod (p ^ n)} (h : IsLocallyUniform (commonRefinement E E')) α :
    IsLocallyUniform (commonRefinement (fun ω ↦ E ω α) fun ω ↦ E' ω α) :=
  h.comp (equal_fiber_sizes_of_surjective_add_hom ((Pi.evalAddMonoidHom (fun _ : σ ↦ ZMod (p ^ n)) α).prodMap
    (Pi.evalAddMonoidHom (fun _ : σ ↦ ZMod (p ^ n)) α)) fun q ↦ ⟨(fun _ ↦ q.1, fun _ ↦ q.2), rfl⟩)

private theorem joint_uniform_distinct_coordinates (hF : IsLocallyUniform F) {α γ} (hαγ : α ≠ γ) :
    IsLocallyUniform (commonRefinement (fun ω ↦ F ω α) fun ω ↦ F ω γ) :=
  hF.comp (equal_fiber_sizes_of_surjective_add_hom ((Pi.evalAddMonoidHom (fun _ : σ ↦ ZMod (p ^ n)) α).prod
    (Pi.evalAddMonoidHom (fun _ : σ ↦ ZMod (p ^ n)) γ)) fun q ↦
      ⟨Function.update (fun _ ↦ q.2) α q.1, Prod.ext (by simp) (by simp [Function.update_of_ne hαγ.symm])⟩)

open Function in
/-- Updates a residue coordinate by a unit multiple of itself plus a multiple of another coordinate. -/
private def residueRowShearEquiv {α γ : σ} (hαγ : α ≠ γ) (β : (ZMod (p ^ n))ˣ) (c : ZMod (p ^ n)) :
    (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) where
  toFun x := update x α (β * x α + c * x γ)
  invFun x := update x α ((β⁻¹ : (ZMod (p ^ n))ˣ) * (x α - c * x γ))
  left_inv x := by
    funext j
    rcases eq_or_ne j α with rfl | hj
    · simp [update_of_ne hαγ.symm]
    · simp [update_of_ne hj]
  right_inv x := by
    funext j
    rcases eq_or_ne j α with rfl | hj
    · simp [update_of_ne hαγ.symm]
    · simp [update_of_ne hj]

omit [W.IsDense] in
private theorem cone_pairing_self (x : W.M.F) : conePairing x x = radialNorm x ^ 2 := by
  simp only [conePairing, dist_self]
  ring

open Real Set in
private theorem log_digit_measure_real_univ : (logDigitMeasure p).real univ = log p := by
  have h1 : (logDigitMeasure p).real univ = ((logDigitMeasure p).map log).real univ := by
    rw [measureReal_def, measureReal_def, Measure.map_apply measurable_log MeasurableSet.univ,
      preimage_univ]
  have log_node_abs_le_sq : 0 ≤ log p := log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  rw [h1, DigitReplication.map_logDigitMeasure_log, measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    volume_Ico, zero_add, sub_zero, ENNReal.toReal_ofReal log_node_abs_le_sq]

theorem digit_box_replication_family (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) : IsEquivariantReplicationFamily (assembleDigitBox S n A) := by
  refine ⟨fun g E hE ↦ ?_, fun E hE ↦ ?_⟩
  · simp only [assembleDigitBox, smul_finset_box_fold]
    exact finset_box_fold_congr_on fun α _ ↦ (prime_power_digit_replication_family S (hA α)).eqv g _ (uniform_of_distinct_digit_coordinates hE α)
  · obtain ⟨ℒ, hCommonFlatSubcone, hmem, hN, -⟩ := exists_flat_cone_for_digit_family S hE
    exact (hN _ (hCommonFlatSubcone.finset_box_fold_mem_cone fun α _ ↦ hmem α _ (prime_power_assembly_mem_cone S (hA α)))).1

theorem digit_box_stabilizer_fixed (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) (hF : IsLocallyUniform F) : IsFixedOverVariable F (assembleDigitBox S n A F) := by
  obtain ⟨ℒ, hCommonFlatSubcone, hmem, hN, -⟩ := exists_flat_cone_for_digit_family S hF
  exact (hN _ (hCommonFlatSubcone.finset_box_fold_mem_cone fun α _ ↦ hmem α _ (prime_power_assembly_mem_cone S (hA α)))).2

theorem assemble_digit_box_add (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) (hB : ∀ α, IsBoundedDecreasingDigitProfile n (B α)) (hF : IsLocallyUniform F) :
    assembleDigitBox S n (A + B) F = assembleDigitBox S n A F ⊞₂ assembleDigitBox S n B F := by
  obtain ⟨ℒ, hCommonFlatSubcone, hmem, -, -⟩ := exists_flat_cone_for_digit_family S hF
  refine Eq.trans ?_ (hCommonFlatSubcone.finset_box_fold_pointwise_box (fun α _ ↦ hmem α _ (prime_power_assembly_mem_cone S (hA α))) fun α _ ↦ hmem α _ (prime_power_assembly_mem_cone S (hB α)))
  exact finset_box_fold_congr_on fun α _ ↦ assemble_prime_power_add S (hA α) (hB α) (uniform_of_distinct_digit_coordinates hF α)

theorem assemble_digit_box_smul (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) (t : ℝ≥0) (hF : IsLocallyUniform F) :
    assembleDigitBox S n (t • A) F = t • assembleDigitBox S n A F := by
  simp only [assembleDigitBox, smul_box_fold_finset]
  exact finset_box_fold_congr_on fun α _ ↦ assemble_prime_power_smul S (hA α) t (uniform_of_distinct_digit_coordinates hF α)

/-- The cone pairing of two assembled digit boxes with common jointly uniform residues is the sum of the coordinate profile pairings. -/
theorem pairing_digit_box_eq_sum (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) (hB : ∀ α, IsBoundedDecreasingDigitProfile n (B α)) (hF : IsLocallyUniform F) :
    conePairing (assembleDigitBox S n A F) (assembleDigitBox S n B F) = ∑ α, limitTowerPairing p n (A α) (B α) := by
  obtain ⟨ℒ, hCommonFlatSubcone, hmem, -, hOrthogonalPairings⟩ := exists_flat_cone_for_digit_family S hF
  simp only [assembleDigitBox]
  rw [hCommonFlatSubcone.flat_pairing_convolution_sums (fun α _ ↦ hmem α _ (prime_power_assembly_mem_cone S (hA α))) fun α _ ↦ hmem α _ (prime_power_assembly_mem_cone S (hB α))]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_eq_single α (fun β _ hβ ↦ hOrthogonalPairings α β _ _ (Ne.symm hβ) (prime_power_assembly_mem_cone S (hA α)) (prime_power_assembly_mem_cone S (hB β)))
    (by simp)]
  exact pairing_assemble_prime_power S (hA α) (hB α) (uniform_of_distinct_digit_coordinates hF α)

open Finset in
/-- The squared distance between boxes assembled with common jointly uniform residues is the sum of the component squared profile distances. -/
theorem dist_sq_digit_box_eq_sum (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) (hB : ∀ α, IsBoundedDecreasingDigitProfile n (B α)) (hF : IsLocallyUniform F) :
    dist (assembleDigitBox S n A F) (assembleDigitBox S n B F) ^ 2 = ∑ α, submoduleDimensionGap p n (A α) (B α) := by
  rw [dist_sq_eq_digit_cone_pairing, pairing_digit_box_eq_sum S hA hA hF, pairing_digit_box_eq_sum S hB hB hF, pairing_digit_box_eq_sum S hA hB hF, mul_sum,
    ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun α _ ↦ ?_
  have hα := uniform_of_distinct_digit_coordinates hF α
  rw [← dist_sq_assemble_prime_power S (hA α) (hB α) hα, dist_sq_eq_digit_cone_pairing, pairing_assemble_prime_power S (hA α) (hA α) hα, pairing_assemble_prime_power S (hB α) (hB α) hα,
    pairing_assemble_prime_power S (hA α) (hB α) hα]

open Sum Finset in
/-- Assembly over a disjoint sum factors as the box convolution of the two component assemblies. -/
theorem assemble_digit_box_sum_index {τ} [Fintype τ] [DecidableEq τ] {A : σ ⊕ τ → ℕ → ℝ → ℝ≥0}
    {F} (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) (hF : IsLocallyUniform F) :
    assembleDigitBox S n A F = assembleDigitBox S n (fun α ↦ A (inl α)) (fun ω α ↦ F ω (inl α)) ⊞₂
      assembleDigitBox S n (fun α ↦ A (inr α)) (fun ω α ↦ F ω (inr α)) := by
  obtain ⟨ℒ, hCommonFlatSubcone, hmem, -, -⟩ := exists_flat_cone_for_digit_family S hF
  have hu := fun α ↦ hmem α _ (prime_power_assembly_mem_cone S (hA α))
  have huniv : (univ : Finset (σ ⊕ τ)) =
      univ.map Function.Embedding.inl ∪ univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  simp only [assembleDigitBox]
  rw [huniv, hCommonFlatSubcone.flat_convolution_disjoint_union (disjoint_map_inl_map_inr _ _) (fun i _ ↦ hu i),
    hCommonFlatSubcone.finset_box_map_embedding _ (fun i _ ↦ hu _), hCommonFlatSubcone.finset_box_map_embedding _ (fun i _ ↦ hu _)]
  rfl

open Function Finset in
theorem digit_box_eq_of_dominated_shear (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) {α γ : σ} (hαγ : α ≠ γ) (i : Fin 2)
    (h : ∀ m, ∀ μ ∈ openDigitInterval p, A α (m + i) μ ≤ A γ m μ) (β : (ZMod (p ^ n))ˣ) χ (hF : IsLocallyUniform F) :
    assembleDigitBox S n A (fun ω ↦ update (F ω) α (β * F ω α + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * F ω γ)) =
      assembleDigitBox S n A F := by
  set c : ZMod (p ^ n) := (p : ZMod (p ^ n)) ^ (i : ℕ) * χ with hc
  have hF' : IsLocallyUniform fun ω ↦ residueRowShearEquiv hαγ β c (F ω) := hF.comp (equal_fiber_sizes_of_equiv _)
  obtain ⟨ℒ, hCommonFlatSubcone, hmem, -, -⟩ := exists_flat_cone_for_digit_family S hF
  obtain ⟨ℒ', hComparisonFlatSubcone, hImageOrSpaceMem, -, -⟩ := exists_flat_cone_for_digit_family S hF'
  have hγ' : (fun ω ↦ residueRowShearEquiv hαγ β c (F ω) γ) = fun ω ↦ F ω γ :=
    funext fun ω ↦ update_of_ne hαγ.symm _ _
  have hα' : (fun ω ↦ residueRowShearEquiv hαγ β c (F ω) α) = fun ω ↦ (β : ZMod (p ^ n)) * F ω α + c * F ω γ :=
    funext fun ω ↦ update_self _ _ _
  show finsetBoxFold univ (fun j ↦ assemblePrimePowerDigitFiltration S n (A j) fun ω ↦ residueRowShearEquiv hαγ β c (F ω) j) =
    finsetBoxFold univ fun j ↦ assemblePrimePowerDigitFiltration S n (A j) fun ω ↦ F ω j
  rw [hComparisonFlatSubcone.finset_box_fold_split_two hαγ (fun j ↦ hImageOrSpaceMem j _ (prime_power_assembly_mem_cone S (hA j))), hCommonFlatSubcone.finset_box_fold_split_two hαγ (fun j ↦ hmem j _ (prime_power_assembly_mem_cone S (hA j)))]
  congr 1
  · rw [hα', hγ']
    exact assemble_box_eq_of_unit_shear S (hA α) (hA γ) i h β χ (joint_uniform_distinct_coordinates hF hαγ)
  · exact finset_box_fold_congr_on fun j hj ↦ by
      rw [show (fun ω ↦ residueRowShearEquiv hαγ β c (F ω) j) = fun ω ↦ F ω j from
        funext fun ω ↦ update_of_ne (ne_of_mem_erase (mem_of_mem_erase hj)) _ _]


open Finset in
/-- A uniform bound on all leading digit weights bounds the digit box by that multiple of the joint partition. -/
theorem digit_box_le_smul_partition (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) {ϱ} (h : ∀ α, ∀ μ ∈ openDigitInterval p, A α 0 μ ≤ ϱ) :
    Le (assembleDigitBox S n A) fun F ↦ ϱ • kernelPartitionFiltration W F := by
  intro E E' hJointUniformity
  have hPointwiseCompatibility : IsLocallyUniform E' := by
    have := hJointUniformity.comp (equal_fiber_sizes_of_surjective_add_hom (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
      fun x ↦ ⟨(0, x), rfl⟩)
    exact this
  have hFullFiltrationConvolution : kernelPartitionFiltration W E' = finsetBoxFold univ fun α ↦ kernelPartitionFiltration W fun ω ↦ E' ω α :=
    full_filtration_eq_coord_convolution (e := fun α ω ↦ E' ω α) hPointwiseCompatibility univ fun ω ω' ↦ by simp [funext_iff]
  obtain ⟨ℒ, hCommonFlatSubcone, hmem, -, -⟩ := exists_flat_cone_for_digit_family S (F := fun ω ↦ sumAndRightEquiv (E ω, E' ω))
    (hJointUniformity.comp (equal_fiber_sizes_of_equiv sumAndRightEquiv))
  obtain ⟨ℒ', hComparisonFlatSubcone, hImageOrSpaceMem, -, -⟩ := exists_flat_cone_for_digit_family S (F := fun ω ↦ concatResidueFamiliesEquiv (E ω, E' ω))
    (hJointUniformity.comp (equal_fiber_sizes_of_equiv concatResidueFamiliesEquiv))
  show assembleDigitBox S n A (fun ω ↦ E ω + E' ω) ⊞₂ ϱ • kernelPartitionFiltration W E' = assembleDigitBox S n A E ⊞₂ ϱ • kernelPartitionFiltration W E'
  rw [hFullFiltrationConvolution, smul_box_fold_finset]
  refine (hCommonFlatSubcone.finset_box_fold_pointwise_box (s := univ) (u := fun α ↦ assemblePrimePowerDigitFiltration S n (A α) fun ω ↦ E ω α + E' ω α)
    (v := fun α ↦ ϱ • kernelPartitionFiltration W fun ω ↦ E' ω α) (fun α _ ↦ hmem (Sum.inl α) _ (prime_power_assembly_mem_cone S (hA α)))
    (fun α _ ↦ hCommonFlatSubcone.smul ϱ _ (hmem (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl)))))).symm.trans
    (Eq.trans ?_ (hComparisonFlatSubcone.finset_box_fold_pointwise_box (u := fun α ↦ assemblePrimePowerDigitFiltration S n (A α) fun ω ↦ E ω α)
    (v := fun α ↦ ϱ • kernelPartitionFiltration W fun ω ↦ E' ω α) (fun α _ ↦ hImageOrSpaceMem (Sum.inl α) _ (prime_power_assembly_mem_cone S (hA α)))
    (fun α _ ↦ hComparisonFlatSubcone.smul ϱ _ (hImageOrSpaceMem (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl)))))))
  exact finset_box_fold_congr_on fun α _ ↦ assemble_le_smul_partition S (hA α) (h α) _ _ (joint_uniform_matching_coordinate_pair hJointUniformity α)

/-- For two jointly uniform residue families, their boxes differ by at most four times the weight bound times the square root of difference entropy. -/
theorem dist_digit_box_le_sqrt_entropy (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) {ϱ : ℝ≥0} (h : ∀ α, ∀ μ ∈ openDigitInterval p, A α 0 μ ≤ ϱ)
    {F₁ F₂} (h₁ : IsLocallyUniform F₁) (h₂ : IsLocallyUniform F₂) :
    dist (assembleDigitBox S n A F₁) (assembleDigitBox S n A F₂) ≤ 4 * ϱ * √(H fun ω ↦ F₁ ω - F₂ ω) := by
  simpa using dist_bound_of_difference_entropy (digit_box_replication_family S hA).eqv (app_le_app_iff_of_order_reflecting.1 (digit_box_le_smul_partition S hA h)) h₁ h₂

open Real Finset Fintype in
/-- An assembled digit box has radial norm bounded by the maximum digit weight times the square root of the total logarithmic residue size. -/
theorem radial_norm_digit_box_le (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) {ϱ} (h : ∀ α, ∀ μ ∈ openDigitInterval p, A α 0 μ ≤ ϱ) (hF : IsLocallyUniform F) :
    radialNorm (assembleDigitBox S n A F) ≤ ϱ * √(card σ * n * log p) := by
  have hL := log_digit_measure_real_univ (p := p)
  have log_node_abs_le_sq : 0 ≤ log p := log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hb : ∀ α i μ, (restrictToDigitInterval p (A α i) μ : ℝ) ≤ ϱ := by
    intro α i μ
    have hanti : Antitone fun m ↦ A α m μ := antitone_nat_of_succ_le fun m ↦ (hA α).2.2.1 m μ
    by_cases hμ : μ ∈ openDigitInterval p
    · simp only [restrictToDigitInterval, Set.indicator, hμ, if_true]
      exact NNReal.coe_le_coe.2 ((hanti (Nat.zero_le i)).trans (h α μ hμ))
    · simp [restrictToDigitInterval, Set.indicator, hμ]
  have hg : ∀ α, limitTowerPairing p n (A α) (A α) ≤ n * ((ϱ : ℝ) ^ 2 * log p) := by
    intro α
    have hi : ∀ i, digitWeightPairing p (restrictToDigitInterval p (A α i)) (restrictToDigitInterval p (A α i)) ≤ (ϱ : ℝ) ^ 2 * log p := by
      intro i
      have hc : ∫ _μ, ((ϱ : ℝ) ^ 2) ∂logDigitMeasure p = (ϱ : ℝ) ^ 2 * log p := by
        simp only [integral_const, smul_eq_mul, ← measureReal_def, hL]
        ring
      rw [← hc]
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ ↦ by positivity)
        (integrable_const _) (Filter.Eventually.of_forall fun μ ↦ ?_)
      have := hb α i μ
      have h0 := NNReal.coe_nonneg (restrictToDigitInterval p (A α i) μ)
      dsimp only
      nlinarith
    calc limitTowerPairing p n (A α) (A α) ≤ ∑ _i ∈ range n, (ϱ : ℝ) ^ 2 * log p :=
          sum_le_sum fun i _ ↦ hi i
      _ = n * ((ϱ : ℝ) ^ 2 * log p) := by simp
  have hpos : 0 ≤ (card σ : ℝ) * n * log p := by positivity
  have hsq : radialNorm (assembleDigitBox S n A F) ^ 2 ≤ ((ϱ : ℝ) * √(card σ * n * log p)) ^ 2 := by
    rw [mul_pow, sq_sqrt hpos, ← cone_pairing_self, pairing_digit_box_eq_sum S hA hA hF]
    calc ∑ α, limitTowerPairing p n (A α) (A α) ≤ ∑ _α : σ, n * ((ϱ : ℝ) ^ 2 * log p) :=
          sum_le_sum fun α _ ↦ hg α
      _ = _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul]
        ring
  calc radialNorm (assembleDigitBox S n A F) = √(radialNorm (assembleDigitBox S n A F) ^ 2) := (sqrt_sq dist_nonneg).symm
    _ ≤ √(((ϱ : ℝ) * √(card σ * n * log p)) ^ 2) := sqrt_le_sqrt hsq
    _ = _ := sqrt_sq (by positivity)

end ShuktaAnalysis.Cone
namespace ShuktaAnalysis.Cone.FlatDigitConvolution
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {n : ℕ}

/-- Restricts the difference between consecutive digit weights to the digit interval. -/
def restrictedProfileDiff (p : ℕ) (a : ℕ → ℝ → ℝ≥0) m := restrictToDigitInterval p (a m - a (m + 1))

def low (p : ℕ) (a : ℕ → ℝ → ℝ≥0) m i := if i < m + 1 then restrictedProfileDiff p a m else 0

theorem is_small_bias_restrict_of_bounded {f : ℝ → ℝ≥0} (hf : Measurable f) {B : ℝ≥0} (hB : ∀ μ, f μ ≤ B) : IsSupportedDigitWeight p (restrictToDigitInterval p f) := by
  refine ⟨⟨hf.indicator (measurableSet_Ioo), ⟨B, ?_⟩⟩,
    fun μ hμ ↦ Set.indicator_of_notMem hμ f⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ f μ).trans (hB μ)

theorem is_digit_weight_finset_sum s {f : ℕ → ℝ → ℝ≥0} (h : ∀ q, IsDigitWeight p (f q)) :
    IsDigitWeight p (∑ q ∈ s, f q) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact IsDigitWeight.const (p := p) 0
  | insert q s hq ih => rw [Finset.sum_insert hq]; exact (h q).add ih

open Finset in
omit [Fact p.Prime] in
/-- Summing all prefix differences reconstructs the restricted profile when it decreases and vanishes at the terminal depth. -/
theorem sum_prefix_diffs_eq_restricted_profile {a : ℕ → ℝ → ℝ≥0} (hanti : ∀ m μ, a (m + 1) μ ≤ a m μ) (hVanishing : ∀ m, n ≤ m → a m = 0)
    {i} (hi : i < n) μ : ∑ m ∈ range n, low p a m i μ = restrictToDigitInterval p (a i) μ := by
  have hPrefixDiffApply : ∀ m, low p a m i μ = if i ≤ m then restrictToDigitInterval p (a m - a (m + 1)) μ else 0 := by
    intro m
    unfold low restrictedProfileDiff
    by_cases h : i < m + 1
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
      rfl
  simp only [hPrefixDiffApply]
  by_cases hμ : μ ∈ openDigitInterval p
  · simp only [restrictToDigitInterval, Set.indicator_of_mem hμ, Pi.sub_apply]
    have hA : Antitone fun m ↦ a m μ := antitone_nat_of_succ_le fun m ↦ hanti m μ
    have step : ∀ N, i ≤ N →
        ∑ m ∈ range N, (if i ≤ m then a m μ - a (m + 1) μ else 0) = a i μ - a N μ := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base =>
        rw [tsub_self]
        exact sum_eq_zero fun m hm ↦ if_neg (by simp at hm; omega)
      | succ N hN ih =>
        rw [sum_range_succ, ih, if_pos hN, tsub_add_tsub_cancel (hA hN) (hA (Nat.le_succ N))]
    rw [step n hi.le, hVanishing n le_rfl]
    simp
  · simp only [restrictToDigitInterval, Set.indicator_of_notMem hμ, ite_self, sum_const_zero]

open Finset in
/-- In a flat subcone, a finite box remains in the cone and pairs with any fixed cone member by summing the individual pairings. -/
theorem finset_box_mem_and_pairing_sum {𝒦} (h : IsFlatSubcone 𝒦) {u} {z : W.M.F} (hz : z ∈ 𝒦) :
    ∀ k, (∀ i < k, u i ∈ 𝒦) →
      finsetBoxFold (range k) u ∈ 𝒦 ∧ conePairing z (finsetBoxFold (range k) u) = ∑ m ∈ range k, conePairing z (u m)
  | 0, _ => by simp [h.zero, conePairing, radialNorm]
  | k + 1, hu => by
    obtain ⟨hm, hs⟩ := finset_box_mem_and_pairing_sum h hz k fun i hi ↦ hu i (by omega)
    rw [DigitCombination.finset_box_range_succ_last h hu, sum_range_succ, h.add _ hm _ (hu k (by omega)) _ hz, hs]
    exact ⟨h.box _ hm _ (hu k (by omega)), rfl⟩

variable {W' : PrimeFiberFilteredSystem p}

theorem filtration_box_assoc_of_mem_flat_subcone {𝒦} (h : IsFlatSubcone 𝒦) {x y z : W'.M.F} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦)
    (hz : z ∈ 𝒦) : (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have e := DigitCombination.box_interchange_of_pairing_representers h hy hz hx h.zero
  simp only [box_zero_right] at e
  rw [cone_box_comm x (y ⊞₂ z), e, cone_box_comm y x]

theorem box_left_comm_of_mem_flat_subcone {𝒦} (h : IsFlatSubcone 𝒦) {x y r : W'.M.F} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦)
    (hr : r ∈ 𝒦) : x ⊞₂ (y ⊞₂ r) = y ⊞₂ (x ⊞₂ r) := by
  rw [← filtration_box_assoc_of_mem_flat_subcone h hx hy hr, cone_box_comm x y, filtration_box_assoc_of_mem_flat_subcone h hy hx hr]

theorem box_fold_mem_of_closed_under_box {𝒦 : Set W'.M.F} (h : IsFlatSubcone 𝒦) :
    ∀ {l : List W'.M.F}, (∀ x ∈ l, x ∈ 𝒦) → l.foldr (· ⊞₂ ·) 0 ∈ 𝒦
  | [], _ => h.zero
  | x :: l, hl => h.box _ (hl x List.mem_cons_self) _ (box_fold_mem_of_closed_under_box h fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))

open List in
theorem box_fold_eq_of_list_perm {𝒦 : Set W'.M.F} (h : IsFlatSubcone 𝒦) {l₁ l₂ : List W'.M.F} (hp : l₁.Perm l₂) :
    (∀ x ∈ l₁, x ∈ 𝒦) → l₁.foldr (· ⊞₂ ·) 0 = l₂.foldr (· ⊞₂ ·) 0 := by
  induction hp with
  | nil => intro _; rfl
  | cons x _ ih =>
    intro hl
    simp only [foldr_cons]
    rw [ih fun y hy ↦ hl y (mem_cons_of_mem _ hy)]
  | swap x y l =>
    intro hl
    simp only [foldr_cons]
    exact box_left_comm_of_mem_flat_subcone h (hl y (by simp)) (hl x (by simp)) (box_fold_mem_of_closed_under_box h fun z hz ↦ hl z (by simp [hz]))
  | trans p₁ _ ih₁ ih₂ =>
    intro hl
    exact (ih₁ hl).trans (ih₂ fun z hz ↦ hl z (p₁.symm.subset hz))

theorem finset_box_fold_mem_cone {σ} {𝒦} (h : IsFlatSubcone 𝒦) {s} {u : σ → W'.M.F}
    (hu : ∀ i ∈ s, u i ∈ 𝒦) : finsetBoxFold s u ∈ 𝒦 := by
  unfold finsetBoxFold
  refine box_fold_mem_of_closed_under_box h fun x hx ↦ ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)

theorem finset_box_insert_flat {σ} [DecidableEq σ] {𝒦 : Set W'.M.F} (h : IsFlatSubcone 𝒦) {s} {a : σ}
    (ha : a ∉ s) {u : σ → W'.M.F} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : finsetBoxFold (insert a s) u = u a ⊞₂ finsetBoxFold s u := by
  unfold finsetBoxFold
  rw [box_fold_eq_of_list_perm h ((Finset.toList_insert ha).map u) fun x hx ↦ ?_]
  · rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hu i (Finset.mem_toList.1 hi)

theorem finset_box_disjoint_union_flat {σ : Type} [DecidableEq σ] {𝒦 : Set W'.M.F} (h : IsFlatSubcone 𝒦) {s t : Finset σ}
    (hd : Disjoint s t) {u : σ → W'.M.F} (hu : ∀ i ∈ s ∪ t, u i ∈ 𝒦) : finsetBoxFold (s ∪ t) u = finsetBoxFold s u ⊞₂ finsetBoxFold t u := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hat := Finset.disjoint_left.1 hd (Finset.mem_insert_self a s)
    have hd' := Finset.disjoint_of_subset_left (Finset.subset_insert a s) hd
    have hs := fun i hi ↦
      hu i (Finset.mem_union.2 ((Finset.mem_union.1 hi).imp_left (Finset.mem_insert_of_mem)))
    rw [Finset.insert_union, finset_box_insert_flat h (by simp [ha, hat]) fun i hi ↦ hu i (by rwa [Finset.insert_union]),
      ih hd' hs, finset_box_insert_flat h ha fun i hi ↦ hu i (Finset.mem_union_left _ hi)]
    exact (filtration_box_assoc_of_mem_flat_subcone h (hu a (by simp)) (finset_box_fold_mem_cone h fun i hi ↦ hs i (Finset.mem_union_left _ hi))
      (finset_box_fold_mem_cone h fun i hi ↦ hs i (Finset.mem_union_right _ hi))).symm

theorem finset_box_product_flat {σ τ} [DecidableEq σ] [DecidableEq τ] {𝒦 : Set W'.M.F} (h : IsFlatSubcone 𝒦)
    s t {u : σ × τ → W'.M.F} (hu : ∀ q, u q ∈ 𝒦) :
    finsetBoxFold (s ×ˢ t) u = finsetBoxFold s fun α ↦ finsetBoxFold t fun β ↦ u (α, β) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    let f : τ ↪ σ × τ := ⟨fun b ↦ (a, b), fun b b' e ↦ (Prod.mk.inj e).2⟩
    have hf : ∀ b, f b = (a, b) := fun _ ↦ rfl
    have hScaledSetEquality : insert a s ×ˢ t = t.map f ∪ s ×ˢ t := by
      ext ⟨x, y⟩
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_union, Finset.mem_map, hf, Prod.mk.injEq]
      aesop
    have hd : Disjoint (t.map f) (s ×ˢ t) := by
      rw [Finset.disjoint_left]
      rintro q hq hq'
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hq
      exact ha (Finset.mem_product.1 hq').1
    rw [hScaledSetEquality, finset_box_disjoint_union_flat h hd fun q _ ↦ hu q, DigitCombination.finset_box_map_embedding h f fun i _ ↦ hu (f i), ih,
      finset_box_insert_flat h ha fun α _ ↦ finset_box_fold_mem_cone h fun β _ ↦ hu (α, β)]
    rfl

end ShuktaAnalysis.Cone.FlatDigitConvolution
namespace ShuktaAnalysis.Cone
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space FlatDigitConvolution

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : DigitSampleSpace → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : DigitSampleSpace → σ → ZMod (p ^ n)}

open WeightedDigitAssembly in
/-- The assembled prime-power digit filtration is related to the standard digit assembly by the model comparison over the same partition. -/
theorem assembled_filtration_dominated_by_model (ha : IsBoundedDecreasingDigitProfile n a) (hE : IsLocallyUniform E) :
    DigitFiltrations.IsReductionCompatible (truncationSumFiltration W n E) (assemblePrimePowerDigitFiltration S n a E) (weightedDigitFiltration D n (fun i ↦ restrictToDigitInterval p (a i)) E) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hVanishing⟩ := ha
  have hp : 3 ≤ p := by have := S.seven_le_prime; omega
  have hγ : ∀ m, IsSupportedDigitWeight p (restrictedProfileDiff p a m) := fun m ↦
    FlatDigitConvolution.is_small_bias_restrict_of_bounded ((hm m).sub (hm (m + 1))) fun μ ↦ tsub_le_self.trans (hB m μ)
  have hUniformPointwiseBound : ∀ m i, IsDigitWeight p (low p a m i) := fun m i ↦ by
    unfold low
    split_ifs
    · exact (hγ m).1
    · exact IsDigitWeight.const (p := p) 0
  obtain ⟨uniformDigitBlock, hUniformDigitBlock, -⟩ := IsLocallyUniform.exists_lift_of_slice_tuple_mem_up hE (DigitProbability.indep_const_of_local hE.1)
  obtain ⟨hPreservedCondition, -, -, hAllSublatticeElementsSplit, -⟩ := truncation_complement_properties (D := D) hE hUniformDigitBlock
  have hSmallBiasConeFlat := (S.small_bias_cone_is_flat hE).1
  have hModelCardOrDefinition := weighted_digit_filtration_set_flat (D := D) hE
  have hPartialDiffMemCone : ∀ m, m < n → S.G (restrictedProfileDiff p a m) n (m + 1) E ∈ {x | Cone (S.small_bias_family n E) x} := fun m hmn ↦
    Cone.gen (Or.inl ⟨_, _, hγ m, hmn, rfl⟩)
  have hStandardDiffMemModel : ∀ m, weightedDigitFiltration D n (low p a m) E ∈ weightedDigitFiltrationSet D E := fun m ↦ ⟨_, hUniformPointwiseBound m, rfl⟩
  have hPartialDiffPairing : ∀ k m, m < k → k < n → conePairing (S.G (restrictedProfileDiff p a k) n (k + 1) E) (S.G (restrictedProfileDiff p a m) n (m + 1) E) =
      ((m + 1 : ℕ) : ℝ) * digitWeightPairing p (restrictedProfileDiff p a k) (restrictedProfileDiff p a m) := by
    intro k m hClassOrNormalizationEq hIndexBound
    rw [S.gram _ _ n (k + 1) (m + 1) E (hγ k) (hγ m) (by omega) (by omega) hE, Nat.min_eq_right (by omega)]
  have hStandardDiffPairing : ∀ k m, m < k → k < n → conePairing (weightedDigitFiltration D n (low p a k) E) (weightedDigitFiltration D n (low p a m) E) =
      ((m + 1 : ℕ) : ℝ) * digitWeightPairing p (restrictedProfileDiff p a k) (restrictedProfileDiff p a m) := by
    intro k m hClassOrNormalizationEq hIndexBound
    rw [(weighted_digits_add_smul_pairing (D := D) (hUniformPointwiseBound k) (hUniformPointwiseBound m) 1 hE).2.2]
    have hPointwiseTermControl : ∀ i ∈ Finset.range n, (∫ μ, ((low p a k i μ : ℝ) * low p a m i μ) ∂D.m) =
        if i < m + 1 then digitWeightPairing p (restrictedProfileDiff p a k) (restrictedProfileDiff p a m) else 0 := by
      intro i _
      unfold low
      split_ifs <;> first | omega | simp [digitWeightPairing, SingleDigitFiltrationSystem.digit_measure_eq_logDigitMeasure D hp]
    rw [Finset.sum_congr rfl hPointwiseTermControl, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul]
    congr 1
    rw [show (Finset.range n).filter (· < m + 1) = Finset.range (m + 1) from by ext i; simp; omega,
      Finset.card_range]
  have key : ∀ k, k ≤ n → DigitFiltrations.IsReductionCompatible (truncationSumFiltration W n E)
      (finsetBoxFold (Finset.range k) fun m ↦ S.G (restrictedProfileDiff p a m) n (m + 1) E)
      (finsetBoxFold (Finset.range k) fun m ↦ weightedDigitFiltration D n (low p a m) E) := by
    intro k
    induction k with
    | zero => intro _; simp only [Finset.range_zero, DigitCombination.finset_box_fold_empty]; exact IsReductionCompatible.reductionChain_refl _ _
    | succ k ih =>
      intro hk
      have hY : ∀ j, ValuedFiltration.IsSplitAlongFiltration (truncationSumFiltration W n E) (shifted_truncation_complement W n uniformDigitBlock E)
          (finsetBoxFold (Finset.range j) fun m ↦ weightedDigitFiltration D n (low p a m) E) := fun j ↦ by
        rw [box_fold_eq_weighted_digit_sum (D := D) hE _ fun q i ↦ hUniformPointwiseBound q i]
        exact hAllSublatticeElementsSplit _ fun i ↦ by rw [Finset.sum_apply]; exact is_digit_weight_finset_sum _ fun q ↦ hUniformPointwiseBound q i
      have hModelPartialPairingLe : conePairing (finsetBoxFold (Finset.range k) fun m ↦ weightedDigitFiltration D n (low p a m) E) (weightedDigitFiltration D n (low p a k) E) ≤
          conePairing (finsetBoxFold (Finset.range k) fun m ↦ S.G (restrictedProfileDiff p a m) n (m + 1) E) (S.G (restrictedProfileDiff p a k) n (k + 1) E) := by
        rw [cone_pairing_comm, cone_pairing_comm (finsetBoxFold _ _), (finset_box_mem_and_pairing_sum hModelCardOrDefinition (hStandardDiffMemModel k) k fun i _ ↦ hStandardDiffMemModel i).2,
          (finset_box_mem_and_pairing_sum hSmallBiasConeFlat (hPartialDiffMemCone k (by omega)) k fun i hi ↦ hPartialDiffMemCone i (by omega)).2]
        exact le_of_eq (Finset.sum_congr rfl fun m hm ↦ by
          rw [Finset.mem_range] at hm
          rw [hStandardDiffPairing k m hm (by omega), hPartialDiffPairing k m hm (by omega)])
      rw [DigitCombination.finset_box_range_succ_last hSmallBiasConeFlat fun i hi ↦ hPartialDiffMemCone i (by omega),
        DigitCombination.finset_box_range_succ_last hModelCardOrDefinition fun i _ ↦ hStandardDiffMemModel i]
      have hk' :=
        S.lifted_level_ray_equiv_weighted (hγ k) (by omega) hE
      exact (pairing_le_of_ray_equiv hPreservedCondition (hY k) (hAllSublatticeElementsSplit _ (hUniformPointwiseBound k)) (ih (by omega)) hk').2 hModelPartialPairingLe
  have hsum : (finsetBoxFold (Finset.range n) fun m ↦ weightedDigitFiltration D n (low p a m) E) =
      weightedDigitFiltration D n (fun i ↦ restrictToDigitInterval p (a i)) E := by
    rw [box_fold_eq_weighted_digit_sum (D := D) hE _ fun q i ↦ hUniformPointwiseBound q i]
    refine weighted_digits_eq_of_eq_on_interval (fun i hi ↦ ?_) E
    funext μ
    rw [Finset.sum_apply, Finset.sum_apply]
    exact sum_prefix_diffs_eq_restricted_profile hanti hVanishing hi μ
  rw [← hsum]
  exact key n le_rfl

open IsReductionCompatible in
theorem digit_box_even_moment_le_gaussian (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) (hF : IsLocallyUniform F) k :
    Integrable (fun t : ℝ ↦ t ^ (2 * k)) (assembleDigitBox S n A F).slopeMeasure ∧
      ∫ t, t ^ (2 * k) ∂(assembleDigitBox S n A F).slopeMeasure ≤
        (Nat.doubleFactorial (2 * k - 1) : ℝ) * radialNorm (assembleDigitBox S n A F) ^ (2 * k) := by
  have hp : 3 ≤ p := by have := S.seven_le_prime; omega
  let E : σ → DigitSampleSpace → ZMod (p ^ n) := fun α ω ↦ F ω α
  have hE := hF
  obtain ⟨hOriginalDigitsAligned, hind⟩ := locally_uniform_pi_iff.1 hE
  have hDecompositionEq : ∀ α i, IsDigitWeight p (restrictToDigitInterval p (A α i)) := fun α i ↦
    (FlatDigitConvolution.is_small_bias_restrict_of_bounded ((hA α).1 i) ((hA α).2.1.choose_spec i)).1
  have hLocalPairingEstimate := fun α ↦ assembled_filtration_dominated_by_model S (hA α) (hOriginalDigitsAligned α)
  have hdx := fun α ↦ zmodBaseDigit (D := D) (hOriginalDigitsAligned α) hp (hDecompositionEq α) (hLocalPairingEstimate α)
  have hdy := fun α ↦ zmodBaseDigit (D := D) (hOriginalDigitsAligned α) hp (hDecompositionEq α)
    (reductionChain_refl (truncationSumFiltration W n (E α)) (weightedDigitFiltration D n (fun i ↦ restrictToDigitInterval p (A α i)) (E α)))
  have hN := convolution_equiv_of_coordinate_equiv (x := fun α ↦ assemblePrimePowerDigitFiltration S n (A α) (E α))
    (y := fun α ↦ weightedDigitFiltration D n (fun i ↦ restrictToDigitInterval p (A α i)) (E α)) (V := fun α ↦ truncationSumFiltration W n (E α)) hind
    (fun α ↦ ⟨by simpa using (hdx α).1 0, (prime_power_digit_replication_family S (hA α)).eqv.idempotent_fixes_image (hOriginalDigitsAligned α)⟩)
    (fun α ↦ ⟨(weighted_digit_filtration_regular (D := D) (j := n) (hDecompositionEq α)).replication_bound _ (hOriginalDigitsAligned α),
      (weighted_digit_filtration_regular (D := D) (j := n) (hDecompositionEq α)).eqv.idempotent_fixes_image (hOriginalDigitsAligned α)⟩)
    (fun α ↦ truncation_sum_nonnegative_fixed (W := W) (hOriginalDigitsAligned α))
    (fun α ↦ by simpa using (hdx α).1 1) (fun α ↦ by simpa using (hdy α).1 1) hLocalPairingEstimate
  obtain ⟨𝒦, hCone⟩ := exists_digit_frame_flat D hE
  have hb := fun α i hi ↦
    hCone.specialFiberSingleDigitFiltration (hDecompositionEq α i) α i hi
  have hY : (finsetBoxFold Finset.univ fun α ↦ weightedDigitFiltration D n (fun i ↦ restrictToDigitInterval p (A α i)) (E α)) =
      D.digitBoxSum (fun q : σ × Fin n ↦ restrictToDigitInterval p (A q.1 q.2)) (fun q : σ × Fin n ↦ zmodBaseDigit p q.2 ∘ E q.1) := by
    have hProductEstimate := finset_box_product_flat hCone.flat (Finset.univ : Finset σ) (Finset.univ : Finset (Fin n))
      (u := fun q : σ × Fin n ↦ D.specialFiberSingleDigitFiltration (restrictToDigitInterval p (A q.1 q.2)) (zmodBaseDigit p q.2 ∘ E q.1))
      (fun q : σ × Fin n ↦ hb q.1 q.2 q.2.isLt)
    rw [Finset.univ_product_univ] at hProductEstimate
    unfold SingleDigitFiltrationSystem.digitBoxSum
    rw [hProductEstimate]
    refine DigitCombination.finset_box_fold_congr_on fun α _ ↦ ?_
    exact DigitCombination.finset_box_range_eq_fin_univ hCone.flat (hb α)
  have hU := WeightedDigitAssembly.uniform_full_digit_tuple hE
  have hsub : HasGaussianEvenMomentBounds (finsetBoxFold Finset.univ fun α ↦ weightedDigitFiltration D n (fun i ↦ restrictToDigitInterval p (A α i)) (E α)) := by
    rw [hY]
    exact SingleDigitFiltrationSystem.digitBoxSum_has_gaussian_moment_bounds D (γ := fun q : σ × Fin n ↦ restrictToDigitInterval p (A q.1 q.2)) (fun q ↦ hDecompositionEq q.1 q.2)
      (E := fun q : σ × Fin n ↦ zmodBaseDigit p q.2 ∘ E q.1) hU hp
  obtain ⟨hMeasureSliceBounds, hNormPreservation, -⟩ := hN.slopeMeasure
  have hk := hsub k
  rw [← hMeasureSliceBounds, ← hNormPreservation] at hk
  exact hk

end ShuktaAnalysis.Cone
end
end
