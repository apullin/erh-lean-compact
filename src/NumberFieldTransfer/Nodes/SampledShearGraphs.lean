module

public import Amplification.Projective.IntervalShearData
public import NumberFieldTransfer.Sampling.TranslatedBoxes
public import Amplification.Galois.ThetaWitnesses
public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import DigitFiltration.Assembly.ProfileOrder
public import DigitFiltration.Projective.IndexedConvolution
public import DigitFiltration.Fourier.PrimePowerShearEdges
public import Amplification.Windows.InterpolationScales
public import DigitFiltration.Profiles.LogarithmicPairings
public import PrimeEstimate.QuarticSmoothing
public import NumberFieldTransfer.Filtrations.RationalBoxApproximation
public import DigitFiltration.Assembly.TruncationAndStability
public import Amplification.Theta.ProfileInterlacing

/-! Constructs sampled integral nodes with discriminant criteria and builds labeled shear edges from arithmetic interval couplings. -/

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone ShuktaAnalysis.ShiftDigitProfiles ShuktaAnalysis.ShiftProfilePairing

structure CertificateTransfer {p : ℕ} [Fact p.Prime] (W : PrimeFiberFilteredSystem p) (n : ℕ) (firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)) (I₀ : Finset RichIndex)
    (N' : Finset (ZMod p)) (η ζ ρ M : ℝ) {Λ Θ J : Type} [Fintype Θ] [Fintype J] (ν : Θ → Λ) (a a' : J → Λ)
    (sl : Λ → ℤ) (Lv : Λ → DigitSampleSpace → ℤ) : Prop where
  endpoint_family_nonempty : Nonempty Θ
  edge_family_nonempty : Nonempty J
  eq_of_matching_invariants : ∀ j, ((sl (a' j) : ℤ) : ZMod p) = ((sl (a j) : ℤ) : ZMod p)
  edge : ∀ j, Nonempty (PrimePowerShearEdge W n (sl (a j)) firstDigitInput secondDigitInput I₀ (Lv (a j)) (Lv (a' j)) η)
  endpointBounds : ∀ θ, ∃ (v : ℤ) (L' : DigitSampleSpace → ℤ), ((v : ℤ) : ZMod p) = ((sl (ν θ) : ℤ) : ZMod p) ∧
    (Nonempty (PrimePowerShearEdge W n v firstDigitInput secondDigitInput I₀ (Lv (ν θ)) L' η) ∨ Nonempty (PrimePowerShearEdge W n v firstDigitInput secondDigitInput I₀ L' (Lv (ν θ)) η))
  law : ∀ (f : Λ → ℝ) (C : ℝ), (∀ l, |f l| ≤ C) →
    𝔼 θ, f (ν θ) ≤ 𝔼 j, (f (a j) + f (a' j)) / 2 + C * ζ
  atom : ∀ c : ZMod p, ((Finset.univ.filter fun θ => ((sl (ν θ) : ℤ) : ZMod p) = c).card : ℝ) /
    Fintype.card Θ ≤ ρ
  off : ∀ θ, ((sl (ν θ) : ℤ) : ZMod p) ∉ N'
  label_partition_norm_le : ∀ l, radialNorm (kernelPartitionFiltration W (Lv l)) ≤ M
  endpoint_lift_at_prime_power : ∀ θ, ∃ (v : ℤ) (L' : DigitSampleSpace → ℤ),
    (((v : ℤ) : ZMod (p ^ n)) = ((sl (ν θ) : ℤ) : ZMod (p ^ n)) ∧
        Nonempty (PrimePowerShearEdge W n v firstDigitInput secondDigitInput I₀ (Lv (ν θ)) L' η)) ∨
      (((v + p : ℤ) : ZMod (p ^ n)) = ((sl (ν θ) : ℤ) : ZMod (p ^ n)) ∧
        Nonempty (PrimePowerShearEdge W n v firstDigitInput secondDigitInput I₀ L' (Lv (ν θ)) η))

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone ShuktaAnalysis.ShiftDigitProfiles ShuktaAnalysis.ShiftProfilePairing

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W}

open Classical in
def finiteResidueNodes {p : ℕ} (N' : Finset (ZMod p)) : Finset (OnePoint (ZMod p)) :=
  N'.image fun c : ZMod p => (c : OnePoint (ZMod p))

def admissibleResidueClasses (p : ℕ) [Fact p.Prime] (N' : Finset (ZMod p)) : Set (OnePoint (PrimeFieldClosure p)) :=
  {s | ∃ c : ZMod p, s = primePointEmbedding (K := PrimeFieldClosure p) p (c : OnePoint (ZMod p)) ∧ c ∉ N' ∧ c ≠ 0}

def residueClassAtSample (p : ℕ) [Fact p.Prime] {Θ : Type} (c : Θ → ℤ) (G : Subgroup DigitRenamingGroup) (x : Θ × G) : OnePoint (PrimeFieldClosure p) :=
  primePointEmbedding (K := PrimeFieldClosure p) p (((c x.1 : ℤ) : ZMod p) : OnePoint (ZMod p))

def sampleStepFiltration (exteriorLabel : FiltrationMatrixInput D) (n : ℕ) (om : ℕ → ℝ → ℝ≥0) (firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)) (t e : ℝ) (I₀ : Finset RichIndex)
    (G : Subgroup DigitRenamingGroup) {Θ : Type} (lv : Θ → DigitSampleSpace → ℤ) (x : Θ × G) : W.M.F :=
  t.toNNReal • ((equalProfilePairFiltration exteriorLabel n om firstDigitInput secondDigitInput ⊞₂ kernelPartitionFiltration W (lv x.1)) ⊞₂ (1 / 2 + e.toNNReal) • ((x.2 : DigitRenamingGroup) • digitSupportComplement W I₀))

/-- Collects the profile estimates, labeled shear lifts, and projection bounds needed for the random tuple argument. -/
structure ShearGraphEstimateData (exteriorLabel : FiltrationMatrixInput D) (n : ℕ) (firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)) (t lam e S : ℝ) (k i₀ : ℕ)
    (om : ℕ → ℝ → ℝ≥0) (I₀ : Finset RichIndex) (G : Subgroup DigitRenamingGroup) [Fintype G] (N' : Finset (ZMod p))
    {Λ Θ J : Type} [Fintype Θ] [Fintype J] (ν : Θ → Λ) (a a' : J → Λ) (sl : Λ → ℤ) (Lv : Λ → DigitSampleSpace → ℤ)
    (ε₁ δ' δ M η stabilityMargin ζ ρ : ℝ) where
  hw : HasExplicitDigitIntervalCriteria
  hyps : HasShiftProfileConditions t lam e S k i₀ n om
  unitIntervalMeasure : IsLocallyUniform (commonRefinement firstDigitInput secondDigitInput)
  T : PairedFourierApproximations exteriorLabel n firstDigitInput secondDigitInput t lam e k om (finiteResidueNodes N') ε₁ δ'
  base_error_le_comparison_error : δ' ≤ ε₁
  hM : 1 ≤ M
  hn : (n : ℝ) ≤ M
  hnp : n * Real.log p ≤ M
  hSM : S ≤ M
  support_partition_norm_add_one_le : radialNorm (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) + 1 ≤ M
  ht : 1 ≤ t
  hH : HasLocalShearApproximation exteriorLabel n I₀ ![firstDigitInput, secondDigitInput] stabilityMargin (S + n + 2)
  lifts : CertificateTransfer W n firstDigitInput secondDigitInput I₀ N' η ζ ρ M ν a a' sl Lv
  hcard : N'.card = k
  hζ : ζ ≤ 1
  three_le_node_count : 3 ≤ k
  node_count_mul_scale_le_prime : k * t ≤ p
  hG : ∀ g ∈ G, renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀
  hpr : ∀ s : ZMod p, dist (Lift.projectSubgroupFixedPoints G (projFixedOverVariable (restrictDigitCoordinates I₀) (projectiveDigitPair exteriorLabel n (upperInterlacedDigitProfile t lam e om n) (lowerInterlacedDigitProfile t lam e om n) firstDigitInput secondDigitInput
      (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • digitSupportComplement W I₀))
    (projFixedOverVariable (restrictDigitCoordinates I₀) (projFixedOverVariable (restrictDigitCoordinates I₀) (projectiveDigitPair exteriorLabel n (upperInterlacedDigitProfile t lam e om n) (lowerInterlacedDigitProfile t lam e om n) firstDigitInput secondDigitInput
      (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • digitSupportComplement W I₀)) ≤ stabilityMargin
  hη : 0 ≤ η
  support_error_nonneg : 0 ≤ stabilityMargin
  combined_error_le_total_sq : stabilityMargin + 2 * η + ε₁ ≤ δ ^ 2
  hδ1 : δ ^ 2 ≤ 1
  total_error_nonneg : 0 ≤ δ
  base_error_nonneg : 0 ≤ δ'
  window_error_nonneg : 0 ≤ ζ

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.AnalyticSupportNorms
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {Y : ℕ} {ζ : ℝ}
  (T : w.TripleDivisorWitness ω Y ζ)

/-- Enlarging the auxiliary window costs at most the basis cardinality times the original log size plus a constant. -/
theorem log_enlarged_window_le (w : ShuktaAnalyticData L) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    2 * Real.log ((Y : ℝ) * w.tripleFiberCard Y N') ≤
      2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2 := by
  have hle : Y * w.tripleFiberCard Y N' ≤ (Y * N') ^ Fintype.card w.D := by
    unfold ShuktaAnalyticData.tripleFiberCard
    exact Nat.mul_div_le _ _
  have hq : (1 : ℝ) ≤ ((Y * N' : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have key : Real.log ((Y : ℝ) * w.tripleFiberCard Y N') ≤
      (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) := by
    rw [← Real.log_pow]
    rcases Nat.eq_zero_or_pos (Y * w.tripleFiberCard Y N') with h0 | hpos
    · have hReindexedWeightCondition : (Y : ℝ) * w.tripleFiberCard Y N' = 0 := by exact_mod_cast h0
      rw [hReindexedWeightCondition, Real.log_zero]
      exact Real.log_nonneg (one_le_pow₀ hq)
    · apply Real.log_le_log (by exact_mod_cast hpos)
      exact_mod_cast hle
  linarith

theorem two_le_triple_fiber_card (w : ShuktaAnalyticData L) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') : 2 ≤ w.tripleFiberCard Y N' := by
  unfold ShuktaAnalyticData.tripleFiberCard
  obtain ⟨e, he⟩ : ∃ e, Fintype.card w.D = e + 1 := ⟨_, (Nat.succ_pred_eq_of_pos w.card_basis_index_pos).symm⟩
  rw [he, pow_succ, show (Y * N') ^ e * (Y * N') = Y * (N' * (Y * N') ^ e) by ring,
    Nat.mul_div_cancel_left _ (by omega)]
  have h1 : 1 ≤ (Y * N') ^ e := Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (by omega))
  nlinarith

/-- The partition filtration of the arithmetic node encoding obeys a bound in terms of the log window size and the basis cardinality. -/
theorem node_encoding_norm_le_log_card (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (l : Bool × 𝓞 L) :
    radialNorm (w.W.F (IndexedPartitionFiltration.F (Setoid.ker (T.tripleWindowVariable β N' l)))) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  have hKernelCondition : Setoid.ker (T.tripleWindowVariable β N' l) = Setoid.ker (T.timeBitLength β N' l) := by
    refine Setoid.ext fun a b => ?_
    rw [Setoid.ker_def, Setoid.ker_def]
    exact ((ringIntegersIntoInt L).injective.eq_iff).symm
  rw [hKernelCondition]
  show radialNorm (kernelPartitionFiltration w.W (T.timeBitLength β N' l)) ≤ _
  exact (T.radial_norm_window_partition_le w.W β hY hN l).trans (Real.sqrt_le_sqrt (log_enlarged_window_le w hY hN))

/-- The moved support complement satisfies the common logarithmic norm bound for arithmetic partitions. -/
theorem moved_analytic_compl_norm_le (w : ShuktaAnalyticData L) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') {θ : ℝ≥0} (hθ : 0 < θ)
    (hθ₁ : θ ≤ 1) (g : DigitRenamingGroup) :
    radialNorm (w.W.F (((IndexedPartitionFiltration.negUnitStepFiltration ⊤ (w.fieldTripleSupport Y N')).scaleFiltration θ).move g.1)) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  have hR := interval_partitions_and_compl_norm_le w.W hY (two_le_triple_fiber_card w hY hN)
  have hp : (((IndexedPartitionFiltration.negUnitStepFiltration ⊤ (w.fieldTripleSupport Y N')).scaleFiltration θ).move g.1).HasFiniteFiltrationSupport :=
    ShuktaAnalysis.NodeHeightBounds.moved_support_compl_has_finite_support Y (w.tripleFiberCard Y N') hθ g
  have hs : ((IndexedPartitionFiltration.negUnitStepFiltration ⊤ (w.fieldTripleSupport Y N')).scaleFiltration θ).HasFiniteFiltrationSupport :=
    isAdmissibleClass_finiteSupport.scale (digit_complement_input_admissible _) (by exact_mod_cast hθ)
  rw [(FilteredSubspaceSystem.realization_mean_zero_and_norm _ hp).2, hs.norm_move_eq g.2, (digit_complement_input_admissible _).norm_scale_eq_mul (by exact_mod_cast hθ),
    ← (FilteredSubspaceSystem.realization_mean_zero_and_norm w.W (digit_complement_input_admissible _)).2]
  have h0 : 0 ≤ radialNorm (w.W.F (IndexedPartitionFiltration.negUnitStepFiltration ⊤ (w.fieldTripleSupport Y N'))) := dist_nonneg
  calc (θ : ℝ) * radialNorm (w.W.F (IndexedPartitionFiltration.negUnitStepFiltration ⊤ (w.fieldTripleSupport Y N')))
      ≤ 1 * radialNorm (w.W.F (IndexedPartitionFiltration.negUnitStepFiltration ⊤ (w.fieldTripleSupport Y N'))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hθ₁) h0
    _ = radialNorm (digitSupportComplement w.W (w.fieldTripleSupport Y N')) := one_mul _
    _ ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * w.tripleFiberCard Y N')) := hR.2.2
    _ ≤ _ := Real.sqrt_le_sqrt (log_enlarged_window_le w hY hN)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.AnalyticSupportNorms
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.NodeHeightBounds
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {Y : ℕ} {ζ : ℝ}
  (T : w.TripleDivisorWitness ω Y ζ)


theorem basis_repr_sampling_box_point (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (c : w.D) :
    (w.binaryFormBasisPolynomial β).repr (w.basisSamplingBoxPoint β j) c = (((j c : ℕ) + 1 : ℕ) : ℤ) := by
  rw [ShuktaAnalyticData.basisSamplingBoxPoint, Module.Basis.repr_sum_self]

theorem house_grid_basis_element_le (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (hc : 0 ≤ w.fieldConstant) :
    NumberField.house ((w.basisSamplingBoxPoint β j : 𝓞 L) : L) ≤ w.fieldConstant * (Fintype.card w.D * H') := by
  refine (w.uniform_field_degree_estimates.house β (w.basisSamplingBoxPoint β j)).2.trans ?_
  gcongr
  calc ∑ c, (|((w.binaryFormBasisPolynomial β).repr (w.basisSamplingBoxPoint β j) c : ℝ)|) ≤ ∑ _c : w.D, (H' : ℝ) := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [basis_repr_sampling_box_point]
        have hj : (j c : ℕ) + 1 ≤ H' := (j c).isLt
        push_cast
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast hj
    _ = Fintype.card w.D * H' := by simp

theorem house_scaled_grid_basis_element_le (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (hc : 0 ≤ w.fieldConstant)
    (hd : (Fintype.card w.D : ℝ) ≤ w.fieldConstant) :
    NumberField.house ((T.m₀ : L) * (w.basisSamplingBoxPoint β j : L)) ≤ w.fieldConstant ^ 3 * H' := by
  rw [NumberField.house_nat_mul]
  have hu := house_grid_basis_element_le (w := w) β j hc
  have hH : (0 : ℝ) ≤ H' := Nat.cast_nonneg _
  calc (T.m₀ : ℝ) * NumberField.house ((w.basisSamplingBoxPoint β j : 𝓞 L) : L)
        ≤ w.fieldConstant * (w.fieldConstant * (Fintype.card w.D * H')) := mul_le_mul T.divisor_multiplier_le_field_constant hu (NumberField.house_nonneg _) hc
    _ ≤ w.fieldConstant * (w.fieldConstant * (w.fieldConstant * H')) := by gcongr
    _ = w.fieldConstant ^ 3 * H' := by ring

theorem house_window_shift_le : NumberField.house ((T.H : 𝓞 L) : L) ≤ w.fieldConstant * w.idealNormRoot Y := by
  unfold NumberField.house
  exact (NumberField.canonicalEmbedding.norm_le_iff _ _).2 fun φ => (T.emb φ).2

theorem node_value_eq_flag_shift_add_grid (β : L ≃ₐ[ℚ] L) {H' : ℕ} (b : Bool × (w.D → Fin H')) :
    ((T.chartTransformedFamily (w.taggedBasisBoxPoint β b) : 𝓞 L) : L) =
      (if b.1 then (T.H : L) else 0) + (T.m₀ : L) * (w.basisSamplingBoxPoint β b.2 : L) := by
  obtain ⟨val_table_size_le_pow, two_mul_denom_lt_pow⟩ := b
  cases val_table_size_le_pow <;> simp [ShuktaAnalyticData.TripleDivisorWitness.chartTransformedFamily, ShuktaAnalyticData.taggedBasisBoxPoint]

/-- The size conditions on the arithmetic window bound the house of every node by the square of its center. -/
theorem house_interval_node_le_center_sq (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.fieldConstant) (hd : (Fintype.card w.D : ℝ) ≤ w.fieldConstant)
    (hζ : ζ ≤ S⁻¹ ^ 300) (hS : 100 ≤ S) (h3 : 3 * w.fieldConstant ^ 2 * w.fieldSamplingBoxWidth Y S ≤ w.idealNormRoot Y)
    (h2 : 2 * w.fieldConstant * w.idealNormRoot Y ≤ (Y : ℝ) ^ 2) (b : Bool × (w.D → Fin (w.fieldSamplingBoxWidth Y S))) :
    NumberField.house ((T.chartTransformedFamily (w.taggedBasisBoxPoint β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2 := by
  have hc : 0 ≤ w.fieldConstant := by linarith
  have hr : 0 ≤ w.idealNormRoot Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hCardMulLoEq : 0 ≤ w.fieldConstant * w.idealNormRoot Y := mul_nonneg hc hr
  have hm := house_scaled_grid_basis_element_le T β b.2 hc hd
  have hPullbackComparison : w.fieldConstant * (3 * w.fieldConstant ^ 2 * w.fieldSamplingBoxWidth Y S) ≤ w.fieldConstant * w.idealNormRoot Y := mul_le_mul_of_nonneg_left h3 hc
  have hm' : w.fieldConstant ^ 3 * (w.fieldSamplingBoxWidth Y S : ℝ) ≤ w.fieldConstant * w.idealNormRoot Y / 3 := by nlinarith
  rw [node_value_eq_flag_shift_add_grid]
  obtain ⟨val_table_size_le_pow, two_mul_denom_lt_pow⟩ := b
  cases val_table_size_le_pow
  · simp only [Bool.false_eq_true, if_false, zero_add]
    linarith
  · simp only [if_true]
    have hH := house_window_shift_le T
    have hAdditivityLaw := NumberField.house_add_le ((T.H : 𝓞 L) : L) ((T.m₀ : L) * (w.basisSamplingBoxPoint β two_mul_denom_lt_pow : L))
    linarith

/-- The grid and separation bounds ensure that every arithmetic interval node is nonzero. -/
theorem interval_node_ne_zero (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.fieldConstant) (hd : (Fintype.card w.D : ℝ) ≤ w.fieldConstant)
    (hS : 100 ≤ S) (hc : w.fieldConstant ^ 10 ≤ S) (h3 : 3 * w.fieldConstant ^ 2 * w.fieldSamplingBoxWidth Y S ≤ w.idealNormRoot Y)
    (b : Bool × (w.D → Fin (w.fieldSamplingBoxWidth Y S))) :
    T.chartTransformedFamily (w.taggedBasisBoxPoint β b) ≠ 0 := by
  have hc0 : 0 ≤ w.fieldConstant := by linarith
  obtain ⟨val_table_size_le_pow, two_mul_denom_lt_pow⟩ := b
  obtain ⟨c0⟩ := (w.binaryFormBasisPolynomial β).index_nonempty
  have hn : 1 ≤ w.fieldSamplingBoxWidth Y S := by
    have := (two_mul_denom_lt_pow c0).isLt
    omega
  have hu0 : w.basisSamplingBoxPoint β two_mul_denom_lt_pow ≠ 0 := by
    intro h
    have h' := basis_repr_sampling_box_point β two_mul_denom_lt_pow c0
    rw [h, map_zero, Finsupp.zero_apply] at h'
    omega
  have hm0 : (T.m₀ : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 T.divisor_multiplier_pos.ne'
  cases val_table_size_le_pow
  · simpa [ShuktaAnalyticData.TripleDivisorWitness.chartTransformedFamily, ShuktaAnalyticData.taggedBasisBoxPoint] using mul_ne_zero hm0 hu0
  · intro h0
    have hz := congrArg (fun x : 𝓞 L => (x : L)) h0
    rw [node_value_eq_flag_shift_add_grid] at hz
    have hNormNonneg : (T.H : L) + (T.m₀ : L) * (w.basisSamplingBoxPoint β two_mul_denom_lt_pow : L) = 0 := by simpa using hz
    obtain ⟨φ⟩ := (inferInstance : Nonempty (L →+* ℂ))
    have hFirstCoordinateFormula : (T.H : L) = -((T.m₀ : L) * (w.basisSamplingBoxPoint β two_mul_denom_lt_pow : L)) := by linear_combination hNormNonneg
    have h1 := (T.emb φ).1
    have h2 : ‖φ (T.H : L)‖ ≤ w.fieldConstant ^ 3 * w.fieldSamplingBoxWidth Y S := by
      rw [hFirstCoordinateFormula, map_neg, norm_neg]
      exact (NumberField.norm_embedding_le_house _ φ).trans (house_scaled_grid_basis_element_le T β two_mul_denom_lt_pow hc0 hd)
    have hr : 0 ≤ w.idealNormRoot Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hnl : (w.fieldSamplingBoxWidth Y S : ℝ) ≤ w.idealNormRoot Y * S⁻¹ ^ 200 :=
      Nat.floor_le (mul_nonneg hr (pow_nonneg (inv_nonneg.2 (by linarith)) _))
    have hn' : (1 : ℝ) ≤ w.fieldSamplingBoxWidth Y S := by exact_mod_cast hn
    have hWindowScalePos : 0 < w.idealNormRoot Y := by nlinarith
    have hTotalPositive : 0 < S := by linarith
    have hPositiveOrNonneg : 0 ≤ S⁻¹ := inv_nonneg.2 hTotalPositive.le
    have ht : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hp : S⁻¹ ^ 200 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one hPositiveOrNonneg ht (by norm_num)
    have hProfileCoeffUpperBound : w.fieldConstant ^ 4 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num : 4 ≤ 10)).trans hc
    have hSt : S * S⁻¹ ^ 2 = S⁻¹ := by field_simp
    have hinv : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hq : w.fieldConstant ^ 4 * S⁻¹ ^ 200 < 1 := by
      calc w.fieldConstant ^ 4 * S⁻¹ ^ 200 ≤ S * S⁻¹ ^ 2 := by gcongr
        _ = S⁻¹ := hSt
        _ < 1 := hinv
    have e1 : w.fieldConstant * ‖φ (T.H : L)‖ ≤ w.fieldConstant * (w.fieldConstant ^ 3 * w.fieldSamplingBoxWidth Y S) := mul_le_mul_of_nonneg_left h2 hc0
    have e2 : w.fieldConstant ^ 4 * (w.fieldSamplingBoxWidth Y S : ℝ) ≤ w.fieldConstant ^ 4 * (w.idealNormRoot Y * S⁻¹ ^ 200) :=
      mul_le_mul_of_nonneg_left hnl (by positivity)
    have hFirstDerivedBound : w.fieldConstant ^ 4 * S⁻¹ ^ 200 * w.idealNormRoot Y < 1 * w.idealNormRoot Y := mul_lt_mul_of_pos_right hq hWindowScalePos
    have hSecondDerivedBound : w.fieldConstant * (w.fieldConstant ^ 3 * w.fieldSamplingBoxWidth Y S) = w.fieldConstant ^ 4 * (w.fieldSamplingBoxWidth Y S : ℝ) := by ring
    have hOutputRelation : w.fieldConstant ^ 4 * (w.idealNormRoot Y * S⁻¹ ^ 200) = w.fieldConstant ^ 4 * S⁻¹ ^ 200 * w.idealNormRoot Y := by ring
    linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.NodeHeightBounds
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.NodeDiscriminants
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field ShuktaAnalysis.Field.GaloisShuktaAnalysis

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {Y : ℕ} {ζ : ℝ}
  (T : w.TripleDivisorWitness ω Y ζ)

/-- Coprimality of the node discriminant with the prime is equivalent to validity of the corresponding residue classes. -/
theorem discriminant_coprime_iff_valid_classes (β : L ≃ₐ[ℚ] L) {H' : ℕ} {G : Subgroup DigitRenamingGroup} {Hn : ℕ} {t₀ lam σ : ℝ}
    (D : ProjectiveNodeData w Hn t₀ lam σ) (y : Fin D.k → (Bool × (w.D → Fin H')) × G)
    (hZeroComparison : ∀ i, D.integralNodeMatrices i = !![1, -T.chartTransformedFamily (w.taggedBasisBoxPoint β (y i).1); 0, 1]) {P : Nat.Primes} {n : ℕ} (hIn : w.HasFiniteSupportBound ω)
    (hP : P ∈ ω.S) (hn : 1 ≤ n) {N'' : Finset (ZMod P)}
    (hoff : ∀ b : Bool × (w.D → Fin H'), ((T.assemblePairingCoordinates P n (w.taggedBasisBoxPoint β b) : ℤ) : ZMod P) ∉ N'') :
    D.IsDiscriminantCoprimePrime P ↔ IsValidClassTuple (DigitFiltrationRelations.residueClassAtSample (P : ℕ) (T.assemblePairingCoordinates P n ∘ w.taggedBasisBoxPoint β) G) (DigitFiltrationRelations.admissibleResidueClasses (P : ℕ) N'') y := by
  classical
  have hSp : P ∈ w.CoordinateSubspace := hIn hP
  have hι : ∀ x, w.coordinateResidueOrZero P x = w.ι P hSp x := fun x => by simp [ShuktaAnalyticData.coordinateResidueOrZero, hSp]
  set κ : primeFieldAlgClosure P := (((T.localScaleFactor P n).val : ℕ) : primeFieldAlgClosure P) with hκ
  have hEnergyOrPenaltyNonneg : κ ≠ 0 := by
    obtain ⟨u, hu⟩ := (T.perturbed_residue_eq_prime_mul_unit hIn hP hn).1
    have hcop : Nat.Coprime (T.localScaleFactor P n).val ((P : ℕ) ^ (n + 1)) := by
      rw [← hu]; exact ZMod.val_coe_unit_coprime u
    have hcp : Nat.Coprime (T.localScaleFactor P n).val (P : ℕ) :=
      Nat.Coprime.coprime_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero n)) hcop
    rw [hκ, Ne, CharP.cast_eq_zero_iff (primeFieldAlgClosure P) (P : ℕ)]
    intro hd
    exact P.2.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcp.symm hd)
  let f : Fin D.k → ZMod (P : ℕ) := fun i => ((T.assemblePairingCoordinates P n (w.taggedBasisBoxPoint β (y i).1) : ℤ) : ZMod (P : ℕ))
  let e : ZMod (P : ℕ) → OnePoint (primeFieldAlgClosure P) := fun c =>
    ((κ * algebraMap (ZMod (P : ℕ)) (primeFieldAlgClosure P) c : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P))
  have he : Function.Injective e := fun a b h =>
    (algebraMap (ZMod (P : ℕ)) (primeFieldAlgClosure P)).injective (mul_right_injective₀ hEnergyOrPenaltyNonneg (OnePoint.coe_injective h))
  have transportSlotNode : D.chartTransformedFamily P = e ∘ f := by
    funext i
    simp only [ProjectiveNodeData.chartTransformedFamily, hZeroComparison i, Function.comp_apply, e, f]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, hι, map_one, map_neg, one_ne_zero,
      if_false, div_one, neg_neg, T.window_coefficient_residue_factor hIn hP hn, map_intCast]
    rfl
  let r : ZMod (P : ℕ) → OnePoint (PrimeFieldClosure (P : ℕ)) := fun c => primePointEmbedding (K := PrimeFieldClosure (P : ℕ)) (P : ℕ) (c : OnePoint (ZMod (P : ℕ)))
  have hr : Function.Injective r := fun a b h => OnePoint.coe_injective ((primePointEmbedding (K := PrimeFieldClosure (P : ℕ)) (P : ℕ)).injective h)
  have hd : DigitFiltrationRelations.residueClassAtSample (P : ℕ) (T.assemblePairingCoordinates P n ∘ w.taggedBasisBoxPoint β) G ∘ y = r ∘ f := rfl
  unfold ProjectiveNodeData.IsDiscriminantCoprimePrime IsValidClassTuple
  rw [transportSlotNode, hd]
  refine and_congr ((he.of_comp_iff f).trans (hr.of_comp_iff f).symm) (forall_congr' fun i => ?_)
  have h0 : ((0 : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) = e 0 := by simp [e]
  rw [h0, Function.comp_apply, he.ne_iff]
  show f i ≠ 0 ↔ r (f i) ∈ DigitFiltrationRelations.admissibleResidueClasses (P : ℕ) N''
  constructor
  · intro h
    exact ⟨f i, rfl, hoff _, h⟩
  · rintro ⟨c, hc, -, hc0⟩ h
    exact hc0 ((hr hc).symm.trans h)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.NodeDiscriminants
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

namespace ShuktaAnalyticData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)
variable {H' k : ℕ} {G : Subgroup DigitRenamingGroup} [Fintype G]

/-- Embeds an index as a constant basis-coordinate vector in the larger grid. -/
def constantGridIndex (hk : k ≤ H') (i : Fin k) : w.D → Fin H' := fun _ => ⟨i, lt_of_lt_of_le i.2 hk⟩

/-- Uses the constant grid vectors, the false flag, and the identity group element to form a canonical tuple. -/
def canonicalNodeTuple (hk : k ≤ H') : Fin k → (Bool × (w.D → Fin H')) × G := fun i => ((false, w.constantGridIndex hk i), 1)

theorem house_shear_matrix_entry_le {Y : ℕ} (hY : 1 ≤ Y) {a : 𝓞 L} (ha : NumberField.house (a : L) ≤ (Y : ℝ) ^ 2) (i j : Fin 2) :
    NumberField.house (((!![1, -a; 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)) i j : 𝓞 L) : L) ≤ ((Y ^ 2 : ℕ) : ℝ) := by
  have h1 : (1 : ℝ) ≤ ((Y ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hY
  have hBaseChangeRel : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_pow (1 : L) 0
  have hVanishing : NumberField.house (0 : L) = 0 := by simp [NumberField.house]
  have hneg : NumberField.house (-(a : L)) = NumberField.house (a : L) := by simp [NumberField.house]
  fin_cases i <;> fin_cases j <;> simp [hBaseChangeRel, hVanishing, hneg] <;> push_cast <;> linarith

end ShuktaAnalyticData

namespace ShuktaAnalyticData.TripleDivisorWitness
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {Y : ℕ} {ζ : ℝ}
  (T : w.TripleDivisorWitness ω Y ζ)
variable {H' k : ℕ} {G : Subgroup DigitRenamingGroup} [Fintype G]

open Classical in
/-- Keeps a tuple with distinct arithmetic node values and replaces any other tuple by the canonical tuple. -/
def repairNodeTuple (β : L ≃ₐ[ℚ] L) (hk : k ≤ H') (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    Fin k → (Bool × (w.D → Fin H')) × G :=
  if Function.Injective (fun i => T.chartTransformedFamily (w.taggedBasisBoxPoint β (x i).1)) then x else w.canonicalNodeTuple hk

theorem repaired_node_values_injective (β : L ≃ₐ[ℚ] L) (hD : 0 < Fintype.card w.D) (hk : k ≤ H')
    (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    Function.Injective (fun i => T.chartTransformedFamily (w.taggedBasisBoxPoint β (T.repairNodeTuple β hk x i).1)) := by
  unfold repairNodeTuple
  split_ifs with h
  · exact h
  · intro i j hij
    have hs : ∑ c, w.binaryFormBasisPolynomial β c ≠ 0 := by
      intro h0
      obtain ⟨c⟩ : Nonempty w.D := Fintype.card_pos_iff.mp hD
      have := Fintype.linearIndependent_iff.mp (w.binaryFormBasisPolynomial β).linearIndependent (fun _ => (1 : ℤ)) (by simpa using h0) c
      exact one_ne_zero this
    have hm : (T.m₀ : 𝓞 L) ≠ 0 := by exact_mod_cast T.divisor_multiplier_pos.ne'
    simp only [canonicalNodeTuple, constantGridIndex, taggedBasisBoxPoint, basisSamplingBoxPoint, TripleDivisorWitness.chartTransformedFamily, Bool.false_eq_true, ite_false] at hij
    rw [← Finset.smul_sum, ← Finset.smul_sum] at hij
    have h2 := smul_left_injective ℤ hs (mul_left_cancel₀ hm hij)
    exact Fin.ext (by omega)

theorem node_encoding_local (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) : Loc (T.tripleWindowVariable β N' l) := by
  obtain ⟨I₀, h₀⟩ := T.triple_shift_variables_local β (N' := N') 0
  obtain ⟨I₁, h₁⟩ := T.triple_shift_variables_local β (N' := N') 1
  refine ⟨I₀ ∪ I₁, fun x y hxy => ?_⟩
  have e0 : T.U β N' x = T.U β N' y := by
    simpa [TripleDivisorWitness.V] using h₀ (fun i hi => hxy i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi))
  have e1 : T.U' β N' x - T.U β N' x = T.U' β N' y - T.U β N' y := by
    simpa [TripleDivisorWitness.V] using h₁ (fun i hi => hxy i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi))
  have e2 : T.U' β N' x = T.U' β N' y := by linear_combination e1 + e0
  unfold TripleDivisorWitness.tripleWindowVariable TripleDivisorWitness.tripleDifferenceQuotient
  rw [e0, e2]

theorem encoded_node_filtration_norm_le (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (l : Bool × 𝓞 L) :
    radialNorm (w.W.F (IndexedPartitionFiltration.F (Setoid.ker (T.tripleWindowVariable β N' l)))) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  exact ShuktaAnalysis.Field.GaloisShuktaAnalysis.AnalyticSupportNorms.node_encoding_norm_le_log_card T β hY hN l

theorem analytic_compl_norm_le_log_card {N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') {θ : ℝ≥0} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (g : DigitRenamingGroup) :
    radialNorm (w.W.F (((IndexedPartitionFiltration.negUnitStepFiltration ⊤ (w.fieldTripleSupport Y N')).scaleFiltration θ).move g.1)) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  exact ShuktaAnalysis.Field.GaloisShuktaAnalysis.AnalyticSupportNorms.moved_analytic_compl_norm_le w hY hN hθ hθ₁ g

theorem analytic_compl_has_finite_support {N' : ℕ} {θ : ℝ≥0} (hθ : 0 < θ) (g : DigitRenamingGroup) :
    (((IndexedPartitionFiltration.negUnitStepFiltration ⊤ (w.fieldTripleSupport Y N')).scaleFiltration θ).move g.1).HasFiniteFiltrationSupport := by
  exact ShuktaAnalysis.NodeHeightBounds.moved_support_compl_has_finite_support Y (w.tripleFiberCard Y N') hθ g

/-- Builds the integral matrices and filtration inputs for a sampled configuration, using the fallback tuple when needed. -/
def sampledNodeData (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (t : ℝ) (θ : ℝ≥0) (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (hD : 0 < Fintype.card w.D) (hk : k ≤ H') (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hHouseEstimate : ∀ b : Bool × (w.D → Fin H'), NumberField.house ((T.chartTransformedFamily (w.taggedBasisBoxPoint β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (hUpdatedPushFromSelector : ∀ b : Bool × (w.D → Fin H'), T.chartTransformedFamily (w.taggedBasisBoxPoint β b) ≠ 0)
    (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    ProjectiveNodeData w (Y ^ 2) t (k * t) (Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2)) where
  k := k
  integralNodeMatrices i := !![1, -T.chartTransformedFamily (w.taggedBasisBoxPoint β (T.repairNodeTuple β hk x i).1); 0, 1]
  det_eq i := by simp [Matrix.det_fin_two]
  pairwise_distinct_directions i j hij h := hij (T.repaired_node_values_injective β hD hk x (by simpa [eq_comm] using h))
  pi_house_le_bound v i j := ShuktaAnalyticData.house_shear_matrix_entry_le (L := L) (by omega) (hHouseEstimate _) i j
  node_count_mul_step_eq_scale := rfl
  discretized_realization_degree_bound i := IndexedPartitionFiltration.F (Setoid.ker (T.tripleWindowVariable β N' (w.taggedBasisBoxPoint β (T.repairNodeTuple β hk x i).1)))
  secondNodeCorrection i := ((IndexedPartitionFiltration.negUnitStepFiltration ⊤ (w.fieldTripleSupport Y N')).scaleFiltration θ).move ((T.repairNodeTuple β hk x i).2 : DigitRenamingGroup).1
  plus i := ⟨kernel_partition_admissible_of_local (T.node_encoding_local β _), TripleDivisorWitness.analytic_compl_has_finite_support (w := w) (Y := Y) (N' := N') hθ _⟩
  radial_norm_le_support_radius i := ⟨T.encoded_node_filtration_norm_le β hY hN _, TripleDivisorWitness.analytic_compl_norm_le_log_card (w := w) (N' := N') hY hN hθ hθ₁ _⟩
  read i := by simpa using hUpdatedPushFromSelector _

theorem house_sampled_interval_node_le (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.fieldConstant) (hd : (Fintype.card w.D : ℝ) ≤ w.fieldConstant)
    (hζ : ζ ≤ S⁻¹ ^ 300) (hS : 100 ≤ S) (h3 : 3 * w.fieldConstant ^ 2 * w.fieldSamplingBoxWidth Y S ≤ w.idealNormRoot Y)
    (h2 : 2 * w.fieldConstant * w.idealNormRoot Y ≤ (Y : ℝ) ^ 2) (b : Bool × (w.D → Fin (w.fieldSamplingBoxWidth Y S))) :
    NumberField.house ((T.chartTransformedFamily (w.taggedBasisBoxPoint β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2 := by
  exact ShuktaAnalysis.Field.GaloisShuktaAnalysis.NodeHeightBounds.house_interval_node_le_center_sq T β hc1 hd hζ hS h3 h2 b

theorem sampled_interval_node_ne_zero (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.fieldConstant) (hd : (Fintype.card w.D : ℝ) ≤ w.fieldConstant)
    (hS : 100 ≤ S) (hc : w.fieldConstant ^ 10 ≤ S) (h3 : 3 * w.fieldConstant ^ 2 * w.fieldSamplingBoxWidth Y S ≤ w.idealNormRoot Y)
    (b : Bool × (w.D → Fin (w.fieldSamplingBoxWidth Y S))) :
    T.chartTransformedFamily (w.taggedBasisBoxPoint β b) ≠ 0 := by
  exact ShuktaAnalysis.Field.GaloisShuktaAnalysis.NodeHeightBounds.interval_node_ne_zero T β hc1 hd hS hc h3 b

/-- The sampled node package has discriminant coprime to the prime exactly when the repaired tuple has valid residue classes. -/
theorem sampled_discriminant_coprime_iff_valid (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {t : ℝ} {θ : ℝ≥0} (hY : 2 ≤ Y)
    (hN : 2 ≤ N') (hD : 0 < Fintype.card w.D) (hk : k ≤ H') (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hHouseEstimate : ∀ b : Bool × (w.D → Fin H'), NumberField.house ((T.chartTransformedFamily (w.taggedBasisBoxPoint β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (hUpdatedPushFromSelector : ∀ b : Bool × (w.D → Fin H'), T.chartTransformedFamily (w.taggedBasisBoxPoint β b) ≠ 0) {P : Nat.Primes} {n : ℕ} (hIn : w.HasFiniteSupportBound ω)
    (hP : P ∈ ω.S) (hn : 1 ≤ n) {N'' : Finset (ZMod P)}
    (hoff : ∀ b : Bool × (w.D → Fin H'), ((T.assemblePairingCoordinates P n (w.taggedBasisBoxPoint β b) : ℤ) : ZMod P) ∉ N'')
    (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    (T.sampledNodeData β N' t θ hY hN hD hk hθ hθ₁ hHouseEstimate hUpdatedPushFromSelector x).IsDiscriminantCoprimePrime P ↔
      IsValidClassTuple (DigitFiltrationRelations.residueClassAtSample (P : ℕ) (T.assemblePairingCoordinates P n ∘ w.taggedBasisBoxPoint β) G) (DigitFiltrationRelations.admissibleResidueClasses (P : ℕ) N'') (T.repairNodeTuple β hk x) := by
  exact ShuktaAnalysis.Field.GaloisShuktaAnalysis.NodeDiscriminants.discriminant_coprime_iff_valid_classes (G := G) T β (T.sampledNodeData β N' t θ hY hN hD hk hθ hθ₁ hHouseEstimate hUpdatedPushFromSelector x)
    (T.repairNodeTuple β hk x) (fun _ => rfl) hIn hP hn hoff

theorem repair_node_tuple_eq_of_valid (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} {n : ℕ} (hk : k ≤ H') {N'' : Finset (ZMod P)}
    {x : Fin k → (Bool × (w.D → Fin H')) × G}
    (hx : IsValidClassTuple (DigitFiltrationRelations.residueClassAtSample (P : ℕ) (T.assemblePairingCoordinates P n ∘ w.taggedBasisBoxPoint β) G) (DigitFiltrationRelations.admissibleResidueClasses (P : ℕ) N'') x) :
    T.repairNodeTuple β hk x = x := by
  unfold repairNodeTuple
  rw [if_pos]
  intro i j hij
  apply hx.1
  dsimp only at hij
  simp only [Function.comp, DigitFiltrationRelations.residueClassAtSample, TripleDivisorWitness.assemblePairingCoordinates, hij]

end ShuktaAnalyticData.TripleDivisorWitness

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

namespace ProjectiveNodeScaling

open Classical in
/-- Scaling all finite node coordinates by the same nonzero factor leaves convolution at zero unchanged. -/
theorem projective_conv_zero_scale_nodes {K : Type} [Field K] [Infinite K] {M : RankedSubspaceSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
    [PerfectRing K p] {k : ℕ} (κ : K) (hκ : κ ≠ 0) (c : Fin k → K) (hc : Function.Injective c)
    (z : Fin k → M.F) :
    projectiveConv p (Finset.univ.image fun j => ((κ * c j : K) : OnePoint K))
        (fun v => if h : ∃ j, ((κ * c j : K) : OnePoint K) = v then z h.choose else 0) ((0 : K) : OnePoint K) =
      projectiveConv p (Finset.univ.image fun j => ((c j : K) : OnePoint K))
        (fun v => if h : ∃ j, ((c j : K) : OnePoint K) = v then z h.choose else 0) ((0 : K) : OnePoint K) := by
  let γ : GL (Fin 2) K :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![κ, 0; 0, 1] (by simp [Matrix.det_fin_two, hκ])
  have hDigitWeightMeasurable : (γ : Matrix (Fin 2) (Fin 2) K) = !![κ, 0; 0, 1] := rfl
  have hγ : ∀ y : K, γ • (y : OnePoint K) = ((κ * y : K) : OnePoint K) := by
    intro y
    rw [OnePoint.smul_some_eq_ite, hDigitWeightMeasurable]
    simp
  have key := projective_conv_gl_action (p := p) (N := Finset.univ.image fun j => ((c j : K) : OnePoint K))
    (z := fun v => if h : ∃ j, ((c j : K) : OnePoint K) = v then z h.choose else 0)
    (s := ((0 : K) : OnePoint K)) γ
  rw [← key, hγ, mul_zero]
  have hN : (Finset.univ.image fun j => ((c j : K) : OnePoint K)).image (γ • ·) =
      Finset.univ.image fun j => ((κ * c j : K) : OnePoint K) := by
    rw [Finset.image_image]
    congr 1
    funext j
    exact hγ (c j)
  rw [hN]
  apply projective_conv_congr_nodes
  intro v statusFlagWeight
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 statusFlagWeight
  have hinv : γ⁻¹ • ((κ * c j : K) : OnePoint K) = ((c j : K) : OnePoint K) := by
    rw [← hγ, inv_smul_smul]
  simp only [hinv]
  have h1 : ∃ j', ((κ * c j' : K) : OnePoint K) = ((κ * c j : K) : OnePoint K) := ⟨j, rfl⟩
  have h2 : ∃ j', ((c j' : K) : OnePoint K) = ((c j : K) : OnePoint K) := ⟨j, rfl⟩
  rw [dif_pos h1, dif_pos h2]
  have e1 : h1.choose = j := by
    have := h1.choose_spec
    rw [OnePoint.coe_eq_coe] at this
    exact hc (mul_left_cancel₀ hκ this)
  have e2 : h2.choose = j := by
    have := h2.choose_spec
    rw [OnePoint.coe_eq_coe] at this
    exact hc this
  rw [e1, e2]

end ProjectiveNodeScaling

namespace ShuktaAnalyticData.TripleDivisorWitness
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {Y : ℕ} {ζ : ℝ}
  (T : w.TripleDivisorWitness ω Y ζ)
variable {H' k : ℕ} {G : Subgroup DigitRenamingGroup} [Fintype G]

/-- The reduced two-coordinate assembly is the box sum of the core images of the first and rescaled second assemblies. -/
theorem reduced_pair_assembly_eq_core_boxes {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} (hIn : w.HasFiniteSupportBound ω) (hP : P ∈ ω.S) (hn : 1 ≤ n)
    {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) {E : Fin 2 → DigitSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hE : IsLocallyUniform (commonRefinement (E 0) (E 1))) :
    w.toRationalShuktaData.assembleDigitBox P n ![a, c] E =
      (w.core P).levelSliceRel (assemblePrimePowerDigitFiltration (w.sys P h7) n a (E 0)) ⊞₂ (w.core P).levelSliceRel (assemblePrimePowerDigitFiltration (w.sys P h7) n c (T.rescaleDifferenceResidue P n (E 1))) := by
  have hu : IsUnit (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n))
      (T.localScaleFactor P n * (T.divisorResidue P n)⁻¹)) := by
    apply IsUnit.map
    refine (T.perturbed_residue_eq_prime_mul_unit hIn hP hn).1.mul ?_
    have h := T.divisor_residue_is_unit (n := n) hIn hP
    exact isUnit_iff_exists_inv.2 ⟨T.divisorResidue P n, by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ h⟩
  obtain ⟨u, hu'⟩ := hu
  have h2 : T.rescaleDifferenceResidue P n (E 1) = fun o => (u : ZMod ((P : ℕ) ^ n)) * E 1 o := by
    funext o
    simp only [ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShuktaAnalyticData.TripleDivisorWitness.rescaleDifferenceResidue, hu']
  rw [h2, ShuktaAnalysis.Cone.assemble_prime_power_unit_mul (w.sys P h7) hc u (IsLocallyUniform.snd hE)]
  simp only [ShuktaAnalysis.ShuktaAnalyticData.assembleDigitBox, FiniteDigitModels.finset_box_fold_split_two, ShuktaAnalysis.ShuktaAnalyticData.specialFiberDigitFiltration, dif_pos h7, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  first | done | rfl

/-- The reduced evaluation of the sampled data at zero agrees with convolution on the corresponding prime-fiber steps. -/
theorem reduce_sampled_eval_zero_eq_conv (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ))
    {n : ℕ} (hIn : w.HasFiniteSupportBound ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) {om : ℕ → ℝ → ℝ≥0} (hom : IsBoundedDecreasingDigitProfile n om)
    {E : Fin 2 → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform (commonRefinement (E 0) (E 1))) {t e : ℝ} (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (hD : 0 < Fintype.card w.D) (hk : k ≤ H') (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0))
    (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1)
    (hHouseEstimate : ∀ b : Bool × (w.D → Fin H'), NumberField.house ((T.chartTransformedFamily (w.taggedBasisBoxPoint β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (hUpdatedPushFromSelector : ∀ b : Bool × (w.D → Fin H'), T.chartTransformedFamily (w.taggedBasisBoxPoint β b) ≠ 0) (x : Fin k → (Bool × (w.D → Fin H')) × G)
    (hTermBitBound : (T.sampledNodeData (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ hHouseEstimate hUpdatedPushFromSelector x).IsDiscriminantCoprimePrime P) :
    (T.sampledNodeData (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ hHouseEstimate hUpdatedPushFromSelector x).projectiveNodeAverage P (w.A.res P)
        (w.toRationalShuktaData.assembleDigitBox P n ![om, om] E) =
      (w.core P).levelSliceRel (((k : ℝ) * t).toNNReal⁻¹ •
        (tupleClassFourierKernel (P : ℕ) (DigitFiltrationRelations.residueClassAtSample (P : ℕ) (T.assemblePairingCoordinates P n ∘ w.taggedBasisBoxPoint β) G)
          (DigitFiltrationRelations.sampleStepFiltration (w.sys P h7) n om (E 0) (T.rescaleDifferenceResidue P n (E 1)) t e (w.fieldTripleSupport Y N') G (T.timeBitLength β N' ∘ w.taggedBasisBoxPoint β))
          (T.repairNodeTuple β hk x)).evaluationFiber ((0 : PrimeFieldClosure (P : ℕ)) : OnePoint (PrimeFieldClosure (P : ℕ)))) := by
  set D := T.sampledNodeData (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ hHouseEstimate hUpdatedPushFromSelector x with hPowerConstantDef
  set x' := T.repairNodeTuple β hk x with hx'
  have hSelectedWitnessCondition : P ∈ w.CoordinateSubspace := hIn hP
  set c : Fin k → ℤ := fun j => T.assemblePairingCoordinates P n (w.taggedBasisBoxPoint β (x' j).1) with hc
  set residueNodeScale : primeFieldAlgClosure P := (((T.localScaleFactor P n).val : ℕ) : primeFieldAlgClosure P) with hResidueNodeScaleDef
  have hZeroComparison : ∀ j, D.integralNodeMatrices j = !![1, -T.chartTransformedFamily (w.taggedBasisBoxPoint β (x' j).1); 0, 1] := fun j => rfl
  have transportSlotNode : ∀ j, D.chartTransformedFamily P j = ((residueNodeScale * ((c j : ℤ) : primeFieldAlgClosure P) : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) := by
    intro j
    simp [ProjectiveNodeData.chartTransformedFamily, hZeroComparison, ShuktaAnalyticData.coordinateResidueOrZero, hSelectedWitnessCondition, T.window_coefficient_residue_factor hIn hP hn, hResidueNodeScaleDef, hc]
  have hEnergyOrPenaltyNonneg : residueNodeScale ≠ 0 := by
    obtain ⟨u, hu⟩ := (T.perturbed_residue_eq_prime_mul_unit hIn hP hn).1
    have hcop := ZMod.val_coe_unit_coprime u
    rw [hu] at hcop
    intro h0
    rw [hResidueNodeScaleDef, CharP.cast_eq_zero_iff (primeFieldAlgClosure P) (P : ℕ)] at h0
    have hResidueScaleCompatibility : Nat.Coprime (T.localScaleFactor P n).val (P : ℕ) :=
      Nat.Coprime.coprime_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero n)) hcop
    exact P.2.ne_one (Nat.Coprime.eq_one_of_dvd hResidueScaleCompatibility.symm h0)
  have hinj : Function.Injective fun j => ((c j : ℤ) : AlgebraicClosure (ZMod (P : ℕ))) := by
    intro a b hab
    apply hTermBitBound.1
    rw [transportSlotNode a, transportSlotNode b]
    exact congrArg (fun y : primeFieldAlgClosure P => ((residueNodeScale * y : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P))) hab
  have hTransformedRowCondition : ∀ j, DigitFiltrationRelations.residueClassAtSample (P : ℕ) (T.assemblePairingCoordinates P n ∘ w.taggedBasisBoxPoint β) G (x' j) =
      (((c j : ℤ) : PrimeFieldClosure (P : ℕ)) : OnePoint (PrimeFieldClosure (P : ℕ))) := by
    intro j
    simp [DigitFiltrationRelations.residueClassAtSample, primePointEmbedding, hc]
  have hu := T.reduced_pair_assembly_eq_core_boxes h7 hIn hP hn hom hom hE
  have hRealSplitScaleFormula : (0 : ℝ) < ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_pos.2 hθ
  have hReducedSupportStepEq : ∀ j, (w.A.res P).F (D.secondNodeCorrection j) =
      (1 / 2 + e.toNNReal) • (((x' j).2 : DigitRenamingGroup) • digitSupportComplement (w.A.res P) (w.fieldTripleSupport Y N')) := by
    intro j
    show (w.A.res P).F (((IndexedPartitionFiltration.negUnitStepFiltration ⊤ (w.fieldTripleSupport Y N')).scaleFiltration ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).move
      ((x' j).2 : DigitRenamingGroup).1) = _
    obtain ⟨I, hI⟩ := digit_complement_input_admissible (w.fieldTripleSupport Y N')
    have hps : ((IndexedPartitionFiltration.negUnitStepFiltration ⊤ (w.fieldTripleSupport Y N')).scaleFiltration ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).HasFiniteFiltrationSupport := ⟨I, hI.scaleFiltration hRealSplitScaleFormula⟩
    rw [← FilteredSubspaceSystem.act_on_realized_test_function _ _ hps, FilteredSubspaceSystem.scale _ _ _ hθ.ne' ⟨I, hI⟩, FilteredSubspaceSystem.filtration_action_nnreal_smul,
      FilteredSubspaceSystem.smul_eq_act_on_filtration]
    rfl
  have hKernelCondition : ∀ l, Setoid.ker (T.timeBitLength β N' l) = Setoid.ker (T.tripleWindowVariable β N' l) := by
    intro l
    exact Setoid.ext fun a b => by rw [Setoid.ker_def, Setoid.ker_def]; exact (ringIntegersIntoInt L).injective.eq_iff
  have hFullFiltrationConvolution : ∀ l, (w.core P).levelSliceRel (kernelPartitionFiltration (w.core P).W' (T.timeBitLength β N' l)) =
      (w.A.res P).F (IndexedPartitionFiltration.F (Setoid.ker (T.tripleWindowVariable β N' l))) := by
    intro l
    have h := Core.core_map_partitionFiltration (w.core P) (T.node_encoding_local β (N' := N') l)
    unfold kernelPartitionFiltration at h ⊢
    rw [hKernelCondition]
    exact h
  have hpj : ∀ j, D.discretized_realization_degree_bound j = IndexedPartitionFiltration.F (Setoid.ker (T.tripleWindowVariable β N' (w.taggedBasisBoxPoint β (x' j).1))) := fun j => rfl
  have node_prime_approx : (fun j => t.toNNReal • ((w.toRationalShuktaData.assembleDigitBox P n ![om, om] E ⊞₂ (w.A.res P).F (D.discretized_realization_degree_bound j)) ⊞₂
      (w.A.res P).F (D.secondNodeCorrection j))) = fun j => (w.core P).levelSliceRel
        (DigitFiltrationRelations.sampleStepFiltration (w.sys P h7) n om (E 0) (T.rescaleDifferenceResidue P n (E 1)) t e (w.fieldTripleSupport Y N') G (T.timeBitLength β N' ∘ w.taggedBasisBoxPoint β)
          (x' j)) := by
    funext j
    rw [hReducedSupportStepEq j, hu, hpj j, ← hFullFiltrationConvolution]
    simp only [DigitFiltrationRelations.sampleStepFiltration, equalProfilePairFiltration, Core.core_map_smul, Core.core_map_box, Core.core_map_action, level_slice_support_complement, Function.comp]
    rfl
  have hReducedNodesScaledLabels : D.chartTransformedFamily P = fun j => ((residueNodeScale * ((c j : ℤ) : primeFieldAlgClosure P) : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P)) := funext transportSlotNode
  unfold ProjectiveNodeData.projectiveNodeAverage tupleClassFourierKernel
  rw [eval_projective_support_eq_section, Core.core_map_smul]
  congr 1
  rw [hReducedNodesScaledLabels]
  refine (ProjectiveNodeScaling.projective_conv_zero_scale_nodes (P : ℕ) residueNodeScale hEnergyOrPenaltyNonneg (fun j => ((c j : ℤ) : primeFieldAlgClosure P)) hinj
    (fun j => t.toNNReal • ((w.toRationalShuktaData.assembleDigitBox P n ![om, om] E ⊞₂ (w.A.res P).F (D.discretized_realization_degree_bound j)) ⊞₂
      (w.A.res P).F (D.secondNodeCorrection j)))).trans ?_
  refine (ShuktaAnalysis.projective_conv_zero_eq_integer_conv (P : ℕ) (fun j => (((c j : ℤ) : primeFieldAlgClosure P) : OnePoint (primeFieldAlgClosure P))) c (fun j => rfl)
    (fun j => t.toNNReal • ((w.toRationalShuktaData.assembleDigitBox P n ![om, om] E ⊞₂ (w.A.res P).F (D.discretized_realization_degree_bound j)) ⊞₂
      (w.A.res P).F (D.secondNodeCorrection j)))).trans ?_
  refine Eq.trans ?_ (congrArg (w.core P).levelSliceRel (ShuktaAnalysis.projective_conv_zero_eq_integer_conv (P : ℕ)
    (fun j => DigitFiltrationRelations.residueClassAtSample (P : ℕ) (T.assemblePairingCoordinates P n ∘ w.taggedBasisBoxPoint β) G (x' j)) c hTransformedRowCondition fun j =>
      DigitFiltrationRelations.sampleStepFiltration (w.sys P h7) n om (E 0) (T.rescaleDifferenceResidue P n (E 1)) t e (w.fieldTripleSupport Y N') G (T.timeBitLength β N' ∘ w.taggedBasisBoxPoint β)
        (x' j))).symm
  rw [level_slice_integer_node_conv (w.core P) c hinj]
  exact congrArg (fun z => integerNodeProjectiveConv (P : ℕ) c z 0) node_prime_approx

end ShuktaAnalyticData.TripleDivisorWitness

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone ShuktaAnalysis.ShiftDigitProfiles ShuktaAnalysis.ShiftProfilePairing

variable {p : ℕ} [Fact p.Prime]

/-- An injective partial encoding with controlled disagreement and exceptional mass yields a prime-power shear edge. -/
theorem exists_shear_edge_of_partial_encoding (W : PrimeFiberFilteredSystem p) {n : ℕ} {I₀ : Finset RichIndex} {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)}
    (hDualEntire : IsLocallyUniform (commonRefinement firstDigitInput secondDigitInput)) {ρ' : Type} [Fintype ρ'] [Nonempty ρ'] [DecidableEq ρ']
    (φ : ((m : I₀) → Fin (AlphabetFamily.size (m : RichIndex))) → ZMod (p ^ (n + 1)) × ZMod (p ^ n) × ρ' × ρ')
    {ExceptionalInteractionIndex : Set ((m : I₀) → Fin (AlphabetFamily.size (m : RichIndex)))} (hφ : Set.InjOn φ ExceptionalInteractionIndex)
    (hc : Fintype.card (ZMod (p ^ (n + 1)) × ZMod (p ^ n) × ρ' × ρ') ≤
      Fintype.card ((m : I₀) → Fin (AlphabetFamily.size (m : RichIndex))))
    (ℓ localPrime : ((m : I₀) → Fin (AlphabetFamily.size (m : RichIndex))) → ℤ) (dec : ZMod (p ^ (n + 1)) × ρ' → ℤ)
    (hUniformFamilyEstimate : Function.Injective dec) (hℓ : ∀ x ∈ ExceptionalInteractionIndex, ℓ x = dec ((φ x).1, (φ x).2.2.1))
    (hAuxiliaryConstraint : ∀ x ∈ ExceptionalInteractionIndex, localPrime x = dec ((φ x).1 + (p : ZMod (p ^ (n + 1))) * (((φ x).2.1.val : ℕ) : ZMod (p ^ (n + 1))),
      (φ x).2.2.2))
    (v : ℤ) {τ₀ : ℝ} (hMismatchToleranceNonneg : 0 ≤ τ₀)
    (hCoordinateApproximation : uniformEventProb (fun o => (firstDigitInput o, secondDigitInput o) ≠ ((((φ (restrictDigitCoordinates I₀ o)).1.val : ℕ) : ZMod (p ^ n)) -
      (v : ZMod (p ^ n)) * (φ (restrictDigitCoordinates I₀ o)).2.1, (φ (restrictDigitCoordinates I₀ o)).2.1)) ≤ 2 * τ₀)
    (hτ : 4 * τ₀ + 2 * uniformEventProb (fun o => restrictDigitCoordinates I₀ o ∉ ExceptionalInteractionIndex) ≤ 1) :
    Nonempty (PrimePowerShearEdge W n v firstDigitInput secondDigitInput I₀ (fun o => ℓ (restrictDigitCoordinates I₀ o)) (fun o => localPrime (restrictDigitCoordinates I₀ o))
      (2 * entropyMismatchRadius (4 * τ₀ + 2 * uniformEventProb (fun o => restrictDigitCoordinates I₀ o ∉ ExceptionalInteractionIndex))
        (Real.log (Fintype.card ((m : I₀) → Fin (AlphabetFamily.size (m : RichIndex)))) + 2))) := by
  classical
  have hpp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hpp.ne_zero⟩
  haveI : Nonempty ((m : I₀) → Fin (AlphabetFamily.size (m : RichIndex))) := by
    refine Fintype.card_pos_iff.mp (lt_of_lt_of_le Fintype.card_pos hc)
  let G : (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ') → ZMod (p ^ (n + 1)) × ZMod (p ^ n) × ρ' × ρ' :=
    fun t => (appendPrimeDigit p n t.1.1 t.2.1, t.1.2, t.2.2.1, t.2.2.2)
  have hG : Function.Bijective G := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, y⟩, d, r, r'⟩ ⟨⟨x₂, y₂⟩, d₂, r₂, r₂'⟩ h
      simp only [G, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have k := append_prime_digit_injective (p := p) (n := n)
        (show (fun residueDigitPair : ZMod (p ^ n) × ZMod p => appendPrimeDigit p n residueDigitPair.1 residueDigitPair.2) (x, d) =
          (fun residueDigitPair : ZMod (p ^ n) × ZMod p => appendPrimeDigit p n residueDigitPair.1 residueDigitPair.2) (x₂, d₂) from h1)
      simp only [Prod.mk.injEq] at k
      obtain ⟨rfl, rfl⟩ := k
      subst h2 h3 h4
      rfl
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  let hResultingRelation := Equiv.ofBijective G hG
  obtain ⟨V, hAuxiliaryConstructionDef⟩ : ∃ V : DigitSampleSpace → (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ'),
      V = fun o => hResultingRelation.symm (φ (restrictDigitCoordinates I₀ o)) := ⟨_, rfl⟩
  have hConditionalOutputEqResidue : ∀ o, G (V o) = φ (restrictDigitCoordinates I₀ o) := by
    intro o
    rw [hAuxiliaryConstructionDef]
    exact Equiv.ofBijective_apply_symm_apply G hG _
  have hc' : Fintype.card ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')) ≤
      Fintype.card ((m : I₀) → Fin (AlphabetFamily.size (m : RichIndex))) := by
    rw [Fintype.card_congr hResultingRelation]
    exact hc
  have hMeasureSliceBounds : ∀ A : Finset ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')),
      uniformEventProb (fun o => V o ∈ A) ≤ A.card / Fintype.card ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')) +
        uniformEventProb (fun o => restrictDigitCoordinates I₀ o ∉ ExceptionalInteractionIndex) := by
    intro A
    rw [hAuxiliaryConstructionDef]
    exact pushforward_prob_le_uniform_add_bad (locally_uniform_restrict_digits I₀) (fun x => hResultingRelation.symm (φ x)) (hResultingRelation.symm.injective.comp_injOn hφ) hc' A
  have hJointReferenceLocal : Loc V := by
    rw [hAuxiliaryConstructionDef]
    exact (DigitProbabilityLemmas.local_restrict_digit_coordinates I₀).comp fun x => hResultingRelation.symm (φ x)
  have hBaseShearedPairUniform : IsLocallyUniform fun o => (firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o, secondDigitInput o) :=
    DigitProbabilityLemmas.locally_uniform_comp_equiv hDualEntire
      ⟨fun first_second_ne => (first_second_ne.1 + (v : ZMod (p ^ n)) * first_second_ne.2, first_second_ne.2), fun first_second_ne => (first_second_ne.1 - (v : ZMod (p ^ n)) * first_second_ne.2, first_second_ne.2),
        fun first_second_ne => by simp, fun first_second_ne => by simp⟩
  have h0 : uniformEventProb (fun o => (firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o, secondDigitInput o) ≠ (V o).1) ≤ 2 * τ₀ := by
    refine le_trans (DigitProbability.uniform_event_prob_mono ?_) hCoordinateApproximation
    intro o hSideCondition heq
    apply hSideCondition
    rw [Prod.mk.injEq] at heq
    obtain ⟨ha, hb⟩ := heq
    have g1 : (φ (restrictDigitCoordinates I₀ o)).1 = appendPrimeDigit p n (V o).1.1 (V o).2.1 := (congrArg Prod.fst (hConditionalOutputEqResidue o)).symm
    have g2 : (φ (restrictDigitCoordinates I₀ o)).2.1 = (V o).1.2 := (congrArg (fun t => t.2.1) (hConditionalOutputEqResidue o)).symm
    refine Prod.ext ?_ ?_
    · show firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o = (V o).1.1
      rw [ha, hb, g1, reduce_append_prime_digit]
      ring
    · show secondDigitInput o = (V o).1.2
      rw [hb, g2]
  obtain ⟨Z, integerNodeProjectiveConv, hCombinedProfilePairing⟩ := exists_uniform_second_of_event_bound hJointReferenceLocal hMeasureSliceBounds hBaseShearedPairUniform h0
  obtain ⟨e, he, hUniformExtensionIndep⟩ := exists_uniform_indep_of_local (ZMod p) integerNodeProjectiveConv.1
  have hShearedCoordinatesAndNoiseUniform : IsLocallyUniform (commonRefinement (commonRefinement (fun o => (firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o, secondDigitInput o)) Z) e) :=
    locally_uniform_pair_iff.2 ⟨integerNodeProjectiveConv, he, hUniformExtensionIndep.symm⟩
  let F : ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')) × ZMod p →
      ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × ρ' × ρ' :=
    fun t => (appendPrimeDigit p n t.1.1.1 t.1.2.1, appendPrimeDigit p n t.1.1.2 t.2, t.1.2.2.1, t.1.2.2.2)
  have hF : Function.Bijective F := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨x, y⟩, d, r, r'⟩, d'⟩ ⟨⟨⟨x₂, y₂⟩, d₂, r₂, r₂'⟩, d₂'⟩ h
      simp only [F, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have hIntersectionComparison := append_prime_digit_injective (p := p) (n := n)
        (show (fun residueDigitPair : ZMod (p ^ n) × ZMod p => appendPrimeDigit p n residueDigitPair.1 residueDigitPair.2) (x, d) =
          (fun residueDigitPair : ZMod (p ^ n) × ZMod p => appendPrimeDigit p n residueDigitPair.1 residueDigitPair.2) (x₂, d₂) from h1)
      have hComplementaryIdentity := append_prime_digit_injective (p := p) (n := n)
        (show (fun residueDigitPair : ZMod (p ^ n) × ZMod p => appendPrimeDigit p n residueDigitPair.1 residueDigitPair.2) (y, d') =
          (fun residueDigitPair : ZMod (p ^ n) × ZMod p => appendPrimeDigit p n residueDigitPair.1 residueDigitPair.2) (y₂, d₂') from h2)
      simp only [Prod.mk.injEq] at hIntersectionComparison hComplementaryIdentity
      obtain ⟨rfl, rfl⟩ := hIntersectionComparison
      obtain ⟨rfl, rfl⟩ := hComplementaryIdentity
      subst h3 h4
      rfl
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  have hEdgeJointUniform := DigitProbabilityLemmas.locally_uniform_comp_equiv hShearedCoordinatesAndNoiseUniform (Equiv.ofBijective F hF)
  have key : ∀ A : DigitSampleSpace → Prop, (∀ o, (firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o, secondDigitInput o) = (V o).1 → Z o = (V o).2 →
      restrictDigitCoordinates I₀ o ∈ ExceptionalInteractionIndex → ¬ A o) → uniformEventProb A ≤ 4 * τ₀ + 2 * uniformEventProb (fun o => restrictDigitCoordinates I₀ o ∉ ExceptionalInteractionIndex) := by
    intro A hA
    have s1 : uniformEventProb A ≤ uniformEventProb (fun o => (firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o, secondDigitInput o) ≠ (V o).1) +
        uniformEventProb (fun o => Z o ≠ (V o).2 ∨ restrictDigitCoordinates I₀ o ∉ ExceptionalInteractionIndex) := by
      refine DigitProbability.eventProb_le_add_of_covered ?_
      intro o h1 h2 hRecoveredEquality
      push_neg at h1 h2
      exact hA o h1 h2.1 h2.2 hRecoveredEquality
    have s2 : uniformEventProb (fun o => Z o ≠ (V o).2 ∨ restrictDigitCoordinates I₀ o ∉ ExceptionalInteractionIndex) ≤
        uniformEventProb (fun o => Z o ≠ (V o).2) + uniformEventProb (fun o => restrictDigitCoordinates I₀ o ∉ ExceptionalInteractionIndex) := by
      refine DigitProbability.eventProb_le_add_of_covered ?_
      intro o h1 h2 h3
      exact h3.elim h1 h2
    linarith
  have hDecodeLiftOfAgreement : ∀ o, (firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o, secondDigitInput o) = (V o).1 → Z o = (V o).2 →
      (appendPrimeDigit p n (firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) (Z o).1, secondDigitInput o, (Z o).2.1, (Z o).2.2) =
        φ (restrictDigitCoordinates I₀ o) := by
    intro o hA hB
    have hA1 : firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o = (V o).1.1 := congrArg Prod.fst hA
    have hA2 : secondDigitInput o = (V o).1.2 := congrArg Prod.snd hA
    rw [hA1, hA2, hB]
    exact hConditionalOutputEqResidue o
  have hτ' : 0 ≤ 4 * τ₀ + 2 * uniformEventProb (fun o => restrictDigitCoordinates I₀ o ∉ ExceptionalInteractionIndex) := by
    have := DigitProbability.uniform_event_prob_nonneg (fun o => restrictDigitCoordinates I₀ o ∉ ExceptionalInteractionIndex)
    linarith
  have log_node_abs_le_sq : ∀ k : ℕ, k ≤ Fintype.card ((m : I₀) → Fin (AlphabetFamily.size (m : RichIndex))) →
      Real.log k ≤ Real.log (Fintype.card ((m : I₀) → Fin (AlphabetFamily.size (m : RichIndex)))) + 2 := by
    intro k hk
    have hReindexedWeightCondition : 0 ≤ Real.log (Fintype.card ((m : I₀) → Fin (AlphabetFamily.size (m : RichIndex)))) :=
      Real.log_natCast_nonneg _
    rcases Nat.eq_zero_or_pos k with rfl | hIndexPos
    · simp only [Nat.cast_zero, Real.log_zero]
      linarith
    · have := Real.log_le_log (by exact_mod_cast hIndexPos) (Nat.cast_le.mpr hk)
      linarith
  have r₀ : ρ' := Classical.arbitrary ρ'
  have hDecodedAlphabetCardLe : Fintype.card (ZMod (p ^ (n + 1)) × ρ') ≤
      Fintype.card ((m : I₀) → Fin (AlphabetFamily.size (m : RichIndex))) := by
    refine le_trans (Fintype.card_le_of_injective (fun a : ZMod (p ^ (n + 1)) × ρ' => (a.1, (0 : ZMod (p ^ n)),
      a.2, r₀)) ?_) hc
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.2.1
  have hDecoderEntropyBound : ∀ f : ((m : I₀) → Fin (AlphabetFamily.size (m : RichIndex))) → ℤ,
      Real.log (Finset.univ.image f).card ≤
        Real.log (Fintype.card ((m : I₀) → Fin (AlphabetFamily.size (m : RichIndex)))) + 2 :=
    fun f => log_node_abs_le_sq _ (Finset.card_image_le.trans (by rw [Finset.card_univ]))
  refine ⟨{
    ρ := ρ'
    E₁ := fun o => appendPrimeDigit p n (firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) (Z o).1
    E₂ := fun o => appendPrimeDigit p n (secondDigitInput o) (e o)
    R := fun o => (Z o).2.1
    R' := fun o => (Z o).2.2
    unitIntervalMeasure := hEdgeJointUniform
    triple_residue_compat := fun o => reduce_append_prime_digit _ _
    triple_support_relation := fun o => reduce_append_prime_digit _ _
    first_label_factors_through_support := fun o o' h => congrArg ℓ h
    second_label_factors_through_support := fun o o' h => congrArg localPrime h
    tendsto_of_approximation := ?_
    opposite_approx_dist_le := ?_
    joint_partition_dist_le := ?_ }⟩
  · refine partition_dist_le_of_two_predictors W (show Loc fun o => ℓ (restrictDigitCoordinates I₀ o) from (DigitProbabilityLemmas.local_restrict_digit_coordinates I₀).comp ℓ)
      (show Loc (commonRefinement (fun o => appendPrimeDigit p n (firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) (Z o).1) fun o => (Z o).2.1) from DigitProbability.loc_map_pair hShearedCoordinatesAndNoiseUniform.1 (DigitProbability.local_const_variable ()) fun t _ => (appendPrimeDigit p n t.1.1.1 t.1.2.1, t.1.2.2.1))
      dec (Function.invFun dec) (Finset.univ.image ℓ) Finset.univ
      (fun o => Finset.mem_image_of_mem ℓ (Finset.mem_univ _)) (fun _ => Finset.mem_univ _) hτ'
      (key _ ?_) (key _ ?_) (hDecoderEntropyBound ℓ) (log_node_abs_le_sq _ (by rw [Finset.card_univ]; exact hDecodedAlphabetCardLe))
    · intro o hA hB hG hSideCondition
      apply hSideCondition
      rw [hℓ _ hG, ← hDecodeLiftOfAgreement o hA hB]
    · intro o hA hB hG hSideCondition
      apply hSideCondition
      have h1 : ℓ (restrictDigitCoordinates I₀ o) = dec (appendPrimeDigit p n (firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) (Z o).1, (Z o).2.1) := by
        rw [hℓ _ hG, ← hDecodeLiftOfAgreement o hA hB]
      show _ = Function.invFun dec (ℓ (restrictDigitCoordinates I₀ o))
      rw [h1, Function.leftInverse_invFun hUniformFamilyEstimate]
  · refine partition_dist_le_of_two_predictors W (show Loc fun o => localPrime (restrictDigitCoordinates I₀ o) from (DigitProbabilityLemmas.local_restrict_digit_coordinates I₀).comp localPrime)
      (show Loc (commonRefinement (fun o => appendPrimeDigit p n (firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) (Z o).1 +
        (p : ZMod (p ^ (n + 1))) * appendPrimeDigit p n (secondDigitInput o) (e o)) fun o => (Z o).2.2) from DigitProbability.loc_map_pair hShearedCoordinatesAndNoiseUniform.1 (DigitProbability.local_const_variable ()) fun t _ => (appendPrimeDigit p n t.1.1.1 t.1.2.1 +
        (p : ZMod (p ^ (n + 1))) * appendPrimeDigit p n t.1.1.2 t.2, t.1.2.2.2))
      dec (Function.invFun dec) (Finset.univ.image localPrime) Finset.univ
      (fun o => Finset.mem_image_of_mem localPrime (Finset.mem_univ _)) (fun _ => Finset.mem_univ _) hτ'
      (key _ ?_) (key _ ?_) (hDecoderEntropyBound localPrime) (log_node_abs_le_sq _ (by rw [Finset.card_univ]; exact hDecodedAlphabetCardLe))
    all_goals
      intro o hA hB hG
      have hm : (p : ZMod (p ^ (n + 1))) * appendPrimeDigit p n (secondDigitInput o) (e o) =
          (p : ZMod (p ^ (n + 1))) * (((secondDigitInput o).val : ℕ) : ZMod (p ^ (n + 1))) := by
        rw [mul_prime_append_digit_eq (Y := ((secondDigitInput o).val : ℤ)) (by simp)]
        push_cast
        ring
      have h1 : localPrime (restrictDigitCoordinates I₀ o) = dec (appendPrimeDigit p n (firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) (Z o).1 +
          (p : ZMod (p ^ (n + 1))) * appendPrimeDigit p n (secondDigitInput o) (e o), (Z o).2.2) := by
        rw [hAuxiliaryConstraint _ hG, ← hDecodeLiftOfAgreement o hA hB, hm]
      intro hSideCondition
      apply hSideCondition
    · exact h1
    · show _ = Function.invFun dec (localPrime (restrictDigitCoordinates I₀ o))
      rw [h1, Function.leftInverse_invFun hUniformFamilyEstimate]
  · refine partition_dist_le_of_two_predictors W (DigitProbabilityLemmas.local_restrict_digit_coordinates I₀)
      (show Loc fun o => (appendPrimeDigit p n (firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) (Z o).1, secondDigitInput o, (Z o).2.1, (Z o).2.2) from
        DigitProbability.loc_map_pair hShearedCoordinatesAndNoiseUniform.1 hDualEntire.1 fun t e' => (appendPrimeDigit p n t.1.1.1 t.1.2.1, e'.2, t.1.2.2.1, t.1.2.2.2))
      (Function.invFunOn φ ExceptionalInteractionIndex) φ Finset.univ Finset.univ
      (fun _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _) hτ'
      (key _ ?_) (key _ ?_) (log_node_abs_le_sq _ (by rw [Finset.card_univ])) (log_node_abs_le_sq _ (by rw [Finset.card_univ]; exact hc))
    · intro o hA hB hG hSideCondition
      apply hSideCondition
      have hx := hDecodeLiftOfAgreement o hA hB
      show _ = Function.invFunOn φ ExceptionalInteractionIndex
        (appendPrimeDigit p n (firstDigitInput o + (v : ZMod (p ^ n)) * secondDigitInput o) (Z o).1, secondDigitInput o, (Z o).2.1, (Z o).2.2)
      rw [hx]
      exact (hφ.leftInvOn_invFunOn hG).symm
    · intro o hA hB hG hSideCondition
      exact hSideCondition (hDecodeLiftOfAgreement o hA hB)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations
end
end
end

section
@[expose] public section

open MeasureTheory

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShearEdgeConstruction
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

theorem uniform_prob_le_of_imp {A B : DigitSampleSpace → Prop} (h : ∀ o, A o → B o) : uniformEventProb A ≤ uniformEventProb B := by
  unfold uniformEventProb
  exact measureReal_mono (fun o ho => h o ho)

theorem uniform_prob_le_of_imp_union {A B C : DigitSampleSpace → Prop} (h : ∀ o, A o → B o ∨ C o) : uniformEventProb A ≤ uniformEventProb B + uniformEventProb C := by
  unfold uniformEventProb
  calc digitProductMeasure.real {o | A o} ≤ digitProductMeasure.real ({o | B o} ∪ {o | C o}) := measureReal_mono (fun o ho => h o ho)
    _ ≤ digitProductMeasure.real {o | B o} + digitProductMeasure.real {o | C o} := measureReal_union_le _ _

/-- Enlarges the allowed distance tolerance of a prime-power shear edge. -/
def weakenShearEdgeTolerance {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {n : ℕ} {v : ℤ} {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)}
    {I₀ : Finset RichIndex} {L L' : DigitSampleSpace → ℤ} {η η' : ℝ} (M : PrimePowerShearEdge W n v firstDigitInput secondDigitInput I₀ L L' η) (h : η ≤ η') :
    PrimePowerShearEdge W n v firstDigitInput secondDigitInput I₀ L L' η' :=
  { M with tendsto_of_approximation := M.tendsto_of_approximation.trans h, opposite_approx_dist_le := M.opposite_approx_dist_le.trans h, joint_partition_dist_le := M.joint_partition_dist_le.trans h }

theorem prime_mul_lift_reduction_eq (p n : ℕ) [NeZero p] (y : ZMod (p ^ (n + 1))) :
    (p : ZMod (p ^ (n + 1))) * ((((y.val : ℕ) : ZMod (p ^ n)).val : ℕ) : ZMod (p ^ (n + 1))) =
      (p : ZMod (p ^ (n + 1))) * y := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← ZMod.natCast_zmod_val y, ← Nat.mod_add_div y.val (p ^ n)]
  have h0 : (p : ZMod (p ^ (n + 1))) * ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) = 0 := by
    rw [← Nat.cast_mul, ← pow_succ', ZMod.natCast_self]
  rw [Nat.cast_add, Nat.cast_mul, mul_add, ← mul_assoc, h0, zero_mul, add_zero]

theorem reduce_shear_sub_cancel (p n : ℕ) [NeZero p] (a y : ZMod (p ^ (n + 1))) (v : ℤ) :
    (((a + (v : ZMod (p ^ (n + 1))) * y).val : ℕ) : ZMod (p ^ n)) - (v : ZMod (p ^ n)) * ((y.val : ℕ) : ZMod (p ^ n)) =
      ((a.val : ℕ) : ZMod (p ^ n)) := by
  have hd : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
  simp only [ZMod.natCast_val]
  rw [ZMod.cast_add hd, ZMod.cast_mul hd, ZMod.cast_intCast hd]
  ring

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ShearEdgeConstruction

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrations.DigitProbabilityLemmas MetricCone ShuktaAnalysis.Field

namespace ShuktaAnalyticData.TripleDivisorWitness
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {Y : ℕ} {ζ : ℝ}
  (T : w.TripleDivisorWitness ω Y ζ)


/-- A coupled modular coordinate pair and the interval size bounds yield an edge between the two arithmetic inputs. -/
theorem exists_shear_edge_of_interval_coupling (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {S : ℝ} {P : Nat.Primes} {n : ℕ}
    (hIn : w.HasFiniteSupportBound ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (hY : 2 ≤ Y) (hN : 2 ≤ N') (hImageMonotone : Y < (P : ℕ))
    (hWindowBaseLtPrime : (P : ℕ) ≤ 2 * Y) (hQ : (P : ℕ) ^ (n + 1) ≤ Y * N') (hS : 100 ≤ S) (hc : w.fieldConstant ^ 10 ≤ S)
    (hζ : ζ ≤ S⁻¹ ^ 300) {E : Fin 2 → DigitSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hE : w.IsApproximateUniformResidueFamily P n (TripleWindowEstimates.originEvaluationDefectSum P n N') E (T.V β N')) (hτ : w.fieldTripleMismatchBudget S P n Y N' ≤ 1) {u : 𝓞 L}
    (hu : NumberField.house (u : L) ≤ 3 * w.fieldConstant ^ 2 * w.fieldSamplingBoxWidth Y S) :
    Nonempty (PrimePowerShearEdge (w.core P).W' n (T.assemblePairingCoordinates P n (false, u)) (E 0) (T.rescaleDifferenceResidue P n (E 1)) (w.fieldTripleSupport Y N')
      (T.timeBitLength β N' (false, u)) (T.timeBitLength β N' (true, u + T.u P)) (w.fieldTripleEntropyRadius S P n Y N')) := by
  classical
  have hSelectedWitnessCondition : P ∈ w.CoordinateSubspace := hIn hP
  have hP0 : 0 < (P : ℕ) := P.2.pos
  haveI : NeZero (P : ℕ) := ⟨hP0.ne'⟩
  have hEvaluationScalePos : 0 < (P : ℕ) ^ (n + 1) := pow_pos hP0 _
  have hLocalComponentIdentity : 1 ≤ Y := by omega
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = Y * N' / (P : ℕ) ^ (n + 1) := ⟨_, rfl⟩
  have hBlockMultiplierPos : 0 < c₁ := hc₁ ▸ Nat.div_pos hQ hEvaluationScalePos
  haveI : NeZero c₁ := ⟨hBlockMultiplierPos.ne'⟩
  have hcle : c₁ * (P : ℕ) ^ (n + 1) ≤ Y * N' := hc₁ ▸ Nat.div_mul_le_self _ _
  have hd : 1 ≤ Fintype.card w.D := Fintype.card_pos_iff.mpr (w.binaryFormBasisPolynomial β).index_nonempty
  obtain ⟨ρ', hPrependLiftShearMatched, secondStageEnd, iN, triple_shift_estimate, hCoordinateEquivReduction⟩ := ModularKernelCoordinates.exists_matrix_splitting_of_exactness w β hSelectedWitnessCondition n c₁
  obtain ⟨hVectorLimitIdentity, hFirstInputIdentity⟩ : ∃ f : DigitSampleSpace → 𝓞 L, f = T.tripleWindowVariable β N' (false, u) := ⟨_, rfl⟩
  obtain ⟨Lt, hShiftedInputIdentity⟩ : ∃ f : DigitSampleSpace → 𝓞 L, f = T.tripleWindowVariable β N' (true, u + T.u P) := ⟨_, rfl⟩
  have hInputPartitionEncoding : ∀ (l : Bool × 𝓞 L) (o : DigitSampleSpace),
      T.tripleWindowVariable β N' l (extendFromDenseImage (w.fieldTripleSupport Y N') (restrictDigitCoordinates (w.fieldTripleSupport Y N') o)) = T.tripleWindowVariable β N' l o := by
    intro l o
    exact (ringIntegersIntoInt L).injective (T.encoded_window_factors_through_support β hY hN l _ o (restrict_digits_fill_eq _ _))
  obtain ⟨modularCoordinatesOfInteger, hFirstIndexLtFrame⟩ : ∃ f : 𝓞 L → modularBasisCoordinates w.D (c₁ * (P : ℕ) ^ (n + 1)),
      f = reduceBasisCoords (w.binaryFormBasisPolynomial β) (c₁ * (P : ℕ) ^ (n + 1)) := ⟨_, rfl⟩
  have hiv : ∀ z : 𝓞 L, (∀ j, 0 ≤ (w.binaryFormBasisPolynomial β).repr z j ∧
      (w.binaryFormBasisPolynomial β).repr z j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) → liftModularBasisVector (w.binaryFormBasisPolynomial β) (modularCoordinatesOfInteger z) = z := by
    intro z hz
    refine (w.binaryFormBasisPolynomial β).ext_elem fun j => ?_
    rw [ShuktaAnalysis.Field.basis_repr_lift_modular_vector, hFirstIndexLtFrame]
    simp only [reduceBasisCoords]
    rw [ZMod.val_intCast]
    exact Int.emod_eq_of_lt (hz j).1 (hz j).2
  obtain ⟨kernelLabelOfInteger, hBlockRestrictions⟩ : ∃ f : 𝓞 L → ρ', f = fun z => (triple_shift_estimate.symm (modularCoordinatesOfInteger z)).2 := ⟨_, rfl⟩
  have hMaskCodecLaws : ∀ z : 𝓞 L, (∀ j, 0 ≤ (w.binaryFormBasisPolynomial β).repr z j ∧
      (w.binaryFormBasisPolynomial β).repr z j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) → triple_shift_estimate (w.readIndexedCoordinate P (n + 1) z, kernelLabelOfInteger z) = modularCoordinatesOfInteger z := by
    intro z hz
    have h := hCoordinateEquivReduction (triple_shift_estimate.symm (modularCoordinatesOfInteger z)).1 (triple_shift_estimate.symm (modularCoordinatesOfInteger z)).2
    rw [Prod.mk.eta, Equiv.apply_symm_apply, hiv z hz] at h
    rw [h, hBlockRestrictions]
    exact Equiv.apply_symm_apply triple_shift_estimate (modularCoordinatesOfInteger z)
  obtain ⟨dec, hEdgeDecoderDef⟩ : ∃ f : ZMod ((P : ℕ) ^ (n + 1)) × ρ' → ℤ,
      f = fun ar => ringIntegersIntoInt L (liftModularBasisVector (w.binaryFormBasisPolynomial β) (triple_shift_estimate ar)) := ⟨_, rfl⟩
  have hLiftRecoversBoundedInteger : ∀ z : 𝓞 L, (∀ j, 0 ≤ (w.binaryFormBasisPolynomial β).repr z j ∧
      (w.binaryFormBasisPolynomial β).repr z j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) → dec (w.readIndexedCoordinate P (n + 1) z, kernelLabelOfInteger z) = ringIntegersIntoInt L z := by
    intro z hz
    rw [hEdgeDecoderDef]
    simp only
    rw [hMaskCodecLaws z hz, hiv z hz]
  have hUniformFamilyEstimate : Function.Injective dec := by
    intro a b h
    rw [hEdgeDecoderDef] at h
    exact triple_shift_estimate.injective (ShuktaAnalysis.Field.lift_modular_basis_vector_injective (w.binaryFormBasisPolynomial β) ((ringIntegersIntoInt L).injective h))
  have hShiftedInputReductionAdd : ∀ o, w.readIndexedCoordinate P (n + 1) (Lt o) = w.readIndexedCoordinate P (n + 1) (hVectorLimitIdentity o) +
      ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) *
        ((((T.normalizedDifferenceResidue β N' P n o).val : ℕ) : ZMod ((P : ℕ) ^ n)).val : ZMod ((P : ℕ) ^ (n + 1))) := by
    intro o
    rw [ShearEdgeConstruction.prime_mul_lift_reduction_eq, hShiftedInputIdentity, hFirstInputIdentity, T.triple_window_residue_eq_affine β hIn hP hn, T.triple_window_residue_eq_affine β hIn hP hn, T.normalized_coefficient_add_prime hIn hP hn]
    ring
  obtain ⟨good, hTermBitBound⟩ : ∃ g : DigitSampleSpace → Prop, g = fun o => ∀ j,
      (0 ≤ (w.binaryFormBasisPolynomial β).repr (hVectorLimitIdentity o) j ∧ (w.binaryFormBasisPolynomial β).repr (hVectorLimitIdentity o) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) ∧
      (0 ≤ (w.binaryFormBasisPolynomial β).repr (Lt o) j ∧ (w.binaryFormBasisPolynomial β).repr (Lt o) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) :=
    ⟨_, rfl⟩
  obtain ⟨φ, hFirstMellinNormDef⟩ : ∃ f : ((m : w.fieldTripleSupport Y N') → Fin (AlphabetFamily.size (m : RichIndex))) →
      ZMod ((P : ℕ) ^ (n + 1)) × ZMod ((P : ℕ) ^ n) × ρ' × ρ',
      f = fun x => (w.readIndexedCoordinate P (n + 1) (hVectorLimitIdentity (extendFromDenseImage _ x)),
        (((T.normalizedDifferenceResidue β N' P n (extendFromDenseImage _ x)).val : ℕ) : ZMod ((P : ℕ) ^ n)),
        kernelLabelOfInteger (hVectorLimitIdentity (extendFromDenseImage _ x)), kernelLabelOfInteger (Lt (extendFromDenseImage _ x))) := ⟨_, rfl⟩
  obtain ⟨ExceptionalInteractionIndex, hOriginalTagsValid⟩ : ∃ G : Set ((m : w.fieldTripleSupport Y N') → Fin (AlphabetFamily.size (m : RichIndex))),
      G = {x | good (extendFromDenseImage _ x)} := ⟨_, rfl⟩
  have hGoodSupportCoordinatesInRange : ∀ x ∈ ExceptionalInteractionIndex, ∀ j,
      (0 ≤ (w.binaryFormBasisPolynomial β).repr (hVectorLimitIdentity (extendFromDenseImage _ x)) j ∧
        (w.binaryFormBasisPolynomial β).repr (hVectorLimitIdentity (extendFromDenseImage _ x)) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) ∧
      (0 ≤ (w.binaryFormBasisPolynomial β).repr (Lt (extendFromDenseImage _ x)) j ∧
        (w.binaryFormBasisPolynomial β).repr (Lt (extendFromDenseImage _ x)) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) := by
    intro x hx
    rw [hOriginalTagsValid, Set.mem_setOf_eq, hTermBitBound] at hx
    exact hx
  have hφ : Set.InjOn φ ExceptionalInteractionIndex := by
    intro x hx x' hx' h
    have hx1 := hGoodSupportCoordinatesInRange x hx
    have hx2 := hGoodSupportCoordinatesInRange x' hx'
    rw [hFirstMellinNormDef] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hFirstInputEqualOnFiber : hVectorLimitIdentity (extendFromDenseImage _ x) = hVectorLimitIdentity (extendFromDenseImage _ x') := by
      apply (ringIntegersIntoInt L).injective
      rw [← hLiftRecoversBoundedInteger _ (fun j => (hx1 j).1), ← hLiftRecoversBoundedInteger _ (fun j => (hx2 j).1), h1, h3]
    have hSecondInputEqualOnFiber : Lt (extendFromDenseImage _ x) = Lt (extendFromDenseImage _ x') := by
      apply (ringIntegersIntoInt L).injective
      rw [← hLiftRecoversBoundedInteger _ (fun j => (hx1 j).2), ← hLiftRecoversBoundedInteger _ (fun j => (hx2 j).2), hShiftedInputReductionAdd, hShiftedInputReductionAdd, h1, h2, h4]
    rw [hFirstInputIdentity] at hFirstInputEqualOnFiber
    rw [hShiftedInputIdentity] at hSecondInputEqualOnFiber
    have := PairedInputRecovery.support_coordinates_eq_of_paired_inputs T β hY hN hP u hFirstInputEqualOnFiber hSecondInputEqualOnFiber
    rwa [restrict_digits_fill_eq, restrict_digits_fill_eq] at this
  obtain ⟨ℓ, hLogParameterSpec⟩ : ∃ f : ((m : w.fieldTripleSupport Y N') → Fin (AlphabetFamily.size (m : RichIndex))) → ℤ,
      f = fun x => ringIntegersIntoInt L (hVectorLimitIdentity (extendFromDenseImage _ x)) := ⟨_, rfl⟩
  obtain ⟨localPrime, hSecondSupportEncoderDef⟩ : ∃ f : ((m : w.fieldTripleSupport Y N') → Fin (AlphabetFamily.size (m : RichIndex))) → ℤ,
      f = fun x => ringIntegersIntoInt L (Lt (extendFromDenseImage _ x)) := ⟨_, rfl⟩
  have hℓ : ∀ x ∈ ExceptionalInteractionIndex, ℓ x = dec ((φ x).1, (φ x).2.2.1) := by
    intro x hx
    rw [hLogParameterSpec, hFirstMellinNormDef]
    exact (hLiftRecoversBoundedInteger _ fun j => (hGoodSupportCoordinatesInRange x hx j).1).symm
  have hAuxiliaryConstraint : ∀ x ∈ ExceptionalInteractionIndex, localPrime x = dec ((φ x).1 + ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) *
      (((φ x).2.1.val : ℕ) : ZMod ((P : ℕ) ^ (n + 1))), (φ x).2.2.2) := by
    intro x hx
    rw [hSecondSupportEncoderDef, hFirstMellinNormDef]
    simp only
    rw [← hShiftedInputReductionAdd]
    exact (hLiftRecoversBoundedInteger _ fun j => (hGoodSupportCoordinatesInRange x hx j).2).symm
  have hSupportAlphabetCardEq := ShearEncodingCardinality.card_analytic_support_alphabet w hY hN
  have hcard : Fintype.card (ZMod ((P : ℕ) ^ (n + 1)) × ZMod ((P : ℕ) ^ n) × ρ' × ρ') ≤
      Fintype.card ((m : w.fieldTripleSupport Y N') → Fin (AlphabetFamily.size (m : RichIndex))) := by
    have hr : Fintype.card ρ' * (P : ℕ) ^ (n + 1) = (c₁ * (P : ℕ) ^ (n + 1)) ^ Fintype.card w.D := by
      have h := Fintype.card_congr triple_shift_estimate
      rw [Fintype.card_prod, ZMod.card, ShuktaAnalyticData.card_modular_basis_coordinates] at h
      rw [mul_comm]
      exact h
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, hSupportAlphabetCardEq]
    exact ShearEncodingCardinality.lift_alphabet_card_le_support_card hd hLocalComponentIdentity hImageMonotone hr hcle
  have hTransportedCoupling := T.residue_approx_normalized_triple β hIn hP hn hE
  have hDualEntire : IsLocallyUniform (commonRefinement (E 0) (T.rescaleDifferenceResidue P n (E 1))) := by
    have := locally_uniform_comp_equiv hTransportedCoupling.1 (piFinTwoEquiv fun _ => ZMod ((P : ℕ) ^ n))
    exact this
  have hCoordinateReductionFormula : ∀ (i : Fin 2) (o : DigitSampleSpace),
      T.normalizedTripleResiduePair β N' P n i (extendFromDenseImage (w.fieldTripleSupport Y N') (restrictDigitCoordinates (w.fieldTripleSupport Y N') o)) = T.normalizedTripleResiduePair β N' P n i o :=
    fun i o => apply_fill_restrict_of_depends_on (T.normalized_triple_depends_on_support β hY hN i) o
  have hCoordinateApproximation : uniformEventProb (fun o => (E 0 o, T.rescaleDifferenceResidue P n (E 1) o) ≠
      ((((φ (restrictDigitCoordinates (w.fieldTripleSupport Y N') o)).1.val : ℕ) : ZMod ((P : ℕ) ^ n)) -
        ((T.assemblePairingCoordinates P n (false, u) : ℤ) : ZMod ((P : ℕ) ^ n)) * (φ (restrictDigitCoordinates (w.fieldTripleSupport Y N') o)).2.1,
        (φ (restrictDigitCoordinates (w.fieldTripleSupport Y N') o)).2.1)) ≤ 2 * TripleWindowEstimates.originEvaluationDefectSum P n N' := by
    have h0 := hTransportedCoupling.2 0
    have h1 := hTransportedCoupling.2 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
    calc _ ≤ uniformEventProb (fun o => E 0 o ≠ reduceIntVariable ((P : ℕ) ^ n) (T.normalizedTripleResiduePair β N' P n 0) o) +
          uniformEventProb (fun o => T.rescaleDifferenceResidue P n (E 1) o ≠ reduceIntVariable ((P : ℕ) ^ n) (T.normalizedTripleResiduePair β N' P n 1) o) := by
          apply ShearEdgeConstruction.uniform_prob_le_of_imp_union
          intro o ho
          by_contra hSideCondition
          push_neg at hSideCondition
          apply ho
          rw [hSideCondition.1, hSideCondition.2, hFirstMellinNormDef]
          simp only [reduceIntVariable]
          rw [← hCoordinateReductionFormula 0 o, ← hCoordinateReductionFormula 1 o]
          simp only [ShuktaAnalyticData.TripleDivisorWitness.normalizedTripleResiduePair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Int.cast_natCast]
          rw [hFirstInputIdentity, T.triple_window_residue_eq_affine β hIn hP hn, ShearEdgeConstruction.reduce_shear_sub_cancel]
      _ ≤ TripleWindowEstimates.originEvaluationDefectSum P n N' + TripleWindowEstimates.originEvaluationDefectSum P n N' := add_le_add h0 h1
      _ = 2 * TripleWindowEstimates.originEvaluationDefectSum P n N' := by ring
  have hFiltrationLawMass : uniformEventProb (fun o => restrictDigitCoordinates (w.fieldTripleSupport Y N') o ∉ ExceptionalInteractionIndex) ≤
      2 * Fintype.card w.D * (2 * (4 * w.fieldConstant ^ 7 * S⁻¹ ^ 200) + ((P : ℕ) ^ (n + 1) : ℕ) / ((Y : ℝ) * N')) := by
    have hb := ResidueWrapBounds.paired_basis_wrap_prob_le T β hY hN hEvaluationScalePos hQ (t := 4 * w.fieldConstant ^ 7 * S⁻¹ ^ 200) (u := u)
      (u' := u + T.u P) (fun o j => WindowShiftHeights.basis_repr_shift_products_le T β hP hY hN hS hζ hu o j)
    rw [← hc₁] at hb
    refine le_trans (ShearEdgeConstruction.uniform_prob_le_of_imp ?_) hb
    intro o ho hg
    apply ho
    rw [hOriginalTagsValid, Set.mem_setOf_eq, hTermBitBound, hFirstInputIdentity, hShiftedInputIdentity]
    beta_reduce
    rw [hInputPartitionEncoding, hInputPartitionEncoding]
    exact hg
  have hMismatchToleranceNonneg : 0 ≤ TripleWindowEstimates.originEvaluationDefectSum P n N' := by unfold TripleWindowEstimates.originEvaluationDefectSum; positivity
  have hCellWeightUpperEstimate : 4 * TripleWindowEstimates.originEvaluationDefectSum P n N' + 2 * uniformEventProb (fun o => restrictDigitCoordinates (w.fieldTripleSupport Y N') o ∉ ExceptionalInteractionIndex) ≤ w.fieldTripleMismatchBudget S P n Y N' := by
    unfold ShuktaAnalyticData.fieldTripleMismatchBudget
    push_cast at hFiltrationLawMass ⊢
    nlinarith [hFiltrationLawMass]
  have hτ' : 4 * TripleWindowEstimates.originEvaluationDefectSum P n N' + 2 * uniformEventProb (fun o => restrictDigitCoordinates (w.fieldTripleSupport Y N') o ∉ ExceptionalInteractionIndex) ≤ 1 := hCellWeightUpperEstimate.trans hτ
  obtain ⟨M⟩ := DigitFiltrationRelations.exists_shear_edge_of_partial_encoding (w.core P).W' hDualEntire φ hφ hcard ℓ localPrime dec hUniformFamilyEstimate hℓ hAuxiliaryConstraint (T.assemblePairingCoordinates P n (false, u)) hMismatchToleranceNonneg hCoordinateApproximation hτ'
  have hf1 : (fun o => ℓ (restrictDigitCoordinates (w.fieldTripleSupport Y N') o)) = T.timeBitLength β N' (false, u) := by
    funext o
    rw [hLogParameterSpec, hFirstInputIdentity]
    beta_reduce
    rw [hInputPartitionEncoding]
    rfl
  have hf2 : (fun o => localPrime (restrictDigitCoordinates (w.fieldTripleSupport Y N') o)) = T.timeBitLength β N' (true, u + T.u P) := by
    funext o
    rw [hSecondSupportEncoderDef, hShiftedInputIdentity]
    beta_reduce
    rw [hInputPartitionEncoding]
    rfl
  rw [hf1, hf2] at M
  refine ⟨ShearEdgeConstruction.weakenShearEdgeTolerance M ?_⟩
  have hM1 : 1 ≤ w.tripleFiberCard Y N' := by
    unfold ShuktaAnalyticData.tripleFiberCard
    rw [Nat.one_le_div_iff (by omega)]
    calc Y ≤ Y * N' := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ (Y * N') ^ Fintype.card w.D := Nat.le_self_pow (by omega) _
  unfold ShuktaAnalyticData.fieldTripleEntropyRadius
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply ShearEncodingCardinality.entropy_modulus_mono (by have := uniform_event_prob_nonneg (fun o => restrictDigitCoordinates (w.fieldTripleSupport Y N') o ∉ ExceptionalInteractionIndex); positivity) hCellWeightUpperEstimate
  · have := Real.log_natCast_nonneg (Fintype.card ((m : w.fieldTripleSupport Y N') → Fin (AlphabetFamily.size (m : RichIndex))))
    linarith
  · rw [hSupportAlphabetCardEq]
    linarith [ShearEncodingCardinality.log_mul_sq_le_twice_log_mul hLocalComponentIdentity hM1]

end ShuktaAnalyticData.TripleDivisorWitness

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

namespace GridEndpointBounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem house_sub_le_add_house (a b : L) : NumberField.house (a - b) ≤ NumberField.house a + NumberField.house b := by
  rw [sub_eq_add_neg]
  calc NumberField.house (a + -b) ≤ NumberField.house a + NumberField.house (-b) := NumberField.house_add_le _ _
    _ = NumberField.house a + NumberField.house b := by
        rw [show NumberField.house (-b) = NumberField.house b by simp [NumberField.house]]

theorem zmod_reduce_int_add_congruence {m k : ℕ} (hd : m ∣ k) {a b : ℤ} {c : ℕ}
    (h : ((a : ℤ) : ZMod k) = ((b : ℤ) : ZMod k) + (c : ZMod k)) :
    ((a : ℤ) : ZMod m) = ((b : ℤ) : ZMod m) + (c : ZMod m) := by
  have := congrArg (ZMod.castHom hd (ZMod m)) h
  simpa [map_add, map_intCast, map_natCast] using this

theorem house_grid_basis_element_le (w : ShuktaAnalyticData L) (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') :
    NumberField.house ((w.basisSamplingBoxPoint β j : 𝓞 L) : L) ≤ w.fieldConstant * Fintype.card w.D * ((H' + 1 : ℕ) : ℝ) := by
  have hx : w.basisSamplingBoxPoint β j = liftModularBasisVector (w.binaryFormBasisPolynomial β) (fun c => (((j c : ℕ) + 1 : ℕ) : ZMod (H' + 1))) := by
    unfold ShuktaAnalyticData.basisSamplingBoxPoint liftModularBasisVector
    refine Finset.sum_congr rfl fun c _ => ?_
    have hlt : (j c : ℕ) + 1 < H' + 1 := by have := (j c).isLt; omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  rw [hx]
  exact w.house_lift_modular_basis_vector_le β _

end GridEndpointBounds

namespace ShuktaAnalyticData.TripleDivisorWitness
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {Y : ℕ} {ζ : ℝ}
  (T : w.TripleDivisorWitness ω Y ζ)

/-- Both a grid basis element and its translate by the negative prime shift satisfy the same house bound. -/
theorem house_grid_and_translated_grid_le (β : L ≃ₐ[ℚ] L) {S : ℝ} {P : Nat.Primes} (hP : P ∈ ω.S) (hS : 100 ≤ S)
    (hc1 : 100 ≤ w.fieldConstant) (hd : (Fintype.card w.D : ℝ) ≤ w.fieldConstant) (hζ : ζ ≤ S⁻¹ ^ 300) (hParameterLowerBound : 1 ≤ w.fieldSamplingBoxWidth Y S)
    (j : w.D → Fin (w.fieldSamplingBoxWidth Y S)) :
    NumberField.house ((w.basisSamplingBoxPoint β j : 𝓞 L) : L) ≤ 3 * w.fieldConstant ^ 2 * w.fieldSamplingBoxWidth Y S ∧
      NumberField.house ((w.basisSamplingBoxPoint β j - T.u P : 𝓞 L) : L) ≤ 3 * w.fieldConstant ^ 2 * w.fieldSamplingBoxWidth Y S := by
  have hr : 0 ≤ w.idealNormRoot Y := by unfold ShuktaAnalyticData.idealNormRoot; positivity
  have hfl : w.idealNormRoot Y * S⁻¹ ^ 200 < (w.fieldSamplingBoxWidth Y S : ℝ) + 1 := by
    unfold ShuktaAnalyticData.fieldSamplingBoxWidth; exact Nat.lt_floor_add_one _
  have hSizeComparedToOne : (1 : ℝ) ≤ w.fieldSamplingBoxWidth Y S := by exact_mod_cast hParameterLowerBound
  have hInvScaleNonneg : 0 ≤ S⁻¹ := inv_nonneg.mpr (by linarith)
  have hInvScaleLeOne : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hInversePowerBound : S⁻¹ ^ 300 ≤ S⁻¹ ^ 200 := pow_le_pow_of_le_one hInvScaleNonneg hInvScaleLeOne (by norm_num)
  have hu : NumberField.house ((T.u P : 𝓞 L) : L) ≤ 2 * w.fieldSamplingBoxWidth Y S := by
    calc NumberField.house ((T.u P : 𝓞 L) : L) ≤ ζ * w.idealNormRoot Y := T.local_perturbation_house_le P hP
      _ ≤ S⁻¹ ^ 300 * w.idealNormRoot Y := mul_le_mul_of_nonneg_right hζ hr
      _ ≤ S⁻¹ ^ 200 * w.idealNormRoot Y := mul_le_mul_of_nonneg_right hInversePowerBound hr
      _ ≤ (w.fieldSamplingBoxWidth Y S : ℝ) + 1 := by rw [mul_comm]; exact hfl.le
      _ ≤ 2 * w.fieldSamplingBoxWidth Y S := by linarith
  have shift_scale_tendsto_atTop := GridEndpointBounds.house_grid_basis_element_le w β j
  push_cast at shift_scale_tendsto_atTop
  have hc0 : 0 ≤ w.fieldConstant := by linarith
  have hcd : w.fieldConstant * Fintype.card w.D ≤ w.fieldConstant * w.fieldConstant := mul_le_mul_of_nonneg_left hd hc0
  have hJ2 : NumberField.house ((w.basisSamplingBoxPoint β j : 𝓞 L) : L) ≤ 2 * w.fieldConstant ^ 2 * w.fieldSamplingBoxWidth Y S := by
    calc NumberField.house ((w.basisSamplingBoxPoint β j : 𝓞 L) : L) ≤ w.fieldConstant * Fintype.card w.D * ((w.fieldSamplingBoxWidth Y S : ℝ) + 1) := shift_scale_tendsto_atTop
      _ ≤ (w.fieldConstant * w.fieldConstant) * (2 * w.fieldSamplingBoxWidth Y S) :=
          mul_le_mul hcd (by linarith) (by linarith) (by positivity)
      _ = 2 * w.fieldConstant ^ 2 * w.fieldSamplingBoxWidth Y S := by ring
  have hSecondaryRatePos : 2 ≤ w.fieldConstant ^ 2 := by nlinarith
  have hGridScaleComparison : 2 * (w.fieldSamplingBoxWidth Y S : ℝ) ≤ w.fieldConstant ^ 2 * w.fieldSamplingBoxWidth Y S :=
    mul_le_mul_of_nonneg_right hSecondaryRatePos (by linarith)
  have hGridHeightBoundNonneg : 0 ≤ w.fieldConstant ^ 2 * (w.fieldSamplingBoxWidth Y S : ℝ) := by positivity
  refine ⟨by linarith, ?_⟩
  have hsub : ((w.basisSamplingBoxPoint β j - T.u P : 𝓞 L) : L) = ((w.basisSamplingBoxPoint β j : 𝓞 L) : L) - ((T.u P : 𝓞 L) : L) := by push_cast; rfl
  rw [hsub]
  have := GridEndpointBounds.house_sub_le_add_house ((w.basisSamplingBoxPoint β j : 𝓞 L) : L) ((T.u P : 𝓞 L) : L)
  linarith

/-- The arithmetic interval nodes satisfy the shear-lift relation with quantitative endpoint averaging and residue atom bounds. -/
theorem interval_nodes_satisfy_shear_lift_law (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {S : ℝ} {P : Nat.Primes} {n k : ℕ}
    (hIn : w.HasFiniteSupportBound ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (hY : 2 ≤ Y) (hN : 2 ≤ N') (hImageMonotone : Y < (P : ℕ))
    (hWindowBaseLtPrime : (P : ℕ) ≤ 2 * Y) (hQ : (P : ℕ) ^ (n + 1) ≤ Y * N') (hS : 100 ≤ S) (hc : w.fieldConstant ^ 10 ≤ S)
    (hc1 : 100 ≤ w.fieldConstant) (hd : (Fintype.card w.D : ℝ) ≤ w.fieldConstant) (hζ : ζ ≤ S⁻¹ ^ 300)
    {E : Fin 2 → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : w.IsApproximateUniformResidueFamily P n (TripleWindowEstimates.originEvaluationDefectSum P n N') E (T.V β N'))
    (hτ : w.fieldTripleMismatchBudget S P n Y N' ≤ 1) (hParameterLowerBound : 1 ≤ w.fieldSamplingBoxWidth Y S) (h3 : 3 * w.fieldConstant ^ 2 * w.fieldSamplingBoxWidth Y S ≤ w.idealNormRoot Y)
    (hSamplingBoxNormLtPrime : (2 * w.fieldConstant ^ 3 * w.fieldSamplingBoxWidth Y S) ^ Fintype.card w.D < P)
    (hk : 2 * w.fieldSamplingBoxWidth Y S ^ Fintype.card w.D + k ≤ (P : ℕ))
    (hNormPreservation : Real.sqrt (2 * Real.log ((Y : ℝ) * w.tripleFiberCard Y N')) ≤ S) :
    DigitFiltrationRelations.CertificateTransfer (w.core P).W' n (E 0) (T.rescaleDifferenceResidue P n (E 1)) (w.fieldTripleSupport Y N') (T.unusedGridResidues β P n (w.fieldSamplingBoxWidth Y S) k)
      (w.fieldTripleEntropyRadius S P n Y N') (w.gridTranslationError Y S) (1 / (w.fieldSamplingBoxWidth Y S : ℝ)) S
      (w.taggedBasisBoxPoint β (H' := w.fieldSamplingBoxWidth Y S)) (w.unshiftedBasisBoxPoint β (H' := w.fieldSamplingBoxWidth Y S)) (T.shiftedBasisBoxPoint β P (H' := w.fieldSamplingBoxWidth Y S))
      (T.assemblePairingCoordinates P n) (T.timeBitLength β N') := by
  have h0 : 0 < w.fieldSamplingBoxWidth Y S := hParameterLowerBound
  have hdP : (P : ℕ) ∣ (P : ℕ) ^ (n + 1) := dvd_pow_self _ (by omega)
  have hReductionDivisibilityBound : (P : ℕ) ^ n ∣ (P : ℕ) ^ (n + 1) := pow_dvd_pow _ (Nat.le_succ n)
  have hBoundedInputLift := fun (u : 𝓞 L) (hu : NumberField.house (u : L) ≤ 3 * w.fieldConstant ^ 2 * w.fieldSamplingBoxWidth Y S) =>
    T.exists_shear_edge_of_interval_coupling β hIn hP hn hY hN hImageMonotone hWindowBaseLtPrime hQ hS hc hζ hE hτ hu
  have hCrossBlockCase : ∀ u : 𝓞 L, ((T.assemblePairingCoordinates P n (true, u) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) =
      ((T.assemblePairingCoordinates P n (false, u - T.u P) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) + ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) := by
    intro u
    have e := T.normalized_coefficient_add_prime hIn hP hn (u - T.u P)
    rwa [sub_add_cancel] at e
  have hFlagSlopeCongruenceModPrime : ∀ u : 𝓞 L, ((T.assemblePairingCoordinates P n (true, u) : ℤ) : ZMod (P : ℕ)) =
      ((T.assemblePairingCoordinates P n (false, u - T.u P) : ℤ) : ZMod (P : ℕ)) := by
    intro u
    have e := GridEndpointBounds.zmod_reduce_int_add_congruence hdP (hCrossBlockCase u)
    rwa [ZMod.natCast_self, add_zero] at e
  have hFlagSlopeCongruenceModPrimePow : ∀ u : 𝓞 L, ((T.assemblePairingCoordinates P n (true, u) : ℤ) : ZMod ((P : ℕ) ^ n)) =
      ((T.assemblePairingCoordinates P n (false, u - T.u P) + (P : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro u
    have e := GridEndpointBounds.zmod_reduce_int_add_congruence hReductionDivisibilityBound (hCrossBlockCase u)
    push_cast
    exact e
  have hSecondEndpointEdgesExist : ∀ j : w.D → Fin (w.fieldSamplingBoxWidth Y S), Nonempty (PrimePowerShearEdge (w.core P).W' n
      (T.assemblePairingCoordinates P n (false, w.basisSamplingBoxPoint β j - T.u P)) (E 0) (T.rescaleDifferenceResidue P n (E 1)) (w.fieldTripleSupport Y N')
      (T.timeBitLength β N' (false, w.basisSamplingBoxPoint β j - T.u P)) (T.timeBitLength β N' (true, w.basisSamplingBoxPoint β j)) (w.fieldTripleEntropyRadius S P n Y N')) := by
    intro j
    have e := hBoundedInputLift _ (T.house_grid_and_translated_grid_le β hP hS hc1 hd hζ hParameterLowerBound j).2
    rwa [sub_add_cancel] at e
  refine
    { endpoint_family_nonempty := ⟨(false, fun _ => ⟨0, h0⟩)⟩
      edge_family_nonempty := ⟨fun _ => ⟨0, h0⟩⟩
      eq_of_matching_invariants := ?_, edge := ?_, endpointBounds := ?_, law := ?_, atom := ?_, off := ?_, label_partition_norm_le := ?_, endpoint_lift_at_prime_power := ?_ }
  · intro j
    have e := hFlagSlopeCongruenceModPrime (w.basisSamplingBoxPoint β j + T.u P)
    rw [add_sub_cancel_right] at e
    exact e
  · intro j
    exact hBoundedInputLift _ (T.house_grid_and_translated_grid_le β hP hS hc1 hd hζ hParameterLowerBound j).1
  · rintro ⟨b, j⟩
    cases b with
    | false =>
      exact ⟨T.assemblePairingCoordinates P n (false, w.basisSamplingBoxPoint β j), T.timeBitLength β N' (true, w.basisSamplingBoxPoint β j + T.u P), rfl,
        Or.inl (hBoundedInputLift _ (T.house_grid_and_translated_grid_le β hP hS hc1 hd hζ hParameterLowerBound j).1)⟩
    | true =>
      exact ⟨T.assemblePairingCoordinates P n (false, w.basisSamplingBoxPoint β j - T.u P), T.timeBitLength β N' (false, w.basisSamplingBoxPoint β j - T.u P),
        (hFlagSlopeCongruenceModPrime (w.basisSamplingBoxPoint β j)).symm, Or.inr (hSecondEndpointEdgesExist j)⟩
  · intro f C hf
    exact T.expect_tagged_grid_le_shifted_expect β hIn hP hS hc hζ hParameterLowerBound f C hf
  · intro c
    exact T.normalized_grid_residue_fiber_le β hIn hP hn hParameterLowerBound (by linarith) hSamplingBoxNormLtPrime c
  · intro θ
    exact (T.unused_grid_residues_card_and_avoid β P n (w.fieldSamplingBoxWidth Y S) k hk).2 θ
  · intro l
    exact (T.radial_norm_window_partition_le (w.core P).W' β hY hN l).trans hNormPreservation
  · rintro ⟨b, j⟩
    cases b with
    | false =>
      exact ⟨T.assemblePairingCoordinates P n (false, w.basisSamplingBoxPoint β j), T.timeBitLength β N' (true, w.basisSamplingBoxPoint β j + T.u P),
        Or.inl ⟨rfl, hBoundedInputLift _ (T.house_grid_and_translated_grid_le β hP hS hc1 hd hζ hParameterLowerBound j).1⟩⟩
    | true =>
      exact ⟨T.assemblePairingCoordinates P n (false, w.basisSamplingBoxPoint β j - T.u P), T.timeBitLength β N' (false, w.basisSamplingBoxPoint β j - T.u P),
        Or.inr ⟨(hFlagSlopeCongruenceModPrimePow (w.basisSamplingBoxPoint β j)).symm, hSecondEndpointEdgesExist j⟩⟩

end ShuktaAnalyticData.TripleDivisorWitness

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone ShuktaAnalysis.ShiftDigitProfiles ShuktaAnalysis.ShiftProfilePairing

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W}

/-- For sufficiently large auxiliary support, local couplings and labeled shear lifts provide the required graph estimate data. -/
theorem eventually_exists_shear_graph_data (exteriorLabel : FiltrationMatrixInput D) (hw : HasExplicitDigitIntervalCriteria) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : HasShiftProfileConditions t lam e S k i₀ n om) {I₀ : Finset RichIndex} {firstDigitInput secondDigitInput : DigitSampleSpace → ZMod (p ^ n)} (hU : IsLocallyUniform (commonRefinement firstDigitInput secondDigitInput))
    {V : Fin 2 → DigitSampleSpace → ℤ} (hV : ∀ i, DependsOn (V i) (I₀ : Set RichIndex)) {τ₀ : ℝ} (prime_power_error_le_tau_eighth : IsApproximateUniformResidueFamily τ₀ ![firstDigitInput, secondDigitInput] V)
    {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J] {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ}
    {Lv : Λ → DigitSampleSpace → ℤ} {η δ ζ ρ : ℝ} (hL : CertificateTransfer W n firstDigitInput secondDigitInput I₀ N' η ζ ρ S ν a a' sl Lv) (hcard : N'.card = k)
    (hS : 1 ≤ S) (hn : (n : ℝ) ≤ S) (hnp : n * Real.log p ≤ S) (hProfilePairingLower : radialNorm (kernelPartitionFiltration W (restrictDigitCoordinates I₀)) + 1 ≤ S)
    (ht : 1 ≤ t) (hζ : ζ ≤ 1) (window_error_nonneg : 0 ≤ ζ) (three_le_node_count : 3 ≤ k) (node_count_mul_scale_le_prime : k * t ≤ p) (hτ : τ₀ ≤ 1 / 8)
    (support_error_nonneg : 8 * (S + n + 2) * Real.sqrt (Real.binEntropy (4 * τ₀) + 4 * τ₀ * (n * Real.log p)) ≤ δ ^ 2 / 4)
    (hη : 0 ≤ η) (combined_error_le_total_sq : δ ^ 2 / 4 + 2 * η + TripleWindowEstimates.reciprocalBlockError S k ≤ δ ^ 2) (hδ1 : δ ^ 2 ≤ 1) (total_error_nonneg : 0 < δ) :
    ∀ᶠ I in atTop, ∀ [Fintype (Lift.projectionAuxiliary (restrictDigitCoordinates I₀) I)],
      Nonempty (ShearGraphEstimateData exteriorLabel n firstDigitInput secondDigitInput t lam e S k i₀ om I₀ (Lift.projectionAuxiliary (restrictDigitCoordinates I₀) I) N' ν a a' sl Lv
        (TripleWindowEstimates.reciprocalBlockError S k) (1 / k) δ S η (δ ^ 2 / 4) ζ ρ) := by
  have hIndexPos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hShiftNonneg : (0 : ℝ) ≤ S + n + 2 := by positivity
  have hLocalShearApproxFromCoupling := local_shear_approx_of_coupling exteriorLabel hV prime_power_error_le_tau_eighth hτ hShiftNonneg
  have hHN : HasLocalShearApproximation exteriorLabel n I₀ ![firstDigitInput, secondDigitInput] (δ ^ 2 / 4) (S + n + 2) := by
    intro a c ha hc ha' hc' v
    exact (hLocalShearApproxFromCoupling a c ha hc ha' hc' v).mono support_error_nonneg
  have hFintypeCardFormula : (ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations.finiteResidueNodes N').card = k := by
    classical
    unfold ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations.finiteResidueNodes
    rw [Finset.card_image_of_injective _ OnePoint.coe_injective]
    exact hcard
  have hInvNodeCountPos : (0 : ℝ) < 1 / k := by positivity
  obtain ⟨T⟩ := exists_node_comparison_data (exteriorLabel := exteriorLabel) hw h hU (N' := ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations.finiteResidueNodes N') (by omega) hInvNodeCountPos hS hn hnp
    le_rfl ht
  have eT : 10 * S ^ 2 * (((ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations.finiteResidueNodes N').card : ℝ)⁻¹ + 1 / k) = TripleWindowEstimates.reciprocalBlockError S k := by
    rw [hFintypeCardFormula]
    simp [TripleWindowEstimates.reciprocalBlockError, one_div]
  rw [eT] at T
  have base_error_le_comparison_error : 1 / (k : ℝ) ≤ TripleWindowEstimates.reciprocalBlockError S k := by
    have hS2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS
    have hki : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.2 hIndexPos.le
    simp only [TripleWindowEstimates.reciprocalBlockError, one_div]
    nlinarith
  have hEventuallyLocal : ∀ᶠ I in atTop, ∀ s : ZMod p,
      dist (Lift.projectSubgroupFixedPoints (Lift.projectionAuxiliary (restrictDigitCoordinates I₀) I)
        (projFixedOverVariable (restrictDigitCoordinates I₀) (projectiveDigitPair exteriorLabel n (upperInterlacedDigitProfile t lam e om n) (lowerInterlacedDigitProfile t lam e om n) firstDigitInput secondDigitInput
          (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • digitSupportComplement W I₀))
        (projFixedOverVariable (restrictDigitCoordinates I₀) (projFixedOverVariable (restrictDigitCoordinates I₀) (projectiveDigitPair exteriorLabel n (upperInterlacedDigitProfile t lam e om n)
          (lowerInterlacedDigitProfile t lam e om n) firstDigitInput secondDigitInput (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • digitSupportComplement W I₀)) ≤
        δ ^ 2 / 4 :=
    Filter.eventually_all.2 fun s => Lift.finite_stabilizer_project_eventually_le (DigitProbabilityLemmas.local_restrict_digit_coordinates _) _ (by positivity)
  filter_upwards [hEventuallyLocal] with I hI
  intro _
  refine ⟨?_⟩
  exact
    { hw := hw
      hyps := h
      unitIntervalMeasure := hU
      T := T
      base_error_le_comparison_error := base_error_le_comparison_error
      hM := hS
      hn := hn
      hnp := hnp
      hSM := le_rfl
      support_partition_norm_add_one_le := hProfilePairingLower
      ht := ht
      hH := hHN
      lifts := hL
      hcard := hcard
      hζ := hζ
      three_le_node_count := three_le_node_count
      node_count_mul_scale_le_prime := node_count_mul_scale_le_prime
      hG := fun g hg => hg.1
      hpr := hI
      hη := hη
      support_error_nonneg := by positivity
      combined_error_le_total_sq := combined_error_le_total_sq
      hδ1 := hδ1
      total_error_nonneg := total_error_nonneg.le
      base_error_nonneg := hInvNodeCountPos.le
      window_error_nonneg := window_error_nonneg }

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.DigitFiltrationRelations
end
end
end
