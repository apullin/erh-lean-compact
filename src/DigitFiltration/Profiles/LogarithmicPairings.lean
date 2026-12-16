module

public import Amplification.Windows.InterpolationScales
public import DigitFiltration.Assembly.FlatDigitBoxes
public import DigitFiltration.Replication.RescaledBlocks
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import DigitFiltration.Assembly.ProfileOrder
public import Amplification.Theta.ProfileInterlacing
public import DigitFiltration.Assembly.TruncationAndStability
public import DigitFiltration.Windows.SmallBiasCones
public import DigitFiltration.Assembly.FractionalSteps
public import DigitFiltration.Windows.GeometricApproximation
public import DigitFiltration.Windows.AnalyticSetup
public import DigitFiltration.Shears.CarrylessComparison
public import DigitFiltration.Profiles.SingleDigitSystems
public import DigitFiltration.Profiles.WeightedLines
public import DigitFiltration.Profiles.GaussianMomentBoundsPart2
public import DigitFiltration.Equivariance.RayEquivalence
public import DigitFiltration.Shears.ConstantMassInvariance
public import DigitFiltration.Lifts.ProjectivePairEstimates
public import DigitFiltration.Profiles.GaussianMomentBounds
public import DigitFiltration.Lifts.PlaneWindowEstimates
public import DigitFiltration.Shears.PrimeLocalCoordinates
public import DigitFiltration.Equivariance.PrimePowerActions
public import DigitFiltration.Probability.SampleSpaces
import DigitFiltration.Replication.IndependentCones
import DigitFiltration.Probability.LeaveOneOutProjection
import DigitFiltration.Lifts.AdaptedResidueBases
import Filtration.Geometry.CatZeroSpaces
public import Shukta.AnalyticPrerequisites
public import PrimeEstimate.QuarticSmoothing
import ShuktaDegree.Elimination.LocalMatrixDefects
import Filtration.Valued.ConvolutionMetric

/-! Expresses profile pairings and distances as logarithmic integrals and controls residue mismatch and interlaced envelope errors. -/

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone

/-- A weighted sum bound for a nonnegative prime function bounds the exceptional weight above any positive threshold. -/
theorem PrimeWeightDistribution.exceptional_weight_le_of_weighted_sum (ω : PrimeWeightDistribution) {f : Nat.Primes → ℝ} (hf : ∀ P, 0 ≤ f P) {B K : ℝ}
    (hK : 0 < K) (hB : ∑ P ∈ ω.S, ω.w P * f P ≤ B) : ω.HasSmallExceptionalPrimeWeight (B / K) fun P => f P ≤ K := by
  rw [PrimeWeightDistribution.HasSmallExceptionalPrimeWeight, Finset.sum_filter, le_div_iff₀ hK, Finset.sum_mul]
  exact (Finset.sum_le_sum fun P _ => by split_ifs <;> nlinarith [ω.nonneg P, hf P]).trans hB

variable {σ : Type} [Fintype σ] [DecidableEq σ]


/-- Uniform residues at larger moduli admit jointly uniform reductions at the smaller modulus with coordinatewise error bounded by the modulus ratio. -/
theorem exists_uniform_approx_mod_reduction {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → DigitSampleSpace → ZMod (q α)}
    (hX : IsLocallyUniform fun o α => X α o) {m : ℕ} [NeZero m] (hm : ∀ α, m ≤ q α) :
    ∃ E : σ → DigitSampleSpace → ZMod m, IsLocallyUniform (fun o α => E α o) ∧
      ∀ α, uniformEventProb (fun o => E α o ≠ reduceIntVariable m (liftModularBasisVector (X α)) o) ≤ (m : ℝ) / q α := by
  have integerNodeProjectiveConv : Loc (fun _ : DigitSampleSpace => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hind : Indep (fun o α => X α o) (fun _ : DigitSampleSpace => ()) := by
    refine ⟨hX.1, integerNodeProjectiveConv, fun c z => ?_⟩
    cases z
    simp [uniformEventProb]
  obtain ⟨E, Q, hSplitJointlyUniform, -, hpr⟩ := exists_uniform_remainder_quotient_split hX integerNodeProjectiveConv hind hm
  refine ⟨E, ?_, fun α => ?_⟩
  · have hFiberBalance : HasEqualFiberSizes (fun (x : (α : σ) → ZMod m × Fin (q α / m)) (α : σ) => (x α).1) := fun c => by
      rw [Nat.card_congr (⟨fun x α => (x.1 α).2, fun b => ⟨fun α => (c α, b α), rfl⟩, fun ⟨x, hx⟩ => by subst hx; rfl, fun b => rfl⟩ :
          {x : (α : σ) → ZMod m × Fin (q α / m) // (fun α => (x α).1) = c} ≃ ((α : σ) → Fin (q α / m))),
        Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun α _ => by rw [Fintype.card_prod, mul_comm]
    exact hSplitJointlyUniform.comp hFiberBalance
  · refine le_trans ?_ (hpr α)
    unfold uniformEventProb
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro o ho
    simp only [Set.mem_setOf_eq] at ho ⊢
    intro heq
    apply ho
    simp only [reduceIntVariable, liftModularBasisVector] at heq ⊢
    rw [heq]
    push_cast
    simp

/-- Profiles taking values at most one have squared digit distance bounded by the depth times the logarithm of the prime. -/
theorem Cone.digit_profile_dist_sq_le_depth_log (p n : ℕ) [Fact p.Prime] {A B : ℕ → ℝ → ℝ≥0} (hA : ∀ m μ, A m μ ≤ 1)
    (hB : ∀ m μ, B m μ ≤ 1) : Cone.submoduleDimensionGap p n A B ≤ n * Real.log p := by
  have hU : logDigitMeasure p Set.univ = .ofReal (Real.log p) := by
    rw [← Set.preimage_univ (f := Real.log), ← Measure.map_apply Real.measurable_log .univ, DigitReplication.map_logDigitMeasure_log]
    simp
  have key (a b : ℝ≥0) (ha : a ≤ 1) (hb : b ≤ 1) : ((a : ℝ) - b) ^ 2 ≤ 1 := by
    have : (a : ℝ) ≤ 1 := by exact_mod_cast ha
    have : (b : ℝ) ≤ 1 := by exact_mod_cast hb
    nlinarith [a.coe_nonneg, b.coe_nonneg]
  unfold Cone.submoduleDimensionGap digitWeightDistSq
  refine (Finset.sum_le_card_nsmul _ _ (Real.log p) fun i _ => ?_).trans (by simp)
  refine (integral_mono_of_nonneg ?_ (integrable_const 1) ?_).trans (by simp [Measure.real, hU, Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le : (1 : ℝ) ≤ p)])
  · exact ae_of_all _ fun μ => sq_nonneg _
  exact ae_of_all _ fun μ => key _ _ ((Set.indicator_le_self _ _ μ).trans (hA i μ)) ((Set.indicator_le_self _ _ μ).trans (hB i μ))

/-- The squared distance between special fiber digit boxes with common uniform residues equals the sum of digit profile distances. -/
theorem ShuktaAnalyticData.dist_sq_special_fiber_digit_box (w : ShuktaAnalyticData) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, IsBoundedDecreasingDigitProfile n (A α)) (hB : ∀ α, IsBoundedDecreasingDigitProfile n (B α))
    {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o α => E α o) :
    dist (w.assembleDigitBox P n A E) (w.assembleDigitBox P n B E) ^ 2 = ∑ α, Cone.submoduleDimensionGap (P : ℕ) n (A α) (B α) := by
  have h (C) : w.assembleDigitBox P n C E = (w.core P).levelSliceRel (Cone.assembleDigitBox (w.sys P hP) n C fun o α => E α o) := by
    simp only [ShuktaAnalyticData.assembleDigitBox, Cone.assembleDigitBox, ShuktaAnalyticData.specialFiberDigitFiltration, dif_pos hP]
    exact (DigitReplication.map_filtration_finset_box _ _ _ _).symm
  rw [h, h, (w.core P).isometry_core_filtration_map.dist_eq]
  exact Cone.dist_sq_digit_box_eq_sum (w.sys P hP) hA hB hE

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

theorem bin_entropy_le_three_mul_rpow {τ : ℝ} (h₀ : 0 ≤ τ) (h₁ : τ ≤ 1) : Real.binEntropy τ ≤ 3 * τ ^ ((3 : ℝ) / 4) := by
  rcases h₀.eq_or_lt with rfl | hτ
  · simp
  have hThreeQuarterBound : τ ^ ((3 : ℝ) / 4) = τ * τ ^ (-(1 : ℝ) / 4) := by
    rw [show (3 : ℝ) / 4 = 1 + (-(1 : ℝ) / 4) by norm_num, Real.rpow_add hτ, Real.rpow_one]
  have hneg : 0 < τ ^ (-(1 : ℝ) / 4) := Real.rpow_pos_of_pos hτ _
  have he : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have log_node_abs_le_sq : -Real.log τ ≤ 2 * τ ^ (-(1 : ℝ) / 4) := by
    have h := Real.log_le_sub_one_of_pos (x := τ ^ (-(1 : ℝ) / 4) / Real.exp 1) (by positivity)
    rw [Real.log_div hneg.ne' (Real.exp_pos 1).ne', Real.log_exp, Real.log_rpow hτ] at h
    have hd : τ ^ (-(1 : ℝ) / 4) / Real.exp 1 ≤ τ ^ (-(1 : ℝ) / 4) / 2 :=
      div_le_div_of_nonneg_left hneg.le (by norm_num) he
    nlinarith
  have hA : -(τ * Real.log τ) ≤ 2 * τ ^ ((3 : ℝ) / 4) := by
    rw [hThreeQuarterBound]; nlinarith
  have hB : -((1 - τ) * Real.log (1 - τ)) ≤ τ := by
    rcases h₁.eq_or_lt with rfl | hlt
    · simp
    have h1 : 0 < 1 - τ := by linarith
    have h2 := Real.one_sub_inv_le_log_of_pos h1
    have h3 : (1 - τ) * (1 - (1 - τ)⁻¹) = -τ := by field_simp; ring
    nlinarith
  have hC : τ ≤ τ ^ ((3 : ℝ) / 4) := by
    have := Real.rpow_le_rpow_of_exponent_ge hτ h₁ (show (3 : ℝ) / 4 ≤ 1 by norm_num)
    simpa using this
  have hWeightedDefectFormulaOrBound : Real.binEntropy τ = -(τ * Real.log τ) + -((1 - τ) * Real.log (1 - τ)) := by
    simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog]; ring
  rw [hWeightedDefectFormulaOrBound]; linarith

theorem entropy_budget_le {A : DigitSampleSpace → Prop} {τ' L : ℝ} (hq : uniformEventProb A ≤ τ') (hL : 0 ≤ L) :
    Real.binEntropy (uniformEventProb A) + uniformEventProb A * L ≤ 3 * τ' ^ ((3 : ℝ) / 4) + τ' * L := by
  have h0 := DigitProbabilityLemmas.uniform_event_prob_nonneg A
  linarith [bin_entropy_le_three_mul_rpow h0 (DigitProbabilityLemmas.finite_entropy_formula A),
    Real.rpow_le_rpow h0 hq (by norm_num : (0 : ℝ) ≤ 3 / 4), mul_le_mul_of_nonneg_right hq hL]

/-- The entropy mismatch radius multiplied by four times the squared scale is bounded by the inverse fourth power under the stated small-error conditions. -/
theorem entropy_mismatch_budget_le_inv_pow {S τ' h : ℝ} (hS : 100 ≤ S) (hMismatchToleranceNonneg : 0 ≤ τ') (hτ : τ' ≤ 5 * matrixDefectLogSum S) (hh₀ : 0 ≤ h)
    (hh : h ≤ S) : 4 * S * S * entropyMismatchRadius τ' h ≤ S⁻¹ ^ 4 := by
  set u := S⁻¹
  have hu0 : 0 < u := inv_pos.2 (by linarith)
  have hu1 : u ≤ 100⁻¹ := inv_anti₀ (by norm_num) hS
  have hSu : S = u⁻¹ := (inv_inv S).symm
  have hτ5 : τ' ≤ 5 * u ^ 20 := hτ
  have hr : τ' ^ ((3 : ℝ) / 4) ≤ 5 * u ^ 15 := by
    refine (Real.rpow_le_rpow hMismatchToleranceNonneg hτ5 (by norm_num)).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast u 20, ← Real.rpow_mul hu0.le]
    norm_num
    gcongr
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (3 : ℝ) / 4 ≤ 1)).trans_eq (Real.rpow_one 5)
  have hτh : τ' * h ≤ 5 * u ^ 19 := by
    calc τ' * h ≤ 5 * u ^ 20 * S := mul_le_mul hτ5 hh hh₀ (by positivity)
      _ = 5 * u ^ 19 := by rw [hSu]; field_simp
  calc 4 * S * S * entropyMismatchRadius τ' h ≤ 4 * S * S * (u ^ 6 / 4) := by
        gcongr
        rw [entropyMismatchRadius, Real.sqrt_le_left (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 3) (pow_pos hu0 12).le,
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 7) (pow_pos hu0 12).le, pow_pos hu0 12]
    _ = u ^ 4 := by rw [hSu]; field_simp

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Coordinatewise mismatch of jointly uniform residues gives a digit box distance bound in terms of profile height, family size, and entropy. -/
theorem ShuktaAnalyticData.dist_digit_box_le_of_mismatch_prob (w : ShuktaAnalyticData) (P : Nat.Primes) {n : ℕ} {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsBoundedDecreasingDigitProfile n (a α))
    {ϱ : ℝ} (hShiftNonneg : ∀ α m μ, (a α m μ : ℝ) ≤ ϱ) {E E' : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o α => E α o)
    (hPointwiseCompatibility : IsLocallyUniform fun o α => E' α o) {τ' : ℝ} (hMismatchToleranceNonneg : 0 ≤ τ') (hτ₁ : τ' ≤ 1) (hτ : ∀ α, uniformEventProb (fun o => E α o ≠ E' α o) ≤ τ') :
    dist (w.assembleDigitBox P n a E) (w.assembleDigitBox P n a E') ≤ 4 * ϱ * Fintype.card σ * entropyMismatchRadius τ' (n * Real.log P) := by
  have hu := (locally_uniform_pi_iff.1 hE).1
  have hu' := (locally_uniform_pi_iff.1 hPointwiseCompatibility).1
  refine (dist_finset_box_fold_le_sum _ _ _).trans ((Finset.sum_le_card_nsmul _ _ (4 * ϱ * entropyMismatchRadius τ' (n * Real.log P))
    fun α _ => ?_).trans_eq (by rw [Finset.card_univ, nsmul_eq_mul]; ring))
  have hLiftNonneg : 0 ≤ ϱ := le_trans (a α 0 0).2 (hShiftNonneg α 0 0)
  have hIndexPos : 0 ≤ entropyMismatchRadius τ' (n * Real.log P) := Real.sqrt_nonneg _
  unfold ShuktaAnalyticData.specialFiberDigitFiltration
  split_ifs with h7
  · rw [(Core.isometry_core_filtration_map _).dist_eq]
    have hm := ShuktaAnalysis.Cone.dist_assemble_le_sqrt_diff_entropy (S := w.sys P h7) (ha α) (ϱ := ϱ.toNNReal)
      (fun μ _ => (Real.le_toNNReal_iff_coe_le hLiftNonneg).2 (hShiftNonneg α 0 μ)) (hu α) (hu' α)
    rw [Real.coe_toNNReal _ hLiftNonneg] at hm
    refine hm.trans ?_
    gcongr
    have hloc : Loc fun o => E α o - E' α o :=
      ((hu α).1.commonRefinement (hu' α).1).comp fun x : ZMod ((P : ℕ) ^ n) × ZMod ((P : ℕ) ^ n) => x.1 - x.2
    have hF := entropy_le_of_prob_ne_constant hloc 0
    have hpr : (uniformEventProb fun o => E α o - E' α o ≠ 0) = uniformEventProb fun o => E α o ≠ E' α o :=
      DigitProbabilityLemmas.fin_prob_congr fun o => sub_ne_zero
    rw [hpr, ZMod.card, Nat.cast_pow, Real.log_pow] at hF
    exact Real.sqrt_le_sqrt (hF.trans (entropy_budget_le (hτ α) (mul_nonneg n.cast_nonneg (Real.log_natCast_nonneg _))))
  · rw [dist_self]; positivity

end Family

/-- The distance between two local partition filtrations is bounded by their mismatch probability and a common bound on the number of labels. -/
theorem dist_partition_le_of_mismatch_prob {K : Type} [Field K] (W : FilteredSubspaceSystem K) {Γ : Type} {Z Z' : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z)
    (hZ' : Loc Z') {N : ℕ} (hN : (Set.range Z).ncard ≤ N) (hN' : (Set.range Z').ncard ≤ N) {τ' : ℝ} (hMismatchToleranceNonneg : 0 ≤ τ')
    (hτ₁ : τ' ≤ 1) (hτ : uniformEventProb (fun o => Z o ≠ Z' o) ≤ τ') :
    dist (kernelPartitionFiltration W Z) (kernelPartitionFiltration W Z') ≤ 2 * entropyMismatchRadius τ' (Real.log N) := by
  have hq : ∀ {A B : DigitSampleSpace → Γ}, Loc A → Loc B → (Set.range A).ncard ≤ N → uniformEventProb (fun o => A o ≠ B o) ≤ τ' →
      H (commonRefinement A B) - H B ≤ 3 * τ' ^ ((3 : ℝ) / 4) + τ' * Real.log N :=
    fun hA hB hN hAB => (joint_sub_entropy_le_error_bound hA hB hN).trans (entropy_budget_le hAB (Real.log_natCast_nonneg N))
  have hswap : H (commonRefinement Z' Z) = H (commonRefinement Z Z') :=
    le_antisymm (entropy_le_of_fiber_imp (integerNodeProjectiveConv.commonRefinement hZ') fun _ _ h => congrArg Prod.swap h)
      (entropy_le_of_fiber_imp (hZ'.commonRefinement integerNodeProjectiveConv) fun _ _ h => congrArg Prod.swap h)
  refine (dist_partition_le_joint_entropy integerNodeProjectiveConv hZ').trans ?_
  rw [entropyMismatchRadius, two_mul]
  exact add_le_add (Real.sqrt_le_sqrt (hq integerNodeProjectiveConv hZ' hN hτ))
    (Real.sqrt_le_sqrt (hswap ▸ hq hZ' integerNodeProjectiveConv hN' ((DigitProbabilityLemmas.fin_prob_congr fun o => ne_comm).trans_le hτ)))

end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.DigitProfileIntegration
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis ShiftDigitProfiles Cone ShiftProfilePairing

variable {p : ℕ} [Fact p.Prime] {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

omit [Fact p.Prime] in
theorem projective_grid_center_pos (hw : HasExplicitDigitIntervalCriteria) {μ : ℝ} (hμ : μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval p) : 0 < μ := by
  rw [hw.1 p] at hμ
  exact one_pos.trans hμ.1


/-- Requires a nonnegative real-valued weight to be measurable and uniformly bounded. -/
def IsBoundedMeasurableWeight (γ : ℝ → ℝ≥0) : Prop := Measurable γ ∧ ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B

omit [Fact p.Prime] in
theorem IsBoundedMeasurableWeight.bounded_measurable_real_restrict {γ : ℝ → ℝ≥0} (h : IsBoundedMeasurableWeight γ) : IsBoundedMeasurableReal (fun μ => (restrictToDigitInterval p γ μ : ℝ)) :=
  bounded_measurable_restrict_digit h.1 fun μ _ => h.2.choose_spec μ

theorem IsBoundedMeasurableWeight.add {f g : ℝ → ℝ≥0} (hf : IsBoundedMeasurableWeight f) (hg : IsBoundedMeasurableWeight g) : IsBoundedMeasurableWeight (fun μ => f μ + g μ) :=
  ⟨hf.1.add hg.1, _, fun μ => add_le_add (hf.2.choose_spec μ) (hg.2.choose_spec μ)⟩

theorem IsBoundedMeasurableWeight.subtractProfiles {f g : ℝ → ℝ≥0} (hf : IsBoundedMeasurableWeight f) (hg : IsBoundedMeasurableWeight g) : IsBoundedMeasurableWeight (fun μ => f μ - g μ) :=
  ⟨hf.1.sub hg.1, _, fun μ => tsub_le_self.trans (hf.2.choose_spec μ)⟩

theorem IsBoundedMeasurableWeight.const_mul_of_profile_bound {f : ℝ → ℝ≥0} (hf : IsBoundedMeasurableWeight f) (c : ℝ≥0) : IsBoundedMeasurableWeight (fun μ => c * f μ) := by
  obtain ⟨hf, B, hB⟩ := hf
  exact ⟨measurable_const.mul hf, c * B, fun μ => by have := hB μ; dsimp only; gcongr⟩

theorem IsBoundedMeasurableWeight.prefixAggregate {m : ℕ} {a : ℕ → ℝ → ℝ≥0} (h : IsBoundedDecreasingDigitProfile m a) (i : ℕ) : IsBoundedMeasurableWeight (a i) :=
  ⟨h.1 i, h.2.1.choose, fun μ => h.2.1.choose_spec i μ⟩

theorem IsBoundedMeasurableWeight.asymptoticSlope (t : ℝ) : IsBoundedMeasurableWeight (fun μ => (min μ t).toNNReal) :=
  ⟨(measurable_id.min measurable_const).real_toNNReal, t.toNNReal, fun _ =>
    Real.toNNReal_le_toNNReal (min_le_right _ _)⟩

omit [Fact p.Prime] in
theorem bounded_measurable_restrict_positive_part (hw : HasExplicitDigitIntervalCriteria) : IsBoundedMeasurableReal (fun μ => (restrictToDigitInterval p (fun μ => μ.toNNReal) μ : ℝ)) :=
  bounded_measurable_restrict_digit measurable_id.real_toNNReal (B := (p : ℝ).toNNReal) fun _ hμ =>
    Real.toNNReal_le_toNNReal (by rw [hw.1 p] at hμ; exact hμ.2.le)

theorem cutoff_le_total_depth (h : HasShiftProfileConditions t lam e S k i₀ n om) : i₀ ≤ n := by
  have h1 := h.depth_ge_cutoff_add_error_margin
  have h2 : 0 < 1 / (2 * e) := by have := h.entropy_drop_pos; positivity
  exact_mod_cast (by linarith : (i₀ : ℝ) ≤ n)


theorem long_scale_pos (h : HasShiftProfileConditions t lam e S k i₀ n om) : 0 < lam := by
  rw [h.long_scale_eq_count_mul_short]
  exact mul_pos (Nat.cast_pos.2 h.k_pos) h.interval_scale_pos

theorem short_scale_mul_ratio_eq_min (h : HasShiftProfileConditions t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) :
    t * ShiftDigitProfiles.shortScaleRatio t μ = min μ t := by
  have ht := h.interval_scale_pos
  unfold ShiftDigitProfiles.shortScaleRatio cappedScaleRatio
  rw [max_eq_left hμ.le, mul_min_of_nonneg _ _ ht.le, mul_one, mul_div_cancel₀ _ ht.ne', min_comm]

theorem long_scale_mul_ratio_eq (h : HasShiftProfileConditions t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) :
    lam * ShiftDigitProfiles.longScaleRatio lam μ = μ := by
  unfold ShiftDigitProfiles.longScaleRatio positiveScaleRatio
  rw [max_eq_left hμ.le, mul_div_cancel₀ _ (long_scale_pos h).ne']


end ShuktaAnalysis.DigitProfileIntegration
end
end
end

section
@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.ShiftProfilePairing
open Shukta.DigitFiltrationSynthesis ShiftDigitProfiles Cone DigitProfileIntegration

/-- Adds one to each weight below the depth, scales by the given nonnegative factor, and sets later weights to zero. -/
def scaledAugmentedProfile (t : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => if i < n then t.toNNReal * (om i μ + 1) else 0

/-- Multiplies every digit weight by the nonnegative part of the supplied scale. -/
def scaledDigitProfile (t : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun i μ => t.toNNReal * om i μ

/-- Increases the digit weights below the depth by one and sets the remaining weights to zero. -/
def augmentedDigitProfile (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 := fun i μ => if i < n then om i μ + 1 else 0

/-- Truncates the upper raw profile at the digit depth. -/
def truncatedUpperRawProfile (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => if i < n then upperRawDigitProfile t lam e om n i μ else 0

def asymptoticSlope (t : ℝ) : ℝ → ℝ≥0 := fun μ => (min μ t).toNNReal

/-- Takes the nonnegative real part of its real input. -/
def positivePartWeight : ℝ → ℝ≥0 := fun μ => μ.toNNReal

/-- Applies the backward clipped profile average using the increment determined by the two scales. -/
def backwardShiftDigitAverage (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := ShuktaAnalysis.backwardAverageProfile (adjacentProfileIncrement t lam) e om

/-- Applies the forward clipped average to the digit profile. -/
def forwardShiftDigitAverage (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := ShuktaAnalysis.forwardAverageProfile e om

/-- Takes the nonnegative difference between the upper and lower shift digit profiles. -/
def shiftProfileGap (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => pS t lam e om n i μ - lowerShiftDigitProfile t lam e om n i μ

/-- Scales the shift gap plus the difference of the backward and forward averages. -/
def scaledEnvelopeGap (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => lam.toNNReal * (shiftProfileGap t lam e om n i μ + backwardShiftDigitAverage t lam e om i μ - forwardShiftDigitAverage e om i μ)

/-- Pairs the sum of two profiles with the lower shift and adds the pairing of the second profile with the shift gap. -/
def shiftWeightedProfilePairing (p : ℕ) [Fact p.Prime] (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  limitTowerPairing p n (fun i μ => a i μ + c i μ) (lowerShiftDigitProfile t lam e om n) +
    ∑ i ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (c i)) (ShuktaAnalysis.restrictToDigitInterval p (shiftProfileGap t lam e om n i))

variable {p : ℕ} [Fact p.Prime] {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

private lemma coe_shift_gap_eq_defect (h : HasShiftProfileConditions t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (shiftProfileGap t lam e om n i μ : ℝ) = ShiftedProfileRecurrence.matrixDefectLogSum e (ShiftDigitProfiles.shortScaleRatio t μ) (ShiftDigitProfiles.longScaleRatio lam μ) (ShiftDigitProfiles.realProfileSlice om μ) i := by
  obtain ⟨hp, hq, -⟩ := coe_shift_digit_profiles_eq_pointwise h hμ i
  rw [shiftProfileGap, NNReal.coe_sub_def, hp, hq, ShiftedProfileRecurrence.p, add_sub_cancel_left]
  exact max_eq_left (sub_nonneg.mpr (ShiftedProfileRecurrence.local_scale_factor_le_shift_budget i))

/-- The scaled, augmented, and truncated upper profiles satisfy the common bounded decreasing profile condition. -/
theorem scaled_and_augmented_profiles_bounded (h : HasShiftProfileConditions t lam e S k i₀ n om) :
    IsBoundedDecreasingDigitProfile n (scaledAugmentedProfile t om n) ∧ IsBoundedDecreasingDigitProfile n (scaledDigitProfile t om) ∧ IsBoundedDecreasingDigitProfile n (augmentedDigitProfile om n) ∧ IsBoundedDecreasingDigitProfile n (truncatedUpperRawProfile t lam e om n) := by
  obtain ⟨hm, ⟨_, hB⟩, ha, -⟩ := h.prefixAggregate
  have trim {f : ℕ → ℝ → ℝ≥0} (hf : ∀ i, Measurable (f i)) {C : ℝ≥0}
      (hb : ∀ i μ, f i μ ≤ C) (hd : ∀ i μ, f (i + 1) μ ≤ f i μ) :
      IsBoundedDecreasingDigitProfile n (fun i μ => if i < n then f i μ else 0) := by
    refine ⟨fun i => (hf i).ite (.const _) measurable_const,
      ⟨C, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => funext fun μ => ite_eq_right hi.not_gt⟩ <;>
      grind only [zero_le]
  have hA : IsBoundedDecreasingDigitProfile n (augmentedDigitProfile om n) :=
    trim (fun i => (hm i).add measurable_const) (fun i μ => add_le_add_left (hB i μ) 1)
      (fun i μ => add_le_add_left (ha i μ) 1)
  obtain ⟨-, -, -, hf, ⟨_, hC⟩, hF, -⟩ := interlaced_digit_profiles_bounded h
  refine ⟨?_, bounded_decreasing_profile_smul
    (DigitAssemblyMidpoints.bounded_decreasing_profile_mono_depth h.prefixAggregate (cutoff_le_total_depth h)) _, hA, trim hf hC hF⟩
  convert bounded_decreasing_profile_smul hA t.toNNReal using 1
  ext i μ
  simp [scaledAugmentedProfile, augmentedDigitProfile, smul_eq_mul]

theorem eventually_le_rank_bound (hw : HasExplicitDigitIntervalCriteria) (h : HasShiftProfileConditions t lam e S k i₀ n om) :
    (k : ℝ) * (limitTowerPairing p n (fun i μ => scaledAugmentedProfile t om n i μ + scaledDigitProfile t om i μ) (forwardShiftDigitAverage e om) +
        ∑ i ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (fun μ => scaledDigitProfile t om i μ + asymptoticSlope t μ))
          (ShuktaAnalysis.restrictToDigitInterval p (fun μ => backwardShiftDigitAverage t lam e om i μ - forwardShiftDigitAverage e om i μ))) -
      ∑ i ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (fun μ => backwardShiftDigitAverage t lam e om i μ - forwardShiftDigitAverage e om i μ)) (ShuktaAnalysis.restrictToDigitInterval p positivePartWeight) -
      lam * ShiftedProfileRecurrence.halfPlusError e * (totalValuation p n (backwardShiftDigitAverage t lam e om) + totalValuation p n (forwardShiftDigitAverage e om)) =
    lam * (limitTowerPairing p n (backwardShiftDigitAverage t lam e om) (backwardShiftDigitAverage t lam e om) + limitTowerPairing p n (forwardShiftDigitAverage e om) (forwardShiftDigitAverage e om)) :=
  open IsBoundedMeasurableWeight Finset ShiftedProfileRecurrence in by
    obtain ⟨hA, hC, -, -⟩ := scaled_and_augmented_profiles_bounded h
    obtain ⟨hbx, hby⟩ := shift_averages_bounded_decreasing h
    simp (disch :=
      try delta asymptoticSlope positivePartWeight backwardShiftDigitAverage forwardShiftDigitAverage
      repeat' first
      | assumption
      | apply IsBoundedMeasurableReal.joinVal
      | apply IsBoundedMeasurableReal.add
      | apply IsBoundedMeasurableReal.subtractProfiles
      | apply IsBoundedMeasurableReal.const_mul_of_profile_bound
      | apply IsBoundedMeasurableReal.mul
      | exact bounded_measurable_restrict_positive_part hw
      | intro i
      | apply bounded_measurable_real_restrict
      | apply IsBoundedMeasurableWeight.asymptoticSlope
      | apply add
      | apply subtractProfiles
      | apply prefixAggregate
    ) only
      [limitTowerPairing, totalValuation, digitWeightMass, digitWeightPairing, sum_integral_eq_digit_integral_sum,
        ShiftProfilePairing.integrable_mul_of_flat_rep, integral_add_eq_integral_digit_add, integral_sub_eq_integral_digit_sub]
    congr 1 with μ
    simp only [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    by_cases hμ : μ ∈ openDigitInterval p
    · have h0 := projective_grid_center_pos hw hμ
      have H := pointwise_shift_conditions_of_profile h h0
      have hs := sum_shift_average_pairings_eq_squares H
      rw [← sub_eq_zero, ← sum_sub_distrib] at hs ⊢
      rw [← mul_zero lam, ← hs, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.1 hi
      have hle := (forward_shift_average_interlaces H i).1
      have hav := coe_shift_averages_eq_pointwise t lam e om i μ
      simp [restrictToDigitInterval, hμ, realProfileSlice, scaledAugmentedProfile, scaledDigitProfile,
        asymptoticSlope, positivePartWeight, hi', NNReal.coe_sub_def, max_eq_left (sub_nonneg.mpr hle),
        h0.le, h.interval_scale_pos.le, backwardShiftDigitAverage, forwardShiftDigitAverage, hav.1, hav.2,
        (Real.coe_toNNReal μ h0.le).trans (long_scale_mul_ratio_eq h h0).symm]
      rw [← short_scale_mul_ratio_eq_min h h0, h.long_scale_eq_count_mul_short]
      ring
    · simp [restrictToDigitInterval, hμ]

theorem upperRayWithBot (hw : HasExplicitDigitIntervalCriteria) (h : HasShiftProfileConditions t lam e S k i₀ n om) :
    shiftWeightedProfilePairing p t lam e om n (truncatedUpperRawProfile t lam e om n) (lowerRawDigitProfile t lam e om n) - shiftWeightedProfilePairing p t lam e om n (augmentedDigitProfile om n) om =
      limitTowerPairing p n (pS t lam e om n) (pS t lam e om n) + limitTowerPairing p n (lowerShiftDigitProfile t lam e om n) (lowerShiftDigitProfile t lam e om n) ∧
    limitTowerPairing p n (pS t lam e om n) (pS t lam e om n) = submoduleDimensionGap p n (lowerRawDigitProfile t lam e om n) om ∧
    limitTowerPairing p n (lowerShiftDigitProfile t lam e om n) (lowerShiftDigitProfile t lam e om n) = submoduleDimensionGap p n (truncatedUpperRawProfile t lam e om n) (augmentedDigitProfile om n) :=
  open IsBoundedMeasurableWeight Finset ShiftedProfileRecurrence in by
    obtain ⟨hp, hq, -, -⟩ := shift_envelopes_bounded_decreasing h
    obtain ⟨-, -, hc, -⟩ := interlaced_digit_profiles_bounded h
    obtain ⟨-, -, hO, hA⟩ := scaled_and_augmented_profiles_bounded h
    have ho := h.prefixAggregate
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [shiftWeightedProfilePairing, limitTowerPairing, submoduleDimensionGap,
        ← sum_add_distrib, ← sum_sub_distrib] <;>
      refine sum_congr rfl fun i hi => ?_ <;>
      simp (disch :=
        try delta shiftProfileGap
        apply_rules only [*, IsBoundedMeasurableReal.mul, IsBoundedMeasurableReal.add,
          bounded_measurable_real_restrict, add, subtractProfiles, prefixAggregate]
      ) only
        [digitWeightPairing, digitWeightDistSq, integral_add_eq_integral_digit_add, integral_sub_eq_integral_digit_sub] <;>
      congr 1 with μ <;>
      by_cases hμ : μ ∈ openDigitInterval p <;>
      simp [restrictToDigitInterval, hμ]
    all_goals
      have h0 := projective_grid_center_pos hw hμ
      have hi' := mem_range.1 hi
      obtain ⟨hp, hq, hx, ha⟩ := coe_shift_digit_profiles_eq_pointwise h h0 i
      simp only [truncatedUpperRawProfile, augmentedDigitProfile, ite_eq_left hi', NNReal.coe_add, NNReal.coe_one,
        hp, hq, (hx hi').2.2.2.2, ha hi'.le, coe_shift_gap_eq_defect h i h0,
        a', c', ShiftedProfileRecurrence.p, realProfileSlice]
      ring

/-- The shift gap pairs equally with the capped linear weight and the full linear weight. -/
theorem pairing_capped_weight_gap_eq_linear (hw : HasExplicitDigitIntervalCriteria) (h : HasShiftProfileConditions t lam e S k i₀ n om) :
    ∑ i ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (asymptoticSlope t)) (ShuktaAnalysis.restrictToDigitInterval p (shiftProfileGap t lam e om n i)) =
      ∑ i ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (shiftProfileGap t lam e om n i)) (ShuktaAnalysis.restrictToDigitInterval p positivePartWeight) := by
  unfold digitWeightPairing
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1 with μ
  by_cases hμ : μ ∈ openDigitInterval p <;> simp [restrictToDigitInterval, hμ]
  have h0 := projective_grid_center_pos hw hμ
  simp [asymptoticSlope, positivePartWeight, h0.le, h.interval_scale_pos.le]
  rw [coe_shift_gap_eq_defect h i h0, mul_comm, mul_eq_mul_left_iff]
  by_cases hlt : t < μ
  · have hD := (NNReal.coe_nonneg _).trans (coe_shift_gap_eq_defect h i h0).le
    have hd := ShiftedProfileRecurrence.matrix_defect_le_complement (pointwise_shift_conditions_of_profile h h0) i
    have ht := h.interval_scale_pos
    have hs := short_scale_mul_ratio_eq_min h h0
    rw [min_eq_right hlt.le] at hs
    right
    nlinarith
  · exact .inl (min_eq_left (le_of_not_gt hlt))

/-- The envelope pairing with the lower shift and gap equals the sum of the two shifted pairings after the linear correction. -/
theorem envelope_pairing_eq_shift_pairing (hw : HasExplicitDigitIntervalCriteria) (h : HasShiftProfileConditions t lam e S k i₀ n om) :
    (k : ℝ) * t * (limitTowerPairing p n (fun i μ => upperEnvelopeDigitProfile t lam e om n i μ + lowerEnvelopeDigitProfile t lam e om n i μ) (lowerShiftDigitProfile t lam e om n) +
        ∑ i ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (upperEnvelopeDigitProfile t lam e om n i)) (ShuktaAnalysis.restrictToDigitInterval p (shiftProfileGap t lam e om n i))) -
      ∑ i ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (shiftProfileGap t lam e om n i)) (ShuktaAnalysis.restrictToDigitInterval p positivePartWeight) =
    lam * (limitTowerPairing p n (fun i μ => pS t lam e om n i μ + backwardShiftDigitAverage t lam e om i μ) (pS t lam e om n) +
      limitTowerPairing p n (fun i μ => lowerShiftDigitProfile t lam e om n i μ + forwardShiftDigitAverage e om i μ) (lowerShiftDigitProfile t lam e om n)) :=
  open IsBoundedMeasurableWeight ShiftedProfileRecurrence Finset in by
    obtain ⟨hp, hq, hx, hy⟩ := shift_envelopes_bounded_decreasing h
    obtain ⟨hbx, hby⟩ := shift_averages_bounded_decreasing h
    simp only [limitTowerPairing, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    simp (disch :=
      try delta shiftProfileGap positivePartWeight backwardShiftDigitAverage forwardShiftDigitAverage
      apply_rules only [*, IsBoundedMeasurableReal.const_mul_of_profile_bound,
        IsBoundedMeasurableReal.mul, IsBoundedMeasurableReal.add,
        (bounded_measurable_restrict_positive_part hw), bounded_measurable_real_restrict, add, subtractProfiles, prefixAggregate]
    ) only
      [digitWeightPairing, ShiftProfilePairing.integrable_mul_of_flat_rep, integral_add_eq_integral_digit_add, integral_sub_eq_integral_digit_sub]
    congr 1 with μ
    by_cases hμ : μ ∈ openDigitInterval p <;> simp [restrictToDigitInterval, hμ]
    have h0 := projective_grid_center_pos hw hμ
    obtain ⟨hp', hq', hxy, -⟩ := coe_shift_digit_profiles_eq_pointwise h h0 i
    obtain ⟨hUpper, hLower, -⟩ := hxy (mem_range.1 hi)
    have hτ := (NNReal.coe_nonneg _).trans (coe_shift_gap_eq_defect h i h0).le
    have hav := coe_shift_averages_eq_pointwise t lam e om i μ
    simp only [NNReal.coe_add, hUpper, hLower, hq', hp',
      coe_shift_gap_eq_defect h i h0, positivePartWeight,
      (Real.coe_toNNReal μ h0.le).trans (long_scale_mul_ratio_eq h h0).symm,
      backwardShiftDigitAverage, forwardShiftDigitAverage, hav.1, hav.2]
    rw [← h.long_scale_eq_count_mul_short]
    unfold upperShiftEnvelope lowerShiftEnvelope ShiftedProfileRecurrence.p
    rcases hτ.eq_or_lt with hz | hz
    · rw [← hz]; ring
    · rw [(local_factor_eq_ratio_of_defect_pos (pointwise_shift_conditions_of_profile h h0) i (mem_range.1 hi) hz).1]
      ring

/-- The squared pairings of the scaled envelope sum and gap recover the sum of the two shifted profile energies. -/
theorem profile_pairing_sum_sq_identity (hw : HasExplicitDigitIntervalCriteria) (h : HasShiftProfileConditions t lam e S k i₀ n om) :
    limitTowerPairing p n (fun i μ => lam.toNNReal * (upperEnvelopeDigitProfile t lam e om n i μ + lowerEnvelopeDigitProfile t lam e om n i μ))
        (fun i μ => lam.toNNReal * (upperEnvelopeDigitProfile t lam e om n i μ + lowerEnvelopeDigitProfile t lam e om n i μ)) / 2 +
      limitTowerPairing p n (scaledEnvelopeGap t lam e om n) (scaledEnvelopeGap t lam e om n) / 2 =
    lam ^ 2 * (limitTowerPairing p n (fun i μ => pS t lam e om n i μ + backwardShiftDigitAverage t lam e om i μ)
        (fun i μ => pS t lam e om n i μ + backwardShiftDigitAverage t lam e om i μ) +
      limitTowerPairing p n (fun i μ => lowerShiftDigitProfile t lam e om n i μ + forwardShiftDigitAverage e om i μ) (fun i μ => lowerShiftDigitProfile t lam e om n i μ + forwardShiftDigitAverage e om i μ)) :=
  open IsBoundedMeasurableWeight ShiftedProfileRecurrence Finset in by
    obtain ⟨hp, hq, hx, hy⟩ := shift_envelopes_bounded_decreasing h
    obtain ⟨hbx, hby⟩ := shift_averages_bounded_decreasing h
    simp only [limitTowerPairing, div_eq_inv_mul, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    simp (disch :=
      try delta scaledEnvelopeGap shiftProfileGap backwardShiftDigitAverage forwardShiftDigitAverage
      apply_rules only [*, IsBoundedMeasurableReal.const_mul_of_profile_bound,
        IsBoundedMeasurableReal.mul, IsBoundedMeasurableReal.add,
        const_mul_of_profile_bound, bounded_measurable_real_restrict, add, subtractProfiles, prefixAggregate]
    ) only
      [digitWeightPairing, ShiftProfilePairing.integrable_mul_of_flat_rep, integral_add_eq_integral_digit_add]
    congr 1 with μ
    by_cases hμ : μ ∈ openDigitInterval p
    · have h0 := projective_grid_center_pos hw hμ
      obtain ⟨hp', hq', hxy, -⟩ := coe_shift_digit_profiles_eq_pointwise h h0 i
      obtain ⟨hUpper, hLower, -⟩ := hxy (mem_range.1 hi)
      have hav := coe_shift_averages_eq_pointwise t lam e om i μ
      have hle := (forward_shift_average_interlaces (pointwise_shift_conditions_of_profile h h0) i).1
      simp only [restrictToDigitInterval, Set.indicator_of_mem hμ, scaledEnvelopeGap,
        NNReal.coe_mul, NNReal.coe_sub_def, NNReal.coe_add, hUpper, hLower, hq', hp',
        backwardShiftDigitAverage, forwardShiftDigitAverage, hav.1, hav.2, Real.coe_toNNReal _ (long_scale_pos h).le]
      rw [max_eq_left, coe_shift_gap_eq_defect h i h0, upperShiftEnvelope, lowerShiftEnvelope, ShiftedProfileRecurrence.p]
      · ring
      · exact sub_nonneg.mpr (hle.trans (le_add_of_nonneg_left (by positivity)))
    · simp [restrictToDigitInterval, hμ]

end ShuktaAnalysis.ShiftProfilePairing
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.DigitProfilePairing
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space ShuktaAnalysis.Cone ShuktaAnalysis.Cone.Order

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0}


theorem sum_range_tail_sub_telescope {f : ℕ → ℝ} (k N : ℕ) :
    ∑ j ∈ Finset.range N, (if k ≤ j then f j - f (j + 1) else 0) = f k - f (max k N) := by
  have h : ∀ j, (if k ≤ j then f j - f (j + 1) else 0) = f (max k j) - f (max k (j + 1)) := by
    intro j
    split_ifs with hj
    · rw [max_eq_right hj, max_eq_right (by omega)]
    · rw [max_eq_left (by omega), max_eq_left (by omega), sub_self]
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_range_sub' (fun j => f (max k j)) N]
  simp

/-- The overlaps of intervals from two decreasing sequences ending at zero sum to the minimum of the corresponding tail heights. -/
theorem sum_interval_overlap_tails_eq_min {u v : ℕ → ℝ≥0} (hu : Antitone u) (hv : Antitone v) {N : ℕ}
    (hu0 : u N = 0) (hv0 : v N = 0) (k k' : ℕ) :
    ∑ j ∈ Finset.range N, ∑ j' ∈ Finset.range N,
      (if k ≤ j ∧ k' ≤ j' then Order.IntervalOverlap.intervalOverlapLength (u (j + 1)) (u j) (v (j' + 1)) (v j') else 0) =
      min (u k) (v k') := by
  have inner : ∀ j, ((∑ j' ∈ Finset.range N,
      (if k ≤ j ∧ k' ≤ j' then Order.IntervalOverlap.intervalOverlapLength (u (j + 1)) (u j) (v (j' + 1)) (v j') else 0) : ℝ≥0) : ℝ) =
      if k ≤ j then ((min (u j) (v k') : ℝ≥0) : ℝ) - ((min (u (j + 1)) (v k') : ℝ≥0) : ℝ) else 0 := by
    intro j
    rw [NNReal.coe_sum]
    split_ifs with hj
    · have h : ∀ j', (((if k ≤ j ∧ k' ≤ j' then Order.IntervalOverlap.intervalOverlapLength (u (j + 1)) (u j) (v (j' + 1)) (v j')
            else 0 : ℝ≥0)) : ℝ) =
          if k' ≤ j' then ((min (u j) (v j') - u (j + 1) : ℝ≥0) : ℝ) -
            ((min (u j) (v (j' + 1)) - u (j + 1) : ℝ≥0) : ℝ) else 0 := fun j' => by
        by_cases hj' : k' ≤ j' <;> simp [hj, hj', Order.IntervalOverlap.coe_overlap_eq_sub_min_sub (hv (Nat.le_succ j'))]
      rw [Finset.sum_congr rfl fun j' _ => h j', sum_range_tail_sub_telescope, le_zero_iff.1 ((hv (le_max_right k' N)).trans hv0.le)]
      have h1 : (u (j + 1) : ℝ) ≤ u j := NNReal.coe_le_coe.2 (hu (Nat.le_succ j))
      have h2 := (v k').2
      have h3 := (u (j + 1)).2
      simp only [NNReal.coe_sub_def, NNReal.coe_min, NNReal.coe_zero]
      simp only [max_def, min_def]
      split_ifs <;> linarith
    · exact Finset.sum_eq_zero fun j' _ => by simp [hj]
  apply NNReal.coe_injective
  rw [NNReal.coe_sum, Finset.sum_congr rfl fun j _ => inner j, sum_range_tail_sub_telescope, le_zero_iff.1 ((hu (le_max_right k N)).trans hu0.le)]
  simp

/-- Taking a tail in each index of the overlap array gives the minimum of the two corresponding restricted profile heights. -/
theorem profile_overlap_tail_sum_eq_min (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (k k' : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if k ≤ j ∧ k' ≤ j' then digitProfileOverlap p a c j j' μ else 0) =
      min (paddedDigitProfile p a c k μ) (paddedDigitProfile p c a k' μ) :=
  sum_interval_overlap_tails_eq_min (antitone_padded_digit_profile ha μ) (antitone_padded_digit_profile hc μ) (padded_profile_at_depth_succ ha μ) (padded_profile_at_depth_succ hc μ) k k'

/-- The joint tail sum of the profile overlap weights equals the minimum of the two restricted weights at the given digit. -/
theorem profile_overlap_joint_tail_eq_min (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (i : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j ∧ i < j' then digitProfileOverlap p a c j j' μ else 0) = min (ShuktaAnalysis.restrictToDigitInterval p (a i) μ) (ShuktaAnalysis.restrictToDigitInterval p (c i) μ) := by
  simpa [paddedDigitProfile, Nat.add_one_le_iff] using profile_overlap_tail_sum_eq_min (p := p) ha hc (i + 1) (i + 1) μ

/-- The left tail of the overlap array sums to the corresponding digit weight of the first profile. -/
theorem profile_overlap_sum_left_tail (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (i : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j then digitProfileOverlap p a c j j' μ else 0) = ShuktaAnalysis.restrictToDigitInterval p (a i) μ := by
  simpa [paddedDigitProfile, Nat.add_one_le_iff] using (profile_overlap_tail_sum_eq_min (p := p) ha hc (i + 1) 0 μ).trans
    (min_eq_left ((antitone_padded_digit_profile ha μ (Nat.zero_le _)).trans (padded_digit_profile_zero_comm μ).le))

/-- The right tail of the overlap array sums to the corresponding digit weight of the second profile. -/
theorem profile_overlap_sum_right_tail (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (i : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j' then digitProfileOverlap p a c j j' μ else 0) = ShuktaAnalysis.restrictToDigitInterval p (c i) μ := by
  simpa [paddedDigitProfile, Nat.add_one_le_iff] using (profile_overlap_tail_sum_eq_min (p := p) ha hc 0 (i + 1) μ).trans
    (min_eq_right ((antitone_padded_digit_profile hc μ (Nat.zero_le _)).trans (padded_digit_profile_zero_comm μ).ge))




theorem digit_weight_pairing_nonneg (γ γ' : ℝ → ℝ≥0) : 0 ≤ digitWeightPairing p γ γ' :=
  integral_nonneg fun μ => by positivity
theorem restrict_digit_eq_of_zero_outside {γ : ℝ → ℝ≥0} (h : ∀ μ ∉ openDigitInterval p, γ μ = 0) : restrictToDigitInterval p γ = γ :=
  Set.indicator_eq_self.2 fun μ hμ => by_contra fun h' => hμ (h μ h')

theorem digit_weight_restrict_of_bounded {f : ℝ → ℝ≥0} (hf : Measurable f) (B : ℝ≥0) (hB : ∀ μ, f μ ≤ B) :
    IsSupportedDigitWeight p (ShuktaAnalysis.restrictToDigitInterval p f) := Cone.is_small_bias_restrict_of_bounded hf ⟨B, hB⟩

theorem digit_weight_restrict_profile (ha : IsBoundedDecreasingDigitProfile n a) (i : ℕ) : IsSupportedDigitWeight p (ShuktaAnalysis.restrictToDigitInterval p (a i)) := is_small_bias_of_profile_slice ha i

theorem digit_weight_restrict_profile_sub (hb : IsBoundedDecreasingDigitProfile n b) (he : IsBoundedDecreasingDigitProfile n e) (i : ℕ) :
    IsSupportedDigitWeight p (ShuktaAnalysis.restrictToDigitInterval p (b i - e i)) := by
  obtain ⟨B, hB⟩ := hb.2.1
  exact digit_weight_restrict_of_bounded ((hb.1 i).sub (he.1 i)) B fun μ => tsub_le_self.trans (hB i μ)

theorem restrict_digit_interval_add (f g : ℝ → ℝ≥0) : ShuktaAnalysis.restrictToDigitInterval p (f + g) = ShuktaAnalysis.restrictToDigitInterval p f + ShuktaAnalysis.restrictToDigitInterval p g :=
  Set.indicator_add _ f g
theorem restrict_digit_add_tsub_of_le {f g : ℝ → ℝ≥0} (h : ∀ μ ∈ openDigitInterval p, g μ ≤ f μ) :
    ShuktaAnalysis.restrictToDigitInterval p f = ShuktaAnalysis.restrictToDigitInterval p g + ShuktaAnalysis.restrictToDigitInterval p (f - g) := by
  rw [← restrict_digit_interval_add]
  exact Set.indicator_congr fun μ hμ => (add_tsub_cancel_of_le (h μ hμ)).symm
theorem supported_digit_weight_pairing_add_right {δ γ γ' : ℝ → ℝ≥0} (hδ : IsSupportedDigitWeight p δ) (hγ : IsSupportedDigitWeight p γ) (hγ' : IsSupportedDigitWeight p γ') :
    digitWeightPairing p δ (γ + γ') = digitWeightPairing p δ γ + digitWeightPairing p δ γ' :=
  digit_weight_pairing_add_right hγ.1 hγ'.1 hδ.1

/-- Pairing a step profile with another profile sums the weight pairings over digits below the step cutoff. -/
theorem profile_pairing_step_left_eq_sum {γ : ℝ → ℝ≥0} (hγ : IsSupportedDigitWeight p γ) (k : ℕ) (f : ℕ → ℝ → ℝ≥0) :
    limitTowerPairing p n (buildLocalModel k γ) f = ∑ i ∈ Finset.range n, if i < k then digitWeightPairing p γ (restrictToDigitInterval p (f i)) else 0 := by
  simp only [limitTowerPairing, buildLocalModel]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [restrict_digit_eq_of_zero_outside hγ.2]
  · simp [restrictToDigitInterval, digitWeightPairing]

theorem digit_weight_pairing_add_left {δ γ γ' : ℝ → ℝ≥0} (hδ : IsSupportedDigitWeight p δ) (hγ : IsSupportedDigitWeight p γ) (hγ' : IsSupportedDigitWeight p γ') :
    digitWeightPairing p (γ + γ') δ = digitWeightPairing p γ δ + digitWeightPairing p γ' δ := by
  rw [FlatWindowPairing.digit_weight_pairing_comm, supported_digit_weight_pairing_add_right hδ hγ hγ', FlatWindowPairing.digit_weight_pairing_comm, FlatWindowPairing.digit_weight_pairing_comm δ]

/-- Crossed pairings of two ordered profile pairs sum to at most their parallel pairings. -/
theorem profile_pairing_cross_le_parallel {x y : ℕ → ℝ → ℝ≥0} (hx : IsBoundedDecreasingDigitProfile n x) (hy : IsBoundedDecreasingDigitProfile n y) (hb : IsBoundedDecreasingDigitProfile n b)
    (he : IsBoundedDecreasingDigitProfile n e) (hyx : ∀ i, ∀ μ ∈ openDigitInterval p, y i μ ≤ x i μ) (hSecondProfileDominated : ∀ i, ∀ μ ∈ openDigitInterval p, e i μ ≤ b i μ) :
    limitTowerPairing p n x e + limitTowerPairing p n y b ≤ limitTowerPairing p n x b + limitTowerPairing p n y e := by
  unfold limitTowerPairing
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [restrict_digit_add_tsub_of_le (hSecondProfileDominated i), supported_digit_weight_pairing_add_right (digit_weight_restrict_profile hx i) (digit_weight_restrict_profile he i) (digit_weight_restrict_profile_sub hb he i),
    supported_digit_weight_pairing_add_right (digit_weight_restrict_profile hy i) (digit_weight_restrict_profile he i) (digit_weight_restrict_profile_sub hb he i), restrict_digit_add_tsub_of_le (hyx i),
    digit_weight_pairing_add_left (digit_weight_restrict_profile_sub hb he i) (digit_weight_restrict_profile hy i) (digit_weight_restrict_profile_sub hx hy i)]
  linarith [digit_weight_pairing_nonneg (p := p) (restrictToDigitInterval p (x i - y i)) (restrictToDigitInterval p (b i - e i))]

/-- For ordered profiles, the crossed valuation sum equals the valuation against the lower profile plus a digitwise overlap correction. -/
theorem profile_pairing_swap_eq_add_overlap (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hb : IsBoundedDecreasingDigitProfile n b) (he : IsBoundedDecreasingDigitProfile n e)
    (hca : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ) (hSecondProfileDominated : ∀ i, ∀ μ ∈ openDigitInterval p, e i μ ≤ b i μ) :
    limitTowerPairing p n a e + limitTowerPairing p n c b =
      limitTowerPairing p n (a + c) e + ∑ m ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (a m ⊓ c m)) (ShuktaAnalysis.restrictToDigitInterval p (b m - e m)) := by
  unfold limitTowerPairing
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show restrictToDigitInterval p (a i ⊓ c i) = restrictToDigitInterval p (c i) from Set.indicator_congr fun μ hμ => inf_eq_right.2 (hca i μ hμ),
    Pi.add_apply, restrict_digit_interval_add, digit_weight_pairing_add_left (digit_weight_restrict_profile he i) (digit_weight_restrict_profile ha i) (digit_weight_restrict_profile hc i),
    restrict_digit_add_tsub_of_le (hSecondProfileDominated i), supported_digit_weight_pairing_add_right (digit_weight_restrict_profile hc i) (digit_weight_restrict_profile he i) (digit_weight_restrict_profile_sub hb he i)]
  ring

theorem digit_weight_ite_zero {γ : ℝ → ℝ≥0} (hγ : IsSupportedDigitWeight p γ) (P : Prop) [Decidable P] :
    IsSupportedDigitWeight p (fun μ => if P then γ μ else 0) := by
  split_ifs
  exacts [hγ, IsSupportedDigitWeight.inducedConstruction]

theorem digit_weight_pairing_ite_zero_right (δ γ : ℝ → ℝ≥0) (P : Prop) [Decidable P] :
    digitWeightPairing p (fun μ => if P then γ μ else 0) δ = if P then digitWeightPairing p γ δ else 0 := by
  split_ifs
  exacts [rfl, by simp [digitWeightPairing]]

theorem sum_sum_digit_weight_pairing_right {δ : ℝ → ℝ≥0} (hδ : IsSupportedDigitWeight p δ) (s t : Finset ℕ) (g : ℕ → ℕ → ℝ → ℝ≥0)
    (hg : ∀ j j', IsSupportedDigitWeight p (g j j')) :
    ∑ j ∈ s, ∑ j' ∈ t, digitWeightPairing p (g j j') δ = digitWeightPairing p (fun μ => ∑ j ∈ s, ∑ j' ∈ t, g j j' μ) δ := by
  simp only [FlatWindowPairing.digit_weight_pairing_comm _ δ]
  rw [← Finset.sum_product' (f := fun j j' => digitWeightPairing p δ (g j j')),
    ← FlatWindowPairing.digit_weight_pairing_finset_sum_right hδ (fun x _ => hg x.1 x.2)]
  congr 1
  funext μ
  rw [Finset.sum_apply, ← Finset.sum_product' (f := fun j j' => g j j' μ)]

/-- The left, right, and joint overlap tails evaluate the sum of valuations of the longer and shorter step profiles. -/
theorem overlap_valuation_eq_of_tail_formulas (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hb : IsBoundedDecreasingDigitProfile n b) (he : IsBoundedDecreasingDigitProfile n e)
    (hSecondProfileDominated : ∀ i, ∀ μ ∈ openDigitInterval p, e i μ ≤ b i μ)
    (hI1 : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j then digitProfileOverlap p a c j j' μ else 0) = ShuktaAnalysis.restrictToDigitInterval p (a i) μ)
    (hI2 : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j' then digitProfileOverlap p a c j j' μ else 0) = ShuktaAnalysis.restrictToDigitInterval p (c i) μ)
    (hJointTailEstimate : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j ∧ i < j' then digitProfileOverlap p a c j j' μ else 0) = min (ShuktaAnalysis.restrictToDigitInterval p (a i) μ) (ShuktaAnalysis.restrictToDigitInterval p (c i) μ)) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (limitTowerPairing p n (buildLocalModel (max j j') (digitProfileOverlap p a c j j')) e + limitTowerPairing p n (buildLocalModel (min j j') (digitProfileOverlap p a c j j')) b) =
      limitTowerPairing p n (a + c) e + ∑ m ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (a m ⊓ c m)) (ShuktaAnalysis.restrictToDigitInterval p (b m - e m)) := by
  have hγ : ∀ j j', IsSupportedDigitWeight p (digitProfileOverlap p a c j j') := is_small_bias_profile_overlap ha hc
  have key : ∀ j j', limitTowerPairing p n (buildLocalModel (max j j') (digitProfileOverlap p a c j j')) e +
      limitTowerPairing p n (buildLocalModel (min j j') (digitProfileOverlap p a c j j')) b =
      ∑ i ∈ Finset.range n, (digitWeightPairing p (fun μ => if i < j then digitProfileOverlap p a c j j' μ else 0) (restrictToDigitInterval p (e i)) +
        digitWeightPairing p (fun μ => if i < j' then digitProfileOverlap p a c j j' μ else 0) (restrictToDigitInterval p (e i)) +
        digitWeightPairing p (fun μ => if i < j ∧ i < j' then digitProfileOverlap p a c j j' μ else 0) (restrictToDigitInterval p (b i - e i))) := by
    intro j j'
    rw [profile_pairing_step_left_eq_sum (hγ j j'), profile_pairing_step_left_eq_sum (hγ j j'), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [digit_weight_pairing_ite_zero_right, digit_weight_pairing_ite_zero_right, digit_weight_pairing_ite_zero_right, restrict_digit_add_tsub_of_le (hSecondProfileDominated i),
      supported_digit_weight_pairing_add_right (hγ j j') (digit_weight_restrict_profile he i) (digit_weight_restrict_profile_sub hb he i)]
    simp only [lt_max_iff, lt_min_iff]
    by_cases h1 : i < j <;> by_cases h2 : i < j' <;> (simp [h1, h2]; try ring)
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => key j j', Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
  unfold limitTowerPairing
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_add_distrib]
  rw [sum_sum_digit_weight_pairing_right (digit_weight_restrict_profile he i) _ _ _ fun j j' => digit_weight_ite_zero (hγ j j') (i < j),
    sum_sum_digit_weight_pairing_right (digit_weight_restrict_profile he i) _ _ _ fun j j' => digit_weight_ite_zero (hγ j j') (i < j'),
    sum_sum_digit_weight_pairing_right (digit_weight_restrict_profile_sub hb he i) _ _ _ fun j j' => digit_weight_ite_zero (hγ j j') (i < j ∧ i < j'),
    funext (hI1 i), funext (hI2 i), Pi.add_apply, restrict_digit_interval_add,
    digit_weight_pairing_add_left (digit_weight_restrict_profile he i) (digit_weight_restrict_profile ha i) (digit_weight_restrict_profile hc i)]
  congr 2
  funext μ
  rw [hJointTailEstimate i μ]
  simp only [restrict_digit_interval_apply, Pi.inf_apply]
  split_ifs <;> simp


end ShuktaAnalysis.DigitProfilePairing
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.DigitProfileExtraction
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ n)}

theorem scaled_step_set_weight_apply (U : Set ℝ) (t : ℝ≥0) (j i : ℕ) (μ : ℝ) :
    (t • buildLocalModel j (restrictedIdentityWeight U)) i μ = if i < j then t * restrictedIdentityWeight U μ else 0 := by
  unfold buildLocalModel
  by_cases h : i < j <;> simp [h]

theorem measurable_scaled_step_set_weight {U : Set ℝ} (hU : MeasurableSet U) (t : ℝ≥0) (j i : ℕ) :
    Measurable ((t • buildLocalModel j (restrictedIdentityWeight U)) i) := by
  rw [funext (scaled_step_set_weight_apply U t j i)]
  split_ifs
  exacts [(measurable_real_toNNReal.indicator hU).const_mul t, measurable_const]
theorem bounded_decreasing_profile_sub_const {a f : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hf : ∀ i, Measurable (f i))
    (hUniformFamilyEstimate : ∀ i μ, a (i + 1) μ - f (i + 1) μ ≤ a i μ - f i μ) : IsBoundedDecreasingDigitProfile n (a - f) := by
  obtain ⟨hm, ⟨B, hB⟩, -, hz⟩ := ha
  refine ⟨fun i => (hm i).sub (hf i), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩, hUniformFamilyEstimate, fun i hi => ?_⟩
  funext μ
  simp [hz i hi]

/-- A digit gap permits removal of scaled adjacent steps, with bounded decreasing remainders and quantitative control of their order. -/
theorem extract_step_from_profile_pair {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ} (hm : m < n)
    {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c)
    (hac : ∀ i, ∀ μ ∈ openDigitInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {ω : ℝ≥0}
    (hω : ∀ μ ∈ U, a m μ - c m μ = ω * μ.toNNReal) :
    IsBoundedDecreasingDigitProfile n (a - min ω 1 • buildLocalModel (m + 1) (restrictedIdentityWeight U)) ∧ IsBoundedDecreasingDigitProfile n (c - min ω 1 • buildLocalModel m (restrictedIdentityWeight U)) ∧
      (∀ i, ∀ μ ∈ openDigitInterval p, (c - min ω 1 • buildLocalModel m (restrictedIdentityWeight U)) i μ ≤ (a - min ω 1 • buildLocalModel (m + 1) (restrictedIdentityWeight U)) i μ) ∧
      min ω 1 • buildLocalModel (m + 1) (restrictedIdentityWeight U) + (a - min ω 1 • buildLocalModel (m + 1) (restrictedIdentityWeight U)) = a ∧
      min ω 1 • buildLocalModel m (restrictedIdentityWeight U) + (c - min ω 1 • buildLocalModel m (restrictedIdentityWeight U)) = c := by
  set θ := min ω 1
  have hanti : ∀ μ {i j : ℕ}, i ≤ j → a j μ ≤ a i μ := fun μ i j h =>
    antitone_nat_of_succ_le (f := fun k => a k μ) (fun k => ha.2.2.1 k μ) h
  have hw : ∀ μ, μ ∉ U → restrictedIdentityWeight U μ = 0 := fun μ hμ => Set.indicator_of_notMem hμ _
  have hClippedCoefficientLe : θ ≤ ω := min_le_left _ _
  have key : ∀ μ ∈ U, c m μ + θ * restrictedIdentityWeight U μ ≤ a m μ := by
    intro μ hμ
    have hca := (hac m μ (hUI hμ)).1
    have h1 : θ * restrictedIdentityWeight U μ ≤ a m μ - c m μ := by
      rw [hω μ hμ, restrictedIdentityWeight, Set.indicator_of_mem hμ]
      exact mul_le_mul_of_nonneg_right hClippedCoefficientLe zero_le
    calc c m μ + θ * restrictedIdentityWeight U μ ≤ c m μ + (a m μ - c m μ) := add_le_add le_rfl h1
      _ = a m μ := add_tsub_cancel_of_le hca
  have h4 : ∀ i, ∀ μ ∈ U, i ≤ m → θ * restrictedIdentityWeight U μ ≤ a i μ := fun i μ hμ hi =>
    (le_add_self.trans (key μ hμ)).trans (hanti μ hi)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine bounded_decreasing_profile_sub_const ha (fun i => measurable_scaled_step_set_weight hU _ _ i) fun i μ => ?_
    rw [scaled_step_set_weight_apply, scaled_step_set_weight_apply]
    by_cases hμ : μ ∈ U
    · split_ifs with h1 h2 h2
      · exact tsub_le_tsub_right (ha.2.2.1 i μ) _
      · omega
      · obtain rfl : i = m := by omega
        simpa using le_tsub_of_add_le_right ((add_le_add (hac i μ (hUI hμ)).2 le_rfl).trans (key μ hμ))
      · simpa using ha.2.2.1 i μ
    · simpa [hw μ hμ] using ha.2.2.1 i μ
  · refine bounded_decreasing_profile_sub_const hc (fun i => measurable_scaled_step_set_weight hU _ _ i) fun i μ => ?_
    rw [scaled_step_set_weight_apply, scaled_step_set_weight_apply]
    by_cases hμ : μ ∈ U
    · split_ifs with h1 h2 h2
      · exact tsub_le_tsub_right (hc.2.2.1 i μ) _
      · omega
      · obtain rfl : m = i + 1 := by omega
        simpa using le_tsub_of_add_le_right ((key μ hμ).trans (hac i μ (hUI hμ)).2)
      · simpa using hc.2.2.1 i μ
    · simpa [hw μ hμ] using hc.2.2.1 i μ
  · intro i μ hμI
    simp only [Pi.sub_apply]
    rw [scaled_step_set_weight_apply, scaled_step_set_weight_apply]
    by_cases hμ : μ ∈ U
    · split_ifs with h1 h2 h2
      · exact tsub_le_tsub_right (hac i μ hμI).1 _
      · omega
      · obtain rfl : i = m := by omega
        simpa using le_tsub_of_add_le_right (key μ hμ)
      · simpa using (hac i μ hμI).1
    · simpa [hw μ hμ] using (hac i μ hμI).1
  · funext i μ
    simp only [Pi.add_apply, Pi.sub_apply]
    refine add_tsub_cancel_of_le ?_
    rw [scaled_step_set_weight_apply]
    split_ifs with hi
    · by_cases hμ : μ ∈ U
      · exact h4 i μ hμ (by omega)
      · simp [hw μ hμ]
    · exact zero_le
  · funext i μ
    simp only [Pi.add_apply, Pi.sub_apply]
    refine add_tsub_cancel_of_le ?_
    rw [scaled_step_set_weight_apply]
    split_ifs with hi
    · by_cases hμ : μ ∈ U
      · exact (h4 (i + 1) μ hμ hi).trans (hac i μ (hUI hμ)).2
      · simp [hw μ hμ]
    · exact zero_le

theorem digit_interval_is_measurable : MeasurableSet (openDigitInterval p) := measurable_set_digit_interval

theorem digit_weight_pairing_symm (f g : ℝ → ℝ≥0) : digitWeightPairing p f g = digitWeightPairing p g f :=
  FlatWindowPairing.digit_weight_pairing_comm f g

theorem is_digit_weight_restrict_bounded {f : ℝ → ℝ≥0} (hf : Measurable f) (hb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) :
    IsDigitWeight p (restrictToDigitInterval p f) := (is_small_bias_restrict_of_bounded hf hb).1

theorem is_digit_weight_of_measurable_subset {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) : IsDigitWeight p (restrictedIdentityWeight U) := by
  obtain ⟨hm, hb⟩ := FractionalStepPairings.set_weight_measurable_and_le_prime hU hUI
  exact ⟨hm, ⟨p, by rintro _ ⟨μ, -, rfl⟩; exact hb μ⟩⟩

theorem is_digit_weight_finset_sum_of_forall {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ≥0} (hf : ∀ i, IsDigitWeight p (f i)) :
    IsDigitWeight p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact IsDigitWeight.const (p := p) 0
  | insert j s hj ih => rw [Finset.sum_insert hj]; exact (hf j).add ih

theorem digit_weight_pairing_sum_of_weights {ι : Type} {δ : ℝ → ℝ≥0} (hδ : IsDigitWeight p δ) (s : Finset ι) {f : ι → ℝ → ℝ≥0}
    (hf : ∀ i, IsDigitWeight p (f i)) : digitWeightPairing p δ (∑ i ∈ s, f i) = ∑ i ∈ s, digitWeightPairing p δ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [digitWeightPairing]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, digit_weight_pairing_add_right (hf j) (is_digit_weight_finset_sum_of_forall s hf) hδ, ih]

theorem bounded_decreasing_scaled_set_step {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {j : ℕ} (hj : j ≤ n)
    {t : ℝ≥0} (ht : t ≤ 1) : IsBoundedDecreasingDigitProfile n (t • buildLocalModel j (restrictedIdentityWeight U)) := by
  refine FractionalStepPairings.bounded_decreasing_of_antitone_coeffs hU hUI (fun i => if i < j then t else 0) (fun i => ?_) (fun i => ?_) (fun i => ?_)
    (fun i hi => ?_)
  · rw [Pi.smul_apply]
    unfold buildLocalModel
    split_ifs <;> simp
  · split_ifs <;> simp [ht]
  · split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · rw [if_neg (by omega)]

/-- Pairing against a fractional cutoff profile gives a sum of digit pairings below the cutoff plus its weighted terminal pairing. -/
theorem profile_pairing_fractional_cutoff_eq {U : Set ℝ} (hUI : U ⊆ openDigitInterval p) {m : ℕ} (hm : m < n) (f : ℕ → ℝ → ℝ≥0) (x₁ : ℝ≥0)
    {g : ℕ → ℝ → ℝ≥0} (hg : ∀ i, g i = (if i < m then 1 else if i = m then x₁ else 0 : ℝ≥0) • restrictedIdentityWeight U) :
    limitTowerPairing p n f g = ∑ i ∈ Finset.range m, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (f i)) (restrictedIdentityWeight U) + x₁ * digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (f m)) (restrictedIdentityWeight U) := by
  unfold limitTowerPairing
  have hsplit : ∀ i ∈ Finset.range n, digitWeightPairing p (restrictToDigitInterval p (f i)) (restrictToDigitInterval p (g i)) =
      (if i < m then digitWeightPairing p (restrictToDigitInterval p (f i)) (restrictedIdentityWeight U) else 0) +
        (if i = m then x₁ * digitWeightPairing p (restrictToDigitInterval p (f i)) (restrictedIdentityWeight U) else 0) := by
    intro i _
    rw [hg i, FractionalStepPairings.restrict_digit_interval_smul, FractionalStepPairings.restrict_set_digit_weight_of_subset hUI, ProjectiveProfileDecomposition.digit_weight_pairing_smul_right]
    rcases lt_trichotomy i m with h | rfl | h
    · simp [h, h.ne]
    · simp
    · simp [not_lt.2 h.le, h.ne']
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range n) m,
    if_pos (Finset.mem_range.2 hm), ← Finset.sum_filter]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Peeling a scalar multiple of the set weight off a restricted function contributes the same scalar times the set-weight self-pairing. -/
theorem pairing_restrict_of_set_weight_add {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {f f' : ℝ → ℝ≥0}
    (hf' : Measurable f') (hb : ∃ B : ℝ≥0, ∀ μ, f' μ ≤ B) (t : ℝ≥0) (h : f = t • restrictedIdentityWeight U + f') :
    digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p f) (restrictedIdentityWeight U) = digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p f') (restrictedIdentityWeight U) + t * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := by
  have hc : restrictToDigitInterval p f = t • restrictedIdentityWeight U + restrictToDigitInterval p f' := by
    rw [h]
    funext μ
    by_cases hμ : μ ∈ openDigitInterval p
    · simp [restrictToDigitInterval, Set.indicator_of_mem hμ]
    · have hμU : μ ∉ U := fun h' => hμ (hUI h')
      simp [restrictToDigitInterval, Set.indicator_of_notMem hμ, restrictedIdentityWeight, hμU]
  have hγ := is_digit_weight_of_measurable_subset hU hUI
  have hγ' : IsDigitWeight p (t • restrictedIdentityWeight U) := ⟨hγ.1.const_smul t, by
    obtain ⟨B, hB⟩ := hγ.2
    refine ⟨t * B, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB ⟨μ, hμ, rfl⟩) zero_le⟩
  rw [hc, digit_weight_pairing_symm, digit_weight_pairing_add_right hγ' (is_digit_weight_restrict_bounded hf' hb) hγ, ProjectiveProfileDecomposition.digit_weight_pairing_smul_right, digit_weight_pairing_symm (restrictedIdentityWeight U) (restrictToDigitInterval p f')]
  ring

theorem assemble_prime_power_fixed_by_input {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) {E : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform E) :
    IsFixedOverVariable E (assemblePrimePowerDigitFiltration S n a E) := by
  have h := (assemble_prime_power_eq_reduction S ha le_rfl hE).1
  have hr : reducedSubspaceHom p n ∘ E = E := by
    funext ω
    simp [reducedSubspaceHom]
  rwa [hr] at h

theorem projective_assembly_replication_and_fix {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (v : OnePoint (ZMod p)) : IsNonpositiveOnFixedPoints (projectiveDigitPair S n a c E₁ E₂ v) ∧ IsFixedOverVariable (commonRefinement E₁ E₂) (projectiveDigitPair S n a c E₁ E₂ v) := by
  have hl := (projective_pair_uniform_and_equivalent (p := p) hE v).1
  refine ⟨PairedFiltrationComparison.pair_box_nonpositive_on_fixed (prime_power_digit_replication_family S ha) (prime_power_digit_replication_family S hc) hl,
    EntropyProjection.stabilizer_fixed_box ((assemble_prime_power_fixed_by_input S ha hl.joint_uniform_fst).mono ?_) ((assemble_prime_power_fixed_by_input S hc hl.snd).mono ?_)⟩ <;>
  · intro ω ω' h
    simp only [commonRefinement, Prod.mk.injEq] at h
    cases v <;> simp [projectiveLinearDigit, projectiveComplementDigit, h.1, h.2]
theorem projective_assembly_scale_both {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (t : ℝ≥0)
    (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (v : OnePoint (ZMod p)) :
    projectiveDigitPair S n (t • a) (t • c) E₁ E₂ v = t • projectiveDigitPair S n a c E₁ E₂ v := by
  obtain ⟨hL, -, -⟩ := projective_pair_uniform_and_equivalent (p := p) hE v
  unfold projectiveDigitPair indexedStep
  rw [assemble_prime_power_smul S ha t hL.joint_uniform_fst, assemble_prime_power_smul S hc t hL.snd, MetricCone.smul_box_distrib]

end ShuktaAnalysis.DigitProfileExtraction
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.DigitProfileExtraction
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space PolynomialFiltrations ShuktaAnalysis.Cone

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {N : Finset (OnePoint (ZMod p))}

/-- Pairing the two Fourier profiles against a set weight conserves the sum of the input pairings. -/
theorem fourier_profiles_pairing_add_eq_sum (hW : HasExplicitDigitIntervalCriteria) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p)
    {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v))
    (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v)) (hac : ∀ v i, ∀ μ ∈ openDigitInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) (i : ℕ) :
    digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (upperFourierDigitProfile N a c i)) (restrictedIdentityWeight U) + digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (lowerFourierDigitProfile N a c i)) (restrictedIdentityWeight U) =
      ∑ v ∈ N, (digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (a v i)) (restrictedIdentityWeight U) + digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (c v i)) (restrictedIdentityWeight U)) := by
  have hγ := is_digit_weight_of_measurable_subset hU hUI
  have H : ∀ {b : ℕ → ℝ → ℝ≥0}, IsBoundedDecreasingDigitProfile n b → IsDigitWeight p (restrictToDigitInterval p (b i)) :=
    fun h => (DigitProfilePairing.digit_weight_restrict_profile h i).1
  simp only [digit_weight_pairing_symm _ (restrictedIdentityWeight U)]
  rw [← digit_weight_pairing_add_right (H (upper_fourier_profile_bounded_decreasing hW ha hc hac (N := N))) (H (lower_fourier_profile_bounded_decreasing hW ha hc hac (N := N))) hγ,
    ← Finset.sum_congr rfl fun v _ => digit_weight_pairing_add_right (H (ha v)) (H (hc v)) hγ, ← digit_weight_pairing_sum_of_weights hγ _ fun v => (H (ha v)).add (H (hc v))]
  congr 1
  ext μ
  by_cases hμ : μ ∈ openDigitInterval p <;> simp [restrictToDigitInterval, hμ, fourier_profiles_add_eq_input_mass ha hc hac i μ]

theorem set_weight_pairing_congr_on_pos {U : Set ℝ} {f f' : ℝ → ℝ≥0} (h : ∀ μ ∈ U, 0 < μ → f μ = f' μ) :
    digitWeightPairing p f (restrictedIdentityWeight U) = digitWeightPairing p f' (restrictedIdentityWeight U) := by
  unfold digitWeightPairing restrictedIdentityWeight
  congr 1
  ext μ
  by_cases hμ : μ ∈ U
  · rcases lt_or_ge 0 μ with hp | hp <;> simp [hμ, h μ hμ, hp, Real.toNNReal_of_nonpos]
  · simp [hμ]
theorem digit_pairing_add_scaled_set_weight {U : Set ℝ} (hU : MeasurableSet U) {f : ℝ → ℝ≥0} (hf : IsDigitWeight p f) (t : ℝ≥0) :
    digitWeightPairing p (f + t • restrictedIdentityWeight U) (restrictedIdentityWeight U) = digitWeightPairing p f (restrictedIdentityWeight U) + t * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := by
  have hγ : IsDigitWeight p (restrictedIdentityWeight U) := IsDigitWeight.identityHom.nonneg_memLp_indicator hU
  rw [digit_weight_pairing_symm, digit_weight_pairing_add_right hf (hγ.smul t) hγ, digit_weight_pairing_symm _ f]
  simp only [digitWeightPairing, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, ← integral_const_mul, mul_left_comm]

theorem is_digit_weight_sum_and_pairing_eq {U : Set ℝ} (hU : MeasurableSet U) {ι : Type} {f : ι → ℝ → ℝ≥0}
    (hf : ∀ v, IsDigitWeight p (f v)) (s : Finset ι) :
    IsDigitWeight p (∑ v ∈ s, f v) ∧ digitWeightPairing p (∑ v ∈ s, f v) (restrictedIdentityWeight U) = ∑ v ∈ s, digitWeightPairing p (f v) (restrictedIdentityWeight U) := by
  classical
  have hγ : IsDigitWeight p (restrictedIdentityWeight U) := IsDigitWeight.identityHom.nonneg_memLp_indicator hU
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by rw [Finset.sum_empty]; exact IsDigitWeight.const (p := p) 0, ?_⟩
    simp [digitWeightPairing]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    refine ⟨(hf j).add ih.1, ?_⟩
    rw [digit_weight_pairing_symm, digit_weight_pairing_add_right (hf j) ih.1 hγ, digit_weight_pairing_symm, digit_weight_pairing_symm (restrictedIdentityWeight U), ih.2]

/-- A positive diagonal score expresses the pairing difference of the Fourier profiles through the sum of the clipped normalized input gaps. -/
theorem fourier_gap_pairing_eq_clipped_sum {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ openDigitInterval p) {m : ℕ}
    {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, IsBoundedDecreasingDigitProfile n (a v))
    (hc : ∀ v, IsBoundedDecreasingDigitProfile n (c v)) (hac : ∀ v i, ∀ μ ∈ openDigitInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (ω : OnePoint (ZMod p) → ℝ≥0) (hω : ∀ v ∈ N, ∀ μ ∈ U, a v m μ - c v m μ = ω v * μ.toNNReal)
    (hg : ∀ μ ∈ U, 0 < scaledDiagonalScore N (a - c) m μ) :
    digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (upperFourierDigitProfile N a c m)) (restrictedIdentityWeight U) + ∑ v ∈ N, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (a v m)) (restrictedIdentityWeight U) +
            2 * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) =
      digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (lowerFourierDigitProfile N a c m)) (restrictedIdentityWeight U) + ∑ v ∈ N, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (c v m)) (restrictedIdentityWeight U) +
        2 * (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := by
  classical
  set Θ : ℝ≥0 := ∑ v ∈ N, min (ω v) 1 with hΘ
  set Ω : ℝ≥0 := ∑ v ∈ N, ω v with hSampleInhabitation
  have hDigitIntervalMeasurable : MeasurableSet (openDigitInterval p) := digit_interval_is_measurable
  have hcp : ∀ v, IsDigitWeight p (restrictToDigitInterval p (c v m)) := fun v => by
    obtain ⟨hm', ⟨B, hB⟩, -, -⟩ := hc v
    exact IsDigitWeight.nonneg_memLp_indicator ⟨hm' m, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB m μ⟩⟩ hDigitIntervalMeasurable
  by_cases h0 : ∃ μ ∈ U, 0 < μ
  swap
  · push_neg at h0
    have hz : restrictedIdentityWeight U = 0 := funext fun μ => by
      by_cases hμ : μ ∈ U
      · simp [restrictedIdentityWeight, Set.indicator_of_mem hμ, Real.toNNReal_of_nonpos (h0 μ hμ)]
      · simp [restrictedIdentityWeight, hμ]
    simp [hz, digitWeightPairing]
  obtain ⟨μ₀, hScoreWitnessMemSet, hμ₀⟩ := h0
  have hVectorSupportBound : ∀ μ ∈ U, 0 < μ → ∀ v ∈ N, a v m μ = c v m μ + ω v * μ.toNNReal := by
    intro μ hμ _ v statusFlagWeight
    have h := tsub_add_cancel_of_le (hac v m μ (hUI hμ)).1
    rw [hω v statusFlagWeight μ hμ] at h
    rw [← h, add_comm]
  have profile_gap_bounds : ∀ μ ∈ U, 0 < μ →
      ((scaledDiagonalScore N (a - c) m μ : ℝ≥0) : ℝ) = μ * (2 * (Θ : ℝ) - Ω - 2) ∧ 0 < 2 * (Θ : ℝ) - Ω - 2 := by
    intro μ hμ hpos
    have hX : (∑ v ∈ N, (2 * min (((a - c) v m μ : ℝ≥0) : ℝ) μ - ((a - c) v m μ : ℝ≥0))) - 2 * μ =
        μ * (2 * (Θ : ℝ) - Ω - 2) := by
      have statusFlagWeight : ∀ v ∈ N, (2 * min (((a - c) v m μ : ℝ≥0) : ℝ) μ - ((a - c) v m μ : ℝ≥0)) =
          2 * (((min (ω v) 1 : ℝ≥0) : ℝ) * μ) - (ω v : ℝ) * μ := by
        intro v statusFlagWeight
        have e : (((a - c) v m μ : ℝ≥0) : ℝ) = (ω v : ℝ) * μ := by
          simp only [Pi.sub_apply]
          rw [hω v statusFlagWeight μ hμ, NNReal.coe_mul, Real.coe_toNNReal _ hpos.le]
        rw [e, NNReal.coe_min, NNReal.coe_one, min_mul_of_nonneg _ _ hpos.le, one_mul]
      rw [Finset.sum_congr rfl statusFlagWeight, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul,
        hΘ, hSampleInhabitation, NNReal.coe_sum, NNReal.coe_sum]
      ring
    have hg' := hg μ hμ
    unfold scaledDiagonalScore at hg' ⊢
    rw [hX] at hg' ⊢
    have hPositiveProductOrScale : 0 < μ * (2 * (Θ : ℝ) - Ω - 2) := Real.toNNReal_pos.1 hg'
    exact ⟨Real.coe_toNNReal _ hPositiveProductOrScale.le, pos_of_mul_pos_right hPositiveProductOrScale hpos.le⟩
  have hpos := (profile_gap_bounds μ₀ hScoreWitnessMemSet hμ₀).2
  have hClippedWeightSumLe : Θ ≤ Ω := Finset.sum_le_sum fun v _ => min_le_left _ _
  have hClippedWeightSumRealLe : (Θ : ℝ) ≤ Ω := by exact_mod_cast hClippedWeightSumLe
  have hClippedMassAtLeastOne : 1 ≤ Θ := by
    have : (1 : ℝ) ≤ Θ := by linarith [(Ω : ℝ≥0).2]
    exact_mod_cast this
  have hClippedWeightLeTotalAddOne : Θ ≤ Ω + 1 := hClippedWeightSumLe.trans le_self_add
  have hS : ∀ μ ∈ U, 0 < μ → ((∑ v ∈ N, (a v m μ + c v m μ) : ℝ≥0) : ℝ) =
      2 * ((∑ v ∈ N, c v m μ : ℝ≥0) : ℝ) + Ω * μ := by
    intro μ hμ hp
    rw [Finset.sum_congr rfl fun v statusFlagWeight => by rw [hVectorSupportBound μ hμ hp v statusFlagWeight]]
    push_cast
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Real.coe_toNNReal _ hp.le, hSampleInhabitation,
      NNReal.coe_sum]
    ring
  have hFactorSupportOrRestriction : ∀ μ ∈ U, 0 < μ → restrictToDigitInterval p (upperFourierDigitProfile N a c m) μ =
      (∑ v ∈ N, restrictToDigitInterval p (c v m)) μ + ((Θ - 1) • restrictedIdentityWeight U) μ := by
    intro μ hμ hp
    have hSetPointMemDigitInterval := hUI hμ
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [restrictToDigitInterval, upperFourierDigitProfile, Set.indicator_of_mem hSetPointMemDigitInterval, restrictedIdentityWeight, Set.indicator_of_mem hμ]
    apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_add, hS μ hμ hp, (profile_gap_bounds μ hμ hp).1, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_sub hClippedMassAtLeastOne, Real.coe_toNNReal _ hp.le, NNReal.coe_sum]
    push_cast
    ring
  have hCe : ∀ μ ∈ U, 0 < μ → restrictToDigitInterval p (lowerFourierDigitProfile N a c m) μ =
      (∑ v ∈ N, restrictToDigitInterval p (c v m)) μ + ((Ω + 1 - Θ) • restrictedIdentityWeight U) μ := by
    intro μ hμ hp
    have hSetPointMemDigitInterval := hUI hμ
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [restrictToDigitInterval, lowerFourierDigitProfile, Set.indicator_of_mem hSetPointMemDigitInterval, restrictedIdentityWeight, Set.indicator_of_mem hμ]
    have hBaseFixedBySmul : scaledDiagonalScore N (a - c) m μ ≤ ∑ v ∈ N, (a v m μ + c v m μ) := by
      rw [← NNReal.coe_le_coe, hS μ hμ hp, (profile_gap_bounds μ hμ hp).1]
      have : (0 : ℝ) ≤ ((∑ v ∈ N, c v m μ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
      nlinarith
    apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_sub hBaseFixedBySmul, hS μ hμ hp, (profile_gap_bounds μ hμ hp).1, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_sub hClippedWeightLeTotalAddOne, Real.coe_toNNReal _ hp.le, NNReal.coe_sum]
    push_cast
    ring
  have hae : ∀ v ∈ N, digitWeightPairing p (restrictToDigitInterval p (a v m)) (restrictedIdentityWeight U) = digitWeightPairing p (restrictToDigitInterval p (c v m)) (restrictedIdentityWeight U) + ω v * digitWeightPairing p (restrictedIdentityWeight U) (restrictedIdentityWeight U) := by
    intro v statusFlagWeight
    rw [← digit_pairing_add_scaled_set_weight hU (hcp v) (ω v)]
    refine set_weight_pairing_congr_on_pos fun μ hμ hp => ?_
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [restrictToDigitInterval, Set.indicator_of_mem (hUI hμ), restrictedIdentityWeight, Set.indicator_of_mem hμ]
    exact hVectorSupportBound μ hμ hp v statusFlagWeight
  have hsum := is_digit_weight_sum_and_pairing_eq (U := U) hU hcp N
  rw [set_weight_pairing_congr_on_pos (f' := (∑ v ∈ N, restrictToDigitInterval p (c v m)) + (Θ - 1) • restrictedIdentityWeight U) hFactorSupportOrRestriction,
    set_weight_pairing_congr_on_pos (f' := (∑ v ∈ N, restrictToDigitInterval p (c v m)) + (Ω + 1 - Θ) • restrictedIdentityWeight U) hCe, digit_pairing_add_scaled_set_weight hU hsum.1, digit_pairing_add_scaled_set_weight hU hsum.1, hsum.2,
    Finset.sum_congr rfl hae, Finset.sum_add_distrib, ← Finset.sum_mul, NNReal.coe_sub hClippedMassAtLeastOne,
    NNReal.coe_sub hClippedWeightLeTotalAddOne, NNReal.coe_add, hΘ, hSampleInhabitation, NNReal.coe_sum, NNReal.coe_sum]
  push_cast
  ring

end ShuktaAnalysis.DigitProfileExtraction
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense]

/-- Averages the slope pairing of a scaled filtration over its orbit under a finite subgroup. -/
def orbitSlopeAverage (G : Subgroup DigitRenamingGroup) [Fintype G] (s : OnePoint (ZMod p)) (t : ℝ≥0) (w : FrobeniusFamilyFiltration p W.M) (z : W.M.F) : ℝ :=
  𝔼 g : G, CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p s) (t • ((g : DigitRenamingGroup) • z)) w

/-- Averages slope pairings after adding the scaled subgroup translates of the digit support complement to a fixed input. -/
def supportComplementSlopeAverage (I₀ : Finset RichIndex) (G : Subgroup DigitRenamingGroup) [Fintype G] (s : OnePoint (ZMod p)) (t : ℝ≥0) (w : FrobeniusFamilyFiltration p W.M)
    (θ : ℝ≥0) (u : W.M.F) : ℝ :=
  𝔼 g : G, CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p s) (t • (u ⊞₂ θ • ((g : DigitRenamingGroup) • digitSupportComplement W I₀))) w

variable {I₀ : Finset RichIndex} {G : Subgroup DigitRenamingGroup} [Fintype G] {s : OnePoint (ZMod p)} {t : ℝ≥0} {w : FrobeniusFamilyFiltration p W.M}

theorem geodesic_concave_orbit_slope_average : IsGeodesicConcave (orbitSlopeAverage G s t w) := by
  intro x y τ hτ
  unfold orbitSlopeAverage
  rw [Finset.mul_expect, Finset.mul_expect, ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun g _ => ?_
  rw [CompleteCAT0Space.smul_geodesic_interpolate (g : DigitRenamingGroup) x y hτ, MetricCone.smul_geodesic_interpolate t _ _ hτ]
  exact CompletedFamilyFiltration.slope_pairing_has_pairing_properties w _ _ _ τ hτ

theorem orbit_slope_average_smul_of_mem {g : DigitRenamingGroup} (hg : g ∈ G) (z : W.M.F) : orbitSlopeAverage G s t w (g • z) = orbitSlopeAverage G s t w z := by
  unfold orbitSlopeAverage
  simp_rw [smul_smul]
  refine Fintype.expect_equiv (Equiv.mulRight ⟨g, hg⟩) _ _ fun h => ?_
  simp only [Equiv.coe_mulRight, Subgroup.coe_mul]

/-- The difference of two orbit slope averages is bounded by the input distance times the scale and the kernel norm. -/
theorem orbit_slope_average_sub_le_dist (z z' : W.M.F) :
    orbitSlopeAverage G s t w z - orbitSlopeAverage G s t w z' ≤ t * radialNorm w * dist z z' := by
  unfold orbitSlopeAverage
  rw [← Finset.expect_sub_distrib]
  refine (Finset.expect_le_expect fun g _ => ?_).trans (Finset.expect_const Finset.univ_nonempty _).le
  have h := CompletedFamilyFiltration.slope_pairing_sub_le_dist_mul_norm w (primePointEmbedding (K := PrimeFieldClosure p) p s) (t • ((g : DigitRenamingGroup) • z)) (t • ((g : DigitRenamingGroup) • z'))
  rw [MetricCone.dist_scale_cone_points, _root_.dist_smul] at h
  linarith

theorem orbit_slope_average_le_at_lift (z : W.M.F) : orbitSlopeAverage G s t w z ≤ orbitSlopeAverage G s t w (Lift.projectSubgroupFixedPoints G z) := by
  haveI : Nonempty W.M.F := ⟨0⟩
  haveI : IsIsometricSMul G W.M.F := ⟨fun g => isometry_smul W.M.F (g : DigitRenamingGroup)⟩
  have hlip : LipschitzWith (t * (radialNorm w).toNNReal) (orbitSlopeAverage G s t w) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have h1 := orbit_slope_average_sub_le_dist (G := G) (s := s) (t := t) (w := w) a b
    have h2 := orbit_slope_average_sub_le_dist (G := G) (s := s) (t := t) (w := w) b a
    rw [dist_comm b a] at h2
    rw [Real.dist_eq, abs_sub_le_iff]
    push_cast
    rw [Real.coe_toNNReal _ (MetricCone.radial_norm_nonneg w)]
    exact ⟨h1, h2⟩
  have hK : IsNonemptyClosedGeodesicConvex {y : W.M.F | orbitSlopeAverage G s t w z ≤ orbitSlopeAverage G s t w y} := by
    refine ⟨isClosed_le continuous_const hlip.continuous, fun x hx y hy τ hτ => ?_,
      ⟨z, show orbitSlopeAverage G s t w z ≤ orbitSlopeAverage G s t w z from le_rfl⟩⟩
    have hc := geodesic_concave_orbit_slope_average (G := G) (s := s) (t := t) (w := w) x y τ hτ
    have ha := mul_le_mul_of_nonneg_left (Set.mem_setOf_eq ▸ hx) (sub_nonneg.2 hτ.2)
    have hb := mul_le_mul_of_nonneg_left (Set.mem_setOf_eq ▸ hy) hτ.1
    show orbitSlopeAverage G s t w z ≤ _
    nlinarith
  have h0 : ∀ i ∈ (Finset.univ : Finset G), (0 : ℝ) ≤ 1 / Fintype.card G := fun _ _ => by positivity
  have h1 : ∑ _i ∈ (Finset.univ : Finset G), (1 / Fintype.card G : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hm := CompleteCAT0Space.weighted_barycenter_mem Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g : G => g • z) h0 h1 hK
    fun g _ => by
      show orbitSlopeAverage G s t w z ≤ orbitSlopeAverage G s t w ((g : DigitRenamingGroup) • z)
      rw [orbit_slope_average_smul_of_mem g.2]
  rw [CompleteCAT0Space.barycenter_orbit_eq_proj_fixedPoints] at hm
  have hfix : MulAction.fixedPoints G W.M.F = {y | ∀ g ∈ G, g • y = y} := by
    ext y
    simp [MulAction.mem_fixedPoints, Subgroup.smul_def]
  rw [hfix] at hm
  exact hm

/-- The difference of two shifted support slope averages is bounded by the input distance times the scale and the kernel norm. -/
theorem support_slope_average_sub_le_dist (θ : ℝ≥0) (u u' : W.M.F) :
    supportComplementSlopeAverage I₀ G s t w θ u - supportComplementSlopeAverage I₀ G s t w θ u' ≤ t * radialNorm w * dist u u' := by
  unfold supportComplementSlopeAverage
  rw [← Finset.expect_sub_distrib]
  calc _ ≤ 𝔼 _g : G, (t * radialNorm w * dist u u' : ℝ) := Finset.expect_le_expect fun g _ => by
        set a := θ • ((g : DigitRenamingGroup) • digitSupportComplement W I₀)
        have h := CompletedFamilyFiltration.slope_pairing_sub_le_dist_mul_norm w (primePointEmbedding (K := PrimeFieldClosure p) p s) (t • (u ⊞₂ a)) (t • (u' ⊞₂ a))
        rw [MetricCone.dist_scale_cone_points] at h
        have h2 := MetricCone.dist_box_le_sum_dist u a u' a
        rw [dist_self, add_zero] at h2
        calc _ ≤ (t : ℝ) * dist (u ⊞₂ a) (u' ⊞₂ a) * radialNorm w := h
          _ ≤ (t : ℝ) * dist u u' * radialNorm w :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 t.2) (MetricCone.radial_norm_nonneg w)
          _ = _ := by ring
    _ = _ := Finset.expect_const Finset.univ_nonempty _

/-- When the group and filtration fix the digit support input, averaging support shifts agrees with the orbit average of the translated filtration. -/
theorem support_slope_average_eq_orbit_average (hG : ∀ g ∈ G, renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) {u : W.M.F} (hu : IsFixedOverVariable (restrictDigitCoordinates I₀) u) (θ : ℝ≥0) :
    supportComplementSlopeAverage I₀ G s t w θ u = orbitSlopeAverage G s t w (u ⊞₂ θ • digitSupportComplement W I₀) :=
  Finset.expect_congr rfl fun g _ => by rw [box_support_complement_action_eq (hG g g.2) hu θ]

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
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space ShuktaAnalysis.Cone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (exteriorLabel : FiltrationMatrixInput D)

/-- A uniformly bounded weight has restricted self-pairing at most the squared bound times the logarithm of the prime. -/
theorem restrict_weight_self_pairing_le_sq_log {B : ℝ} (hB : 0 ≤ B) {f : ℝ → ℝ≥0} (hf : ∀ μ, (f μ : ℝ) ≤ B) :
    digitWeightPairing p (restrictToDigitInterval p f) (restrictToDigitInterval p f) ≤ B ^ 2 * Real.log p := by
  haveI := ShuktaAnalysis.ProjectiveNodeScores.is_finite_measure_log_digit_measure (p := p)
  have hle : ∀ μ, ((restrictToDigitInterval p f μ : ℝ≥0) : ℝ) ≤ B := fun μ =>
    (NNReal.coe_le_coe.2 (Set.indicator_le_self _ f μ)).trans (hf μ)
  unfold digitWeightPairing
  calc ∫ μ, ((restrictToDigitInterval p f μ : ℝ) * (restrictToDigitInterval p f μ : ℝ)) ∂logDigitMeasure p ≤ ∫ _μ, B ^ 2 ∂logDigitMeasure p := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
          (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
        rw [sq]
        exact mul_le_mul (hle μ) (hle μ) (NNReal.coe_nonneg _) hB
    _ = B ^ 2 * Real.log p := by
        rw [integral_const, smul_eq_mul, ShuktaAnalysis.ProjectiveNodeScores.log_digit_measure_real_univ, mul_comm]

/-- The self-pairing of a uniformly bounded profile is bounded by the depth times the squared profile bound and the logarithm of the prime. -/
theorem profile_self_pairing_le_depth_sq_log {n : ℕ} {B : ℝ} (hB : 0 ≤ B) {a : ℕ → ℝ → ℝ≥0} (ha : ∀ i μ, (a i μ : ℝ) ≤ B) :
    limitTowerPairing p n a a ≤ n * (B ^ 2 * Real.log p) := by
  unfold limitTowerPairing
  calc ∑ i ∈ Finset.range n, digitWeightPairing p (restrictToDigitInterval p (a i)) (restrictToDigitInterval p (a i))
      ≤ ∑ _i ∈ Finset.range n, B ^ 2 * Real.log p :=
        Finset.sum_le_sum fun i _ => restrict_weight_self_pairing_le_sq_log hB (ha i)
    _ = n * (B ^ 2 * Real.log p) := by simp

/-- A uniform pointwise profile bound of four times the scale gives an assembly norm-square bound of sixteen times the squared scale and logarithmic digit mass. -/
theorem assembly_norm_sq_le_profile_sup_bound {n : ℕ} {M : ℝ} (hM : 0 ≤ M) {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a)
    (ha4 : ∀ i μ, (a i μ : ℝ) ≤ 4 * M) {L : DigitSampleSpace → ZMod (p ^ n)} (hL : IsLocallyUniform L) :
    radialNorm (assemblePrimePowerDigitFiltration exteriorLabel n a L) ^ 2 ≤ 16 * M ^ 2 * (n * Real.log p) := by
  rw [← cone_pairing_self, pairing_assemble_prime_power exteriorLabel ha ha hL]
  calc limitTowerPairing p n a a ≤ n * ((4 * M) ^ 2 * Real.log p) := profile_self_pairing_le_depth_sq_log (by linarith) ha4
    _ = 16 * M ^ 2 * (n * Real.log p) := by ring

theorem assembled_digit_filtration_fixed {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) {L : DigitSampleSpace → ZMod (p ^ n)} (hL : IsLocallyUniform L) :
    IsFixedOverVariable L (assemblePrimePowerDigitFiltration exteriorLabel n a L) := by
  refine IsFixedOverVariable.mono (assemble_prime_power_eq_reduction exteriorLabel ha le_rfl hL).1 ?_
  intro ω ω' hω
  simp only [Function.comp_apply, hω]

/-- Two assemblies with jointly uniform inputs and bounded profiles have box norm at most six times the square of the common scale bound. -/
theorem box_assemblies_norm_le_six_mul_sq (hw : HasExplicitDigitIntervalCriteria) {n : ℕ} {M : ℝ} (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M)
    {a c : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (hc : IsBoundedDecreasingDigitProfile n c) (ha4 : ∀ i μ, (a i μ : ℝ) ≤ 4 * M)
    (hProfileCoeffUpperBound : ∀ i μ, (c i μ : ℝ) ≤ 4 * M) {L L' : DigitSampleSpace → ZMod (p ^ n)} (hL : IsLocallyUniform (commonRefinement L L')) :
    radialNorm (assemblePrimePowerDigitFiltration exteriorLabel n a L ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n c L') ≤ 6 * M ^ 2 := by
  obtain ⟨hL₁, hL₂, hI⟩ := locally_uniform_pair_iff.1 hL
  have hNormNonzeroOrSign : 0 ≤ M := by linarith
  have h0 : conePairing (assemblePrimePowerDigitFiltration exteriorLabel n a L) (assemblePrimePowerDigitFiltration exteriorLabel n c L') = 0 :=
    pairing_eq_zero_of_indep hI ((prime_power_digit_replication_family exteriorLabel ha).replication_bound L hL₁) (assembled_digit_filtration_fixed exteriorLabel ha hL₁) (assembled_digit_filtration_fixed exteriorLabel hc hL₂)
  have hx := assembly_norm_sq_le_profile_sup_bound exteriorLabel hNormNonzeroOrSign ha ha4 hL₁
  have hy := assembly_norm_sq_le_profile_sup_bound exteriorLabel hNormNonzeroOrSign hc hProfileCoeffUpperBound hL₂
  have hb : 16 * M ^ 2 * (n * Real.log p) ≤ 16 * M ^ 2 * M := by gcongr
  have h3 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have h2 : radialNorm (assemblePrimePowerDigitFiltration exteriorLabel n a L ⊞₂ assemblePrimePowerDigitFiltration exteriorLabel n c L') ^ 2 ≤ (6 * M ^ 2) ^ 2 := by
    rw [radial_norm_sq_box, h0]
    nlinarith
  exact (pow_le_pow_iff_left₀ (radial_norm_nonneg _) (by positivity) two_ne_zero).1 h2

end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.PrimeDigitShears
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- Packs a least significant prime-field digit and a higher residue into a residue of one greater prime-power depth. -/
def prependPrimeDigit (n : ℕ) (t : ZMod p) (r : ZMod (p ^ n)) : ZMod (p ^ (n + 1)) :=
  (t.val : ZMod (p ^ (n + 1))) + up p n r

theorem first_digit_prepend (t : ZMod p) (r : ZMod (p ^ n)) : zmodBaseDigit p 0 (prependPrimeDigit n t r) = t := by
  unfold prependPrimeDigit
  rw [(drop_digit_and_low_digit_add_shift n _ r).2]
  unfold zmodBaseDigit
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((ZMod.val_lt t).trans_le (Nat.le_self_pow n.succ_ne_zero p)), pow_zero, Nat.div_one, ZMod.natCast_zmod_val]

theorem drop_first_digit_prepend (t : ZMod p) (r : ZMod (p ^ n)) : dropLowestDigit p n (prependPrimeDigit n t r) = r := by
  unfold prependPrimeDigit
  rw [(drop_digit_and_low_digit_add_shift n _ r).1]
  unfold dropLowestDigit
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((ZMod.val_lt t).trans_le (Nat.le_self_pow n.succ_ne_zero p)), Nat.div_eq_of_lt (ZMod.val_lt t), Nat.cast_zero, zero_add]

theorem mul_prime_eq_up_reduced (y : ZMod (p ^ (n + 1))) : (p : ZMod (p ^ (n + 1))) * y = up p n (reducedSubspaceHom p n y) :=
  (shift_digit_truncation_eq_mul_base n y).symm

theorem first_digit_of_unit_ne_zero (β : (ZMod (p ^ (n + 1)))ˣ) : zmodBaseDigit p 0 (β : ZMod (p ^ (n + 1))) ≠ 0 :=
  (is_unit_iff_lowest_digit_ne_zero _).1 β.isUnit

theorem eq_of_reduced_eq_and_top_digit_eq {y y' : ZMod (p ^ (n + 1))} (h : reducedSubspaceHom p n y = reducedSubspaceHom p n y') (h' : zmodBaseDigit p n y = zmodBaseDigit p n y') :
    y = y' := by
  have (y : ZMod (p ^ (n + 1))) : y.val = (reducedSubspaceHom p n y).val + p ^ n * (zmodBaseDigit p n y).val := by
    have : y.val / p ^ n < p := Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact ZMod.val_lt y)
    unfold reducedSubspaceHom zmodBaseDigit
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt this, Nat.mod_add_div]
  exact ZMod.val_injective _ (by rw [this y, this y', h, h'])

variable {E₁ E₂ : DigitSampleSpace → ZMod (p ^ (n + 1))}

/-- Moving the top digit of the second component to its first position preserves joint uniformity with the first component. -/
theorem joint_uniform_move_top_digit_to_front (hE : IsLocallyUniform (commonRefinement E₁ E₂)) :
    IsLocallyUniform (commonRefinement E₁ fun ω => prependPrimeDigit n (zmodBaseDigit p n (E₂ ω)) (reducedSubspaceHom p n (E₂ ω))) := by
  refine hE.uniform_of_same_fibers fun ω ω' => ?_
  simp only [commonRefinement, Prod.mk.injEq]
  exact and_congr_right fun _ => ⟨fun h => by rw [h], fun h => eq_of_reduced_eq_and_top_digit_eq (by simpa [drop_first_digit_prepend] using congrArg (dropLowestDigit p n) h)
    (by simpa [first_digit_prepend] using congrArg (zmodBaseDigit p 0) h)⟩

/-- Splitting the second component of a uniform prime-power pair into its residue and top digit preserves joint uniformity. -/
theorem joint_uniform_split_top_digit (hE : IsLocallyUniform (commonRefinement E₁ E₂)) : IsLocallyUniform (commonRefinement (commonRefinement E₁ (reducedSubspaceHom p n ∘ E₂)) (zmodBaseDigit p n ∘ E₂)) := by
  have hb : Function.Bijective fun x : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) =>
      ((x.1, reducedSubspaceHom p n x.2), zmodBaseDigit p n x.2) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, ?_⟩
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1.1 (eq_of_reduced_eq_and_top_digit_eq h.1.2 h.2)
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  exact DigitProbabilityLemmas.locally_uniform_comp_equiv hE (Equiv.ofBijective _ hb)

/-- A unit shear using the repacked second input preserves joint uniformity with both the top digit and lower residue of that input. -/
theorem joint_uniform_sheared_digit_split (hE : IsLocallyUniform (commonRefinement E₁ E₂)) (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    IsLocallyUniform (commonRefinement (commonRefinement (fun ω => (β : ZMod (p ^ (n + 1))) * E₁ ω +
      (κ : ZMod (p ^ (n + 1))) * prependPrimeDigit n (zmodBaseDigit p n (E₂ ω)) (reducedSubspaceHom p n (E₂ ω))) (zmodBaseDigit p n ∘ E₂)) (reducedSubspaceHom p n ∘ E₂)) := by
  have hb : Function.Bijective fun x : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) =>
      (((β : ZMod (p ^ (n + 1))) * x.1 + (κ : ZMod (p ^ (n + 1))) * prependPrimeDigit n (zmodBaseDigit p n x.2) (reducedSubspaceHom p n x.2),
        zmodBaseDigit p n x.2), reducedSubspaceHom p n x.2) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, ?_⟩
    · simp only [Prod.mk.injEq] at h
      have h2 : x.2 = y.2 := eq_of_reduced_eq_and_top_digit_eq h.2 h.1.2
      rw [h2, add_left_inj] at h
      exact Prod.ext ((Units.mul_right_inj β).1 h.1.1) h2
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  exact DigitProbabilityLemmas.locally_uniform_comp_equiv hE (Equiv.ofBijective _ hb)

theorem prime_shear_factors_through_reduction (β κ : ZMod (p ^ (n + 1))) :
    IsDeterminedBy (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) (commonRefinement E₁ (reducedSubspaceHom p n ∘ E₂)) := by
  have hk (y : ZMod (p ^ (n + 1))) : (p : ZMod (p ^ (n + 1))) * κ * y = κ * up p n (reducedSubspaceHom p n y) := by
    rw [← mul_prime_eq_up_reduced]
    ring
  intro ω ω' h
  simp only [commonRefinement, Prod.mk.injEq, Function.comp_apply] at h
  simp only [hk, h.1, h.2]

end ShuktaAnalysis.PrimeDigitShears
end
end
end
section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.PrimeDigitShears
open Shukta Shukta.DigitFiltrations MetricCone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] (D : SingleDigitFiltrationSystem W) {n : ℕ}


/-- Equal-weight special-fiber boxes are unchanged by shearing one coordinate of a uniform pair by a nonzero multiple of the other. -/
theorem special_fiber_equal_weights_shear_box {e f : DigitSampleSpace → ZMod p} (he : IsLocallyUniform (commonRefinement e f)) {κ : ZMod p} (hκ : κ ≠ 0) {β : ℝ → ℝ≥0}
    (hβ : IsDigitWeight p β) :
    D.specialFiberSingleDigitFiltration β e ⊞₂ D.specialFiberSingleDigitFiltration β f = D.specialFiberSingleDigitFiltration β (fun ω => e ω + κ * f ω) ⊞₂ D.specialFiberSingleDigitFiltration β f ∧
      D.specialFiberSingleDigitFiltration β e ⊞₂ D.specialFiberSingleDigitFiltration β (fun ω => e ω + κ * f ω) = D.specialFiberSingleDigitFiltration β e ⊞₂ D.specialFiberSingleDigitFiltration β f := open OnePoint in by
  obtain ⟨B, -, F⟩ := Cone.TwoCoordinateDigitModels.exists_digit_model_of_uniform_pair D he
  have L s := F β _ hβ (projective_vector_ne_zero s) (by
    intro i hi
    rw [Finset.mem_range]
    by_contra! h
    apply Finsupp.mem_support_iff.mp hi
    induction s using OnePoint.rec <;>
      simp [projectiveDigitVector, Shukta.DigitFiltrations.e, show 0 ≠ i by omega, show 1 ≠ i by omega])
  have P {s t : OnePoint (ZMod p)} (h : s ≠ t) := (ProjectiveDigit.plane_pair_eq_box_of_ne B hβ h).1
  have a := P $ coe_ne_infty (0 : ZMod p)
  simpa [ProjectiveDigit.windowLogLinearForm, ↓L, projectiveDigitVector, Shukta.DigitFiltrations.e, Fin.sum_univ_two] using
    And.intro (a.symm.trans $ P $ coe_ne_infty κ) ((P $ coe_injective.ne hκ.symm).symm.trans a)

section Sums

variable {K : Set W.M.F} {u v : ℕ → DigitSampleSpace → ZMod p} (hK : IsFlatSubcone K) (hm : ∀ i < n, ∀ γ, IsDigitWeight p γ → D.specialFiberSingleDigitFiltration γ (u i) ∈ K)
  (hm' : ∀ i < n, ∀ γ, IsDigitWeight p γ → D.specialFiberSingleDigitFiltration γ (v i) ∈ K) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, IsDigitWeight p (β i)) (hβ' : ∀ i, IsDigitWeight p (β' i))

omit [W.IsDense] in
include hK hm hβ in
theorem special_fiber_digit_box_mem_flat : (finsetBoxFold (Finset.range n) fun i => D.specialFiberSingleDigitFiltration (β i) (u i)) ∈ K :=
  hK.finset_box_fold_mem_cone fun i hi => hm i (Finset.mem_range.1 hi) _ $ hβ i

include hK hm hβ hβ' in
theorem joinVal_add_distrib (hu : ∀ i < n, IsLocallyUniform (u i)) :
    (finsetBoxFold (Finset.range n) fun i => D.specialFiberSingleDigitFiltration (β i + β' i) (u i)) =
      (finsetBoxFold (Finset.range n) fun i => D.specialFiberSingleDigitFiltration (β i) (u i)) ⊞₂ finsetBoxFold (Finset.range n) fun i => D.specialFiberSingleDigitFiltration (β' i) (u i) := open Finset in by
  rw [← hK.finset_box_fold_pointwise_box (fun i hi => hm i (mem_range.1 hi) _ $ hβ i)
    (fun i hi => hm i (mem_range.1 hi) _ $ hβ' i)]
  exact finset_box_fold_congr_on fun i hi => D.add (hβ i) (hβ' i) $ hu i $ mem_range.1 hi

omit [W.IsDense] in
include hK hm hm' hβ hβ' in
/-- Within a flat subcone, the box sum of digitwise boxes equals the box of the two separate digit sums. -/
theorem box_sum_digitwise_box_eq_box_sums :
    (finsetBoxFold (Finset.range n) fun i => D.specialFiberSingleDigitFiltration (β i) (u i) ⊞₂ D.specialFiberSingleDigitFiltration (β' i) (v i)) =
      (finsetBoxFold (Finset.range n) fun i => D.specialFiberSingleDigitFiltration (β i) (u i)) ⊞₂ finsetBoxFold (Finset.range n) fun i => D.specialFiberSingleDigitFiltration (β' i) (v i) :=
  open Finset in hK.finset_box_fold_pointwise_box (fun i hi => hm i (mem_range.1 hi) _ $ hβ i)
    fun i hi => hm' i (mem_range.1 hi) _ $ hβ' i

omit [W.IsDense] in
include hK hm hm' hβ hβ' in
/-- The pairing of two finite digit box sums in a common flat subcone is the double sum of the individual pairings. -/
theorem pairing_digit_boxes_eq_double_sum :
    conePairing (finsetBoxFold (Finset.range n) fun i => D.specialFiberSingleDigitFiltration (β i) (u i)) (finsetBoxFold (Finset.range n) fun j => D.specialFiberSingleDigitFiltration (β' j) (v j)) =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, conePairing (D.specialFiberSingleDigitFiltration (β' j) (v j)) (D.specialFiberSingleDigitFiltration (β i) (u i)) := open Finset in by
  rw [hK.pairing_finset_box_fold (special_fiber_digit_box_mem_flat D hK hm hβ) (fun j hj => hm' j (mem_range.1 hj) _ $ hβ' j)]
  refine sum_congr rfl fun j hj => ?_
  rw [cone_pairing_comm, hK.pairing_finset_box_fold (hm' j (mem_range.1 hj) _ $ hβ' j)
    (fun i hi => hm i (mem_range.1 hi) _ $ hβ i)]

include hK hm hβ hβ' in
/-- For pairwise independent digits in a flat subcone, two boxes built from the same digit family pair by integrating only the corresponding weight products. -/
theorem pairing_digit_boxes_eq_integral_sum (hu : ∀ i < n, IsLocallyUniform (u i)) (hind : ∀ i < n, ∀ j < n, i ≠ j → Indep (u i) (u j)) :
    conePairing (finsetBoxFold (Finset.range n) fun i => D.specialFiberSingleDigitFiltration (β i) (u i)) (finsetBoxFold (Finset.range n) fun j => D.specialFiberSingleDigitFiltration (β' j) (u j)) =
      ∑ i ∈ Finset.range n, ∫ μ, (β i μ * β' i μ : ℝ) ∂D.m := open Finset in by
  rw [pairing_digit_boxes_eq_double_sum D hK hm hm hβ hβ']
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  have hjj := hu j hj'
  rw [sum_eq_single_of_mem j hj, cone_pairing_comm, D.cone_pairing_eq_joint_moment (hβ j) (hβ' j) hjj]
  intro i hi h
  replace hi := mem_range.1 hi
  have r := D.is_equivariant_replication_family (hβ' j)
  exact pairing_eq_zero_of_indep (hind j hj' i hi h.symm) (r.replication_bound _ hjj)
    (r.eqv.idempotent_fixes_image hjj) $ (D.eqv _ (hβ i)).idempotent_fixes_image $ hu i hi

include hK hm hm' hβ hβ' in
/-- Digit box sums in a common flat subcone pair to zero when every digit in one input family is independent of every digit in the other. -/
theorem pairing_digit_boxes_eq_zero_of_indep (hu : ∀ i < n, IsLocallyUniform (u i)) (statusFlagWeight : ∀ i < n, IsLocallyUniform (v i))
    (hind : ∀ i < n, ∀ j < n, Indep (v j) (u i)) :
    conePairing (finsetBoxFold (Finset.range n) fun i => D.specialFiberSingleDigitFiltration (β i) (u i)) (finsetBoxFold (Finset.range n) fun j => D.specialFiberSingleDigitFiltration (β' j) (v j)) =
      0 := open Finset in by
  rw [pairing_digit_boxes_eq_double_sum D hK hm hm' hβ hβ']
  refine sum_eq_zero fun j hj => sum_eq_zero fun i hi => ?_
  replace hj := mem_range.1 hj
  replace hi := mem_range.1 hi
  have r := D.is_equivariant_replication_family (hβ' j)
  have l := statusFlagWeight j hj
  exact pairing_eq_zero_of_indep (hind i hi j hj) (r.replication_bound _ l)
    (r.eqv.idempotent_fixes_image l) $ (D.eqv _ (hβ i)).idempotent_fixes_image $ hu i hi

end Sums

/-- The squared distance under a nontrivial coordinate shear is twice the sum of the integrated squared positive weight gaps. -/
theorem digit_shear_box_dist_sq {E₁ V : DigitSampleSpace → ZMod (p ^ n)} (hE : IsLocallyUniform (commonRefinement E₁ V)) {b k : ZMod p} (hb : b ≠ 0)
    (hk : k ≠ 0) {α γ : ℕ → ℝ → ℝ≥0} (hα : ∀ i, IsDigitWeight p (α i)) (hγ : ∀ i, IsDigitWeight p (γ i)) :
    dist (finsetBoxFold (Finset.range n) (fun i => D.specialFiberSingleDigitFiltration (α i) (zmodBaseDigit p i ∘ E₁)) ⊞₂
          finsetBoxFold (Finset.range n) fun i => D.specialFiberSingleDigitFiltration (γ i) (zmodBaseDigit p i ∘ V))
        (finsetBoxFold (Finset.range n) (fun i => D.specialFiberSingleDigitFiltration (α i) fun ω => b * zmodBaseDigit p i (E₁ ω) + k * zmodBaseDigit p i (V ω)) ⊞₂
          finsetBoxFold (Finset.range n) fun i => D.specialFiberSingleDigitFiltration (γ i) (zmodBaseDigit p i ∘ V)) ^ 2 =
      ∑ i ∈ Finset.range n, 2 * ∫ μ, ((α i μ - γ i μ : ℝ≥0) : ℝ) ^ 2 ∂D.m := open Finset in by
  let c := b⁻¹ * k
  have hc := mul_ne_zero (inv_ne_zero hb) hk
  let X := ℕ → DigitSampleSpace → ZMod p
  let x : X := fun i => zmodBaseDigit p i ∘ E₁
  let y : X := fun i => zmodBaseDigit p i ∘ V
  let z : X := fun i t => x i t + c * y i t
  let A (u v : X) (a : Fin 2 × Fin n) := ![u,v] a.1 a.2
  let U (u v : X) := IsLocallyUniform fun t a => A u v a t
  have ⟨u,v,w⟩ : U x y ∧ U z y ∧ U x z := by
    refine ⟨?_, ?_, ?_⟩ <;> apply hE.uniform_joint_digit_frame.uniform_of_same_fibers <;>
      intro s t <;> simp [funext_iff, Prod.forall, Fin.forall_fin_two, A, z, x, y]
    all_goals intro h; simp [h, c, mul_right_inj' hc]
  have frame {a d : X} (h : U a d) :=
    let S := (D.flat (E := A a d) h).choose_spec
    let m r i (hi : i < n) g := S.2.1 g (r, ⟨i, hi⟩)
    let l r i (hi : i < n) := IsLocallyUniform.trivialObject (E := A a d) h (r, ⟨i, hi⟩)
    let pair := @CoordinateShears.uniform_pair_of_uniform_frame _ _ _ _ _ _ (A a d) h
    let ind r i (hi : i < n) j (hj : j < n) (ne : i ≠ j) :=
      (@pair (r, ⟨i,hi⟩) (r, ⟨j,hj⟩) (by simp [ne])).indep_generated_of_disjoint_supports
    let both i (hi : i < n) j (hj : j < n) :=
      @pair (0, ⟨i,hi⟩) (1, ⟨j,hj⟩) (by simp)
    And.intro S.1 $ And.intro (m 0) $ And.intro (m 1) $ And.intro (l 0) $ And.intro (l 1) $
      And.intro (ind 0) $ And.intro (ind 1) both
  dsimp [A] at frame
  obtain ⟨H,m,o,l,t,i,j,q⟩ := frame u
  obtain ⟨J,r,s,f,_,a,_,d⟩ := frame v
  obtain ⟨I,g,h,_,_,_,_,e⟩ := frame w
  let F (u : X) (w : ℕ → ℝ → ℝ≥0) := finsetBoxFold (range n) fun i => D.specialFiberSingleDigitFiltration (w i) (u i)
  let P := α ⊓ γ
  let Q := α - γ
  have M i := (hα i).min (hγ i).1
  have R i := (hα i).subtractProfiles (hγ i).1
  have S i := (hγ i).subtractProfiles (hα i).1
  have xm := special_fiber_digit_box_mem_flat D H m M
  have xd := special_fiber_digit_box_mem_flat D H m R
  have ym := special_fiber_digit_box_mem_flat D H o M
  have yd := special_fiber_digit_box_mem_flat D H o R
  have yr := special_fiber_digit_box_mem_flat D H o S
  have yg := special_fiber_digit_box_mem_flat D H o hγ
  have zm := special_fiber_digit_box_mem_flat D J r M
  have zd := special_fiber_digit_box_mem_flat D J r R
  have ym' := special_fiber_digit_box_mem_flat D J s M
  have yr' := special_fiber_digit_box_mem_flat D J s S
  have yg' := special_fiber_digit_box_mem_flat D J s hγ
  have sx := joinVal_add_distrib D H m R M l
  have sz := joinVal_add_distrib D J r R M f
  have sy := joinVal_add_distrib D H o M S t
  have ex i : α i - γ i + (α i ⊓ γ i) = α i := funext fun _ => tsub_add_min
  have ey i : α i ⊓ γ i + (γ i - α i) = γ i := by
    rw [add_comm, inf_comm]
    exact funext fun _ => tsub_add_min
  simp only [ex] at sx sz
  simp only [ey] at sy
  have G : F x P ⊞₂ F y γ = F z P ⊞₂ F y γ := by
    unfold F
    erw [sy, ← H.box_assoc_on_compatible_points xm ym yr, ← J.box_assoc_on_compatible_points zm ym' yr',
      ← box_sum_digitwise_box_eq_box_sums D H m o M M, ← box_sum_digitwise_box_eq_box_sums D J r s M M]
    congr 1
    exact finset_box_fold_congr_on fun i hi =>
      (special_fiber_equal_weights_shear_box D (q i (mem_range.1 hi) i (mem_range.1 hi)) hc (M i)).1
  have T : F x Q ⊞₂ F z Q = F x Q ⊞₂ F y Q := by
    unfold F
    erw [← box_sum_digitwise_box_eq_box_sums D I g h R R, ← box_sum_digitwise_box_eq_box_sums D H m o R R]
    exact finset_box_fold_congr_on fun i hi =>
      (special_fiber_equal_weights_shear_box D (q i (mem_range.1 hi) i (mem_range.1 hi)) hc (R i)).2
  have shift := model_dist_eq_of_pairing_add (F x P ⊞₂ F y γ) (F x Q) (F z Q) (by
    erw [T, H.add _ xd _ yd _ (H.box _ xm _ yg)]
    congr 1
    erw [cone_pairing_comm, H.add _ xm _ yg _ yd,
      pairing_digit_boxes_eq_zero_of_indep D H o m R M t l (fun i hi j hj => (q j hj i hi).indep_generated_of_disjoint_supports),
      pairing_digit_boxes_eq_integral_sum D H o R hγ t j, zero_add, G, cone_pairing_comm, J.add _ zm _ yg' _ zd,
      pairing_digit_boxes_eq_zero_of_indep D J r s R hγ f t (fun i hi j hj => (d i hi j hj).indep_generated_of_disjoint_supports.symm),
      pairing_digit_boxes_eq_integral_sum D J r R M f a, add_zero]
    refine sum_congr rfl fun i _ => ?_
    congr 1
    funext u
    rcases le_total (α i u) (γ i u) with hu|hu
    · simp [tsub_eq_zero_of_le hu]
    · simp [inf_eq_right.mpr hu]) 1
  rw [one_smul] at shift
  have norm : F (fun i t => b * x i t + k * y i t) α = F z α := by
    refine finset_box_fold_congr_on fun i hi => ?_
    simpa [z,c,mul_add, ← mul_assoc, hb] using D.toActionUnit (hα i) (f i (mem_range.1 hi)) hb
  unfold F at norm G shift
  erw [norm, sx, sz, H.box_assoc_on_compatible_points xd xm yg, J.box_assoc_on_compatible_points zd zm yg',
    ← G, shift, dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, ← cone_pairing_self,
    pairing_digit_boxes_eq_integral_sum D H m R R l i, pairing_digit_boxes_eq_integral_sum D J r R R f a,
    pairing_digit_boxes_eq_zero_of_indep D I g h R R l f (fun i hi j hj => (e i hi j hj).indep_generated_of_disjoint_supports.symm),
    mul_zero, sub_zero, ← two_mul, mul_sum]
  simp [sq]

end ShuktaAnalysis.PrimeDigitShears
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.PrimeDigitShears
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone CompleteCAT0Space ShuktaAnalysis.Cone


variable {p : ℕ} [Fact p.Prime]

theorem is_digit_weight_restrict_bounded {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsBoundedDecreasingDigitProfile n a) (i : ℕ) : IsDigitWeight p (restrictToDigitInterval p (a i)) :=
  DigitProfileExtraction.is_digit_weight_restrict_bounded (ha.1 i) (ha.2.1.imp fun _ h => h i)

theorem joint_uniform_digit_pair {m : ℕ} {E V : DigitSampleSpace → ZMod (p ^ m)} (hE : IsLocallyUniform (commonRefinement E V)) {i : ℕ} (hi : i < m) :
    IsLocallyUniform (commonRefinement (zmodBaseDigit p i ∘ E) (zmodBaseDigit p i ∘ V)) := by
  have h := IsLocallyUniform.of_reindexing (IsLocallyUniform.uniform_joint_digit_frame hE) (i := fun α : Fin 2 => (α, (⟨i, hi⟩ : Fin m)))
    (fun α β h => (Prod.ext_iff.1 h).1)
  refine uniform_pair_of_uniform_frame.1 ?_
  convert h using 1
  funext ω α
  fin_cases α <;> rfl

theorem uniform_field_combo_of_left_ne_zero {e f : DigitSampleSpace → ZMod p} (hE : IsLocallyUniform (commonRefinement e f)) {b : ZMod p} (hb : b ≠ 0) (k : ZMod p) :
    IsLocallyUniform fun ω => b * e ω + k * f ω := by
  have h := PrimeLocalFiltrationGeometry.PrimeLocalCoordinateShears.joint_uniform_add_left (E := ![e, f]) (α := 0) (γ := 1) (IsLocallyUniform.uniform_fin_two_tuple_of_pair hE) (by decide)
    (Ne.isUnit hb) k
  simpa using IsLocallyUniform.trivialObject h 0

variable {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W} (S : FiltrationMatrixInput D) {n : ℕ}
  {a c : ℕ → ℝ → ℝ≥0} {E₁ E₂ : DigitSampleSpace → ZMod (p ^ (n + 1))}

/-- The squared distance under a shear divisible by the prime bounds twice the self-pairing energy of the shifted positive profile gaps. -/
theorem prime_shear_dist_sq_ge_gap_energy (ha : IsBoundedDecreasingDigitProfile (n + 1) a) (hc : IsBoundedDecreasingDigitProfile n c) (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    2 * ∑ m ∈ Finset.range n, digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p (a (m + 1) - c m)) (ShuktaAnalysis.restrictToDigitInterval p (a (m + 1) - c m)) ≤
      dist (assemblePrimePowerDigitFiltration S (n + 1) a E₁ ⊞₂ assemblePrimePowerDigitFiltration S (n + 1) c E₂)
        (assemblePrimePowerDigitFiltration S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ assemblePrimePowerDigitFiltration S (n + 1) c E₂) ^ 2 := by
  have hp : 3 ≤ p := le_trans (by norm_num) S.seven_le_prime
  obtain ⟨A, hA⟩ := ha.2.1
  set ϱ : ℝ≥0 := A + 1
  have hA' μ : a 0 μ ≤ ϱ := (hA 0 μ).trans le_self_add
  set T : DigitSampleSpace → ZMod p := zmodBaseDigit p n ∘ E₂ with hT
  set R : DigitSampleSpace → ZMod (p ^ n) := reducedSubspaceHom p n ∘ E₂ with hR
  set V : DigitSampleSpace → ZMod (p ^ (n + 1)) := fun ω => prependPrimeDigit n (T ω) (R ω) with hV
  set L : DigitSampleSpace → ZMod (p ^ (n + 1)) := fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω with hL
  set L' : DigitSampleSpace → ZMod (p ^ (n + 1)) := fun ω => (β : ZMod (p ^ (n + 1))) * E₁ ω + κ * V ω with hL'
  set F : W.M.F := ϱ • kernelPartitionFiltration W T with hF
  set P₁ := assemblePrimePowerDigitFiltration S (n + 1) a E₁
  set P₂ := assemblePrimePowerDigitFiltration S (n + 1) c E₂
  set P₃ := assemblePrimePowerDigitFiltration S (n + 1) a L
  set P₄ := assemblePrimePowerDigitFiltration S (n + 1) a L'
  have hE₁ : IsLocallyUniform E₁ := hE.joint_uniform_fst
  have H₁ := joint_uniform_split_top_digit (n := n) hE
  have H₂ := joint_uniform_sheared_digit_split (n := n) hE β κ
  have H₃ : IsLocallyUniform (commonRefinement E₁ V) := joint_uniform_move_top_digit_to_front (n := n) hE
  have hT₁ : IsLocallyUniform T := H₁.snd
  have hR₁ : IsLocallyUniform R := H₁.joint_uniform_fst.snd
  have hL₁ : IsLocallyUniform L := (WeightedDigitAssembly.joint_uniform_add_left hE β _).joint_uniform_fst
  have hL'₁ : IsLocallyUniform L' := H₂.joint_uniform_fst.joint_uniform_fst
  have Ra := prime_power_digit_replication_family S ha
  have h₁ : IsFixedOverVariable E₁ P₁ := Ra.eqv.idempotent_fixes_image hE₁
  obtain ⟨h₂, e₂⟩ : IsFixedOverVariable R P₂ ∧ P₂ = assemblePrimePowerDigitFiltration S n c R := assemble_prime_power_eq_reduction S hc (Nat.le_succ n) hE.snd
  have h₃ : IsFixedOverVariable L P₃ := Ra.eqv.idempotent_fixes_image hL₁
  have h₄ : IsFixedOverVariable L' P₄ := Ra.eqv.idempotent_fixes_image hL'₁
  have hFT : IsFixedOverVariable T F := ((partitionFiltration_is_equivariant_family (W := W)).eqv.smul ϱ).idempotent_fixes_image hT₁
  have hFn : IsNonpositiveOnFixedPoints F := (partitionFiltration_is_equivariant_family.replication_bound T hT₁).smul ϱ
  have dE : IsDeterminedBy E₁ (commonRefinement E₁ R) := fun _ _ h => congrArg Prod.fst h
  have dR : IsDeterminedBy R (commonRefinement E₁ R) := fun _ _ h => congrArg Prod.snd h
  have dL : IsDeterminedBy L (commonRefinement E₁ R) := prime_shear_factors_through_reduction _ _
  have iT : Indep T (commonRefinement E₁ R) := H₁.indep_generated_of_disjoint_supports.symm
  have hJ : (fun ω => L ω + (κ : ZMod (p ^ (n + 1))) * ((T ω).val : ZMod (p ^ (n + 1)))) = L' := by
    funext ω
    simp only [hL, hL', hV, prependPrimeDigit]
    rw [show (p : ZMod (p ^ (n + 1))) * κ * E₂ ω = κ * ((p : ZMod (p ^ (n + 1))) * E₂ ω) by ring, mul_prime_eq_up_reduced]
    simp only [hR, Function.comp_apply]
    ring
  have shift := assemble_box_partition_shift_eq S (fun t : ZMod p => (κ : ZMod (p ^ (n + 1))) * (t.val : ZMod (p ^ (n + 1)))) ha (fun μ _ => hA' μ) hL₁ (H₁.indep_generated_of_disjoint_supports.mono dL fun _ _ h => h)
  rw [hJ] at shift
  have hS : F ⊞₂ (P₃ ⊞₂ P₂) = P₄ ⊞₂ (F ⊞₂ P₂) := by
    rw [(box_dist_assoc_of_indep iT hFn hFT (h₃.mono dL) (h₂.mono dR)).2, cone_box_comm F P₃, ← shift]
    have h1 := (box_dist_assoc_of_indep (H₂.indep_generated_of_disjoint_supports.symm : Indep R (commonRefinement L' T)) ((prime_power_digit_replication_family S ⟨hc.1, hc.2.1, hc.2.2.1, fun m hm => hc.2.2.2 m (by omega)⟩).replication_bound E₂ hE.snd) h₂ (hFT.mono fun _ _ h => congrArg Prod.snd h) (h₄.mono fun _ _ h => congrArg Prod.fst h)).2
    calc (P₄ ⊞₂ F) ⊞₂ P₂ = P₂ ⊞₂ (F ⊞₂ P₄) := by rw [cone_box_comm, cone_box_comm P₄ F]
      _ = (P₂ ⊞₂ F) ⊞₂ P₄ := h1
      _ = P₄ ⊞₂ (F ⊞₂ P₂) := by rw [cone_box_comm, cone_box_comm P₂ F]
  set ϖ : ℕ → ℝ → ℝ≥0 := fun i => if i = 0 then (fun _ => ϱ) else restrictToDigitInterval p (c (i - 1)) with hϖ
  have hϖw : ∀ i, IsDigitWeight p (ϖ i) := by
    rintro (_ | i)
    · exact ⟨measurable_const, ⟨ϱ, by rintro _ ⟨μ, -, rfl⟩; simp [hϖ]⟩⟩
    · simpa [hϖ] using is_digit_weight_restrict_bounded hc i
  have hV0 : zmodBaseDigit p 0 ∘ V = T := funext fun ω => first_digit_prepend _ _
  have hJU : IsLocallyUniform fun ω α => ![E₁, V] α ω := IsLocallyUniform.uniform_fin_two_tuple_of_pair H₃
  obtain ⟨𝒦, hCone⟩ := exists_digit_frame_flat D hJU
  have carrylessPairSum : F ⊞₂ weightedDigitFiltration D n (fun i => restrictToDigitInterval p (c i)) R = weightedDigitFiltration D (n + 1) ϖ V := by
    unfold weightedDigitFiltration
    rw [DigitCombination.finset_box_range_succ_head hCone.flat fun i hi => by simpa using hCone.specialFiberSingleDigitFiltration (hϖw i) 1 i hi, hV0]
    congr 1
    · simp only [hF, hϖ, ite_true]
      rw [show (fun _ : ℝ => ϱ) = ϱ • (fun _ : ℝ => (1 : ℝ≥0)) by funext; simp,
        SingleDigitFiltrationSystem.smul D (γ := fun _ => 1) ⟨measurable_const, ⟨1, by rintro _ ⟨μ, -, rfl⟩; simp⟩⟩ hT₁]
      rw [show (fun _ : ℝ => (1 : ℝ≥0)) = 1 from rfl, D.one T hT₁]
    · refine finset_box_fold_congr_on fun i _ => ?_
      rw [show zmodBaseDigit p (i + 1) ∘ V = zmodBaseDigit p i ∘ R from funext fun ω => by
        simp only [Function.comp_apply, hV]
        rw [← digit_drop_lowest_digit, drop_first_digit_prepend]]
      simp [hϖ]
  have hRP : IsFixedOverVariable R (assemblePrimePowerDigitFiltration S n c R) := by rw [← e₂]; exact h₂
  have n1 : DigitFiltrations.IsReductionCompatible (truncationSumFiltration W (n + 1) V) (F ⊞₂ P₂) (weightedDigitFiltration D (n + 1) ϖ V) := by
    rw [show truncationSumFiltration W (n + 1) V = ((n : ℝ≥0) / ϱ) • F ⊞₂ truncationSumFiltration W n R by
      rw [(truncation_sum_succ H₃.snd).1, hV0, show dropLowestDigit p n ∘ V = R from funext fun ω => drop_first_digit_prepend _ _, hF, smul_smul, div_mul_cancel₀ _ (by positivity : ϱ ≠ 0)],
      e₂, ← carrylessPairSum]
    exact DigitCombination.segment_relation_box_indep_factor (iT.mono (fun _ _ h => h) dR) hFn hFT (truncation_sum_nonnegative_fixed hR₁).2 hRP
      ((weighted_digit_filtration_regular (D := D) (is_digit_weight_restrict_bounded hc)).eqv.idempotent_fixes_image hR₁) ((n : ℝ≥0) / ϱ) (assembled_filtration_dominated_by_model S hc hR₁)
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero n) (Fact.out : p.Prime).one_lt⟩
  set g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (n + 1))) := !![(β : ZMod (p ^ (n + 1))), (κ : ZMod (p ^ (n + 1))); 0, 1] with hg
  set g₁ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (n + 1))) := !![1, 0; 0, 1] with hg₁
  have r0 : windowLogLinearForm (g 0) ![E₁, V] = L' ∧ windowLogLinearForm (g 1) ![E₁, V] = V ∧ windowLogLinearForm (g₁ 0) ![E₁, V] = E₁ ∧ windowLogLinearForm (g₁ 1) ![E₁, V] = V := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> funext ω <;> simp [windowLogLinearForm, Fin.sum_univ_two, hg, hg₁, hL']
  have h00 : zmodBaseDigit p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by simp [zmodBaseDigit]
  have h01 : zmodBaseDigit p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by simp [zmodBaseDigit, ZMod.val_one]
  have r1 : ∀ i, linearCombinationAtDigit i (g 0) ![E₁, V] = (fun ω => zmodBaseDigit p 0 (β : ZMod (p ^ (n + 1))) * zmodBaseDigit p i (E₁ ω) +
      zmodBaseDigit p 0 (κ : ZMod (p ^ (n + 1))) * zmodBaseDigit p i (V ω)) ∧ linearCombinationAtDigit i (g 1) ![E₁, V] = zmodBaseDigit p i ∘ V ∧
      linearCombinationAtDigit i (g₁ 0) ![E₁, V] = zmodBaseDigit p i ∘ E₁ ∧ linearCombinationAtDigit i (g₁ 1) ![E₁, V] = zmodBaseDigit p i ∘ V := fun i => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> funext ω <;> simp [linearCombinationAtDigit, windowLogLinearForm, Fin.sum_univ_two, hg, hg₁, h00, h01]
  have hFV : IsFixedOverVariable V (F ⊞₂ P₂) := is_fixed_over_variable_box (hFT.mono fun ω ω' h => by simpa [hV, first_digit_prepend] using congrArg (zmodBaseDigit p 0) h)
    (h₂.mono fun ω ω' h => by simpa [hV, drop_first_digit_prepend] using congrArg (dropLowestDigit p n) h)
  set γ : Fin 2 → ℕ → ℝ → ℝ≥0 := ![fun i => restrictToDigitInterval p (a i), ϖ] with hγdef
  have hγ : ∀ α i, IsDigitWeight p (γ α i) := by
    intro α i
    fin_cases α
    · exact is_digit_weight_restrict_bounded ha i
    · exact hϖw i
  have hChainXPrime := substitutionPullback hJU g ((Matrix.isUnit_iff_isUnit_det _).2 (by simp [hg, Matrix.det_fin_two_of])) γ hγ ![P₄, F ⊞₂ P₂]
    (Fin.forall_fin_two.2 ⟨by simpa [r0] using h₄, by simpa [r0] using hFV⟩)
    (Fin.forall_fin_two.2 ⟨by simpa [r0, hγdef] using assembled_filtration_dominated_by_model S ha hL'₁, by simpa [r0, hγdef] using n1⟩) hp
  have hChainX := substitutionPullback hJU g₁ ((Matrix.isUnit_iff_isUnit_det _).2 (by simp [hg₁, Matrix.det_fin_two_of])) γ hγ ![P₁, F ⊞₂ P₂]
    (Fin.forall_fin_two.2 ⟨by simpa [r0] using h₁, by simpa [r0] using hFV⟩)
    (Fin.forall_fin_two.2 ⟨by simpa [r0, hγdef] using assembled_filtration_dominated_by_model S ha hE₁, by simpa [r0, hγdef] using n1⟩) hp
  rw [FiniteDigitModels.finset_box_fold_split_two, FiniteDigitModels.finset_box_fold_split_two] at hChainX hChainXPrime
  simp only [r1, hγdef, Matrix.cons_val_zero, Matrix.cons_val_one] at hChainX hChainXPrime
  set Y := finsetBoxFold (Finset.range (n + 1)) (fun i => D.specialFiberSingleDigitFiltration (restrictToDigitInterval p (a i)) (zmodBaseDigit p i ∘ E₁)) ⊞₂
    finsetBoxFold (Finset.range (n + 1)) (fun i => D.specialFiberSingleDigitFiltration (ϖ i) (zmodBaseDigit p i ∘ V)) with hY
  set Y' := finsetBoxFold (Finset.range (n + 1)) (fun i => D.specialFiberSingleDigitFiltration (restrictToDigitInterval p (a i)) fun ω =>
      zmodBaseDigit p 0 (β : ZMod (p ^ (n + 1))) * zmodBaseDigit p i (E₁ ω) + zmodBaseDigit p 0 (κ : ZMod (p ^ (n + 1))) * zmodBaseDigit p i (V ω)) ⊞₂
    finsetBoxFold (Finset.range (n + 1)) (fun i => D.specialFiberSingleDigitFiltration (ϖ i) (zmodBaseDigit p i ∘ V)) with hY'
  obtain ⟨B, hB⟩ := IsLocallyUniform.exists_block_of_uniform hJU
  obtain ⟨oppositeFiltration, opposite_pairs, -, -, -, dictionaryKeyBits⟩ := frame_truncation_has_opposite (W := W) hJU hB
  have hRightSummandCompatible : ∀ (s : Finset ℕ) (u : ℕ → W.M.F), (∀ i ∈ s, ValuedFiltration.IsSplitAlongFiltration (frameTruncationSum W (n + 1) ![E₁, V]) oppositeFiltration (u i)) →
      ValuedFiltration.IsSplitAlongFiltration (frameTruncationSum W (n + 1) ![E₁, V]) oppositeFiltration (finsetBoxFold s u) := by
    intro s u hu
    unfold finsetBoxFold
    have key : ∀ l : List ℕ, (∀ i ∈ l, ValuedFiltration.IsSplitAlongFiltration (frameTruncationSum W (n + 1) ![E₁, V]) oppositeFiltration (u i)) →
        ValuedFiltration.IsSplitAlongFiltration (frameTruncationSum W (n + 1) ![E₁, V]) oppositeFiltration ((l.map u).foldr (· ⊞₂ ·) 0) := by
      intro l
      induction l with
      | nil => intro _; simpa using opposite_pairs.is_split_along_smul opposite_pairs.is_split_along_opposite_left 0
      | cons x l ih =>
        intro h
        simp only [List.map_cons, List.foldr_cons]
        exact opposite_pairs.is_split_along_box (h x (by simp)) (ih fun i hi => h i (by simp [hi]))
    exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)
  have hM : ∀ i < n + 1, ∀ (δ : ℝ → ℝ≥0), IsDigitWeight p δ → ∀ f : DigitSampleSpace → ZMod p, IsLocallyUniform f →
      IsDeterminedBy f (fun ω α => zmodBaseDigit p i (![E₁, V] α ω)) →
      ValuedFiltration.IsSplitAlongFiltration (frameTruncationSum W (n + 1) ![E₁, V]) oppositeFiltration (D.specialFiberSingleDigitFiltration δ f) :=
    fun i hi δ hδ f hf hfo => dictionaryKeyBits i hi _ (((D.is_equivariant_replication_family hδ).eqv.idempotent_fixes_image hf).mono hfo)
  have hU : ∀ i < n + 1, IsLocallyUniform (commonRefinement (zmodBaseDigit p i ∘ E₁) (zmodBaseDigit p i ∘ V)) := fun i hi => joint_uniform_digit_pair H₃ hi
  have hPairOrthShifted := hRightSummandCompatible (Finset.range (n + 1)) (fun i => D.specialFiberSingleDigitFiltration (ϖ i) (zmodBaseDigit p i ∘ V)) fun i hi => hM i (Finset.mem_range.1 hi) _ (hϖw i) _ (hU i (Finset.mem_range.1 hi)).snd fun ω ω' h => by simpa using congrFun h 1
  have hd : dist Y Y' ≤ dist (P₁ ⊞₂ (F ⊞₂ P₂)) (P₄ ⊞₂ (F ⊞₂ P₂)) := (show commonRayDistance (frameTruncationSum W (n + 1) ![E₁, V]) (P₁ ⊞₂ (F ⊞₂ P₂)) (P₄ ⊞₂ (F ⊞₂ P₂)) = dist Y Y' by
    rw [hChainX.ray_dist_eq_transport_dist, ray_dist_comm, hChainXPrime.ray_dist_eq_transport_dist, ray_dist_comm]
    exact ray_dist_eq_dist_of_compatible opposite_pairs
      (opposite_pairs.is_split_along_box (hRightSummandCompatible _ _ fun i hi => hM i (Finset.mem_range.1 hi) _ (is_digit_weight_restrict_bounded ha i) _
        (hU i (Finset.mem_range.1 hi)).joint_uniform_fst fun ω ω' h => by simpa using congrFun h 0) hPairOrthShifted)
      (opposite_pairs.is_split_along_box (hRightSummandCompatible _ _ fun i hi => hM i (Finset.mem_range.1 hi) _ (is_digit_weight_restrict_bounded ha i) _
        (uniform_field_combo_of_left_ne_zero (hU i (Finset.mem_range.1 hi)) (first_digit_of_unit_ne_zero β) _) fun ω ω' h => by
          have h0 := congrFun h 0
          have h1 := congrFun h 1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
          simp only [h0, h1]) hPairOrthShifted)) ▸ ray_dist_le_dist _ _ _
  calc 2 * ∑ m ∈ Finset.range n, digitWeightPairing p (restrictToDigitInterval p (a (m + 1) - c m)) (restrictToDigitInterval p (a (m + 1) - c m))
      = dist Y Y' ^ 2 := by
        rw [show dist Y Y' ^ 2 = _ from digit_shear_box_dist_sq D H₃ (first_digit_of_unit_ne_zero β) (first_digit_of_unit_ne_zero κ) (is_digit_weight_restrict_bounded ha) hϖw,
          SingleDigitFiltrationSystem.digit_measure_eq_logDigitMeasure D hp, Finset.sum_range_succ', Finset.mul_sum]
        have h0 : ∫ μ, ((restrictToDigitInterval p (a 0) μ - ϖ 0 μ : ℝ≥0) : ℝ) ^ 2 ∂logDigitMeasure p = 0 := by
          have : ∀ μ, restrictToDigitInterval p (a 0) μ - ϖ 0 μ = 0 := fun μ =>
            tsub_eq_zero_of_le ((Set.indicator_le_self _ _ μ).trans (hA' μ))
          simp [this]
        rw [h0, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun m _ => ?_
        congr 1
        unfold digitWeightPairing
        congr 1
        funext μ
        simp only [hϖ, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        by_cases h : μ ∈ openDigitInterval p
        · simp [restrictToDigitInterval, Set.indicator_of_mem h, sq]
        · simp [restrictToDigitInterval, Set.indicator_of_notMem h]
    _ ≤ dist (P₁ ⊞₂ (F ⊞₂ P₂)) (P₄ ⊞₂ (F ⊞₂ P₂)) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
    _ = dist (P₁ ⊞₂ P₂) (P₃ ⊞₂ P₂) ^ 2 := by
      rw [← hS, (box_dist_assoc_of_indep hE.indep_generated_of_disjoint_supports (Ra.replication_bound E₁ hE₁) h₁ (hFT.mono fun _ _ h => by simp [T, h]) (h₂.mono fun _ _ h => by simp [R, h])).2,
        cone_box_comm P₁ F, ← (box_dist_assoc_of_indep iT hFn hFT (h₁.mono dE) (h₂.mono dR)).2,
        (box_dist_assoc_of_indep iT hFn hFT (is_fixed_over_variable_box (h₁.mono dE) (h₂.mono dR)) (is_fixed_over_variable_box (h₃.mono dL) (h₂.mono dR))).1]

end ShuktaAnalysis.PrimeDigitShears
end
end
end

section
@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations

variable {Γ Δ : Type}

/-- A predictor with bounded disagreement and alphabet size gives a squared-modulus bound on conditional entropy. -/
theorem conditional_entropy_le_modulus_sq {X : DigitSampleSpace → Γ} {X' : DigitSampleSpace → Δ} (hX : Loc X) (hX' : Loc X') (φ : Δ → Γ) (t : Finset Γ)
    (ht : ∀ o, X o ∈ t) {τ h : ℝ} (hτ : 0 ≤ τ) (hπ : (uniformEventProb fun o => X o ≠ φ (X' o)) ≤ τ)
    (hh : Real.log t.card ≤ h) : √(H (commonRefinement X X') - H X') ≤ entropyMismatchRadius τ h := by
  have h0 := DigitProbability.uniform_event_prob_nonneg fun o => X o ≠ φ (X' o)
  obtain ⟨I, hI, hI'⟩ := DigitProbability.tight_of_eventual_support_bound hX hX'
  have hp := DigitProbabilityLemmas.depends_on_pair_same_set hI hI'
  refine Real.sqrt_le_sqrt (le_trans ?_ (add_le_add ((bin_entropy_le_three_mul_rpow h0 (DigitProbability.finite_entropy_formula _)).trans (by gcongr))
    (mul_le_mul hπ hh (Real.log_nonneg (by exact_mod_cast Finset.card_pos.2 ⟨_, ht fun _ => 0⟩)) hτ)))
  erw [DigitProbabilityLemmas.entropy_eq_finite_coordinate_entropy hp, DigitProbabilityLemmas.entropy_eq_finite_coordinate_entropy hI',
    DigitProbabilityLemmas.prob_comp_eq_finite_uniform_prob hp fun q => q.1 ≠ φ q.2]
  exact SharedLabelAssignment.cond_entropy_le_fano_of_range_subset (X ∘ extendFromDenseImage I) (X' ∘ extendFromDenseImage I) φ t fun _ => ht _

/-- Two predictors with bounded disagreement give a distance bound between their associated partition filtrations. -/
theorem partition_dist_le_of_two_predictors {K : Type} [Field K] (W : FilteredSubspaceSystem K) {Z : DigitSampleSpace → Γ} {Z' : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Loc Z)
    (hZ' : Loc Z') (f : Δ → Γ) (g : Γ → Δ) (s : Finset Γ) (s' : Finset Δ) (hs : ∀ o, Z o ∈ s)
    (hs' : ∀ o, Z' o ∈ s') {τ h : ℝ} (hMismatchToleranceNonneg : 0 ≤ τ) (hf : (uniformEventProb fun o => Z o ≠ f (Z' o)) ≤ τ)
    (hg : (uniformEventProb fun o => Z' o ≠ g (Z o)) ≤ τ) (hh : Real.log s.card ≤ h) (hh' : Real.log s'.card ≤ h) :
    dist (kernelPartitionFiltration W Z) (kernelPartitionFiltration W Z') ≤ 2 * entropyMismatchRadius τ h := by
  have h2 := conditional_entropy_le_modulus_sq hZ' integerNodeProjectiveConv g s' hs' hMismatchToleranceNonneg hg hh'
  rw [show H (commonRefinement Z' Z) = H (commonRefinement Z Z') from
    le_antisymm (entropy_le_of_fiber_imp (DigitProbability.loc_map_pair integerNodeProjectiveConv hZ' Prod.mk) fun _ _ h => by simp_all [commonRefinement])
      (entropy_le_of_fiber_imp (DigitProbability.loc_map_pair hZ' integerNodeProjectiveConv Prod.mk) fun _ _ h => by simp_all [commonRefinement])] at h2
  linarith [dist_partition_le_joint_entropy (W := W) integerNodeProjectiveConv hZ', conditional_entropy_le_modulus_sq integerNodeProjectiveConv hZ' f s hs hMismatchToleranceNonneg hf hh]
end ShuktaAnalysis
end
end
end

section
@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis
open Shukta Shukta.DigitFiltrations






/-- The alphabet product indexed by the standard finite coordinate set has cardinality equal to the base size times the squared auxiliary size. -/
theorem card_rich_index_alphabet_product {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') :
    Fintype.card ((m : tripleTensorSupport H N') → Fin (AlphabetFamily.size (m : RichIndex))) = H * (N' * N') := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_coe_sort (tripleTensorSupport H N') fun m => AlphabetFamily.size m]
  unfold tripleTensorSupport
  rw [Finset.prod_insert (by
      rw [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> have := congrArg (Prod.snd : ℕ × ℕ → ℕ) h <;> simp [digitCoordinate] at this),
    Finset.prod_insert (by
      rw [Finset.mem_singleton]
      intro h
      have := congrArg (Prod.snd : ℕ × ℕ → ℕ) h
      simp [digitCoordinate] at this), Finset.prod_singleton]
  have e0 : AlphabetFamily.size (digitCoordinate H 0) = H := by show H - 2 + 2 = H; omega
  have e1 : AlphabetFamily.size (digitCoordinate N' 1) = N' := by show N' - 2 + 2 = N'; omega
  have e2 : AlphabetFamily.size (digitCoordinate N' 2) = N' := by show N' - 2 + 2 = N'; omega
  rw [e0, e1, e2]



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
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis MetricCone

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense] {D : SingleDigitFiltrationSystem W}

/-- Every integer shear of the coordinate pair gives a digit box sum within the specified tolerance of the finite-coordinate filtration cone. -/
def HasLocalShearApproximation (S : FiltrationMatrixInput D) (n : ℕ) (I₀ : Finset RichIndex) (E : Fin 2 → DigitSampleSpace → ZMod (p ^ n)) (η ϱ : ℝ) : Prop :=
  ∀ a c : ℕ → ℝ → ℝ≥0, IsBoundedDecreasingDigitProfile n a → IsBoundedDecreasingDigitProfile n c → (∀ i μ, (a i μ : ℝ) ≤ ϱ) → (∀ i μ, (c i μ : ℝ) ≤ ϱ) →
    ∀ v : ℤ, IsDigitSupportApproximation I₀ η (assemblePrimePowerDigitFiltration S n a (fun o => E 0 o + (v : ZMod (p ^ n)) * E 1 o) ⊞₂ assemblePrimePowerDigitFiltration S n c (E 1))

theorem closed_ball_nonempty_closed_convex {X : Type*} [MetricSpace X] [CompleteCAT0Space X] (x : X) {r : ℝ} (hr : 0 ≤ r) :
    CompleteCAT0Space.IsNonemptyClosedGeodesicConvex (Metric.closedBall x r) := by
  refine ⟨Metric.isClosed_closedBall, fun y hy z hz t ht => ?_, x, Metric.mem_closedBall_self hr⟩
  rw [Metric.mem_closedBall, dist_comm] at hy hz ⊢
  refine (pow_le_pow_iff_left₀ dist_nonneg hr two_ne_zero).1 ?_
  nlinarith [CompleteCAT0Space.dist_sq_geodesic_interpolate_le y z x ht, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hy 2) (sub_nonneg.2 ht.2),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hz 2) ht.1, mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg (dist y z))]

/-- A local prime-power variable that is rarely nonzero has entropy bounded by a binary entropy term and a support-size term. -/
theorem entropy_le_of_small_nonzero_prob {n : ℕ} {errorTerm : DigitSampleSpace → ZMod (p ^ n)} (hD : Loc errorTerm) {τ : ℝ} (hτ : τ ≤ 1 / 8)
    (hq : uniformEventProb (fun o => errorTerm o ≠ 0) ≤ 4 * τ) :
    H errorTerm ≤ Real.binEntropy (4 * τ) + 4 * τ * (n * Real.log p) := by
  have h := entropy_le_of_prob_ne_constant hD (0 : ZMod (p ^ n))
  have hScalarSignOrAnnihilation : 0 ≤ uniformEventProb (fun o => errorTerm o ≠ 0) := DigitProbability.uniform_event_prob_nonneg _
  have hcard : Real.log (Fintype.card (ZMod (p ^ n)) : ℝ) = n * Real.log p := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have hmono : Real.binEntropy (uniformEventProb fun o => errorTerm o ≠ 0) ≤ Real.binEntropy (4 * τ) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hScalarSignOrAnnihilation, by norm_num; linarith⟩ ⟨by linarith, by norm_num; linarith⟩ hq
  have log_node_abs_le_sq : 0 ≤ (n : ℝ) * Real.log p :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  rw [hcard] at h
  nlinarith [mul_le_mul_of_nonneg_right hq log_node_abs_le_sq]

/-- A local coordinate coupling provides a uniform approximation bound for all integer shears of bounded digit profiles. -/
theorem local_shear_approx_of_coupling (S : FiltrationMatrixInput D) {n : ℕ} {I₀ : Finset RichIndex} {V : Fin 2 → DigitSampleSpace → ℤ}
    (hV : ∀ i, DependsOn (V i) (I₀ : Set RichIndex)) {E : Fin 2 → DigitSampleSpace → ZMod (p ^ n)} {τ : ℝ} (hE : IsApproximateUniformResidueFamily τ E V)
    (hτ : τ ≤ 1 / 8) {ϱ : ℝ} (hShiftNonneg : 0 ≤ ϱ) :
    HasLocalShearApproximation S n I₀ E (8 * ϱ * Real.sqrt (Real.binEntropy (4 * τ) + 4 * τ * (n * Real.log p))) ϱ := by
  intro a c ha hc hab hcb v
  have hP : IsLocallyUniform (commonRefinement (E 0) (E 1)) := DigitProbabilityLemmas.locally_uniform_comp_equiv hE.1 (finTwoArrowEquiv _)
  set L : DigitSampleSpace → ZMod (p ^ n) := fun o => E 0 o + (v : ZMod (p ^ n)) * E 1 o with scalarOrMapDef
  have hL : IsLocallyUniform L := (hP.joint_uniform_add_fiberwise fun y => (v : ZMod (p ^ n)) * y).joint_uniform_fst
  have hRealTermsNonneg : IsLocallyUniform (E 1) := hP.snd
  set B := Real.binEntropy (4 * τ) + 4 * τ * (n * Real.log p)
  have hShiftNonnegAlt : ((ϱ.toNNReal : ℝ≥0) : ℝ) = ϱ := Real.coe_toNNReal _ hShiftNonneg
  have hWeightNonneg : 0 ≤ τ := le_trans (DigitProbability.uniform_event_prob_nonneg _) (hE.2 0)
  have hConjugatedMem : ∀ g : DigitRenamingGroup, renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀ → ∀ α,
      uniformEventProb (fun o => E α o ≠ renameDigits g (E α) o) ≤ 2 * τ := by
    intro g hg α
    have hV' : ∀ o, V α (g.1.symm o) = V α o :=
      congrFun (DigitProjectionLemmas.rename_eq_of_fixes_determining_variable (DigitProjectionLemmas.determined_by_restrict_of_depends_on (hV α)) hg)
    have hloc : Loc (fun o => E α o ≠ reduceIntVariable (p ^ n) (V α) o) :=
      DigitProbability.loc_map_pair ((locally_uniform_pi_iff.1 hE.1).1 α).1 ⟨I₀, hV α⟩ (fun x y => x ≠ (y : ZMod (p ^ n)))
    have hC : uniformEventProb (fun o => renameDigits g (E α) o ≠ reduceIntVariable (p ^ n) (V α) o) =
        uniformEventProb (fun o => E α o ≠ reduceIntVariable (p ^ n) (V α) o) := by
      rw [← digit_event_prob_rename g hloc]
      congr 1
      funext o
      simp only [renameDigits, Function.comp_apply, reduceIntVariable, hV']
    calc uniformEventProb (fun o => E α o ≠ renameDigits g (E α) o)
        ≤ uniformEventProb (fun o => E α o ≠ reduceIntVariable (p ^ n) (V α) o) + uniformEventProb (fun o => renameDigits g (E α) o ≠ reduceIntVariable (p ^ n) (V α) o) :=
          DigitProbability.eventProb_le_add_of_covered fun o h1 h2 h3 => h3 ((not_not.1 h1).trans (not_not.1 h2).symm)
      _ ≤ 2 * τ := by rw [hC]; linarith [hE.2 α]
  have hIndexedEstimate : ∀ {b : ℕ → ℝ → ℝ≥0}, IsBoundedDecreasingDigitProfile n b → (∀ i μ, (b i μ : ℝ) ≤ ϱ) →
      ∀ {F F' : DigitSampleSpace → ZMod (p ^ n)}, IsLocallyUniform F → IsLocallyUniform F' → uniformEventProb (fun o => F o - F' o ≠ 0) ≤ 4 * τ →
      dist (assemblePrimePowerDigitFiltration S n b F) (assemblePrimePowerDigitFiltration S n b F') ≤ 4 * ϱ * √B := by
    intro b hb hUpperProfileInitialBound F F' hF hF' hq
    have hle : Le (assemblePrimePowerDigitFiltration S n b) fun E => ϱ.toNNReal • kernelPartitionFiltration W E :=
      Cone.assemble_le_smul_partition S hb fun μ _ => by
        rw [← NNReal.coe_le_coe, hShiftNonnegAlt]; exact hUpperProfileInitialBound 0 μ
    have h := dist_bound_of_difference_entropy (Cone.prime_power_digit_replication_family S hb).eqv (app_le_app_iff_of_order_reflecting.1 hle) hF hF'
    rw [hShiftNonnegAlt] at h
    linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (entropy_le_of_small_nonzero_prob (DigitProbability.loc_map_pair hF.1 hF'.1 fun x y => x - y) hτ hq))
      (by linarith : (0 : ℝ) ≤ 4 * ϱ)]
  have hNormOrOrbitWitness : ∀ g : DigitRenamingGroup, renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀ →
      dist (assemblePrimePowerDigitFiltration S n a L ⊞₂ assemblePrimePowerDigitFiltration S n c (E 1)) (g • (assemblePrimePowerDigitFiltration S n a L ⊞₂ assemblePrimePowerDigitFiltration S n c (E 1))) ≤
        8 * ϱ * √B := by
    intro g hg
    have h0 := hConjugatedMem g hg 0
    have h1 := hConjugatedMem g hg 1
    rw [smul_box_eq, (Cone.prime_power_digit_replication_family S ha).eqv g L hL, (Cone.prime_power_digit_replication_family S hc).eqv g (E 1) hRealTermsNonneg]
    have hMismatchOrLogBound : uniformEventProb (fun o => L o - renameDigits g L o ≠ 0) ≤ 4 * τ := by
      calc uniformEventProb (fun o => L o - renameDigits g L o ≠ 0)
          ≤ uniformEventProb (fun o => E 0 o ≠ renameDigits g (E 0) o) + uniformEventProb (fun o => E 1 o ≠ renameDigits g (E 1) o) :=
            DigitProbability.eventProb_le_add_of_covered fun o hReindexedWeightCondition hNormalizationStep h => h (by
              have e0 := not_not.1 hReindexedWeightCondition
              have e1 := not_not.1 hNormalizationStep
              simp only [scalarOrMapDef, renameDigits, Function.comp_apply] at e0 e1 ⊢
              rw [← e0, ← e1, sub_self])
        _ ≤ 4 * τ := by linarith
    have hLowerEndpoint : uniformEventProb (fun o => E 1 o - renameDigits g (E 1) o ≠ 0) ≤ 4 * τ := (DigitProbabilityLemmas.fin_prob_congr fun o => sub_ne_zero).trans_le (by linarith)
    have := hIndexedEstimate hc hcb hRealTermsNonneg (hRealTermsNonneg.renameDigits g) hLowerEndpoint
    exact (dist_box_le_sum_dist _ _ _ _).trans (by linarith [hIndexedEstimate ha hab hL (hL.renameDigits g) hMismatchOrLogBound])
  have hEtaPos : 0 ≤ 8 * ϱ * √B := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  obtain ⟨J, shift_scale_tendsto_atTop⟩ := hE.1.1
  have hJ' : DependsOn (fun o α => E α o) ((I₀ ∪ J : Finset RichIndex) : Set RichIndex) :=
    shift_scale_tendsto_atTop.mono (Finset.coe_subset.2 Finset.subset_union_right)
  have hSupportOrDimensionBound : DependsOn L ((I₀ ∪ J : Finset RichIndex) : Set RichIndex) := fun x y hxy => by
    have h := congrArg (fun e : Fin 2 → ZMod (p ^ n) => e 0 + (v : ZMod (p ^ n)) * e 1) (hJ' hxy)
    simpa [scalarOrMapDef] using h
  have hCopySupportControl : IsFixedOffCoordinates (I₀ ∪ J) (assemblePrimePowerDigitFiltration S n a L ⊞₂ assemblePrimePowerDigitFiltration S n c (E 1)) :=
    (fixed_off_is_closed_cone (X := W.M.F) (I₀ ∪ J)).1.box _ (((Cone.prime_power_digit_replication_family S ha).eqv.idempotent_fixes_image hL).fixed_off_of_depends_on hSupportOrDimensionBound) _
      (((Cone.prime_power_digit_replication_family S hc).eqv.idempotent_fixes_image hRealTermsNonneg).fixed_off_of_depends_on fun x y hxy => congrFun (hJ' hxy) 1)
  have hmem := StabilizerProjection.proj_stabilizer_mem_of_orbit_mem (I₀ := ∅) (Finset.disjoint_empty_right _)
    ((DigitProjectionLemmas.depends_on_restrict_digit_coordinates I₀).mono (Finset.coe_subset.2 Finset.subset_union_left)) hCopySupportControl
    (closed_ball_nonempty_closed_convex _ hEtaPos) (fun g _ hg _ _ => by
      rw [Metric.mem_closedBall, dist_comm]; exact hNormOrOrbitWitness g hg)
  exact (dist_comm _ _).trans_le hmem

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
open Shukta Shukta.DigitFiltrations MetricCone CompleteCAT0Space PolynomialFiltrations

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} [W.IsDense]
variable {I₀ : Finset RichIndex} {G : Subgroup DigitRenamingGroup} [Fintype G] {s : OnePoint (ZMod p)} {t : ℝ≥0} {w : FrobeniusFamilyFiltration p W.M}

/-- The mean endpoint score is bounded above by the midpoint score plus an error from the support tolerance. -/
theorem mean_support_score_le_mid_score (hG : ∀ g ∈ G, renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) {η : ℝ} {u u' : W.M.F} (hu : IsDigitSupportApproximation I₀ η u)
    (hu' : IsDigitSupportApproximation I₀ η u') (θ : ℝ≥0) :
    (supportComplementSlopeAverage I₀ G s t w θ u + supportComplementSlopeAverage I₀ G s t w θ u') / 2 ≤
      supportComplementSlopeAverage I₀ G s t w θ (mid u u') + 2 * η * (t * radialNorm w) := by
  have hv := EntropyProjection.stabilizer_fixed_project (restrictDigitCoordinates I₀) u
  have hv' := EntropyProjection.stabilizer_fixed_project (restrictDigitCoordinates I₀) u'
  set v := projFixedOverVariable (restrictDigitCoordinates I₀) u
  set v' := projFixedOverVariable (restrictDigitCoordinates I₀) u'
  have hu0 : dist u v ≤ η := hu
  have hu1 : dist u' v' ≤ η := hu'
  have hm : IsFixedOverVariable (restrictDigitCoordinates I₀) (mid v v') :=
    (IsBoxCone.is_nonempty_closed_geodesic_convex (fixed_over_variable_is_closed_cone _).1 (fixed_over_variable_is_closed_cone _).2).convex v hv v' hv' (1 / 2) ⟨by norm_num, by norm_num⟩
  have h3 : (supportComplementSlopeAverage I₀ G s t w θ v + supportComplementSlopeAverage I₀ G s t w θ v') / 2 ≤
      supportComplementSlopeAverage I₀ G s t w θ (mid v v') := by
    have hmid : mid v v' ⊞₂ θ • digitSupportComplement W I₀ = mid (v ⊞₂ θ • digitSupportComplement W I₀) (v' ⊞₂ θ • digitSupportComplement W I₀) := by
      simpa only [one_smul] using mid_box_translated_support_eq (W := W) (hG 1 G.one_mem) hv hv' θ
    rw [support_slope_average_eq_orbit_average hG hv θ, support_slope_average_eq_orbit_average hG hv' θ, support_slope_average_eq_orbit_average hG hm θ, hmid]
    unfold CompleteCAT0Space.mid
    linarith [geodesic_concave_orbit_slope_average (G := G) (s := s) (t := t) (w := w) (v ⊞₂ θ • digitSupportComplement W I₀)
      (v' ⊞₂ θ • digitSupportComplement W I₀) (1 / 2) ⟨by norm_num, by norm_num⟩]
  have h5 : dist (mid v v') (mid u u') ≤ η := by
    rw [MetricCone.mid_eq_half_smul_box, MetricCone.mid_eq_half_smul_box, MetricCone.dist_scale_cone_points]
    push_cast
    linarith [MetricCone.dist_box_le_sum_dist v v' u u', dist_comm v u, dist_comm v' u']
  have hL : 0 ≤ (t : ℝ) * radialNorm w := mul_nonneg t.2 (radial_norm_nonneg w)
  have k := support_slope_average_sub_le_dist (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) θ
  linarith [k u v, k u' v', k (mid v v') (mid u u'), mul_le_mul_of_nonneg_left hu0 hL, mul_le_mul_of_nonneg_left hu1 hL, mul_le_mul_of_nonneg_left h5 hL]

/-- Adding half the support partition and shifting the score parameter increases the score by at most the support error. -/
theorem support_score_half_step_le (hG : ∀ g ∈ G, renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) {η : ℝ} {u : W.M.F} (hu : IsDigitSupportApproximation I₀ η u)
    (e : ℝ≥0) :
    supportComplementSlopeAverage I₀ G s t w (1 / 2 + e) (u ⊞₂ (1 / 2 : ℝ≥0) • kernelPartitionFiltration W (restrictDigitCoordinates I₀)) ≤
      supportComplementSlopeAverage I₀ G s t w e u + 2 * η * (t * radialNorm w) := by
  have hv := EntropyProjection.stabilizer_fixed_project (restrictDigitCoordinates I₀) u
  set v := projFixedOverVariable (restrictDigitCoordinates I₀) u
  set q := (1 / 2 : ℝ≥0) • kernelPartitionFiltration W (restrictDigitCoordinates I₀) with hq
  have hu0 : dist u v ≤ η := hu
  have e1 : supportComplementSlopeAverage I₀ G s t w (1 / 2 + e) (v ⊞₂ q) = supportComplementSlopeAverage I₀ G s t w e v :=
    Finset.expect_congr rfl fun g _ => by rw [hq, half_partition_box_cancel_support (hG g g.2) hv e]
  have hd := MetricCone.dist_box_le_sum_dist u q v q
  rw [dist_self, add_zero] at hd
  have hL : 0 ≤ (t : ℝ) * radialNorm w := mul_nonneg t.2 (radial_norm_nonneg w)
  have k := support_slope_average_sub_le_dist (I₀ := I₀) (G := G) (s := s) (t := t) (w := w)
  linarith [k (1 / 2 + e) (u ⊞₂ q) (v ⊞₂ q), k e v u, mul_le_mul_of_nonneg_left (hd.trans hu0) hL, mul_le_mul_of_nonneg_left ((dist_comm v u).trans_le hu0) hL]

/-- A support-controlled filtration score is bounded using its Fourier pairing and projection error. -/
theorem support_score_le_fourier_pairing (hG : ∀ g ∈ G, renameDigits g (restrictDigitCoordinates I₀) = restrictDigitCoordinates I₀) {η : ℝ} {u : W.M.F} (hu : IsFixedOverFiniteDigits u)
    (hη : IsDigitSupportApproximation I₀ η u) (e : ℝ≥0) (hx : IsDigitSupportApproximation I₀ η (Shukta.DigitFiltrations.restrictToDigitInterval W e u))
    (hpr : dist (Lift.projectSubgroupFixedPoints G (projFixedOverVariable (restrictDigitCoordinates I₀) u ⊞₂ e • digitSupportComplement W I₀)) (projFixedOverVariable (restrictDigitCoordinates I₀) (projFixedOverVariable (restrictDigitCoordinates I₀) u ⊞₂ e • digitSupportComplement W I₀)) ≤ η) :
    supportComplementSlopeAverage I₀ G s t w e u ≤ CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p s) (t • Shukta.DigitFiltrations.restrictToDigitInterval W e u) w + 5 * η * (t * radialNorm w) := by
  have hv := EntropyProjection.stabilizer_fixed_project (restrictDigitCoordinates I₀) u
  set v := projFixedOverVariable (restrictDigitCoordinates I₀) u
  have hDecompositionEq : Shukta.DigitFiltrations.restrictToDigitInterval W e v = projFixedOverVariable (restrictDigitCoordinates I₀) (v ⊞₂ e • digitSupportComplement W I₀) := by
    rw [threshold_indicator_eq_Ioc_difference (DigitProbabilityLemmas.realizes_base_block_iff_ker_eq.2 (ker_restrict_digit_coordinates I₀)) hv e]
    simp [DigitBlock.negateInput, DigitBlock.replicatedSupport]
  have hcf := restrict_fixed_by_local_variable (DigitProbabilityLemmas.local_restrict_digit_coordinates I₀) hv e
  have h5 : orbitSlopeAverage G s t w (projFixedOverVariable (restrictDigitCoordinates I₀) (v ⊞₂ e • digitSupportComplement W I₀)) =
      CompletedFamilyFiltration.asymptoticJetPairing (primePointEmbedding (K := PrimeFieldClosure p) p s) (t • Shukta.DigitFiltrations.restrictToDigitInterval W e v) w := by
    rw [← hDecompositionEq]
    unfold orbitSlopeAverage
    simp only [fun g : G => hcf g (hG g g.2)]
    exact Finset.expect_const ⟨⟨1, G.one_mem⟩, Finset.mem_univ _⟩ _
  have hT := CompletedFamilyFiltration.slope_pairing_sub_le_dist_mul_norm w (primePointEmbedding (K := PrimeFieldClosure p) p s)
    (t • Shukta.DigitFiltrations.restrictToDigitInterval W e v) (t • Shukta.DigitFiltrations.restrictToDigitInterval W e u)
  rw [MetricCone.dist_scale_cone_points] at hT
  have huv : dist u v ≤ η := hη
  have hPM := (dist_restrict_le_of_finite_support (IsFixedOverVariable.fixed_over_finite_digits_of_local hv (DigitProbabilityLemmas.local_restrict_digit_coordinates I₀)) hu e).trans
    ((dist_comm v u).trans_le huv)
  have hL : 0 ≤ (t : ℝ) * radialNorm w := mul_nonneg t.2 (radial_norm_nonneg w)
  linarith [support_slope_average_sub_le_dist (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) e u v, support_slope_average_eq_orbit_average (s := s) (t := t) (w := w) hG hv e,
    orbit_slope_average_le_at_lift (G := G) (s := s) (t := t) (w := w) (v ⊞₂ e • digitSupportComplement W I₀),
    orbit_slope_average_sub_le_dist (G := G) (s := s) (t := t) (w := w) (Lift.projectSubgroupFixedPoints G (v ⊞₂ e • digitSupportComplement W I₀))
      (projFixedOverVariable (restrictDigitCoordinates I₀) (v ⊞₂ e • digitSupportComplement W I₀)),
    mul_le_mul_of_nonneg_left huv hL, mul_le_mul_of_nonneg_left hpr hL, mul_le_mul_of_nonneg_left hPM hL, mul_nonneg hL (dist_nonneg.trans huv)]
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
open Shukta Shukta.DigitFiltrations Shukta.MetricCone

variable (w : ShuktaAnalyticData)


theorem uniform_coordinate_of_joint_uniform {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {E : σ → DigitSampleSpace → ZMod m}
    (hE : IsLocallyUniform fun ω α => E α ω) (α : σ) : IsLocallyUniform (E α) := (locally_uniform_pi_iff.1 hE).1 α


theorem finset_box_sum_const_zero {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {ι : Type} (s : Finset ι) :
    finsetBoxFold s (fun _ => (0 : X)) = 0 := finset_box_fold_eq_zero fun _ _ => rfl

theorem Core.level_slice_finset_box_sum {K : Type} [Field K] {W : FilteredSubspaceSystem K} (c : Core W) {ι : Type} (s : Finset ι)
    (u : ι → c.W'.M.F) : c.levelSliceRel (finsetBoxFold s u) = finsetBoxFold s fun i => c.levelSliceRel (u i) := by
  unfold finsetBoxFold
  induction s.toList <;> simp_all [c.core_map_zero, c.core_map_box]

theorem joint_uniform_implies_independent {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {E : σ → DigitSampleSpace → ZMod m}
    (hE : IsLocallyUniform fun ω α => E α ω) : IsIndependentDigitFamily E := (locally_uniform_pi_iff.1 hE).2

/-- The box sum of selected special-fiber digit filtrations equals the full sum when every omitted profile is zero. -/
theorem ShuktaAnalyticData.special_fiber_box_sum_eq_full {σ : Type} [Fintype σ] [DecidableEq σ] {ι : Type} [DecidableEq ι]
    (P : Nat.Primes) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (ha : ∀ α, IsBoundedDecreasingDigitProfile n (a α))
    (E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : IsLocallyUniform fun ω α => E α ω) (s : Finset ι) (e : ι → σ)
    (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0) :
    finsetBoxFold s (fun i => w.specialFiberDigitFiltration P n (a (e i)) (E (e i))) = finsetBoxFold Finset.univ fun α => w.specialFiberDigitFiltration P n (a α) (E α) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · simp only [ShuktaAnalyticData.specialFiberDigitFiltration, dif_pos h7]
    rw [← Core.level_slice_finset_box_sum, ← Core.level_slice_finset_box_sum]
    congr 1
    have hu := (locally_uniform_pi_iff.1 hE).1
    set u := fun α => assemblePrimePowerDigitFiltration (w.sys P h7) n (a α) (E α)
    obtain ⟨K, hK, hm, -⟩ := exists_flat_cone_of_indep_family (locally_uniform_pi_iff.1 hE).2 (x := u) fun α =>
      ⟨(Cone.prime_power_digit_replication_family (w.sys P h7) (ha α)).replication_bound _ (hu α),
        (Cone.prime_power_digit_replication_family (w.sys P h7) (ha α)).eqv.idempotent_fixes_image (hu α)⟩
    show finsetBoxFold s (fun i => u (e i)) = finsetBoxFold _ u
    refine hK.ext (hK.finset_box_fold_mem_cone fun i _ => hm _) (hK.finset_box_fold_mem_cone fun i _ => hm i) fun z hz => ?_
    rw [hK.pairing_finset_box_fold (u := fun i => u (e i)) hz fun i _ => hm _, hK.pairing_finset_box_fold hz fun i _ => hm i,
      ← Finset.sum_image (f := fun α => conePairing z (u α)) he]
    refine Finset.sum_subset (Finset.subset_univ _) fun α _ hα => ?_
    rw [show u α = 0 by simp only [u, ha0 α fun i hi h => hα (Finset.mem_image.2 ⟨i, hi, h⟩)]; exact Cone.assemble_prime_power_zero_profile (w.sys P h7) (hu α),
      cone_pairing_zero_right]
  · simp only [ShuktaAnalyticData.specialFiberDigitFiltration, dif_neg h7]
    rw [finset_box_sum_const_zero, finset_box_sum_const_zero]
end ShuktaAnalysis
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.ProjectiveNodeScores
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis Classical

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Sums the digit profiles of all sample indices that have a given class. -/
def pushDigitProfiles (A : ι → ℕ → ℝ → ℝ≥0) (x : ι → OnePoint (ZMod p)) (v : OnePoint (ZMod p)) : ℕ → ℝ → ℝ≥0 :=
  fun m μ => ∑ i, if x i = v then A i m μ else 0

private theorem continuous_limit_score (N : Finset (OnePoint (ZMod p))) :
    Continuous fun ω : OnePoint (ZMod p) → ℝ≥0 => limitScore N ω := by
  refine (LipschitzWith.of_dist_le_mul (K := (N.card : ℝ≥0)) fun ω ω' => ?_).continuous
  rw [NNReal.dist_eq]
  calc |(limitScore N ω : ℝ) - limitScore N ω'| ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := abs_limit_score_sub_le N ω ω'
    _ ≤ ∑ v ∈ N, dist ω ω' := Finset.sum_le_sum fun v _ => by
        rw [← NNReal.dist_eq]; exact dist_le_pi_dist ω ω' v
    _ = (N.card : ℝ≥0) * dist ω ω' := by simp

private theorem measurable_scores (N : Finset (OnePoint (ZMod p))) (g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (m : ℕ) (hg : ∀ v, Measurable (g v m)) :
    Measurable (fun μ => Cone.scaledLimitDigitScore N g m μ) ∧ Measurable fun μ => Cone.scaledDiagonalScore N g m μ := by
  unfold Cone.scaledLimitDigitScore Cone.scaledDiagonalScore
  exact ⟨measurable_real_toNNReal.mul ((continuous_limit_score N).measurable.comp
    (measurable_pi_iff.mpr fun v => (hg v).div measurable_real_toNNReal)), measurable_real_toNNReal.comp ((Finset.measurable_sum _ fun v _ =>
      (measurable_const.mul ((hg v).coe_nnreal_real.min measurable_id)).sub (hg v).coe_nnreal_real).sub (measurable_const.mul measurable_id))⟩

/-- The difference of squared digit scores at a positive slope is the squared slope times the normalized weight score gap. -/
private theorem digit_score_gap_eq_scaled_weight_gap (B : ι → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : 0 < μ) (x : ι → OnePoint (ZMod p)) :
    (Cone.scaledLimitDigitScore (sampleClassImage x) (pushDigitProfiles B x) m μ : ℝ) ^ 2 -
        (Cone.scaledDiagonalScore (sampleClassImage x) (pushDigitProfiles B x) m μ : ℝ) ^ 2 =
      μ ^ 2 * squaredNormExcess (fun i => B i m μ / μ.toNNReal) x := by
  have hc : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ.le
  have hp : push (fun i => B i m μ / μ.toNNReal) x = fun v => pushDigitProfiles B x v m μ / μ.toNNReal := by
    funext v
    simp only [push, pushDigitProfiles, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have h2 : (Cone.scaledDiagonalScore (sampleClassImage x) (pushDigitProfiles B x) m μ : ℝ) =
      μ * max (diagonalLimitScore (sampleClassImage x) (push (fun i => B i m μ / μ.toNNReal) x)) 0 := by
    simp only [Cone.scaledDiagonalScore, diagonalLimitScore, hp, NNReal.coe_div, hc, Real.coe_toNNReal']
    rw [mul_max_of_nonneg _ _ hμ.le, mul_zero, mul_sub, Finset.mul_sum]
    congr 2
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_sub, ← mul_assoc, mul_comm μ 2, mul_assoc, mul_comm μ (min _ _), min_mul_of_nonneg _ _ hμ.le,
        div_mul_cancel₀ _ hμ.ne', one_mul, mul_div_cancel₀ _ hμ.ne']
    · ring
  rw [h2, squaredNormExcess, hp]
  simp only [Cone.scaledLimitDigitScore, NNReal.coe_mul, hc]
  ring

private theorem sum_push_at_sample_classes (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) :
    ∑ v ∈ sampleClassImage x, push w x v = ∑ i, w i := by
  simp only [push]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  simp [sampleClassImage]

private theorem score_gap_le_total_weight_sq (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) : squaredNormExcess w x ≤ (∑ i, (w i : ℝ)) ^ 2 := by
  have hD : (limitScore (sampleClassImage x) (push w x) : ℝ) ≤ ∑ i, (w i : ℝ) := by
    have h := limit_score_le_sum_weights (sampleClassImage x) (push w x)
    rw [sum_push_at_sample_classes] at h
    exact_mod_cast h
  have h0 : (0 : ℝ) ≤ limitScore (sampleClassImage x) (push w x) := NNReal.coe_nonneg _
  unfold squaredNormExcess
  nlinarith [sq_nonneg (max (diagonalLimitScore (sampleClassImage x) (push w x)) 0)]

variable {T : ι → Type} [∀ i, Fintype (T i)] (cls : ∀ i, T i → OnePoint (ZMod p)) (π : ∀ i, T i → ℝ≥0)

/-- The expected integrated profile gap on injective class tuples is controlled by the digit count, logarithmic measure, and atom bound. -/
theorem expected_profile_gap_energy_le (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ}
    (hRhoNonneg : 0 ≤ ρ)
    (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ) (n : ℕ) (A C : ι → ℕ → ℝ → ℝ≥0)
    (hA : ∀ i m, Measurable (A i m)) (hC : ∀ i m, Measurable (C i m)) (hDigitIntervalMeasurable : ∀ μ ∈ openDigitInterval p, 1 ≤ μ ∧ μ < p)
    {t l : ℝ} (hd : ∀ i m, ∀ μ ∈ openDigitInterval p, ((A i m μ - C i m μ : ℝ≥0) : ℝ) ≤ t)
    (hl : ∀ m, ∀ μ ∈ openDigitInterval p, ∑ i, ((A i m μ - C i m μ : ℝ≥0) : ℝ) ≤ l) (hBarycenterTranslationEq : l ≤ 2 * p) :
    ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then
          ShuktaAnalysis.Cone.fourierProfileEnergyGap p n (sampleClassImage fun j => cls j (τ j)) (pushDigitProfiles A fun j => cls j (τ j))
            (pushDigitProfiles C fun j => cls j (τ j)) else 0) ≤
      (1 / 2) * n * Real.log p * (t ^ 2 + (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2) := by
  have hI : MeasurableSet (openDigitInterval p) := measurableSet_Ioo
  have := is_finite_measure_log_digit_measure (p := p)
  set K := t ^ 2 + (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2
  set F : ℕ → (ι → OnePoint (ZMod p)) → ℝ → ℝ := fun m x μ =>
    (Cone.scaledLimitDigitScore (sampleClassImage x) (pushDigitProfiles A x - pushDigitProfiles C x) m μ : ℝ) ^ 2 -
      (Cone.scaledDiagonalScore (sampleClassImage x) (pushDigitProfiles A x - pushDigitProfiles C x) m μ : ℝ) ^ 2 with hFdef
  have hCell : ∀ x, Cone.fourierProfileEnergyGap p n (sampleClassImage x) (pushDigitProfiles A x) (pushDigitProfiles C x) =
      (1 / 2) * ∑ m ∈ Finset.range n, ∫ μ in openDigitInterval p, F m x μ ∂logDigitMeasure p := fun x => rfl
  have hF : ∀ m x, Function.Injective x → ∀ μ ∈ openDigitInterval p,
      F m x μ = μ ^ 2 * squaredNormExcess (fun i => (A i m μ - C i m μ) / μ.toNNReal) x := by
    intro m x hx μ hμ
    have : pushDigitProfiles A x - pushDigitProfiles C x = pushDigitProfiles (fun i m μ => A i m μ - C i m μ) x := by
      funext v m μ
      by_cases h : ∃ i, x i = v
      · obtain ⟨i, rfl⟩ := h
        simp [pushDigitProfiles, hx.eq_iff]
      · push_neg at h
        simp [pushDigitProfiles, h]
    simp only [hFdef, this]
    exact digit_score_gap_eq_scaled_weight_gap _ m (by linarith [(hDigitIntervalMeasurable μ hμ).1]) x
  have hg : ∀ (x : ι → OnePoint (ZMod p)) (m : ℕ) (v : OnePoint (ZMod p)), Measurable ((pushDigitProfiles A x - pushDigitProfiles C x) v m) := by
    intro x m v
    have hP : ∀ B : ι → ℕ → ℝ → ℝ≥0, (∀ i m, Measurable (B i m)) → Measurable (pushDigitProfiles B x v m) := by
      intro B hB
      unfold pushDigitProfiles
      exact Finset.measurable_sum _ fun i _ => by by_cases h : x i = v <;> simp [h, hB i m]
    exact (hP A hA).sub (hP C hC)
  have hInt : ∀ m (τ : ∀ j, T j), Integrable (fun μ => (∏ j, (π j (τ j) : ℝ)) *
      (if Function.Injective (fun j => cls j (τ j)) then F m (fun j => cls j (τ j)) μ else 0))
      ((logDigitMeasure p).restrict (openDigitInterval p)) := by
    intro m τ
    by_cases hinj : Function.Injective (fun j => cls j (τ j))
    · simp only [hinj, if_true]
      refine ((integrable_const (l ^ 2)).mono' ?_ ?_).const_mul _
      · exact (((measurable_scores _ _ m (hg (fun j => cls j (τ j)) m)).1.coe_nnreal_real.pow_const 2).sub
          ((measurable_scores _ _ m (hg (fun j => cls j (τ j)) m)).2.coe_nnreal_real.pow_const 2)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem hI] with μ hμ
        have hμ0 : 0 < μ := by linarith [(hDigitIntervalMeasurable μ hμ).1]
        rw [hF m _ hinj μ hμ, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (squared_norm_excess_nonneg _ _))]
        calc
          _ ≤ μ ^ 2 * (∑ i, (((A i m μ - C i m μ) / μ.toNNReal : ℝ≥0) : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left (score_gap_le_total_weight_sq _ _) (sq_nonneg _)
          _ = (∑ i, ((A i m μ - C i m μ : ℝ≥0) : ℝ)) ^ 2 := by
            simp only [NNReal.coe_div, Real.coe_toNNReal _ hμ0.le, ← Finset.sum_div]
            field_simp
          _ ≤ l ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => NNReal.coe_nonneg _) (hl m μ hμ) 2
    · simp [hinj]
  have e1 : ∀ m ∈ Finset.range n, (∫ μ in openDigitInterval p, (∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
      (if Function.Injective (fun j => cls j (τ j)) then F m (fun j => cls j (τ j)) μ else 0)) ∂logDigitMeasure p) =
      ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) * (if Function.Injective (fun j => cls j (τ j)) then
        (∫ μ in openDigitInterval p, F m (fun j => cls j (τ j)) μ ∂logDigitMeasure p) else 0) := by
    intro m _
    rw [integral_finset_sum _ fun τ _ => hInt m τ]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [integral_const_mul]
    split_ifs <;> simp
  have hK0 : 0 ≤ K := by positivity
  have hν : (logDigitMeasure p).real (openDigitInterval p) ≤ Real.log p :=
    (measureReal_mono (Set.subset_univ _)).trans_eq log_digit_measure_real_univ
  calc
    _ = (1 / 2) * ∑ m ∈ Finset.range n, ∫ μ in openDigitInterval p, (∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then F m (fun j => cls j (τ j)) μ else 0)) ∂logDigitMeasure p := by
      rw [Finset.sum_congr rfl e1, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [hCell]
      split_ifs
      · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      · simp
    _ ≤ (1 / 2) * ∑ m ∈ Finset.range n, (∫ _ in openDigitInterval p, K ∂logDigitMeasure p) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by norm_num)
      refine integral_mono_ae (integrable_finset_sum _ fun τ _ => hInt m τ) (integrable_const K) ?_
      filter_upwards [ae_restrict_mem hI] with μ hμ
      obtain ⟨h1, h2⟩ := hDigitIntervalMeasurable μ hμ
      have hμ0 : 0 < μ := by linarith
      have hc : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ0.le
      set w : ι → ℝ≥0 := fun i => (A i m μ - C i m μ) / μ.toNNReal with hw
      have hwc : ∀ i, (w i : ℝ) = (A i m μ - C i m μ : ℝ≥0) / μ := fun i => by simp [hw, hc]
      have hS0 : 0 ≤ ∑ i, ((A i m μ - C i m μ : ℝ≥0) : ℝ) := Finset.sum_nonneg fun i _ => NNReal.coe_nonneg _
      have hsum : ∑ i, (w i : ℝ) = (∑ i, ((A i m μ - C i m μ : ℝ≥0) : ℝ)) / μ := by simp only [hwc, Finset.sum_div]
      have hB := expected_score_gap_le_atom_bound w cls π hπ hρ (a := t / μ)
        (fun i => by rw [hwc]; exact div_le_div_of_nonneg_right (hd i m μ hμ) hμ0.le)
        (by rw [hsum]; exact (div_le_self hS0 h1).trans ((hl m μ hμ).trans hBarycenterTranslationEq))
      calc _ ≤ ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) * (μ ^ 2 * squaredNormExcess w fun j => cls j (τ j)) := by
            refine Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun j _ => (π j (τ j)).2)
            split_ifs with hinj
            · exact (hF m _ hinj μ hμ).le
            · exact mul_nonneg (sq_nonneg _) (squared_norm_excess_nonneg w _)
        _ = μ ^ 2 * ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) * squaredNormExcess w fun j => cls j (τ j) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring
        _ ≤ μ ^ 2 * ((t / μ) ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * (∑ i, (w i : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hB (sq_nonneg _)
        _ = t ^ 2 + (μ / p) ^ 2 * (Fintype.card ι : ℝ) ^ 2 +
              ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * (∑ i, ((A i m μ - C i m μ : ℝ≥0) : ℝ)) ^ 2 := by
            rw [hsum]; field_simp
        _ ≤ t ^ 2 + 1 * (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2 := by
            have hp0 : (0 : ℝ) < p := by linarith
            have h3 : (μ / p) ^ 2 ≤ 1 := by
              rw [div_pow, div_le_one (by positivity)]
              exact pow_le_pow_left₀ hμ0.le h2.le 2
            have h4 := pow_le_pow_left₀ hS0 (hl m μ hμ) 2
            have hk : (0 : ℝ) ≤ ((Fintype.card ι : ℝ) ^ 2 + 2) := by positivity
            gcongr
        _ = t ^ 2 + (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2 := by ring
    _ = (1 / 2) * n * ((logDigitMeasure p).real (openDigitInterval p) * K) := by
      simp only [setIntegral_const, smul_eq_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    _ ≤ (1 / 2) * n * (Real.log p * K) := by gcongr
    _ = _ := by ring

end ShuktaAnalysis.ProjectiveNodeScores
end
end
end

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.DigitPairingBounds
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrationSynthesis

variable {p : ℕ} [Fact p.Prime]


theorem digit_pairing_le_bound_mul_log {f g : ℝ → ℝ≥0} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ μ ∈ openDigitInterval p, (f μ : ℝ) ≤ B)
    (hg : ∀ μ ∈ openDigitInterval p, (g μ : ℝ) ≤ 1) : digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p f) (ShuktaAnalysis.restrictToDigitInterval p g) ≤ B * Real.log p := by
  have := ProjectiveNodeScores.is_finite_measure_log_digit_measure (p := p)
  have hc : ∫ _μ, B ∂logDigitMeasure p = B * Real.log p := by
    simp only [integral_const, smul_eq_mul, ProjectiveNodeScores.log_digit_measure_real_univ]
    ring
  unfold digitWeightPairing
  rw [← hc]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
    (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ openDigitInterval p
  · simp only [restrictToDigitInterval, Set.indicator_of_mem hμ]
    nlinarith [hf μ hμ, hg μ hμ, NNReal.coe_nonneg (f μ), NNReal.coe_nonneg (g μ)]
  · simp [restrictToDigitInterval, Set.indicator_of_notMem hμ, hB]

theorem restricted_digit_pairing_congr_real_mul {f g f' g' : ℝ → ℝ≥0} (h : ∀ μ ∈ openDigitInterval p, (f μ : ℝ) * g μ = f' μ * g' μ) :
    digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p f) (ShuktaAnalysis.restrictToDigitInterval p g) = digitWeightPairing p (ShuktaAnalysis.restrictToDigitInterval p f') (ShuktaAnalysis.restrictToDigitInterval p g') := by
  unfold digitWeightPairing
  congr 1
  funext μ
  by_cases hμ : μ ∈ openDigitInterval p
  · simp only [restrictToDigitInterval, Set.indicator_of_mem hμ]
    exact h μ hμ
  · simp [restrictToDigitInterval, Set.indicator_of_notMem hμ]

end ShuktaAnalysis.DigitPairingBounds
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

namespace ShuktaAnalyticData
variable (w : ShuktaAnalyticData) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ}
include hP

theorem multidigit_assembly_eq_core_image (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) :
    w.assembleDigitBox P n a E = (w.core P).levelSliceRel (Cone.assembleDigitBox (w.sys P hP) n a fun o α => E α o) := by
  unfold ShuktaAnalyticData.assembleDigitBox Cone.assembleDigitBox
  rw [Core.level_slice_finset_box_sum]
  congr 1
  funext α
  simp [ShuktaAnalyticData.specialFiberDigitFiltration, hP]

theorem assemble_digit_box_add {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsBoundedDecreasingDigitProfile n (a α)) (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α))
    {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o α => E α o) :
    w.assembleDigitBox P n (a + b) E = w.assembleDigitBox P n a E ⊞₂ w.assembleDigitBox P n b E := by
  rw [multidigit_assembly_eq_core_image w P hP, multidigit_assembly_eq_core_image w P hP, multidigit_assembly_eq_core_image w P hP, Cone.assemble_digit_box_add (w.sys P hP) ha hb hE,
    Core.core_map_box]

theorem assemble_digit_box_smul {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsBoundedDecreasingDigitProfile n (a α)) (t : ℝ≥0)
    {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o α => E α o) :
    w.assembleDigitBox P n (t • a) E = t • w.assembleDigitBox P n a E := by
  rw [multidigit_assembly_eq_core_image w P hP, multidigit_assembly_eq_core_image w P hP, Cone.assemble_digit_box_smul (w.sys P hP) ha t hE, Core.core_map_smul]

theorem multidigit_assembly_zero_profile {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o α => E α o) :
    w.assembleDigitBox P n (0 : σ → ℕ → ℝ → ℝ≥0) E = 0 := by
  rw [multidigit_assembly_eq_core_image w P hP]
  have h0 : Cone.assembleDigitBox (w.sys P hP) n (0 : σ → ℕ → ℝ → ℝ≥0) (fun o α => E α o) = 0 := by
    unfold Cone.assembleDigitBox
    exact finset_box_fold_eq_zero fun α _ => Cone.assemble_prime_power_zero_profile (w.sys P hP) ((locally_uniform_pi_iff.1 hE).1 α)
  rw [h0, Core.core_map_zero]

theorem move_multidigit_assembly {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsBoundedDecreasingDigitProfile n (a α)) (g : DigitRenamingGroup)
    {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o α => E α o) :
    g • w.assembleDigitBox P n a E = w.assembleDigitBox P n a fun α => renameDigits g (E α) := by
  rw [multidigit_assembly_eq_core_image w P hP, multidigit_assembly_eq_core_image w P hP, ← Core.core_map_action]
  congr 1
  exact (Cone.digit_box_replication_family (w.sys P hP) ha).eqv g _ hE

theorem assemble_digit_box_sum_index {τ : Type} [Fintype τ] [DecidableEq τ] {a : σ ⊕ τ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsBoundedDecreasingDigitProfile n (a α))
    {E : σ ⊕ τ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o α => E α o) :
    w.assembleDigitBox P n a E = w.assembleDigitBox P n (fun α => a (Sum.inl α)) (fun α => E (Sum.inl α)) ⊞₂
      w.assembleDigitBox P n (fun α => a (Sum.inr α)) (fun α => E (Sum.inr α)) := by
  rw [multidigit_assembly_eq_core_image w P hP, multidigit_assembly_eq_core_image w P hP, multidigit_assembly_eq_core_image w P hP, Cone.assemble_digit_box_sum_index (w.sys P hP) ha hE,
    Core.core_map_box]

theorem multidigit_assembly_mean_zero {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsBoundedDecreasingDigitProfile n (a α)) {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hE : IsLocallyUniform fun o α => E α o) : (w.assembleDigitBox P n a E).slopeMoment = 0 := by
  rw [multidigit_assembly_eq_core_image w P hP, ((w.core P).core_map_preserves_law_mean _).2]
  exact IsNonpositiveOnFixedPoints.slopeMoment ((Cone.digit_box_replication_family (w.sys P hP) ha).replication_bound _ hE)

theorem radial_norm_digit_box_le {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsBoundedDecreasingDigitProfile n (a α)) {ϱ : ℝ≥0}
    (h : ∀ α, ∀ μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval (P : ℕ), a α 0 μ ≤ ϱ) {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hE : IsLocallyUniform fun o α => E α o) :
    radialNorm (w.assembleDigitBox P n a E) ≤ ϱ * Real.sqrt (Fintype.card σ * n * Real.log P) := by
  rw [multidigit_assembly_eq_core_image w P hP, ((w.core P).core_map_preserves_pairing_norm _ 0).2]
  exact Cone.radial_norm_digit_box_le (w.sys P hP) ha h hE

/-- The even moments of the assembled filtration are integrable and satisfy the Gaussian double-factorial bound. -/
theorem multidigit_assembly_even_moments {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsBoundedDecreasingDigitProfile n (a α)) {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hE : IsLocallyUniform fun o α => E α o) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ (2 * k)) (w.assembleDigitBox P n a E).slopeMeasure ∧
      ∫ t, t ^ (2 * k) ∂(w.assembleDigitBox P n a E).slopeMeasure ≤
        (Nat.doubleFactorial (2 * k - 1) : ℝ) * radialNorm (w.assembleDigitBox P n a E) ^ (2 * k) := by
  rw [multidigit_assembly_eq_core_image w P hP, ((w.core P).core_map_preserves_law_mean _).1, ((w.core P).core_map_preserves_pairing_norm _ 0).2]
  exact Cone.digit_box_even_moment_le_gaussian (w.sys P hP) ha hE k

theorem digit_box_eq_of_dominated_shear {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsBoundedDecreasingDigitProfile n (a α)) {α γ : σ} (hαγ : α ≠ γ) (i : Fin 2)
    (h : ∀ m, ∀ μ ∈ Shukta.DigitFiltrationSynthesis.openDigitInterval (P : ℕ), a α (m + i) μ ≤ a γ m μ) (β : (ZMod ((P : ℕ) ^ n))ˣ)
    (χ : ZMod ((P : ℕ) ^ n)) {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o α => E α o) :
    w.assembleDigitBox P n a (Function.update E α fun o => β * E α o + ((P : ℕ) : ZMod ((P : ℕ) ^ n)) ^ (i : ℕ) * χ * E γ o) =
      w.assembleDigitBox P n a E := by
  rw [multidigit_assembly_eq_core_image w P hP, multidigit_assembly_eq_core_image w P hP, ← Cone.digit_box_eq_of_dominated_shear (w.sys P hP) ha hαγ i h β χ hE]
  congr 2
  funext o β'
  by_cases hb : β' = α
  · subst hb
    simp
  · simp [Function.update_of_ne hb]

theorem dist_sq_digit_box_eq_sum {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsBoundedDecreasingDigitProfile n (a α)) (hb : ∀ α, IsBoundedDecreasingDigitProfile n (b α))
    {E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform fun o α => E α o) :
    dist (w.assembleDigitBox P n a E) (w.assembleDigitBox P n b E) ^ 2 = ∑ α, Cone.submoduleDimensionGap (P : ℕ) n (a α) (b α) := by
  rw [multidigit_assembly_eq_core_image w P hP, multidigit_assembly_eq_core_image w P hP, (w.core P).isometry_core_filtration_map.dist_eq]
  exact Cone.dist_sq_digit_box_eq_sum (w.sys P hP) ha hb hE
end ShuktaAnalyticData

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

namespace AdjacentProfileAveraging

theorem profile_succ_le_support_shift {γ : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : om (i + 1) ≤ finPredSaturating γ om i := by
  unfold finPredSaturating
  split_ifs with h
  · subst h
    linarith [hom (Nat.zero_le 1), le_max_right γ 0]
  · exact hom (by omega)

theorem lower_theta_profile_le_upper {γ e : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : forwardAverageProfile e om i ≤ backwardAverageProfile γ e om i := by
  unfold forwardAverageProfile backwardAverageProfile
  exact max_le_max (by linarith [profile_succ_le_support_shift (γ := γ) hom i]) le_rfl

theorem upper_theta_profile_antitone_step {γ e : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : backwardAverageProfile γ e om (i + 1) ≤ backwardAverageProfile γ e om i := by
  have h1 : finPredSaturating γ om (i + 1) = om i := by simp [finPredSaturating]
  unfold backwardAverageProfile
  rw [h1]
  exact max_le_max (by linarith [profile_succ_le_support_shift (γ := γ) hom i]) le_rfl

theorem lower_theta_profile_antitone_step {e : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : forwardAverageProfile e om (i + 1) ≤ forwardAverageProfile e om i := by
  unfold forwardAverageProfile
  exact max_le_max (by linarith [hom (show i ≤ i + 2 by omega)]) le_rfl

theorem upper_theta_profile_vanishes_past {γ e : ℝ} (he : 0 ≤ e) {om : ℕ → ℝ} {i₀ : ℕ} (hz : ∀ j, i₀ ≤ j → om j = 0) {i : ℕ}
    (hi : i₀ + 1 ≤ i) : backwardAverageProfile γ e om i = 0 := by
  unfold backwardAverageProfile finPredSaturating
  rw [if_neg (show i ≠ 0 by omega), hz (i - 1) (by omega), hz i (by omega)]
  exact max_eq_right (by linarith)

theorem lower_theta_profile_vanishes_past {e : ℝ} (he : 0 ≤ e) {om : ℕ → ℝ} {i₀ : ℕ} (hz : ∀ j, i₀ ≤ j → om j = 0) {i : ℕ}
    (hi : i₀ ≤ i) : forwardAverageProfile e om i = 0 := by
  unfold forwardAverageProfile
  rw [hz i hi, hz (i + 1) (by omega)]
  exact max_eq_right (by linarith)

theorem backward_average_le_weight_bound_add_one {γ e C : ℝ} {om : ℕ → ℝ} (hC : ∀ j, om j ≤ C) (hγ : γ ≤ 1) (he : 0 ≤ e) (hGrowthOrNonneg : 0 ≤ C) (i : ℕ) :
    backwardAverageProfile γ e om i ≤ C + 1 := by
  unfold backwardAverageProfile finPredSaturating
  split_ifs <;> exact max_le (by linarith [hC 0, hC i, hC (i - 1), max_le hγ zero_le_one]) (by linarith)

theorem forward_average_le_weight_bound_add_one {e C : ℝ} {om : ℕ → ℝ} (hC : ∀ j, om j ≤ C) (he : 0 ≤ e) (hGrowthOrNonneg : 0 ≤ C) (i : ℕ) :
    forwardAverageProfile e om i ≤ C + 1 := by
  unfold forwardAverageProfile
  exact max_le (by linarith [hC i, hC (i + 1)]) (by linarith)

theorem theta_iterate_succ (γ e : ℝ) (N : ℕ) : geometricIteration γ e (N + 1) = thetaSeries γ e (geometricIteration γ e N) :=
  Function.iterate_succ_apply' _ _ _

theorem theta_iterate_succ_vanishes_past {γ e : ℝ} (he : 0 ≤ e) {r i₀ : ℕ} (hz : ∀ j, i₀ ≤ j → geometricIteration γ e r j = 0) {i : ℕ}
    (hi : i₀ + 1 ≤ i) : geometricIteration γ e (r + 1) i = 0 := by
  rw [theta_iterate_succ]
  unfold thetaSeries
  rw [upper_theta_profile_vanishes_past he hz hi, lower_theta_profile_vanishes_past he hz (by omega)]
  norm_num

end AdjacentProfileAveraging

theorem coe_theta_iterate_apply (γ : ℝ → ℝ) (e : ℝ) (N i : ℕ) (μ : ℝ) : ((geometricIteration γ e N i μ : ℝ≥0) : ℝ) = AdjacentProfileAveraging.geometricIteration (γ μ) e N i :=
  Real.coe_toNNReal _ (AdjacentProfileAveraging.theta_iterate_nonneg _ _ _ _)

theorem coe_upper_theta_profile_apply (γ : ℝ → ℝ) (e : ℝ) (N i : ℕ) (μ : ℝ) :
    ((backwardAverageProfile γ e (geometricIteration γ e N) i μ : ℝ≥0) : ℝ) = AdjacentProfileAveraging.backwardAverageProfile (γ μ) e (AdjacentProfileAveraging.geometricIteration (γ μ) e N) i := by
  simp only [backwardAverageProfile, coe_theta_iterate_apply]
  exact Real.coe_toNNReal _ (le_max_right _ _)

theorem coe_lower_theta_profile_apply (γ : ℝ → ℝ) (e : ℝ) (N i : ℕ) (μ : ℝ) :
    ((forwardAverageProfile e (geometricIteration γ e N) i μ : ℝ≥0) : ℝ) = AdjacentProfileAveraging.forwardAverageProfile e (AdjacentProfileAveraging.geometricIteration (γ μ) e N) i := by
  simp only [forwardAverageProfile, coe_theta_iterate_apply]
  exact Real.coe_toNNReal _ (le_max_right _ _)

theorem theta_profile_average_eq_next_iterate (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) :
    (fun i μ => (backwardAverageProfile γ e (geometricIteration γ e N) i μ + forwardAverageProfile e (geometricIteration γ e N) i μ) / 2) = geometricIteration γ e (N + 1) := by
  funext i μ
  apply NNReal.coe_injective
  rw [NNReal.coe_div, NNReal.coe_add, coe_upper_theta_profile_apply, coe_lower_theta_profile_apply, coe_theta_iterate_apply, AdjacentProfileAveraging.theta_iterate_succ]
  simp [AdjacentProfileAveraging.thetaSeries]

theorem theta_iterate_zero (γ : ℝ → ℝ) (e : ℝ) : geometricIteration γ e 0 = 0 :=
  funext fun _ => funext fun _ => Real.toNNReal_zero

theorem lower_theta_iterate_le_upper {γ : ℝ → ℝ} {e : ℝ} (he : 0 ≤ e) (N : ℕ) :
    forwardAverageProfile e (geometricIteration γ e N) ≤ backwardAverageProfile γ e (geometricIteration γ e N) := by
  intro i μ
  rw [← NNReal.coe_le_coe, coe_upper_theta_profile_apply, coe_lower_theta_profile_apply]
  exact AdjacentProfileAveraging.lower_theta_profile_le_upper (AdjacentProfileAveraging.theta_iterate_antitone he N) i

/-- Measurable, bounded, decreasing real slices with finite support give a bounded decreasing digit profile after truncating at zero. -/
theorem bounded_profile_of_real_slices {g : ℝ → ℕ → ℝ} {n : ℕ} {C : ℝ} (hm : ∀ i, Measurable fun μ => g μ i)
    (hC : ∀ i μ, g μ i ≤ C) (ha : ∀ μ i, g μ (i + 1) ≤ g μ i) (hz : ∀ μ i, n ≤ i → g μ i = 0) :
    IsBoundedDecreasingDigitProfile n (fun i μ => (g μ i).toNNReal) := by
  refine ⟨fun i => (hm i).real_toNNReal, ⟨C.toNNReal, fun i μ => Real.toNNReal_le_toNNReal (hC i μ)⟩,
    fun i μ => Real.toNNReal_le_toNNReal (ha μ i), fun i hi => ?_⟩
  funext μ
  simp [hz μ i hi]

theorem upper_theta_profile_eq_pointwise (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) :
    backwardAverageProfile γ e (geometricIteration γ e N) = fun i μ => (AdjacentProfileAveraging.backwardAverageProfile (γ μ) e (AdjacentProfileAveraging.geometricIteration (γ μ) e N) i).toNNReal := by
  funext i μ
  show (AdjacentProfileAveraging.backwardAverageProfile (γ μ) e (fun j => ((geometricIteration γ e N j μ : ℝ≥0) : ℝ)) i).toNNReal = _
  simp only [coe_theta_iterate_apply]

theorem lower_theta_profile_eq_pointwise (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) :
    forwardAverageProfile e (geometricIteration γ e N) = fun i μ => (AdjacentProfileAveraging.forwardAverageProfile e (AdjacentProfileAveraging.geometricIteration (γ μ) e N) i).toNNReal := by
  funext i μ
  show (AdjacentProfileAveraging.forwardAverageProfile e (fun j => ((geometricIteration γ e N j μ : ℝ≥0) : ℝ)) i).toNNReal = _
  simp only [coe_theta_iterate_apply]

theorem real_theta_iterate_vanishes_of_nnreal {γ : ℝ → ℝ} {e : ℝ} {r i₀ : ℕ} (hz : ∀ i, i₀ ≤ i → ∀ μ, geometricIteration γ e r i μ = 0) (μ : ℝ) :
    ∀ j, i₀ ≤ j → AdjacentProfileAveraging.geometricIteration (γ μ) e r j = 0 := by
  intro j hj
  rw [← coe_theta_iterate_apply, hz j hj μ, NNReal.coe_zero]

theorem upper_theta_iterate_profile_bounded {γ : ℝ → ℝ} (hDigitWeightMeasurable : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {r i₀ n : ℕ}
    (hi₀ : i₀ + 1 ≤ n) (hz : ∀ i, i₀ ≤ i → ∀ μ, geometricIteration γ e r i μ = 0) : IsBoundedDecreasingDigitProfile n (backwardAverageProfile γ e (geometricIteration γ e r)) := by
  have hr := AdjacentProfileAveraging.measurable_theta_iterate hDigitWeightMeasurable e r
  rw [upper_theta_profile_eq_pointwise]
  exact bounded_profile_of_real_slices (C := r / 4 + 1) (fun i => by
      unfold AdjacentProfileAveraging.backwardAverageProfile AdjacentProfileAveraging.finPredSaturating
      split_ifs
      · exact ((((hr 0).add (hDigitWeightMeasurable.max measurable_const)).add (hr _)).div_const 2 |>.sub_const e).max measurable_const
      · exact ((((hr _).add (hr i)).div_const 2).sub_const e).max measurable_const)
    (fun i μ => AdjacentProfileAveraging.backward_average_le_weight_bound_add_one (fun j => AdjacentProfileAveraging.theta_iterate_le_count_div_four (hγ μ) he r j) (hγ μ) he (by positivity) i)
    (fun μ i => AdjacentProfileAveraging.upper_theta_profile_antitone_step (AdjacentProfileAveraging.theta_iterate_antitone he r) i)
    (fun μ i hi => AdjacentProfileAveraging.upper_theta_profile_vanishes_past he (real_theta_iterate_vanishes_of_nnreal hz μ) (by omega))

theorem lower_theta_iterate_profile_bounded {γ : ℝ → ℝ} (hDigitWeightMeasurable : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {r i₀ n : ℕ}
    (hi₀ : i₀ + 1 ≤ n) (hz : ∀ i, i₀ ≤ i → ∀ μ, geometricIteration γ e r i μ = 0) : IsBoundedDecreasingDigitProfile n (forwardAverageProfile e (geometricIteration γ e r)) := by
  have hr := AdjacentProfileAveraging.measurable_theta_iterate hDigitWeightMeasurable e r
  rw [lower_theta_profile_eq_pointwise]
  exact bounded_profile_of_real_slices (C := r / 4 + 1) (fun i => by
      unfold AdjacentProfileAveraging.forwardAverageProfile
      exact ((((hr i).add (hr (i + 1))).div_const 2).sub_const e).max measurable_const)
    (fun i μ => AdjacentProfileAveraging.forward_average_le_weight_bound_add_one (fun j => AdjacentProfileAveraging.theta_iterate_le_count_div_four (hγ μ) he r j) he (by positivity) i)
    (fun μ i => AdjacentProfileAveraging.lower_theta_profile_antitone_step (AdjacentProfileAveraging.theta_iterate_antitone he r) i)
    (fun μ i hi => AdjacentProfileAveraging.lower_theta_profile_vanishes_past he (real_theta_iterate_vanishes_of_nnreal hz μ) (by omega))

theorem theta_iterate_bounded_digit_profile {γ : ℝ → ℝ} (hDigitWeightMeasurable : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {N m n : ℕ}
    (hm : m ≤ n) (hz : ∀ μ j, m ≤ j → AdjacentProfileAveraging.geometricIteration (γ μ) e N j = 0) : IsBoundedDecreasingDigitProfile n (geometricIteration γ e N) :=
  bounded_profile_of_real_slices (C := N / 4) (fun i => AdjacentProfileAveraging.measurable_theta_iterate hDigitWeightMeasurable e N i)
    (fun i μ => AdjacentProfileAveraging.theta_iterate_le_count_div_four (hγ μ) he N i)
    (fun μ i => AdjacentProfileAveraging.theta_iterate_antitone he N (Nat.le_succ i)) (fun μ i hi => hz μ i (by omega))

theorem theta_iterate_support_succ_of_history {γ : ℝ → ℝ} {e : ℝ} (he : 0 ≤ e) {N i₀ : ℕ}
    (hz : ∀ r < N, ∀ i, i₀ ≤ i → ∀ μ, geometricIteration γ e r i μ = 0) : ∀ μ j, i₀ + 1 ≤ j → AdjacentProfileAveraging.geometricIteration (γ μ) e N j = 0 := by
  intro μ j hj
  cases N with
  | zero => rfl
  | succ r => exact AdjacentProfileAveraging.theta_iterate_succ_vanishes_past he (real_theta_iterate_vanishes_of_nnreal (hz r (by omega)) μ) hj

open Shukta Shukta.DigitFiltrations MetricCone

theorem dist_le_radial_norm_sum {X : Type} [MetricSpace X] [MetricCone X] (u v : X) : dist u v ≤ radialNorm u + radialNorm v :=
  dist_triangle_right u v 0

end ShuktaAnalysis
end
end
end

