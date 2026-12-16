module

public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import Amplification.Windows.InterpolationScales
public import Amplification.Theta.ProfileInterlacing
import Filtration.Valued.StepComparisons
public import Filtration.Valued.ConvolutionMetric
import ShuktaDegree.AdelicConstruction
public import Shukta.AnalyticPrerequisites
public import NumberFieldTransfer.Filtrations.RationalBoxApproximation
public import DigitFiltration.Projective.SectionSplitting
public import ShuktaDegree.LatticeDegrees
import DigitFiltration.Projective.IndexedConvolution
public import PolynomialFiltration.GeneratedPairings
public import DigitFiltration.Equivariance.PrimePowerActions
public import DigitFiltration.Profiles.CombinationCores
public import DigitFiltration.Windows.AnalyticSetup
public import NumberFieldTransfer.Scalars.PrimeComponents
public import Mathlib
public import NumberFieldTransfer.Scalars.IntegralCoordinates
public import DigitFiltration.Probability.SampleSpaces
public import Amplification.Windows.TrimmedWeights
public import DigitFiltration.Windows.GeometricApproximation
public import DigitFiltration.Replication.IndependentCones
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PrimeEstimate.TiledWindowSums
public import Mathlib.Analysis.Complex.ExponentialBounds
public import NumberFieldTransfer.Nodes.LevelTransitions
public import NumberFieldTransfer.Nodes.PullbackDegrees
public import Amplification.Windows.QuarticTiles

/-! Decodes modular basis residue samples and constructs integral grid approximations with controlled supports, degrees, and rounded projective evaluations. -/

section
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace ModularPivotCoupling
open DigitProbabilityLemmas

theorem exists_matrix_splitting_of_exactness {D : Type} [Fintype D] [DecidableEq D] {m : ℕ} [NeZero m] (r : D → ZMod m) (j : D)
    (u : (ZMod m)ˣ) {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → DigitSampleSpace → (D → ZMod (q α))}
    (hX : IsLocallyUniform fun o α ↦ X α o) {Δ : Type} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Loc Z) (hXZ : Indep (fun o α ↦ X α o) Z)
    (hm : ∀ α, m ≤ q α) :
    ∃ (E : σ → DigitSampleSpace → ZMod m) (Q : (α : σ) → DigitSampleSpace → Fin (q α / m) × ({c // c ≠ j} → ZMod (q α))),
      IsLocallyUniform (fun o α ↦ (E α o, Q α o)) ∧
        Indep (fun o ↦ ((fun α ↦ X α o), (fun α ↦ E α o), (fun α ↦ Q α o))) Z ∧
        ∀ α, uniformEventProb (fun o ↦ X α o ≠ restorePivotCoordinate r j u (E α o, Q α o)) ≤ (m : ℝ) / q α := by
  classical
  let φ := (Equiv.piCongrRight fun α ↦ Equiv.funSplitAt j (ZMod (q α))).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  let e : ((α : σ) → ZMod m × Fin (q α / m)) × ((α : σ) → {c // c ≠ j} → ZMod (q α)) ≃
      ((α : σ) → ZMod m × (Fin (q α / m) × ({c // c ≠ j} → ZMod (q α)))) :=
    { toFun := fun p α ↦ ((p.1 α).1 * (u : ZMod m) + cellGradeComplement r j (p.2 α), ((p.1 α).2, p.2 α))
      invFun := fun p ↦ (fun α ↦ (((p α).1 - cellGradeComplement r j (p α).2.2) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m), (p α).2.1), fun α ↦ (p α).2.2)
      left_inv := fun p ↦ Prod.ext (funext fun α ↦ Prod.ext (by simp) rfl) rfl
      right_inv := fun p ↦ funext fun α ↦ Prod.ext (by simp) rfl }
  obtain ⟨hP, hR, hPR⟩ := locally_uniform_pair_iff.1 (locally_uniform_comp_equiv hX φ)
  have hφZ := hXZ.mono (fun o o' h ↦ congrArg φ h) (determined_by_refl Z)
  obtain ⟨E', Q', hU, hI, hpr⟩ := _root_.ShuktaAnalysis.exists_uniform_remainder_quotient_split hP
    (DigitProbability.loc_map_pair integerNodeProjectiveConv hR.1 Prod.mk) (Indep.box_assoc_on_compatible_points hφZ.symm hPR).2 hm
  have hZR := (hφZ.mono (fun o o' h ↦ congrArg Prod.snd h) (determined_by_refl Z)).symm
  refine ⟨fun α o ↦ E' α o * u + cellGradeComplement r j (fun c ↦ X α o c.1), fun α o ↦ (Q' α o, fun c ↦ X α o c.1),
    locally_uniform_comp_equiv (locally_uniform_pair_iff.2 ⟨hU, hR, hI.mono (fun o o' h ↦ congrArg (fun t α ↦ (t.2.1 α, t.2.2 α)) h)
      (determined_by_pair_right Z _)⟩) e, (Indep.box_assoc_on_compatible_points hI hZR).2.symm.mono (fun o o' h ↦ ?_) (determined_by_refl Z),
    fun α ↦ (DigitProbability.uniform_event_prob_mono fun o ho hB ↦ ho (funext fun c ↦ ?_)).trans (hpr α)⟩
  · simp only [commonRefinement, Prod.mk.injEq, funext_iff] at h ⊢
    have hx : ∀ α c, X α o c = X α o' c := fun α c ↦ if hc : c = j then hc ▸ h.1.1 α else h.2 α ⟨c, hc⟩
    simp only [hx, h.1.2.1, h.1.2.2, and_self, implies_true]
  · by_cases hc : c = j
    · rw [hc, restore_pivot_at_pivot]
      simp only [add_sub_cancel_right, Units.mul_inv_cancel_right]
      unfold DigitFiltrations.liftModularBasisVector at hB
      exact ZMod.val_injective _ (by rw [join_residue_quotient_val]; exact_mod_cast hB)
    · rw [restore_pivot_at_other_coordinate r j u _ ⟨c, hc⟩]

end ModularPivotCoupling

theorem exists_uniform_remainder_quotient_split (w : ShuktaAnalyticData L) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → DigitSampleSpace → modularBasisCoordinates w.D (q α)} (hX : IsLocallyUniform fun o α ↦ X α o) {Δ : Type} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Loc Z)
    (hXZ : Indep (fun o α ↦ X α o) Z) {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace) {n : ℕ} [NeZero ((P : ℕ) ^ n)]
    (hm : ∀ α, (P : ℕ) ^ n ≤ q α) :
    ∃ (Θ : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) (Q : (α : σ) → DigitSampleSpace → Θ α)
      (dec : (α : σ) → ZMod ((P : ℕ) ^ n) × Θ α → modularBasisCoordinates w.D (q α)),
      (∀ α, Function.Injective (dec α)) ∧
        (∀ α e θ, w.readIndexedCoordinate P n (liftModularBasisVector (w.binaryFormBasisPolynomial β) (dec α (e, θ))) = e) ∧
        IsLocallyUniform (fun o α ↦ (E α o, Q α o)) ∧
        Indep (fun o ↦ ((fun α ↦ X α o), (fun α ↦ E α o), (fun α ↦ Q α o))) Z ∧
        ∀ α, uniformEventProb (fun o ↦ X α o ≠ dec α (E α o, Q α o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := by
  obtain ⟨j, hj⟩ := w.exists_basis_residue_is_unit hP β n
  obtain ⟨E, Q, hU, hI, hpr⟩ := ModularPivotCoupling.exists_matrix_splitting_of_exactness
    (fun c ↦ w.readIndexedCoordinate P n (w.binaryFormBasisPolynomial β c)) j hj.unit hX integerNodeProjectiveConv hXZ hm
  refine ⟨_, fun α ↦ inferInstance, fun α ↦ inferInstance, fun α ↦ ⟨(⟨0, Nat.div_pos (hm α) (NeZero.pos _)⟩, 0)⟩, E, Q, fun α ↦ _,
    fun α ↦ ModularPivotCoupling.restore_pivot_coordinate_injective _ j hj.unit hj.unit_spec.symm, fun α e θ ↦ ?_, hU, hI, fun α ↦ by exact_mod_cast hpr α⟩
  rw [w.prime_power_residue_eq_tower_hom hP, indep_focus_of_reassociated_coords]
  simp only [← w.prime_power_residue_eq_tower_hom hP]
  exact ModularPivotCoupling.weighted_sum_restore_pivot_eq _ j hj.unit hj.unit_spec.symm (e, θ)

theorem split_mismatch_prob_le_ratio (w : ShuktaAnalyticData L) {β : L ≃ₐ[ℚ] L} {ω : PrimeWeightDistribution} {S : ℝ} (hS : 1 ≤ S) (hω : w.HasFiniteSupportBound ω) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : HasBoundedPrimeDigitProfiles ω S n a) {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hq : w.ShiftData ω S n q) {X : (α : σ) → DigitSampleSpace → modularBasisCoordinates w.D (q α)} (hX : IsLocallyUniform fun o α ↦ X α o) :
    w.IsRegularShiftedSystem ω S n a fun α ↦ w.liftBasisVariable β (X α) := by
  obtain ⟨hA, hcard, log_node_abs_le_sq⟩ := hst
  obtain ⟨inputSupport, hIX⟩ := hX.1
  refine ⟨fun α ↦ hX.1.local_of_determined_by (fun o o' h ↦ by
    have h' := congrFun h α
    grind), hcard,
    fun P hP ↦ ⟨(hA P hP).1, (hA P hP).2, log_node_abs_le_sq P hP, ?_⟩⟩
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := Nat.cast_pos.2 P.2.pos
  have hScalePowerLowerBound : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  obtain ⟨Θ, hPrependLiftShearMatched, secondStageEnd, iN, E, Q, dec, -, hReductionComparison, hSplitJointlyUniform, -, hpr⟩ := exists_uniform_remainder_quotient_split w (β := β) hX
    (Z := fun _ : DigitSampleSpace ↦ ()) ⟨∅, fun _ _ _ ↦ rfl⟩
    (indep_of_disjoint_coordinate_support hIX (I' := ∅) (fun _ _ _ ↦ rfl) (Finset.disjoint_empty_right _))
    (hω (Finset.mem_coe.2 hP)) (by
    intro α
    have h := (hq α).2 P hP
    have : ((P : ℕ) : ℝ) ^ n ≤ q α := by nlinarith
    exact_mod_cast this)
  let e : ((α : σ) → ZMod ((P : ℕ) ^ n) × Θ α) ≃ ((α : σ) → ZMod ((P : ℕ) ^ n)) × ((α : σ) → Θ α) :=
    { toFun := fun r ↦ (fun α ↦ (r α).1, fun α ↦ (r α).2)
      invFun := fun r α ↦ (r.1 α, r.2 α)
      left_inv := fun r ↦ rfl
      right_inv := fun r ↦ rfl }
  refine ⟨E, DigitProbabilityLemmas.locally_uniform_fst_of_pair (DigitProbabilityLemmas.locally_uniform_comp_equiv hSplitJointlyUniform e), fun α ↦ ?_⟩
  have hScalarSignOrAnnihilation : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos (q α))
  have hFieldAdmissible := (hq α).2 P hP
  calc uniformEventProb (fun o ↦ E α o ≠ w.readIndexedCoordinate P n (w.liftBasisVariable β (X α) o))
      ≤ uniformEventProb (fun o ↦ X α o ≠ dec α (E α o, Q α o)) := measureReal_mono (by
    grind)
    _ ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := hpr α
    _ ≤ matrixDefectLogSum S := by
      rw [div_le_iff₀ hScalarSignOrAnnihilation, matrixDefectLogSum, inv_pow]
      push_cast
      have hS0 : (0 : ℝ) < S ^ 20 := by linarith
      have hPrimePowerComparison := pow_pos hP0 n
      calc ((P : ℕ) : ℝ) ^ n = (S ^ 20)⁻¹ * (((P : ℕ) : ℝ) ^ n * S ^ 20) := by field_simp
        _ ≤ (S ^ 20)⁻¹ * q α := by
          bound

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_rational_slope_grid_approx (w : ShuktaAnalyticData L) {y : w.W.M.F} {R B : ℝ} (h : w.IsRat y R B) {δ R' : ℝ}
    (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ u, w.IsFinitelyGeneratedFiltration u ∧ HasSlopeGrid u δ R' ∧ w.numberFieldFiltrationDegree u ≤ B ∧ dist u y ≤ 2 * δ ∧ |u.slopeMoment| ≤ 2 * δ ∧
      IsWithinSlopeShift (2 * δ) u y := by
  have hm : totalValuation (w.W.M.Sub Unit) = 1 := w.W.mass
  obtain ⟨θ, ⟨hParameterPositive, hGridOffsetLeMesh⟩, hD⟩ := w.filtration_comparison_bound h.fin hδ
  have hPrimaryStepRepresentation : ∀ a, ((y.discretizeLevels δ θ hδ).translateLevels (-θ)).step a = y.step (θ + δ * ⌈a / δ⌉) := by
    simp
  have hlo : ∀ a, a ≤ θ + δ * ⌈a / δ⌉ := by
    intro a
    have h1 := Int.le_ceil (a / δ)
    have h2 : δ * (a / δ) = a := by field_simp
    nlinarith
  have hhi : ∀ a, θ + δ * ⌈a / δ⌉ < a + 2 * δ := by
    intro a
    have h1 := Int.ceil_lt_add_one (a / δ)
    have h2 : δ * (a / δ) = a := by field_simp
    nlinarith
  obtain ⟨hFirstKernelFinite, hSecondKernelFinite⟩ := h.fin
  obtain ⟨hyT, hLowerSlopeOrRadiusBound⟩ := h.range
  have hdist : dist ((y.discretizeLevels δ θ hδ).translateLevels (-θ)) y ≤ 2 * δ := by
    have hr := ValuedFiltration.dist_discretize_le_grid_mul_sqrt_val (θ := θ) hδ y
    rw [hm, Real.sqrt_one, mul_one] at hr
    calc dist ((y.discretizeLevels δ θ hδ).translateLevels (-θ)) y
        ≤ dist ((y.discretizeLevels δ θ hδ).translateLevels (-θ)) (y.discretizeLevels δ θ hδ) + dist (y.discretizeLevels δ θ hδ) y :=
          by bound
      _ = |-θ| + dist y (y.discretizeLevels δ θ hδ) := by
          rw [ValuedFiltration.dist_translate_self_of_total_val_one hm, dist_comm (y.discretizeLevels δ θ hδ) y]
      _ ≤ δ + δ := by
          grind
      _ = 2 * δ := by ring
  refine ⟨(y.discretizeLevels δ θ hδ).translateLevels (-θ), ⟨hFirstKernelFinite.subset ?_, fun a ↦ ?_⟩, ⟨fun a ↦ ?_, ?_, ?_⟩, ?_, hdist, ?_, ?_⟩
  · grind
  · simp_all
  · rw [hPrimaryStepRepresentation a, hPrimaryStepRepresentation (δ * ⌈a / δ⌉)]
    have e : δ * (⌈a / δ⌉ : ℝ) / δ = ⌈a / δ⌉ := by field_simp
    simp_all
  · rw [hPrimaryStepRepresentation]
    apply top_unique
    calc ⊤ = y.step (-R) := hyT.symm
      _ ≤ y.step (θ + δ * ⌈-R' / δ⌉) := y.anti (by grind)
  · grind
  · have e := w.filtration_degree_smul_shift 1 (-θ) (y.discretizeLevels δ θ hδ)
    simp only [one_smul, NNReal.coe_one, one_mul] at e
    rw [e]
    exact hD.trans h.ht
  · have hmn := ValuedFiltration.abs_slope_moment_sub_le_dist hm ((y.discretizeLevels δ θ hδ).translateLevels (-θ)) y
    rw [h.mean, sub_zero] at hmn
    linarith
  · intro a
    rw [hPrimaryStepRepresentation a]
    exact ⟨y.anti (by grind), y.anti (by grind)⟩

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
open MeasureTheory
open scoped NNReal BigOperators
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- A suitable moment order and positive cutoff yield the desired Gaussian tail bound with logarithmic radius growth. -/
private theorem exists_gaussian_tail_cutoff {σ δ} (hσ : 1 ≤ σ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ (a : ℝ) (k : ℕ), 0 < a ∧ 1 ≤ k ∧ a ^ 2 * (2 * k * σ ^ 2 / a ^ 2) ^ k ≤ (δ / 2) ^ 2 ∧
      a + 1 ≤ 20 * σ * (1 + Real.log (σ / δ)) := by
  obtain ⟨L, hProfileFormula⟩ : ∃ L, L = Real.log (σ / δ) := ⟨_, rfl⟩
  obtain ⟨k, hRankOrCardComparison⟩ : ∃ k : ℕ, k = ⌈2 * L⌉₊ + 20 := ⟨_, rfl⟩
  obtain ⟨a, hVectorSupportBound⟩ : ∃ a : ℝ, a = Real.exp 1 * σ * Real.sqrt (2 * k) := ⟨_, rfl⟩
  refine ⟨a, k, ?_⟩
  rw [← hProfileFormula]
  have hScalePositive : 0 < σ := by linarith
  have hAlmostEverywhereCondition : 1 ≤ σ / δ := by rw [le_div_iff₀ hδ]
                                                    linarith
  have hZeroTermFiniteOrScalePos := hProfileFormula ▸ Real.log_nonneg hAlmostEverywhereCondition
  have hExpLogRatio := hProfileFormula ▸ Real.exp_log (by positivity)
  have hCastLower : 1 ≤ k := by omega
  have hEncodedKeyBoundOrFormula : 2 * L + 20 ≤ (k : ℝ) := by
    have := Nat.le_ceil (2 * L)
    simp_all
  have hMomentOrderOrCompatibility : (k : ℝ) ≤ 2 * L + 21 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 2 * L)
    rw [hRankOrCardComparison]
    push_cast
    linarith
  have he0 := Real.exp_pos 1
  have hIndexPos : (0 : ℝ) < k := by exact_mod_cast hCastLower
  have ha0 : 0 < a := by simp_all
  have hSecondConstraint : a ^ 2 = Real.exp 1 ^ 2 * σ ^ 2 * (2 * k) := by
    grind
  refine ⟨ha0, hCastLower, ?_, ?_⟩
  · have hr : 2 * k * σ ^ 2 / a ^ 2 = (Real.exp 1 ^ 2)⁻¹ := by
      grind
    rw [hr, inv_pow, ← pow_mul]
    have hE : Real.exp 1 ^ (2 * k) = Real.exp (2 * k) := by
      simp
    rw [hE, hSecondConstraint]
    have hDualPushMemL2 : 2 * L + 1 ≤ (σ / δ) ^ 2 := by
      have := Real.add_one_le_exp (2 * L)
      rw [show 2 * L = L + L by ring, Real.exp_add, hExpLogRatio] at this
      nlinarith
    have node_count_mul_scale_le_prime : (k : ℝ) ≤ 21 * (σ / δ) ^ 2 := by nlinarith
    have hTailPowerLeMomentExp : (σ / δ) ^ 4 * Real.exp 40 ≤ Real.exp (2 * k) := by
      have h1 : Real.exp (4 * L + 40) ≤ Real.exp (2 * k) := by bound
      have h2 : Real.exp (4 * L + 40) = (σ / δ) ^ 4 * Real.exp 40 := by
        rw [Real.exp_add, show 4 * L = L + L + L + L by ring, Real.exp_add, Real.exp_add, Real.exp_add, hExpLogRatio]
        ring
      linarith
    have hExplicitDecayComparison : (168 : ℝ) ≤ Real.exp 38 := by
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 38 by norm_num)
      nlinarith
    have hExponentFortyComparison : 168 * Real.exp 1 ^ 2 ≤ Real.exp 40 := by
      have : Real.exp 40 = Real.exp 1 ^ 2 * Real.exp 38 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        norm_num
      nlinarith
    have hNormCapEqToleranceMulRatio : σ = δ * (σ / δ) := by field_simp
    rw [show Real.exp 1 ^ 2 * σ ^ 2 * (2 * (k : ℝ)) * (Real.exp (2 * k))⁻¹ =
      Real.exp 1 ^ 2 * σ ^ 2 * (2 * k) / Real.exp (2 * k) by ring, div_le_iff₀ (Real.exp_pos _)]
    set t := σ / δ with ht
    have hPositiveOrNonneg : 0 < t := by positivity
    have hApproachLimitCondition : σ ^ 2 = δ ^ 2 * t ^ 2 := by grind
    rw [hApproachLimitCondition]
    calc Real.exp 1 ^ 2 * (δ ^ 2 * t ^ 2) * (2 * k)
        ≤ Real.exp 1 ^ 2 * (δ ^ 2 * t ^ 2) * (2 * (21 * t ^ 2)) := by gcongr
      _ = δ ^ 2 * t ^ 4 * (168 * Real.exp 1 ^ 2) / 4 := by ring
      _ ≤ δ ^ 2 * t ^ 4 * Real.exp 40 / 4 := by gcongr
      _ = (δ / 2) ^ 2 * (t ^ 4 * Real.exp 40) := by ring
      _ ≤ (δ / 2) ^ 2 * Real.exp (2 * k) := by gcongr
  · have he := Real.exp_one_lt_d9
    have hsq : Real.sqrt (2 * k) ≤ (19 / Real.exp 1) * (1 + L) := by
      rw [Real.sqrt_le_left (by positivity)]
      rw [div_mul_eq_mul_div, div_pow, le_div_iff₀ (by positivity)]
      have hSecondLevelBound : Real.exp 1 ^ 2 ≤ 7.39 := by nlinarith
      nlinarith
    have : a ≤ 19 * σ * (1 + L) := by
      rw [hVectorSupportBound]
      calc Real.exp 1 * σ * Real.sqrt (2 * k) ≤ Real.exp 1 * σ * ((19 / Real.exp 1) * (1 + L)) := by gcongr
        _ = 19 * σ * (1 + L) := by field_simp
    nlinarith


/-- A finite-support partition filtration admits a rational approximation with uniform accuracy on coordinate primes and explicit range and degree bounds. -/
theorem exists_rational_finite_support_approx (w : ShuktaAnalyticData L) {x} (hx : x.HasFiniteFiltrationSupport) {σ δ} (hσ : 1 ≤ σ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hn : radialNorm (w.W.F x) ≤ σ) :
    ∃ y, w.IsRat y (20 * σ * (1 + Real.log (σ / δ))) (w.fieldConstant * (σ + 1)) ∧ dist y (w.W.F x) ≤ δ ∧
      ∀ P ∈ w.CoordinateSubspace, dist (w.reducedSubspaceHom P y) ((w.A.res P).F x) ≤ δ := by
  obtain ⟨a, k, ha0, hCastLower, hExtensionProperty, hra⟩ := exists_gaussian_tail_cutoff hσ hδ hδ₁
  have hUniformConstantNonneg : 0 ≤ w.fieldConstant := by have := w.uniform_field_degree_estimates.hundred
                                                          linarith
  have hm : totalValuation (w.W.M.Sub Unit) = 1 := w.W.mass
  have hIntegratedFormula : (w.W.F x).slopeMoment = 0 := IsNonpositiveOnFixedPoints.slopeMoment (admissible_realization_replication_bound hx)
  have hScaledThirdCondition : 0 < δ / 3 := by positivity
  set a' : ℝ≥0 := ⟨a, ha0.le⟩ with ha'
  have hClipRadiusCastEq : (a' : ℝ) = a := rfl
  have hNormComplementNeZero : 0 < a' := by simpa
  obtain ⟨hfin, hD⟩ := w.uniform_field_degree_estimates.discretized_realization_degree_bound x (δ / 3) 0 hScaledThirdCondition a' hx
  set z := ((w.W.F x).discretizeLevels (δ / 3) 0 hScaledThirdCondition).truncateRange a' with hz
  have hR : HasBoundedSlopeRange z (a' : ℝ) := truncate_has_bounded_slope_range a' _
  have hPrimePointMap := Ext.IsRat.centerBySlopeMoment hfin hR
  have hTruncationLimit : dist (w.W.F x) ((w.W.F x).truncateRange a') ≤ δ / 2 := by
    have h := HasGaussianEvenMomentBounds.opposite_truncation_dist_eq (realization_has_gaussian_moment_bounds hx) hn hNormComplementNeZero hCastLower
    rw [hClipRadiusCastEq] at h
    nlinarith
  have hzx : dist z (w.W.F x) ≤ 5 * δ / 6 := by
    have h1 : dist z ((w.W.F x).truncateRange a') ≤ δ / 3 := by
      have := (ValuedFiltration.lipschitzWith_truncate_range a').dist_le_mul ((w.W.F x).discretizeLevels (δ / 3) 0 hScaledThirdCondition) (w.W.F x)
      simp at this
      exact this.trans (by
    rw [dist_comm]
    have := ValuedFiltration.dist_discretize_le_grid_mul_sqrt_val (θ := 0) hScaledThirdCondition (w.W.F x)
    simp_all)
    have h2 := dist_triangle z ((w.W.F x).truncateRange a') (w.W.F x)
    rw [dist_comm ((w.W.F x).truncateRange a')] at h2
    linarith
  obtain ⟨hc1, hSecondaryRatePos⟩ := DigitFiltrations.centered_dist_le_dist hm z hIntegratedFormula
  have hyx : dist z.centerBySlopeMoment (w.W.F x) ≤ δ := by linarith
  refine ⟨z.centerBySlopeMoment, hPrimePointMap.mono ?_ ?_, hyx, fun P hP ↦ ?_⟩
  · linarith
  · nlinarith
  · have h1 : w.reducedSubspaceHom P z.centerBySlopeMoment = w.toNumberFieldLocalShuktaData.reduceFiltration (w.selectedPair P hP) z.centerBySlopeMoment := by
      rw [ShuktaAnalyticData.reducedSubspaceHom, dif_pos hP] <;> rfl
    have h2 : w.toNumberFieldLocalShuktaData.reduceFiltration (w.selectedPair P hP) (w.W.F x) = (w.A.res P).F x :=
      NumberFieldLocalShuktaData.reduce_realized_filtration w.toNumberFieldLocalShuktaData (w.selectedPair P hP) x hx
    rw [h1, ← h2]
    exact (NumberFieldLocalShuktaData.reduceFiltration_inner_eq w.toNumberFieldLocalShuktaData _ _ _).trans hyx

/-- A local partition with bounded entropy admits a rational filtration approximation with the same accuracy on every coordinate prime. -/
theorem exists_rational_partition_approx (w : ShuktaAnalyticData L) {Γ} {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) {σ δ} (hσ : 1 ≤ σ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hH : H Z ≤ σ ^ 2) :
    ∃ y, w.IsRat y (20 * σ * (1 + Real.log (σ / δ))) (w.fieldConstant * (σ + 1)) ∧ dist y (kernelPartitionFiltration w.W Z) ≤ δ ∧
      ∀ P ∈ w.CoordinateSubspace, dist (w.reducedSubspaceHom P y) (kernelPartitionFiltration (w.A.res P) Z) ≤ δ := by
  have hn : radialNorm (kernelPartitionFiltration w.W Z) ≤ σ := by
    have h2 : radialNorm (kernelPartitionFiltration w.W Z) ^ 2 ≤ σ ^ 2 := by rw [norm_sq_partitionFiltration integerNodeProjectiveConv]
                                                                             simp_all
    nlinarith
  exact exists_rational_finite_support_approx w (kernel_partition_admissible_of_local integerNodeProjectiveConv) hσ hδ hδ₁ hn

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ScalePowerBounds

theorem const_mul_pow_le_of_gap_bound {S C : ℝ} (hS : 100 ≤ S) {k m} (hIndexEq : k ≤ m) (hC : C ≤ 100 ^ (m - k)) :
    C * S ^ k ≤ S ^ m := by
  calc C * S ^ k ≤ 100 ^ (m - k) * S ^ k := by bound
    _ ≤ S ^ (m - k) * S ^ k := by bound
    _ = S ^ m := by rw [← pow_add, Nat.sub_add_cancel hIndexEq]

end ScalePowerBounds

open ScalePowerBounds

/-- Adjoining two finite partition families to a rational filtration admits simultaneous rational approximations with controlled slopes and reductions. -/
theorem ShuktaAnalyticData.exists_rational_double_partition_steps (w : ShuktaAnalyticData L) {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {k : ℕ}
    (hk : (k : ℝ) ≤ G) {σ : ℝ} (hσ : 1 ≤ σ) (hSigmaFixesCompl : σ ≤ S) (π π' : Fin k → IndexedPartitionFiltration RichIndex)
    (hπ : ∀ v, (π v).HasFiniteFiltrationSupport ∧ (π' v).HasFiniteFiltrationSupport) (hn : ∀ v, radialNorm (w.W.F (π v)) ≤ σ ∧ radialNorm (w.W.F (π' v)) ≤ σ)
    {u : w.W.M.F} {R B : ℝ} (hu : w.IsRat u R B) (hR : R ≤ S ^ 3) (hB : B ≤ G) :
    ∃ y : Fin k → w.W.M.F,
      (∀ v, w.IsRat (y v) (R + (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4))
          (B + 2 * w.fieldConstant * (σ + 1) + 40 * w.fieldConstant * (R + (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4) + 1) *
            Real.log G) ∧
        IsWithinSlopeShift (40 * σ * (1 + Real.log (σ * G ^ 2)) + 3) (y v) u) ∧
      ω.HasSmallExceptionalPrimeWeight (2 * k * G⁻¹ ^ 2) fun P ↦ ∀ v,
        dist (w.reducedSubspaceHom P (y v)) ((w.reducedSubspaceHom P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v)) ≤ 4 * G⁻¹ ^ 2 := by
  obtain ⟨⟨hS, hFirstWitnessProperty, hRegularGrowthScaleBound, hΛ⟩, hω, hFieldConstantGrowthBound⟩ := hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hWitnessProperty : w.fieldConstant ≤ S := by
    rcases le_or_gt w.fieldConstant 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num : (10 : ℕ) ≠ 0)).trans hFieldConstantGrowthBound
  have hc0 : 0 ≤ w.fieldConstant := by linarith [w.uniform_field_degree_estimates.hundred]
  have hIntegrandFormula := le_trans (one_le_pow₀ hS1) hFirstWitnessProperty
  have hRequiredSideCondition : (0 : ℝ) < G := by linarith
  have hGroupVolumeUpper : G ≤ G ^ 2 := le_self_pow₀ hIntegrandFormula (by norm_num)
  have hLogArgumentGeOne := Real.log_nonneg hIntegrandFormula
  have hLogScaleComparison : Real.log S ≤ S := (Real.log_le_sub_one_of_pos hS0).trans (by linarith)
  have hScalePositive : (0 : ℝ) < σ := by linarith
  have hStrictThresholdCondition := (const_mul_pow_le_of_gap_bound (C := 10 ^ 7) hS (k := 6) (m := 50) (by norm_num)
    (by norm_num)).trans hFirstWitnessProperty
  have hS2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS1
  have hCubicGrowthBound : S ^ 2 ≤ S ^ 3 := pow_le_pow_right₀ hS1 (by norm_num)
  have hFourthPowerScaleComparison : S ^ 3 ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
  have hScalePowerComparison : S ^ 4 ≤ S ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
  have hExtendedConstraint : S ≤ S ^ 2 := le_self_pow₀ hS1 (by norm_num)
  set δ : ℝ := G⁻¹ ^ 2 with hScaleLowerBoundDef
  have total_error_nonneg : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by bound
  have hInvGrowthSqLeHalfInvNinth : 1 / G ^ 2 ≤ δ := by simp_all
  have hHundredLeGrowthSq : 100 ≤ G ^ 2 := by linarith
  have hGrowthPowTwentyLePrimeWeight : (G ^ 2) ^ 10 ≤ ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hIntegrandFormula (by norm_num)).trans hΛ
  set fixedEntryIndex : ℝ := Real.log (σ * G ^ 2) with hLogGrowthParameterDef
  have hLogToleranceRatioEq : Real.log (σ / δ) = fixedEntryIndex := by simp_all
  have hOneLeNormCapMulGrowthSq : 1 ≤ σ * G ^ 2 := one_le_mul_of_one_le_of_one_le hσ (one_le_pow₀ hIntegrandFormula)
  have hZeroTermFiniteOrScalePos := Real.log_nonneg hOneLeNormCapMulGrowthSq
  have hDualCompSum : fixedEntryIndex ≤ 3 * S := by
    rw [hLogGrowthParameterDef, Real.log_mul hScalePositive.ne' (by positivity), Real.log_pow]
    have := Real.log_le_log hScalePositive hSigmaFixesCompl
    push_cast
    linarith
  set r : ℝ := 20 * σ * (1 + fixedEntryIndex) with hr
  have hr0 : 0 ≤ r := by positivity
  have hrS : r ≤ 80 * S ^ 2 := by
    have hm : σ * (1 + fixedEntryIndex) ≤ S * (1 + 3 * S) := by bound
    linarith
  have hLogLowerBound : Real.log (G ^ 2) = 2 * Real.log G := by simp
  choose p hp using fun v ↦ exists_rational_finite_support_approx w (hπ v).1 hσ total_error_nonneg hδ1 (hn v).1
  choose p' hp' using fun v ↦ exists_rational_finite_support_approx w (hπ v).2 hσ total_error_nonneg hδ1 (hn v).2
  simp only [hLogToleranceRatioEq] at hp hp'
  have hReferenceComparison : R ≤ G ^ 2 := by linarith
  have hRadiusOrFixednessBound : r ≤ G ^ 2 := by linarith
  have hAvailableDegreeBudget := hB.trans hGroupVolumeUpper
  have hPartitionDegreeLeGrowth : w.fieldConstant * (σ + 1) ≤ G := by
    have h1 : w.fieldConstant * (σ + 1) ≤ S * (σ + 1) := mul_le_mul_of_nonneg_right hWitnessProperty (by linarith)
    have h2 : S * (σ + 1) ≤ 2 * S ^ 2 := by nlinarith
    linarith
  have hDegreeBudgetLeGrowth : w.fieldConstant * (σ + 1) ≤ G ^ 2 := hPartitionDegreeLeGrowth.trans hGroupVolumeUpper
  have hFieldConstantLeGrowthSq : w.fieldConstant ≤ G ^ 2 := by linarith
  choose w₁ hw₁ using fun v ↦
    exists_rational_box_with_slope_shift w ω hω hHundredLeGrowthSq hFieldConstantLeGrowthSq hInvGrowthSqLeHalfInvNinth hδ1 hReferenceComparison hRadiusOrFixednessBound hAvailableDegreeBudget hDegreeBudgetLeGrowth hGrowthPowTwentyLePrimeWeight hu (hp v).1
  have hR₁ : R + r + δ ≤ G ^ 2 := by linarith
  have hB₁ : B + w.fieldConstant * (σ + 1) + 10 * w.fieldConstant * (R + r + 1) * Real.log (G ^ 2) ≤ G ^ 2 := by
    rw [hLogLowerBound]
    have hExtensionProperty : 0 ≤ w.fieldConstant * Real.log G := mul_nonneg hc0 hLogArgumentGeOne
    have h0 : w.fieldConstant * Real.log G ≤ S * S := by bound
    have h1 : w.fieldConstant * Real.log G * (R + r + 1) ≤ w.fieldConstant * Real.log G * (82 * S ^ 6) :=
      mul_le_mul_of_nonneg_left (by linarith) hExtensionProperty
    have hNormalizationStep : w.fieldConstant * Real.log G * (82 * S ^ 6) ≤ S * S * (82 * S ^ 6) :=
      mul_le_mul_of_nonneg_right h0 (by positivity)
    have h2 : 20 * (S * S * (82 * S ^ 6)) ≤ G := by
      have e : 20 * (S * S * (82 * S ^ 6)) = 1640 * S ^ 8 := by ring
      rw [e]
      exact (const_mul_pow_le_of_gap_bound (C := 1640) hS (k := 8) (m := 50) (by norm_num) (by norm_num)).trans hFirstWitnessProperty
    have e : 10 * w.fieldConstant * (R + r + 1) * (2 * Real.log G) = 20 * (w.fieldConstant * Real.log G * (R + r + 1)) := by ring
    have hGrowthOrRoundingBudget : 3 * G ≤ G ^ 2 := by nlinarith
    linarith
  choose w₂ hw₂ using fun v ↦
    exists_rational_box_with_slope_shift w ω hω hHundredLeGrowthSq hFieldConstantLeGrowthSq hInvGrowthSqLeHalfInvNinth hδ1 hR₁ hRadiusOrFixednessBound hB₁ hDegreeBudgetLeGrowth hGrowthPowTwentyLePrimeWeight (hw₁ v).1 (hp' v).1
  refine ⟨w₂, fun v ↦ ⟨(hw₂ v).1.mono ?_ ?_, ((hw₂ v).2.2.1.trans (hw₁ v).2.2.1).mono ?_⟩, ?_⟩
  · linarith
  · rw [hLogLowerBound]
    have e : B + 2 * w.fieldConstant * (σ + 1) + 40 * w.fieldConstant * (R + (40 * σ * (1 + fixedEntryIndex) + 4) + 1) * Real.log G -
        (B + w.fieldConstant * (σ + 1) + 10 * w.fieldConstant * (R + r + 1) * (2 * Real.log G) + w.fieldConstant * (σ + 1) +
          10 * w.fieldConstant * (R + r + δ + r + 1) * (2 * Real.log G)) =
          20 * (w.fieldConstant * Real.log G * (r + 8 - δ)) := by
      rw [hr]
      ring
    have := mul_nonneg (mul_nonneg hc0 hLogArgumentGeOne) (show 0 ≤ r + 8 - δ by linarith)
    linarith
  · linarith
  · have hPointwiseSquaredBound := PrimeWeightDistribution.exceptional_weight_finset_forall ω Finset.univ (fun _ ↦ δ + δ) _ fun v _ ↦ (fun v ↦ PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω (hw₂ v).2.2.2 (hw₁ v).2.2.2) v
    refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω hPointwiseSquaredBound ?_ fun P hSelectedWitnessCondition hQ v ↦ ?_
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
    · obtain ⟨⟨h₂, -⟩, ⟨h₁, -⟩⟩ := hQ v (Finset.mem_univ v)
      have hPrimeInCoordinateSupport : P ∈ w.CoordinateSubspace := by bound
      have hpP := (hp v).2.2 P hPrimeInCoordinateSupport
      have hSecondPartitionReductionDistLe := (hp' v).2.2 P hPrimeInCoordinateSupport
      calc dist (w.reducedSubspaceHom P (w₂ v)) ((w.reducedSubspaceHom P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v))
          ≤ dist (w.reducedSubspaceHom P (w₂ v)) (w.reducedSubspaceHom P (w₁ v) ⊞₂ w.reducedSubspaceHom P (p' v)) +
              dist (w.reducedSubspaceHom P (w₁ v) ⊞₂ w.reducedSubspaceHom P (p' v))
                ((w.reducedSubspaceHom P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v)) := dist_triangle _ _ _
        _ ≤ δ + (dist (w.reducedSubspaceHom P (w₁ v)) (w.reducedSubspaceHom P u ⊞₂ (w.A.res P).F (π v)) +
              dist (w.reducedSubspaceHom P (p' v)) ((w.A.res P).F (π' v))) := add_le_add h₂ (dist_box_le_sum_dist _ _ _ _)
        _ ≤ δ + ((δ + δ) + δ) := by
            gcongr
            exact (dist_triangle _ _ _).trans (add_le_add h₁ (by
        have := dist_box_le_sum_dist (w.reducedSubspaceHom P u) (w.reducedSubspaceHom P (p v)) (w.reducedSubspaceHom P u) ((w.A.res P).F (π v))
        rw [dist_self, zero_add] at this
        exact this.trans hpP))
        _ = 4 * G⁻¹ ^ 2 := by rw [hScaleLowerBoundDef]
                              ring

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem det_map_eq_one_of_det_eq_one {K : Type} [Field K] (f : 𝓞 L →+* K) (t : Matrix (Fin 2) (Fin 2) (𝓞 L)) (h : t.det = 1) :
    (t.map f).det = 1 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_one]

theorem mapped_first_row_cross_mul_ne {K : Type} [Field K] (f : 𝓞 L →+* K) {t t' : Matrix (Fin 2) (Fin 2) (𝓞 L)}
    (h : f (t 0 0 * t' 0 1 - t 0 1 * t' 0 0) ≠ 0) : (t.map f) 0 0 * (t'.map f) 0 1 ≠ (t.map f) 0 1 * (t'.map f) 0 0 := by
  aesop

def integralNodeFrame (w : ShuktaAnalyticData L) {k : ℕ} (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (hMatrixDetNeZero : ∀ v, (integralNodeMatrices v).det = 1)
    (hap : Pairwise fun v v' ↦ integralNodeMatrices v 0 0 * integralNodeMatrices v' 0 1 - integralNodeMatrices v 0 1 * integralNodeMatrices v' 0 0 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, PolynomialFiltrations.IsBoundedIntegralFiltration (y v) R) : PolynomialFiltrations.DivisorFiltrationData w.W.M k where
  g v := toF (integralNodeMatrices v)
  det v := by
    rw [det_map_eq_one_of_det_eq_one _ _ (hMatrixDetNeZero v)]
    simp
  pairwise_distinct_directions v v' hvv' := mapped_first_row_cross_mul_ne _ ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 L) L)).2 (hap hvv'))
  z := y
  R _ := R
  int := hy

theorem integral_frame_eval_point_admissible w {k : ℕ} {integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (hMatrixDetNeZero : ∀ v, (integralNodeMatrices v).det = 1)
    hap {p : 𝓞 L × 𝓞 L}
    (hp : IsCoprime p.1 p.2) (hoff : ∀ v, integralNodeMatrices v 0 0 * p.1 + integralNodeMatrices v 0 1 * p.2 ≠ 0) (y : Fin k → w.W.M.F) R
    (hy : ∀ v, PolynomialFiltrations.IsBoundedIntegralFiltration (y v) R) : (integralNodeFrame w integralNodeMatrices hMatrixDetNeZero hap y R hy).IsOffDivisor ((p.1 : L), (p.2 : L)) := by
  refine ⟨fun h0 ↦ ?_, fun v ↦ ?_⟩
  · have h1 := NumberField.RingOfIntegers.coe_eq_zero_iff.1 (congrArg Prod.fst h0)
    have h2 := NumberField.RingOfIntegers.coe_eq_zero_iff.1 (congrArg Prod.snd h0)
    rw [h1, h2] at hp
    exact not_isCoprime_zero_zero hp
  bound

theorem rounded_conv_eq_integral_frame_eval (w : ShuktaAnalyticData L) {k} {integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} hMatrixDetNeZero
    (hap : Pairwise fun v v' ↦ integralNodeMatrices v 0 0 * integralNodeMatrices v' 0 1 - integralNodeMatrices v 0 1 * integralNodeMatrices v' 0 0 ≠ 0) {p : 𝓞 L × 𝓞 L}
    (hp : IsCoprime p.1 p.2) (hoff : ∀ v, integralNodeMatrices v 0 0 * p.1 + integralNodeMatrices v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint L}
    (hnd : ∀ v, ((integralNodeMatrices v 0 0 : 𝓞 L) : L) * (PolynomialFiltrations.toRealCoordinates (nd v)).1 + ((integralNodeMatrices v 0 1 : 𝓞 L) : L) * (PolynomialFiltrations.toRealCoordinates (nd v)).2 = 0)
    {N} (hN : ∀ u, u ∈ N ↔ u ∈ Set.range nd) (z : OnePoint L → w.W.M.F) {R}
    hz {s} (hs : (PolynomialFiltrations.toRealCoordinates s).1 * (p.2 : L) = (PolynomialFiltrations.toRealCoordinates s).2 * (p.1 : L)) :
    roundedConv N z R s = (integralNodeFrame w integralNodeMatrices hMatrixDetNeZero hap (fun v ↦ z (nd v)) R hz).evaluationFiber ((p.1 : L), (p.2 : L)) := by
  rw [rounded_conv_eq_of_enumeration (integralNodeFrame w integralNodeMatrices hMatrixDetNeZero hap (fun v ↦ z (nd v)) R hz) N z R nd hN
    (fun v ↦ by
      aesop) (fun v ↦ rfl) (fun v ↦ le_rfl) s]
  exact frame_eval_eq_of_cross_mul_eq _ (projective_point_rep_ne_zero s) (integral_frame_eval_point_admissible w hMatrixDetNeZero hap hp hoff _ R hz) hs

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Evaluates the first row of an integral matrix as a linear form after mapping its entries to a field. -/
def mappedFirstRowForm {K : Type} [Field K] (f : 𝓞 L →+* K) (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) (x : K × K) : K :=
  f (g 0 0) * x.1 + f (g 0 1) * x.2

theorem frame_node_form_eq_mapped_row {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {k : ℕ} (D : PolynomialFiltrations.DivisorFiltrationData M k) (f : 𝓞 L →+* K)
    {integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (hg : ∀ v, D.g v = (integralNodeMatrices v).map f) v x :
    D.windowLogLinearForm v x = mappedFirstRowForm f (integralNodeMatrices v) x := by
  simp [PolynomialFiltrations.DivisorFiltrationData.windowLogLinearForm, mappedFirstRowForm, hg]

def boundedIntegralNodeFrame (w : ShuktaAnalyticData L) {k : ℕ} (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (hMatrixDetNeZero : ∀ v, (integralNodeMatrices v).det = 1)
    (hap : Pairwise fun v v' ↦ integralNodeMatrices v 0 0 * integralNodeMatrices v' 0 1 - integralNodeMatrices v 0 1 * integralNodeMatrices v' 0 0 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, PolynomialFiltrations.IsBoundedIntegralFiltration (y v) R) (hfin : ∀ v, w.IsFinitelyGeneratedFiltration (y v)) (Hn : ℕ) (hScaledSizeComparison : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((integralNodeMatrices v i j : 𝓞 L) : L) ≤ Hn) : w.IntegralNumberFieldNodeFamily k :=
  { integralNodeFrame w integralNodeMatrices hMatrixDetNeZero hap y R hy with
    integralNodeMatrices := integralNodeMatrices
    cast := fun _ ↦ rfl
    one := hMatrixDetNeZero
    fin := hfin
    H := Hn
    one_le := hScaledSizeComparison
    bound := hH }

theorem integral_frame_total_radius_eq (w : ShuktaAnalyticData L) {k} (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (hMatrixDetNeZero : ∀ v, (integralNodeMatrices v).det = 1)
    hap (y : Fin k → w.W.M.F) R
    (hy : ∀ v, PolynomialFiltrations.IsBoundedIntegralFiltration (y v) R) : ((integralNodeFrame w integralNodeMatrices hMatrixDetNeZero hap y R hy).totalWindowRadius : ℝ) = k * R := by
  simp [PolynomialFiltrations.DivisorFiltrationData.totalWindowRadius, integralNodeFrame]

theorem indexed_rounded_conv_eq_frame_eval (w : ShuktaAnalyticData L) {k : ℕ} {integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (hMatrixDetNeZero : ∀ v, (integralNodeMatrices v).det = 1)
    (hap : Pairwise fun v v' ↦ integralNodeMatrices v 0 0 * integralNodeMatrices v' 0 1 - integralNodeMatrices v 0 1 * integralNodeMatrices v' 0 0 ≠ 0) {p : 𝓞 L × 𝓞 L}
    (hp : IsCoprime p.1 p.2) (hoff : ∀ v, integralNodeMatrices v 0 0 * p.1 + integralNodeMatrices v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint L}
    (hnd : ∀ v, mappedFirstRowForm (algebraMap (𝓞 L) L) (integralNodeMatrices v) (PolynomialFiltrations.toRealCoordinates (nd v)) = 0) (z : OnePoint L → w.W.M.F) {R}
    hz {s} (hs : (PolynomialFiltrations.toRealCoordinates s).1 * (p.2 : L) = (PolynomialFiltrations.toRealCoordinates s).2 * (p.1 : L)) :
    specializedLineFiltration nd z R s = (integralNodeFrame w integralNodeMatrices hMatrixDetNeZero hap (fun v ↦ z (nd v)) R hz).evaluationFiber ((p.1 : L), (p.2 : L)) := by
  classical
  exact rounded_conv_eq_integral_frame_eval w hMatrixDetNeZero hap hp hoff hnd (fun u ↦ by simp) z hz hs

theorem rounded_conv_local_defect_bounds (w : ShuktaAnalyticData L) {k : ℕ} (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (hMatrixDetNeZero : ∀ v, (integralNodeMatrices v).det = 1)
    (hap : Pairwise fun v v' ↦ integralNodeMatrices v 0 0 * integralNodeMatrices v' 0 1 - integralNodeMatrices v 0 1 * integralNodeMatrices v' 0 0 ≠ 0) {Hn : ℕ} (hScaledSizeComparison : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((integralNodeMatrices v i j : 𝓞 L) : L) ≤ Hn) {p : 𝓞 L × 𝓞 L} (hp : IsCoprime p.1 p.2)
    (hp₁ : NumberField.house (p.1 : L) ≤ Hn) (hp₂ : NumberField.house (p.2 : L) ≤ Hn)
    (hoff : ∀ v, integralNodeMatrices v 0 0 * p.1 + integralNodeMatrices v 0 1 * p.2 ≠ 0)
    (nd : Fin k → OnePoint L) (hnd : ∀ v, mappedFirstRowForm (algebraMap (𝓞 L) L) (integralNodeMatrices v) (PolynomialFiltrations.toRealCoordinates (nd v)) = 0)
    (z : OnePoint L → w.W.M.F) {R : ℕ} (hfin : ∀ v, w.IsFinitelyGeneratedFiltration (z (nd v))) (hz : ∀ v, PolynomialFiltrations.IsBoundedIntegralFiltration (z (nd v)) R)
    (s : OnePoint L) (hs : (PolynomialFiltrations.toRealCoordinates s).1 * (p.2 : L) = (PolynomialFiltrations.toRealCoordinates s).2 * (p.1 : L)) :
    w.IsFinitelyGeneratedFiltration (specializedLineFiltration nd z R s) ∧ HasBoundedSlopeRange (specializedLineFiltration nd z R s) (k * R) ∧
      (specializedLineFiltration nd z R s).slopeMoment = ∑ v, (z (nd v)).slopeMoment ∧
      ∃ squaredNormExcess : LiftedFiltration L → ℝ, (∀ q, 0 ≤ squaredNormExcess q) ∧
        (∀ T : Finset (LiftedFiltration L), ∑ q ∈ T, squaredNormExcess q * w.normalizedPrimeLogWeight q ≤
          2 * k * R * (∑ v, w.numberFieldFiltrationDegree (z (nd v)) + w.fieldConstant * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * k * R))) ∧
        ∀ q : LiftedFiltration L,
          (Pairwise fun v v' ↦ q.1.ι (integralNodeMatrices v 0 0 * integralNodeMatrices v' 0 1 - integralNodeMatrices v 0 1 * integralNodeMatrices v' 0 0) ≠ 0) →
          (∀ v, q.1.ι (integralNodeMatrices v 0 0 * p.1 + integralNodeMatrices v 0 1 * p.2) ≠ 0) →
          ∀ targetNodes : Fin k → OnePoint (primeFieldAlgClosure q.1.P), (∀ v, mappedFirstRowForm q.1.ι (integralNodeMatrices v) (PolynomialFiltrations.toRealCoordinates (targetNodes v)) = 0) →
          ∀ z' : OnePoint (primeFieldAlgClosure q.1.P) → (w.A.res q.1.P).M.F, (∀ v, z' (targetNodes v) = w.reduceFiltration q (z (nd v))) →
          ∀ s' : OnePoint (primeFieldAlgClosure q.1.P), (PolynomialFiltrations.toRealCoordinates s').1 * q.1.ι p.2 = (PolynomialFiltrations.toRealCoordinates s').2 * q.1.ι p.1 →
            dist (w.reduceFiltration q (specializedLineFiltration nd z R s)) (specializedLineFiltration targetNodes z' R s') ^ 2 ≤ 4 * k * R * squaredNormExcess q := by
  classical
  set D := integralNodeFrame w integralNodeMatrices hMatrixDetNeZero hap (fun v ↦ z (nd v)) R hz with hD
  set E := boundedIntegralNodeFrame w integralNodeMatrices hMatrixDetNeZero hap (fun v ↦ z (nd v)) R hz hfin Hn hScaledSizeComparison hH with hE
  have hF := indexed_rounded_conv_eq_frame_eval w hMatrixDetNeZero hap hp hoff hnd z hz hs
  have e1 : (E.totalWindowRadius : ℝ) = k * R := integral_frame_total_radius_eq w integralNodeMatrices hMatrixDetNeZero hap (fun v ↦ z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have hFirstDerivedBound : (∑ v, w.numberFieldFiltrationDegree (E.z v)) = ∑ v, w.numberFieldFiltrationDegree (z (nd v)) := rfl
  have hIntegralEvalPointAdmissible := integral_frame_eval_point_admissible w hMatrixDetNeZero hap hp hoff _ R hz
  have hRoundedConvFrameFormula : specializedLineFiltration nd z R s = D.divisorFiltration.evaluationFiber (PolynomialFiltrations.toRealCoordinates s) := by
    unfold specializedLineFiltration
    exact rounded_conv_eq_of_enumeration D _ z R nd (fun u ↦ by simp)
      (fun v ↦ by aesop)
      (fun v ↦ rfl) (fun v ↦ le_rfl) s
  have hp0 : p ≠ 0 := fun h0 ↦ by
    have h2 := congrArg Prod.snd h0
    rw [(congrArg Prod.fst h0), h2] at hp
    exact not_isCoprime_zero_zero hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hF]
    have hN : w.IsFinitelyGeneratedFiltration (D.divisorFiltration.evaluationFiber ((p.1 : L), (p.2 : L))) := (w.uniform_field_degree_estimates.node E p Hn hp0 hScaledSizeComparison hp₁ hp₂).1
    rwa [PolynomialFiltrations.DivisorFiltrationData.generated_fiber_eq_of_avoids_nodes D hIntegralEvalPointAdmissible] at hN
  · rw [hRoundedConvFrameFormula, ← e1]
    exact bounded_slope_range_of_integral_grid (PolynomialFiltrations.DivisorFiltrationData.convolution_fiber_has_integral_cutoff D (projective_point_rep_ne_zero s))
  · rw [hRoundedConvFrameFormula]
    exact PolynomialFiltrations.DivisorFiltrationData.generated_fiber_mean_eq_sum D (projective_point_rep_ne_zero s)
  · obtain ⟨squaredNormExcess, h0, hS, hReductionComparison⟩ := w.uniform_field_degree_estimates.goodReduction E
    refine ⟨squaredNormExcess, h0, fun T ↦ (hS T).trans (le_of_eq ?_), ?_⟩
    · grind
    · intro q hReducedRowsProjectivelyDistinct hReductionPointAdmissible targetNodes hTargetNodeRepresentation z' hz' s' hs'
      let E' : PolynomialFiltrations.DivisorFiltrationData (w.A.res q.1.P).M k :=
        { g := fun v ↦ (integralNodeMatrices v).map q.1.ι
          det := fun v ↦ by
            rw [det_map_eq_one_of_det_eq_one _ _ (hMatrixDetNeZero v)]
            exact one_ne_zero
          pairwise_distinct_directions := fun v v' hvv' ↦ mapped_first_row_cross_mul_ne _ (hReducedRowsProjectivelyDistinct hvv')
          z := fun v ↦ w.reduceFiltration q (z (nd v))
          R := fun _ ↦ R
          int := fun v ↦ (w.res q).reduce_preserves_finite_level (hz v) }
      have hPointwiseCompatibility : E.IsNodeFamilyReduction q E' := ⟨fun v ↦ rfl, fun v ↦ rfl, rfl⟩
      have hEvaluationPointOffNodes : E'.IsOffDivisor (q.1.ι p.1, q.1.ι p.2) := by
        refine ⟨(by
        intro h0
        have hc := hp.map q.1.ι
        rw [show q.1.ι p.1 = 0 from congrArg Prod.fst h0, show q.1.ι p.2 = 0 from congrArg Prod.snd h0] at hc
        exact not_isCoprime_zero_zero hc), fun v ↦ ?_⟩
        rw [frame_node_form_eq_mapped_row E' q.1.ι (fun _ ↦ rfl)]
        have h1 := hReductionPointAdmissible v
        rw [map_add, map_mul, map_mul] at h1
        exact h1
      have hb := (hReductionComparison q E' hPointwiseCompatibility).2 p hEvaluationPointOffNodes
      have hF' : specializedLineFiltration targetNodes z' R s' = E'.evaluationFiber (q.1.ι p.1, q.1.ι p.2) := by
        unfold specializedLineFiltration
        rw [rounded_conv_eq_of_enumeration E' _ z' R targetNodes (fun u ↦ by simp)
          (fun v ↦ by bound)
          (fun v ↦ (hz' v).symm) (fun v ↦ le_rfl) s']
        exact frame_eval_eq_of_cross_mul_eq E' (projective_point_rep_ne_zero s') hEvaluationPointOffNodes hs'
      rw [hF, hF']
      calc _ ≤ 4 * (E.totalWindowRadius : ℝ) * squaredNormExcess q := hb
        _ = 4 * k * R * squaredNormExcess q := by grind

theorem rounded_conv_degree_le_of_int_pair (w : ShuktaAnalyticData L) {k : ℕ} (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L))
    (hMatrixDetNeZero : ∀ v, (integralNodeMatrices v).det = 1)
    (hap : Pairwise fun v v' ↦ integralNodeMatrices v 0 0 * integralNodeMatrices v' 0 1 - integralNodeMatrices v 0 1 * integralNodeMatrices v' 0 0 ≠ 0) {Hn : ℕ} (hScaledSizeComparison : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((integralNodeMatrices v i j : 𝓞 L) : L) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, integralNodeMatrices v 0 0 * (p.1 : 𝓞 L) + integralNodeMatrices v 0 1 * (p.2 : 𝓞 L) ≠ 0)
    (nd : Fin k → OnePoint L) (hnd : ∀ v, mappedFirstRowForm (algebraMap (𝓞 L) L) (integralNodeMatrices v) (PolynomialFiltrations.toRealCoordinates (nd v)) = 0)
    (z : OnePoint L → w.W.M.F) {R} (hfin : ∀ v, w.IsFinitelyGeneratedFiltration (z (nd v))) (hz : ∀ v, PolynomialFiltrations.IsBoundedIntegralFiltration (z (nd v)) R)
    (s : OnePoint L) (hs : (PolynomialFiltrations.toRealCoordinates s).1 * (p.2 : L) = (PolynomialFiltrations.toRealCoordinates s).2 * (p.1 : L)) :
    w.numberFieldFiltrationDegree (specializedLineFiltration nd z R s) ≤ ∑ v, w.numberFieldFiltrationDegree (z (nd v)) +
      w.fieldConstant * ((k : ℝ) * R) ^ 2 * (Real.log (2 * Hn * ((k : ℝ) * R + 1)) + ht p) := by
  have hc1 := map_intCast (algebraMap (𝓞 L) L) p.1
  have hSecondaryRatePos := map_intCast (algebraMap (𝓞 L) L) p.2
  set E := boundedIntegralNodeFrame w integralNodeMatrices hMatrixDetNeZero hap (fun v ↦ z (nd v)) R hz hfin Hn hScaledSizeComparison hH with hE
  have hF : specializedLineFiltration nd z R s = E.evaluationFiber ((p.1 : L), (p.2 : L)) := by
    rw [indexed_rounded_conv_eq_frame_eval (p := ((p.1 : 𝓞 L), (p.2 : 𝓞 L))) w hMatrixDetNeZero hap hp.intCast hoff hnd z hz
      (by simp_all)]
    rfl
  have e1 : (E.totalWindowRadius : ℝ) = k * R := integral_frame_total_radius_eq w integralNodeMatrices hMatrixDetNeZero hap (fun v ↦ z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have hFirstDerivedBound : (∑ v, w.numberFieldFiltrationDegree (E.z v)) = ∑ v, w.numberFieldFiltrationDegree (z (nd v)) := rfl
  rw [hF]
  refine (((w.uniform_field_degree_estimates.integral_evaluation_degree_bound E).2 p hp (by
    have h := integral_frame_eval_point_admissible (p := ((p.1 : 𝓞 L), (p.2 : 𝓞 L))) w hMatrixDetNeZero hap hp.intCast hoff (fun v ↦ z (nd v)) R hz
    simpa)).2).trans (le_of_eq ?_)
  simp_all

/-- At an affine integral point away from all nodes, rounded convolution has degree bounded by input degrees and a logarithmic height correction. -/
theorem rounded_conv_degree_le_at_affine_point (w : ShuktaAnalyticData L) {k : ℕ} (integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L))
    (hMatrixDetNeZero : ∀ v, (integralNodeMatrices v).det = 1)
    (hap : Pairwise fun v v' ↦ integralNodeMatrices v 0 0 * integralNodeMatrices v' 0 1 - integralNodeMatrices v 0 1 * integralNodeMatrices v' 0 0 ≠ 0) {Hn : ℕ} (hScaledSizeComparison : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((integralNodeMatrices v i j : 𝓞 L) : L) ≤ Hn) (u : 𝓞 L)
    (hoff : ∀ v, integralNodeMatrices v 0 0 * u + integralNodeMatrices v 0 1 ≠ 0)
    (nd : Fin k → OnePoint L) (hnd : ∀ v, mappedFirstRowForm (algebraMap (𝓞 L) L) (integralNodeMatrices v) (PolynomialFiltrations.toRealCoordinates (nd v)) = 0)
    (z : OnePoint L → w.W.M.F) {R} (hfin : ∀ v, w.IsFinitelyGeneratedFiltration (z (nd v))) (hz : ∀ v, PolynomialFiltrations.IsBoundedIntegralFiltration (z (nd v)) R)
    (s : OnePoint L) (hs : (PolynomialFiltrations.toRealCoordinates s).1 = (PolynomialFiltrations.toRealCoordinates s).2 * (u : L)) :
    w.numberFieldFiltrationDegree (specializedLineFiltration nd z R s) ≤ ∑ v, w.numberFieldFiltrationDegree (z (nd v)) +
      w.fieldConstant * ((k : ℝ) * R) ^ 2 * Real.log (2 * (Hn + NumberField.house (u : L)) * ((k : ℝ) * R + 1)) := by
  have h1 := map_one (algebraMap (𝓞 L) L)
  have hAffineEvaluationAwayFromNodes : ∀ v, integralNodeMatrices v 0 0 * u + integralNodeMatrices v 0 1 * 1 ≠ 0 := by simp_all
  set E := boundedIntegralNodeFrame w integralNodeMatrices hMatrixDetNeZero hap (fun v ↦ z (nd v)) R hz hfin Hn hScaledSizeComparison hH with hE
  have hF : specializedLineFiltration nd z R s = E.evaluationFiber ((u : L), 1) := by
    rw [indexed_rounded_conv_eq_frame_eval (p := (u, 1)) w hMatrixDetNeZero hap isCoprime_one_right hAffineEvaluationAwayFromNodes hnd z hz (by simp_all)]
    rfl
  have e1 : (E.totalWindowRadius : ℝ) = k * R := integral_frame_total_radius_eq w integralNodeMatrices hMatrixDetNeZero hap (fun v ↦ z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have hFirstDerivedBound : (∑ v, w.numberFieldFiltrationDegree (E.z v)) = ∑ v, w.numberFieldFiltrationDegree (z (nd v)) := rfl
  rw [hF]
  refine (((w.uniform_field_degree_estimates.integral_evaluation_degree_bound E).1 u (by
    have h := integral_frame_eval_point_admissible (p := (u, 1)) w hMatrixDetNeZero hap isCoprime_one_right hAffineEvaluationAwayFromNodes (fun v ↦ z (nd v)) R hz
    simpa)).2).trans (le_of_eq ?_)
  simp_all

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
noncomputable section
open scoped NNReal NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta MetricCone DigitFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- When the frame's inputs lie between shifts of a common filtration, its degree at zero is controlled by the input degrees and explicit corrections. -/
theorem frame_eval_zero_degree_le_of_sandwich (w : ShuktaAnalyticData L) {k : ℕ} (hk : 1 ≤ k) (E : w.IntegralNumberFieldNodeFamily k)
    (h₀ : E.IsOffDivisor (0, 1)) {u : w.W.M.F} {R} {ρ : ℕ} (hρ : 1 ≤ ρ) (hLiftFixedByCoordinates : w.IsFinitelyGeneratedFiltration u) (hu : HasBoundedSlopeRange u R)
    (hlo : ∀ v a, (u.translateLevels (-(ρ : ℝ))).step a ≤ (E.z v).step a)
    (hhi : ∀ v a, (E.z v).step a ≤ (u.translateLevels (ρ : ℝ)).step a) :
    w.numberFieldFiltrationDegree (E.evaluationFiber (0, 1)) ≤ ∑ v, w.numberFieldFiltrationDegree (E.z v) + w.fieldConstant * ((k : ℝ) * ρ) ^ 2 * Real.log (2 * E.H) +
      w.fieldConstant * k * (R + 4 * ρ) * Real.log (24 * k * ρ) := by
  classical
  have hZeroCondition : 0 ≤ R := by
    by_contra hneg
    push_neg at hneg
    have hLimitUpperCondition := hu.1.symm.trans (hu.2 (-R) (by linarith))
    have hm1 := w.W.mass
    simp only [RankedSubspaceSystem.totalValuation, hLimitUpperCondition, RankedSubspaceSystem.subspace_rank_bot] at hm1
    simp_all
  have hEnlargedRadiusBound : (1 : ℝ) ≤ ρ := by simp_all
  have hRhoNonneg : (0 : ℝ) < ρ := by linarith
  have hCastLower : (1 : ℝ) ≤ k := by simp_all
  have hUniformConstantNonneg : (0 : ℝ) ≤ w.fieldConstant := by linarith [w.uniform_field_degree_estimates.hundred]
  set c : ℕ := ⌈R / ρ⌉₊ with hc
  have hcR : R ≤ (c : ℝ) * ρ := by
    have := Nat.le_ceil (R / ρ)
    rw [div_le_iff₀ hRhoNonneg] at this
    linarith
  have hGridRadiusProductLt : (c : ℝ) * ρ < R + ρ := by
    have := Nat.ceil_lt_add_one (div_nonneg hZeroCondition hRhoNonneg.le)
    have h3 := mul_lt_mul_of_pos_right this hRhoNonneg
    rwa [add_mul, div_mul_cancel₀ R hRhoNonneg.ne', one_mul] at h3
  have hW : w.IsCommonLevelSubspaceFamily E (fun _ ↦ ρ) (fun j : ℤ ↦ u.step ((j : ℝ) * ρ)) :=
    { anti := fun i j hij ↦ u.anti (by
        simp_all)
      word := fun j ↦ hLiftFixedByCoordinates.2 _
      pos := fun _ ↦ hρ
      le := fun v j ↦ by
        have h := hlo v ((j : ℝ) * ρ)
        simp at h
        grind
      ge := fun v j ↦ by
        have h := hhi v ((j : ℝ) * ρ)
        simp only [ValuedFiltration.step_translate_levels] at h
        grind }
  have key := w.uniform_field_degree_estimates.levelSubspace E hk h₀ (fun _ ↦ ρ) (fun j : ℤ ↦ u.step ((j : ℝ) * ρ)) hW (c + 1) (by
    intro v
    refine ⟨(E.int v).1, ?_, ?_⟩
    · apply top_unique
      have h := hlo v (-(((c + 1) * ρ : ℕ) : ℝ))
      simp only [ValuedFiltration.step_translate_levels] at h
      refine le_trans ?_ h
      rw [← hu.1]
      apply u.anti
      push_cast
      nlinarith
    · apply le_bot_iff.mp
      have h := hhi v ((((c + 1) * ρ : ℕ) : ℝ) + 1)
      simp only [ValuedFiltration.step_translate_levels] at h
      refine le_trans h (le_of_eq (hu.2 _ ?_))
      push_cast
      nlinarith)
  have hsum : ((∑ _v : Fin k, ρ : ℕ) : ℝ) = (k : ℝ) * ρ := by
    simp
  simp only [hsum] at key
  refine key.trans ?_
  have hL : 0 ≤ Real.log (24 * k * ρ) := by bound
  have log_node_abs_le_sq : Real.log (24 * ((k : ℝ) * ρ)) = Real.log (24 * k * ρ) := by ring_nf
  rw [log_node_abs_le_sq]
  have hNormEstimate : ((c + 1 : ℕ) + 2 : ℝ) * ((k : ℝ) * ρ) ≤ (k : ℝ) * (R + 4 * ρ) := by
    push_cast
    nlinarith
  have h3 : w.fieldConstant * (((c + 1 : ℕ) : ℝ) + 2) * ((k : ℝ) * ρ) * Real.log (24 * k * ρ) ≤
      w.fieldConstant * k * (R + 4 * ρ) * Real.log (24 * k * ρ) := by
    calc w.fieldConstant * (((c + 1 : ℕ) : ℝ) + 2) * ((k : ℝ) * ρ) * Real.log (24 * k * ρ)
        = w.fieldConstant * (((((c + 1 : ℕ) : ℝ) + 2) * ((k : ℝ) * ρ)) * Real.log (24 * k * ρ)) := by ring
      _ ≤ w.fieldConstant * (((k : ℝ) * (R + 4 * ρ)) * Real.log (24 * k * ρ)) := by gcongr
      _ = w.fieldConstant * k * (R + 4 * ρ) * Real.log (24 * k * ρ) := by ring
  linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IntegralMatrixNodes

open Classical in
def firstRowKernelPoint {K : Type} [Field K] (f : 𝓞 L →+* K) (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) : OnePoint K :=
  if f (g 0 0) = 0 then OnePoint.infty else ((-(f (g 0 1)) / f (g 0 0) : K) : OnePoint K)

theorem first_row_form_at_kernel_point_eq_zero {K : Type} [Field K] (f : 𝓞 L →+* K) (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) :
    f (g 0 0) * (PolynomialFiltrations.toRealCoordinates (firstRowKernelPoint f g)).1 + f (g 0 1) * (PolynomialFiltrations.toRealCoordinates (firstRowKernelPoint f g)).2 = 0 := by
  unfold firstRowKernelPoint
  split_ifs with h
  · aesop
  · simp [PolynomialFiltrations.toRealCoordinates]
    grind

theorem row_cross_mul_zero_of_common_kernel {K : Type} [Field K] (f : 𝓞 L →+* K) {g h : Matrix (Fin 2) (Fin 2) (𝓞 L)} {x : K × K}
    (hx : x ≠ 0) (hg : f (g 0 0) * x.1 + f (g 0 1) * x.2 = 0) (hh : f (h 0 0) * x.1 + f (h 0 1) * x.2 = 0) :
    f (g 0 0 * h 0 1 - g 0 1 * h 0 0) = 0 := by
  have h1 : (f (g 0 0) * f (h 0 1) - f (g 0 1) * f (h 0 0)) * x.1 = 0 := by
    grind
  aesop

theorem injective_first_row_kernel_point {k : ℕ} {integralNodeMatrices : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)}
    (hap : Pairwise fun v v' ↦ integralNodeMatrices v 0 0 * integralNodeMatrices v' 0 1 - integralNodeMatrices v 0 1 * integralNodeMatrices v' 0 0 ≠ 0) :
    Function.Injective fun v ↦ firstRowKernelPoint (algebraMap (𝓞 L) L) (integralNodeMatrices v) := by
  intro v v' hChannelOrSizeRelation
  by_contra hSideCondition
  have hw := first_row_form_at_kernel_point_eq_zero (algebraMap (𝓞 L) L) (integralNodeMatrices v')
  rw [← show firstRowKernelPoint (algebraMap (𝓞 L) L) (integralNodeMatrices v) = firstRowKernelPoint (algebraMap (𝓞 L) L) (integralNodeMatrices v') from hChannelOrSizeRelation] at hw
  have := row_cross_mul_zero_of_common_kernel (algebraMap (𝓞 L) L) (PolynomialFiltrations.projective_coordinates_ne_zero _) (first_row_form_at_kernel_point_eq_zero _ (integralNodeMatrices v)) hw
  aesop

end IntegralMatrixNodes

namespace IntegralFrameHeightBounds

theorem house_sub_le_add_house (a b : L) : NumberField.house (a - b) ≤ NumberField.house a + NumberField.house b := by
  rw [sub_eq_add_neg]
  refine (NumberField.house_add_le _ _).trans ?_
  have h2 := NumberField.house_mul_le ((-1 : ℤ) : L) b
  rw [NumberField.house_intCast] at h2
  simp_all

/-- The house of the minor formed by two first rows is bounded by twice the square of the entry house bound. -/
theorem house_first_row_minor_le {g g' : Matrix (Fin 2) (Fin 2) (𝓞 L)} {H}
    (hg : ∀ i j, NumberField.house ((g i j : 𝓞 L) : L) ≤ H) (hg' : ∀ i j, NumberField.house ((g' i j : 𝓞 L) : L) ≤ H) :
    NumberField.house (((g 0 0 * g' 0 1 - g 0 1 * g' 0 0 : 𝓞 L)) : L) ≤ 2 * H ^ 2 := by
  have e : (((g 0 0 * g' 0 1 - g 0 1 * g' 0 0 : 𝓞 L)) : L) =
      ((g 0 0 : 𝓞 L) : L) * ((g' 0 1 : 𝓞 L) : L) - ((g 0 1 : 𝓞 L) : L) * ((g' 0 0 : 𝓞 L) : L) := by
    simp
  rw [e]
  refine (house_sub_le_add_house _ _).trans ?_
  have m1 := NumberField.house_mul_le ((g 0 0 : 𝓞 L) : L) ((g' 0 1 : 𝓞 L) : L)
  have hAuxiliaryIdentity := NumberField.house_mul_le ((g 0 1 : 𝓞 L) : L) ((g' 0 0 : 𝓞 L) : L)
  have n1 := NumberField.house_nonneg ((g 0 0 : 𝓞 L) : L)
  have hIntermediateEstimate := NumberField.house_nonneg ((g 0 1 : 𝓞 L) : L)
  have p1 :=
    mul_le_mul (hg 0 0) (hg' 0 1) (NumberField.house_nonneg _) (n1.trans (hg 0 0))
  have p2 :=
    mul_le_mul (hg 0 1) (hg' 0 0) (NumberField.house_nonneg _) (hIntermediateEstimate.trans (hg 0 1))
  nlinarith

/-- The degree correction for an integer grid radius is bounded by the corresponding expression in the unrounded radius and scale. -/
theorem scaled_frame_degree_budget_le {c k t ρ₀ finiteFamilyBound Hn : ℝ} {roundedRadius : ℕ} (hc : 0 ≤ c) (hk : 1 ≤ k) (ht : 1 ≤ t) (hExtensionSpecification : 1 ≤ ρ₀)
    (hEventualFamilyBound : 0 ≤ finiteFamilyBound) (hScaledSizeComparison : 1 ≤ Hn) (hlo : t * ρ₀ + 2 ≤ roundedRadius) (hhi : (roundedRadius : ℝ) ≤ 2 * t * (ρ₀ + 1)) :
    c * (k * roundedRadius) ^ 2 * Real.log (2 * Hn) + c * k * (t * finiteFamilyBound + 4 * roundedRadius) * Real.log (24 * k * roundedRadius) ≤
      4 * c * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
        c * (k * t) * (finiteFamilyBound + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
  have hOneLeScaleMulRadius := one_le_mul_of_one_le_of_one_le ht hExtensionSpecification
  have hRoundedRadiusAtLeastOne : (1 : ℝ) ≤ roundedRadius := by linarith
  have hNodeCountMulRoundedRadiusLe : k * (roundedRadius : ℝ) ≤ 2 * (k * t * (ρ₀ + 1)) := by
    nlinarith
  have hL : 0 ≤ Real.log (2 * Hn) := by bound
  have hsq : (k * (roundedRadius : ℝ)) ^ 2 ≤ 4 * (k * t * (ρ₀ + 1)) ^ 2 := by
    have h0 : 0 ≤ k * (roundedRadius : ℝ) := by positivity
    nlinarith
  have h2 : c * (k * roundedRadius) ^ 2 * Real.log (2 * Hn) ≤ 4 * c * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hc) hL
    linarith
  have hpos : (0 : ℝ) < 24 * k * roundedRadius := by positivity
  have hLogArgumentGeOne : 0 ≤ Real.log (24 * k * roundedRadius) := Real.log_nonneg (by nlinarith)
  have h3 : c * k * (t * finiteFamilyBound + 4 * roundedRadius) * Real.log (24 * k * roundedRadius) ≤
      c * (k * t) * (finiteFamilyBound + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
    have ha : 0 ≤ k * (t * finiteFamilyBound + 4 * roundedRadius) := by positivity
    calc c * k * (t * finiteFamilyBound + 4 * roundedRadius) * Real.log (24 * k * roundedRadius)
        = c * ((k * (t * finiteFamilyBound + 4 * roundedRadius)) * Real.log (24 * k * roundedRadius)) := by ring
      _ ≤ c * ((k * t * (finiteFamilyBound + 8 * (ρ₀ + 1))) * Real.log (48 * (k * t) * (ρ₀ + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (Real.log_le_log hpos (by linarith)) hLogArgumentGeOne (by positivity)) hc
      _ = _ := by ring
  linarith

theorem weighted_defect_ratio_le_third {S δ Λ a X d : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hΛ : S ^ 20 ≤ Λ)
    (ha0 : 0 < a) (ha : a ≤ S) (hDenominatorCondition : 0 ≤ d) (hd : d ≤ S) (hX : X ≤ 5 * S ^ 4) :
    d * (2 * a * X) / (δ ^ 2 / (4 * a) * Λ) ≤ δ / 3 := by
  have hS0 : 0 < S := by linarith
  have total_error_nonneg := lt_of_lt_of_le (by positivity) hδ
  have hPenaltyNonneg := lt_of_lt_of_le (by positivity) hΛ
  have hOneLeToleranceMulScale : 1 ≤ δ * S := by
    rw [div_le_iff₀ hS0] at hδ
    linarith
  have h1 : d * (2 * a * X) * (12 * a) ≤ 120 * S ^ 7 := by
    have e : d * (2 * a * X) * (12 * a) = 24 * (d * a ^ 2) * X := by ring
    rw [e]
    calc 24 * (d * a ^ 2) * X ≤ 24 * (d * a ^ 2) * (5 * S ^ 4) :=
          mul_le_mul_of_nonneg_left hX (by positivity)
      _ ≤ 24 * (S * S ^ 2) * (5 * S ^ 4) := by gcongr
      _ = 120 * S ^ 7 := by ring
  have h2 : 120 * S ^ 7 ≤ δ ^ 3 * Λ := by
    have hAuxiliaryNumericBound : S ^ 2 ≤ S ^ 10 := by bound
    calc 120 * S ^ 7 ≤ S ^ 17 := (by
      have e : S ^ 17 = S ^ 10 * S ^ 7 := by ring
      have h7 := pow_pos hS0 7
      have : 120 ≤ S ^ 10 := by nlinarith
      rw [e]
      nlinarith)
      _ ≤ (δ * S) ^ 3 * S ^ 17 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hOneLeToleranceMulScale)
      _ = δ ^ 3 * S ^ 20 := by ring
      _ ≤ δ ^ 3 * Λ := by gcongr
  have key : d * (2 * a * X) / (δ ^ 2 / (4 * a) * Λ) = d * (2 * a * X) * (12 * a) / (3 * (δ ^ 2 * Λ)) := by
    grind
  rw [key, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

end IntegralFrameHeightBounds

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem IsRat.smul_with_scaled_bounds {w : ShuktaAnalyticData L} {y : w.W.M.F} {R B : ℝ} (hy : w.IsRat y R B) (ξ : ℝ≥0) :
    w.IsRat (ξ • y) (ξ * R) (ξ * B) := hy.smul ξ

theorem integral_slope_bound_of_unit_grid {w : ShuktaAnalyticData L} {z : w.W.M.F} {R' : ℝ} (h : HasSlopeGrid z 1 R') : PolynomialFiltrations.IsBoundedIntegralFiltration z ⌈R'⌉₊ := by
  refine ⟨fun a ↦ ?_, ?_, ?_⟩
  · have := h.1 a
    simp_all
  · apply top_unique
    rw [← h.2.1]
    exact z.anti (by bound)
  · apply h.2.2
    have := Nat.le_ceil R'
    linarith

/-- A scaled rational filtration has a finitely generated integral approximation with controlled range, degree, mean and distance. -/
theorem exists_scaled_grid_approx_of_is_rat (w : ShuktaAnalyticData L) {y : w.W.M.F} {R B : ℝ} (hy : w.IsRat y R B) {l : ℝ} (hl : 1 ≤ l) :
    ∃ (z : w.W.M.F) (N : ℕ), w.IsFinitelyGeneratedFiltration z ∧ PolynomialFiltrations.IsBoundedIntegralFiltration z N ∧ (N : ℝ) ≤ l * R + 3 ∧ |z.slopeMoment| ≤ 2 ∧
      w.numberFieldFiltrationDegree z ≤ l * B ∧ dist z (l.toNNReal • y) ≤ 2 := by
  have hPositiveLimitOrScale : (0 : ℝ) ≤ l := by linarith
  have hZeroCondition : 0 ≤ R := by
    by_contra hneg
    have h2 := hy.range.2 (-R) (by linarith)
    rw [(hy.range.1)] at h2
    have h3 := congrArg (RankedSubspaceSystem.subspaceRank (M := w.W.M)) h2
    rw [RankedSubspaceSystem.subspace_rank_bot, RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, w.W.mass] at h3
    simp_all
  have hy' := IsRat.smul_with_scaled_bounds hy l.toNNReal
  rw [Real.coe_toNNReal _ hPositiveLimitOrScale] at hy'
  obtain ⟨z, hf, hm, hD, hd, hIntegratedFormula, -⟩ := exists_rational_slope_grid_approx w hy' one_pos (le_refl (l * R + 2 * 1))
  refine ⟨z, ⌈l * R + 2 * 1⌉₊, hf, integral_slope_bound_of_unit_grid hm, ?_, by linarith, hD, by linarith⟩
  have hR := mul_nonneg hPositiveLimitOrScale hZeroCondition
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ l * R + 2 * 1)
  linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
@[expose] public section

noncomputable section
open scoped BigOperators
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrations.DigitProbability Shukta.DigitFiltrations.DigitProbabilityLemmas

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] {σ : Type} [Fintype σ] [DecidableEq σ]
  {m : ℕ}

/-- A jointly uniform residue family agrees with the images of the specified variables outside events of uniformly bounded probability. -/
def IsUniformResidueApproximation [NeZero m] (f : O → ZMod m) (τ : ℝ) (E : σ → DigitSampleSpace → ZMod m) (V : σ → DigitSampleSpace → O) :=
  IsLocallyUniform (fun o α ↦ E α o) ∧ ∀ α, uniformEventProb (fun o ↦ E α o ≠ f (V α o)) ≤ τ

namespace ModularBasisDecoding

end ModularBasisDecoding

open GaloisShuktaAnalysis.ModularPivotCoupling
open ModularBasisDecoding in
/-- A unit basis image gives injective residue decoders with uniform codes, preserved independence and coordinate errors bounded by modulus ratios. -/
theorem exists_uniform_basis_residue_decoder [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m)
    (hρ : ∃ j, IsUnit (ρ (b j))) {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → DigitSampleSpace → modularBasisCoordinates D (q α)}
    (hX : IsLocallyUniform fun o α ↦ X α o) {Δ : Type} {Z : DigitSampleSpace → Δ} (integerNodeProjectiveConv : Loc Z)
    (hXZ : Indep (fun o α ↦ X α o) Z) (hm : ∀ α, m ≤ q α) :
    ∃ (Θ : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (E : σ → DigitSampleSpace → ZMod m) (Q : (α : σ) → DigitSampleSpace → Θ α) (dec : (α : σ) → ZMod m × Θ α → modularBasisCoordinates D (q α)),
      (∀ α, Function.Injective (dec α)) ∧ (∀ α e θ, ρ (liftModularBasisVector b (dec α (e, θ))) = e) ∧
        IsLocallyUniform (fun o α ↦ (E α o, Q α o)) ∧
        Indep (fun o ↦ ((fun α ↦ X α o), (fun α ↦ E α o), (fun α ↦ Q α o))) Z ∧
        ∀ α, uniformEventProb (fun o ↦ X α o ≠ dec α (E α o, Q α o)) ≤ (m : ℝ) / q α := by
  obtain ⟨j₀, hj⟩ := hρ
  obtain ⟨E, Q, hU, hI, hpr⟩ := exists_matrix_splitting_of_exactness (fun c ↦ ρ (b c)) j₀ hj.unit hX integerNodeProjectiveConv hXZ hm
  exact ⟨_, fun α ↦ inferInstance, fun α ↦ inferInstance, fun α ↦ ⟨(⟨0, Nat.div_pos (hm α) (NeZero.pos m)⟩, 0)⟩, E, Q, fun α ↦ _,
    fun α ↦ restore_pivot_coordinate_injective _ j₀ hj.unit hj.unit_spec.symm,
    fun α e θ ↦ (indep_focus_of_reassociated_coords b ρ _).trans (weighted_sum_restore_pivot_eq _ j₀ hj.unit hj.unit_spec.symm (e, θ)), hU, hI, hpr⟩

end ShuktaAnalysis.Field
namespace ShuktaAnalysis.Field
open Shukta DigitFiltrations

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace ModularTranslation

theorem fin_prob_exists_le_sum {ι : Type} (s : Finset ι) (A : ι → DigitSampleSpace → Prop) :
    uniformEventProb (fun ω ↦ ∃ j ∈ s, A j ω) ≤ ∑ j ∈ s, uniformEventProb (A j) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [uniformEventProb]
  · intro a s ha ih
    rw [Finset.sum_insert ha]
    refine (DigitProbability.eventProb_le_add_of_covered (A := fun ω ↦ ∃ j ∈ insert a s, A j ω) (B := A a)
      (C := fun ω ↦ ∃ j ∈ s, A j ω) ?_).trans (add_le_add le_rfl ih)
    simp_all

theorem uniform_of_distinct_digit_coordinates {q : ℕ} [NeZero q] {X : DigitSampleSpace → modularBasisCoordinates D q} (hX : IsLocallyUniform X) (j : D) :
    IsLocallyUniform (fun ω ↦ X ω j) :=
  ((locally_uniform_pi_iff (E := fun (j : D) (ω : DigitSampleSpace) ↦ X ω j)).1 hX).1 j

theorem lift_translate_eq_add_of_no_carry b {q} (x : modularBasisCoordinates D q) (t : O)
    (h : ∀ j, (((x j + ((b.repr t j : ℤ) : ZMod q)).val : ℕ) : ℤ) = (x j).val + b.repr t j) :
    liftModularBasisVector b (translateModularCoords b x t) = liftModularBasisVector b x + t := by
  conv_rhs => rw [((b.sum_repr t).symm)]
  simp [liftModularBasisVector, translateModularCoords, reduceBasisCoords, h, add_smul, Finset.sum_add_distrib]

end ModularTranslation

open ModularTranslation in
/-- An independent bounded translation of uniform basis coordinates causes a carry with probability at most the dimension times the bound divided by the modulus. -/
theorem prob_lift_translate_ne_add_le (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q] {X : DigitSampleSpace → modularBasisCoordinates D q} (hX : IsLocallyUniform X)
    {t : DigitSampleSpace → O} (ht : Indep X t) {B : ℕ} (hB : ∀ ω, basisCoeffMaxAbs b (t ω) ≤ B) :
    uniformEventProb (fun ω ↦ liftModularBasisVector b (translateModularCoords b (X ω) (t ω)) ≠ liftModularBasisVector b (X ω) + t ω) ≤ Fintype.card D * B / q := by
  have abs_pair_coords_le_max_natAbs {t} {B} (h : basisCoeffMaxAbs b t ≤ B) j : |((b.repr t j : ℤ) : ℝ)| ≤ B := by
    have h1 :=
      (Finset.le_sup (f := fun j ↦ (b.repr t j).natAbs) (Finset.mem_univ j)).trans h
    exact_mod_cast (by
      linarith)
  have hCoordinateErrorBound := fun j ↦
    DigitProbability.eventProb_modular_wrap_le (X := fun ω ↦ X ω j) (V := fun ω ↦ b.repr (t ω) j) (uniform_of_distinct_digit_coordinates hX j)
      (ht.mono (fun ω ω' h ↦ congrFun h j) (fun ω ω' h ↦ by simp_all))
      (fun ω ↦ abs_pair_coords_le_max_natAbs (hB ω) j)
  calc uniformEventProb _ ≤ uniformEventProb (fun ω ↦ ∃ j ∈ (Finset.univ : Finset D),
        (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠ (X ω j).val + b.repr (t ω) j) := by
        refine DigitProbability.uniform_event_prob_mono fun ω hω ↦ ?_
        by_contra hc
        push_neg at hc
        exact hω (lift_translate_eq_add_of_no_carry b (X ω) (t ω) fun j ↦ hc j (Finset.mem_univ j))
    _ ≤ ∑ j ∈ (Finset.univ : Finset D), uniformEventProb (fun ω ↦
        (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠ (X ω j).val + b.repr (t ω) j) :=
      fin_prob_exists_le_sum _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset D), ((B : ℝ) / q) := by bound
    _ = Fintype.card D * B / q := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end ShuktaAnalysis.Field
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem scale_costs_le_growth_sq {S G : ℝ} (hS : 100 ≤ S) (hG : S ^ 9 ≤ G) :
    1 ≤ G ∧ 1000 * S ^ 3 ≤ G ^ 2 ∧ 2 * S ^ 3 ≤ G ^ 2 ∧ 3 * G + 4 * 10 ^ 5 * S ^ 5 ≤ G ^ 2 := by
  have hFifthLeNinth : S ^ 5 ≤ S ^ 9 := by bound
  have hSmallerPowerLeScale : S ^ 3 ≤ S ^ 9 := by bound
  have hTerminalRelation : (10 : ℝ) ^ 6 ≤ S ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 3
    linarith
  have hMeasurableRepresentativeEq : 10 ^ 6 * G ≤ G ^ 2 := by nlinarith
  grind

private theorem scaled_partition_range_degree_bounds {S c} (hS : 100 ≤ S) (hc0 : 0 ≤ c) :
    0 ≤ 20 * S * (1 + Real.log (S / S⁻¹ ^ 10)) ∧ S * (20 * S * (1 + Real.log (S / S⁻¹ ^ 10))) ≤ 240 * S ^ 3 ∧
      0 ≤ c * (S + 1) ∧ S * (c * (S + 1)) ≤ 2 * c * S ^ 2 := by
  have hS0 : 0 < S := by linarith
  have he : S / S⁻¹ ^ 10 = S ^ 11 := by field_simp
  have hl : Real.log (S / S⁻¹ ^ 10) = 11 * Real.log S := by simp_all
  have hPositiveLimitOrScale : 0 ≤ Real.log S := by bound
  have hLogCardSupportLe : Real.log S ≤ S := by linarith [Real.log_le_sub_one_of_pos hS0]
  rw [hl]
  have hExtendedConstraint : S ≤ S ^ 2 := by nlinarith
  refine ⟨by positivity, ?_, by positivity, by nlinarith⟩
  nlinarith

/-- Bounded nonnegative scaling controls both the rational filtration bounds and the errors of its reductions. -/
private theorem smul_rat_and_reduction_error (w : ShuktaAnalyticData L) {a : w.W.M.F} {R baseScaleDatum S δ : ℝ} (ha : w.IsRat a R baseScaleDatum) (hR : 0 ≤ R)
    (hAuxiliaryBound : 0 ≤ baseScaleDatum) {v : ∀ P : Nat.Primes, (w.A.res P).M.F} (statusFlagWeight : ∀ P ∈ w.CoordinateSubspace, dist (w.reducedSubspaceHom P a) (v P) ≤ δ)
    {c : ℝ≥0} (hc : (c : ℝ) ≤ S) :
    w.IsRat (c • a) (S * R) (S * baseScaleDatum) ∧ ∀ P ∈ w.CoordinateSubspace, dist (w.reducedSubspaceHom P (c • a)) (c • v P) ≤ S * δ := by
  have reduced_subspace_hom_smul_with_data (P : Nat.Primes) y : w.reducedSubspaceHom P (c • y) = c • w.reducedSubspaceHom P y := by
    unfold ShuktaAnalyticData.reducedSubspaceHom
    split_ifs with hP
    · exact SubspaceReduction.reduceFiltration_box_eq _ c y
    simp
  refine ⟨(ha.smul c).mono (mul_le_mul_of_nonneg_right hc hR) (mul_le_mul_of_nonneg_right hc hAuxiliaryBound),
    fun P hP ↦ ?_⟩
  rw [reduced_subspace_hom_smul_with_data, dist_scale_cone_points]
  bound

private theorem filtration_box_step (w : ShuktaAnalyticData L) ω (hω : w.HasFiniteSupportBound ω) {Q δ} (hQ : 100 ≤ Q) (hAlphabetScaleGeOne : w.fieldConstant ≤ Q)
    (hδ : 1 / Q ≤ δ) (hδ₁ : δ ≤ 1) (hΛ : Q ^ 10 ≤ ω.Λ) {c b : w.W.M.F} {rCopies rightSlopeRange localUpperBound hDominatingBound : ℝ} (hFactorizationOrBound : rCopies ≤ Q)
    (hRb : rightSlopeRange ≤ Q) (hBc : localUpperBound ≤ Q) (hUniformEstimate : hDominatingBound ≤ Q) (hc : w.IsRat c rCopies localUpperBound) (hb : w.IsRat b rightSlopeRange hDominatingBound)
    {t u : ∀ P : Nat.Primes, (w.A.res P).M.F} {ε e e' : ℝ}
    (hct : ω.HasSmallExceptionalPrimeWeight ε fun P ↦ dist (w.reducedSubspaceHom P c) (t P) ≤ e) (hbu : ∀ P ∈ w.CoordinateSubspace, dist (w.reducedSubspaceHom P b) (u P) ≤ e') :
    ∃ c', w.IsRat c' (rCopies + rightSlopeRange + δ) (localUpperBound + hDominatingBound + 10 * w.fieldConstant * (rCopies + rightSlopeRange + 1) * Real.log Q) ∧
      ω.HasSmallExceptionalPrimeWeight (ε + δ) fun P ↦ dist (w.reducedSubspaceHom P c') (t P ⊞₂ u P) ≤ e + e' + δ := by
  obtain ⟨c', hc', -, hm⟩ := exists_rational_box_approx w ω hω hQ hAlphabetScaleGeOne hδ hδ₁ hFactorizationOrBound hRb hBc hUniformEstimate hΛ hc hb
  refine ⟨c', hc', PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω hct hm) le_rfl fun P hP h ↦ ?_⟩
  have h3 := dist_box_le_sum_dist (w.reducedSubspaceHom P c) (w.reducedSubspaceHom P b) (t P) (u P)
  have h4 := dist_triangle (w.reducedSubspaceHom P c') (w.reducedSubspaceHom P c ⊞₂ w.reducedSubspaceHom P b) (t P ⊞₂ u P)
  linarith [hbu P (hω hP)]

/-- The prescribed range and degree bounds remain valid after increasing the convolution step count by one. -/
private theorem box_step_range_degree_bounds {S L δ B R H k c : ℝ} (hS : 100 ≤ S) (hZeroTermFiniteOrScalePos : 0 ≤ L) (hL : L ≤ 2 * S) (hδ : δ ≤ 1)
    (three_le_node_count : k ≤ 3) (hc0 : 0 ≤ c) (hR : R ≤ (1 + 250 * k) * S ^ 3) (hH : H ≤ B + k * (10 ^ 5 * c) * S ^ 4) :
    R + 240 * S ^ 3 + δ ≤ (1 + 250 * (k + 1)) * S ^ 3 ∧
      H + 2 * c * S ^ 2 + 10 * c * (R + 240 * S ^ 3 + 1) * L ≤ B + (k + 1) * (10 ^ 5 * c) * S ^ 4 := by
  have hCubicGrowthBound : 1 ≤ S ^ 3 := by bound
  refine ⟨by nlinarith, ?_⟩
  have hX : R + 240 * S ^ 3 + 1 ≤ 992 * S ^ 3 := by nlinarith
  have hAdaptedCoordinatePairUniform :=
    (mul_le_mul_of_nonneg_right hX hZeroTermFiniteOrScalePos).trans (mul_le_mul_of_nonneg_left hL (by positivity))
  have hUniformBudgetWitness : 2 * S ^ 2 + 10 * (992 * S ^ 3 * (2 * S)) ≤ 10 ^ 5 * S ^ 4 := by
    nlinarith
  nlinarith

/-- One convolution step preserves rational approximation with explicit polynomial range, degree and exceptional weight bounds. -/
private theorem exists_rat_box_step_with_pow_bounds (w : ShuktaAnalyticData L) ω (hω : w.HasFiniteSupportBound ω) {S G B k} (hS : 100 ≤ S)
    (hWitnessProperty : w.fieldConstant ≤ S) (hGrowthInverseComparison : S ^ 9 ≤ G) (hB : B ≤ 3 * G) (log_node_abs_le_sq : Real.log G ≤ S) (hΛ : G ^ 1000 ≤ ω.Λ)
    (three_le_node_count : k ≤ 3) {c b : w.W.M.F}
    (hc : w.IsRat c ((1 + 250 * k) * S ^ 3) (B + k * (10 ^ 5 * w.fieldConstant) * S ^ 4))
    (hb : w.IsRat b (240 * S ^ 3) (2 * w.fieldConstant * S ^ 2)) {t u : ∀ P : Nat.Primes, (w.A.res P).M.F} {ε e e' : ℝ}
    (hct : ω.HasSmallExceptionalPrimeWeight ε fun P ↦ dist (w.reducedSubspaceHom P c) (t P) ≤ e) (hbu : ∀ P ∈ w.CoordinateSubspace, dist (w.reducedSubspaceHom P b) (u P) ≤ e') :
    ∃ c', w.IsRat c' ((1 + 250 * (k + 1)) * S ^ 3) (B + (k + 1) * (10 ^ 5 * w.fieldConstant) * S ^ 4) ∧
      ω.HasSmallExceptionalPrimeWeight (ε + S⁻¹ ^ 10) fun P ↦ dist (w.reducedSubspaceHom P c') (t P ⊞₂ u P) ≤ e + e' + S⁻¹ ^ 10 := by
  obtain ⟨hIntegrandFormula, hThousandSCubeLeGSq, hTwoSCubeLeGSq, hAvailableDegreeBudget⟩ := scale_costs_le_growth_sq hS hGrowthInverseComparison
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hc0 : 0 ≤ w.fieldConstant := by have := w.uniform_field_degree_estimates.hundred
                                       linarith
  have hδ1 : S⁻¹ ^ 10 ≤ 1 := by bound
  have hCubicGrowthBound : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ hS1
  have hQ : 100 ≤ G ^ 2 := by linarith
  have hSLeCube : S ≤ S ^ 3 := by bound
  have hAlphabetScaleGeOne : w.fieldConstant ≤ G ^ 2 := by linarith
  have hInvGSqLeInvSTenth : 1 / G ^ 2 ≤ S⁻¹ ^ 10 := by
    rw [inv_pow, one_div]
    exact inv_anti₀ (by positivity) (by
      calc S ^ 10 = (S ^ 5) ^ 2 := by ring
        _ ≤ G ^ 2 := pow_le_pow_left₀ (by positivity)
          ((pow_le_pow_right₀ hS1 (by norm_num : 5 ≤ 9)).trans hGrowthInverseComparison) 2)
  have hGSqPowTenLePrimeScale : (G ^ 2) ^ 10 ≤ ω.Λ := by
    calc (G ^ 2) ^ 10 = G ^ 20 := by ring
      _ ≤ G ^ 1000 := pow_le_pow_right₀ hIntegrandFormula (by norm_num)
      _ ≤ ω.Λ := hΛ
  have hZeroTermFiniteOrScalePos : 0 ≤ Real.log (G ^ 2) := by bound
  have hL : Real.log (G ^ 2) ≤ 2 * S := by simp_all
  have hSCubeNonneg : (0 : ℝ) ≤ S ^ 3 := by positivity
  have hFourthPowerScaleComparison : (0 : ℝ) ≤ S ^ 4 := by positivity
  have hConstMulFourthLeFifth : w.fieldConstant * S ^ 4 ≤ S ^ 5 := by
    nlinarith
  have hIndexPos : k * (10 ^ 5 * w.fieldConstant) * S ^ 4 ≤ 3 * 10 ^ 5 * S ^ 5 ∨ k * (10 ^ 5 * w.fieldConstant) * S ^ 4 ≤ 0 := by
    rcases le_or_gt 0 k with hk | hk
    · left
      have h1 :=
        (mul_le_mul_of_nonneg_left hConstMulFourthLeFifth hk).trans (mul_le_mul_of_nonneg_right three_le_node_count (by positivity))
      nlinarith
    · right
      have : 0 ≤ 10 ^ 5 * w.fieldConstant * S ^ 4 := by positivity
      nlinarith
  have hFactorizationOrBound : (1 + 250 * k) * S ^ 3 ≤ G ^ 2 := by nlinarith
  have hUniformEstimate : 2 * w.fieldConstant * S ^ 2 ≤ G ^ 2 := by
    nlinarith
  obtain ⟨c', hc', hm⟩ :=
    filtration_box_step w ω hω hQ hAlphabetScaleGeOne hInvGSqLeInvSTenth hδ1 hGSqPowTenLePrimeScale hFactorizationOrBound (by linarith) (by
    have h5 : 0 ≤ S ^ 5 := by positivity
    grind) hUniformEstimate hc hb hct hbu
  obtain ⟨h1, h2⟩ := box_step_range_degree_bounds (B := B) (c := w.fieldConstant) hS hZeroTermFiniteOrScalePos hL hδ1 three_le_node_count hc0 le_rfl le_rfl
  refine ⟨c', hc'.mono h1 ?_, hm⟩
  linarith

/-- The accumulated degree and approximation costs satisfy the final scale bounds. -/
private theorem combined_cost_and_error_bounds {S c : ℝ} (hS : 100 ≤ S) (hWitnessProperty : c ≤ S) :
    1001 * S ^ 3 ≤ S ^ 7 ∧ 4 * (10 ^ 5 * c) * S ^ 4 ≤ S ^ 30 ∧ 4 * S⁻¹ ^ 10 ≤ S⁻¹ ^ 9 ∧
      4 * (S * S⁻¹ ^ 10 + S⁻¹ ^ 10) ≤ S⁻¹ ^ 8 := by
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by nlinarith
  have h4 : (10 : ℝ) ^ 8 ≤ S ^ 4 := by
    nlinarith
  have h5 : (10 : ℝ) ^ 10 ≤ S ^ 5 := by
    nlinarith
  have hFifthLeTwentyFifth : S ^ 5 ≤ S ^ 25 := by bound
  have hu : S⁻¹ ≤ 1 / 100 := by rw [← one_div]
                                bound
  have hFirstIdentity : S * S⁻¹ = 1 := by field_simp
  have hInvEighthNonneg : 0 ≤ S⁻¹ ^ 8 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith [(by positivity : (0 : ℝ) ≤ S⁻¹ ^ 9)]
  · have e1 : S * S⁻¹ ^ 10 = S⁻¹ ^ 8 * S⁻¹ := by
      field_simp
    nlinarith

/-- A rational filtration approximates convolution with two scaled partitions and two support complements outside a set of small prime weight. -/
theorem ShuktaAnalyticData.exists_rat_approx_four_partition_boxes (w : ShuktaAnalyticData L) {ω : PrimeWeightDistribution} {S G : ℝ} (hreg : w.ShiftScaleData ω S G) {y₀ : w.W.M.F}
    {B : ℝ} (hy₀ : w.IsRat y₀ (S ^ 3) B) (hB : B ≤ 3 * G) {Γ Γ' : Type} {Z : DigitSampleSpace → Γ} {X' : DigitSampleSpace → Γ'}
    (integerNodeProjectiveConv : Loc Z) (hX' : Loc X') (hFirstEntropyBound : H Z ≤ S ^ 2) (hSecondEntropyBound : H X' ≤ S ^ 2) {I I'}
    (hI : H (restrictDigitCoordinates I) ≤ S ^ 2) (hI' : H (restrictDigitCoordinates I') ≤ S ^ 2) {θ T : ℝ≥0} (hθ : (θ : ℝ) ≤ S) (hT : (T : ℝ) ≤ S) :
    ∃ y, w.IsRat y (S ^ 7) (B + S ^ 30) ∧ ω.HasSmallExceptionalPrimeWeight (S⁻¹ ^ 9) fun P ↦
      dist (w.reducedSubspaceHom P y) ((((w.reducedSubspaceHom P y₀ ⊞₂ θ • kernelPartitionFiltration (w.A.res P) X') ⊞₂ T • kernelPartitionFiltration (w.A.res P) Z) ⊞₂
        T • digitSupportComplement (w.A.res P) I) ⊞₂ θ • digitSupportComplement (w.A.res P) I') ≤ S⁻¹ ^ 8 := by
  have exists_rational_complement_approx I {σ δ : ℝ} (hσ : 1 ≤ σ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hn : radialNorm (digitSupportComplement w.W I) ≤ σ) : ∃ y, w.IsRat y (20 * σ * (1 + Real.log (σ / δ))) (w.fieldConstant * (σ + 1)) ∧ dist y (digitSupportComplement w.W I) ≤ δ ∧
        ∀ P ∈ w.CoordinateSubspace, dist (w.reducedSubspaceHom P y) (digitSupportComplement (w.A.res P) I) ≤ δ := exists_rational_finite_support_approx w (digit_complement_input_admissible I) hσ hδ hδ₁ hn
  obtain ⟨⟨hS, hFirstWitnessProperty, hRegularGrowthScaleBound, hΛ⟩, hω, hFieldConstantGrowthBound⟩ := hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hHundredLeAnalyticConstant := w.uniform_field_degree_estimates.hundred
  have hc0 : 0 ≤ w.fieldConstant := by linarith
  have hWitnessProperty := (le_self_pow₀ (by linarith) (by norm_num)).trans hFieldConstantGrowthBound
  have hGrowthInverseComparison := (pow_le_pow_right₀ hS1 (by norm_num : 9 ≤ 50)).trans hFirstWitnessProperty
  obtain ⟨hr0, hr, hFiltrationNormNonneg, hh⟩ := scaled_partition_range_degree_bounds hS hc0
  have total_error_nonneg : 0 < S⁻¹ ^ 10 := by positivity
  have hδ1 : S⁻¹ ^ 10 ≤ 1 := by bound
  have hn : ∀ J : Finset RichIndex, H (restrictDigitCoordinates J) ≤ S ^ 2 → radialNorm (digitSupportComplement w.W J) ≤ S := fun J shift_scale_tendsto_atTop ↦ by
    have h := (digit_complement_moments_norm_sq (W := w.W) J).2
    nlinarith
  obtain ⟨a1, hFirstConstraint, -, hv1⟩ := exists_rational_partition_approx w hX' hS1 total_error_nonneg hδ1 hSecondEntropyBound
  obtain ⟨a2, hSecondConstraint, -, hAuxiliaryUpperBound⟩ := exists_rational_partition_approx w integerNodeProjectiveConv hS1 total_error_nonneg hδ1 hFirstEntropyBound
  obtain ⟨a3, hColumnIntermediateComparison, -, hFirstComplementApprox⟩ := exists_rational_complement_approx I hS1 total_error_nonneg hδ1 (hn I hI)
  obtain ⟨hPairingSelfFormula, ha4, -, hSecondComplementApprox⟩ := exists_rational_complement_approx I' hS1 total_error_nonneg hδ1 (hn I' hI')
  obtain ⟨hb1, hScaledSecondPartitionApprox⟩ := smul_rat_and_reduction_error w hFirstConstraint hr0 hFiltrationNormNonneg hv1 hθ
  obtain ⟨hb2, hScaledFirstPartitionApprox⟩ := smul_rat_and_reduction_error w hSecondConstraint hr0 hFiltrationNormNonneg hAuxiliaryUpperBound hT
  obtain ⟨hBetaCubeAtLeastOne, hScaledFirstComplementApprox⟩ := smul_rat_and_reduction_error w hColumnIntermediateComparison hr0 hFiltrationNormNonneg hFirstComplementApprox hT
  obtain ⟨hSourceControl, hScaledSecondComplementApprox⟩ := smul_rat_and_reduction_error w ha4 hr0 hFiltrationNormNonneg hSecondComplementApprox hθ
  have hy : w.IsRat y₀ ((1 + 250 * 0) * S ^ 3) (B + 0 * (10 ^ 5 * w.fieldConstant) * S ^ 4) :=
    by simp_all
  have m0 : ω.HasSmallExceptionalPrimeWeight 0 fun P ↦ dist (w.reducedSubspaceHom P y₀) (w.reducedSubspaceHom P y₀) ≤ 0 :=
    by simp [PrimeWeightDistribution.HasSmallExceptionalPrimeWeight]
  obtain ⟨c1, hc1, m1⟩ := exists_rat_box_step_with_pow_bounds w ω hω hS hWitnessProperty hGrowthInverseComparison hB hRegularGrowthScaleBound hΛ (by norm_num) hy (hb1.mono hr hh) m0 hScaledSecondPartitionApprox
  obtain ⟨c2, hSecondaryRatePos, hAuxiliaryIdentity⟩ :=
    exists_rat_box_step_with_pow_bounds w ω hω hS hWitnessProperty hGrowthInverseComparison hB hRegularGrowthScaleBound hΛ (by norm_num) hc1 (hb2.mono hr hh) m1 hScaledFirstPartitionApprox
  obtain ⟨hTransportedIdentity, hc3, hSummationBound⟩ :=
    exists_rat_box_step_with_pow_bounds w ω hω hS hWitnessProperty hGrowthInverseComparison hB hRegularGrowthScaleBound hΛ (by norm_num) hSecondaryRatePos (hBetaCubeAtLeastOne.mono hr hh) hAuxiliaryIdentity hScaledFirstComplementApprox
  obtain ⟨fourCycleCellLabels, hProfileCoeffUpperBound, hScaledAuxiliaryBound⟩ :=
    exists_rat_box_step_with_pow_bounds w ω hω hS hWitnessProperty hGrowthInverseComparison hB hRegularGrowthScaleBound hΛ (by norm_num) hc3 (hSourceControl.mono hr hh) hSummationBound hScaledSecondComplementApprox
  obtain ⟨f1, f2, hPairingAdditivityOrBound, hProductBudget⟩ := combined_cost_and_error_bounds hS hWitnessProperty
  refine ⟨fourCycleCellLabels, hProfileCoeffUpperBound.mono (by linarith) (by linarith), ?_⟩
  exact PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω hScaledAuxiliaryBound (by linarith) fun P _ h ↦ h.trans (by linarith)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.SplitEntropyBounds
open ShuktaAnalysis

/-- The entropy error at the prescribed mismatch probability remains below the inverse fourth power after quadratic scaling. -/
theorem scaled_entropy_error_le_inv_pow_four {S τ' h} (hS : 100 ≤ S) (hMismatchToleranceNonneg : 0 ≤ τ') (hτ : τ' ≤ 5 * S * matrixDefectLogSum S)
    (hh₀ : 0 ≤ h) (hh : h ≤ S) : 4 * S * S * entropyMismatchRadius τ' h ≤ S⁻¹ ^ 4 := by
  have hSp : 0 < S := by linarith
  set u := S⁻¹ with hu
  have hu0 : 0 < u := by simp_all
  have hu1 : u ≤ 1 / 100 := inv_le_of_inv_le₀ (by norm_num) (by simpa using hS)
  have hFirstIdentity : S = u⁻¹ := by simp_all
  have hMismatchOrShiftBound : τ' ≤ u ^ 16 * (5 * u ^ 3) := by
    have : 5 * S * matrixDefectLogSum S = u ^ 16 * (5 * u ^ 3) := by
      rw [matrixDefectLogSum, ← hu, hFirstIdentity]
      field_simp
    linarith
  have hc0 : 0 < 5 * u ^ 3 := by positivity
  have hc1 : 5 * u ^ 3 ≤ 1 / 160000 := by
    calc 5 * u ^ 3 ≤ 5 * (1 / 100) ^ 3 := by gcongr
      _ ≤ 1 / 160000 := by norm_num
  have hCardMulLoEq : (5 * u ^ 3) ^ ((3 : ℝ) / 4) ≤ 1 / 400 := by
    calc (5 * u ^ 3) ^ ((3 : ℝ) / 4) ≤ (5 * u ^ 3) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_ge hc0 (by linarith) (by norm_num)
      _ = Real.sqrt (5 * u ^ 3) := by rw [Real.sqrt_eq_rpow]
      _ ≤ 1 / 400 := by
          rw [Real.sqrt_le_left (by norm_num)]
          linarith
  have hr : τ' ^ ((3 : ℝ) / 4) ≤ u ^ 12 * (1 / 400) := by
    calc τ' ^ ((3 : ℝ) / 4) ≤ (u ^ 16 * (5 * u ^ 3)) ^ ((3 : ℝ) / 4) :=
          by bound
      _ = u ^ 12 * (5 * u ^ 3) ^ ((3 : ℝ) / 4) := by
          rw [Real.mul_rpow (by positivity) hc0.le, ← Real.rpow_natCast u 16, ← Real.rpow_mul hu0.le]
          norm_num
      _ ≤ u ^ 12 * (1 / 400) := by gcongr
  have hReplicationSlope : τ' * h ≤ 5 * u ^ 18 := by
    calc τ' * h ≤ u ^ 16 * (5 * u ^ 3) * S := by nlinarith
      _ = 5 * u ^ 18 := by grind
  have hRemainingBound : u ^ 18 ≤ u ^ 12 / 1000 := by
    have : u ^ 6 ≤ 1 / 1000 := by
      nlinarith
    have h12 : 0 < u ^ 12 := by positivity
    nlinarith
  have hk : entropyMismatchRadius τ' h ≤ u ^ 6 / 4 := by
    rw [entropyMismatchRadius, Real.sqrt_le_left (by positivity)]
    nlinarith
  calc 4 * S * S * entropyMismatchRadius τ' h ≤ 4 * S * S * (u ^ 6 / 4) := by gcongr
    _ = u ^ 4 := by grind

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.SplitEntropyBounds
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.ThetaDegreeBounds

theorem dim_mul_log_modulus_le_half_scale {d c S z Q : ℝ} (hDenominatorCondition : 0 ≤ d) (hd : d ≤ c) (hc : 100 ≤ c) (hWitnessProperty : c ^ 10 ≤ S)
    (hWeightNonnegative : 0 ≤ Real.log Q) (hQ : Real.log Q ≤ 7 * z) (hElementMembershipOrBound : z ≤ Real.sqrt S) :
    d * Real.log Q ≤ S / 2 := by
  have hS0 := le_trans (by positivity) hWitnessProperty
  have h1 : Real.sqrt ((c ^ 5) ^ 2) ≤ Real.sqrt S :=
    by bound
  rw [Real.sqrt_sq (by positivity)] at h1
  have h4 : (10 : ℝ) ^ 8 ≤ c ^ 4 := by
    calc (10 : ℝ) ^ 8 = 100 ^ 4 := by norm_num
      _ ≤ c ^ 4 := by bound
  have hLogFourLowerBound : 14 * c ≤ c ^ 5 := by
    nlinarith
  have hsq := Real.mul_self_sqrt hS0
  nlinarith

theorem total_degree_cost_le {S G fixedEntryIndex z lam Y Q N d c} (hN : 1 ≤ N) (hS : 100 ≤ S) (hG : 1 ≤ G) (hL2 : 2 ≤ fixedEntryIndex)
    (hDualCompSum : Real.log S ≤ fixedEntryIndex) (hScaleLowerOrMembership : Real.log G ≤ fixedEntryIndex) (hReferenceIndependence : Real.log Y ≤ fixedEntryIndex) (hY : 1 ≤ Y) (hCriticalValueCondition : 1 ≤ z)
    (hElementMembershipOrBound : z ≤ Real.sqrt S) (hQ : 1 ≤ Q) (hQz : Real.log Q ≤ 7 * z) (hConstructionWitness : S ^ 40 ≤ lam) (hDenominatorCondition : 0 ≤ d)
    (hd : d ≤ c) (hc1 : 1 ≤ c) (data_const_le_T : c ≤ fixedEntryIndex) :
    N * ((S ^ 30 + 4 * c * lam * (40 * Real.sqrt (2 * d * Real.log Q + 2) *
        (1 + Real.log (Real.sqrt (2 * d * Real.log Q + 2) * G ^ 2)) + 4) ^ 2 * Real.log (2 * Y ^ 2)) + S ^ 30) +
      S ^ 30 + 2 * S ^ 30 ≤ 10 ^ 7 * N * lam * z * fixedEntryIndex ^ 5 := by
  set σ := Real.sqrt (2 * d * Real.log Q + 2) with hσ
  have hLogQNonneg := Real.log_nonneg hQ
  have hDimMulLogQNonneg := mul_nonneg hDenominatorCondition hLogQNonneg
  have hσ2 : σ ^ 2 = 2 * d * Real.log Q + 2 := by grind
  have hσ1 : 1 ≤ σ := by
    rw [hσ, Real.sqrt_one.symm]
    bound
  have hScalePositive : 0 < σ := by linarith
  have hc0 : 0 < c := by linarith
  have hS0 : 0 < S := by linarith
  have hNormNonneg : 0 < z := by linarith
  have hReductionDivisibilityBound := mul_le_mul hd hQz hLogQNonneg hc0.le
  have hSigmaSqLeSixteenCZ : σ ^ 2 ≤ 16 * c * z := by
    nlinarith
  have hLogZEstimate : Real.log z ≤ fixedEntryIndex / 2 := by
    have h1 := Real.log_le_log hNormNonneg hElementMembershipOrBound
    rw [Real.log_sqrt hS0.le] at h1
    linarith
  have hFirstLogCardNonneg : Real.log c ≤ fixedEntryIndex := (Real.log_le_sub_one_of_pos hc0).trans (by linarith)
  have hLogSigmaLeTwiceBound : Real.log σ ≤ 2 * fixedEntryIndex := by
    have h1 : Real.log σ = Real.log (σ ^ 2) / 2 := by simp
    have h2 := Real.log_le_log (by positivity) hSigmaSqLeSixteenCZ
    have h3 : Real.log (16 * c * z) = Real.log 16 + Real.log c + Real.log z := by
      rw [Real.log_mul (by positivity) hNormNonneg.ne', Real.log_mul (by norm_num) hc0.ne']
    have h4 : Real.log 16 < 3 := by
      have : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
        push_cast
        ring
      rw [this]
      linarith [Real.log_two_lt_d9]
    linarith
  have hSigmaLogLower := Real.log_nonneg hσ1
  have hGrowthLogNonneg := Real.log_nonneg hG
  have hA : Real.log (σ * G ^ 2) = Real.log σ + 2 * Real.log G := by
    rw [Real.log_mul hScalePositive.ne' (by positivity), Real.log_pow]
    push_cast
    ring
  set A := 1 + Real.log (σ * G ^ 2) with hCombinedConstantDef
  have hSupportingCondition : 0 ≤ A := by linarith
  have hCutRankEstimate : A ≤ 5 * fixedEntryIndex := by linarith
  set ρ := 40 * σ * A + 4 with hρ
  have hRhoNonneg : 0 ≤ ρ := by positivity
  have hShiftsFixTestInput : 2 ≤ σ * fixedEntryIndex := by
    have := mul_le_mul hσ1 hL2 (by norm_num) hScalePositive.le
    linarith
  have hRadiusUpperEstimate : ρ ≤ 202 * σ * fixedEntryIndex := by
    have := mul_le_mul_of_nonneg_left hCutRankEstimate hScalePositive.le
    rw [hρ]
    linarith
  have hErrorParameterBound : ρ ^ 2 ≤ 652864 * c * z * fixedEntryIndex ^ 2 := by
    have h1 := pow_le_pow_left₀ hRhoNonneg hRadiusUpperEstimate 2
    have h2 : (202 * σ * fixedEntryIndex) ^ 2 = 40804 * σ ^ 2 * fixedEntryIndex ^ 2 := by ring
    have h3 : 40804 * σ ^ 2 * fixedEntryIndex ^ 2 ≤ 40804 * (16 * c * z) * fixedEntryIndex ^ 2 := by
      have := sq_nonneg fixedEntryIndex
      gcongr
    linarith
  have hSecondLowerBound : Real.log (2 * Y ^ 2) ≤ 3 * fixedEntryIndex := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    push_cast
    linarith
  have hLogTwiceYSqNonneg : 0 ≤ Real.log (2 * Y ^ 2) := by bound
  have hScaleSign := le_trans (by positivity) hConstructionWitness
  have hcc : c * c ≤ fixedEntryIndex ^ 2 := by nlinarith
  have hT : 4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2) ≤ 7834368 * (lam * z * fixedEntryIndex ^ 5) := by
    have h1 := mul_le_mul_of_nonneg_left hErrorParameterBound hScaleSign
    have h2 :=
      mul_le_mul h1 hSecondLowerBound hLogTwiceYSqNonneg (by positivity)
    have h3 : 4 * c * (lam * (652864 * c * z * fixedEntryIndex ^ 2) * (3 * fixedEntryIndex)) =
        7834368 * (c * c) * (lam * z * fixedEntryIndex ^ 3) := by ring
    have h4 : 7834368 * (c * c) * (lam * z * fixedEntryIndex ^ 3) ≤ 7834368 * fixedEntryIndex ^ 2 * (lam * z * fixedEntryIndex ^ 3) := by
      bound
    have h5 : 4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2) = 4 * c * (lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) := by ring
    have hTerminalRelation : 4 * c * (lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) ≤
        4 * c * (lam * (652864 * c * z * fixedEntryIndex ^ 2) * (3 * fixedEntryIndex)) := by gcongr
    linarith
  have hScalarNeZero : 0 ≤ N := by linarith
  have hScalePowThirtyBound : S ^ 30 ≤ lam := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hConstructionWitness
  have hLowerTermBound : 32 ≤ fixedEntryIndex ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL2 5
    norm_num at this
    linarith
  have hBaseFiltrationFixedByInput : 32 ≤ z * fixedEntryIndex ^ 5 := by
    have := mul_le_mul hCriticalValueCondition hLowerTermBound (by norm_num) hNormNonneg.le
    linarith
  have hPositiveMargin : 8 * lam ≤ lam * z * fixedEntryIndex ^ 5 := by
    have h1 := mul_le_mul_of_nonneg_left hBaseFiltrationFixedByInput hScaleSign
    linarith
  have hFactorLeScale := mul_le_mul_of_nonneg_left hT hScalarNeZero
  have hEqualityPresentation := mul_le_mul_of_nonneg_left hScalePowThirtyBound hScalarNeZero
  have hScaledLowerEstimate := mul_le_mul_of_nonneg_left hPositiveMargin hScalarNeZero
  have hCubicGrowthBound : S ^ 30 ≤ N * S ^ 30 := by simp_all
  have hE : N * ((S ^ 30 + 4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) + S ^ 30) + S ^ 30 + 2 * S ^ 30 =
      2 * (N * S ^ 30) + N * (4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) + 3 * S ^ 30 := by ring
  have hR : 10 ^ 7 * N * lam * z * fixedEntryIndex ^ 5 = 10000000 * (N * (lam * z * fixedEntryIndex ^ 5)) := by ring
  have hRescaledBudget : N * (7834368 * (lam * z * fixedEntryIndex ^ 5)) = 7834368 * (N * (lam * z * fixedEntryIndex ^ 5)) := by ring
  have hExtraSlotsFit : N * (8 * lam) = 8 * (N * lam) := by ring
  rw [hE, hR]
  rw [hRescaledBudget] at hFactorLeScale
  rw [hExtraSlotsFit] at hScaledLowerEstimate
  have hX : 0 ≤ N * (lam * z * fixedEntryIndex ^ 5) := by positivity
  linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.ThetaDegreeBounds
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

/-- A uniform exponent controls the cost and accuracy of valuation table entries for initial digit indicators on half-open intervals. -/
def HasIntervalIndicatorEntries L [Field L] [NumberField L] [IsGalois ℚ L] :=
  ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (β : L ≃ₐ[ℚ] L) (S G T lo hi : ℝ) (Y n j q : ℕ) [NeZero q],
    w.ShiftScaleData ω S G → w.fieldConstant ≤ T → 100 ≤ T → T ^ c ≤ S → w.HasTripleDivisorWindow ω Y (S ^ c)⁻¹ → n * Real.log (2 * Y) ≤ T →
    1 ≤ j → j ≤ n → 1 ≤ lo → (S * hi / lo) ^ c ≤ lo → lo < hi → (hi * S) ^ c ≤ Y → (hi * S) ^ c ≤ ω.Λ →
    (Y : ℝ) ^ n * (hi * S) ^ c ≤ q → (q : ℝ) ≤ Real.exp T →
    w.HasValuationTableEntry ω S n (fun _ (_ : Unit) ↦ initialIndicatorProfile j (Set.Ioc lo hi)) β (fun _ ↦ q) (hi * T ^ c) T⁻¹

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

namespace ShuktaAnalyticData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)


theorem HasApproximateDigitReductions.mono {ω : PrimeWeightDistribution} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q} {X : DigitSampleSpace → modularBasisCoordinates w.D q}
    {x : w.W.M.F} {e e' τ τ' ε ε' : ℝ} (h : w.HasApproximateDigitReductions ω n a β X x e τ ε) (he : e ≤ e') (hτ : τ' ≤ τ)
    (hε : ε ≤ ε') : w.HasApproximateDigitReductions ω n a β X x e' τ' ε' := by
  classical
  refine le_trans ?_ (h.trans hε)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ ↦ hP.2 fun E hE ↦ (hQ E ⟨hE.1, hE.2.trans hτ⟩).trans he⟩
  · intro P _ _
    exact ω.nonneg P


theorem DigitPatternLiftFamily.mono {ω : PrimeWeightDistribution} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    {R R' B B' e e' τ τ' ε ε' : ℝ} (ζ : w.DigitPatternLiftFamily ω β q n a R B e τ ε) (hR : R ≤ R') (hB : B ≤ B') (he : e ≤ e')
    (hτ : τ' ≤ τ) (hε : ε ≤ ε') : ∃ ζ' : w.DigitPatternLiftFamily ω β q n a R' B' e' τ' ε', ζ'.Y = ζ.Y := by
  refine ⟨⟨ζ.Y, ζ.eqv, ζ.replication_bound, ζ.fix, fun X hX ↦ ?_, fun X hX ↦ HasApproximateDigitReductions.mono w (ζ.names X hX) he hτ hε⟩, rfl⟩
  obtain ⟨y, hy, hd⟩ := ζ.approx X hX
  exact ⟨y, hy.mono hR hB, hd.trans he⟩

theorem DigitPatternLiftFamily.slopeMoment {ω : PrimeWeightDistribution} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.DigitPatternLiftFamily ω β q n a R B e τ ε) {X : DigitSampleSpace → modularBasisCoordinates w.D q} (hX : IsLocallyUniform X) : (ζ.Y X).slopeMoment = 0 := (ζ.replication_bound X hX).slopeMoment

theorem DigitPatternLiftFamily.is_equivariant_replication_family {ω : PrimeWeightDistribution} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.DigitPatternLiftFamily ω β q n a R B e τ ε) : IsEquivariantReplicationFamily ζ.Y := ⟨ζ.eqv, fun E hE ↦ ζ.replication_bound E hE⟩

end ShuktaAnalyticData

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

namespace ShuktaAnalyticData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

private theorem analytic_basis_card_real_pos : (0 : ℝ) < Fintype.card w.D := by
  have h := Module.finrank_eq_card_basis w.b
  have h0 : 0 < Module.finrank ℚ L := Module.finrank_pos
  simp_all

private theorem reduction_eq_reduce_filtration {P} hP y : w.reducedSubspaceHom P y = w.reduceFiltration (w.selectedPair P hP) y := by
  unfold reducedSubspaceHom
  aesop

/-- A uniform bound on finite weighted sums controls the exceptional prime weight where a nonnegative local quantity exceeds a threshold. -/
private theorem small_exceptional_weight_of_sum_le {ω} (hω : w.HasFiniteSupportBound ω) (f : LiftedFiltration L → ℝ) (hf : ∀ q, 0 ≤ f q) {B K}
    (hK : 0 < K) (hB : ∀ T : Finset (LiftedFiltration L), ∑ q ∈ T, f q * w.normalizedPrimeLogWeight q ≤ B) :
    ω.HasSmallExceptionalPrimeWeight ((Fintype.card w.D : ℝ) * B / (K * ω.Λ)) fun P ↦ ∀ hP : P ∈ w.CoordinateSubspace, f (w.selectedPair P hP) < K := by
  classical
  set g : Nat.Primes → ℝ := fun P ↦ if hP : P ∈ w.CoordinateSubspace then f (w.selectedPair P hP) else 0 with hg
  have hg0 : ∀ P, 0 ≤ g P := by
    aesop
  have hd := analytic_basis_card_real_pos w
  have hT := hB (ω.S.attach.image fun P ↦ w.selectedPair P.1 (hω P.2))
  rw [Finset.sum_image (by
    intro P _ Q _ hPQ
    exact Subtype.ext (congrArg (fun q : LiftedFiltration L ↦ q.1.P) hPQ))] at hT
  refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω (PrimeWeightDistribution.exceptional_weight_le_of_log_sum ω g hg0 hK (by
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P * Real.log P :=
          (Finset.sum_attach ω.S (fun P ↦ g P * Real.log P)).symm
      _ = _ := (by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    simp only [hg, dif_pos (hω P.2), Ext.normalizedPrimeLogWeight, selectedPair]
    field_simp)
      _ ≤ _ := mul_le_mul_of_nonneg_left hT hd.le)) le_rfl ?_
  aesop

/-- Nearby rational filtrations have approximants with controlled convolution degree and reduction errors outside a set of small prime weight. -/
theorem exists_nearby_pair_with_good_reductions {x x' : w.W.M.F} {R R' B B' e e' δ S : ℝ} (hx : w.HasNearbyRationalFiltration x R B e)
    (hx' : w.HasNearbyRationalFiltration x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) :
    ∃ y z : w.W.M.F, dist y x ≤ e + 2 * δ ∧ dist z x' ≤ e' + 2 * δ ∧ w.IsFinitelyGeneratedFiltration (y ⊞₂ z) ∧
      HasBoundedSlopeRange (y ⊞₂ z) (R + R' + 4 * δ) ∧ w.numberFieldFiltrationDegree (y ⊞₂ z) ≤ B + B' + w.fieldConstant * S * (2 * S / δ) ∧
      ∀ (ω : PrimeWeightDistribution), w.HasFiniteSupportBound ω → ∀ (K : ℝ), 0 < K →
        ω.HasSmallExceptionalPrimeWeight ((Fintype.card w.D : ℝ) * (B + B' + w.fieldConstant * S * (2 * S / δ)) / (K * ω.Λ)) fun P ↦
          dist (w.reducedSubspaceHom P (y ⊞₂ z)) (w.reducedSubspaceHom P y ⊞₂ w.reducedSubspaceHom P z) ^ 2 ≤ 8 * S * K ∧
            dist y z ^ 2 ≤ dist (w.reducedSubspaceHom P y) (w.reducedSubspaceHom P z) ^ 2 + 8 * S * K := by
  obtain ⟨y₀, hy₀, hdy⟩ := hx
  obtain ⟨z₀, hz₀, hApproximationDistLe⟩ := hx'
  obtain ⟨y, z, f, h1, h2, h3, h4, h5, hNonnegOrNonzero, hFiniteApproximationBound, hReductionComparison⟩ :=
    NumberFieldLocalShuktaData.rational_filtration_degree_bound w.toNumberFieldLocalShuktaData w.uniform_field_degree_estimates.box hy₀ hz₀ hδ hS hS'
  have hZeroCondition := HasBoundedSlopeRange.entropyProfile_nonneg hy₀.range (RationalFiltrations.total_valuation_eq_one w.toExt)
  have hS0 : 0 < S := by linarith
  have hc : 0 ≤ w.fieldConstant * S := mul_nonneg (by linarith [w.uniform_field_degree_estimates.hundred]) hS0.le
  have hq : 0 < 2 * S / δ := by simp_all
  have log_node_abs_le_sq := (Real.log_le_sub_one_of_pos hq).trans (by linarith)
  have hH : B + B' + w.fieldConstant * S * Real.log (2 * S / δ) ≤ B + B' + w.fieldConstant * S * (2 * S / δ) := by
    nlinarith
  refine ⟨y, z, (dist_triangle y y₀ x).trans (by linarith), (dist_triangle z z₀ x').trans (by linarith), h3, h4,
    h5.trans hH, ?_⟩
  intro ω hω K hK
  refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω (small_exceptional_weight_of_sum_le w hω f hNonnegOrNonzero hK fun T ↦ (hFiniteApproximationBound T).trans hH) le_rfl ?_
  intro P hSelectedWitnessCondition hP
  have hSp := hω hSelectedWitnessCondition
  have hSK : 8 * S * f (w.selectedPair P hSp) ≤ 8 * S * K :=
    mul_le_mul_of_nonneg_left (hP hSp).le (by linarith)
  obtain ⟨hr1, hCutoffComparison⟩ := hReductionComparison (w.selectedPair P hSp)
  simp [reduction_eq_reduce_filtration w hSp]
  exact ⟨hr1.trans hSK, hCutoffComparison.trans (add_le_add le_rfl hSK)⟩

theorem dist_reduced_subspace_hom_le_dist P x x' : dist (w.reducedSubspaceHom P x) (w.reducedSubspaceHom P x') ≤ dist x x' := by
  unfold reducedSubspaceHom
  split_ifs with hP
  · exact NumberFieldLocalShuktaData.reduceFiltration_inner_eq w.toNumberFieldLocalShuktaData _ x x'
  simp

/-- Closeness of most reductions bounds the original distance when both filtrations have controlled rational approximations and enough prime weight remains. -/
theorem dist_le_of_most_reductions_close {x x' : w.W.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.HasNearbyRationalFiltration x R B e)
    (hx' : w.HasNearbyRationalFiltration x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : PrimeWeightDistribution) (hω : w.HasFiniteSupportBound ω) (h : ω.HasSmallExceptionalPrimeWeight ε fun P ↦ dist (w.reducedSubspaceHom P x) (w.reducedSubspaceHom P x') ≤ η)
    (hε : ε + (Fintype.card w.D : ℝ) * (B + B' + w.fieldConstant * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    dist x x' ≤ η + 2 * (e + e' + 4 * δ) + Real.sqrt (8 * S * K) := by
  have hZeroCondition : 0 ≤ R := by
    obtain ⟨y₀, hy₀, -⟩ := hx
    exact HasBoundedSlopeRange.entropyProfile_nonneg hy₀.range (RationalFiltrations.total_valuation_eq_one w.toExt)
  have hS0 : 0 ≤ S := by linarith
  obtain ⟨y, z, hyx, hzx, -, -, -, hPointwiseSquaredBound⟩ := w.exists_nearby_pair_with_good_reductions hx hx' hδ hS hS'
  obtain ⟨P, -, hP1, -, hP2⟩ := PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exists ω (PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.exceptional_bound_of_comparison ω h (hPointwiseSquaredBound ω hω K hK)) hε
  have hr1 := w.dist_reduced_subspace_hom_le_dist P y x
  have hCutoffComparison := w.dist_reduced_subspace_hom_le_dist P x' z
  have hShearedEndpointComparison : dist (w.reducedSubspaceHom P y) (w.reducedSubspaceHom P z) ≤ e + 2 * δ + η + (e' + 2 * δ) := by
    have := dist_triangle4 (w.reducedSubspaceHom P y) (w.reducedSubspaceHom P x) (w.reducedSubspaceHom P x') (w.reducedSubspaceHom P z)
    rw [dist_comm x' z] at hCutoffComparison
    linarith
  set s := Real.sqrt (8 * S * K) with hs
  have hs0 : 0 ≤ s := by simp_all
  have hComplexSumBound : s ^ 2 = 8 * S * K := Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ dist (w.reducedSubspaceHom P y) (w.reducedSubspaceHom P z) := dist_nonneg
  have hyz : dist y z ≤ dist (w.reducedSubspaceHom P y) (w.reducedSubspaceHom P z) + s := by
    nlinarith
  have := dist_triangle4 x y z x'
  rw [dist_comm x y] at this
  linarith

theorem HasNearbyRationalFiltration.mono {x : w.W.M.F} {R R' B B' e e' : ℝ} (h : w.HasNearbyRationalFiltration x R B e) (hR : R ≤ R') (hB : B ≤ B')
    (he : e ≤ e') : w.HasNearbyRationalFiltration x R' B' e' := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hR, hy.ht.trans hB⟩, hd.trans he⟩


end ShuktaAnalyticData

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
noncomputable section
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations MetricCone

namespace NumberFieldLocalShuktaData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : NumberFieldLocalShuktaData L)

theorem small p y n (hn : IsNonpositiveOnFixedPoints n) :
    radialNorm (projGloballyFixed y) ≤ dist (h.reduceFiltration p y) n := by
  have hK := globally_fixed_is_closed_cone (X := h.W.M.F)
  have hK' := globally_fixed_is_closed_cone (X := (h.A.res p.1.P).M.F)
  have hpc := proj_closed_cone_properties hK.1 hK.2 y
  have hθ : IsGloballyDigitFixed (projGloballyFixed y) := hpc.1
  have hny := (h.reduceFiltration_mean_eq p y).2
  have hReducedComponentNorm := (h.reduceFiltration_mean_eq p (projGloballyFixed y)).2
  have hd := h.reduceFiltration_inner_eq p y (projGloballyFixed y)
  have h2 : conePairing y (projGloballyFixed y) ≤ conePairing (h.reduceFiltration p y) (h.reduceFiltration p (projGloballyFixed y)) := by
    unfold conePairing
    rw [hny, hReducedComponentNorm]
    bound
  have h1 : conePairing y (projGloballyFixed y) = radialNorm (projGloballyFixed y) ^ 2 := by aesop
  have h3 : conePairing (h.reduceFiltration p y) (h.reduceFiltration p (projGloballyFixed y)) ≤ conePairing (projGloballyFixed (h.reduceFiltration p y)) (h.reduceFiltration p (projGloballyFixed y)) :=
    (proj_closed_cone_properties hK'.1 hK'.2 (h.reduceFiltration p y)).2.2.1 _ (fun g ↦ by
    rw [FilteredSubspaceSystem.smul_eq_act_on_filtration, ← h.reduceFiltration_dist_eq, ← FilteredSubspaceSystem.smul_eq_act_on_filtration, hθ g])
  have h4 : ∀ a b : (h.A.res p.1.P).M.F, conePairing a b ≤ radialNorm a * radialNorm b := fun a b ↦ by
    have hsq : (radialNorm a - radialNorm b) ^ 2 ≤ dist a b ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_dist_sub_le a b 0) 2
    unfold conePairing
    nlinarith
  have h5 : radialNorm (projGloballyFixed (h.reduceFiltration p y)) ≤ dist (h.reduceFiltration p y) n := by
    have hCardNatPos := (nonpositive_on_fixed_iff_proj_eq_zero n).1 hn
    have hl := (CompleteCAT0Space.lipschitzWith_proj_closed_convex (hK'.1.is_nonempty_closed_geodesic_convex hK'.2)).dist_le_mul (h.reduceFiltration p y) n
    simp at hl
    calc radialNorm (projGloballyFixed (h.reduceFiltration p y)) = dist (projGloballyFixed (h.reduceFiltration p y)) (projGloballyFixed n) := by rw [hCardNatPos]
                                                                                                                                                 rfl
      _ ≤ dist (h.reduceFiltration p y) n := hl
  have hb : 0 ≤ radialNorm (projGloballyFixed (h.reduceFiltration p y)) := dist_nonneg
  have hNormEstimate : radialNorm (projGloballyFixed y) ^ 2 ≤ radialNorm (projGloballyFixed (h.reduceFiltration p y)) * radialNorm (projGloballyFixed y) := by
    have := h4 (projGloballyFixed (h.reduceFiltration p y)) (h.reduceFiltration p (projGloballyFixed y))
    nlinarith
  nlinarith

end NumberFieldLocalShuktaData

end ShuktaAnalysis.Field
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

def HasSingleLevelWindowEntries L [Field L] [NumberField L] [IsGalois ℚ L] :=
  ∃ c : ℕ, ∀ (w : ShuktaAnalyticData L) (ω : PrimeWeightDistribution) (β : L ≃ₐ[ℚ] L) (S G fixedEntryIndex l : ℝ) (Y q : ℕ) [NeZero q],
    w.ShiftScaleData ω S G → w.fieldConstant ≤ fixedEntryIndex → 2 ≤ fixedEntryIndex → Real.log S ≤ fixedEntryIndex → Real.log G ≤ fixedEntryIndex →
    ω.HasPrimeSupportInClosedInterval (l ^ c) (Real.exp fixedEntryIndex) → w.HasTripleDivisorWindow ω Y (S ^ c)⁻¹ → 100 * fixedEntryIndex ≤ Real.sqrt S → S ^ c ≤ l → l ^ 2 ≤ G →
    l ^ 3 ≤ G → l ^ 4 ≤ G → l ^ c ≤ Y → w.ShiftData ω S 1 (fun _ : Unit ↦ q) → Real.log q ≤ fixedEntryIndex →
    ∃ U : ℝ → ℝ≥0, Measurable U ∧ (∀ μ, U μ ≤ 1) ∧ (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) ∧
      w.HasValuationTableEntry ω S 1 (fun _ (_ : Unit) ↦ singleLevelDigitProfile U) β (fun _ ↦ q) (l * fixedEntryIndex ^ c) (200 / S)

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.GridLiftEstimates
open Shukta Shukta.DigitFiltrations MetricCone

theorem prime_scale_and_order_bounds (sc : DigitApproximationScales) : 7 ≤ sc.Y ∧ 1 ≤ Real.log sc.Y ∧ (sc.n : ℝ) ≤ sc.T := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra hSideCondition
    have h1 := sc.ω.prime_weights_sum_one
    simp_all
  have h7 : (7 : ℝ) ≤ sc.Y := le_trans (by exact_mod_cast sc.ω.seven_le_supported_prime P hP) (sc.has_bounded_filtration_support P hP).2
  have hl : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  refine ⟨h7, hl, ?_⟩
  have hn := sc.depth_mul_log_endpoint_le
  nlinarith

/-- The size of the grid controls the accumulated range, logarithmic degree cost and approximation errors of the finite sum. -/
theorem grid_sum_range_cost_error_bounds {T X R₀ β ExternalTagCodeIndex K n K₀} (hT : 100 ≤ T) (hX : ExternalTagCodeIndex * T ^ 3 = X) (hIntermediateComparison : 1 ≤ ExternalTagCodeIndex)
    (hR : 1 ≤ R₀) (hβ : 1 ≤ β) (hK : 0 ≤ K) (hK' : K ≤ T) (hn : 0 ≤ n) (hn' : n ≤ T) (hK₀ : 0 ≤ K₀)
    (hBaseConstantLeTime : K₀ ≤ T) :
    2 * ((K * n + 1) * (R₀ + 2)) ≤ T ^ 3 * R₀ ∧
    (K * n + 1) * (β * T * R₀) + K₀ * (K * n + 1) * ((K * n + 1) * (R₀ + 2)) *
        Real.log (2 * ((K * n + 1) * (R₀ + 2)) / X⁻¹) ≤ β * T ^ 10 * R₀ ^ 2 * X ∧
    30 * (K * n + 1) * X⁻¹ + ExternalTagCodeIndex⁻¹ / 10 ≤ 7 / 10 * ExternalTagCodeIndex⁻¹ ∧
    (K * n + 1) * X⁻¹ + ExternalTagCodeIndex⁻¹ / 10 ≤ ExternalTagCodeIndex⁻¹ := by
  have hSummationOrLowerBound : (1 : ℝ) ≤ T := by linarith
  have hN1 : (1 : ℝ) ≤ K * n + 1 := by nlinarith
  have hN : K * n + 1 ≤ 2 * T ^ 2 := by nlinarith
  have hS : (K * n + 1) * (R₀ + 2) ≤ 6 * T ^ 2 * R₀ := by nlinarith
  have hS0 : 0 < (K * n + 1) * (R₀ + 2) := by positivity
  have hQuantityNonneg : 0 < X := by bound
  have hDecompositionIdentity : X⁻¹ = ExternalTagCodeIndex⁻¹ * (T ^ 3)⁻¹ := by grind
  have hNX : (K * n + 1) * X⁻¹ ≤ 1 / 50 * ExternalTagCodeIndex⁻¹ := by
    rw [hDecompositionIdentity]
    have h3 : (K * n + 1) * (T ^ 3)⁻¹ ≤ 1 / 50 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      nlinarith
    calc (K * n + 1) * (ExternalTagCodeIndex⁻¹ * (T ^ 3)⁻¹) = (K * n + 1) * (T ^ 3)⁻¹ * ExternalTagCodeIndex⁻¹ := by ring
      _ ≤ 1 / 50 * ExternalTagCodeIndex⁻¹ := by gcongr
  refine ⟨by nlinarith, ?_, ?_, ?_⟩
  · set S := (K * n + 1) * (R₀ + 2)
    set N := K * n + 1
    have log_node_abs_le_sq : Real.log (2 * S / X⁻¹) ≤ 2 * S * X := by
      rw [div_inv_eq_mul]
      exact Real.log_le_self (by positivity)
    have hX1 : 1 ≤ X := by bound
    have hRescaledBudget : R₀ ≤ R₀ ^ 2 := by nlinarith
    have hTargetNonzero : (0 : ℝ) ≤ T := by linarith
    have h1 : N * (β * T * R₀) ≤ 2 * β * T ^ 3 * R₀ := by
      have : 0 ≤ β * T * R₀ := by positivity
      nlinarith
    have h2 : K₀ * N * S * Real.log (2 * S / X⁻¹) ≤ K₀ * N * S * (2 * S * X) :=
      by bound
    have h3 : K₀ * N * S * (2 * S * X) ≤ T * (2 * T ^ 2) * (6 * T ^ 2 * R₀) * (2 * (6 * T ^ 2 * R₀) * X) := by
      gcongr
    have hPullbackComparison : T * (2 * T ^ 2) * (6 * T ^ 2 * R₀) * (2 * (6 * T ^ 2 * R₀) * X) = 144 * (T ^ 7 * R₀ ^ 2 * X) := by
      ring
    have hA : 0 ≤ T ^ 7 * R₀ ^ 2 * X := by positivity
    have e1 := le_mul_of_one_le_left hA hβ
    have e2 : 2 * β * T ^ 3 * R₀ ≤ 2 * (β * (T ^ 7 * R₀ ^ 2 * X)) := by
      have a1 : T ^ 3 ≤ T ^ 7 := by bound
      have a2 := mul_le_mul a1 hRescaledBudget (by positivity) (by positivity)
      have a3 : T ^ 7 * R₀ ^ 2 ≤ T ^ 7 * R₀ ^ 2 * X := by bound
      have hPairingSelfFormula : β * (T ^ 3 * R₀) ≤ β * (T ^ 7 * R₀ ^ 2 * X) :=
        mul_le_mul_of_nonneg_left (a2.trans a3) (by linarith)
      nlinarith
    have hFirstDerivedBound : (146 : ℝ) * (β * (T ^ 7 * R₀ ^ 2 * X)) ≤ β * T ^ 10 * R₀ ^ 2 * X := by
      have hIntegralExchangeOrNonneg : (146 : ℝ) ≤ T ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
        norm_num at this ⊢
        linarith
      have : β * T ^ 10 * R₀ ^ 2 * X = T ^ 3 * (β * (T ^ 7 * R₀ ^ 2 * X)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hIntegralExchangeOrNonneg (by positivity)
    linarith
  · linarith
  · have hy : 0 < ExternalTagCodeIndex⁻¹ := by positivity
    nlinarith

theorem grid_entropy_error_le_three_tenths {T ExternalTagCodeIndex} (hT : 100 ≤ T) (hIntermediateComparison : 1 ≤ ExternalTagCodeIndex) :
    4 * entropyMismatchRadius (2 * (ExternalTagCodeIndex ^ 4 * T ^ 4)⁻¹) T ≤ 3 / 10 * ExternalTagCodeIndex⁻¹ := by
  have hy0 : 0 < ExternalTagCodeIndex⁻¹ := by positivity
  have hy1 := inv_le_one_of_one_le₀ hIntermediateComparison
  have hu0 : 0 < T⁻¹ := by positivity
  have hu1 : T⁻¹ ≤ 1 / 100 := by
    rw [one_div]
    bound
  have hTimeScaleRelation : T⁻¹ * T = 1 := by field_simp
  set y := ExternalTagCodeIndex⁻¹ with hy
  set u := T⁻¹ with hu
  have ht : 2 * (ExternalTagCodeIndex ^ 4 * T ^ 4)⁻¹ = 2 * y ^ 4 * u ^ 4 := by
    ring
  rw [ht]
  have hFourthPowerComparison : y ^ 4 ≤ y ^ 2 := by bound
  have hJointInputOrErrorBound : u ^ 4 ≤ u ^ 2 := by bound
  have hu3 : u ^ 3 ≤ u ^ 2 := by nlinarith
  have hy2 : y ^ 2 ≤ 1 := pow_le_one₀ hy0.le hy1
  have hu2 : u ^ 2 ≤ 1 / 10000 := by nlinarith
  set t := 2 * y ^ 4 * u ^ 4 with hScaleFormula
  have hPositiveOrNonneg : 0 < t := by positivity
  have hAlmostEverywhereCondition : t ≤ 1 := by
    have val_table_size_le_pow := mul_le_mul hFourthPowerComparison hJointInputOrErrorBound (by positivity) (by positivity)
    nlinarith
  have hr : t ^ ((3 : ℝ) / 4) ≤ Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hPositiveOrNonneg hAlmostEverywhereCondition (by norm_num)
  have hs : Real.sqrt t ≤ 2 * y ^ 2 * u ^ 2 := by
    calc Real.sqrt t ≤ Real.sqrt ((2 * y ^ 2 * u ^ 2) ^ 2) :=
          by bound
      _ = 2 * y ^ 2 * u ^ 2 := Real.sqrt_sq (by positivity)
  have htT : t * T = 2 * y ^ 4 * u ^ 3 := by
    nlinarith
  unfold entropyMismatchRadius
  have : Real.sqrt (3 * t ^ ((3 : ℝ) / 4) + t * T) ≤ 3 / 40 * y := by
    calc Real.sqrt (3 * t ^ ((3 : ℝ) / 4) + t * T) ≤ Real.sqrt ((3 / 40 * y) ^ 2) := Real.sqrt_le_sqrt (by
    rw [htT]
    have a1 :=
      mul_le_mul hFourthPowerComparison hu3 (by positivity) (by positivity)
    nlinarith)
      _ = 3 / 40 * y := Real.sqrt_sq (by positivity)
  linarith

/-- The exceptional weight requirement for the grid sum is bounded by an explicit polynomial in its scale parameters. -/
theorem grid_exceptional_weight_cost_bound {T X R₀ β ExternalTagCodeIndex N S B : ℝ} (hT : 100 ≤ T) (hX : ExternalTagCodeIndex * T ^ 3 = X) (hIntermediateComparison : 1 ≤ ExternalTagCodeIndex) (hR : 1 ≤ R₀)
    (hβ : 1 ≤ β) (hN1 : 1 ≤ N) (hN : N ≤ 2 * T ^ 2) (hS0 : 0 ≤ S) (hS : S ≤ 6 * T ^ 2 * R₀) (hB0 : 0 ≤ B)
    (hB : B ≤ β * T ^ 10 * R₀ ^ 2 * X) :
    8 * S * N ^ 3 * B / (ExternalTagCodeIndex⁻¹ / 10) ^ 3 ≤ β * T ^ 21 * R₀ ^ 3 * X ^ 4 := by
  have hSummationOrLowerBound : (1 : ℝ) ≤ T := by linarith
  have hErrorScaleLeX : ExternalTagCodeIndex ≤ X := by
    bound
  have hLocalDivisibility : 8 * S * N ^ 3 * B / (ExternalTagCodeIndex⁻¹ / 10) ^ 3 = 8 * S * N ^ 3 * B * (1000 * ExternalTagCodeIndex ^ 3) := by
    grind
  have h1 : 8 * S * N ^ 3 * B * (1000 * ExternalTagCodeIndex ^ 3) ≤
      8 * (6 * T ^ 2 * R₀) * (2 * T ^ 2) ^ 3 * (β * T ^ 10 * R₀ ^ 2 * X) * (1000 * X ^ 3) := by
    bound
  have h3 : 384000 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) ≤ T ^ 3 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) := by
    have : (384000 : ℝ) ≤ T ^ 3 := by
      nlinarith
    bound
  linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.GridLiftEstimates
end
end
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

/-- The local point family uses the base point at every place and has empty exceptional support. -/
private def originLocalPointFamily : w.PrimeLocalPointFamily := ⟨∅, fun _ ↦ ShiftedLatticeFiltration.o, fun q ↦ (w.toPlaceEmbedding q).defect_base_pow_eq_zero⟩

private theorem base_adjusted_degree_eq_degree x : w.localPointAdjustedFiltrationDegree (originLocalPointFamily w) x = w.numberFieldFiltrationDegree x := by
  simp [NumberFieldLocalShuktaData.localPointAdjustedFiltrationDegree, originLocalPointFamily]

theorem ShuktaAnalyticData.exists_grid_approx_of_nearby_rat {x : w.W.M.F} {R B e δ : ℝ} (hx : w.HasNearbyRationalFiltration x R B e) (hδ : 0 < δ) :
    ∃ y : w.W.M.F, w.IsFinitelyGeneratedFiltration y ∧ IsBoundedGridFiltration y δ (R + 2 * δ) ∧ w.numberFieldFiltrationDegree y ≤ B ∧ dist y x ≤ e + 2 * δ ∧
      |y.slopeMoment| ≤ 2 * δ := by
  obtain ⟨y₀, hy₀, hd⟩ := hx
  obtain ⟨y, hf, hm, hD, hdy, hIntegratedFormula⟩ := hy₀.discretizeLevels hδ le_rfl
  refine ⟨y, hf, ?_, hD, ?_, hIntegratedFormula⟩
  · simpa
  · calc dist y x ≤ dist y y₀ + dist y₀ x := by bound
      _ ≤ 2 * δ + e := add_le_add hdy hd
      _ = e + 2 * δ := by ring

theorem ShuktaAnalyticData.grid_box_degree_and_reduction_bounds {y z : w.W.M.F} {δ S : ℝ} (hδ : 0 < δ) (hS : δ ≤ S) (hLeftFiltrationGenerated : w.IsFinitelyGeneratedFiltration y)
    (hRightFiltrationGenerated : w.IsFinitelyGeneratedFiltration z) (hy : IsBoundedGridFiltration y δ S) (hz : IsBoundedGridFiltration z δ S) :
    w.numberFieldFiltrationDegree (y ⊞₂ z) ≤ w.numberFieldFiltrationDegree y + w.numberFieldFiltrationDegree z + w.fieldConstant * S * Real.log (2 * S / δ) ∧
      (∀ s : Finset (LiftedFiltration L), ∑ p ∈ s, w.gridBoxReductionDefect p y z S * w.normalizedPrimeLogWeight p ≤
        w.numberFieldFiltrationDegree y + w.numberFieldFiltrationDegree z + w.fieldConstant * S * Real.log (2 * S / δ)) ∧
      ∀ p : LiftedFiltration L, dist (w.reduceFiltration p (y ⊞₂ z)) (w.reduceFiltration p y ⊞₂ w.reduceFiltration p z) ^ 2 ≤ 8 * S * w.gridBoxReductionDefect p y z S := by
  have hS0 := hδ.trans_le hS
  have hMeasureSliceBounds : ∀ s : Finset (LiftedFiltration L), w.numberFieldFiltrationDegree (y ⊞₂ z) + ∑ p ∈ s, w.normalizedPrimeLogWeight p * w.gridBoxReductionDefect p y z S ≤
      w.numberFieldFiltrationDegree y + w.numberFieldFiltrationDegree z + w.fieldConstant * S * Real.log (2 * S / δ) := by
    intro s
    simpa only [base_adjusted_degree_eq_degree] using (w.uniform_field_degree_estimates.box y z δ S hδ hS hLeftFiltrationGenerated hRightFiltrationGenerated hy hz (originLocalPointFamily w) s (fun _ _ q hq ↦ by simp [originLocalPointFamily] at hq))
  refine ⟨?_, fun s ↦ ?_, fun p ↦ ?_⟩
  · simpa using hMeasureSliceBounds ∅
  · have h0 := Ext.number_field_filtration_degree_nonneg w.toExt (Ext.pairing_add_inner_le_pairing_box w.toExt hLeftFiltrationGenerated hRightFiltrationGenerated)
    have h1 := hMeasureSliceBounds s
    have h2 : ∑ p ∈ s, w.gridBoxReductionDefect p y z S * w.normalizedPrimeLogWeight p = ∑ p ∈ s, w.normalizedPrimeLogWeight p * w.gridBoxReductionDefect p y z S :=
      Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
    linarith
  · have e := NumberFieldLocalShuktaData.grid_box_defect_pairing_formula w.toNumberFieldLocalShuktaData p hLeftFiltrationGenerated hRightFiltrationGenerated hS0
    have i := NumberFieldLocalShuktaData.centered_pairing_le_residue_pairing w.toNumberFieldLocalShuktaData p y z
    linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrations.DigitProbabilityLemmas MetricCone ShuktaAnalysis.Field

namespace ShuktaAnalyticData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem IsApproximateUniformReduction.renameDigits {w : ShuktaAnalyticData L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : DigitSampleSpace → ZMod ((P : ℕ) ^ n)} {V : DigitSampleSpace → 𝓞 L} (h : w.IsApproximateUniformReduction P n τ E V) (hV : Loc V) g :
    w.IsApproximateUniformReduction P n τ (renameDigits g E) (renameDigits g V) := by
  refine ⟨h.1.renameDigits g, ?_⟩
  have hA : Loc fun ω ↦ E ω ≠ w.readIndexedCoordinate P n (V ω) := by
    obtain ⟨I, hI⟩ := h.1.1
    obtain ⟨J, shift_scale_tendsto_atTop⟩ := hV
    refine ⟨I ∪ J, fun ω ω' hω ↦ ?_⟩
    have h1 := hI fun i hi ↦ hω i (by simp only [Finset.coe_union, Set.mem_union]
                                      exact Or.inl hi)
    have h2 := shift_scale_tendsto_atTop fun i hi ↦ hω i (by simp only [Finset.coe_union, Set.mem_union]
                                                             exact Or.inr hi)
    simp only [h1, h2]
  have e : (fun ω ↦ Shukta.DigitFiltrations.renameDigits g E ω ≠ w.readIndexedCoordinate P n (Shukta.DigitFiltrations.renameDigits g V ω)) =
      Shukta.DigitFiltrations.renameDigits g (fun ω ↦ E ω ≠ w.readIndexedCoordinate P n (V ω)) := rfl
  rw [e, digit_event_prob_rename g hA]
  exact h.2

private theorem reducedSubspaceHom_smul (w : ShuktaAnalyticData L) (P : Nat.Primes) (hP : P ∈ w.CoordinateSubspace) (g : DigitRenamingGroup) y :
    w.reducedSubspaceHom P (g • y) = g • w.reducedSubspaceHom P y := by
  simp [reducedSubspaceHom, dif_pos hP, NumberFieldLocalShuktaData.reduceFiltration, SubspaceReduction.reduceFiltration]
  refine ValuedFiltration.eq_of_step_eq_on_dense (D := Set.univ) dense_univ fun a _ ↦ ?_
  rw [ValuedFiltration.step_map_valuation_preserving, FilteredSubspaceSystem.smul_eq_act_on_filtration, FilteredSubspaceSystem.filtration_action_step, FilteredSubspaceSystem.smul_eq_act_on_filtration, FilteredSubspaceSystem.filtration_action_step,
    ValuedFiltration.step_map_valuation_preserving]
  simp [w.local_red_eq_residue_evaluation]
  exact w.reduction_equivariant P (w.coordinate_prime_discriminant_coprime P hP) (w.ι P hP) g (y.step a)

/-- Transfers an equivariant group action on the filtration into the inverse action on the random digit input. -/
theorem dist_reducedHom_smul_singleDigit (w : ShuktaAnalyticData L) (P : Nat.Primes) (hP : P ∈ w.CoordinateSubspace) (g : DigitRenamingGroup) (y : w.W.M.F)
    {γ} (hγ : IsDigitWeight (P : ℕ) (restrictToDigitInterval P γ)) {e} (he : IsLocallyUniform e) :
    dist (w.reducedSubspaceHom P (g • y)) (w.toRationalShuktaData.specialFiberSingleDigitFiltration P γ e) = dist (w.reducedSubspaceHom P y) (w.toRationalShuktaData.specialFiberSingleDigitFiltration P γ (renameDigits g⁻¹ e)) := by
  have hb : g⁻¹ • w.toRationalShuktaData.specialFiberSingleDigitFiltration P γ e = w.toRationalShuktaData.specialFiberSingleDigitFiltration P γ (renameDigits g⁻¹ e) := by
    unfold ShuktaAnalyticData.specialFiberSingleDigitFiltration
    rw [← Core.core_map_action, (w.toRationalShuktaData.digits P).eqv _ hγ g⁻¹ e he]
  rw [reducedSubspaceHom_smul w P hP g y, ← smul_inv_smul g (w.toRationalShuktaData.specialFiberSingleDigitFiltration P γ e), hb]
  exact _root_.dist_smul g _ _

end ShuktaAnalyticData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem castIntMatrix_shear_eq_map {K} [CommRing K] (ι : 𝓞 L →+* K) v :
    castIntMatrix K !![1, ((v : ℕ) : ℤ); 0, 1] = (!![1, ((v : ℕ) : 𝓞 L); 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)).map ι := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [castIntMatrix]

private theorem toF_shear_matrix_eq v :
    toF (𝔽 := L) (!![1, ((v : ℕ) : 𝓞 L); 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)) =
      castIntMatrix L !![1, ((v : ℕ) : ℤ); 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [castIntMatrix, toF]

/-- Bounds the special-fiber distance and pairing-minus-norm defect of a shear-shifted integral node family at a split prime. -/
theorem local_shear_node_reduction_estimate (w : ShuktaAnalyticData L) {β : L ≃ₐ[ℚ] L} {P : Nat.Primes} (hP : P ∈ w.CoordinateSubspace) {k : ℕ} (hk : 3 ≤ k)
    (hExtensionCompatibility : k ≤ (P : ℕ))
    {f : ℝ → ℝ≥0} (hfm : Measurable f) {l : ℝ} (hl : 1 ≤ l) (hfl : ∀ μ, (f μ : ℝ) ≤ l)
    (hfμ : ∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) (hsupp : ∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) (hPrimeLowerByL : 2 * l < P)
    (hScaledPairingBound : 4 * k * l * √(Real.log P) / P ≤ 1)
    {q₀ q' : ℕ} [NeZero q₀] [NeZero q'] {X : DigitSampleSpace → modularBasisCoordinates w.D q₀} {Y : DigitSampleSpace → modularBasisCoordinates w.D q'} (hX : Loc X) (hY : Loc Y)
    {τ f₀ : ℝ} (hf₀ : 0 ≤ f₀) {y : w.W.M.F}
    (hy : ∀ E : DigitSampleSpace → ZMod ((P : ℕ) ^ 1), w.IsApproximateUniformReduction P 1 τ E (w.liftBasisVariable β X) →
      dist (w.reducedSubspaceHom P y) (w.toRationalShuktaData.specialFiberSingleDigitFiltration P (fun μ ↦ f μ / l.toNNReal) (zmodBaseDigit (P : ℕ) 0 ∘ E)) ≤ f₀)
    {z : w.W.M.F} (hz : dist z (l.toNNReal • y) ≤ 2)
    (g : Fin k → DigitRenamingGroup) (hg : ∀ v : Fin k, renameDigits (g v) X = w.translateBasisVariable β X fun o ↦ -((v : ℕ) : 𝓞 L) * w.liftBasisVariable β Y o)
    (E : w.IntegralNumberFieldNodeFamily k) (hNodeFiltrationEq : ∀ v, E.z v = g v • z) (hNodeMatricesEq : ∀ v, E.integralNodeMatrices v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {R : ℕ} (hNodeRadiusEq : ∀ v, E.R v = R) {Q : ℕ} (hQ : 1 ≤ Q)
    (hTermBitBound : ∀ E' : PolynomialFiltrations.DivisorFiltrationData (w.A.res P).M k, E.IsNodeFamilyReduction (w.selectedPair P hP) E' →
      dist (w.reducedSubspaceHom P ((E.h w.W.mass).evaluationFiber (((Q : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P).mass).evaluationFiber (((Q : ℤ) : primeFieldAlgClosure P), ((1 : ℤ) : primeFieldAlgClosure P))) ≤ 1 ∧
      ∀ v : Fin k, dist (w.reducedSubspaceHom P ((E.h w.W.mass).evaluationFiber (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P).mass).evaluationFiber (((-((v : ℕ) : ℤ) : ℤ) : primeFieldAlgClosure P), ((1 : ℤ) : primeFieldAlgClosure P))) ≤ 1)
    {E₁ E₂ : DigitSampleSpace → ZMod ((P : ℕ) ^ 1)} (hE : IsLocallyUniform (commonRefinement E₁ E₂))
    (hCoordinateApproximation : ∀ v : ℕ, v < k → w.IsApproximateUniformReduction P 1 τ (fun o ↦ E₁ o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₂ o)
      (w.liftBasisVariable β (w.translateBasisVariable β X fun o ↦ -(v : 𝓞 L) * w.liftBasisVariable β Y o))) :
    dist (w.reducedSubspaceHom P ((((k : ℝ≥0) * l.toNNReal)⁻¹ • E.evaluationFiber (((Q : ℤ) : L), ((1 : ℤ) : L))).centerBySlopeMoment))
        (w.toRationalShuktaData.specialFiberSingleDigitFiltration P (fun μ ↦ dampedDigitWeight k f μ / l.toNNReal) (zmodBaseDigit (P : ℕ) 0 ∘ E₁) ⊞₂
          w.toRationalShuktaData.specialFiberSingleDigitFiltration P (fun μ ↦ (f μ - dampedDigitWeight k f μ) / l.toNNReal) (zmodBaseDigit (P : ℕ) 0 ∘ E₂)) ≤ f₀ + 4 / l ∧
      ∑ v, conePairing (E.z v) (E.divisorFiltration.evaluationFiber (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))) -
          radialNorm (E.evaluationFiber (((Q : ℤ) : L), ((1 : ℤ) : L))) ^ 2 ≤
        k * (2 * (∫ μ, (dampedDigitWeight k f μ : ℝ)) - ∫ μ, (f μ : ℝ)) +
          20 * (k : ℝ) ^ 2 * (l * f₀ + 4) * (l + l * f₀ + 4) := by
  classical
  have hReducedHomEqRes : ∀ x : w.W.M.F, w.reducedSubspaceHom P x = (w.res (w.selectedPair P hP)).reduceFiltration x := fun x ↦ by
    simp only [ShuktaAnalyticData.reducedSubspaceHom, dif_pos hP]
    rfl

  have hReducedSmulEq : ∀ (t : ℝ≥0) (x : w.W.M.F), w.reducedSubspaceHom P (t • x) = t • w.reducedSubspaceHom P x := fun t x ↦ by
    rw [hReducedHomEqRes, hReducedHomEqRes]
    exact (w.res (w.selectedPair P hP)).reduceFiltration_box_eq t x
  have hReducedCenterEq : ∀ x : w.W.M.F, w.reducedSubspaceHom P x.centerBySlopeMoment = (w.reducedSubspaceHom P x).centerBySlopeMoment := fun x ↦ by
    rw [hReducedHomEqRes, hReducedHomEqRes]
    exact (w.res (w.selectedPair P hP)).reduce_filtration_center_eq x
  have hReducedDistLe : ∀ x x' : w.W.M.F, dist (w.reducedSubspaceHom P x) (w.reducedSubspaceHom P x') ≤ dist x x' := fun x x' ↦ by
    rw [hReducedHomEqRes, hReducedHomEqRes]
    exact (w.res (w.selectedPair P hP)).dist_reduce_filtration_le x x'
  have hReducedPairingGe : ∀ x x' : w.W.M.F, conePairing x x' ≤ conePairing (w.reducedSubspaceHom P x) (w.reducedSubspaceHom P x') := fun x x' ↦ by
    rw [hReducedHomEqRes, hReducedHomEqRes]
    exact (w.res (w.selectedPair P hP)).reduceFiltration_norm_eq x x'
  have hReducedNormEq : ∀ x : w.W.M.F, radialNorm (w.reducedSubspaceHom P x) = radialNorm x := fun x ↦ by
    rw [hReducedHomEqRes]
    exact ((w.res (w.selectedPair P hP)).reduceFiltration_mean_eq x).2
  set c := w.toRationalShuktaData.core P
  set D := w.toRationalShuktaData.digits P
  set F : ℝ → ℝ≥0 := restrictToDigitInterval P f with hTransformedFunctionDef
  have hDigitIntervalMeasurable := w.explicit_digit_interval_criteria.1 P
  have hPositiveLimitOrScale : (0 : ℝ) < l := by linarith
  have hCoeLToNNReal : ((l.toNNReal : ℝ≥0) : ℝ) = l := Real.coe_toNNReal _ hPositiveLimitOrScale.le
  have hRestrictedLeOrig : ∀ μ, F μ ≤ f μ := fun μ ↦ Set.indicator_le_self _ _ μ
  have hThresholdSetsMeasurable : Measurable F := measurable_piecewise_fst_threshold hDigitIntervalMeasurable hfm
  have hFloorLeScaledBeta : ∀ μ, (F μ : ℝ) ≤ l := fun μ ↦ le_trans (by exact_mod_cast hRestrictedLeOrig μ) (hfl μ)
  have hRestrictedLeMu : ∀ μ, 0 ≤ μ → (F μ : ℝ) ≤ μ := fun μ h ↦ le_trans (by exact_mod_cast hRestrictedLeOrig μ) (hfμ μ h)
  have hFs : ∀ μ, F μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l) := fun μ h ↦
    hsupp μ fun h0 ↦ h (le_antisymm (h0 ▸ hRestrictedLeOrig μ) bot_le)
  have hRestrictedWeightUpperBound : ∀ μ, F μ ≤ l.toNNReal := fun μ ↦ by
    rw [← NNReal.coe_le_coe, hCoeLToNNReal]
    exact hFloorLeScaledBeta μ
  have hRestrictedDigitWeight : IsDigitWeight (P : ℕ) F := isDigitWeight_of_measurable_le hThresholdSetsMeasurable hRestrictedWeightUpperBound
  have hGapErrorLeUniformScale : IsDigitWeight (P : ℕ) (dampedDigitWeight k F) :=
    isDigitWeight_of_measurable_le (measurable_trimmed_weight k hThresholdSetsMeasurable) fun μ ↦ le_trans (trimmed_weight_le k F μ) (hRestrictedWeightUpperBound μ)
  have hRemainderDigitWeight : IsDigitWeight (P : ℕ) (F - dampedDigitWeight k F) :=
    isDigitWeight_of_measurable_le (hThresholdSetsMeasurable.sub (measurable_trimmed_weight k hThresholdSetsMeasurable)) fun μ ↦ le_trans tsub_le_self (hRestrictedWeightUpperBound μ)
  set e₁ : DigitSampleSpace → ZMod (P : ℕ) := fun ω ↦ zmodBaseDigit (P : ℕ) 0 (E₁ ω) - (Q : ZMod (P : ℕ)) * zmodBaseDigit (P : ℕ) 0 (E₂ ω)
  set e₂ : DigitSampleSpace → ZMod (P : ℕ) := zmodBaseDigit (P : ℕ) 0 ∘ E₂
  have hd : IsLocallyUniform (commonRefinement (zmodBaseDigit (P : ℕ) 0 ∘ E₁) e₂) := joint_uniform_digit_pair hE
  have he : IsLocallyUniform (commonRefinement e₁ e₂) := joint_uniform_add_left hd _
  have hint' : ∀ v, PolynomialFiltrations.IsBoundedIntegralFiltration (w.reducedSubspaceHom P (E.z v)) R := fun v ↦ by
    rw [hReducedHomEqRes]
    exact (w.res (w.selectedPair P hP)).reduce_preserves_finite_level (hNodeRadiusEq v ▸ E.int v)
  set E' : PolynomialFiltrations.DivisorFiltrationData (w.A.res P).M k :=
    DigitWindowLifts.configOfDistinctPoints (DigitWindowLifts.interpolation_node_injective (primeFieldAlgClosure P) (P : ℕ) hExtensionCompatibility) (fun v ↦ w.reducedSubspaceHom P (E.z v)) R hint'
  have hReductionComparison : E.IsNodeFamilyReduction (w.selectedPair P hP) E' := by
    refine ⟨fun v ↦ ?_, fun v ↦ hReducedHomEqRes _, funext fun v ↦ (hNodeRadiusEq v).symm⟩
    show castIntMatrix (primeFieldAlgClosure P) !![1, ((v : ℕ) : ℤ); 0, 1] = (E.integralNodeMatrices v).map (w.selectedPair P hP).1.ι
    rw [hNodeMatricesEq v]
    exact castIntMatrix_shear_eq_map _ v
  have hReducedMatricesEq : ∀ v, E'.g v = castIntMatrix _ !![1, ((v : ℕ) : ℤ); 0, 1] := fun v ↦ rfl
  obtain ⟨hReductionDistQ, hVectorImage⟩ := hTermBitBound E' hReductionComparison
  have hloc : ∀ v : ℕ, Loc (w.liftBasisVariable β (w.translateBasisVariable β X fun o ↦ -(v : 𝓞 L) * w.liftBasisVariable β Y o)) := fun v ↦
    (hX.commonRefinement hY).comp (fun x ↦
      liftModularBasisVector (w.binaryFormBasisPolynomial β) (translateModularCoords (w.binaryFormBasisPolynomial β) x.1 (-(v : 𝓞 L) * liftModularBasisVector (w.binaryFormBasisPolynomial β) x.2)))
  have hExtensionAtNodes : ∀ v : Fin k, dist (E'.z v) (c.levelSliceRel (D.specialFiberSingleDigitFiltration F fun ω ↦ e₁ ω - ((v : ℕ) : ZMod (P : ℕ)) * e₂ ω)) ≤
      l * f₀ + 2 := by
    intro v
    set shiftedDigitVar : DigitSampleSpace → ZMod ((P : ℕ) ^ 1) := fun o ↦ E₁ o - ((Q + (v : ℕ) : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₂ o
    have hShiftApproxAtV := hCoordinateApproximation v v.2
    have hShiftedDigitComp : (fun ω ↦ e₁ ω - ((v : ℕ) : ZMod (P : ℕ)) * e₂ ω) = zmodBaseDigit (P : ℕ) 0 ∘ shiftedDigitVar := by
      funext ω
      simp only [e₁, e₂, shiftedDigitVar, Function.comp, zero_digit_sub_nat_mul]
      push_cast
      ring
    have hPullbackShiftApprox : w.IsApproximateUniformReduction P 1 τ (renameDigits (g v)⁻¹ shiftedDigitVar) (w.liftBasisVariable β X) := by
      have h1 := hShiftApproxAtV.renameDigits (hloc v) (g v)⁻¹
      have h2 : renameDigits (g v)⁻¹ (w.liftBasisVariable β (w.translateBasisVariable β X fun o ↦ -((v : ℕ) : 𝓞 L) * w.liftBasisVariable β Y o)) = w.liftBasisVariable β X := by
        rw [← hg v]
        funext ω
        simp only [renameDigits, ShuktaAnalyticData.liftBasisVariable, Function.comp_apply, InvMemClass.coe_inv, Equiv.Perm.inv_def,
          Equiv.symm_symm, Equiv.symm_apply_apply]
      rwa [h2] at h1
    have hSingleDigitMembership : w.toRationalShuktaData.specialFiberSingleDigitFiltration P f (zmodBaseDigit (P : ℕ) 0 ∘ renameDigits (g v)⁻¹ shiftedDigitVar) =
        l.toNNReal • w.toRationalShuktaData.specialFiberSingleDigitFiltration P (fun μ ↦ f μ / l.toNNReal) (zmodBaseDigit (P : ℕ) 0 ∘ renameDigits (g v)⁻¹ shiftedDigitVar) := by
      unfold ShuktaAnalyticData.specialFiberSingleDigitFiltration
      rw [restrict_digit_interval_div_eq_smul, D.smul hRestrictedDigitWeight (uniform_digit_of_lt_length hPullbackShiftApprox.1), c.core_map_smul, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    rw [hShiftedDigitComp]
    show dist (w.reducedSubspaceHom P (E.z v)) (w.toRationalShuktaData.specialFiberSingleDigitFiltration P f (zmodBaseDigit (P : ℕ) 0 ∘ shiftedDigitVar)) ≤ l * f₀ + 2
    rw [hNodeFiltrationEq v]
    rw [w.dist_reducedHom_smul_singleDigit P hP (g v) z hRestrictedDigitWeight (uniform_digit_of_lt_length hShiftApproxAtV.1)]
    calc dist (w.reducedSubspaceHom P z) (w.toRationalShuktaData.specialFiberSingleDigitFiltration P f (zmodBaseDigit (P : ℕ) 0 ∘ renameDigits (g v)⁻¹ shiftedDigitVar))
        ≤ dist (w.reducedSubspaceHom P z) (w.reducedSubspaceHom P (l.toNNReal • y)) +
            dist (w.reducedSubspaceHom P (l.toNNReal • y)) (w.toRationalShuktaData.specialFiberSingleDigitFiltration P f (zmodBaseDigit (P : ℕ) 0 ∘ renameDigits (g v)⁻¹ shiftedDigitVar)) :=
          dist_triangle _ _ _
      _ ≤ 2 + l * f₀ := by
          gcongr
          · grind
          · rw [hReducedSmulEq, hSingleDigitMembership]
            refine (le_of_eq (dist_scale_cone_points ..)).trans ?_
            simp_all
      _ = l * f₀ + 2 := by ring
  have hδ : 0 ≤ l * f₀ + 2 := by positivity
  have hf2 := integral_sq_restricted_weight_le hDigitIntervalMeasurable hfm hl hfl hfμ hsupp
  set h : ℤ → (w.A.res P).M.F := fun s ↦ w.reducedSubspaceHom P ((E.h w.W.mass).evaluationFiber (((s : ℤ) : L), ((1 : ℤ) : L)))
    with hEvalDef
  have hQ' : dist (h Q) ((E'.h (w.A.res P).mass).evaluationFiber (((Q : ℤ) : primeFieldAlgClosure P), 1)) ≤ 1 := by
    simp_all
  have hv' : ∀ v : Fin k, dist (h (-((v : ℕ) : ℤ)))
      ((E'.h (w.A.res P).mass).evaluationFiber (((-((v : ℕ) : ℤ) : ℤ) : primeFieldAlgClosure P), 1)) ≤ 1 := by simp_all
  obtain ⟨hA, hB⟩ := local_shear_pairing_sub_norm_sq_le c D hk hExtensionCompatibility hRestrictedDigitWeight hl hδ hFloorLeScaledBeta hRestrictedLeMu hFs hf2 hScaledPairingBound he (fun v ↦ E'.z v) E' rfl
    hReducedMatricesEq hExtensionAtNodes (Q : ℤ) h hQ' hv'
  have hoff : E.IsOffDivisor (((Q : ℤ) : L), ((1 : ℤ) : L)) := by
    refine DigitWindowLifts.off_nodes_of_shear_matrices E.toDivisorFiltrationData (fun v ↦ ?_) (Q := (Q : ℤ)) (fun v ↦ ?_)
    · rw [E.cast v, hNodeMatricesEq v]
      exact toF_shear_matrix_eq v
    · have : (0 : ℤ) < (Q : ℤ) + ((v : ℕ) : ℤ) := by omega
      exact_mod_cast this.ne'
  have hReducedEvalQEq : w.reducedSubspaceHom P (E.evaluationFiber (((Q : ℤ) : L), ((1 : ℤ) : L))) = h Q := by
    simp only [h]
    rw [show (E.h w.W.mass) = E.divisorFiltration from rfl, PolynomialFiltrations.DivisorFiltrationData.generated_fiber_eq_of_avoids_nodes _ hoff]
  have hSecondDigitUniform : IsLocallyUniform E₁ := locally_uniform_fst_of_pair hE
  have hUniformFrame : IsLocallyUniform E₂ := locally_uniform_snd_of_pair hE
  refine ⟨?_, ?_⟩
  · have hQMemEvalNodes : (Q : ℤ) ∈ insert (Q : ℤ) ((Finset.univ : Finset (Fin k)).image fun v : Fin k ↦ -((v : ℕ) : ℤ)) :=
      Finset.mem_insert_self _ _
    have hA1 := hA (Q : ℤ) hQMemEvalNodes
    have hShiftNonnegative : (fun ω ↦ e₁ ω + (((Q : ℤ) : ℤ) : ZMod (P : ℕ)) * e₂ ω) = zmodBaseDigit (P : ℕ) 0 ∘ E₁ := by
      funext ω
      simp only [e₁, e₂, Function.comp, Int.cast_natCast]
      ring
    rw [hShiftNonnegative] at hA1
    set T' := c.levelSliceRel (D.specialFiberSingleDigitFiltration (dampedDigitWeight k F) (zmodBaseDigit (P : ℕ) 0 ∘ E₁) ⊞₂ D.specialFiberSingleDigitFiltration (F - dampedDigitWeight k F) e₂) with hTargetDef
    have hc1 : restrictToDigitInterval (P : ℕ) (dampedDigitWeight k f) = dampedDigitWeight k F := by
      simp only [F, restrictToDigitInterval, trimmed_weight_indicator]
    have hSecondaryRatePos : restrictToDigitInterval (P : ℕ) (fun μ ↦ f μ - dampedDigitWeight k f μ) = F - dampedDigitWeight k F := by
      funext μ
      simp only [F, restrictToDigitInterval, trimmed_weight_indicator, Pi.sub_apply]
      by_cases hμ : μ ∈ DigitFiltrationSynthesis.openDigitInterval (P : ℕ)
      · simp [Set.indicator_of_mem hμ]
      · simp [Set.indicator_of_notMem hμ]
    have hT : w.toRationalShuktaData.specialFiberSingleDigitFiltration P (fun μ ↦ dampedDigitWeight k f μ / l.toNNReal) (zmodBaseDigit (P : ℕ) 0 ∘ E₁) ⊞₂
        w.toRationalShuktaData.specialFiberSingleDigitFiltration P (fun μ ↦ (f μ - dampedDigitWeight k f μ) / l.toNNReal) (zmodBaseDigit (P : ℕ) 0 ∘ E₂) = l.toNNReal⁻¹ • T' := by
      unfold ShuktaAnalyticData.specialFiberSingleDigitFiltration
      rw [restrict_digit_interval_div_eq_smul, restrict_digit_interval_div_eq_smul, hc1, hSecondaryRatePos, D.smul hGapErrorLeUniformScale (uniform_digit_of_lt_length hSecondDigitUniform), D.smul hRemainderDigitWeight (uniform_digit_of_lt_length hUniformFrame), c.core_map_smul,
        c.core_map_smul, hTargetDef, c.core_map_box, smul_box_distrib]
    have : c.W'.IsDense := c.dense
    have hIntegratedFormula : T'.slopeMoment = 0 := by
      rw [hTargetDef, (c.core_map_preserves_law_mean _).2]
      exact IsNonpositiveOnFixedPoints.slopeMoment (DigitFiltrationSynthesis.PairedFiltrationComparison.pair_box_nonpositive_on_fixed (D.is_equivariant_replication_family hGapErrorLeUniformScale) (D.is_equivariant_replication_family hRemainderDigitWeight) hd)
    have hScaledTargetMeanZero : (l.toNNReal⁻¹ • T').slopeMoment = 0 := by
      rw [ValuedFiltration.slope_moment_smul, hIntegratedFormula, mul_zero]
    have hTotalValuationComparison : totalValuation ((w.A.res P).M.Sub Unit) = 1 := (w.A.res P).mass
    erw [hT]
    rw [hReducedCenterEq, hReducedSmulEq, hReducedEvalQEq]
    have hIndexPos : (k : ℝ≥0) ≠ 0 := by positivity
    have hLToNNRealNeZero : l.toNNReal ≠ 0 := by simp
                                                 linarith
    have hMappedStepMeasurable : l.toNNReal⁻¹ • T' = ((k : ℝ≥0) * l.toNNReal)⁻¹ • ((k : ℝ≥0) • T') := by
      rw [smul_smul]
      congr 1
      field_simp
    calc dist ((((k : ℝ≥0) * l.toNNReal)⁻¹ • h Q).centerBySlopeMoment) (l.toNNReal⁻¹ • T')
        ≤ dist (((k : ℝ≥0) * l.toNNReal)⁻¹ • h Q) (l.toNNReal⁻¹ • T') := (centered_dist_le_dist hTotalValuationComparison _ hScaledTargetMeanZero).1
      _ = ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) * dist (h Q) ((k : ℝ≥0) • T') := by
          rw [hMappedStepMeasurable]
          erw [dist_scale_cone_points]
      _ ≤ ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) * (k * (l * f₀ + 2) + 2) := by
          gcongr
          exact hA1
      _ ≤ f₀ + 4 / l := by
          have hCastLower : (1 : ℝ) ≤ k := by bound
          rw [NNReal.coe_inv, NNReal.coe_mul, hCoeLToNNReal, NNReal.coe_natCast]
          rw [inv_mul_le_iff₀ (by positivity)]
          have : k * l * (f₀ + 4 / l) = k * l * f₀ + 4 * k := by field_simp
          linarith
  · have hint := integral_trimmed_restricted_sub_eq hDigitIntervalMeasurable k hfm hfl hsupp hPrimeLowerByL
    have hB' := hB
    rw [hint] at hB'
    have hsum : ∑ v, conePairing (E.z v) (E.divisorFiltration.evaluationFiber (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))) ≤
        ∑ v : Fin k, conePairing (E'.z v) (h (-((v : ℕ) : ℤ))) :=
      by bound
    have hNormPreservation : radialNorm (E.evaluationFiber (((Q : ℤ) : L), ((1 : ℤ) : L))) = radialNorm (h Q) := by
      grind
    have hScalePowerProduct : 20 * (k : ℝ) ^ 2 * (l * f₀ + 2 + 2) * (l + (l * f₀ + 2) + 2) =
        20 * (k : ℝ) ^ 2 * (l * f₀ + 4) * (l + l * f₀ + 4) := by ring
    have hRelTendstoZero : ∑ v : Fin k, conePairing (E'.z v) (h (-((v : ℕ) : ℤ))) - radialNorm (h Q) ^ 2 ≤
        k * (2 * (∫ μ, (dampedDigitWeight k f μ : ℝ)) - ∫ μ, (f μ : ℝ)) +
          20 * (k : ℝ) ^ 2 * (l * f₀ + 2 + 2) * (l + (l * f₀ + 2) + 2) := hB'
    rw [hNormPreservation]
    linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisReductionBudget

private theorem basis_card_cast_pos (w : ShuktaAnalyticData L) : (0 : ℝ) < Fintype.card w.D := by
  have h := Module.finrank_eq_card_basis w.b
  have h0 : 0 < Module.finrank ℚ L := Module.finrank_pos
  simp_all

private theorem exceptional_weight_of_local_weight_sum (w : ShuktaAnalyticData L) {ω} (hω : w.HasFiniteSupportBound ω) (f : LiftedFiltration L → ℝ) (hf : ∀ q, 0 ≤ f q)
    {B K} (hK : 0 < K) (hB : ∀ T : Finset (LiftedFiltration L), ∑ q ∈ T, f q * w.normalizedPrimeLogWeight q ≤ B) :
    ω.HasSmallExceptionalPrimeWeight ((Fintype.card w.D : ℝ) * B / (K * ω.Λ)) fun P ↦ ∀ hP : P ∈ w.CoordinateSubspace, f (w.selectedPair P hP) < K := by
  classical
  set g : Nat.Primes → ℝ := fun P ↦ if hP : P ∈ w.CoordinateSubspace then f (w.selectedPair P hP) else 0 with hg
  have hg0 : ∀ P, 0 ≤ g P := by
    aesop
  have hd := basis_card_cast_pos w
  have hT := hB (ω.S.attach.image fun P ↦ w.selectedPair P.1 (hω P.2))
  rw [Finset.sum_image (by
    intro P _ Q _ hPQ
    exact Subtype.ext (congrArg (fun q : LiftedFiltration L ↦ q.1.P) hPQ))] at hT
  refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω (PrimeWeightDistribution.exceptional_weight_le_of_log_sum ω g hg0 hK (by
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P * Real.log P :=
          (Finset.sum_attach ω.S (fun P ↦ g P * Real.log P)).symm
      _ = _ := (by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    simp only [hg, dif_pos (hω P.2), Ext.normalizedPrimeLogWeight, ShuktaAnalyticData.selectedPair]
    field_simp)
      _ ≤ _ := mul_le_mul_of_nonneg_left hT hd.le)) le_rfl ?_
  aesop

private theorem log_max_one_nat n : Real.log ((max n 1 : ℕ) : ℝ) = Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp_all
  grind

private theorem house_intCast_le {x} {H : ℕ} (hx : |x| ≤ (H : ℤ)) :
    NumberField.house (((x : 𝓞 L)) : L) ≤ (H : ℝ) := by
  have hc : (((x : 𝓞 L)) : L) = (x : L) := by simp
  rw [hc, NumberField.house_intCast]
  exact_mod_cast hx

end GaloisReductionBudget

open GaloisReductionBudget in
theorem small_exceptional_weight_node_red (w : ShuktaAnalyticData L) ω (hω : w.HasFiniteSupportBound ω) {k : ℕ} (E : w.IntegralNumberFieldNodeFamily k) (Q : ℕ) {M : ℝ}
    (hM : w.nodeEvaluationDegreeMajorant w.fieldConstant E (Q + k) ≤ M) :
    ω.HasSmallExceptionalPrimeWeight (((k : ℝ) + 1) * ((Fintype.card w.D : ℝ) * (4 * ((E.totalWindowRadius : ℝ) + 1) * M) / ω.Λ)) fun P ↦
      ∀ hP : P ∈ w.CoordinateSubspace, ∀ E' : PolynomialFiltrations.DivisorFiltrationData (w.A.res P).M k, E.IsNodeFamilyReduction (w.selectedPair P hP) E' →
        dist (w.reducedSubspaceHom P ((E.h w.W.mass).evaluationFiber (((Q : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).evaluationFiber (((Q : ℤ) : primeFieldAlgClosure P), ((1 : ℤ) : primeFieldAlgClosure P))) ≤ 1 ∧
        ∀ v : Fin k, dist (w.reducedSubspaceHom P ((E.h w.W.mass).evaluationFiber ((-((v : ℕ) : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).evaluationFiber ((-((v : ℕ) : ℤ) : primeFieldAlgClosure P), ((1 : ℤ) : primeFieldAlgClosure P))) ≤ 1 := by
  classical
  have hAggregateEquality : (0 : ℝ) ≤ (E.totalWindowRadius : ℝ) := Nat.cast_nonneg _
  set K : ℝ := 1 / (4 * ((E.totalWindowRadius : ℝ) + 1)) with hGrowthMajorantDef
  have hDefectThresholdPos : 0 < K := by rw [hGrowthMajorantDef]; positivity
  set Hp : ℕ := max (Q + k) 1 with hHp
  have hPointHeightCastGeOne : 1 ≤ Hp := le_max_right _ _
  have hMb : w.nodeEvaluationDegreeMajorant w.fieldConstant E Hp ≤ M := by
    have he : w.nodeEvaluationDegreeMajorant w.fieldConstant E Hp = w.nodeEvaluationDegreeMajorant w.fieldConstant E (Q + k) := by
      simp only [hHp, NumberFieldLocalShuktaData.nodeEvaluationDegreeMajorant, log_max_one_nat]
    rw [he]
    exact hM
  let pt : Option (Fin k) → ℤ := fun o ↦ match o with
    | none => (Q : ℤ)
    | some v => -((v : ℕ) : ℤ)
  have hPointwiseRewrite : ∀ o, |pt o| ≤ (Hp : ℤ) := by
    intro o
    have h1 : ((Q + k : ℕ) : ℤ) ≤ (Hp : ℤ) := by exact_mod_cast le_max_left (Q + k) 1
    cases o with
    | none =>
      simp only [pt, Nat.abs_cast]
      push_cast at h1
      omega
    | some v =>
      simp only [pt, abs_neg, Nat.abs_cast]
      have statusFlagWeight := v.isLt
      push_cast at h1
      omega
  have h1 : |(1 : ℤ)| ≤ (Hp : ℤ) := by rw [abs_one]; exact_mod_cast hPointHeightCastGeOne
  have key : ∀ o : Option (Fin k), ω.HasSmallExceptionalPrimeWeight ((Fintype.card w.D : ℝ) * (4 * ((E.totalWindowRadius : ℝ) + 1) * M) / ω.Λ) fun P ↦
      ∀ hP : P ∈ w.CoordinateSubspace, ∀ E' : PolynomialFiltrations.DivisorFiltrationData (w.A.res P).M k, E.IsNodeFamilyReduction (w.selectedPair P hP) E' →
        dist (w.reducedSubspaceHom P ((E.h w.W.mass).evaluationFiber (((pt o : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P).mass).evaluationFiber (((pt o : ℤ) : primeFieldAlgClosure P), ((1 : ℤ) : primeFieldAlgClosure P))) ≤ 1 := by
    intro o
    have hp0 : ((((pt o : ℤ) : 𝓞 L)), (((1 : ℤ) : 𝓞 L))) ≠ 0 := by
      intro h
      have h2 := congrArg Prod.snd h
      simp at h2
    obtain ⟨-, -, err, hErrNonneg, hErrLogSumLe, hdist⟩ := w.uniform_field_degree_estimates.node E ((((pt o : ℤ) : 𝓞 L)), (((1 : ℤ) : 𝓞 L))) Hp hp0
      hPointHeightCastGeOne (house_intCast_le (hPointwiseRewrite o)) (house_intCast_le h1)
    have hm := exceptional_weight_of_local_weight_sum w hω err hErrNonneg hDefectThresholdPos fun T ↦ (hErrLogSumLe T).trans hMb
    refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω hm (le_of_eq ?_) ?_
    · rw [hGrowthMajorantDef]
      have hΛ := ne_of_gt ω.prime_weight_normalizer_pos
      have h4 : (4 * ((E.totalWindowRadius : ℝ) + 1)) ≠ 0 := by positivity
      field_simp
    · intro P _ hP hSp E' hPointwiseCompatibility
      have hSideCondition : ((w.selectedPair P hSp).1.ι (((pt o : ℤ) : 𝓞 L)), (w.selectedPair P hSp).1.ι (((1 : ℤ) : 𝓞 L))) ≠ 0 := by
        intro h
        have h2 := congrArg Prod.snd h
        simp at h2
      have h2 := hdist (w.selectedPair P hSp) E' hPointwiseCompatibility hSideCondition
      have hc1 : (((pt o : ℤ) : 𝓞 L) : L) = ((pt o : ℤ) : L) := by push_cast; rfl
      have hSecondaryRatePos : (((1 : ℤ) : 𝓞 L) : L) = ((1 : ℤ) : L) := by push_cast; rfl
      have hi1 : (w.selectedPair P hSp).1.ι (((pt o : ℤ) : 𝓞 L)) = ((pt o : ℤ) : primeFieldAlgClosure P) := map_intCast _ _
      have hSecondIndexCondition : (w.selectedPair P hSp).1.ι (((1 : ℤ) : 𝓞 L)) = ((1 : ℤ) : primeFieldAlgClosure P) := map_intCast _ _
      dsimp only at h2
      rw [hc1, hSecondaryRatePos, hi1, hSecondIndexCondition] at h2
      have hReductionComparison : w.reducedSubspaceHom P ((E.h w.W.mass).evaluationFiber (((pt o : ℤ) : L), ((1 : ℤ) : L))) =
          w.reduceFiltration (w.selectedPair P hSp) (E.divisorFiltration.evaluationFiber (((pt o : ℤ) : L), ((1 : ℤ) : L))) := by
        simp only [ShuktaAnalyticData.reducedSubspaceHom, dif_pos hSp]
        rfl
      rw [hReductionComparison]
      have hlt : 4 * (E.totalWindowRadius : ℝ) * err (w.selectedPair P hSp) < 1 := by
        have hP' := hP hSp
        have hNormalizationStep : 4 * (E.totalWindowRadius : ℝ) * err (w.selectedPair P hSp) ≤ 4 * (E.totalWindowRadius : ℝ) * K :=
          mul_le_mul_of_nonneg_left hP'.le (by positivity)
        have h3 : 4 * (E.totalWindowRadius : ℝ) * K < 1 := by
          rw [hGrowthMajorantDef]
          have hpos : (0 : ℝ) < 4 * ((E.totalWindowRadius : ℝ) + 1) := by positivity
          rw [mul_one_div, div_lt_one hpos]
          linarith
        linarith
      have hsq :=
        (lt_of_le_of_lt h2 hlt).le
      exact (pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero).1 hsq
  have hPointwiseSquaredBound := PrimeWeightDistribution.exceptional_weight_finset_forall ω (Finset.univ : Finset (Option (Fin k)))
    (fun _ ↦ (Fintype.card w.D : ℝ) * (4 * ((E.totalWindowRadius : ℝ) + 1) * M) / ω.Λ) _ (fun o _ ↦ key o)
  refine PrimeWeightDistribution.HasSmallExceptionalPrimeWeight.mono ω hPointwiseSquaredBound (le_of_eq ?_) ?_
  · simp [Finset.sum_const, Finset.card_univ, Fintype.card_option]
  · intro P _ hP hSp E' hPointwiseCompatibility
    refine ⟨?_, fun v ↦ ?_⟩
    · simpa [pt] using hP none (Finset.mem_univ _) hSp E' hPointwiseCompatibility
    · simpa [pt] using hP (some v) (Finset.mem_univ _) hSp E' hPointwiseCompatibility

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
namespace GaloisStepArithmetic

/-- Bounds the Galois exceptional-prime reduction weight fraction by S^-9. -/
theorem galois_exceptional_weight_le_inv_pow {S G L l B Q Λ k R d fieldConstant : ℝ} (hS : 100 ≤ S) (hFirstWitnessProperty : S ^ 50 ≤ G) (hΛ : G ^ 1000 ≤ Λ)
    (hDualCompSum : L ^ 40 ≤ S) (hL : 2 ≤ L) (hCastLower : 1 ≤ k) (hEncodedKeyBoundOrFormula : k ≤ L ^ 2) (hR1 : 1 ≤ R)
    (hR : R ≤ 100 * l * L ^ 2 + 4) (hLogCardSupportLe : 1 ≤ l) (hGrowthUpperEstimate : l ^ 2 ≤ G) (hB : B ≤ l * S) (hQ : 1 ≤ Q)
    (hLogLargeModulusBound : Real.log Q ≤ S ^ (1 / 4 : ℝ)) (hDenominatorCondition : 0 ≤ d) (hdc : d ≤ fieldConstant) (hConstPowTenLeS : fieldConstant ^ 10 ≤ S) :
    (k + 1) * (d * (4 * (k * R + 1) * (fieldConstant / 1000 * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) / Λ) ≤ (S ^ 9)⁻¹ := by
  have hS1 : 1 ≤ S := by linarith
  have hScaleLeGrowth := (le_self_pow₀ hS1 (by norm_num)).trans hFirstWitnessProperty
  have hHundredLeGrowthSq : 100 ≤ G := by linarith
  have hIntegrandFormula : 1 ≤ G := by linarith
  have hRequiredSideCondition : 0 ≤ G := by linarith
  have hFirstWitness : 1 ≤ L := by linarith
  have hScaleLowerOrMembership := ((le_self_pow₀ hFirstWitness (by norm_num)).trans hDualCompSum).trans hScaleLeGrowth
  have hLLeG := (le_self_pow₀ hLogCardSupportLe (by norm_num)).trans hGrowthUpperEstimate
  have hIndexPos : 0 ≤ k := by linarith
  have hZeroCondition : 0 ≤ R := by linarith
  have hPositiveLimitOrScale : 0 ≤ l := by linarith
  have hGroupVolumeUpper : G ^ 2 = G * G := by ring
  have hNodeCountLeG := hEncodedKeyBoundOrFormula.trans (pow_le_pow_left₀ (by linarith) hScaleLowerOrMembership 2)
  have hDepthLeTimeDepth : l * L ^ 2 ≤ G ^ 3 := by
    have h1 := pow_le_pow_left₀ (by linarith) hScaleLowerOrMembership 2
    calc l * L ^ 2 ≤ G * G ^ 2 := by nlinarith
      _ = G ^ 3 := by ring
  have hGrowthOrRoundingBudget : 1 ≤ G ^ 3 := one_le_pow₀ hIntegrandFormula
  have hTenThousandLeGSq : 10000 ≤ G ^ 2 := by
    have h := mul_le_mul hHundredLeGrowthSq hHundredLeGrowthSq (by norm_num) hRequiredSideCondition
    linarith
  have hReferenceComparison : R ≤ G ^ 5 := by
    have h := mul_le_mul_of_nonneg_right hTenThousandLeGSq (by positivity : (0 : ℝ) ≤ G ^ 3)
    linarith
  have hK1 : 1 ≤ k * R + 1 := by nlinarith
  have hK0 : 0 ≤ k * R + 1 := by linarith
  have hKG : k * R + 1 ≤ G ^ 8 := by
    have h7 : k * R ≤ G ^ 7 := by
      calc k * R ≤ G ^ 2 * G ^ 5 := by bound
        _ = G ^ 7 := by ring
    have hPositiveMargin : G ^ 8 = G * G ^ 7 := by ring
    have hOneLeGPow7 : 1 ≤ G ^ 7 := one_le_pow₀ hIntegrandFormula
    have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 7)
    rw [hPositiveMargin]
    linarith
  have hKAddOneLeGCube : k + 1 ≤ G ^ 3 := by
    have h3 : G ^ 3 = G * G ^ 2 := by ring
    have h21 : 1 ≤ G ^ 2 := one_le_pow₀ hIntegrandFormula
    have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 2)
    rw [h3]
    linarith
  have hLBLeGSq : l * B ≤ G ^ 2 := by
    calc l * B ≤ l * (l * S) := mul_le_mul_of_nonneg_left hB hPositiveLimitOrScale
      _ = l ^ 2 * S := by ring
      _ ≤ G * G := by bound
      _ = G ^ 2 := by ring
  have hX : k * (l * B) ≤ G ^ 4 := by
    calc k * (l * B) ≤ k * G ^ 2 := mul_le_mul_of_nonneg_left hLBLeGSq hIndexPos
      _ ≤ G ^ 2 * G ^ 2 := mul_le_mul_of_nonneg_right hNodeCountLeG (by positivity)
      _ = G ^ 4 := by ring
  have hLogArgumentExpansion : Real.log (2 * k * (k * R + 1)) ≤ G ^ 11 := (Real.log_le_self (by positivity)).trans (by
      have hAuxiliaryNumericBound : k * (k * R + 1) ≤ G ^ 10 := by
        calc k * (k * R + 1) ≤ G ^ 2 * G ^ 8 := mul_le_mul hNodeCountLeG hKG hK0 (by positivity)
          _ = G ^ 10 := by ring
      calc 2 * k * (k * R + 1) = 2 * (k * (k * R + 1)) := by ring
        _ ≤ G * G ^ 10 := mul_le_mul (by linarith) hAuxiliaryNumericBound (by positivity) hRequiredSideCondition
        _ = G ^ 11 := by ring)
  have hLogQLeG : Real.log Q ≤ G := by
    have h : S ^ (1 / 4 : ℝ) ≤ S ^ (1 : ℝ) :=
      by bound
    rw [Real.rpow_one] at h
    linarith
  have hLogKBound := (Real.log_le_self hIndexPos).trans hNodeCountLeG
  have hY : Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k ≤ G ^ 12 := by
    have hMeasurableRepresentativeEq : G ≤ G ^ 11 := le_self_pow₀ hIntegrandFormula (by norm_num)
    have hGSqLowerOrLePow : G ^ 2 ≤ G ^ 11 := pow_le_pow_right₀ hIntegrandFormula (by norm_num)
    have h12 : G ^ 12 = G * G ^ 11 := by ring
    have h := mul_le_mul_of_nonneg_right (by linarith : (3 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 11)
    rw [h12]
    linarith
  have hK2 : (k * R + 1) ^ 2 ≤ G ^ 16 := by
    calc (k * R + 1) ^ 2 ≤ (G ^ 8) ^ 2 := pow_le_pow_left₀ hK0 hKG 2
      _ = G ^ 16 := by ring
  have integerNodeProjectiveConv : k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k) ≤ G ^ 29 := by
    have h1 : (k * R + 1) ^ 2 *
        (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k) ≤ G ^ 28 := by
      calc _ ≤ (k * R + 1) ^ 2 * G ^ 12 := mul_le_mul_of_nonneg_left hY (by positivity)
        _ ≤ G ^ 16 * G ^ 12 := mul_le_mul_of_nonneg_right hK2 (by positivity)
        _ = G ^ 28 := by ring
    have h4 : G ^ 4 ≤ G ^ 28 := pow_le_pow_right₀ hIntegrandFormula (by norm_num)
    have hPow29Identity : G ^ 29 = G * G ^ 28 := by ring
    have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 28)
    rw [hPow29Identity]
    linarith
  have hN : (k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) +
      (k * R + 1) ^ 2 * (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))
      ≤ 8000 * G ^ 56 := by
    calc _ ≤ (k + 1) * (8000 * G ^ 53) := mul_le_mul_of_nonneg_left (by
      calc _ ≤ 4 * (k * R + 1) * (2000 * G ^ 45) := mul_le_mul_of_nonneg_left (by
      calc _ ≤ 2000 * (k * R + 1) ^ 2 * G ^ 29 := mul_le_mul_of_nonneg_left integerNodeProjectiveConv (by positivity)
        _ ≤ 2000 * G ^ 16 * G ^ 29 := by gcongr
        _ = 2000 * G ^ 45 := by ring) (by positivity)
        _ ≤ 4 * G ^ 8 * (2000 * G ^ 45) := by gcongr
        _ = 8000 * G ^ 53 := by ring) (by positivity)
      _ ≤ G ^ 3 * (8000 * G ^ 53) := by gcongr
      _ = 8000 * G ^ 56 := by ring
  have hPenaltyNonneg := lt_of_lt_of_le (by positivity) hΛ
  have hSPowNineBound : 0 < S ^ 9 := by positivity
  have hWitnessProperty : fieldConstant ≤ S := by
    rcases le_or_gt fieldConstant 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num)).trans hConstPowTenLeS
  have hc0 := hDenominatorCondition.trans hdc
  have hCompatX : d * fieldConstant / 1000 ≤ G ^ 2 := by
    have h1 := mul_le_mul (hdc.trans hWitnessProperty) hWitnessProperty hc0 (by linarith)
    have h2 : S * S ≤ G ^ 2 := by
      rw [sq]
      exact mul_le_mul hScaleLeGrowth hScaleLeGrowth (by linarith) hRequiredSideCondition
    have h3 := mul_nonneg hDenominatorCondition hc0
    linarith
  have hDegreeCoefficientNonneg : 0 ≤ d * fieldConstant / 1000 := by have := mul_nonneg hDenominatorCondition hc0
                                                                     linarith
  have hrw : (k + 1) * (d * (4 * (k * R + 1) * (fieldConstant / 1000 * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) / Λ) =
      d * fieldConstant / 1000 * ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) / Λ := by ring
  rw [hrw, div_le_iff₀ hPenaltyNonneg, inv_mul_eq_div, le_div_iff₀ hSPowNineBound]
  calc _ ≤ G ^ 2 * (8000 * G ^ 56) * S ^ 9 := mul_le_mul_of_nonneg_right (by
    rcases le_total 0 ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) with h | h
    · exact mul_le_mul hCompatX hN h (by positivity)
    · have h1 := mul_nonpos_of_nonneg_of_nonpos hDegreeCoefficientNonneg h
      have h2 : 0 ≤ G ^ 2 * (8000 * G ^ 56) := by positivity
      linarith) hSPowNineBound.le
    _ ≤ Λ := (by
    have hArithmeticRewrite := pow_le_pow_left₀ (by linarith) hScaleLeGrowth 9
    have hEightThousandLeGSq : 8000 ≤ G ^ 2 := by linarith
    calc G ^ 2 * (8000 * G ^ 56) * S ^ 9 ≤ G ^ 2 * (G ^ 2 * G ^ 56) * G ^ 9 := by gcongr
      _ = G ^ 69 := by ring
      _ ≤ G ^ 1000 := pow_le_pow_right₀ hIntegrandFormula (by norm_num)
      _ ≤ Λ := hΛ)

/-- Bounds the per-step Galois degree overhead by l*L^42 under the standard parameter hierarchy. -/
theorem galois_step_degree_overhead_le {S L l a lq k R d fieldConstant : ℝ} (hS : 100 ≤ S) (hL : 2 ≤ L) (hDualCompSum : L ^ 42 ≤ S) (hl : S ^ 60 ≤ l)
    (hLogLLeL : Real.log l ≤ L) (ha0 : 0 ≤ a) (ha : a ≤ 4 * S ^ (-(1 / 2) : ℝ)) (hScalarSignOrAnnihilation : 0 ≤ lq)
    (hq : lq ≤ S ^ (1 / 4 : ℝ)) (three_le_node_count : 3 ≤ k) (hEncodedKeyBoundOrFormula : k ≤ L ^ 2) (hR1 : 1 ≤ R) (hR : R ≤ 100 * l * L ^ 2 + 4)
    (hDerivedBoundOrVanishing : 1 ≤ d) (hdc : d ≤ fieldConstant) (data_const_le_T : fieldConstant ≤ L) :
    (lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) + fieldConstant * k ^ 3 * R ^ 2 * Real.log (4 * d * k ^ 2 * R)) /
      (k * l) ≤ l * L ^ 42 := by
  have hLPow40LeS : L ^ 40 ≤ S := by nlinarith
  have h0 := step_degree_overhead_le hS hL hLPow40LeS hl hLogLLeL ha0 ha hScalarSignOrAnnihilation hq three_le_node_count hEncodedKeyBoundOrFormula hR1 hR
  have hLogCardSupportLe := le_trans (one_le_pow₀ (by linarith)) hl
  have hIdxEq : 0 < k * l := by positivity
  rw [div_le_iff₀ hIdxEq] at h0 ⊢
  have hT : 0 ≤ 20 * k ^ 2 * (l * a + 4) * (l + l * a + 4) := by positivity
  have hLogOrPowerMajorant : 36 ≤ 4 * k ^ 2 * R := by nlinarith
  have hLogArgumentExpansion : 1 ≤ Real.log (4 * k ^ 2 * R) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hLogDimensionComparison : Real.log (4 * d * k ^ 2 * R) = Real.log (4 * k ^ 2 * R) + Real.log d := by
    rw [show 4 * d * k ^ 2 * R = (4 * k ^ 2 * R) * d by ring, Real.log_mul (by positivity) (by positivity)]
  have hLogFieldDimensionNonneg := Real.log_nonneg hDerivedBoundOrVanishing
  have hCoordinateBound : Real.log d ≤ L := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hc0 : 0 ≤ fieldConstant := by linarith
  have hA : fieldConstant * (Real.log (4 * k ^ 2 * R) + Real.log d) ≤ 2000 * L ^ 2 * Real.log (4 * k ^ 2 * R) := by
    have h1 :=
      mul_le_mul data_const_le_T (by linarith) (by positivity) (by linarith)
    have h2 : L * Real.log (4 * k ^ 2 * R) ≤ L ^ 2 * Real.log (4 * k ^ 2 * R) := by
      bound
    have h3 := le_mul_of_one_le_right (by positivity) hLogArgumentExpansion
    have h4 : 0 ≤ L ^ 2 * Real.log (4 * k ^ 2 * R) := by positivity
    nlinarith
  have hIndexPos : 0 ≤ k ^ 3 * R ^ 2 := by positivity
  have hB' : fieldConstant * k ^ 3 * R ^ 2 * Real.log (4 * d * k ^ 2 * R) ≤
      L ^ 2 * (2000 * k ^ 3 * R ^ 2 * Real.log (4 * k ^ 2 * R)) := by
    rw [hLogDimensionComparison]
    calc fieldConstant * k ^ 3 * R ^ 2 * (Real.log (4 * k ^ 2 * R) + Real.log d)
        = k ^ 3 * R ^ 2 * (fieldConstant * (Real.log (4 * k ^ 2 * R) + Real.log d)) := by ring
      _ ≤ k ^ 3 * R ^ 2 * (2000 * L ^ 2 * Real.log (4 * k ^ 2 * R)) := mul_le_mul_of_nonneg_left hA hIndexPos
      _ = _ := by ring
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hC :=
    le_mul_of_one_le_left (mul_nonneg hScalarSignOrAnnihilation hT) hL2
  calc _ ≤ L ^ 2 * (lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) +
        2000 * k ^ 3 * R ^ 2 * Real.log (4 * k ^ 2 * R)) := by linarith
    _ ≤ L ^ 2 * (l * L ^ 40 * (k * l)) := by bound
    _ = l * L ^ 42 * (k * l) := by ring

end GaloisStepArithmetic
end ShuktaAnalysis.Field.GaloisShuktaAnalysis
open scoped NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta ShuktaAnalysis.Field
namespace GaloisShearNodes

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem interpolation_node_injective k : Function.Injective fun v : Fin k ↦ ((DigitFiltrations.DigitWindowLifts.chartTransformedFamily k v : ℤ) : L) := by
  intro a b h
  simp [DigitFiltrations.DigitWindowLifts.chartTransformedFamily, Int.cast_natCast, neg_inj, Nat.cast_inj] at h
  omega

/-- Constructs an integral Galois node family with upper-triangular unit shear matrices. -/
def mkShearNodeFamily (w : ShuktaAnalyticData L) {k : ℕ} (hk : 1 ≤ k) (z : Fin k → w.W.M.F) (R : ℕ) (hf : ∀ v, w.IsFinitelyGeneratedFiltration (z v))
    (hz : ∀ v, PolynomialFiltrations.IsBoundedIntegralFiltration (z v) R) : w.IntegralNumberFieldNodeFamily k where
  toDivisorFiltrationData := DigitFiltrations.DigitWindowLifts.configOfDistinctPoints (interpolation_node_injective k) z R hz
  integralNodeMatrices v := !![1, ((v : ℕ) : 𝓞 L); 0, 1]
  cast v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [DigitFiltrations.DigitWindowLifts.configOfDistinctPoints, castIntMatrix, toF]
  one v := by simp
  fin := hf
  H := k
  one_le := hk
  bound v i j := by
    fin_cases i <;> fin_cases j
    · simpa using (show NumberField.house (((1 : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]
                                                                 simpa using (by exact_mod_cast hk))
    · simpa using (show NumberField.house ((((v : ℕ) : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]
                                                                       simp)
    · simpa using (show NumberField.house (((0 : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]
                                                                 simp)
    · simpa using (show NumberField.house (((1 : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]
                                                                 simp_all)

/-- Shows that evaluating a shear-matrix node family at (Q, 1) preserves finite generation, radius bound, and mean sum. -/
theorem shear_node_eval_fg_and_mean (w : ShuktaAnalyticData L) {k} (E : w.IntegralNumberFieldNodeFamily k) (hg : ∀ v, E.integralNodeMatrices v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) :
    w.IsFinitelyGeneratedFiltration (E.evaluationFiber ((Q : L), 1)) ∧ PolynomialFiltrations.IsBoundedIntegralFiltration (E.evaluationFiber ((Q : L), 1)) E.totalWindowRadius ∧
      (E.evaluationFiber ((Q : L), 1)).slopeMoment = ∑ v, (E.z v).slopeMoment := by
  have hoff := ShearNodeDegreeBounds.shear_nat_point_avoids_nodes w.toNumberFieldLocalShuktaData E hg hQ
  have hp0 := hoff.1
  refine ⟨AffineEvaluationDegrees.output_filtration_is_generated w.toNumberFieldLocalShuktaData E hoff, ?_, ?_⟩
  · rw [← PolynomialFiltrations.DivisorFiltrationData.generated_fiber_eq_of_avoids_nodes _ hoff]
    exact PolynomialFiltrations.DivisorFiltrationData.convolution_fiber_has_integral_cutoff _ hp0
  · rw [← PolynomialFiltrations.DivisorFiltrationData.generated_fiber_eq_of_avoids_nodes _ hoff]
    exact PolynomialFiltrations.DivisorFiltrationData.generated_fiber_mean_eq_sum _ hp0

/-- Bounds the Galois node-reduction budget of a shear family in terms of k, R, Q, and the degree bound. -/
theorem shear_node_reduction_budget_le (w : ShuktaAnalyticData L) {k : ℕ} (E : w.IntegralNumberFieldNodeFamily k) {R Q : ℕ} {z} {l B'} (hCastLower : 1 ≤ k)
    (hQHeightPos : 1 ≤ Q) (hAggregateEquality : (E.totalWindowRadius : ℝ) = k * R) (hH : E.H = k) (hDz : ∀ v, w.numberFieldFiltrationDegree (E.z v) = w.numberFieldFiltrationDegree z)
    (hDivisorNodeValues : w.numberFieldFiltrationDegree z ≤ l * B') (hEnlargedCostNonneg : 0 ≤ l * B') (hc0 : 0 ≤ w.fieldConstant) :
    w.nodeEvaluationDegreeMajorant w.fieldConstant E (Q + k) ≤ w.fieldConstant / 1000 * (2000 * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
      (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k))) := by
  have hScaleProductBound : (1 : ℝ) ≤ k := by simp_all
  have hQR : (1 : ℝ) ≤ Q := by simp_all
  have hZeroCondition : (0 : ℝ) ≤ R := by simp
  have hLogKBound := Real.log_nonneg hScaleProductBound
  have hLogCastQNonneg := Real.log_nonneg hQR
  unfold NumberFieldLocalShuktaData.nodeEvaluationDegreeMajorant
  rw [Finset.sum_congr rfl (fun v _ ↦ hDz v), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hAggregateEquality, hH]
  have hK1 : (1 : ℝ) ≤ (k : ℝ) * R + 1 := by nlinarith
  have hDyadicGrowthLower : (2 : ℝ) ≤ 2 * (k : ℝ) * ((k : ℝ) * R + 1) := by nlinarith
  have hLogLowerBound := Real.log_le_log (by norm_num) hDyadicGrowthLower
  have hLogArgumentGeOne := le_trans (Real.log_nonneg (by norm_num)) hLogLowerBound
  have hLogQAddKBound : Real.log ((Q + k : ℕ) : ℝ) ≤ Real.log 2 + Real.log Q + Real.log k := by
    rw [← Real.log_mul (by norm_num) (by linarith), ← Real.log_mul (by positivity) (by linarith)]
    apply Real.log_le_log (by positivity)
    push_cast
    nlinarith
  have hWeightedIntegrandEstimate : ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ) ≤
      ((k : ℝ) * R + 1) ^ 2 * (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k) := by
    bound
  have hExponentLeCap : (k : ℝ) * w.numberFieldFiltrationDegree z ≤ k * (l * B') := by nlinarith
  have hKLBNonneg : 0 ≤ (k : ℝ) * (l * B') := by positivity
  have hK2 : 0 ≤ w.fieldConstant * ((k : ℝ) * R + 1) ^ 2 := by positivity
  calc w.fieldConstant * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * w.numberFieldFiltrationDegree z + ((k : ℝ) * R + 1) ^ 2 *
        Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ))
      ≤ w.fieldConstant * ((k : ℝ) * R + 1) ^ 2 * (2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
        (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k))) :=
        mul_le_mul_of_nonneg_left (by
    nlinarith) hK2
    _ = _ := by ring

end GaloisShearNodes
end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
noncomputable section
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis

namespace GaloisModulusBounds

theorem mul_two_rpow_quarter_le {S x : ℝ} (hS : 100 ≤ S) (hx : 1 ≤ x) (hXPowTenLeS : x ^ 10 ≤ S) :
    x * (2 * S ^ (1 / 4 : ℝ)) ≤ S := by
  set t := S ^ (1 / 4 : ℝ) with ht
  have hPositiveOrNonneg : 0 ≤ t := by positivity
  have h4 : t ^ 4 = S := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hPowFourLe : x ^ 4 ≤ t ^ 4 := by
    rw [h4]
    exact le_trans (pow_le_pow_right₀ hx (by norm_num)) hXPowTenLeS
  nlinarith [mul_le_mul_of_nonneg_left ((pow_le_pow_iff_left₀ (by linarith) hPositiveOrNonneg (by norm_num)).1 hPowFourLe) hPositiveOrNonneg]

theorem mul_div_base_le_inv_pow_twenty {S P b d x : ℝ} (hS : 1 ≤ S) (hP : 0 < P) (hb : 8 * P * S ^ 21 ≤ b) (hDenominatorCondition : 0 ≤ d)
    (hd : d ≤ S) (hx0 : 0 ≤ x) (hx : x ≤ 8 * P) : d * x / b ≤ S⁻¹ ^ 20 := by
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hb), inv_pow]
  have h1 : (S ^ 20)⁻¹ * (8 * P * S ^ 21) = 8 * P * S := by
    field_simp
  have h2 : (S ^ 20)⁻¹ * (8 * P * S ^ 21) ≤ (S ^ 20)⁻¹ * b :=
    by bound
  nlinarith

end GaloisModulusBounds

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
namespace ShuktaAnalysis.Field
open Shukta Shukta.DigitFiltrations Shukta.DigitFiltrations.DigitProbabilityLemmas

namespace EquivariantDisjointSupport

/-- Moves a finitely supported variable by group elements into pairwise disjoint supports disjoint from a given finite set. -/
theorem exists_disjoint_action_supports {D Γ : Type} [DecidableEq D] {V : DigitSampleSpace → Γ} (hV : Loc V) (J : Finset RichIndex)
    (s : Finset D) : ∃ (h : D → DigitRenamingGroup) (I : D → Finset RichIndex), (∀ j ∈ s, DependsOn (renameDigits (h j) V) (I j : Set RichIndex)) ∧
      (∀ j ∈ s, Disjoint J (I j)) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨h, I, h1, h2, h3⟩ := ih
    obtain ⟨g, I', hd, hg⟩ := exists_rename_to_disjoint_support hV (J ∪ s.biUnion I)
    have shift_scale_tendsto_atTop := (Finset.disjoint_union_left.1 hd).1
    have hs := (Finset.disjoint_biUnion_left _ _ _).1 (Finset.disjoint_union_left.1 hd).2
    refine ⟨Function.update h a g, Function.update I a I', ?_, ?_, ?_⟩
    · grind
    · grind
    grind

theorem jointly_indep_group_action {σ} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, DigitSampleSpace → Γ α} (h : IsIndependentDigitFamily Z) (g : DigitRenamingGroup) :
    IsIndependentDigitFamily fun α ↦ renameDigits g (Z α) := by
  refine ⟨fun α ↦ (h.1 α).renameDigits g, fun c ↦ ?_⟩
  have hl : Loc fun ω ↦ ∀ α, Z α ω = c α := (Loc.indexedSubspaceProduct h.1).comp (fun z ↦ ∀ α, z α = c α)
  rw [show (fun ω ↦ ∀ α, renameDigits g (Z α) ω = c α) = renameDigits g (fun ω ↦ ∀ α, Z α ω = c α) from rfl, digit_event_prob_rename g hl,
    h.2 c]
  refine Finset.prod_congr rfl fun α _ ↦ ?_
  have hl' : Loc fun ω ↦ Z α ω = c α := (h.1 α).comp (fun z ↦ z = c α)
  rw [show (fun ω ↦ renameDigits g (Z α) ω = c α) = renameDigits g (fun ω ↦ Z α ω = c α) from rfl, digit_event_prob_rename g hl']

end EquivariantDisjointSupport

theorem indep_pi_of_jointly_indep_pairs {σ} [Fintype σ] {Γ Δ : σ → Type} {A : ∀ α, DigitSampleSpace → Γ α} {B : ∀ α, DigitSampleSpace → Δ α}
    (h : IsIndependentDigitFamily fun α ↦ commonRefinement (A α) (B α)) (h' : ∀ α, Indep (A α) (B α)) :
    Indep (fun ω α ↦ A α ω) (fun ω α ↦ B α ω) := by
  classical
  haveI := fun α ↦ (h.1 α).finite_range_of_finite_dependence.fintype
  let T : ∀ α, DigitSampleSpace → Set.range (commonRefinement (A α) (B α)) := by aesop
  have hT : IsIndependentDigitFamily T := by
    refine ⟨fun α ↦ (h.1 α).local_of_determined_by fun ω ω' e ↦ Subtype.ext e, fun c ↦ ?_⟩
    rw [(fin_prob_congr fun ω ↦ forall_congr' fun α ↦ ⟨fun e ↦ congrArg Subtype.val e, fun e ↦ Subtype.ext e⟩), h.2 fun α ↦ (c α).1]
    grind
  exact indep_pi_of_jointly_indep_factors hT (A := A) (B := B) (fun α ω ω' e ↦ congrArg Prod.fst (congrArg Subtype.val e))
    (fun α ω ω' e ↦ congrArg Prod.snd (congrArg Subtype.val e)) h'

/-- Finds group-action elements matching a uniform coordinate family while producing jointly independent shifted copies of a local variable. -/
theorem exists_disjoint_equivariant_copies {D Γ Δ Θ : Type} [Fintype D] [DecidableEq D] [Fintype Γ] {L : D → DigitSampleSpace → Γ}
    (hL : IsLocallyUniform fun ω j ↦ L j ω) {Z : DigitSampleSpace → Θ} (hi : Indep (fun ω j ↦ L j ω) Z) {ℓ : DigitSampleSpace → Γ} (hℓ : IsLocallyUniform ℓ)
    {W : DigitSampleSpace → Δ} (hW : Loc W) :
    ∃ g : D → DigitRenamingGroup, (∀ j, renameDigits (g j) ℓ = L j) ∧ IsIndependentDigitFamily (fun j ↦ commonRefinement (L j) (renameDigits (g j) W)) ∧
      Indep (fun ω j ↦ (L j ω, renameDigits (g j) W ω)) Z := by
  have dependsOn_pi_biUnion [Fintype D] {Γ : D → Type} {Y : ∀ j, DigitSampleSpace → Γ j} {I : D → Finset RichIndex} (h : ∀ j, DependsOn (Y j) (I j : Set RichIndex)) : DependsOn (fun ω j ↦ Y j ω) ((Finset.univ.biUnion I : Finset RichIndex) : Set RichIndex) := by
    intro x y hxy
    aesop
  obtain ⟨suppZ, hIdealNeBot⟩ := hi.2.1
  obtain ⟨h, I, h1, h2, h3⟩ := EquivariantDisjointSupport.exists_disjoint_action_supports (hℓ.1.commonRefinement hW) suppZ (Finset.univ : Finset D)
  let C : D → DigitSampleSpace → Γ × Δ := fun j ↦ renameDigits (h j) (commonRefinement ℓ W)
  have hCoordDependsOn := fun j ↦ h1 j (Finset.mem_univ _)
  have hAuxiliaryComparison := fun i j hij ↦
    h3 i (Finset.mem_univ _) j (Finset.mem_univ _) hij
  have hdis : Disjoint (Finset.univ.biUnion I) suppZ :=
    (Finset.disjoint_biUnion_left _ _ _).2 fun j _ ↦ (h2 j (Finset.mem_univ _)).symm
  have hInputDependsOnCombinedSupport := fun j ↦
    depends_on_of_determined_by (hCoordDependsOn j) fun ω ω' e ↦ congrArg Prod.fst e
  have hTransportedInputIndependent := indep_of_disjoint_coordinate_support (dependsOn_pi_biUnion hInputDependsOnCombinedSupport) hIdealNeBot hdis
  obtain ⟨k, hCastLower, hCastUpper⟩ := exists_rename_pair_of_same_law (hTransportedInputIndependent.1.commonRefinement hTransportedInputIndependent.2.1) (hi.1.commonRefinement hi.2.1)
    (same_law_pair_of_indep hTransportedInputIndependent hi (same_law_of_locally_uniform (locally_uniform_pi_iff.2 ⟨fun j ↦ hℓ.renameDigits (h j), independent_family_of_disjoint_support hInputDependsOnCombinedSupport hAuxiliaryComparison⟩) hL) fun _ ↦ rfl)
  have c1 : ∀ j, renameDigits (k * h j) ℓ = L j := by
    intro j
    funext ω
    exact congrFun (congrFun hCastLower ω) j
  have c2 : ∀ j, commonRefinement (L j) (renameDigits (k * h j) W) = renameDigits k (C j) := by
    intro j
    rw [← c1 j, rename_digits_mul, rename_digits_mul]
    rfl
  refine ⟨fun j ↦ k * h j, c1, ?_, ?_⟩
  · rw [show (fun j ↦ commonRefinement (L j) (renameDigits (k * h j) W)) = fun j ↦ renameDigits k (C j) from funext c2]
    exact EquivariantDisjointSupport.jointly_indep_group_action (independent_family_of_disjoint_support hCoordDependsOn hAuxiliaryComparison) k
  · have e : (fun ω j ↦ (L j ω, renameDigits (k * h j) W ω)) = renameDigits k (fun ω j ↦ C j ω) := by
      funext ω j
      exact congrFun (c2 j) ω
    have hCopiedFamilyIndepZ := indep_of_disjoint_coordinate_support (dependsOn_pi_biUnion hCoordDependsOn) hIdealNeBot hdis
    have := hCopiedFamilyIndepZ.renameDigits k
    aesop

open scoped BigOperators
open Shukta DigitFiltrations

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace CoordSqrtSplitAux

theorem hom_liftModularBasisVector_eq_sum {m q} b (ρ : O →+* ZMod m) (x : modularBasisCoordinates D q) :
    ρ (liftModularBasisVector b x) = ∑ j, ρ (b j) * (((x j).val : ℤ) : ZMod m) := by
  unfold liftModularBasisVector
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, zsmul_eq_mul, mul_comm]

theorem basis_repr_lift_modular_vector {q} (b : Module.Basis D ℤ O) (x : modularBasisCoordinates D q) (j : D) :
    b.repr (liftModularBasisVector b x) j = ((x j).val : ℤ) := by
  unfold liftModularBasisVector
  rw [Module.Basis.repr_sum_self]

theorem shear_shift_coord_eq {q q'} (b : Module.Basis D ℤ O) (x : modularBasisCoordinates D q) (y : modularBasisCoordinates D q') (v : ℕ) j :
    translateModularCoords b x (-(v : ℤ) • liftModularBasisVector b y) j = x j + ((-(v : ℤ) * ((y j).val : ℤ) : ℤ) : ZMod q) := by
  show x j + ((b.repr (-(v : ℤ) • liftModularBasisVector b y) j : ℤ) : ZMod q) = _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, basis_repr_lift_modular_vector]

theorem uniformEventProb_action_eq {Γ} g {Z : DigitSampleSpace → Γ} (integerNodeProjectiveConv : Loc Z) (P : Γ → Prop) :
    uniformEventProb (fun ω ↦ P (renameDigits g Z ω)) = uniformEventProb (fun ω ↦ P (Z ω)) :=
  digit_event_prob_rename g (integerNodeProjectiveConv.comp P)

theorem sum_hom_basis_mul_repr_one {m} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) :
    ∑ j, ρ (b j) * ((b.repr (1 : O) j : ℤ) : ZMod m) = 1 := by
  have h := congrArg ρ (b.sum_repr (1 : O))
  rw [map_sum, map_one ρ] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, zsmul_eq_mul, mul_comm]

def prodArrowToSumArrowEquiv {m} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) : (D → ZMod m × ZMod m) →+ ZMod m × ZMod m where
  toFun x := (∑ j, ρ (b j) * (x j).1, ∑ j, ρ (b j) * (x j).2)
  map_zero' := by simp
  map_add' x y := by
    simp [Pi.add_apply, Prod.fst_add, Prod.snd_add, mul_add, Finset.sum_add_distrib]

theorem surjective_basis_pair_sum_hom {m} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) :
    Function.Surjective (prodArrowToSumArrowEquiv b ρ) := by
  intro a
  refine ⟨fun j ↦ (a.1 * ((b.repr (1 : O) j : ℤ) : ZMod m), a.2 * ((b.repr (1 : O) j : ℤ) : ZMod m)), ?_⟩
  have key : ∀ t : ZMod m, ∑ j, ρ (b j) * (t * ((b.repr (1 : O) j : ℤ) : ZMod m)) = t := by
    intro t
    rw [show ∑ j, ρ (b j) * (t * ((b.repr (1 : O) j : ℤ) : ZMod m)) =
        t * ∑ j, ρ (b j) * ((b.repr (1 : O) j : ℤ) : ZMod m) by
      rw [Finset.mul_sum]
      grind, sum_hom_basis_mul_repr_one, mul_one]
  aesop

end CoordSqrtSplitAux

open CoordSqrtSplitAux

/-- Splits a uniform modular coordinate vector modulo q into sqrt(q)*b and q/sqrt(q) components with coupled mod-m reductions. -/
theorem exists_coord_sqrt_split_coupling (b : Module.Basis D ℤ O) [Nonempty D] {q valuationTableBits k q₀ q' : ℕ} [NeZero q] [NeZero q₀]
    [NeZero q'] (hb : 2 ≤ valuationTableBits) (hbq : valuationTableBits ^ 4 ≤ q) (hq₀ : q₀ = Nat.sqrt q * valuationTableBits) (hq' : q' = q / Nat.sqrt q)
    {L : DigitSampleSpace → modularBasisCoordinates D q} (hL : IsLocallyUniform L) :
    ∃ (X : DigitSampleSpace → modularBasisCoordinates D q₀) (Y : DigitSampleSpace → modularBasisCoordinates D q'), IsLocallyUniform (commonRefinement X Y) ∧
      ∀ (m : ℕ) [NeZero m], m ≤ valuationTableBits → ∀ ρ : O →+* ZMod m, ∃ E E₀ : DigitSampleSpace → ZMod m,
        IsLocallyUniform (commonRefinement E E₀) ∧ Indep E₀ (commonRefinement L E) ∧
        uniformEventProb (fun ω ↦ E ω ≠ ρ (liftModularBasisVector b (L ω))) ≤ Fintype.card D * (m : ℝ) / q ∧
        uniformEventProb (fun ω ↦ E₀ ω ≠ ρ (liftModularBasisVector b (Y ω))) ≤ 3 * Fintype.card D * (m : ℝ) / valuationTableBits ∧
        ∀ v : ℕ, v ≤ k → uniformEventProb (fun ω ↦ E ω - ((Nat.sqrt q + v : ℕ) : ZMod m) * E₀ ω ≠
          ρ (liftModularBasisVector b (translateModularCoords b (X ω) (-(v : ℤ) • liftModularBasisVector b (Y ω))))) ≤
            Fintype.card D * (6 * (m : ℝ) + 2 * k) / valuationTableBits := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty D›
  have hFirstShearedInputUniform := (locally_uniform_pi_iff (E := fun j ω ↦ L ω j)).1 hL
  obtain ⟨ℓ, hLogParameterSpec⟩ : ∃ ℓ : DigitSampleSpace → ZMod q, ℓ = fun ω ↦ L ω j₀ := by simp
  have hℓ := hLogParameterSpec ▸ hFirstShearedInputUniform.1 j₀
  obtain ⟨X₁, Y₁, hUnifX1Y1, hE⟩ := exists_sqrt_modulus_splitting (k := k) hb hbq hq₀ hq' hℓ
  have hPointwiseCompatibility := fun i : Fin valuationTableBits ↦ hE (i.val + 1) i.isLt
  choose E E₀ hRestrictedFamilyUniform using hPointwiseCompatibility
  have hX₁ := (locally_uniform_pair_iff.1 hUnifX1Y1).1.1
  have hLocY1 := (locally_uniform_pair_iff.1 hUnifX1Y1).2.1.1
  have hLocE := fun i ↦ (locally_uniform_pair_iff.1 (hRestrictedFamilyUniform i).1).1.1
  have hLocE0 := fun i ↦ (locally_uniform_pair_iff.1 (hRestrictedFamilyUniform i).1).2.1.1
  have hJointSideVariableLocal :=
    hX₁.commonRefinement (hLocY1.commonRefinement (Loc.indexedSubspaceProduct fun i ↦ (hRestrictedFamilyUniform i).1.1))
  obtain ⟨g, hActionMatchesL, hJointlyIndepLAndW, -⟩ := exists_disjoint_equivariant_copies (L := fun j ω ↦ L ω j) hL (Z := fun _ : DigitSampleSpace ↦ ())
    (DigitProbability.indep_const_of_local hL.1) hℓ hJointSideVariableLocal
  have hJointlyIndepShifted :=
    jointly_indep_comp hJointlyIndepLAndW (fun _ ↦ Prod.snd)
  refine ⟨fun ω j ↦ renameDigits (g j) X₁ ω, fun ω j ↦ renameDigits (g j) Y₁ ω, ?_, ?_⟩
  · let e : (D → ZMod q₀ × ZMod q') ≃ (D → ZMod q₀) × (D → ZMod q') :=
      { toFun := fun f ↦ (fun j ↦ (f j).1, fun j ↦ (f j).2)
        invFun := fun p j ↦ (p.1 j, p.2 j)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact DigitProbabilityLemmas.locally_uniform_comp_equiv (locally_uniform_pi_iff.2 ⟨fun j ↦ hUnifX1Y1.renameDigits (g j), jointly_indep_comp hJointlyIndepShifted (fun _ w ↦ (w.1, w.2.1))⟩) e
  intro m _ hm ρ
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by have := NeZero.pos m
                                                 omega⟩
  obtain ⟨hU, hI, h1, h2, h3⟩ := hRestrictedFamilyUniform ⟨i, hm⟩
  have hPairLineF :=
    jointly_indep_comp hJointlyIndepShifted (fun _ w ↦ w.2.2 ⟨i, hm⟩)
  refine ⟨fun ω ↦ ∑ j, ρ (b j) * renameDigits (g j) (E ⟨i, hm⟩) ω,
    fun ω ↦ ∑ j, ρ (b j) * renameDigits (g j) (E₀ ⟨i, hm⟩) ω, ?_, ?_, ?_, ?_, ?_⟩
  · have hP :=
      locally_uniform_pi_iff.2 ⟨fun j ↦ hU.renameDigits (g j), hPairLineF⟩
    exact hP.comp (equal_fiber_sizes_of_surjective_add_hom (prodArrowToSumArrowEquiv b ρ) (surjective_basis_pair_sum_hom b ρ))
  · have hAB :=
      jointly_indep_comp hJointlyIndepLAndW (fun _ p ↦ ((p.2.2.2 ⟨i, hm⟩).2, (p.1, (p.2.2.2 ⟨i, hm⟩).1)))
    refine (indep_pi_of_jointly_indep_pairs hAB (by
      intro j
      have hj : Indep (renameDigits (g j) (E₀ ⟨i, hm⟩)) (commonRefinement (renameDigits (g j) ℓ) (renameDigits (g j) (E ⟨i, hm⟩))) := by
        refine (hI.renameDigits (g j)).mono (DigitProbabilityLemmas.determined_by_refl _) ?_
        intro ω ω' h
        have h' : ((((ℓ ((g j).1.symm ω)).val : ℕ) : ℤ), E ⟨i, hm⟩ ((g j).1.symm ω)) =
            ((((ℓ ((g j).1.symm ω')).val : ℕ) : ℤ), E ⟨i, hm⟩ ((g j).1.symm ω')) := h
        have e1 := congrArg Prod.fst h'
        have e2 := congrArg Prod.snd h'
        simp only at e1 e2
        show (ℓ ((g j).1.symm ω), E ⟨i, hm⟩ ((g j).1.symm ω)) = (ℓ ((g j).1.symm ω'), E ⟨i, hm⟩ ((g j).1.symm ω'))
        rw [ZMod.val_injective _ (by exact_mod_cast e1 : (ℓ ((g j).1.symm ω)).val = (ℓ ((g j).1.symm ω')).val), e2]
      rwa [hActionMatchesL j] at hj)).mono ?_ ?_
    · intro ω ω' h
      exact congrArg (fun t ↦ ∑ j, ρ (b j) * t j) h
    · intro ω ω' h
      exact Prod.ext (funext fun j ↦ congrArg Prod.fst (congrFun h j))
        (congrArg (fun t ↦ ∑ j, ρ (b j) * (t j).2) h)
  · calc uniformEventProb (fun ω ↦ ∑ j, ρ (b j) * renameDigits (g j) (E ⟨i, hm⟩) ω ≠ ρ (liftModularBasisVector b (L ω)))
        ≤ uniformEventProb (fun ω ↦ ∃ j ∈ Finset.univ, renameDigits (g j) (E ⟨i, hm⟩) ω ≠
            (((renameDigits (g j) ℓ ω).val : ℤ) : ZMod (i + 1))) := by
          refine DigitProbability.uniform_event_prob_mono fun ω h ↦ ?_
          by_contra hc
          push_neg at hc
          apply h
          rw [hom_liftModularBasisVector_eq_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hc j (Finset.mem_univ j), congrFun (hActionMatchesL j) ω]
      _ ≤ ∑ j, uniformEventProb (fun ω ↦ renameDigits (g j) (E ⟨i, hm⟩) ω ≠ (((renameDigits (g j) ℓ ω).val : ℤ) : ZMod (i + 1))) :=
          uniformEventProb_exists_le_sum _ _
      _ = ∑ _j : D, uniformEventProb (fun ω ↦ E ⟨i, hm⟩ ω ≠ reduceIntVariable (i + 1) (DigitFiltrations.liftModularBasisVector ℓ) ω) :=
          Finset.sum_congr rfl fun j _ ↦ uniformEventProb_action_eq (g j) ((hLocE ⟨i, hm⟩).commonRefinement hℓ.1)
            (fun p ↦ p.1 ≠ (((p.2.val : ℤ)) : ZMod (i + 1)))
      _ ≤ ∑ _j : D, ((i + 1 : ℕ) : ℝ) / q := by bound
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                  ring
  · calc uniformEventProb (fun ω ↦ ∑ j, ρ (b j) * renameDigits (g j) (E₀ ⟨i, hm⟩) ω ≠ ρ (liftModularBasisVector b (fun j ↦ renameDigits (g j) Y₁ ω)))
        ≤ uniformEventProb (fun ω ↦ ∃ j ∈ Finset.univ, renameDigits (g j) (E₀ ⟨i, hm⟩) ω ≠
            (((renameDigits (g j) Y₁ ω).val : ℤ) : ZMod (i + 1))) := by
          refine DigitProbability.uniform_event_prob_mono fun ω h ↦ ?_
          by_contra hc
          push_neg at hc
          apply h
          rw [hom_liftModularBasisVector_eq_sum]
          simp_all
      _ ≤ ∑ j, uniformEventProb (fun ω ↦ renameDigits (g j) (E₀ ⟨i, hm⟩) ω ≠ (((renameDigits (g j) Y₁ ω).val : ℤ) : ZMod (i + 1))) :=
          uniformEventProb_exists_le_sum _ _
      _ = ∑ _j : D, uniformEventProb (fun ω ↦ E₀ ⟨i, hm⟩ ω ≠ reduceIntVariable (i + 1) (DigitFiltrations.liftModularBasisVector Y₁) ω) :=
          Finset.sum_congr rfl fun j _ ↦ uniformEventProb_action_eq (g j) ((hLocE0 ⟨i, hm⟩).commonRefinement hLocY1)
            (fun p ↦ p.1 ≠ (((p.2.val : ℤ)) : ZMod (i + 1)))
      _ ≤ ∑ _j : D, 3 * ((i + 1 : ℕ) : ℝ) / valuationTableBits := by bound
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                  ring
  · intro v statusFlagWeight
    calc uniformEventProb (fun ω ↦ ∑ j, ρ (b j) * renameDigits (g j) (E ⟨i, hm⟩) ω -
          ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * ∑ j, ρ (b j) * renameDigits (g j) (E₀ ⟨i, hm⟩) ω ≠
          ρ (liftModularBasisVector b (translateModularCoords b (fun j ↦ renameDigits (g j) X₁ ω) (-(v : ℤ) • liftModularBasisVector b (fun j ↦ renameDigits (g j) Y₁ ω)))))
        ≤ uniformEventProb (fun ω ↦ ∃ j ∈ Finset.univ, renameDigits (g j) (E ⟨i, hm⟩) ω -
            ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * renameDigits (g j) (E₀ ⟨i, hm⟩) ω ≠
            ((((renameDigits (g j) X₁ ω + ((-(v : ℤ) * ((renameDigits (g j) Y₁ ω).val : ℤ) : ℤ) : ZMod q₀)).val : ℤ)) :
              ZMod (i + 1))) := by
          refine DigitProbability.uniform_event_prob_mono fun ω h ↦ ?_
          by_contra hc
          apply h
          rw [hom_liftModularBasisVector_eq_sum]
          simp only [shear_shift_coord_eq]
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          grind
      _ ≤ ∑ j, uniformEventProb (fun ω ↦ renameDigits (g j) (E ⟨i, hm⟩) ω -
            ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * renameDigits (g j) (E₀ ⟨i, hm⟩) ω ≠
            ((((renameDigits (g j) X₁ ω + ((-(v : ℤ) * ((renameDigits (g j) Y₁ ω).val : ℤ) : ℤ) : ZMod q₀)).val : ℤ)) :
              ZMod (i + 1))) :=
          uniformEventProb_exists_le_sum _ _
      _ = ∑ _j : D, uniformEventProb (fun ω ↦ E ⟨i, hm⟩ ω - ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * E₀ ⟨i, hm⟩ ω ≠
            reduceIntVariable (i + 1) (DigitFiltrations.liftModularBasisVector (shiftBy X₁ fun ω' ↦ -(v : ℤ) * DigitFiltrations.liftModularBasisVector Y₁ ω')) ω) :=
          Finset.sum_congr rfl fun j _ ↦ uniformEventProb_action_eq (g j) ((hLocE ⟨i, hm⟩).commonRefinement ((hLocE0 ⟨i, hm⟩).commonRefinement (hX₁.commonRefinement hLocY1)))
            (fun p ↦ p.1 - ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * p.2.1 ≠
              ((((p.2.2.1 + ((-(v : ℤ) * ((p.2.2.2.val : ℤ)) : ℤ) : ZMod q₀)).val : ℤ)) : ZMod (i + 1)))
      _ ≤ ∑ _j : D, (6 * ((i + 1 : ℕ) : ℝ) + 2 * k) / valuationTableBits := by bound
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                  ring

end ShuktaAnalysis.Field
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
namespace ShiftedLatticeFiltration
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem valuation_table_entry_mono (w : ShuktaAnalyticData L) {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.HasValuationTableEntry ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.HasValuationTableEntry ω S n a β q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, hNonnegOrNonzero, hsum, hP⟩ := h X hX
  exact ⟨y, f, { hy with ht := hy.ht.trans hB }, hNonnegOrNonzero, hsum.trans he, hP⟩

end ShiftedLatticeFiltration
end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone ShuktaAnalysis.Field

section HasApproximateDigitReductions
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem ShuktaAnalyticData.HasValuationTableEntry.split_at_threshold {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : ℝ}
    (h : w.HasValuationTableEntry ω S n a β q B e) (hab : ∀ P ∈ ω.S, a P = b P) : w.HasValuationTableEntry ω S n b β q B e := by
  intro X hX
  obtain ⟨y, f, hy, hNonnegOrNonzero, hfe, hf⟩ := h X hX
  refine ⟨y, f, hy, hNonnegOrNonzero, hfe, fun P hP E hE ↦ ?_⟩
  simp_all

theorem ShuktaAnalyticData.HasValuationTableEntry.mono {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.HasValuationTableEntry ω S n a β q B e)
    (hB : B ≤ B') (he : e ≤ e') : w.HasValuationTableEntry ω S n a β q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, hNonnegOrNonzero, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, hNonnegOrNonzero, hfe.trans he, hf⟩

theorem ShuktaAnalyticData.HasValuationTableEntry.smul_profile_entry {w : ShuktaAnalyticData L} {ω : PrimeWeightDistribution} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {B e : ℝ} (h : w.HasValuationTableEntry ω S n a β q B e) (hq : q = q') : w.HasValuationTableEntry ω S n a β q' B e := by
  simp_all

end HasApproximateDigitReductions

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis.GaloisProjectiveConv

theorem quad_log_height_overhead_le {c r ρ H t} (hc : 0 ≤ c) (hr0 : 0 ≤ r) (hr : r ≤ ρ) (hThreeLeRho : 3 ≤ ρ) (hH : 1 ≤ H)
    (hPositiveOrNonneg : 0 ≤ t) (ht : t ≤ Real.log H) :
    c * r ^ 2 * (Real.log (2 * H * (r + 1)) + t) ≤ 4 * c * ρ ^ 2 * Real.log (2 * H * ρ) := by
  have hOneLeTwoHRho : (1 : ℝ) ≤ 2 * H * ρ := by nlinarith
  have hZeroTermFiniteOrScalePos := Real.log_nonneg hOneLeTwoHRho
  have hLogLowerBound : Real.log 2 ≤ Real.log (2 * H * ρ) := Real.log_le_log (by norm_num) (by nlinarith)
  have hLogHeightMajorant : Real.log (2 * H * (r + 1)) ≤ 2 * Real.log (2 * H * ρ) := by
    have hA : Real.log (2 * H * (r + 1)) ≤ Real.log (2 * (2 * H * ρ)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt (by linarith : (0 : ℝ) < 2 * H * ρ))] at hA
    linarith
  have hLogHBound : Real.log H ≤ Real.log (2 * H * ρ) := Real.log_le_log (by linarith) (by nlinarith)
  have hsum : Real.log (2 * H * (r + 1)) + t ≤ 3 * Real.log (2 * H * ρ) := by linarith
  have hZeroOrNonnegativeSum : 0 ≤ Real.log (2 * H * (r + 1)) + t := by
    bound
  calc c * r ^ 2 * (Real.log (2 * H * (r + 1)) + t) ≤ c * ρ ^ 2 * (3 * Real.log (2 * H * ρ)) := by gcongr
    _ ≤ 4 * c * ρ ^ 2 * Real.log (2 * H * ρ) := by
        nlinarith only [hc, hZeroTermFiniteOrScalePos, mul_nonneg hc (sq_nonneg ρ)]

theorem split_decay_le_half_of_card_ge {S c d r b H} (hS : 100 ≤ S) (hc : c ≤ S) (hDenominatorCondition : 0 ≤ d) (hd : d ≤ S) (hr0 : 0 ≤ r)
    (hr1 : r = 0 ∨ 1 ≤ r) (hr : r ≤ S) (hb : b ≤ S) (hH : 1 ≤ H) (hLogHBound : Real.log H ≤ S) :
    d * (2 * r * (b + c * r ^ 2 * Real.log (2 * H * r))) ≤ 2 * S ^ 2 * (S + 3 * S ^ 4) := by
  have hS0 : 0 < S := by linarith
  have hOriginOrSign : 0 < H := by linarith
  have log_node_abs_le_sq : Real.log (2 * H * r) ≤ 3 * S := by
    rcases eq_or_lt_of_le hr0 with h0 | h0
    · aesop
    · have h2 : Real.log (2 * H * r) = Real.log 2 + Real.log H + Real.log r := by
        rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) hOriginOrSign.ne']
      have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9
                                     linarith
      have h4 := Real.log_le_sub_one_of_pos h0
      linarith
  have hLogArgumentGeOne : 0 ≤ Real.log (2 * H * r) := by
    rcases hr1 with h0 | h1
    · simp_all
    bound
  calc d * (2 * r * (b + c * r ^ 2 * Real.log (2 * H * r))) ≤ d * (2 * S * (S + 3 * S ^ 3 * S)) :=
        mul_le_mul_of_nonneg_left (by
    calc 2 * r * (b + c * r ^ 2 * Real.log (2 * H * r)) ≤ 2 * r * (S + 3 * S ^ 3 * S) :=
          mul_le_mul_of_nonneg_left (by
    have h1 := pow_le_pow_left₀ hr0 hr 2
    have h2 := mul_le_mul h1 log_node_abs_le_sq hLogArgumentGeOne (sq_nonneg _)
    have h3 :=
      mul_le_mul hc h2 (mul_nonneg (sq_nonneg _) hLogArgumentGeOne) hS0.le
    linarith) (by positivity)
      _ ≤ 2 * S * (S + 3 * S ^ 3 * S) := by gcongr) hDenominatorCondition
    _ ≤ S * (2 * S * (S + 3 * S ^ 3 * S)) := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = 2 * S ^ 2 * (S + 3 * S ^ 4) := by ring

theorem exceptional_prime_ratio_le_delta {S δ r X Λ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hr0 : 0 ≤ r) (hr : r ≤ S)
    (hX : X ≤ 2 * S ^ 2 * (S + 3 * S ^ 4)) (hΛ : S ^ 20 ≤ Λ) : 16 * r * X / δ ^ 2 / (1 * Λ) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have total_error_nonneg := lt_of_lt_of_le (by positivity) hδ
  have hPenaltyNonneg := lt_of_lt_of_le (by positivity) hΛ
  rw [one_mul, div_div, div_le_iff₀ (by positivity)]
  have hScalePowTenBound : (10 : ℝ) ^ 20 ≤ S ^ 10 := by
    calc (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
      _ ≤ S ^ 10 := by bound
  have hScaledThirdCondition : 1 ≤ S ^ 3 * δ ^ 3 := by
    calc (1 : ℝ) = 1 ^ 3 := by norm_num
      _ ≤ (S * δ) ^ 3 := pow_le_pow_left₀ (by norm_num) (by rw [div_le_iff₀ hS0] at hδ
                                                            linarith) 3
      _ = S ^ 3 * δ ^ 3 := by ring
  have hB0 : 0 ≤ 2 * S ^ 2 * (S + 3 * S ^ 4) := by positivity
  have hrX : 16 * r * X ≤ 16 * S * (2 * S ^ 2 * (S + 3 * S ^ 4)) := by
    nlinarith
  have hUniformBudgetWitness : 16 * S * (2 * S ^ 2 * (S + 3 * S ^ 4)) ≤ S ^ 17 := by
    have hScalePowLeHigherPow : S ^ 4 ≤ S ^ 7 := by bound
    have hTerminalRelation : 128 * S ^ 7 ≤ S ^ 10 * S ^ 7 := by bound
    linarith
  have hfin : S ^ 17 ≤ δ * (δ ^ 2 * Λ) := by
    calc S ^ 17 = S ^ 20 / S ^ 3 := by field_simp
      _ ≤ Λ * δ ^ 3 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      _ = δ * (δ ^ 2 * Λ) := by ring
  linarith

end ShuktaAnalysis.Field.GaloisShuktaAnalysis.GaloisProjectiveConv
end
end
end
