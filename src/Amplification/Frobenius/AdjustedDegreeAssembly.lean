module

public import NumberFieldTransfer.Nodes.DivisorInterpolation
public import NumberFieldTransfer.Nodes.DivisorReduction
public import Amplification.Galois.ShearPaths
public import ShuktaDegree.Nodes.GridMidpointEstimates
public import Amplification.Galois.ThetaWitnesses
public import Amplification.Galois.TwistedCarryCoupling
public import Amplification.Windows.QuarticTiles
public import NumberFieldTransfer.Filtrations.LocalShearTransfer
public import NumberFieldTransfer.Scalars.PrimeComponents
public import Amplification.Lifts.ResidueTowerPairings
public import DigitFiltration.Replication.IndependentCones
public import Amplification.Galois.TiledProfileAssembly
public import Amplification.Projective.InsertedNodesPart3
public import NumberFieldTransfer.Nodes.RandomTupleMixing
public import NumberFieldTransfer.Frobenius.RoundedModuli
public import DigitFiltration.Probability.SampleSpaces
public import Amplification.Lifts.ShiftedStepProfiles
public import Filtration.Geometry.CatZeroSpaces
public import DigitFiltration.Equivariance.PrimePowerActions
public import DigitFiltration.Windows.AnalyticSetup
public import Amplification.Lifts.CenteredComparisons
public import Amplification.Frobenius.StageRealizations
public import DigitFiltration.Fourier.ShiftEnergy
public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import NumberFieldTransfer.Sampling.BasisResidueDecoding
public import DigitFiltration.Probability.StabilizerGeometry
public import DigitFiltration.Profiles.FiberFieldExpansion
public import Amplification.Galois.IndicatorLiftBootstrap
public import DigitFiltration.Probability.PartitionComplements
public import DigitFiltration.Probability.FreshBlockSampling
public import Filtration.Valued.OppositePairings
public import Amplification.Frobenius.ResiduePatching

/-! Combines replicated prime couplings into adjusted-degree estimates and derives local residue slope bounds for the normalized interpolation divisor. -/

@[expose] public section

noncomputable section

open scoped NNReal NumberField BigOperators

namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta Shukta.DigitFiltrations MetricCone PolynomialFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- Interpolation persists when the exponent in the scale and modulus bounds increases. -/
private theorem large_interpolation (hH : HasStepDigitPatternLifts L) :
    ∃ b : ℕ, ∀ {c : ℕ}, b ≤ c → ∀ {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral},
    w.HasAccurateFieldWindow c sc g →
    ∀ {I J A B : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {N : ℕ} [NeZero N] {q : I ⊕ J → ℕ} [∀ i, NeZero (q i)]
      (d : SingleShearTransferDatum w sc g c I J A B N q) (F : Finset (𝓞 L)),
      F.card ≤ 2 → Nonempty (ProjectiveNodePackage d F) := by
  obtain ⟨b, h⟩ := exists_divisor_interpolation_data hH
  use b
  intro c hc w sc g hw I J A B _ _ _ _ _ _ _ _ N _ q _ d F hF
  have ht : 1 ≤ sc.T := by linarith [sc.hundred_le_scale]
  have hY : 0 ≤ sc.Y := by linarith [(ResidueTowerConstruction.lower_le_Y_and_seven_le_Y sc).2]
  have hb := one_le_mul_of_one_le_of_one_le ((one_le_pow₀ ht).trans hw.1.2.2.2.1) ht
  obtain ⟨P⟩ := h w sc g (hw.mono w hc) I J A B N q
    { d with
      coord_modulus_bounds := fun i ↦
        ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb hc) (pow_nonneg hY _)).trans
          (d.coord_modulus_bounds i).1, (d.coord_modulus_bounds i).2⟩
      base_modulus_N_bounds :=
        ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hc) (Nat.cast_nonneg _)).trans
          d.base_modulus_N_bounds.1, d.base_modulus_N_bounds.2⟩ } F hF
  exact ⟨{ P with }⟩

private theorem off_nodes {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {c : ℕ}
    {I J A B : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {N : ℕ} [NeZero N] {q : I ⊕ J → ℕ} [∀ i, NeZero (q i)]
    {d : SingleShearTransferDatum w sc g c I J A B N q} {F} (P : ProjectiveNodePackage d F)
    {u : 𝓞 L} (hu : ∀ v, u ≠ (P.cN v : 𝓞 L)) : P.D.IsOffDivisor (algebraMap (𝓞 L) L u, 1) := by
  refine ⟨by simp, fun v hv ↦ hu v ?_⟩
  apply NumberField.RingOfIntegers.ext
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]
  simpa [DivisorFiltrationData.windowLogLinearForm, P.hg, toF, upperUnipotentShearMatrix] using hv


theorem shearTransform (hH : HasStepDigitPatternLifts L) : HasLocalShearPlaceInvariance L := by
  classical
  obtain ⟨c₁, hc₁⟩ := large_interpolation hH
  use max c₁ 1000
  intro w sc g hScaleIntegralRegime σ₀ σ₁ _ _ _ _ FirstLabelType SecondLabelType _ _ _ _ N _ coordinateModuli _ shearProfileData p hpT lo hi hScalePowLeLo hlh hLogHiLeT hScaledWidthPowerLeLo hCharacterizingCondition u u' hu hu'
    hSelfPairingOrHeightFormula hSecondShearLogHouse V₀ V₀' hOpenNeighborhood hSecondShearLiftCondition hShearMismatchProb hSecondShearMismatch x x' hx hx'
  have hT := sc.hundred_le_scale
  have hSummationOrLowerBound : (1 : ℝ) ≤ sc.T := by linarith
  have hBetaPowerComparison := hScaleIntegralRegime.1.2.2.2.1
  have hTPow200LeBeta : sc.T ^ 200 ≤ g.β := le_trans (pow_le_pow_right₀ hSummationOrLowerBound (by omega)) hBetaPowerComparison
  have hOneLeScale := (one_le_pow₀ hSummationOrLowerBound).trans hBetaPowerComparison
  obtain ⟨P⟩ := hc₁ (le_max_left _ _) hScaleIntegralRegime shearProfileData {shearProfileData.τ • u, shearProfileData.τ • u'} Finset.card_le_two
  have hTPow60LeK : sc.T ^ 60 ≤ (P.k : ℝ) := P.hk ▸ Nat.le_ceil _
  have hCastUpper : 2 ≤ P.k := by
    exact_mod_cast (show (2 : ℝ) ≤ P.k by linarith [le_self_pow₀ hSummationOrLowerBound (by norm_num : 60 ≠ 0)])

  have hMismatchOrShiftBound : ∀ v, shearProfileData.τ • u ≠ (P.cN v : 𝓞 L) := fun v h ↦ P.nodes_disjoint_forbidden v (h ▸ by simp)
  have hSecondShearAvoidsNodes : ∀ v, shearProfileData.τ • u' ≠ (P.cN v : 𝓞 L) := fun v h ↦ P.nodes_disjoint_forbidden v (h ▸ by simp)
  have hLogScaleLeTime : sc.T ≤ sc.T ^ 2 := le_self_pow₀ hSummationOrLowerBound (by norm_num)
  let q := ⌈g.β / sc.T ^ 10⌉₊
  have hpos : 0 < g.β / sc.T ^ 10 := by positivity
  have hDependenceBound : 1 ≤ q := Nat.ceil_pos.mpr hpos
  have : NeZero (p.1.P : ℕ) := ⟨p.1.P.prop.ne_zero⟩
  have : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.prop⟩
  have hGaloisFixesIntegralCasts : ∀ n : ℤ, shearProfileData.τ • (n : 𝓞 L) = n := fun n ↦
    map_intCast (MulSemiringAction.toRingHom _ (𝓞 L) shearProfileData.τ) n
  let ul : ZMod (p.1.P : ℕ) → 𝓞 L := fun v ↦ (((v.val : ℕ) : ℤ) : 𝓞 L)
  have hul : Function.Injective fun v ↦ p.1.ι (shearProfileData.τ • ul v) := by
    intro v v' h
    apply (algebraMap (ZMod (p.1.P : ℕ)) (primeFieldAlgClosure p.1.P)).injective
    rw [← ZMod.natCast_zmod_val v, ← ZMod.natCast_zmod_val v', map_natCast, map_natCast]
    simp only [ul, hGaloisFixesIntegralCasts, map_intCast] at h
    simpa using h
  have hShearRepsAvoidNodes : ∀ v v', shearProfileData.τ • ul v ≠ (P.cN v' : 𝓞 L) := fun v v' h ↦ by
    have := Int.cast_injective (α := 𝓞 L) ((hGaloisFixesIntegralCasts _).symm.trans h)
    have := (P.nodes_in_neg_interval v').2
    omega
  have hRepresentativeHouseBound : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62 := fun v ↦ by
    change NumberField.house (algebraMap (𝓞 L) L (((v.val : ℕ) : ℤ) : 𝓞 L)) ≤ _
    rw [map_intCast, NumberField.house_intCast, abs_of_nonneg (Int.natCast_nonneg v.val), Int.cast_natCast]
    exact (le_trans (by exact_mod_cast (ZMod.val_lt v).le) hpT).trans (le_self_pow₀ hSummationOrLowerBound (by norm_num))
  have hOrderControl := integrated_order_le_beta_sq_pow40 P (le_max_right _ _) hScaleIntegralRegime p
    (C := ZMod (p.1.P : ℕ)) (by rwa [ZMod.card]) ul hul hShearRepsAvoidNodes hRepresentativeHouseBound
    (fun v ↦ ShearCongruenceBounds.nat_shear_lift_mismatch_le shearProfileData (le_max_right _ _) hpT (ZMod.val_lt v).le)
    hScalePowLeLo hlh hLogHiLeT hCharacterizingCondition (by rwa [ZMod.card]) 0 q
  rw [show p.1.ι (shearProfileData.τ • ul 0) = p.1.ι (shearProfileData.τ • u) by rw [hu]; simp [ul]] at hOrderControl
  have hR : (shearProfileData.R₀ : ℝ) ≤ 3 * g.β * sc.T ^ 6 := by
    have ha : 0 ≤ shearProfileData.MatchesOrbitActivity := (by linarith : 0 ≤ g.β).trans shearProfileData.beta_le_scale
    unfold SingleShearTransferDatum.R₀
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * shearProfileData.MatchesOrbitActivity * sc.T ^ 4), mul_le_mul_of_nonneg_right shearProfileData.scale_le_beta_mul_sq (by positivity : 0 ≤ sc.T ^ 4), (le_self_pow₀ hSummationOrLowerBound (by norm_num : 6 ≠ 0)).trans (le_mul_of_one_le_left (by positivity) hOneLeScale)]
  have hnum := ShearCongruenceBounds.amplified_error_le_scale_budget hT hTPow200LeBeta hTPow60LeK (Nat.le_ceil _) (Nat.ceil_lt_add_one hpos.le).le (Nat.cast_nonneg _) hR
    ((w.res p).integrated_reduction_order_nonneg _ _ _) hOrderControl
  have h1 := (FiltrationLift.dist_place_map_le (w.toPlaceEmbedding p) _ _).trans (P.approx_at_finite_point u hMismatchOrShiftBound (hSelfPairingOrHeightFormula.trans hLogScaleLeTime) V₀ hOpenNeighborhood hShearMismatchProb x hx)
  have h2 := (FiltrationLift.dist_place_map_le (w.toPlaceEmbedding p) _ _).trans (P.approx_at_finite_point u' hSecondShearAvoidsNodes (hSecondShearLogHouse.trans hLogScaleLeTime) V₀' hSecondShearLiftCondition hSecondShearMismatch x' hx')
  rw [dist_comm] at h1
  refine ((dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add h1 (Real.le_sqrt_of_sq_le (PrimeLocalScalarExtension.local_eval_dist_sq_le_jet_order (w.unitPaddedProduct p) (w.res p) P.D hCastUpper (R₀ := shearProfileData.R₀) (fun v ↦ (P.hR v).le) hDependenceBound (by rw [Pair.residueKernelIdeal, RingHom.mem_ker, map_sub, hu, hu', sub_zero])
    (off_nodes P hMismatchOrShiftBound) (off_nodes P hSecondShearAvoidsNodes)))) h2)).trans ?_
  linarith only [hnum]

/-- Shows that the set of elements satisfying IsNonpositiveOnFixedPoints forms a cone closed under 0, scalar multiplication, and box addition. -/
private theorem isCone_admissible_elements (h : NumberFieldLocalShuktaData L) : IsBoxCone {x : h.W.M.F | IsNonpositiveOnFixedPoints x} where
  zero := by
    have := (h.toExt.replication_bound_smul_box).2.2 0 (kernelPartitionFiltration h.W fun _ : DigitSampleSpace ↦ ()) (partitionFiltration_replication_bound ⟨∅, fun _ _ _ ↦ rfl⟩)
    rwa [zero_smul_cone_point] at this
  smul := (h.toExt.replication_bound_smul_box).2.2
  box x hx y hy := (h.toExt.replication_bound_smul_box).2.1 x y hx hy

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Applying a coordinatewise observation to paired samples gives a bounded, equivariant box sum. -/
private theorem paired_splice (w : ShuktaAnalyticData L) {A B C : σ → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] (f : ∀ i, A i × B i → C i) (s : σ → ℝ≥0) :
    let t := fun E : DigitSampleSpace → (∀ i, A i) × (∀ i, B i) ↦
      spliceConfig w.W (fun i ω ↦ f i ((E ω).1 i, (E ω).2 i)) s
    IsEquivariantReplicationFamily t ∧ ∀ E, IsLocallyUniform E → IsFiniteSupportFiltrationImage w.toNumberFieldLocalShuktaData (t E) := by
  have K := isCone_admissible_elements w.toNumberFieldLocalShuktaData
  refine ⟨⟨fun g E hE ↦ ?_, fun E hE ↦ ?_⟩, fun E hE ↦ ?_⟩
  · unfold spliceConfig
    rw [smul_finset_box_fold]
    congr 1
    funext i
    have h : Loc (fun ω ↦ f i ((E ω).1 i, (E ω).2 i)) := hE.1.comp fun p ↦ f i (p.1 i, p.2 i)
    rw [smul_comm g (s i), smul_partitionFiltration g h]
    rfl
  · exact K.finsetBoxFold fun i _ ↦ K.smul _ _ (partitionFiltration_replication_bound
      (hE.1.comp fun p ↦ f i (p.1 i, p.2 i)))
  · let e : ((∀ i, A i) × (∀ i, B i)) ≃ (∀ i, A i × B i) :=
      ⟨fun p i ↦ (p.1 i, p.2 i), fun a ↦ (fun i ↦ (a i).1, fun i ↦ (a i).2), fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact bounded_splice_of_indep_family _ (jointly_indep_comp ((locally_uniform_pi_iff (E := fun i ω ↦ e (E ω) i)).mp (DigitProbabilityLemmas.locally_uniform_comp_equiv hE e)).2 f) s

/-- Rewrites a box sum over a product index σ × ι as a nested box sum under independence. -/
private theorem boxSum_prod_eq_nested (w : ShuktaAnalyticData L) {ι : Type} [Fintype ι] [DecidableEq ι]
    {Γ : σ × ι → Type} {Z : ∀ k, DigitSampleSpace → Γ k} (integerNodeProjectiveConv : IsIndependentDigitFamily Z) (u : σ × ι → w.W.M.F)
    (hu : ∀ k, IsNonpositiveOnFixedPoints (u k) ∧ IsFixedOverVariable (Z k) (u k)) :
    finsetBoxFold Finset.univ u = finsetBoxFold Finset.univ fun i ↦ finsetBoxFold Finset.univ fun α ↦ u (α, i) := by
  have := w.toExt.extended_filtered_system_is_dense
  obtain ⟨K, hK, hmem, -⟩ := exists_flat_cone_of_indep_family integerNodeProjectiveConv (x := u) hu
  exact flat_box_sum_prod_eq_nested hK u hmem

/-- Proves the N-fold prime-coupling and rational-approximation package HasAdjustedDegreeBoxEstimate L from hH. -/
theorem nfold_prime_coupling_package_of_hyp (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : HasStepDigitPatternLifts L) :
    HasAdjustedDegreeBoxEstimate L := by
  obtain ⟨b, hLocal⟩ := exists_local_prime_fiber_coupling L hH (shearTransform hH)
  use max b 12
  intro w sc g hw τ σ _ _ hkT S hS hi hStepBoxUpperCutoff q _ z hq hqz hZLeT J R D ε hRat hR1 hReferenceComparison hComparisonCompatible hε0 hε1 Ω hΩ
    hΩq Ps hpT π 𝔫 hπ s cap hs hsle hc N hN hNβ B _ _ _ hAux X Rx hU ν hνs hν
  have hc0 := le_max_left b 12
  have h12 := le_max_right b 12
  have hT := sc.hundred_le_scale
  have ht1 : 1 ≤ sc.T := by linarith
  have hβ := (one_le_pow₀ ht1).trans hw.1.2.2.2.1
  have hN1 := (one_le_pow₀ ht1).trans hN
  have hF : 1 ≤ w.fieldConstant := by linarith [w.uniform_field_degree_estimates.hundred]
  have hFT := le_trans (le_self_pow₀ hF (by norm_num)) hw.2.2.2
  have hpowT := pow_le_pow_right₀ ht1 hc0
  have hY : 0 ≤ sc.Y := by linarith [(ResidueTowerConstruction.lower_le_Y_and_seven_le_Y sc).2]
  have hqLower (α) := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ ht1) hc0) (pow_nonneg hY _)).trans (hq α)
  have hΩUpper (α) := (mul_le_mul_of_nonneg_left hpowT (Nat.cast_nonneg _)).trans (hΩq α)
  have hNRT := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 hR1) ht1
  have hexp : Real.exp 1 ≤ g.β * sc.G := by nlinarith [le_trans hT sc.scale_le_size_bound, Real.exp_one_lt_d9]
  have hlog := one_le_mul_of_one_le_of_one_le hNRT ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hexp)).mpr hexp)
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · have := HasRationalDigitBoxApproximation.entropyProfile_nonneg w hRat
    refine ⟨0, Ext.IsRat.inducedConstruction.mono (by positivity) (by positivity), ?_, ?_⟩
    · unfold ShuktaAnalyticData.boxDigitPatternLifts
      rw [Finset.univ_eq_empty, box_sum_empty_eq_zero, dist_self]
      positivity
    · rw [finite_support_bound_of_reindexing w.toNumberFieldLocalShuktaData ν]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, sub_zero]
      positivity
  set k := (Fintype.card σ : ℝ) with hk
  have hk1 : 1 ≤ k := Nat.one_le_cast.2 Fintype.card_pos
  have hz : 0 ≤ z := hσ.elim fun α ↦ le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)))) (hqz α)
  have hT9 : sc.T ^ 9 ≤ N := le_trans (pow_le_pow_right₀ ht1 (by omega)) hN
  let sM (p) := min (cap p) (g.β * sc.T)
  have K := isCone_admissible_elements w.toNumberFieldLocalShuktaData
  have hCap : ∀ α p, s α p ≤ sM p := by
    intro α p
    refine le_min (hsle α p) ?_
    rcases hs α p with h0 | h0
    · rw [h0]; positivity
    · exact h0.2
  let A (i) := modularBasisCoordinates w.D (q i)
  let triple (p) (i) (x : A i × B i) :=
    (Ideal.Quotient.mk (𝔫 p) (liftModularBasisVector (w.binaryFormBasisPolynomial τ) x.1),
      optionalClassCode (Ω i) x.1, x.2)
  let boxes (E : DigitSampleSpace → ∀ i, A i) := w.boxDigitPatternLifts J fun i ω ↦ E ω i
  let tt (p) (E : DigitSampleSpace → (∀ i, A i) × (∀ i, B i)) :=
    spliceConfig w.W (fun i ω ↦ triple p i ((E ω).1 i, (E ω).2 i)) fun i ↦ (s i p).toNNReal
  have ht (p) := paired_splice w (triple p) fun i ↦ (s i p).toNNReal
  let γ : LiftedFiltration L → ℝ := fun p ↦ ∑ α, ((S α).valuationFiltrationPairingSum (hi α) (s α p) (p.1.P : ℕ) - g.β / (2 * sc.T))
  let ϱ : LiftedFiltration L → ℝ := fun p ↦ 10 * sM p * Real.sqrt (k * z)
  have hCouplings : ∀ p : LiftedFiltration L, ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (DigitSampleSpace → Θ) → w.W.M.F),
      Eqv r ∧ (∀ G, IsLocallyUniform G → IsNonpositiveOnFixedPoints (r G)) ∧ (p ∈ Ps → ∀ (E : DigitSampleSpace → ∀ α, A α)
        (E' : DigitSampleSpace → ∀ α, B α) (G : DigitSampleSpace → Θ), IsLocallyUniform (commonRefinement (commonRefinement E E') G) →
        γ p ≤ (w.toPlaceEmbedding p).b (boxes E) ((w.toPlaceEmbedding p).centeredFiltrationLift (tt p (commonRefinement E E') ⊞₂ r G)) ∧
        radialNorm (tt p (commonRefinement E E') ⊞₂ r G) ≤ ϱ p ∧ radialNorm (r G) ≤ ϱ p) := by
    intro p
    by_cases hp : p ∈ Ps
    · obtain ⟨hι, hne, hUnitHeightBound, hScaledWindowGeHundred, hIdeal, hspan, hnorm⟩ := hπ p hp
      have hA1 : (1 : ℝ) ≤ (Ideal.absNorm (𝔫 p) : ℝ) := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff]))
      have hNorm (α) := (mul_le_mul_of_nonneg_right hpowT (by positivity)).trans (hnorm α)
      obtain ⟨Θ, hΘ, hneΘ, r, hr, hr0, hm⟩ := hLocal w sc g (hw.mono w hc0) τ σ hkT S hS hi hStepBoxUpperCutoff q z hqLower hqz hZLeT J Ω
        hΩ (fun α ↦ (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hA1 (by positivity))).trans (hNorm α)) hΩUpper p (hpT p hp) (π p) hι hne hUnitHeightBound hScaledWindowGeHundred (𝔫 p) hIdeal hspan hNorm (fun α ↦ s α p) (sM p)
        (fun α ↦ hs α p) (fun α ↦ hCap α p) (le_min (hc p) (by positivity)) (min_le_right _ _) B hAux
      exact ⟨Θ, hΘ, hneΘ, r, hr, hr0, fun _ E E' G hG ↦ hm (fun α ω ↦ E ω α) (fun α ω ↦ E' ω α) G hG⟩
    · exact ⟨PUnit, inferInstance, inferInstance, fun _ ↦ 0, fun g' _ _ ↦ digit_smul_zero g',
        fun _ _ ↦ K.zero, fun h ↦ absurd h hp⟩
  choose Θ hFin iN r hr hr0 hm using hCouplings
  let samples : Fin N → DigitSampleSpace → ∀ α, A α := fun i ω α ↦ X (α, i) ω
  let side : Fin N → DigitSampleSpace → ∀ α, B α := fun i ω α ↦ Rx (α, i) ω
  let replicateProductEquiv : (∀ k : σ × Fin N, A k.1 × B k.1) ≃
      (Fin N → (∀ α, A α) × (∀ α, B α)) :=
    ⟨fun f i ↦ (fun α ↦ (f (α, i)).1, fun α ↦ (f (α, i)).2), fun f k ↦ ((f k.2).1 k.1, (f k.2).2 k.1), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hJoint := (locally_uniform_pi_iff (E := fun k ω ↦ (X k ω, Rx k ω))).mp hU
  have hX := fun k ↦ ((locally_uniform_pair_iff (E := X k) (E' := Rx k)).1 (hJoint.1 k)).1
  have hTiled : w.boxDigitPatternLifts (fun k : σ × Fin N ↦ J k.1) X = finsetBoxFold Finset.univ fun i ↦ boxes (samples i) := by
    exact boxSum_prod_eq_nested w hJoint.2 _ fun k ↦ ⟨(J k.1).replication_bound (X k) (hX k), ((J k.1).fix (X k) (hX k)).mono fun _ _ e ↦ congrArg Prod.fst e⟩
  obtain ⟨y, hy1, hy2, hy3⟩ := roundedScaleBound w (isometric_place_embedding_on_partitions w.toNumberFieldLocalShuktaData)  Θ Ps boxes (by
      intro g' E hE
      show g' • finsetBoxFold Finset.univ _ = finsetBoxFold Finset.univ _
      rw [smul_finset_box_fold]
      congr 1
      funext α
      rw [(J α).eqv g' (fun ω ↦ E ω α) ((locally_uniform_pi_iff (E := fun α ω ↦ E ω α)).mp hE |>.1 α)]
      rfl)
    (fun E hE ↦ K.finsetBoxFold fun α _ ↦ (J α).replication_bound _ ((locally_uniform_pi_iff (E := fun α ω ↦ E ω α)).mp hE |>.1 α))
    (ε' := ε * √k) (ζ := 2 * √sc.T * k) (δ := 1 / (N * sc.T ^ 5)) hR1 (by positivity) (one_div_le_one_div_of_le zero_lt_one (one_le_mul_of_one_le_of_one_le hN1 (one_le_pow₀ ht1 (n := 5))) |>.trans (by simp))
    (fun E hE ↦ hRat (fun α ω ↦ E ω α) hE) (fun E hE ↦ radialNorm_product_approxPair_le w sc τ J (fun α ω ↦ E ω α) hE) tt
    (fun p ↦ (ht p).1) (fun p ↦ (ht p).2)
    r hr hr0 γ ϱ (hm · · · · · · |>.1) (hm · · · · · · |>.2)
    (by exact_mod_cast hN1) samples side (DigitProbabilityLemmas.locally_uniform_comp_equiv hU replicateProductEquiv) ν hνs fun p hp ↦ by
      rw [hν p hp]
      congr 1
      refine boxSum_prod_eq_nested w hJoint.2 _ fun k ↦ ?_
      have h := (hJoint.1 k).1.comp (triple p k.1)
      exact ⟨K.smul _ _ (partitionFiltration_replication_bound h),
        (fixed_over_variable_is_closed_cone _).1.smul _ _ ((partitionFiltration_fixed_by_stabilizer h).mono
          fun _ _ e ↦ congrArg (triple p k.1) e)⟩
  obtain ⟨m1, m2, m3, m4⟩ := amplification_height_and_error_bounds hN1 hR1 hT hF
    hFT hexp hk1 hε0 rfl
  have hpow := pow_le_pow_right₀ hNRT h12
  refine ⟨y, hy1.mono (m1.trans hpow) (add_le_add le_rfl (m2.trans hpow)), ?_, ?_⟩
  · rw [hTiled]
    exact hy2.trans m4
  · rw [mul_sub, Finset.mul_sum]
    refine hy3.trans (add_le_add (sub_le_sub_left (Finset.sum_le_sum ?_) _)
      (m3.trans (pow_le_pow_right₀ hlog h12)))
    intro p _
    have hnum := amplification_pairing_error_budget_le hT hF hFT
      hk1 hkT hz hZLeT hε0 hε1 hT9 hNβ
      (by positivity) le_rfl (hc p) rfl
    rw [mul_left_comm (N : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _))
    simp only [γ, ϱ, sM, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk] at hnum ⊢
    linear_combination hnum

open FrobeniusPairingEstimates

/-- At each level there is at most one nonzero gap. It has weight one and lies in the window. -/
private def WindowBounds (a b : ℕ → ℝ → ℝ≥0) (lo hi : ℝ) : Prop :=
  ∀ μ, (∀ m, b m μ ≤ a m μ ∧ a (m + 1) μ ≤ b m μ) ∧
    ∃ k : ℕ, ∀ m, (a m μ : ℝ) - b m μ ≠ 0 →
      m = k ∧ (a m μ : ℝ) - b m μ = 1 ∧ μ ∈ Set.Ioc lo hi

private theorem step_bounds {g : IsScaledIntegral} {A B : StepBoxUnion g} {lo hi : ℝ}
    (hφ : ∀ i, A.φ i = 1)
    (hD : ∀ i < g.K, A.φ i = B.φ i ∧ B.f i ≤ A.f i ∧ A.f i ≤ B.f i + 1 ∧
      (A.f i ≠ B.f i → lo ≤ scaledGridLevel g i ∧ scaledGridLevel g (i + 1) ≤ hi)) :
    WindowBounds A.prefixAggregate B.prefixAggregate lo hi := by
  intro μ
  by_cases h : ∃ i < g.K, μ ∈ g.encodedInput i
  · obtain ⟨i, hi', hμ⟩ := h
    obtain ⟨hw, h₁, h₂, he⟩ := hD i hi'
    simp only [prefix_aggregate_of_mem_grid_interval _ hi' hμ, ← hw, hφ]
    refine ⟨fun _ ↦ ⟨prefix_indicator_mono_depth h₁, prefix_indicator_succ_le h₂⟩, B.f i, ?_⟩
    intro m hd
    have hm : m = B.f i ∧ m < A.f i := by
      split_ifs at hd <;> first | omega | simp at hd
    obtain ⟨hl, hu⟩ := he (by omega)
    unfold scaledGridLevel at hu
    rw [Nat.cast_succ] at hu
    exact ⟨hm.1, by simp [hm.2, show ¬ m < B.f i by omega], hl.trans_lt hμ.1, hμ.2.trans hu⟩
  · push Not at h
    simp [prefix_aggregate_eq_zero_off_grid _ h]

private theorem gap_at {a b : ℕ → ℝ → ℝ≥0} {lo hi μ : ℝ} {m : ℕ} (h : WindowBounds a b lo hi)
    (hd : (a m μ : ℝ) - b m μ ≠ 0) : (a m μ : ℝ) - b m μ = 1 ∧ μ ∈ Set.Ioc lo hi :=
  ((h μ).2.choose_spec m hd).2

theorem step_box_shear_package_of_hyp (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : HasStepDigitPatternLifts L) : HasLocalDigitIncrementEstimate L := by
  obtain ⟨c, hc⟩ := shearTransform hH
  use c
  intro w sc g hR p hp σ₀ σ₁ _ _ _ _ j hcard τ S hφ hf l Lw hTorsionOrPointwiseSum hout hL hRemainingInputsUniform N _ FirstLabelType SecondLabelType _ _ _ _ X T₀ T₁ hOtherLabelsCardLeExp hFocusLabelsCardLeExp
    hUpperStepLower coordinateModuli _ U hU hU₀ hU₁ hQb hE hN hN'
  have hβ := g.base_scale_pos
  have hη := g.log_step_pos
  have hT := sc.hundred_le_scale
  have hTermwiseComparison : (1 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have drop : WindowBounds (S (none, τ)).prefixAggregate (S (some (.inr j), τ)).prefixAggregate
      (scaledGridLevel g (min l g.K)) (scaledGridLevel g (min (l + Lw) g.K)) := by
    refine step_bounds (hφ _) fun i hi ↦ ⟨(hφ _ _).trans (hφ _ _).symm, ?_⟩
    by_cases hli : l ≤ i ∧ i < l + Lw
    · rw [hTorsionOrPointwiseSum i hli.1 hli.2]
      exact ⟨by omega, le_rfl, fun _ ↦ ⟨scaled_grid_endpoint_mono g (by omega), scaled_grid_endpoint_mono g (by omega)⟩⟩
    · rw [hout i (by omega)]
      exact ⟨le_rfl, by omega, fun h ↦ (h rfl).elim⟩
  have hlo : g.β ≤ scaledGridLevel g (min l g.K) :=
    le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
  exact hc w sc g hR σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli
    { j, τ, X, T₀, T₁, U
      card := hcard
      a := fun α ↦ (S α).prefixAggregate
      prefixAggregate := fun α ↦ step_box_prefix_aggregate_bounded_decreasing (S α) (hf α)
      is_step_profile := fun α ↦ prefix_aggregate_on_scaled_grid (S α)
      le_one := fun α ↦ step_box_prefix_aggregate_le_one (S α)
      MatchesOrbitActivity := g.β
      beta_le_scale := le_rfl
      scale_le_beta_mul_sq := le_mul_of_one_le_right hβ.le hTermwiseComparison
      int := fun m μ ↦ (drop μ).1 m
      scaledMidpointDistance := fun m μ hd ↦ by
        obtain ⟨h1, hμ⟩ := gap_at drop hd
        rw [h1, mul_one]
        exact ⟨div_le_self hβ.le hTermwiseComparison, hlo.trans hμ.1.le⟩
      eq := fun τ' hτ' ↦ funext₂ fun m μ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hφ (none, τ') i, hφ (some (.inr j), τ') i, hRemainingInputsUniform τ' hτ' i]
      card_T0_le_exp := hOtherLabelsCardLeExp
      card_T1_le_exp := hFocusLabelsCardLeExp
      unitIntervalMeasure := hUpperStepLower
      uniform_coord_U := hU
      inl_factors_through_T0 := hU₀
      inr_factors_through_T1 := hU₁
      coord_modulus_bounds := hQb
      exists_residue_pattern_U := hE
      base_modulus_N_bounds := ⟨hN, hN'⟩ } p hp _ _ hlo
    (scaled_grid_endpoint_mono g (by omega))
    ((scaled_grid_endpoint_mono g (min_le_right _ _)).trans (mul_le_mul_of_nonneg_left (hR.1.2.2.1.trans (by nlinarith)) hβ.le))
    (by
      unfold scaledGridLevel
      rw [mul_div_mul_left _ _ hβ.ne', ← Real.exp_sub, ← sub_mul]
      refine le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hη.le)) hL
      rw [sub_le_iff_le_add']
      exact_mod_cast (show min (l + Lw) g.K ≤ min l g.K + Lw by omega))
    (fun m μ hd ↦ ⟨(gap_at drop hd).2.1.le, (gap_at drop hd).2.2⟩)

namespace FrobeniusPairingEstimates

open MeasureTheory

/-- Stores a current, a truncation window, and controlled residue representatives for estimating slopes of a reduced section. -/
structure ResidueSlopeData (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (FirstLabelType SecondLabelType : Type) [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType] (N : ℕ) [NeZero N]
    (coordinateModuli : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (coordinateModuli γ)] (C : Type) [Fintype C] [DecidableEq C] (p : LiftedFiltration L) where
  shearProfileData : SingleShearTransferDatum w sc g c σ₀ Unit FirstLabelType SecondLabelType N coordinateModuli
  scale_capacity_bound : w.HasAccurateFieldWindow c sc g
  interpolation_exponent_ge_thousand : 1000 ≤ c
  F : Finset (𝓞 L)
  cur : ProjectiveNodePackage shearProfileData F
  lo : ℝ
  hi : ℝ
  half_scale_le_lower_endpoint : g.β ≤ lo
  lo_le : lo ≤ hi
  valuation_capacity_bound : hi ≤ g.β * sc.T ^ 2
  truncateAtLevel : shearProfileData.HasCompatibleProfile lo hi
  ratio : hi / lo ≤ Fintype.card C * (1 - 1 / sc.T)
  c₀ : C
  ul : C → 𝓞 L
  zero_representative_eq : ul c₀ = 0
  card_eq : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C
  card_le : (Fintype.card C : ℝ) ≤ sc.T
  inj : Function.Injective fun v ↦ p.1.ι (shearProfileData.τ • ul v)
  off : ∀ v v', shearProfileData.τ • ul v ≠ (cur.cN v' : 𝓞 L)
  pi_house_le_bound : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62
  ord : ∀ v q, (w.res p).integratedReductionOrder cur.D.divisorFiltration ((p.1.ι (shearProfileData.τ • ul v) : primeFieldAlgClosure p.1.P) : OnePoint (primeFieldAlgClosure p.1.P)) q ≤
    g.β ^ 2 * sc.T ^ 40

theorem modular_card_le_exp_of_log_bound {D : Type} [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q] {B : ℝ} (h : (Fintype.card D : ℝ) * Real.log q ≤ B) :
    (Fintype.card (modularBasisCoordinates D q) : ℝ) ≤ Real.exp B := by
  rw [Fintype.card_fun, ZMod.card]
  push_cast
  rw [← Real.exp_log (pow_pos (Nat.cast_pos.2 (NeZero.pos q)) _), Real.log_pow]
  exact Real.exp_le_exp.mpr h

namespace ResidueSlopeData

variable {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {FirstLabelType SecondLabelType : Type} [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType] {N : ℕ} [NeZero N]
  {coordinateModuli : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (coordinateModuli γ)] {C : Type} [Fintype C] [DecidableEq C] {p : LiftedFiltration L}
  (D : ResidueSlopeData w sc g c σ₀ FirstLabelType SecondLabelType N coordinateModuli C p)

abbrev Y : DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli (.inr ())) := D.shearProfileData.U (.inr ())

def normalizedLocalDivisor : CompletedFamilyFiltration (primeClosureFrobeniusAction p.1.P) (w.A.res p.1.P).M := (w.res p).normalizedFrobeniusDivisor D.cur.D.divisorFiltration D.cur.k D.shearProfileData.MatchesOrbitActivity.toNNReal

def toRealCoordinates (v : C) : OnePoint (primeFieldAlgClosure p.1.P) := ((p.1.ι (D.shearProfileData.τ • D.ul v) : primeFieldAlgClosure p.1.P) : OnePoint (primeFieldAlgClosure p.1.P))

def movedBoxCoordinate (v : C) : DigitSampleSpace → modularBasisCoordinates w.D N := w.translateBasisVariable 1 D.shearProfileData.X fun o ↦ D.ul v * w.liftBasisVariable 1 D.Y o

def distinguishedProfileMass : ℝ := ∑ τ', logTotalValuation sc.n (D.shearProfileData.a (some (.inr ()), τ'))

def baseProfileMass : ℝ := ∑ τ', logTotalValuation sc.n (D.shearProfileData.a (none, τ'))

def baseAndLeftProfileMass : ℝ := D.baseProfileMass + ∑ γ : σ₀, ∑ τ', logTotalValuation sc.n (D.shearProfileData.a (some (.inl γ), τ'))

def o (localDivisorData : ResidueSlopeData w sc g c σ₀ FirstLabelType SecondLabelType N coordinateModuli C p) : ℝ := 20 * g.β * sc.T ^ (-20 : ℤ)

def localProfileTolerance (localDivisorData : ResidueSlopeData w sc g c σ₀ FirstLabelType SecondLabelType N coordinateModuli C p) : ℝ := 4 * sc.T ^ (-9 : ℤ)

variable {D}

abbrev residuePartitionFiltration {Γ : Type} (D : ResidueSlopeData w sc g c σ₀ FirstLabelType SecondLabelType N coordinateModuli C p) (Z : DigitSampleSpace → Γ) : (w.A.res p.1.P).M.F :=
  kernelPartitionFiltration (w.A.res p.1.P) Z

variable (D)

theorem has_finite_degree : D.normalizedLocalDivisor.HasFiniteFiltrationDegree :=
  (w.res p).normalized_frobenius_divisor_condition D.cur.D.divisorFiltration D.cur.k D.shearProfileData.MatchesOrbitActivity.toNNReal

theorem event_prob_le_of_forall_false {A : DigitSampleSpace → Prop} (h : ∀ o, ¬ A o) {r : ℝ} (hr : 0 ≤ r) : uniformEventProb A ≤ r := by
  have hA : {o | A o} = ∅ := by ext o; simp [h o]
  simp [uniformEventProb, hA, hr]

theorem modular_card_le_exp_twice_of_log_bound {D' : Type} [Fintype D'] [DecidableEq D'] {q : ℕ} [NeZero q] {T : ℝ} (hT : 0 ≤ T)
    (h : (Fintype.card D' : ℝ) * Real.log q ≤ T) : (Fintype.card (modularBasisCoordinates D' q) : ℝ) ≤ Real.exp (2 * T) := (modular_card_le_exp_of_log_bound h).trans (Real.exp_le_exp.mpr (by linarith))

theorem scale_pow_sixty_le_index : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
  rw [D.cur.hk]; exact Nat.le_ceil _

theorem two_le_current_index : 2 ≤ D.cur.k := by
  have hT := sc.hundred_le_scale
  exact_mod_cast (show (2 : ℝ) ≤ sc.T by linarith).trans
    ((le_self_pow₀ (by linarith : 1 ≤ sc.T) (by decide : 60 ≠ 0)).trans D.scale_pow_sixty_le_index)

theorem index_pos : 0 < (D.cur.k : ℝ) := by have := D.two_le_current_index; positivity

theorem activity_pos : 0 < D.shearProfileData.MatchesOrbitActivity :=
  g.base_scale_pos.trans_le D.shearProfileData.beta_le_scale

private theorem shear_det (u : 𝓞 L) : (upperUnipotentShearMatrix u).det = 1 := by simp [upperUnipotentShearMatrix, Matrix.det_fin_two]

/-- After reduction, a shear matrix equals the matrix of the residue representative with the same image. -/
theorem map_shear_eq_residue_matrix (u : 𝓞 L) (v : C) (huv : p.1.ι (D.shearProfileData.τ • u) = p.1.ι (D.shearProfileData.τ • D.ul v)) :
    (upperUnipotentShearMatrix (D.shearProfileData.τ • u)).map p.1.ι = projectiveChartMatrix (D.toRealCoordinates v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperUnipotentShearMatrix, projectiveChartMatrix, toRealCoordinates, huv]

theorem triple_reduced_norm_le_error : 3 * radialNorm ((w.res p).reducedFrobeniusDivisor D.cur.D.divisorFiltration) ≤ D.cur.err := by
  rw [(w.res p).frobenius_divisor_radial_norm_eq D.cur.D.divisorFiltration (p := ((0 : L), (1 : L))) (by simp [Prod.ext_iff])]
  exact D.cur.three_mul_origin_norm_le_err

private theorem err_bounds : D.cur.err ≤ g.β ^ 2 * sc.T ^ 40 ∧ 20 * (g.β ^ 2 * sc.T ^ 40) ≤ D.o * (D.cur.k * D.shearProfileData.MatchesOrbitActivity) := by
  have hβ := g.base_scale_pos
  have ht : 1 ≤ sc.T := by linarith [sc.hundred_le_scale]
  refine ⟨D.cur.card_mul_inv_T_pow_five_le.trans (by gcongr; norm_num), ?_⟩
  rw [o, zpow_neg, zpow_ofNat]
  calc
    _ = 20 * g.β * (sc.T ^ 20)⁻¹ * (sc.T ^ 60 * g.β) := by field_simp
    _ ≤ _ := by
      have := D.shearProfileData.beta_le_scale
      have := D.scale_pow_sixty_le_index
      gcongr

theorem pairing_error {m b d : ℝ}
    (h : D.cur.k * D.shearProfileData.MatchesOrbitActivity * m - 3 * D.cur.err - g.β ^ 2 * sc.T ^ 40 ≤ b - d) :
    m - D.o ≤ (b - d - 6 * radialNorm ((w.res p).reducedFrobeniusDivisor D.cur.D.divisorFiltration)) /
      (D.cur.k * D.shearProfileData.MatchesOrbitActivity) := by
  obtain ⟨he, hb⟩ := err_bounds D
  rw [le_div_iff₀ (mul_pos D.index_pos D.activity_pos)]
  linarith only [h, he, hb, D.triple_reduced_norm_le_error, show 0 ≤ g.β ^ 2 * sc.T ^ 40 by positivity]

theorem dist_reduced_partition_le_three {Γ : Type} {Z : DigitSampleSpace → Γ} (hZ : Loc Z) (t : ℝ≥0) {y : w.W.M.F}
    (hy : dist y (t • kernelPartitionFiltration w.W Z) ≤ 3) :
    dist (t • kernelPartitionFiltration (w.A.res p.1.P) Z) ((w.res p).reduceFiltration y) ≤ 3 := by
  rw [← rational_filtration_pairing_bound w.toNumberFieldLocalShuktaData p hZ]
  change dist (t • (w.res p).reduceFiltration _) _ ≤ 3
  rw [← (w.res p).reduceFiltration_box_eq, dist_comm]
  exact ((w.res p).dist_reduce_filtration_le _ _).trans hy

theorem scaled_profile_mass_eq_scale_mul (i : Option (σ₀ ⊕ Unit) × (L ≃ₐ[ℚ] L)) :
    logTotalValuation sc.n (D.shearProfileData.b i) = D.shearProfileData.MatchesOrbitActivity * logTotalValuation sc.n (D.shearProfileData.a i) := by
  simp only [logTotalValuation, SingleShearTransferDatum.b, NNReal.coe_mul, Real.coe_toNNReal _ D.activity_pos.le,
    mul_div_assoc, integral_const_mul, Finset.mul_sum]

theorem scaled_gap_support (m : ℕ) (μ : ℝ)
    (h : (D.shearProfileData.b (none, D.shearProfileData.τ) m μ : ℝ) -
      D.shearProfileData.b (some (.inr D.shearProfileData.j), D.shearProfileData.τ) m μ ≠ 0) :
    D.lo ≤ μ ∧ μ ≤ D.hi := by
  refine D.truncateAtLevel m μ fun h' ↦ h ?_
  simp only [SingleShearTransferDatum.b, NNReal.coe_mul]
  rw [← mul_sub, h', mul_zero]

theorem upper_pairing {t : ℝ} (ht : D.hi ≤ t) {b X : ℝ}
    (h : D.cur.k * D.shearProfileData.divisorConstrainedLevel t ∅ - 2 * D.cur.err ≤ b)
    (hc : (b - D.cur.D.divisorFiltration.degreeDefect - 6 * radialNorm ((w.res p).reducedFrobeniusDivisor D.cur.D.divisorFiltration)) /
      (D.cur.k * D.shearProfileData.MatchesOrbitActivity.toNNReal) ≤ X) :
    t * D.distinguishedProfileMass - D.o ≤ X := by
  rw [Real.coe_toNNReal _ D.activity_pos.le] at hc
  refine (D.pairing_error ?_).trans hc
  have hlevel : D.shearProfileData.divisorConstrainedLevel t ∅ =
      t * (D.shearProfileData.MatchesOrbitActivity * D.distinguishedProfileMass) + D.shearProfileData.D₁ := by
    unfold SingleShearTransferDatum.divisorConstrainedLevel SingleShearTransferDatum.D₁ profileDiffIntegralSum
    rw [Finset.sum_empty, mul_zero, add_zero]
    congr 1
    · simp only [scaled_profile_mass_eq_scale_mul, distinguishedProfileMass, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun m _ ↦ setIntegral_congr_fun measurableSet_Ioi fun μ hμ ↦ ?_
      by_cases hd : (D.shearProfileData.b (none, D.shearProfileData.τ) m μ : ℝ) -
          D.shearProfileData.b (some (.inr D.shearProfileData.j), D.shearProfileData.τ) m μ = 0
      · simp [hd]
      rw [min_eq_right ((D.scaled_gap_support m μ hd).2.trans ht)]
      exact mul_div_cancel_right₀ _ (ne_of_gt hμ)
  rw [hlevel] at h
  linarith only [h, D.cur.degree_le_of_approximation_transfer, show 0 ≤ g.β ^ 2 * sc.T ^ 40 by positivity]

theorem log_house_le (v : C) : Real.log (1 + NumberField.house (D.ul v : L)) ≤ sc.T ^ 2 :=
  ThirtiethPowerBounds.log_one_add_le_sq_of_le_pow62 sc.hundred_le_scale (NumberField.house_nonneg _) (D.pi_house_le_bound v)

theorem zero_coordinate : D.toRealCoordinates D.c₀ = ((0 : primeFieldAlgClosure p.1.P) : OnePoint (primeFieldAlgClosure p.1.P)) := by
  simp [toRealCoordinates, D.zero_representative_eq]

include D in
theorem base_card : (Fintype.card (modularBasisCoordinates w.D N) : ℝ) ≤ Real.exp sc.T :=
  modular_card_le_exp_of_log_bound D.shearProfileData.base_modulus_N_bounds.2

theorem base_uniform : IsLocallyUniform D.shearProfileData.X := D.shearProfileData.unitIntervalMeasure.joint_uniform_fst

theorem zero_lift :
    uniformEventProb (fun o ↦ w.liftBasisVariable 1 D.shearProfileData.X o ≠ D.shearProfileData.V none o +
      D.ul D.c₀ * D.shearProfileData.V (some (.inr D.shearProfileData.j)) o) ≤ (sc.T ^ 901)⁻¹ :=
  event_prob_le_of_forall_false (fun _ h ↦ h (by simp [D.zero_representative_eq, SingleShearTransferDatum.V])) (by have := sc.hundred_le_scale; positivity)

/-- Above the upper level, the slope at infinity minus the defect bounds the scaled right profile mass up to error. -/
theorem right_mass_le_infty_slope_sub_defect (t : ℝ≥0) (hAlmostEverywhereCondition : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.distinguishedProfileMass - D.o ≤ CompletedFamilyFiltration.asymptoticJetPairing OnePoint.infty (t • D.residuePartitionFiltration D.Y) D.normalizedLocalDivisor - D.normalizedLocalDivisor.degreeDefect := by
  have hT := sc.hundred_le_scale
  have hY := D.shearProfileData.uniform_coord_U (.inr ())
  obtain ⟨y, hyI, hApproximationIdentity, hyg⟩ := D.cur.pairing_lower_at_infty (t : ℝ) (by exact_mod_cast hAlmostEverywhereCondition) ht' _
    (modular_card_le_exp_twice_of_log_bound (by linarith) (D.shearProfileData.coord_modulus_bounds (.inr ())).2) D.Y hY (liftModularBasisVector (w.binaryFormBasisPolynomial 1))
    (event_prob_le_of_forall_false (fun o h ↦ h rfl) (by positivity)) ∅ (Finset.notMem_empty _) (by simp)
  have hF : toF (toshiftedReference !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)) = projectiveChartMatrix (OnePoint.infty : OnePoint L) := by
    rw [infty_chart_eq_integral_rotation]; ext i j; fin_cases i <;> fin_cases j <;> simp [toshiftedReference, toF]
  have hgx : (toshiftedReference !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).map p.1.ι =
      projectiveChartMatrix (OnePoint.infty : OnePoint (primeFieldAlgClosure p.1.P)) := by
    rw [infty_chart_eq_integral_rotation]; ext i j; fin_cases i <;> fin_cases j <;> simp [toshiftedReference]
  have hc := (w.res p).normalized_frob_pairing_sub_degree_ge D.cur.D.divisorFiltration D.cur.k D.shearProfileData.MatchesOrbitActivity.toNNReal (by simp [toshiftedReference, Matrix.det_fin_two]) hgx hyI
    (dist_reduced_partition_le_three hY.1 t (by simpa using hApproximationIdentity))
  rw [hF] at hc
  exact D.upper_pairing ht hyg hc

/-- Above the upper level, the zero-direction slope pairing minus the defect is bounded below by the negative error. -/
theorem neg_error_le_zero_slope_sub_defect (t : ℝ≥0) (hAlmostEverywhereCondition : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    -D.o ≤ CompletedFamilyFiltration.asymptoticJetPairing ((0 : primeFieldAlgClosure p.1.P) : OnePoint (primeFieldAlgClosure p.1.P)) (t • D.residuePartitionFiltration D.shearProfileData.X) D.normalizedLocalDivisor - D.normalizedLocalDivisor.degreeDefect := by
  obtain ⟨y, hy, hd, hpair⟩ := D.cur.pairing_lower_at_finite_point (D.ul D.c₀) (D.off D.c₀) (D.log_house_le _)
    t (by exact_mod_cast hAlmostEverywhereCondition) ht' _ (D.base_card.trans (Real.exp_le_exp.mpr (by linarith [sc.hundred_le_scale])))
    _ D.base_uniform (liftModularBasisVector (w.binaryFormBasisPolynomial 1)) D.zero_lift ∅ (by simp) (by simp)
  have hc := (w.res p).normalized_frob_pairing_sub_degree_ge D.cur.D.divisorFiltration D.cur.k D.shearProfileData.MatchesOrbitActivity.toNNReal
    (shear_det _) (D.map_shear_eq_residue_matrix _ D.c₀ rfl) hy (dist_reduced_partition_le_three D.base_uniform.1 t (by simpa using hd))
  rw [← D.zero_coordinate]
  refine le_trans ?_ (D.upper_pairing ht hpair hc)
  have hn : 0 ≤ D.distinguishedProfileMass := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ setIntegral_nonneg measurableSet_Ioi fun _ hμ ↦ div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
  linarith only [mul_nonneg (NNReal.coe_nonneg t) hn]

theorem geometricProfileSum (v : C) :
    uniformEventProb (fun o ↦ w.liftBasisVariable 1 (D.movedBoxCoordinate v) o ≠ w.liftBasisVariable 1 D.shearProfileData.X o + D.ul v * w.liftBasisVariable 1 D.Y o) ≤ (sc.T ^ 901)⁻¹ := by
  have hc := D.interpolation_exponent_ge_thousand
  have hT := sc.hundred_le_scale
  have ht : 1 ≤ sc.T := by linarith
  have hD : (Fintype.card w.D : ℝ) ≤ sc.T :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 Fintype.card_pos)).trans D.shearProfileData.card
  have hF : w.fieldConstant ^ 2 ≤ sc.T :=
    (pow_le_pow_right₀ (by linarith [w.uniform_field_degree_estimates.hundred]) (by norm_num)).trans D.scale_capacity_bound.2.2.2
  set q : ℕ := coordinateModuli (.inr D.shearProfileData.j)
  set r : ℝ := w.fieldConstant ^ 2 * Fintype.card w.D * sc.T ^ 62 * q with hr
  have hi : Indep D.shearProfileData.X fun o ↦ D.ul v * w.liftBasisVariable 1 (D.shearProfileData.U (.inr D.shearProfileData.j)) o :=
    DigitProbability.indep_of_right_factor D.shearProfileData.unitIntervalMeasure.indep_generated_of_disjoint_supports fun o o' h ↦ by
      simp only [ShuktaAnalyticData.liftBasisVariable, D.shearProfileData.inr_factors_through_T1 D.shearProfileData.j o o' (congrArg Prod.snd h)]
  refine (prob_lift_translate_ne_add_le (w.binaryFormBasisPolynomial 1) D.shearProfileData.unitIntervalMeasure.joint_uniform_fst hi (B := ⌈r⌉₊) fun o ↦ Finset.sup_le fun i _ ↦ ?_).trans ?_
  · have h := ModularShearBounds.abs_repr_mul_lift_le_basis_house w (D.ul v) (D.pi_house_le_bound v) (D.shearProfileData.U (.inr D.shearProfileData.j) o) i
    rw [← Int.cast_abs, ← Nat.cast_natAbs] at h
    exact_mod_cast h.trans (Nat.le_ceil r)
  have h1 : r ≤ sc.T * sc.T * sc.T ^ 62 * q := by rw [hr]; gcongr
  have h2 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ r)).le
  have h3 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht : 1 ≤ sc.T ^ 64) (Nat.one_le_cast.2 (NeZero.pos q) : (1 : ℝ) ≤ q)
  rw [div_le_iff₀ (Nat.cast_pos.2 (NeZero.pos N)), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  calc _ ≤ sc.T * (2 * sc.T ^ 64 * q) * sc.T ^ 901 := by gcongr <;> linarith
    _ ≤ sc.T * (sc.T * sc.T ^ 64 * q) * sc.T ^ 901 := by gcongr; linarith
    _ = q * sc.T ^ 967 := by ring
    _ ≤ q * sc.T ^ c := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) (Nat.cast_nonneg _)
    _ ≤ N := D.shearProfileData.base_modulus_N_bounds.1

/-- At the lower endpoint, the profile is the scale times the sum of the base and selected side masses. -/
theorem lower_profile_eq_sum_scaled_masses (A : Finset (σ₀ ⊕ Unit)) :
    D.shearProfileData.divisorConstrainedLevel D.lo A = D.lo * ∑ τ', logTotalValuation sc.n (D.shearProfileData.b (none, τ')) +
      D.lo * ∑ γ ∈ A, ∑ τ', logTotalValuation sc.n (D.shearProfileData.b (some γ, τ')) := by
  classical
  unfold SingleShearTransferDatum.divisorConstrainedLevel
  congr 1
  rw [add_comm, ← eq_sub_iff_add_eq, ← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single D.shearProfileData.τ]
  · have hint := ShearPairingBounds.ProfileIntegrability.integrable_on_scaled_profile_div D.shearProfileData
    unfold logTotalValuation
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← integral_sub (hint _ m) (hint _ m), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ _ ↦ ?_
    rw [← sub_div]
    by_cases h : ((D.shearProfileData.b (none, D.shearProfileData.τ) m μ : ℝ) - D.shearProfileData.b (some (.inr D.shearProfileData.j), D.shearProfileData.τ) m μ) = 0
    · simp only [h, zero_mul, zero_div, mul_zero]
    · rw [min_eq_left ((D.scaled_gap_support m μ h).1)]
      ring
  · intro τ _ h
    apply sub_eq_zero.mpr
    congr 1
    funext m μ
    simp [SingleShearTransferDatum.b, D.shearProfileData.eq τ h]
  · simp

theorem lower_left_profile_eq_scaled_left_mass : D.shearProfileData.divisorConstrainedLevel D.lo (Finset.univ.map Function.Embedding.inl) = D.lo * D.shearProfileData.MatchesOrbitActivity * D.baseAndLeftProfileMass := by
  rw [lower_profile_eq_sum_scaled_masses, Finset.sum_map]
  simp only [Function.Embedding.inl_apply, scaled_profile_mass_eq_scale_mul, ← Finset.mul_sum]
  unfold baseAndLeftProfileMass baseProfileMass
  ring

theorem empty_profile_eq_scaled_base_mass : D.shearProfileData.divisorConstrainedLevel D.lo ∅ = D.lo * D.shearProfileData.MatchesOrbitActivity * D.baseProfileMass := by
  rw [lower_profile_eq_sum_scaled_masses]
  simp only [Finset.sum_empty, mul_zero, add_zero, scaled_profile_mass_eq_scale_mul, ← Finset.mul_sum]
  unfold baseProfileMass
  ring

/-- Transfer the lower endpoint pairing to any smaller scale using concavity along the ray. -/
theorem lower_pairing (v : C) {Γ : Type} [Fintype Γ] [DecidableEq Γ] {Z : DigitSampleSpace → Γ}
    (hZ : IsLocallyUniform Z) (hcard : (Fintype.card Γ : ℝ) ≤ Real.exp (2 * sc.T))
    (κ : Γ → 𝓞 L)
    (hκ : uniformEventProb (fun o ↦ κ (Z o) ≠ D.shearProfileData.V none o + D.ul v * D.shearProfileData.V (some (.inr D.shearProfileData.j)) o) ≤ (sc.T ^ 901)⁻¹)
    {A : Finset (σ₀ ⊕ Unit)} (ha : Sum.inr D.shearProfileData.j ∉ A)
    (hf : ∀ γ ∈ A, IsDeterminedBy (D.shearProfileData.U γ) Z)
    {m : ℝ} (hm : D.shearProfileData.divisorConstrainedLevel D.lo A = D.lo * D.shearProfileData.MatchesOrbitActivity * m)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * m - D.o ≤ CompletedFamilyFiltration.asymptoticJetPairing (D.toRealCoordinates v) (t • D.residuePartitionFiltration Z) D.normalizedLocalDivisor := by
  have hβ := g.base_scale_pos
  have hlo := ((one_le_pow₀ (by linarith [sc.hundred_le_scale])).trans D.scale_capacity_bound.1.2.2.2.1).trans D.half_scale_le_lower_endpoint
  obtain ⟨y, hy, hd, hc⟩ := D.cur.pairing_lower_at_finite_point _ (D.off v) (D.log_house_le v) D.lo hlo
    (D.lo_le.trans D.valuation_capacity_bound) Γ hcard Z hZ κ hκ A ha hf
  rw [hm] at hc
  have hNormEstimate := le_trans (by
    rw [Real.coe_toNNReal _ D.activity_pos.le]
    apply D.pairing_error
    linarith only [(mul_nonneg (by norm_num) (radial_norm_nonneg _)).trans D.triple_reduced_norm_le_error, hc] : D.lo * m - D.o ≤ _)
    ((w.res p).normalized_frob_pairing_ge_trunc _ D.cur.k D.shearProfileData.MatchesOrbitActivity.toNNReal
      (shear_det _) (D.map_shear_eq_residue_matrix _ v rfl) hy (dist_reduced_partition_le_three hZ.1 _ hd) (le_refl _) (D.ord v _))
  let lo' := D.lo.toNNReal
  have hc' : (lo' : ℝ) = D.lo := Real.coe_toNNReal _ (by linarith)
  have hl : 0 < lo' := by rw [← NNReal.coe_pos, hc']; linarith
  let s := t / lo'
  have hs : s ≤ 1 := (div_le_one hl).2 (by rwa [← NNReal.coe_le_coe, hc'])
  have hst : s * lo' = t := div_mul_cancel₀ _ hl.ne'
  have hcc := CompletedFamilyFiltration.slope_pairing_has_pairing_properties D.normalizedLocalDivisor (D.toRealCoordinates v)
    0 (lo' • D.residuePartitionFiltration Z) s ⟨s.2, by exact_mod_cast hs⟩
  rw [ConeCalculus.geodesic_interpolate_zero_left _ hs, smul_smul, hst] at hcc
  beta_reduce at hcc
  rw [CompletedFamilyFiltration.completed_filtration_pairing_zero, mul_zero, zero_add] at hcc
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hNormEstimate (NNReal.coe_nonneg s)).trans hcc)
  rw [mul_sub, ← mul_assoc, show (s : ℝ) * D.lo = t by rw [← hc', ← NNReal.coe_mul, hst]]
  exact sub_le_sub_left (mul_le_of_le_one_left (by unfold o; positivity) (by exact_mod_cast hs)) _

/-- At a residue representative and below the lower level, the slope pairing bounds the scaled left mass up to error. -/
theorem left_mass_le_slope_at_residue (v : C) (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.baseAndLeftProfileMass - D.o ≤ CompletedFamilyFiltration.asymptoticJetPairing (D.toRealCoordinates v) (t • D.residuePartitionFiltration fun o ↦ (D.movedBoxCoordinate v o, D.shearProfileData.T₀ o)) D.normalizedLocalDivisor := by
  classical
  obtain ⟨jointSampleBlock, _, _, hAllShearsRealizeBlockSum⟩ := ShearPairingBounds.exists_block_for_shear_family w p D.shearProfileData.X D.shearProfileData.T₀ D.shearProfileData.T₁ D.shearProfileData.unitIntervalMeasure D.shearProfileData.base_modulus_N_bounds.2
    D.shearProfileData.card_T0_le_exp D.shearProfileData.card_T1_le_exp (w.liftBasisVariable 1 (D.shearProfileData.U (.inr D.shearProfileData.j))) fun o o' h ↦ by
      simp only [ShuktaAnalyticData.liftBasisVariable]; rw [D.shearProfileData.inr_factors_through_T1 D.shearProfileData.j o o' h]
  exact D.lower_pairing v (hAllShearsRealizeBlockSum (D.ul v)).1 (by
    rw [Fintype.card_prod, Nat.cast_mul, two_mul, Real.exp_add]
    exact mul_le_mul D.base_card D.shearProfileData.card_T0_le_exp (by positivity) (Real.exp_pos _).le) (fun z ↦ liftModularBasisVector (w.binaryFormBasisPolynomial 1) z.1)
    (D.geometricProfileSum v) (by simp) (fun γ hγ ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hγ
      exact fun _ _ h ↦ D.shearProfileData.inl_factors_through_T0 i _ _ (congrArg Prod.snd h)) D.lower_left_profile_eq_scaled_left_mass t ht

theorem slope_pairing_zero (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.baseProfileMass - D.o ≤ CompletedFamilyFiltration.asymptoticJetPairing ((0 : primeFieldAlgClosure p.1.P) : OnePoint (primeFieldAlgClosure p.1.P)) (t • D.residuePartitionFiltration D.shearProfileData.X) D.normalizedLocalDivisor := by
  rw [← D.zero_coordinate]
  exact D.lower_pairing D.c₀ D.base_uniform (D.base_card.trans (Real.exp_le_exp.mpr (by linarith [sc.hundred_le_scale])))
    (liftModularBasisVector (w.binaryFormBasisPolynomial 1)) D.zero_lift (by simp) (by simp) D.empty_profile_eq_scaled_base_mass t ht

/-- A single normalized error controls both the upper norm estimate and the lower slope estimate. -/
private theorem square_bounds {T a s : ℝ} (hT : 100 ≤ T) (ha : 0 ≤ a)
    (h : |s - a| ≤ 2 / T ^ 9) :
    s ^ 2 ≤ a ^ 2 + (a + 1) * T ^ (-8 : ℤ) ∧
    a ^ 2 - (a + 1) * T ^ (-8 : ℤ) ≤ s ^ 2 - (1 / T ^ 9) ^ 2 / 2 - 2 / T ^ 9 * s := by
  have hpos : 0 < T := by linarith
  rw [show T ^ (-8 : ℤ) = T * (1 / T ^ 9) by rw [zpow_neg, zpow_ofNat]; field_simp]
  rw [show 2 / T ^ 9 = 2 * (1 / T ^ 9) by ring] at h ⊢
  have he : 1 / T ^ 9 ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by linarith))
  have he0 : 0 ≤ 1 / T ^ 9 := by positivity
  generalize 1 / T ^ 9 = e at *
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have h1 := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)
  constructor <;> nlinarith [mul_nonneg ha he0, mul_le_mul_of_nonneg_right hl ha, mul_le_mul_of_nonneg_right hu ha, mul_le_mul_of_nonneg_left hu he0, mul_le_mul_of_nonneg_right hT (show 0 ≤ (a + 1) * e by positivity)]

theorem matrix_direction_eq_shear_pair (u : 𝓞 L) :
    firstRowKernelVector (toF (𝔽 := L) (upperUnipotentShearMatrix (D.shearProfileData.τ • u))) = ((((D.shearProfileData.τ • u : 𝓞 L)) : L), 1) := by
  simp [firstRowKernelVector, toF, upperUnipotentShearMatrix]

theorem shear_direction_off_current_nodes (u : 𝓞 L) (hu : ∀ v', D.shearProfileData.τ • u ≠ (D.cur.cN v' : 𝓞 L)) :
    D.cur.D.IsOffDivisor (firstRowKernelVector (toF (𝔽 := L) (upperUnipotentShearMatrix (D.shearProfileData.τ • u)))) := by
  rw [D.matrix_direction_eq_shear_pair u]
  exact off_nodes D.cur hu

/-- Centering and reduction change the scaled fiber by at most twice the approximation error. -/
theorem fiber_error (q : L × L) (hq : q ≠ 0) (x : w.W.M.F)
    (hd : dist (((D.cur.k : ℝ≥0))⁻¹ • (D.cur.D.divisorFiltration.evaluationFiber q).centerBySlopeMoment) (D.shearProfileData.MatchesOrbitActivity.toNNReal • x) ≤ g.β / sc.T ^ 9) :
    dist ((w.res p).reduceFiltration ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.divisorFiltration.evaluationFiber q))
      (D.shearProfileData.MatchesOrbitActivity.toNNReal • w.reduceFiltration p x) ≤ D.shearProfileData.MatchesOrbitActivity * (2 / sc.T ^ 9) ∧
    |radialNorm (D.cur.D.divisorFiltration.evaluationFiber q) / (D.cur.k * D.shearProfileData.MatchesOrbitActivity) -
      radialNorm (w.reduceFiltration p x)| ≤ 2 / sc.T ^ 9 := by
  have hk := D.index_pos
  have hβ := g.base_scale_pos
  have hA := D.activity_pos
  have ht : 1 ≤ sc.T := by linarith [sc.hundred_le_scale]
  set f := D.cur.D.divisorFiltration.evaluationFiber q
  have hcenter : dist ((D.cur.k : ℝ≥0)⁻¹ • f) ((D.cur.k : ℝ≥0)⁻¹ • f.centerBySlopeMoment) ≤ g.β / sc.T ^ 100 := by
    rw [dist_scale_cone_points, dist_comm, IsGridStep.dist_centered_eq_abs_mean, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_le_iff₀ hk, ← mul_div_assoc]
    exact D.cur.mean q hq
  have hbound : g.β / sc.T ^ 100 + g.β / sc.T ^ 9 ≤ D.shearProfileData.MatchesOrbitActivity * (2 / sc.T ^ 9) := by
    rw [show (2 : ℝ) / sc.T ^ 9 = 1 / sc.T ^ 9 + 1 / sc.T ^ 9 by ring, mul_add, ← mul_div_assoc, mul_one]
    have := D.shearProfileData.beta_le_scale
    gcongr
    norm_num
  have hr := ((w.res p).dist_reduce_filtration_le _ _).trans (((dist_triangle _ _ _).trans (add_le_add hcenter hd)).trans hbound)
  rw [(w.res p).reduceFiltration_box_eq D.shearProfileData.MatchesOrbitActivity.toNNReal] at hr
  refine ⟨hr, ?_⟩
  have h := (abs_dist_sub_le _ _ 0).trans hr
  change |radialNorm _ - radialNorm _| ≤ _ at h
  rw [((w.res p).reduceFiltration_mean_eq _).2, radial_norm_smul, radial_norm_smul, NNReal.coe_inv,
    NNReal.coe_natCast, inv_mul_eq_div, Real.coe_toNNReal _ hA.le] at h
  rw [← div_div, div_sub' hA.ne', abs_div, abs_of_pos hA, div_le_iff₀ hA, mul_comm (2 / _)]
  exact h

theorem order_bound (v : C) (n : ℕ) :
    (w.res p).integratedReductionOrder D.cur.D.divisorFiltration (D.toRealCoordinates v) n ≤
      (D.shearProfileData.MatchesOrbitActivity / sc.T ^ 9) ^ 2 * D.cur.k / 2 := by
  have ht := sc.hundred_le_scale
  have ht0 : 0 < sc.T := by linarith
  have hβ := g.base_scale_pos
  refine (D.ord v n).trans ?_
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
  calc
    _ = g.β ^ 2 * (2 * sc.T ^ 58) := by ring
    _ ≤ D.shearProfileData.MatchesOrbitActivity ^ 2 * (sc.T ^ 2 * sc.T ^ 58) := by
      have := D.shearProfileData.beta_le_scale
      gcongr
      nlinarith
    _ ≤ _ := by rw [← pow_add]; gcongr; exact D.scale_pow_sixty_le_index

/-- A filtration matching the lifted shear profile lies within the prescribed distance of the corresponding reduced residue fiber. -/
theorem dist_residue_fiber_le_of_shear (u : 𝓞 L) (hu : ∀ v', D.shearProfileData.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.shearProfileData.τ • u) = p.1.ι (D.shearProfileData.τ • D.ul v)) (V₀ : DigitSampleSpace → 𝓞 L) (hOpenNeighborhood : Loc V₀)
    (hpr : uniformEventProb (fun o ↦ V₀ o ≠ D.shearProfileData.V none o + u * D.shearProfileData.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.HasCenteredDigitBoxLift sc D.shearProfileData.a (fun α ↦ α.elim V₀ fun γ ↦ w.liftBasisVariable 1 (D.shearProfileData.U γ)) x) :
    dist (D.normalizedLocalDivisor.evaluationFiber (D.toRealCoordinates v)) (w.reduceFiltration p x) ≤ D.localProfileTolerance := by
  have hA := D.activity_pos
  have hT : 0 < sc.T := by linarith [sc.hundred_le_scale]
  have hk := D.index_pos
  have hdist := ((w.res p).reduced_fiber_dist_sq_le_twice_order D.cur.D D.two_le_current_index (fun v' ↦ (D.cur.hR v').le) (shear_det _)
    (D.map_shear_eq_residue_matrix u v huv) (D.shear_direction_off_current_nodes u hu) (le_refl (2 * (D.shearProfileData.R₀ + 3)))).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (D.order_bound v _) zero_le_two) hk.le)
  rw [mul_div_cancel₀ _ two_ne_zero, mul_div_cancel_right₀ _ hk.ne', dist_comm] at hdist
  have he := (D.fiber_error _ (by simp) x (D.cur.approx_at_finite_point u hu hh V₀ hOpenNeighborhood hpr x hx)).1
  rw [← D.matrix_direction_eq_shear_pair u] at he
  have h := (dist_triangle _ _ _).trans (add_le_add (le_of_sq_le_sq hdist (by positivity)) he)
  rw [normalizedLocalDivisor, SubspaceReduction.normalized_frobenius_divisor_eval, show PolynomialFiltrations.toRealCoordinates (D.toRealCoordinates v) = firstRowKernelVector (projectiveChartMatrix (D.toRealCoordinates v)) by simp [toRealCoordinates, PolynomialFiltrations.toRealCoordinates, firstRowKernelVector, projectiveChartMatrix], mul_inv,
    mul_comm, mul_smul, ← inv_smul_smul₀ (Real.toNNReal_pos.mpr hA).ne' (w.reduceFiltration p x), dist_scale_cone_points, NNReal.coe_inv,
    Real.coe_toNNReal _ hA.le, inv_mul_le_iff₀ hA]
  refine h.trans ?_
  rw [localProfileTolerance, zpow_neg, zpow_ofNat, div_eq_mul_inv, div_eq_mul_inv]
  nlinarith [mul_pos hA (inv_pos.mpr (pow_pos hT 9))]

/-- The scaled squared norm of a reduced shear filtration is bounded by its residue slope pairing plus the explicit error. -/
theorem norm_sq_le_residue_slope_add_error (u : 𝓞 L) (hu : ∀ v', D.shearProfileData.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.shearProfileData.τ • u) = p.1.ι (D.shearProfileData.τ • D.ul v)) (V₀ : DigitSampleSpace → 𝓞 L) (hOpenNeighborhood : Loc V₀)
    (hpr : uniformEventProb (fun o ↦ V₀ o ≠ D.shearProfileData.V none o + u * D.shearProfileData.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.HasCenteredDigitBoxLift sc D.shearProfileData.a (fun α ↦ α.elim V₀ fun γ ↦ w.liftBasisVariable 1 (D.shearProfileData.U γ)) x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.shearProfileData.MatchesOrbitActivity) :
    t * radialNorm (w.reduceFiltration p x) ^ 2 - t * (radialNorm (w.reduceFiltration p x) + 1) * sc.T ^ (-8 : ℤ) ≤ CompletedFamilyFiltration.asymptoticJetPairing (D.toRealCoordinates v) (t • w.reduceFiltration p x) D.normalizedLocalDivisor := by
  have hA := D.activity_pos
  have hk := D.index_pos
  have ha := Real.coe_toNNReal _ hA.le
  have hq := D.shear_direction_off_current_nodes u hu
  obtain ⟨he, hr⟩ := D.fiber_error _ (by simp) x (D.cur.approx_at_finite_point u hu hh V₀ hOpenNeighborhood hpr x hx)
  rw [← D.matrix_direction_eq_shear_pair u] at he hr
  refine le_trans ?_ ((w.res p).slope_ge_of_reduced_fiber_approx D.cur.D D.two_le_current_index (fun v' ↦ (D.cur.hR v').le)
    _ (shear_det _) (D.map_shear_eq_residue_matrix u v huv) hq (le_refl _) (D.order_bound v _) he (by rwa [← NNReal.coe_le_coe, ha]))
  rw [(w.res p).frobenius_divisor_radial_norm_eq _ hq.1, ha, mul_assoc, ← mul_sub, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((square_bounds sc.hundred_le_scale (radial_norm_nonneg _) hr).2.trans_eq (by field_simp)) t.2

theorem total_side_profile_mass_eq_scale_mul : sumLogTotalValuation sc.n D.shearProfileData.b = D.shearProfileData.MatchesOrbitActivity * (D.baseAndLeftProfileMass + D.distinguishedProfileMass) := by
  simp only [sumLogTotalValuation, scaled_profile_mass_eq_scale_mul, ← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
  simp only [baseAndLeftProfileMass, baseProfileMass, distinguishedProfileMass, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
  ring

/-- The squared norm of the block for the three sample coordinates is at most three times the scale. -/
theorem joint_block_norm_sq_le_three_scale (B : DigitBlock) (hB : B.Is fun o ↦ (D.shearProfileData.X o, D.shearProfileData.T₀ o, D.Y o)) :
    radialNorm (B.top w.W) ^ 2 ≤ 3 * sc.T := by
  have hT := sc.hundred_le_scale
  have hTop : B.top w.W = kernelPartitionFiltration w.W (fun o ↦ (D.shearProfileData.X o, D.shearProfileData.T₀ o, D.Y o)) := by
    rw [kernelPartitionFiltration, hB]
    rfl
  rw [hTop, norm_sq_partitionFiltration hB.localExpansion]
  refine (entropy_le_log_fintype_card hB.localExpansion).trans ?_
  rw [Fintype.card_prod, Fintype.card_prod, w.card_modular_basis_coordinates, w.card_modular_basis_coordinates]
  rcases Nat.eq_zero_or_pos (Fintype.card FirstLabelType) with h0 | h0
  · rw [h0]
    simp only [zero_mul, mul_zero, Nat.cast_zero, Real.log_zero]
    linarith
  · have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hQ : (0 : ℝ) < coordinateModuli (.inr ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hΘ : (0 : ℝ) < Fintype.card FirstLabelType := by exact_mod_cast h0
    push_cast
    rw [Real.log_mul (pow_pos hN _).ne' (mul_pos hΘ (pow_pos hQ _)).ne',
      Real.log_mul hΘ.ne' (pow_pos hQ _).ne', Real.log_pow, Real.log_pow]
    linarith [D.shearProfileData.base_modulus_N_bounds.2, (D.shearProfileData.coord_modulus_bounds (.inr ())).2, (Real.log_le_iff_le_exp hΘ).2 D.shearProfileData.card_T0_le_exp]

/-- The pairing with the constant lift of the reduced dual block is bounded below by the negative side mass minus the normalized error. -/
theorem neg_side_mass_le_dual_block_pairing (B : DigitBlock) (hB : B.Is fun o ↦ (D.shearProfileData.X o, D.shearProfileData.T₀ o, D.Y o)) :
    -(D.baseAndLeftProfileMass + D.distinguishedProfileMass) - D.o / (g.β * sc.T ^ 2) ≤
      conePairing D.normalizedLocalDivisor (CompletedFamilyFiltration.constantLift (primeClosureFrobeniusAction p.1.P) (w.reduceFiltration p (B.negateInput w.W))) := by
  have hβ := g.base_scale_pos
  have hT := sc.hundred_le_scale
  have hA := D.activity_pos
  have hip := (w.res p).normalized_sum_pairing_le_frob_constant D.cur.D D.cur.k D.shearProfileData.MatchesOrbitActivity.toNNReal (B.negateInput w.W)
  rw [Real.coe_toNNReal _ hA.le] at hip
  refine le_trans ?_ hip
  rw [le_div_iff₀ (mul_pos D.index_pos hA)]
  refine le_trans ?_ (D.cur.neg B (D.joint_block_norm_sq_le_three_scale B hB))
  rw [D.total_side_profile_mass_eq_scale_mul]
  obtain ⟨he, hb⟩ := err_bounds D
  have h4 : D.cur.err / (g.β * sc.T ^ 2) ≤ D.o / (g.β * sc.T ^ 2) * (D.cur.k * D.shearProfileData.MatchesOrbitActivity) := by
    rw [div_mul_eq_mul_div]
    gcongr
    linarith [show 0 ≤ g.β ^ 2 * sc.T ^ 40 by positivity]
  linarith

/-- Proximity to a normalized source fiber yields the reduced section's squared-norm bound with an explicit error. -/
theorem reduced_norm_sq_le_of_fiber_dist (q : L × L) (hq : q ≠ 0) (x : w.W.M.F)
    (hd : dist (((D.cur.k : ℝ≥0))⁻¹ • (D.cur.D.divisorFiltration.evaluationFiber q).centerBySlopeMoment) (D.shearProfileData.MatchesOrbitActivity.toNNReal • x) ≤ g.β / sc.T ^ 9) :
    radialNorm D.normalizedLocalDivisor ^ 2 ≤ radialNorm (w.reduceFiltration p x) ^ 2 + (radialNorm (w.reduceFiltration p x) + 1) * sc.T ^ (-8 : ℤ) := by
  rw [normalizedLocalDivisor, SubspaceReduction.normalized_frobenius_divisor_norm,
    (w.res p).frobenius_divisor_radial_norm_eq _ hq, Real.coe_toNNReal _ D.activity_pos.le]
  have he := (D.fiber_error q hq x hd).2
  exact (square_bounds sc.hundred_le_scale (radial_norm_nonneg _) he).1

theorem reduced_norm_sq_le_of_shear_profile (u : 𝓞 L) (hu : ∀ v', D.shearProfileData.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (V₀ : DigitSampleSpace → 𝓞 L) (hOpenNeighborhood : Loc V₀)
    (hpr : uniformEventProb (fun o ↦ V₀ o ≠ D.shearProfileData.V none o + u * D.shearProfileData.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.HasCenteredDigitBoxLift sc D.shearProfileData.a (fun α ↦ α.elim V₀ fun γ ↦ w.liftBasisVariable 1 (D.shearProfileData.U γ)) x) :
    radialNorm D.normalizedLocalDivisor ^ 2 ≤ radialNorm (w.reduceFiltration p x) ^ 2 + (radialNorm (w.reduceFiltration p x) + 1) * sc.T ^ (-8 : ℤ) := by
  exact D.reduced_norm_sq_le_of_fiber_dist _ (by simp) x (D.cur.approx_at_finite_point u hu hh V₀ hOpenNeighborhood hpr x hx)

/-- A filtration realizing the swapped profile bounds the squared norm of the normalized reduced section up to the explicit error. -/
theorem reduced_norm_sq_le_of_swapped_profile (x : w.W.M.F)
    (hx : w.HasCenteredDigitBoxLift sc (D.shearProfileData.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.shearProfileData.τ) (some (.inr ()), D.shearProfileData.τ)) D.shearProfileData.V x) :
    radialNorm D.normalizedLocalDivisor ^ 2 ≤ radialNorm (w.reduceFiltration p x) ^ 2 + (radialNorm (w.reduceFiltration p x) + 1) * sc.T ^ (-8 : ℤ) := by
  exact D.reduced_norm_sq_le_of_fiber_dist _ (by simp) x (D.cur.approx_at_infty x hx)

end ResidueSlopeData

/-- For sufficiently large exponents, constructs residue slope data with the prescribed profile, exceptional set, window, and representatives. -/
theorem exists_residue_slope_data (hH : HasStepDigitPatternLifts L) : ∃ c₂ : ℕ, 1000 ≤ c₂ ∧ ∀ c : ℕ, c₂ ≤ c →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral), w.HasAccurateFieldWindow c sc g →
    ∀ (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀] (FirstLabelType SecondLabelType : Type) [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType]
      [DecidableEq SecondLabelType] (N : ℕ) [NeZero N] (coordinateModuli : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (coordinateModuli γ)]
      (shearProfileData : SingleShearTransferDatum w sc g c σ₀ Unit FirstLabelType SecondLabelType N coordinateModuli) (F : Finset (𝓞 L)), F.card ≤ 2 →
    ∀ (p : LiftedFiltration L) (lo hi : ℝ), g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 → shearProfileData.HasCompatibleProfile lo hi →
    ∀ (C : Type) [Fintype C] [DecidableEq C], hi / lo ≤ Fintype.card C * (1 - 1 / sc.T) →
    ∀ (c₀ : C) (ul : C → 𝓞 L), ul c₀ = 0 → Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C →
      (Fintype.card C : ℝ) ≤ sc.T → Function.Injective (fun v ↦ p.1.ι (shearProfileData.τ • ul v)) →
      (∀ v (m : ℤ), m < 0 → shearProfileData.τ • ul v ≠ (m : 𝓞 L)) → (∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62) →
    ∃ D : ResidueSlopeData w sc g c σ₀ FirstLabelType SecondLabelType N coordinateModuli C p,
      D.shearProfileData = shearProfileData ∧ D.F = F ∧ D.lo = lo ∧ D.hi = hi ∧ D.c₀ = c₀ ∧ D.ul = ul := by
  obtain ⟨c₁, hc₁⟩ := large_interpolation hH
  obtain ⟨c₃, hc₃⟩ := ModularShearBounds.exists_shear_wrap_prob_le_inv_pow (L := L)
  refine ⟨1000 + c₁ + c₃, by omega, ?_⟩
  intro c hc w sc g scale_capacity_bound σ₀ _ _ FirstLabelType SecondLabelType _ _ _ _ N _ coordinateModuli _ shearProfileData F hF p lo hi hScalePowLeLo hlh hhi hCharacterizingCondition C _ _ hScaledWidthPowerLeLo c₀ ul hZeroRepresentative
    hcard hExponentLeT hinj hneg hHouseEstimate
  obtain ⟨P⟩ := hc₁ (by omega) scale_capacity_bound shearProfileData F hF

  haveI : Nonempty C := ⟨c₀⟩
  have hoff : ∀ v v', shearProfileData.τ • ul v ≠ ((P.cN v' : ℤ) : 𝓞 L) := fun v v' ↦
    hneg v _ (by have := (P.nodes_in_neg_interval v').2; omega)
  exact ⟨⟨shearProfileData, scale_capacity_bound, by omega, F, P, lo, hi, hScalePowLeLo, hlh, hhi, hCharacterizingCondition, hScaledWidthPowerLeLo, c₀, ul, hZeroRepresentative, hcard, hExponentLeT, hinj, hoff,
    hHouseEstimate, integrated_order_le_beta_sq_pow40 P (by omega) scale_capacity_bound p hExponentLeT ul hinj hoff
    hHouseEstimate (fun v ↦ hc₃ c (by omega) w sc g scale_capacity_bound σ₀ Unit FirstLabelType SecondLabelType N coordinateModuli shearProfileData (ul v) (hHouseEstimate v)) hScalePowLeLo hlh hhi hCharacterizingCondition hScaledWidthPowerLeLo⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

open ShuktaAnalysis

namespace CoordinateContraction

variable {ν : Type} [Fintype ν] [DecidableEq ν]

abbrev RemainingCoordinates (x y : ν) : Type := {γ : ν // γ ≠ x ∧ γ ≠ y}

def sourceOfTag (x y : ν) (hxy : x ≠ y) : Option (RemainingCoordinates x y ⊕ Unit) ≃ ν where
  toFun := fun i ↦ i.elim x (Sum.elim Subtype.val fun _ ↦ y)
  invFun := fun γ ↦ if h : γ = x then none else if h' : γ = y then some (.inr ()) else some (.inl ⟨γ, h, h'⟩)
  left_inv := by
    rintro (_ | (⟨γ, h, h'⟩ | ⟨⟩))
    · simp
    · simp [h, h']
    · simp [hxy.symm]
  right_inv := by
    intro γ
    by_cases h : γ = x
    · simp [h]
    · by_cases h' : γ = y
      · subst h'; simp [hxy.symm]
      · simp [h, h']

abbrev contractedSideFactor (coordinateModuli : ν → ℕ) (x y : ν) : RemainingCoordinates x y ⊕ Unit → ℕ := Sum.elim (fun γ ↦ coordinateModuli γ.1) fun _ ↦ coordinateModuli y

instance contracted_side_factor_ne_zero (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)] (x y : ν) : ∀ i, NeZero (contractedSideFactor coordinateModuli x y i)
  | .inl γ => inferInstanceAs (NeZero (coordinateModuli γ.1))
  | .inr _ => inferInstanceAs (NeZero (coordinateModuli y))

/-- The dependent product of modular coordinate spaces indexed by the coordinates other than the two selected ones. -/
abbrev OtherModularCoordinates (w : ShuktaAnalyticData L) (coordinateModuli : ν → ℕ) (x y : ν) : Type := ∀ γ : RemainingCoordinates x y, modularBasisCoordinates w.D (coordinateModuli γ.1)

variable {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {g : IsScaledIntegral} {coordinateModuli : ν → ℕ} [∀ γ, NeZero (coordinateModuli γ)]

/-- Specifies that a contracted profile has the prescribed samples, automorphism, scale, and reindexed weights. -/
def IsContractedProfile {c : ℕ} (x y : ν) (hxy : x ≠ y) (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (τ : L ≃ₐ[ℚ] L) (MatchesOrbitActivity : ℝ)
    (shearProfileData : SingleShearTransferDatum w sc g c (RemainingCoordinates x y) Unit (OtherModularCoordinates w coordinateModuli x y) (modularBasisCoordinates w.D (coordinateModuli y)) (coordinateModuli x) (contractedSideFactor coordinateModuli x y)) :
    Prop :=
  shearProfileData.τ = τ ∧ shearProfileData.MatchesOrbitActivity = MatchesOrbitActivity ∧ shearProfileData.X = X x ∧ (shearProfileData.T₀ = fun o (γ : RemainingCoordinates x y) ↦ X γ.1 o) ∧ shearProfileData.T₁ = X y ∧
    shearProfileData.U (.inr ()) = X y ∧ (∀ γ, shearProfileData.U (.inl γ) = X γ.1) ∧ ∀ i, shearProfileData.a i = a (sourceOfTag x y hxy i.1, i.2)

open Shukta.DigitFiltrations.DigitProbabilityLemmas

/-- Forms the side sample family from the coordinates outside the selected pair and the second selected coordinate. -/
def contractedSideSamples {w : ShuktaAnalyticData L} {coordinateModuli : ν → ℕ} (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (x y : ν) :
    ∀ i : RemainingCoordinates x y ⊕ Unit, DigitSampleSpace → modularBasisCoordinates w.D (contractedSideFactor coordinateModuli x y i)
  | .inl γ => X γ.1
  | .inr _ => X y

def surjectiveKernelEquiv (w : ShuktaAnalyticData L) (coordinateModuli : ν → ℕ) (x y : ν) (hxy : x ≠ y) :
    (∀ γ, modularBasisCoordinates w.D (coordinateModuli γ)) ≃ modularBasisCoordinates w.D (coordinateModuli x) × OtherModularCoordinates w coordinateModuli x y × modularBasisCoordinates w.D (coordinateModuli y) where
  toFun f := (f x, fun γ ↦ f γ.1, f y)
  invFun u γ := if h : γ = x then h ▸ u.1 else if h' : γ = y then h' ▸ u.2.2 else u.2.1 ⟨γ, h, h'⟩
  left_inv f := by
    funext γ
    by_cases h : γ = x
    · subst h; simp
    · by_cases h' : γ = y
      · subst h'; simp [h]
      · simp [h, h']
  right_inv _ := Prod.ext (by simp) (Prod.ext (funext fun γ ↦ by simp [γ.2.1, γ.2.2]) (by simp [hxy.symm]))

/-- Identifies the product of the other coordinates and the second selected coordinate with the dependent contracted side family. -/
def contractedSideCoordinatesEquiv (w : ShuktaAnalyticData L) (coordinateModuli : ν → ℕ) (x y : ν) :
    OtherModularCoordinates w coordinateModuli x y × modularBasisCoordinates w.D (coordinateModuli y) ≃ ∀ i : RemainingCoordinates x y ⊕ Unit, modularBasisCoordinates w.D (contractedSideFactor coordinateModuli x y i) where
  toFun u := fun
    | .inl γ => u.1 γ
    | .inr _ => u.2
  invFun f := (fun γ ↦ f (.inl γ), f (.inr ()))
  left_inv _ := rfl
  right_inv f := by
    funext i
    rcases i with γ | ⟨⟩ <;> rfl

theorem mul_pow_four_add_two_le_pow_thirty {t : ℝ} (ht : 100 ≤ t) : t * (t ^ 4 + 2) ≤ t ^ 30 := by
  nlinarith [pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ t) (by norm_num : 6 ≤ 30), le_self_pow₀ (by linarith : (1:ℝ) ≤ t) (by norm_num : 5 ≠ 0)]

variable {c₂ cF : ℕ} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The context bounds the integral scale and the basis size and ensures the nonnegativity of the digit base. -/
theorem scale_and_basis_bounds_of_context (K : FrobeniusPrimeContext w c₂ cF sc g comparisonBase σ p κ) :
    1 ≤ g.β ∧ 100 ≤ comparisonBase ∧ comparisonBase ≤ sc.T ∧ (Fintype.card w.D : ℝ) ≤ comparisonBase ∧ 0 ≤ sc.Y := by
  have := K.outer_scale_ge_hundred
  refine ⟨(one_le_pow₀ (by linarith [sc.hundred_le_scale])).trans K.scale_capacity_bound.1.2.2.2.1, this, by rw [K.T_eq]; exact le_self_pow₀ (by linarith) (by norm_num), ?_, by linarith [(ResidueTowerConstruction.lower_le_Y_and_seven_le_Y sc).2]⟩
  have : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
  linarith [K.prime_pow_basis_card_le_scale, pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (p.1.P).2.two_le : (2 : ℝ) ≤ liftedRationalPrime p) (Fintype.card w.D)]

/-- An admissible modulus retains the capacity lower bound at every smaller exponent and satisfies the logarithmic size bound. -/
theorem modulus_bounds_of_admissible (K : FrobeniusPrimeContext w c₂ cF sc g comparisonBase σ p κ) {c : ℕ} (hc : c ≤ cF) {N : ℕ} (hN : K.IsFrobeniusModulus N) :
    sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ N ∧ (Fintype.card w.D : ℝ) * Real.log N ≤ sc.T := by
  obtain ⟨hβ, -, hCorrespondenceTransfer, -, hY⟩ := scale_and_basis_bounds_of_context K
  obtain ⟨-, hn, hY', hT', -⟩ := K.projective_scale_parameters_eq
  obtain ⟨-, hs, hl⟩ := hN
  rw [hn, hY', hT', Real.rpow_natCast] at hs
  exact ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by nlinarith [sc.hundred_le_scale]) hc) (pow_nonneg hY _)).trans hs, hl.trans hCorrespondenceTransfer⟩

/-- Constructs a contracted profile from a jointly uniform sample family with separated moduli and interlacing weights at the distinguished automorphism. -/
theorem exists_contracted_profile (K : FrobeniusPrimeContext w c₂ cF sc g comparisonBase σ p κ) {c : ℕ} (hc : c ≤ cF) (hc₂ : 2 ≤ c)
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hK : K.AreFrobeniusProfilesAdmissible coordinateModuli a) (hν : (Fintype.card ν : ℝ) ≤ comparisonBase ^ 4 + 2)
    {X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)} (hX : IsLocallyUniform fun o γ ↦ X γ o) {x y : ν} (hxy : x ≠ y)
    (hQ : (coordinateModuli y : ℝ) * sc.T ^ c ≤ coordinateModuli x) (τ : L ≃ₐ[ℚ] L) {MatchesOrbitActivity : ℝ} (hWitnessEstimate : g.β ≤ MatchesOrbitActivity) (hScaleUpperBound : MatchesOrbitActivity ≤ g.β * sc.T ^ 2)
    (hint : ∀ m μ, a (y, τ) m μ ≤ a (x, τ) m μ ∧ a (x, τ) (m + 1) μ ≤ a (y, τ) m μ)
    (profile_gap_bounds : ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ MatchesOrbitActivity * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ MatchesOrbitActivity * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ)
    (heq : ∀ τ', τ' ≠ τ → a (x, τ') = a (y, τ')) :
    ∃ shearProfileData : SingleShearTransferDatum w sc g c (RemainingCoordinates x y) Unit (OtherModularCoordinates w coordinateModuli x y) (modularBasisCoordinates w.D (coordinateModuli y)) (coordinateModuli x) (contractedSideFactor coordinateModuli x y),
      IsContractedProfile x y hxy X a τ MatchesOrbitActivity shearProfileData := by
  obtain ⟨hβ, hBaseScaleGeHundred, hCorrespondenceTransfer, hd, hY⟩ := scale_and_basis_bounds_of_context K
  have hT := sc.hundred_le_scale
  have hSideModulusCapacityBounds : ∀ i, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ contractedSideFactor coordinateModuli x y i ∧
      (Fintype.card w.D : ℝ) * Real.log (contractedSideFactor coordinateModuli x y i) ≤ sc.T := by
    rintro (γ | ⟨⟩) <;> exact modulus_bounds_of_admissible K hc (hK.2 _)
  have hW := locally_uniform_comp_equiv hX (surjectiveKernelEquiv w coordinateModuli x y hxy)
  have hU : IsLocallyUniform fun o i ↦ contractedSideSamples X x y i o := by
    convert locally_uniform_comp_equiv (locally_uniform_snd_of_pair (E' := fun o ↦ ((fun γ : RemainingCoordinates x y ↦ X γ.1 o), X y o)) hW) (contractedSideCoordinatesEquiv w coordinateModuli x y) using 2 with o
    funext i
    rcases i with γ | ⟨⟩ <;> rfl
  exact ⟨{
      j := ()
      τ := τ
      card := by
        rw [Fintype.card_congr (sourceOfTag x y hxy), K.T_eq]
        exact (mul_le_mul hd hν (Nat.cast_nonneg _) (by linarith)).trans (mul_pow_four_add_two_le_pow_thirty hBaseScaleGeHundred)
      a := fun i ↦ a (sourceOfTag x y hxy i.1, i.2)
      prefixAggregate := fun _ ↦ (hK.1 _).1
      is_step_profile := fun _ ↦ (hK.1 _).2.1
      le_one := fun _ ↦ (hK.1 _).2.2
      MatchesOrbitActivity := MatchesOrbitActivity
      beta_le_scale := hWitnessEstimate
      scale_le_beta_mul_sq := hScaleUpperBound
      int := hint
      scaledMidpointDistance := profile_gap_bounds
      eq := heq
      X := X x
      T₀ := fun o γ ↦ X γ.1 o
      T₁ := X y
      card_T0_le_exp := by
        rw [Fintype.card_pi]
        push_cast
        refine le_trans (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun γ _ ↦ modular_card_le_exp_of_log_bound (hK.2 γ.1).2.2) ?_
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul, Real.exp_le_exp, K.T_eq]
        linarith [mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hν : (Fintype.card (RemainingCoordinates x y) : ℝ) ≤ _) (by linarith : (0 : ℝ) ≤ comparisonBase),
          mul_pow_four_add_two_le_pow_thirty hBaseScaleGeHundred]
      card_T1_le_exp := (modular_card_le_exp_of_log_bound (hK.2 y).2.2).trans (Real.exp_le_exp.mpr hCorrespondenceTransfer)
      unitIntervalMeasure := hW
      U := contractedSideSamples X x y
      uniform_coord_U := (locally_uniform_pi_iff.mp hU).1
      inl_factors_through_T0 := fun γ _ _ h ↦ congrFun h γ
      inr_factors_through_T1 := fun _ _ _ h ↦ h
      coord_modulus_bounds := hSideModulusCapacityBounds
      exists_residue_pattern_U := by
        intro P hP
        have hPs := K.scale_capacity_bound.2.2.1.2.1 (Finset.mem_coe.mpr hP)
        set B : ℝ := g.β * sc.T with hFirstTermDef
        have hB : 100 ≤ B := by nlinarith
        set M : ℕ := ⌊B ^ 2⌋₊
        have hM1 : B ^ 2 - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
        have hM2 : (M : ℝ) ≤ B ^ 2 := Nat.floor_le (sq_nonneg _)
        have hStepMulWidthPos : (0 : ℝ) < M := by nlinarith
        have hPrimePowerComparison : (0 : ℝ) < ((P : ℕ) : ℝ) ^ sc.n := pow_pos (by exact_mod_cast P.2.pos) _
        obtain ⟨E, hE⟩ := w.exists_uniform_galois_digit_reductions hPs sc.n (q := contractedSideFactor coordinateModuli x y) ((P : ℕ) ^ sc.n * M)
          (Nat.le_mul_of_pos_right _ (by exact_mod_cast hStepMulWidthPos))
          (fun i ↦ by
            exact_mod_cast (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (sc.has_bounded_filtration_support P hP).2 _)
                (hM2.trans (pow_le_pow_right₀ (by linarith) hc₂)) hStepMulWidthPos.le (pow_nonneg hY _) : ((P : ℕ) : ℝ) ^ sc.n * M ≤ sc.Y ^ sc.n * B ^ c).trans (hSideModulusCapacityBounds i).1)
          (contractedSideSamples X x y) hU
        refine ⟨E, hE.1, fun α τ' ↦ (hE.2 α τ').trans ?_⟩
        have hτ := K.scale_capacity_bound.1.1.2
        push_cast
        rw [mul_comm (Fintype.card w.D : ℝ), mul_div_mul_left _ _ hPrimePowerComparison.ne',
          div_le_div_iff₀ hStepMulWidthPos (by norm_num)]
        have : g.β⁻¹ * (B ^ 2 / 2) = g.β * sc.T ^ 2 / 2 := by
          rw [hFirstTermDef]; field_simp
        exact (by rw [this]; nlinarith : (Fintype.card w.D : ℝ) * 4 ≤ g.β⁻¹ * (B ^ 2 / 2)).trans (mul_le_mul hτ (by nlinarith) (by positivity) ((inv_nonneg.2 (by linarith)).trans hτ))
      base_modulus_N_bounds := ⟨hQ, (modulus_bounds_of_admissible K hc (hK.2 x)).2⟩ }, rfl, rfl, rfl, rfl, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable {c : ℕ} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)} {x y : ν} {hxy : x ≠ y}
  {τ : L ≃ₐ[ℚ] L} {MatchesOrbitActivity : ℝ}
  {shearProfileData : SingleShearTransferDatum w sc g c (RemainingCoordinates x y) Unit (OtherModularCoordinates w coordinateModuli x y) (modularBasisCoordinates w.D (coordinateModuli y)) (coordinateModuli x) (contractedSideFactor coordinateModuli x y)}

private theorem realizes_of_heq (K : FrobeniusPrimeContext w c₂ cF sc g comparisonBase σ p κ)
    (hFiberWitnessBounds : IsContractedProfile x y hxy X a τ MatchesOrbitActivity shearProfileData) {updatedModuli : ν → ℕ} [∀ γ, NeZero (updatedModuli γ)] (hK' : K.AreFrobeniusProfilesAdmissible updatedModuli a)
    (hQ : ∀ γ, γ ≠ x → updatedModuli γ = coordinateModuli γ) {o : ℝ} (Λ' : w.GradedSubspaceFamily sc ν updatedModuli a o) (X' : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (updatedModuli γ))
    (hX' : ∀ γ, IsLocallyUniform (X' γ)) (hSourceFamilyCompatible : ∀ γ, γ ≠ x → HEq (X' γ) (X γ)) :
    w.HasCenteredDigitBoxLift sc shearProfileData.a (fun α ↦ α.elim (w.liftBasisVariable 1 (X' x)) fun γ ↦ w.liftBasisVariable 1 (shearProfileData.U γ)) (Λ'.toRealCoordinates X') := by
  have h := ShuktaAnalyticData.HasCenteredDigitBoxLift.of_reindexing w K.scale_capacity_bound.2.2.1.2.1 (sourceOfTag x y hxy).symm (fun i ↦ (hK'.1 i).1) (Λ'.realization_is_near_minimizer hX')
  obtain ⟨-, -, -, -, -, hUy, hUniformStageMarginals, ha⟩ := hFiberWitnessBounds
  have hl {q q' : ℕ} (h : q = q') {A : DigitSampleSpace → modularBasisCoordinates w.D q} {B : DigitSampleSpace → modularBasisCoordinates w.D q'} (hAB : HEq A B) :
      w.liftBasisVariable 1 A = w.liftBasisVariable 1 B := by
    subst h
    rw [eq_of_heq hAB]
  have hV : (fun α : Option (RemainingCoordinates x y ⊕ Unit) ↦ α.elim (w.liftBasisVariable 1 (X' x)) fun γ ↦ w.liftBasisVariable 1 (shearProfileData.U γ)) =
      fun β ↦ w.liftBasisVariable 1 (X' ((sourceOfTag x y hxy).symm.symm β)) := by
    funext β
    rcases β with _ | (γ | ⟨⟩)
    · rfl
    · exact (congrArg (w.liftBasisVariable 1) (hUniformStageMarginals γ)).trans (hl (hQ γ.1 γ.2.1) (hSourceFamilyCompatible γ.1 γ.2.1)).symm
    · exact (congrArg (w.liftBasisVariable 1) hUy).trans (hl (hQ y hxy.symm) (hSourceFamilyCompatible y hxy.symm)).symm
  rwa [funext ha, hV]

/-- Updating the first selected sample in a weight realization yields a realization of the contracted profile with the updated base sample. -/
theorem realizes_contracted_profile_of_update (K : FrobeniusPrimeContext w c₂ cF sc g comparisonBase σ p κ) (hK : K.AreFrobeniusProfilesAdmissible coordinateModuli a) (hX : IsLocallyUniform fun o γ ↦ X γ o)
    (hFiberWitnessBounds : IsContractedProfile x y hxy X a τ MatchesOrbitActivity shearProfileData) {o : ℝ} (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a o) (X' : DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli x)) (hX' : IsLocallyUniform X') :
    w.HasCenteredDigitBoxLift sc shearProfileData.a (fun α ↦ α.elim (w.liftBasisVariable 1 X') fun γ ↦ w.liftBasisVariable 1 (shearProfileData.U γ))
      (Λ.toRealCoordinates (Function.update X x X')) := by
  have hU : ∀ γ, IsLocallyUniform (Function.update X x X' γ) := by
    intro γ
    by_cases h : γ = x
    · subst h; simpa using hX'
    · rw [Function.update_of_ne h]; exact (locally_uniform_pi_iff.mp hX).1 γ
  simpa using realizes_of_heq K hFiberWitnessBounds hK (fun _ _ ↦ rfl) Λ _ hU fun γ h ↦ heq_of_eq (Function.update_of_ne h _ _)

open scoped Classical in
/-- Swapping the two selected weights at the distinguished automorphism realizes the corresponding swap in the contracted profile. -/
theorem realizes_contracted_profile_of_swap (K : FrobeniusPrimeContext w c₂ cF sc g comparisonBase σ p κ) (hK : K.AreFrobeniusProfilesAdmissible coordinateModuli a) (hX : IsLocallyUniform fun o γ ↦ X γ o)
    (hFiberWitnessBounds : IsContractedProfile x y hxy X a τ MatchesOrbitActivity shearProfileData) {a' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (ha' : a' = a ∘ Equiv.swap (x, τ) (y, τ)) {o' : ℝ} (Λ' : w.GradedSubspaceFamily sc ν coordinateModuli a' o') :
    w.HasCenteredDigitBoxLift sc (shearProfileData.a ∘ Equiv.swap (none, τ) (some (.inr ()), τ)) shearProfileData.V (Λ'.toRealCoordinates X) := by
  obtain ⟨-, -, hWitnessImageOrBound, -, -, hUpperProfileEntry, hUpperStepLeLambda, hFactorAdmissibility⟩ := hFiberWitnessBounds
  have hs : ∀ i, IsBoundedDecreasingDigitProfile sc.n (a' i) := by
    subst ha'; intro i; exact (hK.1 _).1
  have h2 := ShuktaAnalyticData.HasCenteredDigitBoxLift.of_reindexing w K.scale_capacity_bound.2.2.1.prime_support_in_coordinates (sourceOfTag x y hxy).symm hs (Λ'.realization_is_near_minimizer (locally_uniform_pi_iff.mp hX).1)
  simp only [Equiv.symm_symm] at h2
  have hV : shearProfileData.V = fun β ↦ w.liftBasisVariable 1 (X (sourceOfTag x y hxy β)) := by
    funext α
    rcases α with _ | γ | ⟨⟩ <;> simp [SingleShearTransferDatum.V, sourceOfTag, hWitnessImageOrBound, hUpperStepLeLambda, hUpperProfileEntry]
  have hinj : Function.Injective
      (fun j : Option (RemainingCoordinates x y ⊕ Unit) × (L ≃ₐ[ℚ] L) ↦ (sourceOfTag x y hxy j.1, j.2)) := by
    rintro ⟨j₁, j₂⟩ ⟨k₁, k₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext ((sourceOfTag x y hxy).injective h.1) h.2
  have ha : shearProfileData.a ∘ Equiv.swap (none, τ) (some (.inr ()), τ) = fun i ↦ a' (sourceOfTag x y hxy i.1, i.2) := by
    subst ha'
    exact funext fun i ↦ (hFactorAdmissibility _).trans (congrArg a (hinj.map_swap (none, τ) (some (.inr ()), τ) i))
  rwa [ha, hV]

theorem contracted_base_mass_eq_source_mass (hFiberWitnessBounds : IsContractedProfile x y hxy X a τ MatchesOrbitActivity shearProfileData) :
    ∑ τ', logTotalValuation sc.n (shearProfileData.a (none, τ')) = ShuktaAnalyticData.galoisProfileMass sc a x := by
  simp [hFiberWitnessBounds.2.2.2.2.2.2.2, sourceOfTag, ShuktaAnalyticData.galoisProfileMass]

theorem contracted_right_mass_eq_target_mass (hFiberWitnessBounds : IsContractedProfile x y hxy X a τ MatchesOrbitActivity shearProfileData) :
    ∑ τ', logTotalValuation sc.n (shearProfileData.a (some (.inr ()), τ')) = ShuktaAnalyticData.galoisProfileMass sc a y := by
  simp [hFiberWitnessBounds.2.2.2.2.2.2.2, sourceOfTag, ShuktaAnalyticData.galoisProfileMass]

/-- The mass of the remaining contracted coordinates equals the original mass summed over all indices except the selected pair. -/
theorem other_profile_mass_eq_sum_erase_pair (hFiberWitnessBounds : IsContractedProfile x y hxy X a τ MatchesOrbitActivity shearProfileData) :
    ∑ γ : RemainingCoordinates x y, ∑ τ', logTotalValuation sc.n (shearProfileData.a (some (.inl γ), τ')) =
      ∑ γ ∈ (Finset.univ.erase x).erase y, ShuktaAnalyticData.galoisProfileMass sc a γ := by
  rw [Finset.sum_subtype ((Finset.univ.erase x).erase y) (p := fun γ ↦ γ ≠ x ∧ γ ≠ y)
    (by intro γ; simp [and_comm])]
  · simp [hFiberWitnessBounds.2.2.2.2.2.2.2, sourceOfTag, ShuktaAnalyticData.galoisProfileMass]
  · infer_instance

variable {lo hi : ℝ}

private theorem window_bounds (h : IsProfileDropAtAutomorphism (g := g) a x y τ lo hi) :
    WindowBounds (a (x, τ)) (a (y, τ)) lo hi := by
  obtain ⟨A, B, hA, hB, -, hφ, hD⟩ := h
  rw [hA, hB]
  exact step_bounds hφ fun i _ ↦ hD i

theorem interlacing_of_step_window (h : IsProfileDropAtAutomorphism (g := g) a x y τ lo hi) :
    ∀ m μ, a (y, τ) m μ ≤ a (x, τ) m μ ∧ a (x, τ) (m + 1) μ ≤ a (y, τ) m μ := fun m μ ↦ (window_bounds h μ).1 m

theorem weights_eq_off_aut_of_step_window (h : IsProfileDropAtAutomorphism (g := g) a x y τ lo hi) : ∀ τ', τ' ≠ τ → a (x, τ') = a (y, τ') := by
  obtain ⟨A, B, hA, hB, hBA, -, -⟩ := h
  intro τ' hτ'
  rw [hA, hB, hBA τ' hτ']

/-- A step window supplies the pointwise bounds on nonzero scaled differences between the selected weights. -/
theorem weight_gap_bounds_of_step_window (h : IsProfileDropAtAutomorphism (g := g) a x y τ lo hi) (hT : 1 ≤ sc.T) (hlo : g.β ≤ lo) (hWitnessEstimate : g.β ≤ MatchesOrbitActivity)
    (hScaleUpperBound : MatchesOrbitActivity ≤ lo ∨ MatchesOrbitActivity = g.β) :
    ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ MatchesOrbitActivity * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ MatchesOrbitActivity * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ := by
  intro m μ hd
  obtain ⟨h1, hw⟩ := gap_at (window_bounds h) hd
  rw [h1, mul_one]
  exact ⟨(div_le_self g.base_scale_pos.le (one_le_pow₀ hT)).trans hWitnessEstimate,
    (hScaleUpperBound.elim id fun e ↦ e.le.trans hlo).trans hw.1.le⟩

/-- The contracted profile inherits the truncation window from the two selected step profiles. -/
theorem contracted_truncation_of_step_window (hFiberWitnessBounds : IsContractedProfile x y hxy X a τ MatchesOrbitActivity shearProfileData) (h : IsProfileDropAtAutomorphism (g := g) a x y τ lo hi) : shearProfileData.HasCompatibleProfile lo hi := by
  intro m μ hd
  simp only [hFiberWitnessBounds.1, hFiberWitnessBounds.2.2.2.2.2.2.2, sourceOfTag] at hd
  have hμ := (gap_at (window_bounds h) hd).2
  exact ⟨hμ.1.le, hμ.2⟩

theorem measurable_evaluation_profile {g : IsScaledIntegral} (S : StepBoxUnion g) (m : ℕ) : Measurable fun μ ↦ (S.prefixAggregate m μ : ℝ) :=
  measurable_coe_nnreal_real.comp (Finset.measurable_sum _ fun i _ ↦ Measurable.ite (.const _) (measurable_const.mul (measurable_one.indicator (by unfold IsScaledIntegral.encodedInput; exact measurableSet_Ioc))) measurable_const)

/-- Bounds the integrated weight difference of the contracted profile by the scale times the upper endpoint of the step window. -/
theorem integral_gap_le_of_contracted_window (hFiberWitnessBounds : IsContractedProfile x y hxy X a τ MatchesOrbitActivity shearProfileData) (h : IsProfileDropAtAutomorphism (g := g) a x y τ lo hi)
    (hlo : 0 ≤ lo ∧ 0 ≤ hi) : shearProfileData.D₁ ≤ shearProfileData.MatchesOrbitActivity * hi := by
  let s := shearProfileData.MatchesOrbitActivity
  have hs : 0 ≤ s := g.base_scale_pos.le.trans shearProfileData.beta_le_scale
  let f (m : ℕ) (μ : ℝ) := s * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ)
  let b := (Set.Ioc lo hi).indicator (fun _ ↦ s)
  have hb : Integrable b := (integrableOn_const (measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  have hb0 : ∀ μ, 0 ≤ b μ := Set.indicator_nonneg fun _ _ ↦ hs
  have bound (μ) : (∀ m, ‖f m μ‖ ≤ b μ) ∧ ∑ m ∈ Finset.range sc.n, f m μ ≤ b μ := by
    obtain ⟨k, hk⟩ := (window_bounds h μ).2
    have key (m) : ‖f m μ‖ ≤ b μ ∧ (m ≠ k → f m μ = 0) := by
      by_cases hd : (a (x, τ) m μ : ℝ) - a (y, τ) m μ = 0
      · simp [f, hd, hb0]
      obtain ⟨rfl, h1, hμ⟩ := hk m hd
      simp [f, b, h1, Set.indicator_of_mem hμ, abs_of_nonneg hs]
    refine ⟨fun m ↦ (key m).1, ?_⟩
    by_cases hmem : k ∈ Finset.range sc.n
    · rw [Finset.sum_eq_single_of_mem k hmem (fun m _ ↦ (key m).2)]
      exact (le_abs_self _).trans (key k).1
    · rw [Finset.sum_eq_zero fun m hm ↦ (key m).2 (by rintro rfl; contradiction)]
      exact hb0 μ
  have hi' (m) : IntegrableOn (f m) (Set.Ioi (0 : ℝ)) := by
    refine Integrable.mono' hb.restrict ?_ (ae_of_all _ fun μ ↦ (bound μ).1 m)
    obtain ⟨A, B, hA, hB, -⟩ := h
    simp only [f, hA, hB]
    exact (measurable_const.mul ((measurable_evaluation_profile _ m).sub (measurable_evaluation_profile _ m))).aestronglyMeasurable
  unfold SingleShearTransferDatum.D₁ profileDiffIntegralSum
  simp only [SingleShearTransferDatum.b, hFiberWitnessBounds.1, hFiberWitnessBounds.2.2.2.2.2.2.2, sourceOfTag, NNReal.coe_mul, Real.coe_toNNReal _ (show 0 ≤ shearProfileData.MatchesOrbitActivity from hs), ← mul_sub]
  change ∑ m ∈ Finset.range sc.n, ∫ μ in Set.Ioi (0 : ℝ), f m μ ≤ s * hi
  rw [← integral_finsetSum _ fun m _ ↦ hi' m]
  refine (integral_mono (integrable_finsetSum _ fun m _ ↦ hi' m) hb.restrict (fun μ ↦ (bound μ).2)).trans ?_
  refine (setIntegral_le_integral hb (ae_of_all _ hb0)).trans ?_
  unfold b
  rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, measureReal_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal', mul_comm]
  exact mul_le_mul_of_nonneg_left (max_le (by linarith [hlo.1]) hlo.2) hs

end CoordinateContraction


namespace FrameComparisons

variable {w : ShuktaAnalyticData L} {κ : Type} [Fintype κ] [DecidableEq κ]

abbrev coordinateCutSide (N : κ → ℕ) (extraModulus : ℕ) : κ ⊕ Unit → ℕ := Sum.elim N fun _ ↦ extraModulus

instance adjoined_modulus_ne_zero (N : κ → ℕ) [∀ α, NeZero (N α)] (extraModulus : ℕ) [NeZero extraModulus] : ∀ γ, NeZero (coordinateCutSide N extraModulus γ)
  | .inl α => inferInstanceAs (NeZero (N α))
  | .inr _ => inferInstanceAs (NeZero extraModulus)

def coordinateBasisVectors {N : κ → ℕ} {extraModulus : ℕ} (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α)) (Z : DigitSampleSpace → modularBasisCoordinates w.D extraModulus) :
    ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateCutSide N extraModulus γ)
  | .inl α => fixedEntryIndex α
  | .inr _ => Z

/-- Identifies a coordinate tuple and one extra modular coordinate with the dependent coordinate family on the sum index. -/
def adjoinedCoordinateEquiv (N : κ → ℕ) (extraModulus : ℕ) : ((∀ α, modularBasisCoordinates w.D (N α)) × modularBasisCoordinates w.D extraModulus) ≃ ∀ γ, modularBasisCoordinates w.D (coordinateCutSide N extraModulus γ) where
  toFun := fun q γ ↦ match γ with
    | .inl α => q.1 α
    | .inr _ => q.2
  invFun := fun f ↦ (fun α ↦ f (.inl α), f (.inr ()))
  left_inv := fun _ ↦ rfl
  right_inv := fun f ↦ by
    funext γ
    cases γ <;> rfl

end FrameComparisons

/-- Replacing one frame coordinate by an approximate shear with coefficient reducing to zero changes the reduced filtration by at most twice the section error. -/
theorem dist_reduced_frame_le_of_residue_zero (hH : HasStepDigitPatternLifts L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ) (α₀ : κ) (N N' : κ → ℕ) [∀ α, NeZero (N α)]
      [∀ α, NeZero (N' α)] (hN : K.U.IsNonnegSquareIntegrable N)
      (hN' : K.U.IsNonnegSquareIntegrable N'), (∀ α, K.IsFrobeniusModulus (N α)) → (∀ α, K.IsFrobeniusModulus (N' α)) → (∀ α, α ≠ α₀ → N' α = N α) →
    ∀ (fixedEntryIndex : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α)) (updatedSamples : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N' α)),
      (∀ α, α ≠ α₀ → HEq (updatedSamples α) (fixedEntryIndex α)) →
    ∀ (extraModulus : ℕ) [NeZero extraModulus] (Z : DigitSampleSpace → modularBasisCoordinates w.D extraModulus), K.IsFrobeniusModulus extraModulus → extraModulus * K.Γ ≤ 2 * N α₀ →
      IsLocallyUniform (fun o ↦ ((fun α ↦ fixedEntryIndex α o), Z o)) → IsLocallyUniform (fun o α ↦ updatedSamples α o) →
    ∀ m : 𝓞 L, p.1.ι (σ • m) = 0 → Real.log (1 + NumberField.house (m : L)) ≤ sc.T ^ 2 →
      uniformEventProb (fun o ↦ w.liftBasisVariable 1 (updatedSamples α₀) o ≠ w.liftBasisVariable 1 (fixedEntryIndex α₀) o + m * w.liftBasisVariable 1 Z o) ≤ sc.τ / 4 →
      dist (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N' hN' updatedSamples)) (w.reduceFiltration p (K.U.projectiveFamilyBoxSum N hN fixedEntryIndex)) ≤ 2 * (4 * sc.T ^ (-9 : ℤ)) := by
  obtain ⟨c₂, hc₂, hR⟩ := exists_residue_slope_data hH
  refine ⟨c₂, fun c hc cF w sc g comparisonBase σ p κ _ _ K α₀ N N' _ _ hN hN' hS hS' hNN' fixedEntryIndex updatedSamples hLogGrowthParameterDef extraModulus _ Z hTwentyLogScaleLeZ hIterationScaleProductBound hU hU'
    m hm hLogHouseLeScaleSq hpr ↦ ?_⟩
  let coordinateModuli := FrameComparisons.coordinateCutSide N extraModulus
  let updatedModuli := FrameComparisons.coordinateCutSide N' extraModulus
  let X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ) := FrameComparisons.coordinateBasisVectors fixedEntryIndex Z
  let X' : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (updatedModuli γ) := FrameComparisons.coordinateBasisVectors updatedSamples Z
  let x : κ ⊕ Unit := .inl α₀
  let y : κ ⊕ Unit := .inr ()
  have hxy : x ≠ y := Sum.inl_ne_inr
  have hX : IsLocallyUniform fun o γ ↦ X γ o := by
    convert DigitProbabilityLemmas.locally_uniform_comp_equiv hU (FrameComparisons.adjoinedCoordinateEquiv (w := w) N extraModulus) using 2 with o
    funext γ
    cases γ <;> rfl
  have hSeqDefectEq := (locally_uniform_pi_iff.1 hX).1
  have hUniformMovedX : ∀ γ, IsLocallyUniform (X' γ) := by
    rintro (α | _)
    · exact (locally_uniform_pi_iff.1 hU').1 α
    · exact DigitProbabilityLemmas.locally_uniform_snd_of_pair hU
  obtain ⟨hOneLeScale, hBaseScaleGeHundred, -⟩ := CoordinateContraction.scale_and_basis_bounds_of_context K
  have hSummationOrLowerBound : 1 ≤ sc.T := by linarith [sc.hundred_le_scale]
  have hQ : (extraModulus : ℝ) * sc.T ^ c ≤ N α₀ := by
    have h3 := pow_le_pow_left₀ (by norm_num) hBaseScaleGeHundred 3
    have hb2 : 1 ≤ g.β ^ 2 := one_le_pow₀ hOneLeScale
    have h2 : (2 : ℝ) ≤ g.β ^ 2 * comparisonBase ^ 3 := by nlinarith
    have hΓ : 2 * sc.T ^ c ≤ (K.Γ : ℝ) := by
      have e : (g.β * comparisonBase) ^ 3 = g.β * (g.β ^ 2 * comparisonBase ^ 3) := by ring
      have := K.cube_scale_le_rounding_parameter
      rw [e] at this
      nlinarith [g.base_scale_pos, K.scale_capacity_bound.1.2.2.2.1]
    have h := (Nat.cast_le (α := ℝ)).2 hIterationScaleProductBound
    push_cast at h
    nlinarith [Nat.cast_nonneg (α := ℝ) extraModulus, pow_nonneg (le_trans zero_le_one hSummationOrLowerBound) c]
  have hK := PlacedProfileAdmissibility.admissible_placed_profiles_inl K coordinateModuli (by rintro (α | _); exacts [hS α, hTwentyLogScaleLeZ])
  have hK' := PlacedProfileAdmissibility.admissible_placed_profiles_inl K updatedModuli (by rintro (α | _); exacts [hS' α, hTwentyLogScaleLeZ])
  obtain ⟨lo, hi, hlo, hEndpointsOrdered, hhi, hPrimePointMap, hSelectedStepWindow⟩ := ProfileWindowSelection.exists_lattice_sup_representative K α₀
  obtain ⟨shearProfileData, hFiberWitnessBounds⟩ := CoordinateContraction.exists_contracted_profile K K.inner_exponent_le_frobenius (by omega) hK (by
      rw [Fintype.card_sum, Fintype.card_unit]
      push_cast
      linarith [K.card, (le_self_pow₀ (by linarith) (by norm_num) : comparisonBase ≤ comparisonBase ^ 4)]) hX hxy hQ σ le_rfl
    (le_mul_of_one_le_right g.base_scale_pos.le (one_le_pow₀ hSummationOrLowerBound)) (CoordinateContraction.interlacing_of_step_window hSelectedStepWindow)
    (CoordinateContraction.weight_gap_bounds_of_step_window hSelectedStepWindow hSummationOrLowerBound hlo le_rfl (Or.inr rfl)) (CoordinateContraction.weights_eq_off_aut_of_step_window hSelectedStepWindow)
  obtain ⟨C, hCf, hApproximationErrorLe, c₀, ul, hZeroRepresentative, hcard, -, hExponentLeT, hinj, hneg, hHouseEstimate⟩ := BoundedResidueRepresentatives.exists_bounded_residue_representatives K
  obtain ⟨D, hD, hF, -⟩ := hR c hc w sc g K.scale_capacity_bound _ _ _ _ _ shearProfileData {σ • m} (by simp) p lo hi hlo hEndpointsOrdered hhi (CoordinateContraction.contracted_truncation_of_step_window hFiberWitnessBounds hSelectedStepWindow) C
    (hcard ▸ hPrimePointMap) c₀ ul hZeroRepresentative hcard hExponentLeT (hFiberWitnessBounds.1 ▸ hinj)
    (hFiberWitnessBounds.1 ▸ hneg) hHouseEstimate
  subst hD
  obtain ⟨Λ, hΛ, -⟩ := K.good (κ ⊕ Unit) coordinateModuli Sum.inl Sum.inl_injective hN
  obtain ⟨Λ', hLambdaComparison, -⟩ := K.good (κ ⊕ Unit) updatedModuli Sum.inl Sum.inl_injective hN'
  have e₀ := hΛ X (DigitProbabilityLemmas.locally_uniform_fst_of_pair hU)
  have e₁ := hLambdaComparison X' hU'
  have hx := CoordinateContraction.realizes_contracted_profile_of_update K hK hX hFiberWitnessBounds Λ (X x) (hSeqDefectEq x)
  rw [Function.update_eq_self] at hx
  have hx' := CoordinateContraction.realizes_of_heq K hFiberWitnessBounds hK'
    (by rintro (α | _) h; exacts [hNN' α (fun e ↦ h (by rw [e])), rfl]) Λ' X' hUniformMovedX
    (by rintro (α | _) h; exacts [hLogGrowthParameterDef α (fun e ↦ h (by rw [e])), HEq.rfl])
  have hVn : ∀ o, D.shearProfileData.V none o = w.liftBasisVariable 1 (fixedEntryIndex α₀) o := congrFun (congrArg (w.liftBasisVariable 1) hFiberWitnessBounds.2.2.1)
  have hRightLiftEqAuxiliaryLift : ∀ o, D.shearProfileData.V (some (.inr ())) o = w.liftBasisVariable 1 Z o := congrFun (congrArg (w.liftBasisVariable 1) hFiberWitnessBounds.2.2.2.2.2.1)
  have hmF : D.shearProfileData.τ • m ∈ D.F := by rw [hFiberWitnessBounds.1, hF]; exact Finset.mem_singleton_self _
  have hm0 : p.1.ι (D.shearProfileData.τ • m) = 0 := hFiberWitnessBounds.1 ▸ hm
  have key := (dist_triangle_left _ _ _).trans ((add_le_add (D.dist_residue_fiber_le_of_shear m (fun v' h ↦ D.cur.nodes_disjoint_forbidden v' (h ▸ hmF)) hLogHouseLeScaleSq D.c₀
    (by rw [hm0, D.zero_representative_eq, _root_.smul_zero, map_zero]) (w.liftBasisVariable 1 (X' x))
    ((hUniformMovedX x).1.comp fun q ↦ liftModularBasisVector (w.binaryFormBasisPolynomial 1) q)
    (by convert hpr using 3; rw [hVn, hRightLiftEqAuxiliaryLift]; rfl) _ hx')
    (D.dist_residue_fiber_le_of_shear 0 (fun v' h ↦ by
      rw [_root_.smul_zero] at h
      have := (D.cur.nodes_in_neg_interval v').2
      have : D.cur.cN v' = 0 := by exact_mod_cast h.symm
      omega) (by simp [NumberField.house] <;> positivity) D.c₀ (by rw [D.zero_representative_eq]) (w.liftBasisVariable 1 (X x))
      ((hSeqDefectEq x).1.comp fun q ↦ liftModularBasisVector (w.binaryFormBasisPolynomial 1) q)
      (by
        rw [DigitProbabilityLemmas.digit_prob_eq_zero_of_false fun o h ↦ h (by rw [zero_mul, add_zero]; exact (hVn o).symm)]
        linarith [(inv_pos.2 g.base_scale_pos).le.trans K.scale_capacity_bound.1.1.2]) _ hx)).trans_eq (two_mul _).symm)
  rwa [e₀, e₁] at key

open Shukta.DigitFiltrations.DigitProbabilityLemmas

namespace ShearEquivariance

/-- A sample-space symmetry realizes the modular shear of one coordinate and fixes every other coordinate. -/
theorem exists_action_realizing_shear (w : ShuktaAnalyticData L) {ν : Type} [Fintype ν] [DecidableEq ν] {coordinateModuli : ν → ℕ} [∀ γ, NeZero (coordinateModuli γ)]
    (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (hX : IsLocallyUniform fun o γ ↦ X γ o) {x y : ν} (hxy : x ≠ y) (u : ℤ) :
    ∃ g : DigitRenamingGroup, renameDigits g (X x) = w.translateBasisVariable 1 (X x) (fun o ↦ (u : 𝓞 L) * w.liftBasisVariable 1 (X y) o) ∧
      renameDigits g⁻¹ (X x) = w.translateBasisVariable 1 (X x) (fun o ↦ (-u : 𝓞 L) * w.liftBasisVariable 1 (X y) o) ∧
      ∀ γ, γ ≠ x → renameDigits g (X γ) = X γ ∧ renameDigits g⁻¹ (X γ) = X γ := by
  have hsplit := locally_uniform_comp_equiv hX (Equiv.piSplitAt x fun γ ↦ modularBasisCoordinates w.D (coordinateModuli γ))
  obtain ⟨hSplitFirstMarginalUniform, -, hind⟩ := locally_uniform_pair_iff.1 hsplit
  let e : (∀ γ : {γ // γ ≠ x}, modularBasisCoordinates w.D (coordinateModuli γ)) → modularBasisCoordinates w.D (coordinateModuli x) ≃ modularBasisCoordinates w.D (coordinateModuli x) := fun z ↦
    Equiv.addRight (reduceBasisCoords (w.binaryFormBasisPolynomial 1) (coordinateModuli x) ((u : 𝓞 L) * liftModularBasisVector (w.binaryFormBasisPolynomial 1) (z ⟨y, hxy.symm⟩)))
  obtain ⟨g, hg1, hg2⟩ := exists_rename_by_dependent_equiv hSplitFirstMarginalUniform hind e
  refine ⟨g, by rw [hg1]; rfl, ?_, fun γ hγ ↦ ⟨?_, ?_⟩⟩
  · funext o
    have h1 : X x o = X x (g.1 o) + reduceBasisCoords (w.binaryFormBasisPolynomial 1) (coordinateModuli x) ((u : 𝓞 L) * liftModularBasisVector (w.binaryFormBasisPolynomial 1) (X y (g.1 o))) := by
      simpa [renameDigits, Function.comp, e] using congrFun hg1 (g.1 o)
    have h2 : X y o = X y (g.1 o) := by
      simpa [renameDigits, Function.comp] using congrFun (congrFun hg2 (g.1 o)) ⟨y, hxy.symm⟩
    show X x (g.1 o) = X x o + reduceBasisCoords (w.binaryFormBasisPolynomial 1) (coordinateModuli x) ((-u : 𝓞 L) * liftModularBasisVector (w.binaryFormBasisPolynomial 1) (X y o))
    rw [h1, h2, neg_mul, ← reduce_basis_coords_hom_apply, ← reduce_basis_coords_hom_apply, map_neg, add_neg_cancel_right]
  · funext o
    exact congrFun (congrFun hg2 o) ⟨γ, hγ⟩
  · funext o
    show X γ (g.1 o) = X γ o
    simpa [renameDigits, Function.comp] using (congrFun (congrFun hg2 (g.1 o)) ⟨γ, hγ⟩).symm

/-- An action carrying each sample to its replacement also carries the corresponding weight realization to the replacement realization. -/
theorem smul_weight_realization_eq {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {ν : Type} [Fintype ν] [DecidableEq ν] {coordinateModuli : ν → ℕ}
    [∀ γ, NeZero (coordinateModuli γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {realizationError : ℝ} (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError)
    (X X' : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (hX : ∀ γ, IsLocallyUniform (X γ)) (g : DigitRenamingGroup) (hg : ∀ γ, renameDigits g (X γ) = X' γ) :
    g • Λ.toRealCoordinates X = Λ.toRealCoordinates X' := by
  show g • finsetBoxFold Finset.univ (fun γ ↦ Λ.part γ (X γ)) = finsetBoxFold Finset.univ (fun γ ↦ Λ.part γ (X' γ))
  rw [smul_finset_box_fold]
  congr 1
  funext γ
  rw [Λ.eqv γ g (X γ) (hX γ), hg γ]

/-- Acting on a splice of reduced samples gives the splice of the acted-on samples. -/
theorem smul_splice_config_eq (w : ShuktaAnalyticData L) (p : LiftedFiltration L) {κ : Type} [Fintype κ] {spliceModuli : κ → ℕ} [∀ α, NeZero (spliceModuli α)]
    (replicateSamples : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (spliceModuli α)) (hXs : ∀ α, IsLocallyUniform (replicateSamples α)) (t : κ → ℝ≥0) (g : DigitRenamingGroup) :
    g • spliceConfig w.W (fun α ↦ reduceModularSample p (replicateSamples α)) t = spliceConfig w.W (fun α ↦ reduceModularSample p (renameDigits g (replicateSamples α))) t := by
  unfold spliceConfig
  rw [smul_finset_box_fold]
  congr 1
  funext α
  have hloc : Loc (reduceModularSample p (replicateSamples α)) := by
    obtain ⟨I, hI⟩ := (hXs α).1
    exact ⟨I, fun a b h ↦ congrArg (fun z ↦ p.1.ι (liftModularBasisVector (w.binaryFormBasisPolynomial 1) z)) (hI h)⟩
  rw [smul_comm, smul_partitionFiltration g hloc]
  rfl

/-- For jointly uniform modular samples, the probability of a wrap under an integer shear is bounded by the explicit coordinate and modulus ratio. -/
theorem int_shear_wrap_prob_le (w : ShuktaAnalyticData L) {q q' : ℕ} [NeZero q] [NeZero q'] {X : DigitSampleSpace → modularBasisCoordinates w.D q}
    {Y : DigitSampleSpace → modularBasisCoordinates w.D q'} (hXY : IsLocallyUniform (commonRefinement X Y)) (u : ℤ) :
    uniformEventProb (fun o ↦ w.liftBasisVariable 1 (w.translateBasisVariable 1 X (fun o ↦ (u : 𝓞 L) * w.liftBasisVariable 1 Y o)) o ≠ w.liftBasisVariable 1 X o + (u : 𝓞 L) * w.liftBasisVariable 1 Y o) ≤
      (Fintype.card w.D : ℝ) * u.natAbs * q' / q := by
  have hX := (locally_uniform_pair_iff.1 hXY).1
  have ht : Indep X (fun o ↦ (u : 𝓞 L) * liftModularBasisVector (w.binaryFormBasisPolynomial 1) (Y o)) :=
    (locally_uniform_pair_iff.1 hXY).2.2.mono (determined_by_refl X) (fun a b h ↦ by simp only [h])
  have hB : ∀ o, basisCoeffMaxAbs (w.binaryFormBasisPolynomial 1) ((u : 𝓞 L) * liftModularBasisVector (w.binaryFormBasisPolynomial 1) (Y o)) ≤ u.natAbs * q' := by
    intro o
    refine Finset.sup_le fun j _ ↦ ?_
    rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, basis_repr_lift_modular_vector, smul_eq_mul, Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ ((Int.natAbs_natCast _).trans_le (ZMod.val_lt (Y o j)).le)
  refine (prob_lift_translate_ne_add_le (w.binaryFormBasisPolynomial 1) hX ht hB).trans (le_of_eq ?_)
  push_cast
  ring

/-- A sample valued in the reduction image has range cardinality bounded by the residue characteristic to the basis size. -/
theorem reduced_sample_range_card_le (w : ShuktaAnalyticData L) (p : LiftedFiltration L) (f : DigitSampleSpace → primeFieldAlgClosure p.1.P) (hf : ∀ o, f o ∈ Set.range p.1.ι) :
    (Set.range f).ncard ≤ liftedRationalPrime p ^ Fintype.card w.D := by
  haveI : NeZero (p.1.P : ℕ) := ⟨p.1.P.2.ne_zero⟩
  let F : (w.D → ZMod (p.1.P : ℕ)) → primeFieldAlgClosure p.1.P :=
    fun v ↦ ∑ j, ZMod.castHom (dvd_refl _) (primeFieldAlgClosure p.1.P) (v j) * p.1.ι (w.ω j)
  have hsub : Set.range f ⊆ Set.range F := by
    rintro _ ⟨o, rfl⟩
    obtain ⟨a, ha⟩ := hf o
    refine ⟨fun j ↦ ((w.ω.repr a j : ℤ) : ZMod (p.1.P : ℕ)), ?_⟩
    rw [← ha]
    conv_rhs => rw [← w.ω.sum_repr a]
    simp [F, map_sum, zsmul_eq_mul]
  refine (Set.ncard_le_ncard hsub (Set.finite_range F)).trans ?_
  rw [← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans_eq ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]

end ShearEquivariance

namespace FrobeniusShiftComparison

open Classical in
/-- Lifts the auxiliary modular vector at a chosen preimage of the given position and returns zero for positions outside the image. -/
def liftAtSelectedPosition (w : ShuktaAnalyticData L) {κ ν : Type} (pos : κ → ν) {ω : ℕ} (γ : ν) (z : κ → modularBasisCoordinates w.D ω) : 𝓞 L :=
  if h : ∃ α, pos α = γ then liftModularBasisVector (w.binaryFormBasisPolynomial 1) (z h.choose) else 0

section

variable {w : ShuktaAnalyticData L} {c cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {coordinateModuli : ν → ℕ} [∀ γ, NeZero (coordinateModuli γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {realizationError : ℝ}
    {Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError} {X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω}

/-- The perturbed samples are uniform and their lifts approximate the original lifts plus the selected perturbations within the probability budget. -/
theorem perturbed_sample_uniformity_and_error (hG : IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W) :
    (∀ γ, IsLocallyUniform (shiftSelectedModularSamples w X pos W γ)) ∧ (∀ γ, IsLocallyUniform (X γ)) ∧
      (∀ γ, uniformEventProb (fun t ↦ w.liftBasisVariable 1 (shiftSelectedModularSamples w X pos W γ) t ≠
        ((1 : ℕ) : 𝓞 L) * w.liftBasisVariable 1 (X γ) t + liftAtSelectedPosition w pos γ (fun α ↦ W α t)) ≤ sc.τ / 4) ∧
      DigitFiltrations.IsFixedOverVariable (fun o γ ↦ X γ o) (Λ.toRealCoordinates X) := by
  classical
  have hInputSideIndep := locally_uniform_pair_iff.1 hG.joint_shift_samples_uniform
  have hXs := (locally_uniform_pi_iff.1 hInputSideIndep.1).1
  have hWs := (locally_uniform_pi_iff.1 hInputSideIndep.2.1).1
  have hSlopeFamilyProperties := fun γ α ↦
    locally_uniform_pair_iff.2 ⟨hXs γ, hWs α, hInputSideIndep.2.2.mono (fun t t' h ↦ congrFun h γ) (fun t t' h ↦ congrFun h α)⟩
  have hSubgradBound : ∀ γ, IsLocallyUniform (shiftSelectedModularSamples w X pos W γ) := by
    intro γ
    by_cases h : ∃ α, pos α = γ
    · have hl := uniform_shear_shift (w.binaryFormBasisPolynomial 1) (hSlopeFamilyProperties γ h.choose) 1
      simp only [one_mul] at hl
      simpa only [shiftSelectedModularSamples, dite_eq_left h] using hl
    · simpa only [shiftSelectedModularSamples, dite_eq_right h] using hXs γ
  refine ⟨hSubgradBound, hXs, ?_, ?_⟩
  · intro γ
    by_cases h : ∃ α, pos α = γ
    · have hb := ShearEquivariance.int_shear_wrap_prob_le w (hSlopeFamilyProperties γ h.choose) 1
      have hs := hG.side h.choose
      rw [h.choose_spec] at hs
      have hQ : (0 : ℝ) < coordinateModuli γ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (coordinateModuli γ))
      refine le_trans (le_of_eq (DigitProbabilityLemmas.fin_prob_congr fun o ↦ ?_)) (hb.trans ?_)
      · simp only [shiftSelectedModularSamples, liftAtSelectedPosition, dite_eq_left h, Nat.cast_one, Int.cast_one, one_mul]
      · simp only [Int.natAbs_one, Nat.cast_one, mul_one]
        rw [div_le_iff₀ hQ]
        linarith
    · rw [DigitProbabilityLemmas.digit_prob_eq_zero_of_false]
      · linarith [sc.mismatch_tolerance_pos]
      · intro o
        simp only [shiftSelectedModularSamples, liftAtSelectedPosition, dite_eq_right h, Nat.cast_one, one_mul, add_zero, ne_eq, not_not]
  · intro g hg
    show g • finsetBoxFold Finset.univ (fun γ ↦ Λ.part γ (X γ)) = finsetBoxFold Finset.univ (fun γ ↦ Λ.part γ (X γ))
    rw [smul_finset_box_fold]
    congr 1
    funext γ
    exact (Λ.fix γ (X γ) (hXs γ)).mono (fun t t' h ↦ congrFun h γ) g hg

/-- The distance between the perturbed splice and the splice of the residue sums is bounded by the weighted sum of Fano errors. -/
theorem dist_perturbed_splice_le_fano_sum (hG : IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W) (t : κ → ℝ≥0) :
    dist (spliceConfig (w.A.res p.1.P) (fun α ↦ reduceModularSample p (shiftSelectedModularSamples w X pos W (pos α))) t)
      (spliceConfig (w.A.res p.1.P) (fun α o ↦ reduceModularSample p (X (pos α)) o + reduceModularSample p (W α) o) t) ≤
        ∑ α, (t α : ℝ) * (2 * fanoBound (sc.τ / 4) sc.T) := by
  obtain ⟨C, _, _, _, _, _, hcard, h2, hT, _⟩ := BoundedResidueRepresentatives.exists_bounded_residue_representatives K
  have he : Nat.card p.1.ι.range = Fintype.card C := by
    rw [← hcard]
    exact (Nat.card_congr (RingHom.quotientKerEquivRange p.1.ι).toEquiv).symm
  haveI : Finite p.1.ι.range := Nat.finite_of_card_ne_zero (by omega)
  letI := Fintype.ofFinite p.1.ι.range
  have hlog : Real.log (Fintype.card p.1.ι.range) ≤ sc.T := by
    rw [Fintype.card_eq_nat_card, he]
    exact (Real.log_le_self (Nat.cast_nonneg _)).trans hT
  have hTargetNonzero : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_scale]
  have hTimeErrorComparison : sc.e / sc.T ≤ 1 := by
    rw [div_le_one hTargetNonzero]
    have h1 : 1 / sc.T ≤ 1 := by rw [div_le_one hTargetNonzero]; linarith [sc.hundred_le_scale]
    linarith [sc.error_le_scale_bound, sc.hundred_le_scale]
  have hτ1 := sc.mismatch_le_error_ratio_pow.trans (pow_le_one₀ (div_nonneg sc.entropy_drop_pos.le hTargetNonzero.le) hTimeErrorComparison)
  have hτ2 : sc.τ / 4 ≤ 1 / 2 := by linarith
  obtain ⟨-, -, hp, -⟩ := perturbed_sample_uniformity_and_error hG
  unfold spliceConfig
  refine (dist_finset_box_fold_le_sum _ _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
  rw [dist_scale_cone_points]
  refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
  let Z₁ : DigitSampleSpace → p.1.ι.range := fun o ↦ ⟨reduceModularSample p (shiftSelectedModularSamples w X pos W (pos α)) o, ⟨_, rfl⟩⟩
  let Z₂ : DigitSampleSpace → p.1.ι.range := fun o ↦ ⟨reduceModularSample p (X (pos α)) o + reduceModularSample p (W α) o,
    ⟨w.liftBasisVariable 1 (X (pos α)) o + w.liftBasisVariable 1 (W α) o, map_add _ _ _⟩⟩
  have eq (Z : DigitSampleSpace → p.1.ι.range) :
      kernelPartitionFiltration (w.A.res p.1.P) (fun o ↦ (Z o).val) =
      kernelPartitionFiltration (w.A.res p.1.P) Z :=
    partitionFiltration_eq_of_mutual_factor (fun _ _ h ↦ congrArg Subtype.val h) (fun _ _ h ↦ Subtype.ext h)
  refine (congrArg₂ dist (eq Z₁) (eq Z₂)).le.trans ?_
  have hpr : uniformEventProb (fun o ↦ Z₁ o ≠ Z₂ o) ≤ sc.τ / 4 := by
    have h : ∃ i, pos i = pos α := ⟨α, rfl⟩
    refine le_trans ?_ (hp (pos α))
    unfold uniformEventProb
    refine measureReal_mono (fun o ho he ↦ ho (Subtype.ext ?_)) (measure_ne_top _ _)
    simp only [Nat.cast_one, one_mul, liftAtSelectedPosition, dite_eq_left h,
      hG.inj h.choose_spec] at he
    simp only [Z₁, Z₂, reduceModularSample, he, map_add]
  have hV := hG.joint_shift_samples_uniform.1
  refine dist_partitionFiltration2_le_two_fano _ (hV.local_of_determined_by ?_) (hV.local_of_determined_by ?_) hpr hτ2 hlog
  all_goals
    intro o o' h
    obtain ⟨hx, hw⟩ := Prod.mk.inj h
    apply Subtype.ext
    simp only [Z₁, Z₂, reduceModularSample, shiftSelectedModularSamples,
      ShuktaAnalyticData.translateBasisVariable, ShuktaAnalyticData.liftBasisVariable,
      dite_eq_left (show ∃ i, pos i = pos α from ⟨α, rfl⟩), congrFun hx, congrFun hw]

open ReducedSpliceBounds in
theorem dist_acted_splice_box_top_le_fano (hG : IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W) {k : DigitRenamingGroup} {sourceBlock : DigitBlock}
    (hk : ∀ γ, renameDigits k (X γ) = shiftSelectedModularSamples w X pos W γ)
    (hBX : sourceBlock.Is (fun o α ↦ X (pos α) o)) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    dist (k • fiberResidueSplice w p X pos t ⊞₂ sourceBlock.top (w.A.res p.1.P)) 
      (spliceConfig (w.A.res p.1.P) (fun α ↦ reduceModularSample p (W α)) t ⊞₂ sourceBlock.top (w.A.res p.1.P)) ≤
        Fintype.card κ * (2 * fanoBound (sc.τ / 4) sc.T) := by
  rw [smul_selected_splice_eq_perturbed hG hk t, ← reduced_splice_add_box_source_top hG hBX t ht]
  refine (dist_box_le_sum_dist _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  refine (dist_perturbed_splice_le_fano_sum hG t).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun α _ ↦
    mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (ht α)) (mul_nonneg zero_le_two
      (show 0 ≤ fanoBound (sc.τ / 4) sc.T from Real.sqrt_nonneg _)))


end

end FrobeniusShiftComparison

/-- Combines the displacement and splice-error estimates into an explicit square-root upper bound for the pairing. -/
theorem pairing_le_of_displacement_error_bounds {Y κ' υ d A combinedNorm shiftScaleParameter hOppositeFlagPair e spliceDistanceError comparisonBase transitionKernel : ℝ}
    (hd : d ^ 2 ≤ 2 * hOppositeFlagPair + 2 * (50 * e) * (combinedNorm + shiftScaleParameter)) (hcap : Y ≤ κ' - υ + 0 + d * A + spliceDistanceError * combinedNorm)
    (he0 : 0 ≤ e) (hRestrictedComparison : combinedNorm + shiftScaleParameter ≤ 3 * comparisonBase ^ 3 + comparisonBase ^ 2) (hP : combinedNorm ≤ 2 * comparisonBase ^ 3 + comparisonBase ^ 2)
    (hA : A ≤ comparisonBase) (hSupportingCondition : 0 ≤ A) (he : 100 * e * (3 * comparisonBase ^ 3 + comparisonBase ^ 2) ≤ transitionKernel)
    (hSpliceErrorMulNormBound : spliceDistanceError * (2 * comparisonBase ^ 3 + comparisonBase ^ 2) ≤ transitionKernel) (hSpliceDistanceErrorNonneg : 0 ≤ spliceDistanceError) :
    Y ≤ κ' - υ + comparisonBase * √(2 * hOppositeFlagPair + transitionKernel) + transitionKernel := by
  have hds : d ≤ √(2 * hOppositeFlagPair + transitionKernel) := Real.le_sqrt_of_sq_le (by linarith [mul_le_mul_of_nonneg_left hRestrictedComparison he0])
  linarith [mul_le_mul hds hA hSupportingCondition (Real.sqrt_nonneg _), mul_le_mul_of_nonneg_left hP hSpliceDistanceErrorNonneg]

open FrobeniusShiftComparison FrobeniusShiftComparison.SpliceComplements FrobeniusShiftComparison.AuxiliaryBlockOrthogonality FrobeniusShiftComparison.PerturbationPreparations in
theorem exists_tensor_power_slice_ge (hH : HasStepDigitPatternLifts L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : FrobeniusPrimeContext w c cF sc g comparisonBase σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (realizationError : ℝ) (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError), realizationError ≤ (sc.T ^ 5)⁻¹ →
      K.AreFrobeniusProfilesAdmissible coordinateModuli a → (Fintype.card ν : ℝ) ≤ comparisonBase ^ 4 →
    ∀ X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ), IsLocallyUniform (fun o γ ↦ X γ o) → radialNorm (Λ.toRealCoordinates X) ^ 2 ≤ comparisonBase ^ 6 →
    ∀ (pos : κ → ν), Function.Injective pos → ∀ (hpos : K.U.IsNonnegSquareIntegrable fun α ↦ coordinateModuli (pos α)),
    ∀ (ω : ℕ) [NeZero ω] (W : κ → DigitSampleSpace → modularBasisCoordinates w.D ω),
      IsLocallyUniform (fun o ↦ ((fun γ ↦ X γ o), (fun α ↦ W α o))) → liftedRationalPrime p ∣ ω →
      (∀ α, (Fintype.card w.D : ℝ) * ω ≤ sc.τ * coordinateModuli (pos α) / 4) →
    ∀ u : (w.A.res p.1.P).M.F,
      (u = 0 ∨ u = w.reduceFiltration p (K.U.projectiveFamilyBoxSum (fun α ↦ coordinateModuli (pos α)) hpos fun α ↦ X (pos α))) →
    ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) → ∀ hOppositeFlagPair υ : ℝ, 0 ≤ hOppositeFlagPair →
      conePairing (w.reduceFiltration p (Λ.toRealCoordinates X)) u ≤ conePairing u (w.reduceFiltration p (Λ.toRealCoordinates (shiftSelectedModularSamples w X pos W))) + hOppositeFlagPair →
      υ ≤ conePairing u (fiberResidueSplice w p X pos t) →
      conePairing (w.reduceFiltration p (Λ.toRealCoordinates X)) (fiberResidueSplice w p X pos t) ≤
        ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) - υ +
          comparisonBase * √(2 * hOppositeFlagPair + sc.T ^ (-10 : ℤ)) + sc.T ^ (-10 : ℤ) := by
  obtain ⟨c1, h1⟩ := reduced_realization_aux_compatible hH
  obtain ⟨c2, h2⟩ := reduced_realization_aux_pairing_zero hH
  obtain ⟨c4, h4⟩ := smul_reduce_eq_reduce_perturbed hH
  obtain ⟨c5, h5⟩ := reduced_realization_source_compatible hH
  obtain ⟨c6, h6⟩ := reduced_pairing_complement_nonneg hH
  obtain ⟨n, hn⟩ := exists_indep_prime_digit_samples (L := L)
  obtain ⟨m, hm⟩ := coordinateBasisVectors (L := L)
  obtain ⟨c₃, h₃⟩ := perturbation_norm_and_error_bounds (L := L)
  refine ⟨max 1000 (c1 + c2 + c4 + c5 + c6 + n + m + c₃), le_max_left _ _, ?_⟩
  intro c hc cF hcF w sc g comparisonBase σ p κ _ _ K ν _ _ coordinateModuli _ a realizationError Λ hRealizationErrorLeInvPowFive hSuccessEvent hν X hX hΦ pos hinj hpos ω _ W hInputSideIndep hPrimeDvdAuxiliaryModulus
    hAuxiliaryModulusSmall u hu t ht hOppositeFlagPair υ hDistinguishedFiltrationZero hOtherBlockPairingsZero hPlacedPairingLowerBound
  have hG : IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W := ⟨hRealizationErrorLeInvPowFive, hSuccessEvent, hν, hX, hΦ, hinj, hInputSideIndep, hPrimeDvdAuxiliaryModulus, hAuxiliaryModulusSmall⟩
  obtain ⟨k, sourceBlock, reverseMap, hk, hRenamingFixesAuxiliarySamples, hBX, hBlockRealizesInput, hAuxBlockAwayFromAllBase, hSelectedBlockAwayFromComplement⟩ := exists_renaming_of_modular_shift hG
  have hStabilizerFixesVariable : renameDigits k (fun o α ↦ W α o) = fun o α ↦ W α o := by
    funext o α
    exact congrFun (hRenamingFixesAuxiliarySamples α) o
  have H : ∀ {a realizationError} (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a realizationError), IsFrobeniusShiftInput K coordinateModuli a Λ X pos ω W →
        ValuedFiltration.IsSplitAlongFiltration (reverseMap.top (w.A.res p.1.P)) (reverseMap.negateInput (w.A.res p.1.P)) (w.reduceFiltration p (Λ.toRealCoordinates X)) ∧
          conePairing (w.reduceFiltration p (Λ.toRealCoordinates X)) (reverseMap.top (w.A.res p.1.P)) = 0 ∧
          dist (k • (w.reduceFiltration p (Λ.toRealCoordinates X) ⊞₂ reverseMap.top (w.A.res p.1.P))) (w.reduceFiltration p (Λ.toRealCoordinates X) ⊞₂ reverseMap.top (w.A.res p.1.P)) ≤ 50 * sc.e ∧
          k • w.reduceFiltration p (Λ.toRealCoordinates X) = w.reduceFiltration p (Λ.toRealCoordinates (shiftSelectedModularSamples w X pos W)) ∧
          ValuedFiltration.IsSplitAlongFiltration (sourceBlock.top (w.A.res p.1.P)) (sourceBlock.negateInput (w.A.res p.1.P)) (w.reduceFiltration p (Λ.toRealCoordinates X)) ∧
          ∀ C, IsAuxiliaryFiberBoxSum w p W C → 0 ≤ conePairing (w.reduceFiltration p (Λ.toRealCoordinates X)) C := by
    intro a realizationError Λ hG
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    case refine_3 =>
      have hE := hn c (by omega) cF hcF w sc g comparisonBase σ p κ K ν coordinateModuli a realizationError Λ X pos ω W hG
      obtain ⟨hTorsionOrPointwiseSum, hConstantLeThreshold, hlo, hSideVariableLocal, hAuxiliaryInputUniform, hcard⟩ := hm c (by omega) cF hcF w sc g comparisonBase σ p κ K ν coordinateModuli a realizationError Λ X pos ω W hG
      obtain ⟨hXs, hSeqDefectEq, hpr, hfix⟩ := perturbed_sample_uniformity_and_error hG
      have hindep := (locally_uniform_pair_iff.1 hG.joint_shift_samples_uniform).2.2
      have hc0 := (Λ.realization_is_near_minimizer hSeqDefectEq).1
      have hReductionComparison := reduce_box_indep_partition w p hfix hc0 hindep hSideVariableLocal
      rw [hBlockRealizesInput.top, ← hReductionComparison, ← reduce_filtration_smul]
      refine (NumberFieldLocalShuktaData.reduceFiltration_inner_eq (h := w.toNumberFieldLocalShuktaData) p _ _).trans ?_
      rw [smul_box_eq, smul_partitionFiltration k hSideVariableLocal, hStabilizerFixesVariable, ShearEquivariance.smul_weight_realization_eq Λ X (shiftSelectedModularSamples w X pos W) hSeqDefectEq k hk]
      refine w.dist_box_near_minimizers_affine_le hTorsionOrPointwiseSum hConstantLeThreshold (fun i ↦ (hG.stage_profiles_admissible.1 i).1) (fun i m μ ↦ (hG.stage_profiles_admissible.1 i).2.2 m μ)
        (Λ.realization_is_near_minimizer hSeqDefectEq) (Λ.realization_is_near_minimizer hXs) hSideVariableLocal hAuxiliaryInputUniform hcard (fun γ z ↦ liftAtSelectedPosition w pos γ z)
        (m := 1) one_pos (by exact_mod_cast hlo) (fun γ ↦ hpr γ) hE
    all_goals
      first
      | apply h1 c (by omega) cF hcF _ _ _ _ _ _ _ K _ _ _ _ Λ X pos ω W hG k sourceBlock reverseMap
      | apply h2 c (by omega) cF hcF _ _ _ _ _ _ _ K _ _ _ _ Λ X pos ω W hG k sourceBlock reverseMap
      | apply h4 c (by omega) cF hcF _ _ _ _ _ _ _ K _ _ _ _ Λ X pos ω W hG k sourceBlock reverseMap
      | apply h5 c (by omega) cF hcF _ _ _ _ _ _ _ K _ _ _ _ Λ X pos ω W hG k sourceBlock reverseMap
      | apply h6 c (by omega) cF hcF _ _ _ _ _ _ _ K _ _ _ _ Λ X pos ω W hG k sourceBlock reverseMap
      all_goals assumption
  obtain ⟨hPointFixedByStabilizer, hBaseAuxTopPairingZero, hdy, hThresholdComparison, hComponentConditions, hBaseComplementPairingNonneg⟩ := H Λ hG
  obtain ⟨hFn, han, he, hFanoErrorBound⟩ :=
    h₃ c (by omega) cF hcF w sc g comparisonBase σ p κ K ν coordinateModuli a realizationError Λ X pos ω W hG reverseMap hBlockRealizesInput t ht
  have hJointlyIndepLAndW : k • reverseMap.top (w.A.res p.1.P) = reverseMap.top (w.A.res p.1.P) := by
    rw [hBlockRealizesInput.top, smul_partitionFiltration k hBlockRealizesInput.localExpansion, hStabilizerFixesVariable]
  obtain ⟨C, hLowerProfileMeasurable, hC, hκ⟩ := exists_splice_complement_with_pairing hG hk hRenamingFixesAuxiliarySamples hBX hBlockRealizesInput hAuxBlockAwayFromAllBase hSelectedBlockAwayFromComplement t ht
  obtain ⟨hPartnerSourceCompatibility, hAuxTopSourceCompatibility⟩ := splice_and_top_compatible_source hG hk hRenamingFixesAuxiliarySamples hBX hBlockRealizesInput hAuxBlockAwayFromAllBase hSelectedBlockAwayFromComplement t ht
  have hFa := aux_top_splice_pairing_nonneg hG hk hRenamingFixesAuxiliarySamples hBX hBlockRealizesInput hAuxBlockAwayFromAllBase hSelectedBlockAwayFromComplement t ht
  have hPolynomialOrImageBound := dist_acted_splice_box_top_le_fano hG hk hBX t ht
  have hAuxBlockDualPair := block_top_and_dual_are_paired (w.A.res p.1.P) reverseMap
  have hSourceBlockDualPair := block_top_and_dual_are_paired (w.A.res p.1.P) sourceBlock
  obtain ⟨huF, hPlacedAuxTopPairingZero, hdu, huX, hIdempotentImageClosed, hSquaredNormDecomposition⟩ :
      ValuedFiltration.IsSplitAlongFiltration (reverseMap.top (w.A.res p.1.P)) (reverseMap.negateInput (w.A.res p.1.P)) u ∧ conePairing u (reverseMap.top (w.A.res p.1.P)) = 0 ∧
        dist (k • (u ⊞₂ reverseMap.top (w.A.res p.1.P))) (u ⊞₂ reverseMap.top (w.A.res p.1.P)) ≤ 50 * sc.e ∧
        ValuedFiltration.IsSplitAlongFiltration (sourceBlock.top (w.A.res p.1.P)) (sourceBlock.negateInput (w.A.res p.1.P)) u ∧ (∀ C, IsAuxiliaryFiberBoxSum w p W C → 0 ≤ conePairing u C) ∧
        radialNorm u ≤ comparisonBase ^ 3 := by
    have hHundredLeTime := K.outer_scale_ge_hundred
    rcases hu with rfl | rfl
    · refine ⟨(hAuxBlockDualPair.is_split_along_iff_pairing_sum_zero 0).2 (by simp), by simp, ?_,
        (hSourceBlockDualPair.is_split_along_iff_pairing_sum_zero 0).2 (by simp), fun C _ ↦ by simp, ?_⟩
      · rw [box_zero_left, hJointlyIndepLAndW, dist_self]
        exact mul_nonneg (by norm_num) sc.entropy_drop_pos.le
      · rw [radial_norm_zero]
        positivity
    · have hPositiveProductOrScale := PatchedFamilyEstimates.uniform_family_comp_injective coordinateModuli pos hG.inj X hG.base_modular_samples_uniform
      have hSelectedSamplesUniform := (locally_uniform_pi_iff.1 hPositiveProductOrScale).1
      obtain ⟨Λ₁, hRestrictedRealizationFormula, -⟩ := K.good κ (fun α ↦ coordinateModuli (pos α)) id Function.injective_id hpos
      have e₁ : Λ₁.toRealCoordinates (fun α ↦ X (pos α)) = K.U.projectiveFamilyBoxSum (fun α ↦ coordinateModuli (pos α)) hpos (fun α ↦ X (pos α)) :=
        hRestrictedRealizationFormula _ hPositiveProductOrScale
      have hd := (CoordinateContraction.scale_and_basis_bounds_of_context K).2.2.2.1
      have hStepEstimate : ∀ α, radialNorm (Λ₁.part α (X (pos α))) ≤ comparisonBase ^ 2 := by
        intro α
        have hs := Λ₁.radial_norm_sq_eq_weighted_rank_sum α (X (pos α)) (hSelectedSamplesUniform α)
        have h1 : 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y ≤ 2 * comparisonBase ^ 2 * comparisonBase := by
          rw [mul_assoc]
          apply le_trans (mul_le_mul_of_nonneg_left K.digit_depth_mul_log_le_scale (by positivity))
          gcongr
        exact le_of_sq_le_sq (by nlinarith) (by positivity)
      have hNormPreservation : radialNorm (K.U.projectiveFamilyBoxSum (fun α ↦ coordinateModuli (pos α)) hpos (fun α ↦ X (pos α))) ≤ comparisonBase ^ 3 := by
        rw [← e₁]
        refine (ZeroWeightPairingBounds.radial_norm_finset_box_le_sum w _ _).trans ((Finset.sum_le_sum fun α _ ↦ hStepEstimate α).trans ?_)
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        linarith [mul_le_mul_of_nonneg_right K.card (by positivity : (0 : ℝ) ≤ comparisonBase ^ 2)]
      obtain ⟨Λ', hPlacedRealizationFormula, -⟩ := K.good ν coordinateModuli pos hG.inj hpos
      have e' := hPlacedRealizationFormula X hPositiveProductOrScale
      have hG' : IsFrobeniusShiftInput K coordinateModuli _ Λ' X pos ω W :=
        ⟨le_rfl, FrobeniusComparisonData.ComparisonPlacedProfiles.admissible_injectively_placed_profiles
        K coordinateModuli hG.stage_profiles_admissible.2 pos hG.inj, hG.card, hG.base_modular_samples_uniform, by
          rw [e', show comparisonBase ^ 6 = (comparisonBase ^ 3) ^ 2 by ring]
          exact pow_le_pow_left₀ (radial_norm_nonneg _) hNormPreservation 2, hG.inj, hG.joint_shift_samples_uniform,
          hG.dvd, hG.side⟩
      obtain ⟨h1, h2, h3, -, h5, hTerminalRelation⟩ := H Λ' hG'
      rw [← e']
      refine ⟨h1, h2, h3, h5, hTerminalRelation, ?_⟩
      rw [(w.reduceFiltration_mean_eq p _).2, e']
      exact hNormPreservation
  have hg : Isometry (fun z : (w.A.res p.1.P).M.F ↦ k • z) := isometry_smul _ k
  have hConvolutionClosed : ∀ x x' : (w.A.res p.1.P).M.F, k • (x ⊞₂ x') = k • x ⊞₂ k • x' := fun x x' ↦ by
    simp only [FilteredSubspaceSystem.smul_eq_act_on_filtration]; exact FilteredSubspaceSystem.filtration_action_box _ k x x'
  have h0 : k • (0 : (w.A.res p.1.P).M.F) = 0 := by
    simp only [FilteredSubspaceSystem.smul_eq_act_on_filtration]; exact FilteredSubspaceSystem.filtration_action_zero _ k
  have hAuxiliaryBoxCompatibility : ValuedFiltration.IsSplitAlongFiltration (reverseMap.top (w.A.res p.1.P)) (reverseMap.negateInput (w.A.res p.1.P)) 0 := by
    rw [hAuxBlockDualPair.is_split_along_iff_pairing_sum_zero]; simp
  have hTerminalPairCondition : ValuedFiltration.IsOppositeFiltration (0 : (w.A.res p.1.P).M.F) 0 := by unfold ValuedFiltration.IsOppositeFiltration; simp
  have hBasePlacedPairingTransport : conePairing (w.reduceFiltration p (Λ.toRealCoordinates X)) u ≤ conePairing u (k • w.reduceFiltration p (Λ.toRealCoordinates X)) + hOppositeFlagPair := by rw [hThresholdComparison]; exact hOtherBlockPairingsZero
  have hdist := dist_sq_box_isometry_le_pairing_error (fun z ↦ k • z) hg hConvolutionClosed h0 hAuxBlockDualPair hPointFixedByStabilizer huF hJointlyIndepLAndW hBaseAuxTopPairingZero hPlacedAuxTopPairingZero hdy hdu hBasePlacedPairingTransport
  have hCombinedSourceCompatibility := block_compatible_box _ sourceBlock (block_compatible_box _ sourceBlock hComponentConditions huX) hAuxTopSourceCompatibility
  rw [← box_zero_left (reverseMap.top (w.A.res p.1.P))] at hC
  have hcap := pairing_le_of_box_complement (fun z ↦ k • z) hg hConvolutionClosed h0 (H := 0) (υ := υ) hAuxBlockDualPair hPointFixedByStabilizer huF hJointlyIndepLAndW hSourceBlockDualPair hCombinedSourceCompatibility hPartnerSourceCompatibility
    hPolynomialOrImageBound hC hAuxiliaryBoxCompatibility hTerminalPairCondition hFa (hBaseComplementPairingNonneg C hLowerProfileMeasurable) (hIdempotentImageClosed C hLowerProfileMeasurable) (by simp) (by simp) hBaseAuxTopPairingZero.le hPlacedAuxTopPairingZero.le hκ (by simp) hPlacedPairingLowerBound
  have hComparisonBaseGeHundred : (0 : ℝ) ≤ comparisonBase := by linarith [K.outer_scale_ge_hundred]
  have hApproximationDegreeBound : radialNorm (w.reduceFiltration p (Λ.toRealCoordinates X)) ≤ comparisonBase ^ 3 := by
    rw [(w.reduceFiltration_mean_eq p _).2]
    exact (pow_le_pow_iff_left₀ (radial_norm_nonneg _) (by positivity) two_ne_zero).1 (by rw [← pow_mul]; simpa using hΦ)
  have hP1 := IsGridStep.projection_comparison_le (w.reduceFiltration p (Λ.toRealCoordinates X) ⊞₂ u) (reverseMap.top (w.A.res p.1.P))
  have hP2 := IsGridStep.projection_comparison_le (w.reduceFiltration p (Λ.toRealCoordinates X)) u
  exact pairing_le_of_displacement_error_bounds hdist hcap sc.entropy_drop_pos.le (by linarith) (by linarith) han (by simp [radialNorm]) he hFanoErrorBound (by unfold fanoBound; positivity)

namespace FrobeniusPairingComparison


open Classical in
/-- Sufficiently large exponents give the local pairing estimate in the case of the identity automorphism. -/
theorem exists_identity_local_pairing_threshold (hH : HasStepDigitPatternLifts L) : ∃ localPairingThreshold : ℕ, 10 ≤ localPairingThreshold ∧ ∀ c₂ : ℕ, localPairingThreshold ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF →
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' ↦ (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (V : ∀ α, DigitSampleSpace → Θ α) (Ps : Finset (LiftedFiltration L)) (s : κ → LiftedFiltration L → ℝ),
      IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s → σ = 1 →
    ∀ U : FrobeniusPairingData w c c₂ cF sc g σ iA tileEnd S q J X V Ps, letI := U.lv.stageModulusNeZero; ∀ p (hp : p ∈ Ps),
    ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) →
      conePairing (w.reduceFiltration p (U.lv.Λ.toRealCoordinates U.lv.extendedSamples)) (fiberResidueSplice w p U.lv.extendedSamples Sum.inl t) ≤
        ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) +
          sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ) := by
  obtain ⟨sliceExponentThreshold, -, hg⟩ := exists_tensor_power_slice_ge (L := L) hH
  refine ⟨max 10 sliceExponentThreshold, le_max_left _ _, fun c₂ hc₂ cF hcF ↦ ?_⟩
  have hAuxiliaryNumericBound := le_trans (le_max_left _ _) hc₂
  obtain ⟨c₁, h₁⟩ := exists_tower_aux_modulus_small (L := L) c₂ cF hAuxiliaryNumericBound
  obtain ⟨c₃, h₃⟩ := exists_tower_card_le_scale_pow_four (L := L) c₂ cF hAuxiliaryNumericBound
  obtain ⟨c₄, h₄⟩ := exists_tower_norm_preservation_threshold (L := L) c₂ cF hAuxiliaryNumericBound
  refine ⟨max c₁ (max c₃ c₄), ?_⟩
  intro c hc w sc g σ κ _ _ iA tileEnd S q _ J Θ _ _ _ X V Ps s hC _ U
  letI := U.lv.stageModulusNeZero
  intro p hp t ht
  set K := U.ctx p hp
  have hReindexedProfileFormula := U.stage_profiles_admissible p hp
  have hSeqDefectEq := (locally_uniform_pair_iff.1 U.lv.extended_samples_uniform_with_side).1
  obtain ⟨k, hk⟩ := K.rounding_parameter_is_prime_pow
  haveI : NeZero K.Γ := ⟨by rw [hk]; exact pow_ne_zero _ p.1.P.2.ne_zero⟩
  obtain ⟨E, hE, hI⟩ := exists_uniform_indep_of_local (κ → modularBasisCoordinates w.D K.Γ) hSeqDefectEq.1
  have hdvd : liftedRationalPrime p ∣ K.Γ := hk ▸ dvd_pow_self _ fun h0 ↦ by
    have h := K.cube_scale_le_rounding_parameter
    rw [hk, h0, pow_zero, Nat.cast_one] at h
    have := (CoordinateContraction.scale_and_basis_bounds_of_context K).1
    have := K.outer_scale_ge_hundred
    linarith [one_lt_pow₀ (by nlinarith : (1 : ℝ) < (extendScaleGrid g sc.T).β * sc.T) (by norm_num : 3 ≠ 0)]
  simpa using hg c₂ (by omega) cF hcF w U.sc₂ (extendScaleGrid g sc.T) sc.T σ p κ K (FrobeniusStageIndex κ Ps sc.n)
    (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q) (frobeniusStageProfile g σ sc.n iA tileEnd S) _ U.lv.Λ le_rfl hReindexedProfileFormula (h₃ c (by omega) w sc g σ κ iA tileEnd S q J Θ X V Ps s hC U) U.lv.extendedSamples hSeqDefectEq (h₄ c (by omega) w sc g σ κ iA tileEnd S q J Θ X V Ps s hC U)
    Sum.inl Sum.inl_injective (K.projective_family_moduli_of_admissible fun α ↦ hReindexedProfileFormula.2 (Sum.inl α)) K.Γ (fun α o ↦ E o α) (locally_uniform_pair_iff.2 ⟨hSeqDefectEq, hE, hI.symm⟩) hdvd (fun α ↦ (h₁ c (by omega) w sc g σ κ iA tileEnd S q J Θ X V Ps s hC U p hp α).2) 0 (Or.inl rfl) t ht 0 0 le_rfl
    (by simp) (by simp)

end FrobeniusPairingComparison

end FrobeniusPairingEstimates

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
end
end
