module

public import Amplification.Galois.TiledProfileAssembly
public import Amplification.Galois.TwistedCarryCoupling
public import NumberFieldTransfer.Filtrations.LocalShearTransfer
public import Amplification.Galois.FiniteProbeComparisons
public import DigitFiltration.Replication.IndependentCones
public import NumberFieldTransfer.Filtrations.InvariantDecomposition
public import Amplification.Galois.ThetaWitnesses
public import DigitFiltration.Lifts.PlaneWindowEstimates
public import Amplification.Lifts.ResidueTowerPairings
public import NumberFieldTransfer.Nodes.DivisorReduction
public import DigitFiltration.Windows.StandardFrames
public import DigitFiltration.Profiles.GaussianMomentBoundsPart2
public import DigitFiltration.Windows.AnalyticSetup
public import DigitFiltration.Equivariance.PrimePowerActions
public import ShuktaDegree.Nodes.GridMidpointEstimates
public import Amplification.Windows.InterpolationScales
public import Amplification.Lifts.ShiftedStepProfiles
public import Amplification.Windows.QuarticTiles
public import Amplification.Windows.ModulusBootstrap
public import Amplification.Galois.StepTruncationTransfer
public import NumberFieldTransfer.Frobenius.RoundedModuli
public import NumberFieldTransfer.Sampling.BasisResidueDecoding
public import DigitFiltration.Assembly.ProfileOrder
public import DigitFiltration.Profiles.LogarithmicPairings
public import Amplification.Galois.IndicatorLiftBootstrap
public import DigitFiltration.Assembly.FlatDigitBoxes
public import NumberFieldTransfer.Scalars.PrimeComponents
public import Filtration.Valued.OppositePairings
public import NumberFieldTransfer.Scalars.IntegralCoordinates
public import DigitFiltration.Probability.FreshBlockSampling
public import DigitFiltration.Probability.StabilizerGeometry
public import DigitFiltration.Profiles.GaussianMomentBounds
public import Amplification.Lifts.CenteredComparisons
public import DigitFiltration.Projective.SlicesAndFlats

/-! Constructs step-box shear paths and uses disjoint replication and equivariant coupling to obtain rational adjusted-degree approximants. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped NNReal NumberField BigOperators
namespace ShuktaAnalysis.Field.GaloisShuktaAnalysis
open Shukta MetricCone Shukta.DigitFiltrations ShuktaAnalysis.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ShuktaAnalyticData L)

namespace ShearCongruenceBounds

variable {w} {sc : DigitApproximationScales} {g : IsScaledIntegral} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {FirstLabelType SecondLabelType : Type} [Fintype FirstLabelType] [DecidableEq FirstLabelType] [Fintype SecondLabelType] [DecidableEq SecondLabelType]
  {N : ℕ} [NeZero N] {coordinateModuli : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (coordinateModuli γ)]

/-- The modular lift of a natural integer shear agrees with the integral shear except on a set of probability at most the inverse scale power. -/
theorem nat_shear_lift_mismatch_le (shearProfileData : SingleShearTransferDatum w sc g c σ₀ σ₁ FirstLabelType SecondLabelType N coordinateModuli) (hc : 1000 ≤ c) {P v : ℕ} (hP : (P : ℝ) ≤ sc.T)
    (statusFlagWeight : v ≤ P) :
    uniformEventProb (fun o => w.liftBasisVariable 1 (w.translateBasisVariable 1 shearProfileData.X (fun o => ((v : ℤ) : 𝓞 L) * w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j)) o)) o ≠
      w.liftBasisVariable 1 shearProfileData.X o + ((v : ℤ) : 𝓞 L) * w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
  have hT := sc.hundred_le_scale
  have hT1 : 1 ≤ sc.T := by linarith
  have hv : |(v : ℤ)| ≤ (P : ℤ) + 2 := by rw [abs_of_nonneg (by positivity)]; omega
  refine (ShearedNodeConstruction.prob_shearedX_lift_mismatch_le shearProfileData (v : ℤ) hv).trans ?_
  have hD : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := Nat.one_le_cast.mpr Fintype.card_pos
    nlinarith [shearProfileData.card, Nat.cast_nonneg (α := ℝ) (Fintype.card w.D)]
  rw [div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos N)), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  push_cast
  refine le_trans ?_ shearProfileData.base_modulus_N_bounds.1
  calc _ ≤ sc.T * (sc.T ^ 2 * coordinateModuli (.inr shearProfileData.j)) * sc.T ^ 901 := by
            gcongr
            nlinarith
       _ = coordinateModuli (.inr shearProfileData.j) * sc.T ^ 904 := by ring
       _ ≤ _ := by gcongr; omega

end ShearCongruenceBounds

namespace DisjointBlockApproximation

theorem rational_filtration_estimate (h : Ext L) {y : h.W.M.F} (hy : h.IsFinitelyGeneratedFiltration y) : ∃ I : Finset RichIndex, IsFixedOffCoordinates I y := by
  have := hy.1.fintype
  choose f hf using fun S : Set.range y.step => exists_finite_support_of_generated (W := h.W) (S.2.choose_spec ▸ hy.2 _)
  refine ⟨Finset.univ.sup f, supported_filtration_of_steps fun t => RankedSubspaceSystem.generated_mem_generated_closure ?_⟩
  exact OrthogonalizationSupports.generated_subspace_mono_generators
    (generating_steps_mono_support (Finset.le_sup (Finset.mem_univ ⟨_, t, rfl⟩))) (hf ⟨_, t, rfl⟩)

end DisjointBlockApproximation

theorem box_fold_dist_sq_eq_of_disjoint {h : NumberFieldLocalShuktaData L} {σ : Type} [DecidableEq σ] (BlockCoordinate : σ → Finset RichIndex) (y b : σ → h.W.M.F)
    (hy : ∀ k, IsFixedOffCoordinates (BlockCoordinate k) (y k)) (hb : ∀ k, IsFixedOffCoordinates (BlockCoordinate k) (b k)) (hy0 : ∀ k, IsNonpositiveOnFixedPoints (y k))
    (hWitnessSecondCondition : ∀ k, IsNonpositiveOnFixedPoints (b k)) :
    ∀ l : List σ, l.Pairwise (fun a c => Disjoint (BlockCoordinate a) (BlockCoordinate c)) →
      dist ((l.map y).foldr (· ⊞₂ ·) 0) ((l.map b).foldr (· ⊞₂ ·) 0) ^ 2 =
        (l.map fun k => dist (y k) (b k) ^ 2).sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons j l ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    have hjl : Disjoint (BlockCoordinate j) (l.toFinset.biUnion BlockCoordinate) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hp.1 k (List.mem_toFinset.mp hk)
    have hon : ∀ u : σ → h.W.M.F, (∀ k, IsFixedOffCoordinates (BlockCoordinate k) (u k)) →
        IsFixedOffCoordinates (l.toFinset.biUnion BlockCoordinate) ((l.map u).foldr (· ⊞₂ ·) 0) := fun u hu =>
      ShuktaAnalysis.box_fold_mem_of_is_cone (fixed_off_is_closed_cone _).1 u l fun k hk =>
        (hu k).mono (Finset.subset_biUnion_of_mem BlockCoordinate (List.mem_toFinset.mpr hk))
    rw [← ih hp.2]
    have pair := h.box_pairing_identities_disjoint_support _ _ hjl
    have e1 := (pair _ _ _ _ (hy j) (hy j) (hon y hy) (hon y hy)).2.2
    have e2 := (pair _ _ _ _ (hb j) (hb j) (hon b hb) (hon b hb)).2.2
    have e3 := (pair _ _ _ _ (hy j) (hb j) (hon y hy) (hon b hb)).2.2
    simp only [dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, e1, e2, e3,
      (nonpositive_on_fixed_iff_proj_eq_zero _).mp (hy0 j),
      (nonpositive_on_fixed_iff_proj_eq_zero _).mp (hWitnessSecondCondition j), cone_pairing_zero_left]
    ring

theorem exists_rational_block_approximants {Γ sideSampleType : Type} [Fintype Γ] [Fintype sideSampleType] (shearFiltrationMap : (DigitSampleSpace → Γ) → w.W.M.F) (hTermBudgetBounds : Eqv shearFiltrationMap)
    (hShearImageReplicationBound : ∀ X, IsLocallyUniform X → IsNonpositiveOnFixedPoints (shearFiltrationMap X)) {R D ε' δ : ℝ}
    (hy₀ : ∀ X, IsLocallyUniform X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (shearFiltrationMap X) ≤ ε' ∧ radialNorm (projGloballyFixed y₀) ≤ δ)
    {N : ℕ} (hN : 1 ≤ N) (replicateSamples : Fin N → DigitSampleSpace → Γ) (replicateSideSamples : Fin N → DigitSampleSpace → sideSampleType)
    (hu : ∀ i, IsLocallyUniform (commonRefinement (replicateSamples i) (replicateSideSamples i)))
    (I : Fin N → Finset RichIndex) (hIn : ∀ i, DependsOn (commonRefinement (replicateSamples i) (replicateSideSamples i)) (I i : Set RichIndex))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) :
    ∃ y : Fin N → w.W.M.F, (∀ i, w.IsRat (y i) R D) ∧ (∀ i, dist (y i) (shearFiltrationMap (replicateSamples i)) ≤ ε') ∧
      dist (finsetBoxFold Finset.univ y) (finsetBoxFold Finset.univ fun i => shearFiltrationMap (replicateSamples i)) ≤ √N * ε' + N * δ ∧
      ∀ i j, i ≠ j → ∀ u : w.W.M.F, IsNonpositiveOnFixedPoints u → IsFixedOverVariable (commonRefinement (replicateSamples j) (replicateSideSamples j)) u → conePairing (y i) u = 0 := by
  classical
  have hUniformX i := (locally_uniform_pair_iff.mp (hu i)).1
  have hPrimarySampleDependsOnBlock : ∀ i, DependsOn (replicateSamples i) (I i : Set RichIndex) := fun i ω ω' h => congrArg Prod.fst (hIn i h)
  choose approx hComponentRational hComponentApproxDistance hComponentResidualNorm using fun i => hy₀ (replicateSamples i) (hUniformX i)
  choose K hK using fun i => DisjointBlockApproximation.rational_filtration_estimate w.toExt (hComponentRational i).fin
  obtain ⟨g, J, hFirstLocalRenaming, hFreshBlocksPairwiseDisjoint⟩ := exists_disjoint_fresh_renamings Finset.univ (fun i => K i \ I i) (Finset.univ.biUnion I)
  have hSubset i := Finset.subset_biUnion_of_mem I (Finset.mem_univ i)
  have hJI i j :=
    ((Finset.disjoint_union_right.mp (hFirstLocalRenaming i (Finset.mem_univ i)).2).2).mono_right (hSubset j)
  have hDisjoint : ∀ i, Disjoint (K i \ I i ∪ J i) (I i) := fun i =>
    Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint, hJI i i⟩
  have hRename i := (hFirstLocalRenaming i (Finset.mem_univ i)).1.renaming.1
  have hRenamingFixesPrimarySamples i := Renaming.rename_eq_of_disjoint_support (hRename i) (hDisjoint i) (hPrimarySampleDependsOnBlock i)
  have hBg : ∀ i, g i • shearFiltrationMap (replicateSamples i) = shearFiltrationMap (replicateSamples i) := fun i => by rw [hTermBudgetBounds (g i) (replicateSamples i) (hUniformX i), hRenamingFixesPrimarySamples i]
  have hyL : ∀ i, IsFixedOffCoordinates (I i ∪ J i) (g i • approx i) := fun i =>
    IsFixedOffCoordinates.is_convergent_basis_average ((hK i).mono (by rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right))
      (hFirstLocalRenaming i (Finset.mem_univ i)).1 (hDisjoint i).symm
  have hFixedOff : ∀ i, IsFixedOffCoordinates (I i ∪ J i) (shearFiltrationMap (replicateSamples i)) := fun i =>
    (hTermBudgetBounds.idempotent_fixes_image (hUniformX i)).fixed_off_of_depends_on ((hPrimarySampleDependsOnBlock i).mono (by exact_mod_cast Finset.subset_union_left))
  have hJointUniform : Pairwise fun i j => Disjoint (I i ∪ J i) (I j ∪ J j) := fun i j hij =>
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hId hij, (hJI j i).symm⟩,
      Finset.disjoint_union_right.mpr ⟨hJI i j, hFreshBlocksPairwiseDisjoint i (Finset.mem_univ i) j (Finset.mem_univ j) hij⟩⟩
  have hdist : ∀ i, dist (g i • approx i) (shearFiltrationMap (replicateSamples i)) ≤ ε' := fun i => by
    rw [← hBg i, _root_.dist_smul]; exact hComponentApproxDistance i
  have hyp i := (global_proj_invariant_under_smul (g i) (approx i)).1
  have hB0 i := hShearImageReplicationBound _ (hUniformX i)
  refine ⟨fun i => g i • approx i, fun i => ShuktaAnalyticData.IsRat.g w (hComponentRational i) (g i), hdist, ?_, ?_⟩
  · let z i := w.extensionRules (g i • approx i)
    rw [add_comm]
    refine (dist_triangle _ (finsetBoxFold Finset.univ z) _).trans (add_le_add ?_ ?_)
    · refine (dist_finset_box_fold_le_sum _ _ _).trans ?_
      rw [show (N : ℝ) * δ = ∑ _ : Fin N, δ by simp]
      refine Finset.sum_le_sum fun i _ => ?_
      unfold z
      rw [dist_comm, (w.orthogonal_projection_decomposition _).2.2, hyp]
      exact hComponentResidualNorm i
    have hε : 0 ≤ ε' := le_trans dist_nonneg (hdist ⟨0, hN⟩)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), show (N : ℝ) * ε' ^ 2 = ∑ _ : Fin N, ε' ^ 2 by simp]
    refine le_of_eq_of_le (box_fold_dist_sq_eq_of_disjoint (h := w.toNumberFieldLocalShuktaData) (fun i => I i ∪ J i) z
      (fun i => shearFiltrationMap (replicateSamples i)) (fun i => (w.orthogonal_component_preserves_support _ _ (replicateSamples i)).1 (hyL i)) hFixedOff
      (fun i => (w.orthogonal_projection_decomposition _).1) hB0 Finset.univ.toList
      ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac => hJointUniform hac)) ?_
    rw [Finset.sum_map_toList]
    refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg ?_ 2
    have h := (w.dist_orthogonal_projection_le _ _).trans (hdist i)
    rwa [w.orthogonal_projection_eq_of_orthogonal _ (hB0 i)] at h
  · intro i j hij u hu hfix
    have hCrossTestOnBlock : IsFixedOffCoordinates (I j) u := hfix.fixed_off_of_depends_on (hIn j)
    have hd : Disjoint (I i ∪ J i) (I j) := (hJointUniform hij).mono_right Finset.subset_union_left
    rw [(w.box_pairing_identities_disjoint_support (I i ∪ J i) (I j) hd (g i • approx i) 0 u 0 (hyL i) (fixed_off_is_closed_cone _).1.zero hCrossTestOnBlock
      (fixed_off_is_closed_cone _).1.zero).2.1, (nonpositive_on_fixed_iff_proj_eq_zero _).mp hu, cone_pairing_zero_right]

theorem roundedScaleBound (hI : HasIsometricPartitionEmbedding w.toNumberFieldLocalShuktaData) {Γ sideSampleType : Type} [Fintype Γ] [Fintype sideSampleType] (Θ : LiftedFiltration L → Type)
    [∀ p, Fintype (Θ p)] [∀ p, Nonempty (Θ p)] (Ps : Finset (LiftedFiltration L))
    (shearFiltrationMap : (DigitSampleSpace → Γ) → w.W.M.F) (hTermBudgetBounds : Eqv shearFiltrationMap) (hShearImageReplicationBound : ∀ X, IsLocallyUniform X → IsNonpositiveOnFixedPoints (shearFiltrationMap X))
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hy₀ : ∀ X, IsLocallyUniform X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (shearFiltrationMap X) ≤ ε') (hζ : ∀ X, IsLocallyUniform X → radialNorm (shearFiltrationMap X) ≤ ζ)
    (t : LiftedFiltration L → (DigitSampleSpace → Γ × sideSampleType) → w.W.M.F) (ht : ∀ p, IsEquivariantReplicationFamily (t p))
    (htp : ∀ p E, IsLocallyUniform E → IsFiniteSupportFiltrationImage w.toNumberFieldLocalShuktaData (t p E))
    (r : (p : LiftedFiltration L) → (DigitSampleSpace → Θ p) → w.W.M.F) (hr : ∀ p, Eqv (r p))
    (hr0 : ∀ p G, IsLocallyUniform G → IsNonpositiveOnFixedPoints (r p G)) (γ ϱ : LiftedFiltration L → ℝ)
    (hγ : ∀ p ∈ Ps, ∀ (X : DigitSampleSpace → Γ) (Rx : DigitSampleSpace → sideSampleType) (G : DigitSampleSpace → Θ p), IsLocallyUniform (commonRefinement (commonRefinement X Rx) G) →
      γ p ≤ (w.toPlaceEmbedding p).b (shearFiltrationMap X) ((w.toPlaceEmbedding p).centeredFiltrationLift (t p (commonRefinement X Rx) ⊞₂ r p G)))
    (hShiftNonneg : ∀ p ∈ Ps, ∀ (X : DigitSampleSpace → Γ) (Rx : DigitSampleSpace → sideSampleType) (G : DigitSampleSpace → Θ p), IsLocallyUniform (commonRefinement (commonRefinement X Rx) G) →
      radialNorm (t p (commonRefinement X Rx) ⊞₂ r p G) ≤ ϱ p ∧ radialNorm (r p G) ≤ ϱ p)
    {N : ℕ} (hN : 1 ≤ N) (replicateSamples : Fin N → DigitSampleSpace → Γ) (replicateSideSamples : Fin N → DigitSampleSpace → sideSampleType)
    (hU : IsLocallyUniform fun ω i => (replicateSamples i ω, replicateSideSamples i ω)) (ν : w.PrimeLocalPointFamily) (hν : ν.supp = Ps)
    (hNuNoFixedPoint : ∀ p ∈ Ps, ν.n p = (w.toPlaceEmbedding p).centeredFiltrationLift (finsetBoxFold Finset.univ fun i => t p (commonRefinement (replicateSamples i) (replicateSideSamples i)))) :
    let ε'' : ℝ := (w.fieldConstant + 1) * ε' + δ
    let S : ℝ := N * (w.fieldConstant * R + 2)
    let graphDegreeError : ℝ := 2 * N * w.fieldConstant * S * Real.log (2 * S / δ)
    ∃ y : w.W.M.F, w.IsRat y (2 * S) (N * D + graphDegreeError) ∧
      dist y (finsetBoxFold Finset.univ fun i => shearFiltrationMap (replicateSamples i)) ≤ √N * ε'' + 5 * N * δ ∧
      w.localPointAdjustedFiltrationDegree ν y ≤ N * D - ∑ p ∈ Ps, w.normalizedPrimeLogWeight p *
        (N * (γ p - ε'' * ϱ p) - (√N * (ζ + ε'') + 32 * N ^ 2 * δ) * ϱ p) + graphDegreeError := by
  intro err S graphDegreeError
  have hc : (100 : ℝ) ≤ w.fieldConstant := w.uniform_field_degree_estimates.hundred
  have hCR : 1 ≤ w.fieldConstant * R := by nlinarith
  have hSmall (X) (hX : IsLocallyUniform X) : ∃ y, w.IsRat y (w.fieldConstant * R) (D + w.fieldConstant * R * Real.log (2 * R / δ)) ∧
      dist y (shearFiltrationMap X) ≤ err ∧ radialNorm (projGloballyFixed y) ≤ δ := by
    obtain ⟨x, hx, hd⟩ := hy₀ X hX
    obtain ⟨I, hI⟩ := DisjointBlockApproximation.rational_filtration_estimate w.toExt hx.fin
    obtain ⟨y, -, -, -, hy, hxy, hp, -⟩ := w.uniform_field_degree_estimates.small_invariant_part_approximation x R D δ I ∅ hx hI hR hδ hδ1
    have hz := EntropyProjection.projected_norm_le_add_dist x (shearFiltrationMap X)
    rw [(nonpositive_on_fixed_iff_proj_eq_zero _).mp (hShearImageReplicationBound X hX), radial_norm_zero, zero_add] at hz
    refine ⟨y, hy, (dist_triangle _ x _).trans ?_, hp⟩
    unfold err
    linarith only [hd, hxy, mul_le_mul_of_nonneg_left (hz.trans hd) (by positivity : 0 ≤ w.fieldConstant)]
  obtain ⟨hUniform, hIndep⟩ := (locally_uniform_pi_iff (E := fun i => commonRefinement (replicateSamples i) (replicateSideSamples i))).mp hU
  obtain ⟨g, I, hId, hIn⟩ := hIndep.exists_disjoint_support_realization
  let A i := renameDigits g (replicateSamples i)
  let B i := renameDigits g (replicateSideSamples i)
  let moved : w.PrimeLocalPointFamily := ⟨ν.supp, fun p => (w.localSubspaceAction p).actSpacePt g (ν.n p),
    fun p => ((w.localSubspaceAction p).integerMatrixDegreeDefect g (ν.n p).pt.2).trans (ν.integerMatrixDegreeDefect p)⟩
  have hU' : IsLocallyUniform fun ω i => (A i ω, B i ω) := hU.renameDigits g
  obtain ⟨hu, hi⟩ := (locally_uniform_pi_iff (E := fun i => commonRefinement (A i) (B i))).mp hU'
  obtain ⟨y, hyR, hdist, hyb, hyo⟩ := exists_rational_block_approximants w shearFiltrationMap hTermBudgetBounds hShearImageReplicationBound hSmall hN A B hu I hIn hId
  classical
  choose G J hFreshSupportDisjoint hBaseLabelUniform hFreshSampleCoordinateWitness using fun p => exists_fresh_uniform_block (Θ p) (Finset.univ.biUnion I)
  have hFreshSampleDependsOnBlock p := DigitProbabilityLemmas.depends_on_of_realizes_base_block (hFreshSampleCoordinateWitness p)
  let E i := commonRefinement (A i) (B i)
  let T p i := t p (E i)
  let u p := r p (G p)
  have hJI p j : Disjoint (J p) (I j) :=
    (hFreshSupportDisjoint p).symm.mono_right (Finset.subset_biUnion_of_mem I (Finset.mem_univ j))
  have hJoint p i : IsLocallyUniform (commonRefinement (E i) (G p)) :=
    locally_uniform_pair_iff.mpr ⟨hu i, hBaseLabelUniform p,
      indep_of_disjoint_coordinate_support (hIn i) (hFreshSampleDependsOnBlock p) (hJI p i).symm⟩
  let i0 : Fin N := ⟨0, hN⟩
  have shift p hp i := hShiftNonneg p hp _ _ _ (hJoint p i)
  have hLiftNonneg p hp := (radial_norm_nonneg _).trans (shift p hp i0).2
  have fixed p i := (ht p).eqv.idempotent_fixes_image (hu i)
  have bound p i := (ht p).replication_bound _ (hu i)
  have total p : IsNonpositiveOnFixedPoints (finsetBoxFold Finset.univ (T p)) :=
    admissible_box_fold (h := w.toNumberFieldLocalShuktaData) _ (bound p) _
  have hX i := (locally_uniform_pair_iff.mp (hu i)).1
  have hx (i) : IsNonpositiveOnFixedPoints (shearFiltrationMap (A i)) ∧
      IsFixedOverVariable (E i) (shearFiltrationMap (A i)) :=
    ⟨hShearImageReplicationBound _ (hX i), (hTermBudgetBounds.idempotent_fixes_image (hX i)).mono
      fun _ _ h => congrArg Prod.fst h⟩
  have hFixed p := (hr p).idempotent_fixes_image (hBaseLabelUniform p)
  have hLocalOffsetAdmissible p := hr0 p (G p) (hBaseLabelUniform p)
  have hζ0 := (radial_norm_nonneg _).trans (hζ _ (hX i0))
  have hb : radialNorm (finsetBoxFold Finset.univ fun i => shearFiltrationMap (A i)) ≤ √N * ζ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [(box_pair_exchange_identity (h := w.toNumberFieldLocalShuktaData) hi hx hx).2.1,
      mul_pow, Real.sq_sqrt (by positivity), show (N : ℝ) * ζ ^ 2 = ∑ _ : Fin N, ζ ^ 2 by simp]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (radial_norm_nonneg _) (hζ _ (hX i)) 2
  have add := w.toNumberFieldLocalShuktaData.replication_bound_smul_box.2.1
  have hall p := add _ _ (total p) (hLocalOffsetAdmissible p)
  let x p := finsetBoxFold Finset.univ (T p) ⊞₂ u p
  have hxy : ∀ p ∈ Ps, ∀ i, γ p - err * ϱ p ≤ (w.toPlaceEmbedding p).b (y i) ((w.toPlaceEmbedding p).centeredFiltrationLift (x p)) := by
    intro p hp i
    have hlip := centered_lift_pairing_error_le (w.toPlaceEmbedding p) (hyR i).mean (hx i).1.slopeMoment
      ((w.toPlaceEmbedding p).centered_lift_metric_and_slope (T p i ⊞₂ u p) 0).2.1
    rw [(w.toPlaceEmbedding p).dist_centered_lift_origin, center_eq_self_of_slope_moment_zero
      (add _ _ (bound p i) (hLocalOffsetAdmissible p)).slopeMoment] at hlip
    have hm := mul_le_mul (hdist i) (shift p hp i).1 (radial_norm_nonneg _)
      (dist_nonneg.trans (hdist i))
    have hg := hγ p hp _ _ _ (hJoint p i)
    refine le_trans ?_ (local_pairing_le_add_other_blocks hI p (hyR i).mean (T p) I (fun j => htp p _ (hu j))
      (fun j => (fixed p j).mono (DigitProjectionLemmas.determined_by_restrict_of_depends_on (hIn j)))
      (bound p) i (fun j hj => hyo i j hj.symm _ (bound p j) (fixed p j)) (J p) (u p)
      ((hFixed p).mono (DigitProjectionLemmas.determined_by_restrict_of_depends_on (hFreshSampleDependsOnBlock p)))
      (hLocalOffsetAdmissible p) Finset.univ.toList (by simp) (Finset.nodup_toList _) (fun j _ => hJI p j)
      ((Finset.nodup_toList _).pairwise_of_forall_ne fun _ _ _ _ h => hId h))
    linarith only [hg, hm, (abs_le.mp hlip).1]
  have hCount : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn : ∀ p ∈ Ps, radialNorm (x p) ≤ 3 * N * ϱ p := by
    intro p hp
    unfold x
    have hi (i) : dist (T p i) 0 ≤ 2 * ϱ p := by
      refine (dist_triangle _ (T p i ⊞₂ u p) _).trans ?_
      rw [dist_left_box_eq_radial_norm, two_mul]
      exact add_le_add (shift p hp i).2 (shift p hp i).1
    have hs := dist_finset_box_fold_le_sum Finset.univ (T p) (fun _ => 0)
    rw [ShuktaAnalysis.finset_box_sum_const_zero] at hs
    have hs' := hs.trans (Finset.sum_le_sum fun i _ => hi i)
    simp at hs'
    show dist _ 0 ≤ _
    refine (dist_triangle _ (finsetBoxFold Finset.univ (T p)) _).trans ?_
    rw [dist_comm, dist_left_box_eq_radial_norm]
    have hu : radialNorm (u p) ≤ ϱ p := (shift p hp i0).2
    nlinarith only [hLiftNonneg p hp, hCount, hu, hs']
  have hnear : ∀ p ∈ Ps, dist ((w.toPlaceEmbedding p).centeredFiltrationLift (x p)) (moved.n p) ≤ ϱ p := by
    intro p hp
    have he : moved.n p = (w.toPlaceEmbedding p).centeredFiltrationLift (finsetBoxFold Finset.univ (T p)) := by
      show (w.localSubspaceAction p).actSpacePt g (ν.n p) = _
      rw [hNuNoFixedPoint p hp, ← NumberFieldLocalShuktaData.ultralimit_projection_equivariant, ← FilteredSubspaceSystem.smul_eq_act_on_filtration, smul_finset_box_fold]
      congr 2
      funext i
      exact (ht p).eqv g _ (hUniform i)
    rw [he]
    unfold x
    refine ((w.toPlaceEmbedding p).centered_lift_metric_and_slope _ _).1.trans ?_
    rw [center_eq_self_of_slope_moment_zero (hall p).slopeMoment, center_eq_self_of_slope_moment_zero (total p).slopeMoment,
      dist_comm, dist_left_box_eq_radial_norm]
    exact (shift p hp i0).2
  obtain ⟨v, hResultRational, hApprox, hVectorExclusion⟩ := local_point_sum_le_of_probe_bounds w (s := (Finset.univ : Finset (Fin N))) (N := N) (by simp) y
    (fun i _ => (hyR i).mean) (R := w.fieldConstant * R) (δ := δ) (S := S) (E := 4 * N * δ) (fun _ => D + w.fieldConstant * R * Real.log (2 * R / δ)) (fun _ => 0)
    (fun i _ => ⟨y i, hyR i, by simp⟩) hδ hδ1 hCR rfl (by simp)
  have hd : dist v (finsetBoxFold Finset.univ fun i => shearFiltrationMap (A i)) ≤ √N * err + 5 * N * δ := by
    linarith only [(dist_triangle _ _ _).trans (add_le_add hApprox hyb)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hResultRational
  have hNorm : radialNorm v ≤ √N * err + 5 * N * δ + √N * ζ :=
    (dist_triangle _ _ _).trans (add_le_add hd hb)
  have hS : S = N * (w.fieldConstant * R + 2) := rfl
  have hRS : R ≤ S := by rw [hS]; nlinarith only [hR, hc, hCount, hCR]
  have hLog := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith only [hR, hδ1] : 1 * δ ≤ 2 * R))
  have hLogMono : (N : ℝ) * (w.fieldConstant * R * Real.log (2 * R / δ)) ≤ N * w.fieldConstant * S * Real.log (2 * S / δ) := by
    rw [← mul_assoc, ← mul_assoc]
    gcongr
  have hLogarithmicErrorBound : graphDegreeError = 2 * (N * w.fieldConstant * S * Real.log (2 * S / δ)) := by unfold graphDegreeError; ring
  have hRenamedRationalBudget : w.IsRat v (2 * S) (N * D + graphDegreeError) := hResultRational.mono le_rfl (by rw [hLogarithmicErrorBound]; linarith only [hLogMono])
  refine ⟨g⁻¹ • v, by rw [FilteredSubspaceSystem.smul_eq_act_on_filtration]; exact hRenamedRationalBudget.actOnFiltration g⁻¹, ?_, ?_⟩
  · rw [← dist_smul g, smul_inv_smul, smul_finset_box_fold]
    convert hd using 2
    exact congrArg (finsetBoxFold Finset.univ) (funext fun i =>
      hTermBudgetBounds g _ (locally_uniform_pair_iff.mp (hUniform i)).1)
  · have he : w.localPointAdjustedFiltrationDegree moved v = w.localPointAdjustedFiltrationDegree ν (g⁻¹ • v) := by
      conv_lhs => rw [← smul_inv_smul g v, FilteredSubspaceSystem.smul_eq_act_on_filtration]
      unfold NumberFieldLocalShuktaData.localPointAdjustedFiltrationDegree
      rw [Ext.filtration_degree_renaming_eq w.toExt g (by
        rw [FilteredSubspaceSystem.smul_eq_act_on_filtration]
        exact (hResultRational.actOnFiltration g⁻¹).fin)]
      refine congrArg (w.numberFieldFiltrationDegree (g⁻¹ • v) - ·) ?_
      exact Finset.sum_congr rfl fun p _ => congrArg (w.normalizedPrimeLogWeight p * ·)
        (NumberFieldLocalShuktaData.ultralimit_pairing_equivariant w.toNumberFieldLocalShuktaData p g _ (ν.n p))
    rw [← he, hLogarithmicErrorBound]
    let u : w.PrimeLocalPointFamily :=
      ⟨Ps, fun p => (w.toPlaceEmbedding p).centeredFiltrationLift (x p), fun p => ((w.toPlaceEmbedding p).centered_lift_metric_and_slope (x p) 0).2.1⟩
    have h1 := hVectorExclusion u
    have hComponentIdentity : v.slopeMoment = 0 := hResultRational.mean
    have hP : ∀ P ∈ Ps,
        w.normalizedPrimeLogWeight P * (w.toPlaceEmbedding P).b v ((w.toPlaceEmbedding P).centeredFiltrationLift (x P)) - w.normalizedPrimeLogWeight P * (w.toPlaceEmbedding P).b v (moved.n P)
          - ∑ i, w.normalizedPrimeLogWeight P * (w.toPlaceEmbedding P).b (y i) ((w.toPlaceEmbedding P).centeredFiltrationLift (x P))
          + 4 * N * δ * (w.normalizedPrimeLogWeight P * radialNorm (x P))
        ≤ -(w.normalizedPrimeLogWeight P * (N * (γ P - err * ϱ P) - (√N * (ζ + err) + 32 * N ^ 2 * δ) * ϱ P)) := by
      intro P hPs
      have hl : 0 ≤ w.normalizedPrimeLogWeight P := div_nonneg (Real.log_nonneg (by exact_mod_cast (P.1.P.2.one_lt).le)) (Nat.cast_nonneg _)
      have hlip := abs_lift_pairing_error_le (w.toPlaceEmbedding P) hComponentIdentity ((w.toPlaceEmbedding P).centered_lift_metric_and_slope (x P) 0).2.1 (moved.integerMatrixDegreeDefect P)
      have hShiftNonneg := hLiftNonneg P hPs
      have hac := (abs_le.mp hlip).2.trans
        (mul_le_mul hNorm (hnear P hPs) dist_nonneg ((radial_norm_nonneg v).trans hNorm))
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hxy P hPs i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have hxs := mul_le_mul_of_nonneg_left (hn P hPs) (by positivity : 0 ≤ 4 * (N : ℝ) * δ)
      have hNN : (N : ℝ) * δ * ϱ P ≤ 4 * N ^ 2 * δ * ϱ P := by
        have : (N : ℝ) ≤ 4 * N ^ 2 := by nlinarith only [hCount]
        gcongr
      rw [← Finset.mul_sum, ← mul_sub, ← mul_sub, mul_left_comm (4 * (N : ℝ) * δ), ← mul_add, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith only [hac, hsum, hxs, hNN]) hl
    have hsum := Finset.sum_le_sum hP
    simp only [NumberFieldLocalShuktaData.localPointAdjustedFiltrationDegree, digitBoxSum, NumberFieldLocalShuktaData.weightedLocalPointDistance, u] at h1
    have hmoved : moved.supp = Ps := hν
    rw [NumberFieldLocalShuktaData.localPointAdjustedFiltrationDegree, hmoved]
    have hLocalDistOriginEqNorm : ∀ P, dist ((w.toPlaceEmbedding P).centeredFiltrationLift (x P)) ShiftedLatticeFiltration.o = radialNorm (x P) := fun P => by
      rw [(w.toPlaceEmbedding P).dist_centered_lift_origin (x P), center_eq_self_of_slope_moment_zero (hall P).slopeMoment]
    simp only [hLocalDistOriginEqNorm] at h1
    rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_neg_distrib] at hsum
    linarith only [h1, hsum, hLogMono]

namespace FrobeniusPairingEstimates

open ShuktaAnalysis

variable {g : IsScaledIntegral}

/-- Returns the base scale multiplied by the exponential of the grid index times the grid spacing. -/
def scaledGridLevel (g : IsScaledIntegral) (i : ℕ) : ℝ := g.β * Real.exp (i * g.η)

/-- Two step boxes have equal weights and depths differing by at most one, with every depth drop confined to the given scale window. -/
def IsUnitDepthDropOnWindow (A B : StepBoxUnion g) (lo hi : ℝ) : Prop :=
  ∀ i, A.φ i = B.φ i ∧ B.f i ≤ A.f i ∧ A.f i ≤ B.f i + 1 ∧
    (A.f i ≠ B.f i → lo ≤ scaledGridLevel g i ∧ scaledGridLevel g (i + 1) ≤ hi)

/-- Builds a step box with all weights one and the specified depth function. -/
def unitWeightStepBox (g : IsScaledIntegral) (f : ℕ → ℕ) : StepBoxUnion g where
  φ := fun _ => 1
  f := f
  step_weight_le_one := fun _ => le_rfl
  φ_one := fun _ _ => rfl

/-- Shifts the anchor index down by the floored logarithmic width corresponding to the prime divided by four. -/
def shearSplitIndex (g : IsScaledIntegral) (iA P : ℕ) : ℕ := iA - ⌊Real.log ((P : ℝ) / 4) / g.η⌋₊

/-- Decreases the depth below the split during the first phase and decreases the remaining upper depths during the final phase. -/
def shearResidualDepth (n iL : ℕ) (f : ℕ → ℕ) (j i : ℕ) : ℕ :=
  if j ≤ n then (if i < iL then f i - j else f i) else (if i < iL then 0 else f i - (j - (n + 1)))

/-- Keeps the anchor interval through the first phase and uses the zero-depth box thereafter. -/
def shearAnchorPath (g : IsScaledIntegral) (n iA tileEnd j : ℕ) : StepBoxUnion g :=
  if j ≤ n then g.intervalBlockBox iA tileEnd else unitWeightStepBox g fun _ => 0

def translatedFamilyGrowth (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (n iA tileEnd iL : ℕ) (S : StepBoxUnion g) (j : ℕ) : (L ≃ₐ[ℚ] L) → StepBoxUnion g :=
  galoisIndexedStepBoxes σ (shearAnchorPath g n iA tileEnd j) (unitWeightStepBox g (shearResidualDepth n iL S.f j))

theorem step_box_eq_of_weight_depth_eq {A B : StepBoxUnion g} (hφ : A.φ = B.φ) (hf : A.f = B.f) : A = B := by
  cases A
  cases B
  simp only [StepBoxUnion.mk.injEq]
  exact ⟨hφ, hf⟩

theorem gridLevel_mono (g : IsScaledIntegral) {i k : ℕ} (h : i ≤ k) : scaledGridLevel g i ≤ scaledGridLevel g k :=
  mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.log_step_pos.le)) g.base_scale_pos.le

theorem beta_le_scaled_grid_level (g : IsScaledIntegral) (i : ℕ) : g.β ≤ scaledGridLevel g i :=
  le_mul_of_one_le_right g.base_scale_pos.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.log_step_pos.le))

theorem anchor_path_depth_apply (g : IsScaledIntegral) (n iA tileEnd j i : ℕ) :
    (shearAnchorPath g n iA tileEnd j).f i = if j ≤ n then (if iA ≤ i ∧ i < tileEnd then 1 else 0) else 0 := by
  unfold shearAnchorPath
  split <;> rfl

theorem shear_path_zero_eq_original (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (n iA tileEnd iL : ℕ) (S : StepBoxUnion g) :
    translatedFamilyGrowth g σ n iA tileEnd iL S 0 = galoisIndexedStepBoxes σ (g.intervalBlockBox iA tileEnd) S := by
  funext τ
  refine step_box_eq_of_weight_depth_eq rfl (funext fun i => ?_)
  simp [translatedFamilyGrowth, galoisIndexedStepBoxes, shearAnchorPath, shearResidualDepth, unitWeightStepBox]

theorem shear_path_terminal_depth_zero (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (n iA tileEnd iL : ℕ) (S : StepBoxUnion g) (hS : ∀ i, S.f i ≤ n)
    (τ' : L ≃ₐ[ℚ] L) (i : ℕ) : (translatedFamilyGrowth g σ n iA tileEnd iL S (2 * n + 1) τ').f i = 0 := by
  have := hS i
  simp only [translatedFamilyGrowth, galoisIndexedStepBoxes, unitWeightStepBox, anchor_path_depth_apply]
  unfold shearResidualDepth
  split_ifs <;> omega

/-- In the first phase, only the distinguished automorphism changes, and its depth drops lie in the lower scale window. -/
theorem shear_path_low_step_drop (g : IsScaledIntegral) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA tileEnd iL : ℕ) (S : StepBoxUnion g) {j : ℕ} (hj : j < n) :
    (∀ τ', τ' ≠ σ → translatedFamilyGrowth g σ n iA tileEnd iL S (j + 1) τ' = translatedFamilyGrowth g σ n iA tileEnd iL S j τ') ∧
      IsUnitDepthDropOnWindow (translatedFamilyGrowth g σ n iA tileEnd iL S j σ) (translatedFamilyGrowth g σ n iA tileEnd iL S (j + 1) σ) g.β (scaledGridLevel g iL) := by
  refine ⟨fun τ h => step_box_eq_of_weight_depth_eq rfl (funext fun i => ?_), fun i => ⟨rfl, ?_⟩⟩
  · simp [translatedFamilyGrowth, galoisIndexedStepBoxes, h, shearAnchorPath, hj.le, show j + 1 ≤ n from hj]
  · simp only [translatedFamilyGrowth, galoisIndexedStepBoxes, unitWeightStepBox, ite_eq_right hσ, ite_true, zero_add, shearResidualDepth, ite_eq_left hj.le, ite_eq_left (show j+1 ≤ n from hj)]
    split
    · exact ⟨by omega, by omega, fun _ => ⟨beta_le_scaled_grid_level g i, gridLevel_mono g (by omega)⟩⟩
    · simp

/-- At the middle transition, only the identity component changes, by dropping the anchor interval depth. -/
theorem shear_path_anchor_step_drop (g : IsScaledIntegral) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA tileEnd iL : ℕ) (S : StepBoxUnion g)
    (hS : ∀ i, S.f i ≤ n) :
    (∀ τ', τ' ≠ 1 → translatedFamilyGrowth g σ n iA tileEnd iL S (n + 1) τ' = translatedFamilyGrowth g σ n iA tileEnd iL S n τ') ∧
      IsUnitDepthDropOnWindow (translatedFamilyGrowth g σ n iA tileEnd iL S n 1) (translatedFamilyGrowth g σ n iA tileEnd iL S (n + 1) 1) (scaledGridLevel g iA) (scaledGridLevel g tileEnd) := by
  refine ⟨fun τ h => step_box_eq_of_weight_depth_eq rfl (funext fun i => ?_), fun i => ⟨rfl, ?_⟩⟩
  · simp [translatedFamilyGrowth, galoisIndexedStepBoxes, unitWeightStepBox, h, shearResidualDepth, Nat.sub_eq_zero_of_le (hS i)]
  · simp only [translatedFamilyGrowth, galoisIndexedStepBoxes, unitWeightStepBox, ite_true, ite_eq_right hσ.symm, add_zero, anchor_path_depth_apply,
      ite_eq_left (Nat.le_refl n), ite_eq_right (Nat.not_succ_le_self n)]
    split
    · rename_i h
      exact ⟨by omega, by omega, fun _ => ⟨gridLevel_mono g h.1, gridLevel_mono g h.2⟩⟩
    · simp

/-- In the final phase, only the distinguished component changes, with depth drops between the split and anchor scales. -/
theorem shear_path_high_step_drop (g : IsScaledIntegral) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA tileEnd iL : ℕ) (S : StepBoxUnion g)
    (hS0 : ∀ i, iA ≤ i → S.f i = 0) {r : ℕ} (hr : r < n) :
    (∀ τ', τ' ≠ σ → translatedFamilyGrowth g σ n iA tileEnd iL S (n + 2 + r) τ' = translatedFamilyGrowth g σ n iA tileEnd iL S (n + 1 + r) τ') ∧
      IsUnitDepthDropOnWindow (translatedFamilyGrowth g σ n iA tileEnd iL S (n + 1 + r) σ) (translatedFamilyGrowth g σ n iA tileEnd iL S (n + 2 + r) σ)
        (scaledGridLevel g iL) (scaledGridLevel g iA) := by
  have h1 : ¬ n + 1 + r ≤ n := by omega
  have h2 : ¬ n + 2 + r ≤ n := by omega
  refine ⟨fun τ h => step_box_eq_of_weight_depth_eq rfl (funext fun i => ?_), fun i => ⟨rfl, ?_⟩⟩
  · simp [translatedFamilyGrowth, galoisIndexedStepBoxes, unitWeightStepBox, h, shearAnchorPath, h1, h2]
  · simp only [translatedFamilyGrowth, galoisIndexedStepBoxes, unitWeightStepBox, ite_eq_right hσ, ite_true, zero_add, shearResidualDepth, ite_eq_right h1, ite_eq_right h2]
    split
    · simp
    · refine ⟨by omega, by omega, fun h => ⟨gridLevel_mono g (by omega), gridLevel_mono g ?_⟩⟩
      by_contra hc
      have := hS0 i (by omega)
      omega

/-- The distinguished path depth is bounded by the original depth limit, the identity depth by one, and all other depths vanish. -/
theorem shear_path_depth_bounds (g : IsScaledIntegral) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA tileEnd iL : ℕ) (S : StepBoxUnion g)
    (hS : ∀ i, S.f i ≤ n) (j i : ℕ) :
    (translatedFamilyGrowth g σ n iA tileEnd iL S j σ).f i ≤ n ∧ (translatedFamilyGrowth g σ n iA tileEnd iL S j 1).f i ≤ 1 ∧
      ∀ τ', τ' ≠ 1 → τ' ≠ σ → (translatedFamilyGrowth g σ n iA tileEnd iL S j τ').f i = 0 := by
  have := hS i
  simp only [translatedFamilyGrowth, galoisIndexedStepBoxes, unitWeightStepBox, anchor_path_depth_apply, shearResidualDepth, hσ, hσ.symm, ite_true, ite_false]
  refine ⟨?_, ?_, fun τ h k => by simp [h, k]⟩ <;> split_ifs <;> omega

/-- The split grid level lies above four times the anchor level divided by the prime, with an upper bound of five times when the index is positive. -/
theorem shear_split_grid_level_bounds (g : IsScaledIntegral) (iA P : ℕ) (hP : 4 ≤ P) :
    4 * scaledGridLevel g iA / P ≤ scaledGridLevel g (shearSplitIndex g iA P) ∧
      (0 < shearSplitIndex g iA P → scaledGridLevel g (shearSplitIndex g iA P) ≤ 5 * scaledGridLevel g iA / P) := by
  have hβ := g.base_scale_pos
  have hη := g.log_step_pos
  have hp : (4 : ℝ) ≤ P := by exact_mod_cast hP
  have hp0 : (0 : ℝ) < P := by linarith
  have hq : (1 : ℝ) ≤ P / 4 := by linarith
  have hq0 := one_pos.trans_le hq
  unfold shearSplitIndex
  set k := ⌊Real.log ((P : ℝ) / 4) / g.η⌋₊
  have lo : Real.exp (k * g.η) ≤ P / 4 :=
    (Real.le_log_iff_exp_le hq0).mp ((le_div_iff₀ hη).mp (Nat.floor_le (div_nonneg (Real.log_nonneg hq) hη.le)))
  have hi : (P : ℝ) / 4 < Real.exp (k * g.η) * Real.exp g.η := by
    rw [← Real.exp_add, ← Real.log_lt_iff_lt_exp hq0, ← add_one_mul]
    exact (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one _)
  have bound : (P : ℝ) ≤ 5 * Real.exp (k * g.η) := by
    have he : Real.exp g.η ≤ 5 / 4 := (exp_eta_le_fifty_div_fortyNine g).trans (by norm_num)
    linarith [mul_le_mul_of_nonneg_left he (Real.exp_pos (k * g.η)).le]
  have nonneg : 0 ≤ scaledGridLevel g (iA - k) := by unfold scaledGridLevel; positivity
  have eq : scaledGridLevel g (iA - k + k) = scaledGridLevel g (iA - k) * Real.exp (k * g.η) := by
    rw [scaledGridLevel, scaledGridLevel, Nat.cast_add, add_mul, Real.exp_add, mul_assoc]
  constructor
  · rw [div_le_iff₀ hp0]
    linarith [gridLevel_mono g (show iA ≤ iA - k + k by omega), mul_le_mul_of_nonneg_left lo nonneg]
  · intro h
    rw [Nat.sub_add_cancel (by omega : k ≤ iA)] at eq
    rw [le_div_iff₀ hp0, eq]
    linarith [mul_le_mul_of_nonneg_left bound nonneg]

/-- Computes the upper grid index for a multiplicative residue window using the floored logarithmic width. -/
def residueWindowEnd (g : IsScaledIntegral) (iA : ℕ) (Q : ℝ) : ℕ := iA + ⌊Real.log Q / g.η⌋₊ - 1

/-- Builds the one-digit grid profile over the prescribed residue window above the starting index. -/
def residueWindowProfile (g : IsScaledIntegral) (iA : ℕ) (Q : ℝ) : ℕ → ℝ → ℝ≥0 := g.intervalBlockDigitProfile (iA + 1) (residueWindowEnd g iA Q)

/-- The residue window profile is bounded by one, has the stated support window, and has mass at least the logarithmic width minus three grid spacings. -/
theorem residue_window_profile_bounds (g : IsScaledIntegral) (iA : ℕ) {Q : ℝ} (hQ : 1 ≤ Q) :
    Real.log Q - 3 * g.η ≤ logTotalValuation 1 (residueWindowProfile g iA Q) ∧ IsBoundedDecreasingDigitProfile 1 (residueWindowProfile g iA Q) ∧
      (∀ m μ, residueWindowProfile g iA Q m μ ≤ 1) ∧
      (∀ m μ, residueWindowProfile g iA Q m μ ≠ 0 → scaledGridLevel g (iA + 1) < μ ∧ μ ≤ scaledGridLevel g iA * Q * Real.exp (-g.η)) := by
  have hβ := g.base_scale_pos
  have hη := g.log_step_pos
  set m := ⌊Real.log Q / g.η⌋₊
  have hm : Real.log Q < ((m : ℝ) + 1) * g.η := (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one _)
  set t := residueWindowEnd g iA Q
  have ht : t = iA + m - 1 := rfl
  by_cases hi : iA + 1 ≤ t
  · have hc : (t : ℝ) + 1 = iA + m := by exact_mod_cast (show t + 1 = iA + m by omega)
    let a := scaledGridLevel g (iA + 1)
    let b := scaledGridLevel g t
    have ha : 0 < a := by unfold a scaledGridLevel; positivity
    have hab : a ≤ b := gridLevel_mono g hi
    have eq : residueWindowProfile g iA Q = initialIndicatorProfile 1 (Set.Ioc a b) := by
      funext j μ
      cases j with
      | zero =>
        apply NNReal.eq
        rw [residueWindowProfile, TiledWindowSupport.step_profile_zero_eq_indicator_Ioc g hi]
        simp [initialIndicatorProfile, Set.indicator, a, b, scaledGridLevel]
        split <;> simp
      | succ => simp [residueWindowProfile, IsScaledIntegral.intervalBlockDigitProfile, initialIndicatorProfile]
    rw [eq]
    refine ⟨?_, IntervalProfileBounds.bounded_initial_indicator_ioc _ _ _, initial_indicator_profile_le_one _ _, ?_⟩
    · have hf (μ : ℝ) : (↑(initialIndicatorProfile 1 (Set.Ioc a b) 0 μ) : ℝ) / μ =
          (Set.Ioc a b).indicator (fun x => x⁻¹) μ := by
        by_cases h : μ ∈ Set.Ioc a b <;> simp [initialIndicatorProfile, h, one_div]
      have sub : Set.Ioc a b ⊆ Set.Ioi 0 := fun _ h => ha.trans h.1
      simp only [logTotalValuation, Finset.sum_range_one, hf]
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr sub,
        ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]
      unfold b a scaledGridLevel
      rw [mul_div_mul_left _ _ hβ.ne', ← Real.exp_sub, Real.log_exp, Nat.cast_add, Nat.cast_one]
      linarith [congrArg (· * g.η) hc]
    · intro j μ h
      have hm : μ ∈ Set.Ioc a b := by
        unfold initialIndicatorProfile at h
        split at h
        · exact Set.mem_of_indicator_ne_zero h
        · simp at h
      have ht' : (m : ℝ) * g.η ≤ Real.log Q := (le_div_iff₀ hη).mp (Nat.floor_le (div_nonneg (Real.log_nonneg hQ) hη.le))
      refine ⟨hm.1, hm.2.trans ?_⟩
      unfold b scaledGridLevel
      rw [mul_assoc, mul_assoc, ← Real.exp_log (one_pos.trans_le hQ), ← Real.exp_add, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [congrArg (· * g.η) hc])) hβ.le
  · have eq : residueWindowProfile g iA Q = 0 := by
      funext j μ
      have hem : Finset.Ico (iA + 1) (residueWindowEnd g iA Q) = ∅ := Finset.Ico_eq_empty_of_le (le_of_not_ge hi)
      simp [residueWindowProfile, IsScaledIntegral.intervalBlockDigitProfile, hem]
    rw [eq]
    refine ⟨?_, bounded_decreasing_digit_profile_zero _, by simp, by simp⟩
    simp [logTotalValuation]
    have : (m : ℝ) ≤ 1 := by exact_mod_cast (show m ≤ 1 by omega)
    nlinarith

end FrobeniusPairingEstimates

section
namespace ShuktaAnalyticData

/-- Sums the digit profile masses over the Galois automorphisms for one component. -/
def galoisProfileMass (sc : DigitApproximationScales) {ν : Type} (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (γ : ν) : ℝ :=
  ∑ τ' : L ≃ₐ[ℚ] L, logTotalValuation sc.n (a (γ, τ'))

/-- Sums the diagonal digit profile Gram values over the Galois automorphisms for one component. -/
def galoisProfileEnergy (sc : DigitApproximationScales) {ν : Type} (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (γ : ν) : ℝ :=
  ∑ τ' : L ≃ₐ[ℚ] L, logProfilePairing sc.n (a (γ, τ')) (a (γ, τ'))

structure GradedSubspaceFamily (sc : DigitApproximationScales) (ν : Type) [Fintype ν] [DecidableEq ν] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)]
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (o : ℝ) where
  part : ∀ γ, (DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) → w.W.M.F
  eqv : ∀ γ, Eqv (part γ)
  replication_bound : ∀ γ (X : DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)), IsLocallyUniform X → IsNonpositiveOnFixedPoints (part γ X)
  fix : ∀ γ (X : DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)), IsLocallyUniform X → DigitFiltrations.IsFixedOverVariable X (part γ X)
  combined_shifted_lifts_approx : ∀ X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ), (∀ γ, IsLocallyUniform (X γ)) →
    w.HasCenteredDigitBoxLift sc a (fun γ => w.liftBasisVariable 1 (X γ)) (finsetBoxFold Finset.univ fun γ => part γ (X γ))
  pairing_mass_error_le : ∀ γ (X : DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)), IsLocallyUniform X → |conePairing (part γ X) (kernelPartitionFiltration w.W X) - galoisProfileMass sc a γ| ≤ o
  neg_le : ∀ γ (X : DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)), IsLocallyUniform X → ∀ B : DigitBlock, radialNorm (B.top w.W) ^ 2 ≤ sc.T ^ 2 →
    -galoisProfileMass sc a γ - o ≤ conePairing (part γ X) (B.negateInput w.W)
  gram : ∀ γ (X : DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)), IsLocallyUniform X → |radialNorm (part γ X) ^ 2 - galoisProfileEnergy sc a γ| ≤ o
  radial_norm_sq_eq_weighted_rank_sum : ∀ γ (X : DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)), IsLocallyUniform X →
    radialNorm (part γ X) ^ 2 ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1

variable {w} {sc : DigitApproximationScales} {ν : Type} [Fintype ν] [DecidableEq ν] {coordinateModuli : ν → ℕ} [∀ γ, NeZero (coordinateModuli γ)]
  {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ}

def GradedSubspaceFamily.toRealCoordinates (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a o) (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) : w.W.M.F :=
  finsetBoxFold Finset.univ fun γ => Λ.part γ (X γ)

/-- The box sum of the realized parts is a near minimizer for the digit profiles whenever each input sample is uniform. -/
theorem GradedSubspaceFamily.realization_is_near_minimizer (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a o) {X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)} (hX : ∀ γ, IsLocallyUniform (X γ)) :
    w.HasCenteredDigitBoxLift sc a (fun γ => w.liftBasisVariable 1 (X γ)) (Λ.toRealCoordinates X) :=
  Λ.combined_shifted_lifts_approx X hX

/-- For binary profiles supported at one automorphism, the squared norm of the joint realization differs from total profile mass by at most cardinality times the error. -/
theorem GradedSubspaceFamily.realization_norm_sq_error_of_binary (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a o) (β : L ≃ₐ[ℚ] L) (hβ : ∀ γ τ', τ' ≠ β → a (γ, τ') = 0)
    (hWitnessSideConditions : ∀ γ m μ, a (γ, β) m μ = 0 ∨ a (γ, β) m μ = 1) {X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)}
    (hX : IsLocallyUniform (fun t γ => X γ t)) :
    |radialNorm (Λ.toRealCoordinates X) ^ 2 - ∑ γ, galoisProfileMass sc a γ| ≤ Fintype.card ν * o := by
  obtain ⟨hU, hI⟩ := locally_uniform_pi_iff.mp hX
  have hx : ∀ γ, IsNonpositiveOnFixedPoints (Λ.part γ (X γ)) ∧ DigitFiltrations.IsFixedOverVariable (X γ) (Λ.part γ (X γ)) :=
    fun γ => ⟨Λ.replication_bound γ (X γ) (hU γ), Λ.fix γ (X γ) (hU γ)⟩
  have hn : radialNorm (Λ.toRealCoordinates X) ^ 2 = ∑ γ, radialNorm (Λ.part γ (X γ)) ^ 2 :=
    (box_pair_exchange_identity (h := w.toNumberFieldLocalShuktaData) hI hx hx).2.1
  rw [hn, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun γ _ => ?_
  have he : galoisProfileEnergy sc a γ = galoisProfileMass sc a γ := by
    unfold galoisProfileEnergy galoisProfileMass logProfilePairing logTotalValuation
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun m _ =>
      integral_congr_ae (ae_of_all _ fun μ => ?_)
    by_cases h : τ = β
    · subst τ
      rcases hWitnessSideConditions γ m μ with h | h <;> simp [h]
    · simp [hβ γ τ h]
  rw [← he]
  exact Λ.gram γ _ (hU γ)

variable (w)

/-- Provides an approximate projective pair for every component at a fixed automorphism and each modulus meeting the scale bounds. -/
structure ApproximateProjectivePairFamily (projectiveScale : DigitApproximationScales) (σ : L ≃ₐ[ℚ] L) (κ : Type) (componentProfiles : κ → ℕ → ℝ → ℝ≥0) (β c : ℝ) where
  projectivePairAtModulus : ∀ (α : κ) (N : ℕ) [NeZero N], projectiveScale.Y ^ projectiveScale.n * (β * projectiveScale.T) ^ c ≤ N →
    (Fintype.card w.D : ℝ) * Real.log N ≤ projectiveScale.T → w.HasApproximateProjectivePair projectiveScale σ N (componentProfiles α)

variable {w}

def ApproximateProjectivePairFamily.IsNonnegSquareIntegrable {projectiveScale : DigitApproximationScales} {σ : L ≃ₐ[ℚ] L} {κ : Type} {componentProfiles : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (_U : w.ApproximateProjectivePairFamily projectiveScale σ κ componentProfiles β c) (N : κ → ℕ) : Prop :=
  ∀ α, N α ≠ 0 ∧ projectiveScale.Y ^ projectiveScale.n * (β * projectiveScale.T) ^ c ≤ N α ∧ (Fintype.card w.D : ℝ) * Real.log (N α) ≤ projectiveScale.T

/-- Forms the box sum of the realized projective pairs for the chosen admissible moduli and samples. -/
def ApproximateProjectivePairFamily.projectiveFamilyBoxSum {projectiveScale : DigitApproximationScales} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] {componentProfiles : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.ApproximateProjectivePairFamily projectiveScale σ κ componentProfiles β c) (N : κ → ℕ) (hN : U.IsNonnegSquareIntegrable N) (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (N α)) : w.W.M.F :=
  finsetBoxFold Finset.univ fun α =>
    haveI : NeZero (N α) := ⟨(hN α).1⟩
    (U.projectivePairAtModulus α (N α) (hN α).2.1 (hN α).2.2).Y (X α)

end ShuktaAnalyticData
end

namespace FrobeniusPairingEstimates

open ShuktaAnalysis

/-- Cubes the product of the base scale and analytic scale for prime power rounding. -/
def frobeniusRoundingThreshold (g : IsScaledIntegral) (T : ℝ) : ℝ := (g.β * T) ^ 3

/-- Returns the rational prime underlying a lifted filtration. -/
abbrev liftedRationalPrime (p : LiftedFiltration L) : ℕ := (p.1.P : ℕ)

/-- Returns the logarithm base the underlying prime of the absolute norm of the residue kernel ideal. -/
def liftedResidueDegree (p : LiftedFiltration L) : ℕ := idealNormPrimeLog L p.1.P (RingHom.ker p.1.ι)

/-- Indexes the original components together with their auxiliary stages at each chosen lifted prime. -/
abbrev FrobeniusStageIndex (κ : Type) (Ps : Finset (LiftedFiltration L)) (n : ℕ) : Type := κ ⊕ (Ps × κ × Fin (2 * n + 1))

/-- Retains each original modulus and assigns the rounded stage modulus to every prime-indexed auxiliary component. -/
def frobeniusStageModulus {κ : Type} {Ps : Finset (LiftedFiltration L)} (g : IsScaledIntegral) (T : ℝ) (n : ℕ) (q : κ → ℕ) : FrobeniusStageIndex κ Ps n → ℕ :=
  Sum.elim q fun x => roundedStageModulus (liftedRationalPrime x.1.1) (frobeniusRoundingThreshold g T) n (q x.2.1) (x.2.2.1 + 1)

open Classical in
/-- Assigns the original profiles and the profiles along the prime-dependent shear path, with auxiliary profiles zero for the identity. -/
def frobeniusStageProfile {κ : Type} {Ps : Finset (LiftedFiltration L)} (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (n : ℕ) (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) :
    FrobeniusStageIndex κ Ps n × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0
  | (Sum.inl α, τ') => (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate
  | (Sum.inr x, τ') => if σ = 1 then 0 else
      (translatedFamilyGrowth g σ n (iA x.2.1) (tileEnd x.2.1) (shearSplitIndex g (iA x.2.1) (liftedRationalPrime x.1.1)) (S x.2.1) (x.2.2.1 + 1) τ').prefixAggregate

/-- Selects the original component at stage zero and the prime-indexed component at a positive stage, using cyclic indexing. -/
def frobeniusStageIndex {κ : Type} {Ps : Finset (LiftedFiltration L)} {n : ℕ} (p : Ps) (j : ℕ) (α : κ) : FrobeniusStageIndex κ Ps n :=
  if j = 0 then Sum.inl α else Sum.inr (p, α, ⟨(j - 1) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)

/-- Extends the grid length by the ceiling of the logarithmic scale divided by the grid spacing. -/
def extendScaleGrid (g : IsScaledIntegral) (T : ℝ) : IsScaledIntegral :=
  { g with K := g.K + ⌈Real.log T / g.η⌉₊ }

/-- Specifies the rescaled parameters, matched base data, tolerance bounds, and capacity used for the inner Frobenius construction. -/
def IsFrobeniusInnerScale (w : ShuktaAnalyticData L) (sc sc₂ : DigitApproximationScales) (g : IsScaledIntegral) (c₂ cF : ℕ) : Prop :=
  (sc₂.ω = sc.ω ∧ sc₂.n = sc.n ∧ sc₂.lo = sc.lo ∧ sc₂.Y = sc.Y ∧ sc₂.T = sc.T ^ 30) ∧ sc₂.e = (sc₂.T ^ c₂)⁻¹ ∧
    (sc₂.τ ≤ sc.τ ∧ g.β⁻¹ ≤ sc₂.τ ∧ sc₂.τ ≤ (sc₂.T ^ (4 * c₂ + 44))⁻¹) ∧
    sc₂.T ^ 10 * sc.G ≤ sc₂.G ∧ (g.β * sc₂.T) ^ cF ≤ sc₂.G ∧ w.HasAccurateFieldWindow c₂ sc₂ (extendScaleGrid g sc.T)

/-- Collects the scale, grid, digit profile, uniformity, prime, and weight conditions for the Frobenius pairing construction. -/
structure IsFrobeniusPairingInput (w : ShuktaAnalyticData L) (c : ℕ) (sc : DigitApproximationScales) (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) (q : κ → ℕ) [∀ α, NeZero (q α)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, DecidableEq (Θ α)] (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (V : ∀ α, DigitSampleSpace → Θ α) (Ps : Finset (LiftedFiltration L))
    (s : κ → LiftedFiltration L → ℝ) : Prop where
  scale_capacity_bound : w.HasAccurateFieldWindow c sc g
  eta : sc.T⁻¹ ≤ g.η
  card : (Fintype.card κ : ℝ) ≤ sc.T
  tiles : ∀ α, iA α ≤ tileEnd α ∧ tileEnd α ≤ g.K
  phi : ∀ α i, (S α).φ i = 1
  depth : ∀ α i, (S α).f i ≤ sc.n
  below : ∀ α i, iA α ≤ i → (S α).f i = 0
  side : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ q α
  theta : ∀ α, Real.log (Fintype.card (Θ α)) ≤ sc.T
  unitIntervalMeasure : IsLocallyUniform (fun o α => (X α o, V α o))
  natPrimeFactorSet : ∀ p ∈ Ps, (∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ (p.1.P : ℕ)) ∧
    w.fieldConstant < ((p.1.P : ℕ) : ℝ) ∧ (((p.1.P : ℕ) : ℝ)) ^ Fintype.card w.D ≤ sc.T ∧
    ∀ α, 16 * Real.exp ((tileEnd α - iA α : ℝ) * g.η) ≤ (p.1.P : ℕ)
  weights : ∀ α p, 0 ≤ s α p ∧ s α p ≤ g.β * sc.T

open Classical in
/-- Records the extended modular samples, their joint realization, and a rationally approximable correction that is fixed by an auxiliary sample. -/
structure FrobeniusLiftRealization (w : ShuktaAnalyticData L) (c : ℕ) (sc sc₂ : DigitApproximationScales) (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) (q : κ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' => (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate))
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α))
    (V : ∀ α, DigitSampleSpace → Θ α) (Ps : Finset (LiftedFiltration L)) where
  correctionSampleType : Type
  [correctionSampleFintype : Fintype correctionSampleType]
  [correctionSampleDecidableEq : DecidableEq correctionSampleType]
  Z : DigitSampleSpace → correctionSampleType
  unitIntervalMeasure : IsLocallyUniform (fun o => ((fun α => (X α o, V α o)), Z o))
  BucketPayloadArray : w.W.M.F
  replication_bound : IsNonpositiveOnFixedPoints BucketPayloadArray
  fix : IsFixedOverVariable Z BucketPayloadArray
  radial_norm_le_support_radius : radialNorm BucketPayloadArray ≤ sc.T ^ 4
  approx : w.HasNearbyRationalFiltration BucketPayloadArray (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ 20)⁻¹
  [stageModulusNeZero : ∀ γ : FrobeniusStageIndex κ Ps sc.n, NeZero (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q γ)]
  extendedSamples : ∀ γ : FrobeniusStageIndex κ Ps sc.n, DigitSampleSpace → modularBasisCoordinates w.D (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q γ)
  extended_samples_inl_eq : ∀ α, extendedSamples (Sum.inl α) = X α
  aux_samples_factor_through_correction : ∀ x, ∃ f : correctionSampleType → modularBasisCoordinates w.D (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q (Sum.inr x)), ∀ o, extendedSamples (Sum.inr x) o = f (Z o)
  extended_samples_uniform_with_side : IsLocallyUniform (fun o => ((fun γ => extendedSamples γ o), (fun α => V α o)))
  Λ : w.GradedSubspaceFamily sc₂ (FrobeniusStageIndex κ Ps sc.n) (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q) (frobeniusStageProfile g σ sc.n iA tileEnd S) (sc₂.T ^ 5)⁻¹
  realization_eq_original_box_correction : Λ.toRealCoordinates extendedSamples = w.boxGaloisLiftFamilies J X ⊞₂ BucketPayloadArray
  terminal_stage_part_eq_zero : ∀ (p : Ps) (α : κ), Λ.part (Sum.inr (p, α, Fin.last (2 * sc.n))) = 0

end FrobeniusPairingEstimates

theorem ShuktaAnalyticData.special_fiber_digit_sum_reindex {ι : Type} (s : Finset ι) (u : ι → w.W.M.F)
    (h : ∀ i ∈ s, (u i).slopeMoment = 0) : (finsetBoxFold s u).slopeMoment = 0 := by
  unfold finsetBoxFold
  have h' : ∀ i ∈ s.toList, (u i).slopeMoment = 0 := fun i hi => h i (Finset.mem_toList.mp hi)
  generalize s.toList = l at h'
  induction l with
  | nil => exact ValuedFiltration.slope_moment_zero
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ValuedFiltration.slope_moment_box_add, h' i (by simp), ih fun j hj => h' j (by simp [hj]), add_zero]

theorem ShuktaAnalyticData.special_fiber_box_sum_eq_full {σ : Type} [Fintype σ] [DecidableEq σ] {ι : Type} [DecidableEq ι]
    (P : Nat.Primes) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (ha : ∀ α, IsBoundedDecreasingDigitProfile n (a α))
    (E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : IsLocallyUniform fun ω α => E α ω) (s : Finset ι) (e : ι → σ)
    (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0) :
    finsetBoxFold s (fun i => w.toRationalShuktaData.specialFiberDigitFiltration P n (a (e i)) (E (e i))) =
      finsetBoxFold Finset.univ fun α => w.toRationalShuktaData.specialFiberDigitFiltration P n (a α) (E α) := by
  exact w.toRationalShuktaData.special_fiber_box_sum_eq_full P n a ha E hE s e he ha0

open PrimeWeightDistribution
open PrimeWeightDistribution.HasSmallExceptionalPrimeWeight (exceptional_bound_of_comparison)

private theorem ratio_bound {G e : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1)
    (c : ℝ) (i j : ℕ) (hsize : i ≤ 18 ∧ j ≤ 20 ∧ c ≤ 10000) :
    c * G ^ i / e ^ j ≤ (G / e) ^ 20 := by
  obtain ⟨hi, hj, hc⟩ := hsize
  have h : 1 ≤ G := by linarith
  rw [div_pow]
  refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_of_le_one he.le he1 hj)
  calc c * G ^ i ≤ G ^ 2 * G ^ 18 := by
          have : c ≤ G ^ 2 := by nlinarith
          gcongr
       _ = G ^ 20 := by ring

theorem zero_profile_box_assembly (sc : DigitApproximationScales) (hc : w.fieldConstant ≤ sc.T) :
    (Fintype.card w.D : ℝ) *
        (sc.G + sc.G + w.fieldConstant * (sc.G + sc.e / 2) * (2 * (sc.G + sc.e / 2) / (sc.e / 4))) /
        (18 * sc.e ^ 2 / (sc.G + sc.e / 2) * sc.ω.Λ) < 4 / 5 := by
  set G := sc.G
  set e := sc.e
  have hT := sc.hundred_le_scale
  have hG : 100 ≤ G := hT.trans sc.scale_le_size_bound
  have he : 0 < e := sc.entropy_drop_pos
  have he1 : e ≤ 1 := sc.error_le_scale_bound.trans (by rw [div_le_one (by linarith)]; linarith)
  have hc' := hc.trans sc.scale_le_size_bound
  have hd := w.card_basis_index_le_field_constant.trans hc'
  have hc0 := (Nat.cast_nonneg _).trans w.card_basis_index_le_field_constant
  have hL := sc.weight_normalizer_ge_error_ratio
  have h := (ratio_bound hG he he1 100 5 3 (by norm_num)).trans hL
  have h0 : 0 < sc.ω.Λ := (by positivity : 0 < (G / e)^20).trans_le hL
  field_simp
  have heG : e ≤ G := by linarith
  have heG2 : e ≤ G ^ 2 := by nlinarith
  refine lt_of_le_of_lt (b := G * (G * 2 + G) * (G * (1+1) * G ^ 2 * 2 + G * (G * 2 + G) ^ 2 * 4) * 5) (by gcongr) ?_
  linarith [(div_le_iff₀ (by positivity)).mp h, pow_pos (by linarith : 0 < G) 5]

section
variable {sc : DigitApproximationScales}

private theorem mismatch_prob_le_add_change_prob {β γ : Type} (E : DigitSampleSpace → β) (f : γ → β) (V V' : DigitSampleSpace → γ) :
    uniformEventProb (fun o => E o ≠ f (V' o)) ≤ uniformEventProb (fun o => E o ≠ f (V o)) + uniformEventProb (fun o => V o ≠ V' o) := by
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (measureReal_union_le _ _)
  intro o h
  by_cases he : V o = V' o
  · exact Or.inl (by change E o ≠ f (V o); rw [he]; exact h)
  · exact Or.inr he

/-- Under the supported reindexing and scale bounds, a box sum of digit pattern lifts is a near minimizer for the target profile family. -/
theorem ShuktaAnalyticData.near_minimizer_of_digit_lift_box_sum {ν : Type} [Fintype ν] [DecidableEq ν] {ι : Type} (s : Finset ι) {N : ℕ}
    (hs : s.card ≤ N) (hN : 1 ≤ N) (e : ι → ν × (L ≃ₐ[ℚ] L)) (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j)
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0)
    (ha : ∀ α, IsBoundedDecreasingDigitProfile sc.n (a α)) {q : ι → ℕ} [∀ i, NeZero (q i)] {G₀ e₀ ε₀ : ℝ}
    (J : ∀ i, w.DigitPatternLiftFamily sc.ω (e i).2 (q i) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀) (hω : w.HasFiniteSupportBound sc.ω)
    (hε₀ : 0 ≤ ε₀) (Z : ∀ i, DigitSampleSpace → modularBasisCoordinates w.D (q i)) (integerNodeProjectiveConv : ∀ i ∈ s, IsLocallyUniform (Z i)) (V : ν → DigitSampleSpace → 𝓞 L)
    (hV : ∀ i ∈ s, V (e i).1 = w.liftBasisVariable 1 (Z i)) (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ 1 / 10)
    (hBasisEmbeddingOrPos : 60 * N * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀) (hLogInitialComplexityOverError : Real.log (G₀ / e₀) ≤ sc.T)
    (hN' : (N : ℝ) ≤ Real.exp sc.T) (hG : 50 * w.fieldConstant * (N : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.HasCenteredDigitBoxLift sc a V (finsetBoxFold s fun i => (J i).Y (Z i)) := by
  rename_i h _
  clear h
  classical
  have hT := sc.hundred_le_scale
  have hTG := sc.scale_le_size_bound
  have hep := sc.entropy_drop_pos
  have he1 : sc.e ≤ 1 / 100 := sc.error_le_scale_bound.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hdc := w.card_basis_index_le_field_constant
  have hCardPos : (1 : ℝ) ≤ Fintype.card w.D := Nat.one_le_cast.mpr w.one_le_card_basis_index
  have hc1 : (1 : ℝ) ≤ w.fieldConstant := hCardPos.trans hdc
  have hNreal : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have he0N := le_mul_of_one_le_left he₀.le hNreal
  have hBaseErrorLeOne : e₀ ≤ 1 := by linarith
  set S := (N : ℝ) * (G₀ + 2) with hScaleSumDef
  have hS : 1 ≤ S := by bound
  set t := Real.log (2 * S / e₀)
  obtain ⟨ht, hL⟩ := MatrixDefectCalculus.DivisibilityBounds.log_cost_le_four_mul_scale hNreal hT hG₀ he₀
    hLogInitialComplexityOverError hN' (by norm_num : (0 : ℝ) ≤ 6) (by norm_num)
    (show 1 ≤ 2 * S / e₀ by rw [le_div_iff₀ he₀]; linarith) (by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ he₀.le
      have h : (N : ℝ) ≤ N ^ 2 := by nlinarith
      rw [hScaleSumDef]
      nlinarith)
  set H := N * G₀ + w.fieldConstant * N * S * t
  obtain ⟨-, hS', h0, hh, -⟩ := MatrixDefectCalculus.DivisibilityBounds.scaledShiftCols
    hCardPos hdc hNreal hT hG₀ ht hL ht hL
  have hGridDegreeBoundLeG : H ≤ sc.G := by unfold H t S; linarith
  have hA : (N : ℝ) * G₀ ≤ w.fieldConstant * N ^ 2 * sc.T * G₀ := by
    have h : 1 ≤ w.fieldConstant * N * sc.T := by bound
    linarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (N : ℝ) * G₀)]
  have hRadiusLeG : 2 * S ≤ sc.G := by rw [hScaleSumDef]; linarith
  have hdG : (Fintype.card w.D : ℝ) ≤ sc.G := by
    have h : 1 ≤ (N : ℝ) ^ 2 * sc.T * G₀ := by bound
    linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ w.fieldConstant)]
  have hSG : S ≤ sc.G := by linarith
  have hNG : (N : ℝ) ≤ sc.G := by nlinarith
  have hG0 : 0 < sc.G := by linarith
  have hLambdaComparison : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * H) / (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    calc _ ≤ sc.G * (8 * sc.G * sc.G ^ 3 * sc.G) / (sc.e / 2) ^ 3 := by gcongr
         _ = 64 * sc.G ^ 6 / sc.e ^ 3 := by ring
         _ ≤ _ := (ratio_bound (hT.trans hTG) hep (by linarith) 64 6 3 (by norm_num)).trans sc.weight_normalizer_ge_error_ratio
  have hMean i (hi : i ∈ s) := ((J i).replication_bound _ (integerNodeProjectiveConv i hi)).slopeMoment
  obtain ⟨hBaseWeightsAdmissible, hReduction⟩ := w.nearby_rat_and_reduction_weighted_sum s hs hN (fun i => (J i).Y (Z i)) (fun _ => 1) sc.ω hω
    hMean (fun i hi => (J i).approx _ (integerNodeProjectiveConv i hi)) (fun _ _ => le_rfl) hG₀
    (by linarith) he₀ hBaseErrorLeOne (by positivity) hScaleSumDef hLambdaComparison
  simp only [one_smul] at hBaseWeightsAdmissible hReduction
  refine ⟨w.special_fiber_digit_sum_reindex s _ hMean,
    ShuktaAnalyticData.HasNearbyRationalFiltration.mono w hBaseWeightsAdmissible hRadiusLeG hGridDegreeBoundLeG (by linarith), ?_⟩
  have hNames := sc.ω.exceptional_weight_finset_forall s (fun _ => ε₀)
    _
    fun i hi => (J i).names (Z i) (integerNodeProjectiveConv i hi)
  simp only [Finset.sum_const, nsmul_eq_mul] at hNames
  have hsN : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  have hBudget := (add_le_add_left (mul_le_mul_of_nonneg_right hsN hε₀) (sc.e / 2)).trans hε
  refine HasSmallExceptionalPrimeWeight.mono sc.ω (exceptional_bound_of_comparison sc.ω hNames hReduction) hBudget ?_
  rintro P _ ⟨hn, hm⟩ E hE
  have hUniform := ShuktaAnalysis.uniform_coordinate_of_joint_uniform hE.1
  have hci := w.special_fiber_box_sum_eq_full P sc.n a ha E hE.1 s e he ha0
  refine (congrArg (dist _) hci.symm).trans_le ?_
  refine (dist_triangle _ _ _).trans ((add_le_add hm (dist_finset_box_fold_le_sum (X := (w.A.res P).M.F) _ _ _)).trans ?_)
  have hs' := Finset.sum_le_sum (s := s) fun i hi => hn i hi (E (e i)) ⟨hUniform (e i), by
    have h1 := hE.2 (e i).1 (e i).2
    rw [hV i hi] at h1
    convert h1 using 4 with o
    exact congrArg (w.readIndexedCoordinate P sc.n) (w.lift_basis_variable_eq_galois_smul (e i).2 (Z i) o)⟩
  rw [Finset.sum_const, nsmul_eq_mul] at hs'
  linarith [mul_le_mul_of_nonneg_right hsN he₀.le]

theorem ShuktaAnalyticData.HasCenteredDigitBoxLift.dist_le_of_near_minimizers {ν : Type} [Fintype ν] [DecidableEq ν]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {V V' : ν → DigitSampleSpace → 𝓞 L} {x x' : w.W.M.F}
    (h : w.HasCenteredDigitBoxLift sc a V x) (h' : w.HasCenteredDigitBoxLift sc a V' x') (hω : w.HasFiniteSupportBound sc.ω) (hc : w.fieldConstant ≤ sc.T)
    (hReferenceConvolutionIdentity : ∀ α, uniformEventProb (fun o => V α o ≠ V' α o) ≤ sc.τ / 2)
    (prime_power_error_le_tau_eighth : ∀ P ∈ sc.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.IsApproximateGaloisResidueFamily P sc.n (sc.τ / 4) E V) :
    dist x x' ≤ 20 * sc.e := by
  classical
  obtain ⟨-, hA, hM⟩ := h
  obtain ⟨-, hA', hM'⟩ := h'
  have hτ := sc.mismatch_tolerance_pos
  have he := sc.entropy_drop_pos
  have key : sc.ω.HasSmallExceptionalPrimeWeight (1 / 10 + 1 / 10) fun P => dist (w.reducedSubspaceHom P x) (w.reducedSubspaceHom P x') ≤ 2 * sc.e := by
    refine HasSmallExceptionalPrimeWeight.mono sc.ω (exceptional_bound_of_comparison sc.ω hM hM') le_rfl ?_
    rintro P hP ⟨hx, hx'⟩
    obtain ⟨E, hJointUniformResidues, hJointInputFactorization⟩ := prime_power_error_le_tau_eighth P hP
    have h1 := hx E ⟨hJointUniformResidues, fun α τ' => (hJointInputFactorization α τ').trans (by linarith)⟩
    have h2 := hx' E ⟨hJointUniformResidues, fun α τ' =>
      (mismatch_prob_le_add_change_prob (E (α, τ')) (fun v => w.readIndexedCoordinate P sc.n (τ' • v)) (V α) (V' α)).trans
        (by linarith [hJointInputFactorization α τ', hReferenceConvolutionIdentity α])⟩
    rw [two_mul]
    exact (dist_triangle_right _ _ _).trans (add_le_add h1 h2)
  have hS : sc.G + 2 * (sc.e / 4) ≤ sc.G + sc.e / 2 := by linarith
  have hS0 : 0 < sc.G + sc.e / 2 := by linarith [sc.hundred_le_scale, sc.scale_le_size_bound]
  have hK : 0 < 18 * sc.e ^ 2 / (sc.G + sc.e / 2) := div_pos (by positivity) hS0
  have hd := w.dist_le_of_most_reductions_close hA hA' (by positivity : (0 : ℝ) < sc.e / 4) hS hS hK sc.ω hω key
    (by have := zero_profile_box_assembly w sc hc; linarith)
  have hsq : Real.sqrt (8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2))) = 12 * sc.e := by
    rw [show 8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2)) = (12 * sc.e) ^ 2 by
      rw [mul_div_assoc', div_eq_iff hS0.ne']; ring]
    exact Real.sqrt_sq (by linarith)
  rw [hsq] at hd
  linarith

end

namespace MatrixDefectCalculus

private theorem dist_fold_le {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {ι : Type}
    (l : List ι) (a b : ι → X) (f : ι → ℝ) (c d : ℝ) (h : ∀ i ∈ l, dist (a i) (b i) ≤ f i * c + d) :
    dist ((l.map a).foldr (· ⊞₂ ·) 0) ((l.map b).foldr (· ⊞₂ ·) 0) ≤ (l.map f).sum * c + l.length * d := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    refine (dist_box_le_sum_dist _ _ _ _).trans ?_
    linarith [h i List.mem_cons_self, ih fun j hj => h j (List.mem_cons_of_mem _ hj)]

/-- A fold of centered rational approximants admits controlled rational approximation and commutes approximately with reduction outside a small exceptional prime weight. -/
theorem box_fold_rational_and_reduction_bound {ι : Type} (l : List ι) {N : ℕ} (hl : l.length ≤ N) (hN : 1 ≤ N)
    (x : ι → w.W.M.F) (f : ι → ℝ) (ω : PrimeWeightDistribution) (hω : w.HasFiniteSupportBound ω) {R B δ ε S : ℝ}
    (hx : ∀ i ∈ l, w.HasNearbyRationalFiltration (x i) R B (f i))
    (hR : 1 ≤ R) (hB : 0 ≤ B) (hδ : 0 < δ) (hBaseErrorLeOne : δ ≤ 1) (hε : 0 < ε) (hS : S = N * (R + 2))
    (hΛ : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * B + w.fieldConstant * N * S * Real.log (2 * S / δ))) /
      ε ^ 3 ≤ ω.Λ) :
    w.HasNearbyRationalFiltration ((l.map x).foldr (· ⊞₂ ·) 0) (2 * S) (N * B + w.fieldConstant * N * S * Real.log (2 * S / δ))
        ((l.map f).sum + 20 * N * δ) ∧
      ω.HasSmallExceptionalPrimeWeight ε fun P => dist (w.reducedSubspaceHom P ((l.map x).foldr (· ⊞₂ ·) 0))
        ((l.map fun i => w.reducedSubspaceHom P (x i)).foldr (· ⊞₂ ·) 0) ≤ 2 * (l.map f).sum + 20 * N * δ + ε := by
  classical
  set K := ε ^ 2 / (8 * S * N ^ 2)
  set H := (N : ℝ) * B + w.fieldConstant * N * S * Real.log (2 * S / δ)
  set m := w.fieldConstant * S * Real.log (2 * S / δ)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hS0 : 1 ≤ S := hS.symm ▸ one_le_mul_of_one_le_of_one_le hN1 (by linarith)
  have hRad : 0 ≤ R + 2 * δ := by positivity
  have hRadius : (N : ℝ) * (R + 2 * δ) ≤ S := by rw [hS]; gcongr; linarith
  have hK : 0 < K := by positivity
  have hc := (Nat.cast_nonneg _).trans w.card_basis_index_le_field_constant
  have hm0 : 0 ≤ m := mul_nonneg (by positivity) (Real.log_nonneg ((le_div_iff₀ hδ).2 (by linarith)))
  have hH : H = N * (B + m) := by unfold H m; ring
  have hH0 : 0 ≤ H := by rw [hH]; positivity
  choose! z hgen hgrid hdeg hdist hmean using fun i hi => w.exists_grid_approx_of_nearby_rat (hx i hi) hδ
  have hcard : (l.length : ℝ) ≤ N := by exact_mod_cast hl
  have hlen0 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  have hle : (l.length : ℝ) * δ ≤ N * δ := mul_le_mul_of_nonneg_right hcard hδ.le
  have hNe : (0 : ℝ) ≤ N * δ := mul_nonneg hNpos.le hδ.le
  obtain ⟨hfin, hg, hd, ha, -, hfold⟩ := w.fold_box_grid_approximation_bounds ω hω z z (H := H) (K := K)
    (m := m) (B₀ := B) (e₀ := δ) hδ (by linarith) hRad hRadius hK rfl hH.ge l hl
    fun i hi => ⟨hgen i hi, hgrid i hi, hdeg i hi, hmean i hi, by rw [dist_self]; linarith⟩
  have hxz := dist_fold_le l z x f 1 (2 * δ) fun i hi => by simpa using hdist i hi
  rw [mul_one] at hxz
  refine ⟨⟨_, (Ext.IsRat.centerBySlopeMoment hfin ⟨hg.2.1, hg.2.2⟩).mono ?_ ?_, ?_⟩, ?_⟩
  · have h1 := (mul_le_mul_of_nonneg_right hcard hRad).trans hRadius
    nlinarith
  · rw [hH]
    exact hd.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
  · refine (dist_triangle _ _ _).trans ((add_le_add (b := l.length * (2 * δ)) ?_ hxz).trans ?_)
    · rw [DigitWindowLifts.dist_centered_eq_abs_mean (by rw [RankedSubspaceSystem.total_valuation_eq_total_mass]; exact w.W.mass)]
      exact ha
    · linarith
  · have hSqrt : √(8 * S * K) = ε / N := by
      rw [show 8 * S * K = (ε / N) ^ 2 by unfold K; field_simp]
      exact Real.sqrt_sq (by positivity)
    have hp := ω.prime_weight_normalizer_pos
    refine HasSmallExceptionalPrimeWeight.mono ω hfold ?_ fun P _ hP => ?_
    · refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
      unfold K
      field_simp
      linarith [(div_le_iff₀ (pow_pos hε 3)).mp hΛ]
    · have h1 := (w.dist_reduced_subspace_hom_le_dist P _ _).trans ((dist_comm _ _).trans_le hxz)
      have h3 := dist_fold_le l (fun i => w.reducedSubspaceHom P (z i)) (fun i => w.reducedSubspaceHom P (x i))
        f 1 (2 * δ) fun i hi => by simpa using (w.dist_reduced_subspace_hom_le_dist P _ _).trans (hdist i hi)
      rw [hSqrt] at hP
      have h4 := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ ε / N)
      rw [mul_div_cancel₀ _ hNpos.ne'] at h4
      exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add h1 hP) h3).trans (by linarith))

theorem special_fiber_digit_zero_profile (weightOffset : ShuktaAnalysis.ShuktaAnalyticData) (P : Nat.Primes) (n : ℕ) {E : DigitSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hE : IsLocallyUniform E) : weightOffset.specialFiberDigitFiltration P n 0 E = 0 := by
  unfold ShuktaAnalysis.ShuktaAnalyticData.specialFiberDigitFiltration
  split
  next h => rw [ShuktaAnalysis.Cone.assemble_prime_power_zero_profile _ hE, Core.core_map_zero]
  next => rfl

end MatrixDefectCalculus

namespace ShuktaAnalyticData

private theorem box_fold_filter_eq_of_zero_off {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {σ : Type} [Fintype σ]
    (u : σ → X) (q : σ → Bool) (hu : ∀ i, q i = false → u i = 0) :
    finsetBoxFold Finset.univ u = ((Finset.univ.toList.filter q).map u).foldr (· ⊞₂ ·) 0 := by
  unfold finsetBoxFold
  induction (Finset.univ : Finset σ).toList with
  | nil => rfl
  | cons i l ih =>
    cases hq : q i
    · simp [hq, hu i hq, ih]
    · simp [hq, ih]

private theorem length_filter_to_list_eq_card {σ : Type} [DecidableEq σ] (s : Finset σ) (q : σ → Bool) :
    (s.toList.filter q).length = (s.filter fun i => q i).card := by
  rw [← List.toFinset_card_of_nodup (s.nodup_toList.filter q), List.toFinset_filter, Finset.toList_toFinset]

open Classical in
/-- Forms the box sum of the supported projective pair realizations for a single component over all automorphisms. -/
def projectiveComponentBoxSum {sc' : DigitApproximationScales} {ν : Type} {coordinateModuli : ν → ℕ} [∀ γ, NeZero (coordinateModuli γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (restrictWitnessToImage : Finset (ν × (L ≃ₐ[ℚ] L)))
    (J : ∀ i : restrictWitnessToImage, w.HasApproximateProjectivePair sc' i.1.2 (coordinateModuli i.1.1) (a i.1)) (γ : ν) (X : DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) : w.W.M.F :=
  finsetBoxFold Finset.univ fun τ' => if h : (γ, τ') ∈ restrictWitnessToImage then (J ⟨(γ, τ'), h⟩).Y X else 0

set_option maxHeartbeats 800000 in
/-- Supported approximate projective pairs combine into a near minimizer when the two scales agree on common data and satisfy the aggregation budgets. -/
theorem near_minimizer_of_projective_parts {sc sc' : DigitApproximationScales} (hω : w.HasFiniteSupportBound sc.ω) {ν : Type} [Fintype ν] [DecidableEq ν]
    {coordinateModuli : ν → ℕ} [∀ γ, NeZero (coordinateModuli γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (restrictWitnessToImage : Finset (ν × (L ≃ₐ[ℚ] L)))
    (ha0 : ∀ i ∉ restrictWitnessToImage, a i = 0) (hs : ∀ i, IsBoundedDecreasingDigitProfile sc.n (a i))
    (J : ∀ i : restrictWitnessToImage, w.HasApproximateProjectivePair sc' i.1.2 (coordinateModuli i.1.1) (a i.1)) (hSamePrimeWeights : sc'.ω = sc.ω) (hn : sc'.n = sc.n)
    (hτ : sc'.τ = sc.τ) (hY : sc'.Y = sc.Y) (hε : restrictWitnessToImage.card * sc'.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * restrictWitnessToImage.card * sc'.e ≤ sc.e) (hRepresentationEq : Real.log (sc'.G / sc'.e) ≤ sc.T)
    (hN : (restrictWitnessToImage.card : ℝ) ≤ Real.exp sc.T) (hG : (50 * w.fieldConstant * (restrictWitnessToImage.card : ℝ) ^ 2 * sc.T) ^ 2 * sc'.G ≤ sc.G)
    (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (hX : ∀ γ, IsLocallyUniform (X γ))
    (hb : ∀ γ, IsNonpositiveOnFixedPoints (w.projectiveComponentBoxSum restrictWitnessToImage J γ (X γ))) :
    w.HasCenteredDigitBoxLift sc a (fun γ => w.liftBasisVariable 1 (X γ)) (finsetBoxFold Finset.univ fun γ => w.projectiveComponentBoxSum restrictWitnessToImage J γ (X γ))  := by
  classical
  obtain ⟨ω', n', T', e', τ, G', lo', Y', hInnerWeightCondition, hInnerPrimeDepthBound, hInnerScaleDepthCondition, hT', hInnerCapacityLower, he'0, hTotalErrorLeOne, hInnerToleranceNonneg, hInnerToleranceUpper, hLambdaComparison⟩ := sc'
  simp only at hSamePrimeWeights hn hτ hε he hRepresentationEq hG
  subst hSamePrimeWeights hn hτ
  set N := restrictWitnessToImage.card with hCard
  have hT := sc.hundred_le_scale
  have hTG := sc.scale_le_size_bound
  have hep := sc.entropy_drop_pos
  have he1 := sc.error_le_scale_bound
  have hΛ := sc.weight_normalizer_ge_error_ratio
  have hd1 : (1 : ℝ) ≤ Fintype.card w.D := Nat.one_le_cast.mpr w.one_le_card_basis_index
  have hdc := w.card_basis_index_le_field_constant
  have hG1 : (1 : ℝ) ≤ G' := by linarith
  have hInnerErrorLeOne : e' ≤ 1 := hTotalErrorLeOne.trans (by rw [div_le_one (by linarith)]; linarith)
  let y : ν → (L ≃ₐ[ℚ] L) → w.W.M.F := fun γ τ =>
    if h : (γ, τ) ∈ restrictWitnessToImage then (J ⟨(γ, τ), h⟩).Y (X γ) else 0
  -- Filtering preserves the order used by finsetBoxFold in both sums.
  let fiber : ν → List (L ≃ₐ[ℚ] L) := fun γ =>
    (Finset.univ : Finset (L ≃ₐ[ℚ] L)).toList.filter fun τ => decide ((γ, τ) ∈ restrictWitnessToImage)
  let rows : List ν := (Finset.univ : Finset ν).toList.filter fun γ => decide (∃ τ, (γ, τ) ∈ restrictWitnessToImage)
  let realizedComponents : ν → w.W.M.F := fun γ => w.projectiveComponentBoxSum restrictWitnessToImage J γ (X γ)
  have hMem : ∀ γ τ, τ ∈ fiber γ → (γ, τ) ∈ restrictWitnessToImage := fun γ τ h => by simpa [fiber] using h
  have hEmpty : ∀ γ, (¬ ∃ τ, (γ, τ) ∈ restrictWitnessToImage) → fiber γ = [] := fun γ hγ =>
    List.filter_eq_nil_iff.2 fun τ _ h => hγ ⟨τ, by simpa using h⟩
  have hFold (γ) : realizedComponents γ = ((fiber γ).map (y γ)).foldr (· ⊞₂ ·) 0 := by
    rw [show realizedComponents γ = finsetBoxFold Finset.univ (y γ) by simp only [realizedComponents, projectiveComponentBoxSum, y]]
    exact box_fold_filter_eq_of_zero_off _ _ fun τ h => dite_eq_right (by simpa using h)
  have hout : (finsetBoxFold Finset.univ fun γ => w.projectiveComponentBoxSum restrictWitnessToImage J γ (X γ)) = (rows.map realizedComponents).foldr (· ⊞₂ ·) 0 :=
    box_fold_filter_eq_of_zero_off realizedComponents _ fun γ hγ => by
      rw [hFold γ, hEmpty γ (by simpa using hγ)]; rfl
  have hMean := (admissible_box_fold (h := w.toNumberFieldLocalShuktaData) _ hb Finset.univ.toList).slopeMoment
  rcases Nat.eq_zero_or_pos N with hN0 | hN1
  · have hSupport : restrictWitnessToImage = ∅ := Finset.card_eq_zero.1 (hCard ▸ hN0)
    have hRows : rows = [] := List.filter_eq_nil_iff.2 fun γ _ h => by
      obtain ⟨τ, hτ⟩ := of_decide_eq_true h
      simp [hSupport] at hτ
    rw [hout, hRows]
    simp only [List.map_nil, List.foldr_nil]
    have hg0 : 0 ≤ sc.G := by linarith
    refine ⟨ValuedFiltration.slope_moment_zero, ⟨0, RationalFiltrations.mono RationalFiltrations.inducedConstruction hg0 hg0,
      (dist_self _).trans_le sc.entropy_drop_pos.le⟩, ?_⟩
    refine HasSmallExceptionalPrimeWeight.mono sc.ω
      (sc.ω.exceptional_weight_zero_of_support fun P _ => ?_) (by norm_num) fun P _ h => h
    intro E hE
    have hb := w.special_fiber_box_sum_eq_full P sc.n a hs E (by convert hE.1) ∅ id
      (by simp) (fun α _ => ha0 α (by simp [hSupport]))
    rw [w.reduced_subspace_hom_zero]
    refine le_trans (le_of_eq ?_) sc.entropy_drop_pos.le
    apply dist_eq_zero.mpr
    simp [finsetBoxFold] at hb
    exact hb
  have hNreal : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hNpos : (0 : ℝ) < N := by linarith
  obtain ⟨hCost, hOuterAggregationBudget, hInnerPrimeBudget, hOuterRadiusLeCapacity, hOuterComplexityLeCapacity⟩ :=
    MatrixDefectCalculus.iterated_box_budget_bounds hd1 hdc hNreal hT hTG hep he1 hΛ hG1 he'0 hInnerErrorLeOne hRepresentationEq hN hG
  have htotal : ∑ γ, (fiber γ).length = N := by
    have ht : ∑ i : ν × (L ≃ₐ[ℚ] L), (if i ∈ restrictWitnessToImage then 1 else 0) = N := by
      simp [Finset.sum_ite_mem, hCard]
    rw [← ht, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [length_filter_to_list_eq_card, Finset.card_filter]
    exact Finset.sum_congr rfl fun τ _ => by simp
  have hLength (γ) : (fiber γ).length ≤ N := htotal ▸ Finset.single_le_sum (fun i _ => Nat.zero_le (fiber i).length) (Finset.mem_univ γ)
  have hRows : rows.length ≤ N := by
    rw [length_filter_to_list_eq_card]
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := Prod.fst) (s := restrictWitnessToImage))
    intro γ hγ
    obtain ⟨τ, h⟩ := of_decide_eq_true (Finset.mem_filter.mp hγ).2
    exact Finset.mem_image.mpr ⟨(γ, τ), h, rfl⟩
  have hd : rows.Nodup := (Finset.nodup_toList _).filter _
  have hsum : (rows.map fun γ => ((fiber γ).length : ℝ)).sum ≤ N := by
    rw [← List.sum_toFinset _ hd, ← htotal, Nat.cast_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.cast_nonneg _
  have hRowCount : (rows.length : ℝ) ≤ N := by exact_mod_cast hRows
  -- Apply the same reduction bound within each fiber and across the nonempty fibers.
  have hinner (γ : ν) := MatrixDefectCalculus.box_fold_rational_and_reduction_bound w (fiber γ) (hLength γ) hN1 (y γ) (fun _ => e') sc.ω hω
      (R := G') (B := G') (δ := e' / N) (ε := sc.e / (4 * N)) (S := N * (G' + 2))
      (fun τ h => by simp only [y, dite_eq_left (hMem γ τ h)]; exact (J _).approx _ (hX γ))
      hG1 (by linarith) (div_pos he'0 hNpos) (by rw [div_le_one hNpos]; linarith) (by positivity) rfl hOuterAggregationBudget
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, ← hFold] at hinner
  let f : ν → ℝ := fun γ => ((fiber γ).length : ℝ) * e' + 20 * N * (e' / N)
  obtain ⟨hRat, hReduction⟩ := MatrixDefectCalculus.box_fold_rational_and_reduction_bound w rows hRows hN1 realizedComponents f sc.ω hω
    (R := 2 * (N * (G' + 2)))
    (B := N * G' + w.fieldConstant * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)))
    (δ := e') (ε := sc.e / 4) (S := N * (2 * (N * (G' + 2)) + 2))
    (fun γ _ => (hinner γ).1) (by nlinarith) hCost he'0 hInnerErrorLeOne (by positivity) rfl hInnerPrimeBudget
  have hCancel : 20 * (N : ℝ) * (e' / N) = 20 * e' := by field_simp
  have hWeightedErrorSum : (rows.map f).sum =
      (rows.map fun γ => ((fiber γ).length : ℝ)).sum * e' + rows.length * (20 * N * (e' / N)) :=
    by simp only [f, List.sum_map_add, List.sum_map_mul_right, List.map_const', List.sum_replicate, nsmul_eq_mul]
  have hTotalError : (rows.map fun γ => ((fiber γ).length : ℝ)).sum * e' ≤ N * e' :=
    mul_le_mul_of_nonneg_right hsum he'0.le
  have hLenError : (rows.length : ℝ) * e' ≤ N * e' := mul_le_mul_of_nonneg_right hRowCount he'0.le
  have hNe : 0 ≤ (N : ℝ) * e' := by positivity
  have hq : (rows.length : ℝ) * (sc.e / (4 * N)) ≤ sc.e / 4 := by
    calc _ ≤ (N : ℝ) * (sc.e / (4 * N)) := mul_le_mul_of_nonneg_right hRowCount (by positivity)
      _ = sc.e / 4 := by field_simp
  refine ⟨hMean, ?_, ?_⟩
  · rw [hout]
    refine ShuktaAnalyticData.HasNearbyRationalFiltration.mono w hRat (by linarith) hOuterComplexityLeCapacity ?_
    rw [hWeightedErrorSum, hCancel]
    nlinarith
  have hNames := sc.ω.exceptional_weight_finset_forall (Finset.univ : Finset restrictWitnessToImage) (fun _ => e')
    _ fun i _ => (J i).names (X i.1.1) (hX _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← hCard] at hNames
  have hExceptions := sc.ω.exceptional_weight_finset_forall rows.toFinset (fun _ => sc.e / (4 * N))
    _ fun γ _ => (hinner γ).2
  simp only [Finset.sum_const, nsmul_eq_mul, List.toFinset_card_of_nodup hd] at hExceptions
  refine HasSmallExceptionalPrimeWeight.mono sc.ω
    (exceptional_bound_of_comparison sc.ω (exceptional_bound_of_comparison sc.ω hNames hExceptions) hReduction) (by linarith) ?_
  rintro P hP ⟨⟨hn, hi⟩, hm⟩ E hE
  have hJoint : IsLocallyUniform fun o i => E i o := by convert hE.1
  have hUniform := ShuktaAnalysis.uniform_coordinate_of_joint_uniform hJoint
  let c : ν → (L ≃ₐ[ℚ] L) → (w.A.res P).M.F := fun γ τ =>
    w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (a (γ, τ)) (E (γ, τ))
  let part γ := ((fiber γ).map (c γ)).foldr (· ⊞₂ ·) 0
  rw [hout]
  have hFlatten : (finsetBoxFold Finset.univ fun γ => finsetBoxFold Finset.univ fun τ =>
      w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (a (γ, τ)) (E (γ, τ))) =
      finsetBoxFold Finset.univ fun i => w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (a i) (E i) := by
    have h7 := sc.ω.seven_le_supported_prime P hP
    obtain ⟨K, hK, hmem, -⟩ := exists_flat_cone_of_indep_family (ShuktaAnalysis.joint_uniform_implies_independent hJoint)
      (x := fun i => assemblePrimePowerDigitFiltration (w.toRationalShuktaData.sys P h7) sc.n (a i) (E i)) fun i => by
        let r := ShuktaAnalysis.Cone.prime_power_digit_replication_family (w.toRationalShuktaData.sys P h7) (hs i)
        exact ⟨r.replication_bound _ (hUniform i), r.eqv.idempotent_fixes_image (hUniform i)⟩
    simp only [ShuktaAnalysis.ShuktaAnalyticData.specialFiberDigitFiltration, dite_eq_left h7,
      ← ShuktaAnalysis.Core.level_slice_finset_box_sum (w.toRationalShuktaData.core P)]
    rw [← ShuktaAnalysis.Cone.FlatDigitConvolution.finset_box_product_flat hK Finset.univ Finset.univ (fun q => hmem q),
      Finset.univ_product_univ]
  have hcone : (finsetBoxFold Finset.univ fun γ => finsetBoxFold Finset.univ (c γ)) = (rows.map part).foldr (· ⊞₂ ·) 0 := by
    trans finsetBoxFold Finset.univ part
    · refine congrArg (finsetBoxFold Finset.univ) (funext fun γ => box_fold_filter_eq_of_zero_off (c γ) _ fun τ h => ?_)
      unfold c
      rw [ha0 _ (by simpa using h)]
      exact MatrixDefectCalculus.special_fiber_digit_zero_profile _ _ _ (hUniform _)
    · exact box_fold_filter_eq_of_zero_off part _ fun γ hγ => by
        unfold part
        rw [hEmpty γ (by simpa using hγ)]
        rfl
  refine (congrArg (dist _) (hFlatten.symm.trans hcone)).trans_le ?_
  have hA := MatrixDefectCalculus.dist_fold_le rows (fun γ => w.reducedSubspaceHom P (realizedComponents γ))
    part (fun γ => ((fiber γ).length : ℝ))
    (3 * e') (20 * e' + sc.e / (4 * N)) (by
      intro γ hγ
      have h := hi γ (List.mem_toFinset.2 hγ)
      rw [hCancel] at h
      have hh := MatrixDefectCalculus.dist_fold_le (fiber γ) (fun τ => w.reducedSubspaceHom P (y γ τ))
        (c γ) (fun _ => 0) 0 e' (by
          intro τ hτ
          have hl := hMem γ τ hτ
          unfold y c
          rw [dite_eq_left hl, zero_mul, zero_add]
          refine hn ⟨(γ, τ), hl⟩ (Finset.mem_univ _) (E (γ, τ)) ⟨hUniform (γ, τ), ?_⟩
          convert hE.2 γ τ using 4 with o
          exact congrArg (w.readIndexedCoordinate P sc.n) (w.lift_basis_variable_eq_galois_smul τ (X γ) o))
      exact (dist_triangle _ _ _).trans ((add_le_add h hh).trans (by linarith)))
  refine (dist_triangle _ _ _).trans ((add_le_add hm hA).trans ?_)
  rw [hWeightedErrorSum, hCancel]
  linarith

end ShuktaAnalyticData

namespace FrobeniusPairingEstimates

variable (h : NumberFieldLocalShuktaData L)

theorem block_top_and_opposite (B : DigitBlock) : ValuedFiltration.IsOppositeFiltration (B.top h.W) (B.negateInput h.W) :=
  DigitBlock.opposite_pairs (W := h.W) B

theorem block_compatible_of_finite_support (B : DigitBlock) {y : h.W.M.F} (hy : B.IsFinitelySupportedSubspace y) : ValuedFiltration.IsSplitAlongFiltration (B.top h.W) (B.negateInput h.W) y := by
  have := h.toExt.extended_filtered_system_is_dense
  exact ((block_top_and_opposite h B).is_split_along_iff_flat_locus).2 (FiniteDigitModels.partition_compatible_of_disjoint (W := h.W) hy)

theorem embedded_off_residue_pair_compatible (B : DigitBlock) {y : h.W.M.F} (hy : IsNonpositiveOnFixedPoints y) (hoff : B.IsOffDivisor h.W y) :
    ValuedFiltration.IsSplitAlongFiltration (B.top h.W) (B.negateInput h.W) y ∧ conePairing (B.top h.W) y = 0 ∧ conePairing (B.negateInput h.W) y = 0 := by
  have := h.toExt.extended_filtered_system_is_dense
  exact away_compatible_with_opposite (block_top_and_opposite h B) ⟨(DigitBlock.replication_bound (W := h.W) B).1, (DigitBlock.finitely_supported_top (W := h.W) B).1⟩
    ⟨(DigitBlock.replication_bound (W := h.W) B).2, (DigitBlock.finitely_supported_top (W := h.W) B).2⟩ hoff

theorem block_compatible_box_add (B : DigitBlock) {y y' : h.W.M.F} (hy : ValuedFiltration.IsSplitAlongFiltration (B.top h.W) (B.negateInput h.W) y)
    (hy' : ValuedFiltration.IsSplitAlongFiltration (B.top h.W) (B.negateInput h.W) y') : ValuedFiltration.IsSplitAlongFiltration (B.top h.W) (B.negateInput h.W) (y ⊞₂ y') :=
  (block_top_and_opposite h B).is_split_along_box hy hy'

theorem scaled_opposite_block_compatible (B : DigitBlock) {c : ℝ≥0} (hc : c ≠ 0) {y : h.W.M.F}
    (hy : ValuedFiltration.IsSplitAlongFiltration (B.top h.W) (B.negateInput h.W) y) :
    ValuedFiltration.IsOppositeFiltration (c • B.top h.W) (c • B.negateInput h.W) ∧ ValuedFiltration.IsSplitAlongFiltration (c • B.top h.W) (c • B.negateInput h.W) y :=
  ⟨(block_top_and_opposite h B).smul c, (block_top_and_opposite h B).is_split_along_scale_pair hy c⟩

end FrobeniusPairingEstimates

namespace ProjectivePairAssembly

/-- The squared radial norm of the box sum of digit filtrations on joint uniform samples equals the sum of the diagonal fiber Gram terms. -/
theorem fiber_box_sum_norm_sq_eq_gram (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {a : ι → ℕ → ℝ → ℝ≥0} (ha : ∀ i, IsBoundedDecreasingDigitProfile n (a i))
    {E : ι → DigitSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsLocallyUniform (fun o i => E i o)) :
    radialNorm (finsetBoxFold Finset.univ fun i => w.toRationalShuktaData.specialFiberDigitFiltration P n (a i) (E i)) ^ 2 =
      ∑ i, Cone.limitTowerPairing P n (a i) (a i) := by
  let S := w.toRationalShuktaData.sys P h7
  have hu := IsLocallyUniform.trivialObject hE
  have hK i := S.small_bias_cone_is_flat (hu i)
  have hx i := Cone.prime_power_assembly_mem_cone S (E := E i) (ha i)
  have h := (finset_box_independent_cones (ShuktaAnalysis.joint_uniform_implies_independent hE)
    (DigitProbability.indep_const_of_local hE.1)
    (𝒦 := fun i => {x | DigitFiltrationSynthesis.Cone (S.small_bias_family n (E i)) x})
    (fun i => ⟨(hK i).1.zero, (hK i).1.smul, (hK i).1.box⟩) (fun i => (hK i).2) hx hx
    (ShiftedLatticeFiltration.zero_fixed_by_stabilizer _) (ShiftedLatticeFiltration.zero_fixed_by_stabilizer _)).2.2.1
  simp only [box_zero_right, cone_pairing_zero_right, add_zero] at h
  simp only [ShuktaAnalysis.ShuktaAnalyticData.specialFiberDigitFiltration, dite_eq_left h7,
    ← Core.level_slice_finset_box_sum (w.toRationalShuktaData.core P)]
  rw [((w.toRationalShuktaData.core P).core_map_preserves_pairing_norm _ 0).2, ← cone_pairing_self, h]
  exact Finset.sum_congr rfl fun i _ => Cone.pairing_assemble_prime_power S (ha i) (ha i) (hu i)

/-- The dimension-weighted matrix approximation cost is at most the twentieth power of the capacity to error ratio. -/
theorem matrix_cost_le_capacity_ratio_pow {d fieldConstant G e : ℝ} (hd : 1 ≤ d) (hBasisCardLeScaleG : d ≤ G) (hc1 : 1 ≤ fieldConstant) (hCompatX : fieldConstant ≤ G) (hG : 100 ≤ G)
    (he : 0 < e) (he1 : e ≤ 1) :
    d * (8 * (d * (G + 2)) * d ^ 3 * (d * G + fieldConstant * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e))) /
      e ^ 3 ≤ (G / e) ^ 20 := by
  have hS : d * (G + 2) ≤ 2 * G ^ 2 := by nlinarith
  have hL : 0 ≤ Real.log (2 * (d * (G + 2)) / e) :=
    Real.log_nonneg ((le_div_iff₀ he).mpr (by nlinarith))
  have hL' : Real.log (2 * (d * (G + 2)) / e) ≤ 4 * G ^ 2 / e := by
    refine (Real.log_le_self (by positivity)).trans ?_
    gcongr ?_ / _
    linarith
  have h : G * G ≤ G ^ 6 / e := by
    rw [← sq]
    exact (pow_le_pow_right₀ (by linarith : 1 ≤ G) (by decide : 2 ≤ 6)).trans (le_div_self (by positivity) he he1)
  calc _ ≤ G * (8 * (2 * G ^ 2) * G ^ 3 * (G * G + G * G * (2 * G ^ 2) * (4 * G ^ 2 / e))) / e ^ 3 := by gcongr
       _ ≤ G * (8 * (2 * G ^ 2) * G ^ 3 * (G ^ 6 / e + G * G * (2 * G ^ 2) * (4 * G ^ 2 / e))) / e ^ 3 := by gcongr
       _ = 144 * G ^ 12 / e ^ 4 := by ring
       _ ≤ _ := ratio_bound hG he he1 144 12 4 (by norm_num)

variable {sc : DigitApproximationScales} {ν : Type} {coordinateModuli : ν → ℕ} [∀ γ, NeZero (coordinateModuli γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (restrictWitnessToImage : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ restrictWitnessToImage, a i = 0)
    (J : ∀ i : restrictWitnessToImage, w.HasApproximateProjectivePair sc i.1.2 (coordinateModuli i.1.1) (a i.1)) (hc : w.fieldConstant ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)} (hX : IsLocallyUniform X)
include ha0 hc hX

open Classical in
/-- Some prime with joint uniform modular digits gives a fiber box sum whose radial norm approximates the projective component norm. -/
theorem exists_prime_fiber_norm_approx {τ₀ : L ≃ₐ[ℚ] L} (h₀ : (γ, τ₀) ∈ restrictWitnessToImage)
    (hde : (Fintype.card w.D : ℝ) * sc.e ≤ 1 / 2) :
    ∃ P ∈ sc.ω.S, ∃ E : (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n), IsLocallyUniform (fun o τ' => E τ' o) ∧
      |radialNorm (w.projectiveComponentBoxSum restrictWitnessToImage J γ X) - radialNorm (finsetBoxFold Finset.univ
        fun τ' => w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (a (γ, τ')) (E τ'))| ≤
        100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * sc.T := by
  have he0 := sc.entropy_drop_pos
  have hHundredLeTime := sc.hundred_le_scale
  have he1 : sc.e ≤ 1 / 100 := sc.error_le_scale_bound.trans (one_div_le_one_div_of_le (by norm_num) hHundredLeTime)
  have hω : w.HasFiniteSupportBound sc.ω := (J ⟨(γ, τ₀), h₀⟩).prime_support_in_coordinates
  have hAutomorphismCountEqBasisCount : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, w.card_basis_index_eq_finrank]; exact IsGalois.card_aut_eq_finrank ℚ L
  have hCardPos : (1 : ℝ) ≤ Fintype.card w.D := Nat.one_le_cast.mpr w.one_le_card_basis_index
  have hdc := w.card_basis_index_le_field_constant
  have hFirstTermCompatible := sc.scale_le_size_bound
  have hτ : sc.τ ≤ 1 := sc.mismatch_le_error_ratio_pow.trans
    (pow_le_one₀ (by positivity) ((div_le_one (by linarith : 0 < sc.T)).2 (by linarith)))
  have hq := (J ⟨(γ, τ₀), h₀⟩).hat
  let x : (L ≃ₐ[ℚ] L) → w.W.M.F := fun τ' => if h : (γ, τ') ∈ restrictWitnessToImage then (J ⟨(γ, τ'), h⟩).Y X else 0
  have hGnonneg : (0 : ℝ) ≤ sc.G := by linarith
  have hx (i) : (x i).slopeMoment = 0 ∧ w.HasNearbyRationalFiltration (x i) sc.G sc.G sc.e := by
    unfold x
    split
    next h => exact ⟨((J ⟨(γ, i), h⟩).replication_bound X hX).slopeMoment, (J ⟨(γ, i), h⟩).approx X hX⟩
    next => exact ⟨ValuedFiltration.slope_moment_zero, 0,
      RationalFiltrations.mono RationalFiltrations.inducedConstruction hGnonneg hGnonneg,
      (dist_self _).trans_le he0.le⟩
  have hΛ := matrix_cost_le_capacity_ratio_pow hCardPos (hdc.trans (hc.trans hFirstTermCompatible)) (hCardPos.trans hdc) (hc.trans hFirstTermCompatible)
    (hHundredLeTime.trans hFirstTermCompatible) he0 (by linarith)
  obtain ⟨-, hcomm⟩ := w.nearby_rat_and_reduction_weighted_sum Finset.univ (N := Fintype.card w.D)
    (by rw [Finset.card_univ, hAutomorphismCountEqBasisCount]) w.one_le_card_basis_index x (fun _ => 1) sc.ω hω (fun i _ => (hx i).1) (fun i _ => (hx i).2) (fun _ _ => le_rfl)
    (by linarith) hGnonneg he0 (by linarith) he0 rfl (hΛ.trans sc.weight_normalizer_ge_error_ratio)
  let s := Finset.univ.filter fun τ => (γ, τ) ∈ restrictWitnessToImage
  have hNames := sc.ω.exceptional_weight_finset_forall (Finset.univ : Finset s) (fun _ => sc.e)
    _ fun τ _ => (J ⟨(γ, τ.val), (Finset.mem_filter.mp τ.property).2⟩).names X hX
  have hPointwiseSquaredBound := exceptional_bound_of_comparison _ hNames hcomm
  obtain ⟨P, hSelectedWitnessCondition, hPrimePowerComparison, hPc⟩ := HasSmallExceptionalPrimeWeight.exists _ hPointwiseSquaredBound (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hle : (s.card : ℝ) ≤ Fintype.card w.D := by
      rw [← hAutomorphismCountEqBasisCount]; exact_mod_cast Finset.card_filter_le _ _
    linarith [mul_le_mul_of_nonneg_right hle he0.le])
  simp only [one_smul] at hPc
  have hPrimeInCoordinates : P ∈ w.CoordinateSubspace := hω (Finset.mem_coe.2 hSelectedWitnessCondition)
  have hq0 : (0 : ℝ) < coordinateModuli γ := Nat.cast_pos.mpr (NeZero.pos _)
  have hmul : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ * coordinateModuli γ := by
    refine le_trans ?_ hq
    have := (sc.has_bounded_filtration_support P hSelectedWitnessCondition).2
    gcongr
    linarith
  have hPQ : (P : ℕ) ^ sc.n ≤ coordinateModuli γ := by
    have hb := (le_mul_of_one_le_left (by positivity) hCardPos).trans
      (hmul.trans (mul_le_of_le_one_left hq0.le hτ))
    exact_mod_cast hb
  obtain ⟨fiberCoords, hResidueApproxSpecification⟩ := w.exists_uniform_galois_digit_reductions hPrimeInCoordinates sc.n (q := fun _ : Unit => coordinateModuli γ) (coordinateModuli γ) hPQ (fun _ => le_rfl)
    (fun _ => X) (DigitLiftEquivariance.uniform_unit_family hX)
  let E : (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n) := fun τ' => fiberCoords ((), τ')
  have hJointUniformResidues : IsLocallyUniform (fun o τ => E τ o) :=
    ShuktaAnalysis.uniform_family_comp_injective (E := fiberCoords) (i := fun τ => ((), τ))
      (fun _ _ h => congrArg Prod.snd h) (by convert hResidueApproxSpecification.1)
  have hu := IsLocallyUniform.trivialObject hJointUniformResidues
  have hsum := dist_finset_box_fold_le_sum (X := (w.A.res P).M.F) Finset.univ
    (fun τ => w.reducedSubspaceHom P (x τ))
    (fun τ => w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (a (γ, τ)) (E τ))
  have hh : _ ≤ (Fintype.card w.D : ℝ) * sc.e := hsum.trans (by
    rw [← hAutomorphismCountEqBasisCount, ← Finset.card_univ, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun τ _ => ?_
    by_cases h : (γ, τ) ∈ restrictWitnessToImage
    · simp only [x, dite_eq_left h]
      refine hPrimePowerComparison ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩ (Finset.mem_univ _) (E τ) ⟨hu τ, ?_⟩
      have hh := hResidueApproxSpecification.2 () τ
      simp only [← w.lift_basis_variable_eq_galois_smul] at hh
      refine hh.trans ((div_le_iff₀ hq0).mpr ?_)
      simpa using hmul
    · simp only [x, dite_eq_right h, w.reduced_subspace_hom_zero, ha0 _ h]
      rw [MatrixDefectCalculus.special_fiber_digit_zero_profile _ _ _ (hu τ)]
      exact (dist_self _).trans_le he0.le)
  refine ⟨P, hSelectedWitnessCondition, E, hJointUniformResidues, ?_⟩
  rw [← (w.reduced_subspace_hom_mean_norm hPrimeInCoordinates (w.projectiveComponentBoxSum restrictWitnessToImage J γ X)).2]
  refine (DigitWindowLifts.abs_sub_radial_norm_le_dist _ _).trans ?_
  refine (dist_triangle _ _ _).trans ((add_le_add hPc hh).trans ?_)
  rw [hAutomorphismCountEqBasisCount]
  nlinarith [mul_le_mul_of_nonneg_right hHundredLeTime (by positivity : 0 ≤ (Fintype.card w.D : ℝ) * sc.e)]

include ho

open Classical in
theorem projective_component_pairings :
    |conePairing (w.projectiveComponentBoxSum restrictWitnessToImage J γ X) (kernelPartitionFiltration w.W X) - ShuktaAnalyticData.galoisProfileMass sc a γ| ≤ o ∧
    ∀ B : DigitBlock, radialNorm (B.top w.W) ^ 2 ≤ sc.T ^ 2 →
      -ShuktaAnalyticData.galoisProfileMass sc a γ - o ≤ conePairing (w.projectiveComponentBoxSum restrictWitnessToImage J γ X) (B.negateInput w.W) := by
  let y := fun τ : L ≃ₐ[ℚ] L => if h : (γ, τ) ∈ restrictWitnessToImage then (J ⟨(γ, τ), h⟩).Y X else 0
  have hbox : w.projectiveComponentBoxSum restrictWitnessToImage J γ X = finsetBoxFold Finset.univ y := rfl
  set g := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ)
  have hg : 1 ≤ g := Nat.one_le_cast.mpr Fintype.card_pos
  have he := sc.entropy_drop_pos
  have hT := sc.hundred_le_scale
  have hb : g * (100 * sc.e * sc.T ^ 2) ≤ o := by
    have h0 : 0 ≤ g * sc.e * sc.T ^ 2 := by positivity
    have h := mul_le_mul_of_nonneg_left hg h0
    nlinarith
  rw [hbox, ShuktaAnalyticData.galoisProfileMass]
  constructor
  · obtain ⟨B, hB, -⟩ := IsLocallyUniform.exists_lift_of_slice_tuple_mem_up hX (DigitProbability.indep_const_of_local hX.1)
    have hB' : Setoid.ker X = B.quadraticEnergyBound := hB
    have ht : kernelPartitionFiltration w.W X = B.top w.W := by
      unfold kernelPartitionFiltration DigitBlock.top
      rw [hB']
    have hp := FrobeniusPairingEstimates.block_top_and_opposite w.toNumberFieldLocalShuktaData B
    have hz := (hp.is_split_along_iff_pairing_sum_zero 0).2 (by simp)
    have hs := relation_finset_box_fold (s := Finset.univ) (u := y) (c := fun τ => conePairing (B.top w.W) (y τ))
      (r := fun z a => conePairing (B.top w.W) z = a ∧ ValuedFiltration.IsSplitAlongFiltration (B.top w.W) (B.negateInput w.W) z)
      ⟨by simp, hz⟩ (fun x a z b hx hy => ⟨by rw [hp.pairing_box_eq_add_of_flat_locus hx.2 hy.2, hx.1, hy.1],
        hp.is_split_along_box hx.2 hy.2⟩) fun τ _ => by
        refine ⟨rfl, ?_⟩
        unfold y
        split
        next h =>
          exact FrobeniusPairingEstimates.block_compatible_of_finite_support w.toNumberFieldLocalShuktaData B
            (IsFixedOverVariable.on ((J ⟨(γ, τ), h⟩).fix X hX) (show B.IsDeterminedOnBlock X from hB'.ge))
        next => exact hz
    rw [ht, cone_pairing_comm, hs.1, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_card_nsmul _ _ (100 * sc.e * sc.T) ?_) ?_)
    · intro τ _
      rw [cone_pairing_comm, ← ht]
      unfold y
      split
      next h => exact ShuktaAnalyticData.HasApproximateProjectivePair.projective_dist_le_for_partition_box w (J ⟨(γ, τ), h⟩) hc hX
      next h => simp [ha0 _ h, logTotalValuation]; positivity
    · rw [Finset.card_univ, nsmul_eq_mul]
      exact le_trans (by gcongr; nlinarith) hb
  · intro B hB
    rw [cone_pairing_comm]
    refine le_trans ?_ (pairing_finset_box_fold _ _ _)
    refine le_trans ?_ (Finset.sum_le_sum (f := fun τ => -logTotalValuation sc.n (a (γ, τ)) - 100 * sc.e * sc.T ^ 2) ?_)
    · rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact sub_le_sub_left hb _
    · intro τ _
      rw [cone_pairing_comm]
      unfold y
      split
      next h => exact ShuktaAnalyticData.HasApproximateProjectivePair.projective_radius_sq_le_of_entropy w (J ⟨(γ, τ), h⟩) hc hX B hB
      next h => simp [ha0 _ h, logTotalValuation]; positivity

theorem projective_component_norm_bounds (hSourceIndexRelation : o ≤ 1) :
    |radialNorm (w.projectiveComponentBoxSum restrictWitnessToImage J γ X) ^ 2 - ShuktaAnalyticData.galoisProfileEnergy sc a γ| ≤ o ∧
    radialNorm (w.projectiveComponentBoxSum restrictWitnessToImage J γ X) ^ 2 ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 := by
  classical
  set D := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) with hD
  have hD1 : 1 ≤ D := Nat.one_le_cast.mpr Fintype.card_pos
  have hk : D = Fintype.card w.D := by
    rw [hD, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, w.card_basis_index_eq_finrank]
  have he := sc.entropy_drop_pos
  have hT := sc.hundred_le_scale
  have hde : D * sc.e ≤ 1 / 2 := by
    have h1 : 1 ≤ D * sc.T ^ 2 := one_le_mul_of_one_le_of_one_le hD1 (by nlinarith)
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ D * sc.e)]
  have hY : 1 ≤ sc.Y := by linarith [sc.seven_le_upperY]
  by_cases h : ∃ τ, (γ, τ) ∈ restrictWitnessToImage
  swap
  · push Not at h
    have ho' : 0 ≤ o := le_trans (by positivity) ho
    have hz τ := ha0 _ (h τ)
    simp only [ShuktaAnalyticData.projectiveComponentBoxSum, h, dite_eq_right, not_false_eq_true,
      ShuktaAnalysis.finset_box_sum_const_zero, radial_norm_zero, ShuktaAnalyticData.galoisProfileEnergy, hz]
    simp [logProfilePairing, ho']
    have := Real.log_nonneg hY
    positivity
  obtain ⟨τ, ht⟩ := h
  obtain ⟨P, hP, E, hE, hd⟩ := exists_prime_fiber_norm_approx w restrictWitnessToImage ha0 J hc γ hX ht (hk ▸ hde)
  have h7 := sc.ω.seven_le_supported_prime P hP
  obtain ⟨hlo, hhi⟩ := sc.has_bounded_filtration_support P hP
  have hnl := mul_nonneg (Nat.cast_nonneg sc.n (α := ℝ)) (Real.log_nonneg hY)
  have ha (τ) : IsBoundedDecreasingDigitProfile sc.n (a (γ, τ)) ∧
      (∀ m μ, a (γ, τ) m μ ≠ 0 → 1 < μ ∧ μ < sc.lo) ∧
      logProfilePairing sc.n (a (γ, τ)) (a (γ, τ)) ≤ sc.n * Real.log sc.Y := by
    by_cases h : (γ, τ) ∈ restrictWitnessToImage
    · let Ji := J ⟨(γ, τ), h⟩
      exact ⟨Ji.prefixAggregate, Ji.supp, logProfilePairing_self_le_mul_log Ji.prefixAggregate.1 Ji.le_one hY
        fun m μ hm => ⟨(Ji.supp m μ hm).1, (Ji.supp m μ hm).2.trans_le (hlo.trans hhi)⟩⟩
    · rw [ha0 _ h]
      exact ⟨ShuktaAnalysis.bounded_decreasing_digit_profile_zero _, by simp, by simpa [logProfilePairing] using hnl⟩
  set c := radialNorm (finsetBoxFold Finset.univ fun τ => w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (a (γ, τ)) (E τ))
  set x := radialNorm (w.projectiveComponentBoxSum restrictWitnessToImage J γ X)
  have hc2 : c ^ 2 = ShuktaAnalyticData.galoisProfileEnergy sc a γ := by
    unfold c ShuktaAnalyticData.galoisProfileEnergy
    rw [fiber_box_sum_norm_sq_eq_gram w P h7 (a := fun τ => a (γ, τ)) (fun τ => (ha τ).1) hE]
    exact Finset.sum_congr rfl fun τ _ =>
      coneDigitPairing_eq_logProfilePairing w.explicit_digit_interval_criteria hlo (ha τ).2.1 (ha τ).2.1
  have hb : c ^ 2 ≤ D * (sc.n * Real.log sc.Y) := by
    rw [hc2, hD, ← Finset.card_univ, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun τ _ => (ha τ).2.2
  have hc0 : 0 ≤ c := radial_norm_nonneg _
  have hx0 : 0 ≤ x := radial_norm_nonneg _
  have hcT : c ≤ D * sc.T := by
    have h1 : 1 ≤ D * sc.T := by nlinarith
    nlinarith [hb.trans (mul_le_mul_of_nonneg_left sc.depth_mul_log_endpoint_le (by positivity))]
  have hsq : |x ^ 2 - c ^ 2| ≤ o := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x + c)]
    refine le_trans ?_ ho
    have hTime := (le_div_iff₀ (by linarith : 0 < sc.T)).mp sc.error_le_scale_bound
    have hxc : x + c ≤ 10 * D * sc.T := by nlinarith [(abs_le.mp hd).2]
    refine (mul_le_mul hxc hd (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [hD]
    ring
  rw [← hc2, ← hk]
  refine ⟨hsq, ?_⟩
  linarith [(abs_le.mp hsq).2, mul_le_mul_of_nonneg_right (by nlinarith : D ≤ 2 * D ^ 2) hnl]

end ProjectivePairAssembly

section
namespace ShuktaAnalyticData

/-- Constructs a joint realization from supported approximate projective pairs, with parts given by the component box sums and zero parts at unsupported components. -/
theorem GradedSubspaceFamily.exists_realization_of_projective_pairs {sc sc' : DigitApproximationScales} {ν : Type} [Fintype ν] [DecidableEq ν] {coordinateModuli : ν → ℕ} [∀ γ, NeZero (coordinateModuli γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (restrictWitnessToImage : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ restrictWitnessToImage, a i = 0)
    (J : ∀ i : restrictWitnessToImage, w.HasApproximateProjectivePair sc' i.1.2 (coordinateModuli i.1.1) (a i.1)) (hω : w.HasFiniteSupportBound sc.ω) (hc : w.fieldConstant ≤ sc'.T)
    (hSamePrimeWeights : sc'.ω = sc.ω) (hn : sc'.n = sc.n) (hτ : sc'.τ = sc.τ) (hY : sc'.Y = sc.Y) (hT : sc.T ≤ sc'.T)
    (hs : ∀ i, IsBoundedDecreasingDigitProfile sc.n (a i)) (hε : restrictWitnessToImage.card * sc'.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * restrictWitnessToImage.card * sc'.e ≤ sc.e) (hRepresentationEq : Real.log (sc'.G / sc'.e) ≤ sc.T)
    (hN : (restrictWitnessToImage.card : ℝ) ≤ Real.exp sc.T) (hG : (50 * w.fieldConstant * (restrictWitnessToImage.card : ℝ) ^ 2 * sc.T) ^ 2 * sc'.G ≤ sc.G) {o : ℝ} (hSourceIndexRelation : o ≤ 1)
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc'.e * sc'.T ^ 2 ≤ o) :
    ∃ Λ : w.GradedSubspaceFamily sc ν coordinateModuli a o, (∀ γ X, Λ.part γ X = w.projectiveComponentBoxSum restrictWitnessToImage J γ X) ∧
      ∀ γ, (∀ τ', (γ, τ') ∉ restrictWitnessToImage) → Λ.part γ = 0 := by
  classical
  have hfm : ∀ γ, galoisProfileMass sc a γ = galoisProfileMass sc' a γ := fun γ => by simp only [galoisProfileMass, hn]
  have hfg : ∀ γ, galoisProfileEnergy sc a γ = galoisProfileEnergy sc' a γ := fun γ => by simp only [galoisProfileEnergy, hn]
  have hTargetNonzero : 0 ≤ sc.T := by linarith [sc.hundred_le_scale]
  have hb (γ) (X) (hX : IsLocallyUniform X) :
      IsNonpositiveOnFixedPoints (w.projectiveComponentBoxSum restrictWitnessToImage J γ X) := by
    unfold projectiveComponentBoxSum
    refine admissible_box_fold (h := w.toNumberFieldLocalShuktaData) _ (fun τ => ?_) _
    split
    next h => exact (J ⟨(γ, τ), h⟩).replication_bound X hX
    next => exact DigitCombination.replication_bound_zero
  refine ⟨{ part := fun γ => w.projectiveComponentBoxSum restrictWitnessToImage J γ
            eqv := fun γ => ?_
            replication_bound := hb
            fix := fun γ X hX => ?_
            combined_shifted_lifts_approx := fun X hX => w.near_minimizer_of_projective_parts hω restrictWitnessToImage ha0 hs J hSamePrimeWeights hn hτ hY hε he hRepresentationEq hN hG X hX (fun γ => hb γ _ (hX γ))
            pairing_mass_error_le := fun γ X hX => by
              rw [hfm]
              exact (ProjectivePairAssembly.projective_component_pairings w restrictWitnessToImage ha0 J hc ho γ hX).1
            neg_le := fun γ X hX B hB => by
              rw [hfm]
              exact (ProjectivePairAssembly.projective_component_pairings w restrictWitnessToImage ha0 J hc ho γ hX).2 B
                (hB.trans (pow_le_pow_left₀ hTargetNonzero hT 2))
            gram := fun γ X hX => by
              rw [hfg]
              exact (ProjectivePairAssembly.projective_component_norm_bounds w restrictWitnessToImage ha0 J hc ho γ hX hSourceIndexRelation).1
            radial_norm_sq_eq_weighted_rank_sum := fun γ X hX => by
              rw [← hn, ← hY]
              exact (ProjectivePairAssembly.projective_component_norm_bounds w restrictWitnessToImage ha0 J hc ho γ hX hSourceIndexRelation).2 }, fun γ X => rfl,
    fun γ hγ => ?_⟩
  · intro g E hE
    unfold ShuktaAnalyticData.projectiveComponentBoxSum
    rw [smul_finset_box_fold]
    congr 1
    funext τ'
    split_ifs with h
    · exact (J ⟨(γ, τ'), h⟩).eqv g E hE
    · exact digit_smul_zero g
  · unfold projectiveComponentBoxSum
    refine (fixed_over_variable_is_closed_cone X).1.finsetBoxFold fun τ _ => ?_
    split
    next h => exact (J ⟨(γ, τ), h⟩).fix X hX
    next => exact ShiftedLatticeFiltration.zero_fixed_by_stabilizer _
  · funext X
    simp only [projectiveComponentBoxSum, hγ, dite_eq_right, not_false_eq_true, Pi.zero_apply]
    exact ShuktaAnalysis.finset_box_sum_const_zero _

open Classical in
/-- Extends the profile family along the component map at one automorphism and assigns zero at all other automorphisms. -/
def extendSingleAutomorphismProfiles {κ ν : Type} (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (componentProfiles : κ → ℕ → ℝ → ℝ≥0) :
    ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => if i.2 = σ then Function.extend pos componentProfiles 0 i.1 else 0

variable {w} in
def ApproximateProjectivePairFamily.IsDiscriminantCoprimePrime {projectiveScale : DigitApproximationScales} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ] {componentProfiles : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.ApproximateProjectivePairFamily projectiveScale σ κ componentProfiles β c) (sc : DigitApproximationScales) (o : ℝ) : Prop :=
  ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)] (pos : κ → ν),
    Function.Injective pos → ∀ hN : U.IsNonnegSquareIntegrable fun α => coordinateModuli (pos α),
    ∃ Λ : w.GradedSubspaceFamily sc ν coordinateModuli (extendSingleAutomorphismProfiles pos σ componentProfiles) o,
      (∀ X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ), IsLocallyUniform (fun t α => X (pos α) t) →
        Λ.toRealCoordinates X = U.projectiveFamilyBoxSum (fun α => coordinateModuli (pos α)) hN fun α => X (pos α)) ∧
      ∀ γ, γ ∉ Set.range pos → Λ.part γ = 0

theorem ApproximateProjectivePairFamily.admissible_of_realization {sc projectiveScale : DigitApproximationScales} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
    {componentProfiles : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ} (U : w.ApproximateProjectivePairFamily projectiveScale σ κ componentProfiles β c) (hω : w.HasFiniteSupportBound sc.ω) (hc : w.fieldConstant ≤ projectiveScale.T)
    (hSamePrimeWeights : projectiveScale.ω = sc.ω) (hn : projectiveScale.n = sc.n) (hτ : projectiveScale.τ = sc.τ) (hY : projectiveScale.Y = sc.Y) (hT : sc.T ≤ projectiveScale.T)
    (hs : ∀ α, IsBoundedDecreasingDigitProfile sc.n (componentProfiles α)) (hε : Fintype.card κ * projectiveScale.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * Fintype.card κ * projectiveScale.e ≤ sc.e) (hRepresentationEq : Real.log (projectiveScale.G / projectiveScale.e) ≤ sc.T)
    (hFactorLeScale : (Fintype.card κ : ℝ) ≤ Real.exp sc.T)
    (hG : (50 * w.fieldConstant * (Fintype.card κ : ℝ) ^ 2 * sc.T) ^ 2 * projectiveScale.G ≤ sc.G) {o : ℝ} (hSourceIndexRelation : o ≤ 1)
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * projectiveScale.e * projectiveScale.T ^ 2 ≤ o) :
    U.IsDiscriminantCoprimePrime sc o := by
  intro ν _ _ coordinateModuli _ pos hpos hN
  classical
  let ι : κ ↪ ν × (L ≃ₐ[ℚ] L) := ⟨fun α => (pos α, σ), fun _ _ h => hpos (congrArg Prod.fst h)⟩
  let s := Finset.univ.map ι
  let a := extendSingleAutomorphismProfiles pos σ componentProfiles
  have mem (γ τ) : (γ, τ) ∈ s ↔ γ ∈ Set.range pos ∧ τ = σ := by
    simp only [s, Finset.mem_map, Finset.mem_univ, true_and]
    change (∃ α, (pos α, σ) = (γ, τ)) ↔ _
    simp [Set.mem_range, eq_comm (a := σ)]
  have h0 : ∀ i ∉ s, a i = 0 := by
    rintro ⟨γ, τ⟩ hi
    rw [mem] at hi
    simp only [a, extendSingleAutomorphismProfiles]
    split
    · rw [Function.extend_apply' _ _ _ (fun h => hi ⟨h, by assumption⟩)]
      rfl
    · rfl
  let p (α : κ) := U.projectivePairAtModulus α (coordinateModuli (pos α)) (hN α).2.1 (hN α).2.2
  have ha (α) : a (pos α, σ) = componentProfiles α := by
    unfold a extendSingleAutomorphismProfiles
    rw [ite_eq_left rfl, hpos.extend_apply]
  -- Transport the profile once at each source index, retaining the equality on Y.
  have lift (α) : ∃ J : w.HasApproximateProjectivePair projectiveScale σ (coordinateModuli (pos α)) (a (pos α, σ)), J.Y = (p α).Y := by
    rw [ha]
    exact ⟨p α, rfl⟩
  choose q hq using lift
  let P (i : s) := w.HasApproximateProjectivePair projectiveScale i.val.2 (coordinateModuli i.val.1) (a i.val)
  -- The equivalence with the image reindexes the entire dependent family.
  obtain ⟨J, hJ⟩ := (Equiv.piCongrLeft P (Finset.equivMap ι Finset.univ)).symm.surjective (fun i => q i.val)
  have hs' (i) : IsBoundedDecreasingDigitProfile sc.n (a i) := by
    by_cases hi : i ∈ s
    · obtain ⟨α, _, rfl⟩ := Finset.mem_map.mp hi
      exact (ha α).symm ▸ hs α
    · rw [h0 _ hi]
      exact ShuktaAnalysis.bounded_decreasing_digit_profile_zero _
  rw [← show s.card = Fintype.card κ by simp [s]] at hε he hFactorLeScale hG
  obtain ⟨Λ, hpart, hz⟩ := GradedSubspaceFamily.exists_realization_of_projective_pairs w s h0 J
    hω hc hSamePrimeWeights hn hτ hY hT hs' hε he hRepresentationEq
    hFactorLeScale hG hSourceIndexRelation ho
  have off (γ) (h : γ ∉ Set.range pos) := hz γ fun τ hm => h ((mem γ τ).mp hm).1
  refine ⟨Λ, fun X hX => ?_, off⟩
  let f (γ) := Λ.part γ (X γ)
  have onRange (α) : f (pos α) = (p α).Y (X (pos α)) := by
    unfold f
    rw [hpart, projectiveComponentBoxSum, ShuktaAnalysis.finset_box_eq_single_of_zero _ _ (Finset.mem_univ σ)]
    · have hm := (mem (pos α) σ).mpr ⟨⟨α, rfl⟩, rfl⟩
      have hj : J ⟨(pos α, σ), hm⟩ = q α := congrFun hJ ⟨α, Finset.mem_univ _⟩
      rw [dite_eq_left hm, hj, hq]
    · exact fun τ _ h => dite_eq_right fun hm => h ((mem _ _).mp hm).2
  have : w.W.IsDense := Ext.extended_filtered_system_is_dense w.toNumberFieldLocalShuktaData.toExt
  obtain ⟨hu, hi⟩ := (locally_uniform_pi_iff (E := fun α => X (pos α))).mp hX
  obtain ⟨K, hK, hk, -⟩ := exists_flat_cone_of_indep_family hi (x := fun α => f (pos α)) fun α =>
    ⟨Λ.replication_bound _ _ (hu α), Λ.fix _ _ (hu α)⟩
  have zero (γ) (h : γ ∉ Set.range pos) : f γ = 0 := by simp [f, off γ h]
  have hf (γ) : f γ ∈ K := by
    by_cases h : γ ∈ Set.range pos
    · obtain ⟨α, rfl⟩ := h
      exact hk α
    · rw [zero γ h]
      exact hK.zero
  refine (hK.finset_box_fold_eq_of_embedding ⟨pos, hpos⟩ hf zero).trans ?_
  exact congrArg (finsetBoxFold Finset.univ) (funext onRange)

end ShuktaAnalyticData
end

namespace FrobeniusPairingEstimates

open ShuktaAnalysis

/-- Returns the underlying prime raised to the residue degree minus one, the power that inverts Frobenius on the residue field. -/
def inverseFrobeniusExponent (p : LiftedFiltration L) : ℝ := (liftedRationalPrime p : ℝ) ^ (liftedResidueDegree p - 1)

/-- Collects the local Frobenius action, scale bounds, residue-window projective pairs, and rounding parameter for one lifted prime. -/
structure FrobeniusPrimeContext (w : ShuktaAnalyticData L) (c₂ cF : ℕ) (sc : DigitApproximationScales) (g : IsScaledIntegral) (comparisonBase : ℝ) (σ : L ≃ₐ[ℚ] L) (p : LiftedFiltration L)
    (κ : Type) [Fintype κ] [DecidableEq κ] where
  scale_capacity_bound : w.HasAccurateFieldWindow c₂ sc g
  inner_exponent_le_frobenius : c₂ ≤ cF
  T_eq : sc.T = comparisonBase ^ 30
  outer_scale_ge_hundred : 100 ≤ comparisonBase
  eta : comparisonBase⁻¹ ≤ g.η
  field_constant_le_scale : w.fieldConstant ^ 10 ≤ comparisonBase
  frob : ∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ liftedRationalPrime p
  prime_gt_field_complexity : w.fieldConstant < (liftedRationalPrime p : ℝ)
  prime_pow_basis_card_le_scale : (liftedRationalPrime p : ℝ) ^ Fintype.card w.D ≤ comparisonBase
  card : (Fintype.card κ : ℝ) ≤ comparisonBase
  digit_depth_mul_log_le_scale : sc.n * Real.log sc.Y ≤ comparisonBase
  iA : κ → ℕ
  residue_window_end_le_grid : ∀ α, residueWindowEnd g (iA α) (inverseFrobeniusExponent p) ≤ g.K
  anchor_level_le_scaled_beta : ∀ α, g.β * Real.exp (iA α * g.η) ≤ g.β * comparisonBase
  projectiveScale : DigitApproximationScales
  projective_scale_parameters_eq : projectiveScale.ω = sc.ω ∧ projectiveScale.n = sc.n ∧ projectiveScale.Y = sc.Y ∧ projectiveScale.T = sc.T ∧ projectiveScale.τ = sc.τ
  U : w.ApproximateProjectivePairFamily projectiveScale σ κ (fun α => residueWindowProfile g (iA α) (inverseFrobeniusExponent p)) g.β cF
  good : U.IsDiscriminantCoprimePrime sc (sc.T ^ 5)⁻¹
  Γ : ℕ
  rounding_parameter_is_prime_pow : ∃ k : ℕ, Γ = liftedRationalPrime p ^ k
  cube_scale_le_rounding_parameter : (g.β * comparisonBase) ^ 3 ≤ (Γ : ℝ)
  rounding_parameter_le_fourth_pow : (Γ : ℝ) ≤ (g.β * comparisonBase) ^ 4

variable {w} {c₂ cF : ℕ} {sc : DigitApproximationScales} {g : IsScaledIntegral} {comparisonBase : ℝ} {σ : L ≃ₐ[ℚ] L} {p : LiftedFiltration L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

/-- Requires a nonzero modulus divisible by the squared rounding prime power and satisfying the stronger lower size bound and the logarithmic upper bound. -/
def FrobeniusPrimeContext.IsStrongFrobeniusModulus (K : FrobeniusPrimeContext w c₂ cF sc g comparisonBase σ p κ) (N : ℕ) : Prop :=
  N ≠ 0 ∧ K.Γ ^ 2 ∣ N ∧ K.projectiveScale.Y ^ K.projectiveScale.n * (g.β * K.projectiveScale.T) ^ (cF : ℝ) * (K.Γ : ℝ) ^ 4 ≤ N ∧
    (Fintype.card w.D : ℝ) * Real.log N ≤ comparisonBase

/-- Requires a nonzero modulus above the projective lower bound and with logarithmic size within the outer scale. -/
def FrobeniusPrimeContext.IsFrobeniusModulus (K : FrobeniusPrimeContext w c₂ cF sc g comparisonBase σ p κ) (N : ℕ) : Prop :=
  N ≠ 0 ∧ K.projectiveScale.Y ^ K.projectiveScale.n * (g.β * K.projectiveScale.T) ^ (cF : ℝ) ≤ N ∧ (Fintype.card w.D : ℝ) * Real.log N ≤ comparisonBase

theorem FrobeniusPrimeContext.modulus_admissible_of_strong (K : FrobeniusPrimeContext w c₂ cF sc g comparisonBase σ p κ) {N : ℕ} (h : K.IsStrongFrobeniusModulus N) : K.IsFrobeniusModulus N := by
  obtain ⟨hScalarNeZero, hdvd, hUniformPointwiseBound, log_node_abs_le_sq⟩ := h
  refine ⟨hScalarNeZero, ?_, log_node_abs_le_sq⟩
  have hg : (1 : ℝ) ≤ K.Γ := by
    exact_mod_cast Nat.pos_of_dvd_of_pos ((dvd_pow_self K.Γ (by decide : 2 ≠ 0)).trans hdvd) (Nat.pos_of_ne_zero hScalarNeZero)
  have := K.projectiveScale.seven_le_upperY
  have := K.projectiveScale.hundred_le_scale
  have := g.base_scale_pos
  exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hg)).trans hUniformPointwiseBound

theorem FrobeniusPrimeContext.projective_family_moduli_of_admissible (K : FrobeniusPrimeContext w c₂ cF sc g comparisonBase σ p κ) {N : κ → ℕ} (h : ∀ α, K.IsFrobeniusModulus (N α)) :
    K.U.IsNonnegSquareIntegrable N := by
  intro α
  obtain ⟨hScalarNeZero, hUniformPointwiseBound, log_node_abs_le_sq⟩ := h α
  refine ⟨hScalarNeZero, hUniformPointwiseBound, ?_⟩
  have h1 : (1 : ℝ) ≤ comparisonBase := by linarith [K.outer_scale_ge_hundred]
  have hAbsorbIntoPowThirty : comparisonBase ≤ comparisonBase ^ 30 := le_self_pow₀ h1 (by norm_num)
  rw [K.projective_scale_parameters_eq.2.2.2.1, K.T_eq]
  linarith

/-- Requires bounded decreasing grid profiles with values at most one and admissible moduli for every component. -/
def FrobeniusPrimeContext.AreFrobeniusProfilesAdmissible (K : FrobeniusPrimeContext w c₂ cF sc g comparisonBase σ p κ) {ν : Type} (coordinateModuli : ν → ℕ)
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ i, IsBoundedDecreasingDigitProfile sc.n (a i) ∧ g.IsLogGridStepProfile (a i) ∧ ∀ m μ, a i m μ ≤ 1) ∧ ∀ γ, K.IsFrobeniusModulus (coordinateModuli γ)

/-- Bundles the inner scale, joint lift realization, and compatible prime contexts for a family of Frobenius pairing estimates. -/
structure FrobeniusPairingData (w : ShuktaAnalyticData L) (c c₂ cF : ℕ) (sc : DigitApproximationScales) (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) (q : κ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' => (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate))
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α))
    (V : ∀ α, DigitSampleSpace → Θ α) (Ps : Finset (LiftedFiltration L)) where
  sc₂ : DigitApproximationScales
  inner : IsFrobeniusInnerScale w sc sc₂ g c₂ cF
  lv : FrobeniusLiftRealization w c sc sc₂ g σ iA tileEnd S q J X V Ps
  ctx : ∀ p ∈ Ps, FrobeniusPrimeContext w c₂ cF sc₂ (extendScaleGrid g sc.T) sc.T σ p κ
  context_anchor_indices_eq : ∀ p (hp : p ∈ Ps), (ctx p hp).iA = iA
  context_rounding_parameter_eq : ∀ p (hp : p ∈ Ps), (ctx p hp).Γ = ceilingPrimePower (liftedRationalPrime p) (frobeniusRoundingThreshold g sc.T)
  stage_profiles_admissible : ∀ p (hp : p ∈ Ps), (ctx p hp).AreFrobeniusProfilesAdmissible (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q) (frobeniusStageProfile g σ sc.n iA tileEnd S)

/-- Sufficient outer capacity and a grid spacing lower bound give parameters satisfying the Frobenius inner scale conditions. -/
theorem exists_frobenius_inner_scale (c₂ cF : ℕ) (hc₂ : 1 ≤ c₂) : ∃ c₀ : ℕ, ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral),
    w.HasAccurateFieldWindow c₀ sc g → sc.T⁻¹ ≤ g.η → ∃ sc₂ : DigitApproximationScales, IsFrobeniusInnerScale w sc sc₂ g c₂ cF := by
  obtain ⟨c, hc⟩ := exists_power_rescaled_capacity L (4 * c₂ + 54 + cF) 30 (by omega) (by norm_num)
  refine ⟨c, fun w sc g hR hη => ?_⟩
  obtain ⟨sc', hω, hn, hlo, hY, hT, hτ, hInvBetaLeTolerance, hScaledErrorOrPowerBound, he, -, hG, hFG, hR'⟩ := hc w sc g hR
  have hOneLeEnlargedScale : (1 : ℝ) ≤ sc'.T := by linarith [sc'.hundred_le_scale]
  have hRescaledScalePos : 0 < sc'.T := by linarith
  have hinv {a b : ℕ} (h : a ≤ b) : (sc'.T ^ b)⁻¹ ≤ (sc'.T ^ a)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeEnlargedScale h)
  have hInitialCapacityNonneg : 0 ≤ sc'.G := by linarith [sc'.scale_le_size_bound]
  have hBetaGeInnerScalePower : sc'.T ^ (4 * c₂ + 54 + cF) ≤ g.β := hR'.2.1.2.2.1
  obtain ⟨⟨-, -, h3, h4, h5, hTerminalRelation, h7, hPositiveMargin⟩, hTripleDivisorWindow, data_const_le_T⟩ :=
    ShuktaAnalyticData.HasScaledFieldWindow.prime_window_of_exponent_le w hR'.2 hOneLeEnlargedScale (show c₂ ≤ 4 * c₂ + 54 + cF by omega)
  obtain ⟨-, ⟨hK, hGridSpacingBound, -⟩⟩ := hR.1
  let sc₂ : DigitApproximationScales :=
    { sc' with
      e := (sc'.T ^ c₂)⁻¹
      entropy_drop_pos := by positivity
      error_le_scale_bound := by simpa [one_div] using hinv hc₂
      mismatch_le_error_ratio_pow := by
        rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
        exact hScaledErrorOrPowerBound.trans (hinv (by omega))
      weight_normalizer_ge_error_ratio := by
        refine le_trans ?_ sc'.weight_normalizer_ge_error_ratio
        refine pow_le_pow_left₀ (div_nonneg hInitialCapacityNonneg (by positivity)) ?_ 20
        exact div_le_div_of_nonneg_left hInitialCapacityNonneg sc'.entropy_drop_pos (he ▸ hinv (by omega)) }
  have hT0 := sc.hundred_le_scale
  have ht : 0 < sc.T := by linarith
  have h1 : 1 ≤ sc.T := by linarith
  have hp := g.log_step_pos
  have hm := Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg h1) hp.le)
  have hk : ((extendScaleGrid g sc.T).K : ℝ) = g.K + (⌈Real.log sc.T / g.η⌉₊ : ℝ) := by simp [extendScaleGrid]
  have ht3 : sc.T ^ 3 ≤ sc.T ^ 30 := pow_le_pow_right₀ h1 (by norm_num)
  have hChosenAdmissibilityBound : ((extendScaleGrid g sc.T).K : ℝ) ≤ sc'.T := by
    rw [hk, hT]
    have hdiv : Real.log sc.T / g.η ≤ sc.T * sc.T := by
      rw [div_eq_mul_inv]
      exact mul_le_mul (Real.log_le_self ht.le) ((inv_le_comm₀ ht hp).mp hη) (by positivity) ht.le
    nlinarith
  have hExtendedGridExpLeInnerScale : Real.exp ((extendScaleGrid g sc.T).K * (extendScaleGrid g sc.T).η) ≤ sc'.T := by
    rw [hk, show (extendScaleGrid g sc.T).η = g.η from rfl, hT, add_mul, Real.exp_add]
    have h := mul_le_mul_of_nonneg_right hm.le hp.le
    rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul] at h
    have he := Real.exp_le_exp.mpr h
    rw [Real.exp_add, Real.exp_log ht] at he
    have he1 : Real.exp g.η ≤ 3 := (Real.exp_le_exp.mpr (show g.η ≤ 1 by
      linarith [g.log_step_le_one_fiftieth])).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    refine (mul_le_mul hGridSpacingBound (he.trans (mul_le_mul_of_nonneg_left he1 ht.le)) (by positivity) ht.le).trans ?_
    nlinarith
  have hExtendedGridScaleCapacity : HasScaledPrimeWindow c₂ sc₂ (extendScaleGrid g sc.T) sc₂.T := ⟨hChosenAdmissibilityBound, hExtendedGridExpLeInnerScale, h3, h4, h5, hTerminalRelation, h7, hPositiveMargin⟩
  have hGnonneg : 0 ≤ sc.G := by linarith [sc.scale_le_size_bound]
  have hOneLeScale : 1 ≤ g.β := (one_le_pow₀ hOneLeEnlargedScale).trans hBetaGeInnerScalePower
  have hBetaMulScaleGeOne : 1 ≤ g.β * sc'.T := by bound
  refine ⟨sc₂, ⟨hω, hn, hlo, hY, hT⟩, rfl, ⟨hτ, hInvBetaLeTolerance, hScaledErrorOrPowerBound.trans (hinv (by omega))⟩,
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hOneLeEnlargedScale (by omega)) hGnonneg).trans hG,
    (pow_le_pow_right₀ hBetaMulScaleGeOne (by omega)).trans hFG, ?_⟩
  exact ⟨⟨⟨le_rfl, hInvBetaLeTolerance⟩, hExtendedGridScaleCapacity⟩, hExtendedGridScaleCapacity, hTripleDivisorWindow, data_const_le_T⟩

theorem profile_on_extended_grid {g : IsScaledIntegral} {T : ℝ} {a : ℕ → ℝ → ℝ≥0} (h : g.IsLogGridStepProfile a) : (extendScaleGrid g T).IsLogGridStepProfile a := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => h2 m μ fun i hi => hμ i (lt_of_lt_of_le hi (Nat.le_add_right _ _))⟩
  by_cases hIndexLtGridTop : i < g.K
  · exact h1 m i hIndexLtGridTop μ hμ μ' hμ'
  · have z (ν) (hν : ν ∈ g.encodedInput i) : a m ν = 0 :=
      h2 m ν fun j hj => Set.disjoint_left.mp (g.gridInterval_disjoint (show i ≠ j by omega)) hν
    rw [z μ hμ, z μ' hμ']

set_option maxHeartbeats 800000 in
/-- The field hypothesis and inner scale bounds yield approximate projective pairs with uniform rational approximations at an intermediate scale. -/
theorem exists_projective_lifts_at_inner_scale (hH : HasStepDigitPatternLifts L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) :
    ∃ cH : ℕ, c₂ ≤ cH ∧ ∀ cF : ℕ, cH + 10 ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
      ∀ (w : ShuktaAnalyticData L) (sc sc₂ : DigitApproximationScales) (g : IsScaledIntegral), w.HasAccurateFieldWindow c sc g → sc.T⁻¹ ≤ g.η →
        IsFrobeniusInnerScale w sc sc₂ g c₂ cF →
        ∃ sc₁ : DigitApproximationScales, (sc₁.ω = sc.ω ∧ sc₁.n = sc.n ∧ sc₁.lo = sc.lo ∧ sc₁.Y = sc.Y) ∧ sc₁.T = sc₂.T ∧
          sc₁.τ = sc₂.τ ∧ sc₁.e = (sc₂.T ^ (c₂ + 10))⁻¹ ∧ sc.e ≤ sc₁.e ∧ sc.G ≤ sc₁.G ∧
          sc₂.T ^ 3 * sc₁.G ≤ sc₂.G ∧ Real.log (sc₁.G / sc₁.e) ≤ sc₂.T ∧
          ∀ (indexedStep : L ≃ₐ[ℚ] L) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], IsBoundedDecreasingDigitProfile sc.n a →
            (extendScaleGrid g sc.T).IsLogGridStepProfile a → (∀ m μ, a m μ ≤ 1) → sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ q →
            (Fintype.card w.D : ℝ) * Real.log q ≤ sc₂.T →
            ∃ J : w.HasApproximateProjectivePair sc₁ indexedStep q a, ∀ X, IsLocallyUniform X → w.HasNearbyRationalFiltration (J.Y X) (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e := by
  obtain ⟨c, hc⟩ := hH (c₂ + 10)
  refine ⟨c + c₂, by omega, fun cF hcF => ⟨600 * (c + 2 * c₂ + 10) + 700, fun c' hc' w sc innerScale g hR hη hI => ?_⟩⟩
  obtain ⟨⟨-, -, hlo, -, hInnerT⟩, -, ⟨-, hInnerToleranceGeInvBeta, hInnerToleranceInvPowerBound⟩, hInnerCapacityGeScaledOuter, hCellWeightedProfileBound, hRescaledBudget⟩ := hI
  obtain ⟨⟨⟨heR, -⟩, -, -, hScalePowLeBeta, hScalePowLeLo, hScalePowLeLambda, hCapacityDigitRangeBound, hShortPrimeSupport, hScaleCapacityFinalBound⟩, -, hCompatibleBasePrimeWeights, data_const_le_T⟩ := hR
  obtain ⟨⟨-, hK2, hGridExpCapacityBound, -, hEndpointUpperComparison, -⟩, -⟩ := hRescaledBudget
  have hHundredLeTime := sc.hundred_le_scale
  have hT1 : (1 : ℝ) ≤ sc.T := by linarith
  have hTpos : (0 : ℝ) < sc.T := by linarith
  have hOuterScaleLeInnerScale : sc.T ≤ innerScale.T := by rw [hInnerT]; exact le_self_pow₀ hT1 (by norm_num)
  have hInnerScaleGeHundred := innerScale.hundred_le_scale
  have hInnerScaleGeOne : (1 : ℝ) ≤ innerScale.T := by linarith
  have hInnerScalePos : (0 : ℝ) < innerScale.T := by linarith
  have hInnerPowerEqOuterPower : ∀ k : ℕ, innerScale.T ^ k = sc.T ^ (30 * k) := fun k => by rw [hInnerT, ← pow_mul]
  have hOneLeScale : (1 : ℝ) ≤ g.β := (one_le_pow₀ hT1).trans hScalePowLeBeta
  have hBetaPos := g.base_scale_pos
  have hOneLeBetaMulScaleT : (1 : ℝ) ≤ g.β * sc.T := by bound
  have hInnerBetaScaleGeOne : (1 : ℝ) ≤ g.β * innerScale.T := by bound
  have hInnerBetaScaleGtOne : 1 < g.β * innerScale.T :=
    lt_of_lt_of_le (by linarith : 1 < innerScale.T) (le_mul_of_one_le_left hInnerScalePos.le hOneLeScale)
  have hInnerBetaPowersLeOuterPowers : ∀ k : ℕ, (g.β * innerScale.T) ^ k ≤ (g.β * sc.T) ^ (30 * k) := fun k => by
    rw [pow_mul, hInnerT]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hOneLeScale (by norm_num)) (by positivity)
  have hG0 : 0 ≤ sc.G := by linarith [sc.scale_le_size_bound]
  have he1 : sc.e ≤ (innerScale.T ^ (c₂ + 10))⁻¹ :=
    heR.trans (inv_anti₀ (by positivity) (by rw [hInnerPowerEqOuterPower]; exact pow_le_pow_right₀ hT1 (by omega)))
  have hInnerScaleLeProjectiveCapacity : innerScale.T ≤ max sc.G (g.β * innerScale.T ^ (c + c₂)) :=
    le_max_of_le_right ((le_self_pow₀ hInnerScaleGeOne (by omega)).trans (le_mul_of_one_le_left (by positivity) hOneLeScale))
  have hProjectiveErrorLeInvScale : (innerScale.T ^ (c₂ + 10))⁻¹ ≤ 1 / innerScale.T := by
    rw [one_div]; exact inv_anti₀ hInnerScalePos (le_self_pow₀ hInnerScaleGeOne (by omega))
  have hτ_le : innerScale.τ ≤ ((innerScale.T ^ (c₂ + 10))⁻¹ / innerScale.T) ^ 4 := by
    rw [show ((innerScale.T ^ (c₂ + 10))⁻¹ / innerScale.T) ^ 4 = (innerScale.T ^ (4 * c₂ + 44))⁻¹ by field_simp; ring]
    exact hInnerToleranceInvPowerBound
  have hProjectivePrimeScaleDominates : (max sc.G (g.β * innerScale.T ^ (c + c₂)) / (innerScale.T ^ (c₂ + 10))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rcases le_total sc.G (g.β * innerScale.T ^ (c + c₂)) with h | h
    · rw [max_eq_right h, div_inv_eq_mul, mul_assoc, ← pow_add]
      have hb : g.β * innerScale.T ^ (c + c₂ + (c₂ + 10)) ≤ (g.β * innerScale.T) ^ (c + c₂ + (c₂ + 10)) := by
        rw [mul_pow]
        gcongr
        exact le_self_pow₀ hOneLeScale (by omega)
      refine (pow_le_pow_left₀ (by positivity) (hb.trans (hInnerBetaPowersLeOuterPowers _)) 20).trans ?_
      rw [← pow_mul]
      apply le_trans _ hScalePowLeLambda
      apply pow_le_pow_right₀ hOneLeBetaMulScaleT
      linarith only [hc']
    · rw [max_eq_left h]
      exact (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hG0 sc.entropy_drop_pos he1) 20).trans
        sc.weight_normalizer_ge_error_ratio
  let liftScale : DigitApproximationScales := { sc with
    T := innerScale.T, e := (innerScale.T ^ (c₂ + 10))⁻¹, τ := innerScale.τ, G := max sc.G (g.β * innerScale.T ^ (c + c₂))
    depth_mul_log_endpoint_le := sc.depth_mul_log_endpoint_le.trans hOuterScaleLeInnerScale
    hundred_le_scale := hInnerScaleGeHundred, scale_le_size_bound := hInnerScaleLeProjectiveCapacity
    entropy_drop_pos := by positivity
    error_le_scale_bound := hProjectiveErrorLeInvScale, mismatch_tolerance_pos := innerScale.mismatch_tolerance_pos
    mismatch_le_error_ratio_pow := hτ_le, weight_normalizer_ge_error_ratio := hProjectivePrimeScaleDominates }
  refine ⟨liftScale, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, he1, le_max_left _ _, ?_, liftScale.log_G_div_e_le_scaleT, ?_⟩
  · dsimp only [liftScale]
    rw [mul_max_of_nonneg _ _ (by positivity)]
    refine max_le ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hInnerScaleGeOne (by norm_num : 3 ≤ 10))
      hG0).trans hInnerCapacityGeScaledOuter) (le_trans ?_ hCellWeightedProfileBound)
    rw [mul_pow, mul_left_comm, ← pow_add]
    exact mul_le_mul (le_self_pow₀ hOneLeScale (by omega)) (pow_le_pow_right₀ hInnerScaleGeOne (by omega))
      (by positivity) (by positivity)
  intro indexedStep a q _ ha hGrid hle hModulus hq
  have hd1 : (1 : ℝ) ≤ Fintype.card w.D := Nat.one_le_cast.mpr w.one_le_card_basis_index
  have hdc := w.card_basis_index_le_field_constant
  have hc1 : 1 ≤ w.fieldConstant := hd1.trans hdc
  have hCoordinateSupportBound : (Fintype.card w.D : ℝ) ≤ innerScale.T :=
    hdc.trans ((le_self_pow₀ hc1 (by norm_num)).trans (data_const_le_T.trans hOuterScaleLeInnerScale))
  have hq' : (q : ℝ) ≤ Real.exp liftScale.T :=
    (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (NeZero.pos q))).mp
      ((le_mul_of_one_le_left (Real.log_nonneg (by exact_mod_cast NeZero.pos q)) hd1).trans hq)
  have hYStrict : 0 ≤ sc.Y := by linarith [sc.seven_le_upperY]
  have hModifiedModulusLower : sc.Y ^ sc.n * (g.β * innerScale.T) ^ c ≤ q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hInnerBetaScaleGeOne (Nat.le_add_right c c₂)) (by positivity)).trans hModulus
  have hInnerScalePowLeOuterThreshold : innerScale.T ^ c ≤ sc.T ^ c' := by rw [hInnerPowerEqOuterPower]; exact pow_le_pow_right₀ hT1 (by omega)
  have hζ : (sc.T ^ c')⁻¹ ≤ (innerScale.T ^ c)⁻¹ := inv_anti₀ (by positivity) hInnerScalePowLeOuterThreshold
  have hp := (hInnerBetaPowersLeOuterPowers c).trans (pow_le_pow_right₀ hOneLeBetaMulScaleT (by omega : 30 * c ≤ c'))
  have hW : w.HasScaledFieldWindow c liftScale (extendScaleGrid g sc.T) liftScale.T := by
    refine ⟨⟨hK2, hGridExpCapacityBound, hInnerScalePowLeOuterThreshold.trans hScalePowLeBeta, hp.trans hScalePowLeLo,
      hp.trans hScalePowLeLambda, hCapacityDigitRangeBound, ?_, hScaleCapacityFinalBound⟩,
      ShuktaAnalyticData.HasTripleDivisorWindow.mono w hζ hCompatibleBasePrimeWeights, data_const_le_T.trans hOuterScaleLeInnerScale⟩
    intro P hP
    obtain ⟨h1, h2⟩ := hShortPrimeSupport P hP
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩
  obtain ⟨ζ⟩ := hc w indexedStep liftScale (extendScaleGrid g sc.T) hW a q ha hGrid hle hModifiedModulusLower hq'
  have hτ : liftScale.τ ≤ (innerScale.T ^ (4 * (c₂ + 10) + 4))⁻¹ := by
    rw [show 4 * (c₂ + 10) + 4 = 4 * c₂ + 44 by ring]
    exact hInnerToleranceInvPowerBound
  have hr := pow_le_pow_right₀ hInnerScaleGeOne (Nat.le_add_right c c₂)
  have hb := mul_le_mul_of_nonneg_left hr hBetaPos.le
  obtain ⟨J, hJ⟩ := ShuktaAnalyticData.DigitPatternLiftFamily.mono w ζ (R' := liftScale.G) (B' := liftScale.G)
    (e' := liftScale.e) (τ' := liftScale.τ) (ε' := liftScale.e)
    (le_max_of_le_right (hr.trans (le_mul_of_one_le_left (by positivity) hOneLeScale)))
    (le_max_of_le_right hb) le_rfl hτ le_rfl
  refine ⟨{ toDigitPatternLiftFamily := J
            prime_support_in_coordinates := ShuktaAnalyticData.HasTripleDivisorWindow.prime_support_in_coordinates w hCompatibleBasePrimeWeights
            prefixAggregate := ha, le_one := hle, supp := ?_, «hat» := ?_, log_modulus_le_budget := hq }, fun X hX => ?_⟩
  · apply ShuktaAnalysis.TwoStageScaleEstimates.support_mem_Ioo_of_stepProfile hGrid hOneLeScale hGridExpCapacityBound
    exact (lt_self_pow₀ hInnerBetaScaleGtOne (by omega : 1 < c₂)).trans_le (hlo ▸ hEndpointUpperComparison)
  · have hh : 10 ≤ g.β * innerScale.T := by
      linarith [le_mul_of_one_le_left hInnerScalePos.le hOneLeScale]
    have hm : 10 * Fintype.card w.D * g.β ≤ (g.β * innerScale.T) ^ (c + c₂) := by
      refine le_trans ?_ (pow_le_pow_right₀ hInnerBetaScaleGeOne (by omega : 2 ≤ c + c₂))
      rw [sq, mul_assoc (10 : ℝ), mul_comm _ g.β]
      gcongr
    refine le_trans ?_ (mul_le_mul hInnerToleranceGeInvBeta hModulus (by positivity) innerScale.mismatch_tolerance_pos.le)
    change 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ _
    rw [le_inv_mul_iff₀ hBetaPos, ← mul_assoc, mul_comm g.β, mul_comm (sc.Y ^ sc.n)]
    gcongr
  · change w.HasNearbyRationalFiltration (J.Y X) _ _ _
    rw [hJ]
    exact ShuktaAnalyticData.HasNearbyRationalFiltration.mono w (ζ.approx X hX) hr hb le_rfl

end FrobeniusPairingEstimates

namespace FrobeniusPairingEstimates.IsFiniteStepPresentation

open Classical in
/-- Sufficient capacity gives uniform modulus bounds for the original and rounded auxiliary stages. -/
theorem stage_moduli_bounds_of_capacity : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' => (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (V : ∀ α, DigitSampleSpace → Θ α) (Ps : Finset (LiftedFiltration L)) (s : κ → LiftedFiltration L → ℝ),
      IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s →
    ∀ γ : FrobeniusStageIndex κ Ps sc.n, frobeniusStageModulus (Ps := Ps) g sc.T sc.n q γ ≠ 0 := by
  refine ⟨16, ?_⟩
  intro c hc w sc g σ κ _ _ iA tileEnd S q _ J Θ _ _ _ X V Ps s hH γ
  rcases γ with α | ⟨⟨p, hp⟩, α, j⟩
  · exact NeZero.ne (q α)
  show roundedStageModulus (liftedRationalPrime p) (frobeniusRoundingThreshold g sc.T) sc.n (q α) (j.1 + 1) ≠ 0
  have hT := sc.hundred_le_scale
  have hScalePowLeBeta := hH.scale_capacity_bound.1.2.2.2.1
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith)).trans hScalePowLeBeta
  have hProfileLeT : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) hβ
  have hBetaMulScaleGeOne : 1 < g.β * sc.T := by linarith
  have hx : 1 < frobeniusRoundingThreshold g sc.T := one_lt_pow₀ hBetaMulScaleGeOne (by norm_num)
  have hP2 : 2 ≤ liftedRationalPrime p := p.1.P.2.two_le
  have hApproximationBound : (liftedRationalPrime p : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ liftedRationalPrime p := by exact_mod_cast (by omega : 1 ≤ liftedRationalPrime p)
    exact (le_self_pow₀ h1 (Nat.ne_of_gt w.one_le_card_basis_index)).trans (hH.natPrimeFactorSet p hp).2.2.1
  obtain ⟨hRoundingThresholdLePrimePower, hCeilingPowerLtPrimeMulThreshold, -⟩ := ceiling_prime_power_bounds hP2 hx
  have hu : (ceilingPrimePower (liftedRationalPrime p) (frobeniusRoundingThreshold g sc.T) : ℝ) ≤ (g.β * sc.T) ^ 4 := by
    rw [pow_succ']
    exact hCeilingPowerLtPrimeMulThreshold.le.trans
      (mul_le_mul_of_nonneg_right (hApproximationBound.trans hProfileLeT) (by linarith))
  refine (rounding_block_le_modulus_of_le hP2 hx sc.n (q α) (j.1 + 1) ?_).2.ne'
  have hj : j.1 ≤ 2 * sc.n := Nat.lt_succ_iff.mp j.2
  unfold roundingBlockSize
  rw [← pow_add, ← Nat.cast_le (α := ℝ), Nat.cast_pow]
  refine le_trans ?_ (hH.side α)
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith [sc.seven_le_upperY] : 1 ≤ sc.Y)))
  refine (pow_le_pow_left₀ (by positivity) hu _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ hBetaMulScaleGeOne.le (by nlinarith)

open Classical in
/-- The extended sample moduli satisfy the required size comparisons with the original moduli under the Frobenius rounding construction. -/
theorem extended_sample_modulus_bounds (w : ShuktaAnalyticData L) (g : IsScaledIntegral) (T : ℝ) (n : ℕ) {κ : Type} [Fintype κ] [DecidableEq κ]
    (Ps : Finset (LiftedFiltration L)) (q : κ → ℕ) [∀ α, NeZero (q α)]
    [∀ γ : FrobeniusStageIndex κ Ps n, NeZero (frobeniusStageModulus (Ps := Ps) g T n q γ)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, DecidableEq (Θ α)] (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (V : ∀ α, DigitSampleSpace → Θ α)
    (hXAlphaBound : IsLocallyUniform (fun o α => (X α o, V α o))) :
    ∃ (correctionSampleType : Type) (_ : Fintype correctionSampleType) (_ : DecidableEq correctionSampleType) (Z : DigitSampleSpace → correctionSampleType)
      (extendedSamples : ∀ γ : FrobeniusStageIndex κ Ps n, DigitSampleSpace → modularBasisCoordinates w.D (frobeniusStageModulus (Ps := Ps) g T n q γ)),
      IsLocallyUniform (fun o => ((fun α => (X α o, V α o)), Z o)) ∧ (∀ α, extendedSamples (Sum.inl α) = X α) ∧
      (∀ x, ∃ f : correctionSampleType → modularBasisCoordinates w.D (frobeniusStageModulus (Ps := Ps) g T n q (Sum.inr x)), ∀ o, extendedSamples (Sum.inr x) o = f (Z o)) ∧
      IsLocallyUniform (fun o => ((fun γ => extendedSamples γ o), (fun α => V α o))) := by
  let A (γ : FrobeniusStageIndex κ Ps n) := modularBasisCoordinates w.D (frobeniusStageModulus (Ps := Ps) g T n q γ)
  let C := ∀ x, A (Sum.inr x)
  have : Nonempty C := ⟨fun _ _ => 0⟩
  obtain ⟨Z, hZ, hind⟩ := exists_uniform_indep_of_local C hXAlphaBound.1
  have hu := locally_uniform_pair_iff.mpr ⟨hXAlphaBound, hZ, hind.symm⟩
  let e : ((∀ α, modularBasisCoordinates w.D (q α) × Θ α) × C) ≃ ((∀ γ, A γ) × (∀ α, Θ α)) :=
    { toFun := fun r => ((Equiv.sumPiEquivProdPi A).symm (fun α => (r.1 α).1, r.2), fun α => (r.1 α).2)
      invFun := fun r => (fun α => (r.1 (Sum.inl α), r.2 α), fun x => r.1 (Sum.inr x))
      left_inv := fun _ => rfl
      right_inv := fun r => Prod.ext ((Equiv.sumPiEquivProdPi A).symm_apply_apply r.1) rfl }
  exact ⟨C, inferInstance, inferInstance, Z, fun γ o => (Equiv.sumPiEquivProdPi A).symm (fun α => X α o, Z o) γ,
    hu, fun α => rfl, fun x => ⟨fun z => z x, fun _ => rfl⟩, DigitProbabilityLemmas.locally_uniform_comp_equiv hu e⟩

/-- The realization splits into original and auxiliary box sums, with an admissible auxiliary sum and squared norms given by sums of squared part norms. -/
theorem GradedSubspaceFamily.realization_split_norm_sq_eq {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {coordinateModuli : κ ⊕ ι → ℕ} [∀ γ, NeZero (coordinateModuli γ)] {a : (κ ⊕ ι) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ}
    (Λ : w.GradedSubspaceFamily sc (κ ⊕ ι) coordinateModuli a o) (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (hX : IsLocallyUniform (fun t γ => X γ t)) :
    Λ.toRealCoordinates X = finsetBoxFold Finset.univ (fun α => Λ.part (Sum.inl α) (X (Sum.inl α))) ⊞₂
        finsetBoxFold Finset.univ (fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ∧
      IsNonpositiveOnFixedPoints (finsetBoxFold Finset.univ fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ∧
      radialNorm (finsetBoxFold Finset.univ fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ^ 2 =
        ∑ i, radialNorm (Λ.part (Sum.inr i) (X (Sum.inr i))) ^ 2 ∧
      radialNorm (Λ.toRealCoordinates X) ^ 2 = ∑ γ, radialNorm (Λ.part γ (X γ)) ^ 2 := by
  classical
  have hU := locally_uniform_pi_iff.1 hX
  have hx (γ) := And.intro (Λ.replication_bound γ _ (hU.1 γ)) (Λ.fix γ _ (hU.1 γ))
  have : w.W.IsDense := Ext.extended_filtered_system_is_dense w.toExt
  obtain ⟨𝒦, hCone, hmem, hN⟩ := exists_flat_cone_of_indep_family hU.2 hx
  have hA : finsetBoxFold Finset.univ (fun α => Λ.part (Sum.inl α) (X (Sum.inl α))) ∈ 𝒦 :=
    hCone.finset_box_fold_mem_cone fun α _ => hmem _
  have hB : finsetBoxFold Finset.univ (fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ∈ 𝒦 :=
    hCone.finset_box_fold_mem_cone fun i _ => hmem _
  have hP : Λ.toRealCoordinates X ∈ 𝒦 := hCone.finset_box_fold_mem_cone fun γ _ => hmem γ
  refine ⟨?_, hN _ hB, ?_, (box_pair_exchange_identity (h := w.toNumberFieldLocalShuktaData) hU.2 hx hx).2.1⟩
  · refine hCone.ext hP (hCone.box _ hA _ hB) fun z hz => ?_
    rw [hCone.add _ hA _ hB z hz, ShuktaAnalyticData.GradedSubspaceFamily.toRealCoordinates, hCone.pairing_finset_box_fold hz fun γ _ => hmem γ, hCone.pairing_finset_box_fold hz fun α _ => hmem _,
      hCone.pairing_finset_box_fold hz fun i _ => hmem _, Fintype.sum_sum_type]
  · let A (γ : κ ⊕ ι) := modularBasisCoordinates w.D (coordinateModuli γ)
    have h := DigitProbabilityLemmas.locally_uniform_comp_equiv hX (Equiv.sumPiEquivProdPi A)
    have hb : IsLocallyUniform (fun t i => X (Sum.inr i) t) := (locally_uniform_pair_iff.mp h).2.1
    exact (box_pair_exchange_identity (h := w.toNumberFieldLocalShuktaData) (locally_uniform_pi_iff.mp hb).2
      (x := fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) (y := fun i => Λ.part (Sum.inr i) (X (Sum.inr i)))
      (fun i => hx _) (fun i => hx _)).2.1

/-- If the auxiliary samples factor through a common sample, their realized box sum is fixed by its partition. -/
theorem GradedSubspaceFamily.aux_realization_fixed_of_factors {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {coordinateModuli : κ ⊕ ι → ℕ} [∀ γ, NeZero (coordinateModuli γ)] {a : (κ ⊕ ι) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ}
    (Λ : w.GradedSubspaceFamily sc (κ ⊕ ι) coordinateModuli a o) (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (hX : IsLocallyUniform (fun t γ => X γ t))
    {correctionSampleType : Type} (Z : DigitSampleSpace → correctionSampleType) (integerNodeProjectiveConv : ∀ i, ∃ f : correctionSampleType → modularBasisCoordinates w.D (coordinateModuli (Sum.inr i)), ∀ t, X (Sum.inr i) t = f (Z t)) :
    IsFixedOverVariable Z (finsetBoxFold Finset.univ fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) := by
  classical
  have hU := locally_uniform_pi_iff.1 hX
  refine (fixed_over_variable_is_closed_cone Z).1.finsetBoxFold fun i _ => ?_
  obtain ⟨f, hf⟩ := integerNodeProjectiveConv i
  exact (Λ.fix _ _ (hU.1 _)).mono fun t t' h => by rw [hf t, hf t', h]

end FrobeniusPairingEstimates.IsFiniteStepPresentation

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
