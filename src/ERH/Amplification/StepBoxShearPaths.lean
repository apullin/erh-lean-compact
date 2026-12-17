module

public import ERH.Amplification.TwistedCarryPairingBounds
public import ERH.NumberFieldTransfer.RoundedFrobeniusModuli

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
    uniformEventProb (fun o ↦ w.liftBasisVariable 1 (w.translateBasisVariable 1 shearProfileData.X (fun o ↦ ((v : ℤ) : 𝓞 L) * w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j)) o)) o ≠
      w.liftBasisVariable 1 shearProfileData.X o + ((v : ℤ) : 𝓞 L) * w.liftBasisVariable 1 (shearProfileData.U (.inr shearProfileData.j)) o) ≤ (sc.T ^ 901)⁻¹ := open Nat Fintype in by
  have hT := sc.hundred_le_scale
  refine (ShearedNodeConstruction.prob_shearedX_lift_mismatch_le shearProfileData v (k := P) (by grind)).trans ?_
  have hD : (card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ card (Option (σ₀ ⊕ σ₁)) := mod_cast card_pos
    nlinarith [shearProfileData.card]
  rw [div_le_iff₀ (cast_pos.mpr (NeZero.pos N)), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  push_cast
  refine le_trans ?_ shearProfileData.base_modulus_N_bounds.1
  calc _ ≤ sc.T * (sc.T ^ 2 * coordinateModuli (.inr shearProfileData.j)) * sc.T ^ 901 := by
            gcongr
            nlinarith
       _ = coordinateModuli (.inr shearProfileData.j) * sc.T ^ 904 := by ring
       _ ≤ _ := by bound

end ShearCongruenceBounds

namespace DisjointBlockApproximation

theorem rational_filtration_estimate (h : Ext L) {y : h.W.M.F} (hy : h.IsFinitelyGeneratedFiltration y) : ∃ I : Finset RichIndex, IsFixedOffCoordinates I y := open Finset in by
  have := hy.1.fintype
  choose f hf using fun S : Set.range y.step ↦ exists_finite_support_of_generated (W := h.W) (S.2.choose_spec ▸ hy.2 _)
  refine ⟨univ.sup f, supported_filtration_of_steps fun t ↦ RankedSubspaceSystem.generated_mem_generated_closure ?_⟩
  exact OrthogonalizationSupports.generated_subspace_mono_generators
    (generating_steps_mono_support (le_sup (mem_univ ⟨_, t, rfl⟩))) (hf ⟨_, t, rfl⟩)

end DisjointBlockApproximation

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
    (hU : IsLocallyUniform fun ω i ↦ (replicateSamples i ω, replicateSideSamples i ω)) (ν : w.PrimeLocalPointFamily) (hν : ν.supp = Ps)
    (hNuNoFixedPoint : ∀ p ∈ Ps, ν.n p = (w.toPlaceEmbedding p).centeredFiltrationLift (finsetBoxFold Finset.univ fun i ↦ t p (commonRefinement (replicateSamples i) (replicateSideSamples i)))) :
    let ε'' : ℝ := (w.fieldConstant + 1) * ε' + δ
    let S : ℝ := N * (w.fieldConstant * R + 2)
    let graphDegreeError : ℝ := 2 * N * w.fieldConstant * S * Real.log (2 * S / δ)
    ∃ y : w.W.M.F, w.IsRat y (2 * S) (N * D + graphDegreeError) ∧
      dist y (finsetBoxFold Finset.univ fun i ↦ shearFiltrationMap (replicateSamples i)) ≤ √N * ε'' + 5 * N * δ ∧
      w.localPointAdjustedFiltrationDegree ν y ≤ N * D - ∑ p ∈ Ps, w.normalizedPrimeLogWeight p *
        (N * (γ p - ε'' * ϱ p) - (√N * (ζ + ε'') + 32 * N ^ 2 * δ) * ϱ p) + graphDegreeError := open Finset Real NumberFieldLocalShuktaData FilteredSubspaceSystem DigitProjectionLemmas in by
  intro err S graphDegreeError
  have hc := w.uniform_field_degree_estimates.hundred
  have hCR : 1 ≤ w.fieldConstant * R := by nlinarith
  have hSmall X (hX : IsLocallyUniform X) : ∃ y, w.IsRat y (w.fieldConstant * R) (D + w.fieldConstant * R * log (2 * R / δ)) ∧
      dist y (shearFiltrationMap X) ≤ err ∧ radialNorm (projGloballyFixed y) ≤ δ := by
    obtain ⟨x, hx, hd⟩ := hy₀ X hX
    obtain ⟨I, hI⟩ := DisjointBlockApproximation.rational_filtration_estimate w.toExt hx.fin
    obtain ⟨y, -, -, -, hy, hxy, hp, -⟩ := w.uniform_field_degree_estimates.small_invariant_part_approximation x R D δ I ∅ hx hI hR hδ hδ1
    have hz := EntropyProjection.projected_norm_le_add_dist x (shearFiltrationMap X)
    rw [(nonpositive_on_fixed_iff_proj_eq_zero _).mp (hShearImageReplicationBound X hX), radial_norm_zero, zero_add] at hz
    refine ⟨y, hy, (dist_triangle _ x _).trans ?_, hp⟩
    nlinarith
  obtain ⟨hUniform, hIndep⟩ := (locally_uniform_pi_iff (E := fun i ↦ commonRefinement (replicateSamples i) (replicateSideSamples i))).mp hU
  obtain ⟨g, I, hId, hIn⟩ := hIndep.exists_disjoint_support_realization
  let A i := renameDigits g (replicateSamples i)
  let B i := renameDigits g (replicateSideSamples i)
  let moved : w.PrimeLocalPointFamily := ⟨ν.supp, fun p ↦ (w.localSubspaceAction p).actSpacePt g (ν.n p),
    fun p ↦ ((w.localSubspaceAction p).integerMatrixDegreeDefect g (ν.n p).pt.2).trans (ν.integerMatrixDegreeDefect p)⟩
  obtain ⟨hu, hi⟩ := (locally_uniform_pi_iff (E := fun i ↦ commonRefinement (A i) (B i))).mp (hU.renameDigits g)
  have hX i := (locally_uniform_pair_iff.mp (hu i)).1
  obtain ⟨y, hyR, hdist, hyb, hyo⟩ : ∃ y : Fin N → _, (∀ i, w.IsRat (y i) (w.fieldConstant * R) (D + w.fieldConstant * R * log (2 * R / δ))) ∧ (∀ i, dist (y i) (shearFiltrationMap (A i)) ≤ err) ∧
      dist (finsetBoxFold univ y) (finsetBoxFold univ fun i ↦ shearFiltrationMap (A i)) ≤ √N * err + N * δ ∧
      ∀ i j, i ≠ j → ∀ u : w.W.M.F, IsNonpositiveOnFixedPoints u → IsFixedOverVariable (commonRefinement (A j) (B j)) u → conePairing (y i) u = 0 := by
    have hPrimarySampleDependsOnBlock i : DependsOn (A i) (I i) := fun ω ω' h ↦ congrArg Prod.fst (hIn i h)
    choose approx hComponentRational hComponentApproxDistance hComponentResidualNorm using fun i ↦ hSmall (A i) (hX i)
    choose K hK using fun i ↦ DisjointBlockApproximation.rational_filtration_estimate w.toExt (hComponentRational i).fin
    obtain ⟨g, J, hFirstLocalRenaming, hFreshBlocksPairwiseDisjoint⟩ := exists_disjoint_fresh_renamings univ (fun i ↦ K i \ I i) (univ.biUnion I)
    have hJI i j :=
      (disjoint_union_right.mp (hFirstLocalRenaming i (mem_univ i)).2).2.mono_right (subset_biUnion_of_mem I (mem_univ j))
    have hDisjoint i : Disjoint (K i \ I i ∪ J i) (I i) :=
      disjoint_union_left.mpr ⟨sdiff_disjoint, hJI i i⟩
    have hBg i : g i • shearFiltrationMap (A i) = shearFiltrationMap (A i) := by rw [hTermBudgetBounds (g i) (A i) (hX i), Renaming.rename_eq_of_disjoint_support (hFirstLocalRenaming i (mem_univ i)).1.renaming.1 (hDisjoint i) (hPrimarySampleDependsOnBlock i)]
    have hyL i : IsFixedOffCoordinates (I i ∪ J i) (g i • approx i) :=
      IsFixedOffCoordinates.is_convergent_basis_average ((hK i).mono (by simp))
        (hFirstLocalRenaming i (mem_univ i)).1 (hDisjoint i).symm
    have hFixedOff i : IsFixedOffCoordinates (I i ∪ J i) (shearFiltrationMap (A i)) :=
      (hTermBudgetBounds.idempotent_fixes_image (hX i)).fixed_off_of_depends_on ((hPrimarySampleDependsOnBlock i).mono (mod_cast subset_union_left))
    have hJointUniform : Pairwise fun i j ↦ Disjoint (I i ∪ J i) (I j ∪ J j) := fun i j hij ↦
      disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hId hij, (hJI j i).symm⟩,
        disjoint_union_right.mpr ⟨hJI i j, hFreshBlocksPairwiseDisjoint i (mem_univ i) j (mem_univ j) hij⟩⟩
    have hdist i : dist (g i • approx i) (shearFiltrationMap (A i)) ≤ err := by
      rw [← hBg i, _root_.dist_smul]
      exact hComponentApproxDistance i
    have hB0 i := hShearImageReplicationBound _ (hX i)
    refine ⟨fun i ↦ g i • approx i, fun i ↦ (hComponentRational i).actOnFiltration (g i), hdist, ?_, ?_⟩
    · let z i := w.extensionRules (g i • approx i)
      rw [add_comm]
      refine (dist_triangle _ (finsetBoxFold univ z) _).trans (add_le_add ?_ ?_)
      · refine (dist_finset_box_fold_le_sum _ _ _).trans ?_
        rw [show (N : ℝ) * δ = ∑ _ : Fin N, δ by simp]
        refine sum_le_sum fun i _ ↦ ?_
        rw [dist_comm, (w.orthogonal_projection_decomposition _).2.2, (global_proj_invariant_under_smul (g i) (approx i)).1]
        simpa using hComponentResidualNorm i
      have hε := le_trans dist_nonneg (hdist ⟨0, hN⟩)
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity), show (N : ℝ) * err ^ 2 = ∑ _ : Fin N, err ^ 2 by simp]
      let b i := shearFiltrationMap (A i)
      let C i := I i ∪ J i
      have hy i := (w.orthogonal_component_preserves_support _ _ (A i)).1 (hyL i)
      have key : ∀ l : List _, l.Pairwise (fun a c ↦ Disjoint (C a) (C c)) →
          dist ((l.map z).foldr (· ⊞₂ ·) 0) ((l.map b).foldr (· ⊞₂ ·) 0) ^ 2 = (l.map fun k ↦ dist (z k) (b k) ^ 2).sum := by
        intro l
        induction l with
        | nil => simp
        | cons j l ih =>
          intro hp
          rw [List.pairwise_cons] at hp
          simp
          have hon (u : Fin N → w.W.M.F) (hu : ∀ k, IsFixedOffCoordinates (C k) (u k)) :
              IsFixedOffCoordinates (l.toFinset.biUnion C) ((l.map u).foldr (· ⊞₂ ·) 0) :=
            box_fold_mem_of_is_cone (fixed_off_is_closed_cone _).1 u l fun k hk ↦
              (hu k).mono (subset_biUnion_of_mem C (List.mem_toFinset.mpr hk))
          rw [← ih hp.2]
          have pair := w.box_pairing_identities_disjoint_support _ _ ((disjoint_biUnion_right _ _ _).mpr fun k hk ↦ hp.1 k (List.mem_toFinset.mp hk))
          simp only [dist_sq_eq_norm_sq_sub_pairing, ← cone_pairing_self, (pair (z j) (z j) _ _ (hy j) (hy j) (hon z hy) (hon z hy)).2.2, (pair (b j) (b j) _ _ (hFixedOff j) (hFixedOff j) (hon b hFixedOff) (hon b hFixedOff)).2.2, (pair (z j) (b j) _ _ (hy j) (hFixedOff j) (hon z hy) (hon b hFixedOff)).2.2,
            (nonpositive_on_fixed_iff_proj_eq_zero (z j)).mp (w.orthogonal_projection_decomposition _).1,
            (nonpositive_on_fixed_iff_proj_eq_zero (b j)).mp (hB0 j), cone_pairing_zero_left]
          ring
      refine le_of_eq_of_le (key univ.toList
        ((nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac ↦ hJointUniform hac)) ?_
      rw [sum_map_toList]
      refine sum_le_sum fun i _ ↦ pow_le_pow_left₀ dist_nonneg ?_ 2
      have h := (w.dist_orthogonal_projection_le _ _).trans (hdist i)
      rwa [w.orthogonal_projection_eq_of_orthogonal _ (hB0 i)] at h
    · intro i j hij u hu hfix
      rw [(w.box_pairing_identities_disjoint_support _ _ ((hJointUniform hij).mono_right subset_union_left) _ 0 u 0 (hyL i) (fixed_off_is_closed_cone _).1.zero (hfix.fixed_off_of_depends_on (hIn j))
        (fixed_off_is_closed_cone _).1.zero).2.1, (nonpositive_on_fixed_iff_proj_eq_zero _).mp hu, cone_pairing_zero_right]
  choose G J hFreshSupportDisjoint hBaseLabelUniform hFreshSampleCoordinateWitness using fun p ↦ exists_fresh_uniform_block (Θ p) (univ.biUnion I)
  have hFreshSampleDependsOnBlock p := DigitProbabilityLemmas.depends_on_of_realizes_base_block (hFreshSampleCoordinateWitness p)
  let E i := commonRefinement (A i) (B i)
  let T p i := t p (E i)
  let u p := r p (G p)
  have hJI p j :=
    (hFreshSupportDisjoint p).symm.mono_right (subset_biUnion_of_mem I (mem_univ j))
  have hJoint p i :=
    locally_uniform_pair_iff.mpr ⟨hu i, hBaseLabelUniform p,
      indep_of_disjoint_coordinate_support (hIn i) (hFreshSampleDependsOnBlock p) (hJI p i).symm⟩
  let i0 : Fin N := ⟨0, hN⟩
  have shift p hp i := hShiftNonneg p hp _ _ _ (hJoint p i)
  have hLiftNonneg p hp := (radial_norm_nonneg _).trans (shift p hp i0).2
  have fixed p i := (ht p).eqv.idempotent_fixes_image (hu i)
  have bound p i := (ht p).replication_bound _ (hu i)
  have total p : IsNonpositiveOnFixedPoints (finsetBoxFold univ (T p)) :=
    admissible_box_fold _ (bound p) _
  have hx i : IsNonpositiveOnFixedPoints (shearFiltrationMap (A i)) ∧
      IsFixedOverVariable (E i) (shearFiltrationMap (A i)) :=
    ⟨hShearImageReplicationBound _ (hX i), (hTermBudgetBounds.idempotent_fixes_image (hX i)).mono
      fun _ _ h ↦ congrArg Prod.fst h⟩
  have hLocalOffsetAdmissible p := hr0 p _ (hBaseLabelUniform p)
  have hζ0 := (radial_norm_nonneg _).trans (hζ _ (hX i0))
  have hb : radialNorm (finsetBoxFold univ fun i ↦ shearFiltrationMap (A i)) ≤ √N * ζ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [(box_pair_exchange_identity hi hx hx).2.1,
      mul_pow, sq_sqrt (by positivity), show (N : ℝ) * ζ ^ 2 = ∑ _ : Fin N, ζ ^ 2 by simp]
    exact sum_le_sum fun i _ ↦ pow_le_pow_left₀ (radial_norm_nonneg _) (hζ _ (hX i)) 2
  have add := w.toNumberFieldLocalShuktaData.replication_bound_smul_box.2.1
  have hall p := add _ _ (total p) (hLocalOffsetAdmissible p)
  let x p := finsetBoxFold univ (T p) ⊞₂ u p
  have hxy p (hp : p ∈ Ps) i : γ p - err * ϱ p ≤ (w.toPlaceEmbedding p).b (y i) ((w.toPlaceEmbedding p).centeredFiltrationLift (x p)) := by
    have hlip := centered_lift_pairing_error_le (w.toPlaceEmbedding p) (hyR i).mean (hx i).1.slopeMoment
      ((w.toPlaceEmbedding p).centered_lift_metric_and_slope (T p i ⊞₂ u p) 0).2.1
    rw [(w.toPlaceEmbedding p).dist_centered_lift_origin, center_eq_self_of_slope_moment_zero
      (add _ _ (bound p i) (hLocalOffsetAdmissible p)).slopeMoment] at hlip
    refine le_trans ?_ (local_pairing_le_add_other_blocks hI p (hyR i).mean (T p) I (fun j ↦ htp p _ (hu j))
      (fun j ↦ (fixed p j).mono (determined_by_restrict_of_depends_on (hIn j)))
      (bound p) i (fun j hj ↦ hyo i j hj.symm _ (bound p j) (fixed p j)) (J p) (u p)
      (((hr p).idempotent_fixes_image (hBaseLabelUniform p)).mono (determined_by_restrict_of_depends_on (hFreshSampleDependsOnBlock p)))
      (hLocalOffsetAdmissible p) univ.toList (by simp) (nodup_toList _) (fun j _ ↦ hJI p j)
      ((nodup_toList _).pairwise_of_forall_ne fun _ _ _ _ h ↦ hId h))
    linarith only [hγ p hp _ _ _ (hJoint p i), mul_le_mul (hdist i) (shift p hp i).1 (radial_norm_nonneg _) (dist_nonneg.trans (hdist i)), (abs_le.mp hlip).1]
  have hCount : (1 : ℝ) ≤ N := mod_cast hN
  have hn p (hp : p ∈ Ps) : radialNorm (x p) ≤ 3 * N * ϱ p := by
    unfold x
    have hi i : dist (T p i) 0 ≤ 2 * ϱ p := by
      refine (dist_triangle _ (T p i ⊞₂ u p) _).trans ?_
      rw [dist_left_box_eq_radial_norm, two_mul]
      exact add_le_add (shift p hp i).2 (shift p hp i).1
    have hs := dist_finset_box_fold_le_sum univ (T p) (fun _ ↦ 0)
    rw [finset_box_sum_const_zero] at hs
    have hs' := hs.trans (sum_le_sum fun i _ ↦ hi i)
    simp at hs'
    show dist _ 0 ≤ _
    refine (dist_triangle _ (finsetBoxFold univ (T p)) _).trans ?_
    rw [dist_comm, dist_left_box_eq_radial_norm]
    nlinarith only [hLiftNonneg p hp, hCount, (shift p hp i0).2, hs']
  have hnear p (hp : p ∈ Ps) : dist ((w.toPlaceEmbedding p).centeredFiltrationLift (x p)) (moved.n p) ≤ ϱ p := by
    have he : moved.n p = (w.toPlaceEmbedding p).centeredFiltrationLift (finsetBoxFold univ (T p)) := by
      show (w.localSubspaceAction p).actSpacePt g (ν.n p) = _
      rw [hNuNoFixedPoint p hp, ← ultralimit_projection_equivariant, ← smul_eq_act_on_filtration, smul_finset_box_fold]
      congr 2
      funext i
      exact (ht p).eqv g _ (hUniform i)
    rw [he]
    refine ((w.toPlaceEmbedding p).centered_lift_metric_and_slope _ _).1.trans ?_
    rw [center_eq_self_of_slope_moment_zero (hall p).slopeMoment, center_eq_self_of_slope_moment_zero (total p).slopeMoment,
      dist_comm, dist_left_box_eq_radial_norm]
    exact (shift p hp i0).2
  obtain ⟨v, hResultRational, hApprox, hVectorExclusion⟩ := local_point_sum_le_of_probe_bounds w univ (by simp) y
    (fun i _ ↦ (hyR i).mean) (S := S) (E := 4 * N * δ) _ (fun _ ↦ 0)
    (fun i _ ↦  ⟨y i, hyR i, by simp⟩) hδ hδ1 hCR rfl (by simp)
  have hd : dist v (finsetBoxFold univ fun i ↦  shearFiltrationMap (A i)) ≤ √N * err + 5 * N * δ := by
    linarith only [(dist_triangle _ _ _).trans (add_le_add hApprox hyb)]
  simp at hResultRational
  have hNorm : radialNorm v ≤ √N * err + 5 * N * δ + √N * ζ :=
    (dist_triangle _ _ _).trans (add_le_add hd hb)
  have hS : S = N * (w.fieldConstant * R + 2) := rfl
  have hRS : R ≤ S := by nlinarith
  have hLog := log_nonneg ((le_div_iff₀ hδ).mpr (by linarith : 1 * δ ≤ 2 * R))
  have hLogMono : (N : ℝ) * (w.fieldConstant * R * log (2 * R / δ)) ≤ N * w.fieldConstant * S * log (2 * S / δ) := by
    rw [← mul_assoc, ← mul_assoc]
    gcongr
  have hLogarithmicErrorBound : graphDegreeError = 2 * (N * w.fieldConstant * S * log (2 * S / δ)) := by linarith
  refine ⟨g⁻¹ • v, (hResultRational.mono le_rfl (by linarith)).actOnFiltration g⁻¹, ?_, ?_⟩
  · rw [← dist_smul g, smul_inv_smul, smul_finset_box_fold]
    convert hd using 2
    exact congrArg (finsetBoxFold univ) (funext fun i ↦
      hTermBudgetBounds g _ (locally_uniform_pair_iff.mp (hUniform i)).1)
  · have he : w.localPointAdjustedFiltrationDegree moved v = w.localPointAdjustedFiltrationDegree ν (g⁻¹ • v) := by
      conv_lhs => rw [← smul_inv_smul g v, smul_eq_act_on_filtration]
      unfold localPointAdjustedFiltrationDegree
      rw [Ext.filtration_degree_renaming_eq w.toExt g (by
        exact (hResultRational.actOnFiltration g⁻¹).fin)]
      refine congrArg (w.numberFieldFiltrationDegree (g⁻¹ • v) - ·) ?_
      exact sum_congr rfl fun p _ ↦ congrArg (w.normalizedPrimeLogWeight p * ·)
        (ultralimit_pairing_equivariant w.toNumberFieldLocalShuktaData p g _ (ν.n p))
    rw [← he]
    let u : w.PrimeLocalPointFamily :=
      ⟨Ps, fun p ↦ (w.toPlaceEmbedding p).centeredFiltrationLift (x p), fun p ↦ ((w.toPlaceEmbedding p).centered_lift_metric_and_slope (x p) 0).2.1⟩
    have h1 := hVectorExclusion u
    have hP : ∀ P ∈ Ps,
        w.normalizedPrimeLogWeight P * (w.toPlaceEmbedding P).b v ((w.toPlaceEmbedding P).centeredFiltrationLift (x P)) - w.normalizedPrimeLogWeight P * (w.toPlaceEmbedding P).b v (moved.n P)
          - ∑ i, w.normalizedPrimeLogWeight P * (w.toPlaceEmbedding P).b (y i) ((w.toPlaceEmbedding P).centeredFiltrationLift (x P))
          + 4 * N * δ * (w.normalizedPrimeLogWeight P * radialNorm (x P))
        ≤ -(w.normalizedPrimeLogWeight P * (N * (γ P - err * ϱ P) - (√N * (ζ + err) + 32 * N ^ 2 * δ) * ϱ P)) := by
      intro P hPs
      have hl : 0 ≤ w.normalizedPrimeLogWeight P := div_nonneg (log_nonneg (mod_cast P.1.P.2.one_lt.le)) (by positivity)
      have hShiftNonneg := hLiftNonneg P hPs
      have hac := (abs_le.mp (abs_lift_pairing_error_le (w.toPlaceEmbedding P) hResultRational.mean ((w.toPlaceEmbedding P).centered_lift_metric_and_slope (x P) 0).2.1 (moved.integerMatrixDegreeDefect P))).2.trans
        (mul_le_mul hNorm (hnear P hPs) dist_nonneg ((radial_norm_nonneg v).trans hNorm))
      have hsum := sum_le_sum (s := univ) fun i _ ↦ hxy P hPs i
      simp at hsum
      have hxs := mul_le_mul_of_nonneg_left (hn P hPs) (by positivity : 0 ≤ 4 * (N : ℝ) * δ)
      have hNN : (N : ℝ) * δ * ϱ P ≤ 4 * N ^ 2 * δ * ϱ P := by
        gcongr
        nlinarith only [hCount]
      rw [← mul_sum, ← mul_sub, ← mul_sub, mul_left_comm (4 * (N : ℝ) * δ), ← mul_add, ← mul_neg]
      bound
    have hsum := sum_le_sum hP
    simp only [localPointAdjustedFiltrationDegree, digitBoxSum, weightedLocalPointDistance, u] at h1
    rw [localPointAdjustedFiltrationDegree, hν]
    have hLocalDistOriginEqNorm P : dist ((w.toPlaceEmbedding P).centeredFiltrationLift (x P)) ShiftedLatticeFiltration.o = radialNorm (x P) := by
      rw [(w.toPlaceEmbedding P).dist_centered_lift_origin (x P), center_eq_self_of_slope_moment_zero (hall P).slopeMoment]
    simp only [hLocalDistOriginEqNorm] at h1
    rw [sum_sub_distrib, sum_comm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum,
      sum_neg_distrib] at hsum
    linarith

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
  φ := fun _ ↦ 1
  f := f
  step_weight_le_one := fun _ ↦ le_rfl
  φ_one := fun _ _ ↦ rfl

/-- Shifts the anchor index down by the floored logarithmic width corresponding to the prime divided by four. -/
def shearSplitIndex (g : IsScaledIntegral) (iA P : ℕ) : ℕ := iA - ⌊Real.log ((P : ℝ) / 4) / g.η⌋₊

/-- Decreases the depth below the split during the first phase and decreases the remaining upper depths during the final phase. -/
def shearResidualDepth (n iL : ℕ) (f : ℕ → ℕ) (j i : ℕ) : ℕ :=
  if j ≤ n then (if i < iL then f i - j else f i) else (if i < iL then 0 else f i - (j - (n + 1)))

/-- Keeps the anchor interval through the first phase and uses the zero-depth box thereafter. -/
def shearAnchorPath (g : IsScaledIntegral) (n iA tileEnd j : ℕ) : StepBoxUnion g :=
  if j ≤ n then g.intervalBlockBox iA tileEnd else unitWeightStepBox g fun _ ↦ 0

def translatedFamilyGrowth (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (n iA tileEnd iL : ℕ) (S : StepBoxUnion g) (j : ℕ) : (L ≃ₐ[ℚ] L) → StepBoxUnion g :=
  galoisIndexedStepBoxes σ (shearAnchorPath g n iA tileEnd j) (unitWeightStepBox g (shearResidualDepth n iL S.f j))

theorem step_box_eq_of_weight_depth_eq {A B : StepBoxUnion g} (hφ : A.φ = B.φ) (hf : A.f = B.f) : A = B := by
  cases A
  simp_all

theorem gridLevel_mono (g : IsScaledIntegral) {i k : ℕ} (h : i ≤ k) : scaledGridLevel g i ≤ scaledGridLevel g k := by
  have := g.base_scale_pos
  have := g.log_step_pos
  unfold scaledGridLevel
  gcongr

theorem beta_le_scaled_grid_level (g : IsScaledIntegral) (i : ℕ) : g.β ≤ scaledGridLevel g i := by
  simpa [scaledGridLevel] using gridLevel_mono g i.zero_le

theorem anchor_path_depth_apply (g : IsScaledIntegral) (n iA tileEnd j i : ℕ) :
    (shearAnchorPath g n iA tileEnd j).f i = if j ≤ n then (if iA ≤ i ∧ i < tileEnd then 1 else 0) else 0 := by
  unfold shearAnchorPath
  aesop

theorem shear_path_zero_eq_original (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (n iA tileEnd iL : ℕ) (S : StepBoxUnion g) :
    translatedFamilyGrowth g σ n iA tileEnd iL S 0 = galoisIndexedStepBoxes σ (g.intervalBlockBox iA tileEnd) S := by
  funext τ
  simp [translatedFamilyGrowth, galoisIndexedStepBoxes, shearAnchorPath, shearResidualDepth, unitWeightStepBox]

theorem shear_path_terminal_depth_zero (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (n iA tileEnd iL : ℕ) (S : StepBoxUnion g) (hS : ∀ i, S.f i ≤ n)
    (τ' : L ≃ₐ[ℚ] L) (i : ℕ) : (translatedFamilyGrowth g σ n iA tileEnd iL S (2 * n + 1) τ').f i = 0 := by
  simp [translatedFamilyGrowth, galoisIndexedStepBoxes, unitWeightStepBox, anchor_path_depth_apply, shearResidualDepth]
  grind

/-- In the first phase, only the distinguished automorphism changes, and its depth drops lie in the lower scale window. -/
theorem shear_path_low_step_drop (g : IsScaledIntegral) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA tileEnd iL : ℕ) (S : StepBoxUnion g) {j : ℕ} (hj : j < n) :
    (∀ τ', τ' ≠ σ → translatedFamilyGrowth g σ n iA tileEnd iL S (j + 1) τ' = translatedFamilyGrowth g σ n iA tileEnd iL S j τ') ∧
      IsUnitDepthDropOnWindow (translatedFamilyGrowth g σ n iA tileEnd iL S j σ) (translatedFamilyGrowth g σ n iA tileEnd iL S (j + 1) σ) g.β (scaledGridLevel g iL) := by
  refine ⟨fun τ h ↦ step_box_eq_of_weight_depth_eq rfl (funext fun i ↦ ?_), fun i ↦ ⟨rfl, ?_⟩⟩
  · simp [translatedFamilyGrowth, galoisIndexedStepBoxes, h, shearAnchorPath, hj.le, hj]
  · simp only [translatedFamilyGrowth, galoisIndexedStepBoxes, unitWeightStepBox, ite_eq_right hσ, ite_true, shearResidualDepth, ite_eq_left hj.le, ite_eq_left (show j+1 ≤ n from hj)]
    split
    · exact ⟨by omega, by omega, fun _ ↦  ⟨beta_le_scaled_grid_level g i, gridLevel_mono g (by omega)⟩⟩
    simp

/-- At the middle transition, only the identity component changes, by dropping the anchor interval depth. -/
theorem shear_path_anchor_step_drop (g : IsScaledIntegral) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA tileEnd iL : ℕ) (S : StepBoxUnion g)
    (hS : ∀ i, S.f i ≤ n) :
    (∀ τ', τ' ≠ 1 → translatedFamilyGrowth g σ n iA tileEnd iL S (n + 1) τ' = translatedFamilyGrowth g σ n iA tileEnd iL S n τ') ∧
      IsUnitDepthDropOnWindow (translatedFamilyGrowth g σ n iA tileEnd iL S n 1) (translatedFamilyGrowth g σ n iA tileEnd iL S (n + 1) 1) (scaledGridLevel g iA) (scaledGridLevel g tileEnd) := by
  refine ⟨fun τ h ↦ step_box_eq_of_weight_depth_eq rfl (funext fun i ↦ ?_), fun i ↦ ⟨rfl, ?_⟩⟩
  · simp [translatedFamilyGrowth, galoisIndexedStepBoxes, unitWeightStepBox, h, shearResidualDepth, Nat.sub_eq_zero_of_le (hS i)]
  · simp only [translatedFamilyGrowth, galoisIndexedStepBoxes, ite_true, ite_eq_right hσ.symm, anchor_path_depth_apply, ite_eq_left n.le_refl, ite_eq_right n.not_succ_le_self]

    split
    · rename_i h
      exact ⟨by omega, by omega, fun _ ↦ ⟨gridLevel_mono g h.1, gridLevel_mono g h.2⟩⟩
    simp

/-- In the final phase, only the distinguished component changes, with depth drops between the split and anchor scales. -/
theorem shear_path_high_step_drop (g : IsScaledIntegral) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA tileEnd iL : ℕ) (S : StepBoxUnion g)
    (hS0 : ∀ i, iA ≤ i → S.f i = 0) {r : ℕ} (hr : r < n) :
    (∀ τ', τ' ≠ σ → translatedFamilyGrowth g σ n iA tileEnd iL S (n + 2 + r) τ' = translatedFamilyGrowth g σ n iA tileEnd iL S (n + 1 + r) τ') ∧
      IsUnitDepthDropOnWindow (translatedFamilyGrowth g σ n iA tileEnd iL S (n + 1 + r) σ) (translatedFamilyGrowth g σ n iA tileEnd iL S (n + 2 + r) σ)
        (scaledGridLevel g iL) (scaledGridLevel g iA) := by
  have h1 : ¬ n + 1 + r ≤ n := by omega
  have h2 : ¬ n + 2 + r ≤ n := by omega
  refine ⟨fun τ h ↦ step_box_eq_of_weight_depth_eq rfl (funext fun i ↦ ?_), fun i ↦ ⟨rfl, ?_⟩⟩
  · simp [translatedFamilyGrowth, galoisIndexedStepBoxes, h, shearAnchorPath, h1, h2]


  · simp only [translatedFamilyGrowth, galoisIndexedStepBoxes, unitWeightStepBox, ite_eq_right hσ, ite_true, shearResidualDepth, ite_eq_right h2]


    split
    · simp
    · refine ⟨by omega, by omega, fun h ↦ ⟨gridLevel_mono g (by omega), gridLevel_mono g ?_⟩⟩
      grind

/-- The distinguished path depth is bounded by the original depth limit, the identity depth by one, and all other depths vanish. -/
theorem shear_path_depth_bounds (g : IsScaledIntegral) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA tileEnd iL : ℕ) (S : StepBoxUnion g)
    (hS : ∀ i, S.f i ≤ n) (j i : ℕ) :
    (translatedFamilyGrowth g σ n iA tileEnd iL S j σ).f i ≤ n ∧ (translatedFamilyGrowth g σ n iA tileEnd iL S j 1).f i ≤ 1 ∧
      ∀ τ', τ' ≠ 1 → τ' ≠ σ → (translatedFamilyGrowth g σ n iA tileEnd iL S j τ').f i = 0 := by
  simp only [translatedFamilyGrowth, galoisIndexedStepBoxes, unitWeightStepBox, anchor_path_depth_apply, shearResidualDepth, hσ, ite_false]
  grind

/-- The split grid level lies above four times the anchor level divided by the prime, with an upper bound of five times when the index is positive. -/
theorem shear_split_grid_level_bounds (g : IsScaledIntegral) (iA P : ℕ) (hP : 4 ≤ P) :
    4 * scaledGridLevel g iA / P ≤ scaledGridLevel g (shearSplitIndex g iA P) ∧
      (0 < shearSplitIndex g iA P → scaledGridLevel g (shearSplitIndex g iA P) ≤ 5 * scaledGridLevel g iA / P) := open Real in by
  have hβ := g.base_scale_pos
  have hη := g.log_step_pos
  have hp : (4 : ℝ) ≤ P := mod_cast hP
  have hp0 : (0 : ℝ) < P := by linarith
  have hq : (1 : ℝ) ≤ P / 4 := by linarith
  have hq0 := one_pos.trans_le hq
  unfold shearSplitIndex
  set k := ⌊log ((P : ℝ) / 4) / g.η⌋₊
  have lo :=
    (le_log_iff_exp_le hq0).mp ((le_div_iff₀ hη).mp (Nat.floor_le (div_nonneg (log_nonneg hq) hη.le)))
  have hi : (P : ℝ) / 4 < exp (k * g.η) * exp g.η := by
    rw [← exp_add, ← log_lt_iff_lt_exp hq0, ← add_one_mul]
    exact (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one _)
  have bound : (P : ℝ) ≤ 5 * exp (k * g.η) := by
    have he : exp g.η ≤ 5 / 4 := (exp_eta_le_fifty_div_fortyNine g).trans (by norm_num)
    linarith [mul_le_mul_of_nonneg_left he (exp_pos (k * g.η)).le]
  have nonneg : 0 ≤ scaledGridLevel g (iA - k) := by unfold scaledGridLevel
                                                     positivity
  have eq : scaledGridLevel g (iA - k + k) = scaledGridLevel g (iA - k) * exp (k * g.η) := by
    simp [scaledGridLevel, add_mul, exp_add, mul_assoc]
  constructor
  · rw [div_le_iff₀ hp0]
    linarith [gridLevel_mono g (show iA ≤ iA - k + k by omega), mul_le_mul_of_nonneg_left lo nonneg]
  · intro h
    rw [Nat.sub_add_cancel (by omega : k ≤ iA)] at eq
    rw [le_div_iff₀ hp0, eq]
    nlinarith

/-- Computes the upper grid index for a multiplicative residue window using the floored logarithmic width. -/
def residueWindowEnd (g : IsScaledIntegral) (iA : ℕ) (Q : ℝ) : ℕ := iA + ⌊Real.log Q / g.η⌋₊ - 1

/-- Builds the one-digit grid profile over the prescribed residue window above the starting index. -/
def residueWindowProfile (g : IsScaledIntegral) (iA : ℕ) (Q : ℝ) : ℕ → ℝ → ℝ≥0 := g.intervalBlockDigitProfile (iA + 1) (residueWindowEnd g iA Q)

/-- The residue window profile is bounded by one, has the stated support window, and has mass at least the logarithmic width minus three grid spacings. -/
theorem residue_window_profile_bounds (g : IsScaledIntegral) (iA : ℕ) {Q : ℝ} (hQ : 1 ≤ Q) :
    Real.log Q - 3 * g.η ≤ logTotalValuation 1 (residueWindowProfile g iA Q) ∧ IsBoundedDecreasingDigitProfile 1 (residueWindowProfile g iA Q) ∧
      (∀ m μ, residueWindowProfile g iA Q m μ ≤ 1) ∧
      (∀ m μ, residueWindowProfile g iA Q m μ ≠ 0 → scaledGridLevel g (iA + 1) < μ ∧ μ ≤ scaledGridLevel g iA * Q * Real.exp (-g.η)) := open Finset Real Nat in by
  have hβ := g.base_scale_pos
  have hη := g.log_step_pos
  set m := ⌊log Q / g.η⌋₊
  have hm : log Q < ((m : ℝ) + 1) * g.η := (div_lt_iff₀ hη).mp (lt_floor_add_one _)
  set t := residueWindowEnd g iA Q
  have ht : t = iA + m - 1 := rfl
  by_cases hi : iA + 1 ≤ t
  · have hc : (t : ℝ) + 1 = iA + m := mod_cast (show t + 1 = iA + m by omega)
    let a := scaledGridLevel g (iA + 1)
    let b := scaledGridLevel g t
    have ha : 0 < a := by unfold a scaledGridLevel
                          positivity
    have hab : a ≤ b := gridLevel_mono g hi
    rw [show residueWindowProfile g iA Q = initialIndicatorProfile 1 (Set.Ioc a b) by
      funext j μ
      cases j
      · apply NNReal.eq
        rw [residueWindowProfile, TiledWindowSupport.step_profile_zero_eq_indicator_Ioc g hi]
        simp [initialIndicatorProfile, Set.indicator, a, b, scaledGridLevel]
        bound
      rfl]
    refine ⟨?_, IntervalProfileBounds.bounded_initial_indicator_ioc _ _ _, initial_indicator_profile_le_one _ _, ?_⟩
    · have hf μ : (initialIndicatorProfile 1 (Set.Ioc a b) 0 μ : ℝ) / μ =

          (Set.Ioc a b).indicator (fun x ↦ x⁻¹) μ := by
        by_cases h : μ ∈ Set.Ioc a b <;> simp [initialIndicatorProfile, h, one_div]
      simp only [logTotalValuation, sum_range_one, hf]
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr (by grind : Set.Ioc a b ⊆ Set.Ioi 0),
        ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]
      unfold b a scaledGridLevel
      rw [mul_div_mul_left _ _ hβ.ne', ← exp_sub, log_exp, cast_add, cast_one]
      nlinarith
    · intro j μ h
      have hm : μ ∈ Set.Ioc a b := by
        unfold initialIndicatorProfile at h
        split at h
        · simp_all
        simp_all


      have ht' := (le_div_iff₀ hη).mp (floor_le (div_nonneg (log_nonneg hQ) hη.le))
      refine ⟨hm.1, hm.2.trans ?_⟩
      unfold b scaledGridLevel
      rw [mul_assoc, mul_assoc, ← exp_log (one_pos.trans_le hQ), ← exp_add, ← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hβ.le
  · rw [show residueWindowProfile g iA Q = 0 by
      funext j μ
      simp [residueWindowProfile, IsScaledIntegral.intervalBlockDigitProfile, show Ico (iA + 1) (residueWindowEnd g iA Q) = ∅ by grind]]
    refine ⟨?_, bounded_decreasing_digit_profile_zero _, by simp, by simp⟩
    simp [logTotalValuation]
    nlinarith [show (m : ℝ) ≤ 1 by simp_all]

end FrobeniusPairingEstimates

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
    w.HasCenteredDigitBoxLift sc a (fun γ ↦ w.liftBasisVariable 1 (X γ)) (finsetBoxFold Finset.univ fun γ ↦ part γ (X γ))
  pairing_mass_error_le : ∀ γ (X : DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)), IsLocallyUniform X → |conePairing (part γ X) (kernelPartitionFiltration w.W X) - galoisProfileMass sc a γ| ≤ o
  neg_le : ∀ γ (X : DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)), IsLocallyUniform X → ∀ B : DigitBlock, radialNorm (B.top w.W) ^ 2 ≤ sc.T ^ 2 →
    -galoisProfileMass sc a γ - o ≤ conePairing (part γ X) (B.negateInput w.W)
  gram : ∀ γ (X : DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)), IsLocallyUniform X → |radialNorm (part γ X) ^ 2 - galoisProfileEnergy sc a γ| ≤ o
  radial_norm_sq_eq_weighted_rank_sum : ∀ γ (X : DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)), IsLocallyUniform X →
    radialNorm (part γ X) ^ 2 ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1

variable {w} {sc : DigitApproximationScales} {ν : Type} [Fintype ν] [DecidableEq ν] {coordinateModuli : ν → ℕ} [∀ γ, NeZero (coordinateModuli γ)]
  {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ}

def GradedSubspaceFamily.toRealCoordinates (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a o) (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) : w.W.M.F :=
  finsetBoxFold Finset.univ fun γ ↦ Λ.part γ (X γ)

/-- The box sum of the realized parts is a near minimizer for the digit profiles whenever each input sample is uniform. -/
theorem GradedSubspaceFamily.realization_is_near_minimizer (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a o) {X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)} (hX : ∀ γ, IsLocallyUniform (X γ)) :
    w.HasCenteredDigitBoxLift sc a (fun γ ↦ w.liftBasisVariable 1 (X γ)) (Λ.toRealCoordinates X) :=
  Λ.combined_shifted_lifts_approx X hX

/-- For binary profiles supported at one automorphism, the squared norm of the joint realization differs from total profile mass by at most cardinality times the error. -/
theorem GradedSubspaceFamily.realization_norm_sq_error_of_binary (Λ : w.GradedSubspaceFamily sc ν coordinateModuli a o) (β : L ≃ₐ[ℚ] L) (hβ : ∀ γ τ', τ' ≠ β → a (γ, τ') = 0)
    (hWitnessSideConditions : ∀ γ m μ, a (γ, β) m μ = 0 ∨ a (γ, β) m μ = 1) {X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)}
    (hX : IsLocallyUniform (fun t γ ↦ X γ t)) :
    |radialNorm (Λ.toRealCoordinates X) ^ 2 - ∑ γ, galoisProfileMass sc a γ| ≤ Fintype.card ν * o := open Finset in by
  obtain ⟨hU, hI⟩ := locally_uniform_pi_iff.mp hX
  have hx γ := And.intro (Λ.replication_bound γ (X γ) (hU γ)) (Λ.fix γ (X γ) (hU γ))
  rw [toRealCoordinates, (box_pair_exchange_identity
 hI hx hx).2.1, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun γ _ ↦ ?_


  convert Λ.gram γ _ (hU γ) using 3
  unfold galoisProfileEnergy galoisProfileMass logProfilePairing logTotalValuation
  refine sum_congr rfl fun τ _ ↦ sum_congr rfl fun m _ ↦
    integral_congr_ae (ae_of_all _ fun μ ↦ ?_)
  by_cases h : τ = β
  · subst τ
    rcases hWitnessSideConditions γ m μ with h | h <;> simp [h]
  simp_all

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
  finsetBoxFold Finset.univ fun α ↦
    haveI : NeZero (N α) := ⟨(hN α).1⟩
    (U.projectivePairAtModulus α (N α) (hN α).2.1 (hN α).2.2).Y (X α)

end ShuktaAnalyticData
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
  Sum.elim q fun x ↦ roundedStageModulus (liftedRationalPrime x.1.1) (frobeniusRoundingThreshold g T) n (q x.2.1) (x.2.2.1 + 1)

open Classical Sum in
/-- Assigns the original profiles and the profiles along the prime-dependent shear path, with auxiliary profiles zero for the identity. -/
def frobeniusStageProfile {κ : Type} {Ps : Finset (LiftedFiltration L)} (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (n : ℕ) (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) :
    FrobeniusStageIndex κ Ps n × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0
  | (inl α, τ') => (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate
  | (inr x, τ') => if σ = 1 then 0 else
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
  unitIntervalMeasure : IsLocallyUniform (fun o α ↦ (X α o, V α o))
  natPrimeFactorSet : ∀ p ∈ Ps, (∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ (p.1.P : ℕ)) ∧
    w.fieldConstant < ((p.1.P : ℕ) : ℝ) ∧ (((p.1.P : ℕ) : ℝ)) ^ Fintype.card w.D ≤ sc.T ∧
    ∀ α, 16 * Real.exp ((tileEnd α - iA α : ℝ) * g.η) ≤ (p.1.P : ℕ)
  weights : ∀ α p, 0 ≤ s α p ∧ s α p ≤ g.β * sc.T

open Classical Sum in
/-- Records the extended modular samples, their joint realization, and a rationally approximable correction that is fixed by an auxiliary sample. -/
structure FrobeniusLiftRealization (w : ShuktaAnalyticData L) (c : ℕ) (sc sc₂ : DigitApproximationScales) (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) (q : κ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' ↦ (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate))
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α))
    (V : ∀ α, DigitSampleSpace → Θ α) (Ps : Finset (LiftedFiltration L)) where
  correctionSampleType : Type
  [correctionSampleFintype : Fintype correctionSampleType]
  [correctionSampleDecidableEq : DecidableEq correctionSampleType]
  Z : DigitSampleSpace → correctionSampleType
  unitIntervalMeasure : IsLocallyUniform (fun o ↦ ((fun α ↦ (X α o, V α o)), Z o))
  BucketPayloadArray : w.W.M.F
  replication_bound : IsNonpositiveOnFixedPoints BucketPayloadArray
  fix : IsFixedOverVariable Z BucketPayloadArray
  radial_norm_le_support_radius : radialNorm BucketPayloadArray ≤ sc.T ^ 4
  approx : w.HasNearbyRationalFiltration BucketPayloadArray (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ 20)⁻¹
  [stageModulusNeZero : ∀ γ : FrobeniusStageIndex κ Ps sc.n, NeZero (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q γ)]
  extendedSamples : ∀ γ : FrobeniusStageIndex κ Ps sc.n, DigitSampleSpace → modularBasisCoordinates w.D (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q γ)
  extended_samples_inl_eq : ∀ α, extendedSamples (inl α) = X α
  aux_samples_factor_through_correction : ∀ x, ∃ f : correctionSampleType → modularBasisCoordinates w.D (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q (inr x)), ∀ o, extendedSamples (inr x) o = f (Z o)
  extended_samples_uniform_with_side : IsLocallyUniform (fun o ↦ ((fun γ ↦ extendedSamples γ o), (fun α ↦ V α o)))
  Λ : w.GradedSubspaceFamily sc₂ (FrobeniusStageIndex κ Ps sc.n) (frobeniusStageModulus (Ps := Ps) g sc.T sc.n q) (frobeniusStageProfile g σ sc.n iA tileEnd S) (sc₂.T ^ 5)⁻¹
  realization_eq_original_box_correction : Λ.toRealCoordinates extendedSamples = w.boxGaloisLiftFamilies J X ⊞₂ BucketPayloadArray
  terminal_stage_part_eq_zero : ∀ (p : Ps) (α : κ), Λ.part (inr (p, α, Fin.last (2 * sc.n))) = 0

end FrobeniusPairingEstimates

theorem ShuktaAnalyticData.special_fiber_digit_sum_reindex {ι : Type} (s : Finset ι) (u : ι → w.W.M.F)
    (h : ∀ i ∈ s, (u i).slopeMoment = 0) : (finsetBoxFold s u).slopeMoment = 0 :=
  w.toExt.mean_fold_box_eq_zero _ (by simpa)

theorem ShuktaAnalyticData.special_fiber_box_sum_eq_full {σ : Type} [Fintype σ] [DecidableEq σ] {ι : Type} [DecidableEq ι]
    (P : Nat.Primes) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (ha : ∀ α, IsBoundedDecreasingDigitProfile n (a α))
    (E : σ → DigitSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : IsLocallyUniform fun ω α ↦ E α ω) (s : Finset ι) (e : ι → σ)
    (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0) :
    finsetBoxFold s (fun i ↦ w.toRationalShuktaData.specialFiberDigitFiltration P n (a (e i)) (E (e i))) =
      finsetBoxFold Finset.univ fun α ↦ w.toRationalShuktaData.specialFiberDigitFiltration P n (a α) (E α) :=
  w.toRationalShuktaData.special_fiber_box_sum_eq_full P n a ha E hE s e he ha0

open PrimeWeightDistribution
open PrimeWeightDistribution.HasSmallExceptionalPrimeWeight (exceptional_bound_of_comparison)

private theorem ratio_bound {G e : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1)
    (c : ℝ) (i j : ℕ) (hsize : i ≤ 18 ∧ j ≤ 20 ∧ c ≤ 10000) :
    c * G ^ i / e ^ j ≤ (G / e) ^ 20 := by
  obtain ⟨hi, hj, hc⟩ := hsize
  have h : 1 ≤ G := by linarith
  rw [div_pow]
  refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_of_le_one he.le he1 hj)
  rw [show G ^ 20 = G ^ 2 * G ^ 18 by ring]
  have : c ≤ G ^ 2 := by nlinarith
  gcongr

section
variable {sc : DigitApproximationScales}

private theorem mismatch_prob_le_add_change_prob {β γ : Type} (E : DigitSampleSpace → β) (f : γ → β) (V V' : DigitSampleSpace → γ) :
    uniformEventProb (fun o ↦ E o ≠ f (V' o)) ≤ uniformEventProb (fun o ↦ E o ≠ f (V o)) + uniformEventProb (fun o ↦ V o ≠ V' o) := by
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (measureReal_union_le _ _)
  grind

open Real in
/-- Under the supported reindexing and scale bounds, a box sum of digit pattern lifts is a near minimizer for the target profile family. -/
theorem ShuktaAnalyticData.near_minimizer_of_digit_lift_box_sum {ν : Type} [Fintype ν] [DecidableEq ν] {ι : Type} (s : Finset ι) {N : ℕ}
    (hs : s.card ≤ N) (hN : 1 ≤ N) (e : ι → ν × (L ≃ₐ[ℚ] L)) (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j)
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0)
    (ha : ∀ α, IsBoundedDecreasingDigitProfile sc.n (a α)) {q : ι → ℕ} [∀ i, NeZero (q i)] {G₀ e₀ ε₀ : ℝ}
    (J : ∀ i, w.DigitPatternLiftFamily sc.ω (e i).2 (q i) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀) (hω : w.HasFiniteSupportBound sc.ω)
    (hε₀ : 0 ≤ ε₀) (Z : ∀ i, DigitSampleSpace → modularBasisCoordinates w.D (q i)) (integerNodeProjectiveConv : ∀ i ∈ s, IsLocallyUniform (Z i)) (V : ν → DigitSampleSpace → 𝓞 L)
    (hV : ∀ i ∈ s, V (e i).1 = w.liftBasisVariable 1 (Z i)) (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ 1 / 10)
    (hBasisEmbeddingOrPos : 60 * N * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀) (hLogInitialComplexityOverError : log (G₀ / e₀) ≤ sc.T)
    (hN' : (N : ℝ) ≤ exp sc.T) (hG : 50 * w.fieldConstant * (N : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.HasCenteredDigitBoxLift sc a V (finsetBoxFold s fun i => (J i).Y (Z i)) := open Finset Fintype MatrixDefectCalculus in by
  rename_i h _
  clear h
  classical
  have hT := sc.hundred_le_scale
  have hTG := sc.scale_le_size_bound
  have hep := sc.entropy_drop_pos
  have he1 : sc.e ≤ 1 / 100 := sc.error_le_scale_bound.trans (by
    bound)
  have hdc := w.card_basis_index_le_field_constant
  have hCardPos : (1 : ℝ) ≤ card w.D := mod_cast w.one_le_card_basis_index
  have hc1 := hCardPos.trans hdc
  have hNreal : (1 : ℝ) ≤ N := mod_cast hN
  have hBaseErrorLeOne : e₀ ≤ 1 := by nlinarith
  set S := (N : ℝ) * (G₀ + 2) with hScaleSumDef
  have hS : 1 ≤ S := by bound
  set t := log (2 * S / e₀)
  obtain ⟨ht, hL⟩ := DivisibilityBounds.log_cost_le_four_mul_scale hNreal hT hG₀ he₀
    hLogInitialComplexityOverError hN' (c := 6) (by norm_num) (by norm_num)
    (show 1 ≤ 2 * S / e₀ by rw [le_div_iff₀ he₀]
                            linarith) (by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ he₀.le
      nlinarith)
  set H := N * G₀ + w.fieldConstant * N * S * t
  obtain ⟨-, hS', h0, hh, -⟩ := DivisibilityBounds.scaledShiftCols
    hCardPos hdc hNreal hT hG₀ ht hL ht hL
  set G := sc.G
  have hGridDegreeBoundLeG : H ≤ G := by linarith
  have hA : (N : ℝ) * G₀ ≤ w.fieldConstant * N ^ 2 * sc.T * G₀ := by
    have h : 1 ≤ w.fieldConstant * N * sc.T := by bound
    linarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (N : ℝ) * G₀)]
  have hRadiusLeG : 2 * S ≤ G := by linarith
  have hdG : (card w.D : ℝ) ≤ G := by
    have h : 1 ≤ (N : ℝ) ^ 2 * sc.T * G₀ := by bound
    linarith [mul_le_mul_of_nonneg_left h (zero_le_one.trans hc1)]
  have hSG : S ≤ G := by linarith
  have hNG : (N : ℝ) ≤ G := by nlinarith
  have hG0 : 0 < G := by linarith
  have hLambdaComparison : (card w.D : ℝ) * (8 * S * N ^ 3 * H) / (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    calc _ ≤ G * (8 * G * G ^ 3 * G) / (sc.e / 2) ^ 3 := by gcongr
         _ = 64 * G ^ 6 / sc.e ^ 3 := by ring

         _ ≤ _ := (ratio_bound (hT.trans hTG) hep (by linarith) 64 6 3 (by norm_num)).trans sc.weight_normalizer_ge_error_ratio
  have hMean i hi := ((J i).replication_bound _ (integerNodeProjectiveConv i hi)).slopeMoment
  obtain ⟨hBaseWeightsAdmissible, hReduction⟩ := w.nearby_rat_and_reduction_weighted_sum s hs hN (fun i ↦ (J i).Y (Z i)) (fun _ ↦ 1) sc.ω hω
    hMean (fun i hi ↦ (J i).approx _ (integerNodeProjectiveConv i hi)) (fun _ _ ↦ le_rfl) hG₀
    (by linarith) he₀ hBaseErrorLeOne (by positivity) hScaleSumDef hLambdaComparison
  simp at hBaseWeightsAdmissible hReduction
  refine ⟨w.special_fiber_digit_sum_reindex s _ hMean,
    HasNearbyRationalFiltration.mono w hBaseWeightsAdmissible
 hRadiusLeG

 hGridDegreeBoundLeG (by linarith), ?_⟩
  have hNames := sc.ω.exceptional_weight_finset_forall s (fun _ ↦ ε₀) _ fun i hi ↦ (J i).names (Z i) (integerNodeProjectiveConv i hi)
  simp at hNames
  have hsN : (s.card : ℝ) ≤ N := mod_cast hs
  refine HasSmallExceptionalPrimeWeight.mono sc.ω (exceptional_bound_of_comparison sc.ω hNames hReduction) (by nlinarith) ?_

  rintro P _ ⟨hn, hm⟩ E hE
  refine (congrArg (dist _) (w.special_fiber_box_sum_eq_full P sc.n a ha E hE.1 s e he ha0).symm).trans_le ?_

  refine (dist_triangle _ _ _).trans ((add_le_add hm (dist_finset_box_fold_le_sum (X := (w.A.res P).M.F) _ _ _)).trans ?_)
  have hs' := sum_le_sum (s := s) fun i hi ↦  hn i hi (E (e i)) ⟨uniform_coordinate_of_joint_uniform hE.1 (e i), by
    convert hV i hi ▸ hE.2 (e i).1 (e i).2 using 4 with o
    exact congrArg (w.readIndexedCoordinate P sc.n) (w.lift_basis_variable_eq_galois_smul (e i).2 (Z i) o)⟩
  simp at hs'
  nlinarith

theorem ShuktaAnalyticData.HasCenteredDigitBoxLift.dist_le_of_near_minimizers {ν : Type} [Fintype ν] [DecidableEq ν]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {V V' : ν → DigitSampleSpace → 𝓞 L} {x x' : w.W.M.F}
    (h : w.HasCenteredDigitBoxLift sc a V x) (h' : w.HasCenteredDigitBoxLift sc a V' x') (hω : w.HasFiniteSupportBound sc.ω) (hc : w.fieldConstant ≤ sc.T)
    (hReferenceConvolutionIdentity : ∀ α, uniformEventProb (fun o ↦ V α o ≠ V' α o) ≤ sc.τ / 2)
    (prime_power_error_le_tau_eighth : ∀ P ∈ sc.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → DigitSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.IsApproximateGaloisResidueFamily P sc.n (sc.τ / 4) E V) :
    dist x x' ≤ 20 * sc.e := by
  obtain ⟨-, hA, hM⟩ := h
  obtain ⟨-, hA', hM'⟩ := h'
  have hτ := sc.mismatch_tolerance_pos
  have he := sc.entropy_drop_pos
  have hT := sc.hundred_le_scale
  have hG := hT.trans sc.scale_le_size_bound
  set G := sc.G
  set e := sc.e
  have key : sc.ω.HasSmallExceptionalPrimeWeight (1 / 10 + 1 / 10) fun P ↦ dist (w.reducedSubspaceHom P x) (w.reducedSubspaceHom P x') ≤ e + e := by
    refine HasSmallExceptionalPrimeWeight.mono sc.ω (exceptional_bound_of_comparison sc.ω hM hM') le_rfl ?_
    rintro P hP ⟨hx, hx'⟩
    obtain ⟨E, hJointUniformResidues, hJointInputFactorization⟩ := prime_power_error_le_tau_eighth P hP

    exact (dist_triangle_right _ _ _).trans (add_le_add (hx E ⟨hJointUniformResidues, fun α τ' ↦ (hJointInputFactorization α τ').trans (by linarith)⟩) (hx' E ⟨hJointUniformResidues, fun α τ' ↦
      (mismatch_prob_le_add_change_prob (E (α, τ')) (fun v ↦ w.readIndexedCoordinate P sc.n (τ' • v)) (V α) (V' α)).trans
        (by linarith [hJointInputFactorization α τ', hReferenceConvolutionIdentity α])⟩))
  have hS : G + 2 * (e / 4) ≤ G + e / 2 := by linarith
  have hS0 : 0 < G + e / 2 := by linarith
  have : (Fintype.card w.D : ℝ) *
        (G + G + w.fieldConstant * (G + e / 2) * (2 * (G + e / 2) / (e / 4))) /
        (18 * e ^ 2 / (G + e / 2) * sc.ω.Λ) < 4 / 5 := by
    have he1 := sc.error_le_scale_bound.trans (by rw [div_le_one (by linarith)]
                                                  linarith)
    have hc' := hc.trans sc.scale_le_size_bound
    have hd := w.card_basis_index_le_field_constant.trans hc'
    have hc0 := (Nat.cast_nonneg _).trans w.card_basis_index_le_field_constant
    have hL := sc.weight_normalizer_ge_error_ratio
    have h0 := (by positivity : 0 < (G / e)^20).trans_le hL
    field_simp
    have heG : e ≤ G := by linarith
    have heG2 : e ≤ G ^ 2 := by nlinarith
    refine lt_of_le_of_lt (b := G * (G * 2 + G) * (G * (1+1) * G ^ 2 * 2 + G * (G * 2 + G) ^ 2 * 4) * 5) (by gcongr) ?_
    linarith [(div_le_iff₀ (by positivity)).mp ((ratio_bound hG he he1 100 5 3 (by norm_num)).trans hL), pow_pos (by linarith : 0 < G) 5]
  have hd := w.dist_le_of_most_reductions_close hA hA' (by positivity) hS hS (div_pos (by positivity : 0 < 18 * e ^ 2) hS0) sc.ω hω key
    (by linarith)
  rw [show 8 * (G + e / 2) * (18 * e ^ 2 / (G + e / 2)) = (12 * e) ^ 2 by

    grind, Real.sqrt_sq] at hd <;> linarith

end

namespace MatrixDefectCalculus

private theorem dist_fold_le {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {ι : Type}
    (l : List ι) (a b : ι → X) (f : ι → ℝ) (c d : ℝ) (h : ∀ i ∈ l, dist (a i) (b i) ≤ f i * c + d) :
    dist ((l.map a).foldr (· ⊞₂ ·) 0) ((l.map b).foldr (· ⊞₂ ·) 0) ≤ (l.map f).sum * c + l.length * d := by
  induction l <;> simp
  grind [dist_box_le_sum_dist]

/-- A fold of centered rational approximants admits controlled rational approximation and commutes approximately with reduction outside a small exceptional prime weight. -/
theorem box_fold_rational_and_reduction_bound {ι : Type} (l : List ι) {N : ℕ} (hl : l.length ≤ N) (hN : 1 ≤ N)
    (x : ι → w.W.M.F) (f : ι → ℝ) (ω : PrimeWeightDistribution) (hω : w.HasFiniteSupportBound ω) {R B δ ε S : ℝ}
    (hx : ∀ i ∈ l, w.HasNearbyRationalFiltration (x i) R B (f i))
    (hR : 1 ≤ R) (hB : 0 ≤ B) (hδ : 0 < δ) (hBaseErrorLeOne : δ ≤ 1) (hε : 0 < ε) (hS : S = N * (R + 2))
    (hΛ : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * B + w.fieldConstant * N * S * Real.log (2 * S / δ))) /
      ε ^ 3 ≤ ω.Λ) :
    w.HasNearbyRationalFiltration ((l.map x).foldr (· ⊞₂ ·) 0) (2 * S) (N * B + w.fieldConstant * N * S * Real.log (2 * S / δ))
        ((l.map f).sum + 20 * N * δ) ∧
      ω.HasSmallExceptionalPrimeWeight ε fun P ↦ dist (w.reducedSubspaceHom P ((l.map x).foldr (· ⊞₂ ·) 0))
        ((l.map fun i ↦  w.reducedSubspaceHom P (x i)).foldr (· ⊞₂ ·) 0) ≤ 2 * (l.map f).sum + 20 * N * δ + ε := open Real in by
  set K := ε ^ 2 / (8 * S * N ^ 2)
  set H := (N : ℝ) * B + w.fieldConstant * N * S * log (2 * S / δ)
  set m := w.fieldConstant * S * log (2 * S / δ)
  have hN1 : (1 : ℝ) ≤ N := mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hS0 := hS.symm ▸ one_le_mul_of_one_le_of_one_le hN1 (by linarith)
  have hRad : 0 ≤ R + 2 * δ := by positivity
  have hRadius : (N : ℝ) * (R + 2 * δ) ≤ S := by simp_all
  have hK : 0 < K := by positivity
  have hc := (Nat.cast_nonneg _).trans w.card_basis_index_le_field_constant
  have hm0 : 0 ≤ m := mul_nonneg (by positivity) (log_nonneg ((le_div_iff₀ hδ).2 (by linarith)))
  have hH : H = N * (B + m) := by linarith
  have hH0 : 0 ≤ H := by nlinarith
  choose! z hgen hgrid hdeg hdist hmean using fun i hi ↦ w.exists_grid_approx_of_nearby_rat (hx i hi) hδ
  have hcard : (l.length : ℝ) ≤ N := mod_cast hl
  have hle := mul_le_mul_of_nonneg_right hcard hδ.le
  have hNe := mul_nonneg hNpos.le hδ.le
  obtain ⟨hfin, hg, hd, ha, -, hfold⟩ := w.fold_box_grid_approximation_bounds ω hω z z (e₀ := δ) hδ (by linarith) hRad hRadius hK rfl hH.ge l hl
    fun i hi ↦  ⟨hgen i hi, hgrid i hi, hdeg i hi, hmean i hi, by rw [dist_self]
                                                                  linarith⟩
  have hxz := dist_fold_le l z x f 1 (2 * δ) fun i hi ↦  by simp_all
  refine ⟨⟨_, (Ext.IsRat.centerBySlopeMoment hfin hg.2).mono ?_ ?_, ?_⟩, ?_⟩
  · nlinarith
  · nlinarith
  · refine (dist_triangle _ _ _).trans ((add_le_add (b := l.length * (2 * δ)) ?_ hxz).trans ?_)
    · rw [DigitWindowLifts.dist_centered_eq_abs_mean (by exact w.W.mass)]
      simp_all
    linarith
  · have hSqrt : √(8 * S * K) = ε / N := by
      rw [show 8 * S * K = (ε / N) ^ 2 by grind]
      exact sqrt_sq (by positivity)
    have hp := ω.prime_weight_normalizer_pos
    refine HasSmallExceptionalPrimeWeight.mono ω hfold ?_ fun P _ hP ↦ ?_
    · refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
      unfold K
      field_simp
      linarith [(div_le_iff₀ (pow_pos hε 3)).mp hΛ]
    · have h4 := mul_div_cancel₀ ε hNpos.ne' ▸ mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ ε / N)
      exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add ((w.dist_reduced_subspace_hom_le_dist P _ _).trans ((dist_comm _ _).trans_le hxz)) (hSqrt ▸ hP)) (dist_fold_le l (fun i ↦ w.reducedSubspaceHom P (z i)) (fun i ↦ w.reducedSubspaceHom P (x i)) f 1 (2 * δ) fun i hi ↦ by simpa using (w.dist_reduced_subspace_hom_le_dist P _ _).trans (hdist i hi))).trans (by linarith))

theorem special_fiber_digit_zero_profile (weightOffset : ShuktaAnalysis.ShuktaAnalyticData) (P : Nat.Primes) (n : ℕ) {E : DigitSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hE : IsLocallyUniform E) : weightOffset.specialFiberDigitFiltration P n 0 E = 0 := open ShuktaAnalysis in by
  unfold ShuktaAnalyticData.specialFiberDigitFiltration
  split
  · rw [Cone.assemble_prime_power_zero_profile _ hE, Core.core_map_zero]
  simp

end MatrixDefectCalculus

namespace ShuktaAnalyticData

open Finset in
private theorem box_fold_filter_eq_of_zero_off {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] {σ : Type} [Fintype σ]
    (u : σ → X) (q : σ → Bool) (hu : ∀ i, q i = false → u i = 0) :
    finsetBoxFold univ u = ((univ.toList.filter q).map u).foldr (· ⊞₂ ·) 0 := by
  unfold finsetBoxFold
  induction (univ : Finset σ).toList <;> simp_all [List.filter_cons]
  split <;> simp_all

private theorem length_filter_to_list_eq_card {σ : Type} [DecidableEq σ] (s : Finset σ) (q : σ → Bool) :
    (s.toList.filter q).length = (s.filter fun i ↦ q i).card := open List in by
  rw [← toFinset_card_of_nodup (s.nodup_toList.filter q), toFinset_filter, Finset.toList_toFinset]

open Classical in
/-- Forms the box sum of the supported projective pair realizations for a single component over all automorphisms. -/
def projectiveComponentBoxSum {sc' : DigitApproximationScales} {ν : Type} {coordinateModuli : ν → ℕ} [∀ γ, NeZero (coordinateModuli γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (restrictWitnessToImage : Finset (ν × (L ≃ₐ[ℚ] L)))
    (J : ∀ i : restrictWitnessToImage, w.HasApproximateProjectivePair sc' i.1.2 (coordinateModuli i.1.1) (a i.1)) (γ : ν) (X : DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) : w.W.M.F :=
  finsetBoxFold Finset.univ fun τ' ↦ if h : (γ, τ') ∈ restrictWitnessToImage then (J ⟨(γ, τ'), h⟩).Y X else 0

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
    w.HasCenteredDigitBoxLift sc a (fun γ ↦ w.liftBasisVariable 1 (X γ)) (finsetBoxFold Finset.univ fun γ ↦ w.projectiveComponentBoxSum restrictWitnessToImage J γ (X γ))  := open Finset ShuktaAnalysis RationalFiltrations HasSmallExceptionalPrimeWeight Cone List ShuktaAnalyticData MatrixDefectCalculus in by
  classical
  obtain ⟨ω', n', T', e', τ, G', lo', Y', hInnerWeightCondition, hInnerPrimeDepthBound, hInnerScaleDepthCondition, hT', hInnerCapacityLower, he'0, hTotalErrorLeOne⟩ := sc'
  simp only at *
  subst hSamePrimeWeights hn hτ
  set N := restrictWitnessToImage.card with hCard
  have hT := sc.hundred_le_scale
  have hTG := sc.scale_le_size_bound
  have hep := sc.entropy_drop_pos
  have hG1 : (1 : ℝ) ≤ G' := by linarith
  have hInnerErrorLeOne := hTotalErrorLeOne.trans (by rw [div_le_one (by linarith)]
                                                      linarith)
  let y := fun γ τ ↦
    if h : (γ, τ) ∈ restrictWitnessToImage then (J ⟨(γ, τ), h⟩).Y (X γ) else 0
  -- Filtering preserves the order used by finsetBoxFold in both sums.
  let fiber := fun γ ↦
    univ.toList.filter fun τ ↦ decide ((γ, τ) ∈ restrictWitnessToImage)
  let rows := univ.toList.filter fun γ ↦ decide (∃ τ, (γ, τ) ∈ restrictWitnessToImage)
  let realizedComponents := fun γ ↦ w.projectiveComponentBoxSum restrictWitnessToImage J γ (X γ)
  have hMem γ τ (h : τ ∈ fiber γ) : (γ, τ) ∈ restrictWitnessToImage := by aesop
  have hFold (γ) : realizedComponents γ = ((fiber γ).map (y γ)).foldr (· ⊞₂ ·) 0 :=
    Eq.trans (by simp only [realizedComponents, projectiveComponentBoxSum, y]) (box_fold_filter_eq_of_zero_off (y γ) _ fun τ h ↦ dite_eq_right (by simpa using h))
  have hout : finsetBoxFold univ realizedComponents = (rows.map realizedComponents).foldr (· ⊞₂ ·) 0 :=
    box_fold_filter_eq_of_zero_off realizedComponents _ fun γ hγ ↦ by simp_all [show fiber γ = [] by aesop]
  have hMean := (admissible_box_fold _ hb univ.toList).slopeMoment
  rcases Nat.eq_zero_or_pos N with hN0 | hN1
  · have hSupport : restrictWitnessToImage = ∅ := by aesop
    rw [hout, show rows = [] by aesop, map_nil, foldr_nil]
    have hg0 : 0 ≤ sc.G := by linarith
    refine ⟨ValuedFiltration.slope_moment_zero, ⟨0, mono inducedConstruction hg0 hg0,
      (dist_self _).trans_le hep.le⟩, ?_⟩
    refine mono sc.ω
      (sc.ω.exceptional_weight_zero_of_support fun P _ E hE ↦ ?_) (by norm_num) fun P _ h ↦ h
    have hb := w.special_fiber_box_sum_eq_full P sc.n a hs E (by convert hE.1) ∅ id
      (by simp) (fun α _ ↦  ha0 α (by simp_all))
    rw [w.reduced_subspace_hom_zero]
    refine Eq.trans_le ?_ hep.le
    aesop
  have hNreal : (1 : ℝ) ≤ N := mod_cast hN1
  have hNpos : (0 : ℝ) < N := by linarith
  obtain ⟨hCost, hOuterAggregationBudget, hInnerPrimeBudget, hOuterRadiusLeCapacity, hOuterComplexityLeCapacity⟩ :=
    iterated_box_budget_bounds (mod_cast w.one_le_card_basis_index) w.card_basis_index_le_field_constant hNreal hT hTG hep sc.error_le_scale_bound sc.weight_normalizer_ge_error_ratio hG1 he'0 hInnerErrorLeOne hRepresentationEq hN hG
  have htotal : ∑ γ, (fiber γ).length = N := by
    have ht : ∑ i : ν × (L ≃ₐ[ℚ] L), (if i ∈ restrictWitnessToImage then 1 else 0) = N := by
      simp_all
    rw [← ht, Fintype.sum_prod_type]
    refine sum_congr rfl fun γ _ ↦ ?_
    rw [length_filter_to_list_eq_card, card_filter]
    simp
  have hLength (γ) : (fiber γ).length ≤ N := htotal ▸ single_le_sum (fun i _ ↦ Nat.zero_le (fiber i).length) (mem_univ γ)
  have hRows : rows.length ≤ N := by
    rw [length_filter_to_list_eq_card]
    refine le_trans (card_le_card ?_) (card_image_le (f := Prod.fst))
    intro γ hγ
    simp_all
  have hd : rows.Nodup := (nodup_toList _).filter _
  have hsum : (rows.map fun γ ↦  ((fiber γ).length : ℝ)).sum ≤ N := by
    rw [← sum_toFinset _ hd, ← htotal, Nat.cast_sum]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ Nat.cast_nonneg _
  have hRowCount : (rows.length : ℝ) ≤ N := mod_cast hRows
  -- Apply the same reduction bound within each fiber and across the nonempty fibers.
  have hinner (γ : ν) := box_fold_rational_and_reduction_bound w (fiber γ) (hLength γ) hN1 (y γ) (fun _ ↦ e') sc.ω hω
      (fun τ h ↦  by simp only [y, dite_eq_left (hMem γ τ h)]
                     exact (J _).approx _ (hX γ))
      hG1 (by linarith) (div_pos he'0 hNpos) (by bound) (by positivity) rfl hOuterAggregationBudget
  simp only [map_const', sum_replicate, nsmul_eq_mul, ← hFold] at hinner
  let f := fun γ ↦ ((fiber γ).length : ℝ) * e' + 20 * N * (e' / N)
  obtain ⟨hRat, hReduction⟩ := box_fold_rational_and_reduction_bound w rows hRows hN1 realizedComponents f sc.ω hω
    (fun γ _ ↦  (hinner γ).1) (by nlinarith) hCost he'0 hInnerErrorLeOne (by positivity) rfl hInnerPrimeBudget
  have hCancel : 20 * (N : ℝ) * (e' / N) = 20 * e' := by field_simp
  have hTotalError := mul_le_mul_of_nonneg_right hsum he'0.le
  have hLenError := mul_le_mul_of_nonneg_right hRowCount he'0.le
  have hq : (rows.length : ℝ) * (sc.e / (4 * N)) ≤ sc.e / 4 :=
    (mul_le_mul_of_nonneg_right hRowCount (by positivity)).trans_eq (by field_simp)
  refine ⟨hMean, ?_, ?_⟩
  · rw [hout]
    refine HasNearbyRationalFiltration.mono w hRat (by linarith) hOuterComplexityLeCapacity ?_
    simp only [f, sum_map_add, sum_map_mul_right, map_const', sum_replicate, nsmul_eq_mul, hCancel]
    nlinarith
  have hNames := sc.ω.exceptional_weight_finset_forall univ (fun _ ↦ e')
    _ fun i _ ↦ (J i).names (X i.1.1) (hX _)
  simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, ← hCard] at hNames
  have hExceptions := sc.ω.exceptional_weight_finset_forall rows.toFinset (fun _ ↦ sc.e / (4 * N))
    _ fun γ _ ↦ (hinner γ).2
  simp only [sum_const, nsmul_eq_mul, toFinset_card_of_nodup hd] at hExceptions
  refine mono sc.ω
    (exceptional_bound_of_comparison sc.ω (exceptional_bound_of_comparison sc.ω hNames hExceptions) hReduction) (by linarith) ?_
  rintro P hP ⟨⟨hn, hi⟩, hm⟩ E hE
  have hJoint : IsLocallyUniform fun o i ↦  E i o := by convert hE.1
  have hUniform := uniform_coordinate_of_joint_uniform hJoint
  let c := fun γ τ ↦
    w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (a (γ, τ)) (E (γ, τ))
  let part γ := ((fiber γ).map (c γ)).foldr (· ⊞₂ ·) 0
  rw [hout]
  have hFlatten : (finsetBoxFold univ fun γ ↦ finsetBoxFold univ fun τ ↦
      w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (a (γ, τ)) (E (γ, τ))) =
      finsetBoxFold univ fun i ↦  w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (a i) (E i) := by
    have h7 := sc.ω.seven_le_supported_prime P hP
    obtain ⟨K, hK, hmem, -⟩ := exists_flat_cone_of_indep_family (joint_uniform_implies_independent hJoint)
      (x := fun i ↦  assemblePrimePowerDigitFiltration (w.toRationalShuktaData.sys P h7) sc.n (a i) (E i)) fun i ↦  by
        let r := prime_power_digit_replication_family (w.toRationalShuktaData.sys P h7) (hs i)
        exact ⟨r.replication_bound _ (hUniform i), r.eqv.idempotent_fixes_image (hUniform i)⟩
    simp only [specialFiberDigitFiltration, dite_eq_left h7,
      ← Core.level_slice_finset_box_sum (w.toRationalShuktaData.core P)]
    rw [← FlatDigitConvolution.finset_box_product_flat hK univ univ hmem,
      univ_product_univ]
  have hcone : (finsetBoxFold univ fun γ ↦  finsetBoxFold univ (c γ)) = (rows.map part).foldr (· ⊞₂ ·) 0 := by
    trans finsetBoxFold univ part
    · refine congrArg (finsetBoxFold univ) (funext fun γ ↦ box_fold_filter_eq_of_zero_off (c γ) _ fun τ h ↦ ?_)
      unfold c
      exact ha0 _ (by simpa using h) ▸ special_fiber_digit_zero_profile _ _ _ (hUniform _)
    · exact box_fold_filter_eq_of_zero_off part _ fun γ hγ ↦ by simp [part, show fiber γ = [] by aesop]
  refine (congrArg (dist _) (hFlatten.symm.trans hcone)).trans_le ?_
  have hA := dist_fold_le rows (fun γ ↦ w.reducedSubspaceHom P (realizedComponents γ))
    part (fun γ ↦ ((fiber γ).length : ℝ))
    (3 * e') (20 * e' + sc.e / (4 * N)) fun γ hγ ↦ by
      have hh := dist_fold_le (fiber γ) (fun τ ↦ w.reducedSubspaceHom P (y γ τ))
        (c γ) (fun _ ↦  0) 0 e' fun τ hτ ↦ by
          have hl := hMem γ τ hτ
          unfold y c
          rw [dite_eq_left hl, zero_mul, zero_add]
          refine hn ⟨(γ, τ), hl⟩ (mem_univ _) (E (γ, τ)) ⟨hUniform (γ, τ), ?_⟩
          convert hE.2 γ τ using 4 with o
          exact congrArg (w.readIndexedCoordinate P sc.n) (w.lift_basis_variable_eq_galois_smul τ (X γ) o)
      exact (dist_triangle _ _ _).trans ((add_le_add (hi γ (mem_toFinset.2 hγ)) hh).trans (by linarith))
  refine (dist_triangle _ _ _).trans ((add_le_add hm hA).trans ?_)
  simp only [f, sum_map_add, sum_map_mul_right, map_const', sum_replicate, nsmul_eq_mul, hCancel]
  linarith

end ShuktaAnalyticData

namespace FrobeniusPairingEstimates

variable (h : NumberFieldLocalShuktaData L)

theorem block_top_and_opposite (B : DigitBlock) : ValuedFiltration.IsOppositeFiltration (B.top h.W) (B.negateInput h.W) :=
  B.opposite_pairs

theorem block_compatible_of_finite_support (B : DigitBlock) {y : h.W.M.F} (hy : B.IsFinitelySupportedSubspace y) : ValuedFiltration.IsSplitAlongFiltration (B.top h.W) (B.negateInput h.W) y := by
  have := h.toExt.extended_filtered_system_is_dense
  exact (block_top_and_opposite h B).is_split_along_iff_flat_locus.2 (FiniteDigitModels.partition_compatible_of_disjoint hy)

open DigitBlock in
theorem embedded_off_residue_pair_compatible (B : DigitBlock) {y : h.W.M.F} (hy : IsNonpositiveOnFixedPoints y) (hoff : B.IsOffDivisor h.W y) :
    ValuedFiltration.IsSplitAlongFiltration (B.top h.W) (B.negateInput h.W) y ∧ conePairing (B.top h.W) y = 0 ∧ conePairing (B.negateInput h.W) y = 0 := by
  have := h.toExt.extended_filtered_system_is_dense
  exact away_compatible_with_opposite (block_top_and_opposite h B) ⟨B.replication_bound.1, B.finitely_supported_top.1⟩
    ⟨B.replication_bound.2, B.finitely_supported_top.2⟩ hoff

open ValuedFiltration in
theorem block_compatible_box_add (B : DigitBlock) {y y' : h.W.M.F} (hy : IsSplitAlongFiltration (B.top h.W) (B.negateInput h.W) y)
    (hy' : IsSplitAlongFiltration (B.top h.W) (B.negateInput h.W) y') : IsSplitAlongFiltration (B.top h.W) (B.negateInput h.W) (y ⊞₂ y') :=
  (block_top_and_opposite h B).is_split_along_box hy hy'

open ValuedFiltration in
theorem scaled_opposite_block_compatible (B : DigitBlock) {c : ℝ≥0} (hc : c ≠ 0) {y : h.W.M.F}
    (hy : IsSplitAlongFiltration (B.top h.W) (B.negateInput h.W) y) :
    IsOppositeFiltration (c • B.top h.W) (c • B.negateInput h.W) ∧ IsSplitAlongFiltration (c • B.top h.W) (c • B.negateInput h.W) y :=
  ⟨(block_top_and_opposite h B).smul c, (block_top_and_opposite h B).is_split_along_scale_pair hy c⟩

end FrobeniusPairingEstimates

namespace ProjectivePairAssembly

/-- The dimension-weighted matrix approximation cost is at most the twentieth power of the capacity to error ratio. -/
theorem matrix_cost_le_capacity_ratio_pow {d fieldConstant G e : ℝ} (hd : 1 ≤ d) (hBasisCardLeScaleG : d ≤ G) (hc1 : 1 ≤ fieldConstant) (hCompatX : fieldConstant ≤ G) (hG : 100 ≤ G)
    (he : 0 < e) (he1 : e ≤ 1) :
    d * (8 * (d * (G + 2)) * d ^ 3 * (d * G + fieldConstant * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e))) /
      e ^ 3 ≤ (G / e) ^ 20 := open Real in by
  have hS : d * (G + 2) ≤ 2 * G ^ 2 := by nlinarith
  have hL : 0 ≤ log (2 * (d * (G + 2)) / e) :=
    log_nonneg ((le_div_iff₀ he).mpr (by nlinarith))
  have hL' : log (2 * (d * (G + 2)) / e) ≤ 4 * G ^ 2 / e := (log_le_self (by positivity)).trans (by gcongr ?_ / _; linarith)
  have h : d * G ≤ G ^ 6 / e := by
    nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ G) (by decide : 2 ≤ 6), le_div_self (by positivity : 0 ≤ G ^ 6) he he1]
  calc _ ≤ G * (8 * (2 * G ^ 2) * G ^ 3 * (G ^ 6 / e + G * G * (2 * G ^ 2) * (4 * G ^ 2 / e))) / e ^ 3 := by gcongr
       _ = 144 * G ^ 12 / e ^ 4 := by ring
       _ ≤ _ := ratio_bound hG he he1 144 12 4 (by norm_num)

variable {sc : DigitApproximationScales} {ν : Type} {coordinateModuli : ν → ℕ} [∀ γ, NeZero (coordinateModuli γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (restrictWitnessToImage : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ restrictWitnessToImage, a i = 0)
    (J : ∀ i : restrictWitnessToImage, w.HasApproximateProjectivePair sc i.1.2 (coordinateModuli i.1.1) (a i.1)) (hc : w.fieldConstant ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)} (hX : IsLocallyUniform X)
include ha0 hc hX

include ho

open Classical ShuktaAnalyticData in
theorem projective_component_pairings :
    |conePairing (w.projectiveComponentBoxSum restrictWitnessToImage J γ X) (kernelPartitionFiltration w.W X) - galoisProfileMass sc a γ| ≤ o ∧
    ∀ B : DigitBlock, radialNorm (B.top w.W) ^ 2 ≤ sc.T ^ 2 →
      -galoisProfileMass sc a γ - o ≤ conePairing (w.projectiveComponentBoxSum restrictWitnessToImage J γ X) (B.negateInput w.W) := open Finset Fintype FrobeniusPairingEstimates in by
  let y := fun τ ↦ if h : (γ, τ) ∈ restrictWitnessToImage then (J ⟨(γ, τ), h⟩).Y X else 0
  set g := (card (L ≃ₐ[ℚ] L) : ℝ)
  have hg : 1 ≤ g := Nat.one_le_cast.mpr card_pos
  have he := sc.entropy_drop_pos
  have hT := sc.hundred_le_scale
  have hb : g * (100 * sc.e * sc.T ^ 2) ≤ o := by
    have h0 : 0 ≤ g * sc.e * sc.T ^ 2 := by positivity
    nlinarith
  rw [show w.projectiveComponentBoxSum restrictWitnessToImage J γ X = finsetBoxFold univ y from rfl, galoisProfileMass]
  constructor
  · obtain ⟨B, hB, -⟩ := hX.exists_lift_of_slice_tuple_mem_up (DigitProbability.indep_const_of_local hX.1)
    have ht : kernelPartitionFiltration w.W X = B.top w.W := by
      unfold kernelPartitionFiltration DigitBlock.top
      rw [hB]
    have hp := block_top_and_opposite w.toNumberFieldLocalShuktaData B
    have hz := (hp.is_split_along_iff_pairing_sum_zero 0).2 (by simp)
    have hs := relation_finset_box_fold (s := univ) (u := y) (c := fun τ ↦ conePairing (B.top w.W) (y τ))
      (r := fun z a ↦ conePairing (B.top w.W) z = a ∧ ValuedFiltration.IsSplitAlongFiltration (B.top w.W) (B.negateInput w.W) z)
      ⟨by simp, hz⟩ (fun x a z b hx hy ↦ ⟨by rw [hp.pairing_box_eq_add_of_flat_locus hx.2 hy.2, hx.1, hy.1],
        hp.is_split_along_box hx.2 hy.2⟩) fun τ _ ↦ by
        refine ⟨rfl, ?_⟩
        unfold y
        split
        next h =>
          exact block_compatible_of_finite_support w.toNumberFieldLocalShuktaData B
            (((J ⟨(γ, τ), h⟩).fix X hX).on hB.ge)
        simp_all
    rw [ht, cone_pairing_comm, hs.1, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_card_nsmul _ _ (100 * sc.e * sc.T) ?_) ?_)
    · intro τ _
      rw [cone_pairing_comm, ← ht]
      unfold y
      split
      next h => exact HasApproximateProjectivePair.projective_dist_le_for_partition_box w (J ⟨(γ, τ), h⟩) hc hX
      next h => simp [ha0 _ h, logTotalValuation]
                positivity
    · rw [card_univ, nsmul_eq_mul]
      exact le_trans (by bound) hb
  · intro B hB
    rw [cone_pairing_comm]
    refine le_trans ?_ (pairing_finset_box_fold _ _ _)
    refine le_trans ?_ (sum_le_sum (f := fun τ ↦ -logTotalValuation sc.n (a (γ, τ)) - 100 * sc.e * sc.T ^ 2) ?_)
    · rw [sum_sub_distrib, sum_neg_distrib, sum_const, card_univ, nsmul_eq_mul]
      linarith
    · intro τ _
      rw [cone_pairing_comm]
      unfold y
      split
      next h => exact HasApproximateProjectivePair.projective_radius_sq_le_of_entropy w (J ⟨(γ, τ), h⟩) hc hX B hB
      next h => simp [ha0 _ h, logTotalValuation]
                positivity

theorem projective_component_norm_bounds (hSourceIndexRelation : o ≤ 1) :
    |radialNorm (w.projectiveComponentBoxSum restrictWitnessToImage J γ X) ^ 2 - ShuktaAnalyticData.galoisProfileEnergy sc a γ| ≤ o ∧
    radialNorm (w.projectiveComponentBoxSum restrictWitnessToImage J γ X) ^ 2 ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 := open Finset Real ShuktaAnalysis Fintype ShuktaAnalyticData RationalFiltrations in by
  classical
  set D := (card (L ≃ₐ[ℚ] L) : ℝ) with hD
  have hD1 : 1 ≤ D := Nat.one_le_cast.mpr card_pos
  have hAutomorphismCountEqBasisCount : card (L ≃ₐ[ℚ] L) = card w.D := by
    rw [← Nat.card_eq_fintype_card, w.card_basis_index_eq_finrank]
    exact IsGalois.card_aut_eq_finrank ℚ L
  have hk : D = card w.D := by
    rw [hD, hAutomorphismCountEqBasisCount]
  have he := sc.entropy_drop_pos
  have hT := sc.hundred_le_scale
  have hde : D * sc.e ≤ 1 / 2 := by
    have h1 : 1 ≤ D * sc.T ^ 2 := by nlinarith
    nlinarith
  have hY : 1 ≤ sc.Y := by linarith [sc.seven_le_upperY]
  by_cases h : ∃ τ, (γ, τ) ∈ restrictWitnessToImage
  swap
  · push Not at h
    have ho' := le_trans (by positivity) ho
    simp [projectiveComponentBoxSum, h, finset_box_sum_const_zero, galoisProfileEnergy, ha0 _ (h _), logProfilePairing]
    bound
  obtain ⟨τ, ht⟩ := h
  rw [hk] at hde
  have he1 := sc.error_le_scale_bound.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hω := (J ⟨(γ, τ), ht⟩).prime_support_in_coordinates
  have hCardPos : (1 : ℝ) ≤ card w.D := hk ▸ hD1
  have hdc := w.card_basis_index_le_field_constant
  have hFirstTermCompatible := sc.scale_le_size_bound
  have hτ := sc.mismatch_le_error_ratio_pow.trans
    (pow_le_one₀ (by positivity) ((div_le_one (by linarith : 0 < sc.T)).2 (by linarith)))
  let y := fun τ' ↦ if h : (γ, τ') ∈ restrictWitnessToImage then (J ⟨(γ, τ'), h⟩).Y X else 0
  have hGnonneg : 0 ≤ sc.G := by linarith
  have hx i : (y i).slopeMoment = 0 ∧ w.HasNearbyRationalFiltration (y i) sc.G sc.G sc.e := by
    unfold y
    split
    next h => exact ⟨((J ⟨(γ, i), h⟩).replication_bound X hX).slopeMoment, (J ⟨(γ, i), h⟩).approx X hX⟩
    exact ⟨ValuedFiltration.slope_moment_zero, 0,
      mono inducedConstruction hGnonneg hGnonneg,
      (dist_self _).trans_le he.le⟩
  have hΛ := matrix_cost_le_capacity_ratio_pow hCardPos (by linarith) (by linarith) (hc.trans hFirstTermCompatible)
    (by linarith) he (by linarith)
  obtain ⟨-, hcomm⟩ := w.nearby_rat_and_reduction_weighted_sum univ (N := card w.D)
    (by simp_all) w.one_le_card_basis_index y (fun _ ↦ 1) sc.ω hω (fun i _ ↦ (hx i).1) (fun i _ ↦ (hx i).2) (fun _ _ ↦ le_rfl)
    (by linarith) hGnonneg he (by linarith) he rfl (hΛ.trans sc.weight_normalizer_ge_error_ratio)
  let s := univ.filter fun τ ↦ (γ, τ) ∈ restrictWitnessToImage
  have hNames := sc.ω.exceptional_weight_finset_forall (univ : Finset s) (fun _ ↦ sc.e)
    _ fun τ _ ↦ (J ⟨(γ, τ.val), (mem_filter.mp τ.property).2⟩).names X hX
  have hPointwiseSquaredBound := exceptional_bound_of_comparison _ hNames hcomm
  obtain ⟨P, hSelectedWitnessCondition, hPrimePowerComparison, hPc⟩ := HasSmallExceptionalPrimeWeight.exists _ hPointwiseSquaredBound (by
    rw [sum_const, card_univ, card_coe, nsmul_eq_mul]
    have hle : (s.card : ℝ) ≤ card w.D := by
      rw [← hAutomorphismCountEqBasisCount]
      exact_mod_cast card_filter_le _ _
    nlinarith)
  simp at hPc
  have hPrimeInCoordinates := hω (mem_coe.2 hSelectedWitnessCondition)
  have hq0 : (0 : ℝ) < coordinateModuli γ := mod_cast NeZero.pos _
  have hmul : (card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ * coordinateModuli γ := by
    refine le_trans ?_ (J ⟨(γ, τ), ht⟩).hat
    have := (sc.has_bounded_filtration_support P hSelectedWitnessCondition).2
    bound
  have hPQ : (P : ℕ) ^ sc.n ≤ coordinateModuli γ := by
    exact_mod_cast (le_mul_of_one_le_left (by positivity) hCardPos).trans
      (hmul.trans (mul_le_of_le_one_left hq0.le hτ))
  obtain ⟨fiberCoords, hResidueApproxSpecification⟩ := w.exists_uniform_galois_digit_reductions hPrimeInCoordinates sc.n (q := fun _ : Unit ↦ coordinateModuli γ) (coordinateModuli γ) hPQ (fun _ ↦ le_rfl)
    (fun _ ↦ X) (DigitLiftEquivariance.uniform_unit_family hX)
  let E := fun τ' ↦ fiberCoords ((), τ')
  have hJointUniformResidues : IsLocallyUniform (fun o τ ↦ E τ o) :=
    uniform_family_comp_injective (E := fiberCoords) (i := fun τ ↦ ((), τ))
      (fun _ _ h ↦  congrArg Prod.snd h) (by convert hResidueApproxSpecification.1)
  have hu := hJointUniformResidues.trivialObject
  have hsum := dist_finset_box_fold_le_sum (X := (w.A.res P).M.F) univ
    (fun τ ↦ w.reducedSubspaceHom P (y τ))
    (fun τ ↦ w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (a (γ, τ)) (E τ))
  have hh : _ ≤ (card w.D : ℝ) * sc.e := hsum.trans (by
    rw [← hAutomorphismCountEqBasisCount, ← card_univ, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun τ _ ↦ ?_
    by_cases h : (γ, τ) ∈ restrictWitnessToImage
    · simp [y, dite_eq_left h]
      refine hPrimePowerComparison ⟨τ, mem_filter.mpr ⟨mem_univ _, h⟩⟩ (mem_univ _) (E τ) ⟨hu τ, ?_⟩
      have hh := hResidueApproxSpecification.2 () τ
      simp [← w.lift_basis_variable_eq_galois_smul] at hh
      refine hh.trans ((div_le_iff₀ hq0).mpr ?_)
      simp_all
    · simp [y, dite_eq_right h, w.reduced_subspace_hom_zero, ha0 _ h]
      rw [MatrixDefectCalculus.special_fiber_digit_zero_profile _ _ _ (hu τ)]
      exact (dist_self _).trans_le he.le)
  set c := radialNorm (finsetBoxFold univ fun τ ↦ w.toRationalShuktaData.specialFiberDigitFiltration P sc.n (a (γ, τ)) (E τ))
  set x := radialNorm (w.projectiveComponentBoxSum restrictWitnessToImage J γ X)
  have hd : |x - c| ≤ 100 * D * sc.e * sc.T := by
    simp only [x, c]
    rw [← (w.reduced_subspace_hom_mean_norm hPrimeInCoordinates (w.projectiveComponentBoxSum restrictWitnessToImage J γ X)).2]
    refine (DigitWindowLifts.abs_sub_radial_norm_le_dist _ _).trans ?_
    refine (dist_triangle _ _ _).trans ((add_le_add hPc hh).trans ?_)
    rw [hk]
    nlinarith [mul_le_mul_of_nonneg_right hT (by positivity : 0 ≤ (card w.D : ℝ) * sc.e)]
  clear he1 hCardPos hdc hFirstTermCompatible hτ hGnonneg hΛ hq0 hmul hPQ hh hPc hsum
  have h7 := sc.ω.seven_le_supported_prime P hSelectedWitnessCondition
  obtain ⟨hlo, hhi⟩ := sc.has_bounded_filtration_support P hSelectedWitnessCondition
  have hnl := mul_nonneg (Nat.cast_nonneg sc.n (α := ℝ)) (log_nonneg hY)
  have ha τ : IsBoundedDecreasingDigitProfile sc.n (a (γ, τ)) ∧
      (∀ m μ, a (γ, τ) m μ ≠ 0 → 1 < μ ∧ μ < sc.lo) ∧
      logProfilePairing sc.n (a (γ, τ)) (a (γ, τ)) ≤ sc.n * log sc.Y := by
    by_cases h : (γ, τ) ∈ restrictWitnessToImage
    · let Ji := J ⟨(γ, τ), h⟩
      exact ⟨Ji.prefixAggregate, Ji.supp, logProfilePairing_self_le_mul_log Ji.prefixAggregate.1 Ji.le_one hY
        fun m μ hm ↦ ⟨(Ji.supp m μ hm).1, (Ji.supp m μ hm).2.trans_le (hlo.trans hhi)⟩⟩
    · rw [ha0 _ h]
      exact ⟨bounded_decreasing_digit_profile_zero _, by simp, by simp_all [logProfilePairing]⟩
  have hc2 : c ^ 2 = galoisProfileEnergy sc a γ := open ShiftedLatticeFiltration Cone in by
    let S := w.toRationalShuktaData.sys P h7
    have hK i := S.small_bias_cone_is_flat (hu i)
    have hx i := prime_power_assembly_mem_cone S (E := E i) (ha i).1
    have h := (finset_box_independent_cones (joint_uniform_implies_independent hJointUniformResidues)
      (DigitProbability.indep_const_of_local hJointUniformResidues.1)
      (𝒦 := fun i ↦ {x | DigitFiltrationSynthesis.Cone (S.small_bias_family sc.n (E i)) x})
      (fun i ↦ ⟨(hK i).1.zero, (hK i).1.smul, (hK i).1.box⟩) (fun i ↦ (hK i).2) hx hx
      (zero_fixed_by_stabilizer _) (zero_fixed_by_stabilizer _)).2.2.1
    simp at h
    simp [c, ShuktaAnalyticData.specialFiberDigitFiltration, dite_eq_left h7,
      ← Core.level_slice_finset_box_sum (w.toRationalShuktaData.core P)]
    rw [((w.toRationalShuktaData.core P).core_map_preserves_pairing_norm _ 0).2, ← cone_pairing_self, h]
    exact sum_congr rfl fun i _ ↦ (pairing_assemble_prime_power S (ha i).1 (ha i).1 (hu i)).trans
      (coneDigitPairing_eq_logProfilePairing w.explicit_digit_interval_criteria hlo (ha i).2.1 (ha i).2.1)
  have hb : c ^ 2 ≤ D * (sc.n * log sc.Y) := by
    rw [hc2, hD, ← card_univ, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun τ _ ↦ (ha τ).2.2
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
    refine (mul_le_mul hxc hd (abs_nonneg _) (by positivity)).trans_eq ?_
    linarith
  rw [← hc2, ← hk]
  refine ⟨hsq, ?_⟩
  linarith [(abs_le.mp hsq).2, mul_le_mul_of_nonneg_right (by nlinarith : D ≤ 2 * D ^ 2) hnl]

end ProjectivePairAssembly

namespace ShuktaAnalyticData

open ProjectivePairAssembly in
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
  have hfm γ : galoisProfileMass sc a γ = galoisProfileMass sc' a γ := by grind [galoisProfileMass]
  have hfg γ : galoisProfileEnergy sc a γ = galoisProfileEnergy sc' a γ := by grind [galoisProfileEnergy]
  have hb γ X (hX : IsLocallyUniform X) :
      IsNonpositiveOnFixedPoints (w.projectiveComponentBoxSum restrictWitnessToImage J γ X) := by
    refine admissible_box_fold (h := w.toNumberFieldLocalShuktaData) _ (fun τ ↦ ?_) _
    split
    next h => exact (J ⟨(γ, τ), h⟩).replication_bound X hX
    simp [IsNonpositiveOnFixedPoints]
  refine ⟨⟨w.projectiveComponentBoxSum restrictWitnessToImage J,
            fun γ ↦ ?_,
            hb,
            fun γ X hX ↦ ?_,
            fun X hX ↦ w.near_minimizer_of_projective_parts hω restrictWitnessToImage ha0 hs J hSamePrimeWeights hn hτ hY hε he hRepresentationEq hN hG X hX fun γ ↦ hb γ _ (hX γ),
            fun γ X hX ↦ hfm γ ▸ (projective_component_pairings w restrictWitnessToImage ha0 J hc ho γ hX).1,
            fun γ X hX B hB ↦ hfm γ ▸ (projective_component_pairings w restrictWitnessToImage ha0 J hc ho γ hX).2 B
                (hB.trans (pow_le_pow_left₀ (by linarith [sc.hundred_le_scale]) hT 2)),
            fun γ X hX ↦ hfg γ ▸ (projective_component_norm_bounds w restrictWitnessToImage ha0 J hc ho γ hX hSourceIndexRelation).1,
            fun γ X hX ↦ hn ▸ hY ▸ (projective_component_norm_bounds w restrictWitnessToImage ha0 J hc ho γ hX hSourceIndexRelation).2⟩, fun γ X ↦ rfl,
    fun γ hγ ↦ ?_⟩
  · intro g E hE
    unfold projectiveComponentBoxSum
    rw [smul_finset_box_fold]
    congr 1
    funext τ'
    split_ifs with h
    · exact (J ⟨(γ, τ'), h⟩).eqv g E hE
    · exact digit_smul_zero g
  · refine (fixed_over_variable_is_closed_cone X).1.finsetBoxFold fun τ _ ↦ ?_
    split
    next h => exact (J ⟨(γ, τ), h⟩).fix X hX
    exact ShiftedLatticeFiltration.zero_fixed_by_stabilizer _
  · funext X
    simp [projectiveComponentBoxSum, hγ, finset_box_sum_const_zero]

open Classical in
/-- Extends the profile family along the component map at one automorphism and assigns zero at all other automorphisms. -/
def extendSingleAutomorphismProfiles {κ ν : Type} (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (componentProfiles : κ → ℕ → ℝ → ℝ≥0) :
    ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i ↦ if i.2 = σ then Function.extend pos componentProfiles 0 i.1 else 0

variable {w} in
def ApproximateProjectivePairFamily.IsDiscriminantCoprimePrime {projectiveScale : DigitApproximationScales} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ] {componentProfiles : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.ApproximateProjectivePairFamily projectiveScale σ κ componentProfiles β c) (sc : DigitApproximationScales) (o : ℝ) : Prop :=
  ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (coordinateModuli : ν → ℕ) [∀ γ, NeZero (coordinateModuli γ)] (pos : κ → ν),
    Function.Injective pos → ∀ hN : U.IsNonnegSquareIntegrable fun α ↦ coordinateModuli (pos α),
    ∃ Λ : w.GradedSubspaceFamily sc ν coordinateModuli (extendSingleAutomorphismProfiles pos σ componentProfiles) o,
      (∀ X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ), IsLocallyUniform (fun t α ↦ X (pos α) t) →
        Λ.toRealCoordinates X = U.projectiveFamilyBoxSum (fun α ↦ coordinateModuli (pos α)) hN fun α ↦ X (pos α)) ∧
      ∀ γ, γ ∉ Set.range pos → Λ.part γ = 0

open Fintype in
theorem ApproximateProjectivePairFamily.admissible_of_realization {sc projectiveScale : DigitApproximationScales} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
    {componentProfiles : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ} (U : w.ApproximateProjectivePairFamily projectiveScale σ κ componentProfiles β c) (hω : w.HasFiniteSupportBound sc.ω) (hc : w.fieldConstant ≤ projectiveScale.T)
    (hSamePrimeWeights : projectiveScale.ω = sc.ω) (hn : projectiveScale.n = sc.n) (hτ : projectiveScale.τ = sc.τ) (hY : projectiveScale.Y = sc.Y) (hT : sc.T ≤ projectiveScale.T)
    (hs : ∀ α, IsBoundedDecreasingDigitProfile sc.n (componentProfiles α)) (hε : card κ * projectiveScale.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * card κ * projectiveScale.e ≤ sc.e) (hRepresentationEq : Real.log (projectiveScale.G / projectiveScale.e) ≤ sc.T)
    (hFactorLeScale : (card κ : ℝ) ≤ Real.exp sc.T)
    (hG : (50 * w.fieldConstant * (card κ : ℝ) ^ 2 * sc.T) ^ 2 * projectiveScale.G ≤ sc.G) {o : ℝ} (hSourceIndexRelation : o ≤ 1)
    (ho : 1000 * (card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * projectiveScale.e * projectiveScale.T ^ 2 ≤ o) :
    U.IsDiscriminantCoprimePrime sc o := open Finset ShuktaAnalysis in by
  intro ν _ _ coordinateModuli _ pos hpos hN
  classical
  let ι : κ ↪ ν × (L ≃ₐ[ℚ] L) := ⟨fun α ↦ (pos α, σ), fun _ _ h ↦ hpos (congrArg Prod.fst h)⟩
  let s := univ.map ι
  let a := extendSingleAutomorphismProfiles pos σ componentProfiles
  have mem γ τ : (γ, τ) ∈ s ↔ γ ∈ Set.range pos ∧ τ = σ := by
    simp only [s, mem_map, mem_univ, true_and]
    change (∃ α, (pos α, σ) = (γ, τ)) ↔ _
    aesop
  have h0 : ∀ i ∉ s, a i = 0 := by
    rintro ⟨γ, τ⟩ hi
    rw [mem] at hi
    simp only [a, extendSingleAutomorphismProfiles]
    aesop
  let p α := U.projectivePairAtModulus α (coordinateModuli (pos α)) (hN α).2.1 (hN α).2.2
  have ha α : a (pos α, σ) = componentProfiles α := by
    simp [a, extendSingleAutomorphismProfiles, hpos.extend_apply]
  -- Transport the profile once at each source index, retaining the equality on Y.
  have lift α : ∃ J : w.HasApproximateProjectivePair projectiveScale σ (coordinateModuli (pos α)) (a (pos α, σ)), J.Y = (p α).Y := by
    rw [ha]
    exact ⟨p α, rfl⟩
  choose q hq using lift
  let P (i : s) := w.HasApproximateProjectivePair projectiveScale i.val.2 (coordinateModuli i.val.1) (a i.val)
  -- The equivalence with the image reindexes the entire dependent family.
  obtain ⟨J, hJ⟩ := (Equiv.piCongrLeft P (equivMap ι univ)).symm.surjective fun i ↦ q i.val
  have hs' i : IsBoundedDecreasingDigitProfile sc.n (a i) := by
    by_cases hi : i ∈ s
    · obtain ⟨α, _, rfl⟩ := mem_map.mp hi
      exact (ha α).symm ▸ hs α
    · exact h0 _ hi ▸ bounded_decreasing_digit_profile_zero _
  rw [← show s.card = card κ by simp [s]] at hε he hFactorLeScale hG
  obtain ⟨Λ, hpart, hz⟩ := GradedSubspaceFamily.exists_realization_of_projective_pairs w s h0 J
    hω hc hSamePrimeWeights hn hτ hY hT hs' hε he hRepresentationEq
    hFactorLeScale hG hSourceIndexRelation ho
  have off γ (h : γ ∉ Set.range pos) := hz γ fun τ hm ↦ h ((mem γ τ).mp hm).1
  refine ⟨Λ, fun X hX ↦ ?_, off⟩
  let f γ := Λ.part γ (X γ)
  have onRange α : f (pos α) = (p α).Y (X (pos α)) := by
    unfold f
    rw [hpart, projectiveComponentBoxSum, finset_box_eq_single_of_zero _ _ (mem_univ σ)]
    · have hm := (mem (pos α) σ).mpr ⟨⟨α, rfl⟩, rfl⟩
      rw [dite_eq_left hm, show J ⟨(pos α, σ), hm⟩ = q α from congrFun hJ ⟨α, mem_univ _⟩, hq]
    simp_all
  have := Ext.extended_filtered_system_is_dense w.toNumberFieldLocalShuktaData.toExt
  obtain ⟨hu, hi⟩ := (locally_uniform_pi_iff (E := fun α ↦ X (pos α))).mp hX
  obtain ⟨K, hK, hk, -⟩ := exists_flat_cone_of_indep_family hi (x := fun α ↦ f (pos α)) fun α ↦
    ⟨Λ.replication_bound _ _ (hu α), Λ.fix _ _ (hu α)⟩
  have zero γ (h : γ ∉ Set.range pos) : f γ = 0 := by simp [f, off γ h]
  have hf γ : f γ ∈ K := by
    by_cases h : γ ∈ Set.range pos
    · obtain ⟨α, rfl⟩ := h
      exact hk α
    · exact zero γ h ▸ hK.zero
  exact (hK.finset_box_fold_eq_of_embedding ⟨pos, hpos⟩ hf zero).trans (congrArg (finsetBoxFold univ) (funext onRange))

end ShuktaAnalyticData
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
  U : w.ApproximateProjectivePairFamily projectiveScale σ κ (fun α ↦ residueWindowProfile g (iA α) (inverseFrobeniusExponent p)) g.β cF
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

theorem FrobeniusPrimeContext.modulus_admissible_of_strong (K : FrobeniusPrimeContext w c₂ cF sc g comparisonBase σ p κ) {N : ℕ} (h : K.IsStrongFrobeniusModulus N) : K.IsFrobeniusModulus N := open Nat in by
  obtain ⟨h0, hd, hb, hl⟩ := h
  have hg : (1 : ℝ) ≤ K.Γ := mod_cast pos_of_dvd_of_pos ((dvd_pow_self K.Γ two_ne_zero).trans hd) (pos_of_ne_zero h0)
  have := K.projectiveScale.seven_le_upperY
  have := K.projectiveScale.hundred_le_scale
  have := g.base_scale_pos
  exact ⟨h0, (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hg)).trans hb, hl⟩

theorem FrobeniusPrimeContext.projective_family_moduli_of_admissible (K : FrobeniusPrimeContext w c₂ cF sc g comparisonBase σ p κ) {N : κ → ℕ} (h : ∀ α, K.IsFrobeniusModulus (N α)) :
    K.U.IsNonnegSquareIntegrable N := by
  intro α
  obtain ⟨hScalarNeZero, hUniformPointwiseBound, log_node_abs_le_sq⟩ := h α
  refine ⟨hScalarNeZero, hUniformPointwiseBound, ?_⟩
  have : comparisonBase ≤ comparisonBase ^ 30 := le_self_pow₀ (by linarith [K.outer_scale_ge_hundred]) (by norm_num)
  rw [K.projective_scale_parameters_eq.2.2.2.1, K.T_eq]
  linarith

/-- Requires bounded decreasing grid profiles with values at most one and admissible moduli for every component. -/
def FrobeniusPrimeContext.AreFrobeniusProfilesAdmissible (K : FrobeniusPrimeContext w c₂ cF sc g comparisonBase σ p κ) {ν : Type} (coordinateModuli : ν → ℕ)
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ i, IsBoundedDecreasingDigitProfile sc.n (a i) ∧ g.IsLogGridStepProfile (a i) ∧ ∀ m μ, a i m μ ≤ 1) ∧ ∀ γ, K.IsFrobeniusModulus (coordinateModuli γ)

/-- Bundles the inner scale, joint lift realization, and compatible prime contexts for a family of Frobenius pairing estimates. -/
structure FrobeniusPairingData (w : ShuktaAnalyticData L) (c c₂ cF : ℕ) (sc : DigitApproximationScales) (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) (q : κ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' ↦ (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate))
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
    w.HasAccurateFieldWindow c₀ sc g → sc.T⁻¹ ≤ g.η → ∃ sc₂ : DigitApproximationScales, IsFrobeniusInnerScale w sc sc₂ g c₂ cF := open Real in by
  obtain ⟨c, hc⟩ := exists_power_rescaled_capacity L (4 * c₂ + 54 + cF) 30 (by omega) (by norm_num)
  use c
  intro w sc g hR hη
  obtain ⟨sc', hω, hn, hlo, hY, hT, hτ, hInvBetaLeTolerance, hScaledErrorOrPowerBound, he, -, hG, hFG, hR'⟩ := hc w sc g hR
  have hOneLeEnlargedScale : 1 ≤ sc'.T := by linarith [sc'.hundred_le_scale]
  have hinv {a b : ℕ} (h : a ≤ b) : (sc'.T ^ b)⁻¹ ≤ (sc'.T ^ a)⁻¹ :=
    by bound
  have hInitialCapacityNonneg : 0 ≤ sc'.G := by linarith [sc'.scale_le_size_bound]
  obtain ⟨⟨-, -, H⟩, hTripleDivisorWindow, data_const_le_T⟩ :=
    ShuktaAnalyticData.HasScaledFieldWindow.prime_window_of_exponent_le w hR'.2 hOneLeEnlargedScale (show c₂ ≤ 4 * c₂ + 54 + cF by omega)
  obtain ⟨-, hK, hGridSpacingBound, -⟩ := hR.1
  let sc₂ :=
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
  have hm := Nat.ceil_lt_add_one (div_nonneg (log_nonneg h1) hp.le)
  have hk : ((extendScaleGrid g sc.T).K : ℝ) = g.K + (⌈log sc.T / g.η⌉₊ : ℝ) := by simp [extendScaleGrid]
  have ht3 : sc.T ^ 3 ≤ sc.T ^ 30 := by bound
  have hChosenAdmissibilityBound : ((extendScaleGrid g sc.T).K : ℝ) ≤ sc'.T := by
    rw [hk, hT]
    have hdiv : log sc.T / g.η ≤ sc.T * sc.T := by
      rw [div_eq_mul_inv]
      exact mul_le_mul (log_le_self ht.le) ((inv_le_comm₀ ht hp).mp hη) (by positivity) ht.le
    nlinarith
  have hExtendedGridExpLeInnerScale : exp ((extendScaleGrid g sc.T).K * (extendScaleGrid g sc.T).η) ≤ sc'.T := by
    rw [hk, hT, add_mul, exp_add]
    have h := mul_le_mul_of_nonneg_right hm.le hp.le
    rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul] at h
    have he := exp_le_exp.mpr h
    rw [exp_add, exp_log ht] at he
    have he1 : exp g.η ≤ 3 := (exp_le_exp.mpr (show g.η ≤ 1 by
      linarith [g.log_step_le_one_fiftieth])).trans (exp_one_lt_d9.le.trans (by norm_num))
    refine (mul_le_mul hGridSpacingBound (he.trans (mul_le_mul_of_nonneg_left he1 ht.le)) (by positivity) ht.le).trans ?_
    nlinarith
  have hExtendedGridScaleCapacity : HasScaledPrimeWindow c₂ sc₂ (extendScaleGrid g sc.T) sc₂.T := ⟨hChosenAdmissibilityBound, hExtendedGridExpLeInnerScale, H⟩
  have hOneLeScale := (one_le_pow₀ hOneLeEnlargedScale).trans hR'.2.1.2.2.1
  refine ⟨sc₂, ⟨hω, hn, hlo, hY, hT⟩, rfl, ⟨hτ, hInvBetaLeTolerance, hScaledErrorOrPowerBound.trans (hinv (by omega))⟩,
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hOneLeEnlargedScale (by omega)) (by linarith [sc.scale_le_size_bound])).trans hG,
    (pow_le_pow_right₀ (by bound) (by omega)).trans hFG, ⟨⟨le_rfl, hInvBetaLeTolerance⟩, hExtendedGridScaleCapacity⟩, hExtendedGridScaleCapacity, hTripleDivisorWindow, data_const_le_T⟩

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
            ∃ J : w.HasApproximateProjectivePair sc₁ indexedStep q a, ∀ X, IsLocallyUniform X → w.HasNearbyRationalFiltration (J.Y X) (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e := open Real Nat ShuktaAnalyticData Fintype in by
  obtain ⟨c, hc⟩ := hH (c₂ + 10)
  use c + c₂, by omega
  intro cF _
  use 600 * (c + 2 * c₂ + 10) + 700
  intro c' hc' w sc innerScale g hR _ hI
  obtain ⟨⟨-, -, hlo, -, hInnerT⟩, -, ⟨-, hInnerToleranceGeInvBeta, hInnerToleranceInvPowerBound⟩, hInnerCapacityGeScaledOuter, hCellWeightedProfileBound, ⟨-, hK2, hGridExpCapacityBound, -, hEndpointUpperComparison, -⟩, -⟩ := hI
  obtain ⟨⟨⟨heR, -⟩, -, -, hScalePowLeBeta, hScalePowLeLo, hScalePowLeLambda, hCapacityDigitRangeBound, hShortPrimeSupport, hScaleCapacityFinalBound⟩, -, hCompatibleBasePrimeWeights, data_const_le_T⟩ := hR
  have hHundredLeTime := sc.hundred_le_scale
  have hT1 : 1 ≤ sc.T := by linarith
  have hOuterScaleLeInnerScale : sc.T ≤ innerScale.T := by rw [hInnerT]
                                                           bound
  have hInnerScaleGeHundred := innerScale.hundred_le_scale
  have hInnerScaleGeOne : 1 ≤ innerScale.T := by linarith
  have hInnerScalePos : 0 < innerScale.T := by linarith
  have hInnerPowerEqOuterPower (k : ℕ) : innerScale.T ^ k = sc.T ^ (30 * k) := by rw [hInnerT, ← pow_mul]
  have hOneLeScale := (one_le_pow₀ hT1).trans hScalePowLeBeta
  have hBetaPos := g.base_scale_pos
  have hOneLeBetaMulScaleT : 1 ≤ g.β * sc.T := by bound
  have hInnerBetaScaleGeOne : 1 ≤ g.β * innerScale.T := by bound
  have hInnerBetaScaleGtOne : 1 < g.β * innerScale.T :=
    by nlinarith
  have hInnerBetaPowersLeOuterPowers (k : ℕ) : (g.β * innerScale.T) ^ k ≤ (g.β * sc.T) ^ (30 * k) := by
    rw [pow_mul, hInnerT]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [mul_pow]
    bound
  have hG0 : 0 ≤ sc.G := by linarith [sc.scale_le_size_bound]
  have he1 : sc.e ≤ (innerScale.T ^ (c₂ + 10))⁻¹ :=
    heR.trans (inv_anti₀ (by positivity) (by rw [hInnerPowerEqOuterPower]
                                             bound))
  let liftScale := { sc with
    T := innerScale.T, e := (innerScale.T ^ (c₂ + 10))⁻¹, τ := innerScale.τ, G := max sc.G (g.β * innerScale.T ^ (c + c₂))
    depth_mul_log_endpoint_le := sc.depth_mul_log_endpoint_le.trans hOuterScaleLeInnerScale
    hundred_le_scale := hInnerScaleGeHundred, scale_le_size_bound := le_max_of_le_right ((le_self_pow₀ hInnerScaleGeOne (by omega)).trans (le_mul_of_one_le_left (by positivity) hOneLeScale))
    entropy_drop_pos := by positivity
    error_le_scale_bound := by rw [one_div]
                               exact inv_anti₀ hInnerScalePos (le_self_pow₀ hInnerScaleGeOne (by omega))
    mismatch_tolerance_pos := innerScale.mismatch_tolerance_pos
    mismatch_le_error_ratio_pow := by
      convert hInnerToleranceInvPowerBound using 1
      field_simp
      ring
    weight_normalizer_ge_error_ratio := by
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
          sc.weight_normalizer_ge_error_ratio }
  refine ⟨liftScale, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, he1, le_max_left _ _, ?_, liftScale.log_G_div_e_le_scaleT, ?_⟩
  · rw [mul_max_of_nonneg _ _ (by positivity)]
    refine max_le ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hInnerScaleGeOne (by norm_num))
      hG0).trans hInnerCapacityGeScaledOuter) (le_trans ?_ hCellWeightedProfileBound)
    rw [mul_pow, mul_left_comm, ← pow_add]
    bound
  intro indexedStep a q _ ha hGrid hle hModulus hq
  have hd1 : (1 : ℝ) ≤ card w.D := mod_cast w.one_le_card_basis_index
  have hdc := w.card_basis_index_le_field_constant
  have hCoordinateSupportBound :=
    hdc.trans ((le_self_pow₀ (hd1.trans hdc) (by norm_num)).trans (data_const_le_T.trans hOuterScaleLeInnerScale))
  have hYStrict : 0 ≤ sc.Y := by linarith [sc.seven_le_upperY]
  have hInnerScalePowLeOuterThreshold : innerScale.T ^ c ≤ sc.T ^ c' := by rw [hInnerPowerEqOuterPower]
                                                                           bound
  have hp := (hInnerBetaPowersLeOuterPowers c).trans (pow_le_pow_right₀ hOneLeBetaMulScaleT (by omega : 30 * c ≤ c'))
  have hζ := inv_anti₀ (by positivity) hInnerScalePowLeOuterThreshold
  have hW : w.HasScaledFieldWindow c liftScale (extendScaleGrid g sc.T) liftScale.T := by
    refine ⟨⟨hK2, hGridExpCapacityBound, hInnerScalePowLeOuterThreshold.trans hScalePowLeBeta, hp.trans hScalePowLeLo,
      hp.trans hScalePowLeLambda, hCapacityDigitRangeBound, ?_, hScaleCapacityFinalBound⟩,
      HasTripleDivisorWindow.mono w hζ hCompatibleBasePrimeWeights, data_const_le_T.trans hOuterScaleLeInnerScale⟩
    intro P hP
    obtain ⟨h1, h2⟩ := hShortPrimeSupport P hP
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))⟩
  obtain ⟨ζ⟩ := hc w indexedStep liftScale (extendScaleGrid g sc.T) hW a q ha hGrid hle ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hInnerBetaScaleGeOne (le_add_right c c₂)) (by positivity)).trans hModulus) ((log_le_iff_le_exp (cast_pos.mpr (NeZero.pos q))).mp ((le_mul_of_one_le_left (log_nonneg (mod_cast NeZero.pos q)) hd1).trans hq))
  have hr := pow_le_pow_right₀ hInnerScaleGeOne (le_add_right c c₂)
  have hb := mul_le_mul_of_nonneg_left hr hBetaPos.le
  obtain ⟨J, hJ⟩ := DigitPatternLiftFamily.mono w ζ (R' := liftScale.G) (B' := liftScale.G)
    (e' := liftScale.e) (τ' := liftScale.τ) (ε' := liftScale.e)
    (le_max_of_le_right (hr.trans (le_mul_of_one_le_left (by positivity) hOneLeScale)))
    (le_max_of_le_right hb) le_rfl (by simpa) le_rfl
  refine ⟨{ toDigitPatternLiftFamily := J
            prime_support_in_coordinates := HasTripleDivisorWindow.prime_support_in_coordinates w hCompatibleBasePrimeWeights
            prefixAggregate := ha, le_one := hle, supp := ?_, «hat» := ?_, log_modulus_le_budget := hq }, fun X hX ↦ ?_⟩
  · apply TwoStageScaleEstimates.support_mem_Ioo_of_stepProfile hGrid hOneLeScale hGridExpCapacityBound
    exact (lt_self_pow₀ hInnerBetaScaleGtOne (by omega : 1 < c₂)).trans_le (hlo ▸ hEndpointUpperComparison)
  · have hh : 10 ≤ g.β * innerScale.T := by
      linarith [le_mul_of_one_le_left hInnerScalePos.le hOneLeScale]
    have hm : 10 * card w.D * g.β ≤ (g.β * innerScale.T) ^ (c + c₂) := by
      refine le_trans ?_ (pow_le_pow_right₀ hInnerBetaScaleGeOne (by omega : 2 ≤ c + c₂))
      rw [sq, mul_assoc (10 : ℝ), mul_comm _ g.β]
      gcongr
    refine le_trans ?_ (mul_le_mul hInnerToleranceGeInvBeta hModulus (by positivity) innerScale.mismatch_tolerance_pos.le)
    rw [le_inv_mul_iff₀ hBetaPos, ← mul_assoc, mul_comm g.β, mul_comm (sc.Y ^ sc.n)]
    gcongr
  · change w.HasNearbyRationalFiltration (J.Y X) _ _ _
    rw [hJ]
    exact HasNearbyRationalFiltration.mono w (ζ.approx X hX) hr hb le_rfl

end FrobeniusPairingEstimates

namespace FrobeniusPairingEstimates.IsFiniteStepPresentation

open Classical in
/-- Sufficient capacity gives uniform modulus bounds for the original and rounded auxiliary stages. -/
theorem stage_moduli_bounds_of_capacity : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : ShuktaAnalyticData L) (sc : DigitApproximationScales) (g : IsScaledIntegral) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tileEnd : κ → ℕ) (S : κ → StepBoxUnion g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.GaloisProjectiveLiftFamily sc (q α) (fun τ' ↦ (galoisIndexedStepBoxes σ (g.intervalBlockBox (iA α) (tileEnd α)) (S α) τ').prefixAggregate))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (V : ∀ α, DigitSampleSpace → Θ α) (Ps : Finset (LiftedFiltration L)) (s : κ → LiftedFiltration L → ℝ),
      IsFrobeniusPairingInput w c sc g σ iA tileEnd S q X V Ps s →
    ∀ γ : FrobeniusStageIndex κ Ps sc.n, frobeniusStageModulus (Ps := Ps) g sc.T sc.n q γ ≠ 0 := by
  use 16
  intro c hc w sc g σ κ _ _ iA tileEnd S q _ J Θ _ _ _ X V Ps s hH γ
  rcases γ with α | ⟨⟨p, hp⟩, α, j⟩
  · exact NeZero.ne (q α)
  have hT := sc.hundred_le_scale
  have hβ := (one_le_pow₀ (by linarith)).trans hH.scale_capacity_bound.1.2.2.2.1
  have hProfileLeT : sc.T ≤ g.β * sc.T := by nlinarith
  have hBetaMulScaleGeOne : 1 < g.β * sc.T := by linarith
  have hx : 1 < frobeniusRoundingThreshold g sc.T := one_lt_pow₀ hBetaMulScaleGeOne (by norm_num)
  have hP2 : 2 ≤ liftedRationalPrime p := p.1.P.2.two_le
  have hApproximationBound := (le_self_pow₀ (mod_cast one_le_two.trans hP2) (Nat.ne_of_gt w.one_le_card_basis_index)).trans (hH.natPrimeFactorSet p hp).2.2.1
  obtain ⟨hRoundingThresholdLePrimePower, hCeilingPowerLtPrimeMulThreshold, -⟩ := ceiling_prime_power_bounds hP2 hx
  have hu : (ceilingPrimePower (liftedRationalPrime p) (frobeniusRoundingThreshold g sc.T) : ℝ) ≤ (g.β * sc.T) ^ 4 := by
    rw [pow_succ']
    exact hCeilingPowerLtPrimeMulThreshold.le.trans
      (mul_le_mul_of_nonneg_right (hApproximationBound.trans hProfileLeT) (by linarith))
  refine (rounding_block_le_modulus_of_le hP2 hx sc.n (q α) (j.1 + 1) ?_).2.ne'
  have hj := j.2
  unfold roundingBlockSize
  rw [← pow_add, ← Nat.cast_le (α := ℝ), Nat.cast_pow]
  refine le_trans ?_ (hH.side α)
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith [sc.seven_le_upperY] : 1 ≤ sc.Y)))
  refine (pow_le_pow_left₀ (by positivity) hu _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ hBetaMulScaleGeOne.le (by nlinarith)

open Classical Sum in
/-- The extended sample moduli satisfy the required size comparisons with the original moduli under the Frobenius rounding construction. -/
theorem extended_sample_modulus_bounds (w : ShuktaAnalyticData L) (g : IsScaledIntegral) (T : ℝ) (n : ℕ) {κ : Type} [Fintype κ] [DecidableEq κ]
    (Ps : Finset (LiftedFiltration L)) (q : κ → ℕ) [∀ α, NeZero (q α)]
    [∀ γ : FrobeniusStageIndex κ Ps n, NeZero (frobeniusStageModulus (Ps := Ps) g T n q γ)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, DecidableEq (Θ α)] (X : ∀ α, DigitSampleSpace → modularBasisCoordinates w.D (q α)) (V : ∀ α, DigitSampleSpace → Θ α)
    (hXAlphaBound : IsLocallyUniform (fun o α ↦ (X α o, V α o))) :
    ∃ (correctionSampleType : Type) (_ : Fintype correctionSampleType) (_ : DecidableEq correctionSampleType) (Z : DigitSampleSpace → correctionSampleType)
      (extendedSamples : ∀ γ : FrobeniusStageIndex κ Ps n, DigitSampleSpace → modularBasisCoordinates w.D (frobeniusStageModulus (Ps := Ps) g T n q γ)),
      IsLocallyUniform (fun o ↦ ((fun α ↦ (X α o, V α o)), Z o)) ∧ (∀ α, extendedSamples (inl α) = X α) ∧
      (∀ x, ∃ f : correctionSampleType → modularBasisCoordinates w.D (frobeniusStageModulus (Ps := Ps) g T n q (inr x)), ∀ o, extendedSamples (inr x) o = f (Z o)) ∧
      IsLocallyUniform (fun o ↦ ((fun γ ↦ extendedSamples γ o), (fun α ↦  V α o))) := open Sum in by
  let A (γ : FrobeniusStageIndex κ Ps n) := modularBasisCoordinates w.D (frobeniusStageModulus (Ps := Ps) g T n q γ)
  let C := ∀ x, A (inr x)
  have : Nonempty C := ⟨fun _ _ ↦ 0⟩
  obtain ⟨Z, hZ, hind⟩ := exists_uniform_indep_of_local C hXAlphaBound.1
  have hu := locally_uniform_pair_iff.mpr ⟨hXAlphaBound, hZ, hind.symm⟩
  let e : ((∀ α, modularBasisCoordinates w.D (q α) × Θ α) × C) ≃ ((∀ γ, A γ) × (∀ α, Θ α)) :=
    ⟨fun r ↦ ((Equiv.sumPiEquivProdPi A).symm (fun α ↦ (r.1 α).1, r.2), fun α ↦ (r.1 α).2),
      fun r ↦ (fun α ↦ (r.1 (inl α), r.2 α), fun x ↦ r.1 (inr x)), fun _ ↦ rfl,
      fun r ↦ Prod.ext ((Equiv.sumPiEquivProdPi A).symm_apply_apply r.1) rfl⟩
  exact ⟨C, inferInstance, inferInstance, Z, fun γ o ↦ (Equiv.sumPiEquivProdPi A).symm (fun α ↦ X α o, Z o) γ,
    hu, fun α ↦ rfl, fun x ↦ ⟨fun z ↦ z x, fun _ ↦ rfl⟩, DigitProbabilityLemmas.locally_uniform_comp_equiv hu e⟩

open Sum in
/-- The realization splits into original and auxiliary box sums, with an admissible auxiliary sum and squared norms given by sums of squared part norms. -/
theorem GradedSubspaceFamily.realization_split_norm_sq_eq {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {coordinateModuli : κ ⊕ ι → ℕ} [∀ γ, NeZero (coordinateModuli γ)] {a : (κ ⊕ ι) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ}
    (Λ : w.GradedSubspaceFamily sc (κ ⊕ ι) coordinateModuli a o) (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (hX : IsLocallyUniform (fun t γ ↦ X γ t)) :
    Λ.toRealCoordinates X = finsetBoxFold Finset.univ (fun α ↦ Λ.part (inl α) (X (inl α))) ⊞₂
        finsetBoxFold Finset.univ (fun i ↦ Λ.part (inr i) (X (inr i))) ∧
      IsNonpositiveOnFixedPoints (finsetBoxFold Finset.univ fun i ↦ Λ.part (inr i) (X (inr i))) ∧
      radialNorm (finsetBoxFold Finset.univ fun i ↦ Λ.part (inr i) (X (inr i))) ^ 2 =
        ∑ i, radialNorm (Λ.part (inr i) (X (inr i))) ^ 2 ∧
      radialNorm (Λ.toRealCoordinates X) ^ 2 = ∑ γ, radialNorm (Λ.part γ (X γ)) ^ 2 := open Sum in by
  have hU := locally_uniform_pi_iff.1 hX
  have hx (γ) := And.intro (Λ.replication_bound γ _ (hU.1 γ)) (Λ.fix γ _ (hU.1 γ))
  have := Ext.extended_filtered_system_is_dense w.toExt
  obtain ⟨𝒦, hCone, hmem, hN⟩ := exists_flat_cone_of_indep_family hU.2 hx
  have hA : finsetBoxFold .univ (fun α ↦ Λ.part (inl α) (X (inl α))) ∈ 𝒦 :=
    hCone.finset_box_fold_mem_cone fun α _ ↦ hmem _
  have hB : finsetBoxFold .univ (fun i ↦ Λ.part (inr i) (X (inr i))) ∈ 𝒦 :=
    hCone.finset_box_fold_mem_cone fun i _ ↦ hmem _
  refine ⟨?_, hN _ hB, ?_, (box_pair_exchange_identity (h := w.toNumberFieldLocalShuktaData) hU.2 hx hx).2.1⟩
  · refine hCone.ext (hCone.finset_box_fold_mem_cone fun γ _ ↦ hmem γ) (hCone.box _ hA _ hB) fun z hz ↦ ?_
    rw [hCone.add _ hA _ hB z hz, ShuktaAnalyticData.GradedSubspaceFamily.toRealCoordinates, hCone.pairing_finset_box_fold hz fun γ _ ↦ hmem γ, hCone.pairing_finset_box_fold hz fun α _ ↦ hmem _,
      hCone.pairing_finset_box_fold hz fun i _ ↦ hmem _, Fintype.sum_sum_type]
  · exact (box_pair_exchange_identity (h := w.toNumberFieldLocalShuktaData) (locally_uniform_pi_iff.mp (locally_uniform_pair_iff.mp
      (DigitProbabilityLemmas.locally_uniform_comp_equiv hX (Equiv.sumPiEquivProdPi _))).2.1).2 (fun i ↦ hx (inr i)) fun i ↦ hx (inr i)).2.1

open Sum in
/-- If the auxiliary samples factor through a common sample, their realized box sum is fixed by its partition. -/
theorem GradedSubspaceFamily.aux_realization_fixed_of_factors {w : ShuktaAnalyticData L} {sc : DigitApproximationScales} {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {coordinateModuli : κ ⊕ ι → ℕ} [∀ γ, NeZero (coordinateModuli γ)] {a : (κ ⊕ ι) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ}
    (Λ : w.GradedSubspaceFamily sc (κ ⊕ ι) coordinateModuli a o) (X : ∀ γ, DigitSampleSpace → modularBasisCoordinates w.D (coordinateModuli γ)) (hX : IsLocallyUniform (fun t γ ↦ X γ t))
    {correctionSampleType : Type} (Z : DigitSampleSpace → correctionSampleType) (integerNodeProjectiveConv : ∀ i, ∃ f : correctionSampleType → modularBasisCoordinates w.D (coordinateModuli (inr i)), ∀ t, X (inr i) t = f (Z t)) :
    IsFixedOverVariable Z (finsetBoxFold Finset.univ fun i ↦ Λ.part (inr i) (X (inr i))) :=
  (fixed_over_variable_is_closed_cone Z).1.finsetBoxFold fun i _ ↦ (Λ.fix _ _ ((locally_uniform_pi_iff.1 hX).1 _)).mono fun t t' h ↦ by
    obtain ⟨f, hf⟩ := integerNodeProjectiveConv i
    simp_all

end FrobeniusPairingEstimates.IsFiniteStepPresentation

end ShuktaAnalysis.Field.GaloisShuktaAnalysis
