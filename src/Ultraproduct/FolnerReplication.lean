module

public import Ultraproduct.WeightedGaussianLimits
import Ultraproduct.BinaryPartitionLifts
public import Filtration.Partition.GaussianPairLaws
public import Filtration.Partition.QuantileGeometry
public import Filtration.Valued.ConvolutionMetric
public import RankedSubspace.FilteredSymmetries

/-! Uses factorial-divisor Følner weight schemes to construct power-invariant Gaussianizing ultralimits of lifted Shukta models. -/

section
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false
universe u

namespace LiftedShuktaModel
variable (P : LiftedShuktaModel) (W : ℕ → WeightedCopyScheme) (𝒰 : Ultrafilter ℕ)
theorem exists_gaussian_limit_vals : ∃ J Δ, P.IsGaussianLimit W 𝒰 J Δ :=
  ⟨fun s ↦ realUltralimit 𝒰 fun i ↦ P.J (s.mapFiltrations (W i).applyWeightedCopies), fun ℓ ↦ fun s ↦ realUltralimit 𝒰 fun i ↦ P.Δ ℓ (s.mapFiltrations (W i).applyWeightedCopies),
    fun s hs ↦ ⟨(P.isWeightFilterLimit_ultrafilter P.model.densitySubgraph 𝒰 W).tendsto s hs,
      fun _ hℓ ↦ (P.isWeightFilterLimit_ultrafilter (P.model.isDominatedLocalValuation_prime hℓ) 𝒰 W).tendsto s hs⟩⟩
theorem joint_measure_weight_scheme_eq_weighted_sum (W : WeightedCopyScheme) {x x'} (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) :
    ValuedFiltration.jointSlopeMeasure (P.F (W.applyWeightedCopies x)) (P.F (W.applyWeightedCopies x')) = W.slopeMeasure (ValuedFiltration.jointSlopeMeasure (P.F x) (P.F x')) := by
  obtain ⟨I, hI⟩ := hx
  obtain ⟨I', hI'⟩ := hx'
  rw [W.weight_scheme_eq_joinVal_copies, W.weight_scheme_eq_joinVal_copies]
  exact P.joint_slope_measure_join_right (hI.isSupported_subset_mono Finset.subset_union_left) (hI'.isSupported_subset_mono Finset.subset_union_right)
    (c := fun c : W.s ↦ (c : ℕ)) Subtype.val_injective (w := fun c : W.s ↦ W.w c) (fun c ↦ W.pos c c.2) _

open FiltrationMatrixInput in
private theorem pair_input_fin_supp_valid {x x' : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) ϑ :
    (commonRefinement x x' ϑ).IsAdmissibleInput IndexedPartitionFiltration.HasFiniteFiltrationSupport :=
  ⟨fun b ↦ by cases b <;> simpa [commonRefinement], fun _ ↦ ⟨true, fun _ ↦ by simp [commonRefinement]⟩⟩

open ValuedFiltration in
variable {W} in
/-- Joint measures along vanishing weight schemes converge weakly with linear-growth moments to a bivariate Gaussian. -/
private theorem tendsto_joint_measure_bivariate_gaussian (hW : WeightedCopyScheme.HasApproximateProjectivePair W) {x x' : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) :
    ∃ p q r : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + r ^ 2 ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i ↦ ∫ z, f z ∂jointSlopeMeasure (P.F ((W i).applyWeightedCopies x)) (P.F ((W i).applyWeightedCopies x'))) atTop
          (𝓝 (∫ z, f z ∂bivariateGaussianLaw p q r)) := by
  set μ := jointSlopeMeasure (P.F x) (P.F x')
  have h2 : MemLp id 2 μ := memLp_prod_iff.2 ⟨memLp_fst_joint_slope_measure _ _, memLp_snd_joint_slope_measure _ _⟩
  have m1 : ∫ z, z.1 ∂μ = 0 := by
    rw [← (P.rep.degree_realization_endpoint_identity isAdmissibleClass_finiteSupport P.model hx).1, slopeMoment, ← joint_slope_fst_map_eq_slope_measure _ (P.F x'),
      integral_map (by fun_prop) (by fun_prop)]
  have hAuxiliaryIdentity : ∫ z, z.2 ∂μ = 0 := by
    rw [← (P.rep.degree_realization_endpoint_identity isAdmissibleClass_finiteSupport P.model hx').1, slopeMoment, ← joint_slope_snd_map_eq_slope_measure (P.F x),
      integral_map (by fun_prop) (by fun_prop)]
  have alphabet_auxiliary_instance := h2.integrable one_le_two
  obtain ⟨p, q, r, hp, hq, hr, lim⟩ :=
    hW.tendsto_integral_weighted_sum_gaussian μ h2 (Prod.ext ((fst_integral alphabet_auxiliary_instance).trans m1) ((snd_integral alphabet_auxiliary_instance).trans hAuxiliaryIdentity))
  refine ⟨p, q, r, ?_, fun f C hf hC ↦ ?_⟩
  · have f1 := memLp_fst_joint_slope_measure (P.F x) (P.F x')
    have f2 := memLp_snd_joint_slope_measure (P.F x) (P.F x')
    have e : ∫ z, (z.1 - z.2) ^ 2 ∂μ = ∫ z, z.1 ^ 2 ∂μ - 2 * ∫ z, z.1 * z.2 ∂μ + ∫ z, z.2 ^ 2 ∂μ := by
      simp_rw [sub_sq, mul_assoc]
      have A := f1.integrable_sq
      have B : Integrable (fun z : ℝ × ℝ ↦ 2 * (z.1 * z.2)) μ := (f1.integrable_mul f2).const_mul 2
      rw [integral_add (f := fun z ↦ z.1 ^ 2 - 2 * (z.1 * z.2)) (A.sub B) f2.integrable_sq,
        integral_sub (f := fun z ↦ z.1 ^ 2) A B, integral_const_mul]
    rw [dist_sq_eq_slope_difference_moment, e, ← hp, ← hq, ← hr]
    ring
  · simpa only [P.joint_measure_weight_scheme_eq_weighted_sum _ hx hx', integral_bivariateGaussianLaw p q r hf] using lim f C hf hC

variable {P W 𝒰} {J : FiltrationFunctional RichIndex} {Δ : ℕ → FiltrationFunctional RichIndex} (hl : P.IsGaussianLimit W 𝒰 J Δ)
  (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hW : WeightedCopyScheme.HasApproximateProjectivePair W)
include hl h𝒰 hW

private theorem IsGaussianLimit.commonRefinement {x x' : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) ϑ :
    J (FiltrationMatrixInput.commonRefinement x x' ϑ) = ϑ + gaussianExcessIntegral (dist (P.F x) (P.F x')) ϑ := by
  obtain ⟨p, q, r, hd, lim⟩ := P.tendsto_joint_measure_bivariate_gaussian hW hx hx'
  have insertGroupTagCoordinate : ∀ z : ℝ × ℝ, |max (z.1 - z.2 - ϑ) 0| ≤ (2 + |ϑ|) * (1 + ‖z‖) := fun z ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]
    have := mul_nonneg (abs_nonneg ϑ) (norm_nonneg z)
    have h1 : |z.1| ≤ ‖z‖ := norm_fst_le z
    have h2 : |z.2| ≤ ‖z‖ := norm_snd_le z
    exact max_le (by linarith [le_abs_self z.1, neg_abs_le z.2, neg_abs_le ϑ]) (by positivity)
  have t := (hl _ (pair_input_fin_supp_valid hx hx' ϑ)).1
  simp only [WeightedCopyScheme.weight_scheme_pair_input_comm, P.rep.pair_val_eq_shift_add_excess_integral isAdmissibleClass_finiteSupport P.model ((W _).weight_scheme_preserves_fin_supp hx) ((W _).weight_scheme_preserves_fin_supp hx')] at t
  rw [← integral_excess_bivariateGaussian hd]
  exact tendsto_nhds_unique t (((lim _ _ (by fun_prop) insertGroupTagCoordinate).mono_left h𝒰).const_add ϑ)

theorem IsGaussianLimit.gaussianModel_isGaussianDegreeSystem : IsGaussianDegreeSystem IndexedPartitionFiltration.HasFiniteFiltrationSupport J Δ := by
  have hGlobalWeightLimit : IsWeightFilterLimit 𝒰 W P.J J := ⟨fun s hs ↦ (hl s hs).1⟩
  refine ⟨hGlobalWeightLimit.degree_bounds_at_two_thousand P.model.degree_bounds_at_two_thousand, hGlobalWeightLimit.primeDefectBounds P.model.primeDefectBounds fun ℓ hℓ ↦ ⟨fun s hs ↦ (hl s hs).2 ℓ hℓ⟩,
    fun s i q hq hs hs' ↦ hGlobalWeightLimit.eq hs' hs fun n ↦ P.model.unit (s.mapFiltrations (W n).applyWeightedCopies) i q hq
      ((W n).weight_scheme_matrix_input_valid hs) ((W n).weight_scheme_matrix_input_valid hs'),
    fun s ξ hξ hs ↦ hGlobalWeightLimit.scaleFiltration P.model s hξ hs, fun s hs ↦ hGlobalWeightLimit.lift_limit_convex_shifts P.model s hs, fun I x x' ϑ hx hx' hc ↦ ?_⟩
  rw [hl.commonRefinement h𝒰 hW hx hx', P.rep.dist_realization_eq_chain_dist isAdmissibleClass_finiteSupport P.model hx hx' hc]
variable {M : RankedSubspaceSystem.{0} ℚ} {F : IndexedPartitionFiltration RichIndex → M.F} (r : IsDegreeRealization IndexedPartitionFiltration.HasFiniteFiltrationSupport J M F)
include r

open IndexedPartitionFiltration in
private theorem IsGaussianLimit.tendsto_term_eval_rank {ι} [Fintype ι] (w : SubspaceTerm ℚ ({x : IndexedPartitionFiltration RichIndex // x.HasFiniteFiltrationSupport} × ℝ) ι) :
    Tendsto (fun i ↦ RankedSubspaceSystem.subspaceRank (M := P.M) (w.eval (indexedStepFamily HasFiniteFiltrationSupport fun x ↦ P.F ((W i).applyWeightedCopies x)))) 𝒰
      (𝓝 (RankedSubspaceSystem.subspaceRank (M := M) (w.eval (indexedStepFamily HasFiniteFiltrationSupport F)))) :=
  r.tendsto_term_eval_rank isAdmissibleClass_finiteSupport (hl.gaussianModel_isGaussianDegreeSystem h𝒰 hW) _ HasFiniteFiltrationSupport (fun _ h ↦ h) isAdmissibleClass_finiteSupport.zero (fun _ ↦ P.M)
    (fun _ ↦ P.rep.mass) (fun i x ↦ P.F ((W i).applyWeightedCopies x)) (fun i ↦ by rw [(W i).applyWeightedCopies_zero, P.rep.zero])
    (fun s hs ↦ (hl s hs).1.congr fun i ↦ (P.rep.deg _ ((W i).weight_scheme_matrix_input_valid hs)).symm) w

open ValuedFiltration in
private theorem IsGaussianLimit.pair_law_eq_map_of_flat_rep {x x'} (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) :
    ∃ p q s : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + s ^ 2 ∧ jointSlopeMeasure (F x) (F x') = bivariateGaussianLaw p q s := by
  obtain ⟨p, q, s, hd, lim⟩ := P.tendsto_joint_measure_bivariate_gaussian hW hx hx'
  refine ⟨p, q, s, hd, measure_prod_eq_of_tail_and_weak_lim (l := (𝒰 : Filter ℕ))
    (fun i ↦ jointSlopeMeasure (P.F ((W i).applyWeightedCopies x)) (P.F ((W i).applyWeightedCopies x'))) (fun a b ↦ ?_)
    (fun f hf hb ↦ (lim f 1 hf fun z ↦ (hb z).trans (by linarith [norm_nonneg z])).mono_left h𝒰)⟩
  simp only [joint_slope_real_Ici_prod_Ici]
  exact hl.tendsto_term_eval_rank h𝒰 hW r (.inf (.gen (⟨x, hx⟩, a)) (.gen (⟨x', hx'⟩, b)))

theorem IsGaussianLimit.dist_eq_scaled_dist {x x'} (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) :
    dist (F x) (F x') = dist (P.F x) (P.F x') := by
  obtain ⟨p, q, s, hd, e⟩ := hl.pair_law_eq_map_of_flat_rep h𝒰 hW r hx hx'
  have := ValuedFiltration.dist_sq_eq_slope_difference_moment (F x) (F x')
  rw [e, integral_sub_sq_bivariateGaussian, ← hd] at this
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 this
theorem IsGaussianLimit.exists_fin_subspace_presentation x x' (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) : ∃ p q r, ∀ a b,
    RankedSubspaceSystem.subspaceRank (M := M) ((F x).step a ⊓ (F x').step b) = bivariateGaussianTailProb p q r a b := by
  obtain ⟨p, q, s, -, e⟩ := hl.pair_law_eq_map_of_flat_rep h𝒰 hW r hx hx'
  exact ⟨p, q, s, fun a b ↦ (ValuedFiltration.joint_slope_real_Ici_prod_Ici (F x) (F x') a b).symm.trans (by rw [e, bivariateGaussianLaw_quadrant_eq])⟩
theorem IsGaussianLimit.finiteProduct : HasIndependentSupports IndexedPartitionFiltration.HasFiniteFiltrationSupport F := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, hw⟩ := exists_term_of_generated_subspace hS
  obtain ⟨w', rfl, hw'⟩ := exists_term_of_generated_subspace hT
  obtain ⟨v, statusFlagWeight⟩ := SubspaceTerm.exists_term_tensor_subspace.{0} w w'
  have lim := hl.tendsto_term_eval_rank h𝒰 hW r v
  simp only [statusFlagWeight] at lim
  refine tendsto_nhds_unique (lim.congr fun i ↦ P.prod _ _ ((W i).replicatedSupport_disjoint hd) _ _ (hw _ _ _ ?_) (hw' _ _ _ ?_))
    ((hl.tendsto_term_eval_rank h𝒰 hW r w).mul (hl.tendsto_term_eval_rank h𝒰 hW r w'))
  all_goals exact fun y a hy hyI ↦ ⟨_, a, (W i).weight_scheme_preserves_fin_supp hy, (W i).isSupported_applyWeightedCopies hyI, rfl⟩

private theorem IsGaussianLimit.realization_norm_eq {x} (hx : x.HasFiniteFiltrationSupport) : radialNorm (F x) = radialNorm (P.F x) :=
  (r.degree_realization_endpoint_identity isAdmissibleClass_finiteSupport (hl.gaussianModel_isGaussianDegreeSystem h𝒰 hW) hx).2.trans (P.rep.degree_realization_endpoint_identity isAdmissibleClass_finiteSupport P.model hx).2.symm

private theorem IsGaussianLimit.eq_box_of_norm_and_pairing_bounds {y x x'} (hy : y.HasFiniteFiltrationSupport) (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport)
    (h : P.F y = P.F x ⊞₂ P.F x') : F y = F x ⊞₂ F x' := by
  have n := fun {z : IndexedPartitionFiltration RichIndex} (hz : z.HasFiniteFiltrationSupport) ↦ hl.realization_norm_eq h𝒰 hW r hz
  have hInnerPreserved : ∀ {a b : IndexedPartitionFiltration RichIndex}, a.HasFiniteFiltrationSupport → b.HasFiniteFiltrationSupport → conePairing (F a) (F b) = conePairing (P.F a) (P.F b) := fun ha hb ↦ by
    rw [conePairing, conePairing, n ha, n hb, hl.dist_eq_scaled_dist h𝒰 hW r ha hb]
  have nb : radialNorm (F x ⊞₂ F x') ^ 2 = radialNorm (P.F y) ^ 2 := by
    rw [radial_norm_sq_box, h, radial_norm_sq_box, n hx, n hx', hInnerPreserved hx hx']
  have e1 : dist (P.F x ⊞₂ P.F x') (P.F x) = radialNorm (P.F x') := by rw [dist_comm, dist_left_box_eq_radial_norm]
  have e2 : dist (P.F x ⊞₂ P.F x') (P.F x') = radialNorm (P.F x) := by rw [cone_box_comm, dist_comm, dist_left_box_eq_radial_norm]
  refine MetricCone.eq_box_of_norm_and_pairing_bounds ((n hy).trans ((sq_eq_sq₀ (radial_norm_nonneg _) (radial_norm_nonneg _)).1 nb).symm).le ?_
  rw [nb, hInnerPreserved hy hx, hInnerPreserved hy hx', h, conePairing, conePairing, e1, e2]
  linarith
theorem IsGaussianLimit.add (I I' : Finset RichIndex) x x' (hx : x.IsSupportedFiltration I) (hx' : x'.IsSupportedFiltration I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' :=
  hl.eq_box_of_norm_and_pairing_bounds h𝒰 hW r ⟨_, hx.add hx' hd⟩ ⟨_, hx⟩ ⟨_, hx'⟩ (P.add I I' x x' hx hx' hd)
theorem IsGaussianLimit.lift (ϱ : ℝ≥0) I x (hx : x.IsSupportedFiltration I) :
    F (x.lift ϱ I) = (ϱ • F (IndexedPartitionFiltration.F (coordPartition I))) ⊞₂ F x := by
  rcases eq_or_ne ϱ 0 with rfl | hShiftNonneg
  · rw [NNReal.coe_zero, hx.lift_zero_eq_self, zero_smul_cone_point, box_zero_left]
  have hT : (IndexedPartitionFiltration.F (coordPartition I)).HasFiniteFiltrationSupport := ⟨I, IndexedPartitionFiltration.isSupported_stepFiltration le_rfl⟩
  have e := P.lift ϱ I x hx
  rw [← P.rep.realization_scale_eq_smul isAdmissibleClass_finiteSupport P.model hT hShiftNonneg] at e
  rw [← r.realization_scale_eq_smul isAdmissibleClass_finiteSupport (hl.gaussianModel_isGaussianDegreeSystem h𝒰 hW) hT hShiftNonneg]
  exact hl.eq_box_of_norm_and_pairing_bounds h𝒰 hW r ⟨I, hx.lift ϱ.coe_nonneg⟩ (isAdmissibleClass_finiteSupport.scale hT (by positivity)) ⟨I, hx⟩ e
theorem IsGaussianLimit.common_lift_preserves_distance (ϱ : ℝ≥0) I x x' (hx : x.IsSupportedFiltration I) (hx' : x'.IsSupportedFiltration I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') := by
  rw [hl.dist_eq_scaled_dist h𝒰 hW r ⟨I, hx.lift ϱ.coe_nonneg⟩ ⟨I, hx'.lift ϱ.coe_nonneg⟩, hl.dist_eq_scaled_dist h𝒰 hW r ⟨I, hx⟩ ⟨I, hx'⟩,
    P.common_lift_preserves_distance ϱ I x x' hx hx']
end LiftedShuktaModel

end Shukta
end
noncomputable section
namespace Shukta.ReplicationInvariance

structure RelatesRealizations (g : Equiv.Perm (ConfigSpace RichIndex)) (I B : Finset RichIndex) : Prop where
  move_coordPartition_eq : (coordPartition I).move g = coordPartition B
  move_complCoord_eq : (complCoordPartition I).move g = complCoordPartition B

private theorem coordPartition_iff {I} {ω ω' : ConfigSpace RichIndex} : coordPartition I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  ⟨fun h n hn ↦ congrFun h ⟨n, hn⟩, fun h ↦ funext fun n ↦ h n n.2⟩

private theorem complCoordPartition_iff {I} {ω ω' : ConfigSpace RichIndex} : complCoordPartition I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  ⟨fun h n hn ↦ congrFun h ⟨n, hn⟩, fun h ↦ funext fun n ↦ h n n.2⟩

namespace RelatesRealizations
variable {g g' : Equiv.Perm (ConfigSpace RichIndex)} {I B B' : Finset RichIndex}

theorem mul (h' : RelatesRealizations g' B B') (h : RelatesRealizations g I B) : RelatesRealizations (g' * g) I B' :=
  ⟨by rw [ConstraintTerm.move_mul, h.move_coordPartition_eq, h'.move_coordPartition_eq], by rw [ConstraintTerm.move_mul, h.move_complCoord_eq, h'.move_complCoord_eq]⟩

open ConstraintTerm in
theorem renaming_inv (h : RelatesRealizations g I B) : RelatesRealizations g⁻¹ B I :=
  ⟨by rw [← h.move_coordPartition_eq, ← move_mul, inv_mul_cancel, move_one_eq_self],
    by rw [← h.move_complCoord_eq, ← move_mul, inv_mul_cancel, move_one_eq_self]⟩

theorem isSupportedFiltration_chainToFiltration (h : RelatesRealizations g I B) {x : IndexedPartitionFiltration RichIndex} (hx : x.IsSupportedFiltration I) : (x.move g).IsSupportedFiltration B :=
  hx.move h.move_coordPartition_eq h.move_complCoord_eq

theorem support_perm_restrict_iff (h : RelatesRealizations g I B) {ω ω'} :
    (∀ n ∈ B, g ω n = g ω' n) ↔ ∀ n ∈ I, ω n = ω' n := by
  rw [← coordPartition_iff, ← coordPartition_iff, ← h.move_coordPartition_eq]
  show coordPartition I (g.symm (g ω)) (g.symm (g ω')) ↔ _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
end RelatesRealizations

open ConstraintTerm in
private theorem move_eq_of_cyl_and_cocyl_eq {B : Finset RichIndex} {g g'}
    (h₁ : ∀ ω, coordPartition B (g.symm ω) (g'.symm ω)) (h₂ : (complCoordPartition B).move g = (complCoordPartition B).move g')
    {x : IndexedPartitionFiltration RichIndex} (hx : x.IsSupportedFiltration B) : x.move g = x.move g' := by
  have key : ∀ Y : ConstraintTerm RichIndex, coordPartition B ≤ Y → Y.move g = Y.move g' := fun Y hY ↦ by
    ext a b
    show Y (g.symm a) (g.symm b) ↔ Y (g'.symm a) (g'.symm b)
    exact ⟨fun e ↦ Y.trans (Y.symm (hY (h₁ a))) (Y.trans e (hY (h₁ b))),
      fun e ↦ Y.trans (hY (h₁ a)) (Y.trans e (Y.symm (hY (h₁ b))))⟩
  funext t
  show move g (x t) = move g' (x t)
  by_cases ht : t ≤ 0
  · rw [hx.neg t ht, partition_move_inf, partition_move_inf, h₂, key (x.truncateToFinset B t) le_sup_right]
  · exact key _ (hx.pos t (not_le.1 ht))

section Swap
variable {u : Equiv.Perm (ConfigSpace RichIndex)} {B B' : Finset RichIndex}

private def swapDisjointImage (u : Equiv.Perm (ConfigSpace RichIndex)) (B B' : Finset RichIndex) (ω : ConfigSpace RichIndex) : ConfigSpace RichIndex :=
  fun n ↦ if n ∈ B' then u ω n else if n ∈ B then u⁻¹ ω n else ω n

private theorem swapConfig_mem_right {n : RichIndex} (hn : n ∈ B') ω :
    swapDisjointImage u B B' ω n = u ω n := by simp [swapDisjointImage, hn]

private theorem swapConfig_mem_left (hd : Disjoint B B') {n} (hn : n ∈ B) ω :
    swapDisjointImage u B B' ω n = u⁻¹ ω n := by simp [swapDisjointImage, hn, Finset.disjoint_left.1 hd hn]

private theorem swapConfig_not_mem {n} (hn : n ∉ B) (hn' : n ∉ B') ω :
    swapDisjointImage u B B' ω n = ω n := by simp [swapDisjointImage, hn, hn']

open Equiv in
private theorem swapDisjointImage_involutive (hu : RelatesRealizations u B B') (hd : Disjoint B B') :
    Function.Involutive (swapDisjointImage u B B') := by
  intro ω
  funext n
  by_cases h' : n ∈ B'
  · rw [swapConfig_mem_right h', hu.support_perm_restrict_iff.2 (fun m hm ↦ swapConfig_mem_left hd hm ω) n h',
      ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
  · by_cases h : n ∈ B
    · rw [swapConfig_mem_left hd h, hu.renaming_inv.support_perm_restrict_iff.2 (fun m hm ↦ swapConfig_mem_right hm ω) n h,
        ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
    · rw [swapConfig_not_mem h h', swapConfig_not_mem h h']

open Finset in
theorem RelatesRealizations.exists_renaming_extending_local (hu : RelatesRealizations u B B') (hd : Disjoint B B') :
    ∃ h, Renaming h (B ∪ B') ∧ ∀ x : IndexedPartitionFiltration RichIndex, x.IsSupportedFiltration B → x.move h = x.move u := by
  have hi := swapDisjointImage_involutive hu hd
  refine ⟨⟨swapDisjointImage u B B', swapDisjointImage u B B', hi, hi⟩, ⟨fun ω ↦ ?_, fun ω ω' hω ↦ ?_⟩,
    fun x hx ↦ move_eq_of_cyl_and_cocyl_eq (fun ω ↦ ?_) ?_ hx⟩
  · show complCoordPartition (B ∪ B') (swapDisjointImage u B B' ω) ω
    refine complCoordPartition_iff.2 fun n hn ↦ ?_
    rw [mem_union, not_or] at hn
    exact swapConfig_not_mem hn.1 hn.2 ω
  · show coordPartition (B ∪ B') (swapDisjointImage u B B' ω) (swapDisjointImage u B B' ω')
    have hFiberCondition := coordPartition_iff.1 hω
    refine coordPartition_iff.2 fun n hn ↦ ?_
    rcases mem_union.1 hn with hn | hn
    · rw [swapConfig_mem_left hd hn, swapConfig_mem_left hd hn]
      exact hu.renaming_inv.support_perm_restrict_iff.2 (fun m hm ↦ hFiberCondition m (mem_union_right _ hm)) n hn
    · rw [swapConfig_mem_right hn, swapConfig_mem_right hn]
      exact hu.support_perm_restrict_iff.2 (fun m hm ↦ hFiberCondition m (mem_union_left _ hm)) n hn
  · exact coordPartition_iff.2 fun n hn ↦ swapConfig_mem_left hd hn ω
  · rw [hu.move_complCoord_eq]
    ext a b
    show complCoordPartition B (swapDisjointImage u B B' a) (swapDisjointImage u B B' b) ↔ complCoordPartition B' a b
    rw [complCoordPartition_iff, complCoordPartition_iff]
    constructor
    · intro h n hn
      by_cases hB : n ∈ B
      · refine hu.support_perm_restrict_iff.1 (fun m hm ↦ ?_) n hB
        rw [← swapConfig_mem_right hm, ← swapConfig_mem_right hm]
        exact h m (disjoint_right.1 hd hm)
      · simpa only [swapConfig_not_mem hB hn] using h n hB
    · intro h n hn
      by_cases hB' : n ∈ B'
      · rw [swapConfig_mem_right hB', swapConfig_mem_right hB']
        exact hu.support_perm_restrict_iff.2 (fun m hm ↦ h m (disjoint_left.1 hd hm)) n hB'
      · rw [swapConfig_not_mem hn hB', swapConfig_not_mem hn hB']
        exact h n hB'
end Swap

variable {A : Type} {s : Finset A} {u : A → Equiv.Perm (ConfigSpace RichIndex)} {B B' : A → Finset RichIndex}

private theorem exists_renaming_disjoint_pairs (hu : ∀ a ∈ s, RelatesRealizations (u a) (B a) (B' a))
    (hd : ∀ a ∈ s, Disjoint (B a) (B' a)) (hs : (s : Set A).PairwiseDisjoint fun a ↦ B a ∪ B' a) :
    ∃ h, Renaming h (s.biUnion fun a ↦ B a ∪ B' a) ∧
      ∀ a ∈ s, ∀ x : IndexedPartitionFiltration RichIndex, x.IsSupportedFiltration (B a) → x.move h = x.move (u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.trivialObject _, by simp⟩
  | insert b s hb ih =>
    obtain ⟨h₁, hr₁, hm₁⟩ := ih (fun a ha ↦ hu a (Finset.mem_insert_of_mem ha))
      (fun a ha ↦ hd a (Finset.mem_insert_of_mem ha)) (hs.subset (by simp))
    obtain ⟨h₀, hr₀, hm₀⟩ := (hu b (Finset.mem_insert_self b s)).exists_renaming_extending_local
      (hd b (Finset.mem_insert_self b s))
    have hdis : Disjoint (B b ∪ B' b) (s.biUnion fun a ↦ B a ∪ B' a) := by
      refine (Finset.disjoint_biUnion_right _ _ _).2 fun a ha ↦
        hs (by simp) (by simp [ha]) fun e ↦ hb (e ▸ ha)
    refine ⟨h₁ * h₀, ?_, fun a ha x hx ↦ ?_⟩
    · rw [Finset.biUnion_insert]
      exact (hr₁.mono Finset.subset_union_right).mul (hr₀.mono Finset.subset_union_left)
    rw [IndexedPartitionFiltration.move_mul]
    obtain rfl | ha := Finset.mem_insert.1 ha
    · rw [hm₀ x hx]
      exact ((hu a (Finset.mem_insert_self a s)).isSupportedFiltration_chainToFiltration hx).move_eq_self_of_disjoint hr₁
        (hdis.symm.mono_right Finset.subset_union_right)
    · rw [hx.move_eq_self_of_disjoint hr₀ (hdis.mono_right
        (Finset.subset_union_left.trans (Finset.subset_biUnion_of_mem (fun a ↦ B a ∪ B' a) ha))), hm₁ a ha x hx]

open Finset in
/-- Glues local support-preserving permutations on pairwise disjoint blocks into one finite-support permutation. -/
theorem exists_fin_perm_matching_family (hu : ∀ a ∈ s, RelatesRealizations (u a) (B a) (B' a)) (hB : (s : Set A).PairwiseDisjoint B)
    (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ h, IsFiniteRenaming h ∧ ∀ a ∈ s, ∀ x : IndexedPartitionFiltration RichIndex, x.IsSupportedFiltration (B a) → x.move h = x.move (u a) := by
  classical
  obtain ⟨σ, hσ, -, hDisjointShift, hfix⟩ := exists_disjoint_label_involution (s.biUnion B) (s.biUnion B')
  obtain ⟨w, hw, -, hCombinedMembership⟩ := exists_renaming_of_coord_perm σ (fun n ↦ congrArg (· + 2) (hσ n)) _ hfix
  have hC : ∀ a ∈ s, (B a).image σ ⊆ (s.biUnion B).image σ := fun a ha ↦
    image_subset_image (subset_biUnion_of_mem B ha)
  have hwc : ∀ a, RelatesRealizations w (B a) ((B a).image σ) := fun a ↦ ⟨(hCombinedMembership _).1, (hCombinedMembership _).2⟩
  have of_filtration_steps : ∀ a ∈ s, ∀ b ∈ s, Disjoint ((B a).image σ) (B' b) := fun a ha b hb ↦
    (hDisjointShift.mono (hC a ha) subset_union_left).mono_right (subset_biUnion_of_mem B' hb)
  obtain ⟨h₂, hr₂, hm₂⟩ := exists_renaming_disjoint_pairs (u := fun a ↦ u a * w⁻¹)
    (B := fun a ↦ (B a).image σ) (B' := B') (fun a ha ↦ (hu a ha).mul (hwc a).renaming_inv)
    (fun a ha ↦ of_filtration_steps a ha a ha) (fun a ha b hb hab ↦ by
      refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨?_, of_filtration_steps a ha b hb⟩,
        disjoint_union_right.2 ⟨(of_filtration_steps b hb a ha).symm, hB' ha hb hab⟩⟩
      exact (disjoint_image σ.injective).2 (hB ha hb hab))
  refine ⟨h₂ * w, IsFiniteRenaming.mul ⟨_, hr₂⟩ ⟨_, hw⟩, fun a ha x hx ↦ ?_⟩
  rw [IndexedPartitionFiltration.move_mul, hm₂ a ha _ ((hwc a).isSupportedFiltration_chainToFiltration hx), ← IndexedPartitionFiltration.move_mul, inv_mul_cancel_right]

/-- Predicate that a map on inputs is implemented by a finite-support permutation sending I to B. -/
def IsSupportCopy (φ : IndexedPartitionFiltration RichIndex → IndexedPartitionFiltration RichIndex) I B :=
  ∃ g, IsFiniteRenaming g ∧ RelatesRealizations g I B ∧ ∀ x : IndexedPartitionFiltration RichIndex, x.IsSupportedFiltration I → φ x = x.move g

namespace IsSupportCopy
variable {φ φ' : IndexedPartitionFiltration RichIndex → IndexedPartitionFiltration RichIndex} {I B B' : Finset RichIndex} {x : IndexedPartitionFiltration RichIndex}

theorem isSupportedFiltration_chainToFiltration (h : IsSupportCopy φ I B) (hx : x.IsSupportedFiltration I) : (φ x).IsSupportedFiltration B :=
  let ⟨_, _, hc, hφ⟩ := h
  hφ x hx ▸ hc.isSupportedFiltration_chainToFiltration hx

theorem norm (h : IsSupportCopy φ I B) (hx : x.IsSupportedFiltration I) : (φ x).norm = x.norm :=
  let ⟨_, hg, _, hφ⟩ := h
  hφ x hx ▸ IndexedPartitionFiltration.HasFiniteFiltrationSupport.norm_move_eq ⟨I, hx⟩ hg

theorem comp (h' : IsSupportCopy φ' B B') (h : IsSupportCopy φ I B) : IsSupportCopy (fun x ↦ φ' (φ x)) I B' := by
  obtain ⟨g, hg, hc, hφ⟩ := h
  obtain ⟨g', hg', hc', hφ'⟩ := h'
  refine ⟨g' * g, hg'.mul hg, hc'.mul hc, fun x hx ↦ ?_⟩
  show φ' (φ x) = _
  rw [hφ x hx, hφ' _ (hc.isSupportedFiltration_chainToFiltration hx), IndexedPartitionFiltration.move_mul]
end IsSupportCopy

theorem isSupportCopy_copy_coord (c : ℕ) I : IsSupportCopy (IndexedPartitionFiltration.embedCopyFiltration c) I (I.image (RichIndex.pairCopyEmbed c)) := by
  obtain ⟨g, h₁, h₂, h₃⟩ := exists_renaming_copy_embed c I
  exact ⟨g.1, g.2, ⟨h₁, h₂⟩, h₃⟩

theorem isSupportCopy_power_config {m} (c : ReplicationScheme m) j k :
    IsSupportCopy (IndexedPartitionFiltration.move (c.g j k).1) (c.I j) (c.I' j k) :=
  ⟨_, (c.g j k).2, ⟨c.move_coordPartition_eq j k, c.move_complCoord_eq j k⟩, fun _ _ ↦ rfl⟩

/-- Finds a single finite-support permutation aligning two pairwise disjoint families of support copies. -/
theorem exists_fin_perm_aligning_copies {I : A → Finset RichIndex} {φ φ' : A → IndexedPartitionFiltration RichIndex → IndexedPartitionFiltration RichIndex}
    (h : ∀ a ∈ s, IsSupportCopy (φ a) (I a) (B a)) (h' : ∀ a ∈ s, IsSupportCopy (φ' a) (I a) (B' a))
    (hB : (s : Set A).PairwiseDisjoint B) (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ g, IsFiniteRenaming g ∧ ∀ a ∈ s, ∀ x : IndexedPartitionFiltration RichIndex, x.IsSupportedFiltration (I a) → (φ a x).move g = φ' a x := by
  simp only [IsSupportCopy] at h h'
  choose! g hg using h
  choose! g' hg' using h'
  obtain ⟨k, hk, hIndexEq⟩ := exists_fin_perm_matching_family (u := fun a ↦ g' a * (g a)⁻¹)
    (fun a ha ↦ (hg' a ha).2.1.mul (hg a ha).2.1.renaming_inv) hB hB'
  refine ⟨k, hk, fun a ha x hx ↦ ?_⟩
  rw [(hg a ha).2.2 x hx, hIndexEq a ha _ ((hg a ha).2.1.isSupportedFiltration_chainToFiltration hx), ← IndexedPartitionFiltration.move_mul, inv_mul_cancel_right, (hg' a ha).2.2 x hx]

end Shukta.ReplicationInvariance
open Finset
namespace Shukta.ReplicationInvariance
set_option warn.classDefReducibility false

section Sum
variable {A A' : Type} (s : Finset A) (y : A → IndexedPartitionFiltration RichIndex)

open IndexedPartitionFiltration in
theorem joinVal_scale_comm {ξ} (hξ : 0 < ξ) : (joinVal s y).scaleFiltration ξ = joinVal s fun a ↦ (y a).scaleFiltration ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [joinVal_empty_eq_zero, joinVal_empty_eq_zero, zeroFiltration_scale_eq hξ]
  | @insert a s ha ih => rw [joinVal_insert_eq_add, joinVal_insert_eq_add, add_scale_distrib hξ, ih]

open IndexedPartitionFiltration in
theorem joinVal_move_comm g : (joinVal s y).move g = joinVal s fun a ↦ (y a).move g := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [joinVal_empty_eq_zero, joinVal_empty_eq_zero, zeroFiltration_move_eq]
  | @insert a s ha ih => rw [joinVal_insert_eq_add, joinVal_insert_eq_add, move_add, ih]

open IndexedPartitionFiltration in
theorem joinVal_congr_on_finset {s} {y y' : A → IndexedPartitionFiltration RichIndex} (h : ∀ a ∈ s, y a = y' a) :
    joinVal s y = joinVal s y' := by
  funext τ
  simp only [joinVal]
  rw [sup_congr rfl fun a ha ↦ congrFun (h a ha) τ, inf_congr rfl fun a ha ↦ congrFun (h a ha) τ]

open IndexedPartitionFiltration in
theorem joinVal_union [DecidableEq A] s' :
    joinVal (s ∪ s') y = (joinVal s y).add (joinVal s' y) := by
  funext τ
  by_cases hτ : τ ≤ 0 <;> simp [joinVal, add, hτ, sup_union, inf_union]

open IndexedPartitionFiltration in
theorem joinVal_image [DecidableEq A'] e (y : A' → IndexedPartitionFiltration RichIndex) :
    joinVal (s.image e) y = joinVal s fun a ↦ y (e a) := by
  funext τ
  by_cases hτ : τ ≤ 0 <;> simp [joinVal, hτ, sup_image, inf_image, Function.comp_def]

open IndexedPartitionFiltration in
theorem joinVal_sigma {T : A → Type} (t : ∀ a, Finset (T a)) (y : Sigma T → IndexedPartitionFiltration RichIndex) :
    joinVal (s.sigma t) y = joinVal s fun a ↦ joinVal (t a) fun b ↦ y ⟨a, b⟩ := by
  funext τ
  by_cases hτ : τ ≤ 0 <;> simp [joinVal, hτ, sup_sigma, inf_sigma]

open IndexedPartitionFiltration in
theorem joinVal_product t (y : A × A' → IndexedPartitionFiltration RichIndex) :
    joinVal (s ×ˢ t) y = joinVal s fun a ↦ joinVal t fun b ↦ y (a, b) := by
  funext τ
  by_cases hτ : τ ≤ 0 <;> simp [joinVal, hτ, sup_product_left, inf_product_left]

variable {s y} {B : A → Finset RichIndex}

theorem norm_sq_joinVal_disjoint (h : ∀ a ∈ s, (y a).IsSupportedFiltration (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    (IndexedPartitionFiltration.joinVal s y).norm ^ 2 = ∑ a ∈ s, (y a).norm ^ 2 := IndexedPartitionFiltration.norm_sq_joinVal_disjoint s y B h hd

open IndexedPartitionFiltration in
theorem weight_scheme_joinVal_comm (W : WeightedCopyScheme) (h : ∀ a ∈ s, (y a).IsSupportedFiltration (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    W.applyWeightedCopies (joinVal s y) = joinVal s fun a ↦ W.applyWeightedCopies (y a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [joinVal_empty_eq_zero, joinVal_empty_eq_zero, W.applyWeightedCopies_zero]
  | @insert a s ha ih =>
    have h' := fun b hb ↦ h b (mem_insert_of_mem hb)
    have hd' : (s : Set A).PairwiseDisjoint B := hd.subset (by simp)
    have hdis : Disjoint (B a) (s.biUnion B) := (disjoint_biUnion_right _ _ _).2 fun b hb ↦
      hd (by simp) (by simp [hb]) fun hab ↦ ha (hab ▸ hb)
    rw [joinVal_insert_eq_add, joinVal_insert_eq_add, W.applyWeightedCopies_add_disjoint (h a (mem_insert_self a s)) (isSupported_joinVal_disjoint s y B h' hd') hdis,
      ih h' hd']
end Sum

variable {m : ℕ}

/-- Weighted family of pairwise disjoint support copies used to compare sum and power schemes. -/
structure DisjointCopyFamily (I : Fin m → Finset RichIndex) (A : Type) where
  s : Finset A
  j : A → Fin m
  w : A → ℝ
  φ : A → IndexedPartitionFiltration RichIndex → IndexedPartitionFiltration RichIndex
  B : A → Finset RichIndex
  pos : ∀ a ∈ s, 0 < w a
  copy : ∀ a ∈ s, IsSupportCopy (φ a) (I (j a)) (B a)
  disjoint_base_supports : (s : Set A).PairwiseDisjoint B

namespace DisjointCopyFamily
variable {I : Fin m → Finset RichIndex} {A A' : Type} (𝓕 : DisjointCopyFamily I A) {t : Finset A} {x : Fin m → IndexedPartitionFiltration RichIndex}

def applyWeightedCopies (t : Finset A) (x : Fin m → IndexedPartitionFiltration RichIndex) :=
  IndexedPartitionFiltration.joinVal t fun a ↦ (𝓕.φ a (x (𝓕.j a))).scaleFiltration (𝓕.w a)

private theorem disjointCopyFamily_term_supp (hx : ∀ j, (x j).IsSupportedFiltration (I j)) {a} (ha : a ∈ 𝓕.s) :
    ((𝓕.φ a (x (𝓕.j a))).scaleFiltration (𝓕.w a)).IsSupportedFiltration (𝓕.B a) :=
  ((𝓕.copy a ha).isSupportedFiltration_chainToFiltration (hx _)).scaleFiltration (𝓕.pos a ha)

theorem isSupported_applyWeightedCopies (hx : ∀ j, (x j).IsSupportedFiltration (I j)) (ht : t ⊆ 𝓕.s) : (𝓕.applyWeightedCopies t x).IsSupportedFiltration (t.biUnion 𝓕.B) :=
  IndexedPartitionFiltration.isSupported_joinVal_disjoint t _ 𝓕.B (fun _ ha ↦ 𝓕.disjointCopyFamily_term_supp hx (ht ha)) (𝓕.disjoint_base_supports.subset (coe_subset.2 ht))

theorem disjointCopyFamily_norm_sq_eq_sum (hx : ∀ j, (x j).IsSupportedFiltration (I j)) (ht : t ⊆ 𝓕.s) :
    (𝓕.applyWeightedCopies t x).norm ^ 2 = ∑ a ∈ t, 𝓕.w a ^ 2 * (x (𝓕.j a)).norm ^ 2 := by
  unfold applyWeightedCopies
  rw [norm_sq_joinVal_disjoint (fun _ ha ↦ 𝓕.disjointCopyFamily_term_supp hx (ht ha)) (𝓕.disjoint_base_supports.subset (coe_subset.2 ht))]
  refine sum_congr rfl fun a ha ↦ ?_
  have hc := 𝓕.copy a (ht ha)
  rw [IndexedPartitionFiltration.HasFiniteFiltrationSupport.norm_scale_eq_mul ⟨_, hc.isSupportedFiltration_chainToFiltration (hx _)⟩ (𝓕.pos a (ht ha)), hc.norm (hx _), mul_pow]

theorem disjointCopyFamily_eval_split [DecidableEq A] (ht : t ⊆ 𝓕.s) (x : Fin m → IndexedPartitionFiltration RichIndex) :
    𝓕.applyWeightedCopies 𝓕.s x = (𝓕.applyWeightedCopies t x).add (𝓕.applyWeightedCopies (𝓕.s \ t) x) := by
  unfold applyWeightedCopies
  rw [← joinVal_union, union_sdiff_of_subset ht]

theorem disjointCopyFamily_support_sdiff_disjoint [DecidableEq A] (ht : t ⊆ 𝓕.s) : Disjoint (t.biUnion 𝓕.B) ((𝓕.s \ t).biUnion 𝓕.B) := by
  refine (disjoint_biUnion_left _ _ _).2 fun a ha ↦ (disjoint_biUnion_right _ _ _).2 fun b hb ↦ ?_
  have hb' := mem_sdiff.1 hb
  exact 𝓕.disjoint_base_supports (ht ha) hb'.1 fun hab ↦ hb'.2 (hab ▸ ha)

theorem exists_renaming_extending_local [DecidableEq A'] (𝓖 : DisjointCopyFamily I A') (ht : t ⊆ 𝓕.s) {e : A → A'} (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a) :
    ∃ g, IsFiniteRenaming g ∧ ∀ x : Fin m → IndexedPartitionFiltration RichIndex, (∀ j, (x j).IsSupportedFiltration (I j)) →
      (𝓕.applyWeightedCopies t x).move g = 𝓖.applyWeightedCopies (t.image e) x := by
  have he : ∀ a ∈ t, e a ∈ 𝓖.s := fun a ha ↦ mem (mem_image_of_mem e ha)
  obtain ⟨g, hg, hφ⟩ := exists_fin_perm_aligning_copies (s := t) (I := fun a ↦ I (𝓕.j a)) (φ := 𝓕.φ)
    (φ' := fun a ↦ 𝓖.φ (e a)) (B := 𝓕.B) (B' := fun a ↦ 𝓖.B (e a))
    (fun a ha ↦ 𝓕.copy a (ht ha))
    (fun a ha ↦ by rw [← hj a ha]; exact 𝓖.copy (e a) (he a ha))
    (𝓕.disjoint_base_supports.subset (coe_subset.2 ht))
    (fun a ha b hb hab ↦ 𝓖.disjoint_base_supports (he a ha) (he b hb) (inj.ne hab))
  refine ⟨g, hg, fun x hx ↦ ?_⟩
  unfold applyWeightedCopies
  rw [joinVal_move_comm, joinVal_image]
  refine joinVal_congr_on_finset fun a ha ↦ ?_
  rw [IndexedPartitionFiltration.scale_move_comm, hφ a ha _ (hx _), hj a ha, hw a ha]
end DisjointCopyFamily

private theorem disjoint_copy_image_of_ne {I I' : Finset RichIndex} {c c'} (h : Disjoint I I' ∨ c ≠ c') :
    Disjoint (I.image (RichIndex.pairCopyEmbed c)) (I'.image (RichIndex.pairCopyEmbed c')) := by
  rw [disjoint_left]
  rintro _ hz hz'
  obtain ⟨n, hn, rfl⟩ := mem_image.1 hz
  obtain ⟨n', hn', he⟩ := mem_image.1 hz'
  have hBasisEmbeddingOrPos := he
  obtain ⟨h1, h2⟩ := Prod.mk.inj hBasisEmbeddingOrPos
  obtain ⟨rfl, h3⟩ := Nat.pair_eq_pair.1 h2
  obtain rfl : n' = n := @Prod.ext ℕ ℕ n' n h1 h3
  rcases h with h | h
  · exact disjoint_left.1 h hn hn'
  · exact h rfl

variable (W : WeightedCopyScheme) (c : ReplicationScheme m) {x : Fin m → IndexedPartitionFiltration RichIndex}

theorem sumCopyFamily_pairwiseDisjoint : ((univ ×ˢ W.s : Finset (Fin m × ℕ)) : Set (Fin m × ℕ)).PairwiseDisjoint
    fun a ↦ (c.I a.1).image (RichIndex.pairCopyEmbed a.2) := by
  intro a _ b _ hab
  by_cases h : a.2 = b.2
  · exact disjoint_copy_image_of_ne (Or.inl (c.disjoint_base_supports fun h1 ↦ hab (Prod.ext h1 h)))
  · exact disjoint_copy_image_of_ne (Or.inr h)

/-- Disjoint copy family representing a weight scheme applied to an independent sum. -/
def sumCopyFamily : DisjointCopyFamily c.I (Fin m × ℕ) where
  s := univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2
  φ a := IndexedPartitionFiltration.embedCopyFiltration a.2
  B a := (c.I a.1).image (RichIndex.pairCopyEmbed a.2)
  pos _ ha := W.pos _ (mem_product.1 ha).2
  copy _ _ := isSupportCopy_copy_coord _ _
  disjoint_base_supports := sumCopyFamily_pairwiseDisjoint W c

theorem weight_scheme_sum_eq_copyFamily (hx : ∀ j, (x j).IsSupportedFiltration (c.I j)) :
    W.applyWeightedCopies (IndexedPartitionFiltration.listAddFiltration (List.ofFn x)) = (sumCopyFamily W c).applyWeightedCopies (sumCopyFamily W c).s x := by
  rw [IndexedPartitionFiltration.listAdd_ofFn_eq_joinVal, weight_scheme_joinVal_comm W (B := c.I) (fun j _ ↦ hx j) (fun _ _ _ _ hab ↦ c.disjoint_base_supports hab)]
  unfold DisjointCopyFamily.applyWeightedCopies
  rw [show (sumCopyFamily W c).s = univ ×ˢ W.s from rfl, joinVal_product]
  rfl

theorem powerCopyFamily_pairwiseDisjoint (s : Set (Σ j, Fin (c.q j) × ℕ)) :
    s.PairwiseDisjoint fun a ↦ (c.I' a.1 a.2.1).image (RichIndex.pairCopyEmbed a.2.2) := by
  rintro ⟨j, k, n⟩ _ ⟨j', k', n'⟩ _ hab
  by_cases hn : n = n'
  · subst hn
    refine disjoint_copy_image_of_ne (Or.inl (@c.disjoint_copies ⟨j, k⟩ ⟨j', k'⟩ ?_))
    rintro ⟨⟩
    exact hab rfl
  · exact disjoint_copy_image_of_ne (Or.inr hn)

theorem inv_sqrt_power_mult_pos j : 0 < 1 / √(c.q j) :=
  one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))

def finitePower : DisjointCopyFamily c.I (Σ j, Fin (c.q j) × ℕ) where
  s := univ.sigma fun _ ↦ univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2.2 * (1 / √(c.q a.1))
  φ a x := (x.move (c.g a.1 a.2.1).1).embedCopyFiltration a.2.2
  B a := (c.I' a.1 a.2.1).image (RichIndex.pairCopyEmbed a.2.2)
  pos _ ha := mul_pos (W.pos _ (mem_product.1 (mem_sigma.1 ha).2).2) (inv_sqrt_power_mult_pos c _)
  copy a _ := (isSupportCopy_copy_coord a.2.2 _).comp (isSupportCopy_power_config c a.1 a.2.1)
  disjoint_base_supports := powerCopyFamily_pairwiseDisjoint c _

open IndexedPartitionFiltration in
theorem weight_scheme_power_eq_copyFamily (hx : ∀ j, (x j).IsSupportedFiltration (c.I j)) : W.applyWeightedCopies (c.pow x) = (finitePower W c).applyWeightedCopies (finitePower W c).s x := by
  have hy : ∀ a ∈ (univ : Finset (Σ j, Fin (c.q j))),
      (((x a.1).move (c.g a.1 a.2).1).scaleFiltration (1 / √(c.q a.1))).IsSupportedFiltration (c.I' a.1 a.2) :=
    fun a _ ↦ ((isSupportCopy_power_config c a.1 a.2).isSupportedFiltration_chainToFiltration (hx a.1)).scaleFiltration (inv_sqrt_power_mult_pos c a.1)
  have hPowerOrMembershipBound : c.pow x = joinVal univ fun a : Σ j, Fin (c.q j) ↦
      ((x a.1).move (c.g a.1 a.2).1).scaleFiltration (1 / √(c.q a.1)) := by
    unfold ReplicationScheme.pow
    rw [listAdd_ofFn_eq_joinVal, ← univ_sigma_univ, joinVal_sigma]
    refine joinVal_congr_on_finset fun j _ ↦ ?_
    rw [listAdd_ofFn_eq_joinVal, joinVal_scale_comm _ _ (inv_sqrt_power_mult_pos c j)]
  rw [hPowerOrMembershipBound, weight_scheme_joinVal_comm W hy fun _ _ _ _ hab ↦ c.disjoint_copies hab]
  unfold DisjointCopyFamily.applyWeightedCopies
  rw [show (finitePower W c).s = univ.sigma fun _ ↦ univ ×ˢ W.s from rfl, joinVal_sigma, ← univ_sigma_univ,
    joinVal_sigma]
  refine joinVal_congr_on_finset fun j _ ↦ ?_
  rw [joinVal_product]
  refine joinVal_congr_on_finset fun k _ ↦ ?_
  rw [W.applyWeightedCopies_scale (inv_sqrt_power_mult_pos c j), WeightedCopyScheme.applyWeightedCopies, joinVal_scale_comm _ _ (inv_sqrt_power_mult_pos c j)]
  refine joinVal_congr_on_finset fun n _ ↦ ?_
  rw [scale_scale_eq_mul, mul_comm]
  rfl

end Shukta.ReplicationInvariance
end
open Filter Finset
noncomputable section
namespace Shukta.ReplicationInvariance

/-- Subset of a finite divisor set whose q-multiples fall outside the set. -/
def nonClosedDivisors (F : Finset ℕ) q := F.filter fun d ↦ d * q ∉ F

theorem card_nonClosedDivisors_mul_le F {q} (hq : q ≠ 0) q' :
    #(nonClosedDivisors F (q * q')) ≤ #(nonClosedDivisors F q) + #(nonClosedDivisors F q') := by
  have hsub : nonClosedDivisors F (q * q') ⊆ nonClosedDivisors F q ∪ (nonClosedDivisors F (q * q')).filter (· * q ∈ F) := by
    intro d hd
    by_cases d * q ∈ F <;> simp_all [nonClosedDivisors]
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_le_card_of_injOn (· * q) (fun d hd ↦ ?_) fun a _ b _ h ↦ mul_right_cancel₀ hq h
  simp_all [nonClosedDivisors, mul_assoc]

theorem nonClosedDivisors_prime_pow_le {N p n : ℕ} (hp : p.Prime) (h : p ^ n ∣ N) :
    #(nonClosedDivisors N.divisors p) * (n + 1) ≤ #N.divisors := by
  have key : ∀ d ∈ nonClosedDivisors N.divisors p, p ^ n ∣ d ∧ ¬ d * p ∣ N ∧ d ∣ N ∧ N ≠ 0 := by
    intro d hd
    obtain ⟨hd, hMulNotMemDiv⟩ := mem_filter.1 hd
    obtain ⟨⟨m, rfl⟩, hN⟩ := Nat.mem_divisors.1 hd
    have hIndexLtPrimePow : Nat.Coprime p m :=
      hp.coprime_iff_not_dvd.2 fun ⟨r, hr⟩ ↦ hMulNotMemDiv (Nat.mem_divisors.2 ⟨⟨r, by rw [hr]; ring⟩, hN⟩)
    exact ⟨(hIndexLtPrimePow.pow_left n).dvd_of_dvd_mul_right h,
      fun h' ↦ hMulNotMemDiv (Nat.mem_divisors.2 ⟨h', hN⟩), dvd_mul_right d m, hN⟩
  have up : ∀ {a b j j' : ℕ}, p ^ j ∣ a → p ^ j' ∣ b → a / p ^ j = b / p ^ j' → j < j' → a * p ∣ b := by
    intro a b j j' ⟨x, ha⟩ ⟨y, hb⟩ e hj
    subst ha hb
    simp only [Nat.mul_div_cancel_left _ (pow_pos hp.pos _)] at e
    rw [e, mul_right_comm, ← pow_succ]
    exact mul_dvd_mul_right (pow_dvd_pow p hj) _
  rw [← card_range (n + 1), ← card_product]
  refine card_le_card_of_injOn (fun z ↦ z.1 / p ^ z.2) (fun z hz ↦ ?_) fun z hz z' hz' e ↦ ?_
  · simp only [mem_coe, mem_product, mem_range] at hz
    obtain ⟨hd, -, hDivisorStep, hN⟩ := key _ hz.1
    exact Nat.mem_divisors.2 ⟨(Nat.div_dvd_of_dvd ((pow_dvd_pow p (by omega)).trans hd)).trans hDivisorStep, hN⟩
  · obtain ⟨a, j⟩ := z
    obtain ⟨b, j'⟩ := z'
    simp only [mem_coe, mem_product, mem_range] at hz hz' e
    have hd := key _ hz.1
    have hd' := key _ hz'.1
    have hk : p ^ j ∣ a := (pow_dvd_pow p (by omega)).trans hd.1
    have hk' : p ^ j' ∣ b := (pow_dvd_pow p (by omega)).trans hd'.1
    rcases lt_trichotomy j j' with hl | rfl | hl
    · exact absurd ((up hk hk' e hl).trans hd'.2.2.1) hd.2.1
    · rw [(Nat.div_left_inj hk hk').1 e]
    · exact absurd ((up hk' hk e.symm hl).trans hd.2.2.1) hd'.2.1

/-- Finset of positive divisors of (i!)^i forming a multiplicative Følner sequence. -/
def factorialPowDivisors (i : ℕ) := (i.factorial ^ i).divisors

theorem one_mem_factorialPowDivisors (i : ℕ) : 1 ∈ factorialPowDivisors i :=
  Nat.mem_divisors.2 ⟨one_dvd _, pow_ne_zero _ (Nat.factorial_ne_zero i)⟩
theorem pos_of_mem_factorialPowDivisors {i d : ℕ} (h : d ∈ factorialPowDivisors i) : 0 < d := Nat.pos_of_mem_divisors h

private theorem nonClosedDivisors_prime_mul_le {p i : ℕ} (hp : p.Prime) (hi : p ≤ i) :
    #(nonClosedDivisors (factorialPowDivisors i) p) * (i + 1) ≤ #(factorialPowDivisors i) :=
  nonClosedDivisors_prime_pow_le hp (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hi) i)

private theorem profileQuantile_bounded_on_Ioc {q : ℕ} (hq : q ≠ 0) :
    ∃ C m : ℕ, ∀ i ≥ m, #(nonClosedDivisors (factorialPowDivisors i) q) * (i + 1) ≤ C * #(factorialPowDivisors i) := by
  induction q using induction_on_primes with
  | zero => exact absurd rfl hq
  | one => exact ⟨0, 0, fun i _ ↦ by simp [nonClosedDivisors]⟩
  | prime_mul p a hp ih =>
    obtain ⟨C, m, h⟩ := ih (right_ne_zero_of_mul hq)
    refine ⟨C + 1, max m p, fun i hi ↦ ?_⟩
    have := Nat.mul_le_mul_right (i + 1) (card_nonClosedDivisors_mul_le (factorialPowDivisors i) hp.ne_zero a)
    nlinarith [nonClosedDivisors_prime_mul_le hp (le_of_max_le_right hi), h i (le_of_max_le_left hi)]

theorem eventually_nonClosedDivisors_le_mul {q : ℕ} (hq : q ≠ 0) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, (#(nonClosedDivisors (factorialPowDivisors i) q) : ℝ) ≤ δ * #(factorialPowDivisors i) := by
  intro δ hδ
  obtain ⟨C, m, h⟩ := profileQuantile_bounded_on_Ioc hq
  filter_upwards [eventually_ge_atTop m,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (C / δ)] with i hm hi
  have h1 : (#(nonClosedDivisors (factorialPowDivisors i) q) : ℝ) * (i + 1) ≤ C * #(factorialPowDivisors i) := by exact_mod_cast h i hm
  rw [div_le_iff₀ hδ] at hi
  exact le_of_mul_le_mul_right (by nlinarith [Nat.cast_nonneg (α := ℝ) #(factorialPowDivisors i)])
    (by positivity : (0 : ℝ) < i + 1)

open Nat in
theorem eventually_one_le_mul_card_divisors {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ i in atTop, 1 ≤ δ * #(factorialPowDivisors i) := by
  filter_upwards [eventually_nonClosedDivisors_le_mul two_ne_zero δ hδ] with i hi
  have hN := pow_pos (factorial_pos i) i
  have hmem : i.factorial ^ i ∈ nonClosedDivisors (factorialPowDivisors i) 2 :=
    mem_filter.2 ⟨mem_divisors.2 ⟨dvd_rfl, hN.ne'⟩,
    fun h' ↦ by have := le_of_dvd hN (mem_divisors.1 h').1; omega⟩
  exact le_trans (one_le_cast.2 (card_pos.2 ⟨_, hmem⟩)) hi

def frameOrthogonality (F : Finset ℕ) := (F.sigma range).image fun z ↦ Nat.pair z.1 z.2

theorem mem_divisorPairs_iff {F : Finset ℕ} {c} : c ∈ frameOrthogonality F ↔ c.unpair.1 ∈ F ∧ c.unpair.2 < c.unpair.1 := by
  simp only [frameOrthogonality, mem_image, mem_sigma, mem_range]
  constructor
  · rintro ⟨⟨a, b⟩, h, rfl⟩
    simpa using h
  · exact fun h ↦ ⟨⟨_, _⟩, h, Nat.pair_unpair c⟩

/-- Normalized weight 1/√(|F_i| * d) assigned to a divisor-remainder pair in the Følner scheme. -/
def divisorPairWeight (i c : ℕ) := 1 / √(#(factorialPowDivisors i) * c.unpair.1)

private theorem divisorPairWeight_sq (i c : ℕ) : divisorPairWeight i c ^ 2 = 1 / (#(factorialPowDivisors i) * c.unpair.1) := by
  rw [divisorPairWeight, div_pow, one_pow, Real.sq_sqrt (by positivity)]
private theorem card_factorialPowDivisors_pos (i : ℕ) : (0 : ℝ) < #(factorialPowDivisors i) := by
  exact_mod_cast card_pos.2 ⟨1, one_mem_factorialPowDivisors i⟩

open Nat in
theorem sum_divisorPairWeight_sq_eq_ratio (i : ℕ) {F} (hF : F ⊆ factorialPowDivisors i) :
    ∑ c ∈ frameOrthogonality F, divisorPairWeight i c ^ 2 = #F / #(factorialPowDivisors i) := by
  have hinj : Set.InjOn (fun z : (_ : ℕ) × ℕ ↦ pair z.1 z.2) ↑(F.sigma range) := by
    rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    obtain ⟨rfl, rfl⟩ := pair_eq_pair.1 h
    rfl
  rw [frameOrthogonality, sum_image hinj, sum_sigma, card_eq_sum_ones F, cast_sum, sum_div]
  refine sum_congr rfl fun a ha ↦ ?_
  have : (a : ℝ) ≠ 0 := by exact_mod_cast (pos_of_mem_factorialPowDivisors (hF ha)).ne'
  have := (card_factorialPowDivisors_pos i).ne'
  simp only [divisorPairWeight_sq, unpair_pair, sum_const, card_range, nsmul_eq_mul, cast_one]
  field_simp

theorem inv_sqrt_pos_of_pos {i c : ℕ} (hc : c ∈ frameOrthogonality (factorialPowDivisors i)) : 0 < divisorPairWeight i c := by
  exact one_div_pos.2 (Real.sqrt_pos.2 (mul_pos (card_factorialPowDivisors_pos i)
    (by exact_mod_cast pos_of_mem_factorialPowDivisors (mem_divisorPairs_iff.1 hc).1)))

def mapGeneratedSubspace (i : ℕ) : WeightedCopyScheme where
  s := frameOrthogonality (factorialPowDivisors i)
  w := divisorPairWeight i
  pos _ := inv_sqrt_pos_of_pos
  sq := by rw [sum_divisorPairWeight_sq_eq_ratio i subset_rfl, div_self (card_factorialPowDivisors_pos i).ne']

/-- The factorial-power Følner weight scheme has vanishing maximum weight. -/
theorem folner_weight_scheme_vanishing : WeightedCopyScheme.HasApproximateProjectivePair mapGeneratedSubspace := by
  intro ε hε
  filter_upwards [eventually_one_le_mul_card_divisors (pow_pos hε 2)] with i hi c hc
  have ha : (1 : ℝ) ≤ c.unpair.1 := by exact_mod_cast pos_of_mem_factorialPowDivisors (mem_divisorPairs_iff.1 hc).1
  have hN := card_factorialPowDivisors_pos i
  refine (pow_le_pow_iff_left₀ (inv_sqrt_pos_of_pos hc).le hε.le two_ne_zero).1 ?_
  show divisorPairWeight i c ^ 2 ≤ ε ^ 2
  rw [divisorPairWeight_sq, div_le_iff₀ (by positivity)]
  nlinarith

/-- Approximate weight-preserving injection scaling weights by 1/√q outside an error set of mass ≤ δ. -/
structure HasApproxScaleEmbed (W : WeightedCopyScheme) (q : ℕ) (δ : ℝ) (T : Finset ℕ) (e : Fin q × ℕ → ℕ) : Prop where
  sub : T ⊆ W.s
  mem : ∀ k, ∀ c ∈ T, e (k, c) ∈ W.s
  inj : Function.Injective e
  weight : ∀ k, ∀ c ∈ T, W.w (e (k, c)) = W.w c * (1 / √q)
  cellGradeComplement : ∑ c ∈ W.s \ T, W.w c ^ 2 ≤ δ

open Nat in
/-- The factorial-power Følner weight scheme eventually admits an approximate 1/√q scaling embedding. -/
theorem eventually_hasApproxScaleEmbed {q : ℕ} (hq : 0 < q) {δ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∃ T e, HasApproxScaleEmbed (mapGeneratedSubspace i) q δ T e := by
  filter_upwards [eventually_nonClosedDivisors_le_mul hq.ne' δ hδ] with i hi
  refine ⟨frameOrthogonality ((factorialPowDivisors i).filter (· * q ∈ factorialPowDivisors i)),
    fun z ↦ pair (z.2.unpair.1 * q) (z.2.unpair.2 * q + (z.1 : ℕ)), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro c hc
    simp_all [mem_divisorPairs_iff, mapGeneratedSubspace]
  · intro k c hc
    show pair (c.unpair.1 * q) (c.unpair.2 * q + k) ∈ frameOrthogonality (factorialPowDivisors i)
    obtain ⟨h1, h2⟩ := mem_divisorPairs_iff.1 hc
    have h3 := succ_mul _ q ▸ mul_le_mul_right q (succ_le_of_lt h2)
    rw [mem_divisorPairs_iff, unpair_pair]
    exact ⟨(mem_filter.1 h1).2, by have := k.isLt; omega⟩
  · rintro ⟨k, c⟩ ⟨k', c'⟩ h
    obtain ⟨h1, h2⟩ := pair_eq_pair.1 h
    rw [add_comm, add_comm (c'.unpair.2 * q)] at h2
    have e1 := congrArg (· % q) h2
    have e2 := congrArg (· / q) h2
    simp [add_mul_div_right _ _ hq, mod_eq_of_lt, div_eq_of_lt] at e1 e2
    refine Prod.ext (Fin.ext e1) ?_
    rw [← pair_unpair c, ← pair_unpair c', eq_of_mul_eq_mul_right hq h1, e2]
  · intro k c _
    show divisorPairWeight i _ = divisorPairWeight i c * (1 / √q)
    rw [divisorPairWeight, divisorPairWeight, unpair_pair, cast_mul, ← mul_assoc, Real.sqrt_mul (by positivity),
      one_div_mul_one_div]
  · have hsub : (mapGeneratedSubspace i).s \ frameOrthogonality ((factorialPowDivisors i).filter (· * q ∈ factorialPowDivisors i)) ⊆
        frameOrthogonality (nonClosedDivisors (factorialPowDivisors i) q) := by
      intro c hc
      have := mem_sdiff.1 hc
      simp only [mapGeneratedSubspace, mem_divisorPairs_iff, mem_filter, nonClosedDivisors] at this ⊢
      tauto
    refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans ?_
    exact (sum_divisorPairWeight_sq_eq_ratio i (filter_subset _ _)).trans_le ((div_le_iff₀ (card_factorialPowDivisors_pos i)).2 hi)

end Shukta.ReplicationInvariance
end
end
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space ReplicationInvariance
set_option warn.classDefReducibility false
universe u

section CopyFamilyEstimates
variable (P : LiftedShuktaModel) {f : FiltrationFunctional RichIndex} (hf : IsDominatedLocalValuation IndexedPartitionFiltration.HasFiniteFiltrationSupport P.J f) {ρ κ : Type} [Fintype ρ]
  [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ} (statusFlagWeight : HasStdBasisCols v) (β : κ → ℝ)
include hf statusFlagWeight

private theorem abs_val_add_disjoint_sub_le_sum_norm {I I' : Finset RichIndex} (hd : Disjoint I I') {a b : κ → IndexedPartitionFiltration RichIndex}
    (ha : ∀ i, (a i).IsSupportedFiltration I) (hb : ∀ i, (b i).IsSupportedFiltration I') :
    |f ⟨v, fun i ↦ (a i).add (b i), β⟩ - f ⟨v, a, β⟩| ≤ ∑ i, (b i).norm := by
  have pa : ∀ i, (a i).HasFiniteFiltrationSupport := fun i ↦ ⟨I, ha i⟩
  have pab : ∀ i, ((a i).add (b i)).HasFiniteFiltrationSupport := fun i ↦ ⟨_, (ha i).add (hb i) hd⟩
  have key : ∀ i, dist (P.F (a i)) (P.F ((a i).add (b i))) = (b i).norm := fun i ↦ by
    rw [P.add _ _ _ _ (ha i) (hb i) hd, dist_left_box_eq_radial_norm,
      (P.rep.degree_realization_endpoint_identity isAdmissibleClass_finiteSupport P.model ⟨I', hb i⟩).2]
  refine abs_sub_le_iff.2 ⟨(hf.sub_le_sum_base_pair isAdmissibleClass_finiteSupport P.model ⟨v, fun i ↦ (a i).add (b i), β⟩ a
    ⟨pab, statusFlagWeight⟩ pa).trans (Finset.sum_le_sum fun i _ ↦ ?_), (hf.sub_le_sum_base_pair isAdmissibleClass_finiteSupport P.model
    ⟨v, a, β⟩ (fun i ↦ (a i).add (b i)) ⟨pa, statusFlagWeight⟩ pab).trans (Finset.sum_le_sum fun i _ ↦ ?_)⟩
  · exact (P.rep.pair_val_zero_le_dist isAdmissibleClass_finiteSupport P.model (pab i) (pa i)).trans
      ((dist_comm _ _).trans (key i)).le
  · exact (P.rep.pair_val_zero_le_dist isAdmissibleClass_finiteSupport P.model (pa i) (pab i)).trans (key i).le
open Finset IndexedPartitionFiltration in
/-- Bounds the valuation difference between two partially matched disjoint copy families. -/
private theorem abs_val_copyFamily_diff_le_two_sum {m : ℕ} {I : Fin m → Finset RichIndex} {A A' : Type} [DecidableEq A]
    [DecidableEq A'] (𝓕 : DisjointCopyFamily I A) (𝓖 : DisjointCopyFamily I A') {t} (ht : t ⊆ 𝓕.s) {e : A → A'}
    (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a)
    {x : κ → Fin m → IndexedPartitionFiltration RichIndex} (hx : ∀ i j, (x i j).IsSupportedFiltration (I j))
    (total : ∀ i, (𝓕.applyWeightedCopies 𝓕.s (x i)).norm = (𝓖.applyWeightedCopies 𝓖.s (x i)).norm) :
    |f ⟨v, fun i ↦ 𝓕.applyWeightedCopies 𝓕.s (x i), β⟩ - f ⟨v, fun i ↦ 𝓖.applyWeightedCopies 𝓖.s (x i), β⟩| ≤
      2 * ∑ i, (𝓕.applyWeightedCopies (𝓕.s \ t) (x i)).norm := by
  obtain ⟨g, reindexSubspace, hg⟩ := 𝓕.exists_renaming_extending_local 𝓖 ht inj mem hj hw
  have sF : 𝓕.s \ t ⊆ 𝓕.s := sdiff_subset
  have hSdiffSubset : 𝓖.s \ t.image e ⊆ 𝓖.s := sdiff_subset
  have hLeftTailDiff := abs_val_add_disjoint_sub_le_sum_norm P hf statusFlagWeight β (𝓕.disjointCopyFamily_support_sdiff_disjoint ht) (fun i ↦ 𝓕.isSupported_applyWeightedCopies (hx i) ht)
    fun i ↦ 𝓕.isSupported_applyWeightedCopies (hx i) sF
  have hRightTailDiff := abs_val_add_disjoint_sub_le_sum_norm P hf statusFlagWeight β (𝓖.disjointCopyFamily_support_sdiff_disjoint mem) (fun i ↦ 𝓖.isSupported_applyWeightedCopies (hx i) mem)
    fun i ↦ 𝓖.isSupported_applyWeightedCopies (hx i) hSdiffSubset
  have mv : f ⟨v, fun i ↦ 𝓖.applyWeightedCopies (t.image e) (x i), β⟩ = f ⟨v, fun i ↦ 𝓕.applyWeightedCopies t (x i), β⟩ := by
    rw [← hf.degree_bounds_at_two_thousand.move ⟨v, fun i ↦ 𝓕.applyWeightedCopies t (x i), β⟩ g ⟨fun i ↦ ⟨_, 𝓕.isSupported_applyWeightedCopies (hx i) ht⟩, statusFlagWeight⟩ reindexSubspace]
    simp [FiltrationMatrixInput.mapFiltrations, hg _ (hx _)]
  have nR : ∀ i, (𝓖.applyWeightedCopies (𝓖.s \ t.image e) (x i)).norm ≤ (𝓕.applyWeightedCopies (𝓕.s \ t) (x i)).norm := fun i ↦ by
    have a1 := norm_sq_add_disjoint (𝓕.isSupported_applyWeightedCopies (hx i) ht) (𝓕.isSupported_applyWeightedCopies (hx i) sF) (𝓕.disjointCopyFamily_support_sdiff_disjoint ht)
    have a2 := norm_sq_add_disjoint (𝓖.isSupported_applyWeightedCopies (hx i) mem) (𝓖.isSupported_applyWeightedCopies (hx i) hSdiffSubset) (𝓖.disjointCopyFamily_support_sdiff_disjoint mem)
    rw [← 𝓕.disjointCopyFamily_eval_split ht, total i] at a1
    rw [← 𝓖.disjointCopyFamily_eval_split mem, ← hg _ (hx i), HasFiniteFiltrationSupport.norm_move_eq ⟨_, 𝓕.isSupported_applyWeightedCopies (hx i) ht⟩ reindexSubspace] at a2
    exact le_of_sq_le_sq (by linarith) (filtration_norm_nonneg _)
  have hS := sum_le_sum fun i (_ : i ∈ univ) ↦ nR i
  rw [funext fun i ↦ 𝓕.disjointCopyFamily_eval_split ht (x i), funext fun i ↦ 𝓖.disjointCopyFamily_eval_split mem (x i)]
  rw [abs_le] at hLeftTailDiff hRightTailDiff ⊢
  constructor <;> linarith [hLeftTailDiff.1, hLeftTailDiff.2, hRightTailDiff.1, hRightTailDiff.2]
open Finset in
omit hf statusFlagWeight in
private theorem powerCopyFamily_sdiff_norm_le {m : ℕ} {W} c {δ} (hδ : 0 ≤ δ)
    {T : Fin m → Finset ℕ} (hT : ∀ j, ∑ n ∈ W.s \ T j, W.w n ^ 2 ≤ δ ^ 2) {x : Fin m → IndexedPartitionFiltration RichIndex}
    (hx : ∀ j, (x j).IsSupportedFiltration (c.I j)) :
    ((finitePower W c).applyWeightedCopies ((finitePower W c).s \ univ.sigma fun j ↦ univ ×ˢ T j) x).norm ≤
      δ * √(∑ j, (x j).norm ^ 2) := by
  have e : (finitePower W c).s \ univ.sigma (fun j ↦ univ ×ˢ T j) =
      univ.sigma fun j ↦ univ ×ˢ (W.s \ T j) := by
    ext ⟨j, k, n⟩; simp [finitePower]
  rw [e]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [(finitePower W c).disjointCopyFamily_norm_sq_eq_sum hx (e ▸ sdiff_subset), mul_pow, Real.sq_sqrt (by positivity),
    sum_sigma, mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  have hq : (0 : ℝ) < c.q j := Nat.cast_pos.2 (c.pos j)
  simp only [finitePower, sum_product, sum_const, card_fin, nsmul_eq_mul]
  calc _ = (∑ n ∈ W.s \ T j, W.w n ^ 2) * (x j).norm ^ 2 := by
        simp only [sum_mul, mul_sum, mul_pow, div_pow, one_pow, Real.sq_sqrt hq.le]
        exact sum_congr rfl fun n _ ↦ by field_simp
    _ ≤ δ ^ 2 * (x j).norm ^ 2 := by gcongr; exact hT j
open Finset in
/-- Bounds the valuation difference between power and sum inputs under approximate scaling embeddings. -/
private theorem abs_val_power_sub_sum_le_mul_delta {m : ℕ} {W : WeightedCopyScheme} (c : ReplicationScheme m) {δ} (hδ : 0 ≤ δ)
    (hW : ∀ j, ∃ T e, HasApproxScaleEmbed W (c.q j) (δ ^ 2) T e) {x : κ → Fin m → IndexedPartitionFiltration RichIndex}
    (hx : ∀ i j, (x i j).IsSupportedFiltration (c.I j)) :
    |f ⟨v, fun i ↦ W.applyWeightedCopies (c.pow (x i)), β⟩ -
      f ⟨v, fun i ↦ W.applyWeightedCopies (IndexedPartitionFiltration.listAddFiltration (List.ofFn (x i))), β⟩| ≤
      δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2)) := by
  choose T e hA using hW
  rw [funext fun i ↦ weight_scheme_power_eq_copyFamily W c (hx i), funext fun i ↦ weight_scheme_sum_eq_copyFamily W c (hx i)]
  have inj : Function.Injective fun a : Σ j, Fin (c.q j) × ℕ ↦ (a.1, e a.1 a.2) := by
    rintro ⟨j, k, n⟩ ⟨j', k', n'⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((hA j).inj h)
    rfl
  refine (abs_val_copyFamily_diff_le_two_sum P hf statusFlagWeight β (finitePower W c) (sumCopyFamily W c)
    (t := univ.sigma fun j ↦ univ ×ˢ T j)
    (fun ⟨j, k, n⟩ ha ↦ by simpa [finitePower] using (hA j).sub (by simpa using ha)) inj
    (image_subset_iff.2 fun ⟨j, k, n⟩ ha ↦ by
      simpa [sumCopyFamily] using (hA j).mem k n (by simpa using ha))
    (fun _ _ ↦ rfl) (fun ⟨j, k, n⟩ ha ↦ (hA j).weight k n (by simpa using ha)) hx fun i ↦ by
    simp only [← weight_scheme_power_eq_copyFamily W c (hx i), ← weight_scheme_sum_eq_copyFamily W c (hx i), W.weightedCopies_norm_eq, c.hasFiniteSupport_replication_pow (hx i),
      c.replication_pow_norm_eq (hx i)]).trans ?_
  rw [mul_left_comm δ 2, mul_sum _ _ δ]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦
    powerCopyFamily_sdiff_norm_le c hδ (fun j ↦ (hA j).cellGradeComplement) (hx i)) two_pos.le
end CopyFamilyEstimates

open IndexedPartitionFiltration in
private theorem isPowerInvariant_of_folner_limit (P : LiftedShuktaModel) {f f' : FiltrationFunctional RichIndex} (hf : IsDominatedLocalValuation HasFiniteFiltrationSupport P.J f)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput RichIndex ρ κ),
      s.IsAdmissibleInput HasFiniteFiltrationSupport → Tendsto (fun i ↦ f (s.mapFiltrations (mapGeneratedSubspace i).applyWeightedCopies)) l (𝓝 (f' s))) :
    IsPowerInvariant f' := by
  intro m c ρ κ _ _ _ v x β statusFlagWeight hx
  have lim' := ((lim ⟨v, fun i ↦ c.pow (x i), β⟩ ⟨fun i ↦ (c.hasFiniteSupport_replication_pow (hx i)).1, statusFlagWeight⟩).sub
    (lim ⟨v, fun i ↦ listAddFiltration (List.ofFn (x i)), β⟩ ⟨fun i ↦ (c.hasFiniteSupport_replication_pow (hx i)).2, statusFlagWeight⟩)).abs
  have hC : 0 ≤ 2 * ∑ i, √(∑ j, (x i j).norm ^ 2) := by positivity
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_))
  have hδ := div_pos hε (add_pos_of_nonneg_of_pos hC one_pos)
  refine (le_of_tendsto lim' (((eventually_all.2 fun j ↦
    eventually_hasApproxScaleEmbed (c.pos j) (pow_pos hδ 2)).filter_mono hl).mono fun i hi ↦
      abs_val_power_sub_sum_le_mul_delta P hf statusFlagWeight β c hδ.le hi hx)).trans ?_
  rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith
/-- Constructs a vanishing weight scheme whose ultrafilter limits are automatically power invariant. -/
theorem exists_power_inv_weight_scheme : ∃ W : ℕ → WeightedCopyScheme, WeightedCopyScheme.HasApproximateProjectivePair W ∧
    ∀ (P : LiftedShuktaModel) (𝒰 : Ultrafilter ℕ) J Δ, (𝒰 : Filter ℕ) ≤ atTop → P.IsGaussianLimit W 𝒰 J Δ →
      IsPowerInvariant J ∧ ∀ ℓ, ℓ.Prime → IsPowerInvariant (Δ ℓ) := ⟨mapGeneratedSubspace, folner_weight_scheme_vanishing, fun P 𝒰 J Δ hl h ↦
    ⟨isPowerInvariant_of_folner_limit P P.model.densitySubgraph hl fun s hs ↦ (h s hs).1, fun ℓ hℓ ↦
      isPowerInvariant_of_folner_limit P (P.model.isDominatedLocalValuation_prime hℓ) hl fun s hs ↦ (h s hs).2 ℓ hℓ⟩⟩
end Shukta
namespace Shukta
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false
universe u

/-- Upgrades a lifted Shukta model to full ShuktaConstructionData via Gaussianizing ultralimit. -/
theorem LiftedShuktaModel.nonempty_shukta_construction_data (P : LiftedShuktaModel) : Nonempty ShuktaConstructionData := by
  obtain ⟨W, hW, pairCompatibility⟩ := exists_power_inv_weight_scheme
  have h := Nat.hyperfilter_le_atTop
  obtain ⟨J, Δ, hl⟩ := P.exists_gaussian_limit_vals W (hyperfilter ℕ)
  obtain ⟨M, F, r, gen⟩ := (hl.gaussianModel_isGaussianDegreeSystem h hW).scalar_extension_comparison isAdmissibleClass_finiteSupport
  obtain ⟨hPowerInvGlobal, hPowerInvPrime⟩ := pairCompatibility P _ J Δ h hl
  exact ⟨⟨⟨J, Δ, M, F, hl.gaussianModel_isGaussianDegreeSystem h hW, r, gen, hl.finiteProduct h hW r, hl.add h hW r, hl.lift h hW r,
    hl.common_lift_preserves_distance h hW r⟩, hl.exists_fin_subspace_presentation h hW r, hPowerInvGlobal, hPowerInvPrime⟩⟩
end Shukta
end
open MeasureTheory ProbabilityTheory
noncomputable section
namespace Shukta
open MetricCone

theorem gaussian_pair_law_congr_cov {p q r p' q' r'} (h₁ : p ^ 2 = p' ^ 2) (h₂ : p * q = p' * q')
    (h₃ : q ^ 2 + r ^ 2 = q' ^ 2 + r' ^ 2) a b :
    bivariateGaussianTailProb p q r a b = bivariateGaussianTailProb p' q' r' a b := by
  rw [← bivariateGaussianLaw_quadrant_eq, ← bivariateGaussianLaw_quadrant_eq, measure_prod_eq_of_bivariateMgf_pos (hasFiniteBivariateMgf_gaussianLaw p q r)
    (hasFiniteBivariateMgf_gaussianLaw p' q' r') fun s _ t _ ↦ ?_]
  have e : (s * p + t * q) ^ 2 + (t * r) ^ 2 = (s * p' + t * q') ^ 2 + (t * r') ^ 2 := by
    linear_combination s ^ 2 * h₁ + 2 * s * t * h₂ + t ^ 2 * h₃
  rw [bivariateMgf_gaussianLaw_eq, bivariateMgf_gaussianLaw_eq, e]

theorem integral_fst_sq_bivariateGaussian p q r : ∫ z, z.1 ^ 2 ∂bivariateGaussianLaw p q r = p ^ 2 := by
  have h := integral_bivariateGaussianLaw p 0 0 (f := fun z ↦ (z.1 - z.2) ^ 2) (by fun_prop)
  rw [integral_sub_sq_bivariateGaussian] at h
  simpa [integral_bivariateGaussianLaw p q r (f := fun z ↦ z.1 ^ 2) (by fun_prop)] using h.symm

theorem integral_snd_sq_bivariateGaussian p q r :
    ∫ z, z.2 ^ 2 ∂bivariateGaussianLaw p q r = q ^ 2 + r ^ 2 := by
  have h := integral_bivariateGaussianLaw 0 q r (f := fun z ↦ (z.1 - z.2) ^ 2) (by fun_prop)
  rw [integral_sub_sq_bivariateGaussian] at h
  simpa [integral_bivariateGaussianLaw p q r (f := fun z ↦ z.2 ^ 2) (by fun_prop), ← neg_add_rev, neg_sq]
    using h.symm

/-- Extracts squared norms and inner product from a bivariate Gaussian pair rank law. -/
theorem ValuedFiltration.norm_sq_and_inner_of_gaussian_pair {L} [NormalizedCompleteValuedLattice L] {x y : ValuedFiltration L} {p q r : ℝ}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = bivariateGaussianTailProb p q r a b) :
    radialNorm x ^ 2 = p ^ 2 ∧ conePairing x y = p * q ∧ radialNorm y ^ 2 = q ^ 2 + r ^ 2 := by
  have hMeasureSliceBounds := joint_slope_measure_eq_of_rectangle x y fun a b ↦ (bivariateGaussianLaw_quadrant_eq p q r a b).trans (h a b).symm
  have hx : radialNorm x ^ 2 = p ^ 2 := by
    rw [radial_norm_sq_eq_slope_second_moment, ← joint_slope_fst_map_eq_slope_measure x y, integral_map (by fun_prop) (by fun_prop), hMeasureSliceBounds,
      integral_fst_sq_bivariateGaussian]
  have hy : radialNorm y ^ 2 = q ^ 2 + r ^ 2 := by
    rw [radial_norm_sq_eq_slope_second_moment, ← joint_slope_snd_map_eq_slope_measure x y, integral_map (by fun_prop) (by fun_prop), hMeasureSliceBounds,
      integral_snd_sq_bivariateGaussian]
  refine ⟨hx, ?_, hy⟩
  rw [conePairing, hx, hy, dist_sq_eq_slope_difference_moment, hMeasureSliceBounds, integral_sub_sq_bivariateGaussian]
  ring

end Shukta
end
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false
universe u

namespace ShuktaConstructionData
variable (Z : ShuktaConstructionData)

theorem monotoneMajorant : HasGaussianPairLaw IndexedPartitionFiltration.HasFiniteFiltrationSupport Z.F := by
  intro I x x' hx hx' hc p q r hp hpq hq a b
  obtain ⟨p', q', r', h⟩ := Z.normal x x' hx hx'
  obtain ⟨h₁, h₂, h₃⟩ := ValuedFiltration.norm_sq_and_inner_of_gaussian_pair (x := Z.F x) (y := Z.F x') h
  have e := dist_sq_eq_norm_sq_sub_pairing (Z.F x) (Z.F x')
  rw [Z.rep.dist_realization_eq_chain_dist isAdmissibleClass_finiteSupport Z.model hx hx' hc, IndexedPartitionFiltration.l2Dist_sq_eq_innerProd_expand hc.1 hc.2.1] at e
  rw [(Z.rep.degree_realization_endpoint_identity isAdmissibleClass_finiteSupport Z.model hx).2, hc.1.norm_sq_eq_innerProd] at h₁ e
  rw [(Z.rep.degree_realization_endpoint_identity isAdmissibleClass_finiteSupport Z.model hx').2, hc.2.1.norm_sq_eq_innerProd] at h₃ e
  exact (h a b).trans (gaussian_pair_law_congr_cov (by linarith) (by linarith) (by linarith) a b)
open IndexedPartitionFiltration SubspaceSystem in
theorem finitePower {m : ℕ} (c : ReplicationScheme m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ)
    (x : κ → Fin m → IndexedPartitionFiltration RichIndex) (a : κ → ℝ) (h : ∀ i j, (x i j).IsSupportedFiltration (c.I j)) :
    RankedSubspaceSystem.subspaceRank (M := Z.M) (⨆ i, Sub.localFiltrationBoxDefect (fun r ↦ v r i) ((Z.F (c.pow (x i))).step (a i))) =
      RankedSubspaceSystem.subspaceRank (M := Z.M) (⨆ i, Sub.localFiltrationBoxDefect (fun r ↦ v r i)
        ((Z.F (listAddFiltration (List.ofFn (x i)))).step (a i))) := by
  classical
  let y : Option κ → Fin m → IndexedPartitionFiltration RichIndex := fun o ↦ o.elim (fun _ ↦ inducedConstruction) x
  have hy : ∀ o j, (y o j).IsSupportedFiltration (c.I j) := fun o j ↦
    match o with | none => isSupported_zeroFiltration | some i => h i j
  have key := Z.rep.rat_matrix_rank_eq_of_int_val_eq isAdmissibleClass_finiteSupport Z.model (fun o ↦ listAddFiltration (List.ofFn (y o)))
    (fun o ↦ c.pow (y o)) (fun o ↦ (c.hasFiniteSupport_replication_pow (hy o)).2) (fun o ↦ (c.hasFiniteSupport_replication_pow (hy o)).1)
    ⟨none, c.replication_pow_zero.2, c.replication_pow_zero.1⟩ (fun o ↦ by
      rw [← (c.hasFiniteSupport_replication_pow (hy o)).2.norm_eq_zero_iff_eq_zeroFiltration, ← (c.hasFiniteSupport_replication_pow (hy o)).1.norm_eq_zero_iff_eq_zeroFiltration, c.replication_pow_norm_eq (hy o)])
    (fun v' o β statusFlagWeight ↦ Z.power_inv_global c v' (fun i ↦ y (o i)) β statusFlagWeight fun i j ↦ hy _ _) v some a
  simp only [Sub.matrixSupSubspace, Finset.sup_univ_eq_iSup] at key
  exact key

/-- Assembles the rational FilteredSubspaceSystem from ShuktaConstructionData. -/
def toFilteredSubspaceSystem2 : FilteredSubspaceSystem ℚ where
  M := Z.M
  mass := Z.rep.mass
  F := Z.F
  act := (Z.rep.exists_equivariant_group_action isAdmissibleClass_finiteSupport Z.model Z.gen).choose
  subspace_action_preserves_rank := (Z.rep.exists_equivariant_group_action isAdmissibleClass_finiteSupport Z.model Z.gen).choose_spec.1
  realization_step_equivariant g x a h := (Z.rep.exists_equivariant_group_action isAdmissibleClass_finiteSupport Z.model Z.gen).choose_spec.2 g x a h
  chain := Z.monotoneMajorant
  normal := Z.normal
  scale _ _ hξ hx := Z.rep.realization_scale_eq_smul isAdmissibleClass_finiteSupport Z.model hx hξ
  add := Z.add
  lift := Z.lift
  common_lift_preserves_distance := Z.common_lift_preserves_distance
  power := Z.finitePower

end ShuktaConstructionData

end Shukta
end
end
end
