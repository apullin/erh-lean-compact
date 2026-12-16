module

public import Shukta.Ultraproduct.BinaryPartitionGaussianLimits
public import Mathlib

/-! Constructs power-invariant Gaussian ultralimits by Følner replication and develops prime-field reductions, determinant defect bounds, weighted rank entropy estimates, and projection certificates for elimination. -/

section
section
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false

namespace LiftedShuktaModel
variable (P : LiftedShuktaModel) (W : ℕ → WeightedCopyScheme) (𝒰 : Ultrafilter ℕ)
theorem joint_measure_weight_scheme_eq_weighted_sum (W : WeightedCopyScheme) {x x'} (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) :
    ValuedFiltration.jointSlopeMeasure (P.F (W.applyWeightedCopies x)) (P.F (W.applyWeightedCopies x')) = W.slopeMeasure (ValuedFiltration.jointSlopeMeasure (P.F x) (P.F x')) := by
  obtain ⟨I, hI⟩ := hx
  obtain ⟨I', hI'⟩ := hx'
  rw [W.weight_scheme_eq_joinVal_copies, W.weight_scheme_eq_joinVal_copies]
  exact P.joint_slope_measure_join_right (hI.isSupported_subset_mono Finset.subset_union_left) (hI'.isSupported_subset_mono Finset.subset_union_right)
    (c := fun c : W.s ↦ (c : ℕ)) Subtype.val_injective (w := fun c : W.s ↦ W.w c) (fun c ↦ W.pos c c.2) _

open ValuedFiltration in
variable {W} in
/-- Joint measures along vanishing weight schemes converge weakly with linear-growth moments to a bivariate Gaussian. -/
private theorem tendsto_joint_measure_bivariate_gaussian (hW : WeightedCopyScheme.HasApproximateProjectivePair W) {x x' : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) :
    ∃ p q r : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + r ^ 2 ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i ↦ ∫ z, f z ∂jointSlopeMeasure (P.F ((W i).applyWeightedCopies x)) (P.F ((W i).applyWeightedCopies x'))) atTop
          (𝓝 (∫ z, f z ∂bivariateGaussianLaw p q r)) := by
  set μ := jointSlopeMeasure (P.F x) (P.F x')
  have f1 := memLp_fst_joint_slope_measure (P.F x) (P.F x')
  have f2 := memLp_snd_joint_slope_measure (P.F x) (P.F x')
  have h2 : MemLp id 2 μ := memLp_prod_iff.2 ⟨f1, f2⟩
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
  · have e : ∫ z, (z.1 - z.2) ^ 2 ∂μ = ∫ z, z.1 ^ 2 ∂μ - 2 * ∫ z, z.1 * z.2 ∂μ + ∫ z, z.2 ^ 2 ∂μ := by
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

theorem IsGaussianLimit.gaussianModel_isGaussianDegreeSystem : IsGaussianDegreeSystem IndexedPartitionFiltration.HasFiniteFiltrationSupport J Δ := by
  have hGlobalWeightLimit : IsWeightFilterLimit 𝒰 W P.J J := ⟨fun s hs ↦ (hl s hs).1⟩
  refine ⟨hGlobalWeightLimit.degree_bounds_at_two_thousand P.model.degree_bounds_at_two_thousand, hGlobalWeightLimit.primeDefectBounds P.model.primeDefectBounds fun ℓ hℓ ↦ ⟨fun s hs ↦ (hl s hs).2 ℓ hℓ⟩,
    fun s i q hq hs hs' ↦ hGlobalWeightLimit.eq hs' hs fun n ↦ P.model.unit (s.mapFiltrations (W n).applyWeightedCopies) i q hq
      ((W n).weight_scheme_matrix_input_valid hs) ((W n).weight_scheme_matrix_input_valid hs'),
    fun s ξ hξ hs ↦ hGlobalWeightLimit.scaleFiltration P.model s hξ hs, fun s hs ↦ hGlobalWeightLimit.lift_limit_convex_shifts P.model s hs, fun I x x' ϑ hx hx' hc ↦ ?_⟩
  rw [← P.rep.dist_realization_eq_chain_dist isAdmissibleClass_finiteSupport P.model hx hx' hc]
  obtain ⟨p, q, r, hd, lim⟩ := P.tendsto_joint_measure_bivariate_gaussian hW hx hx'
  have insertGroupTagCoordinate : ∀ z : ℝ × ℝ, |max (z.1 - z.2 - ϑ) 0| ≤ (2 + |ϑ|) * (1 + ‖z‖) := fun z ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]
    have := mul_nonneg (abs_nonneg ϑ) (norm_nonneg z)
    have h1 : |z.1| ≤ ‖z‖ := norm_fst_le z
    have h2 : |z.2| ≤ ‖z‖ := norm_snd_le z
    exact max_le (by linarith [le_abs_self z.1, neg_abs_le z.2, neg_abs_le ϑ]) (by positivity)
  have t := (hl (FiltrationMatrixInput.commonRefinement x x' ϑ) ⟨fun b ↦ by cases b <;> simpa [FiltrationMatrixInput.commonRefinement], fun _ ↦ ⟨true, fun _ ↦ by simp [FiltrationMatrixInput.commonRefinement]⟩⟩).1
  simp only [WeightedCopyScheme.weight_scheme_pair_input_comm, P.rep.pair_val_eq_shift_add_excess_integral isAdmissibleClass_finiteSupport P.model ((W _).weight_scheme_preserves_fin_supp hx) ((W _).weight_scheme_preserves_fin_supp hx')] at t
  rw [← integral_excess_bivariateGaussian hd]
  exact tendsto_nhds_unique t (((lim _ _ (by fun_prop) insertGroupTagCoordinate).mono_left h𝒰).const_add ϑ)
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
private theorem IsGaussianLimit.eq_box_of_norm_and_pairing_bounds {y x x'} (hy : y.HasFiniteFiltrationSupport) (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport)
    (h : P.F y = P.F x ⊞₂ P.F x') : F y = F x ⊞₂ F x' := by
  have n := fun {z : IndexedPartitionFiltration RichIndex} (hz : z.HasFiniteFiltrationSupport) ↦ (r.degree_realization_endpoint_identity isAdmissibleClass_finiteSupport (hl.gaussianModel_isGaussianDegreeSystem h𝒰 hW) hz).2.trans (P.rep.degree_realization_endpoint_identity isAdmissibleClass_finiteSupport P.model hz).2.symm
  have hInnerPreserved : ∀ {a b : IndexedPartitionFiltration RichIndex}, a.HasFiniteFiltrationSupport → b.HasFiniteFiltrationSupport → conePairing (F a) (F b) = conePairing (P.F a) (P.F b) := fun ha hb ↦ by
    rw [conePairing, conePairing, n ha, n hb, hl.dist_eq_scaled_dist h𝒰 hW r ha hb]
  have nb : radialNorm (F x ⊞₂ F x') ^ 2 = radialNorm (P.F y) ^ 2 := by
    rw [radial_norm_sq_box, h, radial_norm_sq_box, n hx, n hx', hInnerPreserved hx hx']
  have e1 : dist (P.F x ⊞₂ P.F x') (P.F x) = radialNorm (P.F x') := by rw [dist_comm, dist_left_box_eq_radial_norm]
  have e2 : dist (P.F x ⊞₂ P.F x') (P.F x') = radialNorm (P.F x) := by rw [cone_box_comm, dist_comm, dist_left_box_eq_radial_norm]
  refine MetricCone.eq_box_of_norm_and_pairing_bounds ((n hy).trans ((sq_eq_sq₀ (radial_norm_nonneg _) (radial_norm_nonneg _)).1 nb).symm).le ?_
  rw [nb, hInnerPreserved hy hx, hInnerPreserved hy hx', h, conePairing, conePairing, e1, e2]
  linarith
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
  ⟨by rw [ConstraintTerm.move_mul, h.1, h'.1], by rw [ConstraintTerm.move_mul, h.2, h'.2]⟩

open ConstraintTerm in
theorem renaming_inv (h : RelatesRealizations g I B) : RelatesRealizations g⁻¹ B I :=
  ⟨by rw [← h.1, ← move_mul, inv_mul_cancel, move_one_eq_self], by rw [← h.2, ← move_mul, inv_mul_cancel, move_one_eq_self]⟩

theorem isSupportedFiltration_chainToFiltration (h : RelatesRealizations g I B) {x : IndexedPartitionFiltration RichIndex} (hx : x.IsSupportedFiltration I) : (x.move g).IsSupportedFiltration B :=
  hx.move h.1 h.2

theorem support_perm_restrict_iff (h : RelatesRealizations g I B) {ω ω'} :
    (∀ n ∈ B, g ω n = g ω' n) ↔ ∀ n ∈ I, ω n = ω' n := by
  rw [← coordPartition_iff, ← coordPartition_iff, ← h.1]
  show coordPartition I (g.symm (g ω)) (g.symm (g ω')) ↔ _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
end RelatesRealizations

open ConstraintTerm in
private theorem move_eq_of_cyl_and_cocyl_eq {B : Finset RichIndex} {g g'}
    (h1 : ∀ ω, coordPartition B (g.symm ω) (g'.symm ω)) (h2 : (complCoordPartition B).move g = (complCoordPartition B).move g')
    {x : IndexedPartitionFiltration RichIndex} (hx : x.IsSupportedFiltration B) : x.move g = x.move g' := by
  have key : ∀ Y : ConstraintTerm RichIndex, coordPartition B ≤ Y → Y.move g = Y.move g' := fun Y hY ↦ by
    ext a b
    show Y (g.symm a) (g.symm b) ↔ Y (g'.symm a) (g'.symm b)
    exact ⟨fun e ↦ Y.trans (Y.symm (hY (h1 a))) (Y.trans e (hY (h1 b))),
      fun e ↦ Y.trans (hY (h1 a)) (Y.trans e (Y.symm (hY (h1 b))))⟩
  funext t
  show move g (x t) = move g' (x t)
  by_cases ht : t ≤ 0
  · rw [hx.neg t ht, partition_move_inf, partition_move_inf, h2, key (x.truncateToFinset B t) le_sup_right]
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

open Finset in
theorem RelatesRealizations.exists_renaming_extending_local (hu : RelatesRealizations u B B') (hd : Disjoint B B') :
    ∃ h, Renaming h (B ∪ B') ∧ ∀ x : IndexedPartitionFiltration RichIndex, x.IsSupportedFiltration B → x.move h = x.move u := by
  have hi : Function.Involutive (swapDisjointImage u B B') := fun ω ↦ funext fun n ↦ by
    by_cases h' : n ∈ B'
    · rw [swapConfig_mem_right h', hu.support_perm_restrict_iff.2 (fun m hm ↦ swapConfig_mem_left hd hm ω) n h',
        ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    · by_cases h : n ∈ B
      · rw [swapConfig_mem_left hd h, hu.renaming_inv.support_perm_restrict_iff.2 (fun m hm ↦ swapConfig_mem_right hm ω) n h,
          ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
      · rw [swapConfig_not_mem h h', swapConfig_not_mem h h']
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
  · rw [hu.2]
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

open Finset in
private theorem exists_renaming_disjoint_pairs (hu : ∀ a ∈ s, RelatesRealizations (u a) (B a) (B' a))
    (hd : ∀ a ∈ s, Disjoint (B a) (B' a)) (hs : (s : Set A).PairwiseDisjoint fun a ↦ B a ∪ B' a) :
    ∃ h, Renaming h (s.biUnion fun a ↦ B a ∪ B' a) ∧
      ∀ a ∈ s, ∀ x : IndexedPartitionFiltration RichIndex, x.IsSupportedFiltration (B a) → x.move h = x.move (u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.trivialObject _, by simp⟩
  | insert b s hb ih =>
    obtain ⟨h1, hr1, hm1⟩ := ih (fun a ha ↦ hu a (mem_insert_of_mem ha))
      (fun a ha ↦ hd a (mem_insert_of_mem ha)) (hs.subset (by simp))
    obtain ⟨h0, hr0, hm0⟩ := (hu b (mem_insert_self b s)).exists_renaming_extending_local
      (hd b (mem_insert_self b s))
    have hdis : Disjoint (B b ∪ B' b) (s.biUnion fun a ↦ B a ∪ B' a) := by
      refine (disjoint_biUnion_right _ _ _).2 fun a ha ↦
        hs (by simp) (by simp [ha]) fun e ↦ hb (e ▸ ha)
    refine ⟨h1 * h0, ?_, fun a ha x hx ↦ ?_⟩
    · rw [biUnion_insert]
      exact (hr1.mono subset_union_right).mul (hr0.mono subset_union_left)
    rw [IndexedPartitionFiltration.move_mul]
    obtain rfl | ha := mem_insert.1 ha
    · rw [hm0 x hx]
      exact ((hu a (mem_insert_self a s)).isSupportedFiltration_chainToFiltration hx).move_eq_self_of_disjoint hr1
        (hdis.symm.mono_right subset_union_right)
    · rw [hx.move_eq_self_of_disjoint hr0 (hdis.mono_right
        (subset_union_left.trans (subset_biUnion_of_mem (fun a ↦ B a ∪ B' a) ha))), hm1 a ha x hx]

/-- Predicate that a map on inputs is implemented by a finite-support permutation sending I to B. -/
def IsSupportCopy (φ : IndexedPartitionFiltration RichIndex → IndexedPartitionFiltration RichIndex) I B :=
  ∃ g, IsFiniteRenaming g ∧ RelatesRealizations g I B ∧ ∀ x : IndexedPartitionFiltration RichIndex, x.IsSupportedFiltration I → φ x = x.move g


theorem isSupportCopy_copy_coord (c : ℕ) I : IsSupportCopy (IndexedPartitionFiltration.embedCopyFiltration c) I (I.image (RichIndex.pairCopyEmbed c)) := by
  obtain ⟨g, h1, h2, h3⟩ := exists_renaming_copy_embed c I
  exact ⟨g.1, g.2, ⟨h1, h2⟩, h3⟩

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
    ((𝓕.φ a (x (𝓕.j a))).scaleFiltration (𝓕.w a)).IsSupportedFiltration (𝓕.B a) := by
  obtain ⟨_, _, hc, hφ⟩ := 𝓕.copy a ha
  rw [hφ _ (hx _)]
  exact (hc.isSupportedFiltration_chainToFiltration (hx _)).scaleFiltration (𝓕.pos a ha)

theorem isSupported_applyWeightedCopies (hx : ∀ j, (x j).IsSupportedFiltration (I j)) (ht : t ⊆ 𝓕.s) : (𝓕.applyWeightedCopies t x).IsSupportedFiltration (t.biUnion 𝓕.B) :=
  IndexedPartitionFiltration.isSupported_joinVal_disjoint t _ 𝓕.B (fun _ ha ↦ 𝓕.disjointCopyFamily_term_supp hx (ht ha)) (𝓕.disjoint_base_supports.subset (coe_subset.2 ht))

theorem disjointCopyFamily_norm_sq_eq_sum (hx : ∀ j, (x j).IsSupportedFiltration (I j)) (ht : t ⊆ 𝓕.s) :
    (𝓕.applyWeightedCopies t x).norm ^ 2 = ∑ a ∈ t, 𝓕.w a ^ 2 * (x (𝓕.j a)).norm ^ 2 := by
  unfold applyWeightedCopies
  rw [IndexedPartitionFiltration.norm_sq_joinVal_disjoint _ _ _ (fun _ ha ↦ 𝓕.disjointCopyFamily_term_supp hx (ht ha)) (𝓕.disjoint_base_supports.subset (coe_subset.2 ht))]
  refine sum_congr rfl fun a ha ↦ ?_
  obtain ⟨g, hg, hc, hφ⟩ := 𝓕.copy a (ht ha)
  rw [hφ _ (hx _), IndexedPartitionFiltration.HasFiniteFiltrationSupport.norm_scale_eq_mul ⟨_, hc.isSupportedFiltration_chainToFiltration (hx _)⟩ (𝓕.pos a (ht ha)),
    IndexedPartitionFiltration.HasFiniteFiltrationSupport.norm_move_eq ⟨_, hx _⟩ hg, mul_pow]

theorem disjointCopyFamily_eval_split [DecidableEq A] (ht : t ⊆ 𝓕.s) (x : Fin m → IndexedPartitionFiltration RichIndex) :
    𝓕.applyWeightedCopies 𝓕.s x = (𝓕.applyWeightedCopies t x).add (𝓕.applyWeightedCopies (𝓕.s \ t) x) := by
  unfold applyWeightedCopies
  rw [← joinVal_union, union_sdiff_of_subset ht]

theorem disjointCopyFamily_support_sdiff_disjoint [DecidableEq A] (ht : t ⊆ 𝓕.s) : Disjoint (t.biUnion 𝓕.B) ((𝓕.s \ t).biUnion 𝓕.B) := by
  refine (disjoint_biUnion_left _ _ _).2 fun a ha ↦ (disjoint_biUnion_right _ _ _).2 fun b hb ↦ ?_
  have hb' := mem_sdiff.1 hb
  exact 𝓕.disjoint_base_supports (ht ha) hb'.1 fun hab ↦ hb'.2 (hab ▸ ha)

end DisjointCopyFamily

private theorem disjoint_copy_image_of_ne {I I' : Finset RichIndex} {c c'} (h : c = c' → Disjoint I I') :
    Disjoint (I.image (RichIndex.pairCopyEmbed c)) (I'.image (RichIndex.pairCopyEmbed c')) := by
  rw [disjoint_left]
  rintro _ hz hz'
  obtain ⟨n, hn, rfl⟩ := mem_image.1 hz
  obtain ⟨n', hn', he⟩ := mem_image.1 hz'
  obtain ⟨h1, h2⟩ := Prod.mk.inj he
  obtain ⟨rfl, h3⟩ := Nat.pair_eq_pair.1 h2
  obtain rfl : n' = n := @Prod.ext ℕ ℕ n' n h1 h3
  exact disjoint_left.1 (h rfl) hn hn'

variable (W : WeightedCopyScheme) (c : ReplicationScheme m) {x : Fin m → IndexedPartitionFiltration RichIndex}

/-- Disjoint copy family representing a weight scheme applied to an independent sum. -/
def sumCopyFamily : DisjointCopyFamily c.I (Fin m × ℕ) where
  s := univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2
  φ a := IndexedPartitionFiltration.embedCopyFiltration a.2
  B a := (c.I a.1).image (RichIndex.pairCopyEmbed a.2)
  pos _ ha := W.pos _ (mem_product.1 ha).2
  copy _ _ := isSupportCopy_copy_coord _ _
  disjoint_base_supports := by
    intro _ _ _ _ hab
    exact disjoint_copy_image_of_ne fun h ↦ c.disjoint_base_supports fun h1 ↦ hab (Prod.ext h1 h)

theorem weight_scheme_sum_eq_copyFamily (hx : ∀ j, (x j).IsSupportedFiltration (c.I j)) :
    W.applyWeightedCopies (IndexedPartitionFiltration.listAddFiltration (List.ofFn x)) = (sumCopyFamily W c).applyWeightedCopies (sumCopyFamily W c).s x := by
  rw [IndexedPartitionFiltration.listAdd_ofFn_eq_joinVal, weight_scheme_joinVal_comm W (B := c.I) (fun j _ ↦ hx j) (fun _ _ _ _ hab ↦ c.disjoint_base_supports hab)]
  unfold DisjointCopyFamily.applyWeightedCopies
  rw [show (sumCopyFamily W c).s = univ ×ˢ W.s from rfl, joinVal_product]
  rfl

theorem inv_sqrt_power_mult_pos j : 0 < 1 / √(c.q j) :=
  one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))

def finitePower : DisjointCopyFamily c.I (Σ j, Fin (c.q j) × ℕ) where
  s := univ.sigma fun _ ↦ univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2.2 * (1 / √(c.q a.1))
  φ a x := (x.move (c.g a.1 a.2.1).1).embedCopyFiltration a.2.2
  B a := (c.I' a.1 a.2.1).image (RichIndex.pairCopyEmbed a.2.2)
  pos _ ha := mul_pos (W.pos _ (mem_product.1 (mem_sigma.1 ha).2).2) (inv_sqrt_power_mult_pos c _)
  copy a _ := by
    obtain ⟨g, hg, hc, hφ⟩ := isSupportCopy_copy_coord a.2.2 (c.I' a.1 a.2.1)
    have hc' : RelatesRealizations (c.g a.1 a.2.1).1 _ _ := ⟨c.move_coordPartition_eq a.1 a.2.1, c.move_complCoord_eq a.1 a.2.1⟩
    exact ⟨g * _, hg.mul (c.g a.1 a.2.1).2, hc.mul hc', fun x hx ↦ by dsimp only; rw [hφ _ (hc'.isSupportedFiltration_chainToFiltration hx), IndexedPartitionFiltration.move_mul]⟩
  disjoint_base_supports := by
    rintro ⟨j, k, n⟩ _ ⟨j', k', n'⟩ _ hab
    exact disjoint_copy_image_of_ne fun hn ↦ @c.disjoint_copies ⟨j, k⟩ ⟨j', k'⟩ fun h ↦ hab (by subst hn; cases h; rfl)

open IndexedPartitionFiltration in
theorem weight_scheme_power_eq_copyFamily (hx : ∀ j, (x j).IsSupportedFiltration (c.I j)) : W.applyWeightedCopies (c.pow x) = (finitePower W c).applyWeightedCopies (finitePower W c).s x := by
  have hPowerOrMembershipBound : c.pow x = joinVal univ fun a : Σ j, Fin (c.q j) ↦
      ((x a.1).move (c.g a.1 a.2).1).scaleFiltration (1 / √(c.q a.1)) := by
    unfold ReplicationScheme.pow
    rw [listAdd_ofFn_eq_joinVal, ← univ_sigma_univ, joinVal_sigma]
    refine joinVal_congr_on_finset fun j _ ↦ ?_
    rw [listAdd_ofFn_eq_joinVal, joinVal_scale_comm _ _ (inv_sqrt_power_mult_pos c j)]
  rw [hPowerOrMembershipBound, weight_scheme_joinVal_comm W (fun (a : Σ j, Fin (c.q j)) _ ↦ ((hx a.1).move (c.move_coordPartition_eq a.1 a.2) (c.move_complCoord_eq a.1 a.2)).scaleFiltration (inv_sqrt_power_mult_pos c a.1))
    fun _ _ _ _ hab ↦ c.disjoint_copies hab]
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

theorem pos_of_mem_factorialPowDivisors {i d : ℕ} (h : d ∈ factorialPowDivisors i) : 0 < d := Nat.pos_of_mem_divisors h

private theorem nonClosedDivisors_prime_mul_le {p i : ℕ} (hp : p.Prime) (hi : p ≤ i) :
    #(nonClosedDivisors (factorialPowDivisors i) p) * (i + 1) ≤ #(factorialPowDivisors i) :=
  nonClosedDivisors_prime_pow_le hp (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hi) i)

theorem eventually_nonClosedDivisors_le_mul {q : ℕ} (hq : q ≠ 0) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, (#(nonClosedDivisors (factorialPowDivisors i) q) : ℝ) ≤ δ * #(factorialPowDivisors i) := by
  intro δ hδ
  obtain ⟨C, m, h⟩ : ∃ C m : ℕ, ∀ i ≥ m, #(nonClosedDivisors (factorialPowDivisors i) q) * (i + 1) ≤ C * #(factorialPowDivisors i) := by
    induction q using induction_on_primes with
    | zero => exact absurd rfl hq
    | one => exact ⟨0, 0, fun i _ ↦ by simp [nonClosedDivisors]⟩
    | prime_mul p a hp ih =>
      obtain ⟨C, m, h⟩ := ih (right_ne_zero_of_mul hq)
      refine ⟨C + 1, max m p, fun i hi ↦ ?_⟩
      have := Nat.mul_le_mul_right (i + 1) (card_nonClosedDivisors_mul_le (factorialPowDivisors i) hp.ne_zero a)
      nlinarith [nonClosedDivisors_prime_mul_le hp (le_of_max_le_right hi), h i (le_of_max_le_left hi)]
  filter_upwards [eventually_ge_atTop m,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (C / δ)] with i hm hi
  have h1 : (#(nonClosedDivisors (factorialPowDivisors i) q) : ℝ) * (i + 1) ≤ C * #(factorialPowDivisors i) := by exact_mod_cast h i hm
  rw [div_le_iff₀ hδ] at hi
  exact le_of_mul_le_mul_right (by nlinarith [Nat.cast_nonneg (α := ℝ) #(factorialPowDivisors i)])
    (by positivity : (0 : ℝ) < i + 1)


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
  exact_mod_cast card_pos.2 ⟨1, Nat.mem_divisors.2 ⟨one_dvd _, pow_ne_zero _ (Nat.factorial_ne_zero i)⟩⟩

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
  filter_upwards [eventually_nonClosedDivisors_le_mul two_ne_zero _ (pow_pos hε 2)] with i hi c hc
  have hP := pow_pos (Nat.factorial_pos i) i
  have hmem : i.factorial ^ i ∈ nonClosedDivisors (factorialPowDivisors i) 2 :=
    mem_filter.2 ⟨Nat.mem_divisors.2 ⟨dvd_rfl, hP.ne'⟩, fun h' ↦ by have := Nat.le_of_dvd hP (Nat.mem_divisors.1 h').1; omega⟩
  replace hi := le_trans (Nat.one_le_cast.2 (card_pos.2 ⟨_, hmem⟩)) hi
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
  classical
  have he : ∀ a ∈ t, e a ∈ 𝓖.s := fun a ha ↦ mem (mem_image_of_mem e ha)
  have h : ∀ a ∈ t, IsSupportCopy (𝓕.φ a) (I (𝓕.j a)) (𝓕.B a) := fun a ha ↦ 𝓕.copy a (ht ha)
  have h' : ∀ a ∈ t, IsSupportCopy (𝓖.φ (e a)) (I (𝓕.j a)) (𝓖.B (e a)) := fun a ha ↦ by rw [← hj a ha]; exact 𝓖.copy (e a) (he a ha)
  simp only [IsSupportCopy] at h h'
  choose! g hg using h
  choose! g' hg' using h'
  obtain ⟨σ, hσ, -, hDisjointShift, hfix⟩ := exists_disjoint_label_involution (t.biUnion 𝓕.B) (t.biUnion fun a ↦ 𝓖.B (e a))
  obtain ⟨w, hw', -, hCombinedMembership⟩ := exists_renaming_of_coord_perm σ (fun n ↦ congrArg (· + 2) (hσ n)) _ hfix
  have hwc : ∀ a, RelatesRealizations w (𝓕.B a) ((𝓕.B a).image σ) := fun a ↦ ⟨(hCombinedMembership _).1, (hCombinedMembership _).2⟩
  have of_filtration_steps : ∀ a ∈ t, ∀ b ∈ t, Disjoint ((𝓕.B a).image σ) (𝓖.B (e b)) := fun a ha b hb ↦
    (hDisjointShift.mono (image_subset_image (subset_biUnion_of_mem 𝓕.B ha)) subset_union_left).mono_right (subset_biUnion_of_mem (fun a ↦ 𝓖.B (e a)) hb)
  obtain ⟨h2, hr2, hm2⟩ := exists_renaming_disjoint_pairs (u := fun a ↦ g' a * (g a)⁻¹ * w⁻¹)
    (B := fun a ↦ (𝓕.B a).image σ) (B' := fun a ↦ 𝓖.B (e a)) (fun a ha ↦ ((hg' a ha).2.1.mul (hg a ha).2.1.renaming_inv).mul (hwc a).renaming_inv)
    (fun a ha ↦ of_filtration_steps a ha a ha) (fun a ha b hb hab ↦
      disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨(disjoint_image σ.injective).2 (𝓕.disjoint_base_supports (ht ha) (ht hb) hab), of_filtration_steps a ha b hb⟩,
        disjoint_union_right.2 ⟨(of_filtration_steps b hb a ha).symm, 𝓖.disjoint_base_supports (he a ha) (he b hb) (inj.ne hab)⟩⟩)
  have reindexSubspace := IsFiniteRenaming.mul ⟨_, hr2⟩ ⟨_, hw'⟩
  have hg : ∀ x : Fin m → IndexedPartitionFiltration RichIndex, (∀ j, (x j).IsSupportedFiltration (I j)) →
      (𝓕.applyWeightedCopies t x).move (h2 * w) = 𝓖.applyWeightedCopies (t.image e) x := fun x hx ↦ by
    unfold DisjointCopyFamily.applyWeightedCopies
    rw [joinVal_move_comm, joinVal_image]
    refine joinVal_congr_on_finset fun a ha ↦ ?_
    rw [IndexedPartitionFiltration.scale_move_comm, (hg a ha).2.2 _ (hx _), IndexedPartitionFiltration.move_mul,
      hm2 a ha _ ((hwc a).isSupportedFiltration_chainToFiltration ((hg a ha).2.1.isSupportedFiltration_chainToFiltration (hx _))),
      ← IndexedPartitionFiltration.move_mul, inv_mul_cancel_right, ← IndexedPartitionFiltration.move_mul, inv_mul_cancel_right,
      ← (hg' a ha).2.2 _ (hx _), hj a ha, hw a ha]
  have hLeftTailDiff := abs_val_add_disjoint_sub_le_sum_norm P hf statusFlagWeight β (𝓕.disjointCopyFamily_support_sdiff_disjoint ht) (fun i ↦ 𝓕.isSupported_applyWeightedCopies (hx i) ht)
    fun i ↦ 𝓕.isSupported_applyWeightedCopies (hx i) sdiff_subset
  have hRightTailDiff := abs_val_add_disjoint_sub_le_sum_norm P hf statusFlagWeight β (𝓖.disjointCopyFamily_support_sdiff_disjoint mem) (fun i ↦ 𝓖.isSupported_applyWeightedCopies (hx i) mem)
    fun i ↦ 𝓖.isSupported_applyWeightedCopies (hx i) sdiff_subset
  have mv : f ⟨v, fun i ↦ 𝓖.applyWeightedCopies (t.image e) (x i), β⟩ = f ⟨v, fun i ↦ 𝓕.applyWeightedCopies t (x i), β⟩ := by
    rw [← hf.degree_bounds_at_two_thousand.move ⟨v, fun i ↦ 𝓕.applyWeightedCopies t (x i), β⟩ (h2 * w) ⟨fun i ↦ ⟨_, 𝓕.isSupported_applyWeightedCopies (hx i) ht⟩, statusFlagWeight⟩ reindexSubspace]
    simp [FiltrationMatrixInput.mapFiltrations, hg _ (hx _)]
  have nR : ∀ i, (𝓖.applyWeightedCopies (𝓖.s \ t.image e) (x i)).norm ≤ (𝓕.applyWeightedCopies (𝓕.s \ t) (x i)).norm := fun i ↦ by
    have a1 := norm_sq_add_disjoint (𝓕.isSupported_applyWeightedCopies (hx i) ht) (𝓕.isSupported_applyWeightedCopies (hx i) sdiff_subset) (𝓕.disjointCopyFamily_support_sdiff_disjoint ht)
    have a2 := norm_sq_add_disjoint (𝓖.isSupported_applyWeightedCopies (hx i) mem) (𝓖.isSupported_applyWeightedCopies (hx i) sdiff_subset) (𝓖.disjointCopyFamily_support_sdiff_disjoint mem)
    rw [← 𝓕.disjointCopyFamily_eval_split ht, total i] at a1
    rw [← 𝓖.disjointCopyFamily_eval_split mem, ← hg _ (hx i), HasFiniteFiltrationSupport.norm_move_eq ⟨_, 𝓕.isSupported_applyWeightedCopies (hx i) ht⟩ reindexSubspace] at a2
    exact le_of_sq_le_sq (by linarith) (filtration_norm_nonneg _)
  have hS := sum_le_sum fun i (_ : i ∈ univ) ↦ nR i
  rw [funext fun i ↦ 𝓕.disjointCopyFamily_eval_split ht (x i), funext fun i ↦ 𝓖.disjointCopyFamily_eval_split mem (x i)]
  rw [abs_le] at hLeftTailDiff hRightTailDiff ⊢
  constructor <;> linarith [hLeftTailDiff.1, hLeftTailDiff.2, hRightTailDiff.1, hRightTailDiff.2]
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
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) two_pos.le
  have hE : (finitePower W c).s \ univ.sigma (fun j ↦ univ ×ˢ T j) = univ.sigma fun j ↦ univ ×ˢ (W.s \ T j) := by
    ext ⟨j, k, n⟩; simp [finitePower]
  rw [hE]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [(finitePower W c).disjointCopyFamily_norm_sq_eq_sum (hx i) (hE ▸ sdiff_subset), mul_pow, Real.sq_sqrt (by positivity), sum_sigma, mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  have hq : (0 : ℝ) < c.q j := Nat.cast_pos.2 (c.pos j)
  simp only [finitePower, sum_product, sum_const, card_fin, nsmul_eq_mul]
  calc _ = (∑ n ∈ W.s \ T j, W.w n ^ 2) * (x i j).norm ^ 2 := by
        simp only [sum_mul, mul_sum, mul_pow, div_pow, one_pow, Real.sq_sqrt hq.le]
        exact sum_congr rfl fun n _ ↦ by field_simp
    _ ≤ δ ^ 2 * (x i j).norm ^ 2 := by gcongr; exact (hA j).cellGradeComplement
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
/-- Upgrades a lifted Shukta model to full ShuktaConstructionData via Gaussianizing ultralimit. -/
theorem LiftedShuktaModel.nonempty_shukta_construction_data (P : LiftedShuktaModel) : Nonempty ShuktaConstructionData := by
  have h := Nat.hyperfilter_le_atTop
  have hW := folner_weight_scheme_vanishing
  have hl : P.IsGaussianLimit mapGeneratedSubspace (hyperfilter ℕ) _ _ := fun s hs ↦ ⟨(P.isWeightFilterLimit_ultrafilter P.model.densitySubgraph _ _).tendsto s hs,
    fun _ hℓ ↦ (P.isWeightFilterLimit_ultrafilter (P.model.isDominatedLocalValuation_prime hℓ) _ _).tendsto s hs⟩
  have G := hl.gaussianModel_isGaussianDegreeSystem h hW
  obtain ⟨M, F, r, gen⟩ := G.scalar_extension_comparison isAdmissibleClass_finiteSupport
  refine ⟨⟨⟨_, _, M, F, G, r, gen, ?_, fun I I' x x' hx hx' hd ↦ hl.eq_box_of_norm_and_pairing_bounds h hW r ⟨_, hx.add hx' hd⟩ ⟨_, hx⟩ ⟨_, hx'⟩ (P.add I I' x x' hx hx' hd),
    fun ϱ I x hx ↦ ?_, fun ϱ I x x' hx hx' ↦ by
      rw [hl.dist_eq_scaled_dist h hW r ⟨I, hx.lift ϱ.coe_nonneg⟩ ⟨I, hx'.lift ϱ.coe_nonneg⟩, hl.dist_eq_scaled_dist h hW r ⟨I, hx⟩ ⟨I, hx'⟩,
        P.common_lift_preserves_distance ϱ I x x' hx hx']⟩,
    fun x x' hx hx' ↦ ?_, isPowerInvariant_of_folner_limit P P.model.densitySubgraph h fun s hs ↦ (hl s hs).1,
    fun ℓ hℓ ↦ isPowerInvariant_of_folner_limit P (P.model.isDominatedLocalValuation_prime hℓ) h fun s hs ↦ (hl s hs).2 ℓ hℓ⟩⟩
  · intro I I' hd ι κ _ _ S T hS hT
    obtain ⟨w, rfl, hw⟩ := exists_term_of_generated_subspace hS
    obtain ⟨w', rfl, hw'⟩ := exists_term_of_generated_subspace hT
    obtain ⟨v, statusFlagWeight⟩ := SubspaceTerm.exists_term_tensor_subspace.{0} w w'
    have lim := hl.tendsto_term_eval_rank h hW r v
    simp only [statusFlagWeight] at lim
    refine tendsto_nhds_unique (lim.congr fun i ↦ P.prod _ _ ((mapGeneratedSubspace i).replicatedSupport_disjoint hd) _ _ (hw _ _ _ ?_) (hw' _ _ _ ?_))
      ((hl.tendsto_term_eval_rank h hW r w).mul (hl.tendsto_term_eval_rank h hW r w'))
    all_goals exact fun y a hy hyI ↦ ⟨_, a, (mapGeneratedSubspace i).weight_scheme_preserves_fin_supp hy, (mapGeneratedSubspace i).isSupported_applyWeightedCopies hyI, rfl⟩
  · rcases eq_or_ne ϱ 0 with rfl | hShiftNonneg
    · rw [NNReal.coe_zero, hx.lift_zero_eq_self, zero_smul_cone_point, box_zero_left]
    have hT : (IndexedPartitionFiltration.F (coordPartition I)).HasFiniteFiltrationSupport := ⟨I, IndexedPartitionFiltration.isSupported_stepFiltration le_rfl⟩
    have e := P.lift ϱ I x hx
    rw [← P.rep.realization_scale_eq_smul isAdmissibleClass_finiteSupport P.model hT hShiftNonneg] at e
    rw [← r.realization_scale_eq_smul isAdmissibleClass_finiteSupport G hT hShiftNonneg]
    exact hl.eq_box_of_norm_and_pairing_bounds h hW r ⟨I, hx.lift ϱ.coe_nonneg⟩ (isAdmissibleClass_finiteSupport.scale hT (by positivity)) ⟨I, hx⟩ e
  · obtain ⟨p, q, s, -, e⟩ := hl.pair_law_eq_map_of_flat_rep h hW r hx hx'
    exact ⟨p, q, s, fun a b ↦ (ValuedFiltration.joint_slope_real_Ici_prod_Ici (F x) (F x') a b).symm.trans (by rw [e, bivariateGaussianLaw_quadrant_eq])⟩
open ProbabilityTheory

theorem gaussian_pair_law_congr_cov {p q r p' q' r'} (h1 : p ^ 2 = p' ^ 2) (h2 : p * q = p' * q')
    (h3 : q ^ 2 + r ^ 2 = q' ^ 2 + r' ^ 2) a b :
    bivariateGaussianTailProb p q r a b = bivariateGaussianTailProb p' q' r' a b := by
  rw [← bivariateGaussianLaw_quadrant_eq, ← bivariateGaussianLaw_quadrant_eq, measure_prod_eq_of_bivariateMgf_pos (hasFiniteBivariateMgf_gaussianLaw p q r)
    (hasFiniteBivariateMgf_gaussianLaw p' q' r') fun s _ t _ ↦ ?_]
  have e : (s * p + t * q) ^ 2 + (t * r) ^ 2 = (s * p' + t * q') ^ 2 + (t * r') ^ 2 := by
    linear_combination s ^ 2 * h1 + 2 * s * t * h2 + t ^ 2 * h3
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

namespace ShuktaConstructionData
variable (Z : ShuktaConstructionData)

theorem monotoneMajorant : HasGaussianPairLaw IndexedPartitionFiltration.HasFiniteFiltrationSupport Z.F := by
  intro I x x' hx hx' hc p q r hp hpq hq a b
  obtain ⟨p', q', r', h⟩ := Z.normal x x' hx hx'
  have hM := ValuedFiltration.joint_slope_measure_eq_of_rectangle (Z.F x) (Z.F x') fun a b ↦ (bivariateGaussianLaw_quadrant_eq p' q' r' a b).trans (h a b).symm
  have h1 : radialNorm (Z.F x) ^ 2 = p' ^ 2 := by
    rw [ValuedFiltration.radial_norm_sq_eq_slope_second_moment, ← ValuedFiltration.joint_slope_fst_map_eq_slope_measure (Z.F x) (Z.F x'), integral_map (by fun_prop) (by fun_prop), hM,
      integral_fst_sq_bivariateGaussian]
  have h3 : radialNorm (Z.F x') ^ 2 = q' ^ 2 + r' ^ 2 := by
    rw [ValuedFiltration.radial_norm_sq_eq_slope_second_moment, ← ValuedFiltration.joint_slope_snd_map_eq_slope_measure (Z.F x) (Z.F x'), integral_map (by fun_prop) (by fun_prop), hM,
      integral_snd_sq_bivariateGaussian]
  have h2 : conePairing (Z.F x) (Z.F x') = p' * q' := by
    rw [conePairing, h1, h3, ValuedFiltration.dist_sq_eq_slope_difference_moment, hM, integral_sub_sq_bivariateGaussian]
    ring
  have e := dist_sq_eq_norm_sq_sub_pairing (Z.F x) (Z.F x')
  rw [Z.rep.dist_realization_eq_chain_dist isAdmissibleClass_finiteSupport Z.model hx hx' hc, IndexedPartitionFiltration.l2Dist_sq_eq_innerProd_expand hc.1 hc.2.1] at e
  rw [(Z.rep.degree_realization_endpoint_identity isAdmissibleClass_finiteSupport Z.model hx).2, hc.1.norm_sq_eq_innerProd] at h1 e
  rw [(Z.rep.degree_realization_endpoint_identity isAdmissibleClass_finiteSupport Z.model hx').2, hc.2.1.norm_sq_eq_innerProd] at h3 e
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
  have hc := fun o ↦ c.hasFiniteSupport_replication_pow (hy o)
  have key := Z.rep.rat_matrix_rank_eq_of_int_val_eq isAdmissibleClass_finiteSupport Z.model (fun o ↦ listAddFiltration (List.ofFn (y o)))
    (fun o ↦ c.pow (y o)) (fun o ↦ (hc o).2) (fun o ↦ (hc o).1)
    ⟨none, c.replication_pow_zero.2, c.replication_pow_zero.1⟩ (fun o ↦ by
      rw [← (hc o).2.norm_eq_zero_iff_eq_zeroFiltration, ← (hc o).1.norm_eq_zero_iff_eq_zeroFiltration, c.replication_pow_norm_eq (hy o)])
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
@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
open Function
open Sum Matrix Finset RankedSubspaceSystem ValuedFiltration IndexedPartitionFiltration Real FiltrationMatrixInput Set ShiftedLatticeFiltration SubspaceSystem.Sub Fintype LocalRankComparison
universe u

namespace LocalRankComparison
section
open ContinuousValuedLattice RichIndex
section
variable {N : Type} [AlphabetFamily N] {Q : IndexedPartitionFiltration N → Prop} {f : FiltrationFunctional N} {x x' : IndexedPartitionFiltration N}

theorem pair_input_valid (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (commonRefinement x x' ϑ).IsAdmissibleInput Q :=
  ⟨fun b ↦ by cases b
              exacts [hx, hx'], fun _ ↦ ⟨true, fun _ ↦ rfl⟩⟩
theorem pair_val_flip_shift (h : UniformDegreeEstimates Q f) (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    f (commonRefinement x x' ϑ) = ϑ + f (commonRefinement x' x (-ϑ)) := by
  have := h.pairInput_eq_pair_shift_add hx hx' 0 ϑ
  rw [h.pair_input_comm hx hx', h.pairInput_eq_pair_shift_add hx' hx, sub_zero, add_zero, zero_sub] at this
  linarith
variable (f x x') in
def scaledMidpointDistance (ϑ : ℝ) : ℝ := f (commonRefinement x x' ϑ) - ϑ + (f (commonRefinement x' x ϑ) - ϑ)

private theorem pair_input_map_eq φ (ϑ : ℝ) :
    (commonRefinement x x' ϑ).mapFiltrations φ = commonRefinement (φ x) (φ x') ϑ := by
  simp [mapFiltrations, commonRefinement, apply_ite]

theorem symPairExcess_move_invariant (h : UniformDegreeEstimates Q f) (hx : Q x) (hx' : Q x') {g : Equiv.Perm (ConfigSpace N)}
    (hg : IsFiniteRenaming g) : scaledMidpointDistance f (x.move g) (x'.move g) = scaledMidpointDistance f x x' := by
  funext ϑ
  simp [scaledMidpointDistance, ← h.move _ g (pair_input_valid hx hx' ϑ) hg, ← h.move _ g (pair_input_valid hx' hx ϑ) hg,
  pair_input_map_eq]
theorem symPairExcess_add_disjoint_eq (h : UniformDegreeEstimates HasFiniteFiltrationSupport f) {I I' : Finset N} (hI : x.IsSupportedFiltration I)
    (hI' : x'.IsSupportedFiltration I) {w : IndexedPartitionFiltration N} (hw' : w.IsSupportedFiltration I') (hd : Disjoint I I') :
    scaledMidpointDistance f (x.add w) (x'.add w) = scaledMidpointDistance f x x' := by
  funext ϑ
  simp [scaledMidpointDistance, ← h.context _ I I' w (pair_input_valid ⟨_, hI⟩ ⟨_, hI'⟩ ϑ)
   (fun b ↦ by cases b
               exacts [hI, hI']) ⟨_, hw'⟩ hw' hd,
  ← h.context _ I I' w (pair_input_valid ⟨_, hI'⟩ ⟨_, hI⟩ ϑ) (fun b ↦ by cases b
                                                                         exacts [hI', hI]) ⟨_, hw'⟩ hw' hd,
  pair_input_map_eq]
variable [DecidableEq N]

theorem shift_loss_eq_integral_excess (R : LocalSubspaceRealization Q f) (h : UniformDegreeEstimates Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X}
    (hn : n.pt.1 = R.U x) (hn' : n'.pt.1 = R.U x') (ϑ : ℝ) :
    local_scalar_map_eq_valuation_shift n n' ϑ = f (commonRefinement x x' ϑ) - ϑ := by
  have p : R.T.approx_tensor_pow (-ϑ) (R.U x') = (ShiftedValuedLattice.shift ϑ n'.pt).1 := by
    rw [← hn', R.T.shift_eq_lattice_shift_neg, neg_neg]
    rfl
  rw [← R.toReal_rel_shift_eq hx hx' h, ← hn, p, ShiftedLatticeSystem.rel_eq_ofReal_lattice_rel,
    ENNReal.toReal_ofReal (rel_nonneg _ _)]
  rfl
end

section
variable {q : ℕ} {I : Finset RichIndex} {x : Bool → IndexedPartitionFiltration RichIndex}

variable (x) in
def modularBasisCoordinates (A : Finset (Fin q)) (s : Fin q → Bool) : IndexedPartitionFiltration RichIndex :=
  IndexedPartitionFiltration.joinVal A fun i ↦ (x (s i)).embedCopyFiltration i

private theorem disjoint_copy_image_fin {i j : Fin q} (h : i ≠ j) :
    Disjoint (I.image (pairCopyEmbed i)) (I.image (pairCopyEmbed j)) := by
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨a, -, rfl⟩ ⟨b, -, e⟩
  exact h (Fin.ext (pairCopyEmbed_injective e).1.symm)
theorem disjoint_copy_image_cube_supp {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) :
    Disjoint (I.image (pairCopyEmbed i)) (A.biUnion fun j ↦ I.image (pairCopyEmbed j)) :=
  (disjoint_biUnion_right _ _ _).2 fun j hj ↦ disjoint_copy_image_fin (j := j) fun e ↦ h (e ▸ hj)
theorem cubeInput_insert (A : Finset (Fin q)) (i : Fin q) (s : Fin q → Bool) :
    modularBasisCoordinates x (insert i A) s = ((x (s i)).embedCopyFiltration i).add (modularBasisCoordinates x A s) :=
  joinVal_insert_eq_add A i _
theorem cubeInput_update_not_mem {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) (s : Fin q → Bool) (b : Bool) :
    modularBasisCoordinates x A (update s i b) = modularBasisCoordinates x A s := by
  unfold modularBasisCoordinates IndexedPartitionFiltration.joinVal
  funext t
  have e (j) (hj : j ∈ A) : (x (update s i b j)).embedCopyFiltration j t = (x (s j)).embedCopyFiltration j t := by
    grind
  split_ifs
  exacts [sup_congr rfl e, inf_congr rfl e]
variable (hx : ∀ b, (x b).IsSupportedFiltration I)
include hx

theorem cubeInput_supp (A : Finset (Fin q)) (s : Fin q → Bool) : (modularBasisCoordinates x A s).IsSupportedFiltration (A.biUnion fun j ↦ I.image (pairCopyEmbed j)) :=
  isSupported_joinVal_disjoint A _ _ (fun i _ ↦ (hx _).embedCopyFiltration i) fun _ _ _ _ ↦ disjoint_copy_image_fin
variable {f : FiltrationFunctional RichIndex} (h : UniformDegreeEstimates HasFiniteFiltrationSupport f)
include h

theorem symPairExcess_copy_flip (c : ℕ) (b : Bool) :
    scaledMidpointDistance f ((x b).embedCopyFiltration c) ((x !b).embedCopyFiltration c) = scaledMidpointDistance f (x true) (x false) := by
  obtain ⟨g, -, -, hg⟩ := exists_renaming_copy_embed c I
  rw [hg _ (hx b), hg _ (hx !b), symPairExcess_move_invariant h ⟨_, hx b⟩ ⟨_, hx !b⟩ g.2]
  cases b
  exacts [funext fun _ ↦ add_comm _ _, rfl]
theorem symPairExcess_cube_edge_eq (s : Fin q → Bool) (i : Fin q) :
    scaledMidpointDistance f (modularBasisCoordinates x .univ s) (modularBasisCoordinates x .univ (update s i !s i)) =
      scaledMidpointDistance f (x true) (x false) := by
  have hi := notMem_erase i univ
  rw [← insert_erase (mem_univ i), cubeInput_insert, cubeInput_insert, update_self,
    cubeInput_update_not_mem hi, symPairExcess_add_disjoint_eq h ((hx _).embedCopyFiltration i)
      ((hx _).embedCopyFiltration i) (cubeInput_supp hx _ s) (disjoint_copy_image_cube_supp hi)]
  exact symPairExcess_copy_flip hx h i (s i)
end

variable (Z : ShuktaConstructionData) {x x' : IndexedPartitionFiltration RichIndex}

theorem global_pair_val_eq_shift_add_excess (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) (ϑ : ℝ) :
    Z.J (commonRefinement x x' ϑ) = ϑ + gaussianExcessIntegral (dist (Z.F x) (Z.F x')) ϑ := by
  obtain ⟨p, q, r, hc⟩ := Z.normal x x' hx hx'
  have law : jointSlopeMeasure (Z.F x) (Z.F x') = bivariateGaussianLaw p q r :=
    measure_eq_of_real_Ici_prod_Ici fun a b ↦ by rw [joint_slope_real_Ici_prod_Ici, bivariateGaussianLaw_quadrant_eq, ← hc a b]
                                                 rfl
  have hd : dist (Z.F x) (Z.F x') ^ 2 = (p - q) ^ 2 + r ^ 2 := by
    rw [dist_sq_eq_slope_difference_moment, law, integral_sub_sq_bivariateGaussian]
  rw [Z.rep.pair_val_eq_shift_add_excess_integral isAdmissibleClass_finiteSupport Z.model hx hx' ϑ, law, integral_excess_bivariateGaussian hd]
theorem symPairExcess_global_eq_two_excess (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) :
    scaledMidpointDistance Z.J x x' = fun ϑ ↦ 2 * gaussianExcessIntegral (dist (Z.F x) (Z.F x')) ϑ := by
  funext ϑ
  rw [scaledMidpointDistance, global_pair_val_eq_shift_add_excess Z hx hx', global_pair_val_eq_shift_add_excess Z hx' hx, dist_comm]
  ring
theorem global_dist_sq_eq_two_integral_excess (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) : IntegrableOn (scaledMidpointDistance Z.J x x') (Ioi 0) ∧
    dist (Z.F x) (Z.F x') ^ 2 = 2 * ∫ ϑ in Ioi 0, scaledMidpointDistance Z.J x x' ϑ :=
  Z.rep.dist_sq_eq_norm_sq_sub_pairing isAdmissibleClass_finiteSupport Z.model hx hx'
theorem cubeInput_antipodal_dist_sq {q : ℕ} {I : Finset RichIndex} {x : Bool → IndexedPartitionFiltration RichIndex} (hx : ∀ b, (x b).IsSupportedFiltration I)
    (A : Finset (Fin q)) (s : Fin q → Bool) :
    dist (Z.F (modularBasisCoordinates x A s)) (Z.F (modularBasisCoordinates x A fun i ↦ !s i)) ^ 2 =
      A.card * dist (Z.F (x true)) (Z.F (x false)) ^ 2 := by
  induction A using Finset.induction_on with
  | empty => aesop
  | insert i A hi ih =>
    have h1 := (hx (s i)).embedCopyFiltration i
    have h2 := (hx !s i).embedCopyFiltration i
    have h3 := cubeInput_supp hx A s
    have h4 := cubeInput_supp hx A fun i ↦ !s i
    have hd := disjoint_copy_image_cube_supp (I := I) hi
    simp [cubeInput_insert]
    rw [Z.add _ _ _ _ h1 h3 hd, Z.add _ _ _ _ h2 h4 hd, Indep.dist_sq_convolve_eq_add_of_indep (Z.prod.indep_generated_of_disjoint_supports hd) (SubspaceSystem.isClosedFamily_generatedSubspaces _) (SubspaceSystem.isClosedFamily_generatedSubspaces _) Z.rep.mass
      (fun a ↦ .gen ⟨_, a, ⟨_, h1⟩, h1, rfl⟩) (fun a ↦ .gen ⟨_, a, ⟨_, h3⟩, h3, rfl⟩)
      (fun a ↦ .gen ⟨_, a, ⟨_, h2⟩, h2, rfl⟩) (fun a ↦ .gen ⟨_, a, ⟨_, h4⟩, h4, rfl⟩)
      ((Z.rep.degree_realization_endpoint_identity isAdmissibleClass_finiteSupport Z.model ⟨_, h1⟩).1.trans
        (Z.rep.degree_realization_endpoint_identity isAdmissibleClass_finiteSupport Z.model ⟨_, h2⟩).1.symm), ih,
      (global_dist_sq_eq_two_integral_excess Z ⟨_, h1⟩ ⟨_, h2⟩).2,
      symPairExcess_copy_flip hx Z.model.degree_bounds_at_two_thousand i (s i), ← (global_dist_sq_eq_two_integral_excess Z ⟨_, hx true⟩ ⟨_, hx false⟩).2,
      card_insert_of_notMem hi]
    grind
variable {ℓ : ℕ} (hℓ : ℓ.Prime)
include hℓ

theorem log_prime_mul_val_sub_prime_le {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : FiltrationMatrixInput RichIndex ρ κ}
    (hs : s.IsAdmissibleInput HasFiniteFiltrationSupport) {C : ℝ} (hC : ∀ sh w, IsTransportWeight s.v sh w → weightedLogEntropy s.v w ≤ C) :
    log ℓ * (Z.J s - Z.Δ ℓ s) ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨sh, w, -, hw, le⟩ := Z.model.primeDefectBounds.star s hs {ℓ} (by simpa) ε hε
  grind
theorem symPairExcess_global_sub_two_le_prime (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) (ϑ : ℝ) :
    scaledMidpointDistance Z.J x x' ϑ - 2 ≤ scaledMidpointDistance (Z.Δ ℓ) x x' ϑ := by
  have c (y y') (hy : HasFiniteFiltrationSupport y) (hy' : HasFiniteFiltrationSupport y') :=
    log_prime_mul_val_sub_prime_le Z hℓ (pair_input_valid hy hy' ϑ) (C := log 2) fun sh w hw ↦ by
      have row := hw.row ()
      simp at row
      have partitionEntropy := binEntropy_le_log_two (p := w () true)
      rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← row, add_sub_cancel_left] at partitionEntropy
      simpa [weightedLogEntropy, commonRefinement] using partitionEntropy
  have two : log 2 ≤ log ℓ := log_le_log two_pos (by exact_mod_cast hℓ.two_le)
  have := c x x' hx hx'
  have := c x' x hx' hx
  simp [scaledMidpointDistance]
  nlinarith [log_pos one_lt_two]
variable (R : LocalSubspaceRealization HasFiniteFiltrationSupport (Z.Δ ℓ))
include R

/-- Embeds finitely supported inputs into the prime place with squared distances given by symmetric excess integrals. -/
theorem exists_prime_place_embedding : ∃ n : Subtype HasFiniteFiltrationSupport → R.T.X, ∀ x x',
    IntegrableOn (scaledMidpointDistance (Z.Δ ℓ) x.1 x'.1) (Ioi 0) ∧ Antitone (scaledMidpointDistance (Z.Δ ℓ) x.1 x'.1) ∧
      (∀ ϑ, 0 ≤ scaledMidpointDistance (Z.Δ ℓ) x.1 x'.1 ϑ) ∧
        dist (n x) (n x') ^ 2 = 2 * ∫ ϑ in Ioi 0, scaledMidpointDistance (Z.Δ ℓ) x.1 x'.1 ϑ := by
  choose pt hp using fun y : Subtype _ ↦
    R.exists_filtered_elem isAdmissibleClass_finiteSupport Z.model (Z.model.isDominatedLocalValuation_prime hℓ) y.2
  refine ⟨pt, fun y y' ↦ ?_⟩
  have h := Z.model.primeDefectBounds.degree_bounds_at_two_thousand ℓ hℓ
  unfold scaledMidpointDistance
  simp [← shift_loss_eq_integral_excess R h y.2 y'.2 (hp y).1 (hp y').1, ← shift_loss_eq_integral_excess R h y'.2 y.2 (hp y').1 (hp y).1]
  exact ⟨(ShiftedLatticeFiltration.integrableOn_shift_loss_pos _ _).add (ShiftedLatticeFiltration.integrableOn_shift_loss_pos _ _),
    fun _ _ hr ↦ add_le_add (rel_le_rel_of_right_ge _ (monotone_filtration_shift_orbit _ hr))
      (rel_le_rel_of_right_ge _ (monotone_filtration_shift_orbit _ hr)),
    fun _ ↦ add_nonneg (rel_nonneg _ _) (rel_nonneg _ _),
    by rw [ShiftedLatticeFiltration.dist_eq_sqrt_integrated_shift_loss, sq_sqrt]
       exact mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi
      fun r _ ↦ add_nonneg (rel_nonneg _ _) (rel_nonneg _ _))⟩
/-- Hypercube CAT(0) comparison shows the prime excess integral dominates the global excess integral. -/
theorem integral_global_excess_le_prime {I : Finset RichIndex} {x : Bool → IndexedPartitionFiltration RichIndex} (hx : ∀ b, (x b).IsSupportedFiltration I) :
    ∫ ϑ in Ioi 0, scaledMidpointDistance Z.J (x true) (x false) ϑ ≤
      ∫ ϑ in Ioi 0, scaledMidpointDistance (Z.Δ ℓ) (x true) (x false) ϑ := by
  obtain ⟨placeEmbed, hPlaceEmbedSpec⟩ := exists_prime_place_embedding Z hℓ R
  have plus (b) : (x b).HasFiniteFiltrationSupport := ⟨I, hx b⟩
  have cont : Continuous (scaledMidpointDistance Z.J (x true) (x false)) :=
    symPairExcess_global_eq_two_excess Z (plus true) (plus false) ▸ continuous_const.mul (continuous_gaussian_excess _)
  refine integral_Ioi_le_of_scaled_bound (global_dist_sq_eq_two_integral_excess Z (plus true) (plus false)).1 fun n hn ξ hξ ↦ ?_
  have hDimPosReal : (0 : ℝ) < n := by simp_all
  have pc (s : Fin (n ^ 2) → Bool) : (modularBasisCoordinates x .univ s).HasFiniteFiltrationSupport :=
    ⟨_, cubeInput_supp hx _ s⟩
  have diag (s : Fin (n ^ 2) → Bool) :
      2 * ((n : ℝ) ^ 2 * (∫ t in 0..ξ, scaledMidpointDistance Z.J (x true) (x false) t) - 2 * n * ξ) ≤
        dist (placeEmbed ⟨_, pc s⟩) (placeEmbed ⟨_, pc fun i ↦ !s i⟩) ^ 2 := by
    obtain ⟨int, -, nn, hsq⟩ := hPlaceEmbedSpec ⟨_, pc s⟩ ⟨_, pc fun i ↦ !s i⟩
    have hCubeAntipodalDist : dist (Z.F (modularBasisCoordinates x .univ s)) (Z.F (modularBasisCoordinates x .univ fun i ↦ !s i)) =
        n * dist (Z.F (x true)) (Z.F (x false)) :=
      (sq_eq_sq₀ dist_nonneg (mul_nonneg hDimPosReal.le dist_nonneg)).1 (by
        rw [cubeInput_antipodal_dist_sq Z hx, card_univ, Fintype.card_fin]
        grind)
    have low := scaled_intervalIntegral_sub_le_Ioi cont int nn hDimPosReal hξ fun t ↦ by
      have g := symPairExcess_global_sub_two_le_prime Z hℓ (pc s) (pc fun i ↦ !s i) (n * t)
      simp [symPairExcess_global_eq_two_excess Z (pc _) (pc _), hCubeAntipodalDist, gaussian_excess_scale_homog hDimPosReal.le] at g
      simp [symPairExcess_global_eq_two_excess Z (plus true) (plus false)]
      linarith
    simp_all
  have key := (sum_le_sum fun s _ ↦ diag s).trans
    ((sum_cube_antipodal_dist_sq_le_edges _ fun s ↦ placeEmbed ⟨_, pc s⟩).trans_eq
      (sum_congr rfl fun s _ ↦ sum_congr rfl fun i _ ↦ by
        rw [(hPlaceEmbedSpec ⟨_, pc s⟩ ⟨_, pc _⟩).2.2.2, symPairExcess_cube_edge_eq hx (Z.model.primeDefectBounds.degree_bounds_at_two_thousand ℓ hℓ)]))
  simp at key
  nlinarith
/-- On nonnegative shifts, every prime valuation Δ ℓ agrees with the global valuation J on pairs. -/
theorem prime_delta_pair_eq_global_of_nonneg (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) {ϑ : ℝ} (hStepNonneg : 0 ≤ ϑ) :
    Z.Δ ℓ (commonRefinement x x' ϑ) = Z.J (commonRefinement x x' ϑ) := by
  obtain ⟨I, hI⟩ := tight_of_eventual_support_bound (fun b : Bool ↦ if b then x else x')
    fun b ↦ by aesop
  have P := (exists_prime_place_embedding Z hℓ R).choose_spec ⟨x, hx⟩ ⟨x', hx'⟩
  have le (t : ℝ) := And.intro (Z.model.primeDefectBounds.le ℓ hℓ _ (pair_input_valid hx hx' t))
    (Z.model.primeDefectBounds.le ℓ hℓ _ (pair_input_valid hx' hx t))
  have e := eq_of_le_and_integral_ge_Ioi P.1 (global_dist_sq_eq_two_integral_excess Z hx hx').1
    (fun t ↦ add_le_add (sub_le_sub_right (le t).1 _) (sub_le_sub_right (le t).2 _))
    (integral_global_excess_le_prime Z hℓ R hI) P.2.1 (symPairExcess_global_eq_two_excess Z hx hx' ▸ continuous_const.mul (continuous_gaussian_excess _)) hStepNonneg
  simp [scaledMidpointDistance] at e
  grind
end
variable (Z : ShuktaConstructionData) {ℓ : ℕ} (hℓ : ℓ.Prime) (R : LocalSubspaceRealization HasFiniteFiltrationSupport (Z.Δ ℓ)) (hp : HasGaussianPairFormula HasFiniteFiltrationSupport (Z.Δ ℓ))
  {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {x : κ → IndexedPartitionFiltration RichIndex} (hx : ∀ i, (x i).HasFiniteFiltrationSupport) (b : κ → ℝ)
include hℓ hp hx

theorem int_comb_limitStep_mem_C_and_le :
    matrixSupSubspace v (fun i ↦ R.upperRayWithBot (x i) (b i)) ∈ R.T.C ρ ∧
      matrixSupSubspace v (fun i ↦ R.upperRayWithBot (x i) (b i)) ≤ R.T.o.pow ρ :=
  have hr := fun i ↦ (R.limitStep_pure_and_rank_eq_tail isAdmissibleClass_finiteSupport (Z.model.isDominatedLocalValuation_prime hℓ).1 hp (hx i) (b i)).1
  ⟨ClosedSubspaceSystem.matrixSup_mem_closed v fun i ↦ (hr i).1, matrix_sup_le_pow_of_forall_le v fun i ↦ (hr i).2.1.trans_eq (subspace_pow_unit_eq _)⟩

/-- The local saturation rank of an integer matrix combination equals the global rational subspace rank. -/
theorem localLevelRank_zero_eq_global :
    R.T.endomorphismRank (R.T.saturateSubspace (matrixSupSubspace v fun i ↦ R.upperRayWithBot (x i) (b i))) =
      subspaceRank (matrixSpanSubspace v fun i ↦ (Z.F (x i)).step (b i)) := by
  classical
  have U := (Z.model.isDominatedLocalValuation_prime hℓ).1
  have H := fun i ↦ R.limitStep_pure_and_rank_eq_tail isAdmissibleClass_finiteSupport U hp (hx i)
  have A := fun i ↦ R.limitStep_antitone isAdmissibleClass_finiteSupport U hp (hx i)
  have m := fun t ↦ int_comb_limitStep_mem_C_and_le Z hℓ R hp v hx fun i ↦ t + b i
  let F t := R.T.endomorphismRank (R.T.saturateSubspace (matrixSupSubspace v fun i ↦ R.upperRayWithBot (x i) (t + b i)))
  let G t := subspaceRank (matrixSupSubspace (castIntMatrix ℚ v) fun i ↦ (Z.F (x i)).step (t + b i))
  have hf : Antitone F := fun t t' h ↦ sat_rank_mono_of_le (m t').1 (m t).1 (m t).2 (monomial_span_mono v fun i ↦ A i (by linarith))
  have hg : Antitone G := fun t t' h ↦ subspace_rank_mono (monomial_span_mono _ fun i ↦ (Z.F (x i)).anti (by linarith))
  let c δ : FiltrationMatrixInput RichIndex ρ (κ ⊕ ρ) := ⟨fromCols v 1, Sum.elim x fun _ ↦ inducedConstruction, Sum.elim (-b) fun _ ↦ δ⟩
  have cv δ : (c δ).IsAdmissibleInput HasFiniteFiltrationSupport :=
    ⟨rec hx fun _ ↦ isAdmissibleClass_finiteSupport.zero, fun j ↦ ⟨.inr j, fun j' ↦ rfl⟩⟩
  have S1 δ t : R.T.endomorphismRank (R.T.saturateSubspace (R.levelSubspace (c δ) t)) = if t ≤ δ then (card ρ : ℝ) else F t := by
    simp [LocalSubspaceRealization.levelSubspace, c]
    rw [int_comb_fromCols_one_eq_sup_pow (V := R.upperRayWithBot inducedConstruction (t - δ)) v fun _ ↦ rfl,
      R.limitStep_zero_eq_ite isAdmissibleClass_finiteSupport U hp]
    by_cases h : t ≤ δ <;> simp [h, F, sup_eq_right.2 (m t).2, sat_rank_o_pow_eq_card]
  have S2 δ t : matrixFiltrationIntegrand (c δ).v (fun i ↦ Z.F ((c δ).x i)) (c δ).β t =
      (if t ≤ δ then (card ρ : ℝ) else G t) - if t < 0 then (card ρ : ℝ) else 0 := by
    simp [matrixFiltrationIntegrand, matrixSpanSubspace_eq_matrixSup, c, fromCols_map, Matrix.map_one _ Int.cast_zero Int.cast_one]
    rw [int_comb_fromCols_one_eq_sup_pow (V := (Z.F inducedConstruction).step (t - δ)) _ fun _ ↦ rfl, Z.rep.zero,
      zero_filtration_step]
    by_cases h : t ≤ δ <;> simp [h, G, rank_top_eq_card_mul_system_rank, Z.rep.mass]
  have hI := @intervalIntegral_eq_of_trunc_integrals F G (fun r ↦ if r < 0 then (card ρ : ℝ) else 0) (card ρ) hf hg
    (fun δ ↦ ?_) (fun δ ↦ ?_) (fun δ ↦ ?_)
  have hu := tendsto_finsetSum univ fun i _ ↦ tendsto_sub_nhds_zero_iff.2 (tendsto_gaussian_tail_left (x i).norm (b i))
  rw [sum_const_zero] at hu
  simpa [F, G, matrixSpanSubspace_eq_matrixSup] using (le_at_zero_of_intervalIntegral_eq hf hg hI hu fun ε hε ↦ (ranked_int_comb_diff_le_sum (castIntMatrix ℚ v)
      fun i ↦ (Z.F (x i)).anti (by linarith)).trans_eq (sum_congr rfl fun i _ ↦ by
        simp [Z.rep.realization_step_rank_eq_gaussian isAdmissibleClass_finiteSupport Z.model, hx, neg_add_eq_sub])).antisymm
    (le_at_zero_of_intervalIntegral_eq hg hf (fun h ↦ (hI h).symm) hu fun ε hε ↦
      (sat_rank_int_comb_diff_le_sum v (fun i ↦ (H i _).1) (fun i ↦ (H i _).1) fun i ↦ A i (by linarith)).trans_eq
        (sum_congr rfl fun i _ ↦ by simp [H, neg_add_eq_sub]))
  any_goals simp only [← S1, ← S2]
  · exact (R.scaled_val_sandwich_integrals isAdmissibleClass_finiteSupport U hp _ (cv δ)).1
  · exact matrixFiltrationIntegrand_integrable Z.rep.mass (cv δ).2 _ _
  · have hs := cv δ
    generalize c δ = s at hs ⊢
    refine Eq.trans ?_ ((Z.rep.deg s hs).symm.trans (integralDegreeFunctional_eq_degree Z.F s))
    have hB := R.scaled_val_sandwich_integrals isAdmissibleClass_finiteSupport U hp s hs
    have hc ξ (hξ : 0 < ξ) : (s.scaleFiltration ξ).IsAdmissibleInput HasFiniteFiltrationSupport :=
      ⟨fun i ↦ isAdmissibleClass_finiteSupport.scale (hs.1 i) hξ, hs.2⟩
    have hm := fun r ↦ int_comb_limitStep_mem_C_and_le Z hℓ R hp s.v hs.1 fun i ↦ r - s.β i
    apply le_antisymm
    · refine le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone
        (fun n : ℕ ↦ (hB.2 (n + 1) 1 (by positivity) one_pos).1) hB.1
        (.of_forall fun r n m hnm ↦ sub_le_sub_right (monotoneOn_local_shift_div (hm r).1 (hm r).2
          n.cast_add_one_pos m.cast_add_one_pos (by simpa)) _)
        (.of_forall fun r ↦ ((ClosedSubspaceSystem.saturateSubspace_spec (hm r).1 (hm r).2).2.2.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).sub_const _)) fun n ↦
        le_of_mul_sub_const_le_mul fun ξ hξ ↦ (hB.2 _ ξ (by positivity) hξ).2.1.trans
          ((Z.model.primeDefectBounds.le ℓ hℓ _ (hc ξ hξ)).trans_eq (Z.model.scale s ξ hξ hs))
    · obtain ⟨C, hC⟩ := exists_upper_bound_weightedLogEntropy s.v
      refine le_of_mul_sub_const_le_mul (C := C / log ℓ) fun ξ hξ ↦ ?_
      have h := log_prime_mul_val_sub_prime_le Z hℓ (hc ξ hξ) hC
      rw [Z.model.scale s ξ hξ hs, ← le_div_iff₀' (log_pos (mod_cast hℓ.one_lt))] at h
      grind
end LocalRankComparison
namespace ShuktaConstructionData
variable (Z : ShuktaConstructionData)

theorem pair_val_eq_shift_add_excess_integral {ℓ : ℕ} (hℓ : ℓ.Prime) (R : LocalSubspaceRealization HasFiniteFiltrationSupport (Z.Δ ℓ)) {x x' : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport)
    (hx' : x'.HasFiniteFiltrationSupport) (ϑ : ℝ) : Z.Δ ℓ (commonRefinement x x' ϑ) = Z.J (commonRefinement x x' ϑ) :=
  (le_total 0 ϑ).elim (prime_delta_pair_eq_global_of_nonneg Z hℓ R hx hx') fun h ↦ by
    rw [pair_val_flip_shift (Z.model.isDominatedLocalValuation_prime hℓ).1 hx hx',
      pair_val_flip_shift Z.model.degree_bounds_at_two_thousand hx hx',
      prime_delta_pair_eq_global_of_nonneg Z hℓ R hx' hx (neg_nonneg.2 h)]
theorem prime_delta_has_gaussian_pair_formula {ℓ : ℕ} (hℓ : ℓ.Prime) (R : LocalSubspaceRealization HasFiniteFiltrationSupport (Z.Δ ℓ)) : HasGaussianPairFormula HasFiniteFiltrationSupport (Z.Δ ℓ) :=
  fun I x x' ϑ hx hx' hc ↦ (Z.pair_val_eq_shift_add_excess_integral hℓ R hx hx' ϑ).trans (by
    rw [global_pair_val_eq_shift_add_excess Z hx hx', Z.rep.dist_realization_eq_chain_dist isAdmissibleClass_finiteSupport Z.model hx hx' hc])

/-- Prime-local integral realization, equivariant action, and localization morphism for a prime ℓ. -/
structure PrimeLocalData (ℓ : ℕ) where
  R : LocalSubspaceRealization IndexedPartitionFiltration.HasFiniteFiltrationSupport (Z.Δ ℓ)
  act : R.T.SubspaceSystemAction (finiteRenamingGroup RichIndex)
  act_unit_equivariant : ∀ (g : finiteRenamingGroup RichIndex) x, x.HasFiniteFiltrationSupport → act.app g (R.U x) = R.U (x.move g.1)
  localizationMorphism : SaturatedSubspaceEmbedding Z.M R.T
  loc_step_eq_limit : ∀ x b, x.HasFiniteFiltrationSupport → localizationMorphism.localSubspaceOrderHom ((Z.F x).step b) = R.upperRayWithBot x b

/-- Constructs prime-local integral realization data for every prime ℓ. -/
theorem exists_prime_local_data {ℓ : ℕ} (hℓ : ℓ.Prime) : Nonempty (Z.PrimeLocalData ℓ) := by
  have hu := Z.model.isDominatedLocalValuation_prime hℓ
  obtain ⟨R⟩ := nonempty_lattice_rep isAdmissibleClass_finiteSupport Z.model hu
  have hp := Z.prime_delta_has_gaussian_pair_formula hℓ R
  obtain ⟨b, hb⟩ := exists_saturated_subspace_embedding Z.M Z.rep.mass R.T (indexedStepFamily HasFiniteFiltrationSupport Z.F)
    (fun p ↦ R.upperRayWithBot p.1.1 p.2) (by convert Z.gen
                                              ext
                                              simp [indexedStepFamily, stepSubspaceImage, eq_comm])
    (fun p ↦ (R.limitStep_pure_and_rank_eq_tail isAdmissibleClass_finiteSupport hu.degree_bounds_at_two_thousand hp p.1.2 p.2).1)
    ⟨(⟨inducedConstruction, isAdmissibleClass_finiteSupport.zero⟩, 0), by simp [indexedStepFamily, Z.rep.zero, zero_filtration_step],
      by simp [R.limitStep_zero_eq_ite isAdmissibleClass_finiteSupport hu.degree_bounds_at_two_thousand hp]⟩
    fun v a ↦ localLevelRank_zero_eq_global Z hℓ R hp v (fun i ↦ (a i).1.2) _
  exact ⟨⟨R, _, (R.exists_equivariant_group_action isAdmissibleClass_finiteSupport hu.1).choose_spec, b, fun x c hx ↦ hb (⟨x, hx⟩, c)⟩⟩

namespace PrimeLocalData
variable {Z} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.PrimeLocalData ℓ)
include hℓ
theorem has_prime_shift_action : D.R.T.IsPadicScalingAt ℓ := D.R.has_prime_shift_action hℓ isAdmissibleClass_finiteSupport Z.model
theorem exists_equivariant_local_action (g : finiteRenamingGroup RichIndex) {ι : Type} [Fintype ι] (S : Z.M.Sub ι) :
    D.act.app g (D.localizationMorphism.localSubspaceOrderHom S) = D.localizationMorphism.localSubspaceOrderHom ((Z.toFilteredSubspaceSystem2.act.hom g).app ι S) := by
  refine D.localizationMorphism.exists_equivariant_local_action Z.rep.mass _ Z.toFilteredSubspaceSystem2.subspace_action_preserves_rank _ Z.gen ?_ g S
  rintro g U ⟨x, c, hx, rfl⟩
  erw [D.loc_step_eq_limit x c hx, Z.toFilteredSubspaceSystem2.realization_step_equivariant g x c hx]
  exact (D.R.act_limitStep_equivariant isAdmissibleClass_finiteSupport (Z.model.isDominatedLocalValuation_prime hℓ).1 (Z.prime_delta_has_gaussian_pair_formula hℓ D.R) _ D.act_unit_equivariant g hx c).trans
    (D.loc_step_eq_limit _ c (isAdmissibleClass_finiteSupport.move hx g.2)).symm
end PrimeLocalData
end ShuktaConstructionData
namespace AdelicEntropyBound
section
open SubspaceSystem
section PP
variable {R : Type} [CommRing R] {M : SubspaceSystem.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem monomial_span_le_of_forall_map_le {v : Matrix ρ κ R} {U : κ → M.Sub Unit} {B : M.Sub ρ}
    (h : ∀ i, (U i).localFiltrationBoxDefect (fun j ↦ v j i) ≤ B) : matrixSupSubspace v U ≤ B :=
  by simp_all [matrixSupSubspace]
theorem matrixSup_fromCols_elim (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    matrixSupSubspace (fromCols v v') U = matrixSupSubspace v (fun i ↦ U (.inl i)) ⊔ matrixSupSubspace v' fun i ↦ U (.inr i) := by
  simp [matrixSupSubspace, ← univ_disjSum_univ, sup_disjSum, fromCols_apply_inl]
theorem mem_int_comb_one_iff [DecidableEq ρ] {U : ρ → M.Sub Unit} {x : ρ → M.W} :
    x ∈ (matrixSupSubspace (1 : Matrix ρ ρ R) U).1 ↔ ∀ j, (fun _ : Unit ↦ x j) ∈ (U j).1 := by
  rw [subspace_restrict_le]
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    convert mem_indexed_subspace_product.1 hy j using 1
    funext ⟨⟩
    show (∑ p : Unit × ρ, _) = _
    simp [sum_prod_type, one_apply]
  · intro h
    refine ⟨fun p ↦ x p.2, mem_indexed_subspace_product.2 h, funext fun j ↦ ?_⟩
    show (∑ p : Unit × ρ, _) = _
    simp [sum_prod_type, one_apply]
theorem int_comb_one_inf_pow_eq [DecidableEq ρ] (U : ρ → M.Sub Unit) (V : M.Sub Unit) :
    matrixSupSubspace (1 : Matrix ρ ρ R) U ⊓ V.pow ρ = matrixSupSubspace 1 fun j ↦ V ⊓ U j := by
  ext x
  simp [coe_subspace_inf, mem_int_comb_one_iff, mem_subspace_coordinate_power, forall_and, and_comm]
omit [Fintype ρ] in
theorem full_col_rank_of_unit_cols [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : HasStdBasisCols v) : IsSplitSurjective v := by
  classical
  choose f hf using h
  refine ⟨of fun i j ↦ if i = f j then 1 else 0, fun j j' ↦ ?_⟩
  simp [mul_apply, hf] <;> split_ifs
end PP

section Rel
variable {R : Type} [CommRing R] (M : RelativeRankSubspaceSystem.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem rel_sup_le_add_rel (A A' B : M.toSubspaceSystem.Sub ρ) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B :=
  (M.rel_triangle_bound _ (B ⊔ A') _).trans (add_le_add (M.rel_sup_sup_le A B A') (by simpa [sup_comm] using M.rel_sup_sup_le A' B B))
theorem rel_int_comb_le_sum_rel (v : Matrix ρ κ R) (U : κ → M.toSubspaceSystem.Sub Unit) (B : M.toSubspaceSystem.Sub ρ) :
    M.rel (matrixSupSubspace v U) B ≤ ∑ i, M.rel ((U i).localFiltrationBoxDefect fun j ↦ v j i) B := by
  unfold matrixSupSubspace
  induction (univ : Finset κ) using cons_induction with
  | empty => simp [M.rel_eq_zero_of_le]
  | cons a s ha ih =>
    rw [sup_cons, sum_cons]
    exact (rel_sup_le_add_rel M _ _ B).trans (add_le_add le_rfl ih)
theorem sum_rel_monotone_chain_eq_telescope {A : ℕ → M.toSubspaceSystem.Sub ρ} (h : Monotone A) (n : ℕ) :
    ∑ k ∈ range n, M.rel (A (k + 1)) (A k) = M.rel (A n) (A 0) := by
  induction n with
  | zero => simp [M.rel_eq_zero_of_le]
  | succ n ih => rw [sum_range_succ, ih, M.rel_add (h n.zero_le) (h n.le_succ), add_comm]
end Rel

section RankedSubspaceSystem
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {ρ : Type} [Fintype ρ]

theorem box_subspace_eq_int_comb_one [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    PolynomialFiltrations.coordinateProduct U = matrixSupSubspace (1 : Matrix ρ ρ K) U := by
  refine le_antisymm (fun x hx ↦ mem_int_comb_one_iff.2 fun j ↦ ?_) (le_iInf fun j x hx ↦ ?_)
  · convert mem_subspace_pullback.1 ((iInf_le _ j : PolynomialFiltrations.coordinateProduct U ≤ _) hx) using 1
    funext ⟨⟩
    show _ = ∑ i : ρ, _
    simp
  · refine mem_subspace_pullback.2 ?_
    convert (mem_int_comb_one_iff.1 hx) j using 1
    funext ⟨⟩
    show (∑ i : ρ, _) = _
    simp
theorem rank_sup_diff_le_of_le {A B : M.Sub ρ} (h : A ≤ B) (C : M.Sub ρ) :
    subspaceRank (B ⊔ C) - subspaceRank B ≤ subspaceRank (A ⊔ C) - subspaceRank A := by
  linarith [subspace_rank_modular B C, subspace_rank_modular A C, strictMono_subspace_rank.monotone (inf_le_inf_right C h)]
theorem rank_sup_col_defect_diff_le (t : Matrix ρ Unit K) {U U' : M.Sub Unit} (h : U ≤ U')
    {B : M.Sub ρ} (hB : U.map t ≤ B) :
    subspaceRank (B ⊔ U'.map t) - subspaceRank B ≤ subspaceRank U' - subspaceRank U := by
  linarith [sup_eq_right.2 (subspace_map_mono t h) ▸ rank_sup_diff_le_of_le hB (U'.map t), rank_eq_matrix_image_add_kernel t U, rank_eq_matrix_image_add_kernel t U', strictMono_subspace_rank.monotone (inf_le_inf_right ((⊥ : M.Sub ρ).pullbackTensorValuation t) h)]
theorem rank_int_comb_one_eq_sum [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    subspaceRank (matrixSupSubspace (1 : Matrix ρ ρ K) U) = ∑ j, subspaceRank (U j) := by
  have e := subspace_restrict_le (1 : Matrix ρ ρ K) U
  have hp : (matrixSupSubspace (1 : Matrix ρ ρ K) U).map
      (.of fun p j ↦ (1 : Matrix ρ ρ K) p.2 j) = indexedSubspaceProduct U := by
    rw [e]
    refine (subspace_map_map_eq_mul _ _ _).trans ?_
    convert subspace_map_one (indexedSubspaceProduct U) using 2
    ext ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩
    show (∑ k : ρ, _) = _
    simp [one_apply]
  rw [← subspace_rank_product_eq_sum U]
  exact le_antisymm (e ▸ subspace_rank_matrix_map_le _ _) (hp ▸ subspace_rank_matrix_map_le _ _)
end RankedSubspaceSystem
end
section
open SubspaceSystem
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def levelSubspace (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) : M.Sub ρ :=
  matrixSupSubspace (castIntMatrix K v) fun i ↦ (y i).step (a - β i)

theorem matrixFiltrationIntegrand_eq_val_sub (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) :
    matrixFiltrationIntegrand v y β a = subspaceRank (levelSubspace v y β a) - if a < 0 then (card ρ : ℝ) else 0 := by
  rw [matrixFiltrationIntegrand, matrixSpanSubspace_eq_matrixSup]
  rfl
theorem levelSubspace_antitone (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : Antitone (levelSubspace v y β) :=
  fun _ _ _ ↦ monomial_span_mono _ fun i ↦ (y i).anti (by linarith)
theorem step_col_defect_le_levelSubspace (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) (i : κ) :
    ((y i).step (a - β i)).localFiltrationBoxDefect (fun j ↦ (v j i : K)) ≤ levelSubspace v y β a :=
  col_defect_le_int_comb (M := M.toSubspaceSystem) (castIntMatrix K v) (fun i ↦ (y i).step (a - β i)) i
open intervalIntegral in
/-- Bounds a convex subgradient coordinate by an antitone majorant of the shifted rank increment. -/
theorem subgrad_le_of_step_shift_bound [DecidableEq ρ] (hm : M.totalValuation = 1) {v : Matrix ρ κ ℤ} (statusFlagWeight : HasStdBasisCols v)
    {y : κ → M.F}
    {β sh : κ → ℝ} (hSubgradBound : ∀ β', matrixFiltrationDegree v y β + ∑ i, sh i * (β' i - β i) ≤ matrixFiltrationDegree v y β') (k : κ) {g : ℝ → ℝ}
    (hg : Antitone g) (hNonnegativeOrCompatible : ∀ a, 0 ≤ g a) {c δ : ℝ} (hδ : 0 < δ)
    (h₁ : ∀ a, a ≤ c → ((y k).step (a - δ - β k)).localFiltrationBoxDefect (fun j ↦ (v j k : K)) ≤ levelSubspace v y β a)
    (h₂ : ∀ a, c < a → subspaceRank
      (levelSubspace v y β a ⊔ ((y k).step (a - δ - β k)).localFiltrationBoxDefect fun j ↦ (v j k : K)) -
      subspaceRank (levelSubspace v y β a) ≤ g (a - δ) - g a) : sh k ≤ g (c - δ) := by
  classical
  set β' := β + Pi.single k δ with hβ'
  have hs a : subspaceRank (levelSubspace v y β' a) ≤
      subspaceRank (levelSubspace v y β a ⊔ ((y k).step (a - δ - β k)).localFiltrationBoxDefect fun j ↦ (v j k : K)) :=
    strictMono_subspace_rank.monotone <| monomial_span_le_of_forall_map_le fun i ↦ by
      rcases eq_or_ne i k with rfl | hi
      · rw [show a - β' i = a - δ - β i by rw [hβ', Pi.add_apply, Pi.single_eq_same]
                                           ring]
        simp
      · exact le_sup_of_le_left (by simpa [hβ', hi] using step_col_defect_le_levelSubspace v y β a i)
  have I := matrixFiltrationIntegrand_integrable hm statusFlagWeight y
  have J := (I β').sub (I β)
  have hi : ∫ a, (matrixFiltrationIntegrand v y β' - matrixFiltrationIntegrand v y β) a ≤ δ * g (c - δ) := by
    rw [← integral_add_compl (s := Iic c) measurableSet_Iic J, compl_Iic]
    refine add_le_of_nonpos_of_le (setIntegral_nonpos measurableSet_Iic fun a ha ↦ ?_) (le_of_tendsto
      (intervalIntegral_tendsto_integral_Ioi c J.integrableOn tendsto_id) (eventually_atTop.2 ⟨c, fun T hT ↦ ?_⟩))
    · simp [matrixFiltrationIntegrand_eq_val_sub]
      linarith [sup_eq_left.2 (h₁ a ha) ▸ hs a]
    have hgs : IntervalIntegrable (fun a ↦ g (a - δ)) volume c T :=
      (hg.comp_monotone fun _ _ hab ↦ sub_le_sub_right hab δ).intervalIntegrable
    refine (integral_mono_on_of_le_Ioo hT J.intervalIntegrable (hgs.sub hg.intervalIntegrable) fun a ha ↦ by
      simp [matrixFiltrationIntegrand_eq_val_sub]
      grind).trans ?_
    rw [intervalIntegral.integral_sub hgs hg.intervalIntegrable, intervalIntegral.integral_comp_sub_right g δ,
      integral_interval_sub_interval_comm hg.intervalIntegrable hg.intervalIntegrable hg.intervalIntegrable]
    have h1 := integral_mono_on (μ := volume) (sub_le_self c hδ.le)
      hg.intervalIntegrable intervalIntegrable_const fun a ha ↦ hg ha.1
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at h1
    linarith [integral_nonneg (μ := volume) (sub_le_self T hδ.le) fun a _ ↦ hNonnegativeOrCompatible a]
  rw [integral_sub' (I β') (I β)] at hi
  have := hSubgradBound β'
  rw [show ∑ i, sh i * (β' i - β i) = sh k * δ by simp [hβ', Pi.single_apply]] at this
  unfold matrixFiltrationDegree at this
  nlinarith
/-- Ascending chain of subspaces from a box of filtration steps to ⊤ by adjoining columns of v. -/
structure SubspaceSpanChain [DecidableEq ρ] {n : ℕ} (y : ρ → M.F) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ) : Prop where
  zero : S 0 = matrixSupSubspace 1 fun j ↦ (y j).step (b j)
  succ : ∀ i : Fin n, S (i + 1) = S i ⊔ localFiltrationBoxDefect (fun j ↦ (v j i : K)) ⊤
  last : S n = ⊤

/-- Filtration column vector pairing ξ-scaled base filtrations with zero filtrations on matrix columns. -/
def scaledFiltrationCols (n : ℕ) (y : ρ → M.F) (ξ : ℝ≥0) : ρ ⊕ Fin n → M.F := Sum.elim (fun j ↦ ξ • y j) fun _ ↦ 0

/-- Shift vector pairing negatively scaled base levels with stepped column shifts -ϑ(i+1). -/
def scaledShiftCols (n : ℕ) (b : ρ → ℝ) (ξ ϑ : ℝ) : ρ ⊕ Fin n → ℝ :=
  Sum.elim (fun j ↦ -(ξ * b j)) fun i ↦ -(ϑ * ((i : ℕ) + 1))

omit [Fintype ρ] [Fintype κ] in
theorem hasStdBasisCols_fromCols_one [DecidableEq ρ] (v : Matrix ρ κ ℤ) :
    HasStdBasisCols (fromCols (1 : Matrix ρ ρ ℤ) v) :=
  fun j ↦ ⟨.inl j, fun j' ↦ rfl⟩
namespace SubspaceSpanChain
variable [DecidableEq ρ] {n : ℕ} {y : ρ → M.F} {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ}
  {S : ℕ → M.Sub ρ}
  (h : SubspaceSpanChain y b v S) {ξ : ℝ≥0} (hξ : ξ ≠ 0) {ϑ : ℝ} (hStepNonneg : 0 < ϑ)
include h

theorem chain_step_le_succ (i : Fin n) : S i ≤ S (i + 1) := by
  rw [h.succ i]
  simp
theorem mono {i k : ℕ} (hik : i ≤ k) (hk : k ≤ n) : S i ≤ S k := by
  induction k, hik using Nat.le_induction with
  | base => simp
  | succ m _ ih => exact (ih (by omega)).trans (h.chain_step_le_succ ⟨m, by omega⟩)
theorem col_defect_top_le_chain_succ (i : Fin n) : localFiltrationBoxDefect (fun j ↦ (v j i : K)) ⊤ ≤ S (i + 1) := by
  rw [h.succ i]
  simp
theorem sum_chain_rank_increments_eq_card (hm : M.totalValuation = 1) :
    ∑ k, Sum.elim (fun j ↦ subspaceRank ((y j).step (b j)))
      (fun i : Fin n ↦ subspaceRank (S (i + 1)) - subspaceRank (S i)) k = card ρ := by
  have e := sum_range_sub (fun i ↦ subspaceRank (S i)) n
  rw [h.last, rank_top_eq_card_mul_system_rank, hm, mul_one, h.zero, rank_int_comb_one_eq_sum, ← Fin.sum_univ_eq_sum_range] at e
  simp_all
include hξ hStepNonneg

theorem chain_le_levelSubspace_of_le_neg {k : ℕ} (hk : k ≤ n) {a : ℝ} (ha : a ≤ -(ϑ * k)) :
    S k ≤ levelSubspace (fromCols 1 v) (scaledFiltrationCols n y ξ) (scaledShiftCols n b ξ ϑ) a := by
  induction k with
  | zero =>
    refine h.zero.le.trans (monomial_span_le_of_forall_map_le fun j ↦ ?_)
    have hj := step_col_defect_le_levelSubspace (.fromCols 1 v) (scaledFiltrationCols n y ξ) (scaledShiftCols n b ξ ϑ) a (.inl j)
    simp [one_apply, scaledFiltrationCols, scaledShiftCols, smul_filtration_step hξ] at hj ha ⊢
    refine (subspace_vector_image_mono _ ((y j).anti ?_)).trans hj
    rw [div_le_iff₀ (mod_cast pos_iff_ne_zero.2 hξ)]
    linarith
  | succ m ih =>
    refine (h.succ ⟨m, hk⟩).le.trans (sup_le (ih (by omega) (ha.trans (by simp_all))) ?_)
    have hc := step_col_defect_le_levelSubspace (.fromCols 1 v) (scaledFiltrationCols n y ξ) (scaledShiftCols n b ξ ϑ) a (.inr ⟨m, hk⟩)
    rw [show scaledFiltrationCols n y ξ (.inr ⟨m, hk⟩) = 0 from rfl, zero_filtration_step, if_pos] at hc
    · simp_all
    aesop
variable (hm : M.totalValuation = 1) {sh : ρ ⊕ Fin n → ℝ}
  (hSubgradBound : ∀ β', matrixFiltrationDegree (fromCols 1 v) (scaledFiltrationCols n y ξ) (scaledShiftCols n b ξ ϑ) +
      ∑ i, sh i * (β' i - scaledShiftCols n b ξ ϑ i) ≤
    matrixFiltrationDegree (fromCols 1 v) (scaledFiltrationCols n y ξ) β')
include hm hSubgradBound

theorem subgrad_right_le_chain_rank_diff (i : Fin n) : sh (.inr i) ≤ subspaceRank (S (i + 1)) - subspaceRank (S i) := by
  have hD0 := strictMono_subspace_rank.monotone (h.chain_step_le_succ i)
  refine (subgrad_le_of_step_shift_bound
    (g := fun a ↦ if a ≤ -(ϑ * ((i : ℕ) + 1)) then subspaceRank (S (i + 1)) - subspaceRank (S i) else 0)
    (c := -(ϑ * ((i : ℕ) + 1))) hm (hasStdBasisCols_fromCols_one v) hSubgradBound (.inr i)
    (fun a a' _ ↦ by grind)
    (fun a ↦ by positivity)
    hStepNonneg (fun a ha ↦ (subspace_vector_image_mono _ le_top).trans ((h.col_defect_top_le_chain_succ i).trans
      (h.chain_le_levelSubspace_of_le_neg hξ hStepNonneg i.isLt (by simp_all)))) fun a ha ↦ ?_).trans
    (by aesop)
  rw [if_neg (not_le.2 ha), sub_zero]
  split_ifs with ha'
  · exact (sub_le_sub_right (strictMono_subspace_rank.monotone (sup_le_sup_left (subspace_vector_image_mono _ le_top) _)) _).trans
      ((rank_sup_diff_le_of_le (h.chain_le_levelSubspace_of_le_neg hξ hStepNonneg i.isLt.le (by linarith)) (localFiltrationBoxDefect (fun j ↦ (v j i : K)) ⊤)).trans_eq (by rw [h.succ]))
  · rw [show scaledFiltrationCols n y ξ (.inr i) = 0 from rfl, zero_filtration_step,
      if_neg (not_le.2 (by simp [scaledShiftCols]
                           linarith))]
    simp [localFiltrationBoxDefect]
theorem subgrad_left_le_shifted_step_rank (j : ρ) : sh (.inl j) ≤ subspaceRank ((y j).step (b j - (ϑ * n + 1) / ξ)) := by
  refine (subgrad_le_of_step_shift_bound (g := fun a ↦ subspaceRank ((y j).step ((a - scaledShiftCols n b ξ ϑ (.inl j)) / ξ)))
    (c := -(ϑ * n)) (δ := 1) hm (hasStdBasisCols_fromCols_one v) hSubgradBound (.inl j)
    (fun a a' hLevelLe ↦ strictMono_subspace_rank.monotone ((y j).anti (by gcongr)))
    (fun a ↦ subspace_rank_nonneg _) one_pos
    (fun a ha ↦ le_top.trans (h.last.symm.le.trans (h.chain_le_levelSubspace_of_le_neg hξ hStepNonneg le_rfl ha)))
    fun a _ ↦ ?_).trans
    (le_of_eq ?_)
  · have hb := step_col_defect_le_levelSubspace (.fromCols 1 v) (scaledFiltrationCols n y ξ) (scaledShiftCols n b ξ ϑ) a (.inl j)
    simp only [scaledFiltrationCols, elim_inl, smul_filtration_step hξ] at hb ⊢
    exact rank_sup_col_defect_diff_le _ ((y j).anti (by bound)) hb
  · simp [scaledShiftCols]
    field_simp
    ring
end SubspaceSpanChain

theorem tendsto_step_rank_sub_exp_neg (y : M.F) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ subspaceRank (y.step (b - c / exp t))) atTop
      (𝓝 (subspaceRank (y.step b))) :=
  (y.tendsto_val_step_nhdsWithin_left b).comp (tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_exp_atTop),
    .of_forall fun t ↦ sub_lt_self b (div_pos hc (exp_pos t))⟩)
end
section
open SubspaceSystem ClosedSubspaceSystem ENNReal
section Closed
variable {T : ClosedSubspaceSystem} {ρ : Type} [Fintype ρ]

theorem col_defect_mem_C (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) : U.localFiltrationBoxDefect v ∈ T.C ρ :=
  T.map_mem_closed _ U h
theorem base_pow_mem_closed : T.o ∈ T.C Unit :=
  ClosedSubspaceSystem.subspace_pow_unit_eq T.o ▸ ClosedSubspaceSystem.base_pow_mem_closed
theorem approx_tensor_pow_col_defect_comm (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) :
    T.approx_tensor_pow t (U.localFiltrationBoxDefect v) = (T.approx_tensor_pow t U).localFiltrationBoxDefect v :=
  shift_map_closed t _ h
def low {n : ℕ} (P : T.Sub ρ) (V : Fin n → T.Sub ρ) (ϑ : ℝ) : T.Sub ρ :=
  (P ⊔ univ.sup fun i : Fin n ↦ T.approx_tensor_pow (ϑ * ((i : ℕ) + 1)) (V i)) ⊔
    T.approx_tensor_pow (ϑ * (n + 1)) (T.o.pow ρ)

/-- Telescopes prime-local cutoff defects along an ascending chain of pure subspaces. -/
theorem sum_rel_chain_cutoff_le_rel_low {n : ℕ} {P : ℕ → T.Sub ρ} {V : Fin n → T.Sub ρ} (hP : ∀ k, T.IsSaturatedSubspace (P k))
    (mono : ∀ i k, i ≤ k → k ≤ n → P i ≤ P k) (hV : ∀ i, V i ∈ T.C ρ)
    (hColLeChainSucc : ∀ i : Fin n, V i ≤ P (i + 1))
    {ϑ : ℝ} (hStepNonneg : 0 ≤ ϑ) {B : T.Sub ρ} (hB : ∀ k ≤ n, T.approx_tensor_pow (ϑ * k) (P k) ≤ B) :
    ∑ i : Fin n, T.rel (P (i + 1)) (T.truncateAtLevel ϑ (P i ⊔ V i)) ≤ T.rel B (low (P 0) V ϑ) := by
  have ho : T.o.pow ρ ∈ _ := ClosedSubspaceSystem.base_pow_mem_closed
  obtain ⟨F, hF⟩ : ∃ F : ℕ → T.Sub ρ, F = fun k ↦
      low (P 0) V ϑ ⊔ (range k).sup fun j ↦ T.approx_tensor_pow (ϑ * ((j : ℝ) + 1)) (P (j + 1)) := by simp
  have hFs (k : ℕ) : F (k + 1) = F k ⊔ T.approx_tensor_pow (ϑ * ((k : ℝ) + 1)) (P (k + 1)) := by
    simp [hF, range_add_one]
    ac_rfl
  refine (sum_le_sum (g := fun i : Fin n ↦ T.rel (F (i + 1)) (F i)) fun i _ ↦ ?_).trans ?_
  · have hi := i.2
    have : (((i : ℕ) : ℝ) + 1) ≤ n := by exact_mod_cast hi
    have hP' := (hP (i + 1)).1
    have h := (T.C ρ).sup_mem (hP i).1 (hV i)
    rw [ClosedSubspaceSystem.truncateAtLevel, ← rel_shift_closed_eq (ϑ * ((i : ℕ) + 1)) hP' ((T.C ρ).sup_mem h (T.shift_mem_closed ϑ _ ho)),
      shift_sup_closed _ h (T.shift_mem_closed ϑ _ ho), shift_sup_closed _ (hP i).1 (hV i), ← shift_add_closed _ ϑ ho, sup_assoc, hFs,
      sup_comm (F _), T.rel_sup_right_eq, ← (hP i).2.2 _ (by positivity), inf_comm (P i), inf_sup_assoc_of_le (P i)
      (sup_le ((shift_le_shift_iff_closed _ (hV i) ho).2 ((hColLeChainSucc i).trans (hP _).2.1)) (shift_anti_closed (by linarith) ho))]
    refine (T.rel_eq_of_inf_eq ((inf_assoc _ _ _).symm.trans (congrArg (· ⊓ _) (inf_eq_left.2
      ((shift_le_shift_iff_closed _ hP' ho).2 (hP _).2.1))))).trans_le (T.rel_le_rel_of_right_ge _ ?_)
    rw [hF]
    refine sup_le (sup_le (sup_le (le_sup_of_le_left (mono 0 i (Nat.zero_le _) hi.le))
      (Finset.sup_le fun j _ ↦ ?_)) (le_sup_of_le_right (le_sup_of_le_right (shift_anti_closed (by nlinarith) ho))))
      (Finset.sup_le fun j hj ↦ le_sup_of_le_left ((T.shift_le_self_of_nonneg _ (by positivity) _ (hP _).1).trans
        (mono _ _ (mem_range.1 hj) hi.le)))
    rcases lt_trichotomy (j : ℕ) i with h | h | h
    · exact le_sup_of_le_left ((T.shift_le_self_of_nonneg _ (by positivity) _ (hV j)).trans ((hColLeChainSucc j).trans (mono _ _ h hi.le)))
    · obtain rfl := Fin.ext h
      exact le_sup_of_le_right le_sup_left
    · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
      exact le_sup_of_le_right (le_sup_of_le_right (((shift_le_shift_iff_closed _ (hV j) ho).2
        ((hColLeChainSucc j).trans (hP _).2.1)).trans (shift_anti_closed (by nlinarith) ho)))
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ T.rel (F (i + 1)) (F i)) n, sum_rel_monotone_chain_eq_telescope _
    (monotone_nat_of_le_succ fun k ↦ le_sup_left.trans (hFs k).ge) n, show F 0 = low (P 0) V ϑ by simp_all, ← T.rel_sup_right_eq B]
  exact T.rel_le_rel_of_left_le (by rw [hF]
                                    exact sup_le le_sup_right (Finset.sup_le fun j hj ↦
      le_sup_of_le_left (by grind))) _
theorem col_defect_loc_le_loc_col_defect {M : RankedSubspaceSystem.{0} ℚ} (b : SaturatedSubspaceEmbedding M T) (v : ρ → ℤ) (U : M.Sub Unit) :
    (b.localSubspaceOrderHom U).localFiltrationBoxDefect v ≤ b.localSubspaceOrderHom (U.localFiltrationBoxDefect fun j ↦ (v j : ℚ)) :=
  b.map (of fun j _ ↦ v j) U
end Closed

variable {Z : ShuktaConstructionData} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.PrimeLocalData ℓ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ]

theorem global_val_eq_int_matrix_degree {s : FiltrationMatrixInput RichIndex ρ κ} (hs : s.IsAdmissibleInput HasFiniteFiltrationSupport) :
    Z.J s = matrixFiltrationDegree s.v (fun i ↦ Z.F (s.x i)) s.β :=
  ((integralDegreeFunctional_eq_degree Z.F s).symm.trans (Z.rep.deg s hs)).symm
include hℓ in
theorem exists_lub_of_parametric_range {s : FiltrationMatrixInput RichIndex ρ κ} (hs : s.IsAdmissibleInput HasFiniteFiltrationSupport) : ∃ B : D.R.T.Sub ρ,
    (∀ a, D.R.T.approx_tensor_pow (-a) (D.localizationMorphism.localSubspaceOrderHom (levelSubspace s.v (fun i ↦ Z.F (s.x i)) s.β a)) ≤ B) ∧
    D.R.T.rel B (matrixSupSubspace s.v fun i ↦ D.R.T.approx_tensor_pow (-s.β i) (D.R.U (s.x i))) =
      ENNReal.ofReal (Z.J s - Z.Δ ℓ s) := by
  have pure (a) := D.localizationMorphism.pure (levelSubspace s.v (fun i ↦ Z.F (s.x i)) s.β a)
  have rk (b) : D.R.T.endomorphismRank (D.localizationMorphism.localSubspaceOrderHom (levelSubspace s.v (fun i ↦ Z.F (s.x i)) s.β b)) -
      (if b < 0 then (card ρ : ℝ) else 0) = matrixFiltrationIntegrand s.v (fun i ↦ Z.F (s.x i)) s.β b := by
    rw [matrixFiltrationIntegrand_eq_val_sub, (pure b).2]
  obtain ⟨n, hn, sup, e⟩ := exists_lattice_closedSup_integral (fun a ↦ (pure a).1)
    (D.localizationMorphism.localSubspaceOrderHom.monotone.comp_antitone (levelSubspace_antitone _ _ _))
    (by simpa only [rk] using matrixFiltrationIntegrand_integrable Z.rep.mass hs.2 (fun i ↦ Z.F (s.x i)) s.β)
  have hC := D.R.T.lattice_le_closed ρ hn
  refine ⟨n, fun a ↦ sup.2.1 _ ⟨a, rfl⟩, ?_⟩
  have hM := D.R.T.toShiftedLatticeSystem.matrixSupSubspace_mem_lattice (full_col_rank_of_unit_cols hs.2)
    fun i ↦ shift_mem_lattice (-s.β i) (D.R.mem_unit_sublattice (hs.1 i))
  have e' := signedRelRank_eq_defect_sub hn hM
  rw [signedRelRank, D.R.T.rel_eq_zero_of_le (monomial_span_le_of_forall_map_le fun i ↦ by
    have csup := D.R.unitSubspace_is_sup_shifted_limitStep isAdmissibleClass_finiteSupport (Z.model.isDominatedLocalValuation_prime hℓ).degree_bounds_at_two_thousand (Z.prime_delta_has_gaussian_pair_formula hℓ D.R) (hs.1 i)
    simp [← D.loc_step_eq_limit _ _ (hs.1 i)] at csup
    have hn' := D.R.T.shift_mem_closed (s.β i) n hC
    rw [← approx_tensor_pow_col_defect_comm _ _ csup.1, ← shift_zero_closed hC, ← neg_add_cancel (s.β i), shift_add_closed _ _ hC,
      shift_le_shift_iff_closed _ (col_defect_mem_C _ csup.1) hn']
    refine subspace_map_le_iff_le_pullback.2 ((csup.2.2 _ (D.R.T.inf_comap_mem_closed _ _ csup.1 _ hn')
      (forall_mem_range.2 fun b ↦ le_inf (csup.2.1 _ ⟨b, rfl⟩) (subspace_map_le_iff_le_pullback.1 ?_))).trans inf_le_right)
    have h := col_defect_mem_C (fun j ↦ s.v j i) (D.localizationMorphism.pure ((Z.F (s.x i)).step b)).1.1
    change (D.R.T.approx_tensor_pow (-b) _).localFiltrationBoxDefect (fun j ↦ s.v j i) ≤ _
    rw [← approx_tensor_pow_col_defect_comm _ _ (D.localizationMorphism.pure _).1.1, show -b = s.β i + -(b + s.β i) by ring,
      shift_add_closed _ _ h, shift_le_shift_iff_closed _ (D.R.T.shift_mem_closed _ _ h) hC]
    refine ((shift_le_shift_iff_closed _ h (pure _).1.1).2 ((col_defect_loc_le_loc_col_defect D.localizationMorphism _ _).trans
      (D.localizationMorphism.localSubspaceOrderHom.monotone ?_))).trans (sup.2.1 _ ⟨_, rfl⟩)
    simpa only [add_sub_cancel_right] using step_col_defect_le_levelSubspace s.v (fun i ↦ Z.F (s.x i)) s.β (b + s.β i) i), toReal_zero, sub_zero, D.R.value s hs,
    e.trans ((integral_congr_ae (.of_forall rk)).trans (global_val_eq_int_matrix_degree hs).symm)] at e'
  rw [← e', ofReal_toReal (ne_top_of_le_ne_top (add_ne_top.2 ⟨(D.R.T.fin n hn).1, (D.R.T.fin _ hM).2⟩)
    (D.R.T.rel_triangle_bound _ _ _))]
end
section
open ENNReal
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)

theorem continuous_matrix_entropy_bound : Continuous (weightedLogEntropy v) := by
  unfold weightedLogEntropy
  fun_prop
/-- Compact polytope of nonnegative row-stochastic matrices supported on v with column sums bounded by sh. -/
def admissibleWeightSet (sh : κ → ℝ) : Set (Matrix ρ κ ℝ) :=
  {w | (∀ j i, 0 ≤ w j i) ∧ (∀ j i, v j i = 0 → w j i = 0) ∧ (∀ j, ∑ i, w j i = 1) ∧
    ∀ i, ∑ j, w j i ≤ sh i}

theorem isClosed_admissibleWeightSet (sh : κ → ℝ) : IsClosed (admissibleWeightSet v sh) := by
  simp [admissibleWeightSet, setOf_and, setOf_forall]
  repeat' first | apply IsClosed.inter | (apply isClosed_iInter
                                          intro) | (apply isClosed_le <;> fun_prop) | (apply isClosed_eq <;> fun_prop)
theorem isCompact_admissibleWeightSet (sh : κ → ℝ) : IsCompact (admissibleWeightSet v sh) :=
  (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset (isClosed_admissibleWeightSet v sh) fun w hw j _ i _ ↦ ⟨hw.1 j i,
    (single_le_sum (fun i _ ↦ hw.1 j i) (mem_univ i)).trans (hw.2.2.1 j).le⟩
variable {v}

theorem mem_admissibleWeightSet_of_le {sh upperBoundVec : κ → ℝ} {w : Matrix ρ κ ℝ} (h : IsTransportWeight v sh w)
    (le : ∀ i, sh i ≤ upperBoundVec i) :
    w ∈ admissibleWeightSet v upperBoundVec :=
  ⟨h.nonneg, h.supp, h.row, fun i ↦ (h.col i).trans_le (le i)⟩
/-- Compactness extraction of an admissible weight matrix bounding a family of defect values by entropy. -/
theorem exists_admissible_weight_entropy_sup {A : Type*} [Nonempty A] {sh : κ → ℝ} (hs : ∑ i, sh i ≤ card ρ)
    (d : A → ℝ≥0∞)
    (h : ∀ a, ∀ ε > 0, ∃ w ∈ admissibleWeightSet v fun i ↦ sh i + ε,
      d a ≤ ENNReal.ofReal (weightedLogEntropy v w) + ENNReal.ofReal ε) :
    ∃ w, IsTransportWeight v sh w ∧ ∀ a, d a ≤ ENNReal.ofReal (weightedLogEntropy v w) := by
  have key (a) : ∃ w ∈ admissibleWeightSet v sh, d a ≤ ENNReal.ofReal (weightedLogEntropy v w) := by
    let t (n : ℕ) := admissibleWeightSet v (fun i ↦ sh i + 1 / ((n : ℝ) + 1)) ∩
      {w | d a ≤ ENNReal.ofReal (weightedLogEntropy v w) + ENNReal.ofReal (1 / ((n : ℝ) + 1))}
    have hClosedApproxSet (n) : IsClosed (t n) := (isClosed_admissibleWeightSet v _).inter (isClosed_le
      continuous_const ((continuous_ofReal.comp (continuous_matrix_entropy_bound v)).add continuous_const))
    obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
      (fun n w ⟨⟨h0, h1, h2, h3⟩, h4⟩ ↦ have hle := by bound
        ⟨⟨h0, h1, h2, fun i ↦ (h3 i).trans (by linarith)⟩,
        h4.trans (add_le_add le_rfl (ofReal_le_ofReal hle))⟩)
      (fun n ↦ h a _ (by positivity))
      ((isCompact_admissibleWeightSet v _).of_isClosed_subset (hClosedApproxSet 0) inter_subset_left) hClosedApproxSet
    rw [mem_iInter] at hw
    refine ⟨w, ⟨(hw 0).1.1, (hw 0).1.2.1, (hw 0).1.2.2.1, fun i ↦ ?_⟩,
      le_of_forall_pos_le_add fun δ hδ _ ↦ ?_⟩
    · exact le_of_forall_pos_lt_add fun ε hε ↦ (exists_nat_one_div_lt hε).elim fun n hn ↦ ((hw n).1.2.2.2 i).trans_lt (by linarith)
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.2 hδ)
      exact (hw n).2.trans (add_le_add le_rfl
        ((ofReal_le_ofReal hn.le).trans ofReal_coe_nnreal.le))
  obtain ⟨w, hw, hmax⟩ := (isCompact_admissibleWeightSet v sh).exists_isMaxOn ⟨_, (key (Classical.arbitrary A)).choose_spec.1⟩
    (continuous_matrix_entropy_bound v).continuousOn
  refine ⟨w, ⟨hw.1, hw.2.1, hw.2.2.1, fun i ↦ (sum_eq_sum_iff_of_le fun i _ ↦ hw.2.2.2 i).1
    (le_antisymm (sum_le_sum fun i _ ↦ hw.2.2.2 i) ?_) i (mem_univ i)⟩, fun a ↦ ?_⟩
  · rw [sum_comm]
    simpa [hw.2.2.1] using hs
  exact (key a).elim fun u ⟨hu, hd⟩ ↦ hd.trans (ofReal_le_ofReal (hmax hu))
end
open SubspaceSystem
variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] {n : ℕ}

def presentedSubspaceSystem (x : ρ → IndexedPartitionFiltration RichIndex) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ) (ξ ϑ : ℝ) :
    FiltrationMatrixInput RichIndex ρ (ρ ⊕ Fin n) :=
  ⟨fromCols 1 v, Sum.elim (fun j ↦ (x j).scaleFiltration ξ) fun _ ↦ inducedConstruction, scaledShiftCols n b ξ ϑ⟩

/-- Exponential of a real number packaged as a nonnegative real. -/
def expNNReal (t : ℝ) : ℝ≥0 := ⟨exp t, (exp_pos t).le⟩

theorem expNNReal_ne_zero (t : ℝ) : expNNReal t ≠ 0 := NNReal.coe_ne_zero.1 (exp_pos t).ne'

variable {Z : ShuktaConstructionData} {x : ρ → IndexedPartitionFiltration RichIndex} (hx : ∀ j, (x j).HasFiniteFiltrationSupport) {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ}
  {S : ℕ → Z.M.Sub ρ} {ϑ : ℝ}

include hx in
theorem realization_chainInput_eq_scaledCols (t : ℝ) :
    (fun i ↦ Z.F ((presentedSubspaceSystem x b v (exp t) ϑ).x i)) = scaledFiltrationCols n (fun j ↦ Z.F (x j)) (expNNReal t) :=
  funext fun | .inl j => Z.rep.realization_scale_eq_smul isAdmissibleClass_finiteSupport Z.model (hx j) (expNNReal_ne_zero t) | .inr _ => Z.rep.zero
section Local
variable {ℓ : ℕ} (D : Z.PrimeLocalData ℓ)

/-- Sum of prime-local cutoff index defects along a subspace span chain at parameter ϑ. -/
def shiftedChainDefectSum (D : Z.PrimeLocalData ℓ) (v : Matrix ρ (Fin n) ℤ) (S : ℕ → Z.M.Sub ρ) (ϑ : ℝ) : ℝ≥0∞ :=
  ∑ i : Fin n, D.R.T.rel (D.localizationMorphism.localSubspaceOrderHom (S (i + 1)))
    (D.R.T.truncateAtLevel ϑ (D.localizationMorphism.localSubspaceOrderHom (S i) ⊔ localFiltrationBoxDefect (fun j ↦ v j i) D.R.T.o))

/-- Sum of prime-local cutoff defects between approximating steps and limiting steps at time t. -/
def approxStepDefectSum (D : Z.PrimeLocalData ℓ) (x : ρ → IndexedPartitionFiltration RichIndex) (b : ρ → ℝ) (φ t : ℝ) : ℝ≥0∞ :=
  ∑ j, D.R.T.rel (D.R.approxStep (x j) (b j) t) (D.R.T.truncateAtLevel φ (D.R.upperRayWithBot (x j) (b j)))

theorem tendsto_shiftedChainDefectSum_atTop : Tendsto (shiftedChainDefectSum D v S) atTop
    (𝓝 (∑ i : Fin n, D.R.T.rel (D.localizationMorphism.localSubspaceOrderHom (S (i + 1)))
    (D.localizationMorphism.localSubspaceOrderHom (S i) ⊔ localFiltrationBoxDefect (fun j ↦ v j i) D.R.T.o))) :=
  tendsto_finsetSum _ fun i _ ↦ (ClosedSubspaceSystem.tendsto_rel_truncateAtLevel (D.localizationMorphism.pure _).1.1 ((D.R.T.C ρ).sup_mem (D.localizationMorphism.pure _).1.1
    (col_defect_mem_C _ base_pow_mem_closed))).congr fun φ ↦ by
      rw [ClosedSubspaceSystem.truncateAtLevel, sup_comm]
      exact D.R.T.rel_sup_eq_of_le le_sup_right _
end Local

end AdelicEntropyBound
section
open AdelicEntropyBound SubspaceSystem
/-- Establishes the adelic log-weighted prime sum entropy bound for any generating subspace span chain. -/
theorem ShuktaConstructionData.exists_adelic_chain_entropy_bound (Z : ShuktaConstructionData) (D : ∀ ℓ : Nat.Primes, Z.PrimeLocalData ℓ) {ρ : Type} [Fintype ρ]
    [DecidableEq ρ] (n : ℕ)
    (U : ρ → Z.M.Sub Unit) (v : Matrix ρ (Fin n) ℤ) (S : ℕ → Z.M.Sub ρ)
    (hU : ∀ j, U j ∈ Z.toFilteredSubspaceSystem2.generatingFiltrationSteps) (h0 : S 0 = PolynomialFiltrations.coordinateProduct U)
    (hS : ∀ i : Fin n, S (i + 1) = S i ⊔ SubspaceSystem.Sub.localFiltrationBoxDefect (fun j => (v j i : ℚ)) ⊤) (hn : S n = ⊤) :
    ∃ w, IsTransportWeight (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => RankedSubspaceSystem.subspaceRank (U j)) fun i : Fin n => RankedSubspaceSystem.subspaceRank (S (i + 1)) - RankedSubspaceSystem.subspaceRank (S i)) w ∧
      ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * ∑ i : Fin n,
        (D ℓ).R.T.rel ((D ℓ).localizationMorphism.localSubspaceOrderHom (S (i + 1)))
        ((D ℓ).localizationMorphism.localSubspaceOrderHom (S i) ⊔ SubspaceSystem.Sub.localFiltrationBoxDefect (fun j => v j i) (D ℓ).R.T.o) ≤
      ENNReal.ofReal (weightedLogEntropy (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) := by
  choose x b hx hxb using hU
  obtain rfl := funext hxb
  have h : SubspaceSpanChain (fun j ↦ Z.F (x j)) b v S := ⟨h0.trans (box_subspace_eq_int_comb_one _), hS, hn⟩
  obtain ⟨w, hw, hd⟩ := exists_admissible_weight_entropy_sup (v := fromCols 1 v) (h.sum_chain_rank_increments_eq_card Z.rep.mass).le
    (fun a : Finset Nat.Primes × ℝ ↦ ∑ ℓ ∈ a.1, ENNReal.ofReal (log ℓ) * shiftedChainDefectSum (D ℓ) v S (exp a.2)) fun a ε hε ↦ by
    obtain ⟨P, θ⟩ := a
    have hStepNonneg := exp_pos θ
    generalize exp θ = ϑ at hStepNonneg ⊢
    have hε₂ := half_pos hε
    obtain ⟨t, ht₁, ht₂⟩ := (((tendsto_order.1 (tendsto_finsetSum P fun ℓ _ ↦ ENNReal.Tendsto.const_mul
      (tendsto_finsetSum univ fun j _ ↦ (ClosedSubspaceSystem.closedInf_spec_antitone_curve (fun t ↦ ((D ℓ).R.T.C Unit).inf_mem base_pow_mem_closed
        ((D ℓ).R.T.shift_mem_closed _ _ ((D ℓ).R.mem _ (isAdmissibleClass_finiteSupport.scale (hx j) (exp_pos t)))))
        ((D ℓ).R.approxStep_antitone isAdmissibleClass_finiteSupport (Z.model.isDominatedLocalValuation_prime ℓ.2).degree_bounds_at_two_thousand
          (Z.prime_delta_has_gaussian_pair_formula ℓ.2 (D ℓ).R) (hx j) (b j))).2 (ϑ * (n + 1))) (.inr ENNReal.ofReal_ne_top))).2
        (ENNReal.ofReal (ε / 2)) (by simpa using hε₂)).and (eventually_all.2 fun j ↦ (tendsto_order.1
      (tendsto_step_rank_sub_exp_neg (Z.F (x j)) (b j) (c := ϑ * n + 1) (by positivity))).2 _
        (lt_add_of_pos_right _ hε))).exists
    set s := presentedSubspaceSystem x b v (exp t) ϑ
    have hs : s.IsAdmissibleInput HasFiniteFiltrationSupport :=
      ⟨fun | .inl j => isAdmissibleClass_finiteSupport.scale (hx j) (exp_pos t) | .inr _ => isAdmissibleClass_finiteSupport.zero, hasStdBasisCols_fromCols_one v⟩
    obtain ⟨sh, w, hSubgradBound, hw, hAdelicStarBound⟩ := Z.model.primeDefectBounds.star s hs (P.map (.subtype _))
      (fun _ hℓ ↦ (mem_map.1 hℓ).elim fun p hp ↦ hp.2 ▸ p.2) (ε / 2) hε₂
    have hScaledSubgrad β' : matrixFiltrationDegree (fromCols 1 v) (scaledFiltrationCols n (fun j ↦ Z.F (x j)) (expNNReal t))
        (scaledShiftCols n b (expNNReal t) ϑ) + ∑ i, sh i * (β' i - scaledShiftCols n b (expNNReal t) ϑ i) ≤
          matrixFiltrationDegree (fromCols 1 v) (scaledFiltrationCols n (fun j ↦ Z.F (x j)) (expNNReal t)) β' := by
      have e := hSubgradBound β'
      dsimp only at e
      rw [global_val_eq_int_matrix_degree hs, global_val_eq_int_matrix_degree (s := s.withShifts β') hs] at e
      rw [← realization_chainInput_eq_scaledCols hx t]
      exact e
    refine ⟨w, mem_admissibleWeightSet_of_le hw fun
      | .inl j => (h.subgrad_left_le_shifted_step_rank (expNNReal_ne_zero t) hStepNonneg Z.rep.mass hScaledSubgrad j).trans (ht₂ j).le
      | .inr i => (h.subgrad_right_le_chain_rank_diff (expNNReal_ne_zero t) hStepNonneg Z.rep.mass hScaledSubgrad i).trans (le_add_of_nonneg_right hε.le), ?_⟩
    calc _ ≤ ENNReal.ofReal (∑ ℓ ∈ P, log ℓ * (Z.J s - Z.Δ ℓ s)) +
          ∑ ℓ ∈ P, ENNReal.ofReal (log ℓ) * approxStepDefectSum (D ℓ) x b (ϑ * (n + 1)) t := by
          rw [ENNReal.ofReal_sum_of_nonneg fun (ℓ : Nat.Primes) _ ↦ mul_nonneg
            (log_natCast_nonneg _) (sub_nonneg.2 (Z.model.primeDefectBounds.le ℓ ℓ.2 _ hs)),
            ← sum_add_distrib]
          refine sum_le_sum fun ℓ _ ↦ ?_
          rw [ENNReal.ofReal_mul (log_natCast_nonneg _), ← mul_add]
          gcongr
          generalize D ℓ = D
          obtain ⟨B, hUniformUpperOrConvexity, hB⟩ := exists_lub_of_parametric_range ℓ.2 D hs
          rw [realization_chainInput_eq_scaledCols hx t] at hUniformUpperOrConvexity
          have hLocChainPure k := (D.localizationMorphism.pure (S k)).1
          refine (sum_rel_chain_cutoff_le_rel_low hLocChainPure (fun i k hik hk ↦ D.localizationMorphism.localSubspaceOrderHom.monotone (h.mono hik hk))
            (fun _ ↦ col_defect_mem_C _ base_pow_mem_closed)
            (fun i ↦ by
              rw [← ClosedSubspaceSystem.subspace_pow_unit_eq D.R.T.o, ← D.localizationMorphism.local_subspace_map_top Z.rep.mass]
              exact (col_defect_loc_le_loc_col_defect D.localizationMorphism _ _).trans (D.localizationMorphism.localSubspaceOrderHom.monotone (h.col_defect_top_le_chain_succ i))) hStepNonneg.le
            (fun k hk ↦ by
              refine le_inf ?_ ((D.R.T.shift_le_self_of_nonneg _ (by positivity) _ (hLocChainPure k).1).trans (hLocChainPure k).2.1)
              have hk₁ := hUniformUpperOrConvexity (-(ϑ * k))
              rw [neg_neg] at hk₁
              refine le_trans ((ClosedSubspaceSystem.shift_le_shift_iff_closed _ (hLocChainPure k).1 (D.localizationMorphism.pure _).1.1).2
                (D.localizationMorphism.localSubspaceOrderHom.monotone (h.chain_le_levelSubspace_of_le_neg (expNNReal_ne_zero t) hStepNonneg hk le_rfl))) hk₁)).trans ((D.R.T.rel_triangle_bound _ _ _).trans
            (add_le_add ((RelativeRankTheory.rel_inf_inf_le _ _ _ _).trans hB.le) ?_))
          set A₁ := matrixSupSubspace (1 : Matrix ρ ρ ℤ) fun j ↦
            D.R.T.approx_tensor_pow (exp t * b j) (D.R.U ((x j).scaleFiltration (exp t))) with hA₁
          set A₂ := matrixSupSubspace v fun i : Fin n ↦ D.R.T.approx_tensor_pow (ϑ * ((i : ℕ) + 1)) D.R.T.o with hA₂
          set L := low (D.localizationMorphism.localSubspaceOrderHom (S 0)) (fun i : Fin n ↦ localFiltrationBoxDefect (fun j ↦ v j i) D.R.T.o) ϑ
          calc _ = D.R.T.rel ((A₁ ⊔ A₂) ⊓ D.R.T.o.pow ρ) L := by
                congr 2
                refine (AdelicEntropyBound.matrixSup_fromCols_elim _ _ _).trans ?_
                simp [s, hA₁, hA₂, presentedSubspaceSystem, scaledShiftCols, D.R.U_zero]
            _ = D.R.T.rel (matrixSupSubspace 1 fun j ↦ D.R.approxStep (x j) (b j) t) L := by
                rw [sup_comm, sup_inf_assoc_of_le _ (monomial_span_le_of_forall_map_le fun i ↦ (vector_image_le_coordinate_pow _ _).trans
            ((ClosedSubspaceSystem.shift_pow_closed _ base_pow_mem_closed).symm.le.trans (D.R.T.shift_le_self_of_nonneg _ (by positivity) _ ClosedSubspaceSystem.base_pow_mem_closed))), D.R.T.rel_sup_eq_of_le (monomial_span_le_of_forall_map_le fun i ↦ by
            rw [← approx_tensor_pow_col_defect_comm _ _ base_pow_mem_closed]
            exact le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le (mem_univ i) le_rfl))), hA₁, int_comb_one_inf_pow_eq]
                rfl
            _ ≤ _ := (AdelicEntropyBound.rel_int_comb_le_sum_rel _ _ _ _).trans (sum_le_sum fun j _ ↦ by
                refine (D.R.T.rel_le_rel_of_right_ge _ ?_).trans
                  ((D.R.T.rel_map_map_eq_rel_sup_kernel _ _ _).trans_le
                    (D.R.T.rel_le_rel_of_right_ge _ le_sup_left))
                rw [ClosedSubspaceSystem.truncateAtLevel, subspace_map_sup]
                refine sup_le (le_sup_of_le_left (le_sup_of_le_left ?_)) (le_sup_of_le_right ?_)
                · rw [← D.loc_step_eq_limit _ _ (hx j)]
                  refine (col_defect_loc_le_loc_col_defect D.localizationMorphism (fun j' ↦ (1 : Matrix ρ ρ ℤ) j' j) _).trans
                    (D.localizationMorphism.localSubspaceOrderHom.monotone ?_)
                  rw [h.zero]
                  simpa [one_apply] using
                    col_defect_le_int_comb (1 : Matrix ρ ρ ℚ) (fun j ↦ (Z.F (x j)).step (b j)) j
                · rw [ClosedSubspaceSystem.subspace_pow_unit_eq, ClosedSubspaceSystem.shift_pow_closed _ base_pow_mem_closed]
                  exact vector_image_le_coordinate_pow _ _)
      _ ≤ ENNReal.ofReal (weightedLogEntropy _ w + ε / 2) +
          ENNReal.ofReal (ε / 2) := add_le_add (ENNReal.ofReal_le_ofReal
            ((sum_map P (.subtype _) fun ℓ : ℕ ↦ log ℓ * (Z.J s - Z.Δ ℓ s)).symm.trans_le
              hAdelicStarBound)) ht₁.le
      _ ≤ _ := by
          refine (add_le_add ENNReal.ofReal_add_le le_rfl).trans_eq ?_
          rw [add_assoc, ← ENNReal.ofReal_add hε₂.le hε₂.le, add_halves]
          rfl
  exact ⟨w, hw, ENNReal.tsum_eq_iSup_sum ▸ iSup_le fun P ↦ le_of_tendsto' (tendsto_finsetSum P fun ℓ _ ↦ ENNReal.Tendsto.const_mul
    ((tendsto_shiftedChainDefectSum_atTop (D ℓ)).comp tendsto_exp_atTop) (.inr ENNReal.ofReal_ne_top))
    fun t ↦ hd (P, t)⟩
end
namespace ValuedFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L] (y y' : ValuedFiltration L)
theorem filtration_mean_modular : (y ⊔ y').slopeMoment + (y ⊓ y').slopeMoment = y.slopeMoment + y'.slopeMoment := by
  simp only [slope_moment_eq_integral_strict_center, ← integral_add (integrable_val_step_sub_strict_baseline _) (integrable_val_step_sub_strict_baseline _)]
  congr 1 with a
  simp 
  linarith [ContinuousValuedLattice.val_sup_add_val_inf (y.step a) (y'.step a)]

theorem filtration_sup_inf_zero_distrib : (y ⊔ y') ⊓ 0 = y ⊓ 0 ⊔ y' ⊓ 0 := by
  ext a
  simp [step_inf_filtrations, zero_filtration_step]
  aesop
end ValuedFiltration

namespace ClosedSubspaceSystem
variable {T : ClosedSubspaceSystem} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

private theorem defect_sup_add_inf (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.integerMatrixDegreeDefect (S ⊔ S') + T.integerMatrixDegreeDefect (S ⊓ S') = T.integerMatrixDegreeDefect S + T.integerMatrixDegreeDefect S' :=
  T.toShiftedLatticeSystem.defect_sup_add_inf ⟨S, hS⟩ ⟨S', hS'⟩

private theorem origin_mem_unit_lattice : T.o ∈ T.L Unit := by simpa only [ClosedSubspaceSystem.subspace_pow_unit_eq] using T.base_pow_mem_lattice Unit
private theorem defect_base_pow_eq_zero : T.integerMatrixDegreeDefect T.o = 0 := by simpa only [ClosedSubspaceSystem.subspace_pow_unit_eq] using T.toShiftedLatticeSystem.defect_base_pow_eq_zero Unit
end ClosedSubspaceSystem

namespace SaturatedSubspaceEmbedding
open ClosedSubspaceSystem
variable {M : RankedSubspaceSystem.{0} ℚ} {T : ClosedSubspaceSystem} (b : SaturatedSubspaceEmbedding M T)

private theorem local_subspace_mem_closed S : b.localSubspaceOrderHom S ∈ T.C Unit := (b.pure S).1.1
private theorem local_subspace_le_base S : b.localSubspaceOrderHom S ≤ T.o := (b.pure S).1.2.1.trans_eq (ClosedSubspaceSystem.subspace_pow_unit_eq _)

def IsShiftedFiltrationSup (y : M.F) (n : T.Sub Unit) : Prop := T.IsClosedSup (range fun β ↦ T.approx_tensor_pow (-β) (b.localSubspaceOrderHom (y.step β))) n

variable {b} {y y' : M.F} {n n' : T.Sub Unit}

theorem IsShiftedFiltrationSup.mono (h : b.IsShiftedFiltrationSup y n) (h' : b.IsShiftedFiltrationSup y' n') (le : y ≤ y') : n ≤ n' :=
  h.2.2 n' h'.1 <| by
    rintro _ ⟨β, rfl⟩
    exact ((shift_le_shift_iff_closed _ (b.local_subspace_mem_closed _) (b.local_subspace_mem_closed _)).2 (b.localSubspaceOrderHom.mono (le β))).trans (h'.2.1 _ ⟨β, rfl⟩)

theorem IsShiftedFiltrationSup.translateLevels (h : b.IsShiftedFiltrationSup y n) (c : ℝ) : b.IsShiftedFiltrationSup (y.translateLevels c) (T.approx_tensor_pow (-c) n) := by
  have hc := b.local_subspace_mem_closed
  have e β : T.approx_tensor_pow (-β) (b.localSubspaceOrderHom ((y.translateLevels c).step β)) = T.approx_tensor_pow (-c) (T.approx_tensor_pow (-(β - c)) (b.localSubspaceOrderHom (y.step (β - c)))) := by
    rw [step_translate_levels, ← shift_add_closed _ _ (hc _)]
    ring
  have hB {B} (hB : B ∈ T.C Unit) := T.shift_mem_closed c B hB
  refine ⟨T.shift_mem_closed _ n h.1, ?_, fun B hB' ub ↦ ?_⟩
  · rintro _ ⟨β, rfl⟩
    exact (e β).trans_le ((shift_le_shift_iff_closed _ (T.shift_mem_closed _ _ (hc _)) h.1).2 (h.2.1 _ ⟨_, rfl⟩))
  · have e' : T.approx_tensor_pow (-c) (T.approx_tensor_pow c B) = B := by rw [← shift_add_closed _ _ hB', neg_add_cancel, shift_zero_closed hB']
    rw [← e', shift_le_shift_iff_closed _ h.1 (hB hB')]
    refine h.2.2 _ (hB hB') ?_
    rintro _ ⟨β, rfl⟩
    have := ub _ ⟨β + c, rfl⟩
    simp only [e, add_sub_cancel_right] at this
    rw [← e'] at this
    exact (shift_le_shift_iff_closed (-c) (T.shift_mem_closed _ _ (hc _)) (hB hB')).1 this

variable (hm : M.totalValuation = 1)
include hm

variable (b) in
/-- Every filtration admits a local supremum lattice in L whose degree equals its mean. -/
theorem exists_local_lub_and_degree_eq_mean (y : M.F) : ∃ n ∈ T.L Unit, b.IsShiftedFiltrationSup y n ∧ T.integerMatrixDegreeDefect n = y.slopeMoment := by
  have f : (fun β ↦ T.endomorphismRank (b.localSubspaceOrderHom (y.step β)) - if β < 0 then (card Unit : ℝ) else 0) =
      fun β ↦ val (y.step β) - if β < 0 then Shukta.totalValuation (M.Sub Unit) else 0 := by
    funext β
    rw [(b.pure _).2, ← lattice_val_eq_subspace_rank, total_valuation_eq_total_mass, hm, card_unit, Nat.cast_one]
  obtain ⟨n, hn, hj, e⟩ := exists_lattice_closedSup_integral (fun β ↦ (b.pure (y.step β)).1)
    (fun β β' h ↦ b.localSubspaceOrderHom.mono (y.anti h)) (by rw [f]
                                                               exact y.integrable_val_step_sub_strict_baseline)
  exact ⟨n, hn, hj, by rw [e, f, ← slope_moment_eq_integral_strict_center]⟩

theorem IsShiftedFiltrationSup.stepBoxUnion_mem_sublattice (h : b.IsShiftedFiltrationSup y n) : n ∈ T.L Unit ∧ T.integerMatrixDegreeDefect n = y.slopeMoment := by
  obtain ⟨n', hn', h', e⟩ := exists_local_lub_and_degree_eq_mean b hm y
  rw [le_antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)]
  simp_all

theorem IsShiftedFiltrationSup.degree_inf_o_eq_inf_zero_mean (h : b.IsShiftedFiltrationSup y n) : T.integerMatrixDegreeDefect (n ⊓ T.o) = (y ⊓ 0).slopeMoment := by
  have ho : T.o ∈ T.C Unit := AdelicEntropyBound.base_pow_mem_closed
  have term β : T.approx_tensor_pow (-β) (b.localSubspaceOrderHom ((y ⊔ 0).step β)) =
      if β ≤ 0 then T.approx_tensor_pow (-β) T.o else T.approx_tensor_pow (-β) (b.localSubspaceOrderHom (y.step β)) := by
    rw [step_sup_filtrations, zero_filtration_step]
    split_ifs <;> simp [b.local_subspace_map_top hm, ClosedSubspaceSystem.subspace_pow_unit_eq]
  have hz : b.IsShiftedFiltrationSup (y ⊔ 0) (n ⊔ T.o) := by
    refine ⟨(T.C Unit).sup_mem h.1 ho, ?_, fun B hB ub ↦ sup_le (h.2.2 B hB ?_) ?_⟩
    · rintro _ ⟨β, rfl⟩
      simp only [term]
      split_ifs
      exacts [(T.shift_le_self_of_nonneg _ (by linarith) _ ho).trans le_sup_right, (h.2.1 _ ⟨β, rfl⟩).trans le_sup_left]
    · rintro _ ⟨β, rfl⟩
      have := ub _ ⟨β, rfl⟩
      simp only [term] at this
      split_ifs at this
      exacts [((shift_le_shift_iff_closed _ (b.local_subspace_mem_closed _) ho).2 (b.local_subspace_le_base _)).trans this, this]
    · simpa [shift_zero_closed ho] using (term 0).symm.trans_le (ub _ ⟨0, rfl⟩)
  have e := defect_sup_add_inf (h.stepBoxUnion_mem_sublattice hm).1 origin_mem_unit_lattice
  have := filtration_mean_modular y 0
  rw [(hz.stepBoxUnion_mem_sublattice hm).2, (h.stepBoxUnion_mem_sublattice hm).2, defect_base_pow_eq_zero] at e
  rw [slope_moment_zero] at this
  linarith

theorem IsShiftedFiltrationSup.meet_closed (h : b.IsShiftedFiltrationSup y n) (h' : b.IsShiftedFiltrationSup y' n') (e : (y ⊔ y').slopeMoment ≤ T.integerMatrixDegreeDefect (n ⊔ n')) :
    b.IsShiftedFiltrationSup (y ⊓ y') (n ⊓ n') := by
  obtain ⟨m, hm', hj, e'⟩ := exists_local_lub_and_degree_eq_mean b hm (y ⊓ y')
  obtain ⟨l, d⟩ := h.stepBoxUnion_mem_sublattice hm
  obtain ⟨l', d'⟩ := h'.stepBoxUnion_mem_sublattice hm
  have mod := defect_sup_add_inf l l'
  have := filtration_mean_modular y y'
  rwa [← eq_of_le_of_defect_le_closed hm' ((T.L Unit).inf_mem l l')
    (le_inf (hj.mono h inf_le_left) (hj.mono h' inf_le_right)) (by linarith)]

theorem IsShiftedFiltrationSup.loc_step_zero_sup_le_inf_o_sup (h : b.IsShiftedFiltrationSup y n) (h' : b.IsShiftedFiltrationSup y' n')
    (e : (y ⊔ y').slopeMoment ≤ T.integerMatrixDegreeDefect (n ⊔ n')) : b.localSubspaceOrderHom (y.step 0 ⊔ y'.step 0) ≤ n ⊓ T.o ⊔ n' ⊓ T.o := by
  obtain ⟨N, hN, hj, -⟩ := exists_local_lub_and_degree_eq_mean b hm (y ⊔ y')
  have ho {x} (hx : x ∈ T.L Unit) := (T.L Unit).inf_mem hx origin_mem_unit_lattice
  have l := ho (h.stepBoxUnion_mem_sublattice hm).1
  have l' := ho (h'.stepBoxUnion_mem_sublattice hm).1
  have m1 := defect_sup_add_inf l l'
  rw [inf_inf_inf_comm, inf_idem, (h.meet_closed hm h' e).degree_inf_o_eq_inf_zero_mean hm, h.degree_inf_o_eq_inf_zero_mean hm, h'.degree_inf_o_eq_inf_zero_mean hm] at m1
  have := filtration_mean_modular (y ⊓ 0) (y' ⊓ 0)
  rw [← filtration_sup_inf_zero_distrib, inf_inf_inf_comm, inf_idem] at this
  rw [eq_of_le_of_defect_le_closed ((T.L Unit).sup_mem l l') (ho hN)
    (sup_le (inf_le_inf_right _ (h.mono hj le_sup_left)) (inf_le_inf_right _ (h'.mono hj le_sup_right)))
    (by rw [hj.degree_inf_o_eq_inf_zero_mean hm]
        linarith), ← step_sup_filtrations]
  exact le_inf (by simpa [shift_zero_closed (b.local_subspace_mem_closed _)] using hj.2.1 _ ⟨0, rfl⟩) (b.local_subspace_le_base _)
end SaturatedSubspaceEmbedding
namespace ShuktaConstructionData

private theorem global_pairInput_eq_sup_shift_mean (Z : ShuktaConstructionData) {x x' : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) (β β' : ℝ) :
    Z.J (pairInput x β x' β') = ((Z.F x).translateLevels β ⊔ (Z.F x').translateLevels β').slopeMoment := by
  have statusFlagWeight : HasStdBasisCols (pairInput x β x' β').v := fun _ ↦ ⟨false, fun _ ↦ rfl⟩
  rw [← Z.rep.deg _ (pairInput_valid hx hx' β β'), integralDegreeFunctional_eq_degree, matrixFiltrationDegree_eq_shifted_zero Z.rep.mass statusFlagWeight,
    matrixFiltrationDegree_eq_mean Z.rep.mass statusFlagWeight]
  congr 1 with b
  simp [matrixFiltrationObj_step, matrixSpanSubspace, iSup_bool_eq, pairInput, boxDefect_unit_one_eq_self, sup_comm]

namespace PrimeLocalData
variable {Z : ShuktaConstructionData} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.PrimeLocalData ℓ)
include hℓ

private theorem unitSubspace_is_local_lub {x : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport) : D.localizationMorphism.IsShiftedFiltrationSup (Z.F x) (D.R.U x) := by
  simpa only [SaturatedSubspaceEmbedding.IsShiftedFiltrationSup, D.loc_step_eq_limit x _ hx] using
    D.R.unitSubspace_is_sup_shifted_limitStep isAdmissibleClass_finiteSupport (Z.model.isDominatedLocalValuation_prime hℓ).degree_bounds_at_two_thousand (Z.prime_delta_has_gaussian_pair_formula hℓ D.R) hx

private theorem eval_sup_shift_eq {x x' : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) (β β' : ℝ) :
    D.R.T.integerMatrixDegreeDefect (D.R.T.approx_tensor_pow (-β) (D.R.U x) ⊔ D.R.T.approx_tensor_pow (-β') (D.R.U x')) =
      ((Z.F x).translateLevels β ⊔ (Z.F x').translateLevels β').slopeMoment := by
  rw [← global_pairInput_eq_sup_shift_mean Z hx hx', Z.model.densitySubgraph.degree_bounds_at_two_thousand.pairInput_eq_pair_shift_add hx hx', ← Z.pair_val_eq_shift_add_excess_integral hℓ D.R hx hx',
    ← (Z.model.isDominatedLocalValuation_prime hℓ).degree_bounds_at_two_thousand.pairInput_eq_pair_shift_add hx hx', ← D.R.value _ (pairInput_valid hx hx' β β'),
    matrixSup_bool_eq_sup]
  simp [pairInput, boxDefect_unit_one_eq_self]

private theorem loc_step_sup_le_approxStep_sup {x x' : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) (b b' t : ℝ) :
    D.localizationMorphism.localSubspaceOrderHom ((Z.F x).step b ⊔ (Z.F x').step b') ≤ D.R.approxStep x b t ⊔ D.R.approxStep x' b' t := by
  obtain ⟨ξ, hXiValueCondition⟩ : ∃ ξ : ℝ≥0, (ξ : ℝ) = exp t := ⟨⟨_, (exp_pos t).le⟩, rfl⟩
  have hξ : ξ ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hXiValueCondition]
    positivity
  have step_eq {z : IndexedPartitionFiltration RichIndex} (hz : z.HasFiniteFiltrationSupport) c :
      (Z.F (z.scaleFiltration (exp t))).step (exp t * c) = (Z.F z).step c := by
    rw [← hXiValueCondition, Z.rep.realization_scale_eq_smul isAdmissibleClass_finiteSupport Z.model hz hξ, smul_filtration_step hξ,
      mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hξ)]
  have hX := isAdmissibleClass_finiteSupport.scale hx (exp_pos t)
  have hX' := isAdmissibleClass_finiteSupport.scale hx' (exp_pos t)
  have h := ((unitSubspace_is_local_lub hℓ D hX).translateLevels (-(exp t * b))).loc_step_zero_sup_le_inf_o_sup Z.rep.mass
    ((unitSubspace_is_local_lub hℓ D hX').translateLevels (-(exp t * b'))) (eval_sup_shift_eq hℓ D hX hX' _ _).ge
  simp [step_translate_levels, neg_neg, step_eq hx, step_eq hx'] at h
  exact h.trans (sup_le_sup (inf_comm _ _).le (inf_comm _ _).le)

/-- The prime localization morphism preserves binary joins of filtration steps exactly. -/
theorem loc_step_sup_exact {x x' : IndexedPartitionFiltration RichIndex} (hx : x.HasFiniteFiltrationSupport) (hx' : x'.HasFiniteFiltrationSupport) (b b' : ℝ) :
    D.localizationMorphism.localSubspaceOrderHom ((Z.F x).step b ⊔ (Z.F x').step b') =
      D.localizationMorphism.localSubspaceOrderHom ((Z.F x).step b) ⊔ D.localizationMorphism.localSubspaceOrderHom ((Z.F x').step b') := by
  have H {z : IndexedPartitionFiltration RichIndex} (hz : z.HasFiniteFiltrationSupport) c φ :=
    (ClosedSubspaceSystem.closedInf_spec_antitone_curve (fun t ↦ (D.R.T.C Unit).inf_mem AdelicEntropyBound.base_pow_mem_closed
      (D.R.T.shift_mem_closed _ _ (D.R.mem _ (isAdmissibleClass_finiteSupport.scale hz (exp_pos t)))))
    (D.R.approxStep_antitone isAdmissibleClass_finiteSupport (Z.model.isDominatedLocalValuation_prime hℓ).degree_bounds_at_two_thousand
    (Z.prime_delta_has_gaussian_pair_formula hℓ D.R) hz c)).2 φ
  refine le_antisymm (ClosedSubspaceSystem.le_of_forall_le_nat_truncate (D.localizationMorphism.pure _).1.1 ((D.R.T.C Unit).sup_mem (D.localizationMorphism.pure _).1.1 (D.localizationMorphism.pure _).1.1) fun φ ↦ ?_) (D.localizationMorphism.localSubspaceOrderHom.monotone.le_map_sup _ _)
  rw [D.loc_step_eq_limit x b hx, D.loc_step_eq_limit x' b' hx']
  exact CompleteRelativeRankSystem.closed_superlevel_of_degree_usc D.R.T.toCompleteRelativeRankSystem (l := atTop)
      ((RelativeRankSubspaceSystem.IsReductionCompatible.join_closed (H hx b φ) (H hx' b' φ)).mono
    (.of_forall (loc_step_sup_le_approxStep_sup hℓ D hx hx' b b'))
    (.of_forall fun _ ↦ (sup_sup_distrib_right _ _ _).ge))

/-- Prime-local ranks of integer matrix combinations of limiting steps are power invariant. -/
theorem prime_local_rank_power_invariant {m : ℕ} (c : ReplicationScheme m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → IndexedPartitionFiltration RichIndex) (a : κ → ℝ) (h : ∀ i j, (x i j).IsSupportedFiltration (c.I j)) :
    D.R.T.endomorphismRank (SubspaceSystem.Sub.matrixSupSubspace v fun i => D.R.upperRayWithBot (c.pow (x i)) (a i)) =
      D.R.T.endomorphismRank (SubspaceSystem.Sub.matrixSupSubspace v fun i => D.R.upperRayWithBot (IndexedPartitionFiltration.listAddFiltration (List.ofFn (x i))) (a i)) := by
  let x₀ := fun o : Option κ ↦ o.elim inducedConstruction fun i ↦ listAddFiltration (List.ofFn (x i))
  let x₁ := fun o : Option κ ↦ o.elim inducedConstruction fun i ↦ c.pow (x i)
  have key := D.R.local_shift_homog_of_val_homog isAdmissibleClass_finiteSupport (Z.model.isDominatedLocalValuation_prime hℓ).degree_bounds_at_two_thousand
    (Z.prime_delta_has_gaussian_pair_formula hℓ D.R) x₀ x₁ (fun o ↦ o.rec isAdmissibleClass_finiteSupport.zero fun i ↦ (c.hasFiniteSupport_replication_pow (h i)).2)
    (fun o ↦ o.rec isAdmissibleClass_finiteSupport.zero fun i ↦ (c.hasFiniteSupport_replication_pow (h i)).1) ⟨none, rfl, rfl⟩ 1 one_pos
    ?_ v some a zero_le_one
  · aesop
  intro ρ' κ' _ _ _ v' a' ξ β hξ hv'
  let y := fun i j ↦ ((a' i).elim inducedConstruction fun k ↦ x k j).scaleFiltration (ξ i)
  have hy i j : (y i j).IsSupportedFiltration (c.I j) := by
    refine .scaleFiltration ?_ (hξ i)
    cases a' i
    exacts [isSupported_zeroFiltration, h _ j]
  have e i : (x₁ (a' i)).scaleFiltration (ξ i) = c.pow (y i) ∧
      (x₀ (a' i)).scaleFiltration (ξ i) = listAddFiltration (List.ofFn (y i)) := by
    simp [x₀, x₁, y]
    cases a' i <;>
      simp only [Option.elim, zeroFiltration_scale_eq (hξ i), c.replication_pow_zero, c.replication_pow_scale_comm (hξ i),
        and_self]
  simpa only [one_mul, e] using Z.power_inv_prime_delta ℓ hℓ c v' y β hv' hy
end PrimeLocalData
end ShuktaConstructionData
structure ShuktaReductionData (A : FilteredSubspaceSystem ℚ) {T : ClosedSubspaceSystem} (b : SaturatedSubspaceEmbedding A.M T) (K : Type) [Field K] where
  res : FilteredSubspaceSystem K
  red : ∀ {ι : Type} [Fintype ι], A.M.Sub ι →o res.M.Sub ι
  reduction_preserves_rank : ∀ {ι} [Fintype ι] (S : A.M.Sub ι), RankedSubspaceSystem.subspaceRank (M := res.M) (red S) = RankedSubspaceSystem.subspaceRank S
  reduction_realization_step : ∀ (x : IndexedPartitionFiltration RichIndex) a, x.HasFiniteFiltrationSupport → red ((A.F x).step a) = (res.F x).step a
  reduction_equivariant : ∀ g ι [Fintype ι] (S : A.M.Sub ι), red ((A.act.hom g).app ι S) = (res.act.hom g).app ι (red S)
  reduction_preserves_direct_sum : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ),
    red (S.degree_direct_sum_of_generated S' : A.M.Sub (ι ⊕ κ)) = (red S).degree_direct_sum_of_generated (red S')
  reduction_map_le_and_defect_le : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    (red S).map (castIntMatrix _ t) ≤ red (S.map (castIntMatrix ℚ t)) ∧
    res.M.rel (red (S.map (castIntMatrix ℚ t))) ((red S).map (castIntMatrix _ t)) ≤
      T.rel (b.localSubspaceOrderHom (S.map (castIntMatrix ℚ t))) ((b.localSubspaceOrderHom S).map t)
namespace ValuedFiltration
variable {L L' : Type*} [NormalizedCompleteValuedLattice L] [NormalizedCompleteValuedLattice L'] (f : L →o L') (statusFlagWeight : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

/-- Predicate that an order hom preserves all pairwise step-intersection ranks between two filtrations. -/
def PreservesPairInfRank (x y : ValuedFiltration L) : Prop := ∀ a b, val (f (x.step a) ⊓ f (y.step b)) = val (x.step a ⊓ y.step b)

variable {f}
theorem PreservesPairInfRank.dist_eq_scaled_dist {x y : ValuedFiltration L} (h : PreservesPairInfRank f x y) :
    dist (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht y) = dist x y := by
  have e : jointSlopeMeasure (mapValuationPreserving f statusFlagWeight ht x) (mapValuationPreserving f statusFlagWeight ht y) = jointSlopeMeasure x y :=
    joint_slope_measure_eq_of_rectangle _ _ fun a b ↦ by
      rw [joint_slope_real_Ici_prod_Ici]
      exact (h a b).symm
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [dist_sq_eq_slope_difference_moment, dist_sq_eq_slope_difference_moment, e])

theorem PreservesPairInfRank.map_box_of_pairing_eq {x y : ValuedFiltration L} (h : PreservesPairInfRank f x y) :
    mapValuationPreserving f statusFlagWeight ht (x ⊞₂ y) = mapValuationPreserving f statusFlagWeight ht x ⊞₂ mapValuationPreserving f statusFlagWeight ht y :=
  map_box_of_dist_eq f statusFlagWeight ht (h.dist_eq_scaled_dist statusFlagWeight ht)

include statusFlagWeight ht in
theorem PreservesPairInfRank.flat_locus_smul_directions {x y : ValuedFiltration L} (h : PreservesPairInfRank f x y) (t : ℝ≥0) : PreservesPairInfRank f (t • x) y := by
  intro a b
  rcases eq_or_ne t 0 with rfl | t0
  · simp only [smul_eq_act_on_filtration, step_scale_filtration, ↓reduceIte, step_const_cut]
    split_ifs
    · simp_all
    · rw [map_bot_of_val_preserving f statusFlagWeight, bot_inf_eq, bot_inf_eq, NormalizedCompleteValuedLattice.val_bot, NormalizedCompleteValuedLattice.val_bot]
  · rw [smul_filtration_step t0]
    aesop
end ValuedFiltration

namespace FilteredSubspaceSystem
variable {K K' : Type} [Field K] [Field K'] (A : FilteredSubspaceSystem K)

/-- Structure certifying that an equivariant rank-preserving order hom transports a FilteredSubspaceSystem across fields. -/
structure FilteredReductionHom (N : RankedSubspaceSystem.{0} K') (f : A.M.Sub Unit →o N.Sub Unit) (b : RankedSubspaceSystem.SubspaceSystemAction (finiteRenamingGroup RichIndex) N) : Prop where
  subspaceRank : ∀ S, RankedSubspaceSystem.subspaceRank (f S) = RankedSubspaceSystem.subspaceRank S
  top : f ⊤ = ⊤
  act : ∀ g S, (b.hom g).app Unit (f S) = f ((A.act.hom g).app Unit S)
  pair : ∀ x x' : IndexedPartitionFiltration RichIndex, x.HasFiniteFiltrationSupport → x'.HasFiniteFiltrationSupport → ValuedFiltration.PreservesPairInfRank f (A.F x) (A.F x')
  power : ∀ {m} (c : ReplicationScheme m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K')
    (x : κ → Fin m → IndexedPartitionFiltration RichIndex) (a : κ → ℝ), (∀ i j, (x i j).IsSupportedFiltration (c.I j)) →
    RankedSubspaceSystem.subspaceRank (M := N) (⨆ i, SubspaceSystem.Sub.localFiltrationBoxDefect (fun r => v r i) (f ((A.F (c.pow (x i))).step (a i)))) =
      RankedSubspaceSystem.subspaceRank (M := N) (⨆ i, SubspaceSystem.Sub.localFiltrationBoxDefect (fun r => v r i)
        (f ((A.F (IndexedPartitionFiltration.listAddFiltration (List.ofFn (x i)))).step (a i))))

variable {A} {N : RankedSubspaceSystem.{0} K'} {f : A.M.Sub Unit →o N.Sub Unit} {b : SubspaceSystemAction (finiteRenamingGroup RichIndex) N} (h : A.FilteredReductionHom N f b)

def FilteredReductionHom.shukta_witness_of_extremal_flat : FilteredSubspaceSystem K' where
  M := N
  mass := by
    show RankedSubspaceSystem.subspaceRank (⊤ : N.Sub Unit) = 1
    rw [← h.top, h.subspaceRank]
    exact A.mass
  F x := ValuedFiltration.mapValuationPreserving f h.subspaceRank h.top (A.F x)
  act := b.toSubspaceSystemAction
  subspace_action_preserves_rank := b.subspaceRank
  realization_step_equivariant g x a hx := (h.act g _).trans (congrArg f (A.realization_step_equivariant g x a hx))
  chain I x x' hx hx' hc p q r hp hq hr a a' :=
    (h.pair x x' hx hx' a a').trans (A.chain I x x' hx hx' hc p q r hp hq hr a a')
  normal x x' hx hx' :=
    let ⟨p, q, r, e⟩ := A.normal x x' hx hx'
    ⟨p, q, r, fun a b => (h.pair x x' hx hx' a b).trans (e a b)⟩
  scale ξ x hξ hx := by rw [A.scale ξ x hξ hx, ValuedFiltration.map_valuation_preserving_smul]
  add I I' x x' hx hx' hd := by
    rw [A.add I I' x x' hx hx' hd]
    exact (h.pair x x' ⟨I, hx⟩ ⟨I', hx'⟩).map_box_of_pairing_eq h.subspaceRank h.top
  lift ϱ I x hx := by
    have k := (h.pair _ x ⟨I, IndexedPartitionFiltration.isSupported_stepFiltration le_rfl⟩ ⟨I, hx⟩).flat_locus_smul_directions h.subspaceRank h.top ϱ
    rw [A.lift ϱ I x hx, k.map_box_of_pairing_eq h.subspaceRank h.top, ValuedFiltration.map_valuation_preserving_smul]
  common_lift_preserves_distance ϱ I x x' hx hx' :=
    ((h.pair _ _ ⟨I, hx.lift ϱ.2⟩ ⟨I, hx'.lift ϱ.2⟩).dist_eq_scaled_dist h.subspaceRank h.top).trans
      ((A.common_lift_preserves_distance ϱ I x x' hx hx').trans ((h.pair x x' ⟨I, hx⟩ ⟨I, hx'⟩).dist_eq_scaled_dist h.subspaceRank h.top).symm)
  power := h.power

end FilteredSubspaceSystem
end Shukta
end
end
end
@[expose] public section

namespace Shukta.ShuktaConstructionData.PrimeLocalData
variable {Z : ShuktaConstructionData} {P} [hP : Fact P.Prime] (D : Z.PrimeLocalData P)
open RankedSubspaceSystem ShiftedIntervalQuotient RelativeRankSubspaceSystem
local notation "𝓛" => D.localizationMorphism.localSubspaceOrderHom
local notation "𝓗" S => And.left (And.left (D.localizationMorphism.pure S))
local notation "𝓞" S => And.left (And.right (And.left (D.localizationMorphism.pure S)))
local notation "𝓡" f:max S:max => f _ (𝓗 S) (𝓞 S)

/-- Produces ShuktaReductionData over ZMod P from prime-local realization data at P. -/
theorem nonempty_zmod_reduction_data : Nonempty (ShuktaReductionData Z.toFilteredSubspaceSystem2 D.localizationMorphism (ZMod P)) := by
  have p := hP.1
  obtain ⟨r⟩ := D.R.T.nonempty_zmod_reduction P (D.has_prime_shift_action p)
  obtain ⟨a, hlg, ha⟩ := r.exists_equivariant_group_action ZMod.intCast_surjective D.act
  have hR {ι} [Fintype ι] (S : Z.M.Sub ι) := (D.localizationMorphism.pure S).2 ▸ 𝓡 r.reduce_preserves_rank S
  have hact g ι [Fintype ι] (S : Z.M.Sub ι) := (D.exists_equivariant_local_action p g S ▸ 𝓡 (ha g ι) S).symm
  have hI {S S' : Z.M.Sub Unit} (h : 𝓛 (S ⊔ S') = 𝓛 S ⊔ 𝓛 S') :
      subspaceRank (r.ρ (𝓛 S) ⊓ r.ρ (𝓛 S')) = subspaceRank (S ⊓ S') := by
    rw [← add_right_inj (subspaceRank (S ⊔ S')), subspace_rank_modular, ← hR, h, 𝓡 (𝓡 r.reduce_sup_of_bounded_closed S) S', subspace_rank_modular, hR, hR]
  exact ⟨⟨(⟨hR, (D.localizationMorphism.local_subspace_map_top (ι := Unit) Z.rep.mass ▸ r.reduce_base_pow_eq_top :), (hact · Unit · |>.symm),
      fun _ _ hx hx' _ _ ↦ hI (D.loc_step_sup_exact p hx hx' _ _),
      fun cp _ _ _ _ v x a' h ↦ by
        obtain ⟨w, rfl⟩ := ZMod.intCast_surjective.comp_left.comp_left v
        have := D.prime_local_rank_power_invariant p cp w x a' h
        simp only [← D.loc_step_eq_limit, (cp.hasFiniteSupport_replication_pow <| h ·),
          ← r.reduce_preserves_rank _ (D.R.T.matrixSup_mem_closed w fun i ↦ 𝓗 _) (Finset.sup_le fun i _ ↦ map_le_base_pow_of_le _ (𝓞 _)),
          r.reduce_matrix_sup_subspace w fun i ↦ ⟨𝓗 _, 𝓞 _⟩, matrixSupSubspace_eq_iSup] at this
        assumption⟩ : Z.toFilteredSubspaceSystem2.FilteredReductionHom _ (r.ρ.comp 𝓛) ⟨a, hlg⟩).shukta_witness_of_extremal_flat, r.ρ.comp 𝓛, hR, fun _ _ _ ↦ rfl, hact,
    fun S S' ↦ (D.localizationMorphism.degree_direct_sum_of_generated S S' ▸ 𝓡 (𝓡 r.reduce_direct_sum S) S' :),
    fun t S ↦ by
      erw [← 𝓡 (r.reduce_matrix_map t) S]
      exact ⟨r.ρ.monotone (D.localizationMorphism.map t S), (r.reduced_rel_eq_rel_truncate (𝓗 _) (𝓞 _) (D.R.T.map_mem_closed t _ (𝓗 S)) (map_le_base_pow_of_le t (𝓞 S))).trans_le (rel_le_rel_of_right_ge _ _ le_sup_left)⟩⟩⟩
end Shukta.ShuktaConstructionData.PrimeLocalData
open scoped NNReal ENNReal
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
universe u

/-- Produces ShuktaReductionData over the algebraic closure of F_P for every prime P. -/
theorem ShuktaConstructionData.PrimeLocalData.nonempty_algClosure_reduction_data {Z : ShuktaConstructionData} (P : Nat.Primes) (D : Z.PrimeLocalData P) :
    Nonempty (ShuktaReductionData Z.toFilteredSubspaceSystem2 D.localizationMorphism (primeFieldAlgClosure P)) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨r⟩ := D.nonempty_zmod_reduction_data
  obtain ⟨N, ⟨B⟩⟩ := RankedSubspaceSystem.exists_algebraic_baseChange (K' := primeFieldAlgClosure P) r.res.M
  obtain ⟨b', hb'⟩ := B.exists_equivariant_group_action ⟨r.res.act, r.res.subspace_action_preserves_rank⟩
  have h : r.res.FilteredReductionHom N (OrderHom.ofClass (B.app Unit)) b' :=
    { subspaceRank := B.rank_app_eq Unit
      top := TopHomClass.map_top (B.app Unit)
      act := fun g S => hb' g Unit S
      pair := fun _ _ _ _ _ _ => (congrArg val (InfHomClass.map_inf (B.app Unit) _ _)).symm.trans (B.rank_app_eq Unit _)
      power := by
        intro m c ρ κ _ _ v x a hx
        exact B.congr (fun i => (r.res.F (c.pow (x i))).step (a i))
          (fun i => (r.res.F (IndexedPartitionFiltration.listAddFiltration (List.ofFn (x i)))).step (a i))
          (fun t a' => r.res.power c t (x ∘ a') (a ∘ a') fun j => hx (a' j)) v id }
  have hr {ι} [Fintype ι] (S S' : r.res.M.Sub ι) :
      N.rel (B.app ι S) (B.app ι S') = r.res.M.rel S S' := by
    simp only [RankedSubspaceSystem.rel_eq_ofReal_lattice_rel, ContinuousValuedLattice.rel, ← InfHomClass.map_inf]
    exact congrArg ENNReal.ofReal (congrArg₂ (· - ·) (B.rank_app_eq _ S) (B.rank_app_eq _ _))
  have e : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : r.res.M.Sub ι),
      (B.app ι X).map (castIntMatrix _ t) = B.app κ (X.map (castIntMatrix _ t)) := fun t X => by
    rw [B.app_map_eq]
    simp
  exact ⟨{ res := h.shukta_witness_of_extremal_flat
           red := fun {ι} _ => (OrderHom.ofClass (B.app ι)).comp r.red
           reduction_preserves_rank := fun S => (B.rank_app_eq _ _).trans (r.reduction_preserves_rank S)
           reduction_realization_step x a hx :=
             (congrArg (B.app Unit) (r.reduction_realization_step x a hx)).trans
               (ValuedFiltration.step_map_valuation_preserving _ h.subspaceRank h.top _ a).symm
           reduction_equivariant := fun g ι _ S => (congrArg (B.app ι) (r.reduction_equivariant g ι S)).trans (hb' g ι _).symm
           reduction_preserves_direct_sum := fun S S' => (congrArg (B.app _) (r.reduction_preserves_direct_sum S S')).trans (B.subspace_hom_app_direct_sum _ _)
           reduction_map_le_and_defect_le t S := by
             obtain ⟨hle, hdef⟩ := r.reduction_map_le_and_defect_le t S
             exact ⟨(e t _).trans_le (OrderHomClass.mono _ hle),
               ((congrArg (N.rel _) (e t _)).trans (hr _ _)).trans_le hdef⟩ }⟩

theorem SaturatedSubspaceEmbedding.exists_continuous_filtration_lift {M : RankedSubspaceSystem.{0} ℚ} {T : ClosedSubspaceSystem} (b : SaturatedSubspaceEmbedding M T) (hm : M.totalValuation = 1) :
    ∃ filtrationLift : M.F → T.X, Continuous filtrationLift ∧ ∀ y : M.F, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.approx_tensor_pow (-β) (b.localSubspaceOrderHom (y.step β))) (filtrationLift y).pt.1 :=
  T.exists_continuous_filtration_lift (𝔏 := M.Sub Unit) hm b.localSubspaceOrderHom (fun S => (b.pure S).1) fun S => (b.pure S).2

/-- Packages a prime localization morphism into the continuous filtration-to-place embedding structure. -/
def SaturatedSubspaceEmbedding.toPlaceEmbedding {M : RankedSubspaceSystem.{0} ℚ} {T : ClosedSubspaceSystem} (b : SaturatedSubspaceEmbedding M T) (hm : M.totalValuation = 1) : FiltrationLift (M.Sub Unit) where
  T := T
  total_valuation_eq_one := hm
  localSubspaceOrderHom := b.localSubspaceOrderHom
  pure S := (b.pure S).1
  local_subspace_rank_eq_val S := (b.pure S).2
  B := Set.univ
  is_nonempty_closed_geodesic_convex := haveI : Nonempty T.X := ⟨(b.exists_continuous_filtration_lift hm).choose 0⟩; IsNonemptyClosedGeodesicConvex.closed_geodesic_convex_univ
  filtrationLift := (b.exists_continuous_filtration_lift hm).choose
  filtration_lift_mem_target _ := trivial
  continuous_filtration_lift := (b.exists_continuous_filtration_lift hm).choose_spec.1
  finite_range_lift_spec := (b.exists_continuous_filtration_lift hm).choose_spec.2




namespace RankedSubspaceSystem
variable {R : Type} [CommRing R] {M : RankedSubspaceSystem.{u} R} {𝒰 : Set (M.Sub Unit)} {ι : Type} [Fintype ι]

theorem isGeneratedSubspace_sSup_finite {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, SubspaceSystem.IsGeneratedSubspace 𝒰 ι A) :
    SubspaceSystem.IsGeneratedSubspace 𝒰 ι (sSup s) := by
  obtain ⟨t, rfl⟩ := hs.exists_finset_coe
  rw [← Finset.sup_id_eq_sSup]
  exact Finset.sup_induction (.bot ι) (fun _ a _ b => a.sup b) h
theorem isGeneratedSubspace_sInf_finite {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, SubspaceSystem.IsGeneratedSubspace 𝒰 ι A) :
    SubspaceSystem.IsGeneratedSubspace 𝒰 ι (sInf s) := by
  obtain ⟨t, rfl⟩ := hs.exists_finset_coe
  rw [← Finset.inf_id_eq_sInf]
  exact Finset.inf_induction (.top ι) (fun _ a _ b => a.inf b) h
end RankedSubspaceSystem

namespace ArithmeticShukta
private theorem reindexingPermutationMatrix_eq_reindexMatrix {R ι κ : Type} [CommRing R] (e : ι ≃ κ) :
    reindexingPermutationMatrix R e = reindexMatrix R e.symm :=
  Matrix.ext fun i j => by
    classical
    change (if e j = i then (1 : R) else 0) = if j = e.symm i then 1 else 0
    exact if_congr e.eq_symm_apply.symm rfl rfl

open SubspaceSystem.Sub
variable {A : ArithmeticShukta} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Closure axioms for a subspace predicate under top, direct sum, reindexing, injective images, flat, and projection. -/
structure IsSubspaceInductionClosed (Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop) : Prop where
  top : Q Unit ⊤
  sum : ∀ {ι κ} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {S' : A.M.Sub κ}, Q ι S → Q κ S' → Q (ι ⊕ κ) (shuktaSubspaceDirectSum S S')
  perm : ∀ {ι κ} [Fintype ι] [Fintype κ] (e : ι ≃ κ) {S : A.M.Sub ι}, Q ι S → Q κ (reindexShuktaSubspace e S)
  img : ∀ {ι κ} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : A.M.Sub ι}, Function.Injective g.mulVec → Q ι S → Q κ (integerMatrixSubspaceImage g S)
  flat : ∀ {ι κ} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q κ (flat S) ∧ Q ι (leftProjectionSubspace S)

namespace IsSubspaceInductionClosed
variable {Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop} (hQ : IsSubspaceInductionClosed Q)
include hQ

theorem subspace_ind_int_image (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : Q ι S) : Q κ (integerMatrixSubspaceImage t S) := by
  classical
  have e : castIntMatrix ℚ (leftBlockProjectionMatrix κ ι) = reindexMatrix ℚ Sum.inl :=
    Matrix.ext fun _ _ => by simp [leftBlockProjectionMatrix, reindexMatrix]
  convert (hQ.flat (hQ.img (Matrix.fromRows t 1) (fun v w e => funext fun i => by simpa using congrFun e (.inr i)) h)).2
  exact subspace_eq_of_mem_iff fun x => by
    simp [-reindex_matrix_action_eq_funLeft, e, Matrix.fromRows_map, generated_action_fromRows_apply,
      reindex_matrix_action_apply, Function.comp_def]
theorem subspace_ind_bot (ι : Type) [Fintype ι] : Q ι ⊥ := by
  simpa [integerMatrixSubspaceImage] using hQ.subspace_ind_int_image (0 : Matrix ι Unit ℤ) hQ.top
theorem subspace_ind_top_of_equiv (e : ι ≃ κ) (h : Q ι ⊤) : Q κ ⊤ := by
  convert hQ.perm e h
  rw [reindexShuktaSubspace, reindexingPermutationMatrix_eq_reindexMatrix]
  exact (top_unique fun x _ => mem_map_reindex_matrix.2 ⟨x ∘ e, mem_subspace_top _, by simp [Function.comp_def]⟩).symm

theorem top_mem_subspace_system (ι : Type) [Fintype ι] : Q ι ⊤ := by
  refine hQ.subspace_ind_top_of_equiv (Fintype.equivFin ι).symm ?_
  generalize Fintype.card ι = n
  induction n with
  | zero => exact (subspace_eq_of_isEmpty_index (⊥ : A.M.Sub (Fin 0)) ⊤) ▸ hQ.subspace_ind_bot _
  | succ n ih => exact hQ.subspace_ind_top_of_equiv finSumFinEquiv (by simpa using hQ.sum ih (hQ.subspace_ind_top_of_equiv (Equiv.ofUnique Unit (Fin 1)) hQ.top))
theorem inf_comap_mem_lattice (t : Matrix κ ι ℤ) {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : Q ι S) (h' : Q κ S') :
    Q ι (S ⊓ pullbackTensorValuation (castIntMatrix ℚ t) S') := by
  classical
  convert ((hQ.flat (hQ.subspace_ind_int_image (Matrix.fromBlocks t (-1) (1 : Matrix ι ι ℤ) 0) (hQ.sum h h'))).1)
  refine subspace_eq_of_mem_iff fun x => ?_
  have hr : castIntMatrix ℚ (rightBlockInclusionMatrix κ ι) = Matrix.fromRows 0 (1 : Matrix ι ι ℚ) := by
    ext j k
    cases j <;> simp [rightBlockInclusionMatrix, Matrix.one_apply]
  have hg : castIntMatrix ℚ (Matrix.fromBlocks t (-1 : Matrix κ κ ℤ) (1 : Matrix ι ι ℤ) 0) =
      Matrix.fromBlocks (castIntMatrix ℚ t) (-1) (1 : Matrix ι ι ℚ) 0 := by
    ext j k
    cases j <;> cases k <;> simp [Matrix.one_apply]
  simp [hr, hg, generated_action_fromRows_apply, generated_action_fromBlocks_apply,
    generated_subspace_action_neg_apply, mem_subspace_direct_sum]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨Sum.elim x (generated_subspace_action A.M.W (castIntMatrix ℚ t) x), ⟨h1, h2⟩, by simp⟩
  · rintro ⟨z, ⟨h1, h2⟩, e⟩
    obtain ⟨e1, rfl⟩ := Sum.elim_eq_iff.1 e
    grind
/-- Induction principle showing any closed predicate holding on generators holds on all generated subspaces. -/
theorem subspace_ind_of_generated {𝒰 : Set (A.M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Q Unit U) {S : A.M.Sub ι}
    (h : SubspaceSystem.IsGeneratedSubspace 𝒰 ι S) : Q ι S := by
  classical
  induction h with
  | gen hU => simp_all
  | bot ι => exact hQ.subspace_ind_bot ι
  | inf _ _ a b => simpa using hQ.inf_comap_mem_lattice 1 a b
  | sup _ _ a b =>
    convert hQ.subspace_ind_int_image (Matrix.fromCols 1 1) (hQ.sum a b)
    rw [integerMatrixSubspaceImage, castIntMatrix, Matrix.fromCols_map, Matrix.map_one _ Int.cast_zero Int.cast_one,
      matrix_map_direct_sum_fromCols, subspace_map_one, subspace_map_one]
  | map t _ a =>
    obtain ⟨c, t', hc, rfl⟩ := SaturatedSubspaceRealization.exists_unit_smul_int_matrix t
    rw [matrix_map_unit_smul hc]
    exact hQ.subspace_ind_int_image t' a
  | comap t _ b =>
    obtain ⟨c, t', hc, rfl⟩ := SaturatedSubspaceRealization.exists_unit_smul_int_matrix t
    simpa [matrix_comap_unit_smul hc] using hQ.inf_comap_mem_lattice t' (hQ.top_mem_subspace_system _) b
end IsSubspaceInductionClosed

theorem top_mem_generating_filtration_steps (A : ArithmeticShukta) : (⊤ : A.M.Sub Unit) ∈ A.generatingFiltrationSteps := A.toFilteredSubspaceSystem.top_mem_generating_filtration_steps
theorem bot_mem_generating_filtration_steps (A : ArithmeticShukta) : (⊥ : A.M.Sub Unit) ∈ A.generatingFiltrationSteps := A.toFilteredSubspaceSystem.bot_mem_generating_filtration_steps
theorem isGeneratedSubspace_of_mem_gen {U : A.M.Sub Unit} (h : U ∈ A.generatingFiltrationSteps) : A.IsGeneratedSubspace U := .gen h
theorem isGeneratedSubspace_bot : A.IsGeneratedSubspace (⊥ : A.M.Sub ι) := .bot ι
theorem isGeneratedSubspace_top : A.IsGeneratedSubspace (⊤ : A.M.Sub ι) := .top ι
theorem isGeneratedSubspace_inf {S S' : A.M.Sub ι} (h : A.IsGeneratedSubspace S) (h' : A.IsGeneratedSubspace S') : A.IsGeneratedSubspace (S ⊓ S') := h.inf h'
theorem isGeneratedSubspace_sup {S S' : A.M.Sub ι} (h : A.IsGeneratedSubspace S) (h' : A.IsGeneratedSubspace S') : A.IsGeneratedSubspace (S ⊔ S') := h.sup h'
theorem isGeneratedSubspace_map (t : Matrix κ ι ℚ) {S : A.M.Sub ι} (h : A.IsGeneratedSubspace S) : A.IsGeneratedSubspace (S.map t : A.M.Sub κ) :=
  h.map t
theorem isGeneratedSubspace_comap (t : Matrix κ ι ℚ) {S : A.M.Sub κ} (h : A.IsGeneratedSubspace S) :
    A.IsGeneratedSubspace (S.pullbackTensorValuation t : A.M.Sub ι) :=
  h.comap t
theorem isGeneratedSubspace_int_kernel_part (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.IsGeneratedSubspace S) : A.IsGeneratedSubspace (integerMatrixKernelPart t S) :=
  h.inf (.comap _ (.bot _))
theorem isGeneratedSubspace_direct_sum {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : A.IsGeneratedSubspace S) (h' : A.IsGeneratedSubspace S') :
    A.IsGeneratedSubspace (shuktaSubspaceDirectSum S S') :=
  h.degree_direct_sum_of_generated h'
theorem isGeneratedSubspace_pi_subspace {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.IsGeneratedSubspace (S j)) :
    A.IsGeneratedSubspace (SubspaceSystem.Sub.indexedSubspaceProduct S : A.M.Sub (ι × J)) := .indexedSubspaceProduct h
theorem is_generated_coordinate_product {U : ι → A.M.Sub Unit} (h : ∀ j, A.IsGeneratedSubspace (U j)) : A.IsGeneratedSubspace (PolynomialFiltrations.coordinateProduct U) := by
  rw [PolynomialFiltrations.coordinateProduct, ← Finset.inf_univ_eq_iInf]
  exact .generated_finset_inf _ fun j _ => (h j).comap _

theorem isGeneratedSubspace_act (g : finiteRenamingGroup RichIndex) {S : A.M.Sub ι} (h : A.IsGeneratedSubspace S) : A.IsGeneratedSubspace ((A.act.hom g).app ι S) :=
  h.generated_subspace_action g
/-- Structural induction principle for generated subspaces of an ArithmeticShukta. -/
theorem isGeneratedSubspace_induction {P : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop}
    (step : ∀ U ∈ A.generatingFiltrationSteps, P Unit U)
    (hsum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ),
      A.IsGeneratedSubspace S → A.IsGeneratedSubspace S' →
      P ι S → P κ S' → P (ι ⊕ κ) (shuktaSubspaceDirectSum S S'))
    (hStepPerm : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι),
      A.IsGeneratedSubspace S → P ι S → P κ (reindexShuktaSubspace e S))
    (hImageSetIdentity : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.IsGeneratedSubspace S →
      Function.Injective g.mulVec → P ι S → P κ (integerMatrixSubspaceImage g S))
    (hDecompositionEq : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.IsGeneratedSubspace S → P (ι ⊕ κ) S →
      P κ (flat S) ∧ P ι (leftProjectionSubspace S))
    {S : A.M.Sub ι} (h : A.IsGeneratedSubspace S) : P ι S := by
  have hQ : IsSubspaceInductionClosed fun ι [Fintype ι] S => A.IsGeneratedSubspace S ∧ P ι S :=
    ⟨⟨isGeneratedSubspace_top, step _ A.top_mem_generating_filtration_steps⟩,
      fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a.degree_direct_sum_of_generated b, hsum _ _ a b p q⟩,
      fun e _ ⟨a, p⟩ => ⟨a.map _, hStepPerm e _ a p⟩, fun g _ hg ⟨a, p⟩ => ⟨a.map _, hImageSetIdentity g _ a hg p⟩,
      fun ⟨a, p⟩ => ⟨⟨a.comap _, (hDecompositionEq _ a p).1⟩, a.map _, (hDecompositionEq _ a p).2⟩⟩
  exact (hQ.subspace_ind_of_generated (fun U hU => ⟨.gen hU, step U hU⟩) h).2
variable {y z : A.M.F}
theorem IsFinitelyGeneratedFiltration.isFinitelyGeneratedFiltration_of_finset {s : Set (A.M.Sub Unit)} (fin : s.Finite) (hs : ∀ S ∈ s, A.IsGeneratedSubspace S)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ y.step a ∈ s) : A.IsFinitelyGeneratedFiltration y :=
      ⟨((fin.insert ⊥).insert ⊤).subset (Set.range_subset_iff.2 fun a => by
  simp_all),
  fun a => by rcases h a with e | e | e <;> simp_all [isGeneratedSubspace_top, isGeneratedSubspace_bot]⟩
theorem IsFinitelyGeneratedFiltration.isFinitelyGeneratedFiltration_of_subset (hz : A.IsFinitelyGeneratedFiltration z)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, z.step b = y.step a) :
    A.IsFinitelyGeneratedFiltration y := isFinitelyGeneratedFiltration_of_finset hz.1 (Set.forall_mem_range.2 hz.2) h
theorem IsFinitelyGeneratedFiltration.inducedConstruction : A.IsFinitelyGeneratedFiltration 0 := isFinitelyGeneratedFiltration_of_finset Set.finite_empty (by simp) fun a => by
  rw [ValuedFiltration.zero_filtration_step]
  grind
theorem IsFinitelyGeneratedFiltration.smul (h : A.IsFinitelyGeneratedFiltration y) (ξ : ℝ≥0) : A.IsFinitelyGeneratedFiltration (ξ • y) := h.isFinitelyGeneratedFiltration_of_subset fun a => by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [zero_smul_cone_point, ValuedFiltration.zero_filtration_step]
    split <;> simp
  · exact .inr (.inr ⟨_, (ValuedFiltration.smul_filtration_step hξ y a).symm⟩)
theorem IsFinitelyGeneratedFiltration.translateLevels (h : A.IsFinitelyGeneratedFiltration y) (c : ℝ) : A.IsFinitelyGeneratedFiltration (y.translateLevels c) :=
  h.isFinitelyGeneratedFiltration_of_subset fun _ => .inr (.inr ⟨_, rfl⟩)
theorem IsFinitelyGeneratedFiltration.discretizeLevels (h : A.IsFinitelyGeneratedFiltration y) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) : A.IsFinitelyGeneratedFiltration (y.discretizeLevels δ θ hδ) :=
  h.isFinitelyGeneratedFiltration_of_subset fun _ => .inr (.inr ⟨_, rfl⟩)
theorem IsFinitelyGeneratedFiltration.actOnFiltration (h : A.IsFinitelyGeneratedFiltration y) (g : finiteRenamingGroup RichIndex) : A.IsFinitelyGeneratedFiltration (A.toFilteredSubspaceSystem.actOnFiltration g y) :=
  ⟨(h.1.image _).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
    fun a => (h.2 a).generated_subspace_action g⟩
theorem IsFinitelyGeneratedFiltration.box (h : A.IsFinitelyGeneratedFiltration y) (h' : A.IsFinitelyGeneratedFiltration z) : A.IsFinitelyGeneratedFiltration (y ⊞₂ z) := ⟨ValuedFiltration.finite_range_box h.1 h'.1,
  ValuedFiltration.box_step_mem_of_finite_sup_inf_closed (fun _ => RankedSubspaceSystem.isGeneratedSubspace_sSup_finite) (fun _ => RankedSubspaceSystem.isGeneratedSubspace_sInf_finite) h.1 h'.1 h.2 h'.2⟩
variable (P : Nat.Primes)
theorem reduceFiltration_step_eq (y : A.M.F) (a : ℝ) : (A.reduceFiltration P y).step a = A.red P (y.step a) := rfl
theorem reduceFiltration_mean_eq (y : A.M.F) : (A.reduceFiltration P y).slopeMoment = y.slopeMoment := ValuedFiltration.slope_moment_map_valuation_preserving _ _ _ y
theorem reduceFiltration_preserves_step_bound {y : A.M.F} {R : ℕ} (h : PolynomialFiltrations.IsBoundedIntegralFiltration y R) : PolynomialFiltrations.IsBoundedIntegralFiltration (A.reduceFiltration P y) R :=
  ⟨fun a => congrArg (A.red P) (h.1 a), (congrArg (A.red P) h.2.1).trans (A.reduction_top_eq_top P),
  (congrArg (A.red P) h.2.2).trans (ValuedFiltration.map_bot_of_val_preserving _ (A.reduction_preserves_rank P))⟩
end ArithmeticShukta
namespace LocalMatrixDefect
open SubspaceSystem SubspaceSystem.Sub
variable {T : ClosedSubspaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Relates the shift defect of a matrix image to the ranks of the source and kernel. -/
theorem rel_map_shift_add_ker_eq (t : Matrix κ ι ℤ) {X : T.toSubspaceSystem.Sub ι} (hX : T.IsSaturatedSubspace X) (hK : T.IsSaturatedSubspace (X ⊓ pullbackTensorValuation t ⊥))
    {ϑ : ℝ} (h : 0 ≤ ϑ) : T.rel (X.map t) (T.approx_tensor_pow ϑ (X.map t)) + ENNReal.ofReal (ϑ * T.endomorphismRank (X ⊓ pullbackTensorValuation t ⊥)) =
      ENNReal.ofReal (ϑ * T.endomorphismRank X) := by
  rw [ClosedSubspaceSystem.shift_map_closed ϑ t hX.1, ← hX.rel_shift_closed_eq h, ← hK.rel_shift_closed_eq h, T.rel_eq_rel_map_add_kernel t (T.shift_le_self_of_nonneg ϑ h X hX.1)]
  refine congrArg _ (T.rel_eq_of_inf_eq ?_).symm
  simp [← hX.2.2 ϑ h, ← hK.2.2 ϑ h, inf_assoc, inf_left_comm]

end LocalMatrixDefect

/-- The log-weighted sum of p-adic valuations of a nonzero integer equals the log of its absolute value. -/
theorem hasSum_log_mul_padicValInt (q : ℤ) :
    HasSum (fun ℓ : Nat.Primes => Real.log ℓ * padicValInt ℓ q) (Real.log |(q : ℝ)|) := by
  rw [show |(q : ℝ)| = q.natAbs by aesop]
  have hf : HasSum (fun p : ℕ => (q.natAbs.factorization p : ℝ) * Real.log p) (Real.log q.natAbs) := by
    rw [Real.log_nat_eq_sum_factorization]
    exact hasSum_sum_of_ne_finset_zero fun p hp => by simp [Finsupp.notMem_support_iff.1 hp]
  refine ((Function.Injective.hasSum_iff (g := (Subtype.val : Nat.Primes → ℕ)) Subtype.val_injective (by simp_all)).2 hf).congr_fun ?_
  intro ℓ
  simp [padicValInt, Nat.factorization_def _ ℓ.2, mul_comm]

namespace ArithmeticShukta
variable {A : ArithmeticShukta} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (ℓ : Nat.Primes)

open SubspaceSystem SubspaceSystem.Sub SaturatedSubspaceRealization RankedSubspaceSystem

private theorem int_image_mul_eq_comp (s : Matrix μ κ ℤ) t (S : A.M.Sub ι) :
    S.map (castIntMatrix ℚ (s * t)) = integerMatrixSubspaceImage s (integerMatrixSubspaceImage t S) := by
  simp [integerMatrixSubspaceImage, cast_int_matrix_mul, subspace_map_map_eq_mul]
theorem local_subspace_map_top : A.localSubspaceOrderHom ℓ (⊤ : A.M.Sub ι) = (A.pl ℓ).T.o.pow ι :=
  (A.localizationMorphism ℓ).local_subspace_map_top A.mass
theorem local_subspace_map_bot : A.localSubspaceOrderHom ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (A.localizationMorphism ℓ).local_subspace_map_bot
theorem local_subspace_map_inf (S S' : A.M.Sub ι) : A.localSubspaceOrderHom ℓ (S ⊓ S') = A.localSubspaceOrderHom ℓ S ⊓ A.localSubspaceOrderHom ℓ S' :=
  (A.localizationMorphism ℓ).local_subspace_map_inf S S'
private theorem loc_finset_inf_comap_eq {J : Type} [Fintype J] (f : J → κ → ι) (S : J → A.M.Sub κ)
    (covers : ∀ i, ∃ j k, f j k = i) :
    A.localSubspaceOrderHom ℓ (Finset.univ.inf fun j => (S j).pullbackTensorValuation (reindexMatrix ℚ (f j))) =
      Finset.univ.inf fun j => (A.localSubspaceOrderHom ℓ (S j)).pullbackTensorValuation (reindexMatrix ℤ (f j)) := by
  classical
  refine Eq.trans ?_ (inf_eq_right.2 (show _ ≤ (A.pl ℓ).T.o.pow ι from ?_))
  · generalize (Finset.univ : Finset J) = s
    induction s using Finset.induction_on with
    | empty => simpa using local_subspace_map_top ℓ
    | insert j s hj ih =>
      rw [Finset.inf_insert, Finset.inf_insert, inf_comm, ← cast_int_matrix_reindex_matrix,
        A.localization_inf_comap, ih]
      ac_rfl
  · intro x hx
    refine mem_subspace_coordinate_power.2 fun i => ?_
    obtain ⟨j, k, rfl⟩ := covers i
    exact mem_subspace_coordinate_power.1
      ((A.local_image_pure_and_rank_eq ℓ (S j)).1.2.1
        (mem_pullback_reindex_matrix.1 (mem_subspace_finset_inf_iff.1 hx j (Finset.mem_univ j)))) k
theorem loc_int_kernel_part_eq (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.localSubspaceOrderHom ℓ (integerMatrixKernelPart t S) = A.localSubspaceOrderHom ℓ S ⊓ SubspaceSystem.Sub.pullbackTensorValuation t ⊥ := by
  simpa [local_subspace_map_bot] using A.localization_inf_comap ℓ t S ⊥

theorem loc_pi_subspace_eq {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.localSubspaceOrderHom ℓ (SubspaceSystem.Sub.indexedSubspaceProduct S : A.M.Sub (ι × J)) = SubspaceSystem.Sub.indexedSubspaceProduct fun j => A.localSubspaceOrderHom ℓ (S j) := by
  simp only [product_subspace_eq_inf_selector_comap]
  exact loc_finset_inf_comap_eq ℓ (fun j i => (i, j)) S fun (i, j) => ⟨j, i, rfl⟩

open Classical in
theorem loc_box_subspace_eq_inf_comap (U : ι → A.M.Sub Unit) : A.localSubspaceOrderHom ℓ (PolynomialFiltrations.coordinateProduct U) =
    Finset.univ.inf fun j => (A.localSubspaceOrderHom ℓ (U j)).pullbackTensorValuation fun (_ : Unit) i => if i = j then 1 else 0 := by
  rw [PolynomialFiltrations.coordinateProduct, ← Finset.inf_univ_eq_iInf]
  exact loc_finset_inf_comap_eq ℓ (fun j (_ : Unit) => j) U fun j => ⟨j, (), rfl⟩

theorem loc_int_image_of_left_inv [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.localSubspaceOrderHom ℓ (integerMatrixSubspaceImage t S) = (A.localSubspaceOrderHom ℓ S).map t := by
  classical
  have h' : castIntMatrix ℚ s * castIntMatrix ℚ t = 1 := by
    rw [← cast_int_matrix_mul, h]
    simp
  have e : integerMatrixSubspaceImage t S =
      (⊤ ⊓ S.pullbackTensorValuation (castIntMatrix ℚ s)) ⊓ pullbackTensorValuation (castIntMatrix ℚ (1 - t * s)) ⊥ := by
    rw [integerMatrixSubspaceImage, matrix_map_eq_two_comaps h', top_inf_eq, inf_comm]
    congr 2
    simpa [cast_int_matrix_mul] using
      (map_sub (Int.castRingHom ℚ).mapMatrix (1 : Matrix κ κ ℤ) (t * s)).symm
  refine le_antisymm ?_ (A.local_matrix_image_le ℓ t S)
  rw [e, A.localization_inf_comap, A.localization_inf_comap, local_subspace_map_bot, matrix_map_eq_two_comaps h]
  exact le_inf inf_le_right (inf_le_left.trans inf_le_right)

theorem localMatrixDefect_eq_zero_of_left_inv [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.localMatrixDefectENNReal ℓ t S = 0 := by
  simp [localMatrixDefectENNReal, loc_int_image_of_left_inv ℓ h, RelativeRankSubspaceSystem.rel_same_eq_zero]

/-- Exact composition identity for prime-local matrix defects including the kernel defect term. -/
theorem localMatrixDefect_mul_add_ker_eq (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localMatrixDefectENNReal ℓ (s * t) S + (A.pl ℓ).T.rel (A.localSubspaceOrderHom ℓ (integerMatrixKernelPart s (integerMatrixSubspaceImage t S))) ((A.localSubspaceOrderHom ℓ (integerMatrixKernelPart (s * t) S)).map t) =
      A.localMatrixDefectENNReal ℓ s (integerMatrixSubspaceImage t S) + A.localMatrixDefectENNReal ℓ t S := by
  have hK : (A.localSubspaceOrderHom ℓ (integerMatrixKernelPart (s * t) S)).map t = (A.localSubspaceOrderHom ℓ S).map t ⊓ pullbackTensorValuation s ⊥ := by
    rw [loc_int_kernel_part_eq, ← subspace_pullback_pullback_eq_mul, subspace_inf_pullback_map]
  have htX := A.local_matrix_image_le ℓ t S
  unfold localMatrixDefectENNReal
  rw [int_image_mul_eq_comp, hK, ← subspace_map_map_eq_mul, loc_int_kernel_part_eq,
    (A.pl ℓ).T.rel_add (subspace_map_mono s htX) (A.local_matrix_image_le ℓ s _), RelativeRankSubspaceSystem.rel_eq_rel_map_add_kernel _ s htX, add_assoc]
  congr 2
  exact RelativeRankSubspaceSystem.rel_eq_of_inf_eq _ (by simp [inf_assoc, inf_left_comm, inf_comm])
theorem localMatrixDefect_mul_le_add (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localMatrixDefectENNReal ℓ (s * t) S ≤ A.localMatrixDefectENNReal ℓ s (integerMatrixSubspaceImage t S) + A.localMatrixDefectENNReal ℓ t S :=
  le_self_add.trans_eq (localMatrixDefect_mul_add_ker_eq ℓ s t S)
theorem localMatrixDefect_smul_eq_add {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localMatrixDefectENNReal ℓ (q • t) S = A.localMatrixDefectENNReal ℓ t S + ENNReal.ofReal (padicValInt ℓ q * RankedSubspaceSystem.subspaceRank (integerMatrixSubspaceImage t S)) := by
  classical
  have hX := A.local_image_pure_and_rank_eq ℓ S
  have hK := A.local_image_pure_and_rank_eq ℓ (integerMatrixKernelPart t S)
  rw [loc_int_kernel_part_eq] at hK
  have hC := (A.pl ℓ).T.map_mem_closed t _ hX.1.1
  have e := LocalMatrixDefect.rel_map_shift_add_ker_eq t hX.1 hK.1 (Nat.cast_nonneg (padicValInt ℓ q))
  rw [hK.2, hX.2, rank_eq_matrix_image_add_kernel (castIntMatrix ℚ t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (subspace_rank_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (subspace_rank_nonneg _))] at e
  unfold localMatrixDefectENNReal
  rw [show castIntMatrix ℚ (q • t) = (q : ℚ) • castIntMatrix ℚ t by aesop, matrix_map_unit_smul (Int.cast_ne_zero.2 hq : (q : ℚ) ≠ 0).isUnit,
    show (A.localSubspaceOrderHom ℓ S).map (q • t) = (A.pl ℓ).T.approx_tensor_pow (padicValInt ℓ q) ((A.localSubspaceOrderHom ℓ S).map t) by
      rw [← A.local_scalar_map_eq_valuation_shift ℓ _ hC q hq, subspace_map_map_eq_mul, Matrix.smul_mul, Matrix.one_mul],
    (A.pl ℓ).T.rel_add ((A.pl ℓ).T.shift_le_self_of_nonneg _ (Nat.cast_nonneg _) _ hC) (A.local_matrix_image_le ℓ t S), (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e]
theorem localMatrixDefect_fromBlocks_diag {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ)
    (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    A.localMatrixDefectENNReal ℓ (Matrix.fromBlocks t 0 0 t') (shuktaSubspaceDirectSum S S') = A.localMatrixDefectENNReal ℓ t S + A.localMatrixDefectENNReal ℓ t' S' := by
  simp only [localMatrixDefectENNReal, cast_int_matrix_block_diag,
    matrix_map_direct_sum_fromBlocks, A.localization_preserves_direct_sum, RelativeRankSubspaceSystem.rel_direct_sum_direct_sum]

theorem localMatrixDefect_submatrix_reindex {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : A.localMatrixDefectENNReal ℓ (t.submatrix f.symm e.symm) (reindexShuktaSubspace e S) = A.localMatrixDefectENNReal ℓ t S := by
  classical
  have hP : ∀ {α β : Type} [Fintype α] [Fintype β] (g : α ≃ β), reindexingPermutationMatrix ℤ g.symm * reindexingPermutationMatrix ℤ g = 1 := fun g => by
    ext a b
    simp [reindexingPermutationMatrix, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have key : t.submatrix f.symm e.symm * reindexingPermutationMatrix ℤ e = reindexingPermutationMatrix ℤ f * t := by
    ext k i
    simp [reindexingPermutationMatrix, Matrix.mul_apply]
    simp [← Equiv.eq_symm_apply]
  have hS : reindexShuktaSubspace e S = integerMatrixSubspaceImage (reindexingPermutationMatrix ℤ e) S := by
    simp only [reindexShuktaSubspace, integerMatrixSubspaceImage, reindexingPermutationMatrix_eq_reindexMatrix,
      cast_int_matrix_reindex_matrix]
  unfold localMatrixDefectENNReal
  rw [show map (castIntMatrix ℚ (t.submatrix f.symm e.symm)) (reindexShuktaSubspace e S) = integerMatrixSubspaceImage (reindexingPermutationMatrix ℤ f) (integerMatrixSubspaceImage t S) by
      rw [hS]
      change integerMatrixSubspaceImage _ (integerMatrixSubspaceImage (reindexingPermutationMatrix ℤ e) S) = _
      rw [← int_image_mul_eq_comp, ← int_image_mul_eq_comp, key],
    hS, loc_int_image_of_left_inv ℓ (hP e), loc_int_image_of_left_inv ℓ (hP f), subspace_map_map_eq_mul, key, ← subspace_map_map_eq_mul,
    RelativeRankSubspaceSystem.rel_matrix_map_of_left_inverse _ (hP f)]
theorem localMatrixDefect_act_invariant (g : finiteRenamingGroup RichIndex) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localMatrixDefectENNReal ℓ t ((A.act.hom g).app ι S) = A.localMatrixDefectENNReal ℓ t S := by
  unfold localMatrixDefectENNReal
  have hC := (A.local_image_pure_and_rank_eq ℓ S).1.1
  rw [← (A.act.hom g).app_map_eq, ← A.localization_equivariant, ← A.localization_equivariant, ← (A.localSubspaceAction ℓ).map g t _ hC,
    (A.localSubspaceAction ℓ).rel g _ (A.local_image_pure_and_rank_eq ℓ _).1.1 _ ((A.pl ℓ).T.map_mem_closed t _ hC)]
theorem localJoinDefect_eq_fromCols_defect [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.localJoinDefect ℓ S S' = A.localMatrixDefectReal ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (shuktaSubspaceDirectSum S S') := by
  simp [localJoinDefect, localMatrixDefectReal, cast_int_matrix_from_cols,
    matrix_map_direct_sum_fromCols, subspace_map_one, A.localization_preserves_direct_sum]

theorem localMatrixDefectReal_eq_toReal (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.localMatrixDefectReal ℓ t S = (A.localMatrixDefectENNReal ℓ t S).toReal :=
  rfl
theorem localMatrixDefect_ne_top_of_logSum {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.matrixDefectLogSumENNReal t S ≠ ∞) : A.localMatrixDefectENNReal ℓ t S ≠ ∞ :=
    fun htop => ENNReal.ne_top_of_tsum_ne_top h ℓ <| by
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.log_pos (mod_cast ℓ.2.one_lt))).ne']
theorem eq_of_dual_action_on_basis {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.matrixDefectLogSumENNReal t S ≠ ∞) : A.matrixDefectLogSum t S = (A.matrixDefectLogSumENNReal t S).toReal := by
  rw [matrixDefectLogSumENNReal, ENNReal.tsum_toReal_eq fun ℓ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (localMatrixDefect_ne_top_of_logSum ℓ h)]
  simp only [matrixDefectLogSum, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), localMatrixDefectReal_eq_toReal]

theorem summable_log_mul_localMatrixDefect {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.matrixDefectLogSumENNReal t S ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.localMatrixDefectReal ℓ t S := by
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), localMatrixDefectReal_eq_toReal] using ENNReal.summable_toReal h

/-- Scaling an integer matrix by a nonzero integer adds rank times log |q| to the adelic defect sum. -/
theorem matrixDefectLogSum_smul_eq_add {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.matrixDefectLogSumENNReal (q • t) S = A.matrixDefectLogSumENNReal t S + ENNReal.ofReal (RankedSubspaceSystem.subspaceRank (integerMatrixSubspaceImage t S) * Real.log |(q : ℝ)|) := by
  have hs := (hasSum_log_mul_padicValInt q).mul_left (subspaceRank (integerMatrixSubspaceImage t S))
  unfold matrixDefectLogSumENNReal
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun ℓ => mul_nonneg (subspace_rank_nonneg _) (by positivity)) hs.summable, ← ENNReal.tsum_add]
  refine tsum_congr fun ℓ => ?_
  rw [localMatrixDefect_smul_eq_add ℓ hq, mul_add, ← ENNReal.ofReal_mul (Real.log_natCast_nonneg _)]
  field_simp

variable (P : Nat.Primes)
open ContinuousValuedLattice
private theorem red_map_le_of_map_le {t : Matrix κ ι ℤ} {S : A.M.Sub ι} {S' : A.M.Sub κ}
    (h : S.map (castIntMatrix ℚ t) ≤ S') : (A.red P S).map (castIntMatrix _ t) ≤ A.red P S' :=
  (A.reduction_map_le_and_defect_le P t S).1.trans ((A.red P).monotone h)
private theorem red_finset_inf_selector_le {J : Type} (s : Finset J) (f : J → κ → ι) (S : J → A.M.Sub κ) :
    A.red P (s.inf fun j => (S j).pullbackTensorValuation (reindexMatrix ℚ (f j))) ≤
      s.inf fun j => (A.red P (S j)).pullbackTensorValuation (reindexMatrix _ (f j)) := by
  refine Finset.le_inf fun j hj => matrix_map_le_iff_le_comap.1 ?_
  rw [← cast_int_matrix_reindex_matrix]
  apply red_map_le_of_map_le P
  rw [cast_int_matrix_reindex_matrix]
  exact matrix_map_le_iff_le_comap.2 (Finset.inf_le hj)

theorem red_top_eq_top : A.red P (⊤ : A.M.Sub ι) = ⊤ :=
  eq_of_le_of_rank_ge le_top (by simp [A.reduction_preserves_rank, rank_top_eq_card_mul_system_rank, A.mass, (A.res P).mass])
theorem red_bot_eq_bot : A.red P (⊥ : A.M.Sub ι) = ⊥ :=
  (eq_of_le_of_rank_ge bot_le (by simp [A.reduction_preserves_rank, subspace_rank_bot])).symm
theorem red_box_subspace_eq (U : ι → A.M.Sub Unit) : A.red P (PolynomialFiltrations.coordinateProduct U) = PolynomialFiltrations.coordinateProduct fun j => A.red P (U j) := by
  classical
  refine eq_of_le_of_rank_ge ?_ ?_
  · simp only [PolynomialFiltrations.coordinateProduct, ← Finset.inf_univ_eq_iInf]
    exact red_finset_inf_selector_le P _ (fun j (_ : Unit) => j) U
  · simp [A.reduction_preserves_rank, PolynomialFiltrations.rank_coordinate_product_eq_sum]

theorem red_pi_subspace_eq {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.red P (SubspaceSystem.Sub.indexedSubspaceProduct S : A.M.Sub (ι × J)) = SubspaceSystem.Sub.indexedSubspaceProduct fun j => A.red P (S j) := by
  classical
  refine eq_of_le_of_rank_ge ?_ ?_
  · simp only [product_subspace_eq_inf_selector_comap]
    exact red_finset_inf_selector_le P _ (fun j i => (i, j)) S
  · simp [A.reduction_preserves_rank, subspace_rank_product_eq_sum]

theorem red_inf_comap_le (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    A.red P (S ⊓ S'.pullbackTensorValuation (castIntMatrix ℚ t)) ≤ A.red P S ⊓ (A.red P S').pullbackTensorValuation (castIntMatrix _ t) :=
  le_inf ((A.red P).monotone inf_le_left)
    (matrix_map_le_iff_le_comap.1 (red_map_le_of_map_le P (matrix_map_le_iff_le_comap.2 inf_le_right)))
/-- Bounds the metric error of reducing a matrix image and kernel mod P by twice the local defect. -/
theorem red_image_ker_metric_le_defect (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (X : (A.res P).M.Sub ι) (h : A.localMatrixDefectENNReal P t S ≠ ∞) :
    ContinuousValuedLattice.valuationDistance (A.red P (integerMatrixSubspaceImage t S)) (X.map (castIntMatrix _ t) : (A.res P).M.Sub κ) +
      ContinuousValuedLattice.valuationDistance (A.red P (integerMatrixKernelPart t S)) (X ⊓ SubspaceSystem.Sub.pullbackTensorValuation (castIntMatrix _ t) ⊥) ≤
    ContinuousValuedLattice.valuationDistance (A.red P S) X + 2 * A.localMatrixDefectReal P t S := by
  set c := castIntMatrix (primeFieldAlgClosure P) t
  set T := A.red P S
  set K := A.red P (integerMatrixKernelPart t S)
  obtain ⟨hI, hrel⟩ := A.reduction_map_le_and_defect_le P t S
  have := A.reduction_preserves_rank P (integerMatrixSubspaceImage t S)
  have := A.reduction_preserves_rank P (integerMatrixKernelPart t S)
  have := valuation_distance_triangle (A.red P (integerMatrixSubspaceImage t S)) (T.map c) (X.map c)
  simp only [integerMatrixSubspaceImage, localMatrixDefectReal_eq_toReal] at *
  linarith [ENNReal.toReal_mono h hrel, rel_toReal_eq_rank_sub_of_le hI, rank_eq_matrix_image_add_kernel (castIntMatrix ℚ t) S, rank_eq_matrix_image_add_kernel c T, A.reduction_preserves_rank P S,
    RankedSubspaceSystem.valuation_distance_eq_sub_of_le hI, RankedSubspaceSystem.valuation_distance_eq_sub_of_le (red_bot_eq_bot (A := A) (ι := κ) P ▸ red_inf_comap_le P t S ⊥), valuation_distance_comm K (T ⊓ pullbackTensorValuation c ⊥),
    lattice_dist_map_add_kernel_le c T X, valuation_distance_triangle K (T ⊓ pullbackTensorValuation c ⊥) (X ⊓ pullbackTensorValuation c ⊥)]

end ArithmeticShukta
namespace EliminationEntropyBound
open SubspaceSystem.Sub
/-- Converts a column vector ι → R into an ι × Unit matrix. -/
def colVecMatrix {R ι : Type} (v : ι → R) : Matrix ι Unit R := fun i _ => v i

section
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem vector_image_le_pow {M : SubspaceSystem.{u} R} {U : M.Sub Unit} (v : ι → R) : U.localFiltrationBoxDefect v ≤ U.pow ι := by
  change U.map (colVecMatrix v) ≤ U.pow ι
  simpa only [subspace_pow_unit_eq] using matrix_map_pow_le (colVecMatrix v) U

/-- Split codimension-one exact sequence data (s, r, c, d) with s*r = 1, s*c = 0, and r*s + c*d = 1. -/
structure IsSplitCodimOne {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (s : Matrix κ ι R) (r : Matrix ι κ R) (c : ι → R) (d : Matrix Unit ι R) : Prop where
  proj_mul_section : s * r = 1
  proj_mul_kernel_col : s * colVecMatrix c = 0
  explicit_digit_interval_criteria : r * s + colVecMatrix c * d = 1

namespace IsSplitCodimOne
variable [DecidableEq ι] [DecidableEq κ] {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem isSplitCodimOne_map_ringHom {R' : Type} [CommRing R'] (f : R →+* R') (h : IsSplitCodimOne s r c d) :
    IsSplitCodimOne (s.map f) (r.map f) (fun i => f (c i)) (d.map f) :=
  ⟨by simpa using congrArg (Matrix.map · f) h.1, (by simpa using congrArg (Matrix.map · f) h.2 : s.map f * (colVecMatrix c).map f = 0),
    (by simpa [Matrix.map_add] using congrArg (Matrix.map · f) h.3 : r.map f * s.map f + (colVecMatrix c).map f * d.map f = 1)⟩

section
variable {M : SubspaceSystem.{u} R} (U : M.Sub Unit)

theorem pow_inf_comap_sup_col_defect (h : IsSplitCodimOne s r c d) (B : M.Sub κ) (u : κ → R) :
    U.pow ι ⊓ (B ⊔ U.localFiltrationBoxDefect u).pullbackTensorValuation s = (U.pow ι ⊓ B.pullbackTensorValuation s) ⊔ U.localFiltrationBoxDefect (r.mulVec u) := by
  rw [inf_sup_assoc_of_le _ (vector_image_le_pow _)]
  conv_lhs => rw [← Matrix.one_mulVec u, ← h.proj_mul_section, ← Matrix.mulVec_mulVec, ← subspace_vector_image_map]
  congr 1
  refine le_antisymm (fun x hx => ?_) (sup_le (subspace_pullback_mono s le_sup_left) (subspace_map_le_iff_le_pullback.1 le_sup_right))
  obtain ⟨b, hb, _, ⟨e, he, rfl⟩, hbz⟩ := Submodule.mem_sup.1 (mem_subspace_pullback.1 hx)
  refine Submodule.mem_sup.2 ⟨x - e, ?_, e, he, sub_add_cancel _ _⟩
  rwa [mem_subspace_pullback, map_sub, ← hbz, add_sub_cancel_right]

theorem pullback_map_eq_sup_ker (h : IsSplitCodimOne s r c d) {Z : M.Sub ι} (integerNodeProjectiveConv : Z ≤ U.pow ι) :
    U.pow ι ⊓ (Z.map s).pullbackTensorValuation s = Z ⊔ U.localFiltrationBoxDefect c := by
  rw [SubspaceSystem.Sub.pullback_map_eq_sup_ker, inf_comm, sup_inf_assoc_of_le _ integerNodeProjectiveConv]
  congr 1
  refine le_antisymm (fun x ⟨hx, hU⟩ => ⟨_, subspace_pow_unit_eq U ▸ matrix_map_pow_le d U ⟨_, hU, rfl⟩, ?_⟩)
    (le_inf (fun _ ⟨w, _, e⟩ => e ▸ mem_subspace_bot_iff.2 ?_) (vector_image_le_pow c))
  · change generated_subspace_action M.W (colVecMatrix c) _ = x
    simpa only [generated_subspace_action_add_apply, generated_subspace_action_mul, generated_subspace_action_one_apply,
      mem_subspace_bot_iff.1 hx, map_zero, zero_add] using congrArg (fun t => generated_subspace_action M.W t x) h.3
  · rw [← generated_subspace_action_mul]
    change generated_subspace_action M.W (s * colVecMatrix c) w = 0
    rw [h.2, generated_subspace_action_zero_apply]

end

theorem rel_pow_inf_comap_eq (h : IsSplitCodimOne s r c d) (M : RelativeRankSubspaceSystem.{u} R) (U : M.toSubspaceSystem.Sub Unit) {Y : M.toSubspaceSystem.Sub κ}
    (hY : Y ≤ U.pow κ) (B : M.toSubspaceSystem.Sub κ) :
    M.rel (U.pow ι ⊓ Y.pullbackTensorValuation s) (U.pow ι ⊓ B.pullbackTensorValuation s) = M.rel Y B := by
  rw [← M.rel_eq_rel_inf_right, ← inf_assoc, inf_eq_left.2 inf_le_left, M.rel_eq_rel_inf_right, ← M.rel_map, subspace_inf_pullback_map, matrix_map_pow_of_right_inverse h.1, inf_eq_right.2 hY, RelativeRankTheory.rel_sup_right_eq]

theorem rank_comap_eq_top_add_sub_sup (h : IsSplitCodimOne s r c d) (M : RankedSubspaceSystem.{u} R) (hc : Fintype.card ι = Fintype.card κ + 1)
    (T : M.Sub κ) : RankedSubspaceSystem.subspaceRank (M := M) (T.pullbackTensorValuation s) = RankedSubspaceSystem.subspaceRank T + M.totalValuation := by
  have hsurj : (⊤ : M.Sub ι).map s = ⊤ := by simpa using matrix_map_pow_of_right_inverse h.1 (⊤ : M.Sub Unit)
  have e' := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel (M := M) s (⊤ : M.Sub ι)
  rw [hsurj, top_inf_eq, RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, RankedSubspaceSystem.rank_top_eq_card_mul_system_rank, hc] at e'
  have e := RankedSubspaceSystem.rank_eq_matrix_image_add_kernel (M := M) s (T.pullbackTensorValuation s)
  rw [SubspaceSystem.Sub.map_pullback_eq_range_inf, hsurj, top_inf_eq, inf_eq_right.2 (subspace_pullback_mono s bot_le)] at e
  grind

end IsSplitCodimOne
end


section

theorem sum_negMulLog_le_add_mul_log_card {J : Type} (s : Finset J) (w : J → ℝ) (hw : ∀ i, 0 ≤ w i) {N : ℕ} (hsN : s.card ≤ N) :
    ∑ i ∈ s, Real.negMulLog (w i) ≤ Real.negMulLog (∑ i ∈ s, w i) + (∑ i ∈ s, w i) * Real.log N := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hN : (0 : ℝ) < s.card := by simp_all
  have := Real.concaveOn_negMulLog.le_map_sum (t := s) (w := fun _ => (s.card : ℝ)⁻¹) (fun _ _ => by positivity) (by simp [hN.ne']) fun i _ => hw i
  simp [← Finset.mul_sum, Real.negMulLog_mul] at this
  refine (le_of_mul_le_mul_left (this.trans_eq ?_) (inv_pos.2 hN)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.log_le_log hN (Nat.cast_le.2 hsN)) (Finset.sum_nonneg fun i _ => hw i)))
  simp [Real.negMulLog, Real.log_inv]; ring

/-- Number of nonzero entries in row j of an integer matrix. -/
def rowSupportCard {ρ κ : Type} [Fintype κ] (v : Matrix ρ κ ℤ) (j : ρ) : ℕ := ∑ i, if v j i = 0 then 0 else 1

variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ} {u : ρ → ℝ} {sh : κ → ℝ}
  {w : Matrix ρ (ρ ⊕ κ) ℝ}

theorem matrix_entropy_bound_nonneg {w : Matrix ρ κ ℝ} (h : IsTransportWeight v sh w) : 0 ≤ weightedLogEntropy v w :=
  Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => add_nonneg (mul_nonneg (h.nonneg j i) (by simpa using Real.log_natCast_nonneg (v j i).natAbs))
    (Real.negMulLog_nonneg (h.nonneg j i) ((Finset.single_le_sum (fun k _ => h.nonneg j k) (Finset.mem_univ i)).trans_eq (h.row j)))

variable (h : IsTransportWeight (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) (Sum.elim u sh) w)
include h

theorem weight_left_diag_eq (j i : ρ) : w j (.inl i) = if i = j then u j else 0 := by
  split_ifs with hi
  · subst i
    simpa [Finset.sum_eq_single j fun j' _ hj' => h.supp j' (.inl j) (by simp_all)] using h.col (.inl j)
  · exact h.supp j (.inl i) (by simp [Matrix.one_apply_ne' hi])

theorem sum_weight_right_eq_one_sub (j : ρ) : ∑ i, w j (.inr i) = 1 - u j := by
  simpa [weight_left_diag_eq h, eq_sub_iff_add_eq'] using h.row j

theorem fromCols_one_entropy_decomp : weightedLogEntropy (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w =
    ∑ j, ∑ i, w j (.inr i) * Real.log |(v j i : ℝ)| +
      ∑ j, (Real.negMulLog (u j) + ∑ i, Real.negMulLog (w j (.inr i))) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Fintype.sum_sum_type, weight_left_diag_eq h, Matrix.one_apply, apply_ite, Finset.sum_add_distrib]

theorem row_entropy_le_binEntropy_add_log (c : ℕ) (j : ρ) : Real.negMulLog (u j) + ∑ i, Real.negMulLog (w j (.inr i)) ≤
    Real.binEntropy (u j) + Real.log (c + rowSupportCard v j : ℕ) := by
  set s := Finset.univ.filter fun i => v j i ≠ 0
  have hoff : ∀ i ∉ s, w j (.inr i) = 0 := fun i hi => h.supp j (.inr i) (by aesop)
  have hb := sum_negMulLog_le_add_mul_log_card s (fun i => w j (.inr i)) (fun i => h.nonneg j _) (N := c + rowSupportCard v j) (by simp [s, rowSupportCard, Finset.card_filter])
  rw [Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hoff i hi, sum_weight_right_eq_one_sub h, (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by simp_all)] at hb
  have : 0 ≤ u j := by simpa [weight_left_diag_eq h] using h.nonneg j (.inl j)
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  nlinarith [Real.log_natCast_nonneg (c + rowSupportCard v j)]

theorem sum_weight_log_abs_le_duals {a : ρ → ℝ} {lam : κ → ℝ}
    (hl : ∀ j i, v j i ≠ 0 → Real.log |(v j i : ℝ)| ≤ lam i - a j) :
    ∑ j, ∑ i, w j (.inr i) * Real.log |(v j i : ℝ)| ≤ ∑ i, lam i * sh i - ∑ j, a j * (1 - u j) := by
  have hcol := fun i => by simpa using h.col (.inr i)
  calc _ ≤ ∑ j, ∑ i, w j (.inr i) * (lam i - a j) := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => by
        by_cases e : v j i = 0
        · simp [h.supp j (.inr i) (by simp_all)]
        · exact mul_le_mul_of_nonneg_left (hl j i e) (h.nonneg j _)
    _ = _ := by
        simp [mul_sub, Finset.sum_sub_distrib, ← hcol, ← sum_weight_right_eq_one_sub h, Finset.sum_mul, mul_comm (lam _), mul_comm (a _)]
        rw [Finset.sum_comm]


end

open ArithmeticShukta

section OptionPivotMatrices
variable {ι ι' : Type} (e : Option ι' ≃ ι)

open Classical in
/-- Matrix embedding the non-pivot coordinates ι' into ι via Option ι' ≃ ι. -/
def optionSomeInclusionMatrix : Matrix ι ι' ℤ := fun k j => if k = e (some j) then 1 else 0
/-- Vector placing 1 at the pivot coordinate e none and v j at e (some j). -/
def optionPivotVec (v : ι' → ℤ) : ι → ℤ := fun k => (e.symm k).elim 1 v
open Classical in
/-- Row matrix extracting the pivot coordinate e none. -/
def optionNoneProjMatrix : Matrix Unit ι ℤ := fun _ k => if k = e none then 1 else 0


variable [Fintype ι']
/-- Prepends the pivot vector as column 0 in front of the lifted matrix columns. -/
def prependPivotCol {n : ℕ} (v : ι' → ℤ) (w : Matrix ι' (Fin n) ℤ) : Matrix ι (Fin (n + 1)) ℤ :=
  fun k => Fin.cons (optionPivotVec e v k) fun i => (optionSomeInclusionMatrix e).mulVec (fun j => w j i) k

theorem sum_option_equiv_split [Fintype ι] (f : ι → ℝ) : ∑ k, f k = f (e none) + ∑ j, f (e (some j)) := by
  rw [← e.sum_comp, Fintype.sum_option]

end OptionPivotMatrices

variable {A : ArithmeticShukta} {ι κ : Type} [Fintype ι] [Fintype κ]

def index (ℓ : Nat.Primes) (S' S : A.M.Sub ι) (v : ι → ℤ) : ℝ≥0∞ :=
  (A.pl ℓ).T.rel (A.localSubspaceOrderHom ℓ S') (A.localSubspaceOrderHom ℓ S ⊔ localFiltrationBoxDefect v (A.pl ℓ).T.o)

theorem localization_inf_comap (ℓ : Nat.Primes) (s : Matrix κ ι ℤ) (T : A.M.Sub κ) :
    A.localSubspaceOrderHom ℓ (T.pullbackTensorValuation (castIntMatrix ℚ s)) = (A.pl ℓ).T.o.pow ι ⊓ (A.localSubspaceOrderHom ℓ T).pullbackTensorValuation s := by
  simpa [local_subspace_map_top] using A.localization_inf_comap ℓ s ⊤ T

/-- Witness pairing a subspace span chain with its adelic index defect X and dual score y. -/
structure EliminationChainWitness (S : A.M.Sub ι) (a : ι → ℝ) (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) {n : ℕ} (v : Matrix ι (Fin n) ℤ)
    (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ) : Prop where
  first : T 0 = S
  next : ∀ i : Fin n, T (i + 1) = T i ⊔ SubspaceSystem.Sub.localFiltrationBoxDefect (fun j => (v j i : ℚ)) ⊤
  last : T n = ⊤
  correctedDistSq : ∀ j i, v j i ≠ 0 → Real.log |(v j i : ℝ)| ≤ lam i - a j
  ind : X = ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) *
    ∑ i : Fin n, index ℓ (T (i + 1)) (T i) fun j => v j i
  score : y = ∑ j, a j - ∑ i : Fin n, lam i * (RankedSubspaceSystem.subspaceRank (T (i + 1)) - RankedSubspaceSystem.subspaceRank (T i)) -
    ∑ j, Real.log (c j + rowSupportCard v j : ℕ)

theorem EliminationChainWitness.elimChainWitness_empty [IsEmpty ι] (S : A.M.Sub ι) (a : ι → ℝ) (c : ι → ℕ) :
    EliminationChainWitness S a c 0 0 (n := 0) 0 (fun _ => S) 0 :=
  ⟨rfl, fun i => i.elim0, subspace_eq_of_isEmpty_index _ _, fun _ i => i.elim0, by simp, by simp⟩

/-- Inductive step lifting an elimination chain witness across a split codimension-one projection. -/
theorem EliminationChainWitness.elimChainWitness_step [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) {u : κ → ℤ} {s : Matrix κ ι ℤ}
    (hs : IsSplitCodimOne s (optionSomeInclusionMatrix e) (optionPivotVec e u) (optionNoneProjMatrix e)) {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ}
    {X : ℝ≥0∞} {y : ℝ} (hu : ∀ j, u j ≠ 0 → Real.log |(u j : ℝ)| ≤ a (e none) - a (e (some j)))
    {n : ℕ} {v : Matrix κ (Fin n) ℤ} {T : ℕ → A.M.Sub κ} {lam : Fin n → ℝ}
    (h : EliminationChainWitness (integerMatrixSubspaceImage s S) (fun j => a (e (some j))) (fun j => c (e (some j)) + if u j = 0 then 0 else 1)
      X y v T lam) :
    EliminationChainWitness S a c (A.matrixDefectLogSumENNReal s S + X) (y + a (e none) * (RankedSubspaceSystem.subspaceRank S - RankedSubspaceSystem.subspaceRank (integerMatrixSubspaceImage s S)) - Real.log (1 + c (e none)))
      (prependPivotCol e u v) (fun i => i.rec S fun i _ => (T i).pullbackTensorValuation (castIntMatrix ℚ s)) (Fin.cons (a (e none)) lam) := by
  have hq : IsSplitCodimOne (castIntMatrix ℚ s) (castIntMatrix ℚ (optionSomeInclusionMatrix e))
      (fun j => (optionPivotVec e u j : ℚ)) (castIntMatrix ℚ (optionNoneProjMatrix e)) :=
    hs.isSplitCodimOne_map_ringHom (Int.castRingHom ℚ)
  have hp (k : ι) : prependPivotCol e u v k 0 = optionPivotVec e u k := rfl
  have hcols (i : Fin n) (k : Option κ) :
      prependPivotCol e u v (e k) i.succ = k.elim 0 (fun j => v j i) := by
    cases k <;> simp [prependPivotCol, optionSomeInclusionMatrix, Matrix.mulVec, dotProduct, ite_mul]
  refine ⟨rfl, fun i => ?_, ?_, fun j i hji => ?_, ?_, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i <;> simp only [Fin.val_zero, Fin.val_succ, prependPivotCol, Fin.cons_zero, Fin.cons_succ]
    · rw [h.first]
      simpa using hq.pullback_map_eq_sup_ker (M := A.M.toSubspaceSystem) ⊤ (Z := S) (by simp)
    · rw [h.next i]
      convert hq.pow_inf_comap_sup_col_defect (M := A.M.toSubspaceSystem) ⊤ (T i) (fun j => (v j i : ℚ)) using 3 <;>
        simp [funext_iff, Matrix.mulVec, dotProduct]
  · simp [h.last]
  · obtain ⟨o, rfl⟩ := e.surjective j
    have := h.correctedDistSq
    cases i using Fin.cases <;> cases o <;> simp_all [hp, optionPivotVec, hcols]
  · rw [h.ind, matrixDefectLogSumENNReal, ← ENNReal.tsum_add]
    refine tsum_congr fun ℓ => ?_
    rw [← mul_add, Fin.sum_univ_succ]
    congr 2
    · change _ = index ℓ ((T 0).pullbackTensorValuation (castIntMatrix ℚ s)) S (optionPivotVec e u)
      rw [h.first, index, localization_inf_comap,
        ← hs.pullback_map_eq_sup_ker _ (A.local_image_pure_and_rank_eq ℓ S).1.2.1]
      exact (hs.rel_pow_inf_comap_eq _ _ (A.local_image_pure_and_rank_eq ℓ _).1.2.1 _).symm
    · refine Finset.sum_congr rfl fun i _ => ?_
      change _ = index ℓ ((T (i + 1)).pullbackTensorValuation (castIntMatrix ℚ s))
        ((T i).pullbackTensorValuation (castIntMatrix ℚ s)) ((optionSomeInclusionMatrix e).mulVec fun j => v j i)
      rw [index, index, localization_inf_comap, localization_inf_comap, ← hs.pow_inf_comap_sup_col_defect]
      exact (hs.rel_pow_inf_comap_eq _ _ (A.local_image_pure_and_rank_eq ℓ _).1.2.1 _).symm
  · have hc : Fintype.card ι = Fintype.card κ + 1 := Fintype.card_congr e.symm |>.trans Fintype.card_option
    simp only [sum_option_equiv_split e, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ,
      hq.rank_comap_eq_top_add_sub_sup A.M hc, A.mass, Nat.rec_zero]
    rw [h.first, h.score]
    simp [rowSupportCard, Fin.sum_univ_succ, hp, hcols, add_assoc, add_comm, add_left_comm, optionPivotVec] <;> ring

/-- The adelic elimination defect plus score is finite and bounded by the weighted rank-entropy sum. -/
theorem EliminationChainWitness.elim_defect_add_score_le_entropy {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.generatingFiltrationSteps) {a : ι → ℝ} {c : ι → ℕ} {X : ℝ≥0∞}
    {y : ℝ} {n : ℕ} {v : Matrix ι (Fin n) ℤ} {T : ℕ → A.M.Sub ι} {lam : Fin n → ℝ}
    (h : EliminationChainWitness (PolynomialFiltrations.coordinateProduct U) a c X y v T lam) :
    X ≠ ∞ ∧ X.toReal + y ≤ ∑ j, (a j * RankedSubspaceSystem.subspaceRank (U j) + Real.binEntropy (RankedSubspaceSystem.subspaceRank (U j))) := by
  classical
  obtain ⟨w, hw, hX⟩ := A.exists_weighted_local_defect_bound n U v T hU h.first h.next h.last
  have hX := h.ind.trans_le hX
  have h1 := sum_weight_log_abs_le_duals hw h.correctedDistSq
  have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => row_entropy_le_binEntropy_add_log hw (c j) j
  have h3 := ENNReal.toReal_le_of_le_ofReal (matrix_entropy_bound_nonneg hw) hX
  rw [fromCols_one_entropy_decomp hw] at h3
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX, ?_⟩
  rw [h.score]
  simp [Finset.sum_add_distrib, mul_sub, mul_one] at *
  linarith

end EliminationEntropyBound
end Shukta
end
end
section
@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
namespace ArithmeticShukta
namespace SubspaceAlgebra
variable {A : ArithmeticShukta} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

omit [Fintype ι] in
theorem subspace_ext_mem {S T : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ T.1) : S = T := SubspaceSystem.Sub.ext h

omit [Fintype κ] in
theorem action_reindexingPermutationMatrix (e : ι ≃ κ) x : generated_subspace_action A.M.W (reindexingPermutationMatrix ℚ e) x = x ∘ e.symm := by
  classical
  funext k; simp [generated_subspace_action_apply, reindexingPermutationMatrix, ← Equiv.eq_symm_apply]

theorem action_leftBlockProjectionMatrix x : generated_subspace_action A.M.W (castIntMatrix ℚ (leftBlockProjectionMatrix ι κ)) x = x ∘ Sum.inl := by
  funext i; simp [generated_subspace_action_apply, castIntMatrix, leftBlockProjectionMatrix]

omit [Fintype ι] in
theorem action_rightBlockInclusionMatrix x : generated_subspace_action A.M.W (castIntMatrix ℚ (rightBlockInclusionMatrix ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  funext j; rcases j with i | k <;> simp [generated_subspace_action_apply, castIntMatrix, rightBlockInclusionMatrix]

theorem mem_subspace_bot_iff {x} : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot _

theorem mem_shuktaSubspaceDirectSum_iff {S} {T} {x : ι ⊕ κ → A.M.W} :
    x ∈ (shuktaSubspaceDirectSum S T).1 ↔ x ∘ Sum.inl ∈ S.1 ∧ x ∘ Sum.inr ∈ T.1 := Iff.rfl

theorem mem_reindexShuktaSubspace_iff {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (reindexShuktaSubspace e S).1 ↔ x ∘ e ∈ S.1 := by
  rw [SubspaceSystem.Sub.mem_subspace_map]
  refine ⟨?_, fun h ↦ ⟨x ∘ e, h, by rw [action_reindexingPermutationMatrix]; funext k; simp⟩⟩
  rintro ⟨y, hy, rfl⟩
  simpa [action_reindexingPermutationMatrix, Function.comp_def] using hy

theorem mem_flat_iff {S} {x : κ → A.M.W} : x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  rw [SubspaceSystem.Sub.mem_subspace_pullback, action_rightBlockInclusionMatrix]

theorem mem_leftProjectionSubspace_iff {S : A.M.Sub (ι ⊕ κ)} {x} : x ∈ (leftProjectionSubspace S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  rw [SubspaceSystem.Sub.mem_subspace_map]
  refine ⟨fun ⟨y, hy, h⟩ ↦ ⟨y ∘ Sum.inr, ?_⟩, fun ⟨z, hz⟩ ↦ ⟨_, hz, by rw [action_leftBlockProjectionMatrix (A := A)]; exact Sum.elim_comp_inl x z⟩⟩
  rw [← h, action_leftBlockProjectionMatrix (A := A) y, Sum.elim_comp_inl_inr]; exact hy

theorem mem_iInf_subspace_iff {B : κ → A.M.Sub ι} {x} : x ∈ (⨅ j, B j).1 ↔ ∀ j, x ∈ (B j).1 := by
  let C : A.M.Sub ι := ⟨⨅ j, (B j).1, A.M.toSubspaceSystem.iInf_mem_subspace_system fun j ↦ (B j).2⟩
  have hC : IsGLB (Set.range B) C := ⟨by rintro _ ⟨j, rfl⟩; exact (iInf_le (fun j ↦ (B j).1) j : (⨅ j, (B j).1) ≤ (B j).1),
    fun D hD ↦ (le_iInf fun j ↦ hD ⟨j, rfl⟩ : D.1 ≤ ⨅ j, (B j).1)⟩
  rw [isGLB_iInf.unique hC]; exact Submodule.mem_iInf _

theorem mem_coordinate_product_iff {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (PolynomialFiltrations.coordinateProduct U).1 ↔ ∀ j, (fun _ : Unit ↦ x j) ∈ (U j).1 := by
  classical
  rw [PolynomialFiltrations.coordinateProduct, mem_iInf_subspace_iff]; refine forall_congr' fun j ↦ ?_
  change generated_subspace_action A.M.W _ x ∈ (U j).1 ↔ _
  congr! 1; funext u; simp [generated_subspace_action]

theorem mem_repeatShuktaSubspace_iff {n} {S} {x : ι × Fin n → A.M.W} :
    x ∈ (repeatShuktaSubspace n S).1 ↔ ∀ j, (fun i ↦ x (i, j)) ∈ S.1 := SubspaceSystem.Sub.mem_indexed_subspace_product

variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ}

theorem reindexShuktaSubspace_refl : reindexShuktaSubspace (Equiv.refl ι) S = S := subspace_ext_mem fun x ↦ by rw [mem_reindexShuktaSubspace_iff]; rfl

theorem reindexShuktaSubspace_trans e (f : κ ≃ μ) : reindexShuktaSubspace (e.trans f) S = reindexShuktaSubspace f (reindexShuktaSubspace e S) := subspace_ext_mem fun x ↦ by rw [mem_reindexShuktaSubspace_iff, mem_reindexShuktaSubspace_iff, mem_reindexShuktaSubspace_iff]; rfl

theorem reindexShuktaSubspace_symm_eq {e : ι ≃ κ} (h : reindexShuktaSubspace e S = T) : reindexShuktaSubspace e.symm T = S := by
  subst h
  exact subspace_ext_mem fun x ↦ by
    rw [mem_reindexShuktaSubspace_iff, mem_reindexShuktaSubspace_iff, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

theorem reindex_direct_sum_sumCongr {ι' κ'} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') :
    reindexShuktaSubspace (e.sumCongr f) (shuktaSubspaceDirectSum S T) = shuktaSubspaceDirectSum (reindexShuktaSubspace e S) (reindexShuktaSubspace f T) := subspace_ext_mem fun x ↦ by
  rw [mem_reindexShuktaSubspace_iff, mem_shuktaSubspaceDirectSum_iff, mem_shuktaSubspaceDirectSum_iff, mem_reindexShuktaSubspace_iff, mem_reindexShuktaSubspace_iff]
  rfl

theorem reindex_direct_sum_comm : reindexShuktaSubspace (Equiv.sumComm ι κ) (shuktaSubspaceDirectSum S T) = shuktaSubspaceDirectSum T S := subspace_ext_mem fun x ↦ by
  rw [mem_reindexShuktaSubspace_iff, mem_shuktaSubspaceDirectSum_iff, mem_shuktaSubspaceDirectSum_iff]
  exact and_comm

theorem reindex_direct_sum_assoc : reindexShuktaSubspace (Equiv.sumAssoc ι κ μ) (shuktaSubspaceDirectSum (shuktaSubspaceDirectSum S T) V) = shuktaSubspaceDirectSum S (shuktaSubspaceDirectSum T V) := subspace_ext_mem fun x ↦ by
  rw [mem_reindexShuktaSubspace_iff, mem_shuktaSubspaceDirectSum_iff, mem_shuktaSubspaceDirectSum_iff, mem_shuktaSubspaceDirectSum_iff, mem_shuktaSubspaceDirectSum_iff, and_assoc]
  rfl

/-- Involution swapping the first two summands of ι ⊕ (κ ⊕ μ). -/
def sumSwapLeftEquiv (ι κ μ : Type) : ι ⊕ (κ ⊕ μ) ≃ κ ⊕ (ι ⊕ μ) where
  toFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  invFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

theorem reindex_direct_sum_swap_left : reindexShuktaSubspace (sumSwapLeftEquiv ι κ μ) (shuktaSubspaceDirectSum S (shuktaSubspaceDirectSum T V)) = shuktaSubspaceDirectSum T (shuktaSubspaceDirectSum S V) := subspace_ext_mem fun x ↦ by
  rw [mem_reindexShuktaSubspace_iff, mem_shuktaSubspaceDirectSum_iff, mem_shuktaSubspaceDirectSum_iff, mem_shuktaSubspaceDirectSum_iff, mem_shuktaSubspaceDirectSum_iff]
  exact and_left_comm

theorem reindex_direct_sum_empty [IsEmpty κ] : reindexShuktaSubspace (Equiv.sumEmpty ι κ) (shuktaSubspaceDirectSum S T) = S := subspace_ext_mem fun x ↦ by
  rw [mem_reindexShuktaSubspace_iff, mem_shuktaSubspaceDirectSum_iff]
  have h0 : (x ∘ ⇑(Equiv.sumEmpty ι κ)) ∘ Sum.inr = 0 := funext fun k ↦ isEmptyElim k
  rw [h0]
  exact and_iff_left T.1.zero_mem

omit [Fintype ι] in
theorem subspace_eq_of_isEmpty_index [IsEmpty ι] (S S' : A.M.Sub ι) : S = S' := subspace_ext_mem fun x ↦ by
  rw [Subsingleton.elim x 0]
  exact iff_of_true S.1.zero_mem S'.1.zero_mem

open PolynomialFiltrations in
theorem box_subspace_sum_elim (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    coordinateProduct (Sum.elim U U') = shuktaSubspaceDirectSum (coordinateProduct U) (coordinateProduct U') := subspace_ext_mem fun x ↦ by
  rw [mem_coordinate_product_iff, mem_shuktaSubspaceDirectSum_iff, mem_coordinate_product_iff, mem_coordinate_product_iff, Sum.forall]
  rfl

theorem reindex_box_subspace_eq (e : ι ≃ κ) (U : ι → A.M.Sub Unit) : reindexShuktaSubspace e (PolynomialFiltrations.coordinateProduct U) = PolynomialFiltrations.coordinateProduct (U ∘ e.symm) := subspace_ext_mem fun x ↦ by
  rw [mem_reindexShuktaSubspace_iff, mem_coordinate_product_iff, mem_coordinate_product_iff]
  exact ⟨fun h k ↦ by simpa using h (e.symm k), fun h i ↦ by simpa using h (e i)⟩

theorem coordinate_product_unit_const (U : A.M.Sub Unit) : PolynomialFiltrations.coordinateProduct (fun _ : Unit ↦ U) = U := subspace_ext_mem fun x ↦ by
  rw [mem_coordinate_product_iff]
  exact ⟨fun h ↦ h (), fun h _ ↦ h⟩

theorem coordinate_product_bot : PolynomialFiltrations.coordinateProduct (fun _ : ι ↦ (⊥ : A.M.Sub Unit)) = ⊥ := subspace_ext_mem fun x ↦ by
  rw [mem_coordinate_product_iff, mem_subspace_bot_iff]
  exact ⟨fun h ↦ funext fun i ↦ congrFun (mem_subspace_bot_iff.1 (h i)) (), by rintro rfl j; exact mem_subspace_bot_iff.2 rfl⟩

/-- Equivalence identifying ι ⊕ (ι × Fin n) with ι × Fin (n + 1). -/
def sumProdFinSuccEquiv (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i ↦ (i, 0)) fun p ↦ (p.1, p.2.succ)
  invFun p := Fin.cases (Sum.inl p.1) (fun j ↦ Sum.inr (p.1, j)) p.2
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by
    rintro ⟨i, j⟩
    cases j using Fin.cases <;> rfl

theorem reindex_direct_sum_repeat_succ (n : ℕ) : reindexShuktaSubspace (sumProdFinSuccEquiv ι n) (shuktaSubspaceDirectSum S (repeatShuktaSubspace n S)) = repeatShuktaSubspace (n + 1) S := subspace_ext_mem fun x ↦ by
  rw [mem_reindexShuktaSubspace_iff, mem_shuktaSubspaceDirectSum_iff, mem_repeatShuktaSubspace_iff, mem_repeatShuktaSubspace_iff, Fin.forall_fin_succ]
  rfl

variable {Q : A.M.Sub (ι ⊕ κ)} {T' : A.M.Sub ν}

open Equiv in
theorem flat_reindex_sumSumSumComm : flat (reindexShuktaSubspace (sumSumSumComm ι κ μ ν) (shuktaSubspaceDirectSum Q (shuktaSubspaceDirectSum V T'))) = shuktaSubspaceDirectSum (flat Q) T' := subspace_ext_mem fun x ↦ by
  rw [mem_flat_iff, mem_reindexShuktaSubspace_iff, mem_shuktaSubspaceDirectSum_iff, mem_shuktaSubspaceDirectSum_iff, mem_shuktaSubspaceDirectSum_iff, mem_flat_iff]
  have h1 : (Sum.elim (0 : ι ⊕ μ → A.M.W) x ∘ ⇑(sumSumSumComm ι κ μ ν)) ∘ Sum.inl =
      Sum.elim (0 : ι → A.M.W) (x ∘ Sum.inl) := by funext j; rcases j with i | k <;> rfl
  have h2 : ((Sum.elim (0 : ι ⊕ μ → A.M.W) x ∘ ⇑(sumSumSumComm ι κ μ ν)) ∘ Sum.inr) ∘ Sum.inl = 0 :=
    funext fun _ ↦ rfl
  have h3 : ((Sum.elim (0 : ι ⊕ μ → A.M.W) x ∘ ⇑(sumSumSumComm ι κ μ ν)) ∘ Sum.inr) ∘ Sum.inr =
      x ∘ Sum.inr := funext fun _ ↦ rfl
  rw [h1, h2, h3]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, V.1.zero_mem, h.2⟩⟩

theorem leftProj_reindex_sumSumSumComm : leftProjectionSubspace (reindexShuktaSubspace (Equiv.sumSumSumComm ι κ μ ν) (shuktaSubspaceDirectSum Q (shuktaSubspaceDirectSum V T'))) = shuktaSubspaceDirectSum (leftProjectionSubspace Q) V := subspace_ext_mem fun x ↦ by
  rw [mem_leftProjectionSubspace_iff, mem_shuktaSubspaceDirectSum_iff, mem_leftProjectionSubspace_iff]
  constructor
  · rintro ⟨z, hz⟩
    rw [mem_reindexShuktaSubspace_iff, mem_shuktaSubspaceDirectSum_iff, mem_shuktaSubspaceDirectSum_iff] at hz
    refine ⟨⟨z ∘ Sum.inl, ?_⟩, ?_⟩
    · convert hz.1 using 1
      funext j; rcases j with i | k <;> rfl
    · convert hz.2.1 using 1
      funext m; rfl
  · rintro ⟨⟨w, hw⟩, statusFlagWeight⟩
    refine ⟨Sum.elim w 0, ?_⟩
    rw [mem_reindexShuktaSubspace_iff, mem_shuktaSubspaceDirectSum_iff, mem_shuktaSubspaceDirectSum_iff]
    refine ⟨?_, ?_, ?_⟩
    · convert hw using 1
      funext j; rcases j with i | k <;> rfl
    · exact statusFlagWeight
    · convert T'.1.zero_mem using 1
      funext n; rfl

open Matrix in
omit [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] in
theorem leftBlockProj_sum_eq_submatrix_blocks : leftBlockProjectionMatrix (ι ⊕ μ) (κ ⊕ ν) = (fromBlocks (leftBlockProjectionMatrix ι κ) 0 0 (leftBlockProjectionMatrix μ ν)).submatrix
    (Equiv.refl _).symm (Equiv.sumSumSumComm ι κ μ ν).symm := by
  ext r c
  rcases r with i | m <;> rcases c with (i' | m') | (k' | n') <;>
    simp [leftBlockProjectionMatrix, fromBlocks, submatrix, Equiv.sumSumSumComm] <;> split_ifs <;> simp_all

open Matrix in
theorem leftBlockProj_mul_fromRows_one [DecidableEq ι] (t : Matrix κ ι ℤ) :
    leftBlockProjectionMatrix κ ι * fromRows t (1 : Matrix ι ι ℤ) = t := by
  ext k i
  simp [mul_apply, leftBlockProjectionMatrix, fromRows_apply_inl]

end SubspaceAlgebra
end ArithmeticShukta
end Shukta
end
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace ArithmeticShukta
variable (A : ArithmeticShukta)

open Classical in
/-- Codimension-one integer matrix eliminating the pivot coordinate e none using row weights -v. -/
def pivotEliminationMatrix {ι ι' : Type} (e : Option ι' ≃ ι) (v : ι' → ℤ) : Matrix ι' ι ℤ :=
  fun j k ↦ (e.symm k).elim (-v j) fun j' ↦ if j = j' then 1 else 0

open Classical Real RankedSubspaceSystem in
/-- Inductive derivation tracking adelic matrix defects and dual scores under pivot eliminations. -/
inductive EliminationDerivation : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → (ι → ℝ) → (ι → ℕ) → ℝ≥0∞ → ℝ → Prop
  | nil (ι : Type) [Fintype ι] [IsEmpty ι] (S a c) : EliminationDerivation ι S a c 0 0
  | step {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : Option ι' ≃ ι) (v : ι' → ℤ) (S : A.M.Sub ι)
      (a : ι → ℝ)
      (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) :
      (∀ j, v j ≠ 0 → log |(v j : ℝ)| ≤ a (e none) - a (e (some j))) →
      EliminationDerivation ι' (integerMatrixSubspaceImage (pivotEliminationMatrix e v) S) (fun j ↦ a (e (some j)))
        (fun j ↦ c (e (some j)) + if v j = 0 then 0 else 1) X y →
      EliminationDerivation ι S a c (A.matrixDefectLogSumENNReal (pivotEliminationMatrix e v) S + X)
        (y + a (e none) * (subspaceRank S - subspaceRank (integerMatrixSubspaceImage (pivotEliminationMatrix e v) S)) - log (1 + c (e none)))

/-- Sum over coordinates of a_j * rank(U_j) plus the binary entropy of rank(U_j). -/
def weightedRankEntropySum {μ : Type} [Fintype μ] (U : μ → A.M.Sub Unit) (a : μ → ℝ) :=
  ∑ j, (a j * RankedSubspaceSystem.subspaceRank (U j) + Real.binEntropy (RankedSubspaceSystem.subspaceRank (U j)))

variable {A} {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ}
  {X : ℝ≥0∞} {y : ℝ}

open EliminationEntropyBound Matrix in
private theorem pivotEliminationMatrix_isSplitCodimOne [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) (v : κ → ℤ) :
    IsSplitCodimOne (pivotEliminationMatrix e v) (optionSomeInclusionMatrix e) (optionPivotVec e v) (optionNoneProjMatrix e) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i k
  · simp [mul_apply, pivotEliminationMatrix, optionSomeInclusionMatrix, one_apply, ← e.sum_comp]
  · simp [mul_apply, pivotEliminationMatrix, colVecMatrix, optionPivotVec, ← e.sum_comp, Fintype.sum_option]
  · obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨k, rfl⟩ := e.surjective k
    cases i <;> cases k <;>
      simp [mul_apply, pivotEliminationMatrix, optionSomeInclusionMatrix, colVecMatrix, optionPivotVec, optionNoneProjMatrix,
        one_apply]

open EliminationEntropyBound in
private theorem EliminationDerivation.unfold (h : A.EliminationDerivation ι S a c X y) :
    ∃ (n : ℕ) (v : Matrix ι (Fin n) ℤ) (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ),
      EliminationChainWitness S a c X y v T lam := by
  classical
  induction h with
  | nil ι S a c => exact ⟨0, 0, fun _ ↦ S, 0, EliminationChainWitness.elimChainWitness_empty S a c⟩
  | step e v S a c X y statusFlagWeight _ ih =>
    obtain ⟨n, w, T, lam, hT⟩ := ih
    exact ⟨_, _, _, _, EliminationChainWitness.elimChainWitness_step e (pivotEliminationMatrix_isSplitCodimOne e v) statusFlagWeight hT⟩

theorem EliminationDerivation.elim_defect_add_score_le_entropy {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.generatingFiltrationSteps)
    (h : A.EliminationDerivation ι (PolynomialFiltrations.coordinateProduct U) a c X y) :
    X ≠ ∞ ∧ X.toReal + y ≤ A.weightedRankEntropySum U a := by
  obtain ⟨n, v, T, lam, hT⟩ := h.unfold
  exact hT.elim_defect_add_score_le_entropy hU

omit [Fintype ι] in
private theorem mul_reindexingPermutationMatrix_eq {R μ : Type} [CommRing R] (t : Matrix μ κ R) (e : ι ≃ κ) :
    t * reindexingPermutationMatrix R e = t.submatrix id e := by
  classical
  ext i j
  simp [Matrix.mul_apply, reindexingPermutationMatrix]

open RankedSubspaceSystem in
private theorem rank_reindexShuktaSubspace (e : ι ≃ κ) (S : A.M.Sub ι) : subspaceRank (reindexShuktaSubspace e S) = subspaceRank S := by
  refine le_antisymm (subspace_rank_matrix_map_le _ _) ?_
  simpa only [SubspaceAlgebra.reindexShuktaSubspace_symm_eq rfl] using subspace_rank_matrix_map_le (reindexingPermutationMatrix ℚ e.symm) (reindexShuktaSubspace e S)

theorem EliminationDerivation.reindexShuktaSubspace (h : A.EliminationDerivation ι S a c X y) (e : ι ≃ κ) :
    A.EliminationDerivation κ (reindexShuktaSubspace e S) (fun k ↦ a (e.symm k)) (fun k ↦ c (e.symm k)) X y := by
  cases h with
  | nil => haveI := e.symm.isEmpty; exact EliminationDerivation.nil κ _ _ _
  | step p v S a c X y statusFlagWeight hX =>
    have h₁ : integerMatrixSubspaceImage (pivotEliminationMatrix (p.trans e) v) (reindexShuktaSubspace e S) = integerMatrixSubspaceImage (pivotEliminationMatrix p v) S := by
      simp only [integerMatrixSubspaceImage, reindexShuktaSubspace, SubspaceSystem.Sub.subspace_map_map_eq_mul]
      congr 1
      rw [mul_reindexingPermutationMatrix_eq]
      ext j k
      simp [castIntMatrix, pivotEliminationMatrix]
    have h₂ : A.matrixDefectLogSumENNReal (pivotEliminationMatrix (p.trans e) v) (reindexShuktaSubspace e S) = A.matrixDefectLogSumENNReal (pivotEliminationMatrix p v) S := by
      simp only [matrixDefectLogSumENNReal]
      congr 1
      funext ℓ
      rw [← A.localMatrixDefect_submatrix_reindex ℓ e (Equiv.refl _) (pivotEliminationMatrix p v) S]
      rfl
    have := EliminationDerivation.step (p.trans e) v (reindexShuktaSubspace e S) (fun k ↦ a (e.symm k)) (fun k ↦ c (e.symm k)) X y
      (by simpa using statusFlagWeight) (by rw [h₁]; simpa using hX)
    rw [h₁, h₂, rank_reindexShuktaSubspace] at this
    simpa using this

theorem EliminationDerivation.shift (h : A.EliminationDerivation ι S a c X y) (α : ℝ) :
    A.EliminationDerivation ι S (fun j ↦ a j + α) c X (y + α * RankedSubspaceSystem.subspaceRank S) := by
  induction h with
  | nil ι S a c =>
    rw [SubspaceAlgebra.subspace_eq_of_isEmpty_index S ⊥, RankedSubspaceSystem.subspace_rank_bot, mul_zero, add_zero]
    exact EliminationDerivation.nil ι _ _ _
  | step e v S a c X y statusFlagWeight _ ih =>
    convert EliminationDerivation.step e v S (fun j ↦ a j + α) c X _ (fun j hj ↦ by linarith [statusFlagWeight j hj]) ih
      using 1
    ring

open Real in
private theorem log_one_add_sum_le_add_log m n :
    log (1 + (m + n : ℕ)) ≤ log (1 + m) + log (1 + n) := by
  rw [← log_mul (by positivity) (by positivity)]
  exact log_le_log (by positivity)
    (by push_cast; nlinarith [m.cast_nonneg (α := ℝ), n.cast_nonneg (α := ℝ)])

theorem EliminationDerivation.proj_plane_norm_sq_ineq (h : A.EliminationDerivation ι S a c X y) (c' : ι → ℕ) :
    ∃ y', y - ∑ j, Real.log (1 + c' j) ≤ y' ∧ A.EliminationDerivation ι S a (fun j ↦ c j + c' j) X y' := by
  induction h with
  | nil ι S a c => exact ⟨0, by simp, EliminationDerivation.nil ι _ _ _⟩
  | step e v S a c X y statusFlagWeight _ ih =>
    obtain ⟨y', hy', hC⟩ := ih fun j ↦ c' (e (some j))
    refine ⟨_, ?_, EliminationDerivation.step e v S a (fun j ↦ c j + c' j) X y' statusFlagWeight ?_⟩
    · have := log_one_add_sum_le_add_log (c (e none)) (c' (e none))
      rw [EliminationEntropyBound.sum_option_equiv_split e]
      linarith
    · convert hC using 2
      dsimp only
      ring

end ArithmeticShukta
end Shukta
end
end
@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open RankedSubspaceSystem EliminationEntropyBound

namespace MatrixDefectCalculus
variable {A : ArithmeticShukta} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
open ArithmeticShukta
open SubspaceSystem.Sub (subspace_map_map_eq_mul subspace_pullback_pullback_eq_mul
  mem_subspace_map mem_subspace_inf_iff mem_subspace_pullback)
open SubspaceAlgebra (mem_shuktaSubspaceDirectSum_iff mem_subspace_bot_iff action_rightBlockInclusionMatrix)

omit [Fintype ι] [Fintype μ] in
theorem cast_int_matrix_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    castIntMatrix ℚ (s * t) = castIntMatrix ℚ s * castIntMatrix ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

theorem int_image_comp_eq_mul (s : Matrix μ κ ℤ) t (S : A.M.Sub ι) : integerMatrixSubspaceImage s (integerMatrixSubspaceImage t S) = integerMatrixSubspaceImage (s * t) S := by
  simp [integerMatrixSubspaceImage, subspace_map_map_eq_mul, cast_int_matrix_mul]

open LinearMap Matrix in
theorem rank_int_image_of_mulVec_injective {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    subspaceRank (integerMatrixSubspaceImage g S) = subspaceRank S := by
  classical
  have hInt : LinearIndependent ℤ (castIntMatrix ℚ g).col :=
    (mulVec_injective_iff.1 hg).map' ((Int.castAddHom ℚ).toIntLinearMap.compLeft κ)
      (ker_eq_bot.2 fun _ _ h ↦ funext fun k ↦ Int.cast_injective (α := ℚ) (congrFun h k))
  have hRat := mulVec_injective_iff.2 ((LinearIndependent.iff_fractionRing ℤ ℚ).1 hInt)
  obtain ⟨f, hf⟩ := exists_leftInverse_of_injective (toLin' (castIntMatrix ℚ g))
    (ker_eq_bot.2 hRat)
  have hLeft : toMatrix' f * castIntMatrix ℚ g = 1 := by
    simpa [toMatrix'_comp] using congrArg toMatrix' hf
  simpa [SubspaceSystem.Sub.matrix_comap_bot_of_left_inverse hLeft, subspace_rank_bot] using
    (rank_eq_matrix_image_add_kernel (castIntMatrix ℚ g) S).symm

theorem matrixDefectLogSum_eq_zero_of_left_inv [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) S :
    A.matrixDefectLogSumENNReal t S = 0 := by simp [matrixDefectLogSumENNReal, localMatrixDefect_eq_zero_of_left_inv _ h S]

open Nat Real in
theorem tsum_log_mul_add_le_of_pointwise {f₁ f₂ g₁ g₂ : Primes → ℝ≥0∞} (h : ∀ ℓ, f₁ ℓ + f₂ ℓ ≤ g₁ ℓ + g₂ ℓ) :
    let L (f : Primes → ℝ≥0∞) := ∑' ℓ : Primes, ENNReal.ofReal (log ℓ) * f ℓ
    L f₁ + L f₂ ≤ L g₁ + L g₂ := by
  simp only [← ENNReal.tsum_add, ← mul_add]
  exact ENNReal.tsum_le_tsum fun ℓ ↦ mul_le_mul_of_nonneg_left (h ℓ) zero_le

/-- Subadditivity of the adelic matrix defect log-sum under matrix multiplication. -/
theorem matrixDefectLogSum_mul_le_add (s : Matrix μ κ ℤ) t (S : A.M.Sub ι) :
    A.matrixDefectLogSumENNReal (s * t) S ≤ A.matrixDefectLogSumENNReal s (integerMatrixSubspaceImage t S) + A.matrixDefectLogSumENNReal t S := by
  have h ℓ := (add_zero _).trans_le (localMatrixDefect_mul_le_add ℓ s t S)
  simpa [matrixDefectLogSumENNReal] using tsum_log_mul_add_le_of_pointwise h

/-- Reindexing by a permutation matrix incurs zero adelic defect and transports an elimination derivation. -/
theorem elim_derivation_reindex_perm (e : κ ≃ ι) {t : Matrix κ ι ℤ} (ht : t = reindexingPermutationMatrix ℤ e.symm) {S}
    {a : κ → ℝ} {c : κ → ℕ} {X y} (h : A.EliminationDerivation κ (integerMatrixSubspaceImage t S) a c X y) :
    A.matrixDefectLogSumENNReal t S = 0 ∧ A.EliminationDerivation ι S (fun i ↦ a (e.symm i)) (fun i ↦ c (e.symm i)) X y := by
  classical
  subst ht
  have he : reindexingPermutationMatrix ℤ e * reindexingPermutationMatrix ℤ e.symm = 1 := by
    ext i j
    simp [Matrix.mul_apply, reindexingPermutationMatrix, Matrix.one_apply, eq_comm]
  refine ⟨matrixDefectLogSum_eq_zero_of_left_inv he S, ?_⟩
  have hc : reindexShuktaSubspace e.symm S =
      integerMatrixSubspaceImage (reindexingPermutationMatrix ℤ e.symm) S := by
    change S.map _ = S.map _
    congr 1
    ext k i
    simp [reindexingPermutationMatrix]
  exact SubspaceAlgebra.reindexShuktaSubspace_symm_eq hc ▸ h.reindexShuktaSubspace e

variable {κ' : Type} [Fintype κ']

theorem action_leftBlockProjectionMatrix x :
    generated_subspace_action A.M.W (castIntMatrix ℚ (leftBlockProjectionMatrix ι κ)) x = fun i ↦ x (.inl i) := SubspaceAlgebra.action_leftBlockProjectionMatrix x

theorem right_inclusion_transpose_mul_self [DecidableEq κ] : (rightBlockInclusionMatrix ι κ).transpose * rightBlockInclusionMatrix ι κ = 1 := by
  ext k k'
  simp [Matrix.mul_apply, rightBlockInclusionMatrix, Matrix.one_apply, eq_comm]

private theorem right_inclusion_image_eq_direct_sum (T : A.M.Sub κ) :
    integerMatrixSubspaceImage (rightBlockInclusionMatrix ι κ) T = shuktaSubspaceDirectSum ⊥ T := by
  apply SubspaceSystem.Sub.ext
  intro x
  simp only [mem_subspace_map, action_rightBlockInclusionMatrix,
    mem_shuktaSubspaceDirectSum_iff, mem_subspace_bot_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨rfl, hz⟩
  · rintro ⟨h, hx⟩
    exact ⟨_, hx, by rw [← h, Sum.elim_comp_inl_inr]⟩

theorem left_projection_kernel_eq_embedded_flat (S : A.M.Sub (ι ⊕ κ)) :
    integerMatrixKernelPart (leftBlockProjectionMatrix ι κ) S =
      integerMatrixSubspaceImage (rightBlockInclusionMatrix ι κ) (flat S) := by
  rw [right_inclusion_image_eq_direct_sum]
  apply SubspaceSystem.Sub.ext
  intro x
  simp only [mem_subspace_inf_iff, mem_subspace_pullback,
    mem_shuktaSubspaceDirectSum_iff, mem_subspace_bot_iff,
    SubspaceAlgebra.action_leftBlockProjectionMatrix, action_rightBlockInclusionMatrix]
  rw [and_comm]
  exact and_congr_right fun h ↦ by rw [← h, Sum.elim_comp_inl_inr]

theorem right_inclusion_image_injective :
    Function.Injective (integerMatrixSubspaceImage (A := A) (rightBlockInclusionMatrix ι κ)) := by
  apply Function.LeftInverse.injective (g := flat)
  intro T
  rw [right_inclusion_image_eq_direct_sum]
  exact SubspaceSystem.Sub.ext fun x ↦ by
    simp [mem_shuktaSubspaceDirectSum_iff, action_rightBlockInclusionMatrix]

theorem rank_eq_projection_rank_add_flat_rank (S : A.M.Sub (ι ⊕ κ)) :
    subspaceRank S = subspaceRank (leftProjectionSubspace S) + subspaceRank (flat S) := by
  rw [rank_eq_matrix_image_add_kernel (castIntMatrix ℚ (leftBlockProjectionMatrix ι κ)) S]
  change _ + subspaceRank (integerMatrixKernelPart (leftBlockProjectionMatrix ι κ) S) = _
  rw [left_projection_kernel_eq_embedded_flat, right_inclusion_image_eq_direct_sum]
  simp [shuktaSubspaceDirectSum, subspace_rank_direct_sum, subspace_rank_bot]

theorem kernel_part_image_eq_image_kernel_part (s : Matrix μ κ ℤ) t (S : A.M.Sub ι) :
    integerMatrixKernelPart s (integerMatrixSubspaceImage t S) = integerMatrixSubspaceImage t (integerMatrixKernelPart (s * t) S) := by
  dsimp only [integerMatrixKernelPart, integerMatrixSubspaceImage]
  rw [cast_int_matrix_mul, ← subspace_pullback_pullback_eq_mul, SubspaceSystem.Sub.subspace_inf_pullback_map]

section ProjectionCompatibleMaps
variable {p : Matrix (ι ⊕ κ') (ι ⊕ κ) ℤ} {q : Matrix κ' κ ℤ}
  (h₁ : leftBlockProjectionMatrix ι κ' * p = leftBlockProjectionMatrix ι κ) (h₂ : p * rightBlockInclusionMatrix ι κ = rightBlockInclusionMatrix ι κ' * q) (S : A.M.Sub (ι ⊕ κ))
include h₁

theorem left_projection_image_eq_of_commute : leftProjectionSubspace (integerMatrixSubspaceImage p S) = leftProjectionSubspace S := by
  show integerMatrixSubspaceImage _ (integerMatrixSubspaceImage p S) = integerMatrixSubspaceImage _ S
  rw [int_image_comp_eq_mul, h₁]

include h₂

theorem flat_image_eq_of_commute : flat (integerMatrixSubspaceImage p S) = integerMatrixSubspaceImage q (flat S) := by
  apply right_inclusion_image_injective (ι := ι)
  rw [← left_projection_kernel_eq_embedded_flat, kernel_part_image_eq_image_kernel_part, h₁, left_projection_kernel_eq_embedded_flat, int_image_comp_eq_mul, h₂, int_image_comp_eq_mul]

/-- Bounds the combined logarithmic defects of the projection and flat maps by those of the full map and the image projection. -/
theorem projection_defect_log_sum_le :
    A.matrixDefectLogSumENNReal (leftBlockProjectionMatrix ι κ) S + A.matrixDefectLogSumENNReal q (flat S) ≤ A.matrixDefectLogSumENNReal (leftBlockProjectionMatrix ι κ') (integerMatrixSubspaceImage p S) + A.matrixDefectLogSumENNReal p S := by
  apply tsum_log_mul_add_le_of_pointwise
  intro ℓ
  classical
  have e := localMatrixDefect_mul_add_ker_eq ℓ (leftBlockProjectionMatrix ι κ') p S
  rw [h₁] at e
  rw [← e]
  simp only [left_projection_kernel_eq_embedded_flat, flat_image_eq_of_commute h₁ h₂,
    loc_int_image_of_left_inv ℓ right_inclusion_transpose_mul_self]
  rw [subspace_map_map_eq_mul, h₂, ← subspace_map_map_eq_mul,
    (A.pl ℓ).T.rel_matrix_map_of_left_inverse right_inclusion_transpose_mul_self]
  rfl

end ProjectionCompatibleMaps

/-- Extends an equivalence on an optional right index to a sum, placing the extra index in the right block. -/
def optionSumRightEquiv (ι : Type) {κ κ' : Type} (e : Option κ' ≃ κ) : Option (ι ⊕ κ') ≃ ι ⊕ κ :=
  (Equiv.optionEquivSumPUnit (ι ⊕ κ')).trans
    ((Equiv.sumAssoc ι κ' PUnit.{1}).trans
      ((Equiv.refl ι).sumCongr ((Equiv.optionEquivSumPUnit κ').symm.trans e)))

omit [Fintype κ] in
theorem left_projection_mul_right_shear (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    leftBlockProjectionMatrix ι κ' * pivotEliminationMatrix (optionSumRightEquiv ι e) (Sum.elim 0 v) = leftBlockProjectionMatrix ι κ := by
  classical
  ext i (i' | k)
  case' inr => rcases e.surjective k with ⟨_ | _, rfl⟩
  all_goals simp [Matrix.mul_apply, leftBlockProjectionMatrix, pivotEliminationMatrix, optionSumRightEquiv]

theorem right_shear_mul_right_inclusion (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    pivotEliminationMatrix (optionSumRightEquiv ι e) (Sum.elim 0 v) * rightBlockInclusionMatrix ι κ = rightBlockInclusionMatrix ι κ' * pivotEliminationMatrix e v := by
  classical
  ext (i | m) k <;> rcases e.surjective k with ⟨_ | _, rfl⟩ <;>
    simp [Matrix.mul_apply, rightBlockInclusionMatrix, pivotEliminationMatrix, optionSumRightEquiv]

variable {ι' : Type} [Fintype ι']

open Fintype in
private theorem finite_option_induction {P : (ι : Type) → Fintype ι → Prop}
    (empty : ∀ (ι : Type) [i : Fintype ι] [IsEmpty ι], P ι i)
    (step : ∀ (ι κ : Type) [i : Fintype ι] [k : Fintype κ], Option κ ≃ ι → P κ k → P ι i)
    (ι : Type) (i : Fintype ι) : P ι i := by
  generalize hn : @card ι i = n
  induction n generalizing ι with
  | zero =>
    let _ := i
    have := card_eq_zero_iff.mp hn
    exact empty ι
  | succ n ih =>
    let _ := i
    exact step ι (Fin n) (equivOfCardEq (by simpa using hn.symm)) (ih _ _ (card_fin n))

open Classical in
/-- Appends an identity block to the columns of an integer matrix. -/
def appendIdentityColumns {ι κ : Type} (g : Matrix κ ι ℤ) := Matrix.fromCols g (1 : Matrix κ κ ℤ)

/-- Extends an equivalence on an optional left index to a sum, placing the extra index in the left block. -/
def optionSumLeftEquiv {ι ι' : Type} (e : Option ι' ≃ ι) (κ : Type) : Option (ι' ⊕ κ) ≃ ι ⊕ κ :=
  ((Equiv.optionCongr (Equiv.sumComm ι' κ)).trans (optionSumRightEquiv κ e)).trans (Equiv.sumComm κ ι)

open Matrix in
omit [Fintype ι] in
theorem append_identity_mul_left_shear (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) :
    appendIdentityColumns (g.submatrix id fun i ↦ e (some i)) *
      pivotEliminationMatrix (optionSumLeftEquiv e κ) (Sum.elim 0 fun k ↦ -g k (e none)) = appendIdentityColumns g := by
  classical
  ext k (i | k')
  case' inl => rcases e.surjective i with ⟨_ | _, rfl⟩
  all_goals simp [appendIdentityColumns, pivotEliminationMatrix, optionSumLeftEquiv, optionSumRightEquiv,
    Equiv.optionCongr, mul_apply, one_apply]

/-- Transfers a certificate through a rank-preserving appended-identity matrix under entry bounds, accounting for row support and the logarithmic defect. -/
theorem exists_source_cert_of_append_identity {b : κ → ℝ} {X : ℝ≥0∞} {y : ℝ} (ι : Type) [Fintype ι] :
    ∀ (g : Matrix κ ι ℤ) (S : A.M.Sub (ι ⊕ κ)) (a : ι → ℝ)
      (c : κ → ℕ), (∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) →
      subspaceRank (integerMatrixSubspaceImage (appendIdentityColumns g) S) = subspaceRank S →
      A.EliminationDerivation κ (integerMatrixSubspaceImage (appendIdentityColumns g) S) b (fun k ↦ c k + rowSupportCard g k) X y →
      ∃ X', X + A.matrixDefectLogSumENNReal (appendIdentityColumns g) S ≤ X' ∧ A.EliminationDerivation (ι ⊕ κ) S (Sum.elim a b) (Sum.elim 0 c) X' y := by
  classical
  induction ι, ‹Fintype ι› using finite_option_induction with
  | empty ι =>
    intro g S a c _ _ h
    obtain ⟨h0, h1⟩ := elim_derivation_reindex_perm (Equiv.emptySum ι κ).symm (by
      ext k j
      rcases j with i | k'
      · exact isEmptyElim i
      · simp [appendIdentityColumns, reindexingPermutationMatrix, Matrix.one_apply, eq_comm]) h
    refine ⟨X, by simp_all, ?_⟩
    convert h1 using 1 <;> ext (i | k) <;>
      first | exact isEmptyElim i | simp [rowSupportCard]
  | step ι ι' e ih =>
    intro g S a c hab hlg h
    let f := optionSumLeftEquiv e κ
    let v : ι' ⊕ κ → ℤ := Sum.elim 0 fun k ↦ -g k (e none)
    let p := pivotEliminationMatrix f v
    let S₁ := integerMatrixSubspaceImage p S
    let g' := g.submatrix id fun i ↦ e (some i)
    have hm : appendIdentityColumns g' * p = appendIdentityColumns g :=
      append_identity_mul_left_shear e g
    have hi : integerMatrixSubspaceImage (appendIdentityColumns g') S₁ =
        integerMatrixSubspaceImage (appendIdentityColumns g) S := by
      dsimp only [S₁]
      rw [int_image_comp_eq_mul, hm]
    have hr : subspaceRank S₁ = subspaceRank S := by
      apply (subspace_rank_matrix_map_le (castIntMatrix ℚ p) S).antisymm
      rw [← hlg, ← hi]
      exact subspace_rank_matrix_map_le _ _
    obtain ⟨X₁, hX₁, h₁⟩ := ih g' S₁ (fun i ↦ a (e (some i)))
      (fun k ↦ c k + if g k (e none) = 0 then 0 else 1) (fun k i hki ↦ hab k _ hki)
      (hi ▸ hlg.trans hr.symm) (by
        convert hi ▸ h using 1
        funext k
        simp only [rowSupportCard]
        conv_rhs => rw [← Equiv.sum_comp e, Fintype.sum_option]
        rw [add_assoc]
        rfl)
    have hs := EliminationDerivation.step f v S (Sum.elim a b) (Sum.elim 0 c) X₁ y
      (by
        rintro (i | k) hj
        · simp [v] at hj
        · simpa [f, v, optionSumLeftEquiv, optionSumRightEquiv] using hab k (e none) (by simpa [v] using hj))
      (by
        convert h₁ using 1 <;>
          funext j <;> rcases j with i | k <;> simp [f, v, optionSumLeftEquiv, optionSumRightEquiv])
    have hd := matrixDefectLogSum_mul_le_add (appendIdentityColumns g') p S
    rw [hm] at hd
    refine ⟨A.matrixDefectLogSumENNReal p S + X₁, ?_, ?_⟩
    · refine (add_le_add_right hd X).trans ?_
      simpa only [add_assoc, add_left_comm, add_comm] using
        add_le_add_left hX₁ (A.matrixDefectLogSumENNReal p S)
    · convert hs using 1
      change y = y + _ * (subspaceRank S - subspaceRank S₁) - _
      simp [hr, f, optionSumLeftEquiv, optionSumRightEquiv]

open Classical in
/-- Inserts a zero middle block while keeping the outer coordinate blocks. -/
def middleZeroInclusionMatrix (ι κ μ : Type) : Matrix (ι ⊕ (κ ⊕ μ)) (ι ⊕ μ) ℤ := Matrix.fromBlocks 1 0 0 (rightBlockInclusionMatrix κ μ)

theorem middle_inclusion_transpose_mul_self [DecidableEq ι] [DecidableEq μ] : (middleZeroInclusionMatrix ι κ μ).transpose * middleZeroInclusionMatrix ι κ μ = 1 := by
  simp [middleZeroInclusionMatrix, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    right_inclusion_transpose_mul_self, Matrix.fromBlocks_one]
  ext i j
  simp [Matrix.one_apply]

open Matrix in
theorem append_identity_mul_middle_inclusion [DecidableEq μ] (g : Matrix κ ι ℤ) :
    appendIdentityColumns (fromRows g (0 : Matrix μ ι ℤ)) * middleZeroInclusionMatrix ι κ μ = fromBlocks g 0 0 (1 : Matrix μ μ ℤ) := by
  classical
  ext (k | m) (i | m') <;>
    simp [appendIdentityColumns, middleZeroInclusionMatrix, rightBlockInclusionMatrix, mul_apply, Fintype.sum_sum_type, one_apply]

theorem image_block_diagonal_direct_sum {ν : Type} [Fintype ν]
    (g : Matrix κ ι ℤ) (f : Matrix ν μ ℤ) (S : A.M.Sub ι) (T : A.M.Sub μ) :
    integerMatrixSubspaceImage (Matrix.fromBlocks g 0 0 f) (shuktaSubspaceDirectSum S T) =
      shuktaSubspaceDirectSum (integerMatrixSubspaceImage g S) (integerMatrixSubspaceImage f T) := by
  simp only [integerMatrixSubspaceImage, castIntMatrix, Matrix.fromBlocks_map,
    Int.cast_zero, Matrix.map_zero, SubspaceSystem.Sub.matrix_map_direct_sum_fromBlocks]

theorem middle_inclusion_image_direct_sum (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    integerMatrixSubspaceImage (middleZeroInclusionMatrix ι κ μ) (shuktaSubspaceDirectSum S S') =
      shuktaSubspaceDirectSum S (shuktaSubspaceDirectSum (⊥ : A.M.Sub κ) S') := by
  classical
  rw [middleZeroInclusionMatrix, image_block_diagonal_direct_sum, right_inclusion_image_eq_direct_sum]
  simp [integerMatrixSubspaceImage, SubspaceSystem.Sub.subspace_map_one]

end MatrixDefectCalculus

namespace ArithmeticShukta
open MatrixDefectCalculus Matrix
variable {A : ArithmeticShukta} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem EliminationDerivation.of_flat_and_left_projection {S} {a : ι → ℝ} {a' : κ → ℝ} {c : ι → ℕ} {c' : κ → ℕ}
    {X X' y y'} (h' : A.EliminationDerivation κ (flat S) a' c' X' y') (h : A.EliminationDerivation ι (leftProjectionSubspace S) a c X y) :
    ∃ X'', X' + A.matrixDefectLogSumENNReal (leftBlockProjectionMatrix ι κ) S + X ≤ X'' ∧
      A.EliminationDerivation (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') := by
  generalize hT : flat S = T at h'
  revert h
  induction h' with
  | nil κ T a' c' =>
    intro h
    obtain ⟨h0, hS⟩ := elim_derivation_reindex_perm (Equiv.sumEmpty ι κ).symm (t := leftBlockProjectionMatrix ι κ)
      (by
        ext i (j | j)
        · simp [leftBlockProjectionMatrix, reindexingPermutationMatrix]
          aesop
        · exact isEmptyElim j) h
    refine ⟨X, by simp_all, ?_⟩
    rw [add_zero]
    convert hS using 1 <;> ext (j | j) <;> first | rfl | exact isEmptyElim j
  | step e v T a' c' X' y' statusFlagWeight _ ih =>
    intro h
    subst hT
    have h₁ := left_projection_mul_right_shear (ι := ι) e v
    have h₂ := right_shear_mul_right_inclusion (ι := ι) e v
    have hP := left_projection_image_eq_of_commute h₁ S
    have hF := flat_image_eq_of_commute h₁ h₂ S
    obtain ⟨X₁, hX, hr⟩ := ih hF (hP ▸ h)
    have hn : optionSumRightEquiv ι e none = .inr (e none) := rfl
    refine ⟨_, ?_, by
      convert EliminationDerivation.step (optionSumRightEquiv ι e) (Sum.elim 0 v) S
        (Sum.elim a a') (Sum.elim c c') X₁ (y + y')
        (by aesop)
        (by convert hr using 1 <;> ext (i | k) <;> simp [optionSumRightEquiv]; congr) using 1
      simp only [hn, Sum.elim_inr, rank_eq_projection_rank_add_flat_rank, hP, hF]
      ring⟩
    have hd := add_le_add_right (projection_defect_log_sum_le h₁ h₂ S) (X' + X)
    refine ((le_of_eq ?_).trans hd).trans ?_
    · ac_rfl
    · simpa only [add_assoc, add_left_comm, add_comm] using
        add_le_add_right hX (A.matrixDefectLogSumENNReal _ S)

theorem EliminationDerivation.constant_weight_rank_certificate (S : A.M.Sub ι) (α : ℝ) :
    ∃ X, A.EliminationDerivation ι S (fun _ ↦ α) 0 X (α * RankedSubspaceSystem.subspaceRank S) := by
  suffices ∃ X, A.EliminationDerivation ι S (fun _ ↦ 0) 0 X 0 from
    let ⟨X, hX⟩ := this
    ⟨X, by simpa using hX.shift α⟩
  induction ι, ‹Fintype ι› using finite_option_induction with
  | empty ι => exact ⟨0, EliminationDerivation.nil ι S _ _⟩
  | step ι ι' e ih =>
    obtain ⟨X, hX⟩ := ih (integerMatrixSubspaceImage (pivotEliminationMatrix e 0) S)
    have hs := EliminationDerivation.step e 0 S (fun _ ↦ (0 : ℝ)) 0 X 0
      (fun _ h ↦ (h rfl).elim) (by simpa [Pi.zero_def] using hX)
    exact ⟨_, by simpa using hs⟩

theorem EliminationDerivation.graphComparison {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S}
    {S'} {a : ι → ℝ} {b : κ → ℝ} {a'}
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.EliminationDerivation (κ ⊕ μ) (shuktaSubspaceDirectSum (integerMatrixSubspaceImage g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.matrixDefectLogSumENNReal g S ≤ X' ∧ y - matrixLogRowSupport g ≤ y' ∧
      A.EliminationDerivation ((ι ⊕ κ) ⊕ μ) (shuktaSubspaceDirectSum (shuktaSubspaceDirectSum S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' := by
  classical
  let g' := fromRows g (0 : Matrix μ ι ℤ)
  let T := shuktaSubspaceDirectSum S (shuktaSubspaceDirectSum (⊥ : A.M.Sub κ) S')
  let j := middleZeroInclusionMatrix ι κ μ
  have hm : appendIdentityColumns g' * j = fromBlocks g 0 0 (1 : Matrix μ μ ℤ) :=
    append_identity_mul_middle_inclusion g
  have hA : integerMatrixSubspaceImage (appendIdentityColumns g') T =
      shuktaSubspaceDirectSum (integerMatrixSubspaceImage g S) S' := by
    dsimp only [T]
    rw [← middle_inclusion_image_direct_sum, int_image_comp_eq_mul,
      hm, image_block_diagonal_direct_sum]
    simp [integerMatrixSubspaceImage, SubspaceSystem.Sub.subspace_map_one]
  have hd : A.matrixDefectLogSumENNReal g S ≤ A.matrixDefectLogSumENNReal (appendIdentityColumns g') T := by
    have hd := matrixDefectLogSum_mul_le_add (appendIdentityColumns g') j (shuktaSubspaceDirectSum S S')
    rw [hm, middle_inclusion_image_direct_sum,
      matrixDefectLogSum_eq_zero_of_left_inv middle_inclusion_transpose_mul_self, add_zero] at hd
    simpa only [matrixDefectLogSumENNReal, localMatrixDefect_fromBlocks_diag,
      localMatrixDefect_eq_zero_of_left_inv _ (one_mul (1 : Matrix μ μ ℤ)), add_zero] using hd
  obtain ⟨y₁, hy₁, h₁⟩ := h.proj_plane_norm_sq_ineq (rowSupportCard g')
  obtain ⟨X', hX', hTransferredCertificate⟩ := exists_source_cert_of_append_identity ι g' T a 0 (by
    rintro (k | m) i hki
    · simpa [g'] using hab k i (by simpa [g'] using hki)
    · simp [g'] at hki) (by
    rw [hA]
    simp [T, shuktaSubspaceDirectSum, subspace_rank_direct_sum, subspace_rank_bot, rank_int_image_of_mulVec_injective hg])
    (hA ▸ h₁)
  have hp := hTransferredCertificate.reindexShuktaSubspace (Equiv.sumAssoc ι κ μ).symm
  have hs := SubspaceAlgebra.reindexShuktaSubspace_symm_eq
    (SubspaceAlgebra.reindex_direct_sum_assoc (S := S) (T := (⊥ : A.M.Sub κ)) (V := S'))
  rw [hs] at hp
  refine ⟨X', y₁, (add_le_add le_rfl hd).trans hX', ?_, ?_⟩
  · convert hy₁ using 2
    simp [g', matrixLogRowSupport, rowSupportCard, Finset.card_filter]
    rfl
  · convert hp using 1 <;> ext ((i | k) | m) <;> rfl
end ArithmeticShukta
end Shukta
namespace Shukta
namespace ArithmeticShukta
open SubspaceAlgebra
variable {A : ArithmeticShukta} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem EliminationDerivation.of_reindexing {S : A.M.Sub ι} {T} {a : ι → ℝ} {b : κ → ℝ} {X y}
    (h : A.EliminationDerivation ι S a 0 X y)
    (e : ι ≃ κ) (hT : ArithmeticShukta.reindexShuktaSubspace e S = T) (hb : ∀ i, b (e i) = a i) : A.EliminationDerivation κ T b 0 X y := by
  obtain rfl := funext fun k ↦ by simpa using hb (e.symm k)
  exact hT ▸ h.reindexShuktaSubspace e

theorem projection_defect_le_with_direct_sum S T T' :
    A.matrixDefectLogSumENNReal (leftBlockProjectionMatrix ι κ) S ≤
      A.matrixDefectLogSumENNReal (leftBlockProjectionMatrix (ι ⊕ μ) (κ ⊕ ν)) (reindexShuktaSubspace (Equiv.sumSumSumComm ι κ μ ν) (shuktaSubspaceDirectSum S (shuktaSubspaceDirectSum T T'))) := by
  refine ENNReal.tsum_le_tsum fun ℓ ↦ ?_
  gcongr
  rw [leftBlockProj_sum_eq_submatrix_blocks, localMatrixDefect_submatrix_reindex, localMatrixDefect_fromBlocks_diag]
  simp

/-- Combines certificates for padded flat and projection subspaces with a lower bound on the combined defect budget. -/
theorem EliminationDerivation.of_flat_projection_with_direct_sums {S} {T} {T'} {a : ι → ℝ}
    {a' : κ → ℝ}
    {b} {b'} {X X' y y'}
    (h' : A.EliminationDerivation (κ ⊕ ν) (shuktaSubspaceDirectSum (flat S) T') (Sum.elim a' b') 0 X' y')
    (h : A.EliminationDerivation (ι ⊕ μ) (shuktaSubspaceDirectSum (leftProjectionSubspace S) T) (Sum.elim a b) 0 X y) :
    ∃ X'', X' + A.matrixDefectLogSumENNReal (leftBlockProjectionMatrix ι κ) S + X ≤ X'' ∧
      A.EliminationDerivation ((ι ⊕ κ) ⊕ (μ ⊕ ν)) (shuktaSubspaceDirectSum S (shuktaSubspaceDirectSum T T'))
      (Sum.elim (Sum.elim a a') (Sum.elim b b')) 0 X'' (y + y') := by
  rw [← flat_reindex_sumSumSumComm (V := T)] at h'
  rw [← leftProj_reindex_sumSumSumComm (T' := T')] at h
  obtain ⟨X'', hX, hc⟩ := EliminationDerivation.of_flat_and_left_projection h' h
  rw [Sum.elim_zero_zero] at hc
  refine ⟨X'', le_trans (by gcongr
                            exact projection_defect_le_with_direct_sum S T T') hX,
    hc.of_reindexing _ (SubspaceAlgebra.reindexShuktaSubspace_symm_eq rfl) ?_⟩
  simp

variable (A) in
/-- Transfers weighted subspace certificates to a target while preserving a lower bound on the budget and adding a prescribed gain. -/
def CertificateTransfer S a T b d :=
  ∀ (X : ℝ≥0∞) (y : ℝ), A.EliminationDerivation ι S a 0 X y → ∃ X' y', X ≤ X' ∧ y + d ≤ y' ∧ A.EliminationDerivation κ T b 0 X' y'

namespace CertificateTransfer
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ} {a : ι → ℝ} {b : κ → ℝ} {c : μ → ℝ}
  {d d' : ℝ}

theorem mono (h : A.CertificateTransfer S a T b d) (hd : d' ≤ d) : A.CertificateTransfer S a T b d' := by
  grind [CertificateTransfer]

theorem trans (h : A.CertificateTransfer S a T b d) (h' : A.CertificateTransfer T b V c d') : A.CertificateTransfer S a V c (d + d') := by
  grind [CertificateTransfer]

theorem of_reindexing (e : ι ≃ κ) (hT : reindexShuktaSubspace e S = T) (hb : ∀ i, b (e i) = a i) : A.CertificateTransfer S a T b 0 :=
  fun X y hc ↦ ⟨X, y, le_rfl, (add_zero y).le, hc.of_reindexing e hT hb⟩

theorem box_assoc_on_compatible_points : A.CertificateTransfer (shuktaSubspaceDirectSum (shuktaSubspaceDirectSum S T) V) (Sum.elim (Sum.elim a b) c)
    (shuktaSubspaceDirectSum S (shuktaSubspaceDirectSum T V)) (Sum.elim a (Sum.elim b c)) 0 :=
  of_reindexing _ reindex_direct_sum_assoc (by simp)

theorem reverse_direct_sum_assoc : A.CertificateTransfer (shuktaSubspaceDirectSum S (shuktaSubspaceDirectSum T V)) (Sum.elim a (Sum.elim b c))
    (shuktaSubspaceDirectSum (shuktaSubspaceDirectSum S T) V) (Sum.elim (Sum.elim a b) c) 0 :=
  of_reindexing _ (reindexShuktaSubspace_symm_eq reindex_direct_sum_assoc) (by simp)

theorem swap : A.CertificateTransfer (shuktaSubspaceDirectSum S (shuktaSubspaceDirectSum T V)) (Sum.elim a (Sum.elim b c))
    (shuktaSubspaceDirectSum T (shuktaSubspaceDirectSum S V)) (Sum.elim b (Sum.elim a c)) 0 :=
  of_reindexing _ reindex_direct_sum_swap_left (by aesop)

theorem left (e : ι ≃ κ) (hT : reindexShuktaSubspace e S = T) (hb : ∀ i, b (e i) = a i) :
    A.CertificateTransfer (shuktaSubspaceDirectSum S V) (Sum.elim a c) (shuktaSubspaceDirectSum T V) (Sum.elim b c) 0 :=
  of_reindexing (e.sumCongr (Equiv.refl μ)) (by rw [reindex_direct_sum_sumCongr, hT, reindexShuktaSubspace_refl])
    (by simp_all)


theorem shift α {a' : ι → ℝ} (hb : ∀ i, a' i = a i + α) :
    A.CertificateTransfer S a S a' (α * RankedSubspaceSystem.subspaceRank S) := by
  obtain rfl := funext hb
  exact fun X y hc ↦ ⟨X, _, le_rfl, le_rfl, hc.shift α⟩

theorem graphComparison {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec)
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) :
    A.CertificateTransfer (shuktaSubspaceDirectSum (integerMatrixSubspaceImage g S) V) (Sum.elim b c) (shuktaSubspaceDirectSum (shuktaSubspaceDirectSum S ⊥) V) (Sum.elim (Sum.elim a b) c)
      (-matrixLogRowSupport g) := by
  intro X y hc
  obtain ⟨X', y', h1, h2, h3⟩ := EliminationDerivation.graphComparison hg hab hc
  exact ⟨X', y', le_self_add.trans h1, by linarith, h3⟩

private theorem exists_zero_weight_certificate {ι κ} [Fintype ι] [Fintype κ] S :
    ∃ X, A.EliminationDerivation (ι ⊕ κ) S (Sum.elim 0 0) 0 X 0 := by
  obtain ⟨X, h⟩ := EliminationDerivation.constant_weight_rank_certificate S 0
  aesop

theorem flat (Q : A.M.Sub (ι ⊕ κ)) :
    A.CertificateTransfer (shuktaSubspaceDirectSum (flat Q) V) (Sum.elim 0 c) (shuktaSubspaceDirectSum Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨initialBudget, h0⟩ := exists_zero_weight_certificate (shuktaSubspaceDirectSum (leftProjectionSubspace Q) (⊥ : A.M.Sub Empty))
  obtain ⟨X'', hX, hn⟩ := hc.of_flat_projection_with_direct_sums h0
  refine ⟨X'', _, le_self_add.trans (le_self_add.trans hX), by simp, hn.of_reindexing
    ((Equiv.refl _).sumCongr ((Equiv.sumComm Empty μ).trans (Equiv.sumEmpty μ Empty))) ?_ ?_⟩
  · rw [SubspaceAlgebra.reindex_direct_sum_sumCongr, reindexShuktaSubspace_refl, reindexShuktaSubspace_trans, reindex_direct_sum_comm, reindex_direct_sum_empty]
  simp

theorem leftProjectionSubspace (Q : A.M.Sub (ι ⊕ κ)) :
    A.CertificateTransfer (shuktaSubspaceDirectSum (leftProjectionSubspace Q) V) (Sum.elim 0 c) (shuktaSubspaceDirectSum Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨initialBudget, h0⟩ := exists_zero_weight_certificate (shuktaSubspaceDirectSum (ArithmeticShukta.flat Q) (⊥ : A.M.Sub Empty))
  obtain ⟨X'', hX, hn⟩ := h0.of_flat_projection_with_direct_sums hc
  refine ⟨X'', _, le_add_self.trans hX, le_rfl, hn.of_reindexing
    ((Equiv.refl _).sumCongr (Equiv.sumEmpty μ Empty)) ?_ ?_⟩
  · rw [reindex_direct_sum_sumCongr, reindexShuktaSubspace_refl, reindex_direct_sum_empty]
  simp

end CertificateTransfer

theorem weighted_step_sum_sum_elim U U' (a : ι → ℝ) (a' : κ → ℝ) :
    A.weightedRankEntropySum (Sum.elim U U') (Sum.elim a a') = A.weightedRankEntropySum U a + A.weightedRankEntropySum U' a' := by
  simp [weightedRankEntropySum]

theorem weighted_step_sum_reindex (e : κ ≃ ι) U a :
    A.weightedRankEntropySum (U ∘ e) (a ∘ e) = A.weightedRankEntropySum U a :=
  e.sum_comp fun i ↦ a i * RankedSubspaceSystem.subspaceRank (U i) + Real.binEntropy (RankedSubspaceSystem.subspaceRank (U i))

theorem weighted_step_sum_bot (a : ι → ℝ) : A.weightedRankEntropySum (fun _ ↦ ⊥) a = 0 := by
  simp [weightedRankEntropySum, RankedSubspaceSystem.subspace_rank_bot]

theorem weighted_step_sum_is_empty [IsEmpty ι] U (a : ι → ℝ) : A.weightedRankEntropySum U a = 0 := by
  simp [weightedRankEntropySum]

end ArithmeticShukta
namespace ArithmeticShukta
open SubspaceAlgebra
variable {A : ArithmeticShukta} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

variable (A) in
/-- A fixed family of generating steps bounds certificates uniformly over auxiliary direct summands. -/
def HasUniformCertificateBound (S : A.M.Sub ι) (B : ℝ) :=
  ∃ (ν : Type) (_ : Fintype ν) (U : ν → A.M.Sub Unit) (a₀ : ν → ℝ), (∀ j, U j ∈ A.generatingFiltrationSteps) ∧
    ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
      A.CertificateTransfer (shuktaSubspaceDirectSum S S') (Sum.elim 0 a') (shuktaSubspaceDirectSum (PolynomialFiltrations.coordinateProduct U) S') (Sum.elim a₀ a')
        (A.weightedRankEntropySum U a₀ - B)

namespace HasUniformCertificateBound
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {B B' : ℝ}

theorem add_degree_step {U : A.M.Sub Unit} (hU : U ∈ A.generatingFiltrationSteps) :
    A.HasUniformCertificateBound U (A.weightedRankEntropySum (fun _ : Unit ↦ U) 0) :=
  ⟨Unit, inferInstance, fun _ ↦ U, 0, fun _ ↦ hU, fun _ _ ↦ by
    rw [sub_self, coordinate_product_unit_const]
    grind [CertificateTransfer]⟩

theorem empty [IsEmpty ι] (S : A.M.Sub ι) : A.HasUniformCertificateBound S 0 :=
  ⟨ι, inferInstance, fun _ ↦ ⊥, 0, fun _ ↦ A.bot_mem_generating_filtration_steps, fun _ _ ↦ by
    rw [weighted_step_sum_is_empty, sub_zero, subspace_eq_of_isEmpty_index (PolynomialFiltrations.coordinateProduct _) S]
    grind [CertificateTransfer]⟩

theorem of_transfer_to_bounded_subspace (h : A.HasUniformCertificateBound S B) (hT : ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
    A.CertificateTransfer (shuktaSubspaceDirectSum T S') (Sum.elim 0 a') (shuktaSubspaceDirectSum S S') (Sum.elim 0 a') 0) : A.HasUniformCertificateBound T B := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  exact ⟨ν, inferInstance, U, a₀, hU, fun S' a' ↦
    ((hT S' a').trans (hL S' a')).mono (zero_add _).ge⟩

theorem reindexShuktaSubspace (h : A.HasUniformCertificateBound S B) (e : ι ≃ κ) : A.HasUniformCertificateBound (reindexShuktaSubspace e S) B :=
  h.of_transfer_to_bounded_subspace fun _ _ ↦ CertificateTransfer.left e.symm (reindexShuktaSubspace_symm_eq rfl) fun _ ↦ rfl

theorem flat {Q : A.M.Sub (ι ⊕ κ)} (h : A.HasUniformCertificateBound Q B) : A.HasUniformCertificateBound (flat Q) B :=
  h.of_transfer_to_bounded_subspace fun _ _ ↦ CertificateTransfer.flat Q

theorem leftProjectionSubspace {Q : A.M.Sub (ι ⊕ κ)} (h : A.HasUniformCertificateBound Q B) : A.HasUniformCertificateBound (leftProjectionSubspace Q) B :=
  h.of_transfer_to_bounded_subspace fun _ _ ↦ CertificateTransfer.leftProjectionSubspace Q

open CertificateTransfer in
theorem shuktaSubspaceDirectSum (h : A.HasUniformCertificateBound S B) (h' : A.HasUniformCertificateBound T B') : A.HasUniformCertificateBound (shuktaSubspaceDirectSum S T) (B + B') := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  obtain ⟨ν', _, U', otherStepWeights, hU', hL'⟩ := h'
  refine ⟨ν' ⊕ ν, inferInstance, Sum.elim U' U, Sum.elim otherStepWeights a₀, ?_, fun S' a' ↦ ?_⟩
  · simp_all
  · rw [box_subspace_sum_elim, weighted_step_sum_sum_elim, ← Sum.elim_zero_zero]
    refine ((((box_assoc_on_compatible_points.trans (hL _ _)).trans swap).trans (hL' _ _)).trans
      reverse_direct_sum_assoc).mono ?_
    linarith

theorem repeatShuktaSubspace (h : A.HasUniformCertificateBound S B) (n : ℕ) : A.HasUniformCertificateBound (repeatShuktaSubspace n S) (n * B) := by
  induction n with
  | zero =>
    simpa using empty _
  | succ n ih =>
    rw [← reindex_direct_sum_repeat_succ, Nat.cast_succ, add_one_mul, add_comm (_ * B)]
    exact (h.shuktaSubspaceDirectSum ih).reindexShuktaSubspace _

open CertificateTransfer RankedSubspaceSystem in
theorem integerMatrixSubspaceImage (h : A.HasUniformCertificateBound S B) {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    ∃ B', A.HasUniformCertificateBound (integerMatrixSubspaceImage g S) B' := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : κ × ι ↦ Real.log |(g p.1 p.2 : ℝ)|
  refine ⟨A.weightedRankEntropySum (Sum.elim U fun _ : κ ↦ ⊥) (Sum.elim (fun j ↦ a₀ j + r) 0) -
      (-matrixLogRowSupport g - r * subspaceRank S + (A.weightedRankEntropySum U a₀ - B) + r * subspaceRank (PolynomialFiltrations.coordinateProduct U)),
    ν ⊕ κ, inferInstance, Sum.elim U fun _ ↦ ⊥, Sum.elim (fun j ↦ a₀ j + r) 0, ?_,
    fun S' a' ↦ ?_⟩
  · rintro (j | j)
    exacts [hU j, A.bot_mem_generating_filtration_steps]
  rw [sub_sub_cancel, box_subspace_sum_elim, coordinate_product_bot]
  refine ((((((graphComparison (a := fun _ ↦ r) hg fun k i _ ↦ by simp_all).trans
    box_assoc_on_compatible_points).trans
    (shift (-r) (a' := Sum.elim 0 (Sum.elim (fun _ ↦ -r) fun m ↦ a' m - r)) ?_)).trans
    (hL _ _)).trans (shift r ?_)).trans reverse_direct_sum_assoc).mono (le_of_eq ?_)
  iterate 2 rintro (_ | _ | _) <;> simp [sub_eq_add_neg]
  simp [subspace_rank_direct_sum]
  ring

theorem bound (h : A.HasUniformCertificateBound S B) {V : μ → A.M.Sub Unit} (hV : ∀ j, V j ∈ A.generatingFiltrationSteps) {c : μ → ℝ} {X y}
    (hc : A.EliminationDerivation (ι ⊕ μ) (ArithmeticShukta.shuktaSubspaceDirectSum S (PolynomialFiltrations.coordinateProduct V)) (Sum.elim 0 c) 0 X y) :
    X ≠ ∞ ∧ X.toReal + y - A.weightedRankEntropySum V c ≤ B := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := hL (PolynomialFiltrations.coordinateProduct V) c X y hc
  rw [← box_subspace_sum_elim] at hc'
  obtain ⟨hSideCondition, hle⟩ := hc'.elim_defect_add_score_le_entropy (by simp_all)
  rw [weighted_step_sum_sum_elim] at hle
  have := ENNReal.toReal_mono hSideCondition hX
  grind

theorem projection_defect_lt_top_of_bound {Q : A.M.Sub (ι ⊕ κ)} (h : A.HasUniformCertificateBound Q B) : A.matrixDefectLogSumENNReal (leftBlockProjectionMatrix ι κ) Q ≠ ∞ := by
  obtain ⟨X₁, h₁⟩ := EliminationDerivation.constant_weight_rank_certificate (ArithmeticShukta.flat Q) 0
  obtain ⟨X₂, h₂⟩ := EliminationDerivation.constant_weight_rank_certificate (ArithmeticShukta.leftProjectionSubspace Q) 0
  obtain ⟨X, hX, hQ⟩ := h₁.of_flat_and_left_projection h₂
  rw [Sum.elim_zero_zero] at hQ
  exact ne_top_of_le_ne_top (h.bound (fun j : Empty ↦ j.elim) (hQ.of_reindexing (Equiv.sumEmpty (ι ⊕ κ) Empty).symm
    (reindexShuktaSubspace_symm_eq (reindex_direct_sum_empty (S := Q) (T := PolynomialFiltrations.coordinateProduct fun _ : Empty ↦ ⊥)))
    (b := Sum.elim 0 0) (by simp))).1
    ((le_add_self.trans le_self_add).trans hX)

end HasUniformCertificateBound

/-- Every generated subspace admits a bound witnessed by transfer to generating filtration steps in any direct sum. -/
theorem exists_transfer_bound_of_generated {S : A.M.Sub ι} (h : A.IsGeneratedSubspace S) : ∃ B, A.HasUniformCertificateBound S B :=
  isGeneratedSubspace_induction (P := fun _ _ S ↦ ∃ B, A.HasUniformCertificateBound S B) (fun _ hU ↦ ⟨_, HasUniformCertificateBound.add_degree_step hU⟩)
    (fun _ _ _ _ ⟨_, h⟩ ⟨_, h'⟩ ↦ ⟨_, h.shuktaSubspaceDirectSum h'⟩) (fun e _ _ ⟨B, h⟩ ↦ ⟨B, h.reindexShuktaSubspace e⟩)
    (fun _ _ _ hg ⟨_, h⟩ ↦ h.integerMatrixSubspaceImage hg) (fun _ _ ⟨B, h⟩ ↦ ⟨⟨B, h.flat⟩, ⟨B, h.leftProjectionSubspace⟩⟩) h

open Matrix in
theorem matrix_defect_le_graph_projection_defect [DecidableEq ι] t S :
    A.matrixDefectLogSumENNReal t S ≤ A.matrixDefectLogSumENNReal (leftBlockProjectionMatrix κ ι) (integerMatrixSubspaceImage (fromRows t (1 : Matrix ι ι ℤ)) S) := by
  have hs : fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) *
      fromRows t (1 : Matrix ι ι ℤ) = 1 := by
    simp [fromCols_mul_fromRows]
  refine ENNReal.tsum_le_tsum fun ℓ ↦ ?_
  gcongr
  have := A.localMatrixDefect_mul_le_add ℓ (leftBlockProjectionMatrix κ ι) (fromRows t 1) S
  rwa [leftBlockProj_mul_fromRows_one, A.localMatrixDefect_eq_zero_of_left_inv ℓ hs, add_zero] at this

end ArithmeticShukta
end Shukta
end
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace ArithmeticShukta
open SubspaceAlgebra
variable (A : ArithmeticShukta) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]


/-- A family of generating steps indexed by a finite ordinal bounds certificates uniformly over auxiliary direct summands. -/
def HasFinCertificateBound (S : A.M.Sub ι) (B : ℝ) :=
  A.HasUniformCertificateBound S B

/-- A generating-step extension witnesses a lower bound on the certificate value after subtracting the contribution of the added steps. -/
def HasCertificateLowerBound (S : A.M.Sub ι) (α s : ℝ) :=
  ∃ (n : ℕ) (U : Fin n → A.M.Sub Unit) (a : Fin n → ℝ) (X : ℝ≥0∞) (y : ℝ),
    (∀ j, U j ∈ A.generatingFiltrationSteps) ∧
    A.EliminationDerivation (ι ⊕ Fin n) (shuktaSubspaceDirectSum S (PolynomialFiltrations.coordinateProduct U)) (Sum.elim (fun _ ↦ α) a) 0 X y ∧
    (X = ∞ ∨ s ≤ X.toReal + y - A.weightedRankEntropySum U a)

variable {A}
/-- Builds a lower certificate bound from an arbitrarily indexed finite family of generating steps. -/
private theorem of_certificate_with_finite_family {S : A.M.Sub ι} {α s : ℝ} {U : μ → A.M.Sub Unit} {a : μ → ℝ} {X y}
    (hU : ∀ j, U j ∈ A.generatingFiltrationSteps)
    (hc : A.EliminationDerivation (ι ⊕ μ) (shuktaSubspaceDirectSum S (PolynomialFiltrations.coordinateProduct U)) (Sum.elim (fun _ ↦ α) a) 0 X y)
    (hs : X ≠ ∞ → s ≤ X.toReal + y - A.weightedRankEntropySum U a) : A.HasCertificateLowerBound S α s := by
  let e := Fintype.equivFin μ
  refine ⟨_, U ∘ e.symm, a ∘ e.symm, X, y, fun _ ↦ hU _, hc.of_reindexing ((Equiv.refl ι).sumCongr e)
    (by rw [reindex_direct_sum_sumCongr, reindexShuktaSubspace_refl, reindex_box_subspace_eq]) (by simp), ?_⟩
  grind [weighted_step_sum_reindex]

theorem exists_fin_bound_of_generated {S : A.M.Sub ι} (h : A.IsGeneratedSubspace S) : ∃ B, A.HasFinCertificateBound S B :=
  exists_transfer_bound_of_generated h

theorem HasFinCertificateBound.le {S : A.M.Sub ι} {B} (h : A.HasFinCertificateBound S B) (n : ℕ) {s}
    (hs : A.HasCertificateLowerBound (repeatShuktaSubspace n S) 0 s) : s ≤ n * B := by
  obtain ⟨m, U, a, X, y, hU, hc, hs⟩ := hs
  obtain ⟨hX, hb⟩ := ((h : A.HasUniformCertificateBound S B).repeatShuktaSubspace n).bound hU hc
  grind

open Matrix in
/-- Every integer matrix has finite logarithmic defect on a generated subspace. -/
theorem matrix_defect_lt_top_of_generated (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.IsGeneratedSubspace S) : A.matrixDefectLogSumENNReal t S ≠ ∞ := by
  classical
  obtain ⟨B, hB⟩ := exists_transfer_bound_of_generated h
  obtain ⟨B', hB'⟩ := hB.integerMatrixSubspaceImage (g := fromRows t 1) fun v w hvw ↦ by
    convert (congrArg (· ∘ Sum.inr) hvw) using 1 <;> exact (one_mulVec _).symm
  exact ne_top_of_le_ne_top hB'.projection_defect_lt_top_of_bound (matrix_defect_le_graph_projection_defect t S)

variable {α s s' : ℝ}
theorem HasCertificateLowerBound.mono {S : A.M.Sub ι} (h : A.HasCertificateLowerBound S α s) (hs : s' ≤ s) :
    A.HasCertificateLowerBound S α s' := by
  obtain ⟨n, U, a, X, y, hU, hc, h⟩ := h
  exact ⟨n, U, a, X, y, hU, hc, h.imp_right hs.trans⟩

theorem HasCertificateLowerBound.reindexShuktaSubspace {S : A.M.Sub ι} (h : A.HasCertificateLowerBound S α s) (e : ι ≃ κ) :
    A.HasCertificateLowerBound (reindexShuktaSubspace e S) α s := by
  obtain ⟨n, U, a, X, y, hU, hc, h⟩ := h
  exact ⟨n, U, a, X, y, hU, hc.of_reindexing (e.sumCongr (Equiv.refl _))
    (by rw [reindex_direct_sum_sumCongr, reindexShuktaSubspace_refl]) (by simp), h⟩

theorem HasCertificateLowerBound.constant_weight_rank_certificate (S : A.M.Sub ι) (α : ℝ) : A.HasCertificateLowerBound S α (α * RankedSubspaceSystem.subspaceRank S) := by
  obtain ⟨X, hc⟩ := EliminationDerivation.constant_weight_rank_certificate S α
  refine ⟨0, Fin.elim0, Fin.elim0, X, _, fun j ↦ j.elim0, hc.of_reindexing
    (Equiv.sumEmpty ι (Fin 0)).symm (reindexShuktaSubspace_symm_eq SubspaceAlgebra.reindex_direct_sum_empty) fun _ ↦ rfl, .inr ?_⟩
  rw [weighted_step_sum_is_empty]
  simp

open ENNReal in
theorem HasCertificateLowerBound.of_flat_and_left_projection {S} (h' : A.HasCertificateLowerBound (flat S) α s')
    (h : A.HasCertificateLowerBound (leftProjectionSubspace S) α s) :
    A.HasCertificateLowerBound S α (s + s' + (A.matrixDefectLogSumENNReal (leftBlockProjectionMatrix ι κ) S).toReal) := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨n', U', a', X', y', hU', hc', hs'⟩ := h'
  obtain ⟨X'', hX, hCombinedEstimate⟩ := EliminationDerivation.of_flat_projection_with_direct_sums hc' hc
  rw [← box_subspace_sum_elim, Sum.elim_lam_const_lam_const] at hCombinedEstimate
  refine of_certificate_with_finite_family (U := Sum.elim U U') (a := Sum.elim a a') (Sum.forall.2 ⟨hU, hU'⟩) hCombinedEstimate
    fun hfin ↦ ?_
  obtain ⟨h12, h0⟩ := add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  obtain ⟨h1, h2⟩ := add_ne_top.1 h12
  have := toReal_mono hfin hX
  rw [toReal_add h12 h0, toReal_add h1 h2] at this
  grind [weighted_step_sum_sum_elim]

open ENNReal in
theorem HasCertificateLowerBound.graphComparison {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S}
    {β : ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ α - β)
    (h : A.HasCertificateLowerBound (integerMatrixSubspaceImage g S) β s) :
    A.HasCertificateLowerBound S α (s + (A.matrixDefectLogSumENNReal g S).toReal - matrixLogRowSupport g) := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := EliminationDerivation.graphComparison (a := fun _ ↦ α) (b := fun _ ↦ β) hg hab hc
  refine of_certificate_with_finite_family (U := Sum.elim (fun _ : κ ↦ ⊥) U) (a := Sum.elim (fun _ ↦ β) a)
    (Sum.forall.2 ⟨fun _ ↦ A.bot_mem_generating_filtration_steps, hU⟩) (hc'.of_reindexing (Equiv.sumAssoc ι κ (Fin n))
      (by rw [reindex_direct_sum_assoc, box_subspace_sum_elim, coordinate_product_bot]) (by simp))
    fun hfin ↦ ?_
  obtain ⟨h0, h1⟩ := add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  have := toReal_mono hfin hX
  rw [toReal_add h0 h1] at this
  grind [weighted_step_sum_sum_elim, weighted_step_sum_bot]

theorem HasCertificateLowerBound.of_filtration_steps {S : A.M.Sub ι} {U : μ → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.generatingFiltrationSteps)
    (h : A.HasCertificateLowerBound (shuktaSubspaceDirectSum S (PolynomialFiltrations.coordinateProduct U)) α s) :
    A.HasCertificateLowerBound S α (s - A.weightedRankEntropySum U fun _ ↦ α) := by
  obtain ⟨n, V, a, X, y, hV, hc, hs⟩ := h
  refine of_certificate_with_finite_family (U := Sum.elim U V) (a := Sum.elim (fun _ ↦ α) a) (Sum.forall.2 ⟨hU, hV⟩)
    (hc.of_reindexing (Equiv.sumAssoc ι μ (Fin n)) (by rw [reindex_direct_sum_assoc, box_subspace_sum_elim])
      (by simp)) fun hfin ↦ ?_
  grind [weighted_step_sum_sum_elim]

end ArithmeticShukta
end Shukta
end
end
@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.SubspaceDegreeConstruction
open ArithmeticShukta

variable {A : ArithmeticShukta} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]


omit [Fintype κ] in
theorem action_reindexingPermutationMatrix (e : ι ≃ κ) x : generated_subspace_action W (reindexingPermutationMatrix R e) x = x ∘ e.symm := by
  funext k
  rw [generated_subspace_action_apply, Finset.sum_eq_single (e.symm k) (fun i _ hi ↦ ?_) (by simp)]
  · simp [reindexingPermutationMatrix]
  · simp [reindexingPermutationMatrix, show e i ≠ k from fun h ↦ hi (by aesop)]

omit [Fintype κ] [Fintype κ'] in
theorem generated_action_fromBlocks_apply (t : Matrix κ ι R) (t' : Matrix κ' ι' R) x :
    generated_subspace_action W (Matrix.fromBlocks t 0 0 t') x = Sum.elim (generated_subspace_action W t (x ∘ .inl)) (generated_subspace_action W t' (x ∘ .inr)) := by
  rw [Shukta.generated_action_fromBlocks_apply]
  aesop

theorem action_leftBlockProjectionMatrix x : generated_subspace_action W (castIntMatrix R (leftBlockProjectionMatrix ι κ)) x = x ∘ .inl := by
  funext i
  simp [generated_subspace_action_apply, leftBlockProjectionMatrix]

omit [Fintype ι] in
theorem action_rightBlockInclusionMatrix (x : κ → W) : generated_subspace_action W (castIntMatrix R (rightBlockInclusionMatrix ι κ)) x = Sum.elim (fun _ ↦ 0) x := by
  funext j
  rcases j with i | k
  · simp [generated_subspace_action_apply, rightBlockInclusionMatrix]
  · rw [generated_subspace_action_apply, Finset.sum_eq_single k (fun k' _ h ↦ by simp [rightBlockInclusionMatrix, Ne.symm h]) (by simp)]
    simp [rightBlockInclusionMatrix]

omit [Fintype ι] in
theorem subspace_ext_mem {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' :=
  by aesop

theorem mem_subspace_map {t : Matrix κ ι ℚ} {S : A.M.Sub ι} {y} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, generated_subspace_action A.M.W t x = y := Submodule.mem_map

private theorem mem_subspace_pullback {t : Matrix κ ι ℚ} {S : A.M.Sub κ} {y} :
    y ∈ (S.pullbackTensorValuation t).1 ↔ generated_subspace_action A.M.W t y ∈ S.1 := Submodule.mem_comap

private theorem mem_subspace_inf_iff {S S' : A.M.Sub ι} {y} : y ∈ (S ⊓ S').1 ↔ y ∈ S.1 ∧ y ∈ S'.1 := Iff.rfl

theorem mem_reindexShuktaSubspace_iff {e : ι ≃ κ} {S : A.M.Sub ι} {y} : y ∈ (reindexShuktaSubspace e S).1 ↔ y ∘ e ∈ S.1 := by
  simp [action_reindexingPermutationMatrix]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun h ↦ ⟨y ∘ e, h, by aesop⟩⟩
  convert hx using 1
  aesop

theorem mem_shuktaSubspaceDirectSum_iff {S : A.M.Sub ι} {S' : A.M.Sub κ} {y} :
    y ∈ (shuktaSubspaceDirectSum S S').1 ↔ y ∘ .inl ∈ S.1 ∧ y ∘ .inr ∈ S'.1 := Iff.rfl

theorem mem_flat_iff {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (flat S).1 ↔ Sum.elim (fun _ ↦ 0) y ∈ S.1 := by
  rw [flat, mem_subspace_pullback, action_rightBlockInclusionMatrix]

theorem mem_leftProjectionSubspace_iff {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (leftProjectionSubspace S).1 ↔ ∃ z, Sum.elim y z ∈ S.1 := by
  simp [action_leftBlockProjectionMatrix]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x ∘ .inr, by aesop⟩,
    fun ⟨z, hz⟩ ↦ ⟨_, hz, Sum.elim_comp_inl y z⟩⟩

omit [Fintype κ] in
theorem mem_iInf_subspace_iff [Finite κ] {S : κ → A.M.Sub ι} {y} : y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  classical
  have := Fintype.ofFinite κ
  refine ⟨fun h j ↦ (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h ↦ ?_⟩
  rw [← Finset.inf_univ_eq_iInf]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => trivial
  | insert j T _ ih => simp_all

theorem mem_coordinate_product_iff {U : ι → A.M.Sub Unit} {y} : y ∈ (PolynomialFiltrations.coordinateProduct U).1 ↔ ∀ j, (fun _ ↦ y j) ∈ (U j).1 := by
  classical
  rw [PolynomialFiltrations.coordinateProduct, mem_iInf_subspace_iff]
  refine forall_congr' fun j ↦ ?_
  change generated_subspace_action A.M.W _ y ∈ (U j).1 ↔ _
  convert Iff.rfl using 3
  change y j = ∑ i, (if i = j then (1 : ℚ) else 0) • y i
  simp

theorem reindexShuktaSubspace_refl (S : A.M.Sub ι) : reindexShuktaSubspace (.refl ι) S = S :=
  subspace_ext_mem fun y ↦ by rw [mem_reindexShuktaSubspace_iff]
                              rfl

theorem reindexShuktaSubspace_trans (e : ι ≃ κ) (f : κ ≃ μ) (S : A.M.Sub ι) : reindexShuktaSubspace f (reindexShuktaSubspace e S) = reindexShuktaSubspace (e.trans f) S :=
  subspace_ext_mem fun y ↦ by rw [mem_reindexShuktaSubspace_iff, mem_reindexShuktaSubspace_iff, mem_reindexShuktaSubspace_iff]
                              rfl




theorem reindex_direct_sum_empty_left [IsEmpty ι] (S : A.M.Sub ι) (S' : A.M.Sub κ) : reindexShuktaSubspace (.emptySum ι κ) (shuktaSubspaceDirectSum S S') = S' := by
  refine subspace_ext_mem fun y ↦ ?_
  rw [mem_reindexShuktaSubspace_iff, mem_shuktaSubspaceDirectSum_iff, show (y ∘ Equiv.emptySum ι κ) ∘ Sum.inl = 0 from funext fun i ↦ isEmptyElim i]
  aesop


open PolynomialFiltrations in
theorem box_subspace_sum_elim (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    coordinateProduct (Sum.elim U U') = shuktaSubspaceDirectSum (coordinateProduct U) (coordinateProduct U') :=
  subspace_ext_mem fun y ↦ by rw [mem_coordinate_product_iff, mem_shuktaSubspaceDirectSum_iff, mem_coordinate_product_iff, mem_coordinate_product_iff, Sum.forall]
                              rfl


theorem int_matrix_image_one [DecidableEq ι] (S : A.M.Sub ι) : integerMatrixSubspaceImage (1 : Matrix ι ι ℤ) S = S := by
  aesop

private theorem int_matrix_cast_smul_rat (q : ℤ) (t : Matrix κ ι ℤ) : castIntMatrix ℚ (q • t) = (q : ℚ) • castIntMatrix ℚ t := by
  aesop

theorem int_matrix_image_smul_of_ne_zero {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : integerMatrixSubspaceImage (q • t) S = integerMatrixSubspaceImage t S := by
  refine subspace_ext_mem fun y ↦ ?_
  simp only [mem_subspace_map, int_matrix_cast_smul_rat, generated_subspace_action_smul_apply]
  refine ⟨fun ⟨x, hx, h⟩ ↦ ⟨(q : ℚ) • x, S.1.smul_mem _ hx, by simp_all⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨(q : ℚ)⁻¹ • x, S.1.smul_mem _ hx, ?_⟩⟩
  simp_all

theorem image_submatrix_rows_eq_reindex (t : Matrix κ ι ℤ) (f : κ ≃ κ') (S : A.M.Sub ι) :
    integerMatrixSubspaceImage (t.submatrix f.symm id) S = reindexShuktaSubspace f (integerMatrixSubspaceImage t S) := by
  refine subspace_ext_mem fun y ↦ ?_
  rw [mem_reindexShuktaSubspace_iff, integerMatrixSubspaceImage, integerMatrixSubspaceImage, mem_subspace_map, mem_subspace_map]
  have hact (x : ι → A.M.W) : generated_subspace_action A.M.W (castIntMatrix ℚ (t.submatrix f.symm id)) x = generated_subspace_action A.M.W (castIntMatrix ℚ t) x ∘ f.symm :=
    rfl
  aesop

open Matrix in
theorem image_block_diagonal_direct_sum (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    integerMatrixSubspaceImage (fromBlocks t 0 0 t') (shuktaSubspaceDirectSum S S') = shuktaSubspaceDirectSum (integerMatrixSubspaceImage t S) (integerMatrixSubspaceImage t' S') := by
  refine subspace_ext_mem fun y ↦ ?_
  have hc : castIntMatrix ℚ (fromBlocks t 0 0 t') = fromBlocks (castIntMatrix ℚ t) 0 0 (castIntMatrix ℚ t') := by
    aesop
  simp [hc, mem_subspace_map, mem_shuktaSubspaceDirectSum_iff, generated_action_fromBlocks_apply]
  refine ⟨fun ⟨x, ⟨hx, hx'⟩, h⟩ ↦ ⟨⟨_, hx, by aesop⟩, _, hx', by aesop⟩, ?_⟩
  rintro ⟨⟨a, ha, hay⟩, b, hb, hby⟩
  refine ⟨Sum.elim a b, ⟨ha, hb⟩, funext fun k ↦ ?_⟩
  simp_all

theorem left_projection_reindex_direct_sum (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    leftProjectionSubspace (reindexShuktaSubspace (.sumSumSumComm ι κ ι' κ') (shuktaSubspaceDirectSum X Y)) = shuktaSubspaceDirectSum (leftProjectionSubspace X) (leftProjectionSubspace Y) := by
  refine subspace_ext_mem fun y ↦ ?_
  simp only [mem_leftProjectionSubspace_iff, mem_reindexShuktaSubspace_iff, mem_shuktaSubspaceDirectSum_iff]
  constructor
  · rintro ⟨z, hX, hY⟩
    refine ⟨⟨z ∘ .inl, ?_⟩, z ∘ .inr, ?_⟩
    exacts [by convert hX using 1
               aesop,
      by convert hY using 1
         aesop]
  · rintro ⟨⟨z, hz⟩, z', hz'⟩
    refine ⟨Sum.elim z z', ?_, ?_⟩
    exacts [by convert hz using 1
               aesop,
      by convert hz' using 1
         aesop]

theorem flat_reindex_direct_sum (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    flat (reindexShuktaSubspace (.sumSumSumComm ι κ ι' κ') (shuktaSubspaceDirectSum X Y)) = shuktaSubspaceDirectSum (flat X) (flat Y) := by
  refine subspace_ext_mem fun y ↦ ?_
  simp only [mem_flat_iff, mem_reindexShuktaSubspace_iff, mem_shuktaSubspaceDirectSum_iff]
  refine and_congr (iff_of_eq (congrArg (· ∈ X.1) ?_)) (iff_of_eq (congrArg (· ∈ Y.1) ?_)) <;>
    funext a <;> rcases a with a | a <;> rfl

theorem direct_sum_eq_inf_of_comaps (S : A.M.Sub ι) (S' : A.M.Sub κ) : shuktaSubspaceDirectSum S S' =
    S.pullbackTensorValuation (castIntMatrix ℚ (leftBlockProjectionMatrix ι κ)) ⊓ S'.pullbackTensorValuation (castIntMatrix ℚ (leftBlockProjectionMatrix κ ι) * reindexingPermutationMatrix ℚ (.sumComm ι κ)) := by
  refine subspace_ext_mem fun y ↦ ?_
  rw [mem_shuktaSubspaceDirectSum_iff, mem_subspace_inf_iff, mem_subspace_pullback, mem_subspace_pullback, Shukta.generated_subspace_action_mul, action_reindexingPermutationMatrix, action_leftBlockProjectionMatrix, action_leftBlockProjectionMatrix]
  rfl

theorem hom_app_direct_sum (φ : A.M.toSubspaceSystem.Hom A.M.toSubspaceSystem) S S' :
    φ.app (ι ⊕ κ) (shuktaSubspaceDirectSum S S') = shuktaSubspaceDirectSum (φ.app ι S) (φ.app κ S') := by
  rw [direct_sum_eq_inf_of_comaps, direct_sum_eq_inf_of_comaps, map_inf, φ.app_pullback_eq, φ.app_pullback_eq]

theorem defect_nonneg_of_generated (t : Matrix κ ι ℤ) {S} (h : A.IsGeneratedSubspace S) : 0 ≤ A.matrixDefectLogSum t S :=
  tsum_nonneg fun ℓ ↦ mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

theorem matrix_defect_log_sum_action g (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.matrixDefectLogSum t ((A.act.hom g).app ι S) = A.matrixDefectLogSum t S := by
  simp [matrixDefectLogSum, localMatrixDefectReal_eq_toReal, localMatrixDefect_act_invariant]

theorem matrix_defect_log_sum_reindex (e : ι ≃ ι') (f : κ ≃ κ') t S :
    A.matrixDefectLogSum (t.submatrix f.symm e.symm) (reindexShuktaSubspace e S) = A.matrixDefectLogSum t S := by
  simp [matrixDefectLogSum, localMatrixDefectReal_eq_toReal, localMatrixDefect_submatrix_reindex]

theorem matrix_defect_log_sum_block_diagonal (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) {S} {S'} (h : A.IsGeneratedSubspace S)
    (h' : A.IsGeneratedSubspace S') : A.matrixDefectLogSum (Matrix.fromBlocks t 0 0 t') (shuktaSubspaceDirectSum S S') = A.matrixDefectLogSum t S + A.matrixDefectLogSum t' S' := by
  have h₁ := matrix_defect_lt_top_of_generated t h
  have h₂ := matrix_defect_lt_top_of_generated t' h'
  rw [matrixDefectLogSum, matrixDefectLogSum, matrixDefectLogSum, ← (summable_log_mul_localMatrixDefect h₁).tsum_add (summable_log_mul_localMatrixDefect h₂)]
  refine tsum_congr fun ℓ ↦ ?_
  rw [localMatrixDefectReal_eq_toReal, localMatrixDefectReal_eq_toReal, localMatrixDefectReal_eq_toReal, localMatrixDefect_fromBlocks_diag,
    ENNReal.toReal_add (localMatrixDefect_ne_top_of_logSum ℓ h₁) (localMatrixDefect_ne_top_of_logSum ℓ h₂), mul_add]


/-- An injective integer matrix has an integer left inverse up to multiplication by its nonzero Gram determinant. -/
private theorem exists_scaled_left_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    ∃ s : Matrix ι κ ℤ, s * t = (t.transpose * t).det • (1 : Matrix ι ι ℤ) ∧ (t.transpose * t).det ≠ 0 := by
  refine ⟨(t.transpose * t).adjugate * t.transpose, by rw [Matrix.mul_assoc, Matrix.adjugate_mul], fun h0 ↦ ?_⟩
  obtain ⟨v, statusFlagWeight, hMatrixRelation⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have htv : t.mulVec v = 0 := by
    have h := congrArg (dotProduct v) hMatrixRelation
    rw [dotProduct_zero, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h
    simp_all
  exact statusFlagWeight (ht (by simp_all))

open RankedSubspaceSystem Matrix Submodule in
theorem rank_image_eq_of_int_matrix_injective {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) (S : A.M.Sub ι) :
    subspaceRank (integerMatrixSubspaceImage t S) = subspaceRank S := by
  classical
  obtain ⟨s, hst, hq⟩ := exists_scaled_left_inverse ht
  set q := (t.transpose * t).det
  have hinv : ((q : ℚ)⁻¹ • castIntMatrix ℚ s) * castIntMatrix ℚ t = 1 := by
    have h1 : castIntMatrix ℚ s * castIntMatrix ℚ t = (q : ℚ) • 1 := by
      ext i j
      simpa [mul_apply, one_apply] using congrArg (fun m ↦ (m i j : ℚ)) hst
    simp_all
  have hKernelCondition : (SubspaceSystem.Sub.pullbackTensorValuation (castIntMatrix ℚ t) ⊥ : A.M.Sub ι) = ⊥ := subspace_ext_mem fun x ↦ by
    refine ⟨fun h ↦ (mem_bot ℚ).2 ?_, fun h ↦ by simp_all⟩
    rw [← generated_subspace_action_one_apply (R := ℚ) x, ← hinv, Shukta.generated_subspace_action_mul, (mem_bot ℚ).1 h, map_zero]
  conv_rhs => rw [rank_eq_matrix_image_add_kernel (castIntMatrix ℚ t) S]
  rw [hKernelCondition, inf_bot_eq, subspace_rank_bot, add_zero]

open ENNReal in
theorem matrix_defect_log_sum_smul {q : ℕ} (hq : 1 ≤ q) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {S}
    (h : A.IsGeneratedSubspace S) : A.matrixDefectLogSum ((q : ℤ) • t) S = A.matrixDefectLogSum t S + RankedSubspaceSystem.subspaceRank S * Real.log q := by
  have h₁ := matrix_defect_lt_top_of_generated t h
  have h₂ := matrix_defect_lt_top_of_generated ((q : ℤ) • t) h
  have hpos : 0 ≤ RankedSubspaceSystem.subspaceRank (integerMatrixSubspaceImage t S) * Real.log |((q : ℤ) : ℝ)| :=
    mul_nonneg toReal_nonneg (Real.log_nonneg (by simp_all))
  rw [eq_of_dual_action_on_basis h₁, eq_of_dual_action_on_basis h₂, matrixDefectLogSum_smul_eq_add (by omega), toReal_add h₁ ofReal_ne_top,
    toReal_ofReal hpos, rank_image_eq_of_int_matrix_injective ht]
  simp

end Shukta.SubspaceDegreeConstruction
namespace Shukta.SubspaceDegreeConstruction
open ArithmeticShukta

structure EquivariantRankedObject (A : ArithmeticShukta) : Type 1 where
  ι : Type
  [fin : Fintype ι]
  S : A.M.Sub ι
  word : A.IsGeneratedSubspace S
attribute [instance] EquivariantRankedObject.fin

variable {A : ArithmeticShukta} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

instance instSetoidEquivariantRankedObject (A : ArithmeticShukta) : Setoid (EquivariantRankedObject A) where
  r x y := ∃ e : x.ι ≃ y.ι, reindexShuktaSubspace e x.S = y.S
  iseqv := {
    refl := fun x ↦ ⟨.refl _, reindexShuktaSubspace_refl _⟩
    symm := fun ⟨e, h⟩ ↦ ⟨e.symm, by rw [← h, reindexShuktaSubspace_trans, e.self_trans_symm, reindexShuktaSubspace_refl]⟩
    trans := fun ⟨e, h⟩ ⟨f, h'⟩ ↦ ⟨e.trans f, by rw [← reindexShuktaSubspace_trans, h, h']⟩ }

def ShiftedSystemIso (A : ArithmeticShukta) := Quotient (inferInstance : Setoid (EquivariantRankedObject A))

def inducedValuation (S : A.M.Sub ι) (h : A.IsGeneratedSubspace S) : ShiftedSystemIso A := Quotient.mk _ ⟨ι, S, h⟩

theorem quotient_proj_eq_iff_sub_mem_low {S : A.M.Sub ι} {S' : A.M.Sub κ} {h h'} :
    inducedValuation S h = inducedValuation S' h' ↔ ∃ e : ι ≃ κ, reindexShuktaSubspace e S = S' :=
  Quotient.eq

theorem subspace_class_reindex (e : ι ≃ κ) {S} (h : A.IsGeneratedSubspace S) (h') : inducedValuation (reindexShuktaSubspace e S) h' = inducedValuation S h :=
  (quotient_proj_eq_iff_sub_mem_low.2 ⟨e, rfl⟩).symm

theorem cls_eq_of_eventually_eq {S S' : A.M.Sub ι} (e : S = S') (h h') : inducedValuation S h = inducedValuation S' h' :=
  e ▸ rfl

@[elab_as_elim]
theorem ShiftedSystemIso.unitStep {P : ShiftedSystemIso A → Prop}
    (h : ∀ (ι : Type) [Fintype ι] (S : A.M.Sub ι) (h : A.IsGeneratedSubspace S), P (inducedValuation S h))
    (a : ShiftedSystemIso A) : P a :=
  Quotient.ind (fun x ↦ h _ _ x.word) a

theorem direct_sum_respects_reindex_equiv ⦃x x' : EquivariantRankedObject A⦄ (h : x ≈ x') ⦃y y' : EquivariantRankedObject A⦄ (h' : y ≈ y') :
    (⟨_, shuktaSubspaceDirectSum x.S y.S, isGeneratedSubspace_direct_sum x.word y.word⟩ : EquivariantRankedObject A) ≈
      ⟨_, shuktaSubspaceDirectSum x'.S y'.S, isGeneratedSubspace_direct_sum x'.word y'.word⟩ :=
  Exists.elim h fun e he ↦ Exists.elim h' fun f hf ↦ ⟨e.sumCongr f, SubspaceSystem.Sub.ext fun _ ↦ by
    simp only [mem_reindexShuktaSubspace_iff, SubspaceSystem.Sub.mem_subspace_direct_sum, ← he, ← hf]
    rfl⟩

instance instAddShiftedSystemIso : Add (ShiftedSystemIso A) :=
  ⟨Quotient.map₂ (fun x y ↦ ⟨_, shuktaSubspaceDirectSum x.S y.S, isGeneratedSubspace_direct_sum x.word y.word⟩) direct_sum_respects_reindex_equiv⟩
instance instZeroShiftedSystemIso : Zero (ShiftedSystemIso A) := ⟨inducedValuation (⊥ : A.M.Sub Empty) isGeneratedSubspace_bot⟩

theorem subspace_class_direct_sum {S : A.M.Sub ι} {S' : A.M.Sub κ} h h' (h'') :
    inducedValuation (shuktaSubspaceDirectSum S S') h'' = inducedValuation S h + inducedValuation S' h' := rfl

theorem ShiftedSystemIso.quotient_add_comm (a b : ShiftedSystemIso A) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun _ _ ↦
    quotient_proj_eq_iff_sub_mem_low.2 ⟨.sumComm _ _, SubspaceSystem.Sub.ext fun _ ↦ mem_reindexShuktaSubspace_iff.trans and_comm⟩

theorem ShiftedSystemIso.quotient_add_assoc (a b c : ShiftedSystemIso A) : a + b + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c fun _ _ _ ↦
    quotient_proj_eq_iff_sub_mem_low.2 ⟨.sumAssoc _ _ _, SubspaceSystem.Sub.ext fun _ ↦ mem_reindexShuktaSubspace_iff.trans and_assoc⟩

theorem subspace_class_add_of_is_empty [IsEmpty ι] {S : A.M.Sub ι} h (a : ShiftedSystemIso A) :
    inducedValuation S h + a = a :=
  Quotient.inductionOn a fun _ ↦ quotient_proj_eq_iff_sub_mem_low.2 ⟨.emptySum _ _, reindex_direct_sum_empty_left _ _⟩

open ShiftedSystemIso in
instance instAddCommMonoidShiftedSystemIso : AddCommMonoid (ShiftedSystemIso A) where
  add_assoc := quotient_add_assoc
  add_comm := quotient_add_comm
  zero_add := subspace_class_add_of_is_empty _
  add_zero a := (quotient_add_comm a 0).trans (subspace_class_add_of_is_empty _ a)
  nsmul := nsmulRec

theorem subspace_class_eq_zero_of_is_empty [IsEmpty ι] {S : A.M.Sub ι} (h : A.IsGeneratedSubspace S) : inducedValuation S h = 0 :=
  by simpa using subspace_class_add_of_is_empty h 0

theorem action_respects_reindex_equiv g ⦃x y : EquivariantRankedObject A⦄ (h : x ≈ y) :
    (⟨_, (A.act.hom g).app _ x.S, isGeneratedSubspace_act g x.word⟩ : EquivariantRankedObject A) ≈
      ⟨_, (A.act.hom g).app _ y.S, isGeneratedSubspace_act g y.word⟩ :=
  Exists.elim h fun e he ↦ ⟨e, by simp [← he, SubspaceSystem.Hom.app_map_eq]⟩

instance instSMulSubtypePermConfigSpaceRichIndexMemSubgroupFiniteRenamingGroupShiftedSystemIso : SMul (finiteRenamingGroup RichIndex) (ShiftedSystemIso A) :=
  ⟨fun g ↦ Quotient.map (fun x ↦ ⟨_, (A.act.hom g).app _ x.S, isGeneratedSubspace_act g x.word⟩) (action_respects_reindex_equiv g)⟩

theorem smul_subspace_class (g : finiteRenamingGroup RichIndex) {S} (h : A.IsGeneratedSubspace S) :
    g • inducedValuation S h = inducedValuation ((A.act.hom g).app ι S) (isGeneratedSubspace_act g h) := rfl

instance instMulActionSubtypePermConfigSpaceRichIndexMemSubgroupFiniteRenamingGroupShiftedSystemIso : MulAction (finiteRenamingGroup RichIndex) (ShiftedSystemIso A) where
  one_smul a := by
    induction a using ShiftedSystemIso.unitStep
    exact cls_eq_of_eventually_eq (A.act.one _ _) _ _
  mul_smul g h a := by
    induction a using ShiftedSystemIso.unitStep
    exact cls_eq_of_eventually_eq (A.act.mul g h _ _) _ _

theorem ShiftedSystemIso.subspace_class_smul_add (g : finiteRenamingGroup RichIndex) (a b : ShiftedSystemIso A) : g • (a + b) = g • a + g • b :=
  Quotient.inductionOn₂ a b fun _ _ ↦ cls_eq_of_eventually_eq (hom_app_direct_sum _ _ _) _ _

end Shukta.SubspaceDegreeConstruction
end
end
end
end
