module

public import RankedSubspace.ChainProjection
public import Filtration.Partition.QuantileGeometry
public import Filtration.Valued.ConvolutionMoments
public import Ultraproduct.RankedSystems
public import Filtration.Valued.SlopeMeasures
public import Filtration.Valued.OppositePairings
public import RankedSubspace.GradedSubquotients
public import RankedSubspace.ConstraintRealization
public import Filtration.Partition.EntropyInputs
public import Filtration.Geometry.CatZeroSpaces
public import Filtration.Valued.ConvolutionMetric
public import Ultraproduct.TightFiltrations
public import Filtration.Valued.MeasuredCells
public import Mathlib

/-! Controls chain-projection degree errors and proves product slope laws and convolution identities for independent sublattices. -/

section
@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.ChainProjection
open MetricCone MatrixFiltration RankedSubspaceSystem
universe u

section SupportShiftBounds
variable {L} [NormalizedCompleteValuedLattice L] {Z y : ValuedFiltration L} {ξ : ℝ}

theorem step_add_le_convolve_of_support (hy : y.HasPrimeSupportInClosedInterval ξ) b : Z.step (b + ξ) ≤ (Z ⊞₂ y).step b := by
  have h := ValuedFiltration.step_inf_le_box_step_add Z y (b + ξ) (-ξ)
  rwa [hy.low _ le_rfl, inf_top_eq, add_neg_cancel_right] at h

theorem convolve_step_le_sub_of_support (hy : y.HasPrimeSupportInClosedInterval ξ) b : (Z ⊞₂ y).step b ≤ Z.step (b - ξ) := by
  rw [Z.left (b - ξ), ValuedFiltration.filtration_box_step]
  refine le_iInf₂ fun c hc ↦ iInf₂_le_of_le (c + ξ) (mem_Iio.2 (by linarith [mem_Iio.1 hc])) (iSup_le fun a ↦ ?_)
  rcases le_or_gt c a with h | h
  · exact inf_le_left.trans (Z.anti h)
  · rw [hy.high _ (by linarith), inf_bot_eq]
    exact bot_le

private theorem step_div_le_smul_convolve_of_support {ϱ : ℝ≥0} (hShiftNonneg : ϱ ≠ 0) (hy : y.HasPrimeSupportInClosedInterval ξ) b :
    Z.step ((b + ξ) / ϱ) ≤ (ϱ • Z ⊞₂ y).step b :=
  ValuedFiltration.smul_filtration_step hShiftNonneg Z _ ▸ step_add_le_convolve_of_support hy b

private theorem smul_convolve_step_le_of_support {ϱ : ℝ≥0} (hShiftNonneg : ϱ ≠ 0) (hy : y.HasPrimeSupportInClosedInterval ξ) b :
    (ϱ • Z ⊞₂ y).step b ≤ Z.step ((b - ξ) / ϱ) :=
  ValuedFiltration.smul_filtration_step hShiftNonneg Z _ ▸ convolve_step_le_sub_of_support hy b

/-- Decrease in filtration step rank across a symmetric radius around a real threshold. -/
def stepRankOscillation (z : ValuedFiltration L) g r := val (z.step (g - r)) - val (z.step (g + r))

theorem stepRankOscillation_nonneg (z : ValuedFiltration L) g {r} (hr : 0 ≤ r) : 0 ≤ stepRankOscillation z g r :=
  sub_nonneg.2 (ValuedFiltration.val_le_val_of_le (z.anti (by linarith)))

theorem tendsto_stepRankOscillation_zero {z : ValuedFiltration L} {g} (hAtomlessLaw : z.slopeMeasure {g} = 0) : Tendsto (stepRankOscillation z g) (𝓝 0) (𝓝 0) := by
  have c := (ValuedFiltration.continuousAt_val_step_of_no_atom z hAtomlessLaw).tendsto
  have h := (c.comp ((continuous_sub_left g).tendsto' 0 g (sub_zero g))).sub
    (c.comp ((by fun_prop : Continuous (g + ·)).tendsto' 0 g (add_zero g)))
  rwa [sub_self] at h
end SupportShiftBounds

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} (C : M.FiniteSubspaceChain) {z : M.F} {g : Fin (C.n + 1) → ℝ}
  (hg : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step (g j)) {y : κ → M.F} {ξ : ℝ} (hy : ∀ i, (y i).HasPrimeSupportInClosedInterval ξ)
  {ϱ : ℝ≥0} (hShiftNonneg : ϱ ≠ 0)
include hg hy hShiftNonneg

omit [Fintype κ] in
theorem chain_node_comparable_outside_band {b : ℝ} j (eventually_preserved_condition : b ∉ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)) :
    (∀ i, C.c j ≤ (ϱ • z ⊞₂ y i).step b) ∨ ∀ i, (ϱ • z ⊞₂ y i).step b ≤ C.c j := by
  have pos : (0 : ℝ) < ϱ := by positivity
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at eventually_preserved_condition
  rcases hg j with h | h | h <;> rw [h]
  · exact .inr fun _ ↦ le_top
  · exact .inl fun _ ↦ bot_le
  · refine eventually_preserved_condition.imp (fun l i ↦ (z.anti ?_).trans (step_div_le_smul_convolve_of_support hShiftNonneg (hy i) b)) fun l i ↦ (smul_convolve_step_le_of_support hShiftNonneg (hy i) b).trans (z.anti ?_)
    · exact (div_le_iff₀ pos).2 (by linarith)
    · exact (le_div_iff₀ pos).2 (by linarith)

/-- Pointwise rank difference under chain projection is bounded by indicator-weighted step-rank oscillations. -/
theorem rank_diff_chainProj_le_sum_osc (statusFlagWeight : HasStdBasisCols v) (hξ : 0 ≤ ξ) (b : ℝ) :
    subspaceRank (matrixSpanSubspace v fun i ↦ (ϱ • z ⊞₂ y i).step b) - subspaceRank (matrixSpanSubspace v fun i ↦ C.associatedGradedSubspace Unit ((ϱ • z ⊞₂ y i).step b)) ≤
      ∑ j, (Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator (fun _ ↦ Fintype.card κ * stepRankOscillation z (g j) (2 * ξ / ϱ)) b := by
  have pos : (0 : ℝ) < ϱ := by positivity
  have term (j) : 0 ≤ (Fintype.card κ : ℝ) * stepRankOscillation z (g j) (2 * ξ / ϱ) :=
    mul_nonneg (Nat.cast_nonneg _) (stepRankOscillation_nonneg z _ (by positivity))
  by_cases tendsto_of_approximation : ∃ j, b ∈ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)
  · obtain ⟨j, hj⟩ := tendsto_of_approximation
    have cmp (k) : C.c k ≤ z.step ((b + ξ) / ϱ) ∨ z.step ((b + ξ) / ϱ) ≤ C.c k := by
      rcases hg k with h | h | h <;> rw [h]
      exacts [.inr le_top, .inl bot_le, (le_total _ (g k)).imp (z.anti ·) (z.anti ·)]
    refine (rank_matrixSpan_sub_chainProj_le statusFlagWeight C (fun i ↦ step_div_le_smul_convolve_of_support hShiftNonneg (hy i) b) (fun i ↦ smul_convolve_step_le_of_support hShiftNonneg (hy i) b) cmp).trans ?_
    refine le_trans ?_ (Finset.single_le_sum (fun k _ ↦ indicator_nonneg (fun _ _ ↦ term k) b) (Finset.mem_univ j))
    rw [indicator_of_mem hj]
    gcongr
    refine sub_le_sub (ValuedFiltration.val_le_val_of_le (z.anti ?_)) (ValuedFiltration.val_le_val_of_le (z.anti ?_))
    · rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.1]
    · rw [div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.2]
  · push Not at tendsto_of_approximation
    rw [rank_matrixSpan_chainProj_eq statusFlagWeight C fun k ↦ chain_node_comparable_outside_band C hg hy hShiftNonneg k (tendsto_of_approximation k), sub_self]
    exact Finset.sum_nonneg fun k _ ↦ indicator_nonneg (fun _ _ ↦ term k) b

/-- Integral degree loss under chain projection is bounded by the summed oscillation weights. -/
theorem degree_diff_chainProj_le_sum_osc (hm : M.totalValuation = 1) (statusFlagWeight : HasStdBasisCols v) (hξ : 0 ≤ ξ) :
    matrixFiltrationDegree v (fun i ↦ ϱ • z ⊞₂ y i) 0 - matrixFiltrationDegree v (fun i ↦ C.associatedGradedFiltration (ϱ • z ⊞₂ y i)) 0 ≤
      ∑ j, 2 * ξ * (Fintype.card κ * stepRankOscillation z (g j) (2 * ξ / ϱ)) := by
  have hm' : C.gradedTarget.totalValuation = 1 := by
    rw [← hm]
    show subspaceRank (⊤ : C.gradedTarget.Sub Unit) = subspaceRank (⊤ : M.Sub Unit)
    rw [← (C.exists_rank_preserving_graded_map Unit).choose_spec.2.1]
    exact (C.exists_rank_preserving_graded_map Unit).choose_spec.1 ⊤
  have I₁ := matrixFiltrationIntegrand_integrable hm statusFlagWeight (fun i ↦ ϱ • z ⊞₂ y i) 0
  have I₂ := matrixFiltrationIntegrand_integrable hm' statusFlagWeight (fun i ↦ C.associatedGradedFiltration (ϱ • z ⊞₂ y i)) 0
  have I₃ (j) : Integrable ((Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator
      fun _ ↦ (Fintype.card κ : ℝ) * stepRankOscillation z (g j) (2 * ξ / ϱ)) :=
    (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo
  rw [matrixFiltrationDegree, matrixFiltrationDegree, ← integral_sub I₁ I₂]
  refine (integral_mono (I₁.sub I₂) (integrable_finsetSum .univ fun j _ ↦ I₃ j) fun b ↦ ?_).trans_eq ?_
  · have := rank_diff_chainProj_le_sum_osc C hg hy hShiftNonneg statusFlagWeight hξ b
    simp only [matrixFiltrationIntegrand, Pi.sub_apply, Pi.zero_apply, sub_zero, sub_sub_sub_cancel_right]
    exact this
  rw [integral_finsetSum _ fun j _ ↦ I₃ j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
  ring

omit hg hy hShiftNonneg [Fintype ρ] [DecidableEq ρ] in
/-- The chain-projection degree error vanishes as the scaling of an atomless filtration tends to infinity. -/
theorem tendsto_chainProj_error_zero (hAtomlessLaw : ∀ a, z.slopeMeasure {a} = 0) :
    Tendsto (fun ϱ : ℝ≥0 ↦ ∑ j, 2 * ξ * (Fintype.card κ * stepRankOscillation z (g j) (2 * ξ / ϱ))) atTop (𝓝 0) := by
  have r : Tendsto (fun ϱ : ℝ≥0 ↦ 2 * ξ / (ϱ : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
  simpa using tendsto_finsetSum _ fun j _ ↦ (((tendsto_stepRankOscillation_zero (hAtomlessLaw (g j))).comp r).const_mul _).const_mul _

end Shukta.ChainProjection
end
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false
universe u

variable {K : Type} [Field K] {M : RankedSubspaceSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

open RankedSubspaceSystem in
private theorem rank_inf_chainProj_eq_of_comparable (C : M.FiniteSubspaceChain) S T (h : ∀ j, C.c j ≤ T ∨ T ≤ C.c j) :
    subspaceRank (C.associatedGradedSubspace Unit S ⊓ C.associatedGradedSubspace Unit T) = subspaceRank (S ⊓ T) := by
  refine Eq.trans ?_ (C.inducedRankedMorphism.preserves_subspace_rank Unit (S ⊓ T))
  show _ = subspaceRank (C.associatedGradedSubspace Unit (S ⊓ T))
  rw [← inf_idem (C.associatedGradedSubspace Unit (S ⊓ T)), C.rank_graded_inf_eq_sum_quotients, C.rank_graded_inf_eq_sum_quotients]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases h j.succ with l | l
  · rw [inf_idem, unit_projection_inf_of_lower_le _ (by rwa [SubspaceSystem.Sub.subspace_pow_unit_eq])]
  have z : ∀ U ≤ T, unitSubquotientProjection (C.successor_step_le_bound j) Unit U = ⊥ := fun U hU ↦
    le_bot_iff.1 (((unit_projection_le_iff_inf_le_sup _).2 (inf_le_left.trans (le_sup_of_le_right
      (by rw [SubspaceSystem.Sub.subspace_pow_unit_eq]; exact hU.trans l)))).trans (unit_subquotient_projection_bot _ Unit).le)
  rw [z T le_rfl, z _ inf_le_right, inf_bot_eq, inf_bot_eq]
open ValuedFiltration in
private theorem chainProj_innerProd_eq_of_comparable (C : M.FiniteSubspaceChain) x y (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    conePairing (C.associatedGradedFiltration x) (C.associatedGradedFiltration y) = conePairing x y := by
  rw [cone_pairing_eq_joint_moment, cone_pairing_eq_joint_moment, joint_slope_measure_eq_of_rectangle (C.associatedGradedFiltration x) (C.associatedGradedFiltration y) (μ := x.jointSlopeMeasure y) fun a b ↦ by
    rw [joint_slope_real_Ici_prod_Ici]; exact (rank_inf_chainProj_eq_of_comparable C _ _ (h · b)).symm]

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.totalValuation = 1) (statusFlagWeight : HasStdBasisCols v)
include hm statusFlagWeight
/-- Convolving every input filtration with a fixed filtration increases degree by at most card times its mean. -/
theorem degree_convolve_le_add_mean z (y : κ → M.F) β :
    matrixFiltrationDegree v (fun i ↦ z ⊞₂ y i) β ≤ matrixFiltrationDegree v y β + Fintype.card ρ * z.slopeMoment := by
  rw [matrixFiltrationDegree_eq_mean hm statusFlagWeight, matrixFiltrationDegree_eq_mean hm statusFlagWeight, ← ChainProjection.pow_filtration_mean_eq_card_mul, add_comm, ← ValuedFiltration.slope_moment_box_add]
  exact ValuedFiltration.slope_moment_mono (ChainProjection.matrixFiltration_convolve_step_le statusFlagWeight z y β)
/-- Applying a filtration contraction decreases the matrix-filtration degree. -/
theorem degree_map_le_of_contraction {M'} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') y β :
    matrixFiltrationDegree v (fun i ↦ d.actOnFiltration2 (y i)) β ≤ matrixFiltrationDegree v y β := by
  refine integral_mono (matrixFiltrationIntegrand_integrable (d.totalValuation.trans hm) statusFlagWeight _ β) (matrixFiltrationIntegrand_integrable hm statusFlagWeight y β) fun b ↦ ?_
  simp only [matrixFiltrationIntegrand, RankedSubspaceSystem.RankPreservingSubspaceMorphism.filtration_action_step2]
  exact sub_le_sub_right (ChainProjection.rank_matrixSpan_subspaceMap_le d _) _
private theorem degree_smul_convolve_le_of_mean_zero {z : M.F} (hz : z.slopeMoment = 0) y β (ϱ : ℝ≥0) :
    matrixFiltrationDegree v (fun i ↦ ϱ • z ⊞₂ y i) β ≤ matrixFiltrationDegree v y β := by
  simpa only [ValuedFiltration.slope_moment_smul, hz, mul_zero, add_zero] using degree_convolve_le_add_mean hm statusFlagWeight (ϱ • z) y β
/-- The degree under scaling and convolving with a zero-mean filtration is antitone in the scale parameter. -/
theorem degree_smul_convolve_antitone {z} (hz : z.slopeMoment = 0) (y : κ → M.F) (β : κ → ℝ) :
    Antitone fun ϱ : ℝ≥0 ↦ matrixFiltrationDegree v (fun i ↦ ϱ • z ⊞₂ y i) β := fun ϱ shiftLevelAlt h ↦ by
  have e : ∀ i, shiftLevelAlt • z ⊞₂ y i = (shiftLevelAlt - ϱ) • z ⊞₂ (ϱ • z ⊞₂ y i) := fun i ↦ by
    rw [cone_box_comm _ (ϱ • z ⊞₂ y i), cone_box_comm (ϱ • z), ValuedFiltration.convolution_smul_same_add, add_tsub_cancel_of_le h, cone_box_comm]
  simpa only [← e] using degree_smul_convolve_le_of_mean_zero hm statusFlagWeight hz (fun i ↦ ϱ • z ⊞₂ y i) β (shiftLevelAlt - ϱ)
open ValuedFiltration Finset in
/-- For large scaling of an atomless zero-mean filtration, the convolved degree is asymptotically bounded by the chain-projected degree. -/
theorem eventually_degree_convolve_le_proj {z : M.F} (hz : z.slopeMoment = 0) (hAtomlessLaw : ∀ a, z.slopeMeasure {a} = 0) (C : M.FiniteSubspaceChain)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) β :
    ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      matrixFiltrationDegree v (fun i ↦ ϱ • z ⊞₂ y i) β ≤ matrixFiltrationDegree v (fun i ↦ C.associatedGradedFiltration (y i)) β + ε := by
  have hm' := C.inducedRankedMorphism.totalValuation.trans hm
  suffices h : ∀ (w : κ → M.F), ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      matrixFiltrationDegree v (fun i ↦ ϱ • z ⊞₂ w i) 0 ≤ matrixFiltrationDegree v (fun i ↦ C.associatedGradedFiltration (w i)) 0 + ε by
    intro ε hε
    filter_upwards [h (fun i ↦ (y i).translateLevels (β i)) ε hε] with ϱ hShiftNonneg
    rw [matrixFiltrationDegree_eq_shifted_zero hm statusFlagWeight, matrixFiltrationDegree_eq_shifted_zero hm' statusFlagWeight]
    simp only [cone_box_comm (ϱ • z), ← translate_levels_box] at hShiftNonneg ⊢
    exact hShiftNonneg
  intro w ε hε
  have : ∀ j, ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step a := fun j ↦ by
    simpa only [exists_or, exists_const] using hC j
  choose g hg using this
  have hd : Tendsto (fun A : ℝ≥0 ↦ ∑ i, dist ((w i).truncateRange A) (w i)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum univ fun i _ ↦ (tendsto_truncate_range_atTop (w i)).dist (tendsto_const_nhds (x := w i))
  obtain ⟨A, hA⟩ := ((tendsto_order.1 hd).2 (ε / 3) (by positivity)).exists
  filter_upwards [eventually_ne_atTop 0,
    (tendsto_order.1 (ChainProjection.tendsto_chainProj_error_zero C (g := g) (ξ := A) (κ := κ) hAtomlessLaw)).2 (ε / 3) (by positivity)]
    with ϱ hShiftNonneg hl
  have cmp : ∀ j a, C.c j ≤ (ϱ • z).step a ∨ (ϱ • z).step a ≤ C.c j := fun j a ↦ by
    rw [smul_filtration_step hShiftNonneg]
    rcases hg j with h | h | h <;> rw [h]
    exacts [.inr le_top, .inl bot_le, (le_total (g j) (a / ϱ)).symm.imp (z.anti ·) (z.anti ·)]
  have e : ∀ u, C.associatedGradedFiltration (ϱ • z ⊞₂ u) = ϱ • C.associatedGradedFiltration z ⊞₂ C.associatedGradedFiltration u := fun u ↦ by
    rw [← C.induced_morphism_filtration_eq, C.inducedRankedMorphism.filtration_action_convolution (by rw [cone_pairing_comm, C.induced_morphism_filtration_eq, C.induced_morphism_filtration_eq, chainProj_innerProd_eq_of_comparable C u _ cmp, cone_pairing_comm]),
      C.inducedRankedMorphism.filtration_morphism_smul]; rfl
  have hFirstDerivedBound := degree_smul_convolve_le_of_mean_zero hm' statusFlagWeight (z := C.associatedGradedFiltration z) ((C.inducedRankedMorphism.morphism_filtration_first_moment z).trans hz)
    (fun i ↦ C.associatedGradedFiltration ((w i).truncateRange A)) 0 ϱ
  simp only [← e] at hFirstDerivedBound
  have e1 := (abs_sub_matrixFiltrationDegree_le hm statusFlagWeight (fun i ↦ ϱ • z ⊞₂ w i) (fun i ↦ ϱ • z ⊞₂ (w i).truncateRange A) 0).trans
    (sum_le_sum fun i _ ↦ (dist_box_le_sum_dist _ _ _ _).trans (by rw [dist_self, zero_add, dist_comm]))
  have e2 := (abs_sub_matrixFiltrationDegree_le hm' statusFlagWeight (fun i ↦ C.associatedGradedFiltration ((w i).truncateRange A)) (fun i ↦ C.associatedGradedFiltration (w i)) 0).trans
    (sum_le_sum fun i _ ↦ (C.inducedRankedMorphism.lipschitz_filtration_morphism.dist_le_mul _ _).trans (by rw [NNReal.coe_one, one_mul]))
  linarith [abs_le.1 e1, abs_le.1 e2, hFirstDerivedBound,
    ChainProjection.degree_diff_chainProj_le_sum_osc C hg (fun i ↦ bounded_support_truncate_range (w i) A) hShiftNonneg hm statusFlagWeight A.coe_nonneg]
end

end Shukta
end
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
namespace ValuedFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L]

/-- Extends a filtration step function to WithBot ℝ by sending bottom to the top lattice element. -/
def stepWithBot (x : ValuedFiltration L) (a : WithBot ℝ) : L := WithBot.recBotCoe ⊤ x.step a
@[simp] theorem stepWithBot_bot (x : ValuedFiltration L) : x.stepWithBot ⊥ = ⊤ := rfl
@[simp] theorem stepWithBot_coe (x : ValuedFiltration L) (a : ℝ) : x.stepWithBot a = x.step a := rfl
theorem stepWithBot_antitone (x : ValuedFiltration L) : Antitone x.stepWithBot := by
  intro a b h
  induction a <;> induction b <;> simp at h ⊢
  exact x.anti h

/-- Closed upper ray in ℝ indexed by an element of WithBot ℝ, equal to univ at bot. -/
def upperRayWithBot (a : WithBot ℝ) : Set ℝ := {t | a ≤ t}
@[simp] theorem upperRayWithBot_bot : upperRayWithBot ⊥ = univ := by ext; simp [upperRayWithBot]
@[simp] theorem upperRayWithBot_coe (a : ℝ) : upperRayWithBot a = Ici a := by ext; simp [upperRayWithBot]
theorem upperRayWithBot_max (a b : WithBot ℝ) : upperRayWithBot (max a b) = upperRayWithBot a ∩ upperRayWithBot b := by ext; simp [upperRayWithBot]
theorem upperRayWithBot_measurableSet (a : WithBot ℝ) : MeasurableSet (upperRayWithBot a) := by
  induction a <;> simp

/-- Pair of extended real thresholds in WithBot ℝ indexing planar upper boxes. -/
abbrev WithBotPair := WithBot ℝ × WithBot ℝ
def cat0_four_point_bound (p : WithBotPair) : Set (ℝ × ℝ) := upperRayWithBot p.1 ×ˢ upperRayWithBot p.2
def pairedMeet (x y : ValuedFiltration L) (p : WithBotPair) : L := x.stepWithBot p.1 ⊓ y.stepWithBot p.2

theorem upperBox_measurableSet (p : WithBotPair) : MeasurableSet (cat0_four_point_bound p) :=
  (upperRayWithBot_measurableSet _).prod (upperRayWithBot_measurableSet _)
theorem upperBox_sup_eq_inter (p q : WithBotPair) : cat0_four_point_bound (p ⊔ q) = cat0_four_point_bound p ∩ cat0_four_point_bound q := by
  rw [cat0_four_point_bound, cat0_four_point_bound, cat0_four_point_bound, prod_inter_prod, ← upperRayWithBot_max, ← upperRayWithBot_max]
  rfl
theorem joint_slope_real_Ici_pair (x y : ValuedFiltration L) (p : WithBotPair) : (jointSlopeMeasure x y).real (cat0_four_point_bound p) = val (pairedMeet x y p) := by
  obtain ⟨a, b⟩ := p
  induction a <;> induction b <;>
    simp [cat0_four_point_bound, pairedMeet, joint_slope_measure_real_univ, totalValuation, joint_slope_real_univ_prod_Ici, joint_slope_real_Ici_prod_univ, joint_slope_real_Ici_prod_Ici, -Ici_prod_Ici]

theorem sup_stepBox_inf_eq_prod (x y : ValuedFiltration L) (s t : Finset WithBotPair) :
    s.sup (pairedMeet x y) ⊓ t.sup (pairedMeet x y) = (s ×ˢ t).sup fun q ↦ pairedMeet x y (q.1 ⊔ q.2) :=
  inf_finset_sup_eq_sup_paired_max x.stepWithBot_antitone y.stepWithBot_antitone s t

open Finset in
private theorem sup_stepBox_inf_single (x y : ValuedFiltration L) {J : Type*} (s : Finset J) (p : J → WithBotPair) q :
    s.sup (fun j ↦ pairedMeet x y (p j)) ⊓ pairedMeet x y q = s.sup fun j ↦ pairedMeet x y (p j ⊔ q) := by
  classical
  simpa [sup_image, product_singleton, sup_map, Function.comp_def] using
    sup_stepBox_inf_eq_prod x y (s.image p) {q}

private theorem iUnion_upperBox_inter_eq_prod (s t : Finset WithBotPair) :
    (⋃ p ∈ s, cat0_four_point_bound p) ∩ (⋃ q ∈ t, cat0_four_point_bound q) = ⋃ r ∈ s ×ˢ t, cat0_four_point_bound (r.1 ⊔ r.2) := by
  ext z
  simp only [mem_inter_iff, mem_iUnion, Finset.mem_product, upperBox_sup_eq_inter, exists_prop, Prod.exists]
  aesop

/-- Valuation of a finite join of step intersections equals the joint filtration measure of the corresponding box union. -/
theorem val_sup_stepBox_eq_measure_iUnion (x y : ValuedFiltration L) {J : Type*} (s : Finset J) (p : J → WithBotPair) :
    val (s.sup fun j ↦ pairedMeet x y (p j)) = (jointSlopeMeasure x y).real (⋃ j ∈ s, cat0_four_point_bound (p j)) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp [NormalizedCompleteValuedLattice.val_bot]
  | insert k s hk ih =>
    have m := Finset.measurableSet_biUnion s fun j _ ↦ upperBox_measurableSet (p j)
    have h₁ := ContinuousValuedLattice.val_sup_add_val_inf (pairedMeet x y (p k)) (s.sup fun j ↦ pairedMeet x y (p j))
    have h₂ := measureReal_union_add_inter (μ := jointSlopeMeasure x y) (s := cat0_four_point_bound (p k)) m
      (measure_ne_top _ _) (measure_ne_top _ _)
    have h₃ := ih fun j ↦ p j ⊔ p k
    have e : cat0_four_point_bound (p k) ∩ ⋃ j ∈ s, cat0_four_point_bound (p j) = ⋃ j ∈ s, cat0_four_point_bound (p j ⊔ p k) := by
      simp only [inter_iUnion₂, upperBox_sup_eq_inter, inter_comm]
    rw [inf_comm, sup_stepBox_inf_single] at h₁
    rw [e, ← h₃, joint_slope_real_Ici_pair, ← ih p] at h₂
    rw [Finset.sup_insert, Finset.set_biUnion_insert]
    linarith

/-- Representation of a lattice element and planar set as a finite join/union of upper step boxes. -/
def StepBoxUnion (x y : ValuedFiltration L) (U : L) (A : Set (ℝ × ℝ)) : Prop :=
  ∃ s : Finset WithBotPair, U = s.sup (pairedMeet x y) ∧ A = ⋃ p ∈ s, cat0_four_point_bound p

namespace StepBoxUnion
variable {x y : ValuedFiltration L} {U V : L} {A B : Set (ℝ × ℝ)}
theorem bottomStep : StepBoxUnion x y ⊥ ∅ := ⟨∅, by simp, by simp⟩
theorem stepBoxUnion_single (p : WithBotPair) : StepBoxUnion x y (pairedMeet x y p) (cat0_four_point_bound p) := ⟨{p}, by simp, by simp⟩
theorem top : StepBoxUnion x y ⊤ univ := ⟨{(⊥, ⊥)}, by simp [pairedMeet], by simp [cat0_four_point_bound]⟩
theorem join_closed (h : StepBoxUnion x y U A) (h' : StepBoxUnion x y V B) : StepBoxUnion x y (U ⊔ V) (A ∪ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s ∪ t, Finset.sup_union.symm, (Finset.set_biUnion_union s t _).symm⟩
theorem meet_closed (h : StepBoxUnion x y U A) (h' : StepBoxUnion x y V B) : StepBoxUnion x y (U ⊓ V) (A ∩ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  refine ⟨(s ×ˢ t).image fun r ↦ r.1 ⊔ r.2, ?_, ?_⟩
  · rw [sup_stepBox_inf_eq_prod, Finset.sup_image]; rfl
  · rw [iUnion_upperBox_inter_eq_prod, Finset.set_biUnion_finset_image]
theorem stepBoxUnion_val_eq_measure (h : StepBoxUnion x y U A) : val U = (jointSlopeMeasure x y).real A := by
  obtain ⟨s, rfl, rfl⟩ := h
  simpa using val_sup_stepBox_eq_measure_iUnion x y s id
theorem stepBoxUnion_measurableSet (h : StepBoxUnion x y U A) : MeasurableSet A := by
  obtain ⟨s, -, rfl⟩ := h
  exact Finset.measurableSet_biUnion s fun p _ ↦ upperBox_measurableSet p
theorem stepBoxUnion_mem_sublattice (h : StepBoxUnion x y U A) {𝒜 : Sublattice L} (bot : ⊥ ∈ 𝒜) (top : ⊤ ∈ 𝒜) (hx : ∀ a, x.step a ∈ 𝒜)
    (hy : ∀ a, y.step a ∈ 𝒜) : U ∈ 𝒜 := by
  obtain ⟨s, rfl, -⟩ := h
  exact Finset.sup_induction (p := (· ∈ 𝒜)) bot (fun _ ha _ hb ↦ 𝒜.sup_mem ha hb)
    fun ⟨a, b⟩ _ ↦ 𝒜.inf_mem (by induction a <;> simp [top, hx]) (by induction b <;> simp [top, hy])
end StepBoxUnion

end ValuedFiltration
open MetricCone ContinuousValuedLattice ValuedFiltration

private theorem forall_le_inv_nat_iff_nonpos {a} : (∀ n : ℕ, a ≤ 1 / ((n : ℝ) + 1)) ↔ a ≤ 0 := by
  refine ⟨fun h ↦ le_of_not_gt fun ha ↦ ?_, fun h n ↦ h.trans Nat.one_div_pos_of_nat.le⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt ha
  linarith [h N]

private theorem exists_rat_le_add_gt {u v c : ℝ} (h : c < u + v) :
    ∃ a b : ℚ, (a : ℝ) ≤ u ∧ (b : ℝ) ≤ v ∧ c < a + b := by
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show u - (u + v - c) / 2 < u by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show v - (u + v - c) / 2 < v by linarith)
  exact ⟨a, b, ha'.le, hb'.le, by linarith⟩

private theorem jointMeasure_union_rays_eq_val_sup {L} [NormalizedCompleteValuedLattice L] (x y : ValuedFiltration L) a b :
    (jointSlopeMeasure x y).real (Ici a ×ˢ univ ∪ univ ×ˢ Ici b) = val (x.step a ⊔ y.step b) := by
  have e := measureReal_union_add_inter (μ := jointSlopeMeasure x y) (s := Ici a ×ˢ univ)
    (MeasurableSet.univ.prod (measurableSet_Ici (a := b)))
  rw [prod_inter_prod, inter_univ, univ_inter, joint_slope_real_Ici_prod_Ici, joint_slope_real_Ici_prod_univ, joint_slope_real_univ_prod_Ici] at e
  linarith [val_sup_add_val_inf (x.step a) (y.step b)]

private theorem rel_inf_add_rel_sup_le {L} [NormalizedCompleteValuedLattice L] (a b c : L) : rel (a ⊓ b) c + rel a (c ⊔ b) ≤ rel a c := by
  have m := val_sup_add_val_inf (a ⊓ b) (a ⊓ c)
  have le : a ⊓ b ⊔ a ⊓ c ≤ a ⊓ (c ⊔ b) :=
    sup_le (inf_le_inf_left _ le_sup_right) (inf_le_inf_left _ le_sup_left)
  rw [← inf_inf_distrib_left] at m
  simp only [rel, inf_assoc]
  linarith [ContinuousValuedLattice.val_le_val_of_le le]

theorem measureReal_le_iInter_of_le_anti {X} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {C : ℕ → Set X} (anti : Antitone C) (profile_measurable : ∀ n, MeasurableSet (C n)) {D : Set X}
    (h : ∀ n, ν.real D ≤ μ.real (C n)) : ν.real D ≤ μ.real (⋂ n, C n) :=
  ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iInter_atTop (fun n ↦ (profile_measurable n).nullMeasurableSet) anti
        ⟨0, measure_ne_top μ _⟩)) h

theorem measureReal_iUnion_le_of_finset {X J} [MeasurableSpace X] [Countable J] {μ : Measure X}
    [IsFiniteMeasure μ] {A : J → Set X} {c : ℝ} (h : ∀ s : Finset J, μ.real (⋃ j ∈ s, A j) ≤ c) :
    μ.real (⋃ j, A j) ≤ c := by
  rw [iUnion_eq_iUnion_finset]
  exact le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop fun _ _ h ↦ biUnion_subset_biUnion_left h)) h

open Prod in
/-- Two finite measures on ℝ² with matching marginals and dominated open-quadrant and union-ray tails are equal. -/
theorem measure_prod_eq_of_marginals_and_tails {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (fst : μ.map fst = ν.map fst) (snd : μ.map snd = ν.map snd)
    (hi : ∀ c c', ν.real (Ioi c ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ Ici c'))
    (hs : ∀ c c', ν.real (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c')) : μ = ν := by
  have m1 (a : ℝ) : μ.real (Ici a ×ˢ univ) = ν.real (Ici a ×ˢ univ) := by
    rw [prod_univ, ← map_measureReal_apply measurable_fst measurableSet_Ici, fst,
      map_measureReal_apply measurable_fst measurableSet_Ici]
  have hAuxiliaryIdentity (b : ℝ) : μ.real (univ ×ˢ Ici b) = ν.real (univ ×ˢ Ici b) := by
    rw [univ_prod, ← map_measureReal_apply measurable_snd measurableSet_Ici, snd,
      map_measureReal_apply measurable_snd measurableSet_Ici]
  have sh (a : ℝ) {m n : ℕ} (hmn : m ≤ n) : Ici (a - 1 / ((n : ℝ) + 1)) ⊆ Ici (a - 1 / ((m : ℝ) + 1)) :=
    Ici_subset_Ici.2 (sub_le_sub_left (Nat.one_div_le_one_div hmn) a)
  have low (a : ℝ) (n : ℕ) : Ici a ⊆ Ioi (a - 1 / ((n : ℝ) + 1)) :=
    Ici_subset_Ioi.2 (sub_lt_self a Nat.one_div_pos_of_nat)
  refine measure_eq_of_real_Ici_prod_Ici fun c c' ↦ le_antisymm ?_ ?_
  · have U : ν.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') := by
      convert measureReal_le_iInter_of_le_anti (μ := μ)
        (C := fun n : ℕ ↦ Ici (c - 1 / ((n : ℝ) + 1)) ×ˢ univ ∪ univ ×ˢ Ici (c' - 1 / ((n : ℝ) + 1)))
        (fun m n hmn ↦ union_subset_union (prod_mono (sh c hmn) subset_rfl) (prod_mono subset_rfl (sh c' hmn)))
        (fun n ↦ (measurableSet_Ici.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ici))
        fun n ↦ (measureReal_mono (union_subset_union (prod_mono (low c n) subset_rfl)
          (prod_mono subset_rfl (low c' n)))).trans (hs _ _) using 2
      ext p
      simp_rw [mem_iInter, mem_union, mem_prod, mem_Ici, mem_univ, and_true, true_and, sub_le_iff_le_add,
        ← sub_le_iff_le_add', ← min_le_iff, forall_le_inv_nat_iff_nonpos, min_le_iff, sub_nonpos]
    have hB : MeasurableSet (univ ×ˢ Ici c' : Set (ℝ × ℝ)) := MeasurableSet.univ.prod measurableSet_Ici
    have hUnionInterMu := measureReal_union_add_inter (μ := μ) (s := Ici c ×ˢ univ) hB
    have hUnionInterNu := measureReal_union_add_inter (μ := ν) (s := Ici c ×ˢ univ) hB
    rw [prod_inter_prod, inter_univ, univ_inter] at hUnionInterMu hUnionInterNu
    linarith [m1 c, hAuxiliaryIdentity c']
  · convert measureReal_le_iInter_of_le_anti (μ := μ)
      (C := fun n : ℕ ↦ Ici (c - 1 / ((n : ℝ) + 1)) ×ˢ Ici (c' - 1 / ((n : ℝ) + 1)))
      (fun m n hmn ↦ prod_mono (sh c hmn) (sh c' hmn)) (fun n ↦ measurableSet_Ici.prod measurableSet_Ici)
      fun n ↦ (measureReal_mono (prod_mono (low c n) (low c' n))).trans (hi _ _) using 2
    ext p
    simp_rw [mem_iInter, mem_prod, mem_Ici, forall_and, sub_le_iff_le_add, ← sub_le_iff_le_add',
      forall_le_inv_nat_iff_nonpos, sub_nonpos]

/-- Predicate stating that two bounded sublattices satisfy multiplicative valuation on all pairwise meets. -/
structure IndependentSublattices {L : Type*} [NormalizedCompleteValuedLattice L] (𝒜 ℬ : Sublattice L) : Prop where
  bot : ⊥ ∈ 𝒜
  top : ⊤ ∈ 𝒜
  bot' : ⊥ ∈ ℬ
  top' : ⊤ ∈ ℬ
  mul : ∀ U ∈ 𝒜, ∀ V ∈ ℬ, val (U ⊓ V) = val U * val V

namespace IndependentSublattices
variable {L : Type*} [NormalizedCompleteValuedLattice L] {𝒜 ℬ : Sublattice L} (h : IndependentSublattices 𝒜 ℬ)
include h

theorem indep_sublattice_sup_inf_le {U U' V} (hU : U ∈ 𝒜) (hU' : U' ∈ 𝒜) (hV : V ∈ ℬ) : (U ⊔ U') ⊓ V ≤ U ⊓ V ⊔ U' ⊓ V := by
  refine (eq_of_le_of_val_le (sup_le (inf_le_inf_right _ le_sup_left)
      (inf_le_inf_right _ le_sup_right)) ?_).ge
  have m1 := val_sup_add_val_inf (U ⊓ V) (U' ⊓ V)
  have hAuxiliaryIdentity := val_sup_add_val_inf U U'
  rw [← inf_inf_distrib_right, h.mul _ (𝒜.inf_mem hU hU') _ hV, h.mul _ hU _ hV, h.mul _ hU' _
      hV] at m1
  rw [h.mul _ (𝒜.sup_mem hU hU') _ hV]
  linear_combination val V * hAuxiliaryIdentity - m1

variable {y y' z z' : ValuedFiltration L} (hy : ∀ a, y.step a ∈ 𝒜) (hz : ∀ a, z.step a ∈ ℬ)
include hy hz

/-- Joint measure of two filtrations taking values in independent sublattices equals the product of their laws. -/
theorem jointMeasure_eq_prod_of_indep : jointSlopeMeasure y z = y.slopeMeasure.prod z.slopeMeasure :=
  joint_slope_measure_eq_of_rectangle y z (μ := y.slopeMeasure.prod z.slopeMeasure) fun a b ↦ by
    rw [measureReal_prod_prod, slope_measure_real_Ici, slope_measure_real_Ici, h.mul _ (hy a) _ (hz b)]

variable (hy' : ∀ a, y'.step a ∈ 𝒜) (hz' : ∀ a, z'.step a ∈ ℬ)
include hy' hz'

/-- Inductive measure-vs-relative-valuation bound for finite unions of product step boxes. -/
theorem prod_measure_box_diff_le_rel {J : Type*} (s : Finset J) {U V : J → L} {A B : J → Set (ℝ × ℝ)} (hU : ∀ j, StepBoxUnion y y' (U j) (A j))
    (hV : ∀ j, StepBoxUnion z z' (V j) (B j)) {W} (hW : ∀ j ∈ s, U j ⊓ V j ≤ W) {U₀ inclLattice exclLattice : L}
    {A₀ inclSet exclSet : Set (ℝ × ℝ)} (h₀ : StepBoxUnion y y' U₀ A₀) (hp : StepBoxUnion z z' inclLattice inclSet) (hm : StepBoxUnion z z' exclLattice exclSet)
    (hBaseInfLeTarget : U₀ ⊓ inclLattice ≤ W) :
    ((jointSlopeMeasure y y').prod (jointSlopeMeasure z z')).real ((A₀ ×ˢ univ ∪ ⋃ j ∈ s, A j ×ˢ B j) ∩ univ ×ˢ (inclSet \ exclSet)) ≤
      rel (W ⊓ inclLattice) exclLattice := by
  classical
  induction s using Finset.induction_on generalizing U₀ inclLattice exclLattice A₀ inclSet exclSet with
  | empty =>
    have hU₀ := h₀.stepBoxUnion_mem_sublattice h.bot h.top hy hy'
    have d : (jointSlopeMeasure z z').real (inclSet \ exclSet) = val inclLattice - val (inclLattice ⊓ exclLattice) := by
      rw [hp.stepBoxUnion_val_eq_measure, (hp.meet_closed hm).stepBoxUnion_val_eq_measure]
      linarith [measureReal_inter_add_sdiff (μ := jointSlopeMeasure z z') (s := inclSet) hm.stepBoxUnion_measurableSet]
    have r := rel_le_rel_of_left_le (le_inf hBaseInfLeTarget inf_le_right : U₀ ⊓ inclLattice ≤ W ⊓ inclLattice) exclLattice
    rw [rel, inf_assoc, h.mul _ hU₀ _ (hp.stepBoxUnion_mem_sublattice h.bot' h.top' hz hz'),
      h.mul _ hU₀ _ ((hp.meet_closed hm).stepBoxUnion_mem_sublattice h.bot' h.top' hz hz')] at r
    rw [show (⋃ j ∈ (∅ : Finset J), A j ×ˢ B j) = ∅ by simp, union_empty, prod_inter_prod, inter_univ,
      univ_inter, measureReal_prod_prod, d, ← h₀.stepBoxUnion_val_eq_measure, mul_sub]
    exact r
  | insert k s hk ih =>
    have hs := fun j hj ↦ hW j (Finset.mem_insert_of_mem hj)
    have finite_alphabet_instance := ih (hW := hs) (h₀ := h₀.join_closed (hU k)) (hp := hp.meet_closed (hV k)) (hm := hm)
      (hBaseInfLeTarget := (h.indep_sublattice_sup_inf_le (h₀.stepBoxUnion_mem_sublattice h.bot h.top hy hy') ((hU k).stepBoxUnion_mem_sublattice h.bot h.top hy hy')
        ((hp.meet_closed (hV k)).stepBoxUnion_mem_sublattice h.bot' h.top' hz hz')).trans (sup_le
            ((inf_le_inf_left _ inf_le_left).trans hBaseInfLeTarget)
        ((inf_le_inf_left _ inf_le_right).trans (hW k (Finset.mem_insert_self k s)))))
    have alphabet_auxiliary_instance := ih (hW := hs) (h₀ := h₀) (hp := hp) (hm := hm.join_closed (hV k)) (hBaseInfLeTarget := hBaseInfLeTarget)
    rw [← inf_assoc] at finite_alphabet_instance
    refine le_of_eq_of_le (measureReal_inter_add_sdiff (t := univ ×ˢ B k)
      (MeasurableSet.univ.prod (hV k).stepBoxUnion_measurableSet) (measure_ne_top _ _)).symm
      ((add_le_add (le_of_eq_of_le ?_ finite_alphabet_instance) (le_of_eq_of_le ?_ alphabet_auxiliary_instance)).trans (rel_inf_add_rel_sup_le _ _ _))
    all_goals
      congr 1
      ext ⟨u, v⟩
      simp
      tauto

theorem prod_measure_countable_boxes_le {J : Type*} [Countable J] (p q : J → WithBotPair) {W : L}
    (hW : ∀ j, pairedMeet y y' (p j) ⊓ pairedMeet z z' (q j) ≤ W) :
    ((jointSlopeMeasure y y').prod (jointSlopeMeasure z z')).real (⋃ j, cat0_four_point_bound (p j) ×ˢ cat0_four_point_bound (q j)) ≤ val W := by
  refine measureReal_iUnion_le_of_finset fun s ↦ ?_
  have := h.prod_measure_box_diff_le_rel hy hz hy' hz' s (A := fun j ↦ cat0_four_point_bound (p j)) (B := fun j ↦ cat0_four_point_bound (q j))
    (hU := fun j ↦ StepBoxUnion.stepBoxUnion_single (p j)) (hV := fun j ↦ StepBoxUnion.stepBoxUnion_single (q j))
        (hW := fun j _ ↦ hW j)
    (h₀ := StepBoxUnion.bottomStep) (hp := StepBoxUnion.top) (hm := StepBoxUnion.bottomStep) (hBaseInfLeTarget := inf_le_left.trans bot_le)
  simpa [rel, NormalizedCompleteValuedLattice.val_bot] using this

theorem prod_measure_add_preimage_Ioi_le (c c' : ℝ) :
    ((jointSlopeMeasure y y').prod (jointSlopeMeasure z z')).real ((fun r ↦ r.1 + r.2) ⁻¹' Ioi c ×ˢ Ioi c') ≤
      val ((y ⊞₂ z).step c ⊓ (y' ⊞₂ z').step c') := by
  refine (measureReal_mono ?_).trans (h.prod_measure_countable_boxes_le hy hz hy' hz'
    (J := {r : ℚ × ℚ × ℚ × ℚ // c < r.1 + r.2.2.1 ∧ c' < r.2.1 + r.2.2.2})
    (fun j ↦ (((j.1.1 : ℝ) : WithBot ℝ), ((j.1.2.1 : ℝ) : WithBot ℝ)))
    (fun j ↦ (((j.1.2.2.1 : ℝ) : WithBot ℝ), ((j.1.2.2.2 : ℝ) : WithBot ℝ))) fun j ↦ ?_)
  · intro r hr
    simp at hr
    obtain ⟨a, b, ha, hb, hab⟩ := exists_rat_le_add_gt hr.1
    obtain ⟨a', b', ha', hb', hab'⟩ := exists_rat_le_add_gt hr.2
    exact mem_iUnion.2 ⟨⟨(a, a', b, b'), by exact_mod_cast hab, by exact_mod_cast hab'⟩,
      by simp [cat0_four_point_bound, Prod.le_def, ha, ha', hb, hb']⟩
  · obtain ⟨⟨a, a', b, b'⟩, hab, hab'⟩ := j
    simp only [pairedMeet, stepWithBot_coe]
    exact le_inf ((inf_le_inf inf_le_left inf_le_left).trans
        ((step_inf_le_box_step_add y z _ _).trans ((y ⊞₂ z).anti (by exact_mod_cast hab.le))))
      ((inf_le_inf inf_le_right inf_le_right).trans
        ((step_inf_le_box_step_add y' z' _ _).trans ((y' ⊞₂ z').anti (by exact_mod_cast hab'.le))))

theorem prod_measure_add_preimage_union_le (c c' : ℝ) :
    ((jointSlopeMeasure y y').prod (jointSlopeMeasure z z')).real ((fun r ↦ r.1 + r.2) ⁻¹' (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c')) ≤
      val ((y ⊞₂ z).step c ⊔ (y' ⊞₂ z').step c') := by
  refine (measureReal_mono ?_).trans (h.prod_measure_countable_boxes_le hy hz hy' hz'
    (J := {r : ℚ × ℚ // c < r.1 + r.2} ⊕ {r : ℚ × ℚ // c' < r.1 + r.2})
    (Sum.elim (fun r ↦ (((r.1.1 : ℝ) : WithBot ℝ), ⊥)) fun r ↦ (⊥, ((r.1.1 : ℝ) : WithBot ℝ)))
    (Sum.elim (fun r ↦ (((r.1.2 : ℝ) : WithBot ℝ), ⊥)) fun r ↦ (⊥, ((r.1.2 : ℝ) : WithBot ℝ)))
    fun j ↦ ?_)
  · intro r hr
    simp at hr
    rcases hr with hr | hr
    · obtain ⟨a, b, ha, hb, hab⟩ := exists_rat_le_add_gt hr
      exact mem_iUnion.2 ⟨.inl ⟨(a, b), by exact_mod_cast hab⟩, by simp [cat0_four_point_bound, ha, hb]⟩
    · obtain ⟨a, b, ha, hb, hab⟩ := exists_rat_le_add_gt hr
      exact mem_iUnion.2 ⟨.inr ⟨(a, b), by exact_mod_cast hab⟩, by simp [cat0_four_point_bound, ha, hb]⟩
  · rcases j with ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩
    · simp [pairedMeet]
      exact le_sup_of_le_left ((step_inf_le_box_step_add y z _ _).trans
          ((y ⊞₂ z).anti (by exact_mod_cast hab.le)))
    · simp [pairedMeet]
      exact le_sup_of_le_right ((step_inf_le_box_step_add y' z' _ _).trans
          ((y' ⊞₂ z').anti (by exact_mod_cast hab.le)))

open Measure in
theorem joint_measure_convolution_compat : jointSlopeMeasure (y ⊞₂ z) (y' ⊞₂ z') = ((jointSlopeMeasure y y').prod (jointSlopeMeasure z z')).map fun r ↦ r.1 + r.2 := by
  have hS : Measurable fun r : (ℝ × ℝ) × (ℝ × ℝ) ↦ r.1 + r.2 := by fun_prop
  have hA : Measurable fun r : ℝ × ℝ ↦ r.1 + r.2 := by fun_prop
  refine measure_prod_eq_of_marginals_and_tails ?_ ?_ (fun c c' ↦ ?_) fun c c' ↦ ?_
  · rw [map_map measurable_fst hS, joint_slope_fst_map_eq_slope_measure, slope_measure_box_eq_map_add, h.jointMeasure_eq_prod_of_indep hy hz,
        ← joint_slope_fst_map_eq_slope_measure y y',
      ← joint_slope_fst_map_eq_slope_measure z z', map_prod_map _ _ measurable_fst measurable_fst,
      map_map hA (measurable_fst.prodMap measurable_fst)]
    rfl
  · rw [map_map measurable_snd hS, joint_slope_snd_map_eq_slope_measure, slope_measure_box_eq_map_add, h.jointMeasure_eq_prod_of_indep hy' hz',
        ← joint_slope_snd_map_eq_slope_measure y y',
      ← joint_slope_snd_map_eq_slope_measure z z', map_prod_map _ _ measurable_snd measurable_snd,
      map_map hA (measurable_snd.prodMap measurable_snd)]
    rfl
  · rw [map_measureReal_apply hS (measurableSet_Ioi.prod measurableSet_Ioi), joint_slope_real_Ici_prod_Ici]
    exact h.prod_measure_add_preimage_Ioi_le hy hz hy' hz' c c'
  · rw [map_measureReal_apply hS ((measurableSet_Ioi.prod MeasurableSet.univ).union
      (MeasurableSet.univ.prod measurableSet_Ioi)), jointMeasure_union_rays_eq_val_sup]
    exact h.prod_measure_add_preimage_union_le hy hz hy' hz' c c'

/-- Pythagorean identity for the filtration distance of lattice convolutions across independent sublattices. -/
theorem dist_sq_convolve_eq_add_of_indep (hm : totalValuation L = 1) (h0 : y.slopeMoment = y'.slopeMoment) :
    dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 := by
  have one (x x' : ValuedFiltration L) : Integrable (fun p : ℝ × ℝ ↦ p.1 - p.2) (jointSlopeMeasure x x') :=
    ((memLp_fst_joint_slope_measure x x').sub (memLp_snd_joint_slope_measure x x')).integrable one_le_two
  have sq (x x' : ValuedFiltration L) : Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) (jointSlopeMeasure x x') :=
    ((memLp_fst_joint_slope_measure x x').sub (memLp_snd_joint_slope_measure x x')).integrable_sq
  have e (x : ValuedFiltration L) (g : ℝ × ℝ → ℝ) (hg : Measurable g) (hx : (jointSlopeMeasure y y').map g = x.slopeMeasure) :
      ∫ p, g p ∂jointSlopeMeasure y y' = x.slopeMoment := by
    rw [slopeMoment, ← hx, integral_map (f := fun a : ℝ ↦ a) hg.aemeasurable
      continuous_id.aestronglyMeasurable]
  have zero : ∫ p : ℝ × ℝ, p.1 - p.2 ∂jointSlopeMeasure y y' = 0 := by
    rw [integral_sub ((memLp_fst_joint_slope_measure y y').integrable one_le_two) ((memLp_snd_joint_slope_measure y y').integrable one_le_two),
      e y _ measurable_fst (joint_slope_fst_map_eq_slope_measure y y'), e y' _ measurable_snd (joint_slope_snd_map_eq_slope_measure y y'), h0, sub_self]
  simp only [dist_sq_eq_slope_difference_moment]
  rw [h.joint_measure_convolution_compat hy hz hy' hz', integral_map (by fun_prop) (by fun_prop)]
  simp_rw [Prod.fst_add, Prod.snd_add, add_sub_add_comm, add_sq', mul_assoc]
  rw [integral_add ?_ (((one y y').mul_prod (one z z')).const_mul 2),
    integral_add ((sq y y').comp_fst _) ((sq z z').comp_snd _),
    integral_const_mul, integral_prod_mul (fun p : ℝ × ℝ ↦ p.1 - p.2) (fun p : ℝ × ℝ ↦ p.1 - p.2), zero,
    integral_fun_fst (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2), integral_fun_snd (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2),
    joint_slope_measure_real_univ, joint_slope_measure_real_univ, hm]
  · simp
  · exact ((sq y y').comp_fst _).add ((sq z z').comp_snd _)
end IndependentSublattices

end Shukta
end
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta.RankedSubspaceSystem
open MetricCone
universe u
variable {R : Type} [CommRing R]

section Isometric
variable {M N : RankedSubspaceSystem.{u} R} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem) {ι : Type} [Fintype ι]

open ContinuousValuedLattice in
theorem isometric_hom_rel_eq (h : ∀ A : M.Sub ι, subspaceRank (M := N) (φ.app ι A) = subspaceRank A) (A B : M.Sub ι) :
    valuationDistance (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = valuationDistance A B := by
  unfold valuationDistance
  rw [← SupHomClass.map_sup, ← InfHomClass.map_inf, lattice_val_eq_subspace_rank, lattice_val_eq_subspace_rank, h, h,
    lattice_val_eq_subspace_rank, lattice_val_eq_subspace_rank]

theorem isometric_hom_le_iff (h : ∀ A : M.Sub ι, subspaceRank (M := N) (φ.app ι A) = subspaceRank A) :
    Function.Injective (φ.app ι) := fun A B e ↦
  ContinuousValuedLattice.eq_of_valuation_distance_eq_zero (by rw [← isometric_hom_rel_eq φ h, e, ContinuousValuedLattice.valuation_distance_self])

theorem hom_map_iSup_eq {J : Type} [Fintype J] (A : J → M.Sub ι) :
    φ.app ι (⨆ i, A i : M.Sub ι) = (⨆ i, φ.app ι (A i) : N.Sub ι) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup, map_finset_sup]
  rfl


variable (h : ∀ A : M.Sub Unit, subspaceRank (M := N) (φ.app Unit A) = subspaceRank A)

theorem isometric_hom_map_innerProd_eq x y : conePairing (mapFiltration φ h x) (mapFiltration φ h y) = conePairing x y := map_filtration_pairing φ h x y

theorem isometric_hom_map_mean_eq x : (mapFiltration φ h x).slopeMoment = x.slopeMoment := by
  simp only [ValuedFiltration.slopeMoment, map_filtration_slope_measure]

open ValuedFiltration in
theorem isometric_hom_orthog_iff {x y} : IsOppositeFiltration (mapFiltration φ h x) (mapFiltration φ h y) ↔ IsOppositeFiltration x y := by
  unfold IsOppositeFiltration
  rw [← map_filtration_convolution, ← map_filtration_zero φ h]
  exact (isometry_map_filtration φ h).injective.eq_iff

open ValuedFiltration in
private theorem isometric_hom_step_filtration (S : M.Sub Unit) : unitStep (φ.app Unit S) = mapFiltration φ h (unitStep S) :=
  by unfold mapFiltration; rw [map_valuation_preserving_unit_step]; rfl

open ValuedFiltration in
theorem isometric_hom_preserves_convolution {n n' x : M.F} (o : IsOppositeFiltration n n') (k : IsSplitAlongFiltration n n' x) :
    IsSplitAlongFiltration (mapFiltration φ h n) (mapFiltration φ h n') (mapFiltration φ h x) := by
  intro a
  have hStepMemTarget := k a
  unfold IsSplitElement at hStepMemTarget ⊢
  rw [map_filtration_step, isometric_hom_step_filtration φ h, isometric_hom_map_innerProd_eq, isometric_hom_map_innerProd_eq]
  exact hStepMemTarget

theorem exists_preimage_filtration_of_steps {y : N.F} (hy : ∀ a, y.step a ∈ range (φ.app Unit)) :
    ∃ x : M.F, mapFiltration φ h x = y := by
  set e := φ.app Unit
  choose g hg using hy
  have inj := isometric_hom_le_iff φ h
  have hle : ∀ A B, e A ≤ e B → A ≤ B := fun A B hAB ↦
    inf_eq_left.mp (inj (by rw [InfHomClass.map_inf, inf_eq_left.mpr hAB]))
  have statusFlagWeight : ∀ a, val (g a) = val (y.step a) := fun a ↦ by
    rw [← hg a, lattice_val_eq_subspace_rank, lattice_val_eq_subspace_rank, h]
  have hm : Shukta.totalValuation (M.Sub Unit) = Shukta.totalValuation (N.Sub Unit) := by
    unfold Shukta.totalValuation
    rw [lattice_val_eq_subspace_rank, lattice_val_eq_subspace_rank, ← h, TopHomClass.map_top]
  have hs : IsValuedFiltration g :=
    { anti := fun a b hab ↦ hle _ _ (by rw [hg, hg]; exact y.anti hab)
      left := fun a ↦ le_antisymm
        (le_iInf₂ fun b hb ↦ hle _ _ (by rw [hg, hg]; exact y.anti hb.le))
        (hle _ _ (by
          rw [hg a, y.left a]
          exact le_iInf₂ fun b hb ↦ by rw [← hg b]; exact OrderHomClass.mono e (iInf₂_le b hb)))
      top := eq_top_iff.mpr (hle _ _ (by
        rw [TopHomClass.map_top, ← y.top]
        exact iSup_le fun a ↦ by rw [← hg a]; exact OrderHomClass.mono e (le_iSup g a)))
      bot := eq_bot_iff.mpr (hle _ _ (by
        rw [BotHomClass.map_bot, ← y.bot]
        exact le_iInf fun a ↦ by rw [← hg a]; exact OrderHomClass.mono e (iInf_le g a)))
      integrable_pos_valuation_tail := by simp only [statusFlagWeight]; exact y.integrable_pos_valuation_tail
      integrable_neg_valuation_deficit := by simp only [statusFlagWeight, hm]; exact y.integrable_neg_valuation_deficit }
  exact ⟨ValuedFiltration.ofSubspaceFamily g hs, ValuedFiltration.ext (funext fun a ↦ by rw [map_filtration_step]; exact hg a)⟩
end Isometric

section Gen
variable (M : RankedSubspaceSystem.{u} R) (𝒰 : Set (M.Sub Unit)) {ι : Type} [hι : Fintype ι]

theorem gen_subspace_rank_eq (A : (M.gen 𝒰).Sub ι) : subspaceRank (M := M) ((M.generatedSubsystemInclusion 𝒰).app ι A) = subspaceRank A := rfl

theorem mem_range_gen_incl_iff {A : M.Sub ι} :
    A ∈ range ((M.generatedSubsystemInclusion 𝒰).app ι) ↔ A ∈ M.generatedSubspaceClosure 𝒰 ι := by
  rw [range_generated_inclusion]

theorem isGeneratedSubspace_mem_closure {A : M.Sub ι} (h : SubspaceSystem.IsGeneratedSubspace 𝒰 ι A) : A ∈ M.generatedSubspaceClosure 𝒰 ι := generated_mem_generated_closure h

variable {M 𝒰}
theorem exists_generated_preimage_of_gens {N : RankedSubspaceSystem.{u} R} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem) {𝒱 : Set (M.Sub Unit)}
    {𝒰 : Set (N.Sub Unit)} (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι}
    (hB : SubspaceSystem.IsGeneratedSubspace 𝒰 ι B) : ∃ A, SubspaceSystem.IsGeneratedSubspace 𝒱 ι A ∧ φ.app ι A = B := by
  induction hB with
  | gen hU =>
    obtain ⟨V, hV, e⟩ := h _ hU
    exact ⟨V, .gen hV, e⟩
  | bot κ => exact ⟨⊥, .bot κ, BotHomClass.map_bot _⟩
  | inf _ _ ha hb =>
    obtain ⟨A, hA, rfl⟩ := ha
    obtain ⟨A', hA', rfl⟩ := hb
    exact ⟨A ⊓ A', .inf hA hA', InfHomClass.map_inf _ _ _⟩
  | sup _ _ ha hb =>
    obtain ⟨A, hA, rfl⟩ := ha
    obtain ⟨A', hA', rfl⟩ := hb
    exact ⟨A ⊔ A', .sup hA hA', SupHomClass.map_sup _ _ _⟩
  | map t _ ha =>
    obtain ⟨A, hA, rfl⟩ := ha
    exact ⟨A.map t, .map t hA, φ.app_map_eq t A⟩
  | comap t _ ha =>
    obtain ⟨A, hA, rfl⟩ := ha
    exact ⟨A.pullbackTensorValuation t, .comap t hA, φ.app_pullback_eq t A⟩

theorem gen_closure_eq_univ_of_surj_gens {𝒱 : Set ((M.gen 𝒰).Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, (M.generatedSubsystemInclusion 𝒰).app Unit V = U) :
    (M.gen 𝒰).generatedSubspaceClosure 𝒱 ι = univ := by
  refine eq_univ_of_univ_subset ?_
  rw [← generated_subsystem_closure_eq_univ (M := M) (𝒰 := 𝒰) (ι := ι)]
  refine generatedSubspaceClosure.mono fun W hW ↦ ?_
  obtain ⟨V, hV, e⟩ := h _ hW
  exact (generated_inclusion_preserves_rank.injective_app_of_rank_preserving e) ▸ generated_mem_generated_closure (.gen hV)
end Gen

end Shukta.RankedSubspaceSystem
end
open Filter Topology
open scoped ENNReal
noncomputable section
namespace Shukta
universe u

namespace RelativeRankSubspaceSystem
variable {R : Type} [CommRing R] (M : RelativeRankSubspaceSystem.{u} R) {ι : Type} [Fintype ι]

theorem rel_sup_sup_le_add (A A' B B' : M.toSubspaceSystem.Sub ι) :
    M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' :=
  (M.rel_triangle_bound _ (A' ⊔ B) _).trans <| add_le_add (M.rel_sup_sup_le A A' B) <| by
    simpa only [sup_comm A'] using M.rel_sup_sup_le B B' A'

theorem rel_inf_inf_le_add (A A' B B' : M.toSubspaceSystem.Sub ι) :
    M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' :=
  (M.rel_triangle_bound _ (A' ⊓ B) _).trans <| add_le_add (M.rel_inf_inf_le A A' B) <| by
    simpa only [inf_comm A'] using M.rel_inf_inf_le B B' A'

theorem rel_le_of_le_of_ge {A A' B B' : M.toSubspaceSystem.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (M.rel_le_rel_of_left_le hA B).trans (M.rel_le_rel_of_right_ge A' hB)

theorem rel_le_add_rel_sup_inf {P P' Q X : M.toSubspaceSystem.Sub ι} (hX : X ≤ P ⊔ Q) (hP : P' ≤ P) :
    M.rel X P' ≤ M.rel P P' + M.rel ((X ⊔ P') ⊓ Q) P' := by
  have h : X ⊓ ((X ⊔ P') ⊓ Q ⊔ P') = X ⊓ (P' ⊔ Q) := by
    rw [inf_sup_assoc_of_le _ le_sup_right, ← inf_assoc, inf_sup_self, sup_comm]
  rw [← M.rel_sup_right_eq ((X ⊔ P') ⊓ Q) P']
  exact (M.rel_triangle_bound _ _ _).trans <| add_le_add ((M.rel_eq_of_inf_eq h).trans_le <|
    (M.rel_le_rel_of_left_le hX _).trans (M.rel_sup_sup_le P P' Q)) le_rfl

/-- An antitone subspace curve of finite total variation contains a nontrivial subinterval of arbitrarily small relative rank. -/
theorem exists_subinterval_rel_le {P : ℝ → M.toSubspaceSystem.Sub ι} (hP : Antitone P) {s t} (hst : s < t)
    (hfin : M.rel (P s) (P t) ≠ ∞) {ε} (hε : 0 < ε) :
    ∃ u v, s ≤ u ∧ u < v ∧ v ≤ t ∧ M.rel (P u) (P v) ≤ ε := by
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hε.ne' hfin
  by_contra! hcon
  have hCardNatPos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; simp at hn))
  set d := (t - s) / n
  have hd := div_pos (sub_pos.2 hst) hCardNatPos
  have hnd : n * d = t - s := mul_div_cancel₀ _ hCardNatPos.ne'
  have key : ∀ k : ℕ, k ≤ n → k * ε ≤ M.rel (P s) (P (s + k * d)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : ((k : ℝ) + 1) * d ≤ n * d := by gcongr; exact_mod_cast hk
      have h2 : s ≤ s + k * d := le_add_of_nonneg_right (by positivity)
      push_cast
      rw [M.rel_add (hP (by linarith)) (hP h2), add_mul, one_mul]
      exact add_le_add (ih (by omega)) (hcon _ _ h2 (by linarith) (by linarith)).le
  exact not_le.2 hn (by simpa [hnd] using key n le_rfl)

def IsReductionCompatible {α : Type} (l : Filter α) (A B : α → M.toSubspaceSystem.Sub ι) :=
  Tendsto (fun x ↦ M.rel (A x) (B x)) l (𝓝 0)

namespace IsReductionCompatible
variable {M} {α : Type} {l : Filter α} {A A' B B' C : α → M.toSubspaceSystem.Sub ι}

theorem relTendsto_of_le_tendsto_zero {f : α → ℝ≥0∞} (hf : Tendsto f l (𝓝 0))
    (h : ∀ᶠ x in l, M.rel (A x) (B x) ≤ f x) : M.IsReductionCompatible l A B :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf
    (.of_forall fun _ ↦ zero_le) h

theorem propagate_equality_of_le (h : ∀ᶠ x in l, A x ≤ B x) : M.IsReductionCompatible l A B :=
  relTendsto_of_le_tendsto_zero tendsto_const_nhds (h.mono fun _ hx ↦ (M.rel_eq_zero_of_le hx).le)

theorem trans (h : M.IsReductionCompatible l A B) (h' : M.IsReductionCompatible l B C) : M.IsReductionCompatible l A C :=
  relTendsto_of_le_tendsto_zero (by simpa using h.add h') (.of_forall fun _ ↦ M.rel_triangle_bound _ _ _)

theorem mono (h : M.IsReductionCompatible l A' B') (hA : ∀ᶠ x in l, A x ≤ A' x) (hB : ∀ᶠ x in l, B' x ≤ B x) :
    M.IsReductionCompatible l A B :=
  relTendsto_of_le_tendsto_zero h ((hA.and hB).mono fun _ hx ↦ M.rel_le_of_le_of_ge hx.1 hx.2)

theorem join_closed (h : M.IsReductionCompatible l A A') (h' : M.IsReductionCompatible l B B') :
    M.IsReductionCompatible l (fun x ↦ A x ⊔ B x) fun x ↦ A' x ⊔ B' x :=
  relTendsto_of_le_tendsto_zero (by simpa using h.add h') (.of_forall fun _ ↦ M.rel_sup_sup_le_add _ _ _ _)

theorem meet_closed (h : M.IsReductionCompatible l A A') (h' : M.IsReductionCompatible l B B') :
    M.IsReductionCompatible l (fun x ↦ A x ⊓ B x) fun x ↦ A' x ⊓ B' x :=
  relTendsto_of_le_tendsto_zero (by simpa using h.add h') (.of_forall fun _ ↦ M.rel_inf_inf_le_add _ _ _ _)

theorem relTendsto_sup_left (h : M.IsReductionCompatible l A C) (h' : M.IsReductionCompatible l B C) : M.IsReductionCompatible l (fun x ↦ A x ⊔ B x) C := by
  simpa only [sup_idem] using join_closed h h'

theorem relTendsto_inf_right (h : M.IsReductionCompatible l A B) (h' : M.IsReductionCompatible l A C) : M.IsReductionCompatible l A fun x ↦ B x ⊓ C x := by
  simpa only [inf_idem] using meet_closed h h'

theorem relTendsto_finset_sup_left {J : Type*} {s : Finset J} {F : J → α → M.toSubspaceSystem.Sub ι}
    (h : ∀ j ∈ s, M.IsReductionCompatible l (F j) C) : M.IsReductionCompatible l (fun x ↦ s.sup fun j ↦ F j x) C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact propagate_equality_of_le (.of_forall fun _ ↦ by simp)
  | insert j s hj ih => simpa using (h j (by simp)).relTendsto_sup_left (ih fun i hi ↦ h i (by simp [hi]))

theorem relTendsto_finset_inf_right {J : Type*} {s : Finset J} {F : J → α → M.toSubspaceSystem.Sub ι}
    (h : ∀ j ∈ s, M.IsReductionCompatible l A (F j)) : M.IsReductionCompatible l A fun x ↦ s.inf fun j ↦ F j x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact propagate_equality_of_le (.of_forall fun _ ↦ by simp)
  | insert j s hj ih => simpa using (h j (by simp)).relTendsto_inf_right (ih fun i hi ↦ h i (by simp [hi]))

theorem rel_eq_zero_of_relTendsto_const [l.NeBot] {X Y : M.toSubspaceSystem.Sub ι} (h : M.IsReductionCompatible l (fun _ ↦ X) fun _ ↦ Y) :
    M.rel X Y = 0 :=
  tendsto_const_nhds_iff.mp h
end IsReductionCompatible
end RelativeRankSubspaceSystem

namespace CompleteRelativeRankSystem
variable {R : Type} [CommRing R] (M : CompleteRelativeRankSystem.{u} R) {ι : Type} [Fintype ι] {A B : M.toSubspaceSystem.Sub ι}

theorem le_of_rel_le_forall_pos (h : ∀ ε > (0 : ℝ≥0∞), M.rel A B ≤ ε) : A ≤ B :=
  M.strict (nonpos_iff_eq_zero.1 (le_of_forall_gt_imp_ge_of_dense h))

theorem closed_superlevel_of_degree_usc {α : Type} {l : Filter α} [l.NeBot]
    (h : M.toRelativeRankSubspaceSystem.IsReductionCompatible l (fun _ ↦ A) fun _ ↦ B) : A ≤ B :=
  M.strict (RelativeRankSubspaceSystem.IsReductionCompatible.rel_eq_zero_of_relTendsto_const h)
end CompleteRelativeRankSystem

end Shukta
end
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {R : Type} [CommRing R]

/-- Closed subspace family or integral shifted-lattice system equipped with closed subspaces, scaling shifts, and inverse limits. -/
structure SubspaceSystem.ClosedSubspaceSystem {M : SubspaceSystem.{u} R} (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ 𝒲 ι
  inf : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊓ B ∈ 𝒲 ι
  sup : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊔ B ∈ 𝒲 ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ 𝒲 ι, A.map t ∈ 𝒲 κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ B ∈ 𝒲 κ, B.pullbackTensorValuation t ∈ 𝒲 ι
open SubspaceSystem in
theorem SubspaceSystem.isClosedFamily_generatedSubspaces {M : SubspaceSystem.{u} R} (𝒰 : Set (M.Sub Unit)) :
    ClosedSubspaceSystem fun ι _ ↦ {S | IsGeneratedSubspace 𝒰 ι S} :=
  ⟨fun ι _ ↦ IsGeneratedSubspace.bot ι, fun _ a _ b ↦ IsGeneratedSubspace.inf a b, fun _ a _ b ↦ IsGeneratedSubspace.sup a b,
    fun t _ a ↦ IsGeneratedSubspace.map t a, fun t _ b ↦ IsGeneratedSubspace.comap t b⟩
theorem RankedSubspaceSystem.isClosedFamily_generatedClosure {M : RankedSubspaceSystem.{u} R} (𝒰 : Set (M.Sub Unit)) : SubspaceSystem.ClosedSubspaceSystem fun ι _ ↦ M.generatedSubspaceClosure 𝒰 ι := by
  have r : ∀ {ι : Type} [Fintype ι] {A : M.Sub ι}, A ∈ M.generatedSubspaceClosure 𝒰 ι ↔ ∃ B, (M.generatedSubsystemInclusion 𝒰).app ι B = A :=
    (M.mem_range_gen_incl_iff 𝒰).symm
  refine ⟨fun ι _ ↦ r.2 ⟨⊥, (M.generatedSubsystemInclusion 𝒰).subspace_hom_app_bot⟩, fun _ a _ b ↦ ?_, fun _ a _ b ↦ ?_,
    fun t _ a ↦ ?_, fun t _ b ↦ ?_⟩
  · obtain ⟨A, rfl⟩ := r.1 a
    obtain ⟨B, rfl⟩ := r.1 b
    exact r.2 ⟨_, (M.generatedSubsystemInclusion 𝒰).subspace_hom_app_inf A B⟩
  · obtain ⟨A, rfl⟩ := r.1 a
    obtain ⟨B, rfl⟩ := r.1 b
    exact r.2 ⟨_, (M.generatedSubsystemInclusion 𝒰).subspace_hom_app_sup A B⟩
  · obtain ⟨A, rfl⟩ := r.1 a
    exact r.2 ⟨_, (M.generatedSubsystemInclusion 𝒰).app_map_eq t A⟩
  · obtain ⟨B, rfl⟩ := r.1 b
    exact r.2 ⟨_, (M.generatedSubsystemInclusion 𝒰).app_pullback_eq t B⟩

namespace SubspaceSystem.ClosedSubspaceSystem
variable {M : SubspaceSystem.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : SubspaceSystem.ClosedSubspaceSystem 𝒲)
include c
private theorem top_mem_closedFamily ι [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix Unit ι R) ⊥ (c.bot Unit)
private theorem indexed_prod_mem_closedFamily {ι J} [Fintype ι] [Fintype J] {A : J → M.Sub ι}
    (h : ∀ j, A j ∈ 𝒲 ι) :
    Sub.indexedSubspaceProduct A ∈ 𝒲 (ι × J) := by
  rw [Sub.indexed_product_eq_inf_pullbacks]
  exact Finset.inf_induction (p := (· ∈ 𝒲 (ι × J))) (top_mem_closedFamily c _) (fun _ a _ b ↦ c.inf _ a _ b)
    fun j _ ↦ c.comap _ _ (h j)
/-- Sublattice of unit subspaces extracted from a closed subspace family. -/
private def unitSublattice : Sublattice (M.Sub Unit) :=
  ⟨𝒲 Unit, fun _ a _ b ↦ c.sup _ a _ b, fun _ a _ b ↦ c.inf _ a _ b⟩
end SubspaceSystem.ClosedSubspaceSystem

namespace SubspaceSystem.Sub
variable {M : SubspaceSystem.{u} R} {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
open Classical Prod in
private theorem swapMatrix_eq_permMatrix {α β} :
    (fun (p : β × α) (q : α × β) ↦ if p = q.swap then (1 : R) else 0) = reindexMatrix R swap :=
  funext fun p ↦ funext fun q ↦ by
    by_cases e : q = p.swap
    · subst e
      simp [reindexMatrix]
    · simp [reindexMatrix, e, show ¬p = q.swap from fun h ↦ e (by rw [h, swap_swap])]
open Classical in
private theorem projMatrix_unit_eq_permMatrix :
    (fun (i : ι) (p : ι × Unit) ↦ if i = p.1 then (1 : R) else 0) = reindexMatrix R fun i ↦ (i, ()) :=
  funext fun i ↦ funext fun p ↦ by
    by_cases e : p = (i, ())
    · subst e
      simp [reindexMatrix]
    · simp [reindexMatrix, e, show ¬i = p.1 from fun h ↦ e (Prod.ext h.symm rfl)]
private theorem mem_subspaceTensorBox_iff {S : M.Sub ι} {T} {x : ι × κ → M.W} :
    x ∈ (S.subspaceTensorBox T).1 ↔ (∀ k, (fun i ↦ x (i, k)) ∈ S.1) ∧ ∀ i, (fun k ↦ x (i, k)) ∈ T.1 := by
  have e : S.subspaceTensorBox T = indexedSubspaceProduct (fun _ : κ ↦ S) ⊓ (indexedSubspaceProduct fun _ : ι ↦ T).pullbackTensorValuation (reindexMatrix R Prod.swap) := by
    rw [subspaceTensorBox, swapMatrix_eq_permMatrix]
  exact (Iff.of_eq (congrArg (fun A : M.Sub (ι × κ) ↦ x ∈ A.1) e)).trans
    (Submodule.mem_inf.trans (and_congr mem_indexed_subspace_product (mem_pullback_reindex_matrix.trans mem_indexed_subspace_product)))
private theorem indexed_prod_inf_unit_eq V (U : M.Sub Unit) :
    (indexedSubspaceProduct fun i ↦ V i ⊓ U) = indexedSubspaceProduct V ⊓ U.pow (Unit × κ) := by
  rw [indexed_subspace_product_inf V fun _ ↦ U]
  congr 1
  refine ext fun x ↦ (mem_indexed_subspace_product.trans ?_).trans mem_subspace_coordinate_power.symm
  exact ⟨fun h p ↦ h p.2, fun h j ↦ h ((), j)⟩
open Classical in
theorem subspaceTensorBox_comm_comap (S : M.Sub ι) (T : M.Sub κ) :
    T.subspaceTensorBox S = (S.subspaceTensorBox T).pullbackTensorValuation fun (p : ι × κ) (q : κ × ι) ↦ if p = q.swap then 1 else 0 := by
  rw [swapMatrix_eq_permMatrix]
  exact ext fun x ↦
    mem_subspaceTensorBox_iff.trans (and_comm.trans ((mem_pullback_reindex_matrix (f := Prod.swap)).trans mem_subspaceTensorBox_iff).symm)
open Classical in
theorem tensorBox_unit_eq_comap_inf_pow (S : M.Sub ι) (U : M.Sub Unit) :
    S.subspaceTensorBox U = (S ⊓ U.pow ι).pullbackTensorValuation fun (i : ι) (p : ι × Unit) ↦ if i = p.1 then 1 else 0 := by
  rw [projMatrix_unit_eq_permMatrix]
  refine ext fun x ↦ mem_subspaceTensorBox_iff.trans (Iff.trans ?_
    (mem_pullback_reindex_matrix.trans (Submodule.mem_inf.trans (and_congr Iff.rfl mem_subspace_coordinate_power))).symm)
  exact ⟨fun h ↦ ⟨h.1 (), fun i ↦ h.2 i⟩, fun h ↦ ⟨fun _ ↦ h.1, fun i ↦ h.2 i⟩⟩

end SubspaceSystem.Sub

namespace RankedSubspaceSystem
variable {M : RankedSubspaceSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
open SubspaceSystem in
private theorem rank_comap_equiv_eq (e : κ ≃ ι) X :
    subspaceRank (M := M) (X.pullbackTensorValuation (reindexMatrix R e)) = subspaceRank X := by
  classical
  have a : reindexMatrix R e.symm * reindexMatrix R e = 1 := by rw [reindex_matrix_mul, e.self_comp_symm, reindex_matrix_id]
  have b : reindexMatrix R e * reindexMatrix R e.symm = 1 := by rw [reindex_matrix_mul, e.symm_comp_self, reindex_matrix_id]
  rw [← Sub.subspace_map_eq_pullback_inverse a b]
  refine le_antisymm (subspace_rank_matrix_map_le _ X) ?_
  calc subspaceRank X = subspaceRank ((X.map (reindexMatrix R e.symm)).map (reindexMatrix R e)) := by rw [Sub.subspace_map_map_eq_mul, b, Sub.subspace_map_one]
    _ ≤ _ := subspace_rank_matrix_map_le _ _
private theorem rank_tensorBox_comm (S : M.Sub ι) (T : M.Sub κ) :
    subspaceRank (M := M) (T.subspaceTensorBox S) = subspaceRank (M := M) (S.subspaceTensorBox T) := by
  rw [SubspaceSystem.Sub.subspaceTensorBox_comm_comap, SubspaceSystem.Sub.swapMatrix_eq_permMatrix]
  exact rank_comap_equiv_eq (Equiv.prodComm ι κ) _
private theorem rank_tensorBox_unit_eq_inf_pow (S : M.Sub ι) (U : M.Sub Unit) :
    subspaceRank (M := M) (S.subspaceTensorBox U) = subspaceRank (M := M) (S ⊓ U.pow ι) := by
  rw [SubspaceSystem.Sub.tensorBox_unit_eq_comap_inf_pow, SubspaceSystem.Sub.projMatrix_unit_eq_permMatrix]
  exact rank_comap_equiv_eq (Equiv.prodPUnit ι).symm _
end RankedSubspaceSystem

open RankedSubspaceSystem in
def RankedSubspaceSystem.Indep (M : RankedSubspaceSystem.{u} R) (𝒲 otherFamily : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ], ∀ S ∈ 𝒲 ι, ∀ T ∈ otherFamily κ,
    subspaceRank (M := M) (S.subspaceTensorBox T) = subspaceRank S * subspaceRank T

namespace RankedSubspaceSystem.Indep
variable {M : RankedSubspaceSystem.{u} R} {𝒲 otherFamily : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} {ι ι' κ : Type}
  [Fintype ι] [Fintype ι'] [Fintype κ]
theorem symm (h : M.Indep 𝒲 otherFamily) : M.Indep otherFamily 𝒲 := by
  intro ι κ _ _ S hS T hT
  rw [← rank_tensorBox_comm, h T hT S hS, mul_comm]
variable (h : M.Indep 𝒲 otherFamily) (c : SubspaceSystem.ClosedSubspaceSystem 𝒲) (c' : SubspaceSystem.ClosedSubspaceSystem otherFamily)
include h c c'
/-- Meet of a subspace with a power of an independent unit subspace multiplies their ranks. -/
theorem rank_inf_pow_eq_mul_of_indep {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ otherFamily Unit) :
    subspaceRank (M := M) (S ⊓ U.pow ι) = subspaceRank S * subspaceRank U := by
  rw [← rank_tensorBox_unit_eq_inf_pow]
  exact h S hS U hU
open SubspaceSystem in
private theorem map_inf_pow_eq_of_indep {μ : Type} [Fintype μ] {A : M.Sub μ} (hA : A ∈ 𝒲 μ) {U}
    (hU : U ∈ otherFamily Unit) t : (A ⊓ U.pow μ).map t = A.map t ⊓ U.pow ι := by
  have le : (A ⊓ U.pow μ).map t ≤ A.map t ⊓ U.pow ι := by
    refine le_inf (Sub.subspace_map_mono t inf_le_left) fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := Sub.mem_subspace_map.1 hy
    have hx' := Sub.mem_subspace_coordinate_power.1 (Submodule.mem_inf.1 hx).2
    refine Sub.mem_subspace_coordinate_power.2 fun j ↦ ?_
    have := U.1.sum_mem (t := Finset.univ) (f := fun m ↦ t j m • fun _ : Unit ↦ x m)
      fun m _ ↦ U.1.smul_mem _ (hx' m)
    convert this using 1
    funext
    simp [generated_subspace_action_apply, Finset.sum_apply]
  refine eq_of_le_of_rank_ge le (le_of_eq ?_)
  have e1 := rank_eq_matrix_image_add_kernel t (A ⊓ U.pow μ)
  have e2 := rank_eq_matrix_image_add_kernel t A
  rw [inf_right_comm, rank_inf_pow_eq_mul_of_indep h c c' (c.inf A hA _ (c.comap t ⊥ (c.bot ι))) hU,
    rank_inf_pow_eq_mul_of_indep h c c' hA hU] at e1
  rw [rank_inf_pow_eq_mul_of_indep h c c' (c.map t A hA) hU]
  linear_combination e1 - subspaceRank U * e2
open SubspaceSystem in
private theorem indepSublattices_of_indep_families : IndependentSublattices (ClosedSubspaceSystem.unitSublattice c) (ClosedSubspaceSystem.unitSublattice c') := by
  refine ⟨c.bot Unit, ClosedSubspaceSystem.top_mem_closedFamily c Unit, c'.bot Unit, ClosedSubspaceSystem.top_mem_closedFamily c' Unit,
    fun U hU V hV ↦ ?_⟩
  have e : V.pow Unit = V :=
    Sub.ext fun x ↦ Sub.mem_subspace_coordinate_power.trans ⟨fun hx ↦ hx (), fun hx _ ↦ hx⟩
  simpa only [e, lattice_val_eq_subspace_rank] using rank_inf_pow_eq_mul_of_indep h c c' hU hV
open SubspaceSystem in
/-- Matrix span distributes over meeting every input subspace with an independent unit subspace. -/
theorem matrixSup_inf_unit_eq_of_indep (v : Matrix ι κ R) {V : κ → M.Sub Unit} (hV : ∀ i, V i ∈ 𝒲 Unit) {U : M.Sub Unit}
    (hU : U ∈ otherFamily Unit) : Sub.matrixSupSubspace v (fun i ↦ V i ⊓ U) = Sub.matrixSupSubspace v V ⊓ U.pow ι := by
  rw [Sub.subspace_restrict_le, Sub.subspace_restrict_le, Sub.indexed_prod_inf_unit_eq]
  exact map_inf_pow_eq_of_indep h c c' (ClosedSubspaceSystem.indexed_prod_mem_closedFamily c hV) hU _
variable {y y' z z' : M.F} (hm : M.totalValuation = 1) (hy : ∀ a, y.step a ∈ 𝒲 Unit)
  (hz : ∀ a, z.step a ∈ otherFamily Unit)
include hm hy hz
open ValuedFiltration in
theorem joint_measure_convolution_compat (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ otherFamily Unit) :
    jointSlopeMeasure (y ⊞₂ z) (y' ⊞₂ z') = ((jointSlopeMeasure y y').prod (jointSlopeMeasure z z')).map fun p ↦ p.1 + p.2 :=
  (indepSublattices_of_indep_families h c c').joint_measure_convolution_compat hy hz hy' hz'
theorem dist_sq_convolve_eq_add_of_indep (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ otherFamily Unit)
    (h0 : y.slopeMoment = y'.slopeMoment) : dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 :=
  (indepSublattices_of_indep_families h c c').dist_sq_convolve_eq_add_of_indep hy hz hy' hz' hm h0
end RankedSubspaceSystem.Indep

/-- Disjointly supported generated subspace families are independent in rank. -/
theorem HasIndependentSupports.indep_generated_of_disjoint_supports {N : Type} [AlphabetFamily N] [DecidableEq N] {K} [Field K]
    {M : RankedSubspaceSystem.{u} K} {Q : IndexedPartitionFiltration N → Prop} {F : IndexedPartitionFiltration N → M.F} (h : HasIndependentSupports Q F)
    {I I' : Finset N} (hd : Disjoint I I') :
    M.Indep (fun ι _ ↦ {S | SubspaceSystem.IsGeneratedSubspace (supportedStepSet Q F I) ι S})
      fun ι _ ↦ {S | SubspaceSystem.IsGeneratedSubspace (supportedStepSet Q F I') ι S} := by
  intro ι κ _ _ S hS T hT
  exact h I I' hd S T hS hT

end Shukta
end
end
@[expose] public section

noncomputable section
namespace Shukta
namespace StabilizerSubgroups

private theorem coordPartition_of_eq_on {I} {ω ω' : ConfigSpace RichIndex} (h : ∀ n ∈ I, ω n = ω' n) :
    coordPartition I ω ω' := funext fun n ↦ h n n.2

theorem renaming_apply_eq_of_not_mem {g : Equiv.Perm (ConfigSpace RichIndex)} {S : Finset RichIndex} (hg : Renaming g S)
    ω {n} (hn : n ∉ S) : g ω n = ω n :=
  congrFun (hg.1 ω) ⟨n, hn⟩

theorem coordPartition_renaming_disjoint {g : Equiv.Perm (ConfigSpace RichIndex)} {S I : Finset RichIndex} (hg : Renaming g S)
    (hd : Disjoint S I) ω : coordPartition I (g ω) ω :=
  coordPartition_of_eq_on fun _ hn ↦ renaming_apply_eq_of_not_mem hg ω (Finset.disjoint_right.1 hd hn)

private theorem renaming_comm_apply_of_not_mem {g h : Equiv.Perm (ConfigSpace RichIndex)} {S T : Finset RichIndex} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) ω {n} (hn : n ∉ T) :
    g (h ω) n = h (g ω) n := by
  by_cases hS : n ∈ S
  · exact (congrFun (hg.2 _ _ (coordPartition_renaming_disjoint hh hd.symm ω)) ⟨n, hS⟩).trans
      (renaming_apply_eq_of_not_mem hh _ hn).symm
  · simp [renaming_apply_eq_of_not_mem hg _ hS, renaming_apply_eq_of_not_mem hh _ hn]

/-- Renamings supported on disjoint coordinate finsets commute. -/
theorem renaming_comm_of_disjoint {g h : Equiv.Perm (ConfigSpace RichIndex)} {S T : Finset RichIndex} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) : g * h = h * g := by
  refine Equiv.ext fun ω ↦ funext fun n ↦ ?_
  by_cases hn : n ∈ T
  · exact (renaming_comm_apply_of_not_mem hh hg hd.symm ω (Finset.disjoint_right.1 hd hn)).symm
  · exact renaming_comm_apply_of_not_mem hg hh hd ω hn

theorem renaming_conjugate_of_move_eq {s g : Equiv.Perm (ConfigSpace RichIndex)} {T T' : Finset RichIndex} (hg : Renaming g T)
    (hMoveCoordEq : (coordPartition T).move s = coordPartition T') (hoff : (complCoordPartition T).move s = complCoordPartition T') :
    Renaming (s * g * s⁻¹) T' := by
  rw [Renaming, ← hMoveCoordEq, ← hoff]
  refine ⟨fun ω ↦ ?_, fun ω ω' e ↦ ?_⟩
  · have := hg.1 (s⁻¹ ω)
    rwa [← s.symm_apply_apply (g _)] at this
  · have := hg.2 _ _ e
    rwa [← s.symm_apply_apply (g (s.symm ω)), ← s.symm_apply_apply (g (s.symm ω'))] at this

theorem coordPartition_anti {I J : Finset RichIndex} (h : I ⊆ J) : coordPartition J ≤ coordPartition I :=
  fun _ _ hab ↦ coordPartition_of_eq_on fun n hn ↦ congrFun hab ⟨n, h hn⟩

theorem partitionStabilizer_mono {Z Z'} (h : Z ≤ Z') : partitionStabilizer Z ≤ partitionStabilizer Z' :=
  fun _ hg ω ↦ h (hg ω)

variable (I I' : Finset RichIndex)

/-- Subgroup of finite renamings stabilizing the intersection coordinates and acting outside the difference set. -/
def interSupportStabilizer S :=
  partitionStabilizer (coordPartition (I ∩ I')) ⊓ (renamingSubgroup (S \ (I \ I'))).subgroupOf (finiteRenamingGroup RichIndex)

variable {I I'}

theorem mem_interSupportStabilizer_iff {S} {g} :
    g ∈ interSupportStabilizer I I' S ↔ g ∈ partitionStabilizer (coordPartition (I ∩ I')) ∧ Renaming g.1 (S \ (I \ I')) :=
  Iff.rfl

theorem interSupportStabilizer_mono : Monotone (interSupportStabilizer I I') := fun _ _ hST _ hg ↦
  mem_interSupportStabilizer_iff.2 ⟨(mem_interSupportStabilizer_iff.1 hg).1,
    (mem_interSupportStabilizer_iff.1 hg).2.mono (Finset.sdiff_subset_sdiff hST subset_rfl)⟩

theorem interSupportStabilizer_le_left (S : Finset RichIndex) : interSupportStabilizer I I' S ≤ partitionStabilizer (coordPartition I) := by
  intro g hg ω
  obtain ⟨h₁, h₂⟩ := mem_interSupportStabilizer_iff.1 hg
  refine coordPartition_of_eq_on fun n hn ↦ ?_
  by_cases hn' : n ∈ I'
  · exact congrFun (h₁ ω) ⟨n, Finset.mem_inter.2 ⟨hn, hn'⟩⟩
  · exact renaming_apply_eq_of_not_mem h₂ ω (by simp [hn, hn'])

open Finset in
/-- Finds a stabilizer element commuting with a finite-support subgroup while conjugating a given element into a larger support. -/
theorem exists_commuting_conjugator_inter S {g} (hg : g ∈ partitionStabilizer (coordPartition (I ∩ I'))) :
    ∃ s : finiteRenamingGroup RichIndex, s ∈ partitionStabilizer (coordPartition I') ∧ (∀ h ∈ interSupportStabilizer I I' S, s * h = h * s) ∧
      ∃ S', s * g * s⁻¹ ∈ interSupportStabilizer I I' S' := by
  obtain ⟨B, hB⟩ := g.2
  obtain ⟨σ, hsize, hinv, hdisj, hfix⟩ := exists_disjoint_label_involution (I \ I') (I ∪ I' ∪ S ∪ B)
  obtain ⟨t, ht, -, hConjugatedMem⟩ :=
    exists_renaming_of_coord_perm σ (fun n ↦ congrArg (· + 2) (hsize n)) _ hfix
  have hI' : Disjoint (I \ I' ∪ (I \ I').image σ) I' :=
    disjoint_union_left.2 ⟨sdiff_disjoint, hdisj.mono_right fun x hx ↦ by simp [hx]⟩
  let s : finiteRenamingGroup RichIndex := ⟨t, ⟨_, ht⟩⟩
  have hs : s ∈ partitionStabilizer (coordPartition (I ∩ I')) :=
    fun ω ↦ coordPartition_renaming_disjoint ht (hI'.mono_right inter_subset_right) ω
  refine ⟨s, fun ω ↦ coordPartition_renaming_disjoint ht hI' ω, fun h hh ↦ Subtype.ext ?_, B.image σ, ?_⟩
  · refine renaming_comm_of_disjoint ht (mem_interSupportStabilizer_iff.1 hh).2
      (disjoint_union_left.2 ⟨disjoint_sdiff, hdisj.mono_right fun x hx ↦ ?_⟩)
    simp [(mem_sdiff.1 hx).1]
  · refine mem_interSupportStabilizer_iff.2 ⟨mul_mem (mul_mem hs hg) (inv_mem hs), ?_⟩
    refine (renaming_conjugate_of_move_eq hB (hConjugatedMem B).1 (hConjugatedMem B).2).mono
      fun x hx ↦ mem_sdiff.2 ⟨hx, fun shift_scale_tendsto_atTop ↦ ?_⟩
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hx
    have back : σ (σ n) = n := by rw [← Equiv.Perm.mul_apply, hinv, Equiv.Perm.one_apply]
    exact disjoint_left.1 hdisj (back ▸ mem_image_of_mem σ shift_scale_tendsto_atTop) (by simp [hn])

end StabilizerSubgroups
end Shukta
end
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space StabilizerSubgroups
set_option warn.classDefReducibility false
universe u

variable {X : Type} [MetricSpace X] [CompleteCAT0Space X] [MulAction (finiteRenamingGroup RichIndex) X] [IsIsometricSMul (finiteRenamingGroup RichIndex) X]

/-- Set of fixed points of the partition stabilizer subgroup acting on a metric space. -/
abbrev partitionFixedPoints (X : Type) [MulAction (finiteRenamingGroup RichIndex) X] Z := MulAction.fixedPoints (partitionStabilizer Z) X
omit [MetricSpace X] [CompleteCAT0Space X] [IsIsometricSMul (finiteRenamingGroup RichIndex) X] in
private theorem mem_fixedPoints_iff_forall_smul {H : Subgroup (finiteRenamingGroup RichIndex)} {p} :
    p ∈ MulAction.fixedPoints H X ↔ ∀ g ∈ H, g • p = p :=
  ⟨fun hp g hg ↦ hp ⟨g, hg⟩, fun hp g ↦ hp g g.2⟩
omit [MetricSpace X] [CompleteCAT0Space X] [IsIsometricSMul (finiteRenamingGroup RichIndex) X] in
private theorem fixedPoints_anti_subgroup {H H' : Subgroup (finiteRenamingGroup RichIndex)} (h : H ≤ H') :
    MulAction.fixedPoints H' X ⊆ MulAction.fixedPoints H X :=
  fun _ hp ↦ mem_fixedPoints_iff_forall_smul.2 fun g hg ↦ mem_fixedPoints_iff_forall_smul.1 hp g (h hg)
private theorem isClosedConvex_subgroup_fixedPoints (h : (MulAction.fixedPoints (finiteRenamingGroup RichIndex) X).Nonempty) (H : Subgroup (finiteRenamingGroup RichIndex)) :
    IsNonemptyClosedGeodesicConvex (MulAction.fixedPoints H X) := by
  have : IsIsometricSMul H X := ⟨fun g ↦ isometry_smul X (g : finiteRenamingGroup RichIndex)⟩
  exact closed_geodesic_convex_fixedPoints (let ⟨x, hx⟩ := h; ⟨x, mem_fixedPoints_iff_forall_smul.2 fun g _ ↦ hx g⟩)
private theorem proj_smul_eq_of_isometry {K K'} (hK : IsNonemptyClosedGeodesicConvex K) (g : finiteRenamingGroup RichIndex) (e : ∀ y, g • y ∈ K' ↔ y ∈ K)
    (p : X) : proj K' (g • p) = g • proj K p := by
  rw [isometry_proj_eq_proj_image (isometry_smul X g) hK p]
  congr 1
  ext y
  rw [Set.image_smul, Set.mem_smul_set_iff_inv_smul_mem, ← e, smul_inv_smul]
open MulAction in
private theorem smul_proj_fixedPoints_of_comm (h : (fixedPoints (finiteRenamingGroup RichIndex) X).Nonempty) {H : Subgroup (finiteRenamingGroup RichIndex)}
    {s : finiteRenamingGroup RichIndex} (comm : ∀ g ∈ H, s * g = g * s) {p : X} (hp : s • p = p) :
    s • proj (fixedPoints H X) p = proj (fixedPoints H X) p := by
  have e : ∀ y, s • y ∈ fixedPoints H X ↔ y ∈ fixedPoints H X := fun y ↦ by
    simp only [mem_fixedPoints_iff_forall_smul]
    exact ⟨fun hy g hg ↦ smul_left_cancel s (by rw [← mul_smul, comm g hg, mul_smul, hy g hg]),
      fun hy g hg ↦ by rw [← mul_smul, ← comm g hg, mul_smul, hy g hg]⟩
  rw [← proj_smul_eq_of_isometry (isClosedConvex_subgroup_fixedPoints h H) s e p, hp]
omit [CompleteCAT0Space X] in
private theorem dist_move_le_four_mul_of_conj_fix {g s : finiteRenamingGroup RichIndex} {q q'' : X} (hq : (s * g * s⁻¹) • q = q) (hs : s • q'' = q'') :
    dist (g • q) q ≤ 4 * dist q'' q := by
  have h1 := dist_triangle (s • q) (s • q'') q
  have h2 := dist_triangle ((s * g * s⁻¹) • s • q) ((s * g * s⁻¹) • q) (s • q)
  rw [_root_.dist_smul, hs, dist_comm q] at h1
  rw [_root_.dist_smul, hq, ← mul_smul, inv_mul_cancel_right, mul_smul, _root_.dist_smul, dist_comm q] at h2
  linarith
open MulAction in
private theorem proj_iInter_interSupport_mem_inter (h : (fixedPoints (finiteRenamingGroup RichIndex) X).Nonempty) {I I'} {p : X}
    (hp : p ∈ partitionFixedPoints X (coordPartition I')) :
    proj (⋂ S, fixedPoints (interSupportStabilizer I I' S) X) p ∈ partitionFixedPoints X (coordPartition (I ∩ I')) := by
  have ne : (⋂ S, fixedPoints (interSupportStabilizer I I' S) X).Nonempty :=
    let ⟨x, hx⟩ := h; ⟨x, Set.mem_iInter.2 fun S ↦ mem_fixedPoints_iff_forall_smul.2 fun g _ ↦ hx g⟩
  have hq := proj_mem_closed_geodesic_convex (IsNonemptyClosedGeodesicConvex.geodesic_convex_iInter (fun S ↦ isClosedConvex_subgroup_fixedPoints h _) ne) p
  have lim := (tendsto_iff_dist_tendsto_zero.1
    (tendsto_proj_antitone_iInter (fun S ↦ isClosedConvex_subgroup_fixedPoints h _) (fun _ _ hST ↦ fixedPoints_anti_subgroup (interSupportStabilizer_mono hST)) ne p)).const_mul (4 : ℝ)
  rw [mul_zero] at lim
  refine mem_fixedPoints_iff_forall_smul.2 fun g hg ↦ dist_le_zero.1 (ge_of_tendsto' lim fun S ↦ ?_)
  obtain ⟨s, hs, comm, S', hS'⟩ := exists_commuting_conjugator_inter S hg
  exact dist_move_le_four_mul_of_conj_fix (mem_fixedPoints_iff_forall_smul.1 (Set.mem_iInter.1 hq S') _ hS')
    (smul_proj_fixedPoints_of_comm h comm (mem_fixedPoints_iff_forall_smul.1 hp s hs))
open MulAction in
/-- Projection onto one coordinate-partition fixed-point set maps points fixed by another onto the intersection fixed-point set. -/
theorem proj_fixedPoints_eq_proj_inter (h : (fixedPoints (finiteRenamingGroup RichIndex) X).Nonempty)
    (I I' : Finset RichIndex) p (hp : p ∈ fixedPoints (partitionStabilizer (coordPartition I')) X) :
    proj (fixedPoints (partitionStabilizer (coordPartition I)) X) p =
      proj (fixedPoints (partitionStabilizer (coordPartition (I ∩ I'))) X) p := by
  have hTorsionOrPointwiseSum := proj_iInter_interSupport_mem_inter (I := I) h hp
  have hInterFixedSubInterSupport : partitionFixedPoints X (coordPartition (I ∩ I')) ⊆ ⋂ S, fixedPoints (interSupportStabilizer I I' S) X :=
    Set.subset_iInter fun S ↦ fixedPoints_anti_subgroup inf_le_left
  have hK := IsNonemptyClosedGeodesicConvex.geodesic_convex_iInter (fun S ↦ isClosedConvex_subgroup_fixedPoints h _) ⟨_, hInterFixedSubInterSupport hTorsionOrPointwiseSum⟩
  exact (proj_eq_of_proj_superset_mem (isClosedConvex_subgroup_fixedPoints h _) hK (Set.subset_iInter fun S ↦ fixedPoints_anti_subgroup (interSupportStabilizer_le_left S))
    (fixedPoints_anti_subgroup (partitionStabilizer_mono (coordPartition_anti Finset.inter_subset_left)) hTorsionOrPointwiseSum)).trans
    (proj_eq_of_proj_superset_mem (isClosedConvex_subgroup_fixedPoints h _) hK hInterFixedSubInterSupport hTorsionOrPointwiseSum).symm
theorem isClosedConvex_partitionFixedPoints (h : (MulAction.fixedPoints (finiteRenamingGroup RichIndex) X).Nonempty) (Z : ConstraintTerm RichIndex) : IsNonemptyClosedGeodesicConvex (partitionFixedPoints X Z) :=
  isClosedConvex_subgroup_fixedPoints h (partitionStabilizer Z)
omit [MetricSpace X] [CompleteCAT0Space X] [IsIsometricSMul (finiteRenamingGroup RichIndex) X] in
theorem partitionFixedPoints_empty_eq_all : partitionFixedPoints X (coordPartition ∅) = MulAction.fixedPoints (finiteRenamingGroup RichIndex) X :=
  Set.ext fun _ ↦ ⟨fun hp g ↦ hp ⟨g, fun _ ↦ funext fun n ↦ (Finset.notMem_empty _ n.2).elim⟩,
    fun hp ↦ mem_fixedPoints_iff_forall_smul.2 fun g _ ↦ hp g⟩
/-- CAT(0) distance squared to intersection fixed points is bounded by the sum of squared distances to each factor. -/
theorem dist_sq_proj_inter_le_add (h : (MulAction.fixedPoints (finiteRenamingGroup RichIndex) X).Nonempty) I I' p :
    dist p (proj (partitionFixedPoints X (coordPartition (I ∩ I'))) p) ^ 2 ≤
      dist p (proj (partitionFixedPoints X (coordPartition I)) p) ^ 2 + dist p (proj (partitionFixedPoints X (coordPartition I')) p) ^ 2 := by
  have hb := proj_mem_closed_geodesic_convex (isClosedConvex_partitionFixedPoints h (coordPartition (I ∩ I'))) (proj (partitionFixedPoints X (coordPartition I')) p)
  rw [← proj_fixedPoints_eq_proj_inter h I I' _ (proj_mem_closed_geodesic_convex (isClosedConvex_partitionFixedPoints h _) p)] at hb
  exact (pow_le_pow_left₀ dist_nonneg (dist_proj_le_dist_of_mem (isClosedConvex_partitionFixedPoints h _) p hb) 2).trans
    (dist_sq_proj_le_dist_sq_add_residual (isClosedConvex_partitionFixedPoints h (coordPartition I)) p _)
/-- Distance to the fixed-point set of a partition stabilizer is bounded by the supremum orbit displacement. -/
theorem dist_proj_fixedPoints_le_sup_disp (h : (MulAction.fixedPoints (finiteRenamingGroup RichIndex) X).Nonempty) Z p r
    (hr : ∀ g ∈ partitionStabilizer Z, dist (g • p) p ≤ r) : dist p (proj (partitionFixedPoints X Z) p) ≤ r := by
  have : IsIsometricSMul (partitionStabilizer Z) X := ⟨fun g ↦ isometry_smul X (g : finiteRenamingGroup RichIndex)⟩
  obtain ⟨q, hq, hd⟩ := exists_fixed_point_of_bounded_orbit (G := partitionStabilizer Z) p r fun g ↦ hr g g.2
  exact (dist_proj_le_dist_of_mem (isClosedConvex_partitionFixedPoints h Z) p hq).trans ((dist_comm p q).trans_le hd)

end Shukta
namespace Shukta
open MetricCone CompleteCAT0Space
set_option warn.classDefReducibility false
universe u

variable {N : Type} [AlphabetFamily N] [DecidableEq N]

/-- General model of Gaussian filtrations over an arbitrary alphabet family with independence, convolution, and prime defect bounds. -/
structure GaussianModel (N : Type) [AlphabetFamily N] [DecidableEq N] where
  M : RankedSubspaceSystem.{0} ℚ
  mass : M.totalValuation = 1
  F : IndexedPartitionFiltration N → M.F
  move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → IndexedPartitionFiltration N) (a : κ → ℝ)
    (g : Equiv.Perm (ConfigSpace N)), (∀ i, (x i).ShiftedLatticeFiltration) → IsFiniteRenaming g →
    RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun i ↦ (F ((x i).move g)).step (a i)) =
      RankedSubspaceSystem.subspaceRank (matrixSpanSubspace v fun i ↦ (F (x i)).step (a i))
  normal : HasGaussianPairLaw IndexedPartitionFiltration.ShiftedLatticeFiltration F
  add : ∀ (I I' : Finset N) (x x' : IndexedPartitionFiltration N), x.ShiftedLatticeFiltration → x'.ShiftedLatticeFiltration → x.IsSupportedFiltration I → x'.IsSupportedFiltration I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : HasIndependentSupports IndexedPartitionFiltration.ShiftedLatticeFiltration F
  Δ : ℕ → FiltrationFunctional N
  primeDefectBounds : HasPrimeDefectBounds IndexedPartitionFiltration.ShiftedLatticeFiltration (integralDegreeFunctional F) Δ

/-- Converts a binary Gaussian model into a general Gaussian model specialized to the binary index. -/
def BinaryGaussianModel.toGaussianModel (m : BinaryGaussianModel) : GaussianModel BinaryIndex :=
  ⟨m.M, m.mass, m.F, m.move, m.normal, m.add, m.prod, m.Δ, m.primeDefectBounds⟩

/-- Predicate asserting that a ranked subspace system and filtration map realize a given filtration degree functional. -/
structure IsDegreeRealization (Q : IndexedPartitionFiltration N → Prop) (J : FiltrationFunctional N) (M : RankedSubspaceSystem.{0} ℚ) (F : IndexedPartitionFiltration N → M.F) : Prop where
  mass : M.totalValuation = 1
  zero : F IndexedPartitionFiltration.inducedConstruction = 0
  deg : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FiltrationMatrixInput N ρ κ), s.IsAdmissibleInput Q → integralDegreeFunctional F s = J s

/-- Set of all unit subspaces appearing as filtration steps of admissible inputs. -/
def stepSubspaceImage {K} [Field K] {M : RankedSubspaceSystem.{u} K} (Q : IndexedPartitionFiltration N → Prop) (F : IndexedPartitionFiltration N → M.F) :=
  {U | ∃ x a, Q x ∧ U = (F x).step a}
/-- Family of unit subspaces indexed by admissible filtrations paired with real thresholds. -/
def indexedStepFamily {K} [Field K] {M : RankedSubspaceSystem.{u} K} (Q : IndexedPartitionFiltration N → Prop) (F : IndexedPartitionFiltration N → M.F)
    (p : {x // Q x} × ℝ) := (F p.1.1).step p.2

end Shukta
end
open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Shukta

theorem le_measureReal_Ici_of_forall_lt (μ : Measure ℝ) [IsFiniteMeasure μ] {t c}
    (h : ∀ c' < c, t ≤ μ.real (Ici c')) : t ≤ μ.real (Ici c) := by
  have hs : ⋂ r > OrderDual.toDual c, Ici (OrderDual.ofDual r) = Ici c := by
    ext x
    simp [OrderDual.forall, forall_lt_imp_le_iff_le_of_dense]
  have := tendsto_measure_biInter_gt (μ := μ) (s := fun r : ℝᵒᵈ ↦ Ici (OrderDual.ofDual r))
    (a := OrderDual.toDual c) (fun _ _ ↦ measurableSet_Ici.nullMeasurableSet)
    (fun _ _ _ hij ↦ Ici_subset_Ici.2 hij)
    ⟨OrderDual.toDual (c - 1), show c - 1 < c by linarith, measure_ne_top _ _⟩
  rw [hs] at this
  exact ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp this)
    (eventually_nhdsWithin_of_forall fun r hr ↦ h _ hr)

/-- Two finite Borel measures on ℝ whose shifted upper tails dominate each other are equal. -/
theorem measure_real_eq_of_upper_tail_le {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ c c', c < c' → μ.real (Ici c') ≤ ν.real (Ici c))
    (h' : ∀ c c', c < c' → ν.real (Ici c') ≤ μ.real (Ici c)) : μ = ν := by
  refine Measure.ext_of_Ici μ ν fun c ↦ (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (measure_ne_top _ _)).1 (le_antisymm ?_ ?_)
  exacts [le_measureReal_Ici_of_forall_lt ν fun c' hc' ↦ h c' c hc',
    le_measureReal_Ici_of_forall_lt μ fun c' hc' ↦ h' c' c hc']

/-- Two random variables with matching moment generating functions and finite exponential moments have the same distribution. -/
theorem map_eq_of_mgf_eq_integrable {Ω Ω'} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsFiniteMeasure μ'] {X : Ω → ℝ} {Y : Ω' → ℝ} (hX : Measurable X)
    (hY : Measurable Y)
    (int : ∀ t, Integrable (fun ω ↦ Real.exp (t * X ω)) μ) (h : mgf X μ = mgf Y μ') :
    μ.map X = μ'.map Y := Measure.ext_of_complexMGF_eq hX.aemeasurable hY.aemeasurable
    (funext fun _ ↦ eqOn_complexMGF_of_mgf h (by simp [integrableExpSet, int]))

/-- Bivariate moment generating function of a measure on ℝ². -/
def bivariateMgf (ν : Measure (ℝ × ℝ)) s t := ∫ p, Real.exp (s * p.1 + t * p.2) ∂ν

/-- Predicate stating that all bivariate exponential moments of a measure on ℝ² are integrable. -/
def HasFiniteBivariateMgf (ν : Measure (ℝ × ℝ)) :=
  ∀ s t : ℝ, Integrable (fun p : ℝ × ℝ ↦ Real.exp (s * p.1 + t * p.2)) ν

open Real in
theorem hasFiniteBivariateMgf_of_marginals {ν}
    (h₁ : ∀ s, Integrable (fun p : ℝ × ℝ ↦ exp (s * p.1)) ν)
    (h₂ : ∀ t, Integrable (fun p : ℝ × ℝ ↦ exp (t * p.2)) ν) : HasFiniteBivariateMgf ν := by
  intro s t
  refine ((h₁ (2 * s)).add (h₂ (2 * t))).mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
  simp only [norm_eq_abs, Pi.add_apply, two_mul, add_mul, exp_add, abs_mul, abs_exp]
  nlinarith [sq_nonneg (exp (s * p.1) - exp (t * p.2)),
    mul_pos (exp_pos (s * p.1)) (exp_pos (t * p.2))]

open Real in
/-- The bivariate moment generating function is real-analytic along every affine line in ℝ². -/
theorem HasFiniteBivariateMgf.bivariateMgf_analyticOnNhd_line {ν : Measure (ℝ × ℝ)} (h : HasFiniteBivariateMgf ν) u v :
    AnalyticOnNhd ℝ (fun τ ↦ bivariateMgf ν (1 + τ * u) (1 + τ * v)) univ := by
  set f : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
  set X : ℝ × ℝ → ℝ := fun p ↦ u * p.1 + v * p.2
  have hf : Integrable (fun p ↦ exp (f p)) ν := by simpa [f] using h 1 1
  rcases eq_zero_or_neZero ν with rfl | hν
  · simpa [bivariateMgf] using analyticOnNhd_const
  have hScaledSetEquality : integrableExpSet X (ν.tilted f) = univ := eq_univ_of_forall fun τ ↦
    (integrable_tilted_iff hf _).2 ((h (1 + τ * u) (1 + τ * v)).congr (ae_of_all _ fun p ↦ by
      simp only [smul_eq_mul, f, X, ← exp_add]
      ring_nf))
  convert ((analyticOnNhd_const (v := ∫ p, exp (f p) ∂ν)).mul
    (analyticOnNhd_mgf (X := X) (μ := ν.tilted f))).mono (by simp [hScaledSetEquality]) with τ
  rw [mgf, integral_tilted, ← integral_const_mul, bivariateMgf]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  simp only [smul_eq_mul]
  rw [div_mul_eq_mul_div, mul_div_assoc', mul_div_cancel_left₀ _ (integral_exp_pos hf).ne',
    ← exp_add]
  simp only [f, X]
  ring_nf

/-- Two bivariate measures with finite MGF agreeing on the positive quadrant have identical MGF everywhere. -/
theorem bivariateMgf_eq_of_eq_on_pos {ν γ : Measure (ℝ × ℝ)} (hν : HasFiniteBivariateMgf ν) (hγ : HasFiniteBivariateMgf γ)
    (h : ∀ s > 0, ∀ t > 0, bivariateMgf ν s t = bivariateMgf γ s t) s t : bivariateMgf ν s t = bivariateMgf γ s t := by
  have hEventuallyLocal : ∀ w : ℝ, ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < 1 + τ * w := fun w ↦
    ((by fun_prop : Continuous fun τ : ℝ ↦ 1 + τ * w).tendsto 0).eventually (lt_mem_nhds (by simp))
  have heq := (hν.bivariateMgf_analyticOnNhd_line (s - 1) (t - 1)).eqOn_of_preconnected_of_eventuallyEq
    (hγ.bivariateMgf_analyticOnNhd_line (s - 1) (t - 1)) isPreconnected_univ (mem_univ 0)
    (by filter_upwards [hEventuallyLocal (s - 1), hEventuallyLocal (t - 1)] with τ h₁ h₂ using h _ h₁ _ h₂) (mem_univ 1)
  simpa using heq

/-- A bivariate probability measure with finite MGF is uniquely determined by its MGF on the positive quadrant. -/
theorem measure_prod_eq_of_bivariateMgf_pos {ν γ : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν] [IsFiniteMeasure γ]
    (hν : HasFiniteBivariateMgf ν)
    (hγ : HasFiniteBivariateMgf γ) (h : ∀ s > 0, ∀ t > 0, bivariateMgf ν s t = bivariateMgf γ s t) : ν = γ := by
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  have hPointwiseFormula : ∀ (τ : ℝ) (p : ℝ × ℝ), Real.exp (τ * L p)
      = Real.exp (τ * L (1, 0) * p.1 + τ * L (0, 1) * p.2) := fun τ p ↦ by
    nth_rw 1 [show p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
    simp only [map_add, map_smul, smul_eq_mul]
    ring_nf
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    map_eq_of_mgf_eq_integrable L.continuous.measurable L.continuous.measurable
      (fun τ ↦ (hν _ _).congr (ae_of_all _ fun p ↦ (hPointwiseFormula τ p).symm))
      (funext fun τ ↦ by simp only [mgf, hPointwiseFormula]; exact bivariateMgf_eq_of_eq_on_pos hν hγ h _ _)]

/-- Correlated bivariate Gaussian probability measure generated by linear combinations of two independent standard Gaussians. -/
def bivariateGaussianLaw p q s :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun z ↦ (p * z.1, q * z.1 + s * z.2)

instance (p q s : ℝ) : IsProbabilityMeasure (bivariateGaussianLaw p q s) :=
  by rw [bivariateGaussianLaw]; infer_instance

theorem standard_gaussian_mgf_eq t :
    ∫ z, Real.exp (t * z) ∂gaussianReal 0 1 = Real.exp (t ^ 2 / 2) := by
  simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t

open Real in
private theorem exp_bivariate_linear_factor p q s a b (z : ℝ × ℝ) :
    exp (a * (p * z.1) + b * (q * z.1 + s * z.2)) =
      exp ((a * p + b * q) * z.1) * exp (b * s * z.2) := by
  rw [← exp_add]; ring_nf

theorem hasFiniteBivariateMgf_gaussianLaw (p q s : ℝ) : HasFiniteBivariateMgf (bivariateGaussianLaw p q s) := by
  intro a b
  rw [bivariateGaussianLaw, integrable_map_measure (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, exp_bivariate_linear_factor]
  exact (integrable_exp_mul_gaussianReal _).mul_prod (integrable_exp_mul_gaussianReal _)

open Real in
/-- Closed-form formula for the bivariate moment generating function of a correlated Gaussian law. -/
theorem bivariateMgf_gaussianLaw_eq (p q s a b : ℝ) :
    bivariateMgf (bivariateGaussianLaw p q s) a b = exp (((a * p + b * q) ^ 2 + (b * s) ^ 2) / 2) := by
  rw [bivariateMgf, bivariateGaussianLaw, integral_map (by fun_prop) (by fun_prop)]
  simp only [exp_bivariate_linear_factor]
  rw [integral_prod_mul (fun x ↦ exp ((a * p + b * q) * x))
    (fun y ↦ exp (b * s * y)), standard_gaussian_mgf_eq, standard_gaussian_mgf_eq,
    ← exp_add]
  ring_nf

end Shukta
end
end
end
