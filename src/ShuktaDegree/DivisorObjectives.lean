module

public import PolynomialFiltration.CompletedActions
public import PolynomialFiltration.GeneratedPairings
public import Filtration.Valued.StepComparisons
public import PolynomialFiltration.FamilyCompletion
public import PolynomialFiltration.SectionUltralimits
public import Ultraproduct.RankedSystems

/-! Proves supermodularity and approximation bounds for local-pairing-minus-degree objectives on completed projective families. -/

section
@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space ContinuousValuedLattice
namespace PolynomialFiltrations
variable {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}

variable (ξ η : CompletedFamilyFiltration Λ M) (s : OnePoint K) (z z' : M.F) (x : CompletedSubspaceFamily Λ M)
namespace CompletedFiltrationPairings

section Density
@[reducible] local instance truncatedLocalPairing : MetricSpace (CompletedSubspaceFamily Λ M) := valuationMetricSpace

private theorem continuous_of_sqrt_rank_dist_le {Y} [PseudoMetricSpace Y] {F : CompletedSubspaceFamily Λ M → Y} (C : ℝ)
    (h : ∀ x y, dist (F x) (F y) ≤ C * √(valuationDistance x y)) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ tendsto_iff_dist_tendsto_zero.2 ?_
  have := ((continuous_id'.dist continuous_const :
    Continuous fun y : CompletedSubspaceFamily Λ M ↦ dist y x₀).sqrt.const_mul C).tendsto x₀
  simp only [dist_self, Real.sqrt_zero, mul_zero] at this
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun y ↦ h y x₀) this

open CompletedSubspaceFamily in
private theorem continuous_completed_family_pairing : Continuous (asymptoticJetPairing s z : CompletedSubspaceFamily Λ M → ℝ) :=
  continuous_of_sqrt_rank_dist_le (radialNorm z) fun x y ↦ abs_sub_le_iff.2
    ⟨bundle_slope_pairing_sub_le s z x y, valuation_distance_comm x y ▸ bundle_slope_pairing_sub_le s z y x⟩

private theorem continuous_completed_single_step : Continuous (ValuedFiltration.unitStep : CompletedSubspaceFamily Λ M → CompletedFamilyFiltration Λ M) :=
  continuous_of_sqrt_rank_dist_le 1 fun x y ↦ by rw [ValuedFiltration.FiltrationPairingTheory.dist_unit_step_eq_sqrt_valuation_dist, one_mul]

private theorem continuous_eval_single_step : Continuous fun x : CompletedSubspaceFamily Λ M ↦ ValuedFiltration.unitStep (x.1 s) :=
  continuous_of_sqrt_rank_dist_le 1 fun x y ↦ by
    rw [ValuedFiltration.FiltrationPairingTheory.dist_unit_step_eq_sqrt_valuation_dist, one_mul]
    exact Real.sqrt_le_sqrt ((CompletedSubspaceFamily.family_dist_le_iff_pointwise x y _).1 le_rfl s)

private theorem le_of_le_on_generators {F G : CompletedSubspaceFamily Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x f (c : FiniteGradedFamilyFiltration M), c.toCompletedFiltration Λ f = ValuedFiltration.unitStep x → F x ≤ G x) x : F x ≤ G x := by
  refine closure_minimal (s := {y | ∃ (f : ℕ) (c : FiniteGradedFamilyFiltration M), c.toCompletedFiltration Λ f = ValuedFiltration.unitStep y})
    (fun y ⟨f, c, hc⟩ ↦ h y f c hc) (isClosed_le hF hG) (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
  obtain ⟨f, 𝔞, _, ha, _, hx, _⟩ := CompletedSubspaceFamily.exists_common_level_gen_dist_le (Λ := Λ) x x (half_pos hε)
  exact ⟨_, ⟨f, singleStepFiniteFiltration 𝔞 ha, to_completed_single_step 𝔞 ha f⟩, hx.trans_lt (half_lt_self hε)⟩

theorem inner_const_le_subspace_pairing : conePairing (ValuedFiltration.unitStep x) (CompletedFamilyFiltration.constantLift Λ z) ≤ CompletedSubspaceFamily.asymptoticJetPairing s z x := by
  refine le_of_le_on_generators (continuous_cone_pairing.comp (continuous_completed_single_step.prodMk continuous_const)) (continuous_completed_family_pairing s z) (fun y f c hc ↦ ?_) x
  have := pairing_add_inner_le_pairing_box (Λ := Λ) c f s 0 z
  rwa [hc, box_zero_left, completed_pairing_single_step, completed_pairing_single_step, CompletedSubspaceFamily.slope_pairing_zero, zero_add, cone_pairing_comm] at this

open ValuedFiltration in
theorem subspace_pairing_le_eval_inner : CompletedSubspaceFamily.asymptoticJetPairing s z x ≤ conePairing (unitStep (x.1 s)) z := by
  refine le_of_le_on_generators (continuous_completed_family_pairing s z)
    (continuous_cone_pairing.comp ((continuous_eval_single_step s).prodMk continuous_const)) (fun y f c hc ↦ ?_) x
  have e : CompletedFamilyFiltration.evaluationFiber (unitStep y) s = unitStep (y.1 s) := map_valuation_preserving_unit_step _ _ _ y
  have := level_pairing_le_eval_inner (Λ := Λ) c f s z
  rwa [hc, completed_pairing_single_step, e, cone_pairing_comm] at this

theorem subspace_pairing_sub_le_test_dist : CompletedSubspaceFamily.asymptoticJetPairing s z x - CompletedSubspaceFamily.asymptoticJetPairing s z' x ≤ dist z z' * radialNorm (ValuedFiltration.unitStep x) := by
  refine le_of_le_on_generators ((continuous_completed_family_pairing s z).sub (continuous_completed_family_pairing s z')) (continuous_const.mul (continuous_completed_single_step.dist continuous_const))
    (fun y f c hc ↦ ?_) x
  have := level_pairing_sub_le_test_dist (Λ := Λ) c f s z z'
  rwa [hc, completed_pairing_single_step, completed_pairing_single_step] at this
end Density

theorem continuous_local_pairing_test : Continuous fun z : M.F ↦ CompletedSubspaceFamily.asymptoticJetPairing s z x :=
  (LipschitzWith.of_le_add_mul' (radialNorm (ValuedFiltration.unitStep x)) fun z z' ↦ by
    linarith [subspace_pairing_sub_le_test_dist s z z' x]).continuous

open CompletedSubspaceFamily in
theorem measurable_pairing_step : Measurable fun a ↦ asymptoticJetPairing s z (ξ.step a) := by
  have up : Monotone fun x : CompletedSubspaceFamily Λ M ↦ asymptoticJetPairing s z x - asymptoticJetPairing s (z ⊓ 0) x := fun y x h ↦ by
    linarith [slope_pairing_sub_mono s h (z := z ⊓ 0) (z' := z) fun _ ↦ inf_le_left]
  have down : Antitone fun x : CompletedSubspaceFamily Λ M ↦ asymptoticJetPairing s (z ⊓ 0) x := fun y x h ↦ by
    linarith [slope_pairing_sub_mono s h (z := z ⊓ 0) (z' := 0) fun _ ↦ inf_le_right, slope_pairing_zero s x, slope_pairing_zero s y]
  simpa [Function.comp_def, Pi.add_def] using (up.comp_antitone ξ.anti).measurable.add (down.comp ξ.anti).measurable

open ValuedFiltration CompletedFamilyFiltration in
theorem integrable_centered_local_pairing : Integrable (centeredStepValue (CompletedSubspaceFamily.asymptoticJetPairing s z) ξ) := by
  refine integrable_centered_step_of_bounds (hi := fun a ↦ conePairing (unitStep ((ξ.evaluationFiber s).step a)) z) (measurable_pairing_step ξ s z) ?_ ?_
    fun a ↦ ⟨inner_const_le_subspace_pairing s z _, subspace_pairing_le_eval_inner s z _⟩
  · simpa only [show (constantLift Λ z).slopeMoment = z.slopeMoment from slope_moment_map_valuation_preserving _ _ _ _, completed_local_pairing_top] using integrable_centered_weighted_tail ξ (constantLift Λ z)
  · simpa only [completed_local_pairing_top] using integrable_centered_weighted_tail (ξ.evaluationFiber s) z

open CompletedFamilyFiltration CompletedSubspaceFamily ValuedFiltration in
theorem tendsto_asymptotic_pairing_truncate : Tendsto (fun A : ℝ≥0 ↦ asymptoticJetPairing s (z.truncateRange A) ξ) atTop (𝓝 (asymptoticJetPairing s z ξ)) := by
  have I := integrable_centered_local_pairing ξ s
  simp only [CompletedFamilyFiltration.asymptoticJetPairing, filtration_integral_eq_centered_integral (I _)]
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun A ↦ (I _).aestronglyMeasurable)
    (.of_forall fun A ↦ .of_forall fun a ↦ ?_) ((I (z ⊓ 0)).abs.add (I (z ⊔ 0)).abs) (.of_forall fun a ↦ ?_)
  · obtain ⟨h₁, h₂⟩ := truncate_mem_Icc_inf_sup_zero A z
    refine le_trans ?_ (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
    have := slope_pairing_sub_mono s (le_top : ξ.step a ≤ ⊤) h₁
    have := slope_pairing_sub_mono s (le_top : ξ.step a ≤ ⊤) h₂
    have := slope_pairing_sub_mono s (bot_le : ⊥ ≤ ξ.step a) h₁
    have := slope_pairing_sub_mono s (bot_le : ⊥ ≤ ξ.step a) h₂
    simp only [Real.norm_eq_abs, centeredStepValue, completed_local_pairing_bot] at *
    split_ifs
    · rw [max_comm]
      exact abs_le_max_abs_abs (by linarith) (by linarith)
    · exact abs_le_max_abs_abs (by linarith) (by linarith)
  have c := fun x : CompletedSubspaceFamily Λ M ↦ ((continuous_local_pairing_test s x).tendsto z).comp (tendsto_truncate_range_atTop z)
  unfold centeredStepValue
  split_ifs
  · exact (c (ξ.step a)).sub (c ⊤)
  · simpa only [sub_zero, Function.comp_def] using c (ξ.step a)

open CompletedSubspaceFamily ValuedFiltration in
theorem continuous_truncated_pairing (A : ℝ≥0) : Continuous (CompletedFamilyFiltration.asymptoticJetPairing s (z.truncateRange A) : CompletedFamilyFiltration Λ M → ℝ) := by
  have hz := bounded_support_truncate_range z A
  refine (LipschitzWith.of_le_add_mul' (A * √(totalValuation (CompletedSubspaceFamily Λ M))) fun ξ η ↦ ?_).continuous
  refine sub_le_iff_le_add'.1 (filtration_integral_sub_le_dist A.2 (sub_le_rank_dist_of_ordered_abs_bound fun x y h ↦ ?_) (integrable_centered_local_pairing ξ s _) (integrable_centered_local_pairing η s _))
  have h₁ := slope_pairing_sub_mono s h (z := const (-(A : ℝ))) (z' := z.truncateRange A) fun a ↦ by
    rw [step_const_cut]; split_ifs with ha
    exacts [(hz.low a ha).ge, bot_le]
  have h₂ := slope_pairing_sub_mono s h (z := z.truncateRange A) (z' := const A) fun a ↦ by
    rw [step_const_cut]; split_ifs with ha
    exacts [le_top, (hz.high a (not_le.1 ha)).le]
  simp only [← translate_zero_eq_const, slope_pairing_shift, slope_pairing_zero] at h₁ h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- An inequality between jointly continuous functions extends from all pairs of finite filtrations at common levels. -/
theorem le_of_le_on_finite_filtration_pairs {F G : _ → _ → ℝ} (hF : Continuous fun p : _ × _ ↦ F p.1 p.2)
    (hG : Continuous fun p : _ × _ ↦ G p.1 p.2)
    (h : ∀ f (c c' : FiniteGradedFamilyFiltration M), F (c.toCompletedFiltration Λ f) (c'.toCompletedFiltration Λ f) ≤ G (c.toCompletedFiltration Λ f) (c'.toCompletedFiltration Λ f)) ξ η :
    F ξ η ≤ G ξ η := by
  refine (isClosed_le hF hG).closure_subset (a := (ξ, η)) (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
  obtain ⟨f, -, c, c', hc, hc'⟩ := CompletedFamilyFiltration.exists_common_high_level_filtration ξ η (half_pos hε) 0
  exact ⟨(c.toCompletedFiltration Λ f, c'.toCompletedFiltration Λ f), h f c c',
    (Prod.dist_eq ..).trans_lt (max_lt (by linarith) (by linarith))⟩

/-- An inequality between continuous functions on completed filtrations extends from all finite level filtrations. -/
theorem le_of_le_on_finite_filtrations {F G : _ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ f (c : FiniteGradedFamilyFiltration M), F (c.toCompletedFiltration Λ f) ≤ G (c.toCompletedFiltration Λ f)) ξ : F ξ ≤ G ξ :=
  le_of_le_on_finite_filtration_pairs (F := fun ξ _ ↦ F ξ) (G := fun ξ _ ↦ G ξ) (hF.comp continuous_fst) (hG.comp continuous_fst)
    (fun f c _ ↦ h f c) ξ ξ

end CompletedFiltrationPairings
namespace CompletedFamilyFiltration
theorem completed_filtration_pairing_zero : asymptoticJetPairing s (0 : M.F) ξ = 0 := by
  simp [asymptoticJetPairing, ValuedFiltration.integratedFiltrationDegree, CompletedSubspaceFamily.slope_pairing_zero]
open CompletedFiltrationPairings in
theorem completed_pairing_sub_le_family_dist : asymptoticJetPairing s z ξ - asymptoticJetPairing s z η ≤ radialNorm z * dist ξ η :=
  le_of_tendsto_of_tendsto' ((tendsto_asymptotic_pairing_truncate ξ s z).sub (tendsto_asymptotic_pairing_truncate η s z))
    (((ValuedFiltration.tendsto_truncate_range_atTop z).dist tendsto_const_nhds).mul_const _) fun A ↦
    le_of_le_on_finite_filtration_pairs (F := fun ξ η ↦ asymptoticJetPairing s (z.truncateRange A) ξ - asymptoticJetPairing s (z.truncateRange A) η)
      (G := fun ξ η ↦ radialNorm (z.truncateRange A) * dist ξ η) (by have := continuous_truncated_pairing (Λ := Λ) s z A; fun_prop) (continuous_const.mul continuous_dist) (fun f c c' ↦ by
      have q := level_pairing_mixed_sub_le (Λ := Λ) c c' f s (z.truncateRange A) 0
      rwa [completed_filtration_pairing_zero, completed_filtration_pairing_zero, sub_zero, sub_zero] at q) ξ η
end CompletedFamilyFiltration
namespace CompletedFiltrationPairings
@[fun_prop] theorem continuous_local_pairing : Continuous (CompletedFamilyFiltration.asymptoticJetPairing s z : CompletedFamilyFiltration Λ M → ℝ) :=
  (LipschitzWith.of_le_add_mul' (radialNorm z) fun ξ η ↦ by linarith [CompletedFamilyFiltration.completed_pairing_sub_le_family_dist ξ η s z]).continuous
theorem continuous_filtration_eval : Continuous fun ξ : CompletedFamilyFiltration Λ M ↦ ξ.evaluationFiber s :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun ξ η ↦ by simpa using CompletedFamilyFiltration.dist_triple_fiber_scaled_le ξ η s).continuous
end CompletedFiltrationPairings
end PolynomialFiltrations
end Shukta
end
end
@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shukta
open MetricCone CompleteCAT0Space
namespace PolynomialFiltrations
variable {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}

namespace CompletedFamilyFiltration
variable (ξ η : CompletedFamilyFiltration Λ M) (s : OnePoint K) (z z' : M.F)
open ValuedFiltration in
theorem pairing_const_family_eq_inner : asymptoticJetPairing s z (constantLift Λ z') = conePairing z z' := by
  rw [asymptoticJetPairing, constantLift, filtration_integral_map_steps, cone_pairing_comm, pairing_eq_integrated_step_degree]
  exact congrArg (integratedFiltrationDegree · z') (funext fun S ↦ CompletedSubspaceFamily.pairing_const_family_eq_inner s z S)
theorem completed_filtration_pairing_smul (a : ℝ≥0) : asymptoticJetPairing s z (a • ξ) = a * asymptoticJetPairing s z ξ := CompletedFiltrationPairings.completed_filtration_pairing_smul s z a ξ
theorem extended_filtration_degree_smul (a : ℝ≥0) : extendedFiltrationDegree (a • ξ) = a * ξ.extendedFiltrationDegree :=
  ValuedFiltration.lintegral_step_smul FractionalDegreeApproximation.completed_degree_bot FractionalDegreeApproximation.completed_degree_top a ξ
theorem slope_pairing_add_le_box : asymptoticJetPairing s z ξ + conePairing (constantLift Λ z') ξ ≤ asymptoticJetPairing s (z ⊞₂ z') ξ :=
  CompletedFiltrationPairings.le_of_le_on_finite_filtrations (F := fun ξ ↦ asymptoticJetPairing s z ξ + conePairing (constantLift Λ z') ξ)
    (by unfold conePairing radialNorm; fun_prop) (CompletedFiltrationPairings.continuous_local_pairing s _) (fun f c ↦ CompletedFiltrationPairings.pairing_add_inner_le_pairing_box c f s z z') ξ
open CompletedFiltrationPairings in
theorem slope_pairing_le_fiber_pairing : asymptoticJetPairing s z ξ ≤ conePairing z (ξ.evaluationFiber s) :=
  le_of_le_on_finite_filtrations (continuous_local_pairing s z)
    (continuous_cone_pairing.comp (continuous_const.prodMk (continuous_filtration_eval s)))
    (fun f c ↦ level_pairing_le_eval_inner c f s z) ξ
theorem slope_pairing_mixed_sub_le_dist : (asymptoticJetPairing s z ξ - asymptoticJetPairing s z' ξ) - (asymptoticJetPairing s z η - asymptoticJetPairing s z' η) ≤ dist z z' * dist ξ η :=
  CompletedFiltrationPairings.le_of_le_on_finite_filtration_pairs (F := fun ξ η ↦ (asymptoticJetPairing s z ξ - asymptoticJetPairing s z' ξ) - (asymptoticJetPairing s z η - asymptoticJetPairing s z' η))
    (G := fun ξ η ↦ dist z z' * dist ξ η) (by fun_prop) (by fun_prop)
    (fun f c c' ↦ CompletedFiltrationPairings.level_pairing_mixed_sub_le c c' f s z z') ξ η
theorem slope_pairing_sub_le_dist_mul_norm : asymptoticJetPairing s z ξ - asymptoticJetPairing s z' ξ ≤ dist z z' * radialNorm ξ :=
  CompletedFiltrationPairings.le_of_le_on_finite_filtrations (G := fun ξ ↦ dist z z' * radialNorm ξ)
    ((CompletedFiltrationPairings.continuous_local_pairing s z).sub (CompletedFiltrationPairings.continuous_local_pairing s z')) (by unfold radialNorm; fun_prop) (fun f c ↦ CompletedFiltrationPairings.level_pairing_sub_le_test_dist c f s z z') ξ
theorem slope_pairing_has_pairing_properties : IsGeodesicConcave fun z ↦ asymptoticJetPairing s z ξ := by
  intro x y t ht
  exact CompletedFiltrationPairings.le_of_le_on_finite_filtrations (F := fun ξ ↦ (1 - t) * asymptoticJetPairing s x ξ + t * asymptoticJetPairing s y ξ) 
    (by fun_prop) (CompletedFiltrationPairings.continuous_local_pairing s _) (fun f c ↦ CompletedFiltrationPairings.is_concave_pairing_to_completed c f s x y t ht) ξ
/-- The completed pairing difference is bounded below by the inner product minus the stated square root error. -/
theorem pairing_sub_ge_inner_sub_error : conePairing ξ η - √(dist z z' ^ 2 + radialNorm ξ ^ 2 - 2 * (asymptoticJetPairing s z' ξ - asymptoticJetPairing s z ξ)) * radialNorm η ≤
    asymptoticJetPairing s z' η - asymptoticJetPairing s z η :=
  CompletedFiltrationPairings.le_of_le_on_finite_filtration_pairs
    (F := fun ξ η ↦ conePairing ξ η - √(dist z z' ^ 2 + radialNorm ξ ^ 2 - 2 * (asymptoticJetPairing s z' ξ - asymptoticJetPairing s z ξ)) * radialNorm η)
    (G := fun _ η ↦ asymptoticJetPairing s z' η - asymptoticJetPairing s z η) (by unfold conePairing radialNorm; fun_prop) (by fun_prop)
    (fun f c c' ↦ CompletedFiltrationPairings.level_pairing_sub_ge_inner_sub_error c c' f s z z') ξ η
theorem slope_pairing_difference_sqrt_bound (h : dist z z' * radialNorm ξ ≤ asymptoticJetPairing s z' ξ - asymptoticJetPairing s z ξ) :
    dist z z' * conePairing ξ η ≤ radialNorm ξ * (asymptoticJetPairing s z' η - asymptoticJetPairing s z η) := by
  rcases (radial_norm_nonneg ξ).eq_or_lt with h0 | h0
  · obtain rfl := radial_norm_eq_zero_iff.1 h0.symm; simp
  have e := pairing_sub_ge_inner_sub_error ((dist z z' / radialNorm ξ).toNNReal • ξ) η s z z'
  have hΔ := le_antisymm (by simpa [dist_comm] using slope_pairing_sub_le_dist_mul_norm ξ s z' z) h
  rw [cone_pairing_smul_left, radial_norm_smul, completed_filtration_pairing_smul, completed_filtration_pairing_smul, ← mul_sub, hΔ, Real.coe_toNNReal _ (div_nonneg dist_nonneg h0.le),
    div_mul_cancel₀ _ h0.ne', div_mul_eq_mul_div] at e
  rw [show dist z z' ^ 2 + dist z z' ^ 2 - 2 * (dist z z' / radialNorm ξ * (dist z z' * radialNorm ξ)) = 0 by field_simp; ring,
    Real.sqrt_zero, zero_mul, sub_zero, div_le_iff₀ h0] at e
  linarith
section
variable {N} (φ : M.toSubspaceSystem.Hom N.toSubspaceSystem)
  (hφ : ∀ A : M.Sub Unit, RankedSubspaceSystem.subspaceRank (M := N) (φ.app Unit A) = RankedSubspaceSystem.subspaceRank A)
theorem hom_evaluation_fiber : (ξ.hom φ hφ).evaluationFiber s = RankedSubspaceSystem.mapFiltration φ hφ (ξ.evaluationFiber s) := rfl
theorem slope_pairing_map_eq : asymptoticJetPairing s (RankedSubspaceSystem.mapFiltration φ hφ z) (ξ.hom φ hφ) = asymptoticJetPairing s z ξ := by
  rw [asymptoticJetPairing, asymptoticJetPairing, hom, ValuedFiltration.filtration_integral_map_steps]; exact congrArg (ValuedFiltration.integratedFiltrationDegree · ξ) (funext (CompletedSubspaceFamily.slope_pairing_map_eq φ hφ s z))
end
theorem change_coordinates_evaluation_fiber [DecidableEq K] γ : (ξ.changeProjectiveCoordinates γ).evaluationFiber s = ξ.evaluationFiber (γ • s) := rfl
open ValuedFiltration in
/-- The projective linear action preserves the inner product and degree and transports the local pairing along its point action. -/
theorem gl_action_filtration_invariants [DecidableEq K] γ : conePairing (ξ.changeProjectiveCoordinates γ) (η.changeProjectiveCoordinates γ) = conePairing ξ η ∧ (ξ.changeProjectiveCoordinates γ).extendedFiltrationDegree = ξ.extendedFiltrationDegree ∧
    asymptoticJetPairing s z (ξ.changeProjectiveCoordinates γ) = asymptoticJetPairing (γ • s) z ξ := by
  refine ⟨pairing_map_of_preserves_inf _ _ _ (CompletedSubspaceFamily.changeProjectiveCoordinates γ).map_inf ξ η,
    lintegral_congr fun a ↦ CompletedSubspaceFamily.degree_gl_action_eq γ _, ?_⟩
  exact (filtration_integral_map_steps _ _ _ _ ξ).trans (congrArg (integratedFiltrationDegree · ξ) (funext (CompletedSubspaceFamily.slope_pairing_change_basis γ s z)))
theorem eval_forward_twist_filtration : ξ.frobeniusAction.evaluationFiber s = ξ.evaluationFiber (Λ.up 1 s) := ValuedFiltration.ext (funext fun _ ↦ CompletedSubspaceFamily.forward_twist_apply _ s)
open ValuedFiltration in
/-- The forward twist preserves inner products and scales the degree and the pairing with a correspondingly scaled test. -/
theorem forward_twist_filtration_invariants : conePairing ξ.frobeniusAction η.frobeniusAction = conePairing ξ η ∧ ξ.frobeniusAction.extendedFiltrationDegree = Λ.q * ξ.extendedFiltrationDegree ∧
    asymptoticJetPairing s ((Λ.q : ℝ≥0) • z) ξ.frobeniusAction = Λ.q * asymptoticJetPairing (Λ.up 1 s) z ξ := by
  refine ⟨pairing_map_of_preserves_inf _ _ _ (fun a b ↦ CompletedSubspaceFamily.frobeniusAction.map_inf a b) ξ η, ?_, ?_⟩
  · rw [extendedFiltrationDegree, extendedFiltrationDegree, ← lintegral_const_mul' _ _ (by simp)]; exact lintegral_congr fun a ↦ CompletedSubspaceFamily.degree_forward_twist_eq_mul _
  · exact (filtration_integral_map_steps _ _ _ _ ξ).trans
      ((congrArg (integratedFiltrationDegree · ξ) (funext (CompletedSubspaceFamily.completed_pairing_forward_twist_smul s z))).trans (filtration_integral_const_mul _ _ ξ))
/-- Reduction increases the filtration inner product and preserves the norm. -/
theorem inner_le_reduction_inner_norm_eq {N : RankedSubspaceSystem.{0} K} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M N) :
    conePairing ξ η ≤ conePairing (ξ.inducedRankedMorphism d) (η.inducedRankedMorphism d) ∧ radialNorm (ξ.inducedRankedMorphism d) = radialNorm ξ :=
  ValuedFiltration.pairing_le_map_and_radial_norm_eq (CompletedSubspaceFamily.inducedRankedMorphism d) (CompletedSubspaceFamily.val_reduced_family d) (CompletedSubspaceFamily.reduced_family_top d) ξ η
end CompletedFamilyFiltration
end PolynomialFiltrations
namespace PolynomialFiltrations
namespace FiltrationDegreeObjectives
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {k : ℕ}

theorem projective_matrix_det_ne_zero (v : OnePoint K) : (projectiveChartMatrix v).det ≠ 0 := by simp [projective_chart_det_eq_one]

/-- An injective finite enumeration has precisely the given set of projective points as its range. -/
structure EnumeratesProjectivePoints (N : Finset (OnePoint K)) (nd : Fin k → OnePoint K) : Prop where
  inj : Function.Injective nd
  mem : ∀ v, v ∈ N ↔ v ∈ Set.range nd

omit [Field K] in
theorem enumerates_projective_points_equivFin (N : Finset (OnePoint K)) : EnumeratesProjectivePoints N N.toList.get :=
  ⟨List.nodup_iff_injective_get.1 N.nodup_toList, fun _ ↦ Finset.mem_toList.symm.trans List.mem_iff_get⟩

omit [Field K] in
theorem EnumeratesProjectivePoints.sum_eq_sum_enumeration {N : Finset (OnePoint K)} {nd : Fin k → OnePoint K} (h : EnumeratesProjectivePoints N nd) (F : OnePoint K → ℝ) :
    ∑ v ∈ N, F v = ∑ i, F (nd i) := by
  classical
  rw [← Finset.sum_image h.inj.injOn]
  congr
  ext
  simp [h.mem]

/-- Constructs finite filtration data from distinct projective points with integrally bounded test filtrations. -/
def configOfDistinctPoints {nd : Fin k → OnePoint K} (inj : Function.Injective nd) (z : Fin k → M.F) (R : Fin k → ℕ)
    (int : ∀ v, IsBoundedIntegralFiltration (z v) (R v)) : DivisorFiltrationData M k where
  g v := projectiveChartMatrix (nd v)
  det _ := projective_matrix_det_ne_zero _
  pairwise_distinct_directions v w h := by
    have := inj.ne h
    revert this
    dsimp only
    cases nd v <;> cases nd w <;> simp [projectiveChartMatrix, eq_comm]
  z := z
  R := R
  int := int

variable (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedGradedFamily M)

def familyDivisorDegree := ∑ v, 𝔟.asymptoticJetPairing (projectiveChartMatrix (nd v)) (z v) - 𝔟.degreeDefect

theorem config_objective_eq_indexed (inj : Function.Injective nd) R int : (configOfDistinctPoints inj z R int).familyDivisorDegree 𝔟 = familyDivisorDegree nd z 𝔟 :=
  congrArg (· - 𝔟.degreeDefect) <| Finset.sum_congr rfl fun v _ ↦
    (SaturatedGradedFamily.slope_pairing_eq_at_cutoff (projective_matrix_det_ne_zero _) 𝔟 (int v)).symm

def shiftedIntegralRounding (θ : ℝ) (z : M.F) : M.F := (z.translateLevels θ).discretizeLevels 1 0 one_pos

theorem shifted_rounding_step θ (z : M.F) a : (shiftedIntegralRounding θ z).step a = z.step (⌈a⌉ - θ) := by
  simp [shiftedIntegralRounding]

theorem bounded_steps_shift_round {z : M.F} {R} (h : z.HasPrimeSupportInClosedInterval R) {θ} (hθ : θ ∈ Set.Icc 0 1) :
    IsBoundedIntegralFiltration (shiftedIntegralRounding θ z) (⌈R⌉₊ + 1) := by
  refine ⟨fun a ↦ by simp [shifted_rounding_step], ?_, ?_⟩ <;> rw [shifted_rounding_step]
  · apply h.low
    simp
    linarith [hθ.1, Nat.le_ceil R, Int.ceil_lt_add_one (-1 + -(⌈R⌉₊ : ℝ))]
  · apply h.high
    simp
    linarith [hθ.2, Nat.le_ceil R]

private theorem monotone_pairing_shift_round_point v z :
    Monotone fun θ ↦ 𝔟.asymptoticJetPairing (projectiveChartMatrix v) (shiftedIntegralRounding θ z) := fun θ θ' hθ ↦
  SaturatedGradedFamily.slope_pairing_mono (projective_matrix_det_ne_zero v) 𝔟 fun a ↦ by
    simpa only [shifted_rounding_step] using z.anti (by linarith)

theorem intervalIntegrable_rounded_pairing (𝔟 : SaturatedGradedFamily M) (v : OnePoint K) z :
    IntervalIntegrable (fun θ ↦ 𝔟.asymptoticJetPairing (projectiveChartMatrix v) (shiftedIntegralRounding θ z)) volume 0 1 :=
  (monotone_pairing_shift_round_point 𝔟 v z).intervalIntegrable

/-- Averaging the objective over all unit shifts before rounding recovers the original objective. -/
theorem objective_eq_integral_shift_round : familyDivisorDegree nd z 𝔟 = ∫ θ in 0..1, familyDivisorDegree nd (fun v ↦ shiftedIntegralRounding θ (z v)) 𝔟 := by
  simp [familyDivisorDegree, intervalIntegral.integral_sub (Monotone.intervalIntegrable fun _ _ hθ ↦ Finset.sum_le_sum fun v _ ↦ monotone_pairing_shift_round_point 𝔟 (nd v) (z v) hθ),
    intervalIntegral.integral_finsetSum fun v _ ↦ intervalIntegrable_rounded_pairing 𝔟 (nd v) (z v)]
  exact Finset.sum_congr rfl fun v _ ↦ SaturatedGradedFamily.slope_pairing_eq_integral_slices (projective_matrix_det_ne_zero _) 𝔟 _

variable {nd z 𝔟}

theorem intervalIntegrable_rounded_objective : IntervalIntegrable (fun θ ↦ familyDivisorDegree nd (fun v ↦ shiftedIntegralRounding θ (z v)) 𝔟) volume 0 1 :=
  Monotone.intervalIntegrable fun _ _ hθ ↦ sub_le_sub_right (Finset.sum_le_sum fun _ _ ↦ monotone_pairing_shift_round_point 𝔟 _ _ hθ) _

variable (Λ : IsAdmissibleReindexing K)

theorem level_scale_zero : Λ.Q 0 = 1 := by simp [IsAdmissibleReindexing.Q]
theorem injective_inverse_point_twist f : Function.Injective (Λ.inverseIterate f) :=
  Option.map_injective (Λ.φ.symm.injective.iterate f)

variable [Infinite K] {R : ℝ} {upperGradedFamily : SaturatedGradedFamily M}

/-- Sums the normalized local pairings at the selected points and subtracts the normalized level degree. -/
def normalizedLevelObjective (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : SaturatedGradedFamily M) :=
  ∑ v ∈ N, 𝔟.normalizedLevelPairing Λ f v (z v) - 𝔟.degreeDefect / Λ.Q f

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F}

omit [Infinite K] in
/-- The normalized objective agrees with the indexed objective on the inverse-twisted enumeration after scaling the test filtrations and dividing by the level scale. -/
theorem EnumeratesProjectivePoints.level_objective_eq_indexed_div (hN : EnumeratesProjectivePoints N nd) f 𝔟 :
    normalizedLevelObjective Λ N z f 𝔟 = familyDivisorDegree (Λ.inverseIterate f ∘ nd) (fun i ↦ Λ.Q f • z (nd i)) 𝔟 / Λ.Q f := by
  simp [normalizedLevelObjective, familyDivisorDegree, SaturatedGradedFamily.normalizedLevelPairing, sub_div, Finset.sum_div, hN.sum_eq_sum_enumeration]

/-- The normalized level objective is supermodular for bounded tests and finite-degree level families. -/
theorem level_objective_add_le_sup_add_inf (hz : ∀ v, (z v).HasPrimeSupportInClosedInterval R) (f : ℕ) (h : 𝔟.HasBoundedDegreeDefect) (h' : upperGradedFamily.HasBoundedDegreeDefect) :
    normalizedLevelObjective Λ N z f 𝔟 + normalizedLevelObjective Λ N z f upperGradedFamily ≤ normalizedLevelObjective Λ N z f (𝔟.ofWeightedSteps upperGradedFamily) + normalizedLevelObjective Λ N z f (𝔟.meet_closed upperGradedFamily) := by
  have hE := enumerates_projective_points_equivFin N
  simp only [hE.level_objective_eq_indexed_div Λ f, ← add_div]
  gcongr ?_ / _
  repeat rw [objective_eq_integral_shift_round]
  simp only [← intervalIntegral.integral_add intervalIntegrable_rounded_objective intervalIntegrable_rounded_objective]
  refine intervalIntegral.integral_mono_on zero_le_one (.add intervalIntegrable_rounded_objective intervalIntegrable_rounded_objective)
    (.add intervalIntegrable_rounded_objective intervalIntegrable_rounded_objective) fun θ hθ ↦ ?_
  simpa only [config_objective_eq_indexed] using (configOfDistinctPoints ((injective_inverse_point_twist Λ f).comp hE.inj) _ _
    fun v ↦ bounded_steps_shift_round ((hz (N.toList.get v)).smul (Λ.Q f)) hθ).bundle_pairing_add_le_sup_add_inf h h'

theorem normalized_level_objective_le_reduced {M' : RankedSubspaceSystem.{0} K} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') (hz : ∀ v, (z v).HasPrimeSupportInClosedInterval R) f (h : 𝔟.HasBoundedDegreeDefect) :
    normalizedLevelObjective Λ N z f 𝔟 ≤ normalizedLevelObjective Λ N (fun v ↦ d.actOnFiltration2 (z v)) f (𝔟.inducedRankedMorphism d) := by
  have hE := enumerates_projective_points_equivFin N
  have hs v := (hz v).smul (Λ.Q f)
  have i := (injective_inverse_point_twist Λ f).comp hE.inj
  have hd v : (d.actOnFiltration2 (Λ.Q f • z v)).HasPrimeSupportInClosedInterval (Λ.Q f * R) :=
    ⟨fun a ha ↦ by simp [(hs v).low a ha, d.image_top_eq_top], fun a ha ↦ by simp [(hs v).high a ha, d.morphism_image_bot]⟩
  simp only [hE.level_objective_eq_indexed_div Λ f]
  gcongr
  repeat rw [objective_eq_integral_shift_round]
  refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_rounded_objective intervalIntegrable_rounded_objective fun θ hθ ↦ ?_
  simpa only [config_objective_eq_indexed, d.filtration_morphism_smul] using
    (configOfDistinctPoints i _ _ fun v ↦ bounded_steps_shift_round (hs (N.toList.get v)) hθ).bundle_pairing_le_of_system_map d
    (configOfDistinctPoints i _ _ fun v ↦ bounded_steps_shift_round (hd (N.toList.get v)) hθ) rfl rfl (fun _ ↦ rfl) h

end FiltrationDegreeObjectives
end PolynomialFiltrations
open MetricCone CompleteCAT0Space ContinuousValuedLattice
namespace PolynomialFiltrations
namespace FiltrationDegreeObjectives
variable {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {x y : CompletedSubspaceFamily Λ M} {ε δ : ℝ}

/-- Sums the local pairings of a completed subspace family at the specified points and subtracts its real degree. -/
def subspaceDegreeObjective (x : CompletedSubspaceFamily Λ M) := ∑ v ∈ N, CompletedSubspaceFamily.asymptoticJetPairing v (z v) x - x.degreeDefect.toReal

alias completed_local_pairing_bot := CompletedFiltrationPairings.completed_local_pairing_bot
alias completed_degree_bot := FractionalDegreeApproximation.completed_degree_bot
alias completed_degree_top := FractionalDegreeApproximation.completed_degree_top
theorem subspace_objective_bot : subspaceDegreeObjective N z (⊥ : CompletedSubspaceFamily Λ M) = 0 := by simp [subspaceDegreeObjective, completed_local_pairing_bot, completed_degree_bot]
theorem subspace_objective_top : subspaceDegreeObjective N z (⊤ : CompletedSubspaceFamily Λ M) = ∑ v ∈ N, (z v).slopeMoment := by simp [subspaceDegreeObjective, CompletedFiltrationPairings.completed_local_pairing_top, completed_degree_top]

theorem gen_degree_ne_top f (𝔟 : SaturatedGradedFamily M) (h : 𝔟.HasBoundedDegreeDefect) : (CompletedSubspaceFamily.gen Λ f 𝔟 h).degreeDefect ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (CompletedSubspaceFamily.degree_gen_le_normalized_degree f 𝔟 h)

theorem degree_sup_inf_ne_top (hx : x.degreeDefect ≠ ∞) (hy : y.degreeDefect ≠ ∞) : (x ⊔ y).degreeDefect ≠ ∞ ∧ (x ⊓ y).degreeDefect ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (CompletedSubspaceFamily.completed_degree_sup_add_inf_le x y))

open CompletedSubspaceFamily in
variable (Λ) in
theorem normalized_level_objective_le_gen (f : ℕ) {𝔟} (h : 𝔟.HasBoundedDegreeDefect) : normalizedLevelObjective Λ N z f 𝔟 ≤ subspaceDegreeObjective N z (gen Λ f 𝔟 h) := by
  simp only [normalizedLevelObjective, subspaceDegreeObjective, completed_pairing_gen]
  exact sub_le_sub_left (ENNReal.toReal_le_of_le_ofReal (div_nonneg 𝔟.degree_defect_nonneg (Λ.Q f).coe_nonneg) (degree_gen_le_normalized_degree f 𝔟 h)) _

open Finset CompletedSubspaceFamily in
theorem exists_sum_pairing_modulus (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : CompletedSubspaceFamily Λ M, valuationDistance x y ≤ δ → ∑ v ∈ N, asymptoticJetPairing v (z v) x ≤ ∑ v ∈ N, asymptoticJetPairing v (z v) y + ε := by
  set S := ∑ v ∈ N, radialNorm (z v)
  have hS : 0 ≤ S := sum_nonneg fun v _ ↦ radial_norm_nonneg _
  refine ⟨(ε / (S + 1)) ^ 2, by positivity, fun x y hxy ↦ ?_⟩
  have key := sum_le_sum fun v (_ : v ∈ N) ↦
    (bundle_slope_pairing_sub_le v (z v) x y).trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hxy).trans_eq (Real.sqrt_sq (by positivity))) (radial_norm_nonneg _))
  rw [sum_sub_distrib, ← sum_mul, mul_div_assoc', le_div_iff₀ (by positivity)] at key
  nlinarith

theorem exists_subspace_objective_upper_bound y (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : CompletedSubspaceFamily Λ M, x.degreeDefect ≠ ∞ → valuationDistance y x ≤ δ → subspaceDegreeObjective N z x ≤ subspaceDegreeObjective N z y + ε := by
  obtain ⟨δ, hδ, H⟩ := exists_sum_pairing_modulus N z (half_pos hε)
  by_contra! hno
  choose u hu using fun n : ℕ ↦ hno (min δ (1 / (n + 1))) (lt_min hδ Nat.one_div_pos_of_nat)
  unfold subspaceDegreeObjective at hu
  have b n : (u n).degreeDefect.toReal ≤ y.degreeDefect.toReal - ε / 2 := by linarith [(hu n).2.2, H _ y ((valuation_distance_comm _ _).trans_le ((hu n).2.1.trans (min_le_left _ _)))]
  have := CompletedSubspaceFamily.degree_le_of_tendsto_dist_zero u y _ (squeeze_zero (fun n ↦ valuation_distance_nonneg _ _)
    (fun n ↦ (valuation_distance_comm _ _).trans_le ((hu n).2.1.trans (min_le_right _ _))) tendsto_one_div_add_atTop_nhds_zero_nat) fun n ↦ (ENNReal.ofReal_toReal (hu n).1).symm.trans_le (ENNReal.ofReal_le_ofReal (b n))
  linarith [ENNReal.toReal_le_of_le_ofReal (ENNReal.toReal_nonneg.trans (b 0)) this]

theorem eventually_exists_gen_objective_approx (hx : x.degreeDefect ≠ ∞) (hε : 0 < ε) (hδ : 0 < δ) : ∀ᶠ f in atTop, ∃ (𝔟 : SaturatedGradedFamily M) (h : 𝔟.HasBoundedDegreeDefect),
    valuationDistance x (CompletedSubspaceFamily.gen Λ f 𝔟 h) ≤ δ ∧ subspaceDegreeObjective N z x ≤ normalizedLevelObjective Λ N z f 𝔟 + ε := by
  obtain ⟨η, hη, H⟩ := exists_sum_pairing_modulus N z (half_pos hε)
  filter_upwards [CompletedFamilyPairings.valuation_limit_comparison x hx (lt_min hδ (lt_min hη (half_pos hε)))] with f ⟨𝔟, h, n, hd⟩
  refine ⟨𝔟, h, n.trans (min_le_left _ _), ?_⟩
  have c := H x _ (n.trans ((min_le_right _ _).trans (min_le_left _ _)))
  simp only [subspaceDegreeObjective, normalizedLevelObjective, CompletedSubspaceFamily.completed_pairing_gen] at c ⊢
  linarith [min_le_right δ (min η (ε / 2)), min_le_right η (ε / 2)]

section Bounded
variable {z} {R} (hz : ∀ v, (z v).HasPrimeSupportInClosedInterval R)
include hz

/-- For bounded test filtrations, the subspace degree objective is supermodular on finite-degree families. -/
theorem bounded_objective_add_le_sup_add_inf (hx : x.degreeDefect ≠ ∞) (hy : y.degreeDefect ≠ ∞) :
    subspaceDegreeObjective N z x + subspaceDegreeObjective N z y ≤ subspaceDegreeObjective N z (x ⊔ y) + subspaceDegreeObjective N z (x ⊓ y) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have q := half_pos (half_pos hε)
  obtain ⟨δ₁, h₁, H₁⟩ := exists_subspace_objective_upper_bound N z (x ⊔ y) q
  obtain ⟨δ₂, h₂, H₂⟩ := exists_subspace_objective_upper_bound N z (x ⊓ y) q
  have hδ : 0 < min δ₁ δ₂ / 2 := by positivity
  obtain ⟨f, ⟨𝔞, ha, n₁, d₁⟩, 𝔟, hb, n₂, d₂⟩ :=
    ((eventually_exists_gen_objective_approx N z hx q hδ).and (eventually_exists_gen_objective_approx N z hy q hδ)).exists
  have e := (valuation_dist_sup_inf_le_add x _ y _).trans (add_le_add n₁ n₂)
  rw [← CompletedSubspaceFamily.gen_sup_eq, ← CompletedSubspaceFamily.gen_inf_eq] at e
  linarith [level_objective_add_le_sup_add_inf Λ (N := N) hz f ha hb, normalized_level_objective_le_gen Λ N z f (ha.ofWeightedSteps hb),
    normalized_level_objective_le_gen Λ N z f (ha.meet_closed hb),
    H₁ _ (gen_degree_ne_top f _ _) ((le_of_add_le_of_nonneg_left e (valuation_distance_nonneg ..)).trans (by linarith [min_le_left δ₁ δ₂])),
    H₂ _ (gen_degree_ne_top f _ _) ((le_of_add_le_of_nonneg_right e (valuation_distance_nonneg ..)).trans (by linarith [min_le_right δ₁ δ₂]))]

open CompletedSubspaceFamily in
theorem bounded_subspace_objective_le_reduced {M' : RankedSubspaceSystem.{0} K} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') (hx : x.degreeDefect ≠ ∞) :
    subspaceDegreeObjective N z x ≤ subspaceDegreeObjective N (fun v ↦ d.actOnFiltration2 (z v)) (inducedRankedMorphism d x) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, H⟩ := exists_subspace_objective_upper_bound N (fun v ↦ d.actOnFiltration2 (z v)) (inducedRankedMorphism d x) (half_pos hε)
  obtain ⟨f, 𝔟, h, n, hd⟩ := (eventually_exists_gen_objective_approx N z hx (half_pos hε) hδ).exists
  linarith [normalized_level_objective_le_reduced Λ (N := N) d hz f h, H _ (ne_top_of_le_ne_top (gen_degree_ne_top f 𝔟 h) (reduced_family_degree_le d _))
    ((valuation_distance_image_le (inducedRankedMorphism d).mono (val_reduced_family d) _ _).trans n), reduced_family_gen d f h ▸
    normalized_level_objective_le_gen Λ N (fun v ↦ d.actOnFiltration2 (z v)) f (𝔟.induced_family_rank_defect_and_fibers d h).1]
end Bounded

variable {N z} in
theorem tendsto_subspace_objective_truncate (x : CompletedSubspaceFamily Λ M) :
    Tendsto (fun A : ℝ≥0 ↦ subspaceDegreeObjective N (fun v ↦ (z v).truncateRange A) x) atTop (𝓝 (subspaceDegreeObjective N z x)) :=
  (tendsto_finsetSum _ fun v _ ↦ ((CompletedFiltrationPairings.continuous_local_pairing_test v x).tendsto (z v)).comp
      (ValuedFiltration.tendsto_truncate_range_atTop (z v))).sub_const _

/-- The subspace degree objective is supermodular on finite-degree families. -/
theorem subspace_objective_add_le_sup_add_inf (hx : x.degreeDefect ≠ ∞) (hy : y.degreeDefect ≠ ∞) :
    subspaceDegreeObjective N z x + subspaceDegreeObjective N z y ≤ subspaceDegreeObjective N z (x ⊔ y) + subspaceDegreeObjective N z (x ⊓ y) :=
  le_of_tendsto_of_tendsto' ((tendsto_subspace_objective_truncate x).add (tendsto_subspace_objective_truncate y))
    ((tendsto_subspace_objective_truncate _).add (tendsto_subspace_objective_truncate _))
    fun A ↦ bounded_objective_add_le_sup_add_inf N (fun v ↦ ValuedFiltration.bounded_support_truncate_range (z v) A) hx hy

/-- The subspace degree objective increases under simultaneous reduction of the family and the tests. -/
theorem subspace_objective_le_reduced {M'} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') (hx : x.degreeDefect ≠ ∞) :
    subspaceDegreeObjective N z x ≤ subspaceDegreeObjective N (fun v ↦ d.actOnFiltration2 (z v)) (CompletedSubspaceFamily.inducedRankedMorphism d x) := by
  have clip A (y : M.F) : d.actOnFiltration2 (y.truncateRange A) = (d.actOnFiltration2 y).truncateRange A := ValuedFiltration.map_valuation_preserving_truncate _ _ _ A y
  refine le_of_tendsto_of_tendsto' (tendsto_subspace_objective_truncate x) ?_
    fun A ↦ bounded_subspace_objective_le_reduced N (fun v ↦ ValuedFiltration.bounded_support_truncate_range (z v) A) d hx
  simp only [clip]
  exact tendsto_subspace_objective_truncate _

end FiltrationDegreeObjectives
end PolynomialFiltrations
end Shukta
namespace Shukta
open MetricCone CompleteCAT0Space
namespace PolynomialFiltrations
namespace FiltrationDegreeObjectives
open CompletedFamilyFiltration ValuedFiltration
variable {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K} (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : CompletedFamilyFiltration Λ M}

/-- The filtration has finitely many distinct steps and every step has finite completed degree. -/
structure HasFiniteStepsOfFiniteDegree (ξ : CompletedFamilyFiltration Λ M) : Prop where
  fin : (Set.range ξ.step).Finite
  dg : ∀ a, (ξ.step a).degreeDefect ≠ ∞

theorem HasFiniteStepsOfFiniteDegree.extended_degree_eq_integral_finite_steps (h : HasFiniteStepsOfFiniteDegree ξ) : ξ.extendedFiltrationDegree = ENNReal.ofReal (∫ a, (ξ.step a).degreeDefect.toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_apply_step_of_finite_range h.fin (fun S ↦ S.degreeDefect.toReal)
    (by simp [completed_degree_bot]) (by simp [completed_degree_top])) (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
  exact lintegral_congr fun a ↦ (ENNReal.ofReal_toReal (h.dg a)).symm

theorem HasFiniteStepsOfFiniteDegree.has_finite_degree (h : HasFiniteStepsOfFiniteDegree ξ) : ξ.HasFiniteFiltrationDegree :=
  h.extended_degree_eq_integral_finite_steps.trans_ne ENNReal.ofReal_ne_top

theorem HasFiniteStepsOfFiniteDegree.objective_eq_step_integral (h : HasFiniteStepsOfFiniteDegree ξ) : divisorDegree N z ξ = integratedFiltrationDegree (subspaceDegreeObjective N z) ξ := by
  unfold subspaceDegreeObjective
  simp [filtration_integral_sub h.fin, filtration_integral_finset_sum h.fin, filtration_integral_eq_integral_step h.fin, completed_local_pairing_bot, completed_degree_bot,
    completed_degree_top, divisorDegree, degreeDefect, h.extended_degree_eq_integral_finite_steps, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg), asymptoticJetPairing]

theorem finite_degree_steps_to_completed (c : FiniteGradedFamilyFiltration M) f : HasFiniteStepsOfFiniteDegree (c.toCompletedFiltration Λ f) :=
  ⟨(c.fin.dependent_image fun b hb ↦ CompletedSubspaceFamily.gen Λ f b (hb.choose_spec ▸ c.deg _)).subset fun _ ⟨a, e⟩ ↦ ⟨_, ⟨a, rfl⟩, e⟩,
    fun a ↦ gen_degree_ne_top f _ (c.deg a)⟩

theorem HasFiniteStepsOfFiniteDegree.box (h : HasFiniteStepsOfFiniteDegree ξ) (h' : HasFiniteStepsOfFiniteDegree η) :
    HasFiniteStepsOfFiniteDegree (ξ ⊞₂ η) ∧ divisorDegree N z ξ + divisorDegree N z η ≤ divisorDegree N z (ξ ⊞₂ η) := by
  obtain ⟨le, mem⟩ := degree_add_le_box_and_steps_mem (subspaceDegreeObjective N z)
    ⟨{x | x.degreeDefect ≠ ∞}, fun _ hx _ hy ↦ (degree_sup_inf_ne_top hx hy).1, fun _ hx _ hy ↦ (degree_sup_inf_ne_top hx hy).2⟩ (subspace_objective_bot N z)
    (fun _ ha _ ↦ subspace_objective_add_le_sup_add_inf N z ha) h.fin h'.fin h.dg h'.dg
  have hb : HasFiniteStepsOfFiniteDegree (ξ ⊞₂ η) := ⟨finite_range_box h.fin h'.fin, mem⟩
  exact ⟨hb, by rwa [h.objective_eq_step_integral, h'.objective_eq_step_integral, hb.objective_eq_step_integral]⟩

open CompletedSubspaceFamily in
theorem HasFiniteStepsOfFiniteDegree.inducedRankedMorphism {M'} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') (h : HasFiniteStepsOfFiniteDegree ξ) :
    HasFiniteStepsOfFiniteDegree (ξ.inducedRankedMorphism d) ∧ divisorDegree N z ξ ≤ divisorDegree N (fun v ↦ d.actOnFiltration2 (z v)) (ξ.inducedRankedMorphism d) := by
  have hb : HasFiniteStepsOfFiniteDegree (ξ.inducedRankedMorphism d) := ⟨finite_step_range_map_steps _ _ _ h.fin,
    fun a ↦ ne_top_of_le_ne_top (h.dg a) (reduced_family_degree_le d _)⟩
  erw [h.objective_eq_step_integral, hb.objective_eq_step_integral, filtration_integral_map_steps]
  refine ⟨hb, filtration_integral_mono_of_top_eq h.fin ?_ ?_ ?_ fun a ↦ subspace_objective_le_reduced N z d (h.dg a)⟩ <;>
    simp [map_bot_of_val_preserving _ (val_reduced_family d), reduced_family_top, subspace_objective_bot, subspace_objective_top,
      RankedSubspaceSystem.RankPreservingSubspaceMorphism.morphism_filtration_first_moment]

theorem continuous_sum_local_pairings : Continuous fun ξ : CompletedFamilyFiltration Λ M ↦ ∑ v ∈ N, asymptoticJetPairing v (z v) ξ := by
  fun_prop

/-- Convergent lower bounds for the objectives pass to the limit filtration, which has finite degree. -/
theorem objective_ge_of_tendsto_lower_bounds {x : ℕ → CompletedFamilyFiltration Λ M} {low c} (hx : Tendsto x atTop (𝓝 ξ))
    (fin : ∀ n, (x n).HasFiniteFiltrationDegree) (hc : Tendsto low atTop (𝓝 c)) (le : ∀ n, low n ≤ divisorDegree N z (x n)) :
    ξ.HasFiniteFiltrationDegree ∧ c ≤ divisorDegree N z ξ := by
  have h := (((continuous_sum_local_pairings N z).tendsto ξ).comp hx).sub hc
  have lim := (extended_degree_le_liminf ξ x hx).trans ((liminf_le_liminf (.of_forall fun n ↦
    (ENNReal.ofReal_toReal (fin n)).symm.trans_le (ENNReal.ofReal_le_ofReal (le_sub_comm.1 (le n))))).trans_eq (ENNReal.tendsto_ofReal h).liminf_eq)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top lim, le_sub_comm.1 (ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto' h fun n ↦ ENNReal.toReal_nonneg.trans (le_sub_comm.1 (le n))) lim)⟩

/-- Sums the local pairings of the embedded finite filtration and subtracts its normalized degree. -/
def finiteLevelFiltrationObjective Λ N (z : OnePoint K → M.F) f (c : FiniteGradedFamilyFiltration M) :=
  ∑ v ∈ N, asymptoticJetPairing v (z v) (c.toCompletedFiltration Λ f) - c.degreeDefect / Λ.Q f

theorem finite_level_objective_le_completed f (c : FiniteGradedFamilyFiltration M) : finiteLevelFiltrationObjective Λ N z f c ≤ divisorDegree N z (c.toCompletedFiltration Λ f) :=
  sub_le_sub_left (FiniteGradedFamilyFiltration.degree_to_completed_filtration_le c f).2 _

/-- A finite-degree filtration admits a convergent sequence of level approximants whose objective values admit lower bounds converging to its objective. -/
theorem exists_objective_approx_sequence (h : ξ.HasFiniteFiltrationDegree) : ∃ (f : ℕ → ℕ) (c : ℕ → FiniteGradedFamilyFiltration M) (low : ℕ → ℝ),
    Tendsto (fun n ↦ (c n).toCompletedFiltration Λ (f n)) atTop (𝓝 ξ) ∧ Tendsto low atTop (𝓝 (divisorDegree N z ξ)) ∧
      ∀ n, low n ≤ finiteLevelFiltrationObjective Λ N z (f n) (c n) := by
  choose f _ c hc using fun n ↦ exists_high_level_degree_approx ξ h (Nat.one_div_pos_of_nat (n := n)) 0
  have hξ := tendsto_of_tendsto_of_dist tendsto_const_nhds (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hc n).1) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hl := ((((continuous_sum_local_pairings N z).tendsto ξ).comp hξ).sub_const ξ.degreeDefect).sub
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at hl
  refine ⟨f, c, _, hξ, hl, fun n ↦ ?_⟩
  dsimp [finiteLevelFiltrationObjective]
  linarith [(hc n).2]

/-- The convolution of two finite-degree filtrations has finite degree and its objective is at least the sum of their objectives. -/
theorem objective_add_le_box (h : ξ.HasFiniteFiltrationDegree) (h' : η.HasFiniteFiltrationDegree) : HasFiniteFiltrationDegree (ξ ⊞₂ η) ∧ divisorDegree N z ξ + divisorDegree N z η ≤ divisorDegree N z (ξ ⊞₂ η) := by
  obtain ⟨f, c, low, hc, hl, hle⟩ := exists_objective_approx_sequence N z h
  obtain ⟨f', c', low', hc', hl', hle'⟩ := exists_objective_approx_sequence N z h'
  have key := fun n ↦ (finite_degree_steps_to_completed (Λ := Λ) (c n) (f n)).box N z (finite_degree_steps_to_completed (c' n) (f' n))
  exact objective_ge_of_tendsto_lower_bounds N z ((continuous_cone_box.tendsto (ξ, η)).comp (hc.prodMk_nhds hc')) (fun n ↦ (key n).1.has_finite_degree) (hl.add hl')
    fun n ↦ (add_le_add ((hle n).trans (finite_level_objective_le_completed N z _ _)) ((hle' n).trans (finite_level_objective_le_completed N z _ _))).trans (key n).2

end FiltrationDegreeObjectives
namespace FiltrationDegreeObjectives
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {k : ℕ} (D : DivisorFiltrationData M k) (Λ : IsAdmissibleReindexing K)
variable {nd : Fin k → OnePoint K}

theorem exists_smul_first_row_of_point_root {v : Fin k} {s} (h : D.windowLogLinearForm v (toRealCoordinates s) = 0) : ∃ c : K, D.g v 0 = c • projectiveChartMatrix s 0 :=
  by
  cases s <;> simp [DivisorFiltrationData.windowLogLinearForm, toRealCoordinates] at h
  · exact ⟨D.g v 0 1, by ext i; fin_cases i <;> simp [projectiveChartMatrix, h]⟩
  · exact ⟨D.g v 0 0, by ext i; fin_cases i <;> simp [projectiveChartMatrix]; linear_combination h⟩

theorem node_injective_of_factor_zero (hg : ∀ v, D.windowLogLinearForm v (toRealCoordinates (nd v)) = 0) : Function.Injective nd := fun v w hvw ↦
  D.pairwise_distinct_directions.eq <| not_not.2 <| by
  obtain ⟨c, hc⟩ := exists_smul_first_row_of_point_root D (hg v)
  obtain ⟨c', hc'⟩ := exists_smul_first_row_of_point_root D (hg w)
  simp [hc, hc', hvw]; ring

def scaledDivisorData (inj : Function.Injective nd) f :=
  configOfDistinctPoints ((injective_inverse_point_twist Λ f).comp inj) (fun v ↦ Λ.Q f • D.z v) (fun v ↦ Λ.q ^ f * D.R v)
    fun v ↦ (D.int v).smul (Λ.q ^ f)

end FiltrationDegreeObjectives
variable {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}

namespace CompletedFamilyFiltration
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : CompletedFamilyFiltration Λ M}
open ENNReal in
theorem extended_degree_box_le_add (ξ η : CompletedFamilyFiltration Λ M) : extendedFiltrationDegree (ξ ⊞₂ η) ≤ ξ.extendedFiltrationDegree + η.extendedFiltrationDegree := by
  by_cases h : ξ.extendedFiltrationDegree = ⊤; · simp [h]
  by_cases h' : η.extendedFiltrationDegree = ⊤; · simp [h']
  obtain ⟨hf, hle⟩ := FiltrationDegreeObjectives.objective_add_le_box ∅ 0 h h'
  rw [← toReal_le_toReal hf (add_ne_top.2 ⟨h, h'⟩), toReal_add h h']
  simp [divisorDegree, degreeDefect] at hle; linarith
theorem HasFiniteFiltrationDegree.box (h : ξ.HasFiniteFiltrationDegree) (h' : η.HasFiniteFiltrationDegree) : HasFiniteFiltrationDegree (ξ ⊞₂ η) :=
  (FiltrationDegreeObjectives.objective_add_le_box ∅ 0 h h').1
theorem HasFiniteFiltrationDegree.smul (h : ξ.HasFiniteFiltrationDegree) (a : ℝ≥0) : HasFiniteFiltrationDegree (a • ξ) :=
  (extended_filtration_degree_smul ξ a).trans_ne (ENNReal.mul_ne_top ENNReal.coe_ne_top h)
theorem objective_add_le_box (h : ξ.HasFiniteFiltrationDegree) (h' : η.HasFiniteFiltrationDegree) : divisorDegree N z ξ + divisorDegree N z η ≤ divisorDegree N z (ξ ⊞₂ η) :=
  (FiltrationDegreeObjectives.objective_add_le_box N z h h').2
theorem filtration_objective_smul (a : ℝ≥0) (ξ : CompletedFamilyFiltration Λ M) : divisorDegree N z (a • ξ) = a * divisorDegree N z ξ := by
  simp [divisorDegree, degreeDefect, completed_filtration_pairing_smul, extended_filtration_degree_smul, Finset.mul_sum, mul_sub]
theorem filtration_objective_const y : divisorDegree N z (constantLift Λ y) = ∑ v ∈ N, conePairing (z v) y := by
  simp [divisorDegree, degreeDefect, pairing_const_family_eq_inner, extended_degree_const_filtration]
open FiltrationDegreeObjectives in
theorem filtration_objective_le_reduced {M' : RankedSubspaceSystem.{0} K} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') (h : ξ.HasFiniteFiltrationDegree) :
    (ξ.inducedRankedMorphism d).HasFiniteFiltrationDegree ∧ divisorDegree N z ξ ≤ divisorDegree N (fun v ↦ d.actOnFiltration2 (z v)) (ξ.inducedRankedMorphism d) := by
  obtain ⟨f, c, low, hc, hl, hle⟩ := exists_objective_approx_sequence N z h
  have key := fun n ↦ (finite_degree_steps_to_completed (Λ := Λ) (c n) (f n)).inducedRankedMorphism N z d
  exact objective_ge_of_tendsto_lower_bounds N _ (((ValuedFiltration.lipschitzWith_map_valuation_preserving _ _ _).continuous.tendsto ξ).comp hc)
    (fun n ↦ (key n).1.has_finite_degree) hl fun n ↦ (hle n).trans ((finite_level_objective_le_completed N z _ _).trans (key n).2)
structure IsDegreeRealizingFiltration (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (h : CompletedFamilyFiltration Λ M) : Prop where
  fin : h.HasFiniteFiltrationDegree
  le : ∀ ξ : CompletedFamilyFiltration Λ M, ξ.HasFiniteFiltrationDegree → divisorDegree N z ξ ≤ conePairing ξ h
  eq : divisorDegree N z h = radialNorm h ^ 2
variable {N z} {h h' : CompletedFamilyFiltration Λ M}
/-- For a supporting filtration, the quadratic objective is bounded by the squared support norm minus the squared distance to the support. -/
theorem IsDegreeRealizingFiltration.two_objective_sub_norm_sq_le (H : IsDegreeRealizingFiltration N z h) (hξ : ξ.HasFiniteFiltrationDegree) : 2 * divisorDegree N z ξ - radialNorm ξ ^ 2 ≤ radialNorm h ^ 2 - dist ξ h ^ 2 := by
  linarith [H.le ξ hξ, dist_sq_eq_norm_sq_sub_pairing ξ h]
theorem IsDegreeRealizingFiltration.saturated_eq_of_le_of_rank_le (H : IsDegreeRealizingFiltration N z h) (hξ : ξ.HasFiniteFiltrationDegree) (h₁ : radialNorm h ^ 2 ≤ 2 * divisorDegree N z ξ - radialNorm ξ ^ 2) : ξ = h :=
  dist_le_zero.1 (by nlinarith [H.two_objective_sub_norm_sq_le hξ])
open Finset in
/-- The mixed objective difference is bounded by the sum of the test distances times the distance between the two filtrations. -/
private theorem objective_mixed_sub_le N z z' (ξ η : CompletedFamilyFiltration Λ M) :
    (divisorDegree N z ξ - divisorDegree N z' ξ) - (divisorDegree N z η - divisorDegree N z' η) ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist ξ η := by
  have := sum_le_sum fun v (_ : v ∈ N) ↦ slope_pairing_mixed_sub_le_dist ξ η v (z v) (z' v)
  simp only [divisorDegree, sum_mul, sum_sub_distrib] at *; linarith
theorem IsDegreeRealizingFiltration.dist_le_of_near_minimizers {z' : OnePoint K → M.F} (H : IsDegreeRealizingFiltration N z h) (H' : IsDegreeRealizingFiltration N z' h') :
    dist h h' ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  nlinarith [dist_comm h' h ▸ H.two_objective_sub_norm_sq_le H'.fin, H'.two_objective_sub_norm_sq_le H.fin, objective_mixed_sub_le N z z' h h', H.eq, H'.eq,
    Finset.sum_nonneg fun v (_ : v ∈ N) ↦ dist_nonneg (x := z v) (y := z' v)]
/-- Changing the tests yields a nonnegative first-order error bounded by twice the square of the sum of the test distances. -/
theorem IsDegreeRealizingFiltration.objective_support_variation_bound {z' : OnePoint K → M.F} (H : IsDegreeRealizingFiltration N z h) (H' : IsDegreeRealizingFiltration N z' h') :
    0 ≤ radialNorm h' ^ 2 - radialNorm h ^ 2 - 2 * (divisorDegree N z' h - divisorDegree N z h) ∧
      radialNorm h' ^ 2 - radialNorm h ^ 2 - 2 * (divisorDegree N z' h - divisorDegree N z h) ≤ 2 * (∑ v ∈ N, dist (z v) (z' v)) ^ 2 := by
  constructor <;> linarith [dist_comm h' h ▸ H.two_objective_sub_norm_sq_le H'.fin, H'.two_objective_sub_norm_sq_le H.fin, H.eq, H'.eq, objective_mixed_sub_le N z z' h h', sq_nonneg (2 * (∑ v ∈ N, dist (z v) (z' v)) - dist h h'), sq_nonneg (dist h h')]
end CompletedFamilyFiltration
open FiltrationDegreeObjectives IsAdmissibleReindexing in
theorem DivisorFiltrationData.is_filtration_degree_support {k} (D : DivisorFiltrationData M k) Λ N (z : OnePoint K → M.F)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.windowLogLinearForm v (toRealCoordinates (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) : CompletedFamilyFiltration.IsDegreeRealizingFiltration N z (D.divisorFiltration.toCompletedFiltration Λ 0) := by
  have inj := node_injective_of_factor_zero D hg
  have hs (f) : (scaledDivisorData D Λ inj f).divisorFiltration.toCompletedFiltration Λ f = Λ.Q f • D.divisorFiltration.toCompletedFiltration Λ 0 :=
    CompletedFamilyFiltration.completed_filtration_ext_eval _ _ fun s ↦ by
    simp only [FiniteGradedFamilyFiltration.eval_to_completed_filtration, CompletedFamilyFiltration.evaluation_fiber_smul_of_ne_zero, inverse_iterate_zero]
    induction f generalizing s with
    | zero =>
      simpa [level_scale_zero] using (generated_fiber_shift_of_embedding (scaledDivisorData D Λ inj 0) D (.refl _) 0
        (fun v ↦ by simpa [scaledDivisorData, configOfDistinctPoints] using exists_smul_first_row_of_point_root D (hg v))
        (by simp [scaledDivisorData, configOfDistinctPoints, level_scale_zero]) (by simp) (toRealCoordinates s) 1 one_ne_zero).symm
    | succ f ih =>
      rw [generated_fiber_frobenius_eq Λ (scaledDivisorData D Λ inj f) (scaledDivisorData D Λ inj (f + 1))
        (by simp [scaledDivisorData, configOfDistinctPoints, ← up_one_inverse_iterate_succ Λ f]; intro v; cases nd v <;> simp [up, inverseIterate, projectiveChartMatrix])
        (by simp [scaledDivisorData, configOfDistinctPoints, CompletedFamilyPairings.level_scale_succ, mul_smul]) _ (projective_coordinates_ne_zero _),
        ← projective_coordinates_up_one, up_one_inverse_iterate_succ, ih, CompletedFamilyPairings.level_scale_succ, mul_smul]
  have hl (f c) : finiteLevelFiltrationObjective Λ N z f c = (scaledDivisorData D Λ inj f).divisorDegree c / Λ.Q f := by
    rw [finiteLevelFiltrationObjective, DivisorFiltrationData.divisorDegree, EnumeratesProjectivePoints.sum_eq_sum_enumeration ⟨inj, hN⟩, sub_div, Finset.sum_div]
    congr 2 with v
    rw [FiniteGradedFamilyFiltration.pairing_to_completed_filtration, ← hz]
    congr 1
    exact FiniteGradedFamilyFiltration.slope_pairing_eq_at_cutoff (projective_matrix_det_ne_zero _) c ((D.int v).smul _)
  refine ⟨?fin, ?le, le_antisymm ((?le _ ?fin).trans_eq (cone_pairing_self _)) ?_⟩
  · exact (D.divisorFiltration.degree_to_completed_filtration_le 0).1
  · intro ξ h
    obtain ⟨f, c, low, hc, hlow, hle⟩ := exists_objective_approx_sequence N z h
    refine le_of_tendsto_of_tendsto' hlow ((continuous_cone_pairing.tendsto _).comp (hc.prodMk_nhds tendsto_const_nhds)) fun n ↦ (hle n).trans ?_
    have := DivisorFiltrationData.generated_integral_le_generic_pairing (scaledDivisorData D Λ inj (f n)) (c n)
    rwa [← FiniteGradedFamilyFiltration.inner_to_completed_filtration _ _ (f n) (Λ := Λ), hs, cone_pairing_smul_right,
      ← div_le_iff₀' (CompletedFamilyPairings.level_scale_pos Λ _), ← hl] at this
  · simpa [hl, DivisorFiltrationData.generated_integral_self_eq_pairing, ← FiniteGradedFamilyFiltration.inner_to_completed_filtration _ _ 0 (Λ := Λ), hs,
      level_scale_zero, cone_pairing_self] using finite_level_objective_le_completed N z 0 (scaledDivisorData D Λ inj 0).divisorFiltration (Λ := Λ)
end PolynomialFiltrations
namespace PolynomialFiltrations
namespace ProjectiveSupportLimits
variable {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}

theorem tendsto_normalized_cone_jet_pairing {α} {l : Filter α} s {z : α → M.F} {y : M.F} {ξ : α → CompletedFamilyFiltration Λ M}
    {η : CompletedFamilyFiltration Λ M} (hz : Tendsto z l (𝓝 y)) (hξ : Tendsto ξ l (𝓝 η)) :
    Tendsto (fun i ↦ CompletedFamilyFiltration.asymptoticJetPairing s (z i) (ξ i)) l (𝓝 (CompletedFamilyFiltration.asymptoticJetPairing s y η)) :=
  (((CompletedFiltrationPairings.continuous_local_pairing s y).tendsto η).comp hξ).congr_dist (squeeze_zero (fun _ ↦ dist_nonneg)
    (fun i ↦ abs_sub_le_iff.2 ⟨dist_comm y (z i) ▸ CompletedFamilyFiltration.slope_pairing_sub_le_dist_mul_norm (ξ i) s y (z i),
      CompletedFamilyFiltration.slope_pairing_sub_le_dist_mul_norm (ξ i) s (z i) y⟩)
    (zero_mul (radialNorm η) ▸ (tendsto_iff_dist_tendsto_zero.1 hz).mul (hξ.dist tendsto_const_nhds)))

theorem ultralimit_extensionality {α X} [MetricSpace X] [MetricCone X] {l : Filter α} {x y : α → X} {a b}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) : Tendsto (fun i ↦ conePairing (x i) (y i)) l (𝓝 (conePairing a b)) :=
  by
  unfold conePairing radialNorm
  exact ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub ((hx.dist hy).pow 2)).div_const 2

variable {N : Finset (OnePoint K)} {z : ℕ → OnePoint K → M.F} {y : OnePoint K → M.F} {h : ℕ → CompletedFamilyFiltration Λ M}

/-- Supports for pointwise convergent test families form a Cauchy sequence. -/
theorem cauchySeq_objective_supports (H : ∀ n, CompletedFamilyFiltration.IsDegreeRealizingFiltration N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v))) :
    CauchySeq h := by
  refine cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun p ↦ (H p.1).dist_le_of_near_minimizers (H p.2)) ?_)
  simpa [← prod_atTop_atTop_eq] using tendsto_finsetSum N fun v hv ↦ ((hz v hv).comp tendsto_fst).dist ((hz v hv).comp tendsto_snd)

open CompletedFamilyFiltration ENNReal in
/-- The limit of converging objective supports supports the objective for the limiting test family. -/
theorem is_objective_support_of_tendsto (H : ∀ n, IsDegreeRealizingFiltration N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v)))
    {g : CompletedFamilyFiltration Λ M} (hg : Tendsto h atTop (𝓝 g)) : IsDegreeRealizingFiltration N y g := by
  have hle := fun ξ hξ ↦
    le_of_tendsto_of_tendsto'
      ((tendsto_finsetSum N fun v hv ↦ tendsto_normalized_cone_jet_pairing v (hz v hv) tendsto_const_nhds).sub_const ξ.degreeDefect)
      (ultralimit_extensionality tendsto_const_nhds hg) fun n ↦ (H n).le ξ hξ
  have hD := ((tendsto_finsetSum N fun v hv ↦ tendsto_normalized_cone_jet_pairing v (hz v hv) hg).sub ((hg.dist tendsto_const_nhds).pow 2)).congr
      fun n ↦ sub_eq_of_eq_add (eq_add_of_sub_eq' (H n).eq)
  have e := (extended_degree_le_liminf g h hg).trans_eq ((tendsto_ofReal hD).congr fun n ↦ ofReal_toReal (H n).fin).liminf_eq
  have fin := ne_top_of_le_ne_top ofReal_ne_top e
  exact ⟨fin, hle, le_antisymm ((hle g fin).trans_eq (cone_pairing_self g)) (le_sub_comm.2 (toReal_le_of_le_ofReal (ge_of_tendsto' hD fun n ↦ toReal_nonneg) e))⟩

omit [Infinite K] in
theorem injective_inverse_point_twist f : Function.Injective (Λ.inverseIterate f) := FiltrationDegreeObjectives.injective_inverse_point_twist Λ f

theorem eval_iterate_forward_twist f (ξ : CompletedFamilyFiltration Λ M) s : (CompletedFamilyFiltration.frobeniusAction^[f] ξ).evaluationFiber s = ξ.evaluationFiber (Λ.up f s) :=
  by
  induction f generalizing s with
  | zero => cases s <;> rfl
  | succ f ih =>
    rw [Function.iterate_succ_apply', CompletedFamilyFiltration.eval_forward_twist_filtration, ih]
    cases s <;> rfl

open CompletedFamilyFiltration in
theorem iterate_twist_filtration_invariants f (ξ η : CompletedFamilyFiltration Λ M) :
    conePairing (CompletedFamilyFiltration.frobeniusAction^[f] ξ) (CompletedFamilyFiltration.frobeniusAction^[f] η) = conePairing ξ η ∧ (CompletedFamilyFiltration.frobeniusAction^[f] ξ).extendedFiltrationDegree = Λ.Q f * ξ.extendedFiltrationDegree ∧
      ∀ s x, asymptoticJetPairing (Λ.inverseIterate f s) (Λ.Q f • x) (CompletedFamilyFiltration.frobeniusAction^[f] ξ) = Λ.Q f * asymptoticJetPairing s x ξ := by
  induction f with
  | zero => simp [IsAdmissibleReindexing.Q]
  | succ f ih =>
    obtain ⟨a, d, c⟩ := ih
    simp only [Function.iterate_succ_apply', (forward_twist_filtration_invariants _ η default 0).2.1, d, CompletedFamilyPairings.level_scale_succ, mul_smul]
    refine ⟨(forward_twist_filtration_invariants _ _ default 0).1.trans a, by push_cast; ring, fun s x ↦ ?_⟩
    rw [(forward_twist_filtration_invariants _ η _ _).2.2, Λ.up_one_inverse_iterate_succ, c]
    push_cast
    ring

variable [DecidableEq (OnePoint K)]

open CompletedFamilyFiltration in
theorem filtration_objective_insert {s} (hs : s ∉ N) {y' : OnePoint K → M.F} (e : ∀ v ∈ N, y' v = y v) (ξ : CompletedFamilyFiltration Λ M) :
    divisorDegree (insert s N) y' ξ = asymptoticJetPairing s (y' s) ξ + divisorDegree N y ξ := by
  simp +contextual only [divisorDegree, Finset.sum_insert hs, add_sub_assoc, e]

open CompletedFamilyFiltration in
/-- Transporting the points and test data along the iterated twist scales the objective by the corresponding level scale. -/
theorem objective_inverse_twist_image f N y (ξ : CompletedFamilyFiltration Λ M) :
    divisorDegree (N.image (Λ.inverseIterate f)) (fun v ↦ Λ.Q f • y (Λ.up f v)) (CompletedFamilyFiltration.frobeniusAction^[f] ξ) = Λ.Q f * divisorDegree N y ξ := by
  obtain ⟨-, d, c⟩ := iterate_twist_filtration_invariants f ξ ξ
  simp [divisorDegree, degreeDefect, Finset.sum_image (injective_inverse_point_twist f).injOn, Λ.up_apply_inverse_iterate, c, d, ← Finset.mul_sum, mul_sub]

/-- An objective support for the transported point set and scaled tests gives an objective support for the original data after undoing the twist. -/
theorem objective_support_of_iterate_twist (f : ℕ) {g : CompletedFamilyFiltration Λ M}
    (H : CompletedFamilyFiltration.IsDegreeRealizingFiltration (N.image (Λ.inverseIterate f)) (fun v ↦ Λ.Q f • y (Λ.up f v)) (Λ.Q f • CompletedFamilyFiltration.frobeniusAction^[f] g)) :
    CompletedFamilyFiltration.IsDegreeRealizingFiltration N y g := by
  refine ⟨fun htop ↦ H.fin ?_, fun ξ hξ ↦ ?_, ?_⟩
  · simp [CompletedFamilyFiltration.extended_filtration_degree_smul, (iterate_twist_filtration_invariants f g g).2.1, htop, (Λ.frobenius_Q_pos f).ne']
  · exact le_of_mul_le_mul_left (by simpa only [objective_inverse_twist_image, cone_pairing_smul_right, (iterate_twist_filtration_invariants f ξ g).1] using H.le _ ((iterate_twist_filtration_invariants f ξ ξ).2.1.trans_ne (ENNReal.mul_ne_top ENNReal.coe_ne_top hξ))) (CompletedFamilyPairings.level_scale_pos Λ f)
  · have h1 := H.eq
    rw [CompletedFamilyFiltration.filtration_objective_smul, objective_inverse_twist_image, radial_norm_smul, mul_pow, ← cone_pairing_self,
      (iterate_twist_filtration_invariants f g g).1, cone_pairing_self] at h1
    exact mul_left_cancel₀ (pow_ne_zero 2 (CompletedFamilyPairings.level_scale_pos Λ f).ne') (by linear_combination h1)

end ProjectiveSupportLimits
end PolynomialFiltrations
namespace PolynomialFiltrations.CompletedCellSpecialization
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

theorem det_fin_two_ne_zero (s : OnePoint K) : (projectiveChartMatrix s).det ≠ 0 := FiltrationDegreeObjectives.projective_matrix_det_ne_zero s

theorem cell_smul_forward (c : IntegralOppositePair M) n : (c.smul n).z = (n : ℝ≥0) • c.z := rfl
theorem cell_smul_opposite (c : IntegralOppositePair M) n : (c.smul n).z' = (n : ℝ≥0) • c.z' := rfl

open ValuedFiltration in
theorem smul_shift_eq_shift_smul {n : ℕ} (hn : n ≠ 0) (x : M.F) a :
    (n : ℝ≥0) • x.translateLevels a = ((n : ℝ≥0) • x).translateLevels (n * a) := by
  ext
  simp [smul_filtration_step, hn, sub_div]

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedGradedFamily M) {c c' : IntegralOppositePair M}
include hg

theorem specialization_eq_of_cell_filtrations (hz : c'.z = c.z) (hz' : c'.z' = c.z') : 𝔟.gradedJetEvaluation g c' = 𝔟.gradedJetEvaluation g c :=
  SaturatedGradedFamily.cell_specialization_congr hg 𝔟 c hg (one_smul _ _).symm c' 0 (by simpa) (by simpa)

open Matrix Fin in
omit hg in
theorem cell_specialization_gl_equivariant [DecidableEq K] γ s c :
    (𝔟.changeProjectiveCoordinates γ).gradedJetEvaluation (projectiveChartMatrix s) c = 𝔟.gradedJetEvaluation (projectiveChartMatrix (γ • s)) c := by
  obtain ⟨c', -, e⟩ := exists_nonzero_smul_projective_action γ s
  simp [Prod.ext_iff] at e
  rw [← SaturatedGradedFamily.cell_specialization_gl_equivariant (det_fin_two_ne_zero _) 𝔟 c γ, eq_comm]
  exact SaturatedGradedFamily.cell_specialization_congr (det_fin_two_ne_zero s) _ c (by simpa [projective_chart_det_eq_one] using γ.det_ne_zero) (CompletedFamilyMaps.exists_smul_first_row_of_annihilates (by simp [mul_apply]; linear_combination projectiveChartMatrix (γ • s) 0 0 * e.1 + projectiveChartMatrix (γ • s) 0 1 * e.2 + c' * (chart_row_eval_eq_zero_iff (γ • s) _).2 rfl)).choose_spec c 0 (by simp) (by simp)


end PolynomialFiltrations.CompletedCellSpecialization

namespace ContinuousValuedLattice
variable {L L' : Type*} [Lattice L] [ContinuousValuedLattice L] [Lattice L'] [ContinuousValuedLattice L']

theorem rel_le_rel_add_dist_add_dist (a b a' b' : L) : rel a b ≤ rel a' b' + valuationDistance a a' + valuationDistance b b' := by
  linarith [rel_triangle_bound a a' b, rel_triangle_bound a' b' b, valuation_distance_eq_rel_add_rel a a', rel_nonneg a' a, valuation_distance_eq_rel_add_rel b b', rel_nonneg b b']

section Extend
variable {P : L → L' → Prop} (short : ∀ {a a' b b'}, P a a' → P b b' → rel a' b' ≤ rel a b)
  (dense : ∀ a, a ∈ valuationClosure {b | ∃ b', P b b'})
include short

theorem dist_le_of_rel_contracts {a b : L} {a' b'} (ha : P a a') (hb : P b b') : valuationDistance a' b' ≤ valuationDistance a b := by
  linarith [valuation_distance_eq_rel_add_rel a b, valuation_distance_eq_rel_add_rel a' b', short ha hb, short hb ha]

include dense

/-- A dense relation preserving valuation and contracting directed distance extends to a valuation preserving order map. -/
theorem exists_rank_preserving_order_extension (val_eq : ∀ {a a'}, P a a' → val a' = val a) :
    ∃ f : L →o L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  have : ∀ a, ∃ c, val c = val a ∧ ∀ x x', P x x' → valuationDistance c x' ≤ valuationDistance a x := fun a ↦ by
    choose b hP hb using fun n : ℕ ↦ dense a (1 / (n + 1)) (by positivity)
    choose b' hP using hP
    have hW := squeeze_zero (fun n ↦ valuation_distance_nonneg _ _) (fun n ↦ (hb n).le) tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨c, hc⟩ := exists_limit_of_valuation_cauchy b' fun ε hε ↦ (eventually_atTop.1 (hW.eventually (gt_mem_nhds (half_pos hε)))).imp fun k hk m hm n hn ↦ by
      linarith [dist_le_of_rel_contracts short (hP m) (hP n), valuation_distance_triangle (b m) a (b n), valuation_distance_comm (b m) a, hk m hm, hk n hn]
    refine ⟨c, tendsto_nhds_unique (PolynomialFiltrations.CompletedFamilyPairings.tendsto_val_of_tendsto (by simpa only [valuation_distance_comm] using hc)) ((PolynomialFiltrations.CompletedFamilyPairings.tendsto_val_of_tendsto hW).congr fun n ↦ (val_eq (hP n)).symm), fun x x' hx ↦ ge_of_tendsto' (by simpa using (hc.add hW).add_const (valuationDistance a x)) fun n ↦ ?_⟩
    linarith [valuation_distance_triangle c (b' n) x', valuation_distance_comm c (b' n), dist_le_of_rel_contracts short (hP n) hx,
      valuation_distance_triangle (b n) a x, valuation_distance_comm (b n) a]
  choose g hv hg using this
  have hmono : Monotone g := fun a b h ↦ le_of_rel_nonpos <| le_of_forall_pos_le_add fun ε hε ↦ by
    obtain ⟨x, ⟨x', hx⟩, h1⟩ := dense a (ε / 4) (by positivity)
    obtain ⟨y, ⟨y', hy⟩, h3⟩ := dense b (ε / 4) (by positivity)
    linarith [rel_le_rel_add_dist_add_dist (g a) (g b) x' y', short hx hy, rel_le_rel_add_dist_add_dist x y a b, valuation_distance_comm x a,
      valuation_distance_comm y b, hg a x x' hx, hg b y y' hy, rel_eq_zero_of_le h]
  exact ⟨⟨g, hmono⟩, fun a a' ha ↦
    eq_of_valuation_distance_eq_zero (le_antisymm ((hg a a a' ha).trans_eq (valuation_distance_self a)) (valuation_distance_nonneg _ _)), hv⟩
end Extend

end ContinuousValuedLattice

end Shukta
end
end
end
