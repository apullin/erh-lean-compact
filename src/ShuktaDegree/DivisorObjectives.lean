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

namespace CompletedFiltrationPairings

variable (ξ η : CompletedFamilyFiltration Λ M) (s : OnePoint K) (z z' : M.F) (x : CompletedSubspaceFamily Λ M)

section Density
@[reducible] local instance truncatedLocalPairing : MetricSpace (CompletedSubspaceFamily Λ M) := valuationMetricSpace

private theorem continuous_of_sqrt_rank_dist_le {Y} [PseudoMetricSpace Y] {F : CompletedSubspaceFamily Λ M → Y} (C : ℝ)
    (h : ∀ x y, dist (F x) (F y) ≤ C * √(valuationDistance x y)) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ tendsto_iff_dist_tendsto_zero.2 ?_
  have := ((continuous_id'.dist continuous_const :
    Continuous fun y : CompletedSubspaceFamily Λ M ↦ dist y x₀).sqrt.const_mul C).tendsto x₀
  simp only [dist_self, Real.sqrt_zero, mul_zero] at this
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun y ↦ h y x₀) this

open ValuedFiltration in
private theorem dist_single_step_eq_sqrt_rank_dist {L} [NormalizedCompleteValuedLattice L] (S T : L) : dist (unitStep S) (unitStep T) = √(valuationDistance S T) := by
  rw [← dist_unit_step_sq_eq_valuation_dist, Real.sqrt_sq dist_nonneg]

open CompletedSubspaceFamily in
private theorem continuous_completed_family_pairing : Continuous (asymptoticJetPairing s z : CompletedSubspaceFamily Λ M → ℝ) :=
  continuous_of_sqrt_rank_dist_le (radialNorm z) fun x y ↦ abs_sub_le_iff.2
    ⟨bundle_slope_pairing_sub_le s z x y, valuation_distance_comm x y ▸ bundle_slope_pairing_sub_le s z y x⟩

private theorem continuous_completed_single_step : Continuous (ValuedFiltration.unitStep : CompletedSubspaceFamily Λ M → CompletedFamilyFiltration Λ M) :=
  continuous_of_sqrt_rank_dist_le 1 fun x y ↦ by rw [dist_single_step_eq_sqrt_rank_dist, one_mul]

private theorem continuous_eval_single_step : Continuous fun x : CompletedSubspaceFamily Λ M ↦ ValuedFiltration.unitStep (x.1 s) :=
  continuous_of_sqrt_rank_dist_le 1 fun x y ↦ by
    rw [dist_single_step_eq_sqrt_rank_dist, one_mul]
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
    have := slope_pairing_sub_mono s h (z := z ⊓ 0) (z' := z) fun _ ↦ inf_le_left
    linarith
  have down : Antitone fun x : CompletedSubspaceFamily Λ M ↦ asymptoticJetPairing s (z ⊓ 0) x := fun y x h ↦ by
    have := slope_pairing_sub_mono s h (z := z ⊓ 0) (z' := 0) fun _ ↦ inf_le_right
    rw [slope_pairing_zero, slope_pairing_zero] at this
    linarith
  have := (Monotone.comp_antitone up ξ.anti).measurable.add (Antitone.comp down ξ.anti).measurable
  simpa [Function.comp_def, Pi.add_def] using this

open CompletedSubspaceFamily ValuedFiltration in
private theorem abs_centered_pairing_le_of_bounds {z₁ z₂} (h₁ : z₁ ≤ z) (h₂ : z ≤ z₂) a :
    |centeredStepValue (asymptoticJetPairing s z) ξ a| ≤ |centeredStepValue (asymptoticJetPairing s z₁) ξ a| + |centeredStepValue (asymptoticJetPairing s z₂) ξ a| := by
  refine le_trans ?_ (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
  rcases le_or_gt a 0 with ha | ha
  · have k₁ := slope_pairing_sub_mono s (le_top : ξ.step a ≤ ⊤) h₁
    have k₂ := slope_pairing_sub_mono s (le_top : ξ.step a ≤ ⊤) h₂
    simp only [centeredStepValue, ha, ↓reduceIte] at k₁ k₂ ⊢
    rw [max_comm]
    exact abs_le_max_abs_abs (by linarith) (by linarith)
  · have k₁ := slope_pairing_sub_mono s (bot_le : ⊥ ≤ ξ.step a) h₁
    have k₂ := slope_pairing_sub_mono s (bot_le : ⊥ ≤ ξ.step a) h₂
    simp only [centeredStepValue, ha.not_ge, ↓reduceIte, completed_local_pairing_bot] at k₁ k₂ ⊢
    exact abs_le_max_abs_abs (by linarith) (by linarith)

open ValuedFiltration CompletedFamilyFiltration in
theorem integrable_centered_local_pairing : Integrable (centeredStepValue (CompletedSubspaceFamily.asymptoticJetPairing s z) ξ) := by
  refine integrable_centered_step_of_bounds (lo := fun a ↦ conePairing (unitStep (ξ.step a)) (constantLift Λ z))
    (hi := fun a ↦ conePairing (unitStep ((ξ.evaluationFiber s).step a)) z) (measurable_pairing_step ξ s z) ?_ ?_
    fun a ↦ ⟨inner_const_le_subspace_pairing s z _, subspace_pairing_le_eval_inner s z _⟩
  · simpa only [show (constantLift Λ z).slopeMoment = z.slopeMoment from slope_moment_map_valuation_preserving _ _ _ _, completed_local_pairing_top] using integrable_centered_weighted_tail ξ (constantLift Λ z)
  · simpa only [completed_local_pairing_top] using integrable_centered_weighted_tail (ξ.evaluationFiber s) z

open CompletedFamilyFiltration in
theorem tendsto_asymptotic_pairing_truncate : Tendsto (fun A : ℝ≥0 ↦ asymptoticJetPairing s (z.truncateRange A) ξ) atTop (𝓝 (asymptoticJetPairing s z ξ)) := by
  have e : ∀ w : M.F, asymptoticJetPairing s w ξ = ∫ a, ValuedFiltration.centeredStepValue (CompletedSubspaceFamily.asymptoticJetPairing s w) ξ a :=
    fun w ↦ ValuedFiltration.filtration_integral_eq_centered_integral (integrable_centered_local_pairing ξ s w)
  simp only [e]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun a ↦ |ValuedFiltration.centeredStepValue (CompletedSubspaceFamily.asymptoticJetPairing s (z ⊓ 0)) ξ a| + |ValuedFiltration.centeredStepValue (CompletedSubspaceFamily.asymptoticJetPairing s (z ⊔ 0)) ξ a|)
    (.of_forall fun A ↦ (integrable_centered_local_pairing ξ s _).aestronglyMeasurable)
    (.of_forall fun A ↦ .of_forall fun a ↦ ?_)
    ((integrable_centered_local_pairing ξ s _).abs.add (integrable_centered_local_pairing ξ s _).abs) (.of_forall fun a ↦ ?_)
  · rw [Real.norm_eq_abs]
    exact abs_centered_pairing_le_of_bounds ξ s _ (ValuedFiltration.truncate_mem_Icc_inf_sup_zero A z).1 (ValuedFiltration.truncate_mem_Icc_inf_sup_zero A z).2 a
  · have c := fun x : CompletedSubspaceFamily Λ M ↦ ((continuous_local_pairing_test s x).tendsto z).comp (ValuedFiltration.tendsto_truncate_range_atTop z)
    unfold ValuedFiltration.centeredStepValue
    split_ifs
    · exact (c (ξ.step a)).sub (c ⊤)
    · simpa only [sub_zero, Function.comp_def] using c (ξ.step a)

open CompletedSubspaceFamily ValuedFiltration in
/-- For a bounded test filtration and ordered families, the absolute pairing difference is controlled by the step support bound and the rank difference. -/
private theorem abs_pairing_sub_le_rank_sub {R} (hz : z.HasPrimeSupportInClosedInterval R) (x y : CompletedSubspaceFamily Λ M) (h : y ≤ x) :
    |asymptoticJetPairing s z x - asymptoticJetPairing s z y| ≤ R * (val x - val y) := by
  have lo : ∀ a, (const (-R) : M.F).step a ≤ z.step a := fun a ↦ by
    rw [step_const_cut]; split_ifs with ha
    exacts [(hz.low a ha).ge, bot_le]
  have hi : ∀ a, z.step a ≤ (const R : M.F).step a := fun a ↦ by
    rw [step_const_cut]; split_ifs with ha
    exacts [le_top, (hz.high a (not_le.1 ha)).le]
  have c : ∀ c : ℝ, asymptoticJetPairing s (const c : M.F) x - asymptoticJetPairing s (const c) y = c * (val x - val y) := fun c ↦ by
    simp only [← translate_zero_eq_const, slope_pairing_shift, slope_pairing_zero]
    ring
  have h₁ := slope_pairing_sub_mono s h lo
  have h₂ := slope_pairing_sub_mono s h hi
  rw [c] at h₁ h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem continuous_truncated_pairing (A : ℝ≥0) : Continuous (CompletedFamilyFiltration.asymptoticJetPairing s (z.truncateRange A) : CompletedFamilyFiltration Λ M → ℝ) := by
  have nonexpansive : ∀ S T : CompletedSubspaceFamily Λ M, CompletedSubspaceFamily.asymptoticJetPairing s (z.truncateRange A) S - CompletedSubspaceFamily.asymptoticJetPairing s (z.truncateRange A) T ≤ A * valuationDistance S T :=
    sub_le_rank_dist_of_ordered_abs_bound (abs_pairing_sub_le_rank_sub s _ (ValuedFiltration.bounded_support_truncate_range z A))
  refine (LipschitzWith.of_le_add_mul' (A * √(totalValuation (CompletedSubspaceFamily Λ M))) fun ξ η ↦ ?_).continuous
  exact sub_le_iff_le_add'.1 (ValuedFiltration.filtration_integral_sub_le_dist A.2 nonexpansive (integrable_centered_local_pairing ξ s _) (integrable_centered_local_pairing η s _))

/-- An inequality between jointly continuous functions extends from all pairs of finite filtrations at common levels. -/
theorem le_of_le_on_finite_filtration_pairs {F G : CompletedFamilyFiltration Λ M → CompletedFamilyFiltration Λ M → ℝ} (hF : Continuous fun p : CompletedFamilyFiltration Λ M × CompletedFamilyFiltration Λ M ↦ F p.1 p.2)
    (hG : Continuous fun p : CompletedFamilyFiltration Λ M × CompletedFamilyFiltration Λ M ↦ G p.1 p.2)
    (h : ∀ f (c c' : FiniteGradedFamilyFiltration M), F (c.toCompletedFiltration Λ f) (c'.toCompletedFiltration Λ f) ≤ G (c.toCompletedFiltration Λ f) (c'.toCompletedFiltration Λ f)) ξ η :
    F ξ η ≤ G ξ η := by
  refine (isClosed_le hF hG).closure_subset (a := (ξ, η)) (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
  obtain ⟨f, -, c, c', hc, hc'⟩ := CompletedFamilyFiltration.exists_common_high_level_filtration ξ η (half_pos hε) 0
  exact ⟨(c.toCompletedFiltration Λ f, c'.toCompletedFiltration Λ f), h f c c',
    (Prod.dist_eq ..).trans_lt (max_lt (by linarith) (by linarith))⟩

/-- An inequality between continuous functions on completed filtrations extends from all finite level filtrations. -/
theorem le_of_le_on_finite_filtrations {F G : CompletedFamilyFiltration Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ f (c : FiniteGradedFamilyFiltration M), F (c.toCompletedFiltration Λ f) ≤ G (c.toCompletedFiltration Λ f)) ξ : F ξ ≤ G ξ :=
  le_of_le_on_finite_filtration_pairs (F := fun ξ _ ↦ F ξ) (G := fun ξ _ ↦ G ξ) (hF.comp continuous_fst) (hG.comp continuous_fst)
    (fun f c _ ↦ h f c) ξ ξ

variable (ξ η : CompletedFamilyFiltration Λ M) (s : OnePoint K) (z z' : M.F)

open CompletedFamilyFiltration in
theorem completed_filtration_pairing_zero : asymptoticJetPairing s (0 : M.F) ξ = 0 := by
  have hc : constantLift Λ (0 : M.F) = 0 := radial_norm_eq_zero_iff.1 (by rw [← norm_completed_filtration_eval _ s, eval_const_filtration, radial_norm_zero])
  have h0 (x : CompletedSubspaceFamily Λ M) : CompletedSubspaceFamily.asymptoticJetPairing s (0 : M.F) x = 0 := le_antisymm
    (by simpa [cone_pairing_zero_right] using subspace_pairing_le_eval_inner s 0 x)
    (by simpa [hc, cone_pairing_zero_right] using inner_const_le_subspace_pairing s 0 x)
  simp [asymptoticJetPairing, ValuedFiltration.integratedFiltrationDegree, h0]

open CompletedFamilyFiltration in
theorem completed_pairing_sub_le_family_dist : asymptoticJetPairing s z ξ - asymptoticJetPairing s z η ≤ radialNorm z * dist ξ η := by
  have clip (A : ℝ≥0) : asymptoticJetPairing s (z.truncateRange A) ξ - asymptoticJetPairing s (z.truncateRange A) η ≤ radialNorm (z.truncateRange A) * dist ξ η := by
    refine le_of_le_on_finite_filtration_pairs (F := fun ξ η ↦ asymptoticJetPairing s (z.truncateRange A) ξ - asymptoticJetPairing s (z.truncateRange A) η)
      (G := fun ξ η ↦ radialNorm (z.truncateRange A) * dist ξ η) ?_ (continuous_const.mul continuous_dist)
      (fun f c c' ↦ ?_) ξ η
    · exact ((continuous_truncated_pairing s z A).comp continuous_fst).sub
        ((continuous_truncated_pairing s z A).comp continuous_snd)
    · have q := level_pairing_mixed_sub_le (Λ := Λ) c c' f s (z.truncateRange A) 0
      rwa [completed_filtration_pairing_zero, completed_filtration_pairing_zero, sub_zero, sub_zero] at q
  exact le_of_tendsto_of_tendsto' ((tendsto_asymptotic_pairing_truncate ξ s z).sub (tendsto_asymptotic_pairing_truncate η s z))
    (((ValuedFiltration.tendsto_truncate_range_atTop z).dist tendsto_const_nhds).mul_const _) clip

@[fun_prop] theorem continuous_local_pairing : Continuous (CompletedFamilyFiltration.asymptoticJetPairing s z : CompletedFamilyFiltration Λ M → ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := (radialNorm z).toNNReal) fun ξ η ↦ ?_).continuous
  rw [Real.dist_eq, abs_sub_le_iff, Real.coe_toNNReal _ (radial_norm_nonneg z)]
  exact ⟨completed_pairing_sub_le_family_dist ξ η s z, dist_comm ξ η ▸ completed_pairing_sub_le_family_dist η ξ s z⟩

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
theorem completed_filtration_pairing_zero : asymptoticJetPairing s (0 : M.F) ξ = 0 := CompletedFiltrationPairings.completed_filtration_pairing_zero ξ s
theorem completed_filtration_pairing_smul (a : ℝ≥0) : asymptoticJetPairing s z (a • ξ) = a * asymptoticJetPairing s z ξ := CompletedFiltrationPairings.completed_filtration_pairing_smul s z a ξ
open CompletedSubspaceFamily in
theorem extended_filtration_degree_smul (a : ℝ≥0) : extendedFiltrationDegree (a • ξ) = a * ξ.extendedFiltrationDegree :=
  ValuedFiltration.lintegral_step_smul (by rw [← const_family_bot]; exact completed_degree_const_eq_zero _)
    (by rw [← const_family_top]; exact completed_degree_const_eq_zero _) a ξ
theorem completed_pairing_sub_le_family_dist : asymptoticJetPairing s z ξ - asymptoticJetPairing s z η ≤ radialNorm z * dist ξ η := CompletedFiltrationPairings.completed_pairing_sub_le_family_dist ξ η s z
theorem slope_pairing_add_le_box : asymptoticJetPairing s z ξ + conePairing (constantLift Λ z') ξ ≤ asymptoticJetPairing s (z ⊞₂ z') ξ :=
  CompletedFiltrationPairings.le_of_le_on_finite_filtrations (F := fun ξ ↦ asymptoticJetPairing s z ξ + conePairing (constantLift Λ z') ξ) (G := asymptoticJetPairing s (z ⊞₂ z'))
    (by unfold conePairing radialNorm; fun_prop) (by fun_prop) (fun f c ↦ CompletedFiltrationPairings.pairing_add_inner_le_pairing_box c f s z z') ξ
open CompletedFiltrationPairings in
theorem slope_pairing_le_fiber_pairing : asymptoticJetPairing s z ξ ≤ conePairing z (ξ.evaluationFiber s) :=
  le_of_le_on_finite_filtrations (F := asymptoticJetPairing s z) (G := fun ξ ↦ conePairing z (ξ.evaluationFiber s)) (by fun_prop)
    (continuous_cone_pairing.comp (continuous_const.prodMk (continuous_filtration_eval s)))
    (fun f c ↦ level_pairing_le_eval_inner c f s z) ξ
theorem slope_pairing_mixed_sub_le_dist : (asymptoticJetPairing s z ξ - asymptoticJetPairing s z' ξ) - (asymptoticJetPairing s z η - asymptoticJetPairing s z' η) ≤ dist z z' * dist ξ η :=
  CompletedFiltrationPairings.le_of_le_on_finite_filtration_pairs (F := fun ξ η ↦ (asymptoticJetPairing s z ξ - asymptoticJetPairing s z' ξ) - (asymptoticJetPairing s z η - asymptoticJetPairing s z' η))
    (G := fun ξ η ↦ dist z z' * dist ξ η) (by fun_prop) (by fun_prop)
    (fun f c c' ↦ CompletedFiltrationPairings.level_pairing_mixed_sub_le c c' f s z z') ξ η
theorem slope_pairing_sub_le_dist_mul_norm : asymptoticJetPairing s z ξ - asymptoticJetPairing s z' ξ ≤ dist z z' * radialNorm ξ :=
  CompletedFiltrationPairings.le_of_le_on_finite_filtrations (F := fun ξ ↦ asymptoticJetPairing s z ξ - asymptoticJetPairing s z' ξ) (G := fun ξ ↦ dist z z' * radialNorm ξ)
    (by fun_prop) (by unfold radialNorm; fun_prop) (fun f c ↦ CompletedFiltrationPairings.level_pairing_sub_le_test_dist c f s z z') ξ
theorem slope_pairing_has_pairing_properties : IsGeodesicConcave fun z ↦ asymptoticJetPairing s z ξ := by
  intro x y t ht
  exact CompletedFiltrationPairings.le_of_le_on_finite_filtrations (F := fun ξ ↦ (1 - t) * asymptoticJetPairing s x ξ + t * asymptoticJetPairing s y ξ) (G := asymptoticJetPairing s (geodesicInterpolate x y t))
    (by fun_prop) (by fun_prop) (fun f c ↦ CompletedFiltrationPairings.is_concave_pairing_to_completed c f s x y t ht) ξ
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
  refine ⟨pairing_map_of_preserves_inf _ _ _ (fun a b ↦ (CompletedSubspaceFamily.changeProjectiveCoordinates γ).map_inf a b) ξ η,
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

theorem projective_matrix_det_ne_zero (v : OnePoint K) : (projectiveChartMatrix v).det ≠ 0 := by
  induction v using OnePoint.rec <;> simp [projectiveChartMatrix, Matrix.det_fin_two]

theorem node_first_rows_ne_of_ne {v w : OnePoint K} (h : v ≠ w) :
    projectiveChartMatrix v 0 0 * projectiveChartMatrix w 0 1 ≠ projectiveChartMatrix v 0 1 * projectiveChartMatrix w 0 0 := by
  induction v using OnePoint.rec <;> induction w using OnePoint.rec <;> simp_all [projectiveChartMatrix, eq_comm]

/-- An injective finite enumeration has precisely the given set of projective points as its range. -/
structure EnumeratesProjectivePoints (N : Finset (OnePoint K)) (nd : Fin k → OnePoint K) : Prop where
  inj : Function.Injective nd
  mem : ∀ v, v ∈ N ↔ v ∈ Set.range nd

omit [Field K] in
theorem enumerates_projective_points_equivFin (N : Finset (OnePoint K)) : EnumeratesProjectivePoints N fun i : Fin N.card ↦ (N.equivFin.symm i).1 :=
  ⟨fun _ _ e ↦ N.equivFin.symm.injective (Subtype.ext e),
    fun v ↦ ⟨fun statusFlagWeight ↦ ⟨N.equivFin ⟨v, statusFlagWeight⟩, by simp⟩, fun ⟨i, e⟩ ↦ e ▸ (N.equivFin.symm i).2⟩⟩

omit [Field K] in
theorem EnumeratesProjectivePoints.sum_eq_sum_enumeration {N : Finset (OnePoint K)} {nd : Fin k → OnePoint K} (h : EnumeratesProjectivePoints N nd) (F : OnePoint K → ℝ) :
    ∑ v ∈ N, F v = ∑ i, F (nd i) := by
  rw [show N = Finset.univ.map ⟨nd, h.inj⟩ by ext; simp [h.mem], Finset.sum_map]
  rfl

/-- Constructs finite filtration data from distinct projective points with integrally bounded test filtrations. -/
def configOfDistinctPoints {nd : Fin k → OnePoint K} (inj : Function.Injective nd) (z : Fin k → M.F) (R : Fin k → ℕ)
    (int : ∀ v, IsBoundedIntegralFiltration (z v) (R v)) : DivisorFiltrationData M k where
  g v := projectiveChartMatrix (nd v)
  det _ := projective_matrix_det_ne_zero _
  pairwise_distinct_directions _ _ h := node_first_rows_ne_of_ne (inj.ne h)
  z := z
  R := R
  int := int

def familyDivisorDegree (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedGradedFamily M) :=
  ∑ v, 𝔟.asymptoticJetPairing (projectiveChartMatrix (nd v)) (z v) - 𝔟.degreeDefect

theorem config_objective_eq_indexed {nd : Fin k → OnePoint K} (inj : Function.Injective nd) (z : Fin k → M.F) (R : Fin k → ℕ)
    int 𝔟 : (configOfDistinctPoints inj z R int).familyDivisorDegree 𝔟 = familyDivisorDegree nd z 𝔟 :=
  congrArg (· - 𝔟.degreeDefect) <| Finset.sum_congr rfl fun v _ ↦
    (SaturatedGradedFamily.slope_pairing_eq_at_cutoff (projective_matrix_det_ne_zero (nd v)) 𝔟 (int v)).symm

def shiftedIntegralRounding (θ : ℝ) (z : M.F) : M.F := (z.translateLevels θ).discretizeLevels 1 0 one_pos

theorem shifted_rounding_step θ (z : M.F) a : (shiftedIntegralRounding θ z).step a = z.step (⌈a⌉ - θ) := by
  simp [shiftedIntegralRounding]

theorem bounded_steps_shift_round {z : M.F} {R : ℝ} (h : z.HasPrimeSupportInClosedInterval R) {θ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsBoundedIntegralFiltration (shiftedIntegralRounding θ z) (⌈R⌉₊ + 1) := by
  refine ⟨fun a ↦ by rw [shifted_rounding_step, shifted_rounding_step, Int.ceil_intCast], ?_, ?_⟩ <;> rw [shifted_rounding_step]
  · apply h.low
    simp
    linarith [hθ.1, Nat.le_ceil R, Int.ceil_lt_add_one (-1 + -(⌈R⌉₊ : ℝ))]
  · apply h.high
    simp
    linarith [hθ.2, Nat.le_ceil R]

private theorem monotone_pairing_shift_round_point (𝔟 : SaturatedGradedFamily M) (v : OnePoint K) z :
    Monotone fun θ ↦ 𝔟.asymptoticJetPairing (projectiveChartMatrix v) (shiftedIntegralRounding θ z) := fun θ θ' hθ ↦
  SaturatedGradedFamily.slope_pairing_mono (projective_matrix_det_ne_zero v) 𝔟 fun a ↦ by
    simpa only [shifted_rounding_step] using z.anti (by linarith)

private theorem monotone_sum_pairings_shift_round (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedGradedFamily M) :
    Monotone fun θ ↦ ∑ v, 𝔟.asymptoticJetPairing (projectiveChartMatrix (nd v)) (shiftedIntegralRounding θ (z v)) := fun _ _ hθ ↦
  Finset.sum_le_sum fun v _ ↦ monotone_pairing_shift_round_point 𝔟 (nd v) (z v) hθ

theorem intervalIntegrable_rounded_pairing (𝔟 : SaturatedGradedFamily M) (v : OnePoint K) z :
    IntervalIntegrable (fun θ ↦ 𝔟.asymptoticJetPairing (projectiveChartMatrix v) (shiftedIntegralRounding θ z)) volume 0 1 :=
  (monotone_pairing_shift_round_point 𝔟 v z).intervalIntegrable

theorem intervalIntegrable_sum_rounded_pairings (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedGradedFamily M) :
    IntervalIntegrable (fun θ ↦ ∑ v, 𝔟.asymptoticJetPairing (projectiveChartMatrix (nd v)) (shiftedIntegralRounding θ (z v))) volume 0 1 :=
  (monotone_sum_pairings_shift_round nd z 𝔟).intervalIntegrable

theorem intervalIntegrable_rounded_objective (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedGradedFamily M) :
    IntervalIntegrable (fun θ ↦ familyDivisorDegree nd (fun v ↦ shiftedIntegralRounding θ (z v)) 𝔟) volume 0 1 :=
  Monotone.intervalIntegrable fun _ _ hθ ↦ sub_le_sub_right (monotone_sum_pairings_shift_round nd z 𝔟 hθ) _

/-- Averaging the objective over all unit shifts before rounding recovers the original objective. -/
theorem objective_eq_integral_shift_round (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedGradedFamily M) :
    familyDivisorDegree nd z 𝔟 = ∫ θ in (0 : ℝ)..1, familyDivisorDegree nd (fun v ↦ shiftedIntegralRounding θ (z v)) 𝔟 := by
  simp [familyDivisorDegree, intervalIntegral.integral_sub (intervalIntegrable_sum_rounded_pairings nd z 𝔟),
    intervalIntegral.integral_finsetSum fun v _ ↦ intervalIntegrable_rounded_pairing 𝔟 (nd v) (z v)]
  exact Finset.sum_congr rfl fun v _ ↦ SaturatedGradedFamily.slope_pairing_eq_integral_slices (projective_matrix_det_ne_zero _) 𝔟 (z v)

variable [Infinite K] {nd : Fin k → OnePoint K} {z : Fin k → M.F} {R : ℝ} {𝔟 upperGradedFamily : SaturatedGradedFamily M}

theorem bundle_pairing_add_le_sup_add_inf (inj : Function.Injective nd) (hz : ∀ v, (z v).HasPrimeSupportInClosedInterval R) (h : 𝔟.HasBoundedDegreeDefect) (h' : upperGradedFamily.HasBoundedDegreeDefect) :
    familyDivisorDegree nd z 𝔟 + familyDivisorDegree nd z upperGradedFamily ≤ familyDivisorDegree nd z (𝔟.ofWeightedSteps upperGradedFamily) + familyDivisorDegree nd z (𝔟.meet_closed upperGradedFamily) := by
  have I := intervalIntegrable_rounded_objective nd z
  simp only [objective_eq_integral_shift_round nd z, ← intervalIntegral.integral_add (I _) (I _)]
  refine intervalIntegral.integral_mono_on zero_le_one ((I _).add (I _)) ((I _).add (I _)) fun θ hθ ↦ ?_
  simpa only [config_objective_eq_indexed] using (configOfDistinctPoints inj _ _ fun v ↦ bounded_steps_shift_round (hz v) hθ).bundle_pairing_add_le_sup_add_inf h h'

theorem bundle_pairing_le_of_system_map {M' : RankedSubspaceSystem.{0} K} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') (inj : Function.Injective nd) (hz : ∀ v, (z v).HasPrimeSupportInClosedInterval R)
    (hz' : ∀ v, (d.actOnFiltration2 (z v)).HasPrimeSupportInClosedInterval R) (h : 𝔟.HasBoundedDegreeDefect) :
    familyDivisorDegree nd z 𝔟 ≤ familyDivisorDegree nd (fun v ↦ d.actOnFiltration2 (z v)) (𝔟.inducedRankedMorphism d) := by
  rw [objective_eq_integral_shift_round, objective_eq_integral_shift_round]
  refine intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_rounded_objective _ _ _)
    (intervalIntegrable_rounded_objective _ _ _) fun θ hθ ↦ ?_
  simpa only [config_objective_eq_indexed] using (configOfDistinctPoints inj _ _ fun v ↦ bounded_steps_shift_round (hz v) hθ).bundle_pairing_le_of_system_map d
    (configOfDistinctPoints inj _ _ fun v ↦ bounded_steps_shift_round (hz' v) hθ) rfl rfl (fun _ ↦ rfl) h

variable (Λ : IsAdmissibleReindexing K)

omit [Infinite K] in
theorem level_scale_zero : Λ.Q 0 = 1 := by simp [IsAdmissibleReindexing.Q]
omit [Infinite K] in
theorem level_scale_succ f : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  simp [IsAdmissibleReindexing.Q, pow_succ, mul_comm]
omit [Infinite K] in
theorem injective_inverse_point_twist f : Function.Injective (Λ.inverseIterate f) :=
  Option.map_injective (Λ.φ.symm.injective.iterate f)

/-- Sums the normalized local pairings at the selected points and subtracts the normalized level degree. -/
def normalizedLevelObjective (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : SaturatedGradedFamily M) :=
  ∑ v ∈ N, 𝔟.normalizedLevelPairing Λ f v (z v) - 𝔟.degreeDefect / Λ.Q f

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F}

omit [Infinite K] in
/-- The normalized objective agrees with the indexed objective on the inverse-twisted enumeration after scaling the test filtrations and dividing by the level scale. -/
theorem EnumeratesProjectivePoints.level_objective_eq_indexed_div (hN : EnumeratesProjectivePoints N nd) (z : OnePoint K → M.F) (f : ℕ) 𝔟 :
    normalizedLevelObjective Λ N z f 𝔟 = familyDivisorDegree (Λ.inverseIterate f ∘ nd) (fun i ↦ Λ.Q f • z (nd i)) 𝔟 / Λ.Q f := by
  simp only [normalizedLevelObjective, familyDivisorDegree, SaturatedGradedFamily.normalizedLevelPairing, sub_div, Finset.sum_div, hN.sum_eq_sum_enumeration]
  rfl

/-- The normalized level objective is supermodular for bounded tests and finite-degree level families. -/
theorem level_objective_add_le_sup_add_inf (hz : ∀ v, (z v).HasPrimeSupportInClosedInterval R) (f : ℕ) (h : 𝔟.HasBoundedDegreeDefect) (h' : upperGradedFamily.HasBoundedDegreeDefect) :
    normalizedLevelObjective Λ N z f 𝔟 + normalizedLevelObjective Λ N z f upperGradedFamily ≤ normalizedLevelObjective Λ N z f (𝔟.ofWeightedSteps upperGradedFamily) + normalizedLevelObjective Λ N z f (𝔟.meet_closed upperGradedFamily) := by
  have hE := enumerates_projective_points_equivFin N
  simp only [hE.level_objective_eq_indexed_div Λ z f, ← add_div]
  gcongr ?_ / _
  exact bundle_pairing_add_le_sup_add_inf ((injective_inverse_point_twist Λ f).comp hE.inj) (fun _ ↦ (hz _).smul (Λ.Q f)) h h'

omit [Infinite K] in
theorem bounded_support_reduction {M'} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') {y} (h : y.HasPrimeSupportInClosedInterval R) : (d.actOnFiltration2 y).HasPrimeSupportInClosedInterval R :=
  ⟨fun a ha ↦ (congrArg (d.gradedTarget Unit) (h.low a ha)).trans (d.image_top_eq_top Unit),
    fun a ha ↦ (congrArg (d.gradedTarget Unit) (h.high a ha)).trans d.morphism_image_bot⟩

theorem normalized_level_objective_le_reduced {M' : RankedSubspaceSystem.{0} K} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') (hz : ∀ v, (z v).HasPrimeSupportInClosedInterval R) f (h : 𝔟.HasBoundedDegreeDefect) :
    normalizedLevelObjective Λ N z f 𝔟 ≤ normalizedLevelObjective Λ N (fun v ↦ d.actOnFiltration2 (z v)) f (𝔟.inducedRankedMorphism d) := by
  have hE := enumerates_projective_points_equivFin N
  rw [hE.level_objective_eq_indexed_div Λ z f, hE.level_objective_eq_indexed_div Λ _ f]
  gcongr
  simpa only [RankedSubspaceSystem.RankPreservingSubspaceMorphism.filtration_morphism_smul] using bundle_pairing_le_of_system_map d ((injective_inverse_point_twist Λ f).comp hE.inj)
    (fun _ ↦ (hz _).smul (Λ.Q f)) (fun _ ↦ bounded_support_reduction d ((hz _).smul (Λ.Q f))) h

end FiltrationDegreeObjectives
end PolynomialFiltrations
open MetricCone CompleteCAT0Space ContinuousValuedLattice
namespace PolynomialFiltrations
namespace FiltrationDegreeObjectives
variable {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {x y : CompletedSubspaceFamily Λ M} {ε δ : ℝ}

/-- Sums the local pairings of a completed subspace family at the specified points and subtracts its real degree. -/
def subspaceDegreeObjective (x : CompletedSubspaceFamily Λ M) := ∑ v ∈ N, CompletedSubspaceFamily.asymptoticJetPairing v (z v) x - x.degreeDefect.toReal

open CompletedSubspaceFamily in
theorem completed_local_pairing_bot s y : asymptoticJetPairing s y (⊥ : CompletedSubspaceFamily Λ M) = 0 := by
  rw [← const_family_bot, pairing_const_family_eq_inner, ValuedFiltration.unit_step_bot_eq_zero, cone_pairing_zero_left]
open CompletedSubspaceFamily in
theorem completed_local_pairing_top s y : asymptoticJetPairing s y (⊤ : CompletedSubspaceFamily Λ M) = y.slopeMoment := by
  rw [← const_family_top, pairing_const_family_eq_inner, ValuedFiltration.pairing_unit_step_top_eq_moment]
open CompletedSubspaceFamily in
theorem completed_degree_bot : degreeDefect (⊥ : CompletedSubspaceFamily Λ M) = 0 := by rw [← const_family_bot]; exact completed_degree_const_eq_zero _
open CompletedSubspaceFamily in
theorem completed_degree_top : degreeDefect (⊤ : CompletedSubspaceFamily Λ M) = 0 := by rw [← const_family_top]; exact completed_degree_const_eq_zero _
theorem subspace_objective_bot : subspaceDegreeObjective N z (⊥ : CompletedSubspaceFamily Λ M) = 0 := by simp [subspaceDegreeObjective, completed_local_pairing_bot, completed_degree_bot]
theorem subspace_objective_top : subspaceDegreeObjective N z (⊤ : CompletedSubspaceFamily Λ M) = ∑ v ∈ N, (z v).slopeMoment := by simp [subspaceDegreeObjective, completed_local_pairing_top, completed_degree_top]

theorem gen_degree_ne_top f (𝔟 : SaturatedGradedFamily M) (h : 𝔟.HasBoundedDegreeDefect) : (CompletedSubspaceFamily.gen Λ f 𝔟 h).degreeDefect ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (CompletedSubspaceFamily.degree_gen_le_normalized_degree f 𝔟 h)

theorem degree_sup_inf_ne_top (hx : x.degreeDefect ≠ ∞) (hy : y.degreeDefect ≠ ∞) : (x ⊔ y).degreeDefect ≠ ∞ ∧ (x ⊓ y).degreeDefect ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (CompletedSubspaceFamily.completed_degree_sup_add_inf_le x y))

open CompletedSubspaceFamily in
theorem normalized_level_objective_le_gen (f : ℕ) {𝔟} (h : 𝔟.HasBoundedDegreeDefect) : normalizedLevelObjective Λ N z f 𝔟 ≤ subspaceDegreeObjective N z (gen Λ f 𝔟 h) := by
  simp only [normalizedLevelObjective, subspaceDegreeObjective, completed_pairing_gen]
  linarith [ENNReal.toReal_le_of_le_ofReal (div_nonneg 𝔟.degree_defect_nonneg (Λ.Q f).coe_nonneg)
    (degree_gen_le_normalized_degree (Λ := Λ) f 𝔟 h)]

open Finset CompletedSubspaceFamily in
/-- The sum of local pairings changes by at most a prescribed tolerance for families within a sufficiently small distance. -/
theorem exists_sum_pairing_modulus (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : CompletedSubspaceFamily Λ M, valuationDistance x y ≤ δ → ∑ v ∈ N, asymptoticJetPairing v (z v) x ≤ ∑ v ∈ N, asymptoticJetPairing v (z v) y + ε := by
  set S := ∑ v ∈ N, radialNorm (z v)
  have hS : 0 ≤ S := sum_nonneg fun v _ ↦ radial_norm_nonneg _
  refine ⟨(ε / (S + 1)) ^ 2, by positivity, fun x y hxy ↦ ?_⟩
  have hr := (Real.sqrt_le_sqrt hxy).trans_eq
      (Real.sqrt_sq (by positivity))
  have key := sum_le_sum fun v (_ : v ∈ N) ↦
    (bundle_slope_pairing_sub_le v (z v) x y).trans (mul_le_mul_of_nonneg_left hr (radial_norm_nonneg _))
  rw [sum_sub_distrib, ← sum_mul, mul_div_assoc', le_div_iff₀ (by positivity)] at key
  nlinarith

/-- Near a given family, finite degrees are bounded below by its real degree minus the prescribed tolerance. -/
theorem exists_degree_toReal_lower_bound y (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : CompletedSubspaceFamily Λ M, x.degreeDefect ≠ ∞ → valuationDistance x y ≤ δ → y.degreeDefect.toReal ≤ x.degreeDefect.toReal + ε := by
  by_contra hno
  push Not at hno
  choose u hu using fun n : ℕ ↦ hno (1 / (n + 1)) Nat.one_div_pos_of_nat
  have pos : 0 ≤ y.degreeDefect.toReal - ε := by linarith [(hu 0).2.2, ENNReal.toReal_nonneg (a := (u 0).degreeDefect)]
  have hle := CompletedSubspaceFamily.degree_le_of_tendsto_dist_zero u y (ENNReal.ofReal (y.degreeDefect.toReal - ε))
    (squeeze_zero (fun n ↦ valuation_distance_nonneg _ _) (fun n ↦ (hu n).2.1)
      tendsto_one_div_add_atTop_nhds_zero_nat) fun n ↦ by
    rw [← ENNReal.ofReal_toReal (hu n).1]
    exact ENNReal.ofReal_le_ofReal (by linarith [(hu n).2.2])
  linarith [ENNReal.toReal_le_of_le_ofReal pos hle]

/-- Near a given family, the subspace objective of a finite-degree family is at most the given objective plus the prescribed tolerance. -/
theorem exists_subspace_objective_upper_bound y (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : CompletedSubspaceFamily Λ M, x.degreeDefect ≠ ∞ → valuationDistance x y ≤ δ → subspaceDegreeObjective N z x ≤ subspaceDegreeObjective N z y + ε := by
  obtain ⟨δ₁, h₁, H₁⟩ := exists_sum_pairing_modulus N z (half_pos hε)
  obtain ⟨δ₂, h₂, H₂⟩ := exists_degree_toReal_lower_bound y (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun x hx hxy ↦ ?_⟩
  simp only [subspaceDegreeObjective]
  linarith [H₁ x y (hxy.trans (min_le_left _ _)), H₂ x hx (hxy.trans (min_le_right _ _))]

open CompletedSubspaceFamily in
private theorem nonempty_integral_realization f n 𝔟 h : ∃ (𝔠 : SaturatedGradedFamily M) (hc : 𝔠.HasBoundedDegreeDefect),
    gen Λ (f + n) 𝔠 hc = gen Λ f 𝔟 h ∧ 𝔠.degreeDefect / Λ.Q (f + n) = 𝔟.degreeDefect / Λ.Q f := by
  induction n with
  | zero => exact ⟨𝔟, h, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨𝔠, hc, e, d⟩ := ih
    refine ⟨𝔠.pull Λ, (𝔠.frobenius_pull_degree_defect Λ).2.1.2 hc, (gen_pull_succ_eq (f + n) hc).trans e, ?_⟩
    rw [← d, (𝔠.frobenius_pull_degree_defect Λ).2.2, ← add_assoc, level_scale_succ, NNReal.coe_mul, NNReal.coe_natCast,
      mul_div_mul_left _ _ (Nat.cast_ne_zero.2 Λ.q_pos.ne')]

open CompletedSubspaceFamily in
/-- All sufficiently high levels admit generator approximations to a finite-degree family with controlled distance and excess degree. -/
theorem eventually_exists_gen_degree_approx (hx : x.degreeDefect ≠ ∞) (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ (𝔟 : SaturatedGradedFamily M) (h : 𝔟.HasBoundedDegreeDefect),
    valuationDistance (gen Λ f 𝔟 h) x ≤ ε ∧ 𝔟.degreeDefect / Λ.Q f ≤ x.degreeDefect.toReal + ε := by
  obtain ⟨f₀, -, 𝔟, ⟨h, tendsto_of_approximation⟩, hd⟩ := valuation_limit_comparison x hx hε 0
  refine eventually_atTop.2 ⟨f₀, fun f hf ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hf
  obtain ⟨𝔠, hc, e, d⟩ := nonempty_integral_realization f₀ n 𝔟 h
  refine ⟨𝔠, hc, ?_, d.le.trans hd⟩
  rw [e, valuation_distance_comm]
  exact (family_dist_le_iff_pointwise _ _ _).2 tendsto_of_approximation

/-- At sufficiently high levels, a nearby generator has normalized objective at least the completed objective minus the prescribed error. -/
theorem eventually_exists_gen_objective_approx (hx : x.degreeDefect ≠ ∞) (hε : 0 < ε) (hδ : 0 < δ) : ∀ᶠ f in atTop, ∃ (𝔟 : SaturatedGradedFamily M) (h : 𝔟.HasBoundedDegreeDefect),
    valuationDistance (CompletedSubspaceFamily.gen Λ f 𝔟 h) x ≤ δ ∧ subspaceDegreeObjective N z x ≤ normalizedLevelObjective Λ N z f 𝔟 + ε := by
  obtain ⟨η, hη, H⟩ := exists_sum_pairing_modulus N z (half_pos hε)
  have m := min_le_right δ (min η (ε / 2))
  filter_upwards [eventually_exists_gen_degree_approx hx (lt_min hδ (lt_min hη (half_pos hε)))] with f ⟨𝔟, h, tendsto_of_approximation, hd⟩
  refine ⟨𝔟, h, tendsto_of_approximation.trans (min_le_left _ _), ?_⟩
  have c := H x _ ((valuation_distance_comm _ _).le.trans (tendsto_of_approximation.trans (m.trans (min_le_left _ _))))
  simp only [subspaceDegreeObjective, normalizedLevelObjective, CompletedSubspaceFamily.completed_pairing_gen] at c ⊢
  linarith [m.trans (min_le_right η (ε / 2))]

open CompletedSubspaceFamily in
private theorem dist_reduced_families_le {M'} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') (a b : CompletedSubspaceFamily Λ M) :
    valuationDistance (inducedRankedMorphism d a) (inducedRankedMorphism d b) ≤ valuationDistance a b := by
  have h₁ := val_le_val_of_le ((inducedRankedMorphism d).mono.le_map_sup a b)
  have h₂ := val_le_val_of_le ((inducedRankedMorphism d).mono.map_inf_le a b)
  rw [val_reduced_family] at h₁ h₂
  simp only [valuationDistance]
  linarith

section Bounded
variable {z} {R} (hz : ∀ v, (z v).HasPrimeSupportInClosedInterval R)
include hz

open CompletedSubspaceFamily in
/-- For bounded test filtrations, the subspace degree objective is supermodular on finite-degree families. -/
theorem bounded_objective_add_le_sup_add_inf (hx : x.degreeDefect ≠ ∞) (hy : y.degreeDefect ≠ ∞) :
    subspaceDegreeObjective N z x + subspaceDegreeObjective N z y ≤ subspaceDegreeObjective N z (x ⊔ y) + subspaceDegreeObjective N z (x ⊓ y) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hQuarterTolerancePos : 0 < ε / 4 := by positivity
  obtain ⟨δ₁, h₁, H₁⟩ := exists_subspace_objective_upper_bound N z (x ⊔ y) hQuarterTolerancePos
  obtain ⟨δ₂, h₂, H₂⟩ := exists_subspace_objective_upper_bound N z (x ⊓ y) hQuarterTolerancePos
  have hδ : 0 < min δ₁ δ₂ / 2 := by positivity
  obtain ⟨f, ⟨𝔞, ha, hAtomlessLaw, dist_last_first_eq_side⟩, ⟨𝔟, hb, nb, hSecondDegreeBound⟩⟩ :=
    ((eventually_exists_gen_objective_approx N z hx hQuarterTolerancePos hδ).and (eventually_exists_gen_objective_approx N z hy hQuarterTolerancePos hδ)).exists
  have j := gen_sup_eq f ha hb ▸ normalized_level_objective_le_gen (Λ := Λ) N z f (ha.ofWeightedSteps hb)
  have i := gen_inf_eq f ha hb ▸ normalized_level_objective_le_gen (Λ := Λ) N z f (ha.meet_closed hb)
  set a := gen Λ f 𝔞 ha
  set b := gen Λ f 𝔟 hb
  have tendsto_of_approximation := valuation_dist_sup_inf_le_add a x b y
  have := valuation_distance_nonneg (a ⊔ b) (x ⊔ y)
  have := valuation_distance_nonneg (a ⊓ b) (x ⊓ y)
  have := min_le_left δ₁ δ₂
  have := min_le_right δ₁ δ₂
  have fab := degree_sup_inf_ne_top (gen_degree_ne_top (Λ := Λ) f 𝔞 ha) (gen_degree_ne_top (Λ := Λ) f 𝔟 hb)
  linarith [level_objective_add_le_sup_add_inf Λ (N := N) hz f ha hb, H₁ _ fab.1 (by linarith),
    H₂ _ fab.2 (by linarith)]

open CompletedSubspaceFamily in
theorem bounded_subspace_objective_le_reduced {M' : RankedSubspaceSystem.{0} K} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') (hx : x.degreeDefect ≠ ∞) :
    subspaceDegreeObjective N z x ≤ subspaceDegreeObjective N (fun v ↦ d.actOnFiltration2 (z v)) (inducedRankedMorphism d x) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, H⟩ := exists_subspace_objective_upper_bound N (fun v ↦ d.actOnFiltration2 (z v)) (inducedRankedMorphism d x) (half_pos hε)
  obtain ⟨f, 𝔟, h, tendsto_of_approximation, hd⟩ := (eventually_exists_gen_objective_approx N z hx (half_pos hε) hδ).exists
  have busemannDistanceIntegrand := normalized_level_objective_le_reduced Λ (N := N) d hz f h
  have le := reduced_family_gen d f h ▸
    normalized_level_objective_le_gen (Λ := Λ) N (fun v ↦ d.actOnFiltration2 (z v)) f (𝔟.induced_family_rank_defect_and_fibers d h).1
  linarith [H _ (ne_top_of_le_ne_top (gen_degree_ne_top f 𝔟 h) (reduced_family_degree_le d _))
    ((dist_reduced_families_le d _ _).trans tendsto_of_approximation)]
end Bounded

theorem completed_pairing_single_step s y (x : CompletedSubspaceFamily Λ M) : CompletedFamilyFiltration.asymptoticJetPairing s y (ValuedFiltration.unitStep x) = CompletedSubspaceFamily.asymptoticJetPairing s y x :=
  ValuedFiltration.integrated_degree_integrability (completed_local_pairing_bot s y) x

theorem continuous_local_pairing s (x : CompletedSubspaceFamily Λ M) : Continuous fun y : M.F ↦ CompletedSubspaceFamily.asymptoticJetPairing s y x := by
  refine (LipschitzWith.of_le_add_mul' (radialNorm (ValuedFiltration.unitStep x : CompletedFamilyFiltration Λ M)) fun y y' ↦ ?_).continuous
  rw [← completed_pairing_single_step, ← completed_pairing_single_step]
  linarith [CompletedFamilyFiltration.slope_pairing_sub_le_dist_mul_norm (ValuedFiltration.unitStep x) s y y']

theorem tendsto_subspace_objective_truncate (x : CompletedSubspaceFamily Λ M) :
    Tendsto (fun A : ℝ≥0 ↦ subspaceDegreeObjective N (fun v ↦ (z v).truncateRange A) x) atTop (𝓝 (subspaceDegreeObjective N z x)) := by
  simp only [subspaceDegreeObjective]
  exact (tendsto_finsetSum _ fun v _ ↦ ((continuous_local_pairing v x).tendsto (z v)).comp
      (ValuedFiltration.tendsto_truncate_range_atTop (z v))).sub_const _

/-- The subspace degree objective is supermodular on finite-degree families. -/
theorem subspace_objective_add_le_sup_add_inf (hx : x.degreeDefect ≠ ∞) (hy : y.degreeDefect ≠ ∞) :
    subspaceDegreeObjective N z x + subspaceDegreeObjective N z y ≤ subspaceDegreeObjective N z (x ⊔ y) + subspaceDegreeObjective N z (x ⊓ y) :=
  le_of_tendsto_of_tendsto' ((tendsto_subspace_objective_truncate N z x).add (tendsto_subspace_objective_truncate N z y))
    ((tendsto_subspace_objective_truncate N z _).add (tendsto_subspace_objective_truncate N z _))
    fun A ↦ bounded_objective_add_le_sup_add_inf N (fun v ↦ ValuedFiltration.bounded_support_truncate_range (z v) A) hx hy

/-- The subspace degree objective increases under simultaneous reduction of the family and the tests. -/
theorem subspace_objective_le_reduced {M'} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') (hx : x.degreeDefect ≠ ∞) :
    subspaceDegreeObjective N z x ≤ subspaceDegreeObjective N (fun v ↦ d.actOnFiltration2 (z v)) (CompletedSubspaceFamily.inducedRankedMorphism d x) := by
  have clip (A : ℝ≥0) (y : M.F) : d.actOnFiltration2 (y.truncateRange A) = (d.actOnFiltration2 y).truncateRange A := ValuedFiltration.map_valuation_preserving_truncate _ _ _ A y
  refine le_of_tendsto_of_tendsto' (tendsto_subspace_objective_truncate N z x) ?_
    fun A ↦ bounded_subspace_objective_le_reduced N (fun v ↦ ValuedFiltration.bounded_support_truncate_range (z v) A) d hx
  simpa only [clip] using tendsto_subspace_objective_truncate N (fun v ↦ d.actOnFiltration2 (z v)) (CompletedSubspaceFamily.inducedRankedMorphism d x)

end FiltrationDegreeObjectives
end PolynomialFiltrations
end Shukta
namespace Shukta
open MetricCone CompleteCAT0Space
namespace PolynomialFiltrations
namespace FiltrationDegreeObjectives
open CompletedFamilyFiltration
variable {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : CompletedFamilyFiltration Λ M}

/-- The filtration has finitely many distinct steps and every step has finite completed degree. -/
structure HasFiniteStepsOfFiniteDegree (ξ : CompletedFamilyFiltration Λ M) : Prop where
  fin : (Set.range ξ.step).Finite
  dg : ∀ a, (ξ.step a).degreeDefect ≠ ∞

theorem HasFiniteStepsOfFiniteDegree.extended_degree_eq_integral_finite_steps (h : HasFiniteStepsOfFiniteDegree ξ) : ξ.extendedFiltrationDegree = ENNReal.ofReal (∫ a, (ξ.step a).degreeDefect.toReal) := by
  have hi :=
    ValuedFiltration.integrable_apply_step_of_finite_range h.fin (fun S : CompletedSubspaceFamily Λ M ↦ S.degreeDefect.toReal) (by simp [completed_degree_bot]) (by simp [completed_degree_top])
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
  exact lintegral_congr fun a ↦ (ENNReal.ofReal_toReal (h.dg a)).symm

theorem HasFiniteStepsOfFiniteDegree.has_finite_degree (h : HasFiniteStepsOfFiniteDegree ξ) : ξ.HasFiniteFiltrationDegree :=
  h.extended_degree_eq_integral_finite_steps.trans_ne ENNReal.ofReal_ne_top

open ValuedFiltration in
/-- The objective of a finite-step filtration with finite step degrees equals the filtration integral of the subspace objective. -/
theorem HasFiniteStepsOfFiniteDegree.objective_eq_step_integral (h : HasFiniteStepsOfFiniteDegree ξ) : divisorDegree N z ξ = integratedFiltrationDegree (subspaceDegreeObjective N z) ξ := by
  unfold subspaceDegreeObjective
  rw [filtration_integral_sub h.fin (by simp [completed_local_pairing_bot]) (by simp [completed_degree_bot]), filtration_integral_finset_sum h.fin N fun v ↦ completed_local_pairing_bot v (z v),
    filtration_integral_eq_integral_step h.fin (by simp [completed_degree_bot]) (by simp [completed_degree_top]), divisorDegree, degreeDefect, h.extended_degree_eq_integral_finite_steps,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)]
  rfl



theorem finite_degree_steps_to_completed (c : FiniteGradedFamilyFiltration M) f : HasFiniteStepsOfFiniteDegree (c.toCompletedFiltration Λ f) := by
  classical
  refine ⟨(c.fin.image fun b ↦ if h : b.HasBoundedDegreeDefect then CompletedSubspaceFamily.gen Λ f b h else ⊥).subset ?_,
    fun a ↦ gen_degree_ne_top f (c.step a) (c.deg a)⟩
  exact Set.range_subset_iff.2 fun a ↦ ⟨c.step a, ⟨a, rfl⟩, by simp [c.deg a]; rfl⟩

/-- The sublattice of completed families with finite degree. -/
def finiteDegreeSublattice Λ (M : RankedSubspaceSystem.{0} K) : Sublattice (CompletedSubspaceFamily Λ M) where
  carrier := {x | x.degreeDefect ≠ ∞}
  supClosed' _ hx _ hy := (degree_sup_inf_ne_top hx hy).1
  infClosed' _ hx _ hy := (degree_sup_inf_ne_top hx hy).2

theorem HasFiniteStepsOfFiniteDegree.box (h : HasFiniteStepsOfFiniteDegree ξ) (h' : HasFiniteStepsOfFiniteDegree η) :
    HasFiniteStepsOfFiniteDegree (ξ ⊞₂ η) ∧ divisorDegree N z ξ + divisorDegree N z η ≤ divisorDegree N z (ξ ⊞₂ η) := by
  obtain ⟨le, mem⟩ := ValuedFiltration.degree_add_le_box_and_steps_mem (subspaceDegreeObjective N z) (finiteDegreeSublattice Λ M) (subspace_objective_bot N z)
    (fun _ ha _ hb ↦ subspace_objective_add_le_sup_add_inf N z ha hb) h.fin h'.fin h.dg h'.dg
  have hb : HasFiniteStepsOfFiniteDegree (ξ ⊞₂ η) := ⟨ValuedFiltration.finite_range_box h.fin h'.fin, mem⟩
  rw [h.objective_eq_step_integral, h'.objective_eq_step_integral, hb.objective_eq_step_integral]
  exact ⟨hb, le⟩

open ValuedFiltration CompletedSubspaceFamily in
theorem HasFiniteStepsOfFiniteDegree.inducedRankedMorphism {M' : RankedSubspaceSystem.{0} K} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') (h : HasFiniteStepsOfFiniteDegree ξ) :
    HasFiniteStepsOfFiniteDegree (ξ.inducedRankedMorphism d) ∧ divisorDegree N z ξ ≤ divisorDegree N (fun v ↦ d.actOnFiltration2 (z v)) (ξ.inducedRankedMorphism d) := by
  have hb : HasFiniteStepsOfFiniteDegree (ξ.inducedRankedMorphism d) := ⟨finite_step_range_map_steps _ _ _ h.fin,
    fun a ↦ ne_top_of_le_ne_top (h.dg a) (reduced_family_degree_le d _)⟩
  rw [h.objective_eq_step_integral, hb.objective_eq_step_integral, CompletedFamilyFiltration.inducedRankedMorphism, filtration_integral_map_steps]
  refine ⟨hb, filtration_integral_mono_of_top_eq h.fin (subspace_objective_bot N z) ?_ ?_ fun a ↦ subspace_objective_le_reduced N z d (h.dg a)⟩
  · rw [map_bot_of_val_preserving _ (val_reduced_family d), subspace_objective_bot]
  · simp only [reduced_family_top, subspace_objective_top, RankedSubspaceSystem.RankPreservingSubspaceMorphism.morphism_filtration_first_moment]

theorem continuous_sum_local_pairings : Continuous fun ξ : CompletedFamilyFiltration Λ M ↦ ∑ v ∈ N, asymptoticJetPairing v (z v) ξ :=
  continuous_finsetSum N fun v _ ↦ (LipschitzWith.of_le_add_mul' (radialNorm (z v)) fun ξ η ↦ by
    linarith [completed_pairing_sub_le_family_dist ξ η v (z v)]).continuous

/-- Convergent lower bounds for the objectives pass to the limit filtration, which has finite degree. -/
theorem objective_ge_of_tendsto_lower_bounds {x : ℕ → CompletedFamilyFiltration Λ M} {low : ℕ → ℝ} {c} (hx : Tendsto x atTop (𝓝 ξ))
    (fin : ∀ n, (x n).HasFiniteFiltrationDegree) (hc : Tendsto low atTop (𝓝 c)) (le : ∀ n, low n ≤ divisorDegree N z (x n)) :
    ξ.HasFiniteFiltrationDegree ∧ c ≤ divisorDegree N z ξ := by
  have statusFlagWeight := (((continuous_sum_local_pairings N z).tendsto ξ).comp hx).sub hc
  have pointwise_bound := fun n ↦ le_sub_comm.1 (le n)
  have h0 := ge_of_tendsto' statusFlagWeight fun n ↦ ENNReal.toReal_nonneg.trans (pointwise_bound n)
  have lim : ξ.extendedFiltrationDegree ≤ ENNReal.ofReal (∑ v ∈ N, asymptoticJetPairing v (z v) ξ - c) := by
    refine (extended_degree_le_liminf ξ x hx).trans ((liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)).trans_eq
      ((ENNReal.tendsto_ofReal statusFlagWeight).liminf_eq))
    rw [← ENNReal.ofReal_toReal (fin n)]
    exact ENNReal.ofReal_le_ofReal (pointwise_bound n)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top lim, le_sub_comm.1 (ENNReal.toReal_le_of_le_ofReal h0 lim)⟩

/-- Sums the local pairings of the embedded finite filtration and subtracts its normalized degree. -/
def finiteLevelFiltrationObjective (Λ : IsAdmissibleReindexing K) (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (c : FiniteGradedFamilyFiltration M) :=
  ∑ v ∈ N, asymptoticJetPairing v (z v) (c.toCompletedFiltration Λ f) - c.degreeDefect / Λ.Q f

theorem finite_level_objective_le_completed (f : ℕ) (c : FiniteGradedFamilyFiltration M) : finiteLevelFiltrationObjective Λ N z f c ≤ divisorDegree N z (c.toCompletedFiltration Λ f) :=
  sub_le_sub_left (FiniteGradedFamilyFiltration.degree_to_completed_filtration_le c f).2 _

/-- A finite-degree filtration admits a convergent sequence of level approximants whose objective values admit lower bounds converging to its objective. -/
theorem exists_objective_approx_sequence (h : ξ.HasFiniteFiltrationDegree) : ∃ (f : ℕ → ℕ) (c : ℕ → FiniteGradedFamilyFiltration M) (low : ℕ → ℝ),
    Tendsto (fun n ↦ (c n).toCompletedFiltration Λ (f n)) atTop (𝓝 ξ) ∧ Tendsto low atTop (𝓝 (divisorDegree N z ξ)) ∧
      ∀ n, low n ≤ finiteLevelFiltrationObjective Λ N z (f n) (c n) := by
  choose f _hf c hc using fun n : ℕ ↦ exists_high_level_degree_approx ξ h (Nat.one_div_pos_of_nat (n := n) (α := ℝ)) 0
  have hξ := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (dist_comm _ _).trans_le (hc n).1) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hl := ((((continuous_sum_local_pairings N z).tendsto ξ).comp hξ).sub_const ξ.degreeDefect).sub
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at hl
  refine ⟨f, c, _, hξ, hl, fun n ↦ ?_⟩
  dsimp [finiteLevelFiltrationObjective]
  linarith [(hc n).2]

/-- The convolution of two finite-degree filtrations has finite degree and its objective is at least the sum of their objectives. -/
theorem objective_add_le_box (h : ξ.HasFiniteFiltrationDegree) (h' : η.HasFiniteFiltrationDegree) : HasFiniteFiltrationDegree (ξ ⊞₂ η) ∧ divisorDegree N z ξ + divisorDegree N z η ≤ divisorDegree N z (ξ ⊞₂ η) := by
  obtain ⟨f, c, low, hc, hl, hle⟩ := exists_objective_approx_sequence N z h
  obtain ⟨f', c', lowerObjectiveSequence, hc', hl', hle'⟩ := exists_objective_approx_sequence N z h'
  have key := fun n ↦ (finite_degree_steps_to_completed (Λ := Λ) (c n) (f n)).box N z (finite_degree_steps_to_completed (c' n) (f' n))
  refine objective_ge_of_tendsto_lower_bounds N z (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ dist_box_le_sum_dist _ _ _ _) (by simpa using ((tendsto_iff_dist_tendsto_zero.1 hc).add
      (tendsto_iff_dist_tendsto_zero.1 hc'))))) (fun n ↦ (key n).1.has_finite_degree) (hl.add hl') fun n ↦ ?_
  exact (add_le_add ((hle n).trans (finite_level_objective_le_completed N z _ _)) ((hle' n).trans (finite_level_objective_le_completed N z _ _))).trans (key n).2

open CompletedSubspaceFamily in
/-- Reduction preserves finite degree and increases the filtration objective when the tests are reduced as well. -/
theorem filtration_objective_le_reduced {M' : RankedSubspaceSystem.{0} K} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') (h : ξ.HasFiniteFiltrationDegree) :
    (ξ.inducedRankedMorphism d).HasFiniteFiltrationDegree ∧ divisorDegree N z ξ ≤ divisorDegree N (fun v ↦ d.actOnFiltration2 (z v)) (ξ.inducedRankedMorphism d) := by
  obtain ⟨f, c, low, hc, hl, hle⟩ := exists_objective_approx_sequence N z h
  have key := fun n ↦ (finite_degree_steps_to_completed (Λ := Λ) (c n) (f n)).inducedRankedMorphism N z d
  refine objective_ge_of_tendsto_lower_bounds N _
    (((ValuedFiltration.lipschitzWith_map_valuation_preserving (inducedRankedMorphism d) (val_reduced_family d) (reduced_family_top d)).continuous.tendsto ξ).comp hc)
    (fun n ↦ (key n).1.has_finite_degree) hl fun n ↦ (hle n).trans ((finite_level_objective_le_completed N z _ _).trans (key n).2)

end FiltrationDegreeObjectives
namespace FiltrationDegreeObjectives
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K} {k : ℕ} (D : DivisorFiltrationData M k) (Λ : IsAdmissibleReindexing K)
variable {nd : Fin k → OnePoint K}

theorem exists_smul_first_row_of_point_root {v : Fin k} {s} (h : D.windowLogLinearForm v (toRealCoordinates s) = 0) : ∃ c : K, D.g v 0 = c • projectiveChartMatrix s 0 :=
  by
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨D.g v 0 1, funext fun i ↦ ?_⟩
    simp [DivisorFiltrationData.windowLogLinearForm, toRealCoordinates] at h
    fin_cases i <;> simp [projectiveChartMatrix, h]
  | coe a =>
    refine ⟨D.g v 0 0, funext fun i ↦ ?_⟩
    simp [DivisorFiltrationData.windowLogLinearForm, toRealCoordinates] at h
    fin_cases i <;> simp [projectiveChartMatrix]
    linear_combination h

theorem node_injective_of_factor_zero (hg : ∀ v, D.windowLogLinearForm v (toRealCoordinates (nd v)) = 0) : Function.Injective nd := by
  intro v w hvw
  by_contra hSideCondition
  obtain ⟨c, hc⟩ := exists_smul_first_row_of_point_root D (hg v)
  obtain ⟨c', hc'⟩ := exists_smul_first_row_of_point_root D (hg w)
  apply D.pairwise_distinct_directions hSideCondition
  rw [hc, hc', hvw]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem projective_chart_up_one_eq_map s a : projectiveChartMatrix (Λ.up 1 s) 0 a = Λ.φ (projectiveChartMatrix s 0 a) := by
  induction s using OnePoint.rec <;> fin_cases a <;> simp [IsAdmissibleReindexing.up, projectiveChartMatrix]

def scaledDivisorData (inj : Function.Injective nd) f :=
  configOfDistinctPoints ((injective_inverse_point_twist Λ f).comp inj) (fun v ↦ Λ.Q f • D.z v) (fun v ↦ Λ.q ^ f * D.R v)
    fun v ↦ (D.int v).smul (Λ.q ^ f)

variable [Infinite K] (inj : Function.Injective nd) (hg : ∀ v, D.windowLogLinearForm v (toRealCoordinates (nd v)) = 0)

open IsAdmissibleReindexing in
include hg in
theorem scaled_config_eval_inverse_twist (f : ℕ) s :
    (scaledDivisorData D Λ inj f).divisorFiltration.evaluationFiber (toRealCoordinates (Λ.inverseIterate f s)) = Λ.Q f • D.divisorFiltration.evaluationFiber (toRealCoordinates s) := by
  induction f generalizing s with
  | zero =>
    have e := generated_fiber_shift_of_embedding (scaledDivisorData D Λ inj 0) D (Function.Embedding.refl _) 0
      (fun v ↦ by simpa [scaledDivisorData, configOfDistinctPoints] using exists_smul_first_row_of_point_root D (hg v))
      (fun v ↦ by simp [scaledDivisorData, configOfDistinctPoints, level_scale_zero]) (fun w hw ↦ (hw ⟨w, rfl⟩).elim) (toRealCoordinates s) 1 one_ne_zero
    simp only [one_smul, Pi.zero_apply, Finset.sum_const_zero, Int.cast_zero, ValuedFiltration.translate_levels_zero] at e
    simp [e, level_scale_zero]
  | succ f ih =>
    rw [generated_fiber_frobenius_eq Λ (scaledDivisorData D Λ inj f) (scaledDivisorData D Λ inj (f + 1))
      (fun v a ↦ by simp [scaledDivisorData, configOfDistinctPoints, ← projective_chart_up_one_eq_map, up_one_inverse_iterate_succ])
      (fun v ↦ by simp [scaledDivisorData, configOfDistinctPoints, level_scale_succ, mul_smul]) _ (projective_coordinates_ne_zero _),
      ← projective_coordinates_up_one, up_one_inverse_iterate_succ, ih, level_scale_succ, mul_smul]

include hg in
theorem config_scaled_filtration_eq_smul (f : ℕ) : (scaledDivisorData D Λ inj f).divisorFiltration.toCompletedFiltration Λ f = Λ.Q f • D.divisorFiltration.toCompletedFiltration Λ 0 :=
  CompletedFamilyFiltration.completed_filtration_ext_eval _ _ fun s ↦ by
  rw [FiniteGradedFamilyFiltration.eval_to_completed_filtration, scaled_config_eval_inverse_twist D Λ inj hg, CompletedFamilyFiltration.evaluation_fiber_smul_of_ne_zero, FiniteGradedFamilyFiltration.eval_to_completed_filtration, IsAdmissibleReindexing.inverse_iterate_zero]

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F} (hN : EnumeratesProjectivePoints N nd) (hz : ∀ v, D.z v = z (nd v))
include hN hz

theorem level_objective_eq_config_div_scale (f : ℕ) (c : FiniteGradedFamilyFiltration M) : finiteLevelFiltrationObjective Λ N z f c = (scaledDivisorData D Λ hN.inj f).divisorDegree c / Λ.Q f := by
  rw [finiteLevelFiltrationObjective, DivisorFiltrationData.divisorDegree, hN.sum_eq_sum_enumeration, sub_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [FiniteGradedFamilyFiltration.pairing_to_completed_filtration, ← hz]
  congr 1
  exact FiniteGradedFamilyFiltration.slope_pairing_eq_at_cutoff ((scaledDivisorData D Λ hN.inj f).det v) c ((scaledDivisorData D Λ hN.inj f).int v)

include hg

theorem level_objective_le_config_inner (f : ℕ) (c : FiniteGradedFamilyFiltration M) : finiteLevelFiltrationObjective Λ N z f c ≤ conePairing (c.toCompletedFiltration Λ f) (D.divisorFiltration.toCompletedFiltration Λ 0) := by
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.frobenius_Q_pos f
  rw [level_objective_eq_config_div_scale D Λ hN hz, div_le_iff₀ hQ]
  calc _ ≤ c.genericFiberPairing (scaledDivisorData D Λ hN.inj f).divisorFiltration := DivisorFiltrationData.generated_integral_le_generic_pairing _ c
    _ = _ := by
      rw [← FiniteGradedFamilyFiltration.inner_to_completed_filtration c _ f (Λ := Λ), config_scaled_filtration_eq_smul D Λ hN.inj hg, cone_pairing_smul_right, mul_comm]

/-- The objective at any finite-degree filtration is bounded by its inner product with the filtration built from the corresponding projective data. -/
theorem objective_le_config_inner {ξ} (h : ξ.HasFiniteFiltrationDegree) : CompletedFamilyFiltration.divisorDegree N z ξ ≤ conePairing ξ (D.divisorFiltration.toCompletedFiltration Λ 0) := by
  obtain ⟨f, c, low, hc, hUniformPointwiseBound, hle⟩ := exists_objective_approx_sequence N z h
  have hcont : Continuous fun x : CompletedFamilyFiltration Λ M ↦ conePairing x (D.divisorFiltration.toCompletedFiltration Λ 0) :=
    continuous_cone_pairing.comp (continuous_id.prodMk continuous_const)
  exact le_of_tendsto_of_tendsto' hUniformPointwiseBound ((hcont.tendsto ξ).comp hc)
    fun n ↦ (hle n).trans (level_objective_le_config_inner D Λ hg hN hz _ _)

theorem norm_sq_le_config_objective : radialNorm (D.divisorFiltration.toCompletedFiltration Λ 0) ^ 2 ≤ CompletedFamilyFiltration.divisorDegree N z (D.divisorFiltration.toCompletedFiltration Λ 0) := by
  have h0 := config_scaled_filtration_eq_smul D Λ hN.inj hg 0
  rw [level_scale_zero, one_smul] at h0
  have e := finite_level_objective_le_completed N z 0 (scaledDivisorData D Λ hN.inj 0).divisorFiltration (Λ := Λ)
  rw [level_objective_eq_config_div_scale D Λ hN hz, level_scale_zero, NNReal.coe_one, div_one, DivisorFiltrationData.generated_integral_self_eq_pairing,
    ← FiniteGradedFamilyFiltration.inner_to_completed_filtration _ _ 0 (Λ := Λ), h0, cone_pairing_self] at e
  exact e

end FiltrationDegreeObjectives
variable {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}

namespace CompletedFamilyFiltration
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : CompletedFamilyFiltration Λ M}
open ENNReal in
theorem extended_degree_box_le_add (ξ η : CompletedFamilyFiltration Λ M) : extendedFiltrationDegree (ξ ⊞₂ η) ≤ ξ.extendedFiltrationDegree + η.extendedFiltrationDegree := by
  rcases eq_or_ne ξ.extendedFiltrationDegree ⊤ with h | h; · simp [h]
  rcases eq_or_ne η.extendedFiltrationDegree ⊤ with h' | h'; · simp [h']
  obtain ⟨hf, hle⟩ := FiltrationDegreeObjectives.objective_add_le_box ∅ (fun _ ↦ (0 : M.F)) h h'
  rw [← toReal_le_toReal hf (add_ne_top.2 ⟨h, h'⟩), toReal_add h h']
  simp only [divisorDegree, degreeDefect, Finset.sum_empty] at hle; linarith
theorem HasFiniteFiltrationDegree.box (h : ξ.HasFiniteFiltrationDegree) (h' : η.HasFiniteFiltrationDegree) : HasFiniteFiltrationDegree (ξ ⊞₂ η) :=
  (FiltrationDegreeObjectives.objective_add_le_box ∅ (fun _ ↦ (0 : M.F)) h h').1
theorem HasFiniteFiltrationDegree.smul (h : ξ.HasFiniteFiltrationDegree) (a : ℝ≥0) : HasFiniteFiltrationDegree (a • ξ) := by
  unfold HasFiniteFiltrationDegree at *; rw [extended_filtration_degree_smul]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top h
theorem objective_add_le_box (h : ξ.HasFiniteFiltrationDegree) (h' : η.HasFiniteFiltrationDegree) : divisorDegree N z ξ + divisorDegree N z η ≤ divisorDegree N z (ξ ⊞₂ η) :=
  (FiltrationDegreeObjectives.objective_add_le_box N z h h').2
theorem filtration_objective_smul (a : ℝ≥0) (ξ : CompletedFamilyFiltration Λ M) : divisorDegree N z (a • ξ) = a * divisorDegree N z ξ := by
  simp only [divisorDegree, degreeDefect, completed_filtration_pairing_smul, extended_filtration_degree_smul, ← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.coe_toReal, mul_sub]
theorem filtration_objective_const y : divisorDegree N z (constantLift Λ y) = ∑ v ∈ N, conePairing (z v) y := by
  simp [divisorDegree, degreeDefect, pairing_const_family_eq_inner, extended_degree_const_filtration]
theorem filtration_objective_le_reduced {M' : RankedSubspaceSystem.{0} K} (d : RankedSubspaceSystem.RankPreservingSubspaceMorphism M M') (h : ξ.HasFiniteFiltrationDegree) :
    (ξ.inducedRankedMorphism d).HasFiniteFiltrationDegree ∧ divisorDegree N z ξ ≤ divisorDegree N (fun v ↦ d.actOnFiltration2 (z v)) (ξ.inducedRankedMorphism d) := FiltrationDegreeObjectives.filtration_objective_le_reduced N z d h
structure IsDegreeRealizingFiltration (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (h : CompletedFamilyFiltration Λ M) : Prop where
  fin : h.HasFiniteFiltrationDegree
  le : ∀ ξ : CompletedFamilyFiltration Λ M, ξ.HasFiniteFiltrationDegree → divisorDegree N z ξ ≤ conePairing ξ h
  eq : divisorDegree N z h = radialNorm h ^ 2
variable {N z} {h h' : CompletedFamilyFiltration Λ M}
/-- For a supporting filtration, the quadratic objective is bounded by the squared support norm minus the squared distance to the support. -/
theorem IsDegreeRealizingFiltration.two_objective_sub_norm_sq_le (H : IsDegreeRealizingFiltration N z h) (hξ : ξ.HasFiniteFiltrationDegree) : 2 * divisorDegree N z ξ - radialNorm ξ ^ 2 ≤ radialNorm h ^ 2 - dist ξ h ^ 2 := by
  linarith [H.le ξ hξ, dist_sq_eq_norm_sq_sub_pairing ξ h]
theorem IsDegreeRealizingFiltration.saturated_eq_of_le_of_rank_le (H : IsDegreeRealizingFiltration N z h) (hξ : ξ.HasFiniteFiltrationDegree) (h₁ : radialNorm h ^ 2 ≤ 2 * divisorDegree N z ξ - radialNorm ξ ^ 2) : ξ = h :=
  dist_le_zero.1 (by nlinarith [H.two_objective_sub_norm_sq_le hξ, dist_nonneg (x := ξ) (y := h)])
open Finset in
/-- The mixed objective difference is bounded by the sum of the test distances times the distance between the two filtrations. -/
private theorem objective_mixed_sub_le N z z' (ξ η : CompletedFamilyFiltration Λ M) :
    (divisorDegree N z ξ - divisorDegree N z' ξ) - (divisorDegree N z η - divisorDegree N z' η) ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist ξ η := by
  have := sum_le_sum fun v (_ : v ∈ N) ↦ slope_pairing_mixed_sub_le_dist ξ η v (z v) (z' v)
  simp only [divisorDegree, sum_mul, sum_sub_distrib] at this ⊢; linarith
theorem IsDegreeRealizingFiltration.dist_le_of_near_minimizers {z' : OnePoint K → M.F} (H : IsDegreeRealizingFiltration N z h) (H' : IsDegreeRealizingFiltration N z' h') :
    dist h h' ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  have s1 := H.two_objective_sub_norm_sq_le H'.fin; rw [dist_comm h' h] at s1
  have : dist h h' ^ 2 ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist h h' := by
    linarith [H'.two_objective_sub_norm_sq_le H.fin, objective_mixed_sub_le N z z' h h', H.eq, H'.eq]
  nlinarith [dist_nonneg (x := h) (y := h'),
    Finset.sum_nonneg fun v (_ : v ∈ N) ↦ dist_nonneg (x := z v) (y := z' v)]
/-- Changing the tests yields a nonnegative first-order error bounded by twice the square of the sum of the test distances. -/
theorem IsDegreeRealizingFiltration.objective_support_variation_bound {z' : OnePoint K → M.F} (H : IsDegreeRealizingFiltration N z h) (H' : IsDegreeRealizingFiltration N z' h') :
    0 ≤ radialNorm h' ^ 2 - radialNorm h ^ 2 - 2 * (divisorDegree N z' h - divisorDegree N z h) ∧
      radialNorm h' ^ 2 - radialNorm h ^ 2 - 2 * (divisorDegree N z' h - divisorDegree N z h) ≤ 2 * (∑ v ∈ N, dist (z v) (z' v)) ^ 2 := by
  have s1 := H.two_objective_sub_norm_sq_le H'.fin; rw [dist_comm h' h] at s1
  have s2 := H'.two_objective_sub_norm_sq_le H.fin
  constructor
  · nlinarith [H.eq, sq_nonneg (dist h h')]
  · nlinarith [H.eq, H'.eq, objective_mixed_sub_le N z z' h h', sq_nonneg ((∑ v ∈ N, dist (z v) (z' v)) - dist h h'),
      sq_nonneg (∑ v ∈ N, dist (z v) (z' v))]
end CompletedFamilyFiltration
open FiltrationDegreeObjectives in
theorem DivisorFiltrationData.is_filtration_degree_support {k} (D : DivisorFiltrationData M k) Λ N (z : OnePoint K → M.F)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.windowLogLinearForm v (toRealCoordinates (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) : CompletedFamilyFiltration.IsDegreeRealizingFiltration N z (D.divisorFiltration.toCompletedFiltration Λ 0) := by
  have hE : EnumeratesProjectivePoints N nd := ⟨node_injective_of_factor_zero D hg, hN⟩
  have le := fun (ξ : CompletedFamilyFiltration Λ M) (hξ : ξ.HasFiniteFiltrationDegree) ↦ objective_le_config_inner D Λ hg hE hz hξ
  have fin := (D.divisorFiltration.degree_to_completed_filtration_le (Λ := Λ) 0).1
  exact ⟨fin, le, le_antisymm ((le _ fin).trans_eq (cone_pairing_self _)) (norm_sq_le_config_objective D Λ hg hE hz)⟩
end PolynomialFiltrations
namespace PolynomialFiltrations
namespace ProjectiveSupportLimits
variable {K : Type} [Field K] [Infinite K] {Λ : IsAdmissibleReindexing K} {M : RankedSubspaceSystem.{0} K}

open CompletedFamilyFiltration in
/-- The difference of local pairings is controlled by the test distance times one norm and the filtration distance times the other norm. -/
theorem pairing_sub_le_mixed_dist s z z' (ξ scaleFactorAlt : CompletedFamilyFiltration Λ M) :
    asymptoticJetPairing s z ξ - asymptoticJetPairing s z' scaleFactorAlt ≤ dist z z' * radialNorm ξ + radialNorm z' * dist ξ scaleFactorAlt := by
  have h₁ := slope_pairing_sub_le_dist_mul_norm ξ s z z'
  have h₂ := completed_pairing_sub_le_family_dist ξ scaleFactorAlt s z'
  linarith

theorem tendsto_normalized_cone_jet_pairing {α} {l : Filter α} s {z : α → M.F} {y : M.F} {ξ : α → CompletedFamilyFiltration Λ M}
    {η : CompletedFamilyFiltration Λ M} (hz : Tendsto z l (𝓝 y)) (hξ : Tendsto ξ l (𝓝 η)) :
    Tendsto (fun i ↦ CompletedFamilyFiltration.asymptoticJetPairing s (z i) (ξ i)) l (𝓝 (CompletedFamilyFiltration.asymptoticJetPairing s y η)) := by
  have hTestDistTendstoZero := tendsto_iff_dist_tendsto_zero.1 hz
  have hFiltrationDistTendstoZero := tendsto_iff_dist_tendsto_zero.1 hξ
  have nz : Tendsto (fun i ↦ radialNorm (z i)) l (𝓝 (radialNorm y)) := hz.dist tendsto_const_nhds
  have hNormLimit : Tendsto (fun i ↦ radialNorm (ξ i)) l (𝓝 (radialNorm η)) := hξ.dist tendsto_const_nhds
  have hb : Tendsto (fun i ↦ dist (z i) y * (radialNorm (ξ i) + radialNorm η) + (radialNorm (z i) + radialNorm y) * dist (ξ i) η) l
      (𝓝 0) := by
    simpa using (hTestDistTendstoZero.mul (hNormLimit.add tendsto_const_nhds)).add ((nz.add tendsto_const_nhds).mul hFiltrationDistTendstoZero)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ ?_) hb)
  have a := pairing_sub_le_mixed_dist s (z i) y (ξ i) η
  have b := pairing_sub_le_mixed_dist s y (z i) η (ξ i)
  rw [dist_comm y, dist_comm η] at b
  have := radial_norm_nonneg (ξ i)
  have := radial_norm_nonneg η
  have := radial_norm_nonneg (z i)
  have := radial_norm_nonneg y
  have := dist_nonneg (x := z i) (y := y)
  have := dist_nonneg (x := ξ i) (y := η)
  rw [Real.dist_eq, abs_le]
  constructor <;> nlinarith

theorem ultralimit_extensionality {α X} [MetricSpace X] [MetricCone X] {l : Filter α} {x y : α → X} {a b}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) : Tendsto (fun i ↦ conePairing (x i) (y i)) l (𝓝 (conePairing a b)) :=
      by
  unfold conePairing radialNorm
  exact ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2

variable {N : Finset (OnePoint K)} {z : ℕ → OnePoint K → M.F} {y : OnePoint K → M.F} {h : ℕ → CompletedFamilyFiltration Λ M}

/-- Supports for pointwise convergent test families form a Cauchy sequence. -/
theorem cauchySeq_objective_supports (H : ∀ n, CompletedFamilyFiltration.IsDegreeRealizingFiltration N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v))) :
    CauchySeq h := by
  set F : ℕ → ℝ := fun n ↦ ∑ v ∈ N, dist (z n v) (y v)
  have hF : Tendsto F atTop (𝓝 0) := by
    simpa using tendsto_finsetSum N fun v statusFlagWeight ↦ tendsto_iff_dist_tendsto_zero.1 (hz v statusFlagWeight)
  refine Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hF.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hd : dist (h n) (h n₀) ≤ F n + F n₀ := by
    refine ((H n).dist_le_of_near_minimizers (H n₀)).trans ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ ↦ (dist_triangle _ _ _).trans (by rw [dist_comm (y v)])
  linarith [hn₀ n hn, hn₀ n₀ le_rfl]

open CompletedFamilyFiltration ENNReal in
/-- The limit of converging objective supports supports the objective for the limiting test family. -/
theorem is_objective_support_of_tendsto (H : ∀ n, IsDegreeRealizingFiltration N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v)))
    {g : CompletedFamilyFiltration Λ M} (hg : Tendsto h atTop (𝓝 g)) : IsDegreeRealizingFiltration N y g := by
  have hle := fun ξ hξ ↦
    le_of_tendsto_of_tendsto'
      ((tendsto_finsetSum N fun v statusFlagWeight ↦ tendsto_normalized_cone_jet_pairing v (hz v statusFlagWeight) tendsto_const_nhds).sub_const ξ.degreeDefect)
      (ultralimit_extensionality tendsto_const_nhds hg) fun n ↦ (H n).le ξ hξ
  set L := ∑ v ∈ N, asymptoticJetPairing v (y v) g - radialNorm g ^ 2
  have hDiagonalOrDecayFormula : Tendsto (fun n ↦ (h n).degreeDefect) atTop (𝓝 L) := by
    refine ((tendsto_finsetSum N fun v statusFlagWeight ↦ tendsto_normalized_cone_jet_pairing v (hz v statusFlagWeight) hg).sub
      ((hg.dist tendsto_const_nhds).pow 2)).congr fun n ↦ ?_
    have := (H n).eq
    unfold divisorDegree radialNorm at this
    linarith
  have hL := ge_of_tendsto' hDiagonalOrDecayFormula fun n ↦ toReal_nonneg
  have hD :=
    (tendsto_ofReal hDiagonalOrDecayFormula).congr fun n ↦ ofReal_toReal (H n).fin
  have hLimitExtendedDegreeLe := (extended_degree_le_liminf g h hg).trans_eq hD.liminf_eq
  have fin := ne_top_of_le_ne_top ofReal_ne_top hLimitExtendedDegreeLe
  have hgd : g.degreeDefect ≤ L := toReal_le_of_le_ofReal hL hLimitExtendedDegreeLe
  refine ⟨fin, hle, le_antisymm ((hle g fin).trans_eq (cone_pairing_self g)) ?_⟩
  delta divisorDegree
  linarith

omit [Infinite K] in
theorem forward_point_twist_succ f s : Λ.up (f + 1) s = Λ.up f (Λ.up 1 s) := by
  cases s <;> rfl

omit [Infinite K] in
theorem forward_point_twist_zero s : Λ.up 0 s = s := by
  cases s <;> rfl

omit [Infinite K] in
theorem level_scale_succ f : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  unfold IsAdmissibleReindexing.Q
  push_cast
  ring

omit [Infinite K] in
theorem injective_inverse_point_twist f : Function.Injective (Λ.inverseIterate f) := fun a b hab ↦ by
  rw [← Λ.up_apply_inverse_iterate f a, hab, Λ.up_apply_inverse_iterate]

theorem eval_iterate_forward_twist f (ξ : CompletedFamilyFiltration Λ M) s : (CompletedFamilyFiltration.frobeniusAction^[f] ξ).evaluationFiber s = ξ.evaluationFiber (Λ.up f s) :=
  by
  induction f generalizing s with
  | zero => rw [Function.iterate_zero_apply, forward_point_twist_zero]
  | succ f ih => rw [Function.iterate_succ_apply', CompletedFamilyFiltration.eval_forward_twist_filtration, ih, forward_point_twist_succ f s]

/-- Iterating the twist preserves inner products and scales the extended degree and local pairing by the level scale. -/
theorem iterate_twist_filtration_invariants f (ξ η : CompletedFamilyFiltration Λ M) s (x : M.F) :
    conePairing (CompletedFamilyFiltration.frobeniusAction^[f] ξ) (CompletedFamilyFiltration.frobeniusAction^[f] η) = conePairing ξ η ∧ (CompletedFamilyFiltration.frobeniusAction^[f] ξ).extendedFiltrationDegree = Λ.Q f * ξ.extendedFiltrationDegree ∧
      CompletedFamilyFiltration.asymptoticJetPairing s (Λ.Q f • x) (CompletedFamilyFiltration.frobeniusAction^[f] ξ) = Λ.Q f * CompletedFamilyFiltration.asymptoticJetPairing (Λ.up f s) x ξ := by
  induction f generalizing s with
  | zero => simp [IsAdmissibleReindexing.Q, forward_point_twist_zero]
  | succ f ih =>
    obtain ⟨finite_alphabet_instance, d1, c1⟩ := ih (Λ.up 1 s)
    obtain ⟨alphabet_auxiliary_instance, d2, c2⟩ := CompletedFamilyFiltration.forward_twist_filtration_invariants (CompletedFamilyFiltration.frobeniusAction^[f] ξ) (CompletedFamilyFiltration.frobeniusAction^[f] η) s (Λ.Q f • x)
    simp only [Function.iterate_succ_apply']
    refine ⟨alphabet_auxiliary_instance.trans finite_alphabet_instance, ?_, ?_⟩
    · rw [d2, d1, level_scale_succ]
      push_cast
      ring
    · rw [level_scale_succ, mul_smul, c2, c1, forward_point_twist_succ f s]
      push_cast
      ring

variable [DecidableEq (OnePoint K)]

open CompletedFamilyFiltration in
theorem filtration_objective_insert {s} (hs : s ∉ N) {y' : OnePoint K → M.F} (e : ∀ v ∈ N, y' v = y v) (ξ : CompletedFamilyFiltration Λ M) :
    divisorDegree (insert s N) y' ξ = asymptoticJetPairing s (y' s) ξ + divisorDegree N y ξ := by
  have : ∑ v ∈ N, asymptoticJetPairing v (y' v) ξ = ∑ v ∈ N, asymptoticJetPairing v (y v) ξ :=
    Finset.sum_congr rfl fun v statusFlagWeight ↦ by rw [e v statusFlagWeight]
  delta divisorDegree
  rw [Finset.sum_insert hs, this]
  ring

/-- Transporting the points and test data along the iterated twist scales the objective by the corresponding level scale. -/
theorem objective_inverse_twist_image f N (y : OnePoint K → M.F) (ξ : CompletedFamilyFiltration Λ M) :
    CompletedFamilyFiltration.divisorDegree (N.image (Λ.inverseIterate f)) (fun v ↦ Λ.Q f • y (Λ.up f v)) (CompletedFamilyFiltration.frobeniusAction^[f] ξ) = Λ.Q f * CompletedFamilyFiltration.divisorDegree N y ξ :=
      by
  have hc : ∀ v, CompletedFamilyFiltration.asymptoticJetPairing (Λ.inverseIterate f v) (Λ.Q f • y (Λ.up f (Λ.inverseIterate f v))) (CompletedFamilyFiltration.frobeniusAction^[f] ξ) =
      Λ.Q f * CompletedFamilyFiltration.asymptoticJetPairing v (y v) ξ := fun v ↦ by
    rw [(iterate_twist_filtration_invariants f ξ ξ _ _).2.2, Λ.up_apply_inverse_iterate]
  have hd : (CompletedFamilyFiltration.frobeniusAction^[f] ξ).degreeDefect = Λ.Q f * ξ.degreeDefect := by
    show ((CompletedFamilyFiltration.frobeniusAction^[f] ξ).extendedFiltrationDegree).toReal = (Λ.Q f : ℝ) * ξ.extendedFiltrationDegree.toReal
    rw [(iterate_twist_filtration_invariants f ξ ξ OnePoint.infty 0).2.1, ENNReal.toReal_mul, ENNReal.coe_toReal]
  delta CompletedFamilyFiltration.divisorDegree
  simp only [Finset.sum_image fun a _ b _ hab ↦ injective_inverse_point_twist f hab, hc, hd, ← Finset.mul_sum]
  ring

/-- An objective support for the transported point set and scaled tests gives an objective support for the original data after undoing the twist. -/
theorem objective_support_of_iterate_twist (f : ℕ) {g : CompletedFamilyFiltration Λ M}
    (H : CompletedFamilyFiltration.IsDegreeRealizingFiltration (N.image (Λ.inverseIterate f)) (fun v ↦ Λ.Q f • y (Λ.up f v)) (Λ.Q f • CompletedFamilyFiltration.frobeniusAction^[f] g)) :
    CompletedFamilyFiltration.IsDegreeRealizingFiltration N y g := by
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.frobenius_Q_pos f
  have hExtendedDegreeScaling : ∀ ξ : CompletedFamilyFiltration Λ M, (CompletedFamilyFiltration.frobeniusAction^[f] ξ).extendedFiltrationDegree = Λ.Q f * ξ.extendedFiltrationDegree :=
    fun ξ ↦ (iterate_twist_filtration_invariants f ξ ξ OnePoint.infty 0).2.1
  have hNormPreservation : ∀ ξ : CompletedFamilyFiltration Λ M, radialNorm (CompletedFamilyFiltration.frobeniusAction^[f] ξ) = radialNorm ξ := fun ξ ↦ by
    have := (iterate_twist_filtration_invariants f ξ ξ OnePoint.infty 0).1
    rw [cone_pairing_self, cone_pairing_self] at this
    exact (pow_left_inj₀ (radial_norm_nonneg _) (radial_norm_nonneg _) two_ne_zero).1 this
  have fin : g.HasFiniteFiltrationDegree := by
    intro htop
    have h1 : (Λ.Q f • CompletedFamilyFiltration.frobeniusAction^[f] g).extendedFiltrationDegree ≠ ∞ := H.fin
    simp [CompletedFamilyFiltration.extended_filtration_degree_smul, hExtendedDegreeScaling, htop, (Λ.frobenius_Q_pos f).ne'] at h1
  refine ⟨fin, fun ξ hξ ↦ ?_, ?_⟩
  · have h1 := H.le _ (by show _ ≠ ∞; rw [hExtendedDegreeScaling]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hξ)
    rw [objective_inverse_twist_image, cone_pairing_smul_right, (iterate_twist_filtration_invariants f ξ g OnePoint.infty 0).1] at h1
    exact le_of_mul_le_mul_left h1 hQ
  · have h1 := H.eq
    rw [CompletedFamilyFiltration.filtration_objective_smul, objective_inverse_twist_image, radial_norm_smul, hNormPreservation] at h1
    have h2 : (Λ.Q f : ℝ) * (Λ.Q f * CompletedFamilyFiltration.divisorDegree N y g) = Λ.Q f * (Λ.Q f * radialNorm g ^ 2) := by
      rw [h1]
      ring
    exact mul_left_cancel₀ hQ.ne' (mul_left_cancel₀ hQ.ne' h2)

end ProjectiveSupportLimits
end PolynomialFiltrations
open MetricCone CompleteCAT0Space SubspaceSystem SubspaceSystem.Sub
namespace PolynomialFiltrations.CompletedCellSpecialization
variable {K : Type} [Field K] {M : RankedSubspaceSystem.{0} K}

theorem det_fin_two_ne_zero (s : OnePoint K) : (projectiveChartMatrix s).det ≠ 0 := by rw [projective_chart_det_eq_one]; exact one_ne_zero

theorem cell_smul_forward (c : IntegralOppositePair M) n : (c.smul n).z = (n : ℝ≥0) • c.z := rfl
theorem cell_smul_opposite (c : IntegralOppositePair M) n : (c.smul n).z' = (n : ℝ≥0) • c.z' := rfl

open ValuedFiltration in
theorem smul_shift_eq_shift_smul {n : ℕ} (hn : n ≠ 0) (x : M.F) a :
    (n : ℝ≥0) • x.translateLevels a = ((n : ℝ≥0) • x).translateLevels (n * a) := by
  have h0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn
  have h1 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  ext b
  rw [smul_filtration_step h0, step_translate_levels, step_translate_levels, smul_filtration_step h0]
  push_cast
  field_simp

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedGradedFamily M) {c c' : IntegralOppositePair M}
include hg

theorem specialization_eq_of_cell_filtrations (hz : c'.z = c.z) (hz' : c'.z' = c.z') : 𝔟.gradedJetEvaluation g c' = 𝔟.gradedJetEvaluation g c :=
  SaturatedGradedFamily.cell_specialization_congr hg 𝔟 c hg (a := 1) (one_smul _ _).symm c' 0 (by simp [hz]) (by simp [hz'])

open Matrix Fin in
omit hg in
theorem cell_specialization_gl_equivariant [DecidableEq K] γ s c :
    (𝔟.changeProjectiveCoordinates γ).gradedJetEvaluation (projectiveChartMatrix s) c = 𝔟.gradedJetEvaluation (projectiveChartMatrix (γ • s)) c := by
  have hNondegeneracyBound := (γ.isUnit.map detMonoidHom).ne_zero
  have hγ : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by rwa [← det_fin_two]
  have h1 : -(γ 1 0 * γ 0 1) + γ 0 0 * γ 1 1 ≠ 0 := by rwa [neg_add_eq_sub, mul_comm (γ 1 0)]
  have h2 : -(γ 1 0 * γ 0 1) + γ 1 1 * γ 0 0 ≠ 0 := by
    rwa [neg_add_eq_sub, mul_comm (γ 1 0), mul_comm (γ 1 1)]
  obtain ⟨a, ha⟩ : ∃ a : K,
      projectiveChartMatrix s 0 = a • (projectiveChartMatrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 := by
    cases s with
    | infty =>
      rw [OnePoint.smul_infty_eq_ite]
      by_cases h : γ 1 0 = 0
      · have : γ 1 1 ≠ 0 := fun h' ↦ hγ (by simp [h, h'])
        refine ⟨(γ 1 1)⁻¹, ?_⟩
        ext j
        fin_cases j <;> simp [projectiveChartMatrix, vecMul, dotProduct, sum_univ_two, h, this]
      · refine ⟨-γ 1 0 / (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0), ?_⟩
        ext j
        fin_cases j <;> simp [projectiveChartMatrix, vecMul, dotProduct, sum_univ_two, h] <;>
          field_simp
        linear_combination -(mul_inv_cancel₀ h1)
    | coe k =>
      rw [OnePoint.smul_some_eq_ite]
      by_cases h : γ 1 0 * k + γ 1 1 = 0
      · have ht : γ 1 1 = -(γ 1 0 * k) := by linear_combination h
        have : γ 1 0 ≠ 0 := fun h' ↦ hγ (by simp [ht, h'])
        refine ⟨(γ 1 0)⁻¹, ?_⟩
        ext j
        fin_cases j <;> simp [projectiveChartMatrix, vecMul, dotProduct, sum_univ_two, ht, this]
      · have hk : k * γ 1 0 + γ 1 1 ≠ 0 := by rwa [mul_comm]
        refine ⟨(γ 1 0 * k + γ 1 1) / (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0), ?_⟩
        ext j
        fin_cases j <;> simp [projectiveChartMatrix, vecMul, dotProduct, sum_univ_two, h] <;>
          field_simp
        exacts [by linear_combination -(mul_inv_cancel₀ h2), by linear_combination k * mul_inv_cancel₀ h2]
  rw [← SaturatedGradedFamily.cell_specialization_gl_equivariant (det_fin_two_ne_zero (γ • s)) 𝔟 c γ]
  exact SaturatedGradedFamily.cell_specialization_congr (by rw [det_mul]; exact mul_ne_zero (det_fin_two_ne_zero _) hNondegeneracyBound) _ c (det_fin_two_ne_zero s) ha c 0
    (by simp) (by simp)

end PolynomialFiltrations.CompletedCellSpecialization
end Shukta
end
open Filter Topology
noncomputable section
namespace Shukta

namespace ContinuousValuedLattice
variable {L L' : Type*} [Lattice L] [ContinuousValuedLattice L] [Lattice L'] [ContinuousValuedLattice L']

theorem rel_le_rank_dist (a b : L) : rel a b ≤ valuationDistance a b := by
  linarith [valuation_distance_eq_rel_add_rel a b, rel_nonneg b a]

theorem rel_le_rel_add_dist_add_dist (a b a' b' : L) : rel a b ≤ rel a' b' + valuationDistance a a' + valuationDistance b b' := by
  linarith [rel_triangle_bound a a' b, rel_triangle_bound a' b' b, rel_le_rank_dist a a', rel_le_rank_dist b' b,
    valuation_distance_comm b' b]

section Extend
variable {P : L → L' → Prop} (short : ∀ {a a' b b'}, P a a' → P b b' → rel a' b' ≤ rel a b)
  (dense : ∀ a, a ∈ valuationClosure {b | ∃ b', P b b'})
include short

theorem dist_le_of_rel_contracts {a b : L} {a' b'} (ha : P a a') (hb : P b b') : valuationDistance a' b' ≤ valuationDistance a b := by
  linarith [valuation_distance_eq_rel_add_rel a b, valuation_distance_eq_rel_add_rel a' b', short ha hb, short hb ha]

include dense

open Nat in
/-- A distance-contracting relation with dense domain admits an extension value at each point that respects all the distance bounds. -/
theorem exists_dist_contracting_value (a : L) : ∃ c : L', ∀ x x', P x x' → valuationDistance c x' ≤ valuationDistance a x := by
  choose b hP hb using fun n : ℕ ↦ dense a _ (one_div_pos_of_nat (α := ℝ) (n := n))
  choose b' hP using hP
  have hWitnessSecondCondition :=
    squeeze_zero (fun n ↦ valuation_distance_nonneg _ _) (fun n ↦ (hb n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := exists_limit_of_valuation_cauchy b' fun ε hε ↦ by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨k, fun m hm n hn ↦ ?_⟩
    linarith [dist_le_of_rel_contracts short (hP m) (hP n), valuation_distance_triangle (b m) a (b n), valuation_distance_comm (b m) a, hb m,
      hb n, one_div_le_one_div (α := ℝ) hm, one_div_le_one_div (α := ℝ) hn]
  refine ⟨c, fun x x' hx ↦
    ge_of_tendsto' (by simpa using (hc.add hWitnessSecondCondition).add_const (valuationDistance a x)) fun n ↦ ?_⟩
  linarith [valuation_distance_triangle c (b' n) x', valuation_distance_comm c (b' n), dist_le_of_rel_contracts short (hP n) hx,
    valuation_distance_triangle (b n) a x, valuation_distance_comm (b n) a]

/-- A dense relation preserving valuation and contracting directed distance extends to a valuation preserving order map. -/
theorem exists_rank_preserving_order_extension (val_eq : ∀ {a a'}, P a a' → val a' = val a) :
    ∃ f : L →o L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  choose g hg using exists_dist_contracting_value short dense
  have tendsto_of_approximation : ∀ a {ε : ℝ}, 0 < ε → ∃ x x', P x x' ∧ valuationDistance a x < ε ∧ valuationDistance (g a) x' < ε := fun a ε hε ↦ by
    obtain ⟨x, ⟨x', hx⟩, h⟩ := dense a ε hε
    exact ⟨x, x', hx, h, (hg a x x' hx).trans_lt h⟩
  have hrel : ∀ a b, rel (g a) (g b) ≤ rel a b := fun a b ↦ le_of_forall_pos_le_add fun ε hε ↦ by
    obtain ⟨x, x', hx, h1, h2⟩ := tendsto_of_approximation a (by positivity : 0 < ε / 4)
    obtain ⟨y, y', hy, h3, h4⟩ := tendsto_of_approximation b (by positivity : 0 < ε / 4)
    linarith [rel_le_rel_add_dist_add_dist (g a) (g b) x' y', short hx hy, rel_le_rel_add_dist_add_dist x y a b, valuation_distance_comm x a,
      valuation_distance_comm y b]
  have rayClassCharacterData : ∀ a, val (g a) = val a := fun a ↦ sub_eq_zero.mp <| abs_nonpos_iff.mp <|
    le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨x, x', hx, h1, h2⟩ := tendsto_of_approximation a (by positivity : 0 < ε / 2)
      have e := abs_val_sub_val_le_valuation_distance (g a) x'
      rw [val_eq hx] at e
      linarith [abs_sub_le (val (g a)) (val x) (val a), abs_sub_comm (val x) (val a),
        abs_val_sub_val_le_valuation_distance a x]
  exact ⟨⟨g, fun a b h ↦ le_of_rel_nonpos ((hrel a b).trans (rel_eq_zero_of_le h).le)⟩, fun a a' ha ↦
    eq_of_valuation_distance_eq_zero (le_antisymm ((hg a a a' ha).trans (valuation_distance_self a).le) (valuation_distance_nonneg _ _)), rayClassCharacterData⟩
end Extend


end ContinuousValuedLattice

namespace NormalizedCompleteValuedLattice
variable {L L'} [NormalizedCompleteValuedLattice L] [NormalizedCompleteValuedLattice L']


end NormalizedCompleteValuedLattice

end Shukta
end
end
end
